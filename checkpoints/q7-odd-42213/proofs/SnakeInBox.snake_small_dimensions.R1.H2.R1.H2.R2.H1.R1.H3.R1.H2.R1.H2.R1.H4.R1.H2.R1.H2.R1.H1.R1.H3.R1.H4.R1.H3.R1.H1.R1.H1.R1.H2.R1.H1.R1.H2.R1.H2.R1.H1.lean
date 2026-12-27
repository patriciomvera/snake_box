import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2738421 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 86871887822876) (lf 155655) (lf 155655)) (lf 8560081976655523119240) (lf 1728595) (lf 2056419)) (node (node (lf 918828892453707908) (lf 16912449571) (lf 918828892453707908) (lf 918828892453707908)) (lf 1466419) (lf 69825498701903) (lf 69826975227999)) (node (node (lf 12349259912) (lf 17046683715) (lf 12349259912) (lf 12349259912)) (lf 1135011022429847708) (lf 1044962122311188646) (lf 3162411)) (node (lf 1466531) (lf 5436416071) (lf 139104396091565) (lf 3408231))) (node (node (node (lf 4630585349) (lf 138548935098396) (lf 4630585349) (lf 4630585349)) (lf 1417261) (lf 6376054867) (lf 8121147447)) (node (node (lf 7674638247921714299016) (lf 136350717116456) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11363716796102272647188) (lf 140202699514015) (lf 141304359002361)) (node (node (lf 51129505521685) (lf 15772336214) (lf 51129505521685) (lf 51129505521685)) (lf 140200551866551) (lf 62129454227497) (lf 3473719)) (node (lf 125906229469349) (lf 1053962173398220994) (lf 110621361578709332567638062) (lf 3375473))) (node (node (node (lf 2617434119) (lf 131951999451166) (lf 2617434119) (lf 2617434119)) (lf 4228259887) (lf 8120967241) (lf 2056315)) (node (node (lf 1243008891726479364) (lf 139650057355316) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 855785096552530086) (lf 8634112179769926238370) (lf 3326211)) (node (node (lf 52228882882575) (lf 131956697071716) (lf 52228882882575) (lf 52228882882575)) (lf 1597507) (lf 136904835915945) (lf 3424585)) (node (lf 56628540137479) (lf 1695823) (lf 62129856913457) (lf 3187075))) (node (node (node (lf 9740205138888510980100) (lf 14362001443) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 3288719401) (lf 68725987057693) (lf 1711436586065756252)) (node (node (lf 14429642887) (lf 14362001475) (lf 14429642887) (lf 14429642887)) (lf 8254873627) (lf 61029942616103) (lf 3293467)) (node (node (lf 2214846481) (lf 17046683755) (lf 2214846481) (lf 2214846481)) (lf 15369543813) (lf 1925347) (lf 3359067)) (node (lf 22542605918217) (lf 8781650092566125265038) (lf 8892402629997261095088) (lf 85771570872336)))) (node (node (node (node (lf 1335429) (lf 98966515908636) (lf 1335429) (lf 1335429)) (lf 385069) (lf 1761491) (lf 1859763)) (node (node (lf 87420906365063) (lf 98967321215016) (lf 87420906365063) (lf 87420906365063)) (lf 3959873587) (lf 69825364451359) (lf 14093884496544365527102)) (node (node (lf 32437673631771) (lf 15301640264) (lf 32437673631771) (lf 32437673631771)) (lf 8523341883) (lf 62129454243941) (lf 3326251)) (node (lf 55528357437477) (lf 7047094345) (lf 8855504637150434525356) (lf 3539303))) (node (node (node (lf 13221568645) (lf 92369580261406) (lf 13221568645) (lf 13221568645)) (lf 11068532859376786243596) (lf 103367511432038389123694614) (lf 7986798679)) (node (node (lf 1204243) (lf 12080144436) (lf 1204243) (lf 1204243)) (lf 103366442524850) (lf 1144036915530023070) (lf 141304291885304)) (node (node (lf 10478164980977407000588) (lf 139652339056726) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 140200551833759) (lf 66528037642313) (lf 3391803)) (node (lf 125905692565637) (lf 7315529805) (lf 132507191861423) (lf 3482023))) (node (node (node (lf 11208302727) (lf 11274616867) (lf 11208302727) (lf 11208302727)) (lf 7449600047) (lf 8255135771) (lf 8523833435)) (node (node (lf 30238650327047) (lf 117659958689846) (lf 30238650327047) (lf 30238650327047)) (lf 855784546461073558) (lf 107598678076773038304280644) (lf 3547567)) (node (node (lf 105014166282391) (lf 15435915366) (lf 105014166282391) (lf 105014166282391)) (lf 811075) (lf 136905372803241) (lf 3244363)) (node (lf 96218610196615) (lf 7449862223) (lf 13577312605488510992464) (lf 3416479))) (node (node (node (lf 11342520455) (lf 15301640227) (lf 11342520455) (lf 11342520455)) (lf 3288670225) (lf 16980353229) (lf 141304224768221)) (node (node (lf 100615985488007) (lf 15301640259) (lf 100615985488007) (lf 100615985488007)) (lf 12819325107) (lf 108202919607636519910162470) (lf 3178789)) (node (node (lf 6509830161) (lf 139654083887216) (lf 6509830161) (lf 6509830161)) (lf 47833655336967) (lf 62129722662989) (lf 3408225)) (node (lf 10920940892388331929636) (lf 62128917192783) (lf 974965) (lf 92368640737296)))) (node (node (node (node (lf 1597575) (lf 10469572636) (lf 1597575) (lf 1597575)) (lf 1532077) (lf 14430134419) (lf 8121131109)) (node (node (lf 113810124972175) (lf 11274879016) (lf 113810124972175) (lf 113810124972175)) (lf 12148170899) (lf 105784551419033653416149022) (lf 141304358887647)) (node (node (lf 87421711769747) (lf 16107044936) (lf 87421711769747) (lf 87421711769747)) (lf 4228243487) (lf 66528037642343) (lf 3391797)) (node (lf 55528894341157) (lf 1695949) (lf 69826572574823) (lf 3309933))) (node (node (node (lf 882795696314450053) (lf 13087522846) (lf 882795696314450053) (lf 882795696314450053)) (lf 12684992677) (lf 122060220809414) (lf 8121147497)) (node (node (lf 82814444134824463330082835) (lf 12080382004) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1499191) (lf 6510338081) (lf 3162371)) (node (node (lf 121508719763613) (lf 1925216) (lf 121508719763613) (lf 121508719763613)) (lf 1144019321196232862) (lf 108807751488355205487820872) (lf 3440961)) (node (lf 8412526037914533249156) (lf 14027432133) (lf 9372026984762366017742) (lf 3539315))) (node (node (node (lf 11208417415) (lf 12214255651) (lf 11208417415) (lf 11208417415)) (lf 12819243183) (lf 14832853147) (lf 16980599003)) (node (node (lf 10256777031044682629126) (lf 12214689846) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12416639145) (lf 130307766132933) (lf 3457297)) (node (node (lf 122608365592719) (lf 138553901154406) (lf 122608365592719) (lf 122608365592719)) (lf 1859779) (lf 1117024664621465768) (lf 3359063)) (node (lf 127005875364007) (lf 14966989007) (lf 132507192107241) (lf 3539325))) (node (node (node (lf 11342585993) (lf 876579) (lf 11342585993) (lf 11342585993)) (lf 132503030849705) (lf 1135028616763637916) (lf 139104127525053)) (node (node (lf 7896026205551422750854) (lf 1925187) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 139100906021045) (lf 128108608643271) (lf 3211559)) (node (lf 88521290514576) (lf 127008023109831) (lf 68726792429645) (lf 3539297)) (node (lf 10920940892388331913224) (lf 53331750395921) (lf 1007735) (lf 117657408552976)))) (node (node (node (node (lf 1089541) (lf 126454307012636) (lf 1089541) (lf 1089541)) (lf 1925295) (lf 1720516) (lf 7852564533)) (node (node (lf 927837191354310790) (lf 126455112319016) (lf 927837191354310790) (lf 927837191354310790)) (lf 1482805) (lf 140202699612319) (lf 1153061709118554302)) (node (node (lf 1286173) (lf 14362083414) (lf 1286173) (lf 1286173)) (lf 69823216672815) (lf 66527500754985) (lf 3522869)) (node (lf 99517413531813) (lf 1695939) (lf 69826572574767) (lf 3244399))) (node (node (node (lf 4764803079) (lf 125354929586206) (lf 4764803079) (lf 4764803079)) (lf 15906349229) (lf 999917328870719638) (lf 140754200363192)) (node (node (lf 14161240211) (lf 15772057652) (lf 14161240211) (lf 14161240211)) (lf 11437512780695877238806) (lf 1859683) (lf 3252619)) (node (node (lf 990895282853224588) (lf 17046683744) (lf 990895282853224588) (lf 990895282853224588)) (lf 21475344416) (lf 136904835916005) (lf 3547567)) (node (lf 30239321546759) (lf 15906480325) (lf 1974385) (lf 3424633))) (node (node (node (lf 22541129293831) (lf 1335363) (lf 22541129293831) (lf 22541129293831)) (lf 16040583343) (lf 68725987057755) (lf 9372081034554964132026)) (node (node (lf 10671546503) (lf 138550679928886) (lf 10671546503) (lf 10671546503)) (lf 16711622837) (lf 1062977070778040484) (lf 3277079)) (node (node (lf 8191210140627843072142) (lf 16643981419) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 11953832472922519257092) (lf 876643) (lf 3227993)) (node (lf 8486285992611741450374) (lf 13893165199) (lf 141303419314385) (lf 3441023))) (node (node (node (lf 112709673787525) (lf 16107044899) (lf 112709673787525) (lf 112709673787525)) (lf 132503030833297) (lf 53332690034719) (lf 1139548160517701820)) (node (node (lf 12416458889) (lf 16643981379) (lf 12416458889) (lf 12416458889)) (lf 139100905971869) (lf 127008828350631) (lf 3408169)) (node (lf 417827) (lf 1035941177349128326) (lf 110016824868412175078228012) (lf 3424613)) (node (lf 128105521225897) (lf 62128917192721) (lf 1007699) (lf 131951059927056))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10469269532) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560118005452542083208) (lf 6107619411) (lf 2056403)) (node (node (lf 1171471) (lf 16912769148) (lf 1171471) (lf 1171471)) (lf 3691421747) (lf 53332689936415) (lf 14093884496544902529118)) (node (node (lf 101165808402568) (lf 17047249022) (lf 101165808402568) (lf 101165808402568)) (lf 1564735) (lf 1071984270166769830) (lf 3195179)) (node (lf 1859747) (lf 4899528713) (lf 139104127590605) (lf 3424615))) (node (node (node (lf 2483200005) (lf 139648446742556) (lf 2483200005) (lf 2483200005)) (lf 3288703013) (lf 6376054855) (lf 8523800679)) (node (node (lf 7674638256168252850316) (lf 138549740404776) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1387172460461588500) (lf 1144036915530088654) (lf 141304359002353)) (node (node (lf 51129505521677) (lf 131955757547606) (lf 51129505521677) (lf 51129505521677)) (lf 140200551866527) (lf 66527500738633) (lf 3506487)) (node (lf 125905424130181) (lf 1679437) (lf 140203907735783) (lf 3408241))) (node (node (node (lf 4764917767) (lf 136350046027806) (lf 4764917767) (lf 4764917767)) (lf 7449485359) (lf 189124053745736) (lf 8523849851)) (node (node (lf 1237015) (lf 12214362166) (lf 1237015) (lf 1237015)) (lf 855785096552530070) (lf 1876069) (lf 3350935)) (node (node (lf 86441664369572614550798358) (lf 136354743648356) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 565315) (lf 136905372803301) (lf 3539273)) (node (lf 88858040197222780681601030) (lf 6376005711) (lf 62129722695761) (lf 3219847))) (node (node (node (lf 9740205152082650513412) (lf 14362632278) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 7583703087) (lf 68725718491165) (lf 1711436586065690716)) (node (node (lf 14429905047) (lf 14362894422) (lf 14429905047) (lf 14429905047)) (lf 11585104751532957909018) (lf 61029808365607) (lf 3490077)) (node (node (lf 6509830175) (lf 17047576702) (lf 6509830175) (lf 6509830175)) (lf 1026932878448541828) (lf 2056427) (lf 3211615)) (node (lf 57727112241189) (lf 1712209) (lf 9445818464107209818288) (lf 86871082516496)))) (node (node (node (node (lf 1597573) (lf 100066027552796) (lf 1597573) (lf 1597573)) (lf 10994736881380318609442) (lf 1794259) (lf 1728691)) (node (node (lf 96216999387271) (lf 100066832859176) (lf 96216999387271) (lf 96216999387271)) (lf 3691405331) (lf 69825364418639) (lf 14093884494345342271550)) (node (node (lf 50029859676187) (lf 15435874376) (lf 50029859676187) (lf 50029859676187)) (lf 4228309039) (lf 66527500755045) (lf 3457325)) (node (lf 29139809902597) (lf 5436416009) (lf 9298240007368015970476) (lf 3178857))) (node (node (node (lf 11074117765) (lf 98966650126366) (lf 11074117765) (lf 11074117765)) (lf 11879686309) (lf 122609976631495) (lf 7986798647)) (node (node (lf 1543675923) (lf 13087703092) (lf 1543675923) (lf 1543675923)) (lf 101167217918116) (lf 1144036915261587614) (lf 141304291885296)) (node (node (lf 121506840682651) (lf 15301640288) (lf 121506840682651) (lf 121506840682651)) (lf 860289795624386718) (lf 66528037642281) (lf 3522875)) (node (lf 125906229436549) (lf 6241755205) (lf 140203773452495) (lf 3539313))) (node (node (node (lf 13355786375) (lf 11275624488) (lf 13355786375) (lf 13355786375)) (lf 7449468943) (lf 104576584825608357357961242) (lf 8523833403)) (node (node (lf 47830836371463) (lf 12214599734) (lf 47830836371463) (lf 47830836371463)) (lf 101717107974313) (lf 107598678076773038304280612) (lf 3383707)) (node (node (lf 122606352326807) (lf 15772467302) (lf 122606352326807) (lf 122606352326807)) (lf 1614019) (lf 1117024664621465828) (lf 3293515)) (node (lf 127005338443943) (lf 7449731087) (lf 13577312605488510992432) (lf 3441021))) (node (node (node (lf 9731907717) (lf 15302156388) (lf 9731907717) (lf 9731907717)) (lf 7583703081) (lf 14832738461) (lf 141304224653533)) (node (node (lf 118208171532423) (lf 15302418532) (lf 118208171532423) (lf 118208171532423)) (lf 12819325083) (lf 108203214755541699262988326) (lf 3195173)) (node (node (lf 10805829789) (lf 138555109113976) (lf 10805829789) (lf 10805829789)) (lf 56629748359175) (lf 62129722662957) (lf 3473761)) (node (lf 89464347790445215167578120) (lf 53331750395977) (lf 1007733) (lf 98965710602256)))) (node (node (node (node (lf 1335443) (lf 117658213859356) (lf 1335443) (lf 1335443)) (lf 1925293) (lf 14832787653) (lf 8121131061)) (node (node (lf 113811198713999) (lf 117659019165736) (lf 113811198713999) (lf 113811198713999)) (lf 12550856883) (lf 105785658228184424664186910) (lf 141304358756543)) (node (node (lf 981871590655615122) (lf 16643981384) (lf 981871590655615122) (lf 981871590655615122)) (lf 8523341871) (lf 62129454243913) (lf 3424565)) (node (lf 55528894275589) (lf 1679555) (lf 62129856897103) (lf 3342701))) (node (node (node (lf 1105927) (lf 10603790366) (lf 1105927) (lf 1105927)) (lf 11611185293) (lf 122060220809366) (lf 1693419988264583272)) (node (node (lf 10403111059) (lf 125356405981236) (lf 10403111059) (lf 10403111059)) (lf 11437260579116744491030) (lf 6510321697) (lf 3187075)) (node (node (lf 121508719730829) (lf 16107044960) (lf 121508719730829) (lf 121508719730829)) (lf 1144019320927797406) (lf 108807751488355205487591464) (lf 3473729)) (node (lf 1368103) (lf 14832771277) (lf 8855513644349823500462) (lf 3252619))) (node (node (node (lf 13355901063) (lf 12215148598) (lf 13355901063) (lf 13355901063)) (lf 12819226791) (lf 14967070875) (lf 16980598971)) (node (node (lf 10671546515) (lf 15772074038) (lf 10671546515) (lf 10671546515)) (lf 136901614297257) (lf 130307766132901) (lf 3490067)) (node (node (lf 7010483411371519295630) (lf 139653412798566) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 1613893) (lf 1925227) (lf 3539287)) (node (lf 127005875298439) (lf 16040730831) (lf 141303419363565) (lf 3359103))) (node (node (node (lf 756683911430455428) (lf 1925155) (lf 756683911430455428) (lf 756683911430455428)) (lf 132503030849681) (lf 1826911) (lf 1153060609606910172)) (node (node (lf 10805764233) (lf 1925315) (lf 10805764233) (lf 10805764233)) (lf 139100906021021) (lf 131407277777095) (lf 3227943)) (node (lf 1335331) (lf 118211393151111) (lf 68726792429613) (lf 3309923)) (node (lf 101716705222823) (lf 62128917192777) (lf 974931) (lf 9664462864)))) (node (node (node (node (lf 872488965) (lf 15771861020) (lf 872488965) (lf 872488965)) (lf 1532067) (lf 14765670596) (lf 8523817079)) (node (node (lf 82209907429036952849072140) (lf 11275165736) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1387137825643986964) (lf 140202699579599) (lf 1153061709118423230)) (node (node (lf 18143888236565) (lf 125358687682646) (lf 18143888236565) (lf 18143888236565)) (lf 69823216672799) (lf 57731273269289) (lf 3359031)) (node (lf 95119098552453) (lf 1794255) (lf 69826438291535) (lf 3285391))) (node (node (node (lf 1543626759) (lf 126454441230366) (lf 1543626759) (lf 1543626759)) (lf 15906218125) (lf 6510272585) (lf 17181909176)) (node (node (lf 945853788618670227) (lf 131953475846196) (lf 945853788618670227) (lf 945853788618670227)) (lf 11437512784544503480342) (lf 6913040483) (lf 3260675)) (node (node (lf 1302559) (lf 126459138850916) (lf 1302559) (lf 1302559)) (lf 175926021586976) (lf 128108608659625) (lf 3178821)) (node (lf 56628540153895) (lf 13758931085) (lf 62129856946281) (lf 3449251))) (node (node (node (lf 40134925950983) (lf 1597603) (lf 40134925950983) (lf 40134925950983)) (lf 16040452239) (lf 68725718605853) (lf 2072701)) (node (node (lf 12282224791) (lf 139650191573046) (lf 12282224791) (lf 12282224791)) (lf 16711622825) (lf 1044961022799544484) (lf 3293463)) (node (node (lf 8191210140077751713934) (lf 16644923512) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 15369609413) (lf 1007723) (lf 3277145)) (node (lf 8486322024707295297670) (lf 16040845519) (lf 141303419314353) (lf 3473791))) (node (node (node (lf 112710479126669) (lf 16107462768) (lf 112710479126669) (lf 112710479126669)) (lf 132503030800529) (lf 53332690001999) (lf 1153060608667254972)) (node (node (lf 101165808402568) (lf 16644595832) (lf 101165808402568) (lf 101165808402568)) (lf 139100905906333) (lf 131407143297191) (lf 3424553)) (node (lf 811043) (lf 1035945575395639430) (lf 139104396091621) (lf 3457381)) (node (lf 128104984289417) (lf 132505178595473) (lf 1007667) (lf 136349106503696))))) (node (node (node (node (node (lf 1106053) (lf 10940022812) (lf 1106053) (lf 1106053)) (lf 8560118009301034123400) (lf 5839151123) (lf 2056371)) (node (node (lf 43433863667727) (lf 17046683683) (lf 43433863667727) (lf 43433863667727)) (lf 3959857203) (lf 69825498701855) (lf 14093884496544902529086)) (node (node (lf 12349341832) (lf 14362001480) (lf 12349341832) (lf 12349341832)) (lf 4228341815) (lf 1071983720075411622) (lf 3244331)) (node (lf 1351717) (lf 5436416069) (lf 139104127590573) (lf 3457383))) (node (node (node (lf 4630683653) (lf 10603487262) (lf 4630683653) (lf 4630683653)) (lf 7315267629) (lf 6376054807) (lf 8523800663)) (node (node (lf 7674638256168252850312) (lf 139649252048936) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 103915996995749) (lf 1004422578034032798) (lf 141304358969585)) (node (node (lf 51129237020685) (lf 136353804124246) (lf 51129237020685) (lf 51129237020685)) (lf 105015642808479) (lf 66527500738601) (lf 3522871)) (node (lf 99517413499013) (lf 5436448837) (lf 132507192058063) (lf 3441009))) (node (node (node (lf 9597689991) (lf 138549069316126) (lf 9597689991) (lf 9597689991)) (lf 4228243495) (lf 6376104027) (lf 8389615707)) (node (node (lf 30238650327059) (lf 13087719478) (lf 30238650327059) (lf 30238650327059)) (lf 828762948696850582) (lf 59930430971941) (lf 3416479)) (node (node (lf 86441664369572614550798350) (lf 138553766936676) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 581699) (lf 132506789388457) (lf 3162443)) (node (lf 88859811084653856798556166) (lf 7449747535) (lf 62129722695729) (lf 3375485))) (node (node (node (lf 9731907719) (lf 786467) (lf 9731907719) (lf 9731907719)) (lf 3288703017) (lf 16980353243) (lf 14020088513050675347548)) (node (node (lf 118208171532435) (lf 786499) (lf 118208171532435) (lf 118208171532435)) (lf 12819341499) (lf 108203214782563847118798918) (lf 3359007)) (node (node (lf 2214830097) (lf 136355548954736) (lf 2214830097) (lf 2214830097)) (lf 1630279) (lf 1941613) (lf 3318163)) (node (lf 57727649128485) (lf 53331750412361) (lf 9445818464106941382832) (lf 9663963152)))) (node (node (node (node (lf 1204359) (lf 10469531676) (lf 1204359) (lf 1204359)) (lf 1433773) (lf 1728659) (lf 137454121795762)) (node (node (lf 113809185431687) (lf 11274838056) (lf 113809185431687) (lf 113809185431687)) (lf 12282405043) (lf 69825364418591) (lf 141304358985967)) (node (node (lf 10404369013426366930962) (lf 876616) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 4228309023) (lf 57731273498697) (lf 3457327)) (node (lf 55528894308389) (lf 99135754491495030974873608) (lf 9298226494919463764140) (lf 3260777))) (node (node (node (lf 13221601413) (lf 100066161770526) (lf 13221601413) (lf 13221601413)) (lf 12685025453) (lf 118211661586583) (lf 7986667575)) (node (node (lf 1812111379) (lf 12080185396) (lf 1812111379) (lf 1812111379)) (lf 103366241173668) (lf 6510338141) (lf 141304291852528)) (node (node (lf 121508719730843) (lf 15435874400) (lf 121508719730843) (lf 121508719730843)) (lf 1144019321196298414) (lf 62129453998121) (lf 3375425)) (node (lf 6641602578041397330052) (lf 7315497029) (lf 140203773452463) (lf 3359091))) (node (node (node (lf 11208351879) (lf 12080021539) (lf 11208351879) (lf 11208351879)) (lf 91277957943850287122137102) (lf 14967087323) (lf 8255135803)) (node (node (lf 47832447049751) (lf 125356540198966) (lf 47832447049751) (lf 47832447049751)) (lf 12416639157) (lf 107598678058756990325784612) (lf 3178761)) (node (node (lf 122608365609119) (lf 131956831289446) (lf 122608365609119) (lf 122608365609119)) (lf 1630403) (lf 1080992019110461608) (lf 3342667)) (node (lf 100616656707719) (lf 100949364644900102929432590) (lf 13577312605488242360368) (lf 3473789))) (node (node (node (lf 92918464454789) (lf 15435874339) (lf 92918464454789) (lf 92918464454789)) (lf 7583703057) (lf 16980353181) (lf 141304224653501)) (node (node (lf 118209782210711) (lf 15435874371) (lf 118209782210711) (lf 118209782210711)) (lf 12550824091) (lf 108203214782563847118569510) (lf 3227941)) (node (node (lf 10805829777) (lf 139654620758136) (lf 10805829777) (lf 10805829777)) (lf 56630687948871) (lf 68727060930637) (lf 3490145)) (node (lf 10920940888539839889416) (lf 62127843418185) (lf 958563) (lf 13087408144)))) (node (node (node (node (lf 1597587) (lf 10469769244) (lf 1597587) (lf 1597587)) (lf 1433763) (lf 14765670596) (lf 8389566565)) (node (node (lf 113810124955783) (lf 11275075624) (lf 113810124955783) (lf 113810124955783)) (lf 12282388627) (lf 140202699612375) (lf 140203773386943)) (node (node (lf 981886983818403986) (lf 16912449608) (lf 981886983818403986) (lf 981886983818403986)) (lf 8523341855) (lf 62129454243881) (lf 3473717)) (node (lf 88255274378863047984037892) (lf 1794253) (lf 62129856897071) (lf 3162479))) (node (node (node (lf 1006706695) (lf 117658348077086) (lf 1006706695) (lf 1006706695)) (lf 15906218149) (lf 118211594469526) (lf 141303956185273)) (node (node (lf 12013723795) (lf 126455917625396) (lf 12013723795) (lf 12013723795)) (lf 11437512784544503578662) (lf 6510223393) (lf 3195139)) (node (node (lf 990879889489084556) (lf 16643981408) (lf 990879889489084556) (lf 990879889489084556)) (lf 4228259873) (lf 108807751488355205353373736) (lf 3506497)) (node (lf 30239724216359) (lf 15906513101) (lf 9372026984762365821102) (lf 3375481))) (node (node (node (lf 13356032135) (lf 548899) (lf 13356032135) (lf 13356032135)) (lf 11745419407) (lf 14698569883) (lf 17114816731)) (node (node (lf 12282159251) (lf 131953610063926) (lf 12282159251) (lf 12282159251)) (lf 16711622839) (lf 128108474179749) (lf 3178773)) (node (node (lf 8191075032088930599054) (lf 16107044971) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 55530505183301) (lf 893035) (lf 3178841)) (node (lf 6715398561535624495238) (lf 14966972615) (lf 132507192074449) (lf 3383707))) (node (node (node (lf 24740957888517) (lf 1335403) (lf 24740957888517) (lf 24740957888517)) (lf 97318390276241) (lf 53332690034775) (lf 1153060609606910140)) (node (node (lf 12416458903) (lf 16107044931) (lf 12416458903) (lf 12416458903)) (lf 103915996946589) (lf 131407277777063) (lf 3309863)) (node (lf 303139) (lf 127008023044231) (lf 110016382146554406048989228) (lf 3375461)) (node (lf 128104984289447) (lf 53331750363153) (lf 974899) (lf 125353990062096)))) (node (node (node (node (lf 1409359877) (lf 131951865233436) (lf 1409359877) (lf 1409359877)) (lf 1925307) (lf 1802436) (lf 8121147495)) (node (node (lf 82209907429036952849055752) (lf 15771959336) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1387172460461703204) (lf 122609976598687) (lf 1153061708313116862)) (node (node (lf 51129505521691) (lf 126458199326806) (lf 51129505521691) (lf 51129505521691)) (lf 69823216607263) (lf 66528037642341) (lf 3408183)) (node (lf 125905692598437) (lf 1925327) (lf 69826438291503) (lf 3309935))) (node (node (node (lf 2617368583) (lf 10604077086) (lf 2617368583) (lf 2617368583)) (lf 8707709976289488437388) (lf 8120967255) (lf 16712007864)) (node (node (lf 29139004465171) (lf 136351522422836) (lf 29139004465171) (lf 29139004465171)) (lf 105015642841255) (lf 106993846205060452603936802) (lf 3293443)) (node (node (lf 17044242358287) (lf 15301697636) (lf 17044242358287) (lf 17044242358287)) (lf 175926021586976) (lf 136905372803303) (lf 3227973)) (node (lf 56627600613383) (lf 15906611405) (lf 62129856946257) (lf 3473785))) (node (node (node (lf 40134925950981) (lf 589859) (lf 40134925950981) (lf 40134925950981)) (lf 8781505959783715618958) (lf 68725987057741) (lf 14020088513050675347548)) (node (node (lf 14429708439) (lf 589891) (lf 14429708439) (lf 14429708439)) (lf 1116994424628740264) (lf 1062975421309026468) (lf 3162395)) (node (node (lf 1318945) (lf 16912449643) (lf 1318945) (lf 1318945)) (lf 13758931077) (lf 1941739) (lf 3293529)) (node (lf 1384489) (lf 14966972559) (lf 9445818464107210014928) (lf 3506559))) (node (node (node (lf 112710479093893) (lf 16643981347) (lf 112710479093893) (lf 112710479093893)) (lf 1080961229026328744) (lf 69825498701911) (lf 2089087)) (node (node (lf 10738647176) (lf 16912449603) (lf 10738647176) (lf 10738647176)) (lf 851282596235411612) (lf 1071984270166999238) (lf 3457321)) (node (lf 1351843) (lf 4899528773) (lf 132507057823949) (lf 3539301)) (node (lf 6789194545579406164104) (lf 132505178579089) (lf 811059) (lf 138548129792016))))) (node (node (node (node (node (lf 1204357) (lf 92369446043676) (lf 1204357) (lf 1204357)) (lf 8560118009301034107016) (lf 6107586579) (lf 1859795)) (node (node (lf 9961593105863934074886) (lf 17046986878) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 3557187603) (lf 69825364451415) (lf 14093884496544902398014)) (node (node (lf 1269787) (lf 786504) (lf 1269787) (lf 1269787)) (lf 4228341791) (lf 1908841) (lf 3309867)) (node (lf 29140078370853) (lf 4899512329) (lf 130307497500845) (lf 3506535))) (node (node (node (lf 11074084997) (lf 10940039198) (lf 11074084997) (lf 11074084997)) (lf 7315234853) (lf 5839052823) (lf 8523800631)) (node (node (lf 7674638256168252833928) (lf 100067638165556) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 846777897163571364) (lf 1144036915530088606) (lf 141304224751857)) (node (node (lf 10478164982626875818004) (lf 138552827412566) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 140200551833775) (lf 57731139051561) (lf 3359035)) (node (lf 125906229502117) (lf 6241787981) (lf 140203907735759) (lf 3457393))) (node (node (node (lf 10134560903) (lf 139648580960286) (lf 10134560903) (lf 10134560903)) (lf 7449468967) (lf 6376087579) (lf 8389615675)) (node (node (lf 47832446984211) (lf 12214403126) (lf 47832446984211) (lf 47832446984211)) (lf 855785096552431766) (lf 59930162274341) (lf 3514795)) (node (node (lf 86441664369572614550765582) (lf 139653278580836) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 680003) (lf 136904835899561) (lf 3195211)) (node (lf 100617059377319) (lf 7449731143) (lf 62129722499121) (lf 3391869))) (node (node (node (lf 92918464454791) (lf 1335392) (lf 92918464454791) (lf 92918464454791)) (lf 7583703085) (lf 14832853149) (lf 1711436585663037532)) (node (node (lf 118209782145171) (lf 1597536) (lf 118209782145171) (lf 118209782145171)) (lf 12685107355) (lf 108203214782563847118798886) (lf 3522847)) (node (node (lf 6509830173) (lf 138554572243056) (lf 6509830173) (lf 6509830173)) (lf 56630687899719) (lf 68727060930661) (lf 3375457)) (node (lf 10920688686960707141640) (lf 62127843434569) (lf 9445818463007429755056) (lf 10939924496)))) (node (node (node (node (lf 1335431) (lf 13087506460) (lf 1335431) (lf 1335431)) (lf 1417379) (lf 14698602707) (lf 8389599349)) (node (node (lf 96217938927759) (lf 13087604776) (lf 96217938927759) (lf 96217938927759)) (lf 12550840499) (lf 69825364353055) (lf 141304358985919)) (node (node (lf 10404369013426501148690) (lf 1925192) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 8523341879) (lf 57731273498665) (lf 3375413)) (node (lf 55528088969221) (lf 12175328519692063703106) (lf 1957999) (lf 3178861))) (node (node (node (lf 13221798021) (lf 10603749406) (lf 13221798021) (lf 13221798021)) (lf 15906250925) (lf 122609976533143) (lf 2039929)) (node (node (lf 1812127763) (lf 117659824472116) (lf 1812127763) (lf 1812127763)) (lf 103366442524836) (lf 53332690051105) (lf 141304157634800)) (node (node (lf 103914654638221) (lf 876640) (lf 103914654638221) (lf 103914654638221)) (lf 1144019321196298398) (lf 66527500509225) (lf 3408193)) (node (lf 8412490009117514285188) (lf 7315628109) (lf 131407143362735) (lf 3391859))) (node (node (node (lf 13355835527) (lf 12080930868) (lf 13355835527) (lf 13355835527)) (lf 11879702695) (lf 16846135515) (lf 17114833147)) (node (node (lf 47832446984199) (lf 126456051843126) (lf 47832446984199) (lf 47832446984199)) (lf 136901614297269) (lf 128108474425541) (lf 3244303)) (node (node (lf 122606218076303) (lf 136354877866086) (lf 122606218076303) (lf 122606218076303)) (lf 1728707) (lf 1117020816129425576) (lf 3359055)) (node (lf 127005875314855) (lf 14027448519) (lf 13577312604388730732592) (lf 3506557))) (node (node (node (lf 11342520453) (lf 15436374118) (lf 11342520453) (lf 11342520453)) (lf 97318524493969) (lf 139103053652125) (lf 141304224522429)) (node (node (lf 118209782145159) (lf 15436636262) (lf 118209782145159) (lf 118209782145159)) (lf 103916399665309) (lf 108203214782563297027211302) (lf 3309861)) (node (node (lf 10805813393) (lf 139654889193596) (lf 10805813393) (lf 10805813393)) (lf 56630687883271) (lf 68727060930605) (lf 3514795)) (node (lf 10920940892388331929608) (lf 62128917192781) (lf 958515) (lf 9664266256)))) (node (node (node (node (lf 873787397950718084) (lf 125354795368476) (lf 873787397950718084) (lf 873787397950718084)) (lf 1532079) (lf 1802450) (lf 8389566517)) (node (node (lf 927837190414786694) (lf 125355600674856) (lf 927837190414786694) (lf 927837190414786694)) (lf 6863008549520194945170) (lf 122610245099679) (lf 1153061709118554334)) (node (node (lf 981886983952621714) (lf 17046683720) (lf 981886983952621714) (lf 981886983952621714)) (lf 69823216705567) (lf 66527500755017) (lf 3506485)) (node (lf 88255274414894044026257412) (lf 1925325) (lf 69826572574799) (lf 3211631))) (node (node (node (lf 1543577607) (lf 10603986974) (lf 1543577607) (lf 1543577607)) (lf 12684992653) (lf 122060220711062) (lf 17181909224)) (node (node (lf 12013756563) (lf 12080472116) (lf 12013756563) (lf 12013756563)) (lf 11437512784544503578646) (lf 12986944728738600452128) (lf 3227907)) (node (node (lf 990895282853224602) (lf 16912449632) (lf 990895282853224602) (lf 990895282853224602)) (lf 21475344432) (lf 132506789404901) (lf 3522881)) (node (lf 56628003282983) (lf 14832738501) (lf 9372022478413690945710) (lf 3408249))) (node (node (node (lf 1122313) (lf 1597475) (lf 1122313) (lf 1122313)) (lf 16040452263) (lf 1810525) (lf 17114816699)) (node (node (lf 14429642899) (lf 136351656640566) (lf 14429642899) (lf 14429642899)) (lf 12416622761) (lf 1062977070778040516) (lf 3211543)) (node (node (lf 8191210140627843104918) (lf 16108052592) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 55530236715013) (lf 909419) (lf 3211609)) (node (lf 8486322024707362447522) (lf 16040714439) (lf 141303419347177) (lf 3408255))) (node (node (node (lf 86321394720901) (lf 1925283) (lf 86321394720901) (lf 86321394720901)) (lf 132503030833321) (lf 69825498701915) (lf 1153060609606779068)) (node (node (lf 12416376969) (lf 16107724912) (lf 12416376969) (lf 12416376969)) (lf 139100905971885) (lf 128108608413863) (lf 3375401)) (node (lf 319523) (lf 963883583311200390) (lf 110016824881924623630434348) (lf 3391845)) (node (lf 128104447385737) (lf 62127843385361) (lf 1007715) (lf 15771762704)))) (node (node (node (node (lf 2483101701) (lf 136349911810076) (lf 2483101701) (lf 2483101701)) (lf 1053944579064430754) (lf 1761367) (lf 8121147479)) (node (node (lf 7674566190327676371080) (lf 131952670539816) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1387172460461703188) (lf 140202699579551) (lf 1148555359906676926)) (node (node (lf 51129237069845) (lf 14362173526) (lf 51129237069845) (lf 51129237069845)) (lf 105015911309471) (lf 62129454227529) (lf 3424567)) (node (lf 99517145063557) (lf 1925339) (lf 110620845065368920025317422) (lf 3342703))) (node (node (node (lf 4764852231) (lf 15771877406) (lf 4764852231) (lf 4764852231)) (lf 3288719399) (lf 8120885321) (lf 140754200363192)) (node (node (lf 29139004465157) (lf 138550545711156) (lf 29139004465157) (lf 29139004465157)) (lf 105015642742935) (lf 15504023779) (lf 3318163)) (node (node (lf 52228882915351) (lf 15772450916) (lf 52228882915351) (lf 52228882915351)) (lf 21475229728) (lf 132506789404841) (lf 3293509)) (node (lf 56628540203047) (lf 15906480269) (lf 62129856946225) (lf 3539321))) (node (node (node (lf 40134926016521) (lf 1335368) (lf 40134926016521) (lf 40134926016521)) (lf 1450033) (lf 53332555702301) (lf 1711436586065756268)) (node (node (lf 12282159239) (lf 1597512) (lf 12282159239) (lf 12282159239)) (lf 1531963) (lf 1892455) (lf 3244315)) (node (node (lf 2214846493) (lf 16913358972) (lf 2214846493) (lf 2214846493)) (lf 125907840311429) (lf 1958123) (lf 3342681)) (node (lf 26940786663461) (lf 16040714383) (lf 9445818464107210014896) (lf 3539327))) (node (node (node (lf 918828891648401540) (lf 16644333688) (lf 918828891648401540) (lf 918828891648401540)) (lf 1080961229026328720) (lf 53332690001951) (lf 69827243663455)) (node (node (lf 12349341846) (lf 16913031292) (lf 12349341846) (lf 12349341846)) (lf 1135011022429913260) (lf 1071984270166999206) (lf 3522857)) (node (lf 1368227) (lf 40136939708425) (lf 139104396091597) (lf 3359079)) (node (lf 8560118009301034123428) (lf 131955422773452) (lf 111830139851395718072385586) (lf 139647641436176))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x57c4b8c30d0671 0x69417a82ae92e7 0x25d614682c2834b 0x1a1a4bbc19f055d) (w 0x189c18d89798c86 0x17cc2fc868692f7 0x1dde3e487768be7 0xeec03f497d8f46)) (q (w 0x25fe24d843080ff 0xae23a8c7d50ea1 0x1c6a4c0c4eb0bfa 0x12144bd49838faa) (w 0x261e3e487c6930b 0x6d415a49898ed2 0x65410583191317 0x1acc35c86e90e0a))) (q (q (w 0x189c00186b10d6e 0x25e12d80968633 0x2824c6c5910d09 0x2361d08081011a) (w 0x105a4c7c6030d2d 0xb9c08b49918816 0xada4c9c1350272 0x105a4cac6870bf6)) (q (w 0xada4cbc6730c06 0x266e06689998506 0x10ca4cec64f0ce5 0x1f543e9499f81ba) (w 0x1a1c4d1c7c51343 0x190c312848d0cc2 0x34c06c8016934b 0x26a64c387a2934f)))) (q (q (q (w 0x26ae14a82930229 0x13924d6c6a11339 0x1f543da49af8976 0x1f2439749b18fa6) (w 0x26d63e187469367 0x26de3e987d50ecd 0x1eb636587ad0bfd 0x26e616b82d91141)) (q (w 0x1c4a4ddc6a10c6d 0x127c21947138f76 0x22bc41588c10812 0x26fe4c1870e937b) (w 0xb0a4e0c329058d 0x1b2c38749c38652 0x1db63b7876c938b 0x26cc38849c78e6a))) (q (q (w 0x272e3b684b69393 0xb8408749cd8fba 0xb6c45e410f8892 0x19d2170c9b91112) (w 0x24fc10f44498c9e 0x26e60be81990342 0x1cb24e7c30f0d0d 0x260c39649d18faa)) (q (w 0xcf44eac2b513a7 0x276636b80d093af 0xa6a4edc71b0569 0x1e8214dc2a30bde) (w 0x27763bf82a38faa 0xcf235fc6bf0db5 0x1b1c37146db93a6 0x1c1c3b2874a8d8f))))) (q (q (q (q (w 0xaa2371c20b071e 0x1b0c38449df8522 0x102420b47098416 0x278e2fe84cc93c3) (w 0x267a4f2c62512d9 0x26dc4bd499f893e 0x5ac07e49b7896e 0x27a6236841693cf)) (q (w 0x27ae233846b0741 0x87a4e3c9c70679 0x1f2438849ed8456 0x21fc47d801693df) (w 0xb4416d88d691f7 0x224416d891293e3 0xc86190821e93e7 0xcf44e8c9d10fa5))) (q (q (w 0x27de4e4833e93eb 0x20da4fcc60b0869 0x1eec3dc49fb82d6 0x18cc4ffc73113fb) (w 0x1dfa501c33d1403 0x281e3ba8a058faa 0xb12504c6490d0d 0x281c2754a0b8c16)) (q (w 0x1c1e383820a940f 0x283644a82db1269 0x1772151c2a30fa5 0xedc1d04a0f8772) (w 0x35c00b4a11889a 0x20c400b4a1381c2 0x38406b8831904e 0x269c41a4a1581ba)))) (q (q (q (w 0x269e50a886311c6 0x5fc0c082c510a5 0x28664e98338942f 0x105a50dc7130f95) (w 0x1eec3e549eb93d6 0x286e50d8660943b 0x11843304a1f8536 0x288e13487f09443)) (q (w 0xc3c49186a51251 0x289619f833904d6 0xc3c313826b13ad 0x1a8435389291246) (w 0x289e3d185ce93af 0x1b141f9826b0ace 0xa742f087111246 0x130c490865b0b1a))) (q (q (w 0x28a60c685270c32 0x20d405280f702b1 0x5740b481630fe2 0x1a9432189289457) (w 0x13642b2858b0cbe 0x1c443e3829d030a 0x289448d872f0d8a 0x275c49386171452)) (q (w 0x834129824f1456 0x23240ea88af0506 0xb6c16a82d91126 0xf3c1ea863d0c6e) (w 0x24841bb839107b2 0x6cc0bf834d120a 0x115c4f049d780aa 0x28a622b8660944b)))))) (q (q (q (q (q (w 0x11c2515c3610831 0x105c4f5835d089e 0x102421949eb8832 0xa5c4f5860c945b) (w 0x284e06b89eb9426 0xac41a684090866 0x284420b4a2f85b2 0x268c32f4a118832)) (q (w 0x28bc2158a109463 0x10ae10c8217069a 0xc344b989d30565 0x28ce4c187c4945f) (w 0xd3406b842d13d5 0x2844219442d8562 0x180c34f49eb8812 0x1982508c49f133e))) (q (q (w 0x1f1419c8a358966 0xad438d87d50e5a 0x28de321830f0c4e 0x189c3308a330569) (w 0x752519c643061e 0x1540bf82b10856 0xb64453442b83ba 0x85c5094a3985aa)) (q (w 0xb5446981d513d6 0xa640ee840902fe 0x1541a6842b1472 0xa5c334860c8857) (w 0x10244f580d7082e 0x28ee39683369427 0x75410b82191425 0x7740bf82d505b2)))) (q (q (q (w 0x10ae02a834d0856 0x18f251ec30f0569 0x13e44eb83710856 0xad2215c4f709f6) (w 0x28fe313830f1432 0x85c4f58a130859 0xb6c44581d5113a 0xd3431e82d505b2)) (q (w 0x275c1b8805502fe 0x10ac27b84fb09f2 0x10b64d987c68857 0x10ac31b49b38672) (w 0x1f2437c442b89ee 0xa740f489d78e22 0x27ae0c6826b0a42 0x1cc2509c0c30201))) (q (q (w 0x128a520c6fb0f76 0x5640a983d508a6 0x183433484168947 0x10a436487528cd3) (w 0x19a415c84010e4a 0x128c06180d3052e 0xd940b184b11066 0x107c27c81b302fe)) (q (w 0xc3c48b46698876 0x128c4234a43867a 0xae4186830f0186 0x1cb4365871b056a) (w 0x107c0d986691486 0x275452144a38876 0x128c48b815d061e 0x128e21d81b30d56))))) (q (q (q (q (w 0x136426b83610359 0x162c30b89eb1212 0x128a334c5b9122a 0x13e40d986690d42) (w 0xe4412a821705b2 0x231c20f834d06ee 0x754106821904a6 0x18dc02a817f05b6)) (q (w 0x18f416a842b0876 0x128e13585b909ee 0x2454334c617146d 0xa0c35286a7122e) (w 0x2754251891093ab 0x231c31681b30506 0x18bc31b82d513e6 0x10ac21d84f70c7a))) (q (q (w 0x10ac21d82d9115a 0xa72215c4f70c7a 0x185c23084a39436 0xe3c4da879693ab) (w 0x45c09b49f38b3e 0x58c18a833c826f 0x1d063dd87409437 0x1c7a51bc64f0d2d)) (q (w 0xad438fc7d90f76 0x1ecc35b4a438d0e 0x162a522c0030e0a 0x291e26b84db046a) (w 0x106a524c2f7043d 0xaac157860b0cde 0x1bee3dd86fa9497 0x2922526c4570835)))) (q (q (q (w 0x1f1c3304a4985e2 0xd845234a4f8d8a 0x294e141829c94a3 0xaaa52ac5f70995) (w 0x1b2c4ed4a57851a 0x276e3138a3c8d97 0xad252cc5fd0569 0x29763138a5b8506)) (q (w 0xbce17982fb043d 0x5640aa82eb0659 0x1b0636186c094bf 0x87a361c2910175) (w 0xaac154831f0462 0x7a2530c28d12ea 0x29962908a63831a 0x290a52ec30f14b9))) (q (q (w 0x19443064a67861e 0x121418d8a4294d3 0x1332535c6430c4e 0x1982536c18d0a4e) (w 0x26cc3304a6f8f8a 0x29ce4e4833894e3 0x8bc2ee4a75853e 0x18b44cd4a778bca)) (q (w 0x177453b858c9337 0x29de32b821e8b1b 0xcfc53cc42d0cbd 0x9ac0f74a7b8c2e) (w 0x29fe2b7865e94fb 0x29ee135856714f5 0xa540c283147d 0x244235bc6b90d6e))))))) (q (q (q (q (q (q (w 0x6b235cc9090ace 0xeb432e4a83805e 0x2a1e14682a6950b 0x1bfa544c3f50fd5) (w 0x1b2439246ff8d92 0x1c62545c2b50e4b 0x291410547198d92 0x2a360d38a86948b)) (q (w 0x82a52bc2cf14ad 0x17dc26447058e0a 0x2a462938940951f 0x87a3a4c749071d) (w 0x199a549c2f505de 0x1ea43d34a95885a 0x251a54bc76b0f4f 0x259a54cc9450d42))) (q (q (w 0x25a254dc6a10d4a 0x2a6e54d896f0d4e 0x1be2532c26b14c9 0x1b243d54a9d8eee) (w 0xaa2364c7370b9e 0x2dc14b4a9f8462 0xfcc1fc87ee9543 0x2a961678a869547)) (q (w 0x1362553c2cf12e9 0x17ec34345858b0a 0xa51eca3d1553 0xcfa358c6b30d62) (w 0x1ea437e46b38e5e 0x29de2b18a769557 0x2ab6316830d0575 0xaca557c64f0d31)))) (q (q (q (w 0xae2159c2bb0bea 0x115c20b42bb8506 0xedc23283a09563 0xddc2048419082e) (w 0xd8426d4ab3869a 0xc3c2f78a70956b 0x197a55bc643147e 0xca434f4ab98c2e)) (q (w 0x63429381ec9577 0x2afe50c8a5a957b 0x1982560c34d06ed 0x2b1614f8ac38bf6) (w 0x1b1636287110f8e 0x107236ec7c10db9 0xa543064ac786c2 0x159c3334ac9881a))) (q (q (w 0x1c5c5624acb8c2a 0x27a562c6170f9e 0x189c5334acd80d6 0x2b3e3ea86f694cf) (w 0x5bc3f84ad18e36 0x2b5616d88a295a7 0x3fa56bc15d0209 0xc3452d4ad982ba)) (q (w 0x2b76539829c95b7 0x197256fc3150d0d 0xb6c31e4ae18ace 0xe3c4da876295c7) (w 0x1de03b8acc936b 0xcea17fc2e705fd 0x9a419f4ae584da 0x197c3d487cc95cf))))) (q (q (q (q (w 0x27ac53285fb0dfa 0x18f237ec5670c2e 0x8c41804a6585b2 0x11f432189ce95d3) (w 0x274c1594aeb8c4a 0x13dc31b4aed867a 0x2bc6167863895df 0x162c5238a8309b1)) (q (w 0x2bce21589389507 0x132457ac3530839 0x18f257bc5f708ae 0x2bee27b8af985aa) (w 0x61432f856509b1 0x1f1c52d829d0be2 0x1f543e4871b0e22 0xc3419b872d0e5e))) (q (q (w 0xe441bb8a11106e 0x1bf4141892b1506 0x5fc0d988b10c2e 0x24dc4988055069a) (w 0x2994499826b03ba 0x232c0ea820d04a6 0x13dc02a817f15f6 0x77435084fb09f2)) (q (w 0x2bbc579842b0d4a 0x13e6204841886ef 0x18bc37eca0d0c79 0xdde1bb842b09ee) (w 0x1c6c388c7d50ee9 0x1f1e2468ade8e37 0x284616a80db0585 0x177a541c5fd0995)))) (q (q (q (w 0xa9a56fc5e5076a 0x8bc33a86050456 0x2bbe2c88682845f 0x42e084810b0dc5) (w 0x1732388c7110fa5 0x1eec3ec4af38546 0x834108833095f7 0x14e425f850095fb)) (q (w 0x2c062d6821e95ff 0x197c581ca1d0ef1 0x2c1e14682a8960b 0x2c2607384110869) (w 0x2c2e02980550589 0x1b8a586c3d70b69 0x762587c59b0b3a 0x182c50582c304a6))) (q (q (w 0x41401382aa9623 0x2c564be85ca9627 0x1de258bc5f709c9 0x27143e947798f76) (w 0x271657d87828fa7 0x285a3c2c7a90f09 0x2b3c3bf4afb81c6 0x2b3e2b3865e8eff)) (q (w 0xb12332cb030cc9 0x1dea58cc43509ee 0x14e431e477b8f52 0xaa41728ae89637) (w 0x7441604ae98556 0x1ee650e87b883a3 0xaba50ec3530999 0x14644854b1d804e)))))) (q (q (q (q (q (w 0x9444f64b1f8a5e 0x2c86025850093db 0x2c8e32e89a90b9d 0xaaa592c6010d31) (w 0x1b040014b278c12 0x12fc29b85008d83 0x74e0e982c49653 0x2cae46a80cd1081)) (q (w 0xcc2596c6250f8d 0xc544d2433185ca 0xc861938320934b 0xaaa597c2170601) (w 0x163c34c4b318356 0x1a6412b82c09667 0xb1259ac64f064e 0x2cde146897504a6))) (q (q (w 0x164419d89d10d15 0x2cee25d84e69673 0xcc64ba8b370661 0x3c254fca9f0555) (w 0xb1a59ec007000a 0x172a59fc1b30606 0x9a43fc4b418b22 0x1ce439b4b4384d6)) (q (w 0x173a5a2c33b0e6f 0xc844ba4b4787ee 0xd9c25d84ea92eb 0x2cdc53083309693) (w 0x2d22530c28d0552 0x190c3304b378c52 0xa3459a8a489693 0x13b44e2868a966b)))) (q (q (q (w 0x2d2e31283670b22 0x2bea3c1c7bb0f05 0xd4c01847bb8562 0x2d3625f84fc95f7) (w 0x1b9a5a7c0290831 0x28c44bc46e78e72 0x2d4606d80fe9463 0x1a125a9c4d10ce5)) (q (w 0x187c4f24b558c86 0x1f1e32187c68c3f 0x2796297852b1221 0x2d5e14680db1385) (w 0x29dc10f83230d35 0xac11981ae94ef 0x25e1ef80968057 0xaa03fc02d00fd))) (q (q (w 0x5fc0eb402b82fa 0xa5e0c0829683af 0x16da32cc5630cb1 0x157c2d845b78abe) (w 0x16ce2af85b28b63 0x13021bcc34d06f1 0xd2c1b144c186a2 0x7560bf81d486c7)) (q (w 0x7620edc17f03b5 0xd341bd41d982fe 0x16d62af85b486f7 0x162a2c4c55d0b11) (w 0x5f40d7458b8aba 0x6b60be81ac835f 0x2a820d8c17d0361 0xb345ab4aa185da))))) (q (q (q (q (w 0x27b60be89ec96af 0x15e2586c55f1619 0x15542bb45798aaa 0x15d62aa85748aef) (w 0x7120e1c1770385 0x155c2d041c582ee 0xd661a183588b43 0x12f22cfc5570b3d)) (q (w 0x5d40ca44bd8ab2 0x65e0ba8196832b 0x1da583c2cf160d 0x143459b407782de) (w 0x2d66311898c966f 0x273a5adc61b0d0d 0x186453649cf8c4e 0x2ab60668aac94db))) (q (q (w 0x8ba3e3c6250f8d 0x189c521422f85ee 0x2ce63118b389487 0x2c3a5a5c5131695) (w 0x440464b0f8aae 0xc660ba8318811b 0xa35ec6bd0005 0x1aec00146b58d6a)) (q (w 0x2c636980b08007 0x82a35dc7010415 0x1c2c114420b8e06 0x936386824c8453) (w 0xb8a369c72705c5 0x1cac17147018e52 0x1c0e3a2838e85c7 0xe3a385c747071d)))) (q (q (q (w 0x1d341c7470d8e96 0xf363a783cc871f 0x12f2225c7610895 0x1ebc2ff44bd8ee6) (w 0x17fe3d885fe8e4f 0x1b4a372c7d50dc9 0x1f541e646d38faa 0x112e3ea844a879b)) (q (w 0x1c9a380c7c90e01 0x1ea436847278f92 0x8a63d482288da3 0x2c2126c7a90499) (w 0x1ce417140b18ede 0x1ca63e0879485c7 0x1c0a35dc7c10d75 0x1f0c37547038f82))) (q (q (w 0x1ad63e186b48dd7 0x1c2a105c7c30415 0x1ecc376470b8f86 0x1bce3d986f28ddb) (w 0x1d62395c7b30e79 0x1e6c3c647398f66 0xe3cd80028e7b 0x1cfa370c7650dc1)) (q (w 0x1d943ae473f8eca 0x1af63b286bc8e8b 0x5a386c7650e19 0xe6400b474791e6) (w 0xd3e1a780168733 0x5a1a5c34b002d 0xd0400b474b90ae 0xd361a680168683)))))))) (q (q (q (q (q (q (q (w 0x5a1a8c351002d 0x223c00b43938726 0x1d3e47580168e9b 0x5a3acc8df002d) (w 0x240c00b475d91fe 0x1d9647b80168ec3 0x5a3b7c8e3002d 0x23bc00b4773918a)) (q (w 0x1e5647380168f1b 0x5a3cdc8ab002d 0x203c00b47a98fda 0x5600a83a0802f) (w 0xe823d7c85b0741 0x441d0400b8016 0xe8643b87ae8023 0x13023a3c8770e8d))) (q (q (w 0x60455044c18306 0x1d2e0b9874a8f5f 0xd421a0c8590681 0x5ec25e43518306) (w 0x1d36425874c897b 0x1d623a7c86b0e9d 0x220c3ae475990be 0x1d8644387608ebb)) (q (w 0x1dba3b2c87b0ec9 0x214c3b9476f90c6 0x1e36437878c8ee7 0x1e6a3cac8670f29) (w 0x1f9c3d4479b909e 0x5e40280168f53 0x2323d8c61913d5 0x159426e408d800a)))) (q (q (q (w 0x106422b86070cce 0x1b6c4cd47b3883a 0x278c14e46db861a 0x149448447c1831a) (w 0xa1452247c38a5e 0xa7c0c587c9850e 0x9c0d747d58536 0x1f023f3c2ab153e)) (q (w 0x1fb630c89ef0eee 0x2c008801511f5 0x1ddc265480f92b6 0x29ec19f85f70e5e) (w 0x148430c818d0ace 0x37c06a834a90af 0x37c06a88fa90b7 0x1de4541829c90ef))) (q (q (w 0x197c3e887cb0e32 0x185c0c685210ace 0xc3406682b6911f 0x231630a8ace9157) (w 0x237e2c482390ced 0x2312471c3b90c06 0xc0415448e7930e 0x23ae3028657153e)) (q (w 0x23be0d082910555 0xce2479c3210585 0xc5447bc63313fe 0x9b42b38b4691ff) (w 0x1a6c12c832a9207 0x236a4f1c64f146e 0x280a4f5c315061a 0x28044b94a0384da))))) (q (q (q (q (w 0x29ee0cf82aa9403 0x14a44844a83851a 0x237c3394aa18a3a 0x183c308894491bf) (w 0x2d1e206834a959f 0x2d76419830d118d 0x261c3338af71189 0x240c2b387a30eee)) (q (w 0x1dec2654af78c2a 0x223c14e85f70e2a 0x159c0c686190a42 0x19ee236867a96bf) (w 0x215a5b0c9f70539 0x17ec5af485784d6 0x192c4e7488f911e 0x2d8e39d835896bf))) (q (q (w 0x132c2648703031e 0x191422e83f307d2 0x231433385cf0bee 0x1ccc3bb89870f4e) (w 0x1854290833f0e5e 0x4e25b2c26b0ace 0x19725b3c2af0056 0x1ddc4c384cb0bee)) (q (w 0x8d42c44b698c2a 0x6dc0de8a4496d7 0x2dbe327869a96db 0xe3a23bc4771411) (w 0x17225b8c3e907de 0x6ec59d4b738ad2 0x2dde135833e96eb 0x2de60bb817503d1)))) (q (q (q (w 0x2dee20880e50175 0x250a5bec28b056d 0x2dba5bfc52b0a42 0x2e0e41c8b81893e) (w 0xd8a5c2c495101d 0x6ec2754b87805e 0xc6c242868a9713 0x11cc06189949717)) (q (w 0x2e363138431086a 0x203a5c7c3bd0ced 0x10cc5c8c49d092e 0x2e562fd82b49727) (w 0x1d825cbc1b90571 0x2e664b1800b0022 0x2e6e25d859109c9 0x29a5cec3170d0d))) (q (q (w 0x132c434407980f2 0x50a053c17502f6 0x26844ca4b9f8dce 0x1dc43b38725132b) (w 0x23f42b384c89743 0x2e8e1a1834911d2 0x15542ad865f12b9 0x2e9e32188c4974b)) (q (w 0x19825d4c49d086d 0x90c3424bab8c8e 0x1e3c2bb42418482 0x28da2bbc5550e06) (w 0x15642654bad8d46 0x2ec62fe84ea975f 0x2cea5d9c04309d5 0x2eca5dac243047e)))))) (q (q (q (q (q (w 0xe941ac4bb38082 0x2ee618182b4976f 0x1a0a5ddc4bb0991 0x106a5dec55b0aae) (w 0x15545d7441b8812 0x2efe2b9865e975f 0xd2a5e0ca8f0cbd 0xc1c19c4bc3805e)) (q (w 0x2f1601181ec860f 0x2c00a80110e9d 0x1a7c2d186ae978f 0xc0c3434bc98d36) (w 0x2f0e0be8bc29797 0x10da5e6c0ed0591 0x1a7a5e7c36508e6 0x192c3424bd18c82))) (q (q (w 0x10641db847097a7 0x2441fd80a297ab 0x1f8423687fc8123 0x1c343c8857497af) (w 0x1e7e3cf859e97b3 0x2f6e13082650e0d 0x5400580110edd 0x188c2cf4bdd9242)) (q (w 0x7ba5efc6870d12 0x1a7a5f0c33d1482 0x1cdc19c4be38c02 0xc243258bde97cb) (w 0x2f7e38586e30f2e 0x1a225f3c7310671 0x2744344c68b0be2 0x194c33c468b867a)))) (q (q (q (w 0x2fa64e286888ca7 0x2dd24cac9831329 0x1dfc0f74beb8c56 0x2fb61b885048eff) (w 0x6ec2668a9d03d9 0x26843434bef8976 0x2fce58184c897e3 0x143c5ba83c709d5)) (q (w 0xf1e0dd862b0976 0x30c5bac365086d 0x10641db836297eb 0x2fe60038bf7882e) (w 0xc3c4d9c9b31691 0x2114242896e97f7 0x29242c0867497fb 0x1a9431d4bff843e))) (q (q (w 0xcc61988b069803 0xedc601c00b06c5 0x13fa602c4170832 0x1a942d186970c02) (w 0x180427e4c078a7a 0x301c2d1842b0d2e 0x1e22603c6a50a7a 0x11845384c098e4a)) (q (w 0x29e653c833894e3 0x2e62365c6cb0ded 0x1a125ccc963002a 0x268451e4c0b8c4e) (w 0x245c24f8832947b 0x303e29e8636981b 0x1a9431b4c118d4a 0x240424f882e9827))))) (q (q (q (q (w 0x6ec3bf84ea982b 0x1dfe28784bb0c56 0x2a4260bc6a10891 0x1a845b74a918a5a) (w 0x306e2b385ce9833 0xffa60ec3d70d3d 0x1a5c4b14c1f879e 0x5f41534c218ac6)) (q (w 0x157c6104c238302 0x10e430385009843 0x309e1ba8434984b 0xada614c62b1711) (w 0x2652615c72d1306 0x2a5c25b49958c4e 0x12144ca4a978b9e 0x189c5d04c2d861a))) (q (q (w 0x15bc54a833e9743 0x26561878994952b 0x140427e825703a9 0x13062b084c083ab) (w 0xc3c4ca872d0679 0x30c60dd8aec985f 0x6ec5f04c33861a 0x30de12c85b2986b)) (q (w 0x19625c7cb8f182d 0x10441a74659889e 0x15fc234899c9873 0xb3c59a8b068aff) (w 0x30ee54982a8960f 0x2c1a61ec6ab0c75 0xc543454b078d42 0x1a7a620c485187f)))) (q (q (q (w 0x6fc15a4c438656 0xae2622c62b0616 0x12542184c478382 0xdde1bb84fe9893) (w 0xde2625c67d09fa 0x313e2798c4d87ae 0x14c1ea842f1581 0xcbc10b833298a3)) (q (w 0xcce2bd8672865f 0x1a5a629c4d111bd 0x12c1bc4c55989e 0x2c860248b2098af) (w 0x12da62cc3f50fd1 0x1240804c5b9312 0x2fcc3334c5d858a 0x10ca5f9c6190ace))) (q (q (w 0x293c3eb4c5f81c6 0x11844bc8a4f8c86 0x318e035810498c3 0x18ea632c53d0c79) (w 0x282c21a4c678d4e 0x1a9431f4c6981c6 0x31b61fc85ce98d7 0x10cc637c3d506f1)) (q (w 0x31ce2088c71886a 0x1940b680d90205 0x31de2c8868898eb 0x6ba63cc315090a) (w 0x40263dc02f09aa 0x31f607084350096 0x199a63fc0e10201 0x11c0824b039606))))))) (q (q (q (q (q (q (w 0x2a7c0d74c8181fe 0x27742764c838556 0x13f421584fe93bb 0x321e2a18638990b) (w 0x12fc26b4c898d4a 0x18944bc4c8b8a72 0x323e2048434991b 0x324631d866f13c1)) (q (w 0x3212643c6a7190d 0x2264649c539097e 0x2bba64bc591192b 0x163c64b4aef8c46) (w 0x326615185c8992f 0x2a3264dc9c50d09 0x3bc64742f585ea 0x12ec28484ca951b))) (q (q (w 0x5dc0bc82b4993b 0x328625f860c993f 0x2f0a651c54106f1 0x329615782a90522) (w 0x11462288455082d 0x2384653c43b11b9 0x239422088dc9953 0x1d4e5cf87529957)) (q (w 0x29ba5cfc409133d 0xd241a382830f5a 0xd143a9842894df 0x2c1a04753868e) (w 0x8d40d64cad802a 0x32c6088880c995f 0x2e261a483451711 0xaa40d582910681)))) (q (q (q (w 0x11b433c4cb3855e 0x32c6658882e996b 0x29dc5c784a10015 0x44c108821705ce) (w 0x1a844788859022a 0x11fc3a941138c9e 0x27846544753819a 0xb6c0804a7788da)) (q (w 0x29b4061888d196f 0x1cbc4c18777056e 0x22a414183390e5a 0x2f0c47488dd055a) (w 0xd241a183610052 0x10246544cb98682 0xc3c65c84191977 0x59c17389010c4e))) (q (q (w 0x29dc40681150226 0xaa2089c34111ca 0x44c4614a7785b2 0x44e65588f908a2) (w 0x41265cc2d90c75 0xbe409582d9163a 0x32cc4bb8b66963b 0xbe458e82d902d6)) (q (w 0x1ebc1768117022a 0x32ac47c84510226 0x1c643be41138682 0x10cc1ea8434822f) (w 0x2e4478801505db 0x11a44f047af8166 0x32c23d7c7af12ef 0x239258ec16302ce))))) (q (q (q (q (w 0x18b43a94b67994e 0x329e5b388e08ea7 0x29dc45447af8f5e 0x10d41ea84a89963) (w 0x2f965f287de9967 0x1ebc0894cbd8d0e 0xedc20c411388a2 0x10245ea89e08f5f)) (q (w 0x1ebe3d78416997f 0x32a25eacbd5082d 0xa72654c8e5197e 0xa0c0c68a6d022e) (w 0xb6c16c888d1152 0x23a446e81050c2a 0x106409583610052 0xd241a18cbb082e))) (q (q (w 0x23e408988fd1186 0x44c65483411956 0x25fa08bc8e508a2 0x126c219412b86e2) (w 0x1d4c48088e11977 0x185c58e830d1366 0x105c22b80b3020e 0x4b400a8cb10172)) (q (w 0x44441784170f5e 0x32a408b80b9016e 0x23e422888c311e2 0x239408988fd1956) (w 0x18ac28d8b888167 0x4466158338816f 0x2b6a089c2690679 0xb6444688a90376)))) (q (q (q (w 0x2b6a08bc62b05b6 0x1392096c30d1432 0x190c4e747538b1e 0x2d644e284e4963b) (w 0x2e261a483450b22 0x2e8a654c737066d 0x18da5d1c8e90c2a 0x141c31e4cb18a72)) (q (w 0x10c40298432997f 0x330e29c88ec9983 0x114c1b987af0021 0x3842048cc1086a) (w 0xa72059c0b311e2 0x58c19e43738e32 0x10246604453861a 0x2e2628a8b88998b))) (q (q (w 0x16441878be909c9 0x1a9c35088f51202 0x1362663c349068a 0x14421a4cc98af6) (w 0x13244be85c89997 0x9ac1f98a2692fb 0x132444688dd0eee 0xd241a185070a82)) (q (w 0x22a2513c6150ace 0xb6c532888d111e 0x333e2c381ac999b 0x329a513ca2711d1) (w 0xc3c15b40b38166 0xb6c31d4ca78506 0x334e2a4863699a3 0x30de34b8c370d35)))))) (q (q (q (q (q (w 0x17ec3c4872513b5 0xd142c88b8909de 0x13be18781bb0692 0x2e263528aeb1201) (w 0x33561418617053d 0xaa266bc1850f65 0x106420e860b0cde 0x336e20489e899b3)) (q (w 0x330266ec5a70d39 0x1ed43194cdf8c06 0xa4420880ba99c3 0x103420b40bb81ae) (w 0x23c40088cac99c7 0x339611d858a995b 0x29ba673c30f066d 0x32e44544a6f8c86))) (q (q (w 0x30be1358c2e99d3 0x14f446e80b711d9 0x330e66188e899d7 0x1732676c62b09dd) (w 0x33a2677c26d07ee 0x103c6604ce994da 0x33ce2a0863c99e3 0x330a5d1cba311f9)) (q (w 0x223445480b714da 0xd0c31d82db05b2 0x1e143bd88c30692 0x13bc60a4cc391ba) (w 0x18ec2048433022e 0xae4061843b11c2 0x330c390862b0376 0x22a414188e511ba)))) (q (q (q (w 0xa72277c8c31972 0x23a460ac18d0c32 0xa0c27788ed0a72 0x1c544618cb91152) (w 0x334444644ef9986 0x10ec47044ef89de 0x13be27786369987 0x2aca67ac26b0b99)) (q (w 0x26845c6837106ea 0x59c19c872d1306 0x23944788cdb101a 0xc3c5b388e10812) (w 0x230c27786a11202 0x10cc06182b6901b 0x331c3c484730e4a 0x10241a285091736))) (q (q (w 0x1a84480830f0c4e 0x23a42a38ae29567 0x23b4676888d1566 0x13bc3508901101a) (w 0x2d9c47088c30506 0x18f42a3888c901b 0x260c5028117016e 0x58c18683390e5a)) (q (w 0x239446e8b9f105e 0x1aac4618b6711c2 0x2de27785b9101a 0x23a42848a2517e5) (w 0x23841a48343016e 0x2de40688fd16ce 0x45e31e8b1b144d 0x289e08b86351999))))) (q (q (q (q (w 0x2d41a087af14a1 0x1a342198cc11942 0x23a425f8c930d22 0x1aac08b8635144e) (w 0x203447e80b711da 0x16e447288f10812 0x2de5b388e109de 0x2e8c2b386151605)) (q (w 0x14652866f11fa 0xb6422b83b706c6 0x147c20484170832 0x238427788e911ba) (w 0x45e05b88a916ce 0x2ec1b08c7d0681 0x2cc204841905b2 0x2dc4548b6711c2))) (q (q (w 0x189c53740b3822e 0x33a205bc6a51202 0x230c67587810eee 0x1524446834911ba) (w 0x2cc47a854311d2 0x37451641178686 0x2e24239882f11c2 0x23f44808b1d130a)) (q (w 0x1f6c08b86a70d4a 0x15244468ceb0f0a 0x2cc47a88e51186 0x185c51280b6822f) (w 0x45c4618a651152 0x2cc47a86a711fa 0x18dc46e88e51986 0x7742a740b3822e)))) (q (q (q (w 0x45e0b38338816f 0x2ce0598cab11f1 0xae21a0c3790861 0x58c19c43438186) (w 0x1a3618182c889df 0x28b2406c40f0865 0x32bc26b482f81c6 0x3172446c60709b6)) (q (w 0x6cc27548a981be 0x23a6350863a9187 0xcc421b814d0205 0x7643528b0b0092) (w 0x94c15e80e30a9a 0x23b613481f084a7 0x31a247ac0290201 0x12a247ec0490096))) (q (q (w 0x11346564a27872a 0x10d41ea89e10f5e 0x238407184090866 0x2cc47288dd0876) (w 0x2ace2a4863c94df 0x10dc21983751871 0xc140558a4496cf 0x291615a8c450572)) (q (w 0xe3a5c4c54315f1 0x6b25c6c3af088a 0x135c1188ba3805e 0x91c0e14c3989b2) (w 0x1f8a62ec4e509d6 0xada63ec16902c6 0x194a655c5ef0bd2 0x452179c21f05e6))))))))) (q (q (q (q (q (q (q (q (w 0x14a44a642eb85d6 0xc8455746538a2e 0x8e4172821e995b 0x2e32657c6770ce6) (w 0xa7c32f80230d82 0xa7a5c6c29d0cc2 0x103c62447c98f92 0x330e06c89e69893)) (q (w 0x28820aac2eb02a9 0x2e5c0ca42eb8c86 0x1c1435e86ed019e 0x89c33346ed8e0e) (w 0x96c1ef85b29443 0x27bc510829c84b7 0x2b445bc4a21930e 0x5e414e4cc793b6))) (q (q (w 0x37407f4ccd82ea 0x2094535885099d3 0x5e40bb80dd01c6 0x21cc0b98a6099d7) (w 0x185c5398ccc99db 0x214416a8ced109a 0x5dc0b1831514d6 0x200a535c67d02f2)) (q (w 0x33b40b5884d13aa 0x5d40bc82d501fe 0x11f4516886093ab 0x21441878a4308e6) (w 0x19f40bc817713aa 0x275653588250c86 0x3f2535c26b198d 0xcf402b8a7382ba)))) (q (q (q (w 0x260c555872d03ce 0x9ac4ed830f0e42 0xb6c16a884910a2 0x331e0ba817902ee) (w 0x2172676c737067d 0x1c44244cf78876 0x33e6136826b0fca 0x1a40378c730e95)) (q (w 0x1ccc19f4cfb8a82 0x33ec42481e71556 0x5d40bb863d19f7 0x33e402b80ff02ba) (w 0x2182663ccc70202 0x21e46638cfd99ee 0x27564ea88810d4e 0x21824fbc9f71999))) (q (q (w 0x57431e8cf719f6 0x15c0ba817701fe 0x275c6664cc799f2 0x2134424861703ce) (w 0x5d40bb82d905b6 0x21e402b8cf9198e 0x221435088810d4a 0x185c4fb4cc793aa)) (q (w 0x4040ae82d9109a 0x32dc42449f781fa 0x220466389f704d6 0x221435286a110f2) (w 0x21424eac86513aa 0x27de41280db14ce 0x1c844248aab03cd 0x1d2c31682b900de))))) (q (q (q (q (w 0x374069885110c2 0x5d40bc817701b6 0x79e02380570186 0xc340378be11091) (w 0x38c06b88510e96 0x18f42838cf710c2 0x15c0bb886502c6 0x79c412804701ee)) (q (w 0xc545f28b2c81ef 0x33ac430864302c6 0x33ac430847d13ee 0x220443288850c86) (w 0x33e443c86a70d4a 0x3de0bc817701ee 0x21920f3c6171999 0x299e43089f799ee))) (q (q (w 0x58c6174b2d81ba 0x22144328879090a 0x79c44086a10d4e 0xc34159871d13de) (w 0xb6c16a884910a2 0x28641594c2f82ee 0x5dc663c30d196f 0x2d2c4364ccd82ba)) (q (w 0x33ae0bb854110ba 0x9ac19e8a4116f1 0x121418a8ceb1092 0x221443288790a0e) (w 0x33ae35086a70c7a 0x118433385c7096d 0x9b43f2816f1006 0x1a94432887908fe)))) (q (q (q (w 0x1f443e3833f110a 0x1c644d0876d0e5e 0x185c387871713de 0x2184675888103ce) (w 0x574666885101c6 0x209461780f7020a 0x21422e3c0c3165a 0x33ac43080e3147e)) (q (w 0x1a84442886502c6 0x2cb4412817902ee 0x1f962e3884d05b2 0x5dc0718cc710a1) (w 0x200e59688250186 0x5dc1868a191559 0x2d944244a1982ba 0x1d2c0d5819f10d2))) (q (q (w 0x214406f80d514ae 0x57443888551432 0xc545f287c68357 0x21e435288850e97) (w 0x209440188610356 0x22042e3884d165a 0x414432815d0fca 0x3dc2e3884d05b2)) (q (w 0x9ac5bc40f793aa 0x10ec64888608357 0xa3443282a910ba 0xb3c31d45c7859e) (w 0x18a41b384ea8fcb 0x25d2401c17b02ee 0x21cc0b980e3153e 0x219467e82cf051a)))))) (q (q (q (q (q (w 0x20941818a1082e7 0x2de454e80a690ab 0x21a413586150ace 0x141c2a085391092) (w 0x1a14242885490e3 0x139c3c287db15de 0x188c0bd81770b22 0x21ce1a9841890ab)) (q (w 0x1ddc39384cd0802 0x27560bd817502f2 0x38c6348253154d 0x13ac43083650c76) (w 0x18544ea87811006 0x15242a1886910ba 0x5dc283885510f2 0x190c167828d02f6))) (q (q (w 0x188c43285c71102 0x18f40b9888510da 0xb3c31e4253859e 0x200c29e8c3c9007) (w 0xb3c2e3817304a6 0x159c33280a682e7 0x38c21a425390d2 0x19960af88f68b8f)) (q (w 0x2a0a42ac44110b9 0x57c19c4a198596 0x217422088649507 0x5cc553c87d153b) (w 0x2cb64c18ce082e7 0x2212617c60b0555 0x163c2c88303155e 0x2a9a663c4e7193e)))) (q (q (q (w 0x215443e4ccd9972 0x6ae0d5884899c3 0x33ae19e89d3193d 0x21f467bc2d9197d) (w 0x21e242ac86510aa 0x1a84353888514d6 0x2144670817902ee 0x2154666886502e6)) (q (w 0x29ae5f484e690ab 0xedc652800506c5 0x18f44f085470cde 0x217421d886109f2) (w 0x219442a884905ae 0x21566668a9d10fa 0x2c6c2838a2504a5 0x1a9443c82d90c7a))) (q (q (w 0x17c42f488551102 0x189c442862d10c2 0x5cc428862b10da 0x14f4438887884a7) (w 0x18ac43682530c6e 0x2154440817310a2 0x21c62a3863c84a7 0x21b243ec54918d5)) (q (w 0x21243c284e719e6 0x33ac64f826b0e42 0x2e7c4128163061a 0x5cc428817b02ee) (w 0x2a7667b82d904a6 0x209432f849f17a1 0x1f3464f8303061a 0x132c3be877b0e4a))))) (q (q (q (q (w 0x151c43486150ace 0x5cc428817b02ea 0x33dc12988551102 0x2f465328a9d0b1e) (w 0x127c34f86030865 0xc0c18680c3104a 0x1bdc4c18c9f0572 0x2f44424826b16f2)) (q (w 0x5e40bb8a9d0b1e 0x33dc129817310a2 0x20946008878904b 0x2752412c86505b2) (w 0x141c2a188690c2a 0x94c31d863d0d56 0x2204442864305b2 0x22144ed871d10aa))) (q (q (w 0x5e40b98851104a 0x1a0a0b9ca6702ee 0x2a9a129c64308fa 0xf5c560417382e6) (w 0x21344f781e6904b 0x159c43c485582e6 0x151c2a48869014e 0x5cc42686170a0e)) (q (w 0x5cc0f3884c814f 0x27562d18c4a90cb 0x18ea533c2930581 0xb4c31e4a9d85aa) (w 0x1e243928a5c97a3 0x327e07b863697d3 0x333616a80f70c75 0x18e2670c3150671)))) (q (q (q (w 0x2752675c6a50a7a 0x28945a449d58a7a 0x185c0f387190fa2 0x1a9c3528881110a) (w 0x5cc42689f710c2 0x13ac315885083cf 0x7b4266837f05aa 0x1c545028aab0ef6)) (q (w 0x5ec0ba81770e1e 0xa740b9884d0c32 0x21a442e886d0c32 0x18dc28385430a7a) (w 0x5d40bc81e70c76 0x2b8a0f3c173109a 0x79c424885d8a92 0x1ddc43984cc83cf))) (q (q (w 0x164431184e70f02 0x21a443688850c32 0x33442a385410d42 0x21340bd817502ee) (w 0x141c0f3887902e6 0x21864fb88610812 0x17a407b8cc710a1 0x14e414e8ccd10da)) (q (w 0x21a44c18a050e2a 0x2de43d886f71556 0x5dc430884904d6 0x21340bd817502f2) (w 0x141c0f3887902e6 0x3dc432888081ef 0x1dec05381aa82e7 0x215437c81730e2a))))))) (q (q (q (q (q (q (w 0x220428381e710f2 0x16da053cc9f01ee 0x3de2ef85e707a6 0xa720b9c4690ce5) (w 0x2714577417593de 0x5d60ba871c82ef 0x12f2053c0a7154d 0xefc67241798692)) (q (w 0x6ae2048cba82f7 0x26420f3c2d11565 0x189c5c543bf88ca 0x16de2848b9a897b) (w 0x1b6a2efc62d1155 0x147c48145e782be 0x212632788ea8db7 0x2e3a426c00d18e5))) (q (q (w 0x185c17548518c9e 0x21560b38a7085d7 0x23fa430c1631881 0x188450048658c36) (w 0x21b630a8bc090d3 0x2a5243cc50f17dd 0xb3c198488184ce 0x129c1cd84aa8663)) (q (w 0x12ae2878bea894f 0x2fe22dbc6230b6d 0x1a844284885881a 0x94e312825290a3) (w 0x29aa455c61718c1 0x186426648eb8c46 0xdca47fc4bb031a 0x1b2c0f443738506)))) (q (q (q (w 0x18ac2878bb50492 0x1af2365c4ab0376 0xae40128bb30156 0x1ddc4c182a1099a) (w 0x186437c86f713de 0x12ec15880b30506 0x6ec287818d0c56 0xeb41ac4903814e)) (q (w 0x132c010837f1323 0x7b41b9877d099a 0x1864383873f1206 0x18ac0dd850f09d6) (w 0x63414186cb0976 0x8605384ab0aae 0x101e32684070bfd 0xeb43a4872b06b1))) (q (q (w 0x101c3588b6286b3 0xeb4112802106b2 0x1df426684cb06fe 0xac4059861906e6) (w 0x7a42558557078e 0x143c27581ed0072 0x29c25d862b0376 0x1c142b585a08073)) (q (w 0xd6605387990aae 0xdce2a482d30c71 0xd8a1bfca5909cd 0x13921e3c02f09aa) (w 0x168625d840786ce 0x1d822ffc93f178d 0x45231cc0e101ae 0x19360ac815b02d6))))) (q (q (q (q (w 0x1b2e063828b0571 0x24a2395c0d701fd 0x211a481c48508fe 0x240e481883508fa) (w 0x27de30d862111b5 0x2a844a085231221 0x295652a88c49403 0x2c0252ccb031939)) (q (w 0x2412535c5050abe 0x2442538c43d0882 0x19a254ac3f907ea 0x1a8451b46698506) (w 0x2a9e61583369543 0x2c0618786270506 0xadc15a804101a1 0x23be47788849607))) (q (q (w 0x2d8e0288055086d 0x2de6023804b086d 0x1a224d8c9b10c65 0x15ac3714af395e6) (w 0x29c26684cb075a 0xc6c06682b2875b 0x121c24586e29717 0x32a43e84487814e)) (q (w 0x2e3e35386368917 0x2c3a085c0a70215 0x29c3ea4b0f814e 0x2db60538b6c8fab) (w 0xa358c0a70d61 0x29c35a4003814e 0x1b0605386c08d6b 0x1af235bc0a70d6d)))) (q (q (q (w 0x29c38346bd814e 0x1c2605387088e0f 0x1aea382c0a70e09 0x29c10546bb814e) (w 0x2e6e0538bde8417 0x2f6a371c0a70dc5 0x29c5224bb5814e 0x1f2605387c8948b)) (q (w 0x1bb25c6c0a71719 0x113425240a7814e 0x1bb62fa8aa8894b 0x2504554c54717a1) (w 0x105a5e0c8d512ca 0x10cc1ea84a908ca 0x2f1e20480e3086a 0x235c489843b124a))) (q (q (w 0x25e409d867d12d6 0x24ea5edc485062a 0x12da5efc5410a8e 0x336c40c4beb88be) (w 0x259c63c895097df 0xdce353837297f3 0x12dc2e783af0dc5 0x244c4a183f30322)) (q (w 0x16642cb894f0a76 0x1e9c28385571672 0xcec39a876d0e66 0x13241d784b69883) (w 0x644371835507d6 0x244c4a1859b0b3a 0x259429f8545129e 0x1cd43bb876d1882)))))) (q (q (q (q (q (w 0x141c2ab833b0e5e 0x1bb40b18a749883 0xc5424286870bd6 0x2f6e1588bda98c3) (w 0x80c0fe825f1881 0x2f6c46b8a5d0366 0x17dc2f584770d12 0x61424286870c96)) (q (w 0xc5419c872d1306 0x24925edca6f02c6 0x12dc21d845713c2 0x1c43fd891307ea) (w 0x5c422b82f298e7 0xfc40c180fd096e 0x9c42bd87fb09b2 0x8044b2838f04f6))) (q (q (w 0x31044a185910b36 0x8841118191038a 0x1af436087050dea 0x3240d982470d6e) (w 0x265452e80c30156 0x25ac6398bdb13e2 0x1a242ab813b12b6 0x17dc2f5847712f2)) (q (w 0x77424286870c96 0x1cb44c18023030a 0x318419c87350eda 0x8065378163062a) (w 0xbce35e86f50389 0x2ac064824709c2 0x260c242899514ba 0x110416888c693e3)))) (q (q (q (w 0x3fc038817097b7 0x29c466d80e30202 0x2f6c48a8441118e 0x804319844113e2) (w 0x25e4344813b14de 0x77424286870bd6 0x1cc44fe872d0046 0x58c18a8c610672)) (q (w 0x51401d86c08403 0x2fc08f80bd0286 0x804389829c97b7 0x121437686870bd6) (w 0xc540b18be7062a 0x1c4e22684a88403 0x2f9e20b843507aa 0x38c620c409145a))) (q (q (w 0x27c4449888b18e7 0x19f44508633087a 0x24124f8ca6f0276 0x110448280e31882) (w 0x78c52d8441118e 0x31ca0f1c633087a 0x10ec4894c9f8cfa 0x2ac06483189977)) (q (w 0x249464f88d7132a 0x6340c381e31976 0x4ec33e8a6f13e2 0x17ac34485570dda) (w 0xc5424286870c96 0x1cc44fe872d1306 0x1cbc4f7829d0046 0x1bb40b182010672))))) (q (q (q (q (w 0xc5424286870bd6 0x2b5431e41e398c2 0x2be446c8a5d0376 0x324c5fc89510a86) (w 0x121418a86890b1e 0x27c635e87068403 0x297405580c9048e 0x260c2ab8485132a)) (q (w 0x23640f38c3c95ab 0x63445182db15aa 0x19f410089450322 0x8c24283150d12) (w 0x1bd40e142019306 0x2ac5d98ad58d7a 0x2b401e8ad497f3 0x13845fc8143028e))) (q (q (w 0x110c1fa8bea95ab 0x1d243af8087021a 0x1adc36086cf0dbe 0x14d439e875a8dbf) (w 0xd845a3475f8886 0x107420b88631236 0xe2425b845713c2 0xcc01f84eb0ebe)) (q (w 0x50c0a380ad0dbe 0x79c4914b478c5e 0x32ca0f3c8931192 0x27842048a2d08ca) (w 0x2b545a380c303ce 0x19f42c8859b0b3a 0x2b562ab84850276 0x2d1e2048cb31459)))) (q (q (q (w 0x1c2c3a283eb0885 0x92c2cf87970f3a 0xf145a380c3028e 0x278422b8465096e) (w 0x18bc2ab813b03ce 0x110c39c874883cf 0x2f423a2c3f307de 0x278444988c917be)) (q (w 0x165c3a284b708ae 0x121433e8ad503ce 0x2b8a0f3c62f0aae 0x325c44b479d97be) (w 0xc543448c790f3a 0x325444b4ad5890a 0x1a9c669479d8f3a 0x2b544488bc1168f))) (q (q (w 0x1a240b181e70876 0x1a1c32585f708ee 0x79e3178315090a 0x2b605580ad0285) (w 0x30408686dd0da9 0x6440c381e6821b 0x1a1c32585570d76 0x58c0a3824b0046)) (q (w 0x79e24283150d12 0x13ac0c881870f39 0xfac1c0803d0216 0x163c22186df0712) (w 0xf2c125862f0aae 0x1d241f88086807b 0x10a401f86b70d9e 0x12dc0f38755007a)))))))) (q (q (q (q (q (q (q (w 0x92c1e5810d023e 0x17cc6168143028e 0x1d4401185f70aae 0x8040b180ad140a) (w 0x192c34484770dca 0xc5424289790d0e 0x61c29a8c5c807b 0x155c382859f0322)) (q (w 0x14c40f7403f8f32 0x1e2c3748087832a 0x63429984c883cf 0x90c12381e70403) (w 0x18401f82090b3a 0x2dc43a483a907e2 0x1b342ab83c5176e 0x51201fc78b0e76))) (q (q (w 0x47c3a480618796 0x1bd401f84b708be 0x32c35b86bd0d82 0x1bb42ef843b084e) (w 0x17ac23b86890aae 0x304343864b0bee 0x12140b180ad0daa 0xe3a01fc023062a)) (q (w 0x117c08f8bdb00c2 0x13243ce40618aae 0x824121857717c2 0x1e5c5d980410b3e) (w 0xe2c3a4870b0d6e 0x1d141c483eb070a 0x110c03084b7078a 0x1b543aa80c1007e)))) (q (q (q (w 0x17dc2f585570b1e 0x11dc34380230c5e 0x58c056868912f2 0x21a01fc315090a) (w 0x8242ce82430402 0x61c3af8bb280c3 0x184382859f0322 0x1d6c39c86eb0e7a)) (q (w 0xfac1d284430eae 0xf143a287030752 0x514086811f096e 0x32c02080370076) (w 0xf401f87290d62 0x18bc2fb85eb0aae 0x58c0568a050046 0x1a2423b86e51306))) (q (q (w 0xc5424286870c96 0x1ddc37d876d14de 0x1cb439787310e6a 0x318418a81630672) (w 0x1bb40b18add03c6 0xc5424286870bd6 0xfe1b584ea807b 0x2f42030c3f31209)) (q (w 0x2f1c48e40878a82 0x15242a086ab119e 0x235a056c63b0c7a 0x2b8a065c92518e6) (w 0xb4c056410d8a82 0x189c065810d119e 0xf431286230c36 0x28aa056c67d0276))))) (q (q (q (q (w 0x213447e878d1622 0xb5407187bb0202 0x233c48e818d1276 0x63444941e39132) (w 0x38c47a41e79236 0x10643d7836305aa 0x2332100cc930812 0x79c100888b031a)) (q (w 0x2b456e81e31926 0x188c30d86270196 0x163c01e85e90c4a 0x4ec33e86890dda) (w 0xf60b18485062a 0x7f2056c07103f9 0x2f9401e40cb8366 0x23aa01ec163062a))) (q (q (w 0x78e25d85910a12 0x6540f3c6bd0ddd 0x1c1437981c2832b 0x236c55088d88387) (w 0x92e1f98af28403 0x1e521c4c3f30b99 0x24c400a800b0022 0xea6360838e874b)) (q (w 0xf1620880e70865 0x254a150c18d0541 0x4e21e5c61b0c3a 0x45211cc23b0472) (w 0x10da05cc0b908aa 0x65208acb6706f2 0x65614e829f0046 0x8ee106821705f9)))) (q (q (q (w 0x1a7a1f5c2cd1661 0x274c4b943f18642 0x2b02221c30d056e 0x6340f844558096) (w 0x3294305841888bf 0x13f2298cc810552 0xb12299c4ff00aa 0x6ec52d453581c6)) (q (w 0x17ce321898c8aef 0xd0666284090681 0x1b8a360cb7509d9 0xd942db46cf8ade) (w 0x1be44f78a528dbb 0x135a36fc1e9031a 0x84c374c4d91746 0x1c9a375c5610aba))) (q (q (w 0x13c32646f3880a 0x24c237ac00d00a6 0x402381c90f0882 0x10fc487472781ae) (w 0x256a39cc9210e53 0x7cc31e473b8e06 0x157c2a084ff03e7 0x24c239ec73b0ac2)) (q (w 0x1cf413e853d190a 0x8642af82130e76 0x38c081473d8ac2 0xa341668c828e8b) (w 0x24fc4dc84d88eab 0x15842ae821d0432 0x1ed43928a3c8eaf 0x282c219475b8f7e)))))) (q (q (q (q (q (w 0x258c24f869e8ebf 0xc0c186830f107e 0x13e23c5c55f0ac6 0x24841cb806f06c6) (w 0x31fc3a347298e52 0x67c39c87278e4e 0x130c39482d70406 0xb4416347298eae)) (q (w 0xc0c3c588d301c6 0x243a3a3c25f066e 0x1cdc3a347578a2e 0x18743ab86330f7e) (w 0x22e4309873d1296 0x256a394c7390e52 0xb1a394c72915c6 0x272419b473981da))) (q (q (w 0x1d5e21d890e8e8f 0x1b7a3ccca650dd5 0x143c0dd818d0c32 0x1b7c16c88b88dbf) (w 0x22743cc893f0f3b 0x18f412f873d1296 0x1e6457c88d28f33 0x2ec44ed47298e52)) (q (w 0x1efc39286230376 0x27623ccc7b5140a 0x110448746b58d6a 0x1ca6394873a91fb) (w 0x127c4c6c43b1241 0x2a7410e82190656 0x157c2b186970d32 0x26e4220895a9373)))) (q (q (q (w 0x159c4af49b9921e 0x27662a386a1127e 0x173c51ecb450f55 0x97c4ec890f07e6) (w 0x176c13e89570a0e 0x18ca56ac2190426 0x23f44ad4b118c22 0x1ca44dc8ad511fb)) (q (w 0x7ec0fc810495ab 0x176c13f816f04fa 0x84c10c87291372 0x11cc2308a969663) (w 0x1a844ec869f12be 0x158c48783f311fa 0x255c283825f0abe 0x7e456b8ad50606))) (q (q (w 0x84c10c827d03f6 0x206c39489b90bb6 0x1e720fdc9311662 0x1e7639e894b04be) (w 0x22743ce82d511a5 0x84c13e8543127e 0x176c31d87290432 0x1ca410c821304fa)) (q (w 0x1cdc258833c8f3b 0x24c41c4824b0f56 0x1644487850704be 0x1ca43ce854912ae) (w 0x1cf44a581fb12c6 0x20fc39c88d29373 0x1ce61818315061e 0x7e40fd89631372))))) (q (q (q (q (w 0x24c20fcc7290f3a 0x101c50287a10712 0x243c311850704be 0x16442a3893f0976) (w 0x1ca43ce854912ae 0x1cf44a581fb12c6 0x7ec0fc892083f7 0x290a0fcc93111fa)) (q (w 0x1d6c31985ef0bd6 0x3f2394c47303f7 0x2a323adc43518ae 0x1e760ec81d700aa) (w 0xde247ec0551995 0x1654371405580aa 0x7e40fa81f29373 0x2be20f9c70312b6))) (q (q (w 0x9f4381895b0bb6 0x8640f981d70426 0x75c54e873d03f2 0x1cf40fc821903e6) (w 0x28ea0ebc70312b6 0x24fa0f9c98304d6 0x227445c86eb111e 0x7e6321865e83eb)) (q (w 0x22e413586df127d 0xb64469889d0dd6 0x255c31e82d505b6 0x24c4642894b0d4e) (w 0x1b7e2b0855f0c6e 0x255c33486a512c5 0x227445c81f50376 0xb5416d82d911a6)))) (q (q (q (w 0x157c642894b0c7a 0x1b7c4af86370ac2 0xadc055819483eb 0x7041418577053e) (w 0x185c52e8a7f118a 0x1f7c38c87250c86 0xc3c2f987d7130e 0x7d60fa89308be7)) (q (w 0x2b7236fc459161d 0xd8c20a46eb8506 0x190c47387808e07 0x1fdc0388ad68e7b) (w 0x17c446148e782d2 0x19740c281fd06fa 0x2da450280710992 0x1d9c3fb8777130e))) (q (q (w 0x2a5c25b826d0ed2 0x18541f984bb03ae 0x239c1a08473144a 0x24c44af87571242) (w 0x141c1ce88e913b2 0x151c49f85411296 0x18ec2a48957121e 0x1c9a461c1f5113a)) (q (w 0x10d4651804b000a 0x10241a084a901ba 0xe74498843b1242 0x22744878541073e) (w 0x24c2393c8c303ea 0xcb437a47578eae 0x10dc30583791616 0x121441f80dd0866))))))) (q (q (q (q (q (q (w 0xe7410e821908e6 0x234a196c963073e 0x4140dd814d058e 0xd941bc804b09d6) (w 0x3743ec84350f06 0xd0439c84a90d0e 0x248419684090f3a 0x257c31186430eae)) (q (w 0x1a9435389631262 0x252c49f84bb0c76 0x8644ab853d0a86 0x7d4283839f073a) (w 0x28a196c72703ba 0x112433981510266 0x158c3508aaf1542 0x5460eb855d0abe))) (q (q (w 0x1074082806b06c5 0x261c333839708ae 0x18542b385cf0f46 0x20fc40d815112be) (w 0x5a40b181670fee 0x9ac0fa850702ba 0x16e41cb83ff0e4e 0xcb448783f3073a)) (q (w 0x11cc62141518986 0x183445c8a97051a 0x2e7c2b38857144a 0x23a4490895f0812) (w 0x157c2b181510876 0x141c2b0821d0432 0xfcc393826b03ea 0x1dc20a8c32d121e)))) (q (q (q (w 0xd0423984b719da 0xe7421d8921144a 0x243c1f9872704d6 0x24fc0fa8539065a) (w 0x33a44c6415182a2 0x5740b1883f121e 0x15a4371415182a2 0x173c32581d78ad6)) (q (w 0x26843d389cf08ee 0x16642cb872d0e66 0x189c3c5868b067a 0x2b721cbc8f10aa6) (w 0x10ac0c686190e72 0x38c14684351172 0x24fc2a6839711a6 0x16e40ee81f50a0e))) (q (q (w 0xcb41f9872704d6 0x1834140815112c6 0x24842b085630812 0x92a1cbc90f0876) (w 0x252c3ce85910e72 0x141c10c83970a72 0x1c9c13581dd03ea 0x24840a88963065a)) (q (w 0x20fa196c90f0876 0x11cc242843301ba 0x10ec4908409065a 0x5460a88963121e) (w 0x58c41f815d19d1 0x24c4487898d02a2 0xcb607180fe82a3 0x19cc16c846d05f9))))) (q (q (q (q (w 0x258c10e82130892 0x15740a886350ac6 0x5d42bb421383ea 0x22e4315818d0506) (w 0x185416a82d911a6 0x252c49f821312be 0x152429e8543113a 0x258c34c830312ae)) (q (w 0x158c0fa81510c6a 0x305449f42138abe 0x27bc2bb894b0a72 0xe5e396872f1306) (w 0xa0c49083370c5a 0x227445c849f04d6 0xb6c16c88d30656 0x1a64181821305aa))) (q (q (w 0x157c2b189631842 0x54431a821d0432 0xc3c61a421383ea 0x87652081f08433) (w 0x23121cec6230be5 0x13c1bc439f8916 0x63430c81748917 0x150c4a5893f0aee)) (q (w 0x189c16d889d0a7a 0xa0c0fa8213061e 0xb5446982d91172 0xe5c19b417582a2) (w 0xa0c0ba895704d6 0x227445c8627061e 0xb5416d82d911a6 0x5460fa81510426)))) (q (q (q (w 0x5d6240859b0d05 0x2ed20fac6bb0f1d 0xc245e942138d7a 0x1c140dc86b6872f) (w 0x157613585ce8aa7 0x197a2afc26b066d 0x190c57745618c8e 0x186c4d889788ac7)) (q (w 0xe9c2e445f38c1e 0x1edc4c3856d0cba 0x1c1a1d3c7bd0f4e 0x2d6232ec3130612) (w 0x32a43df4683962e 0x6cc15946bb8c66 0x1c9e2fb84e68deb 0x1b8a39cc59115de))) (q (q (w 0x33c35b475788b2 0xcdc0ef8a5a8ee3 0x91412484e68f17 0x5460a8873a8493) (w 0xe58180030db1 0x44a36cc6211621 0x624383473b82d2 0xf0c2e6478f8e1a)) (q (w 0x17244aa43c38792 0x1ef60c8829a8f3b 0x7c23fbc01d1789 0xa6a40dc01d0046) (w 0x192c5ce483f830e 0xa0c0c3831890af 0x5e43d64319831a 0x494090809a82f3)))))) (q (q (q (q (q (w 0x227614287ac8137 0x13b2058c0c70161 0x16440bc48b98376 0x14dc26b41798cfe) (w 0x230e0638b7c8cff 0x19fa469c1210671 0x54410f467f897e 0x2360a8808c843f)) (q (w 0x2a4a473c15114a1 0x54452348f182a2 0x16360a8858c921f 0xc82490c15113d9) (w 0x544524432182a2 0x24fe0a88a609263 0x25d24a5c1511669 0x544479495782a2))) (q (q (w 0x2e0a8800a91e7 0x52008c1510021 0x5445ff401582a2 0x257e0a88c0492b7) (w 0x30ea4b1c1511805 0x544583497582a2 0x27660a88cae931b 0xfc24f6c1511959)) (q (w 0xa243d6415182a2 0x65e113819687e3 0x1e6a1f8c64707e1 0x3a41634a3b8016) (w 0x291e185870681d3 0x292600580150ee5 0x1d72528c59119e9 0x4451d4a61802a)))) (q (q (q (w 0x181434d4a3b802a 0x2a4e06d83291386 0x2a5e00580150e99 0x278a56ac4bb0995) (w 0x5540ac49e3851e 0xa7204ac0d9012a 0x4453041558bf6 0x88c19b4a618016)) (q (w 0x198256bc29d032a 0x5f4155415582aa 0x27ec40a4b078302 0x5ac0b687e0961f) (w 0x20040b787e28fc3 0xe6c32647e38fc2 0x2cc612d864d8b66 0xc7e192831f043d))) (q (q (w 0xc9624c84a10749 0x2a5a59ac1910539 0x445244a978022 0x71612281c49493) (w 0x7f2074c1cd01d1 0x1a125a2c1c900d2 0x17dc5ac4b698b32 0x2df6113829c96eb)) (q (w 0x197434285bf066d 0x2e76321865f14fe 0x172a120c241066d 0x21dc4ab4ba38b32) (w 0xaa44988ae890ef 0x2ede2c88b169763 0x162a547ca8f15c1 0x2f1626c8bc18772))))) (q (q (q (q (w 0x1cdc3d54bc789b6 0x21442c48c1697a3 0x2f6e2c784fe97a7 0x2f7e15b85fb0d09) (w 0xabc1478199043d 0x6fc2734beb8552 0x15b43674bf98b2a 0xeb62fb83ac8d9f)) (q (w 0x2e8a120c3130481 0x96c34f431384c6 0x1c6456b4ba382b2 0x34c3b04ad78e6e) (w 0x93c0ed4bff81b2 0x93e103820303b7 0x2baa0fac1f50ae9 0x1d62601cb491346))) (q (q (w 0x233a602c0d501be 0x2842610c6290c5a 0xdb41d44c2d8652 0x271463b436f86de) (w 0x30d61fc85cc8753 0xcda61dc16915c9 0x5a419f4c438d92 0xc1418589f098af)) (q (w 0x31861368c6c98bb 0x31da523c305148d 0x9b459c4c6d862a 0x31ce5868c929673) (w 0xc6263cca050071 0xc3c2bb43198316 0xf7c52f4c7f8e4a 0x31e252fc5af07b6)))) (q (q (q (w 0x132c3be87750dfe 0x31e614184bb031a 0x193c34c83db16dd 0x2dbe41281d48d33) (w 0xb1a64ac7a70711 0x20fc3ea4c9784ae 0x101e31484068fab 0x1a1c2cc85970759)) (q (w 0x25921d6c8570d12 0x1402343c9430a3e 0x268439c405180a2 0x443ac4857940a) (w 0x2b5264fc0150016 0x16a42ee4ad58a1e 0xce44e886ec9947 0x27b2654c30f147e))) (q (q (w 0x140d649ed8ba2 0x16062c089ec995b 0x273a4f6c9a11795 0x1f7c63b4bcb9342) (w 0x16cc5574c7f98fe 0x2c5658a8c9c995f 0x1c465de8711175d 0xcda5d7c2d516a1)) (q (w 0x19ca5dec7ed0e5e 0xa72237c58308de 0x1a6465743198632 0x32be17282fc8ce7) (w 0x33b24dcc5931371 0x61c14e4cb384d6 0xc3c3a3829e998f 0xa341f54ccb8506)))))))))) (q (q (q (w 0x23fe28788fe87d7 0x230a365c62d0d95 0x189c65348c38c5a 0x168631485a0994f) (w 0x22e22bbc62b0aed 0x185c53f48b98c56 0x2c614580b094ff 0x2cd20bac62302e9)) (q (w 0x185c3334b358c32 0x2b8630a8ae0999b 0x2faa5fcc62b17f1 0x175c2c04beb9846) (w 0x175e30b8a208b03 0x2524f1c28d13c5 0x16ac52f4095801a 0x1b3e2aa86ce9443))) (q (w 0xdba0ebc55503ad 0x188c42b4345868a 0x215e2ab89b886df 0x1ce24dccb07127d) (w 0x2c1c5d847398c46 0x2ec62878c7894bf 0x58ac5091629 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,421969742839352174943318742096617521856516),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(16,886396201694690895436865437737),(21,125355601207437),(28,59488956659663841706005026728650768388),(30,69825498357791),(31,886400735277397600362601693191),(40,8560329705973257265287),(42,126457663250599),(48,963832449174519889),(59,936835043887792261),(60,62871706577752443080212613),(63,108313439240333),(67,136904701305001),(70,4422080338314117699579800034803847),(72,72845418376549429549342860),(74,67103426701361151028199559),(75,131401304367238),(77,673467491848248150193405566990),(83,231980319633811849511895247523618401842687926962634756),(86,6789194545579406164113),(88,129660504256463212208357395),(89,1491011),(91,1117020816129425449),(92,116010960257179),(93,118209647952019),(101,6789194545579271716903),(116,7010591510957722427527),(123,633902075796053850299794063534),(133,2150128559605231334346751075393563),(134,16711999657),(135,1270082716897075218),(136,4353710854812276621334),(137,1441185968370745361),(138,67103316016394208050987140),(139,175928370511901),(149,1148544913002610895),(150,4353679328514568093727),(155,544759510679549847462653173906),(168,77078245444448234050519202),(170,114859316620752907951054884),(185,1153060609606910157),(186,14093884496543895789647),(187,13245334269153927553118),(188,562213598743335688469128220259447370039346),(189,138554573168781),(202,51177630844841241789245522049671249926),(203,10773389486384832880644),(210,828761848849604741),(213,140202162643094),(214,810742502202318980),(215,1026915284316102788),(216,1026919682362613892),(225,262460819745340580137078677510),(226,10847144917140509089798),(232,8523251547150365376687),(233,8523224525002509566087),(234,70126220951332925597876358),(235,279807395833728110513388732462),(236,1035923583082487942),(237,1035927981732978822),(241,38387564200851427920691238),(243,1319590975911280644),(249,170981641928745),(250,277331515939669825596911108140),(252,1711437685778710636),(253,314473344338429959794820833318),(256,75264413921088933163139126),(261,1769972931565568044),(265,262463237744567271133242507268),(268,314468205850073573737623715848),(270,11843278096073809494024),(271,102266259734690),(276,15680218877804174147596),(279,9445872477612233072813),(284,1067474069577007261),(285,103915929854108),(288,14094753694022032605231),(292,108203214755541699262930991),(293,2576145827361938038853907807453232),(294,128452426897000134244352014),(295,574473698252265855907775185030),(297,14093884498193632993367),(301,131957436235919),(331,837769598330101906),(333,169328347742228),(336,93091568209844249846685716),(337,3137905),(345,1396149973036613654),(349,11437512780696078565398),(368,101712879058984),(369,15975429841075831193626),(373,14020097521897922011165),(374,118211594543254),(377,252559716987521837668862312452),(378,8449437548707872874653),(383,1135011022027194523),(387,175925820129311),(393,13577375657532561621039),(396,28320028710929536108034654457759877244415127994374),(399,860288145685758111),(400,1148522920622260386),(402,1148540514217484384),(406,118209849516192),(407,139650796011678),(408,9372067486369129414806),(409,9445872513900143747292),(416,126458737123534),(417,11437661434118532382758),(418,262474421489161483201370275844),(421,887298196832829572),(422,896305396087570564),(423,950348591616016516),(424,124804368744580),(428,980486596373007170792585642030),(433,125358017388676),(439,124826276857169123925016614),(441,1139547611097129129),(443,75264413966151874183225470),(444,126457663250566),(445,126458200121478),(447,7261870196599025378302320429162534),(452,111225344864159682557190192),(455,15053020595190753755202),(457,923326993851793540),(459,1720444884563640379),(460,932334193106534532),(462,38388006967746290856157237),(463,4612235519711112577072),(464,119860593524899),(466,119860593524832),(467,933444573054567718107344601165),(468,13245334264205454065726),(470,2341919588871502902098812046483449289775921500833964130335),(479,2072795),(481,13577312602189103489072),(482,122060220588179),(483,128106796458149),(485,139653412757623),(486,124825649582289029129879566),(501,125906363785349),(504,1022576255735541137062188507191),(515,108202919607636519910301769),(525,14765711556),(533,1121523314164293729),(534,3121473),(545,4353679326864830865430),(548,1153061709319864508),(549,124826092304153396034289690),(552,1794203),(553,1441205210763886623),(554,117661570228361),(559,89464348029142593159110664),(567,9445872513899338244253),(571,14093884494344469831742),(579,2576128491667288936085707345477676),(581,126457663250575),(593,37783433390979284707196964),(594,1004424227301474462),(595,139652943757470),(597,13208364209366676987945),(606,14093884489946423025695),(608,15436906723),(631,175928370511903),(636,1761476),(664,103366442524832),(665,1071984270166999175),(666,968375087236792486),(681,17613609726801645310645872814238875652),(686,13577312604388730732585),(687,175929444253737),(688,1711436585663037499),(689,14093884498193834369118),(698,13429734148748914294828),(699,11437445230550093045801),(700,13429788191944442740780),(703,1153061709319905485),(704,77078356138431724882682018),(706,9335097462319832473764),(708,1080994217999302828),(709,1135039063399170220),(710,633901471333153050184327495884),(719,13503521126143398363182),(720,108202919607636520111628361),(728,1144046262788341966),(729,1080995317645164718),(730,1144046262788145326),(731,13208440776058035019846),(739,118211594469559),(747,15385147558008279416877),(751,1396163716932059167),(755,3209981195945246973981),(761,4686036011203080994878),(767,1026940575633997924),(783,139654620700759),(796,1144032512986611838),(806,326710787595978910934708934924408521375886),(809,1080990362527146057),(812,1144052860663341242),(814,1819524075560099884),(818,36574359997418663529668637),(820,4686035998005652791334),(825,77380661434356521609183406),(829,1153060608666992797),(831,1085497268072390852),(833,63477898215840277688793395428265082942),(835,9150666049822886010953),(836,1720444884026638398),(837,4685968442362444513312),(838,824256599484973119),(844,1153061709319626942),(856,1751936540138848260),(857,27917680672),(858,25994340227052891329839108),(859,1787965337157812228),(860,1080989263283986504),(861,4464643554372395450416),(862,1823994134176776196),(863,3318039),(864,7261652348470038079608838326902822),(865,945855437886111891),(866,15385147571205036220436),(867,3514653),(868,11843318661460032880688),(869,1396163716931960851),(871,309519165997544756919495245870),(872,3481873),(873,15237560078127449128986),(876,1693419987324936247),(877,13577366650332836864017),(878,13208765042928458195045),(879,21104030009139818081447655068085469228),(880,3318043),(881,262470492037476332793191841836),(882,3383583),(883,3547423),(884,71335183677961894102401192),(885,4279923878517639774240),(886,1720444882952634419),(889,1032478869355459468289835941907),(890,1396207697866973206),(893,3449129),(894,1121523858617925672),(895,3547433),(896,15385134030717125541914),(897,1026941675414061188),(898,1783483730447679532),(899,1819512527466643500),(900,1842030525603495980),(901,14499618272979467206722),(902,14942340130748496445506),(904,314472437570291788827159412772),(905,1144036915731349662),(908,3547445),(909,2924855),(911,3137847),(914,3547447),(915,108203399286036679835312166),(916,552159645380695914853813379110),(917,118209849327763),(923,3547457),(924,945894393560867997995703713830),(925,1441205211233591313),(926,1616862093603905637),(927,3318085),(928,3449161),(930,968375087236645000),(931,20737146928),(932,14610298737421724516418),(933,572025877991522335),(934,756685010740740136),(935,1026900988382969956),(936,3383639),(937,108207678930658481849253958),(938,1026921332502495364),(939,20771337609745775615891122542405337132),(940,80273342496840),(941,8486470663288825053334),(942,1134987379439861884),(943,8191322743814277611670),(944,1143994578694602878),(946,1080944183911415920),(950,3514721),(951,963850593599782998),(952,119989097627488584571437060),(953,819735405523927094),(955,3416421),(956,3449189),(957,3481957),(959,31133566412661804285370376),(961,3449191),(962,3481959),(965,792375321247374364508957253669),(966,1035908187637710950),(967,17614319690372888063741565640026431525),(970,80273342496864),(972,113945944440104512735600681),(973,810728206269186100),(974,111230030337156604477898832),(975,15053047628335000698926),(979,3481969),(980,657604719426961424),(982,124826092412252981700476978),(983,1720525),(984,4169419053361137000486),(985,14020556928097073471604),(988,3121529),(989,118209849516195),(990,1387164214124453908),(992,881506399539414137166392369193),(993,125352446599209),(995,1720444885033213983),(996,51177630859696522260652070948608983044),(1001,3137845),(1002,6247269392052798127521004553142278),(1008,88521356574736),(1009,88512699531280),(1010,140754199961781),(1011,8412544059460740776073),(1014,15385052987364913618985),(1019,10920940888539839766533),(1025,136904768413877),(1030,122060489285782),(1031,1117012568181407864),(1037,10920940892388331790341),(1042,131406002446470),(1047,14899929271),(1048,711649014467035166),(1055,1387137825308483604),(1060,1148555906038276252),(1062,126458266828947),(1064,1148557009912176828),(1066,4612235521360111583261),(1067,279808000370424893023302664236),(1069,887309742778802308),(1070,16712081577),(1072,572017632325533727),(1074,4686017994055791935519),(1076,4464634540572782354461),(1078,114861087508179586827198532),(1080,136904567095465),(1081,1720389),(1083,5172628522808001532572920202690680),(1084,287233222680611878381157646344),(1086,1148554810351878313),(1088,4612208498112744235040),(1090,1867923),(1094,70126147096801536703266948),(1095,563012082606710825),(1102,1022575349041176426090307477557),(1108,101167352135815),(1109,314474553264218049226603929629),(1116,108202919607636518030991401),(1121,1396163717401862163),(1122,1711436586065731685),(1129,1441203012210237461),(1135,77380587633869427754893516),(1137,633901773527709959895014596805),(1139,76171182117838041390874757),(1140,140204713124024),(1141,314470019275912684102266372134),(1142,10920940888539705516040),(1143,101167217844371),(1144,851279847053607069),(1145,77075810226508334890238102),(1146,108314244595845),(1147,4464643554372395450400),(1149,1116972980930379896),(1150,118211594215559),(1151,13134545706772720951337),(1153,1144031963700273247),(1159,76171182117838041390874820),(1168,105015844151461),(1176,1139514621721690274),(1183,9371774752393350365334),(1189,633902378470018916152197423266),(1195,77075810226509984157679766),(1197,633901773896662832675353378978),(1199,125358957019342),(1201,1026940575633998021),(1208,175925551693855),(1209,175925551685661),(1210,6789217068525882196125),(1211,16980304077),(1212,14093884498194169839678),(1213,14093884498192558907423),(1214,2353039321721917269672125079879748),(1215,1148536116574019782),(1216,7261870196598804012851693875413014),(1217,3383607),(1218,14093884498192760234015),(1219,3416445),(1220,3121505),(1221,93696104730988573316472873),(1222,9408979025199076122786),(1223,1153061708313116883),(1224,1459226207484157956),(1225,66498963579883554308505740),(1226,1860056471401062422),(1227,140754468831452),(1228,11437512784544503603222),(1229,11437373172956055117855),(1230,1153061709319864540),(1231,140202162667679),(1232,3383679),(1233,3137917),(1234,4686036008453496561695),(1235,83021986971678),(1236,3121521),(1237,981885336094474395),(1238,1148557009912430812),(1239,108203214782563847118823494),(1240,1724945185656176744),(1241,4686036008453496356896),(1242,12950091770787864870978),(1243,2576175533993503016825790451154975),(1244,1144015472704266390),(1245,140204713124072),(1246,6641503475754548494366),(1247,2548021),(1248,9408668240539762811030),(1249,9408668240540568117398),(1250,3137895),(1251,194067963445280),(1252,2629941),(1253,15827743316089871400992),(1254,14130642861308592652320),(1255,1720444884831944759),(1256,3137857),(1257,2629943),(1258,1148554810352263394),(1259,2531625),(1260,77380587633858430155210914),(1261,1396185707164614694),(1262,111527760786504077349011494),(1263,103366442524819),(1264,1802455),(1265,77380661434346622716108958),(1266,131949516365865),(1267,87421711728776),(1268,16980263069),(1269,139650191056927),(1270,15237870862240094011486),(1271,3416373),(1272,262463237744553761983627837444),(1273,2271904730338006202848682145497134),(1274,210560637861920),(1275,139650191532151),(1276,118210789007510),(1277,88521222914078),(1278,3449209),(1279,3088705),(1280,131956697145449),(1281,299617157098894247123516391441),(1282,3383655),(1283,107900983300638041969311782),(1284,14093884494344268505150),(1285,950360688727212182),(1286,101712879419432),(1287,77380144857964063808397509),(1288,1121500773102272671),(1289,12349145111),(1290,118207634505758),(1291,101166009729078),(1292,100617462030469),(1293,1441221706256875551),(1294,107601666485341776270606372),(1295,37783433390979284707082260),(1296,72241841050081336164081814),(1297,963849490866249769),(1298,1761373),(1299,1144036914724708510),(1300,1711489362825265268),(1301,15369650309),(1302,14899929238),(1303,2029367048982220742678),(1304,314474553411886589506170372158),(1305,38388006981251041686077478),(1306,14020088513050675257377),(1307,1153061709319880926),(1308,136901613240372),(1309,981897982156111924),(1310,202864056467488),(1311,571987392601571360),(1312,2629929),(1313,38387896201690914952200230),(1314,3456776136663793465656812243666798028146130948),(1315,1819512527802261548),(1316,981897982156128310),(1317,9482765972356923302052),(1318,14094467165),(1319,1724948484660822108),(1320,111225861386504545709457449),(1321,1387172460595945508),(1322,7708197100478817968404084491591716),(1323,136901480063140),(1324,309520072839564499020589793316),(1325,11437512784544503603238),(1326,1396185707164639270),(1327,7047484998006234005660),(1328,1135026966690889852),(1329,89464348029142593159110694),(1330,16712007861),(1331,855786745887121574),(1332,1139534965237235890),(1333,631419243840446821342454792354),(1334,107598124629397786098835497),(1335,67),(1336,14362288225),(1337,10067443745),(1338,4279923877417926787092),(1339,136901815607474),(1340,4612235521360849780768),(1341,828761849185247365),(1342,10920981455571303841800),(1343,14020088513050473570349),(1344,571987392802897952),(1345,175926021447709),(1346,114852565098911131373248581),(1347,846777897297813668),(1348,6641476438213530296372),(1349,15975411826677053276198),(1350,118210789040263),(1351,63145550647122476797166260155119796292),(1352,1080989261941514281),(1353,9445881505702410117279),(1354,131947905556497),(1355,981897982156013608),(1356,9482747975546707083364),(1357,1157562001888608368),(1358,17181909175),(1359,101167217918125),(1360,1148557009912447198),(1361,79172421296209),(1362,1121499673590669476),(1363,4353710854812276752406),(1364,136904567087273),(1365,3481897),(1366,1396163716931960863),(1367,1153061709319880894),(1368,1720413),(1369,136905372401833),(1370,1044961022799282309),(1371,4686035995256873599008),(1372,1711436586065690677),(1373,9408965508355497320607),(1374,89464237222577360865640456),(1375,4353710854812477997088),(1376,117661570228358),(1377,1711436585662906419),(1378,1927609366165757972),(1379,15369732229),(1380,137454121574547),(1381,1711436585461653596),(1382,7674566190327676371077),(1383,138553766912117),(1384,2548009),(1385,963858841480118288),(1386,107598678076772488547999780),(1387,71946818278980552635422414790740557830),(1388,12349259809),(1389,11437512780696078565407),(1390,4279923877417926819872),(1391,9445818464106941358256),(1392,14020088513050473963612),(1393,16712007849),(1394,1441214007326539793),(1395,175924612169745),(1396,9298019301845659697308),(1397,14093884498192760496183),(1398,2287643989510319243286),(1399,14093884496544566927454),(1400,1153058409375260853),(1401,314470926191642825358326612016),(1402,1802309),(1403,4612194982366664007697),(1404,16712007863),(1405,738667313830600773),(1406,139650795937950),(1407,1121523316177813670),(1408,571987392802979862),(1409,6288235307460345300722147330867218),(1410,1607853794636234860),(1411,12349513891),(1412,118210789040275),(1413,896317493198864519),(1414,1144046262788087982),(1415,88517128732700),(1416,1693419988264484965),(1417,828761849185173637),(1418,287236245327382478658266857508),(1419,108203399286036679835312198),(1420,576949881706115761722038304918),(1421,136904701681848),(1422,1720444885033271351),(1423,126451958226985),(1424,1044962122310688903),(1425,2535603292889062655211326757535792),(1426,1153061708313157822),(1427,124806919266468),(1428,1085494519158849702),(1429,8855256897381701705751),(1430,1400686012485501032),(1431,1135011021691650204),(1432,39881687938962269401209586782764712082),(1433,1153061709118161007),(1434,1387164214124494893),(1435,13208332683068834390054),(1436,38387564200847577482264593),(1437,108203214782563847118823462),(1438,963870386419851397),(1439,828762946816958503),(1440,111225861386506744800010288),(1441,131951059410985),(1442,6789194548878142374023),(1443,139104932995241),(1444,1711437685778710620),(1445,314470925933343368481358725158),(1446,1071984270167023814),(1447,14093983877),(1448,101167351988383),(1449,77380587633865579531305157),(1450,14093884498194169970750),(1451,140200014946463),(1452,14093884496544566927422),(1453,14093884496545103724606),(1454,100066161918015),(1455,1720444882952609847),(1456,4279883343371878826016),(1457,122060220457095),(1458,309519165886913842518499336224),(1459,8523395679379461947524),(1460,115457101795695841719599151),(1461,1080994217999302821),(1462,2150190453584585897409895756611588),(1463,591805464999363113123472277638),(1464,123314603042287727034376258),(1465,111225344864159682825683021),(1466,14093884491596093481022),(1467,175929444081696),(1468,122060220211335),(1469,968371787091099795),(1470,11363716826888799666221),(1471,1117018059497611305),(1472,9445881522746920779935),(1473,633902378470194573580564201502),(1474,77078171589914098054824056),(1475,125358017388709),(1476,136905372770487),(1477,11437553330685045162015),(1478,34714098371530974563728249003163271323870872879110),(1479,139104932995304),(1480,9150589481488032718968),(1481,74961333861926786544353400),(1482,11437535333329435811878),(1483,93696104699460626541625351),(1484,1144034165945630846),(1485,519972560421519405021911862392804667146284),(1486,67133762608537995128238393206078578794),(1487,17114521759),(1488,13023973324872827199510),(1489,5172633491494854327299237135769750),(1490,208924121661547),(1491,1711437685778686053),(1492,968387732626989206),(1493,1711436585662906427),(1494,1148557009375576286),(1495,136901479891103),(1496,287234733911821991750972809220),(1497,108203214755541699262603271),(1498,1819512527466668073),(1499,886403456061535570322036416582),(1500,11437841578103627202598),(1501,107598678076773038438522948),(1502,31435797858562110950604841),(1503,14020088513050675290157),(1504,1135039063399112876),(1505,108312969494662),(1506,623994323909329235073576566948),(1507,76171182117838041390612644),(1508,77078319285482021289967806),(1509,1860056473280430135),(1510,7932955736241568268447),(1511,118207567093831),(1512,3023169),(1513,77078356174462170833584300),(1514,138553096552604),(1515,995374690807808016),(1516,2271899778577775274351287710793772),(1517,1044962122310926447),(1518,981902380337037398),(1519,945879886451055143739527192598),(1520,31434358922440823179313160),(1521,1148548762098712766),(1522,25703202848),(1523,9371950410372949983382),(1524,1616862088905793574),(1525,846777897163538601),(1526,8781690634858913194150),(1527,1139537163991171100),(1528,15237582629114894598206),(1529,309519165813126866775161995317),(1530,122060219670551),(1531,15302541444),(1532,108203030288100962167349295),(1533,4686036008453496299552),(1534,9372080983420290474079),(1535,1144001726661034110),(1536,140204444623032),(1537,38388006981253792948478007),(1538,100615448461384),(1539,9408961006405741690977),(1540,2941239),(1541,14093884496544365264951),(1542,1004420922859913246),(1543,140754200436967),(1544,140204444623079),(1545,140204444623080),(1546,1387164214124494889),(1547,1148557009912430780),(1548,1148557009912316094),(1549,111225787599528250737033264),(1550,9408965499558397796542),(1551,131955422757063),(1552,126456051982423),(1554,70126220933327874010955926),(1555,1040449725516660871),(1556,108202698242201285109932073),(1557,11843341154166113714198),(1558,1148554806459515039),(1559,116010826244260),(1560,31132127499066211769253910),(1561,31131869213120133549252630),(1562,111225344864159682556985361),(1563,77380661420845722727334094),(1564,71335183677961894706446504),(1565,1441214009675595793),(1566,1144052860529279160),(1567,4685968442361504858143),(1568,139652406427798),(1569,4169450606598088540208),(1570,1396172513025081391),(1571,93696104915636158038458375),(1572,140202431144134),(1573,9408961004756541432034),(1574,131407076188294),(1575,131407277514886),(1576,14966907031),(1577,5192923331761425261500518847054021),(1578,77380661420841873899577478),(1579,175928370397201),(1580,6198754580444501057576),(1581,14056855885013754445856),(1582,262463237929061735117369688068),(1583,122060220809399),(1584,13577312604388730871825),(1585,101165808361605),(1586,136905372786872),(1587,139104932995256),(1588,968382783885336742),(1589,1148554810352271544),(1590,14093884491596093440031),(1591,126458804101254),(1592,1035946125889290374),(1593,628948804444721803116825395297),(1594,101165741252743),(1595,14093884491596093440062),(1597,1049447026616762533),(1598,86871083065377),(1599,2576158207668988350351088984432681),(1600,12349341831),(1601,8412544059460740776068),(1602,9187550532977523703905),(1603,1139547611097505976),(1604,1148554810352246968),(1605,1121526065091354820),(1606,14093884498192559169598),(1607,14430027926),(1608,1139547609352347832),(1609,1121527164602982497),(1610,128452537793668148296753200),(1611,8818399452329718177942),(1612,14130714927699797540944),(1613,13245334269154263154750),(1614,107598678099293235598630948),(1615,119860593524808),(1616,1126026915805282482),(1617,77380144848956864553672879),(1618,887312493034512518),(1619,1396185707164639254),(1620,572008833413857312),(1621,1396180210076278806),(1622,810742502202318983),(1623,860291444757594268),(1624,140754200355045),(1625,238051851051040),(1626,1139548160517439645),(1627,279253416017133590),(1628,17181909173),(1629,136347495702615),(1630,4686022498754260090912),(1631,16711614569),(1632,122060220809351),(1633,87421711614087),(1634,14899929223),(1635,11363716796102272720937),(1636,9335137996365948010660),(1637,4685995442519128014868),(1638,1711436585126035509),(1639,71637304344289428509073540),(1640,17181909161),(1642,1387177408398270484),(1643,14020556928094456152101),(1644,1157564205609975989),(1645,16980304029),(1646,9445881516150320914622),(1647,138003609215111),(1648,175930383532063),(1649,1802387),(1651,175930383720496),(1653,1148554810352263352),(1655,13577312605488242302993),(1656,122060489285767),(1658,13577312605488242360361)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2738421,get4 s2738421 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2738421 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5e201cc18d0071 0x189c63f41798d02 0x29163158a448d03 0x2e32053c62d014d) (w 0xbe44ef4b8d8c2e 0xaa430584169847 0x168263cc2f908da 0x101405845a18a1a)) (q (w 0x2561cd80948163 0x2e72202c6191761 0x17f45454b9d8c2e 0x164463b88eb0fbe) (w 0x14b428d894c9517 0x31fe2d485e49763 0x1c7c669c48d18d9 0x26fc2bb499b9336))) (q (q (w 0x28145558038937f 0xae421388b899cb 0x33a60dd871d0f02 0x266a676cc091171) (w 0x1814164499b861e 0x33de60484ea99e7 0x14540f44cf9856a 0x32e12f80ca99f7)) (q (w 0x1e0c65384270b6d 0x33f63ef87d90e4a 0x10942728c09194d 0x142467e8c770846) (w 0x33f618784bb0b22 0xa341f58a9f10ed 0x3f243bc87f059a 0x16ac6254cff80d6)))) (q (q (q (w 0xcaa680c4bf0a72 0x8ee11d867305ca 0x402340c30f0d01 0x75c2644d038fce) (w 0x341e3d387209a0b 0x1c22684c6a7181d 0x2faa131c26704c6 0x142c4a94beb9262)) (q (w 0x30c6534d0b928e 0x2444288890a9a1b 0xa6c0c987c89a1f 0x2a5a3dec6190f7a) (w 0x22c2688c46508d2 0x10344f44d138876 0x54e4d581529a2b 0x26ae2328469101d))) (q (q (w 0xa82128c251043d 0x238c4cb42a18c32 0x238e23689e9083a 0xe8400880150695) (w 0x34661b0835b1a2f 0x346e0c68187014d 0x2a4448885211211 0xce41848bb49523)) (q (w 0xa0c68d4bb5867e 0x2a8268dc2b10166 0x28ea68ec5ab0942 0x27a68fc46508d2) (w 0x302690c02d0052 0x30653786b10daa 0x1b56135826d0fd1 0x1b5636a8b43113d))))) (q (q (q (q (w 0x2e5a691c089013d 0x2bd43f64b97819e 0x1e7e384879e95eb 0x30523a3c7471829) (w 0x102c20a4d258506 0x2702694c4651a4f 0x2fc01c4d2b81b6 0x27bc55587850542)) (q (w 0x34b6141871d0e42 0x1832697c60b0581 0x8441954d318816 0x32bc5e94d33841a) (w 0xc8c194829697a7 0x1c643fb82a08647 0x101456a877d0dfe 0xa0c30c850f031a))) (q (q (w 0x1c6460a44058376 0x60c4ea886e8fef 0x2e662348b989a6b 0x267446f83b90839) (w 0x10fc48348df8c9e 0x34de21f8916933b 0x133269cc1bb166d 0x149c0c7c18f06ae)) (q (w 0x119423483a4899b 0x327c2bf89169a77 0x194c6874d3d877e 0x10a62fc84288ca7) (w 0x2f4c2a68d1d1a65 0x32e454e8cd10c6e 0x2d4c69445f98d32 0xe841a74b538ca2)))) (q (q (q (w 0x244428a890a8743 0x1c646924bb19762 0x1fdc3c44d0f8f12 0x34764df8d248fef) (w 0x23b24cec43d1339 0x9cc10f48ed80be 0xb7e16f86e284e7 0x1a62694c22d04f9)) (q (w 0x36c49f4d3f8606 0xdb44d7493f859a 0x99419f436d8b26 0x223644684149a83) (w 0x4026a1c06b0eb1 0x1ea26a2c41d10b6 0x3c0be817f015a 0x1dc2056c0130012))) (q (q (w 0x155c3ce40c7818e 0xc1410547718aaa 0xed41d884d68f3b 0x145c48b43b187fe) (w 0x17dc57743b592a6 0x1af40638c469a8f 0x35261828a470e0a 0x352e2db842318ed)) (q (w 0x352a21fc43f1211 0x101a6a5ca051342 0x164450289a116ea 0x3536671879496eb) (w 0x148e4958523120d 0x2dae33c8b6b0559 0x302336c66d1871 0x343c69c4c398156)))))) (q (q (q (q (q (w 0x32ee65d89349a1f 0x32ea6a7c16715b9 0xc3c68e4d51933a 0x242444888ad122e) (w 0x18dc6a84d539216 0x244423e86809aab 0x241c44888ad122e 0x33f449946819216)) (q (w 0x24b449588b11272 0x1a8435386810876 0x26743168d551976 0x33f621d88c68d03) (w 0x354457c8d559196 0x10ec44a46818d02 0x24b4687892a9aaf 0x343e6ab8d130876))) (q (q (w 0x22b469e8d3f1a39 0x343c48589091122 0x153c2a686a70cfa 0x2fa469c4d0f8d02) (w 0x24b449589390376 0x343c6898d570876 0x2a746aa8d0f1aa6 0x1a042a7854d0d4e)) (q (w 0x153c65c8d508a9f 0x1a043538cba8d03 0x29946a84681933a 0x153e2a786810a9a) (w 0x1a062a78d091aa1 0x237c23685f91a75 0x327a5f4cd510d02 0x119423485f90876)))) (q (q (q (w 0x1a045f488df08da 0x272460a45f99aa2 0x208a46fc167067e 0xa0c13588df11c6) (w 0x251c45288db12d2 0x2a742fc89391182 0x17e63408d511972 0x33f24e4c43b1021)) (q (w 0x9ac4e488df0506 0x343e21d88ac97d3 0x10ec4844be997d2 0x1baa5f4cbe91a27) (w 0x63430c8167061e 0x250445d881d11aa 0x10ec44846eb97d2 0x238c54e86eb17d3))) (q (q (w 0x32e42fc8d510d02 0xa0c3a346eb9aa2 0x232c69cc30f11c7 0x32e454e8d3d9162) (w 0x2254499826b1256 0x1a046a885f90dd6 0xbc337841c8bf3 0xa343aa8a5714ee)) (q (w 0xb1c06d88368dd7 0x6cc18183151a7f 0x9ac14087b10e8e 0xc5450888369aa7) (w 0xe1c10e4d558606 0x6342938bbd066e 0x1f7c50483ac843b 0x355410e43878efa))))) (q (q (q (q (w 0x24ac37588b11aa6 0x225413586a11272 0x10643d78b86875b 0x1bae1578a770c16) (w 0x10743058c7b0555 0x1bac17b866f082e 0x282410e88b09413 0x18f41d688cb061e)) (q (w 0x241c49586a11272 0x2254340893304d6 0x34f210ecd510bf2 0x24ac10e82d905aa) (w 0x24cc13586a11272 0x35442fc88950d02 0x2294187888a843b 0x32d41dc8b6a875b))) (q (q (w 0x27a420e86030c16 0x245a5b5c46d05f2 0x1fb43594b878876 0xb645048a648d67) (w 0x2ef616a80fe9413 0x1a2a63dc43b0439 0x163c1878af3096a 0x18d416a8c85118e)) (q (w 0x1a8448b847d1522 0x27a4303891104d6 0x3204014875895e7 0x32cc1c34cb5820a) (w 0x5740b58833062a 0x345420e8af3196a 0x6344868a6f08da 0x189454889090c32)))) (q (q (q (w 0x2444350891708fa 0x284418186ec870f 0x20cc39688c71342 0xf419f82810506) (w 0xe1c408816711be 0x245c488847d04d6 0x31ec4848891115a 0x17e4350821d1412)) (q (w 0x8766a8854f0d02 0xa721c3c1b30d19 0x33c30c82f30326 0x1c6452d88c3056e) (w 0x16ca067c2830e4a 0x10e412b84fb07ae 0x1a6c34e860319e6 0x25541f9877089f7))) (q (q (w 0x2a7c07189568a9f 0x247c167828d10ea 0x2574447893c8bf3 0x33ac4748b1b12aa) (w 0x1104497468185aa 0x17e445b468d921a 0x2524043889b0d02 0x2584468868d12b2)) (q (w 0x17e602a82c6810f 0x18ec0d58693086a 0x137c16a882f0812 0x1104486468181c6) (w 0x234448f868112b2 0x18ca043c08712c2 0x21c49746818f72 0x8d42c08588810f))))))) (q (q (q (q (q (q (w 0x2a9460b885109a6 0x22da269caf11296 0x156c55c45819572 0x1ee64c387718aaa) (w 0x2432461c4090861 0x252e283854f8a9e 0x1d7c18184730d11 0x13dc21b475f858e)) (q (w 0x1a245ac84731292 0x152508c5570ab6 0x10cc21a849d0856 0xc54161883d0c16) (w 0x26843af8a110606 0x2be44aa894b0f42 0x38c2ab8c67125e 0x13dc1bc442b85aa))) (q (q (w 0x10cc21a88fd07aa 0x38c161860b15f2 0x102458c483d85aa 0x156428388eb1292) (w 0x29942c048eb8aae 0x1a243eb898711d6 0x38c2ab855b0aaa 0xaf418181b305aa)) (q (w 0xaf6215895d107a 0x25243118c9b09d1 0xd9457c850709ee 0x156c15e8473086e) (w 0x6cc07185590aae 0x1f5a15ec83d0606 0xa3445b875f0f72 0x10ac4ae82bd058a)))) (q (q (q (w 0xaf6071855705aa 0x234415e868d12b1 0x10ae2d28b4c857b 0x21e48f82bd010d) (w 0x197a15ec03d1059 0x120c25b44e98d9e 0x1c243678b710907 0x17c432282b5036a)) (q (w 0x199c5d588810bf6 0x260c186815f10aa 0x1db439789870e5a 0x13de23089730e6a) (w 0x28b445a86911925 0xad406188af0376 0x17bc2f48cab0bbe 0x22ec5b288b309ee))) (q (q (w 0x22c44c288c10d4a 0x25cc39689831342 0x13de45b815f061a 0x1a14456843b1379) (w 0x6ec45a8c930b1e 0x268465582b50186 0x17bc19c872d1306 0x185445985eb0bd2)) (q (w 0x156e68788ae8ab3 0x156418788c1173e 0x20ac51c82db1112 0x14b4456455985b2) (w 0x1b3c5b884b70786 0xf0e45b8a6f0e12 0x19141e1830b1315 0x199c5d585fb0be2))))) (q (q (q (q (w 0x261c3d3876d0cc2 0x1cbc39987351306 0x9ac440833f0e5a 0x2fec46086a51176) (w 0x13dc0b384610ab2 0x29bc16d88891472 0x22fc45883c385b2 0x154a27bc2d91012)) (q (w 0x170c1e64553836a 0x10c24981ef0b76 0x1adc3b180370076 0x10e382820b0d9e) (w 0xec0f785bb0499 0x18b402186b5006e 0x154c15a8a5d0566 0x198422d811f0da6))) (q (q (w 0x260c3998a6f1572 0x1cc437d89870e5a 0x2f414e818b030e 0x27bc1418617053e) (w 0xde13583370e5e 0x17c4323855314b5 0x29bc05e80370077 0x61c14f872d1306)) (q (w 0xa0c30b829d0316 0x9ac19b872f13de 0x261c30b8ba5102a 0x24dc13583370e5e) (w 0x934382403789ee 0x2e3436983c90aa6 0xa740c586b7030e 0x50409f82830c2e)))) (q (q (q (w 0x62c062803b0192 0xa0c30b829d030e 0x116c06040439306 0x4fe53786b70e92) (w 0x21409e86d30e0d 0x21408f8144810b 0x19842b68043027e 0x31435e803b1572)) (q (w 0x1b943998a6f0192 0xa7c4c3872d1306 0x185c14e818b030e 0xcdc39789ef0506) (w 0x1c02021c15f04d6 0xacc01d85530212 0x62c40a8043017a 0xa7414f8ba5030e))) (q (q (w 0x261c01b89370c2e 0x1cb4397898313de 0xa0c537826b066e 0x61c2a9403789ee) (w 0x1cb456e8a3f0da6 0xa0c08f88d30242 0xc6201dc0bf017a 0x6e4392871905c6)) (q (w 0x2fec51987d10236 0xa0c05e803b1692 0x1b8a01dc6430c2e 0xf241d7811d0da6) (w 0x1a145a48ab9088a 0x9944d087d1163a 0x332c387871904c2 0x189c01d8a75053e)))))) (q (q (q (q (q (w 0x24cc35289390c86 0x205449b8617125e 0x13dc1418a6f006e 0x1a142df8ab8806f) (w 0x1c3c38c89a10fa2 0x185c141829f1996 0x225201dc6270c86 0xa7201bc2db006e)) (q (w 0xa0c39287191a36 0x350409086668087 0x27bc523872f0ade 0x346c5cb829d0d7a) (w 0x10c3e8862d0506 0xc1430b80bd017e 0xf9c1c640858616 0x16c1b486e30a5a))) (q (q (w 0x1af4322856d120e 0x291c330866706a6 0x6140c381210f66 0x27bc396829d067e) (w 0x1f44042871d1306 0x2e7c48c80430e86 0xa0c53780bd017e 0x20dc49783050616)) (q (w 0x24ac1358617061a 0xee41d24043911e 0x181c1ec84d909b6 0x267c406843702b2) (w 0x29c48c849f01ba 0xa0c5378185030e 0x1e2042c92b125e 0x9f41d883a500d6)))) (q (q (q (w 0x13c1ec87950422 0x181c20880b9011e 0x203421b815702b2 0x1e624f80dd133e) (w 0x15bc11481230ccd 0x29bc04286bd148e 0x24bc182830b0606 0x1c54447830d106e)) (q (w 0x1c643e8870f1306 0x27bc397833f02ba 0x185c1418043053e 0x1d4114408584d6) (w 0x346444640758ade 0x36404481590932 0x116c37183c11a9a 0x24bc537845708c6))) (q (q (w 0x7c42968906811f 0x198408781290036 0x1d452386e1011e 0xc0c04280190316) (w 0x20dc49783050616 0x2aac447892b061a 0x1f4438b86c70e2a 0x5943f9815d0e32)) (q (w 0xa7c4f7872f067e 0x9ac30b82830086 0x2f0c06c81568037 0x322c62584d90d22) (w 0x199c4968565097e 0x1b2c083811d0376 0x2e5c00d80a90162 0x1fcc03c89190c5a))))) (q (q (q (q (w 0x1f4419f815d02ca 0x27bc38c89830e5e 0x10c14f870f0e2e 0x185c135888f1256) (w 0x1a9449b88371266 0xc0c27b828305b2 0xdc44a8815061a 0xc3c49c82db0c6a)) (q (w 0x6e16a88cb006e 0x237a01bc52d0711 0x12741bc404384d6 0x157203ac433086a) (w 0x60c306407997a2 0x1ddc5dd40858302 0x29e30d8928811f 0x2c633185eb0ccd))) (q (q (w 0x2e624085970d11 0x41e2b785670329 0x26cc19c89d31955 0x291c5534109861e) (w 0x46e34a85b4821f 0x47625f853909f9 0x20cc3f780d31a85 0x47e08280ff1902)) (q (w 0x10c2090c60b0f5d 0xd3c21841238c16 0x1a143b04129869a 0xe7a09ec58f0b46) (w 0x18ca0a0c30f0c86 0x1cc44c189fd1956 0x1e4c2bc41458e5a 0xfbc5b941578e12)))) (q (q (q (w 0x8a65f8872c8303 0x2a72126c53909b5 0x1914367427d8d4a 0x11845d5866105c7) (w 0xb8e32382e28633 0x2a721b4c26b187d 0x277401b439f8d56 0x215c2e443cd8a2a)) (q (w 0x126c24a8a3a8903 0x1d3c3fb84aa8927 0x93c038827e8ab3 0x5f4007820f03fe) (w 0x315a0ffc21502fe 0x33bc3d588670e6e 0x40a127c51f04da 0xcfc186815d134e))) (q (q (w 0x172c3d58737066e 0x1ea4056807104be 0x107c28f8567049e 0x3c00487bb0ee6) (w 0x21c4435424f8026 0x74522424f849e 0xdac0f78cc7053e 0xf3439286ff0e32)) (q (w 0xdc0dd862b0f56 0x21ac58d88670f1a 0x1d34447852d04d6 0xa0c43a8859049e) (w 0x3c00487bb0ee6 0x23a444186170026 0x34d42ac874c803b 0x743b2887d1912)))))))) (q (q (q (q (q (q (q (w 0x243dd87730506 0x5a00ec013001e 0x5bc06189a70886 0x17c08281010f52) (w 0x3c004801300ae 0xcfc4d38ad8802f 0x2aac4c1873315b6 0x18ac00b81ef0dee)) (q (w 0x21ac58d878d0376 0x4c447852d04d6 0x5e141800f0012 0x310c1868b9f104d) (w 0x159c289886707e6 0x97c13680ac849f 0x7fc2a3886a815b 0x212c05684df049e))) (q (q (w 0x300443d841f002e 0x1e6c3dd87731106 0x4c3ac88e9160e 0x13fa0ffc00f0012) (w 0x212c0ff886f0a82 0x163c600887b002e 0x1dcc441879b003a 0x5fc3dd88e9160e)) (q (w 0x243ac841f0306 0x2f1a00bc013001e 0x196c447886b0a72 0x21ec0c1817d041e) (w 0x193c2048084803b 0x21bc69a801d1106 0xb643cd82db0e9a 0x4c004800f002e)))) (q (q (q (w 0x7fe6278436810b 0x26ec24f80dd1542 0x34742a1886a849f 0x20c4195830d0ce6) (w 0x8544dd86a1049e 0x1e6c16d874d0436 0x5c16a877305b2 0x137c009800f0012)) (q (w 0x157c43d421b810a 0x1cb460a886b0a86 0x2b6c38e898313de 0x1a5a127c283061a) (w 0x267c24f860303fe 0x18d41278827134e 0x1e6c16d874d083e 0x2416a877305b2))) (q (q (w 0x2f020ffc013001e 0x21ac26d84d91826 0x2b6c38e89ef182a 0x86c0ff8b9f1062) (w 0xa0c04281bb0c56 0xb543a6879b0ee6 0x83c00b82db05b2 0x24009818302fa)) (q (w 0xf44334017801e 0x1e6c00b88871062 0x3c004801314ca 0x2ac01182f2810b) (w 0xa7c0ef823f0082 0x1c6419b8ca714a6 0x4f43ef87370e4a 0x189c18782830cd2))))) (q (q (q (q (w 0x216400780090026 0x4f643786170c86 0x4c3b982d5142d 0x219a0efc00f0012) (w 0x140427f8b0d027a 0x8540c1817f10de 0x2b8c425413d910e 0x4f443386690376)) (q (w 0x1e6c04280dd03be 0x3c004801314ca 0x294a042c017110e 0x77a09ec30f137e) (w 0x24009877301c6 0x63409e4183801e 0x15243a7874d027b 0x4c1ce87650a86))) (q (q (w 0x185c42c800f0012 0x150400e874c83bf 0x4c0ef886f0a7a 0x2c1a00ec00f0012) (w 0x7442781df85b2 0x60c00b8887010a 0x164464a8720803b 0x1d343c6857704d6)) (q (w 0x2400985471636 0x216283830f001e 0x1e8421b8a050db9 0x21841c48473134e) (w 0x16442a680ad0496 0x21ec3ac841f09be 0x24009874f0a0e 0x336c40240ad801e)))) (q (q (q (w 0x15043a6826b11be 0x2143a780ad10de 0x319c31e886710f6 0x1e6c1418887061e) (w 0x24007875903be 0x1e6a042c1830026 0x9ac0c181df1a72 0x2416d874d10f6)) (q (w 0x2bfa056c013001e 0x5fe10a817f18e6 0x16442bb8d0719e9 0x4c1f9817f0f1a) (w 0x221c187800f0012 0x21ac433887b0a5a 0x77c3cd8887015a 0x2416d874d0306))) (q (q (w 0x1d3a056c013001e 0x34242a1878d1a3a 0xb6c3a680ad171e 0x220c0ef879b010a) (w 0x221c0c1830f003a 0x240098759002e 0x10ec4334017801e 0x21fc00b886310be)) (q (w 0x763508672802f 0x190c30d89b10d09 0x110443340858c1e 0x4c00780090eb2) (w 0x3e4da84908013 0x4e20e84570161 0x38c4178c6f0869 0x131c00940ad8812)))))) (q (q (q (q (q (w 0x2400b401386a6 0x5e1e783788013 0x21820bfca3d0711 0x339438a41838b22) (w 0x30da0efc2830e1e 0x164404241ff8caa 0xd2c27c420f8a22 0xd2c20c42158012)) (q (w 0x44210dc009069e 0x261c565424b8506 0x9fe32a8d30849f 0x330406b8a2b06a1) (w 0x1dba179c6070866 0x1dba195c0d501be 0x1dba1a5c06b00ca 0x2c21a8c06900de))) (q (q (w 0x2dda1cec72f130e 0x1062248c0b1085a 0xabc1e3c7af078e 0x5564c38154898f) (w 0x27bc4c38ac31829 0x14460b48ae68a03 0xcfa0aac9ef02a9 0x24a228fc26902c2)) (q (w 0x314c31b455993c2 0x10744cb86030772 0x2e1c49c43b9882e 0x15e64f0856f9252) (w 0x6843758cb90cde 0x129c1f0458185b2 0x336426a8a0887c3 0xb642c08cb914ca)))) (q (q (q (w 0x182c263863c894f 0x24a22c0c2d90552 0x13e42b745c3970e 0xa9416c8c83005e) (w 0x150c35542a58b02 0x129c16c82a50c7a 0x152461e42a59972 0xb6425382a514ca)) (q (w 0x10ec49442a59182 0x10ae1b8842a894f 0x3da2c0c51b122d 0x3de106822b046a) (w 0x25b2115cc6512a5 0x13540d842a5854a 0x6ec15d45df805e 0x199e017841c8cc7))) (q (q (w 0x170a07bc54301ed 0x19ce01784190812 0x1054355844d1731 0x28b42ef854307aa) (w 0x18e4204863d086a 0xa6433985c30362 0xd9c06845c38c76 0x2ac2f684eb1766)) (q (w 0x346315829b14a6 0x19d430183c70c6d 0x614529861712de 0xa640d682350462) (w 0x19d61358cfa8bbf 0x1c5455580f712d2 0x32c44a981bb0bbe 0x6b40d888a5030a))))) (q (q (q (q (w 0x34448b40f78532 0x291c35f88a50376 0x281452d82b915b6 0x1be437b89ef1306) (w 0x25a4135851503d2 0x6ec315828312c2 0x5b407e40d1914a 0x15c2c081ec8bbf)) (q (w 0x30c42387ff0bbe 0x1cbc15c8adb0a22 0x1c544f789831556 0x2a6c30b8a530e1e) (w 0x18ac0dd80d10b72 0x2032068c283114a 0x346422a81ed892e 0x3e45908a2103aa))) (q (q (w 0x185c54d40f9897e 0x27bc3d38a53006e 0x9a4288872f0e66 0x229407c85df0ffe) (w 0x163c31a82d511b6 0x2b7207cc9171926 0x14b40bf45818c2e 0x160454d85df84d6)) (q (w 0x236c141816313d6 0x211c5ff80f88d1b 0x322c2c789170d1a 0x3dc06889531926) (w 0x6c40d68221046a 0x236c4528299030a 0x24e433985c305aa 0x102425340d192da)))) (q (q (q (w 0x24e45718917078e 0x2312068c0d112da 0x1c643e6829d0bf6 0x159c64e877d0ef6) (w 0x34415240f78c2e 0x394075876081a3 0x1024017841881f3 0x88622089168363)) (q (w 0x3462068c93901a2 0x2d9c21a844d07aa 0xf6c21842a58812 0x1440ea44a789fa) (w 0x11ac233800a80a3 0x19ce2048bf68b87 0x4e2346c40d0831 0x3f209cc13505fe))) (q (q (w 0x78602b81e10686 0x93217fc165067d 0x125c68c424d897e 0xd8407c8a2d05da) (w 0x120207cc4f90812 0xfcc2b0864508ba 0x25a42b388c517e6 0x245c2868ae30a92)) (q (w 0x12ec3bb87a31202 0x1f340098c15114a 0x294c4a382830ef6 0xd0e30b877d0e32) (w 0x25b2240cd0b0c65 0x1edc26f84810686 0x63c30b862b0eee 0x101460a857303be))))))) (q (q (q (q (q (q (w 0x12ec30a851b0506 0x28bc411418f928e 0x30c06e8131108e 0xa414088f5020a) (w 0x13e415584c717ee 0x6ec0c788c10ab2 0x24a4204863d01a2 0x2b40028bf6831f)) (q (w 0x150c54d818f11b6 0x24a431e84090c76 0x2acc45289170876 0x63e2dc822b09be) (w 0x63e0c7822112d9 0x281a115c467082d 0x143c25d88ff0376 0xd0c1ab81de8687))) (q (q (w 0xd5e3158283182a 0x1206254844d082d 0x18e4516840901f2 0x102431c82ed17ee) (w 0x17dc3308a9a81f3 0x1f444a98a6d181e 0x1c5438c81df0ef6 0xd844a38619182a)) (q (w 0x105c20c845706a6 0x230414180f90032 0xb6c16c88db114a 0x24a44b6840905aa) (w 0x63c48b843b0882 0xddc08e40f98b72 0xf24342411d897e 0x1044d0813f163a)))) (q (q (q (w 0x118c3968023017a 0xce42c08a750222 0x190c1418a3f17f6 0x63e30b830f0c4e) (w 0x1aca1bbc8e9126d 0x26403b455986a6 0x44e0b081128c73 0x11c234ac0d70869)) (q (w 0x28ea359c3910736 0x1ad622683d10766 0x28e435fca4f1639 0x7fe1cd81fe8dbb) (w 0x12aa370cac103a9 0x44a372c6231936 0x2b82375c6db17a2 0x1c16321897b1346))) (q (q (w 0x1e6a38bc8c3115d 0x16da3a1c0e101ae 0x119c27b473d8e7a 0x1d0c2ad44f788ca) (w 0x10ec457455b9162 0x22c23acc3710e9f 0x1faa3b0c8ad0e9e 0x2654566872d0e76)) (q (w 0x11cc35a83dd061a 0x25fc218882b1182 0x22b43ac876101ba 0x1ebc27b802d1476) (w 0x30c45884170832 0x18dc2ad810d1112 0x13de31e80f51472 0x102402888251909))))) (q (q (q (q (w 0x22c457c84f70c0e 0x13de2ad8005021a 0x22c445684f90e9d 0x230424287048eb3) (w 0x183414b82e90d3e 0x257c232844f117e 0x13c41b884f318a2 0xba645384571166)) (q (w 0x59c3b1cba1096d 0xc6c45f89e91012 0x257c4bf88c10e0a 0xba42188473089a) (w 0x38c06e88a71056 0x115c3ac84130ec2 0x22cc2ad80070186 0x14f445d83f30a72))) (q (q (w 0xba645884f7115a 0x22b417489e10e9d 0x42c0a142e99162 0x78e18781e28287) (w 0x346451d84690829 0x1a8460c8699092a 0x1e227bc409117e 0x58c224833d0aca)) (q (w 0x22c4415823b07e6 0x9ac16a8b9f19b6 0x222445684f70606 0x150c29c85471176) (w 0x1a8431d86370a0e 0x126c51d4079917e 0x19dc2e884651542 0x32bc5e988510892)))) (q (q (q (w 0xb545cf8cdb1a66 0x1a8431d86370c9e 0x105a03cc079117e 0x1a6424a8a3b08d2) (w 0x1a8420480791832 0x44203cc761117e 0x374415423b8502 0xd944fc82c88893)) (q (w 0x13de27384e50366 0x6ec3138b950dc9 0x12ae25587890e4a 0x188c18781bb1515) (w 0x1124516455b8a2a 0x12da224c473090a 0x31dc3ee876d1562 0x336c40481670892))) (q (q (w 0xfcc03c88c10812 0x22bc4568b471176 0x1d22e8c8bf1a1e 0x20ac16980ed01d2) (w 0xc0c1878315114e 0x1e446084090ba2 0x3a626f8d0f115e 0x2d9c07580e50251)) (q (w 0x3a408688b481cb 0xacc25d8cf681d3 0x146c0dd88b30702 0x2e8445a8361096e) (w 0xba427c84570c4e 0x20ac20b88a713d6 0x30c06e874301c6 0x59c0748889115a)))))) (q (q (q (q (q (w 0x22bc22484091012 0x1e603c88c11a1e 0x2782074c1bb1951 0x102403c82ed1a3e) (w 0x336c68788af117e 0x1e645f8d0f115e 0x3ae392878306fd 0x22ca03cc0791161)) (q (w 0x1e430a86370a86 0xb4e07688a68253 0x154a1bfcb251909 0x3ac3ec44498512) (w 0x3ae31386850fbe 0x22b22e8cae11165 0x25e2372c8b10882 0x2d4306475993ea))) (q (q (w 0x105c20c844f054a 0x19fa05ac4bf0812 0x2d2152cd190afa 0x124c2194007800e) (w 0x1d8622088b08afb 0x1d966248cf106f1 0x21a23b7c0ed0871 0x12144db477d8c1e)) (q (w 0x1e4e4c7897e8f1b 0x18dc34b85d507fd 0x1b9445e839b089e 0x302a227c6b50766) (w 0x17a433045d5861e 0x1d9c4c389a112f2 0x121418a84b70ed2 0x2a7445345e98c86)))) (q (q (q (w 0x1d9c4d0807915d6 0x3742f4882a8f37 0x12da3d4c079101a 0x1ea4457847d0f36) (w 0x1ea606e880c8f37 0x1e6c0b384671011 0x115c1f1844f1182 0x1b9445e88b10d6a)) (q (w 0x1e6e68788b0889f 0x28ec1e786b50e2e 0x1572227c3b3089e 0x307c46147178ace) (w 0xf3c46147b98766 0x424169882a8f77 0x202406181670bd2 0x1e422b8467145a))) (q (q (w 0x113c3dc86a51182 0x22bc1d987bb1476 0x22f41f186b50f36 0x1a0a169c8b10dca) (w 0xece2c88a051342 0x183c30d86811691 0x17a64d88c76889f 0x1392341cbb3188d)) (q (w 0xe4451344e586ca 0x169c24d8bac8d6b 0x10ae29b842a8f37 0xb123dcc0651a45) (w 0x17ca073c29501ce 0xa427c47f78636 0x345a402c7430fff 0x278427c87af089a))))) (q (q (q (q (w 0x10245168b4f05da 0x23c3d14805900a 0x185428686db0ace 0x17c134877e811f) (w 0x22ec352863b05c2 0xfd43c688c1011e 0x1acc1ec80770fd6 0x229c070836506f2)) (q (w 0x22d41a9865b01c6 0x105c169845705d2 0x22c40b180790812 0xd8445980dd1056) (w 0x1d0c45e84f9115a 0x1e3403b8a8885d3 0x12a423888c107ba 0xba4218844d0926))) (q (q (w 0x115c1698163115a 0x105c32d87af1162 0x1d0c20488bd00f2 0x38c45380dd1056) (w 0xbb2169c8ad0ec2 0x279c40442e98812 0x23043d7857c8927 0x1742254c40905a6)) (q (w 0x1f5c45a89871962 0x229c1708b1d0ab6 0x22ec3558a9d0c76 0xb4c51684730cb6) (w 0x190c33e84091562 0x1b9445e80790952 0x124e249848085c3 0x229c3e289ed058d)))) (q (q (q (w 0x188c30a86bf1692 0x150c45a80551166 0x1e4321863d18ca 0xf0c09486dc8afb) (w 0x19f417084930afa 0x11cc4588ab10952 0x1e4516843505da 0x201416986e5117a)) (q (w 0x91c38341298812 0x31dc59f873885a7 0x7e630781f885c3 0x28da1e1c6a30afd) (w 0x193c34d89d904b2 0xc3c39d44938d46 0x2940b780808953 0x261c43640818142))) (q (q (w 0x27142db40a58eee 0x8b4128457d98da 0x187c053425185ca 0x2b041ea8c1c814f) (w 0x15fe2078a6885cb 0x17464498a7d1245 0x4230fccbb1249 0x74a13fc5ab04fe)) (q (w 0x23cc4dc41d381be 0x20da351c28d153e 0x135a35fc7f302c2 0x2840b846dd9a32) (w 0x1b74667824c8dcb 0x1ce629c84bf1a32 0x82c1a383491139 0x8942cf87970e16))))))))) (q (q (q (q (q (q (q (q (w 0x111412185c1075e 0x2d2455c8ba50792 0x2d6c34283370c66 0x268439787b70fa2) (w 0x186c38789ef0e32 0x82e321860f0cb6 0x16fc1e4844513e5 0xcdc5ad86850486)) (q (w 0x26843df87370c36 0xebc32d8ba50f6a 0x183c5a486431572 0x2482121c7b7130e) (w 0x2d5c49f43478526 0x17ac59689da8693 0x4722cfc61b0bf6 0x71415c411d8a72))) (q (q (w 0x1d4c34f41c5856e 0x197a2dfc6410bee 0x290a2e0c337044a 0x29a3a1c2830636) (w 0x96408d40a78c5e 0x966071832a8237 0x1582195c4970f51 0x104434a45618c2e)) (q (w 0x1a563168b968823 0xdb23a9c46516a5 0x1a84269436d8c52 0x55e2aa815689a7) (w 0x129a3b0c617198d 0x18ac1a144a786e2 0x1e4e24d87928687 0x1e7a3cbc3d10f75)))) (q (q (q (w 0xa0c01c479f8aae 0x1ea62898b748073 0x5520a2c6210289 0x188c1d941558c2e) (w 0x1a8e58386a28767 0x1a0a280c6150a01 0xbb43ad46838c56 0x1eee3148ce88eb7)) (q (w 0x33a083c617020d 0x18a46a440cf8c5a 0x231c28b88ce8fd7 0x1c1e5b48706900b) (w 0x5ee0bd82390271 0xc8203fc07f0271 0x283c2c641398012 0x204428b88188473))) (q (q (w 0x2026005821a8b1b 0x13a6321860f09d1 0x1dca412c20d165d 0xd361a6834f0b8e) (w 0x171e32284450cc1 0x1e52413c64315c1 0x3aa415c0d701c2 0x3bc164483d861e)) (q (w 0x1e665c807881df 0xcba427cd330601 0x1f6c5ef432f8292 0xc3c3c487850e4a) (w 0x217e1418a7490b3 0x175222fc52708bd 0x28b2435c4ff0b1e 0x12aa436c4730186))))) (q (q (q (q (w 0x14545a044ab8b22 0x21d61b084f890df 0x1ed43928a051301 0xb94535487b8f7e) (w 0x18cc4ff873a85cb 0x1c9439b878a8e77 0x21fe22089148f17 0x2f823f5cc450fd5)) (q (w 0x168c1bf488784d2 0x126434d437f8d4a 0x10ec48a48898caa 0x87a44ec937111b) (w 0x277c54f82e7104a 0xb9e20682910d86 0x1b0e5a7860b1625 0x229e03580650eb9))) (q (q (w 0x1d7607080d70eb9 0x2c6c5fb860b1905 0x22ce44e8926915f 0x17b467c48b58eba) (w 0x18843cc86330bde 0x1b0c45a48b78376 0x249a45ac0ff020a 0x21fc49b48bb8876)) (q (w 0x22f616c896b10ff 0x4c417348b5916a 0x131a173cce313be 0x278431e84090262) (w 0x229c0b8843b124e 0x220c43f896b05ce 0x40448a88b5126e 0x319460f42e7917a)))) (q (q (q (w 0x8b41a081230142 0x2f541808099089a 0xa3c0b888250d66 0xb465282ab0262) (w 0x3843ae83b7005e 0x3d44f084f90812 0x22cc45a82e701e6 0x22ca091c87f12d6)) (q (w 0x30ba116c12301ba 0x2f52173cb4f004e 0x2274493840903da 0x22d4091816b045a) (w 0x18cc4ff81128247 0x2962116c30d0c42 0x1d762b382ab030a 0x9942b9839d067d))) (q (q (w 0xe7613682fe84cb 0x22c445681290e9d 0x16540db84e68253 0x21fe14481108e9f) (w 0x1fc1088237026d 0x9ca03fc41d1326 0x1aac31b413784f2 0x9ce31a8c54846f)) (q (w 0x9e63ef87370951 0x304a1ddc3bb013d 0x2c840ea48838a86 0x9e4575445588aa) (w 0x22766328c3c84f3 0xaca453c30f022d 0x6ec28c879917ea 0x1e663df8725061e)))))) (q (q (q (q (q (w 0x188418681611405 0x122e1ec848a82c3 0x3aa1d5c3ab1509 0x167e18781bb0b3e) (w 0x22b6187826b11c5 0x121458180af0e01 0x6d40eb864b16be 0x260c39789db056e)) (q (w 0x189c23b870b0dae 0x268405c891f11c2 0xc3c135833d0e5a 0xa2438340af8ad2) (w 0x2e438680af0bf6 0x189c470891f08ee 0x1cb44d0856b0ad2 0x2464187826b067a))) (q (q (w 0xd2c16c80fa815f 0x2c4406180a9124a 0x260c4fe82b71606 0x1b5c19b872d0e62) (w 0x9ac470891f0e16 0x15a418786270a42 0x5a43f8816302ba 0x246405788ad0252)) (q (w 0x308c1a580fa8153 0x2c44061892505b2 0x1f6439289fd056e 0x2e405440fb8fbe) (w 0x189c29080fb08ee 0x5742b38927061e 0x5a43f881671026 0x246405788ad0252)))) (q (q (q (w 0x29dc35d89248153 0xbe405482810bde 0x59c45688130252 0x9ac2b380af124e) (w 0x246418786270a42 0x2be16686a28153 0x8c06280c90181 0x160453a80b98222)) (q (w 0xb7207dc30d0506 0x6d607e80ff00e2 0x294a17cc40d17ed 0x2e121a5c7190f16) (w 0x2edc57746bb8936 0x1c060708c268daf 0x1b0a383c8490251 0xa2c22446c381e6))) (q (q (w 0xa3416682aa8517 0x1c2e069821a8893 0x185c3c5c6431461 0x22c62d1811c915b) (w 0x13e2459c4951019 0x22cc5ea48b5994a 0x1bce14386f2917b 0xb1a340c68103f1)) (q (w 0x1b8a45fc049008e 0x256c09445618ac2 0x338c333834e8dc7 0x117436f48c1882e) (w 0x12fc5e2824c8dbf 0xb6c58d48c58a72 0x23160d688c491a3 0x234e1ba8051184d))))) (q (q (q (q (w 0x1dcc05a8d190d19 0x102446984a710a6 0x1a3625f853911a2 0x12fc34681b11569) (w 0x10b455c468d8a72 0x33f44644773866e 0x1ba2346c8cb0d1a 0x322a374c5b5041a)) (q (w 0x2b1c4738361077a 0x2be21dec539097e 0x2a346c68d0a72 0x87446c435f86be) (w 0x43444588d5111e 0x2922429c68d119a 0x374195897705da 0x232c46d803d105a))) (q (q (w 0x223c46c84091376 0x234634688cd1116 0x237c140857f12bd 0x10d417684f11196) (w 0x336c405840904d6 0x233446a888f11b2 0x16ac1b8879289e3 0x11944b188db0aff)) (q (w 0x25dc27c88cb007a 0x13c406e882d13c2 0x214c46488d10c6a 0x233451c888f11b2) (w 0x43444588d50d1a 0x23a438b88d889e3 0xf409445ab8a42 0x209c46c8c91098e)))) (q (q (q (w 0x261c3d385ab11b6 0x57425b87690ed6 0x2d3c20b810508ae 0x35c06e834d105a) (w 0x1a34466800901c2 0x232c1f9810d1116 0x13c431e88c711aa 0x23d427c434d8812)) (q (w 0x1e8a38bc68d0ce6 0x13cc2d58201049e 0x1214461845711b6 0xd344168473082e) (w 0x2334204871701ba 0xfcc086888b0d1a 0x18f446388d51196 0x10ec464420189e2))) (q (q (w 0x80646388cb0402 0x1402127c05f08bd 0x7421a6caf508ae 0x10ec48841d1864e) (w 0x1c5a279c93309e3 0x13cc49185ab81c6 0x16ac10047178402 0x80416a87168b57)) (q (w 0x1da621d891a8e2f 0x224a3b5c2d50401 0x24523c9c8910876 0x16aa405c909111e) (w 0x38c35148278ed6 0x241410e880a90a7 0x23460ae8b769017 0x1cc43f886fb049d))))))) (q (q (q (q (q (q (w 0x36c07f88d102da 0x24a4135803d106a 0x249a127c21d11d2 0x93c21d88df911e) (w 0x4343b588271016 0x93e10087170d1a 0x320406a806b0435 0x238e0b78bbd020a)) (q (w 0x209c405824f0ed1 0x93e38b868d021a 0x43412788270f25 0x227433788c0849f) (w 0x74c22482a9153a 0x74e0948009051a 0x1acc25284f50d3d 0x297c42486670582))) (q (q (w 0x11243aa834915f2 0x263414681d112ea 0x93c09481d30012 0x434346876b104e) (w 0x261c52a41d18402 0x74e2b386150eee 0x1e8c0f5838b0ab9 0x6140d981d30df2)) (q (w 0x2a7c1908a570582 0x24ac2b385210012 0x241c44a826b051a 0x196c35587e483d7) (w 0x87449b41eb83d6 0x7ae429891903d6 0x246410e888f126d 0x7ac09488950b56)))) (q (q (q (w 0x43410087171256 0x80416a81d10d1a 0x7ae29e8af883a3 0x74429e8af91195) (w 0x7ae0f581d08403 0x802127c8030251 0xbb44af44a58876 0x20b406e84f58656)) (q (w 0x102460888db007a 0x74434684a51192 0x299409442018402 0x74429e8201094b) (w 0x170c20b41d1918e 0x16941b885028403 0x7460f581d08b57 0x310a0f5c10d1149))) (q (q (w 0xa0c02145c387ee 0x33fc032834e8d1b 0x30bc20b434f81fa 0xc344e3471785b2) (w 0x3742398847096e 0xdc417681671186 0x1194236895f1046 0x115c48b83f30d56)) (q (w 0x9ac0e885790826 0x7ae0f5893912d2 0x18543bb8987151d 0x87435547698ace) (w 0x7ae0f58929021a 0x75400682d9052d 0x328457181d10562 0x8341088b0d0cb2))))) (q (q (q (q (w 0x2c6c26c866b0b16 0x7ac25f8539023a 0x15e41db841301a2 0x104e16c812883d7) (w 0x1e22c5c969111e 0x11b449c88230d1a 0x251c452858b12de 0x18dc31d8cb10a82)) (q (w 0x15e40e8896903d6 0x150607c893883d7 0x32e409441eb83d6 0x15bc0f584f88af3) (w 0x8061008bf683d7 0x2c22b7c30510fd 0x1c2c07f458b9312 0xcdc11f80ce8cb3))) (q (q (w 0x1dae51489e0819f 0xce42f8872f130e 0x3ee30b816301f6 0x22ca3f2c49f01c9) (w 0x17c42218bd50186 0x21aa401c30d10aa 0x28cc3e281b31342 0x1582405c6431692)) (q (w 0x115c405456194fe 0x1a2438f8ca69017 0x10c421a84730186 0x30c0884827861e) (w 0x30c0d98c249093 0x86a429cca714ba 0xe2c0f7486b81c2 0xadc14582b290ff)))) (q (q (q (w 0x3412145c2b10166 0x17dc32485990b2e 0x2cc4e7868916be 0x1ddc39689a10562) (w 0xc3c0f546498e5e 0x2f4436d489d83a2 0x87448c48eb873a 0x4a444789371702)) (q (w 0x32c465c89331256 0x20dc18188951822 0x43444e81d1061a 0x115466186e09203) (w 0x1467f809688ab 0x115406e87e502b2 0x47400d869113f6 0x12fc29c8b1b1a02))) (q (q (w 0x19f4158888f1256 0x24dc41b81d1112a 0x25e35289330d42 0x11563ca82911905) (w 0x2c3c0b688eb0fe5 0xa3c1724921906e 0x6cc0d286050c12 0x7bc22a80dd0fce)) (q (w 0x1bfc64080ff020a 0x23ac36d88150f56 0x2254499826b00be 0x11520d2c9071256) (w 0x1fcc172cc6318ea 0x24ac4838921034a 0xb645328b1b0a0e 0x24dc49980970252)))))) (q (q (q (q (q (w 0x20dc48086a10d4a 0x744181889d061a 0x1fca04bc009021a 0x159c13582e50b86) (w 0x24ac44781290a42 0x69648388951266 0x1fcc172cc63115d 0x241c0d288370dd6)) (q (w 0x2c6c495888f0252 0x304449988e9126e 0x4c0e941a5912a 0x1cbc4c38013814a) (w 0x14840d2815d067a 0x23a449589370ace 0x3044499826b1636 0x1d1c49540a5912a))) (q (q (w 0x2254608893304d6 0x29416c81290506 0x14b42e541a583a2 0x61426c89070aca) (w 0x1ccc4f787a7053a 0x24dc19b86170e5e 0x14e408e89bb0b1e 0x4a414181a5097e)) (q (w 0x24cc13580a505b2 0x19f40e888951822 0x24aa052c10d012e 0x9ac35581411962) (w 0x74408688950b72 0x47605281eb0cb6 0x82413087470ae9 0xf2438689f30f22)))) (q (q (q (w 0x2c743428445075e 0x1f7c5a4865f0283 0xa0c30b834b0fa2 0x2cc26f8a650252) (w 0x225449780970562 0x190c0e88627021a 0x24cc29e80a503d6 0xa0453b411d823a)) (q (w 0x30c65382b70252 0x160c64541a58c4e 0x20345b3835f074a 0x19b442981a506e2) (w 0x74453286370252 0x1a220d2c539097e 0x10940e9c1b317b6 0x29940948b0114ba))) (q (q (w 0x14e425f81eb03a2 0x11cc0e98a5c8413 0x246453281a50252 0x7ac25f85390412) (w 0xcdc39689a11306 0x2254684893304d6 0x19bc26341a583a2 0x32e416c89e10812)) (q (w 0x8263058d0283a7 0x299410e81d31231 0x6944958d250252 0x74419b872f13de) (w 0x2254684893304d6 0x434052811d126e 0x2ae204bc0970012 0x1f7c5a48ba50282))))) (q (q (q (q (w 0x189c321834b0fa2 0x185c14182b10166 0x27cc22386d2814b 0x2d9a08ec3c90f3e) (w 0x2d0c553414190d6 0x86c5898c630502 0x69606180d301b2 0x29742cb81b91719)) (q (w 0x260c4f78b1d0baa 0x1f443ef80ab0aaa 0x2c043b9872d0e5e 0x2cc135855f0696) (w 0xa0c32186270562 0x154a01dc03b0c2e 0x191c52d82b70156 0xa0c15880b30be2))) (q (q (w 0x74e45a81288373 0x32b2130c211052d 0x243c3708a650b0e 0x14e46808c8b049a) (w 0xd7e0e882b1097e 0x2641ff86e50209 0x20946948005005a 0xedc0958201169e)) (q (w 0x102426388af173e 0x299458d810d13c2 0x50406b8b668133 0xffe06e8ba88283) (w 0x8aa223c0c305d9 0x159c009422b8816 0x30440f54013930e 0x25c58d8d1288ab)))) (q (q (q (w 0x154e30b812905b2 0x2922bac16d0f71 0x98413f4583861e 0x174c35588c504c3) (w 0xac426c8a650c6e 0x14e425f810d03a2 0x161e00680971926 0x7ac38789a115d5)) (q (w 0x4a413f8283053a 0xac410881a7052e 0x25c64984bf03a2 0x6b20d3c185001a) (w 0x4342c381a714ca 0x312a0d3c5390cb6 0x8460e882b116de 0x317213fc2d905c9))) (q (q (w 0x2cc392834b0d2a 0xb96141862d0562 0x1ce224cc499180d 0x29941c88395021a) (w 0xac45b78005034e 0x14e425f810d03a2 0x29920d3c0971926 0x69c68943958a72)) (q (w 0x246a0d3c0970aa6 0xeea1cac1a7072a 0x22412685870762 0x5743f881851442) (w 0x1c645bb851114a6 0x2c8406c87ab0e6e 0x24145b78037000a 0x12fc0e8865b0562)))))))) (q (q (q (q (q (q (w 0x246c649858f0a72 0xe540948617012e 0x69c449892304d6 0x2260d38835021a) (w 0x16e44ea858303d5 0xeee32d81d109be 0x13640dc85650ee5 0x6140c581871306)) (q (w 0x157c2c08a750e5a 0x224135830d02c6 0xa0c30b83bb1246 0x12fc29c83950252) (w 0x69c449891f1236 0x22604b810d03a2 0x1ccc3d380610b9d 0x9ac2908567067a))) (q (q (w 0xc3408688930112 0x18604b816303a2 0x16020d3c53d14c9 0xeee1418395831a) (w 0x18449181a70252 0x22404b830d02c6 0x1860e8810d1126 0x2b7c2f283d117b9)) (q (w 0x1a9460384990b46 0x2943a381eb04be 0x22404b865b09be 0x18441a810d1126) (w 0x744141853d0b72 0xc3c1bf81ea80c3 0x14f404b81d10606 0xdfc03084a486ff)))) (q (q (q (w 0x4c3d140618a7a 0x159c48283f30aba 0x224c03089230a42 0x1860448097021a) (w 0x1ae224cc16b1391 0x1cbc4c380b10876 0x2d0c24c8461067e 0x1266261815d02da)) (q (w 0x34c3058b4f0435 0x41407f8c810fce 0x126626181290932 0x43424c888f09e1) (w 0x12660448061012e 0x5b463a8c630cb1 0x43424c8be88aa7 0x2fa224cc061012e))) (q (q (w 0x22404b810d111e 0x126416c812900c2 0x25c27880608933 0x92a24cc4990b0f) (w 0x2cac18685c382c6 0x179631682b11082 0xc340b180cd0221 0xa0c2f2888f1052)) (q (w 0x2d9444845e58c5a 0xac4059843b121a 0x43404b808900c2 0x9fc63e465983a2) (w 0x12642f2812902ba 0x43404b808900c2 0x9fe2dc865903a2 0x2bac22a45878b0e))))) (q (q (q (q (w 0xdfc19c872d1342 0x74403080970b0e 0x1f7c39b80ce8b0f 0x2cc5758669014a) (w 0x137c22a865b0562 0x184044809703a2 0x14f4252837f04fe 0x18424c884080c3)) (q (w 0x25c13f858702c6 0x318c640821480c3 0x18e2044c2d90e56 0x1a441d88141000a) (w 0x32c43558d010b5a 0x20e425f85391926 0x31f40448129111e 0x43442088291002))) (q (q (w 0x574030865b0012 0x225a067c09702ce 0x32c401d82158ace 0x1aac313830f115a) (w 0x5043f2847303d6 0x196c0e8810d0012 0x57467f427f80c2 0xa4013824c8763)) (q (w 0x1fa444787f501fa 0x43406e827f0762 0x25c0b4815d00c2 0xb6407f424d8252) (w 0x574030824d01ba 0x32e40528128849b 0x1f940f586ab061e 0x227c3fc80dd19fe)))) (q (q (q (w 0x5740b480cf049a 0x25c08681d109be 0x33e030865b0012 0x7aa126c65b0b05) (w 0x137c094824d173e 0x43444f806103a2 0x1aac104899e84ff 0x43416c8cb91636)) (q (w 0x82603080dd0cb6 0x29e21d8cb9f00c1 0x190c658803b042a 0xec40f586ab061e) (w 0x824094827f0c2e 0xee32d81d1021a 0x1e9c2c780371065 0x2ddc41c87331926))) (q (q (w 0x20a41358097111e 0x26427c4209821a 0x26616c8cb90d56 0xec42082090252) (w 0xee06780610cb6 0x10d428180c30de9 0x19840dc8106819f 0xac40598881199a)) (q (w 0xa0c53a85810046 0x2e944f7872d1306 0x185c19c872f130e 0x118406041078cb6) (w 0x8c05580c9020e 0xa0c1868a750b02 0x1daa060c1630c2e 0x261c060824b0be2)))))) (q (q (q (q (q (w 0x4a430b83390e5e 0x58c0e8830d00c2 0x182083c0970076 0x41c04cc65b0132) (w 0x1a441de8140820f 0x324c65886ab0373 0x18404b865b0012 0xeec04c81288413)) (q (w 0x41c44f82091282 0x43401d830d02c6 0x69c01dc09703a2 0x4d4304880a8133) (w 0x28c1c9814f16f6 0xff403d8b670aea 0xcac06e8a9719fe 0x20a43f488070b56))) (q (q (w 0x137c33480a50366 0x16e4030865b0012 0x45c14186150a7a 0xce40b4816302ba) (w 0x4a404b833704be 0x43401d837f0132 0x304401d407b83a2 0xe8c123811c8147)) (q (w 0x2a5c4bc8685166a 0x16ac19589a113de 0x226c414872d0e5e 0x19a4052807b0366) (w 0x7ac3138643007a 0x26409482830146 0x43415880b309be 0x18404b865b03a2)))) (q (q (q (w 0xec1bf853d0b72 0xcac2e986dc80f7 0x16ac25f8c931962 0x2940d988971052) (w 0x2994094803d0cd2 0x196c0e8810d09be 0x14f42dc8061012e 0x115403d803b06fe)) (q (w 0x15940b9403b8076 0x186135864f1886 0x312424a8cf104e5 0xc0c1868b8280f7) (w 0x1ec2bf85ff00c2 0x193c283890907e6 0x225c54c88e91376 0x43404b89451282))) (q (q (w 0x304433e803b03a2 0x32c44dd81b880c3 0x304403085391926 0x982030c009012e) (w 0x844462835b001a 0x29944dd83bd06be 0x12fc08681d10562 0x22c404b8c930a72)) (q (w 0x87448d407b8cfa 0x18403d89450133 0x20e2030c03b021a 0x6cc0618aff1442) (w 0x1a142fd82b5056e 0x1e840ae87251342 0x14b41c485df0f56 0xf5c18786270562))))) (w 0x7ac04b826b10c2 0x1ee2c781d100c2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,421969742839352174943318742096617521856516),(3,8523427206779433664659),(4,163),(5,119860593524869),(7,2150173131189928875084353894891550),(8,119860593524871),(9,1878069771674386533),(10,119860593524883),(11,126457864577158),(13,9482761497894420971616),(14,77078356174462170967818414),(16,886396201694690895436865437737),(21,125355601207437),(27,111225344864155832655675433),(28,886454532439467932373360123908),(29,16711999613),(30,69825498357791),(31,886400735277397600362601693191),(33,34155881083294467783729181),(40,70126220951332925597876375),(42,126457663250599),(48,140204444541028),(58,8486470663285670854790),(59,936835043887792261),(60,140754199478324),(61,616566381405169420298749550633),(63,5111711979630605231682300733964432),(64,515044718053547153251739172996),(66,4686036011203483729982),(67,7181353014),(68,1121514516863254673),(70,4422080338314117699579800034803847),(71,37783101291044111924101137),(72,72845418376549429549342860),(74,8191286701821508419719),(75,16711999584),(76,1139536064412975204),(77,673467491848248150193405566990),(83,139652339015799),(84,529876724378370630681973153833),(86,126458267099270),(87,12282405014),(88,208915598770268),(89,1491011),(90,69823915677937120580886660),(91,1117020816129425449),(92,2393477854420343357939165729882133),(93,118209647952019),(96,37783101263997224049958935),(99,14647106643980540108804),(101,6789163017631221293095),(103,6288136306716938574234427721236535),(104,17047003262),(114,8523395679379462021252),(115,968375087236694163),(116,4685936917164583100448),(117,314473646274736963220564008998),(119,7932955736241568268423),(123,4612194981816908029988),(124,139654150996065),(125,532351999403524079085009756188),(132,4686035995256873549846),(133,2150128559605231334346751075393563),(134,16711999657),(135,1000291218965223362776088805398),(136,4353710854812276621334),(137,1441185968370737169),(138,67103316016394208050987140),(141,1080995317175402687),(143,828750297198477328),(144,1679539),(145,16912916604),(148,1474612),(149,1148544913002610895),(150,4353679328514568093727),(155,1085469776657268881),(156,140200551833772),(158,38387674881315867560681513),(159,2535563671855190644012429787316228),(160,1040453574143000708),(161,26125523834744543262775689672621798926481331822614),(162,11843354688055209811990),(168,77078245444448234050519202),(169,4422035766125953499335997233741966),(170,1878069770264682532),(171,37480722248663321169739820),(176,36574286196931569339588625),(186,14093884496543895789647),(187,13245334269153927553118),(188,68629589690347990210229843445890564146),(189,76171182140351088638034077),(191,279807698175895001061283725344),(192,111225344864159682825822285),(193,4685981958111477760031),(199,38388006936194704312893469),(202,51177630844841241789245522049671249926),(203,10773389486384832880644),(210,39880572285097205215309186641835778089),(213,140202162643094),(214,810742502202318980),(215,1026915284316102788),(216,14429757573),(218,9150404814658904178833),(225,262460819745340580137078677510),(226,6288274921542192697173355966676998),(232,16711999542),(233,968377286326796340),(234,70126220951332925597876358),(235,279807395833728110513388732462),(236,1035923583082487942),(237,1035927981732978822),(239,93393320049403090404974596),(240,767571185743399682469947285513),(241,38387564200851427920633894),(243,1319590975911280644),(245,139654688727166),(246,120410952949910),(249,170981641928745),(250,277331515939669825596911108140),(252,1711437685778751596),(253,314473344338429959794820833318),(255,9445881515601102094555),(256,125358420115613),(261,93394205601241306692567093),(263,4686036011203685048382),(265,262463237744567271133242507268),(268,314468205850073573737623715848),(269,9798992004),(270,139103523110999),(271,102266259734690),(272,139646433435745),(276,11843381719552337100862),(277,1794205),(278,36574286156372233718849553),(279,9445872477612233072813),(283,1144052860529279208),(284,633901471333153050184327495877),(285,6604465837232600907798),(288,14094753694022032605231),(289,933445177628180501812059029557),(292,108203214755541699262930991),(293,4353710854812477947926),(294,38388006963242140734758953),(295,136904768413748),(296,105016045478050),(297,14093884498193632993367),(300,100615448461398),(301,131957436235919),(305,1842034377115516977),(306,4612140932570307436576),(313,631424987086797864001653383302),(316,38388006895679899986894865),(318,140204444623031),(325,6287839163020111044943508718927876),(331,837769598330101906),(333,169328347742228),(336,11363649242107862130708),(337,3137905),(338,8892371100950639263949),(345,1396149973036613654),(349,11437512780696078565398),(350,6715326481396899692597),(361,14905469169393964777511),(367,463021614547717266309927780396),(368,63477898356985088577031112086896042078),(369,37783470270965980770877486),(370,71946818293842179709145534562295758852),(371,101167217582213),(372,14430101654),(373,14020097521897922011165),(374,118211594543254),(377,125909316911319),(378,8449437548707872874653),(380,15302025348),(383,175925081907217),(387,175925820129311),(393,13577375657532561621039),(396,63140865388220205712173265938429624349),(399,860288145685758111),(400,1148522920622260386),(401,9408699764088759378066),(402,1148540514217484384),(405,14698602655),(406,118209849516192),(407,1144019320927690903),(408,9372067486369129414806),(409,9445872513900143747292),(416,126458737123534),(417,31133566412668951580811305),(418,262474421489161483201370275844),(419,860288146155643045),(420,100617461973151),(421,130870573927336648942985257),(422,15385147564608570433577),(423,7785255670216062550161),(424,963863238788849750),(427,31133566426180849974550569),(428,980486596373007170792585642030),(433,125358017388676),(436,38387564232372773464571935),(438,108203030288100962368938063),(439,124826276857169123925016614),(441,1139547611097129129),(443,1148554806526181472),(444,126457663250566),(445,126458200121478),(447,136905372786751),(451,824256598410518567),(452,111225344864159682557190192),(455,15053020595190753755202),(458,37782658384512368349880352),(459,1720444884563640379),(460,932334193106534532),(462,175929443983377),(463,1144052860529279159),(464,65894242622850078675615876),(466,119860593524832),(467,933444573054567718107344601165),(468,13245334264205454065726),(469,14020088513050675093573),(470,1144014372185038888),(473,124826276857169123924820030),(474,1144040757646008425),(476,1153060609539834076),(479,2072795),(481,140204713058509),(482,122060220588179),(483,15638085797),(485,139653412757623),(486,19608405122490663825724948916166008870),(496,628945478939383576167573602446),(501,125906363785349),(504,1022576255735541137062188507191),(511,118211393142943),(514,3984960646211910934569),(515,108202919607636519910301769),(520,14430027923),(521,16711622708),(525,14765711556),(532,103367696007569365902344214),(533,1085494519158989007),(534,3121473),(543,125352446558295),(545,4353679326864830865430),(547,118211594543127),(548,12282405028),(549,124826092304153396034289690),(551,572025880273813596),(552,1794203),(553,1441205210763886623),(559,89464237222577361335427080),(567,9445872513899338244253),(571,14093884494344469831742),(576,1144036914993152158),(577,106389051208812818512216095),(579,2576128491667288936085707345477676),(581,15436669071),(584,4612194984565083021344),(585,9408979020803647176866),(593,37783433390979284707196964),(594,16712007732),(595,8560329705974398599375),(596,11806488217656794357777),(597,38387564200851425773150249),(606,14093884489946423025695),(608,15436906723),(611,1049454174516215989),(614,107598678045244540498288645),(617,77078356174431381488050338),(626,108206203191135883687157858),(628,63140905975324751721832615431750762542),(631,175928370511903),(632,131948912320599),(633,16107044951),(634,1026938926634623126),(635,59487313999912299240833095701996822626),(636,1761476),(637,633902377990552206066352316566),(640,15385147562958699012137),(648,175928370339857),(655,175924612161553),(657,125352446599264),(664,103366442524832),(665,1071984270166999175),(666,968375087236792486),(672,17047625854),(679,1657456611449176161),(681,12349333649),(684,59543433993680521085132832),(685,4685981958111276490793),(686,13577312604388730732585),(687,175929444253737),(688,4237311749177297981555786200275051154778791982),(689,14093884498193834369118),(695,531457195313987606),(699,11437445230550093045801),(700,17181909044),(702,38387564200851427920756767),(704,4611965270744698748960),(706,9335097462319832473764),(708,1080994217999302828),(709,194072191795292),(710,1035913684323213340),(719,38387859380283454536474665),(720,13208364209366677250121),(725,8892375605649576943782),(728,1144046262788341966),(729,1080995317645164718),(730,1144046262788145326),(731,13208440776058035019846),(735,7261734054629726861080875672330310),(736,114859759342613977125863469),(737,35666890626235277330604054),(739,1711436585662931035),(744,732933046702085125956226564104),(746,1720444884832075831),(747,15385147558008279416877),(755,3209981195945246973981),(756,2576165636820861038088427181686846),(761,4686036011203080994878),(764,69520835582720337681768598),(767,1026940575633997924),(783,16644751480),(804,53337849484125658268399119221005991991),(806,326710787595978910934708934924408521375886),(809,131956831363177),(814,1819524075560099884),(817,93696104915636158239940630),(818,36574359997418663529668637),(819,14765301893),(820,4686035998005652791334),(825,15302582404),(826,10920981455021548027940),(829,1153060608666992797),(831,1085497268072390852),(832,38388007003783337568206952),(833,886458763716739102561779728391),(835,9150666049822886010953),(836,1720444884026638398),(837,4685968442362444513312),(838,34155881083295567496683549),(842,11437373169107428777991),(844,1153061709319626942),(849,101167352160406),(856,1751936540138848260),(857,138553297854620),(858,139652943683742),(859,1787965337157812228),(860,1080989263283986504),(861,9408956492909435781240),(862,1823994134176776196),(863,86871083057185),(864,7261652348470038079608838326902822),(865,828761847373045893),(866,15385147571205036220436),(867,3514653),(868,11843318661460032880688),(869,1396163716931960851),(871,309519165997544756919495245870),(872,3481873),(874,131952670801969),(875,7748766872050815147554488925798470),(876,1693419987324936247),(877,13577366650332836864017),(879,2576175538225075449395465035399212),(880,574474002033391397286920388742),(881,633901773896662832674883518516),(883,3547423),(884,42207857236282629327687354801838260392),(886,1720444882952634419),(889,1032478869355459468289835966483),(893,3449129),(894,1121523858617925672),(895,3547433),(896,127008023134343),(897,1026941675414061188),(898,314474553079768622890031177759),(899,1148555906038071348),(900,1842030525603495980),(901,87421308944516),(902,14942340130748496445506),(904,314472437570291788827159412772),(905,1144036915731349662),(907,136903963091108),(908,3547445),(909,2924855),(911,3137847),(914,3547447),(915,108203399286036679835312166),(916,552159645380695914853813379110),(923,3547457),(924,5050891988826462662457761843183748),(925,299617157098853710878579433489),(926,4686036006804967432262),(927,3318085),(928,3449161),(929,38387896201687066527186975),(930,968375087236645000),(932,14610298737421724516418),(933,572025877991522335),(934,756685010740740136),(935,886400735609443500039457857577),(936,3383639),(937,1153060608466002139),(938,1026921332502495364),(939,20771337609745775615891122542405337132),(940,38388006990259340922191904),(941,1035946125889372310),(942,3732411555167939847014919476912220),(943,945851176566060885467527635054),(944,11363757328498919055401),(945,2576106208444534829790038247866390),(946,9408875427566655824078),(948,126035128889807458127282244),(950,3514721),(951,8191322758108935544991),(952,208915598762037),(955,3416421),(956,3449189),(957,3481957),(958,4612231011160595619869),(959,31133566412661804285370376),(961,3449191),(962,3481959),(965,38388006990271438637482046),(966,314474552489432272435614580767),(967,17614319690372888063741565640026431525),(969,117659019255848),(970,80273342496864),(971,14430118095),(972,933473892936837314568285249577),(973,1148557009375387855),(974,14499618258134516482092),(975,33854018585804027250196524),(979,3481969),(980,124826276857168573095288894),(982,124826092412252981700476978),(983,1720525),(984,4169419053361137000486),(985,14020556928097073471604),(989,1029999361982862476944028876841),(990,762603104460553606615871422470),(992,881506399539414137166392369193),(993,125352446599209),(995,1720444885033213983),(996,51177630859696522260652070948608983044),(1001,3137845),(1002,6247269392052798127521004553142278),(1008,88521356574736),(1009,88512699531280),(1013,421967749342211455522458759613479662010372),(1014,15385052987364913618985),(1019,38388007003775639509983263),(1023,14429528197),(1025,2843688053165772835528431565428908416806674461),(1026,1035927977974374454),(1028,981897982155833478),(1030,122060489285782),(1031,1117012568181407864),(1037,10920940892388331790341),(1042,138551150108828),(1043,64987511328579828742283317),(1045,118207634505824),(1047,14899929271),(1048,711649014467035166),(1054,38387896273771601955577894),(1055,1387137825308483604),(1060,5571448169104866164768),(1062,126458266828947),(1063,76169374143240391424721052),(1064,1148557009912176828),(1066,4612235521360111583261),(1067,279808000370424893023302664236),(1068,13245334266954702577686),(1069,887309742778802308),(1070,16712081577),(1071,4279923878517639741460),(1072,572017632325533727),(1074,4686017994055791935519),(1076,4464634540572782354461),(1078,14429184023),(1079,111225861386506744732450857),(1080,136904567095465),(1081,1720389),(1082,15369691269),(1083,9408956496205822992504),(1084,287233222680611878381157646344),(1085,933442456770242035414397665302),(1086,1148554810351878313),(1087,89464347939081595727978534),(1088,4612208498112744235040),(1089,140204444623077),(1090,1867923),(1091,31434358890913976117501960),(1092,1153061707037786271),(1094,138546787393623),(1095,563012082606710825),(1107,1441221706256932893),(1108,101167352135815),(1109,314474553264218049226603929629),(1113,140202431144086),(1115,314473343821916608937186484265),(1116,108202919607636518030991401),(1117,1135024762163830857),(1118,9408974502909562814614),(1119,855785096552194183),(1120,120957353345158),(1121,14899929286),(1128,175932665897001),(1129,574474002033395903085571014791),(1135,76170222351147474696445993),(1137,1121497474567217297),(1139,76171182117838041390874757),(1140,140204713124024),(1142,10920940906132227260433),(1143,101167217844371),(1144,851279847053607069),(1145,77075810226508334890238102),(1146,108314244595845),(1147,4464643554372395450400),(1149,1116972980930379896),(1150,118211594215559),(1151,13134545706772720951337),(1153,1144031963700273247),(1176,1139514621721690274),(1195,77075810226509984157679766),(1199,125358957019342),(1201,1026940575633998021),(1208,175925551693855),(1209,175925551685661),(1210,6789217068525882196125),(1211,16980304077),(1212,14093884498194169839678),(1214,2353039321721917269672125079879748),(1215,1148536116574019782),(1217,3383607),(1219,3416445),(1223,1153061708313116883),(1224,1459226207484157956),(1226,1860056471401062422),(1228,11437512784544503603222),(1229,38387564200843728721977375),(1230,991319),(1231,140202162667679),(1232,3383679),(1234,4686036008453496561695),(1235,83021986971678),(1236,3121521),(1237,1139547059999326328),(1238,1148557009912430812),(1239,108203214782563847118823494),(1244,1144015472704266390),(1245,140204713124072),(1248,9408668240539762811030),(1249,9408668240540568117398),(1252,85768417239068),(1253,15827743316089871400992),(1254,14130642861308592652320),(1255,1720444884831944759),(1256,3137857),(1257,2629943),(1259,2531625),(1261,1396185707164614694),(1264,1802455),(1265,77380661434346622716108958),(1266,131949516365865),(1268,16980263069),(1269,139650191056927),(1271,3416373),(1272,262463237744553761983627837444),(1275,139650191532151),(1277,88521222914078),(1278,3449209),(1280,131956697145449),(1282,3383655),(1285,950360688727212182),(1286,101712879419432),(1289,12349145111),(1290,118207634505758),(1292,100617462030469),(1293,1441221706256875551),(1294,107601666485341776270606372),(1295,37783433390979284707082260),(1296,72241841050081336164081814),(1297,963849490866249769),(1298,1761373),(1302,14899929238),(1305,38388006981251041686077478),(1306,14020088513050675257377),(1307,1153061709319880926),(1311,571987392601571360),(1312,2629929),(1313,38387896201690914952200230),(1314,421967749342159458715783104809592705564676),(1317,9482765972356923302052),(1318,14094467165),(1320,111225861386504545709457449),(1321,1387172460595945508),(1323,136901480063140),(1325,11437512784544503603238),(1326,1396185707164639270),(1328,1135026966690889852),(1329,89464348029142593159110694),(1330,16712007861),(1331,855786745887121574),(1334,107598124629397786098835497),(1335,67),(1336,14362288225),(1337,10067443745),(1338,4279923877417926787092),(1340,4612235521360849780768),(1341,828761849185247365),(1343,14020088513050473570349),(1344,571987392802897952),(1345,175926021447709),(1347,846777897297813668),(1350,118210789040263),(1352,131956697014313),(1353,9445881505702410117279),(1354,131947905556497),(1355,981897982156013608),(1358,17181909175),(1359,101167217918125),(1360,1148557009912447198),(1361,79172421296209),(1364,136904567087273),(1365,3481897),(1366,1396163716931960863),(1367,1153061709319880894),(1368,1720413),(1370,1044961022799282309),(1371,4686035995256873599008),(1372,1711436586065690677),(1373,9408965508355497320607),(1374,89464237222577360865640456),(1375,4353710854812477997088),(1378,1927609366165757972),(1379,15369732229),(1380,137454121574547),(1383,138553766912117),(1384,2548009),(1385,963858841480118288),(1386,107598678076772488547999780),(1387,71946818278980552635422414790740557830),(1388,12349259809),(1389,11437512780696078565407),(1393,16712007849),(1394,1441214007326539793),(1396,9298019301845659697308),(1397,14093884498192760496183),(1398,2287643989510319243286),(1402,15385575406573170630697),(1403,4612194982366664007697),(1404,16712007863),(1405,738667313830600773),(1406,139650795937950),(1407,1121523316177813670),(1408,571987392802979862),(1410,1607853794636234860),(1412,118210789040275),(1413,896317493198864519),(1415,88517128732700),(1416,1693419988264484965),(1417,828761849185173637),(1418,287236245327382478658266857508),(1419,108203399286036679835312198),(1423,126451958226985),(1425,2535603292889062655211326757535792),(1427,124806919266468),(1428,1085494519158849702),(1432,39881687938962269401209586782764712082),(1433,1153061709118161007),(1435,13208332683068834390054),(1436,38387564200847577482264593),(1437,108203214782563847118823462),(1438,963870386419851397),(1441,131951059410985),(1442,6789194548878142374023),(1443,139104932995241),(1444,1711437685778710620),(1445,314470925933343368481358725158),(1447,14093983877),(1448,101167351988383),(1450,14093884498194169970750),(1452,14093884496544566927422),(1453,14093884496545103724606),(1454,100066161918015),(1455,1720444882952609847),(1456,4279883343371878826016),(1457,122060220457095),(1459,8523395679379461947524),(1461,1139542662422372509),(1462,2150190453584585897409895756611588),(1464,123314603042287727034376258),(1467,175929444081696),(1468,122060220211335),(1470,11363716826888799666221),(1471,1117018059497611305),(1476,136905372770487),(1477,11437553330685045162015),(1478,4237560836368527143661732561939059442133909510),(1479,139104932995304),(1480,9150589481488032718968),(1481,74961333861926786544353400),(1485,519972560421519405021911862392804667146284),(1486,67133762608537995128238393205877194805),(1487,17114521759),(1489,5172633491494854327299237135769750),(1491,1711437685778686053),(1495,136901479891103),(1496,131956831232041),(1497,108203214755541699262603271),(1498,14906410433264178503712),(1500,11437841578103627202598),(1501,107598678076773038438522948),(1502,136901479891094),(1503,14020088513050675290157),(1505,108312969494662),(1508,77078319285482021289967806),(1509,1860056473280430135),(1510,7932955736241568268447),(1511,118207567093831),(1512,3023169),(1514,138553096552604),(1515,995374690807808016),(1516,2271899778577775274351287710793772),(1518,981902380337037398),(1520,31434358922440823179313160),(1521,1148548762098712766),(1522,25703202848),(1523,9371950410372949983382),(1525,9334881263145949929634),(1526,8781690634858913194150),(1527,1139537163991171100),(1529,309519165813126866775161995317),(1531,15302541444),(1532,108203030288100962167349295),(1533,4686036008453496299552),(1534,9372080983420290474079),(1536,140204444623032),(1537,38388006981253792948478007),(1538,100615448461384),(1540,2941239),(1542,1004420922859913246),(1544,140204444623079),(1545,140204444623080),(1548,1148557009912316094),(1549,111225787599528250737033264),(1552,126456051982423),(1555,1040449725516660871),(1556,108202698242201285109932073),(1557,11843341154166113714198),(1558,1148554806459515039),(1559,116010826244260),(1560,31132127499066211769253910),(1561,31131869213120133549252630),(1562,111225344864159682556985361),(1564,126113435359428612),(1565,1441214009675595793),(1568,139652406427798),(1569,4169450606598088540208),(1570,1396172513025081391),(1574,131407076188294),(1580,6198754580444501057576),(1581,14056855885013754445856),(1583,122060220809399),(1584,13577312604388730871825),(1585,101165808361605),(1587,139104932995256),(1588,968382783885336742),(1589,1148554810352271544),(1590,14093884491596093440031),(1592,1035946125889290374),(1595,14093884491596093440062),(1596,139100570427549),(1598,86871083065377),(1599,77380144830929271837294767),(1600,12349341831),(1601,8412544059460740776068),(1602,9187550532977523703905),(1603,1139547611097505976),(1604,1148554810352246968),(1605,1121526065091354820),(1606,14093884498192559169598),(1607,14430027926),(1609,1121527164602982497),(1611,8818399452329718177942),(1612,14130714927699797540944),(1614,107598678099293235598630948),(1615,119860593524808),(1616,1126026915805282482),(1617,77380144848956864553672879),(1618,887312493034512518),(1619,1396185707164639254),(1620,572008833413857312),(1623,860291444757594268),(1624,140754200355045),(1625,238051851051040),(1627,279253416017133590),(1628,17181909173),(1630,4686022498754260090912),(1631,16711614569),(1632,122060220809351),(1634,14899929223),(1636,9335137996365948010660),(1638,1711436585126035509),(1640,17181909161),(1641,14093884491596093382687),(1642,1387177408398270484),(1643,14020556928094456152101),(1645,16980304029),(1646,9445881516150320914622),(1647,138003609215111),(1648,175930383532063),(1649,1802387),(1651,175930383720496),(1654,93998041227164625228193833),(1655,13577312605488242302993),(1656,122060489285767),(1658,13577312605488242360361),(1662,100062068400182),(1663,87970997739653),(1668,139104932995303),(1670,1396198906136027189),(1672,1139532215585407016),(1673,125351037247575),(1674,16979828883),(1676,125908712800453),(1677,421967749017621098016838501415330152333316),(1678,3800484176835083935785),(1680,7674732831760427630725),(1682,1387164214258737193),(1683,14765744324),(1685,1148519072331514015),(1686,93997782959210404992327709),(1687,950363987329343654),(1691,139646433435735),(1693,139103053660256),(1695,7010591510957520584734),(1696,175924880678944),(1698,8117396155379825574020),(1699,14093884491596093481054),(1701,124826276857168574034927678),(1703,35062427716426863030337565),(1704,2031703)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2738421 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a2c23e80e51209 0x754510800502ba 0x20cc25f853900a2 0x9ac430807b1212) (w 0xc3c08680090562 0x25c03081eb03a2 0x1ee1eb83db0b1e 0x14421d84371125)) (q (w 0x225c44884bf0a72 0x74408682b100f6 0x1ee1eb83db012e 0x28404082330b09) (w 0x248a040c25f1686 0x574345847d07fe 0x20443088411442 0x1440ea8049000a))) (q (q (w 0x250425f853915fe 0xf4c03d8967113e 0x163c2d283df07ae 0xc3c01d810d0562) (w 0x25c03081eb03a2 0x30c17440518722 0x121450d872d132a 0x246c1b883ff1072)) (q (w 0x34244a0826b043a 0x1446498945112e 0x7ac01d81d1021a 0x246a028c09700c2) (w 0x25142ff821d12ee 0x1ee028803b021a 0x1ba2040cd1909f1 0x14404040a39a12)))) (q (q (q (w 0x299439c408180f6 0x20437080050022 0x14408681d10562 0x14603d8539097e) (w 0x14e425f8a650145 0x203422689e080f7 0x286c39689950186 0x7441958839090a)) (q (w 0x14404b806103d6 0x2514684894104d6 0x26408688970076 0x20601d810d128a) (w 0x102c10b82971941 0xac468486510b6a 0x249a04cc39b03a2 0x299404c80a3911a))) (q (q (w 0x25c64980610076 0x12fc29c86e1001a 0x434028839b0102 0x278204cc1d10562) (w 0xe6c030807b0cd6 0x43404b8c9300a2 0x1ee04080991962 0x322c01780b51785)) (q (w 0x1ec35585d309b2 0x2642078cb111a6 0x20425f85391926 0x744158806100a2) (w 0x1460048097021a 0x329c0618cff17ed 0x1f7c3fe872502de 0x211443084bd04d2))))) (q (q (q (q (w 0x1694530840f0656 0x353c41084c30b1e 0xdfc30c8c1103d6 0x4a40c681d10506) (w 0x43445180510246 0x33a030c03b012e 0xd4c1b88a6d0e36 0x181c25c84f90402)) (q (w 0x24542618061190a 0x18646a788210a7a 0x6340e8828306fe 0x228c02881230252) (w 0x18601d8097021a 0x208426184090401 0xa0c1bf86191a9e 0x228c028818d03a2))) (q (q (w 0xe4401d8097021a 0xec091812900c2 0xec48a80971176 0x25c01d80a280c3) (w 0x2ff43248a1a80f7 0x7ac06e830f108a 0x8041a9812b05da 0x149c261840909f2)) (q (w 0x20841358619122a 0xa0c03089670086 0x14445181230252 0x25c0e8810d0076) (w 0x224094404380f6 0x59c400406182de 0x1b5203dc33d1436 0x1cb403d825f0142)))) (q (q (q (w 0xf441ee830f132a 0x230c0f580c308e6 0xdc409583ff05da 0xb423289630052) (w 0x27844bb89e917ee 0x43404b840909f2 0x342402884c303a2 0xfbc3c740298086)) (q (w 0x17ac2fb85cf0996 0x11dc4e78b5f03ae 0x165c4d087770f4e 0x1cbc39985570b32) (w 0x2cc19e868b0e5a 0xc3c313826b0562 0x1a34236881280f7 0x25c0e880790772))) (q (q (w 0x43444980510076 0x310a01dcd091246 0x1a840f5830f0152 0x2a441f9826b0076) (w 0x87444989051246 0x25c0218d090052 0x14426181d1021a 0x2e00583a08053)) (q (w 0xee20b8667185d 0x5600a80111011 0xa2a021c71f0ba9 0x2a543fc40518e4a) (w 0x2e008800a8103 0x52044c5970d9d 0x1a844288677089a 0x91c0bf40978c9e)))))) (q (q (q (q (q (w 0x11a400a4099847e 0x10c65340a388ca 0xc3412540438c86 0x185c5be865e814b) (w 0x12ec2848bf28153 0xa0c1878a74816b 0x15ac0c88b14819f 0x6ec33a410784ce)) (q (w 0x12f40b18be4821b 0x37444583ad1052 0x227c44a859101c6 0x228c35086a7114a) (w 0x9ca08bc0291132 0xf444a411d8c9e 0x229406e80791052 0x45c31d8637023a))) (q (q (w 0x45e21780530cb6 0x105208ec495152d 0x14c409441359a32 0x28c68c841a829f) (w 0x25fc1eb8a3682e7 0x110444841a78936 0x74615481288373 0x46a0eac6030831)) (q (w 0xf0c08e411b87b6 0x476425879b0926 0x75e2bd8d190cfd 0x92a0f5c75d0251) (w 0x1eba060c30d0182 0x185c36242098812 0x85610487928423 0x374426834f0eb5)))) (q (q (q (w 0x58c0b488290fd2 0x876014884b02ba 0x8ce1cd84950ec9 0x32e211fc0d70e99) (w 0x227c130c1290d4a 0x1fa4186808f01f6 0x38c03b88291116 0x8fc1b0889701ba)) (q (w 0x1e5c08c805307b2 0x2a5c5ea81ab12fe 0x226445188910466 0xd4c20482150052) (w 0x424445405389f2 0x10245168c5f0186 0x1e3207dc9e108ae 0x1d34445807718b2))) (q (q (w 0x35c07080e31052 0xbb43cb849d07ba 0x3ec2268a9717aa 0x102410a821d1146) (w 0x14c45289e108ae 0x127454b40539122 0x6ae148812881f7 0x182c31e84d51905)) (q (w 0x1c5c01d8417083a 0x87616a88a8842b 0x21540b385fb14e9 0x664094423f8c2e) (w 0x9ce15381288333 0x4a213fc2ab0251 0xab40944291859e 0xa9e1578128852f))))) (q (q (q (q (w 0x4a2154c2d70251 0xb2c094419f833e 0xab616681288557 0xbf2146c28d0251) (w 0xa3c09442af8532 0xb2e1778128851f 0x4a2166c2f10251 0xa6416e41a18342)) (q (w 0x6b614c81ac859f 0x4a216bc2f70251 0x292c09442d9950e 0xba6478812885bb) (w 0x4a2177ca570251 0x2a7c094422f845e 0xbde574812885e3 0x4a217ec9310251))) (q (q (w 0x255c094434f9372 0xdfe589812886bf 0x4a21c9cb270251 0xcc4094439b92ea) (w 0xbd617a81288663 0x4a21d0cca50251 0x29ec09440bb8176 0xec64778128875b)) (q (w 0x4a21ddc7550251 0x278c09443bd87d6 0xf7e63c812887b7 0x32ba1f5c8770251) (w 0x2fac09443fd8532 0xc8e14c8322881f 0x4a220dc4d30251 0x131c094442f96d6)))) (q (q (q (w 0x11de351812888ab 0x5ea1a4c3490251 0x48c094417b8532 0x126661781288247) (w 0x4a203fc29900fd 0xb9c09444bd9432 0x1126224812885cf 0x6d2057c0af0251)) (q (w 0x1b0c09441b58532 0x6960d281288533 0x4a201dc03b0251 0x3340524129842a) (w 0x119c2358014814b 0x85630d8680819b 0xc7427444678c1e 0x1224247800f062e))) (q (q (w 0x131e3098864801f 0x1cba269c26b1861 0x84439744d58026 0x17c439344e996ee) (w 0xdbe23e836e8a07 0xbae2308c5b05d5 0x1602298c1bb156d 0xc3c1418a79098a)) (q (w 0xa9a29cc6430c2a 0x1dec266453d8552 0x7e22abc71503be 0x8960c381e9044a) (w 0x2322255c30f0955 0x6ec334457595f2 0x249c48c85750aff 0x247460986a71252))))))) (q (q (q (q (q (q (w 0x15d644986370052 0x8de32d867d046e 0x14443f8816d1779 0x150c48d834d0e5e) (w 0x196c54e80db0d56 0x20d433e82370a0e 0x224c2bf88c9007a 0x206c143813e846f)) (q (w 0x89441f8761037a 0x12bc4bc8b9b066a 0x5d43868bb5173a 0x1c644c389a10482) (w 0xebc22c87370dfe 0x113c3df87b70f6a 0x249428c86330d02 0x238448f8623046e))) (q (q (w 0x5d632186171126 0xa4112ca711249 0x9fa0bac175123a 0x2bdc3f842378502) (w 0x3ac3c285028483 0xc3c52e85910e42 0x25cc4e98ada81d7 0x12be0dd883c866b)) (q (w 0x4122c1c85d1249 0x160c355458582da 0x2494668867d0cb6 0x154c04787f08b0f) (w 0x2fdc20c8b3d06a6 0x24144918029123a 0x2b9456945ad9236 0x1184186872f1026)))) (q (q (q (w 0xeb40f589a70026 0x18540ae85ad0c16 0xd4448d81050202 0x144c57183b10a8e) (w 0x247443e8923120a 0xac449282db0052 0x32c15c43ad9232 0x1c740ae80c3067e)) (q (w 0x4c08281010e5e 0x1bc17c83508197 0x246c07b81850196 0x21f428385471246) (w 0x247431582db15c6 0xeb414189250052 0x3fa065c5871252 0x1c42c240f7934e))) (q (q (w 0x9b40b4817e85f3 0xbe401e8834875b 0x24641d685878fe2 0x23a44948591061e) (w 0x2d1c491851305b6 0x2494014891d124e 0x102c1c8808c8b5b 0x9745fb85b107a6)) (q (w 0x2d140e4808b0342 0xbe413780f1167a 0xec41a88101041a 0xec337853c8117) (w 0x5c409d89a7033e 0x414080832f0116 0x33441d8840f06a2 0xa443185ad07be))))) (q (q (q (q (w 0xb6c4748b470562 0x241449280cb124e 0x11e418388568117 0x204c41a8167096e) (w 0x6443f888e305f2 0x1db426586db0b92 0x1f3c39b87790f4e 0xd543e887cb0f9a)) (q (w 0xb6c4708bf30162 0x159c30c850d0976 0x246c2c1892307e6 0x241404588c91552) (w 0x2494014891d1232 0x204c4718240811b 0x160c491808d08c2 0x246c28682db1232))) (q (q (w 0x241404588c91552 0x2364928029123a 0xdac0e182490675 0x26842db8b3b072e) (w 0x1eac3d08737140a 0x247c136816919de 0x143425d81dd1232 0x16440838623120a)) (q (w 0x248c014891d1252 0x23a4554891b0c32 0x234493837305b6 0x161c04588c9124a) (w 0x249c47489291232 0x23649282db011a 0x12f4065c25908ed 0xb6c04588c9011a)))) (q (q (q (w 0x2cf407f408b924a 0x3c63538578811b 0x24742ad803d1246 0x22c44989250052) (w 0x319a083c919090a 0x41c46481c385aa 0x12141b44107924a 0x24742c8808b1126)) (q (w 0x248c48c89250052 0x41e0ae81070483 0x15740cb828906b1 0x1bbc2bb82b5021a) (w 0x1af44c186fb0f4e 0x1cb439887330d6e 0x16c06285950b26 0x2bb40bf833d00ba))) (q (q (w 0x18ac0dd830d17c2 0x5fe1f9826b0a2a 0x5fc124ca9d1191 0x247449486a111c2) (w 0x224c48c89250052 0x57448289230116 0x246a12ec927020e 0x23242a1830d1a3a)) (q (w 0x247403c8a9d1826 0x1a8404588930052 0x24a412e8925124e 0x1ca03cc927020e) (w 0x2b1c6a2860b043a 0x19840b78457082e 0x164c18c82e31026 0xe242ae88c90b2a)))))) (q (q (q (q (q (w 0x1e9c48283f302fe 0x246c3978733130e 0x218c30b88df16ee 0x246433e815d11c2) (w 0x9ac014891d0a2a 0x22c44980790cb6 0xef412c4107924a 0x24140bf88c908ee)) (q (w 0x2494014891d11c2 0x5fe04588931232 0xc343b4871d0569 0x23241a9862b0376) (w 0x182c14684190502 0x5fc48d861503d6 0x247428a812908ae 0x249404588930052))) (q (q (w 0x1e433e815d020e 0x232431580c0820f 0x247408382d50826 0x1e40ae89250052) (w 0x2afc2bc40c19232 0x247431581bb061a 0x1a9404588930052 0x248c3528249124a)) (q (w 0x3060ae89250182 0x24a403c808b02e9 0x288a083c9190182 0x20c01587590142) (w 0x30c079814705de 0x150c2ec85db0662 0x1f7c3738579094a 0x22c449831512f2)))) (q (q (q (w 0x188c09d890302ba 0x3044948029123a 0x249408380791232 0x304494815d0482) (w 0xac07488c88057 0x4ec06089291206 0x24644928029123a 0xae0ae808b1126)) (q (w 0x1db425b83f51209 0x9a40ae82ff0e6a 0x22c449816d0fe2 0x20d40b5881308c2) (w 0xd2203cc9190056 0x2464045886302ea 0x1932041c02b106a 0x1a7c352825b04ae))) (q (q (w 0x2a4c3028293052a 0x24a461683291382 0xa416a80db0106 0x11cc0158835124a) (w 0x17c482407980f2 0x247428a808383de 0xbfc39886fb0052 0x300449140a184d2)) (q (w 0x14c449481bb0142 0x11840ae8029123a 0x204c03c88c9124a 0x224c0b687f102d6) (w 0x246401588350116 0x241428d8bb28143 0x175c15c8a450bee 0x8440aa818b0cc2))))) (q (q (q (q (w 0x28420986170506 0x1cbc4c18a05130e 0x18ac0dd82ff0e5a 0x247c23080791192) (w 0x2494014891d11c2 0x9a40b588131232 0x22c449816d0fe2 0x20a03cc02b106a)) (q (w 0x24a437d89bb0a0e 0x9a42888a3f0e62 0xa448e81bb0506 0x249416a84131192) (w 0x5b43f8815d1232 0xac41a808b1126 0x1532041c079124e 0x249c01484a518ce))) (q (q (w 0x22c492808300f2 0x117c52085108143 0x9a448c891b0142 0x20d40b687f100be) (w 0x28604588930056 0x16444648d2b1251 0x174467a81b30376 0x1cc439986fb0f4e)) (q (w 0xa448e851b0a22 0xfd4045889300be 0xac41a816d0fe2 0x28464389231232) (w 0x249403c89270106 0x70c492402b920a 0x33d465987aa80f3 0x1e449183f30b22)))) (q (q (q (w 0x2464014891d120a 0x1e6492808b1126 0x1e40b18b511069 0x249416a802b1232) (w 0x1e4474892880f3 0xa7a03cc92505aa 0x61c00f85ed148a 0x28140f485d109ce)) (q (w 0x1e8439286ff0e32 0xf3401b836b0f56 0x2464470891f120a 0xa448e81bb0c56) (w 0x249403c88c90506 0x22c449892304d6 0x20e0f98576806f 0x163c55780a18606))) (q (q (w 0xa448e8923006e 0x1e4464808b1126 0xde49289290d42 0x3492060c5431375) (w 0x246c25d86190aae 0x24a401b89050182 0x224c4928029123a 0xde03c88c90116)) (q (w 0xa8447f80250071 0x150c2ba40398506 0x1e1401c891b0183 0x248c4f787771556) (w 0x2974075871d0e42 0x1e446481bb006e 0x224c4928029123a 0x9f449240378116)))))))) (q (q (q (q (q (q (q (w 0x296c182802080f3 0x15cc3878983140a 0x18ac0dd84051a4a 0x237c49180791192) (w 0x2494014891d1236 0x249c0ba89291126 0x1e60458919006e 0xc0c3208b330a05)) (q (w 0x28143e88a5b0cc2 0x185c38787191306 0x30403c40e98c56 0x432060c9250116) (w 0x1c7437c85d103c2 0x224c0dd862b0056 0x2494014891d0116 0x164c17140f39246))) (q (q (w 0x12d4666866119ea 0x157c5bb830b0966 0x260c4c387a70e5a 0x41e30b871d0e42) (w 0x1a0c5bb85f71469 0x1bdc5558a050e66 0x8c0f08a450ba2 0x261c66a8a530ec2)) (q (w 0x185c015891f13de 0x41c14181bb0c56 0xdc49380c11246 0x247448c808b1126) (w 0x3cc47089250052 0x204a060c2830182 0x14440b387f111c6 0x2464045889316ee)))) (q (q (q (w 0x1fa079c92505aa 0x8ac22b8baf19c6 0xb8c409866111c6 0x173c2ca85930632) (w 0x1ccc4c387a70712 0x247447080f30e5e 0xfcc30b802b0052 0x3224491826b120a)) (q (w 0x24a406088c905aa 0x246401b892702ea 0x22c4498079124a 0xdc28d8904806f) (w 0x224c4928029123a 0x3c449340378116 0x1e64918925006e 0x104c04584570251))) (q (q (w 0x16a41f0407f924a 0x4dc04883fb0126 0xa64039837b17ba 0xb2c174846b0266) (w 0x3fc0828c810d4a 0x15e40a7822b0252 0xac045802910c6 0x248c01b89250826)) (q (w 0x28fc13089288123 0xa0414688c90376 0x22c44980371246 0x59c4928029123a) (w 0x24e48c80911026 0x249401b82611245 0xac1bf83ba8183 0x249404580370826))))) (q (q (q (q (w 0x41e2a184a481e7 0xdc491892501e6 0x14c446440938126 0x59c06089290126) (w 0xa448e80911026 0x22c4498919124a 0x1e601b807900fe 0x30c4d3816315d9)) (q (w 0x104c01580fe80ff 0x1fa048c925006e 0xac04881a5011a 0x24642dc80370826) (w 0x6ec315807904d6 0x2494014891d1126 0x144203cc08b1192 0x1fc406182b913a6))) (q (q (w 0xdfc63180ff0502 0x246401b84130056 0x247444981bb0c56 0x3dc04589250052) (w 0x104c0158079061a 0x1e64648925006e 0x2494209802b06fd 0x32c01b8079051a)) (q (w 0x249401b841300f2 0x246401bca710057 0x1fe538891880f3 0x2a02045ca130221) (w 0x1d3c3e4408d8376 0xa7c0c3818b0bfa 0x118410840918536 0x1034205800a8127)))) (q (q (q (w 0x19bc65182fc8017 0x19842de8b168183 0xa4420d40cb8162 0x3de0dc889481e7) (w 0x344207dc49701f5 0xa7a08ec11d0f36 0x344420b41298c26 0x4ce20488c3093a)) (q (w 0x3ee20487af01f5 0x4cc07d81170865 0x3ee07b88a10812 0x3ec414803d0af1) (w 0x45e07b88a10d4e 0xfcc099c9cd18d9 0x278408b8457113e 0xa444c8163090a))) (q (q (w 0x3ec41480f71142 0x69c0b940fb9122 0x8cc4dd854d022f 0x3ec452811d0d42) (w 0x22842048029112a 0x38417640fb81ee 0x3ec0298894823b 0x22543c980f71142)) (q (w 0xc541148ce080a7 0x3ee1118a5281ef 0x2f640fa83c9072d 0x296c0208998828f) (w 0x1bc4185879c829f 0x405581c51332 0x292000c6210506 0x2f2a055c62d02be)))))) (q (q (q (q (q (w 0x16da0bac72d0bd6 0x140c5ac417782ee 0x5fe2c88a051342 0x19920c3cab10cc1) (w 0x17c44341a58c1e 0x2445b6803e834f 0x17f414282870316 0x146c14f829b0bea)) (q (w 0x19842b6813e807f 0x261c30b86f31572 0x6e622b89a48123 0xaa0e2c5270699) (w 0x11bc15741f58c5e 0x83410b8097002a 0x7434c8c191112 0x76350864f0052))) (q (q (w 0x14a04bcc990d09 0x6840294207840e 0x1f0c5948b1e8343 0x85e30581d08423) (w 0x202111c1ab04fd 0x302461440819546 0x35c07088fa8453 0x926626869e8483)) (q (w 0x40402582170869 0x5fc3d0421781c2 0x164418781bb19ea 0x96e438805284af) (w 0x320408280270435 0x1a60348052804f 0x97601480d71099 0x20da13ec58b096d)))) (q (q (q (w 0x61a143c8cb175e 0xaa0c3c617130e 0xa66239847d105e 0xa8646583571255) (w 0x231a157c4610161 0x80c02942cb8882 0x11a423280108407 0x38c156835e85c7)) (q (w 0x127424b83a485d3 0x17541e4879e85f3 0x30e217fc5fb0dda 0x14a44a743198046) (w 0x58c400432f8a26 0x58c418433182ce 0x31f435f433d8f2a 0x35419e8c6306a3))) (q (q (w 0xab40ae80db01be 0x5960b28814867b 0x57419e82ad01fd 0x125424d8014867b) (w 0xd5e0b78cfe86ab 0xd021acc0291099 0x14241b643418052 0xda6310899886bf)) (q (w 0xaea152c3910549 0x18545df42bb8c42 0xdb616a88e286d7 0x5020bec17d1181) (w 0x18840a741418012 0x84610889e4829f 0x21621b9c0291791 0x15545ec437b8c4e))))) (q (q (q (q (w 0xe26315887a86ff 0x2221c8c15f098d 0x17c42df40898b32 0xec628c859e872f) (w 0x2921ddc6230dad 0x91404c43c98c5a 0x30633880c08133 0x346a122c61b0bd1)) (q (w 0xa0c08743cd8316 0x7ae30a81ea821f 0x18fc16dc2db00a5 0xf862a4805287a7) (w 0x14a13ac27500a5 0x66c029427784ee 0x6660cc80528337 0x14a205c54700a5))) (q (q (w 0x14ec029440f8a8a 0x117e29f80528837 0x14a13dc27b00a5 0x9bc029427184e2) (w 0x1c6038805284df 0x14a037c06f00a5 0x19c029406d80da 0x67e0cf805280cf)) (q (w 0x14a168c2d100a5 0x71c02942ab8556 0x7260e48052838f 0x14a0e5c1cb00a5) (w 0x67402941cf839e 0x68e0d18052833b 0x14a0fbc1f700a5 0xaa402941cd839a)))) (q (q (q (w 0x7f60fe80528553 0x762029c20500a5 0x7740d741d983ba 0x6b60ee81ac835f) (w 0x1532102c1dd0aa1 0x774039446f83ba 0x7760ee82ce80e7 0x135c26d82350359)) (q (w 0xb3e16d863c846b 0x11e6588834d0f6d 0x333224bca4d02a9 0x61426e8565149a) (w 0x84a24bc987092e 0xab40e8421380b6 0x91c17f449d851a 0xdac15b82b30512))) (q (q (w 0xbfe321830f0baa 0xb4403780e70435 0x12f6168853486d7 0x87a263c1cd0435) (w 0x298a138c27704e2 0x84e2938abd0426 0x9de3ee87870775 0x9ac2bb89d308a5)) (q (w 0xfa424144db861a 0xc3c31382b687d3 0x41445f821a8907 0x53c0628b8c89bb) (w 0x1c9438c898706d2 0x18cc24787bf0f6e 0x237430d86130fee 0xc6c1418643121a))))))) (q (q (q (q (q (q (w 0x239c003821a89cf 0x261c2b083a3193e 0x296c3a1871d0912 0x14cc27e81b306e2) (w 0x16642cb85bb09fe 0x23742dc80090b1e 0xc6c48a8643121a 0x65227ec4bf0a0e)) (q (w 0xda40a780a9018a 0x1f5c3928719130e 0x147427e8b550fbe 0x242c27389e51402) (w 0x184c141831b041e 0x190c46e85b90c36 0x171419b40a9922a 0x186c5aa89d103f2))) (q (q (w 0xc545aa4195862a 0x163c0ca87c51342 0x28040e784bf09fe 0x16e430d850713ca) (w 0x65605488c7122a 0x1c34200828502f1 0x11cc24484330112 0xc545aa85f30b2e)) (q (w 0x2e9c10a856d01c6 0x1edc4c3890d11ba 0x184c31987b51342 0x231c48a81950c36) (w 0x123c36740898152 0xc5c4d085630912 0x83c3da8467063a 0x224329890b0c66)))) (q (q (q (w 0x23742dc861b0c26 0x24da044c905122a 0x184c31983150486 0x137c53784410c36) (w 0x2a64ce80890a52 0x3a0bcc3150485 0x158c1d3831b010e 0x1edc4c38591041e)) (q (w 0x186c31987b51342 0x1104007c1790c86 0x184c294863314de 0x139421b40878c36) (w 0x1a1406184730bee 0x1c9418d8369048a 0x1ed44d08a050f7e 0x164430d86130c66))) (q (q (w 0x11cc1b283ba82f3 0x38c4178c8f032b 0x21c4a8817911b2 0x18cc3da8a051342) (w 0x224294861b0c26 0x323c17685f8810f 0x2a404341798812 0x3c3194087933a)) (q (w 0x14a45378087124e 0x186c30980890882 0x267403f400f933a 0x21e69d841680ff) (w 0x2261c88cdb1029 0x1fc0448529120d 0x86a007c03d001e 0x27ea044c0df01aa))))) (q (q (q (q (w 0x1c2a054c15d0792 0x149423c421581b2 0x5860b087f2848b 0x187428b83890c65) (w 0xd94061892d1196 0x25fc176812b18be 0x6cc11583a50936 0x24dc3078409120e)) (q (w 0x92c154428599b6 0x8b41a8827103fa 0x195c5a7802f061a 0x20dc433869f03aa) (w 0x317c465860f173e 0x23da116c7f30812 0x8b4181860f06a2 0x24b403b861d0a2e))) (q (q (w 0xf3c1ec80c31056 0x25fc17685a70256 0x2e7c20489070936 0x8b648c8cdb126e) (w 0xa14116822b0749 0x246420487af1232 0x26741048918845b 0x4ac0668416850b)) (q (w 0xc5e4ce89190812 0x20ac465807702c1 0xbb462f83cf07b2 0x8cc1d2849b12fe) (w 0x2e7c41b8409062e 0x14a466d89370c1e 0x241c11682851266 0x23a0b0c99d1232)))) (q (q (q (w 0xa9c495812f15f6 0x1bc0cf840b020a 0x9b425284131862 0x1fcc1a889370496) (w 0x1dc550862b061a 0xf5c061882b1196 0xbb462f83cf07b2 0xa4496849b12fe)) (q (w 0x23a097c99f106e 0x102c018892b06a6 0x92c3f984a5033e 0xc34082815d02de) (w 0x232c03e806f0c56 0x24b406180e31056 0x217a018c2db0052 0x1a4c31d407d861a))) (q (q (w 0xde40348100845b 0x23a449b8031086a 0xe944cf883705b6 0xa41198907025e) (w 0x15411682c68063 0x38c62f82d5086a 0x20c496422d8052 0x17c5f040838052)) (q (w 0x20c03087f306a2 0x8b4465830d0376 0x144c097803104d6 0x20dc0148907125a) (w 0x1e1401c4031933e 0x1c844f787771556 0x34741f040618e3a 0xa4496830d0c6e)))))) (q (q (q (q (q (w 0x4be176822c8107 0x20c465822d81c6 0x98435288831256 0x267c41b80311266) (w 0xd0c1c188788063 0x2a741f088cb031a 0x24b413086a51826 0x11bc16d40838052)) (q (w 0xa16014863b0c6e 0x58449a84090061 0x1a4c5b181d88063 0xb14161840b064e) (w 0x38c16a8a9d15f2 0x7cc56d43178052 0x102c167431d861a 0xae42138c288687))) (q (q (w 0x6ec3148983140a 0xa744eb810c8573 0x107426882a08707 0x26b416a82db0826) (w 0x24dc1bb89bb08da 0x4121c4c029125a 0x18d43f9816f00e2 0x24cc142846f011e)) (q (w 0xe2449586150106 0x24b4018891906ce 0x58449a89070052 0x1c401381fc8107) (w 0x6cc3f9825f02de 0x1e8c59b86db0b9e 0x24cc00985670f02 0xa449682db07c2)))) (q (q (q (w 0x2a7415040278a0e 0x9c23782610d4a 0xd4c1c28419081a 0xd9c1c4892b0106) (w 0xa449680311232 0x9e0b08935120e 0x163c3d989870f75 0xc945298697030a)) (q (w 0x75422b846b01d2 0x6ec1418617083a 0x1c34063810e8107 0x2c4322856d0e92) (w 0x2912047c6170cc2 0x263c019858f19da 0x115c67184170436 0x33545298023011e))) (q (q (w 0x18a44f789870ec2 0x6ec141861704d6 0xce18283cc8047 0x157c3658c4503d2) (w 0x8c397871d0df2 0x34641b083c10942 0x6ec18e88370106 0x15e454e88cb0506)) (q (w 0x8ac314892f11ca 0x24641b383890a0e 0x241c014892d0062 0x102c441893304d6) (w 0x8e0b08935004e 0xa1c1b6851f0fe5 0x15c0f781bb1196 0x1be45bb815d020a))))) (q (q (q (q (w 0x9ac014892d0e5e 0x23b41a98cd68107 0x17c3a086fb071a 0x147c0ae8286818f) (w 0xfdc063873116ee 0x185c465836d0fe6 0x86a063c083130e 0x20dc3d980d306c2)) (q (w 0xc7464080ff030a 0x31c0dd80a914a6 0x185c04189ef130e 0xa449683670c52) (w 0xb9c0394083926a 0x27ec2a98c81020a 0x7cc55640c7906e 0x1372074c1bb061a))) (q (q (w 0x5f419080d50262 0x11dc24e83bd043a 0x43e14682ef05ea 0x31c08780e91195) (w 0x24cc01186350106 0x141c01388830816 0x24641b3838910ce 0x241c014892d0062)) (q (w 0x1072011c161126a 0x1362013c46b06b6 0x20e20b817b0c0e 0x1c940aa81e103dd) (w 0xae43c487810dee 0x6ec14186291852 0x1bfc43f8b22818f 0x198426c87d10aca)))) (q (q (q (w 0x115c06385f70972 0x185c32d83670106 0xe0a041c1bb0a36 0x2a41358083030a) (w 0x232c49982a10506 0x2be4609861705b6 0xe2401184a50c7a 0xc448c890706ce)) (q (w 0x58449a8029125a 0x18dc00d863c8047 0x184c434401b9376 0x20e6a889188063) (w 0x20dc49a80311029 0x354448c851b173e 0x692018c0230036 0x182449b80ef0606))) (q (q (w 0x346420a823508d2 0x2a61d280050812 0x2bd4499872f16ed 0x91449b8d3b0786) (w 0xe940af80a91256 0x38c05682ed11fa 0x102440a80311196 0x187428d8b9f106e)) (q (w 0x354448c8233126a 0xc626f80230036 0x1df446580e31179 0x205420480a9926e) (w 0x4ac0438b9f106e 0x10242978031125a 0x6c49a8d511232 0xae438740318046))))))))) (q (q (q (q (q (q (q (q (w 0x143c25d82831a4a 0xc60188906818f 0x1024077c23317a9 0x8c0548814821f) (w 0x20dc20480310a0e 0x4ac04340a9973e 0x1e6c10241558812 0x10240548155010e)) (q (w 0x2462043c62f0062 0x21e04380a9933a 0x58605f80bd027d 0x118c01f83e7037a) (w 0x198453f85cd09da 0x185c34f83970b1e 0x261c4f7872d140a 0xd9c39987a70e5e))) (q (q (w 0x58414f403f8c52 0xfb41f380cb037a 0x101c2e684ed0bfa 0x27bc3968a050c2e) (w 0x1ccc3d3872f130e 0x2420b0c62906ce 0x1f5406180bf0852 0x6cc0de84e3058e)) (q (w 0x27bc39687510c2e 0x164c2ca86290e5e 0x2f4231813e8123 0x16c02e829f0cc2) (w 0x13ac0f785fd0bee 0x11cc0b085930122 0x185c1b38629007e 0x27bc3968a0504d6)))) (q (q (q (w 0x1cc437d872f130e 0x176071817880b7 0x2460ae815f050d 0x125c161836110b5) (w 0x16c30086030c0a 0x24640488b770e5e 0x24bc43388e500ba 0x24ac4838029125a)) (q (w 0x2a743528933111e 0x16e46582d506ee 0x2461b081a90f65 0x182c206821d0435) (w 0x586032821a827f 0x2ef40808ac902e2 0x4fc20c885b099e 0xcdc39789870122))) (q (q (w 0xc0c34783210652 0x9ac447892b00b6 0xddc35286171266 0x219c46582d5153a) (w 0x16e49a88150a0e 0x3fc080816d00e5 0x34c5ea81ff0c6a 0x1ce014821b081a)) (q (w 0xc8c080804502b5 0x11440ff860d0c6a 0x340148bd50caa 0xc0c01f400d81b2) (w 0x2540ae8b77157e 0x1cc00686030016 0x196c0dd862b0a0e 0xcc086400b84d6))))) (q (q (q (q (w 0x2aac15a86cb188a 0x18ac38787151306 0x2a006c1bb0506 0x12e41ad832506c2) (w 0x1e243e88c290f66 0x2fc05e818505ca 0x3466a8a530ec2 0x20dc5cf891906ce)) (q (w 0x150c4838933063a 0x2054283892f11ca 0x16c0dd82830c56 0x185c49a8029125a) (w 0x1dec2668b5c8017 0x1c540ef82b5173e 0x31c6928d2d1232 0x185c005892b0976))) (q (q (w 0xa0c31582b1102a 0x8c018805b0376 0x21c49a8029125a 0x31c3cd81f48017) (w 0xf0c1df892b074a 0xce014892d1106 0x179c41b80a10039 0x1ec4495826b1232)) (q (w 0xa449681bb1266 0x102408b403f8506 0x24ac3a9803f008b 0x1a8401989330f62) (w 0xa0c0dd800b126e 0x24d4014892d00b6 0x8c40a8031010e 0x7bc02f89068017)))) (q (q (q (w 0x1fcc1ce87310df6 0x6ec07488370aa6 0xb02018c93304d6 0x87417b882503b2) (w 0xc4465828d093a 0x141c350810f1232 0x15e42098261125a 0xc640a80290036)) (q (w 0x241c465852f10d1 0x24dc459860f01c6 0x10240958155074a 0x232a019cb9f106e) (w 0x20bc061826b1866 0x1e6c24d82ed1266 0xcc496810f1a76 0x27843d7883702be))) (q (q (w 0x24d440a8409173e 0xc449a80a90062 0x1a7a005c0230016 0x30a42c785fd1772) (w 0x18ac4c18a051172 0x1a941e940318376 0xfe5cf80828067 0x1c42c2405b906e)) (q (w 0x4c3d186db0fe6 0xddc49589071266 0x6c16d840b07c2 0x20dc005802300b6) (w 0x1ce28b890680b7 0xcc49585091265 0x141c03989350686 0xfa02dc00b00b6)))))) (q (q (q (q (q (w 0x20dc02d892d0052 0x16e0cf8448807f 0x20e4748029021d 0x40407f807102e1) (w 0x246506813b010f 0x116c231826705bd 0xcec1af8bf90602 0x1e040e882f103d6)) (q (w 0x2fdc009860b0e5e 0xac418680ab167a 0x25625d815f0276 0xf1c0cd83211a5d) (w 0xc84533821e8143 0x2840fe827504de 0x41459b81710366 0x86c009806f0f02))) (q (q (w 0x25446580df01aa 0x24cc04189190122 0x141c1f0892b06ee 0x6c20588e9125a) (w 0x239449a8a0d0052 0x4ec40a892f10ce 0x1bc080401b920e 0xb4407180868107)) (q (w 0x20540af824a8123 0x25618686210046 0x2540cf823b04fd 0x20ac061830d0c42) (w 0x57c04888cb010e 0x267448c813b102a 0x8c005803f0036 0xbb43d783a48143)))) (q (q (q (w 0xaa404a80c31166 0x102404888cb0142 0x2c00d899d1232 0x2e011803f0276) (w 0x81a00dc3e10065 0x4c3db402384f6 0x68c55a40339622 0x1b0201fc41b097e)) (q (w 0xb843af84730366 0x2462c88a051342 0x219c41584810229 0x15da04ac4090016) (w 0xa4c13840a18452 0x35616884bd00a6 0x5bc18a81130fe5 0x2c49c8815161e))) (q (q (w 0x24dc69d8af481b3 0x186c31987b7048a 0x37e00589390c22 0x2c2048be7105d) (w 0x4563d782f88227 0x38c0898409105e 0x1c0404a41138152 0x145c496803f0856)) (q (w 0x241c05484090a5e 0x24dc22b8b48812b 0x1edc4f48987082e 0x2541c88633102a) (w 0x186c309800f1266 0x2a4204800b1272 0xbb469d400f906e 0x186c06c81a5126e))))) (q (q (q (q (w 0x2784204800b1272 0x256483852f0152 0x6ec2398b671259 0x17bc2f589db16b6) (w 0x260c4d089fd0c66 0x14bc04a872d0e62 0x40407e83610552 0x219c41b800f09f2)) (q (w 0x44c465830f0c36 0x241c054800b1272 0x17c10c892c812b 0xbe43f98b6704d2) (w 0xd84154815d02da 0x13e408080fd0f5e 0x232c005893910ce 0x241c05484090226))) (q (q (w 0x57447b405f812a 0x17c07e861301b3 0x44c465830f0c36 0xbe202fc00b1272) (w 0xfc07281ed054a 0x14a428b8933125a 0x241c04a805f0a5e 0xeca02fc0a910ce)) (q (w 0x2564d08c77179e 0x17c05488751055 0x2872072c52300bf 0xa2c27c85fd0312) (w 0x258a08bc30f0906 0x13e44f0835d089a 0x45c061843305da 0x1efc3928611125e)))) (q (q (q (w 0x186c58887b70eee 0x6400589391256 0x36407e41178812 0x8da0aac30f0c36) (w 0x329c241819f0552 0x184408b81550186 0x39458887bf0e4a 0x24ac30d81131196)) (q (w 0x45e005893900be 0x394308830f01b1 0x24ac30d81131196 0x3f4005893900be) (w 0x132202fc1171056 0x91c24385710756 0xacc2e085fd0512 0x1c943bb89870906))) (q (q (w 0x1efc3db84250e6e 0x186c58885f3010a 0x2163218611061e 0x1c944c389a105fd) (w 0x3663df87b70f6a 0x24d202fc05f0151 0x2afa072c05f197e 0xb6c20981bb14e6)) (q (w 0xa4496862301ca 0x141c57c88cb061e 0x2c49c805f126a 0x27bc0f28a5281cb) (w 0x15dc30b871d1602 0x18f418782db0826 0x2c49c80e50186 0x2be44658029125a))))))) (q (q (q (q (q (q (w 0x39602f89350a0e 0x146c49986a707a5 0x141c014892d0a26 0x24d40728937120e) (w 0x18449540e580be 0x2e3c2bc85430aee 0x1a9c54e88cb061e 0xa4496800b1272)) (q (w 0xe2c37b81ee8227 0xc3c0dd825702fe 0x1cb4468411784d6 0x188c07180910206) (w 0x24cc08b88cb05aa 0x2c49c892d120e 0xa407289370226 0x157a0aac05f126a))) (q (q (w 0x89c0db81570612 0xfb41c581f103de 0x1bdc3d085cd10de 0x24b413585910e5a) (w 0x55e00589390052 0x334c18181b31a7d 0x26841d9815b89da 0x24641b38157140a)) (q (w 0x2be423784c302aa 0x164408b88cb05aa 0x188c48381131266 0x2c49c8029125a) (w 0x17c49a893701ca 0x232c2058af882ab 0x1ea42d0830f1256 0x24b400589390b22)))) (q (q (q (w 0x120a0bcca050052 0x175404a85fb0186 0x6cc63488cb061e 0x24ac4d78b3b06ca) (w 0x26840bc89190686 0x16443118983140a 0xa4496800b1272 0x7f420483c682f3)) (q (w 0xe040d985cd04be 0x164431189af1676 0x283431e800b1272 0xa449683431256) (w 0x28b20bdc05f126a 0xdec061868908e6 0x16443c287db061e 0x17c49a8029125a))) (q (q (w 0x2a0a0bfc00b1272 0x5bc41b8815062a 0x232c071810302da 0x1fcc396817b02fe) (w 0x28340bc87a119de 0x2c49c859102aa 0x17c49a8029125a 0x266c465417b81ca)) (q (w 0x102c1018af90342 0x15f45a5892b0366 0x161441b848d062a 0x1fcc0bd891906ce) (w 0x16440bc87a119de 0xa4496800b1272 0x554506893501ca 0xf841e9417980be))))) (q (q (q (q (w 0x5e4483417b8d4e 0x24dc0aa817b1266 0x25f20aac05f126a 0x1cf42b3837d0702) (w 0x241c49584bb0c2a 0x164435583d30816 0x196c014892d0b72 0x1520bcc00b1272)) (q (w 0xf8437e405587aa 0x24d407281791266 0x24d20bcc15500be 0xe7a0bfc05f15f2) (w 0x7143eb41898a86 0x36c48c88370f8e 0x5e449c810101c6 0x5fc0c4892b05aa))) (q (q (w 0x17c49a81550cb6 0x24620bfc9070016 0x11dc41b80e30e96 0x2c49c88670692) (w 0x24d416a817f067a 0x32da0bfc15500be 0x40408280c302ba 0x2c49c830f0826)) (q (w 0x24b40bf88cb0376 0x5e402f89350052 0x17041d781468337 0x1f7c2e3872d1572) (w 0x290c51989830fa2 0xa0c2bb813d0696 0x16742c8819b0c2e 0x232c18781bb095e)))) (q (q (q (w 0x554321817902fe 0x188c49788e501ca 0x17c49a8029125a 0xa9a02fc00b1272) (w 0x4fc1e340e5833e 0x105a09ec24f0892 0x6e448c41478cde 0x4f441b81b10cce)) (q (w 0x24e443383490892 0x16da0aac9350016 0x28b41b284730752 0x10246384179991e) (w 0x11c0258c8e82ff 0x1e5441583588337 0x66e02f87ff0336 0xd3a0d1c1cf06d5))) (q (q (w 0x45400741a5855a 0x14bc0d280df1256 0x20bc07182ed0346 0x102402f800b015a) (w 0xd2c3df40df920e 0xc3c30d86130c66 0x2c49c80df1196 0x241c0cd89350a5e)) (q (w 0x11441768d1881bf 0x1e544158bf70176 0x17c06f84f90ffe 0x68413f40bb8812) (w 0x37e15488850356 0x2fdc00782f90865 0x37c41584090f5e 0x2ec02f806f0f2a)))))) (q (q (q (q (q (w 0x592007c19b126a 0x9a449b821913d2 0x19410887f30be6 0x24b4024805700d2) (w 0x11cc0238409184e 0xc3c0cd893516f2 0x17c0258a8d1196 0x3e0058939001e)) (q (w 0x2ae42e083af06fd 0x260c3e884450e5a 0x15dc1a58a331486 0x150c25286170506) (w 0x45c25789330b36 0x1894472830f0376 0x146c00589390c86 0x24d4014892d120e))) (q (q (w 0x3c48c892b0152 0x232c0c48af88093 0x24d4005865b0092 0x126007892b0152) (w 0x28144d0815b0f51 0x3c48c83670c4a 0x12e00589390b22 0x55a05dc3bd0279)) (q (w 0xb5435389330096 0x24dc483851b153a 0x24d4014892d0092 0x24ca025c00f0152) (w 0x232c08b81138226 0x24dc483851b0096 0x24d4014892d0092 0x3c00589390152)))) (q (q (q (w 0x24e425581128093 0x24d4014892d0016 0x1240078919133a 0x2be4353846e8097) (w 0xa402588cb153a 0x3c48c899d126a 0x2eba025c0490986 0x1f1c3f9883702da)) (q (w 0x71437c87d711da 0x143c4838155031a 0x2464014862f125a 0x18540058939001e) (w 0x3544024804b126e 0x212089c00f1232 0x265437b40858a4a 0x1dfc0f78423084e))) (q (q (w 0x1e5208ac1bb0a1e 0x1ac0328117910a 0x24b408a82690fe6 0x232c04289350052) (w 0x130c02589370226 0x24e449788e50092 0x246402f80570016 0x1bc08b4049801e)) (q (w 0x130c024805f00d2 0x3544506825a8097 0x2464025892b0152 0x80a024c049001e) (w 0x14a025c20703b6 0x14e16382c5068e 0xa4c16381c7043d 0x131a02bc8f30642))))) (q (q (q (q (w 0x17e4e189c1052a 0x1bc0fb82230435 0x14c101406580d2 0x1ae1f08c6a80a7) (w 0x3aa011c06d0045 0x132a036c5150376 0x2c1430b85730322 0x24b2042c6170ae6)) (q (w 0x1541e2407380e6 0x1bc1b5821b1612 0x2dc138405580d2 0x6b2054c5dd0bc6) (w 0x21cc3f640eb805e 0x1bc10d41138f02 0x66416c411580d2 0x73403381fc822f))) (q (q (w 0xaac16b811680cf 0xca407684fa822f 0x98c1c740ed893e 0x337c626843082ab) (w 0x55e34d869d0c06 0x30d20adc2d10e89 0x9440fe416584da 0x18844674189857e)) (q (w 0x34c08a419b8c3a 0xa3c13940d3820a 0xc9c64b81508353 0xd940184151841a) (w 0xc621984370c06 0x2e8a0d5c25503b1 0x2ddc2af815d0606 0x13602681aa835b)))) (q (q (q (w 0x74a0d5c2830ec1 0x6c64f0866f042e 0x10244618cc10491 0x30c1818368836f) (w 0xd5421981b7037b 0x6de32784090f5e 0x10240ab81bd0865 0x6f6168805c82af)) (q (w 0x1e6c24984650029 0x1ffc08241c58786 0x11c40e9821b0262 0x8cc66080df076e) (w 0x102427c89e10552 0x55c0db86ae83ab 0x231c31987bf0e4a 0x110448580ad0c3a))) (q (q (w 0x102466086530c5e 0x28da0abc00b0c26 0xf5c0ea82a90362 0x10242188cc106f2) (w 0x105a0abc157036f 0x102409581d58146 0x24220edc15703b3 0x18840a08033007e)) (q (w 0x11044888915118e 0x3e0ab81db001e 0x3c500803f0281 0x170a007c82f02ae) (w 0xce4198b5d0186 0x11040abc433118e 0x2c5cf819b0812 0x6cc5f184fe83b7)))))))) (q (q (q (q (q (w 0x30c15b82bb0606 0xa0c31084090866 0x188431987bf0e4a 0x117c2d186130596) (w 0x76e0ed800b001e 0x5c408241df836e 0x2f0c115806f0046 0x1ebc06f80150436)) (q (w 0x1c0427c82a90256 0x77c011c45f0812 0x76e5cf800f03b6 0x201422080330865) (w 0x76c039819b0812 0x55a019cb9f036e 0x76c20484410c62 0x8a039cb9f0016))) (q (q (w 0x3c0198073173e 0x30c618400f905e 0x2d7419884331216 0x10245cf81d919b6) (w 0x714488826b118e 0x3c22089150012 0x1443df4023905e 0x1f0c484863304ca)) (q (w 0x35c10d801910ea 0x330418681630186 0x2e7c55888330866 0x1884486860f0812) (w 0x11044638023001e 0x232a007c00b105e 0x336c48a40198596 0x125410480148047)))) (q (q (q (w 0x52007c00f0936 0x126c24a80338f5e 0x354073811480a3 0x2942039c45f039e) (w 0x2f440b240d587e6 0xf441941579876 0x1ce00480728337 0x24220dbc6050cf1)) (q (w 0xf0c35d41c58686 0x33a0edc0090926 0x16020bac8a702ea 0x1f4186862b0172) (w 0x2a3205cc6170506 0x235c16880ad1616 0x13620efc94f0172 0xf8416741e18836))) (q (q (w 0x10ac152880e83cb 0x2e60b180b883d3 0x14b44a181e912c9 0x6ec51f41f18a4e) (w 0x7de3d18c6083e7 0x38c18b860b025d 0x180c39681ac825f 0xc64cf80dd0062)) (q (w 0x180466480eb09ad 0x1a9c2a1857b0666 0x24e4441892a81d7 0x260c6868094835b) (w 0x6ec18e41fd861e 0xb4419641ff8c56 0x83657e83fc840b 0xce44a1868709a9))))) (q (q (q (q (w 0x27a0afc15f061a 0x25a00bc48b002e 0x76a04bc6230b22 0x76a04fc79b1356) (w 0x126c66e41db88da 0x182c02682c88423 0x87a026c48b0ede 0x2417e42178012)) (q (w 0x87e00483988433 0xe6a113c0090dc5 0x2418f42298012 0x8de0048d44846b) (w 0x1a079c00901e5 0x241a440078012 0x4de00481368477 0xba2060c0090181))) (q (q (w 0x240c442458012 0x2a600480a88313 0x54202bc00900ad 0x28c09a40098012) (w 0x4d620482ed03da 0x13d20a8c0070435 0x562123c0dd0812 0x90445e404d809a)) (q (w 0xfe204810f007e 0x229a087c0910f41 0x235c0acc1fd0e5a 0xa6425b424985a2) (w 0x56446b80910ece 0x188c42180dd0492 0xfcc0b38a25007a 0x110a124c32f129e)))) (q (q (q (w 0x278442180a3088e 0x18ac1418409173e 0x278417682e2849f 0x235c0718409015a) (w 0x253c124896d049e 0x93e4b289351226 0x31405f864713e1 0x1f442a81c10132)) (q (w 0x59c18683350886 0x26631582830c2e 0x264128cb9f1085 0x23e44ac8a251102) (w 0xcbc4a7881f02ce 0x19a12ac96b0c2e 0x5c42a58275033a 0x1a40e6810500a6))) (q (q (w 0x3b416880e3015a 0x235c07182d100ae 0x25b412786af04aa 0x2594489881f0492) (w 0x136c46b4053926a 0x11cc5cf882f1086 0x1db406a84b712da 0xcfc39987350f4e)) (w 0x253c197805304d6 0xfcc40f8167144a 0x14e49a89651226 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,51510039270701649893425175606079954963),(1,421969742839352174943318742096617521856516),(3,1040457422702567571),(4,77078245372369749291688086),(5,2089056),(6,765081100343942785382335553577),(7,17114521721),(8,119860593524871),(9,1878069771674386533),(10,14631420108),(11,69520577152638178315796614),(12,12214804534),(13,140204444622888),(14,631425893781194104018612510773),(16,886396201694690895436865437737),(17,118208037093448),(19,15369609373),(20,2040039),(21,14362280022),(24,347127895764734699411785498007832181006377),(25,14631452878),(27,14362091606),(28,7261984144513478249273217291558953),(29,120958628175924),(30,69825498357791),(31,631425591512796164919135240232),(33,4686036005152478371862),(34,9445881522747860533463),(36,96),(37,574473698252265853157117050920),(38,4665503919204100297630954187571241),(40,140202699579602),(41,74962256289208511681724469),(42,1035946124077244456),(45,100614239846440),(46,1035946124547391671),(47,77075810226497888053133352),(48,11474338740137988890665),(50,1049439877441421352),(52,9195020328),(53,1148554810351878184),(54,4685981958108659228713),(55,9195003944),(56,9731907624),(57,8892371093251775979560),(58,8486470663285670854790),(59,936835043887792261),(60,1753174),(61,2576145825548438628967520579952672),(62,4279892352219327225876),(63,1753209),(64,131951059804241),(65,101165137174568),(66,37783433336941040000999469),(67,828749203324977192),(68,12282159236),(69,55615605748119835616100384),(70,4685936895723972141088),(71,284361177856539911402049558135943037685206432252002308),(72,68625756456078315395662742737931534439),(73,15385147560757058314260),(74,1022603457747123634779745738814),(75,314473646385435442613838282814),(76,11419241678048401656425268547571792118069355339805),(77,673467491848248150193405566990),(79,9408979024653212901496),(80,257522661627091298389806456873),(81,16980353230),(82,4353823444803162210335),(83,139652339015799),(84,5192910949640875522083311016607930),(85,391843407708020765),(86,126458267099270),(87,12282150964),(88,208915598770268),(89,1491011),(90,37783101291044113199169589),(91,1117020816129425449),(92,37782732329115749858926620),(93,136904567087156),(96,626470506219318860588716105780),(99,3800484190578979282985),(101,517288683208231228818390202816414526087238),(102,14832746653),(103,4685995442519127883796),(104,17047003262),(105,828750303037939752),(106,911162256478245238453016535081),(108,7646782895129944035435735413088278),(111,9865429032),(114,846777893941313576),(115,968375087236694163),(116,4169428079252424957983),(117,626472924403035518565576253481),(119,9408974511156236009628),(120,139104932995124),(121,1148557009911996468),(123,4686022498754259845151),(124,139654150996065),(125,11363716797201985708077),(131,136905372770356),(132,4686035995256873549846),(133,2150128559605231334346751075393563),(134,10920981455022487576612),(135,61315002479261278094691803906389639271),(136,4353710854812276621334),(137,13245708058026588938281),(138,9799016488),(139,1139511322648936488),(141,131957436178623),(142,118211594543239),(143,828750297198477328),(144,1679539),(145,16912449588),(148,1387175209240772628),(149,1148544913002610895),(150,4353679328514568093727),(151,1148554809546825911),(153,2576145825246059586599376893771807),(154,1139536614235824278),(155,132503634845841),(156,140200551833772),(158,136901479661620),(159,136903359127684),(160,127008492937348),(161,26125523834744543262775689672621798926481331822614),(162,11843354688055209811990),(163,141304224432317),(167,11437526295343385714695),(168,8523427206779433435268),(169,4422035766125953499335997233741966),(170,279806488733480985624857493553),(171,4169459613798484131857),(172,4361032535711079418543180800761885),(173,968374535937130536),(175,41210936212175709734643653308760449053),(176,80274080735364),(178,13577312605488242499601),(185,1139536614437609678),(186,314466089897847857557971116052),(187,38387896287281850947977286),(188,64985297399527713002004542),(189,139104932995112),(190,14765301894),(191,126458266828934),(192,111225344864159682825822285),(193,4685981958111477760031),(195,1878116501724020789),(196,472950223541218124266982146088),(199,38388006936194704312893469),(202,945894397103030182360946376807),(203,10773389486384832880644),(204,95118829191208),(205,711638566623051829),(207,90718635196456),(208,125905154768936),(209,8523364136588206456872),(210,139650258878516),(211,31434764813860839572635665),(212,846779546632224820),(213,11363757329598632009769),(214,1121528806822936672),(215,1026915284114505769),(216,1157564206885044276),(218,9150404803663116771381),(219,1139540462862303411),(220,8154032906459559944223),(222,1035946124547383336),(225,139104932995255),(226,136895909134376),(227,100617059360808),(228,96218475716648),(229,127005338427432),(230,100616522227752),(231,127005875298344),(232,103366442500148),(233,968377286326796340),(234,16980263118),(235,9335137995816192131278),(236,140204712976599),(237,77078356169959120089358456),(238,1116994424627699753),(239,337598327651608581309467651799444873273372),(240,8707903660214080274472),(241,38387564200851427920633894),(242,16712081448),(243,1319590975911280644),(244,74962293187207959471120504),(245,455615736268187773978060488756),(246,120410952949910),(248,614088082995380117219798753321),(249,4685936895723770814496),(250,16711860310),(251,15348200035464847826961),(252,1711437685778751596),(253,314473344338429959794820833318),(254,1022603456898510352046453350453),(255,4169428061660104695839),(256,125358420115613),(257,8560118003803140194344),(258,118209782218792),(259,8560118009300698333224),(260,1761485),(261,93394205601241306692567093),(262,9371806280887733289013),(263,4686036011203685048382),(264,9445881516149851152574),(265,402911936754039420039921973648824408883204),(266,10671546500),(267,12483674284),(268,139100905914420),(269,9798992004),(270,136901480038535),(271,113809252466820),(272,139646433435745),(273,101166076813364),(274,136353803935830),(275,77380587633869974691758132),(276,828760199649271860),(277,1794205),(278,1148554808607260855),(279,9445872477611964604468),(281,140203169374423),(282,105015642783903),(283,990893085373300868),(284,633901471333153050184327495877),(285,12282224692),(287,4612122901679660310548),(288,1117010915222388856),(289,933445177628180501812059029557),(290,1148536114761793588),(291,15302582431),(293,4353710854812477947926),(294,38388006963242140734758953),(296,1148554258850709534),(297,14093884498193632993367),(300,100615448461398),(301,136904567095336),(302,16711868563),(304,140204444622900),(315,129359748680723983330164806),(316,38388006895679899986894865),(318,37782916796577930048831520),(319,101167016476724),(322,140754200428772),(326,12282388532),(327,12550823988),(328,136901614297140),(331,103366039732276),(332,824228558851022943),(333,169328347742228),(337,3137905),(339,103366442385460),(340,12415565864),(342,12416639028),(343,1711436585126076445),(350,6715326481396899692597),(357,100063679094838),(358,139100906020916),(360,12416639016),(361,14905469169393964777511),(364,846777897297674292),(365,16711622696),(366,9482765972356923162676),(369,139103053660295),(371,101164264759348),(373,314474552489441279634735104029),(374,118211594543254),(375,136901479923764),(376,101167016550452),(377,125909316911319),(387,175925820129311),(393,13577375657532561621039),(396,166648580919173126),(405,14698602655),(408,86871888371745),(410,4353679328514568085533),(414,12281348129),(416,136904097587406),(417,16711983144),(418,262474421489161483201370275844),(422,15385147564608570433577),(424,10604380193),(426,140202699579596),(427,86321730297989),(431,13208377720165559361615),(433,125358017388676),(438,136901479866513),(439,1022576860013929463193937829926),(441,9408974522152426127550),(445,1616862092596797462),(451,824256598410518567),(456,4686017987455299608605),(457,124806919127092),(458,37782658384512368349880352),(459,886442145340542829720847048774),(464,887312493034127412),(470,34156213156237182746738705),(472,4686017990757190131753),(474,1144040757646008425),(476,1153060609539834076),(478,125906363392052),(481,140204713058509),(485,139653412757623),(493,77380661434346622581719092),(495,139100570230836),(496,136905372803112),(500,106389641527147772424486943),(501,9408956496205822492724),(504,1022576255735541137062188507191),(511,118211393142943),(514,3984960646211910934569),(519,132506789388328),(520,14430027923),(521,16711622708),(525,128108608659496),(533,1085494519158989007),(534,3121473),(535,1139542662422175796),(543,125352446558295),(545,4353679326864830865430),(547,118211594543127),(548,12282265652),(549,124826092304153396034289690),(551,572025880273813596),(553,1441205210763886623),(554,1049454174516215860),(559,132506789404712),(567,1080992019110461481),(571,101167351906356),(576,1144036914993152158),(584,4612194984565083021344),(588,116010826104884),(590,12617965620),(593,37783433390979284707196964),(594,16712007732),(595,8560329705974398599375),(596,11806488217656794357777),(597,4685981958111746252841),(599,38387896273771601955577897),(608,15436906723),(617,34155954712645874571542550),(621,34155954870271862334890015),(628,37783101241478125596180500),(631,175928370511903),(632,131948912320599),(633,16107044951),(635,59487313999912299240833095701996822626),(636,1761476),(640,15385147562958699012137),(648,175928370339857),(664,38388006922704246530187296),(668,38388006931716393587351584),(672,17047625854),(679,1657456611449176161),(681,12349333649),(684,59543433993680521085132832),(685,4685981958111276490793),(687,175929444253737),(695,531457195313987606),(699,11437445230550093045801),(700,17181909044),(703,38388006922706995309355049),(708,1080994217999302828),(710,1035913684323213340),(725,8892375605649576943782),(729,1080995317645164718),(731,13208440776058035019846),(747,15385147558008279416877),(761,4686036011203080994878),(783,16644751480),(814,1819524075560099884),(817,93696104915636158239940630),(820,4686035998005652791334),(825,15302582404),(829,1153060608666992797),(836,1720444884026638398),(838,34155881083295567496683549),(842,11437373169107428777991),(856,1751936540138848260),(857,138553297854620),(858,139652943683742),(860,1080989263283986504),(861,9408956492909435781240),(862,1823994134176776196),(867,3514653),(868,11843318661460032880688),(869,1396163716931960851),(871,309519165997544756919495245870),(872,3481873),(876,1693419987324936247),(879,2576175538225075449395465035399212),(883,3547423),(893,3449129),(896,127008023134343),(897,1026941675414061188),(898,314474553079768622890031177759),(899,1148555906038071348),(900,1842030525603495980),(904,314472437570291788827159412772),(905,1144036915731349662),(908,3547445),(914,3547447),(916,552159645380695914853813379110),(923,3547457),(925,299617157098853710878579433489),(927,3318085),(929,38387896201687066527186975),(939,20771337609745775615891122542405337132),(941,1035946125889372310),(945,2576106208444534829790038247866390),(950,3514721),(952,208915598762037),(955,3416421),(956,3449189),(961,3449191),(962,3481959),(965,38388006990271438637482046),(972,933473892936837314568285249577),(973,1148557009375387855),(979,3481969),(982,124826092412252981700476978),(983,1720525),(990,762603104460553606615871422470),(992,881506399539414137166392369193),(993,125352446599209),(1001,3137845),(1008,88521356574736),(1009,88512699531280),(1013,421967749342211455522458759613479662010372),(1019,38388007003775639509983263),(1023,14429528197),(1025,2843688053165772835528431565428908416806674461),(1026,1035927977974374454),(1030,122060489285782),(1042,138551150108828),(1043,64987511328579828742283317),(1047,14899929271),(1060,5571448169104866164768),(1063,76169374143240391424721052),(1066,4612235521360111583261),(1074,4686017994055791935519),(1076,4464634540572782354461),(1078,14429184023),(1081,1720389),(1082,15369691269),(1088,4612208498112744235040),(1089,140204444623077),(1090,1867923),(1094,138546787393623),(1095,563012082606710825),(1107,1441221706256932893),(1109,314474553264218049226603929629),(1115,314473343821916608937186484265),(1121,14899929286),(1140,140204713124024),(1146,108314244595845),(1150,118211594215559),(1151,13134545706772720951337),(1199,125358957019342),(1208,175925551693855),(1209,175925551685661),(1215,1148536116574019782),(1217,3383607),(1219,3416445),(1224,1459226207484157956),(1230,991319),(1232,3383679),(1236,3121521),(1237,1139547059999326328),(1252,85768417239068),(1253,15827743316089871400992),(1255,1720444884831944759),(1261,1396185707164614694),(1264,1802455),(1266,131949516365865),(1268,16980263069),(1269,139650191056927),(1271,3416373),(1272,262463237744553761983627837444),(1275,139650191532151),(1278,3449209),(1282,3383655),(1285,950360688727212182),(1290,118207634505758),(1295,37783433390979284707082260),(1298,1761373),(1302,14899929238),(1311,571987392601571360),(1314,421967749342159458715783104809592705564676),(1321,1387172460595945508),(1325,11437512784544503603238),(1335,67),(1336,14362288225),(1345,175926021447709),(1358,17181909175),(1361,79172421296209),(1365,3481897),(1368,1720413),(1373,9408965508355497320607),(1375,4353710854812477997088),(1378,1927609366165757972),(1379,15369732229),(1380,137454121574547),(1383,138553766912117),(1384,2548009),(1386,107598678076772488547999780),(1387,71946818278980552635422414790740557830),(1388,12349259809),(1389,11437512780696078565407),(1397,14093884498192760496183),(1404,16712007863),(1406,139650795937950),(1413,896317493198864519),(1416,1693419988264484965),(1423,126451958226985),(1432,39881687938962269401209586782764712082),(1436,38387564200847577482264593),(1438,963870386419851397),(1444,1711437685778710620),(1447,14093983877),(1450,14093884498194169970750),(1454,100066161918015),(1456,4279883343371878826016),(1464,123314603042287727034376258),(1467,175929444081696),(1471,1117018059497611305),(1476,136905372770487),(1477,11437553330685045162015),(1479,139104932995304),(1480,9150589481488032718968),(1481,74961333861926786544353400),(1487,17114521759),(1491,1711437685778686053),(1495,136901479891103),(1496,131956831232041),(1501,107598678076773038438522948),(1505,108312969494662),(1510,7932955736241568268447),(1514,138553096552604),(1515,995374690807808016),(1526,8781690634858913194150),(1527,1139537163991171100),(1531,15302541444),(1533,4686036008453496299552),(1537,38388006981253792948478007),(1538,100615448461384),(1542,1004420922859913246),(1545,140204444623080),(1549,111225787599528250737033264),(1552,126456051982423),(1557,11843341154166113714198),(1558,1148554806459515039),(1560,31132127499066211769253910),(1568,139652406427798),(1595,14093884491596093440062),(1599,77380144830929271837294767),(1606,14093884498192559169598),(1607,14430027926),(1614,107598678099293235598630948),(1619,1396185707164639254),(1620,572008833413857312),(1630,4686022498754260090912),(1634,14899929223),(1636,9335137996365948010660),(1641,14093884491596093382687),(1642,1387177408398270484),(1645,16980304029),(1648,175930383532063),(1651,175930383720496),(1656,122060489285767),(1662,100062068400182),(1673,125351037247575),(1674,16979828883),(1676,125908712800453),(1678,3800484176835083935785),(1680,7674732831760427630725),(1682,1387164214258737193),(1683,14765744324),(1686,93997782959210404992327709),(1691,139646433435735),(1696,175924880678944),(1699,14093884491596093481054),(1701,124826276857168574034927678),(1703,35062427716426863030337565),(1704,2031703)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2738421 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25ac06e8135048d 0x256401e818f1086 0xfc0af405782ce 0x7645cf896b1086) (w 0x244c40f805712da 0xfe029893512ca 0x15e1ba80830435 0x15c21c811b0a09)) (q (w 0xb1c1628a0b0c12 0x38c16881cf01ce 0xfe029803f11ae 0x21d446b868d1285) (w 0x12dc2398141105e 0x9ac19f87350eda 0x244c1f98053007e 0x207c0b38965144a))) (q (q (w 0x1e840b2403f926a 0x14e31185910122 0x1644311810f0b99 0x19e4b9884280af) (w 0x17dc0508381096d 0x121428d81bb0e86 0xc6c2bb87230eda 0x39e204895e8143)) (q (w 0x1c040f4887502a1 0xbcc66440ed8812 0x5d414d8473030a 0x229c39789ef02ce) (w 0x2f405f8002821f 0x103c08740038506 0x27bc00187bd1286 0x1cbc0e081bf1306)))) (q (q (q (w 0xc3c4538a3f0e5a 0x107c04f896d007a 0xa0c01f88f912b2 0x43e40f81670c56) (w 0x2fc32385d713e1 0x32406281bf0e5e 0xcd44b9807d10aa 0x2e7c421830d0886)) (q (w 0x289430b818f12da 0x18ac14188f912b2 0x7cc4b6407d82ce 0x1f44b5809f021e) (w 0x207c0b38283007e 0x105a03ec94f126a 0x54a062c40905c6 0xc0c3fd8bcd02da))) (q (q (w 0x210c45583f503da 0x244c01e862305d6 0x13c47e881f02ce 0x3144b58473191e) (w 0x20bc071840905da 0x253c03e88d7015a 0x35041f2810a809f 0x1cbc1888127096e)) (q (w 0x24c11f86c70eda 0x25b2049c167158a 0xbb4062804f01de 0x235c0718409015a) (w 0x39a027c93500fa 0x37407685ab03da 0xf451f88430366 0xfc04f828312da))))) (q (q (q (q (w 0x207c49a8167009e 0x1024401884280fb 0x25b430b8283173e 0x59c4ac896b031e) (w 0x1f603e881f126a 0x1f446b82d100e5 0x1ce027803f08be 0x229c4b68b9f00cd)) (q (w 0x250c69289ef0e5e 0x207c01f807d0a6e 0x19e039804f126a 0x323c0f683d501cd) (w 0xf4421882f01da 0x13c49a803f12da 0x27c03388d701c6 0xe143e0407d807e))) (q (q (w 0x7b425b894303e2 0x1de43b6829901da 0x1f2c3e788430e32 0x28945a4803d0fa2) (w 0x207c0b38913007e 0x235c0718073009e 0x25ac30b893500ce 0xe1c10940c580fa)) (q (w 0x2fc19c83070242 0x24c39786f9017a 0x1aec4a183a30a02 0x20bc076884308e6) (w 0x256447c8a25173e 0x207c0b38913007e 0x235c0718073009e 0x24d403e896b00ce)))) (q (q (q (w 0x1fea01fc0c512da 0x235c18783ad036a 0xfc0b580dd040a 0x164449a89130a26) (w 0x13e4a7896512da 0x19e0b184850265 0x13427b84731a8d 0x28144d080950606)) (q (w 0x1b406a88d70f42 0x210c0b580dd009e 0x25b42c8862300ce 0x253c289803f144a) (w 0x244c49a896507e6 0x48435d882e809b 0x25ac05c81df11ae 0x253c01f811919b6))) (q (q (w 0x13e5cf884302c6 0x1aea039c935009a 0x235c4a1882f004e 0x25ac42180b9111e) (w 0xfc08c8cdb173e 0x253c4b2804d00e6 0x3743ad404d926a 0x102401e884302d6)) (q (w 0x13c039c96d007e 0x250c1348558809f 0x11ac01387fb083a 0x20bc3ad86bb02de) (w 0x2e40b188d701c6 0x10245cf896b1086 0x1cc01f811903b6 0x244c4a7804f0a36)))))) (q (q (q (q (q (w 0x4b2026c935009a 0x1d8a027c62b0376 0xbb40664073890a 0x102406e807d93c2) (w 0x4ac0664093807e 0x102401e841712da 0x13401f80931086 0x4ac100403f926a)) (q (w 0x1163508044809b 0xd94061837b0b6d 0x1024187882702f2 0x37408040938b22) (w 0xa44a9803d1076 0x25612e811505b6 0x9da039c31b00e5 0x40c1b2815d1396))) (q (q (w 0x24c40b40c5991e 0x11cc062409382b2 0x24c41640c5945a 0x31406e80e300ce) (w 0x37422188468127 0xa0c31581010186 0x97408a82db11b6 0xfc20489e91046)) (q (w 0x8342c481b6818b 0x2c2c0518afd0d6a 0x56c64782ed029a 0x38c0de80ad105e) (w 0x252064c40913d2 0x24a062c03f018a 0x59c045409387e6 0x235440e8283061e)))) (q (q (q (w 0x32406286230126 0x289420489e9012a 0x97408a83430052 0xfc16d863d0a0e) (w 0x55c3f181048117 0x24e2c8830f02b2 0xd0c04586ab0509 0x9f2045c049007e)) (q (w 0x40c516815d08e6 0x1cdc4b888ce812b 0x2c404a87d101c6 0x24ec41d856702c6) (w 0x26204ac02912a2 0x185c0b180b91102 0x29bc4a2893d1072 0xc3461584528133))) (q (q (w 0x2d45eb884504da 0x4141a9811902de 0x30c20b841917aa 0xa0c31580990202) (w 0x25431e85070812 0xd0c16d811507e6 0x233443980b48163 0x316204834311b2)) (q (w 0x312064c4090459 0xd0c1f980950162 0xa4119825d022a 0x3245cf82db11d2) (w 0x2e408c8bd4812b 0x25344b3884111aa 0x10245cf80c9012a 0xb6c47480290466))))) (q (q (q (q (w 0xfc512808b0092 0x24c39684ee8117 0x24e284830f03fa 0x14c3f7816d0335) (w 0x24c46380e302b6 0x45416d8917120e 0xd0c484850904ba 0x14e014890b1222)) (q (w 0x245405a835309f1 0x2444484805311d2 0xd0c16d808b1216 0x14e01f8029144a) (w 0x92a045c11d043d 0x20640518167088e 0x102401489e913c2 0x190c0c3872e8127))) (q (q (w 0xc3c04989510abe 0x102401489530c4e 0xbb43d780108127 0x37419580750023) (w 0x24c03684db108e 0x28b203ac4090052 0x28144d08c8f032a 0x35441687a101ba)) (q (w 0xa446d88cf00ce 0x134433c406787e6 0x28c302820d1a4e 0x2c2c4f4813502e6) (w 0x323c176846f0d56 0x2b457c8a9d00ba 0x1d403380e305aa 0x1760148bb10812)))) (q (q (q (w 0x2443968ad916ed 0x1b446580e305aa 0x17449689390c46 0xfc02980291762) (w 0x336c40e405d944a 0x276c4c1872d114e 0xa0c2bf81bb12ce 0x2102033c029129a)) (q (w 0x1aac2378135007a 0x23540718a9d15f2 0x25a4014893300ce 0x176029803f00ba) (w 0x21d410d80511989 0xa12033c40900a3 0xa411986a1008a 0x1d61aa8cc4808b))) (q (q (w 0x254444780511275 0x20da048c4090052 0x19c04c409383fe 0x2e7c26d8845111e) (w 0x1145cf80910126 0x19e0148bb104ba 0x236444780511199 0x11412e84090192)) (q (w 0x58c027404580ce 0x13c5cf8840809f 0x11bc57c4051929a 0x24ca033c029025e) (w 0x19c46a802900a2 0xfc512805d008a 0x5b407f404580a6 0x241c0c18aa31066))))))) (q (q (q (q (q (q (w 0x231c07182d500ae 0x242c5d8891700da 0x146488826b0052 0x136c4198c0d0061) (w 0x2444014890b1762 0x241c03388c70cfa 0xfc029804500a2 0x12140b1807a8063)) (q (w 0x863238020808b 0x1463cd83c30029 0x1435a87130e05 0x1024056882f05da) (w 0x5fa029c0e30052 0x37401484090022 0x9344a840118656 0x17601e883a80af))) (q (q (w 0xcc402e808d0579 0x6ec6968ada80bb 0x211c4a388230c56 0x150c02e895311b6) (w 0x1a9c4f48b8f153a 0x233a02ec4090052 0x58c050406780ae 0xaf42bf8845122a)) (q (w 0x2e24029406780ce 0x236c027884680a7 0x174029806712a6 0x440f285b90052) (w 0x58c1ca40118092 0x20ec49d8283061a 0x2b6a029c8cf12a2 0x6ec422894500c2)))) (q (q (q (w 0x15cc010405d8c56 0x63420281130946 0x17430b804f1072 0x8444af40218506) (w 0xd3439783390606 0x236441688cd02c6 0x141c1f080530042 0x2e7c0648c1300a2)) (q (w 0x8cc44186a50812 0x3472010c0290022 0x24b40d688cb061a 0xa433e8b9f106e) (w 0x843528a9d0036 0x289401f80310022 0x8625f81e08023 0x187a018c6c9067d))) (q (q (w 0xb4c344403f8022 0x10432589a10d7a 0x1cb40c98191017a 0x5d4654824b197a) (w 0xa0c0b388a71a9e 0x32f2027c619061e 0x185c3218c030966 0x1ac4366806280a3)) (q (w 0x26c092809d006a 0x1db414f84b7017a 0x1cd40c989ef0da2 0xcfc5b0872f0e66) (w 0x1864141826d07f2 0xcfc216808e806b 0x1914201844a80a7 0x1c241f78b710216))))) (q (q (q (q (w 0xc1c1f484b70622 0x1f3c39b876d1506 0xabc44087d10f8a 0x10ec3f7405d88c2) (w 0x1e82030c7f10fe6 0xb1c0b281b306de 0xb5457c80db0a0e 0x2ce4181830f118e)) (q (w 0x11f4419816d00c2 0x244448b8591007a 0x1240ae843b1216 0xfc01480110056) (w 0x19e21d802a80c7 0xb6c08f408d8022 0xfc187806d1672 0x44015847d02ce))) (q (q (w 0x2ebc4634091807a 0x245c01e88330122 0x2724046890b1222 0xfc01480110056) (w 0x296a031c0630092 0x1cb400e89830606 0xb6c5bb88330376 0x23a41428167014a)) (q (w 0x231c48589111022 0xa454e8c21011a 0x440fa80630d42 0x41200ec049007e) (w 0x17a038c07105b6 0x2aea02fc0db0106 0xa4c14a80091662 0x30b419480db0c0a)))) (q (q (q (w 0x12ec1cb87ac8013 0x18f44848a050a0e 0xabc16d83430f8a 0xc0c18586cf0922) (w 0x11d423d824b0ade 0x11cc2108423084a 0xa4485862911ba 0x59c14184610c2e)) (q (w 0x5b403840919022 0xd0c48480350fde 0x1faa01ac16711ba 0x1cb405e80bf1306) (w 0x6ec5bb84e9157e 0x22044198091006a 0x18c14181670156 0x242c314890d11ba))) (q (q (w 0x44482803f0052 0x245440884610c2e 0xd60468911003a 0x11cc23f80091065) (w 0x172004c2d50052 0x17c1a188330d72 0x244430b890d11ba 0x2414004816705aa)) (q (w 0x32a02ec03f0022 0x198425b8645068a 0x1cd450289870eda 0x2fc2b6872d0e5e) (w 0x13a42488b77017a 0x2457c850700ba 0x118401a88c702ce 0x245440886290c2e)))))) (q (q (q (q (q (w 0x24344858911120a 0xfc0148011011a 0x26024801d00c6 0x24b400ec43b1215) (w 0x334a02ec029006b 0x20cc03081650546 0x5ac0b785910a0e 0x23a408289170c7a)) (q (w 0x17468a82db022a 0x12401f800903ea 0xfc0fa843b0022 0x3fa02ec0110092) (w 0x223202fc16b01a6 0xfc0fa804900ba 0x5ac5d7405d8022 0x18e014801c80c3))) (q (q (w 0x20ca038c049007e 0x60c030c8c700c2 0x124135800900da 0xfc0fa805d00e2) (w 0x1a841dc405d8022 0x2402e846d122e 0xfc0fa843b007e 0x43202ec0110092)) (q (w 0x2232036c66315a2 0xfc0fa804900ba 0x2b1c237405d8022 0x1c60148af9027e) (w 0xfc0fa805d09e5 0x26a42a7405d8022 0xb6c02f408d8ee2 0x7dc3f7405f9066)))) (q (q (q (w 0x14242b3836d0026 0x17c05c81c5118e 0xfc014843b1216 0x17401580090232) (w 0x291202fc0110092 0x23c3e887250d2a 0x1b40c58052811f 0x109425880611102)) (q (w 0x29bc30b847f095a 0x1b621d862904d6 0xc14185845d0ead 0x23a029cabf00a6) (w 0x294c0c580530966 0x6ec00681ab19aa 0x18a413586170506 0x115c0388416801b))) (q (q (w 0x2ddc39a876d096e 0x1841b681630102 0xf04036800d118e 0x10ec4848027002a) (w 0x223c04680630456 0xfc00480291762 0x12402e802b14de 0xaa004c05f0022)) (q (w 0x24008804909e2 0x36014890a8013 0xbec0754027807e 0xfc353846d0cf6) (w 0x242440880090af6 0x1760bd891480a7 0xfc014805712a5 0x245a02bc0090b72))))) (q (q (q (q (w 0x15e32d80570afe 0x231c57c85431211 0x12421d805c80bf 0x440158009007e) (w 0x12423e830f00a2 0x146008802b0c4a 0x3e40288af9118d 0xfc1f080490876)) (q (w 0x146008802b0012 0x23fc56a80251321 0x2d2450f87cb0ef2 0xc2432e86df0e7e) (w 0x2143eb8253191a 0x14c48a4025869a 0x1e143968039114e 0x260c4f787771556))) (q (q (w 0x9c2bb871d0e42 0x44015843b00a2 0x9e00480f9061e 0x9c48a81c3118d) (w 0x4401580090876 0x1c440124027807e 0x17c0c684bb0a1e 0x185c3218057001a)) (q (w 0x3e423e8625004e 0x29bc004803f0876 0x12402880110056 0x231c0638908804b) (w 0x1a9454e801b1106 0x44015843b001a 0x12401f8009004a 0x4622080488013)))) (q (q (q (w 0x236a00dc1c70581 0x211a012c8c9001e 0x24e2013c835001e 0x339a01cc919001e) (w 0xfe004861301f6 0x246a028c42b03ad 0x25a2029c947001e 0x245a02bc923001e)) (q (w 0x204a02ec905001e 0x2b5a02fc823001e 0x1c9401f814f0002 0x15940fc87d10e6e) (w 0xa7414f81850042 0x24309830f0416 0x614184c314de 0x29bc1c880030251))) (q (q (w 0xc3c0a782830e32 0x184c31987bf0e4a 0x29c400440218012 0x38c0d18100807f) (w 0x1024380801905a2 0x660248009007e 0x172030c99d0011 0x12403080638882)) (q (w 0xc6414f40618012 0x1b60048613053a 0x59c027886d0495 0x24244868cdb1022) (w 0x29bc2208a71122a 0xc3c00486210092 0x1e2a027c01900c2 0x242429c84c50962)))))))) (q (q (q (q (q (q (q (w 0x82c14e86330882 0x29bc309804f0486 0x188414184df0092 0x64030830f0012) (w 0x129c0ea8914809f 0x29c448684090002 0x13c25f841b0882 0x6400484df0092)) (q (w 0x260c001400180c2 0x28fc067872d0082 0x59c01e88a70496 0x18841418a6f0c26) (w 0x122001c30f0012 0x53c0364019807e 0x1c641878021194e 0x18cc14187bf0e4a))) (q (q (w 0x400783cb0c26 0x2400c841f00c2 0x1240048441118e 0x24011858c807b) (w 0x2428b80190002 0x10600c841f0006 0xc0208bef12a1 0xf400c841f0002)) (q (w 0x400488050092 0x1f4c0364041807a 0x704270804316aa 0x242a021c30f0506) (w 0x19a400180430882 0x6400783cb083e 0x10401e80090002 0x2400088050092)))) (q (q (q (w 0x401e83b5007a 0xf60048019001e 0x1540a68713046d 0x6f4417808305da) (w 0x3c000840901fe 0xf407182d10012 0x329c16540018032 0x1f8424040198186)) (q (w 0x1cdc00784a90042 0x184c31984090f7e 0xb2c004841f0002 0x102451682ed01fe) (w 0x64004800f13ee 0x27dc31987bf0e4a 0x7740048613001e 0x18c00480010c5e))) (q (q (w 0x660248009083e 0x3c24081ed0065 0x1024176882f0012 0x6600c802181c6) (w 0xc12680231021 0x107c483805d118e 0x2428c852b0a5e 0x601080190002)) (q (w 0xfa001c37107fd 0x3322000c0490002 0x68420782a90726 0x11cc3cc40098002) (w 0x20cc24281fa8033 0x6ec45b836507fe 0x28c463890b061e 0x3c4fb812313c2))))) (q (q (q (q (w 0x8658f84410002 0x144004800f01f2 0x409189e108ca 0x102406f808a8013) (w 0x122011c00110ea 0x104410d40098012 0x882019c70106e2 0xec201ec00f0042)) (q (w 0x24e4499892d0b22 0x8c004803d1196 0x48c4f080a30066 0x4007840910ea) (w 0xf607181a48013 0x26000800f0012 0x6c201fc00101e1 0x10600085790826))) (q (q (w 0x24020824105d9 0x10244f088750146 0x1fc004c0010246 0xaa412d89128087) (w 0x10ec49a404f8002 0x244a027c04f0686 0x10ec028c00101e2 0x24442ad890a80ab)) (q (w 0x2ea030c47d0876 0x18467e806d8002 0x13c02a8d510052 0x12640a382a6809f) (w 0x104c2bc88e901a2 0x4015804f0c3e 0x48c00480430092 0x5ec48840098002)))) (q (q (q (w 0x86c2268cf08087 0x278443a8223002a 0x40d082a90046 0x566a880790412) (w 0x204425f84a70199 0x1024283852f163e 0x2854516402393c2 0x8c2f98473090a)) (q (w 0x21d4321860f10aa 0x102403e40238012 0x1560b38530809f 0x253c02a804f103d) (w 0x2ac443a824101da 0xc3c01180090812 0x2ac44f2844e8047 0x12ba027c0090812))) (q (q (w 0x2e4438940618b22 0x1844a781410066 0x13c48989650a5a 0x278410488750046) (w 0x24321867d0812 0x113a011c015006e 0xcc68c404f963e 0x1024380821b000e)) (q (w 0x24d2003c87509f2 0x278422b8007009e 0x8c00a89190012 0x18c01c40079aa2) (w 0x124003843d002b 0x1aec12084328047 0xac204820910ea 0x1c011896d1aa2)))))) (q (q (q (q (q (w 0x8e187820e800f 0x231c1de8c05015d 0xf201cc0110002 0x1c01c403d8002) (w 0xfac01e861e8073 0x401c800711ae 0xe624280f6800f 0x13e00086ab0af1)) (q (w 0x97410480750435 0x4083800680c3 0x1c6000810680c7 0x2432d8061009d) (w 0xac003807110ea 0x1a004c0070c5e 0x1f8c08f40618686 0x6ec21d8b8b0826))) (q (q (w 0xa408c801d0002 0x2bac3ef872504f2 0x2044230805480e3 0x229c40c40558876) (w 0x1f7c39b807100aa 0x79a02ac02915d6 0x7bc00f819700b2 0x260c37d86cb021a)) (q (w 0x1444018872d0e62 0x154c3f78aa302d2 0x104c13580e91066 0xa45d881bb1222) (w 0x2cc261843b0002 0x18c03080070012 0x1c01480350092 0x33f4004401f8012)))) (q (q (q (w 0x1c0368049003e 0x86c037804a800f 0x8640d482168013 0x81c101822f0392) (w 0x86200fc00100d2 0x1bc07282030396 0x88c00f821b0012 0x642f940098002)) (q (w 0x6618785190c66 0x14640dd87290f31 0x5a40d3401f861e 0xd60b388188063) (w 0x742025c00104fd 0x414b40598002 0x18e00082a680c3 0xa3a034c0010519))) (q (q (w 0x4166406d8002 0x1d600082d880e3 0xbba03cc00105b9 0x4252407d8002) (w 0x20e00082f08103 0xe4a042c0010431 0x4383408b8002 0x23e0008226811b)) (q (w 0xe82048c0010451 0x42bc40938002 0x26600083da812b 0x10ba04dc00101e5) (w 0x422a409d8002 0x29600084768143 0x7aa055c0010475 0x409140ad8002))))) (q (q (q (q (w 0x2c60008498815f 0x112205ac00105cd 0x40e940b98002 0x2f600083de8177) (w 0xa4205fc0010559 0x420940c58002 0xee000803a818f 0xaa2060c0010181)) (q (w 0x40cf40c98002 0x33e000833c8197 0x662069c0010489 0x409e40d58002) (w 0x37e000826081b7 0x1272032c00100c9 0x407240e38002 0x39e000811681cb))) (q (q (w 0x6c202dc00100b5 0x69c3fd40018002 0x3f41ab816081d3 0x2fdc002817e81d7) (w 0x235a002c0070812 0xf8c03980ed8596 0x97c61880ec80e7 0x23e63f808e81db)) (q (w 0x178411e85a9042d 0x3b4060808f0cd6 0x304030860500da 0x115c33e89eb00e6) (w 0x1ce00384df016e 0x210c285801f0db1 0x30c0398839105a 0x2fdc017802d000a)))) (q (q (q (w 0x278427c80c90146 0x188c26f84090662 0xfec054401f800e 0x19bc33881710b52) (w 0x394082808500e2 0x28c2048bf7016a 0x5c2017c00713c2 0x2d4060810507f6)) (q (w 0x3845fb80b70176 0x2784051802f000a 0x242a002c0070812 0x231a017c94f0022) (w 0x142039c01103f6 0x141c0d9807301d2 0x169406484a70a0a 0x3d41ee8d2108e6))) (q (q (w 0x102401984f905da 0x28c1b888c307a2 0x219446b405193c2 0x141c2fd85eb0222) (w 0x182403080c10072 0x10443808bc300a2 0x102417680c309f2 0x28c1b888c307a2)) (q (w 0x14633e89eb13c2 0x18630d862711ad 0x190c03081630071 0x210c30a801880e7) (w 0x1c0308839105a 0x12143fb401980e6 0x233c4a7883b0a4a 0x6600380191276))))))) (q (q (q (q (q (q (w 0xd44227810911ad 0xf4403b82390a0e 0xbb446180c307ba 0x6401985a506e2) (w 0x11b406680af0d52 0x32427c84090cfa 0x1ce00389e108ae 0x20ca028c06100a1)) (q (w 0xbc02888430882 0xe200fc01f0662 0x36436c402f8c86 0x20e441688430a4a) (w 0x30c0038061005e 0x6422684df145a 0xcc400f80af17aa 0x10244f080c900e6))) (q (q (w 0xe60988104803f 0x10245fb80b501ca 0x2fea028c00713c2 0x20e441688430c22) (w 0x278422b8061005e 0xe2017c331000e 0x1c0401980bb016a 0x102406680510032)) (q (w 0x66057802f13c2 0xf442f1813702e1 0x230c0388671020a 0xdc400080bb016a) (w 0x1438080330b4a 0x278400c89e90146 0x2442002c01f0812 0xdc00289650022)))) (q (q (q (w 0xc10040058092 0x1c204890b1022 0x1ffc3f180fc8033 0x3743e183630e76) (w 0x215406484f90412 0x1840578acf0c86 0x7e003830f0276 0x32405180030041)) (q (w 0x7c001c65b13c2 0x37447a8bf6803f 0x86003840909f2 0x28b200fc2cb003e) (w 0x7c10480dd1722 0x160248005006e 0x12a00fc67d0079 0xf4002402f8196))) (q (q (w 0x21402c40058cfa 0x39c11a82c7038e 0x892019c2d100d2 0x21a002c049000a) (w 0x110c40840378192 0x12c14088c71066 0x30c07080d71786 0x32401084f9006e)) (q (w 0xf606480508073 0x310201cc4410072 0x8c00c40518cfa 0x2bc567864310aa) (w 0x1c010830f0006 0x5142294003918e 0x30c41988c716ba 0x9ac5bf800300a2))))) (q (q (q (q (w 0x1c00280610072 0x16bc5f640038882 0x214051854b0396 0x24c05780090116) (w 0x38406b87051786 0x844218037090a 0x16e435680c9007a 0x13e44a188d70cfa)) (q (w 0x2600389e108ae 0x11442180dd1725 0x1024104800916fe 0xc003894311ae) (w 0xe0248225000a 0x9640194009803e 0x338402d80af106a 0x1cdc0678b77174e))) (q (q (w 0x2c443db89870f7e 0x246c28e867d014e 0xc0048925000e 0x1acc1a04003800a) (w 0x1c339400593c2 0x41409880a08013 0x243ff8081018e 0x260018409082e)) (q (w 0x844f086b30e25 0xc33e8005018e 0x1600180090082 0x26014846f0101) (w 0xc31780050055 0x10a002cd510007 0xc00280af0876 0x19f40f2804e8033)))) (q (q (q (w 0x6600c865b000a 0x244200fc0071211 0xc057843b007e 0x19bc01d4023800a) (w 0x1f40418059035e 0x1c54e80c500d2 0x5f40dc88328067 0x1a405c821d0156)) (q (w 0x242430a8055118e 0x6400180070876 0x2fda00cc023000a 0x1e404a40238c16) (w 0x32745dd818506a6 0xa44858d4b0eea 0x20ca01bc43b05b6 0x204401cc5530286))) (q (q (w 0x12d4133890d1546 0xd7c2e58181084e 0x11f42c88177012e 0x242c18982db0876) (w 0x16e404e843b0052 0x1b9c3c187a7000e 0x273c3ef87d90fb6 0x2cc23e80370bd6)) (q (w 0x1fba01bc30f0562 0xd7c2db84270072 0x1f640b286e70f06 0x31dc0df87a10fbe) (w 0x11f42c881e31a96 0xc3c21d82b10166 0xa4408890b02ce 0xb6c2dc809d0876)))))) (q (q (q (q (q (w 0x15542b4856b000e 0x7c0068509006e 0xc00c80050876 0x12ac01a807a801b) (w 0x27400f800d0a42 0xc23e843b015e 0x1401480190b72 0x16c06d400d800e)) (q (w 0x33f200fc43b118e 0x34057801f0066 0x12001c0050006 0xc32d86ab012a) (w 0x12433e80190b72 0x1600489648007 0xc003843f00a5 0x25b2006c0071286))) (q (q (w 0xc0158965013e 0x354400180150033 0x21a402f401f815e 0x14240128611004e) (w 0xc06480bd001a 0x18340008098801b 0x1024104864f0d76 0x324006802b12da)) (q (w 0x1c00184df0982 0x6057801f1aa2 0x36064802100fd 0x32400680210055) (w 0x1640728022801b 0x3200fc0070192 0x52000c0011aa2 0x8cc238400d8006)))) (q (q (q (w 0x56104803d13c2 0x25b4000865b09be 0x3544001800d124a 0x86c0468ac88003) (w 0xbc04480a48047 0x600082d100d2 0xb4403483270035 0x3540c480748037)) (q (w 0xb1416080470272 0xbc0488023039a 0x6e00d82d100d2 0x8e00680031a6d) (w 0x36024843d0019 0x26ac1b9806d109d 0x4ac35d808d005e 0x8244f0801f17ee))) (q (q (w 0x25b4010803d0812 0xc00380c9124a 0x35440068001129e 0x130400d8952801b) (w 0x12a010c0070006 0xb04011813901aa 0x1a40008021039e 0x392010c00d05a2)) (q (w 0xb44044806f0312 0xb044b6813901aa 0x1a44a781cf058a 0x4010800d05a2) (w 0xc2a040018006 0x105c33786aa801b 0x3440588063012a 0x34001800105b6))))) (q (q (q (q (w 0x8e03280808043 0x18bc01480150055 0x16ca00ac2db11d2 0x209401d869f0d66) (w 0x1c6894027811a 0xd7c1f88154805f 0x117422c87750676 0x2b4265872f0f02)) (q (w 0x244435c8b5d0026 0x12ec05988c7121a 0x61421d80070c2a 0x2fdc30584010162) (w 0xa4610841f167a 0x52c0134013800e 0x9e0b582150292 0x18f42838013005d))) (q (q (w 0x23a4013804902ba 0x54024801d0052 0x7c4748105015e 0x8416d806b0052) (w 0x416d81010002 0x4e00082db0046 0x8200ac0f912d1 0x401484c10036)) (q (w 0x24e2000c0070026 0x244a009c003002a 0xc02e4015887a 0x12200ec9130037) (w 0x244200ac01d002a 0x4e009801501be 0x6ec01840158022 0x1fec4a78527061a)))) (q (q (q (w 0x37c4a188d71086 0x2e00380010016 0x354401584090099 0x2e00380df0016) (w 0x3844bf812b002d 0x2fdc1008b4f005a 0x102427c888501d6 0x37c0b78d510056)) (q (w 0x2122005c0070016 0x215440685fb0be2 0x2bc5ea86bb0c2a 0xac00c84090412) (w 0x207c198830d0876 0x1244a188d71086 0x2e003800b01be 0x2c5cf80670091))) (q (q (w 0x2e0068013002a 0x8c402480d300cd 0x2c00880b901c6 0x12005c00d0026) (w 0xc000800700ae 0x2c49980130876 0xc06880b8800b 0x12421e801a8017)) (q (w 0x1c0048912801b 0x142dc800d0002 0x1454014893a801b 0x1c0008b7f0a42) (w 0x34008896c8027 0x14c4a140158006 0x29c200bc003000e 0x30c269400f801e))))))))) (q (q (q (w 0x4ac176830d129e 0x2e7c19880a31086 0x24942048cdb13c2 0x3e00080af001e) (w 0xc007802511ad 0x1402480150876 0x142dc8009001a 0x34a007c001000e)) (q (w 0x4449280bf0106 0x12400ac43b00d2 0x34057800b0136 0x1b644b6400f801e) (w 0x942001c00311b6 0x4446b892508a6 0x1e9439b89fd0006 0x4c00b8c1b0f56))) (q (q (w 0x402483f304d6 0x14024800f0876 0x540054003801a 0x2400680490006) (w 0x1c00080050b72 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h28 h30 h32 h44 h64 h74 h76 h100 h106 h112 h122 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2738421 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3940,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1038,Z2064,(R u121 Z2939 121)⟩,⟨⟨(R Z298 u69 69),Z4013,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1235,Z2390,Z3228⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),Z4101,(R (R u76 (R Z615 u74 74) 76) u108 108),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,(R Z1550 u96 96),(R Z2644 u123 123),Z3517⟩,⟨(R u85 (R u65 Z873 65) 85),(R u44 Z1823 44),Z2794,Z3786⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3959,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1076,(R u44 Z2171 44),(R u57 Z3003 57)⟩,⟨⟨Z402,Z4031,Z402,Z402⟩,(R Z1312 u28 28),Z2428,Z3291⟩,⟨⟨Z684,Z4128,Z684,Z684⟩,Z1592,Z2660,Z3577⟩,⟨Z924,(R u101 (R Z1904 u69 69) 101),Z2830,Z3826⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3977,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1131 21),(R u44 Z2240 44),Z3105⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4049,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,(R Z1389 u123 123),Z2537,Z3327⟩,⟨⟨Z742,Z4144,Z742,Z742⟩,Z1659,Z2682,Z3654⟩,⟨Z956,Z1958,Z2866,Z3866⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3997,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u32 Z1187 32),Z2345,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u76 Z547 76),Z4083,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u21 Z1467 21),Z2601,Z3447⟩,⟨⟨(R u32 Z785 32),Z4160,(R u32 Z785 32),(R u32 Z785 32)⟩,(R u106 Z1758 106),(R u101 (R u85 Z2745 85) 101),Z3733⟩,⟨Z992,Z2009,Z2908,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3944,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1044 21),(R u121 (R u106 Z2093 106) 121),(R u121 Z2943 121)⟩,⟨⟨Z331,Z4017,Z331,Z331⟩,(R u57 Z1248 57),Z2398,(R Z3235 u64 64)⟩,⟨⟨Z621,(R Z4106 u100 100),Z621,Z621⟩,(R u32 Z1557 32),Z2648,Z3525⟩,⟨Z896,(R u44 Z1835 44),Z2802,Z3792⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3963,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1102 u30 30),Z2196,(R u57 Z3013 57)⟩,⟨⟨Z406,Z4036,Z406,Z406⟩,(R (R Z1337 u74 74) u122 122),(R Z2432 u112 112),(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R Z696 u30 30),Z4132,(R Z696 u30 30),(R Z696 u30 30)⟩,Z1598,Z2664,Z3591⟩,⟨Z928,(R u37 Z1908 37),Z2842,Z3830⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3981,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1144 21),(R u37 Z2296 37),(R u57 Z3117 57)⟩,⟨⟨Z529,Z4055,Z529,Z529⟩,(R Z1393 u123 123),Z2562,Z3339⟩,⟨⟨Z756,Z4148,Z756,Z756⟩,(R u37 (R u1 Z1678 1) 37),Z2691,Z3665⟩,⟨Z968,(R u37 Z1972 37),(R Z2880 u64 64),Z3875⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4001,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u32 Z1199 32),(R u106 Z2372 106),Z3187⟩,⟨⟨Z555,Z4087,Z555,Z555⟩,(R u85 Z1484 85),Z2617,Z3488⟩,⟨⟨(R u32 Z797 32),Z4164,(R u32 Z797 32),(R u32 Z797 32)⟩,Z1774,Z2765,Z3759⟩,⟨(R Z1011 u28 28),Z2019,(R u57 Z2914 57),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3949 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1062 85),(R u121 Z2106 121),(R u57 Z2948 57)⟩,⟨⟨Z335,(R Z4022 u100 100),Z335,Z335⟩,(R u121 Z1271 121),Z2404,Z3245⟩,⟨⟨Z645,(R Z4110 u100 100),Z645,Z645⟩,(R u32 Z1561 32),Z2652,Z3564⟩,⟨Z901,(R u101 Z1889 101),Z2811,Z3816⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3968,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u85 Z1107 85),(R (R Z2217 u108 108) u123 123),(R u44 Z3060 44)⟩,⟨⟨Z429,(R Z4041 u112 112),Z429,Z429⟩,Z1341,(R u44 Z2442 44),Z3317⟩,⟨⟨Z713,(R Z4136 u112 112),Z713,Z713⟩,(R Z1603 u96 96),Z2668,Z3616⟩,⟨Z933,(R u101 Z1932 101),Z2853,Z3841⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3985,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1157 85),(R u101 Z2311 101),(R u121 Z3137 121)⟩,⟨⟨(R Z534 u12 12),Z4059,(R Z534 u12 12),(R Z534 u12 12)⟩,(R u76 Z1428 76),Z2579,Z3395⟩,⟨⟨Z770,Z4152,Z770,Z770⟩,(R u101 (R u65 Z1704 65) 101),(R Z2698 u100 100),Z3716⟩,⟨Z980,(R u101 Z1986 101),Z2886,Z3879⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4005,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1215,(R Z2379 u112 112),Z3204⟩,⟨⟨Z564,Z4092,Z564,Z564⟩,Z1533,Z2623,Z3500⟩,⟨(R (R Z827 u96 96) u112 112),Z1808,Z2770,Z3764⟩,⟨(R Z1015 u28 28),Z2026,(R u57 Z2919 57),Z3908⟩⟩⟩,⟨⟨⟨⟨Z35,Z3954,Z35,Z35⟩,(R u85 Z1068 85),(R (R (R u106 (R Z2167 u74 74) 106) u108 108) u122 122),(R u57 Z2955 57)⟩,⟨⟨(R Z352 u69 69),Z4027,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1288,Z2424,(R Z3259 u123 123)⟩,⟨⟨Z671,(R Z4124 u112 112),Z671,Z671⟩,Z1571,Z2656,Z3570⟩,⟨Z920,(R u101 Z1894 101),Z2815,Z3821⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3973,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1111 85),(R Z2222 u123 123),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u65 Z450 65),Z4045,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1365 u28 28),Z2488,Z3322⟩,⟨⟨(R Z723 u74 74),(R Z4140 u112 112),(R Z723 u74 74),(R Z723 u74 74)⟩,(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),Z2675,Z3620⟩,⟨Z944,(R u101 Z1937 101),Z2859,Z3860⟩⟩,⟨⟨⟨Z147,Z3991,Z147,Z147⟩,(R u85 Z1170 85),Z2332,Z3155⟩,⟨⟨(R u76 Z543 76),Z4063,(R u76 Z543 76),(R u76 Z543 76)⟩,(R u76 Z1436 76),(R Z2589 u122 122),Z3427⟩,⟨⟨Z775,Z4156,Z775,Z775⟩,(R Z1734 u42 42),(R u37 (R u21 Z2719 21) 37),Z3727⟩,⟨Z985,(R u101 Z1997 101),Z2902,Z3883⟩⟩,⟨⟨⟨Z286,Z4009,Z286,Z286⟩,Z1224,Z2386,(R Z3209 u122 122)⟩,⟨⟨(R u76 Z608 76),Z4097,(R u76 Z608 76),(R u76 Z608 76)⟩,Z1545,Z2636,Z3509⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1814 u100 100),Z2778,Z3778⟩,⟨Z1033,Z2031,(R u57 Z2924 57),Z3914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3941,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1039,(R u57 Z2076 57),(R u121 Z2940 121)⟩,⟨⟨Z300,Z4014,Z300,Z300⟩,(R u57 Z1239 57),Z2391,(R Z3232 u64 64)⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4102,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,Z1553,(R Z2645 u123 123),Z3519⟩,⟨(R u85 (R u65 Z875 65) 85),(R u44 Z1827 44),Z2796,Z3787⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3960,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1077 21),(R u44 Z2175 44),(R u57 Z3010 57)⟩,⟨⟨Z403,Z4032,Z403,Z403⟩,(R (R Z1314 u28 28) u30 30),(R Z2429 u112 112),Z3292⟩,⟨⟨Z686,Z4129,Z686,Z686⟩,Z1595,Z2661,Z3578⟩,⟨Z925,Z1905,Z2837,Z3827⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3978,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1133 21),(R u44 (R (R Z2247 u12 12) u42 42) 44),(R u57 Z3106 57)⟩,⟨⟨Z512,Z4051,Z512,Z512⟩,(R Z1390 u123 123),Z2541,Z3328⟩,⟨⟨Z747,Z4145,Z747,Z747⟩,(R u37 (R u1 Z1666 1) 37),Z2684,Z3660⟩,⟨Z957,(R u37 Z1960 37),Z2871,Z3868⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3998,(R Z165 u12 12),(R Z165 u12 12)⟩,(R u32 Z1191 32),Z2349,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u76 Z548 76),Z4084,(R u76 Z548 76),(R u76 Z548 76)⟩,(R Z1470 u30 30),Z2607,Z3456⟩,⟨⟨(R u32 Z787 32),Z4161,(R u32 Z787 32),(R u32 Z787 32)⟩,(R Z1761 u100 100),(R u101 (R u85 Z2746 85) 101),Z3752⟩,⟨Z993,Z2011,Z2909,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3945,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u121 (R u106 Z2096 106) 121),(R u121 Z2944 121)⟩,⟨⟨Z332,Z4018,Z332,Z332⟩,(R u57 Z1251 57),Z2399,(R Z3236 u64 64)⟩,⟨⟨Z622,(R Z4107 u100 100),Z622,Z622⟩,(R u32 Z1558 32),Z2649,Z3531⟩,⟨Z897,(R u44 Z1836 44),Z2803,Z3793⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3964,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1103 85),Z2207,(R u57 Z3014 57)⟩,⟨⟨(R u1 Z408 1),Z4037,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1338 u74 74) u122 122),(R Z2433 u112 112),(R (R Z3314 u96 96) u112 112)⟩,⟨⟨Z701,(R Z4133 u112 112),Z701,Z701⟩,(R Z1600 u96 96),Z2665,Z3596⟩,⟨Z929,(R u37 Z1910 37),Z2849,Z3832⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3982,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1145 21),Z2299,(R u57 Z3118 57)⟩,⟨⟨Z530,(R Z4056 u112 112),Z530,Z530⟩,Z1422,Z2563,Z3341⟩,⟨⟨Z757,Z4149,Z757,Z757⟩,(R u101 (R u65 Z1692 65) 101),(R Z2694 u100 100),Z3668⟩,⟨Z969,(R u37 Z1974 37),(R Z2881 u64 64),Z3876⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4002,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u32 Z1200 32),(R u106 Z2373 106),Z3198⟩,⟨⟨Z556,Z4088,Z556,Z556⟩,(R u85 Z1487 85),Z2618,Z3489⟩,⟨⟨(R u76 Z804 76),Z4165,(R u76 Z804 76),(R u76 Z804 76)⟩,Z1775,Z2766,Z3761⟩,⟨Z1012,Z2022,(R u57 Z2915 57),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3951,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1064 85),(R u106 Z2148 106),(R u57 Z2950 57)⟩,⟨⟨Z336,Z4024,Z336,Z336⟩,(R u121 Z1274 121),Z2405,Z3247⟩,⟨⟨(R Z666 u69 69),(R Z4111 u100 100),(R Z666 u69 69),(R Z666 u69 69)⟩,(R u32 Z1562 32),Z2653,Z3566⟩,⟨Z903,(R u101 Z1890 101),Z2812,Z3817⟩⟩,⟨⟨⟨Z88,(R Z3969 u100 100),Z88,Z88⟩,(R u85 Z1108 85),(R (R Z2219 u108 108) u123 123),(R (R Z3074 u28 28) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4042,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1362 u28 28),(R u44 Z2448 44),Z3318⟩,⟨⟨Z717,(R Z4137 u112 112),Z717,Z717⟩,(R Z1604 u96 96),Z2672,Z3617⟩,⟨Z936,(R u101 Z1933 101),Z2855,Z3854⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3986,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1166 85),(R u101 Z2317 101),(R u121 Z3138 121)⟩,⟨⟨(R u76 Z539 76),Z4060,(R u76 Z539 76),(R u76 Z539 76)⟩,Z1429,Z2580,Z3408⟩,⟨⟨Z771,Z4153,Z771,Z771⟩,Z1712,Z2700,Z3724⟩,⟨Z982,(R u101 Z1987 101),Z2887,Z3880⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4006,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1218,Z2382,(R Z3205 u122 122)⟩,⟨⟨(R u76 Z596 76),Z4094,(R u76 Z596 76),(R u76 Z596 76)⟩,Z1536,Z2626,Z3501⟩,⟨Z830,Z1809,Z2771,Z3773⟩,⟨Z1020,Z2028,(R u57 Z2921 57),(R Z3909 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3956,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1069 85),(R (R u106 (R Z2168 u74 74) 106) u122 122),(R u57 Z3000 57)⟩,⟨⟨Z377,Z4028,Z377,Z377⟩,(R (R Z1309 u28 28) u30 30),Z2425,(R Z3260 u123 123)⟩,⟨⟨Z672,Z4125,Z672,Z672⟩,Z1572,Z2657,Z3572⟩,⟨Z921,(R u101 Z1895 101),Z2823,Z3823⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3974,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1112 85),(R u44 Z2228 44),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R Z455 u74 74),Z4046,(R Z455 u74 74),(R Z455 u74 74)⟩,(R Z1366 u28 28),(R u57 Z2490 57),Z3323⟩,⟨⟨Z724,Z4141,Z724,Z724⟩,(R (R u32 (R Z1630 u30 30) 32) u64 64),Z2677,Z3632⟩,⟨Z945,(R u101 Z1938 101),Z2860,Z3861⟩⟩,⟨⟨⟨Z151,Z3992,Z151,Z151⟩,(R u85 Z1171 85),Z2339,Z3158⟩,⟨⟨(R u76 Z544 76),Z4064,(R u76 Z544 76),(R u76 Z544 76)⟩,(R u76 Z1440 76),(R Z2591 u122 122),Z3428⟩,⟨⟨Z776,Z4157,Z776,Z776⟩,(R u106 Z1755 106),(R u37 (R u21 Z2720 21) 37),Z3729⟩,⟨Z988,(R u101 Z1998 101),Z2903,Z3884⟩⟩,⟨⟨⟨Z288,Z4010,Z288,Z288⟩,Z1227,Z2387,(R Z3210 u122 122)⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z4098,(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,Z1546,Z2639,Z3510⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1815 u100 100),Z2790,Z3780⟩,⟨Z1034,Z2047,(R u57 Z2925 57),Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3942,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1040,(R u57 Z2080 57),(R u121 Z2941 121)⟩,⟨⟨Z320,Z4015,Z320,Z320⟩,(R u57 Z1242 57),Z2392,(R Z3233 u64 64)⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u108 108),(R Z4104 u100 100),(R (R u76 (R Z617 u74 74) 76) u108 108),(R (R u76 (R Z617 u74 74) 76) u108 108)⟩,(R u32 Z1554 32),(R Z2646 u123 123),Z3521⟩,⟨Z883,(R u44 Z1829 44),Z2797,Z3789⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3961,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1080 21),(R u44 Z2177 44),(R u57 Z3011 57)⟩,⟨⟨Z404,Z4033,Z404,Z404⟩,Z1319,(R Z2430 u112 112),Z3295⟩,⟨⟨Z689,Z4130,Z689,Z689⟩,Z1596,Z2662,Z3579⟩,⟨Z926,(R u37 Z1906 37),Z2838,Z3828⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3979,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1140 21),(R u37 Z2278 37),(R u57 Z3111 57)⟩,⟨⟨Z524,Z4052,Z524,Z524⟩,(R Z1391 u123 123),Z2554,Z3331⟩,⟨⟨Z748,Z4146,Z748,Z748⟩,(R u37 (R u1 Z1672 1) 37),Z2686,Z3661⟩,⟨Z959,(R u37 Z1961 37),Z2872,Z3873⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z3999 u112 112),(R u76 Z172 76),(R u76 Z172 76)⟩,(R u32 Z1193 32),(R u106 Z2361 106),(R Z3183 u30 30)⟩,⟨⟨Z551,(R Z4085 u112 112),Z551,Z551⟩,(R u85 Z1475 85),Z2615,Z3460⟩,⟨⟨(R u32 Z791 32),Z4162,(R u32 Z791 32),(R u32 Z791 32)⟩,Z1765,Z2753,Z3756⟩,⟨Z1002,Z2016,Z2910,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3947,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1060 85),(R u121 (R u106 Z2100 106) 121),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z333,Z4020,Z333,Z333⟩,(R u121 Z1265 121),Z2401,Z3239⟩,⟨⟨(R Z643 u5 5),(R Z4108 u100 100),(R Z643 u5 5),(R Z643 u5 5)⟩,(R u32 Z1559 32),Z2650,Z3540⟩,⟨Z898,Z1841,Z2804,Z3797⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3965,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1104 85),Z2211,(R u57 Z3015 57)⟩,⟨⟨(R u1 Z411 1),(R Z4038 u100 100),(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1339 u74 74) u122 122),(R u44 Z2436 44),(R (R Z3315 u96 96) u112 112)⟩,⟨⟨Z707,(R Z4134 u112 112),Z707,Z707⟩,(R Z1601 u96 96),Z2666,Z3614⟩,⟨Z930,(R u37 Z1911 37),Z2850,Z3833⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3983,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1154,(R u101 Z2304 101),(R u57 Z3124 57)⟩,⟨⟨Z531,Z4057,Z531,Z531⟩,(R u76 Z1423 76),Z2565,Z3351⟩,⟨⟨Z760,Z4150,Z760,Z760⟩,(R u101 (R u65 Z1698 65) 101),(R Z2696 u100 100),Z3670⟩,⟨Z970,Z1983,(R Z2884 u64 64),Z3877⟩⟩,⟨⟨⟨Z179,Z4003,Z179,Z179⟩,(R u32 Z1202 32),(R u106 Z2374 106),Z3199⟩,⟨⟨Z557,Z4089,Z557,Z557⟩,(R u85 Z1490 85),Z2619,Z3491⟩,⟨⟨(R u76 Z808 76),Z4166,(R u76 Z808 76),(R u76 Z808 76)⟩,Z1782,Z2767,Z3762⟩,⟨(R Z1013 u28 28),Z2023,(R u57 Z2916 57),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3952 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1065 85),(R (R (R u106 Z2164 106) u108 108) u122 122),(R u57 Z2951 57)⟩,⟨⟨Z344,(R Z4025 u112 112),Z344,Z344⟩,(R u121 Z1277 121),Z2420,Z3257⟩,⟨⟨(R Z669 u69 69),(R Z4112 u100 100),(R Z669 u69 69),(R Z669 u69 69)⟩,(R u32 Z1563 32),Z2654,Z3568⟩,⟨Z906,(R u101 Z1891 101),Z2813,Z3818⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3971,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1109 85),(R (R Z2220 u108 108) u123 123),Z3096⟩,⟨⟨(R u65 Z446 65),Z4043,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1363 u28 28),(R u44 Z2453 44),Z3319⟩,⟨⟨(R Z719 u74 74),(R Z4138 u112 112),(R Z719 u74 74),(R Z719 u74 74)⟩,(R u32 Z1614 32),Z2673,Z3618⟩,⟨Z941,(R u101 Z1934 101),Z2856,Z3858⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3989,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1167 85),(R u101 Z2320 101),(R u121 Z3143 121)⟩,⟨⟨(R u76 Z541 76),Z4061,(R u76 Z541 76),(R u76 Z541 76)⟩,(R u76 Z1430 76),Z2583,Z3412⟩,⟨⟨Z772,Z4154,Z772,Z772⟩,Z1724,(R u37 (R u21 Z2710 21) 37),Z3725⟩,⟨Z983,(R u101 Z1995 101),Z2891,Z3881⟩⟩,⟨⟨⟨Z264,Z4007,Z264,Z264⟩,Z1220,Z2383,(R Z3206 u122 122)⟩,⟨⟨(R u76 Z597 76),Z4095,(R u76 Z597 76),(R u76 Z597 76)⟩,Z1543,Z2627,Z3505⟩,⟨(R u21 (R u1 Z836 1) 21),Z1811,Z2776,Z3775⟩,⟨Z1022,Z2029,(R u57 Z2922 57),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3957,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1073 85),(R (R (R u106 (R Z2169 u74 74) 106) u108 108) u122 122),(R u57 Z3001 57)⟩,⟨⟨Z379,Z4029,Z379,Z379⟩,(R (R Z1310 u28 28) u30 30),Z2426,(R Z3262 u123 123)⟩,⟨⟨Z675,Z4126,Z675,Z675⟩,Z1573,Z2658,Z3574⟩,⟨Z922,(R u101 Z1896 101),Z2824,Z3824⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3975,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1128,(R u44 Z2229 44),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z465,Z4047,Z465,Z465⟩,Z1378,Z2511,Z3325⟩,⟨⟨Z735,Z4142,Z735,Z735⟩,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2678,Z3635⟩,⟨Z946,(R u101 Z1939 101),Z2862,Z3862⟩⟩,⟨⟨⟨Z157,(R Z3993 u100 100),Z157,Z157⟩,Z1180,Z2343,(R Z3179 u64 64)⟩,⟨⟨(R u76 Z545 76),(R Z4079 u100 100),(R u76 Z545 76),(R u76 Z545 76)⟩,(R Z1442 u96 96),(R Z2592 u122 122),Z3441⟩,⟨⟨Z777,Z4158,Z777,Z777⟩,(R u106 Z1756 106),(R u101 (R u85 Z2736 85) 101),Z3730⟩,⟨Z989,(R u101 Z1999 101),Z2906,Z3885⟩⟩,⟨⟨⟨Z291,Z4011,Z291,Z291⟩,(R Z1230 u96 96),Z2388,Z3211⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),Z4099,(R (R u76 (R Z613 u74 74) 76) u108 108),(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,(R Z1547 u96 96),(R Z2641 u123 123),Z3512⟩,⟨(R u85 (R u65 Z862 65) 85),(R u44 Z1820 44),Z2791,Z3783⟩,⟨Z1036,Z2053,(R u57 Z2927 57),Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3943,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1041,(R u57 Z2083 57),(R u121 Z2942 121)⟩,⟨⟨(R Z323 u5 5),Z4016,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u57 Z1245 57),Z2394,(R Z3234 u64 64)⟩,⟨⟨Z618,(R (R Z4105 u100 100) u112 112),Z618,Z618⟩,(R u32 Z1556 32),Z2647,Z3524⟩,⟨Z894,(R u44 Z1833 44),Z2798,Z3791⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3962,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1083 21),(R u44 Z2179 44),(R u57 Z3012 57)⟩,⟨⟨Z405,Z4034,Z405,Z405⟩,(R Z1336 u122 122),(R Z2431 u112 112),Z3301⟩,⟨⟨(R Z694 u30 30),Z4131,(R Z694 u30 30),(R Z694 u30 30)⟩,Z1597,Z2663,Z3589⟩,⟨Z927,(R u37 Z1907 37),Z2840,Z3829⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3980,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1142 21),(R u37 Z2291 37),(R u57 Z3112 57)⟩,⟨⟨Z528,(R Z4053 u100 100),Z528,Z528⟩,(R Z1392 u123 123),Z2560,Z3337⟩,⟨⟨Z749,Z4147,Z749,Z749⟩,(R u37 (R u1 Z1677 1) 37),Z2688,Z3663⟩,⟨Z967,(R u37 Z1970 37),Z2875,Z3874⟩⟩,⟨⟨⟨Z173,(R Z4000 u112 112),Z173,Z173⟩,(R u32 Z1197 32),(R u106 Z2362 106),(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z554,(R Z4086 u112 112),Z554,Z554⟩,(R u85 Z1481 85),Z2616,Z3467⟩,⟨⟨(R u32 Z793 32),Z4163,(R u32 Z793 32),(R u32 Z793 32)⟩,Z1773,Z2764,Z3758⟩,⟨(R Z1010 u28 28),Z2017,Z2911,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3948,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1061 85),(R u121 Z2102 121),(R u57 Z2947 57)⟩,⟨⟨Z334,Z4021,Z334,Z334⟩,(R u121 Z1268 121),Z2402,Z3241⟩,⟨⟨(R Z644 u5 5),(R Z4109 u100 100),(R Z644 u5 5),(R Z644 u5 5)⟩,(R u32 Z1560 32),Z2651,Z3563⟩,⟨Z899,(R u37 (R Z1888 u5 5) 37),Z2806,Z3810⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3967,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1106 85),Z2214,Z3052⟩,⟨⟨(R u1 Z417 1),Z4040,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1340 u74 74) u122 122),Z2439,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨Z711,(R Z4135 u112 112),Z711,Z711⟩,(R Z1602 u96 96),Z2667,Z3615⟩,⟨Z932,(R u37 Z1913 37),Z2851,Z3835⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3984,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1156 85),(R u101 Z2310 101),(R u121 Z3132 121)⟩,⟨⟨Z532,Z4058,Z532,Z532⟩,Z1424,Z2570,Z3385⟩,⟨⟨Z765,Z4151,Z765,Z765⟩,(R u101 (R u65 Z1703 65) 101),(R Z2697 u100 100),Z3680⟩,⟨Z971,(R u101 Z1985 101),(R Z2885 u64 64),Z3878⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4004,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1214,Z2375,Z3200⟩,⟨⟨Z558,Z4090,Z558,Z558⟩,Z1532,Z2620,Z3495⟩,⟨⟨(R u76 Z814 76),Z4167,(R u76 Z814 76),(R u76 Z814 76)⟩,Z1785,Z2768,Z3763⟩,⟨(R Z1014 u28 28),Z2025,(R u57 Z2918 57),(R Z3906 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3953,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1066 85),(R (R (R u106 (R Z2166 u74 74) 106) u108 108) u122 122),(R u57 Z2953 57)⟩,⟨⟨(R Z349 u69 69),Z4026,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1282,Z2421,(R Z3258 u123 123)⟩,⟨⟨(R Z670 u69 69),(R Z4113 u100 100),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1569,Z2655,Z3569⟩,⟨Z908,(R u101 Z1892 101),Z2814,Z3820⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3972 u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1110 85),(R (R Z2221 u108 108) u123 123),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R u65 Z449 65),Z4044,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1364 u28 28),(R Z2459 u64 64),Z3321⟩,⟨⟨(R Z720 u74 74),(R Z4139 u112 112),(R Z720 u74 74),(R Z720 u74 74)⟩,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z2674,Z3619⟩,⟨Z943,(R u101 Z1936 101),Z2858,Z3859⟩⟩,⟨⟨⟨Z141,Z3990,Z141,Z141⟩,(R u85 Z1168 85),Z2329,(R u121 Z3144 121)⟩,⟨⟨(R u76 Z542 76),Z4062,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u76 Z1434 76),(R Z2588 u122 122),Z3424⟩,⟨⟨Z773,Z4155,Z773,Z773⟩,Z1728,(R u37 (R u21 Z2716 21) 37),Z3726⟩,⟨Z984,(R u101 Z1996 101),Z2896,Z3882⟩⟩,⟨⟨⟨Z284,Z4008,Z284,Z284⟩,Z1221,Z2385,(R Z3207 u122 122)⟩,⟨⟨(R u76 Z599 76),Z4096,(R u76 Z599 76),(R u76 Z599 76)⟩,Z1544,Z2630,Z3508⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1813 u100 100),Z2777,Z3776⟩,⟨Z1031,Z2030,(R u57 Z2923 57),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3958,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 (R Z1075 u69 69) 85),Z2170,(R u57 Z3002 57)⟩,⟨⟨Z401,Z4030,Z401,Z401⟩,(R (R Z1311 u28 28) u30 30),Z2427,(R Z3263 u123 123)⟩,⟨⟨Z678,Z4127,Z678,Z678⟩,Z1591,Z2659,Z3575⟩,⟨Z923,(R u101 Z1901 101),Z2829,Z3825⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3976,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1130 21),(R u44 Z2231 44),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z476,Z4048,Z476,Z476⟩,Z1384,(R u121 Z2516 121),Z3326⟩,⟨⟨Z737,Z4143,Z737,Z737⟩,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),Z2680,Z3639⟩,⟨Z954,(R u101 Z1941 101),Z2863,Z3864⟩⟩,⟨⟨⟨Z160,(R Z3994 u100 100),Z160,Z160⟩,Z1182,Z2344,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u76 Z546 76),(R Z4080 u100 100),(R u76 Z546 76),(R u76 Z546 76)⟩,Z1447,Z2594,Z3445⟩,⟨⟨(R u32 Z780 32),Z4159,(R u32 Z780 32),(R u32 Z780 32)⟩,Z1757,(R u101 (R u85 Z2742 85) 101),Z3732⟩,⟨Z990,(R u101 Z2000 101),Z2907,Z3886⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4012,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1232 u96 96),Z2389,Z3225⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),Z4100,(R (R u76 (R Z614 u74 74) 76) u108 108),(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,(R Z1548 u96 96),(R Z2642 u123 123),Z3515⟩,⟨(R u85 (R u65 Z868 65) 85),Z1822,Z2793,Z3784⟩,⟨Z1037,(R (R Z2058 u100 100) u112 112),(R u57 Z2929 57),Z3917⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
