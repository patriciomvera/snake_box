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
private def s2739457 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 13087408144) (lf 155655) (lf 155655)) (lf 101716705222821) (lf 14966972559) (lf 9445818464107209818288)) (node (node (lf 25840603766799) (lf 1925283) (lf 25840603766799) (lf 25840603766799)) (lf 7583703085) (lf 1810637) (lf 1711436586065756252)) (node (node (lf 12349341846) (lf 17046683715) (lf 12349341846) (lf 12349341846)) (lf 11585104751532957909018) (lf 1044961022799544484) (lf 3293473)) (node (lf 417827) (lf 11953832472922519257092) (lf 1941613) (lf 3178845))) (node (node (node (lf 4630585349) (lf 10469531676) (lf 4630585349) (lf 4630585349)) (lf 1433773) (lf 6107586579) (lf 2056419)) (node (node (lf 82209907429036952849072136) (lf 126455112319016) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 3557187603) (lf 69825364353055) (lf 14093884496544902398014)) (node (node (lf 981886983952621714) (lf 136353804124246) (lf 981886983952621714) (lf 981886983952621714)) (lf 851282596235411612) (lf 1071984270166999206) (lf 3309867)) (node (lf 95119098552453) (lf 1035941177349128326) (lf 139104127590573) (lf 3244397))) (node (node (node (lf 79187223900077411688054791) (lf 100066161770526) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 12685025453) (lf 6376054807) (lf 8121147447)) (node (node (lf 29139004465157) (lf 131953475846196) (lf 29139004465157) (lf 29139004465157)) (lf 103916265447589) (lf 140202699514015) (lf 17249067257)) (node (node (lf 52228882915351) (lf 16107044971) (lf 52228882915351) (lf 52228882915351)) (lf 69823216672799) (lf 62129454227497) (lf 3391803)) (node (lf 30239321546759) (lf 1794255) (lf 132507192058063) (lf 3473779))) (node (node (node (lf 11342520455) (lf 12080930868) (lf 11342520455) (lf 11342520455)) (lf 12819243183) (lf 14832853147) (lf 8523849851)) (node (node (lf 12282159239) (lf 589891) (lf 12282159239) (lf 12282159239)) (lf 855785096552530086) (lf 140752388227232) (lf 3416479)) (node (lf 2214846481) (lf 21475344416) (lf 136904835899561) (lf 3539273)) (node (lf 8486322024707362447522) (lf 14832738445) (lf 62129722695761) (lf 3539325)))) (node (node (node (node (lf 1204357) (lf 126453501706256) (lf 1204357) (lf 1204357)) (lf 128105521225897) (lf 62127843434569) (lf 1007733)) (node (node (lf 9961593105864873598982) (lf 16644333688) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 7583703057) (lf 14832738461) (lf 139105067180221)) (node (node (lf 1269787) (lf 15435874376) (lf 1269787) (lf 1269787)) (lf 12819325083) (lf 61029942616103) (lf 3211559)) (node (lf 1466531) (lf 15369543813) (lf 68727060930637) (lf 3375461))) (node (node (node (lf 11074084997) (lf 125354795368476) (lf 11074084997) (lf 11074084997)) (lf 1433763) (lf 1728659) (lf 1859763)) (node (node (lf 7674638256168252850316) (lf 136350717116456) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12550840499) (lf 17114587355) (lf 141304358985919)) (node (node (lf 51129237069845) (lf 15301697636) (lf 51129237069845) (lf 51129237069845)) (lf 4228341815) (lf 62129454243941) (lf 3375413)) (node (lf 125905424130181) (lf 44535120453641) (lf 1957999) (lf 3244399))) (node (node (node (lf 13355786375) (lf 117658348077086) (lf 13355786375) (lf 13355786375)) (lf 15906218149) (lf 122609976631495) (lf 7986798679)) (node (node (lf 47832446984211) (lf 12214362166) (lf 47832446984211) (lf 47832446984211)) (lf 103366241173668) (lf 14967087265) (lf 17249050865)) (node (node (lf 86441664369572614550765582) (lf 16912449643) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 140200551866527) (lf 66528037642313) (lf 3408193)) (node (lf 56628540137479) (lf 6241755205) (lf 132507191861423) (lf 3408249))) (node (node (node (lf 11342585993) (lf 1335363) (lf 11342585993) (lf 11342585993)) (lf 12819226767) (lf 16846119067) (lf 8523833403)) (node (node (lf 118208171532435) (lf 15301640259) (lf 118208171532435) (lf 118208171532435)) (lf 855784546461073558) (lf 8634112179769926238370) (lf 3383707)) (node (lf 88521357631633) (lf 1597507) (lf 1117020816129425576) (lf 3293515)) (node (lf 26940786663461) (lf 7449747535) (lf 13577312604388730732592) (lf 3441023)))) (node (node (node (node (lf 1335431) (lf 138548129792016) (lf 1335431) (lf 1335431)) (lf 8560081976655523119240) (lf 16174948559) (lf 974947)) (node (node (lf 113810124972175) (lf 17046986878) (lf 113810124972175) (lf 113810124972175)) (lf 132503030833297) (lf 16980353181) (lf 1153060609606910172)) (node (node (lf 102815008792731) (lf 16643981384) (lf 102815008792731) (lf 102815008792731)) (lf 9224227824150620029082) (lf 108203214755541699262988326) (lf 3408169)) (node (lf 55528357437477) (lf 47833655336967) (lf 110016382146554406048989228) (lf 3539301))) (node (node (node (lf 13221798021) (lf 131951865233436) (lf 13221798021) (lf 13221798021)) (lf 1925307) (lf 14765670596) (lf 8121131109)) (node (node (lf 1543675923) (lf 12080144436) (lf 1543675923) (lf 1543675923)) (lf 6863008549520194945170) (lf 14967038111) (lf 1153061709118554302)) (node (node (lf 846764701413228684) (lf 138553766936676) (lf 846764701413228684) (lf 846764701413228684)) (lf 4228309023) (lf 66528037642343) (lf 3522869)) (node (lf 6641602578041397330052) (lf 5436416009) (lf 69826572574799) (lf 3375473))) (node (node (node (lf 13355901063) (lf 15771877406) (lf 13355901063) (lf 13355901063)) (lf 3288719399) (lf 122060220711062) (lf 1693419988264583272)) (node (node (lf 47832446984199) (lf 125356540198966) (lf 47832446984199) (lf 47832446984199)) (lf 11437512784544503578662) (lf 17248788689) (lf 3187075)) (node (node (lf 7010483411371519295630) (lf 136355548954736) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 140200551768223) (lf 132506789404901) (lf 3522881)) (node (lf 127005338443943) (lf 100344827939109294114897932) (lf 140203773255855) (lf 3539321))) (node (node (node (lf 86321394720901) (lf 14362001443) (lf 86321394720901) (lf 86321394720901)) (lf 1450033) (lf 68725718491165) (lf 16980598971)) (node (node (lf 118209782145159) (lf 1925187) (lf 118209782145159) (lf 118209782145159)) (lf 12416639145) (lf 107598678076773038304280644) (lf 3178773)) (node (lf 10805829777) (lf 811075) (lf 893035) (lf 3277139)) (node (lf 10920940888539839889416) (lf 14027448519) (lf 132507057856721) (lf 85771570872336)))) (node (node (node (node (lf 873787397950718084) (lf 10940022812) (lf 873787397950718084) (lf 873787397950718084)) (lf 385069) (lf 14027432081) (lf 811091)) (node (node (lf 783713206245908614) (lf 13087604776) (lf 783713206245908614) (lf 783713206245908614)) (lf 1080961229026328720) (lf 69825364451359) (lf 1153060608667254972)) (node (node (lf 837756402579759250) (lf 126458199326806) (lf 837756402579759250) (lf 837756402579759250)) (lf 103915996946589) (lf 128108608413863) (lf 3162411)) (node (lf 55528894341157) (lf 118211393151111) (lf 139104396091597) (lf 3457383))) (node (node (node (lf 1543626759) (lf 10603487262) (lf 1543626759) (lf 1543626759)) (lf 7315267629) (lf 1802436) (lf 7852564533)) (node (node (lf 12013756563) (lf 125356405981236) (lf 12013756563) (lf 12013756563)) (lf 1387172460461703188) (lf 140202699612375) (lf 141304359002361)) (node (node (lf 990895282853224588) (lf 131956831289446) (lf 990895282853224588) (lf 990895282853224588)) (lf 8523341855) (lf 66527500754985) (lf 3473719)) (node (lf 1368103) (lf 1679555) (lf 110620845065368920025317422) (lf 3482023))) (node (node (node (lf 40134925950981) (lf 139648580960286) (lf 40134925950981) (lf 40134925950981)) (lf 7449468967) (lf 6376104027) (lf 17181909176)) (node (node (lf 14429642899) (lf 131953610063926) (lf 14429642899) (lf 14429642899)) (lf 93696104730988573316399126) (lf 140752388325584) (lf 3260675)) (node (node (lf 8191210140627843072142) (lf 139654620758136) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1144019321196232862) (lf 132506789404841) (lf 3293509)) (node (lf 127005875364007) (lf 14832738501) (lf 1974385) (lf 3391869))) (node (node (node (lf 918828891648401540) (lf 15435874339) (lf 918828891648401540) (lf 918828891648401540)) (lf 7583703087) (lf 14832853149) (lf 9372081034554964132026)) (node (node (lf 12416376969) (lf 16643981379) (lf 12416376969) (lf 12416376969)) (lf 136901614280873) (lf 128108474179749) (lf 3277079)) (node (lf 1319057) (lf 1859779) (lf 1941739) (lf 3490135)) (node (lf 101716705222823) (lf 14966972615) (lf 132506789224625) (lf 92368640737296))))) (node (node (node (node (node (lf 286739) (lf 9664266256) (lf 286739) (lf 286739)) (lf 97318121808009) (lf 16040714383) (lf 9445818464106941382832)) (node (node (lf 43432789811215) (lf 16107044899) (lf 43432789811215) (lf 43432789811215)) (lf 3288670225) (lf 2072797) (lf 1711436586065690716)) (node (node (lf 12349259912) (lf 17047249022) (lf 12349259912) (lf 12349259912)) (lf 12819341499) (lf 1062975421309026468) (lf 3178789)) (node (lf 811043) (lf 15369609413) (lf 68727060930661) (lf 3211615))) (node (node (node (lf 2483200005) (lf 13087506460) (lf 2483200005) (lf 2483200005)) (lf 1417379) (lf 12470404365078690807826) (lf 2056403)) (node (node (lf 82209907429036952849055752) (lf 11275165736) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3959873587) (lf 12913148743045081579550) (lf 14093884496544365527102)) (node (node (lf 1286173) (lf 138552827412566) (lf 1286173) (lf 1286173)) (lf 1135011022429913260) (lf 1044962122311188646) (lf 3326251)) (node (lf 125905692598437) (lf 1035945575395639430) (lf 8855504637150434525356) (lf 3260781))) (node (node (node (lf 9597689991) (lf 10603749406) (lf 9597689991) (lf 9597689991)) (lf 15906250925) (lf 5839052823) (lf 8523800679)) (node (node (lf 1243008891726479364) (lf 136351522422836) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 846777897163571364) (lf 9371950412022486253726) (lf 17249067249)) (node (node (lf 52228882882575) (lf 16108052592) (lf 52228882882575) (lf 52228882882575)) (lf 96114251522628260181950494) (lf 66527500738633) (lf 3522875)) (node (lf 56628540153895) (lf 1925327) (lf 132507192058031) (lf 3539315))) (node (node (node (lf 9731907717) (lf 12214255651) (lf 9731907717) (lf 9731907717)) (lf 12819226791) (lf 16846151899) (lf 8389615707)) (node (node (lf 14429642887) (lf 1597512) (lf 14429642887) (lf 14429642887)) (lf 855785096552530070) (lf 140752254009504) (lf 3449251)) (node (lf 2214830097) (lf 175926021586976) (lf 136905372803241) (lf 3162443)) (node (lf 8486285992611741450374) (lf 15906480269) (lf 13577312605488510992464) (lf 3359103)))) (node (node (node (node (lf 1335429) (lf 15771762704) (lf 1335429) (lf 1335429)) (lf 128104984289417) (lf 62127843418185) (lf 958563)) (node (node (lf 87420906365063) (lf 16912449571) (lf 87420906365063) (lf 87420906365063)) (lf 132503030849705) (lf 16980353181) (lf 141304224653533)) (node (node (lf 32437673631771) (lf 876616) (lf 32437673631771) (lf 32437673631771)) (lf 16845889723) (lf 108203214782563847118798918) (lf 3227943)) (node (lf 1859747) (lf 1026932878448541828) (lf 68727060930605) (lf 3391845))) (node (node (node (lf 13221568645) (lf 126454307012636) (lf 13221568645) (lf 13221568645)) (lf 1532079) (lf 14698602707) (lf 1728691)) (node (node (lf 7674638256168252850312) (lf 138549740404776) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12148170899) (lf 14967070879) (lf 141304358887615)) (node (node (lf 51129505521685) (lf 15772450916) (lf 51129505521685) (lf 51129505521685)) (lf 4228341791) (lf 66527500755045) (lf 3391797)) (node (lf 125906229502117) (lf 4899528713) (lf 69826572574823) (lf 3285391))) (node (node (node (lf 11208351879) (lf 125354929586206) (lf 11208351879) (lf 11208351879)) (lf 12684992653) (lf 122060220809414) (lf 7986798647)) (node (node (lf 30238650327047) (lf 13087719478) (lf 30238650327047) (lf 30238650327047)) (lf 103366442524836) (lf 17248805073) (lf 17249018097)) (node (node (lf 105014166282395) (lf 16913358972) (lf 105014166282395) (lf 105014166282395)) (lf 105015642808479) (lf 66528037642281) (lf 3440961)) (node (lf 88858040197222780681601030) (lf 7315497029) (lf 140203773452495) (lf 3424633))) (node (node (node (lf 756683911430455428) (lf 1597603) (lf 756683911430455428) (lf 756683911430455428)) (lf 16040583343) (lf 9224371956933029675162) (lf 8255135803)) (node (node (lf 118209782145171) (lf 15302418532) (lf 118209782145171) (lf 118209782145171)) (lf 101717107974313) (lf 1876069) (lf 3490055)) (node (lf 10805829789) (lf 565315) (lf 1117024664621465768) (lf 3342667)) (node (lf 22542605918217) (lf 7449731143) (lf 132507192107241) (lf 3473791)))) (node (node (node (node (lf 1597575) (lf 139647641436176) (lf 1597575) (lf 1597575)) (lf 8560118005452542083208) (lf 14027448465) (lf 974899)) (node (node (lf 96217938911367) (lf 98967321215016) (lf 96217938911367) (lf 96217938911367)) (lf 132503030800529) (lf 1826911) (lf 1153060609606910140)) (node (node (lf 120407194837147) (lf 16912449608) (lf 120407194837147) (lf 120407194837147)) (lf 103916399665309) (lf 108203214782563847118569510) (lf 3424553)) (node (lf 29139809902597) (lf 56629748359175) (lf 139104396091621) (lf 3359079))) (node (node (node (lf 882795696314450053) (lf 136349911810076) (lf 882795696314450053) (lf 882795696314450053)) (lf 1053944579064430754) (lf 1802450) (lf 8121131061)) (node (node (lf 10403111059) (lf 13087703092) (lf 10403111059) (lf 10403111059)) (lf 1482805) (lf 17114587343) (lf 1153061709118423230)) (node (node (lf 990879889489084556) (lf 139653278580836) (lf 990879889489084556) (lf 990879889489084556)) (lf 8523341879) (lf 62129454243913) (lf 3359031)) (node (lf 8412526040113757855906) (lf 99135754491495030974873608) (lf 69826572574767) (lf 3408241))) (node (node (node (lf 13356032135) (lf 131951999451166) (lf 13356032135) (lf 13356032135)) (lf 4228259887) (lf 8120885321) (lf 141303956185273)) (node (node (lf 10256777031044682629126) (lf 126456051843126) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 11437512784544503578646) (lf 14832771233) (lf 3195139)) (node (node (lf 8191075032088930599054) (lf 138554572243056) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 860289795624386718) (lf 136904835916005) (lf 3547567)) (node (lf 100616656707719) (lf 14027432133) (lf 8855513644349823500462) (lf 3187075))) (node (node (node (lf 95118293082253) (lf 14362632278) (lf 95118293082253) (lf 95118293082253)) (lf 3288719401) (lf 1567303803656044572) (lf 17114816731)) (node (node (lf 7896026205551422750854) (lf 1925315) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 136901614297257) (lf 107598678076773038304280612) (lf 3293461)) (node (lf 10805813393) (lf 1614019) (lf 909419) (lf 3359063)) (node (lf 10920940892388331929608) (lf 14966989007) (lf 132507057856689) (lf 86871082516496)))) (node (node (node (node (lf 1089541) (lf 92369446043676) (lf 1089541) (lf 1089541)) (lf 368675) (lf 16174948497) (lf 811059)) (node (node (lf 927837190414786694) (lf 11274879016) (lf 927837190414786694) (lf 927837190414786694)) (lf 1466419) (lf 69825364418639) (lf 2089087)) (node (node (lf 981871590655615122) (lf 14362173526) (lf 981871590655615122) (lf 981871590655615122)) (lf 139100905971885) (lf 127008828350631) (lf 3195179)) (node (lf 55528894275589) (lf 127007486173319) (lf 139104396091565) (lf 3506535))) (node (node (node (lf 2617434119) (lf 10940039198) (lf 2617434119) (lf 2617434119)) (lf 7315234853) (lf 1761367) (lf 8523817079)) (node (node (lf 14161240211) (lf 126455917625396) (lf 14161240211) (lf 14161240211)) (lf 11363716796102272647188) (lf 140202699612319) (lf 141304359002353)) (node (node (lf 1302559) (lf 136354877866086) (lf 1302559) (lf 1302559)) (lf 69823216705591) (lf 57731273269289) (lf 3506487)) (node (lf 30239724216359) (lf 1794253) (lf 110621361578709332567638062) (lf 3539313))) (node (node (node (lf 40134926016521) (lf 11274616867) (lf 40134926016521) (lf 40134926016521)) (lf 7449600047) (lf 6241869907) (lf 16712007864)) (node (node (lf 10671546503) (lf 136351656640566) (lf 10671546503) (lf 10671546503)) (lf 101717107859607) (lf 122060556337312) (lf 3293443)) (node (node (lf 1318945) (lf 139654889193596) (lf 1318945) (lf 1318945)) (lf 1144019320927797406) (lf 136904835915945) (lf 3375433)) (node (lf 127005338427527) (lf 15906480325) (lf 62129856946281) (lf 3416479))) (node (node (node (lf 918828892453707908) (lf 15436374118) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288703017) (lf 16980353243) (lf 2072701)) (node (node (lf 12416458889) (lf 16644595832) (lf 12416458889) (lf 12416458889)) (lf 16711622837) (lf 130307497435301) (lf 3359007)) (node (lf 1335331) (lf 1613893) (lf 1958123) (lf 3539287)) (node (lf 97318121824393) (lf 16040714439) (lf 9445818464107210014928) (lf 98965710602256))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 117657408552976) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128104984289445) (lf 8781650092566125265038) (lf 9445818463007429755056)) (node (node (lf 25840603750407) (lf 16107462768) (lf 25840603750407) (lf 25840603750407)) (lf 7583703081) (lf 1810589) (lf 14020088513050675347548)) (node (node (lf 101165808402568) (lf 14362001480) (lf 101165808402568) (lf 101165808402568)) (lf 12685107355) (lf 1062977070777794724) (lf 3227941)) (node (lf 1351843) (lf 13758931077) (lf 62129722662989) (lf 3318163))) (node (node (node (lf 4630683653) (lf 10469572636) (lf 4630683653) (lf 4630683653)) (lf 1532077) (lf 1761491) (lf 2056371)) (node (node (lf 6493974569610265067656) (lf 15771959336) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3691405331) (lf 12913288357382577635358) (lf 14093884494345342271550)) (node (node (lf 18143888236565) (lf 139652339056726) (lf 18143888236565) (lf 18143888236565)) (lf 1135011022429847708) (lf 1071983720075411622) (lf 3391789)) (node (lf 99517145063557) (lf 44535120453701) (lf 9298240007368015970476) (lf 3309933))) (node (node (node (lf 10134560903) (lf 13087522846) (lf 10134560903) (lf 10134560903)) (lf 12684992677) (lf 52232641372183) (lf 8523800663)) (node (node (lf 1237015) (lf 138550545711156) (lf 1237015) (lf 1237015)) (lf 103366442524850) (lf 14967087313) (lf 141304224751857)) (node (node (lf 86441664369572614550798358) (lf 16643981419) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 105015911309471) (lf 66527500738601) (lf 3277119)) (node (lf 56627600613383) (lf 1053962173398220994) (lf 140203907735759) (lf 3252619))) (node (node (node (lf 92918464454789) (lf 12215148598) (lf 92918464454789) (lf 92918464454789)) (lf 11745419407) (lf 14967070875) (lf 8389615675)) (node (node (lf 14429905047) (lf 14362001475) (lf 14429905047) (lf 14429905047)) (lf 828762948696850582) (lf 6913040483) (lf 3514795)) (node (lf 1297054836638056464) (lf 175926021586976) (lf 1117024664621465828) (lf 3195211)) (node (lf 8486322024707295297670) (lf 1695823) (lf 13577312605488510992432) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 131951059927056) (lf 1597573) (lf 1597573)) (lf 6789194545579406164104) (lf 44535388905489) (lf 958515)) (node (node (lf 113809185431687) (lf 16912769148) (lf 113809185431687) (lf 113809185431687)) (lf 132503030849681) (lf 16980353229) (lf 141304224522429)) (node (node (lf 50029859676187) (lf 1925192) (lf 50029859676187) (lf 50029859676187)) (lf 12550824091) (lf 108203214782563847118798886) (lf 3309863)) (node (lf 1351717) (lf 1630279) (lf 68726792429645) (lf 3424613))) (node (node (node (lf 11074117765) (lf 10469859356) (lf 11074117765) (lf 11074117765)) (lf 1925295) (lf 14430134419) (lf 137454121795762)) (node (node (lf 7674638256168252833928) (lf 139649252048936) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12550856883) (lf 14967038159) (lf 141304358756543)) (node (node (lf 51129237020685) (lf 131956697071716) (lf 51129237020685) (lf 51129237020685)) (lf 8523341883) (lf 57731273498697) (lf 3424565)) (node (lf 125905692565637) (lf 44535120437257) (lf 62129856897103) (lf 3309935))) (node (node (node (lf 13355835527) (lf 126454441230366) (lf 13355835527) (lf 13355835527)) (lf 15906349229) (lf 122060220809366) (lf 7986667575)) (node (node (lf 47830836371463) (lf 12214403126) (lf 47830836371463) (lf 47830836371463)) (lf 1499191) (lf 14966988961) (lf 1157564759124410608)) (node (node (lf 105014166282391) (lf 17046683755) (lf 105014166282391) (lf 105014166282391)) (lf 140200551833775) (lf 62129453998121) (lf 3473729)) (node (lf 88859811084653856798556166) (lf 7315628109) (lf 140203773452463) (lf 3449251))) (node (node (node (lf 24740957921293) (lf 589859) (lf 24740957921293) (lf 24740957921293)) (lf 16040452239) (lf 1810525) (lf 17114833147)) (node (node (lf 100615985488007) (lf 15435874371) (lf 100615985488007) (lf 100615985488007)) (lf 12416639157) (lf 59930430971941) (lf 3293455)) (node (lf 10805829777) (lf 581699) (lf 1117024664621449384) (lf 3391821)) (node (lf 10920688686960707141640) (lf 7449862223) (lf 141303419363565) (lf 3506559)))) (node (node (node (node (lf 1335443) (lf 86871887822876) (lf 1335443) (lf 1335443)) (lf 8560118009301034123400) (lf 132505178595473) (lf 1007715)) (node (node (lf 113810124955783) (lf 100066832859176) (lf 113810124955783) (lf 113810124955783)) (lf 797232803100295312) (lf 69825364451415) (lf 1153060609606779068)) (node (node (lf 102815008776339) (lf 17046683720) (lf 102815008776339) (lf 102815008776339)) (lf 139100906021045) (lf 108203214782563297027211302) (lf 3457321)) (node (lf 55528894308389) (lf 56630687948871) (lf 132507057823949) (lf 3408231))) (node (node (node (lf 1543577607) (lf 138548935098396) (lf 1543577607) (lf 1543577607)) (lf 1417261) (lf 1720516) (lf 8389566565)) (node (node (lf 12013723795) (lf 12080185396) (lf 12013723795) (lf 12013723795)) (lf 1387137825643986964) (lf 14966972575) (lf 1153061708313116862)) (node (node (lf 990895282853224602) (lf 15435915366) (lf 990895282853224602) (lf 990895282853224602)) (lf 4228243487) (lf 62129454243881) (lf 3408183)) (node (lf 8412490009117514285188) (lf 12175328519692063703106) (lf 69826438291535) (lf 3441009))) (node (node (node (lf 1122313) (lf 136350046027806) (lf 1122313) (lf 1122313)) (lf 7449485359) (lf 23086153800) (lf 17181909224)) (node (node (lf 10671546515) (lf 12214689846) (lf 10671546515) (lf 10671546515)) (lf 11437512780695877238806) (lf 17248788641) (lf 3227907)) (node (node (lf 8191210140627843104918) (lf 139654083887216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1144019321196298414) (lf 128108608659625) (lf 3178821)) (node (lf 127005875314855) (lf 14832771277) (lf 9372026984762365821102) (lf 3219847))) (node (node (node (lf 112710479126669) (lf 15301640227) (lf 112710479126669) (lf 112710479126669)) (lf 62125695688745) (lf 1810651) (lf 17114816699)) (node (node (lf 10805764233) (lf 16107044931) (lf 10805764233) (lf 10805764233)) (lf 16711622839) (lf 107598678058756990325784612) (lf 3211543)) (node (lf 1319069) (lf 1630403) (lf 876643) (lf 3424599)) (node (lf 10920940892388331913224) (lf 16040730831) (lf 141303419347121) (lf 9663963152)))) (node (node (node (node (lf 1409359877) (lf 98966515908636) (lf 1409359877) (lf 1409359877)) (lf 483373) (lf 1080978823360118928) (lf 679987)) (node (node (lf 927837191354310790) (lf 117659019165736) (lf 927837191354310790) (lf 927837191354310790)) (lf 3691421747) (lf 52232641437727) (lf 14093884496544902529118)) (node (node (lf 981886983952629915) (lf 15772336214) (lf 981886983952629915) (lf 981886983952629915)) (lf 139100905971869) (lf 131407143297191) (lf 3244331)) (node (lf 88255274378863047984037892) (lf 127008023044231) (lf 132507057627309) (lf 3539303))) (node (node (node (lf 4764917767) (lf 92369580261406) (lf 4764917767) (lf 4764917767)) (lf 11068532859376786243596) (lf 5839151127) (lf 8121147495)) (node (node (lf 945853788618670227) (lf 12080472116) (lf 945853788618670227) (lf 945853788618670227)) (lf 1387172460461588500) (lf 140202699579599) (lf 17249067261)) (node (node (lf 52229017165851) (lf 138553901154406) (lf 52229017165851) (lf 52229017165851)) (lf 69823216705567) (lf 66528037642341) (lf 3522871)) (node (lf 25841275035655) (lf 1925325) (lf 110621361574202983892762670) (lf 3359091))) (node (node (node (lf 9731907719) (lf 11275624488) (lf 9731907719) (lf 9731907719)) (lf 91277957943850287122137102) (lf 14967087323) (lf 140754200363192)) (node (node (lf 12282224791) (lf 138550679928886) (lf 12282224791) (lf 12282224791)) (lf 105015642841255) (lf 140752388325536) (lf 3326211)) (node (lf 18144022470673) (lf 175926021586976) (lf 136905372803301) (lf 3408201)) (node (lf 127005875298439) (lf 13758931085) (lf 62129856946225) (lf 3441021))) (node (node (node (lf 1171471) (lf 1925155) (lf 1171471) (lf 1171471)) (lf 26941055115281) (lf 14832853149) (lf 14020088513050675347548)) (node (node (lf 101165808402568) (lf 16912449603) (lf 101165808402568) (lf 101165808402568)) (lf 16711622825) (lf 1062977070778040516) (lf 3490079)) (node (lf 303139) (lf 55530505183301) (lf 1925347) (lf 3227993)) (node (lf 128104984289447) (lf 13893165199) (lf 9445818464107210014896) (lf 100065222246416))))) (node (node (node (node (node (lf 1106053) (lf 125353990062096) (lf 1106053) (lf 1106053)) (lf 128104447385737) (lf 1712209) (lf 974965)) (node (node (lf 43433863667727) (lf 16643981347) (lf 43433863667727) (lf 43433863667727)) (lf 62125695639569) (lf 16980353229) (lf 1711436585663037532)) (node (node (lf 12349341832) (lf 15301640264) (lf 12349341832) (lf 12349341832)) (lf 16845873339) (lf 1892455) (lf 3309861)) (node (lf 1368227) (lf 125907840311429) (lf 62129722662957) (lf 3514795))) (node (node (node (lf 9463472261) (lf 117658213859356) (lf 9463472261) (lf 9463472261)) (lf 1925293) (lf 1794259) (lf 1859795)) (node (node (lf 7674566190327676371080) (lf 131952670539816) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12282405043) (lf 14967070935) (lf 141304358985951)) (node (node (lf 51129505521691) (lf 126459138850916) (lf 51129505521691) (lf 51129505521691)) (lf 1564735) (lf 1908841) (lf 3457327)) (node (lf 125906229469349) (lf 40136939708425) (lf 9298226494919463764140) (lf 3211631))) (node (node (node (lf 11208302727) (lf 10603790366) (lf 11208302727) (lf 11208302727)) (lf 11611185293) (lf 103367511432038389123694614) (lf 8523800631)) (node (node (lf 30238650327059) (lf 139650057355316) (lf 30238650327059) (lf 30238650327059)) (lf 101167217918116) (lf 17248805085) (lf 17249050873)) (node (node (lf 86441664369572614550798350) (lf 16644923512) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 140200551866551) (lf 57731139051561) (lf 3375425)) (node (lf 56628540203047) (lf 7315529805) (lf 140203907735727) (lf 3375481))) (node (node (node (lf 11342520453) (lf 1597475) (lf 11342520453) (lf 11342520453)) (lf 16040452263) (lf 14698569883) (lf 8523833435)) (node (node (lf 100615985488019) (lf 14362894422) (lf 100615985488019) (lf 100615985488019)) (lf 855785096552431766) (lf 15504023779) (lf 3547567)) (node (lf 10805829789) (lf 21475229728) (lf 1080992019110461608) (lf 3244363)) (node (lf 1384489) (lf 6376005711) (lf 13577312605488242360368) (lf 3408255)))) (node (node (node (node (lf 1204359) (lf 136349106503696) (lf 1204359) (lf 1204359)) (lf 8560118009301034123428) (lf 62127843385361) (lf 1007735)) (node (node (lf 96217938927759) (lf 17046683683) (lf 96217938927759) (lf 96217938927759)) (lf 132503030833321) (lf 14832738461) (lf 139104127525053)) (node (node (lf 87421711769747) (lf 16107044936) (lf 87421711769747) (lf 87421711769747)) (lf 16845856923) (lf 108202919607636519910162470) (lf 3375401)) (node (lf 29140078370853) (lf 56630687899719) (lf 68726792429613) (lf 3457381))) (node (node (node (lf 13221601413) (lf 15771861020) (lf 13221601413) (lf 13221601413)) (lf 1532067) (lf 14832787653) (lf 8389599349)) (node (node (lf 1204243) (lf 100067638165556) (lf 1204243) (lf 1204243)) (lf 12282388627) (lf 17114587351) (lf 1153061709118554334)) (node (node (lf 121508719730843) (lf 136354743648356) (lf 121508719730843) (lf 121508719730843)) (lf 4228309039) (lf 57731273498665) (lf 3473717)) (node (lf 125906229436549) (lf 4899512329) (lf 62129856897071) (lf 3342703))) (node (node (node (lf 11208417415) (lf 10604077086) (lf 11208417415) (lf 11208417415)) (lf 15906218125) (lf 118211594469526) (lf 2039929)) (node (node (lf 47832447049751) (lf 117659958689846) (lf 47832447049751) (lf 47832447049751)) (lf 11437260579116744491030) (lf 17248805025) (lf 3162371)) (node (node (lf 122606218043535) (lf 17047576702) (lf 122606218043535) (lf 122606218043535)) (lf 140200551833759) (lf 66527500509225) (lf 3506497)) (node (lf 100617059377319) (lf 7315496973) (lf 131407143362735) (lf 3473785))) (node (node (node (lf 42333143965709) (lf 1335368) (lf 42333143965709) (lf 42333143965709)) (lf 8781505959783715618958) (lf 68725718605853) (lf 16980599003)) (node (node (lf 118209782210711) (lf 15436636262) (lf 118209782210711) (lf 118209782210711)) (lf 136901614297269) (lf 59930162274341) (lf 3457297)) (node (lf 1319071) (lf 680003) (lf 1925227) (lf 3359055)) (node (lf 10920940892388331929636) (lf 100949364644900102929432590) (lf 132507192074449) (lf 3539327)))) (node (node (node (node (lf 1597587) (lf 10469269532) (lf 1597587) (lf 1597587)) (lf 8560118009301034107016) (lf 16174948557) (lf 1007667)) (node (node (lf 113811198828687) (lf 11274838056) (lf 113811198828687) (lf 113811198828687)) (lf 1080961229026328744) (lf 52232909938719) (lf 1139548160517701820)) (node (node (lf 120407194820755) (lf 125358687682646) (lf 120407194820755) (lf 120407194820755)) (lf 139100906021021) (lf 131407277777095) (lf 3522857)) (node (lf 55528088969221) (lf 127008023109831) (lf 132507057823917) (lf 3424615))) (node (node (node (lf 4764803079) (lf 139648446742556) (lf 4764803079) (lf 4764803079)) (lf 3288703013) (lf 14765670596) (lf 8389566517)) (node (node (lf 14161207443) (lf 117659824472116) (lf 14161207443) (lf 14161207443)) (lf 1387172460461703204) (lf 17114587295) (lf 1148555359906676926)) (node (node (lf 990895282651873420) (lf 15772467302) (lf 990895282651873420) (lf 990895282651873420)) (lf 8523341871) (lf 66527500755017) (lf 3424567)) (node (lf 8412526037914533249156) (lf 1695949) (lf 69826438291503) (lf 3457393))) (node (node (node (lf 40134925950983) (lf 138549069316126) (lf 40134925950983) (lf 40134925950983)) (lf 4228243495) (lf 23086432328) (lf 140754200363192)) (node (node (lf 12282159251) (lf 15772074038) (lf 12282159251) (lf 12282159251)) (lf 11437512784544503480342) (lf 17248690337) (lf 3252619)) (node (node (lf 8191210140627843104910) (lf 138555109113976) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1144019321196298398) (lf 136905372803303) (lf 3227973)) (node (lf 127004935774343) (lf 15906513101) (lf 9372022478413690945710) (lf 3375485))) (node (node (node (lf 112710479093893) (lf 15302156388) (lf 112710479093893) (lf 112710479093893)) (lf 3288719377) (lf 16980353243) (lf 16846119099)) (node (node (lf 12416458903) (lf 16107724912) (lf 12416458903) (lf 12416458903)) (lf 12416622761) (lf 130307766132933) (lf 3227927)) (node (lf 10805813393) (lf 1728707) (lf 1007723) (lf 3473751)) (node (lf 97318121824421) (lf 14027448463) (lf 141303419314353) (lf 10939924496)))) (node (node (node (node (lf 2483101701) (lf 100066027552796) (lf 2483101701) (lf 2483101701)) (lf 10994736881380318609442) (lf 1728595) (lf 111830139851395718072385586)) (node (node (lf 1187857) (lf 125355600674856) (lf 1187857) (lf 1187857)) (lf 3959857203) (lf 69825364418591) (lf 14093884496544902529086)) (node (node (lf 981886983818403986) (lf 131955757547606) (lf 981886983818403986) (lf 981886983818403986)) (lf 139100905906333) (lf 1071984270166999238) (lf 3260715)) (node (lf 99517413531813) (lf 963883583311200390) (lf 139104127590605) (lf 3178861))) (node (node (node (lf 4765048839) (lf 98966650126366) (lf 4765048839) (lf 4765048839)) (lf 11879686309) (lf 6376054855) (lf 8121147479)) (node (node (lf 29139004465171) (lf 15772057652) (lf 29139004465171) (lf 29139004465171)) (lf 103915996995749) (lf 140202699579551) (lf 141304358969585)) (node (node (lf 17044242358287) (lf 139653412798566) (lf 17044242358287) (lf 17044242358287)) (lf 69823216672815) (lf 62129454227529) (lf 3359035)) (node (lf 56628003282983) (lf 1695939) (lf 140203907735783) (lf 3391859))) (node (node (node (lf 92918464454791) (lf 12080021539) (lf 92918464454791) (lf 92918464454791)) (lf 11879702695) (lf 16846135515) (lf 2056315)) (node (node (lf 14429708439) (lf 139650191573046) (lf 14429708439) (lf 14429708439)) (lf 105015642742935) (lf 1153043565163184288) (lf 3350935)) (node (lf 2214846493) (lf 21475344432) (lf 132506789388457) (lf 3424585)) (node (lf 6715398561535624495238) (lf 15906611405) (lf 62129856913457) (lf 3473789))) (node (node (node (lf 17043571204103) (lf 1335403) (lf 17043571204103) (lf 17043571204103)) (lf 3288702993) (lf 139103053766813) (lf 1711436586065756268)) (node (node (lf 10738647176) (lf 16913031292) (lf 10738647176) (lf 10738647176)) (lf 1116994424628740264) (lf 1062977070778040484) (lf 3522847)) (node (lf 319523) (lf 55530236715013) (lf 2056427) (lf 3293529)) (node (lf 101716168335497) (lf 16040845519) (lf 8892402629997261095088) (lf 9664225296))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25760af833106c1 0xb2a4afc2a705c5 0x19843504961834a 0x2596323834112c7) (w 0x259e12282470261 0x1ecc3c5c7db0f15 0x25ae1ee807892d3 0x1dca4b6c4bd0895)) (q (w 0x186c16a47738fca 0x1f94399496f8a22 0x25ce3ed87d892e3 0x87c19f81bb05a1) (w 0x1b5c381871d033a 0x1436786d50da2 0x18a429049758c8e 0x25e62d5869e92ef))) (q (q (w 0x10ca4bdc6230d5d 0xc14090497d884e 0xb4a4bfc1330272 0x1cec4c0c6a10c2e) (w 0x1de437186e50fd2 0xa0c45446e38eea 0x1b9602e8061101e 0x1a444c1c6230865)) (q (w 0x261e14e82d2930b 0x19b43484989819e 0x263606f844c9317 0x1f5c4c7c7e50fc5) (w 0x191424f86810d42 0x36c00c49918cc2 0x25cc3d9499381aa 0xabc156811e932b)))) (q (q (q (w 0x266635c898a932f 0x230446285931171 0x267617c865a9337 0x142a4cfc16f0209) (w 0x1f943e349a189ca 0x1f6c3a449a38fc6 0x269e3ea8764934b 0x1a523d1c7ab0f45)) (q (w 0x1ef430f49a98cda 0xbec45447bd8dd2 0x5bc07f49ab85ee 0x26be1a88232935b) (w 0x1cb24d8c6b90ca9 0x182c328472d8f9a 0x1e643dc87769367 0x26de4b88728936b))) (q (q (w 0xb9a4dcc5bf0d61 0xd3c17149bb869e 0x26fe4d2872a937b 0x230a4e0c4b10899) (w 0x26ae4d5889305fa 0x8ca4e1c66d0d25 0x6140cf81a71256 0x271e19986a0938b)) (q (w 0x26a24e4c7e50e8d 0x1f943eb49cb8d7a 0x273e4b88746939b 0x274641982fd1035) (w 0x34a4e9c19f0465 0x59c0a946f58dea 0x275e39982d093ab 0xad615e860d0569))))) (q (q (q (q (w 0x1e4c15ec7e50f61 0x276e2c9869893b3 0x17a24eec9cf06c9 0x1e143b449df92d2) (w 0x278610f83b50e42 0x1c8a4f1c2ab0589 0x1f22391c21f0dbe 0x10ca4f2c72b0fb6)) (q (w 0x186c27a49e7884a 0x27ae18e869493d3 0xd924f6c64512b1 0x12fc4c649ef864e) (w 0x1bde3e286f6931b 0x8ca4f8c4910865 0x1f6c39549f3847e 0x222447d801893eb))) (q (q (w 0x228c17888d491f7 0xbc417e88da93ef 0x27ee1a3823293f3 0xd944e4c9c90fc5) (w 0x27fe4df836693fb 0x1d2c500c7cd0f95 0xd94502c6511407 0x5bc24184dc940f)) (q (w 0x282e0ba80fe9413 0x1e4a506c4b108a1 0x28463c48a0f8fca 0xb92509c6670d41) (w 0x28442884a158c56 0x286624384d8942f 0x138a390c721043d 0x120c4e54a1b88da)))) (q (q (q (w 0x5bc25b84e0943b 0xaf615e87e2943f 0x1a7a510c46109b9 0x122c4f54a23857a) (w 0x289e1fd85d6944b 0x28a632189c912f1 0x211641d88450031 0x28ae06f80e301b2)) (q (w 0x21cc47389931091 0xb9443249939456 0x62515c1870312 0x240c46f80e101ae) (w 0x28be4e78360945b 0x1f72396c72d0fb9 0x1cb43404a318f9a 0x279a519c2b50e5b))) (q (q (w 0xe2421a4a3588da 0x28e6212844c946f 0x8ac23186a70cf1 0x273c1674463845a) (w 0x1f5a353c33112ba 0x191c34082d112e2 0x22ba51dc6610666 0xd7a51ec2f505f6)) (q (w 0x1ccc3748a3f8e8e 0x290e19982d09483 0xb42522c74706c1 0x291e3238333145e) (w 0xd844d2c9a50fb1 0x1cac3ed87109493 0x150415b81ef1497 0x40a526c195050a)))))) (q (q (q (q (q (w 0x1f343a54a4f818a 0x1b9c3bd4a518e26 0xada529c73d088e 0x269c3d3472d8e5a) (w 0x295e2dc8a55876a 0x1dd252cc1210269 0xce41b247758f9a 0x1d7e3e6875e94b7)) (q (w 0x1cda52ec66d0d5d 0xb4439bc7e90f9a 0x1f1436a4a5f8d42 0x1692530c0050e3a) (w 0x298e27e85010492 0x1c4a532c31b0465 0xc5453247138f9a 0x1b843ec868094cb))) (q (q (w 0x274e4e982c694cf 0x29a6374873305a9 0x13ca535c29d056d 0xa9c1634a6d8c2a) (w 0x1ba637489d694df 0xb424ebc6471485 0xa741684a718c36 0x8ca53ac64714e7)) (q (w 0xd5218bc317063e 0xc7e0ac81530612 0x2f236ec6df0db9 0x91411946df8556) (w 0x257c16382c5068a 0x1e1c3bc4a77854e 0x15040ca81ee8ef3 0x29ee156823294f3)))) (q (q (q (w 0x29d253ec6610cf9 0x19bc3164a758666 0x6542a384f494ff 0x2a0e3eb86809503) (w 0x2a16468858311b1 0xd82543ca490d01 0x2a2e15c8a89937e 0x17f41f8859d0789)) (q (w 0x17ea546c3750c06 0x2622547c6030486 0x2a3c2d349898c9a 0x19d41194a918bf6) (w 0x2a564d2867e9527 0x19fa54bc63706ce 0x177433f4a998b16 0x1b5c36a80049537))) (q (q (w 0x1b5e08881548dab 0x2a764838583121d 0x19f254fc0310361 0x29ec1714aa18796) (w 0xb0a53dc18703b2 0xa9c45f4aa3854e 0x1c5e3738716954b 0xb4439ec6e70e79)) (q (w 0x2aa6193869e954f 0x87a398c6e70e61 0xbbc5374a6194c2 0x1c7638e821e9557) (w 0x24b2556c61509e1 0x1d9c1da4aaf8a8e 0xc6418982328ecf 0x2ac64d286868627))))) (q (q (q (q (w 0x15fc312830713a5 0x1ede3dc87b693a7 0x2ace35c86bf12a5 0x2acc4ad86c512a9) (w 0x2ad631282c89567 0x12ec55bc11308d5 0xa1453c44bb8ce6 0x2ae63c5871094f3)) (q (w 0x1d442f486e70f75 0x2aee12282c48dcf 0x257a05cc0b90561 0x168427f4abd85de) (w 0x2b0630b86a0957f 0x1b3c0024a439486 0x1d241b346cf8da2 0x2b0e3dc87148da3))) (q (q (w 0xb5a549c57f1525 0x1ac2562c64d0662 0x184c1674ac78cda 0xa7416a42cf85ae) (w 0x2b26236843285af 0x2a1a565c3890a01 0x198452383330c1a 0x2b3631b867e950f)) (q (w 0x7c2567c34f0d6d 0x29ca568c1950a8e 0xdd41cf4ad3945e 0x1a0256bc05315ab) (w 0x1f6415c8ad98c2e 0x2a2370c6e10e56 0xe2421c47d98522 0x10a4157862c95b7)))) (q (q (q (w 0x2b7e08780bc95bb 0x29a570c3490d6d 0x1f943874ae380c6 0x4d2399c73315cb) (w 0xa0c4084ae78226 0x2bae17e88aa95d3 0x41a576c2fd0cb9 0x56c0804aef82b6)) (q (w 0x2bce1988a7295e3 0x1a82544ca89056d 0xbf432d4af58672 0xc3c186862c95ef) (w 0x1124231862c95f3 0x37c0a881590172 0x269c3c140b98456 0xc141914151876a))) (q (q (w 0x118e33a8ae08893 0x1c5433f87b90fbd 0x18dc5268a790c2e 0xbec32d47158b06) (w 0x55c06a811e934f 0x2b86122832494f3 0x2bee34e82bd0bc9 0x195257ec9b70571)) (q (w 0xbbc32b4aff8a32 0x56c05c88589603 0x237c1af83670662 0x14041ed84fe8173) (w 0x1f6c39582b7031a 0xedc1cf80b90e92 0x256c31b82b306ea 0xbd446f829d0d8e))))))) (q (q (q (q (q (q (w 0x196c17e88ad050a 0x13fa05cc6cb12aa 0x2e42d28a63153e 0x99413187151266) (w 0xbf40ef88ad0442 0x61c0dc865b05ea 0x1b1c4ad894f00a6 0x146415986cb12aa)) (q (w 0x10e205ccaff0a36 0x11b4278839f86f6 0xfc426d451b8c2a 0x1cae24283f90e2b) (w 0x146405c89a7118d 0x2a7e17a865a8173 0x2e657f86c10171 0x13c257fc4250869))) (q (q (w 0x1f943c44b038c22 0x2c1e0ad8360960b 0xb8a57ac49f15e9 0x13ca584c2f501ba) (w 0xf5c2fe4b0b8c36 0x288c2f24b0d8c06 0x55e04b81569447 0x2782587c5ab0d39)) (q (w 0x1f8a086c10b021a 0xaf42f347e3960a 0x1fa2588c69d160b 0x1b2c32b4b138f9a) (w 0xd6258bc557162b 0x148a58cc221044a 0x2c762a98b1b89ce 0x112a58fca310f19)))) (q (q (q (w 0x129c2254b21895a 0x10b42274b238856 0x12dc3594b2581d6 0x19fc4e68792964f) (w 0x18d427285830a1a 0x14402982e4939b 0x2cae1fd85d49653 0x2782596c2470271)) (q (w 0x1442597c5b50b6e 0x139c2904b318c32 0x17943e687b49667 0x98c0f147b58f2e) (w 0x2cd63158a1505c6 0xcec19f849513c1 0x1a741f383c70b16 0x1fa42f385e50d3e))) (q (q (w 0x1e5c3f287cd0f62 0x19840e185130f26 0x143219dc5ab0c86 0x11c08243c78f6a) (w 0x19842d589cc8f6b 0x16ac2c183c6966f 0xa416343c789ca 0x127c4b24b39820e)) (q (w 0xb6430e844692cb 0x179216cc7390eee 0x1854285496992d2 0x33c24f82d89677) (w 0x1f343c642d98682 0xea61d485e68f1b 0x1382589cb130f2d 0x19845884b3d8926))))) (q (q (q (q (w 0x1e663dc87989623 0x138259fc41109c1 0x12b42704b418962 0x101c50d4b438822) (w 0x1e4e57287929437 0x19fa572c0810219 0x2c7c3424b458b06 0x113c28c82e4963f)) (q (w 0x1e3e3dc878e968f 0x196a5a4c46d0871 0xc0c5704b4b8aa6 0x1f2a570c2c7058a) (w 0x28c634087cb9462 0x4d2188c1110621 0x14e448441118222 0x9844f94b4d8a9e))) (q (q (w 0x2d3e024852293e7 0x17a25a8c49302b1 0xb1a5a9c67d132a 0x1b740024b558c52) (w 0x2d5e0e1893a8dbb 0x11425a9c66116a5 0x90c2814b59895e 0x2d6e0ee82e48487)) (q (w 0x2d764aa82871025 0x2d7e46c80cf10a5 0x5625b0c38f0a25 0x191457a4b63811e) (w 0x2d9e181835896cb 0xb842e385bf03c5 0xce44c84b698d62 0x27ee1a689fa9323)))) (q (q (q (w 0xb1a5b5c22b0649 0x99c1704b6d835e 0x2dbe336834d0d62 0xa9c4af826305c9) (w 0xd8c4e486a496e3 0x1d241b14b738b56 0x2dde272850c96eb 0x2d9e4af8b7116cd)) (q (w 0x113255dcabb058d 0x1c0794b79895e 0x1de42234b7b8012 0xce45b947ed8fda) (w 0xc9c1734b73893e 0x16ac2f24b7d8372 0x2e06267810496ff 0x2e0e14282831019))) (q (q (w 0x2e1631a85831529 0x1d425c3c4d5020d 0x103c2f447518ea6 0x2e2e4fd895e9713) (w 0xe3c5c6c4e50a21 0x2dc453b8b66971f 0x2e3a53bc2a7058a 0x19843404b678c92)) (q (w 0xa9c5b78a6496e3 0x2044143895296df 0x2e4602782e0971f 0x10ca3cbc7cd0f2d) (w 0x124c26e47cd8906 0x2e56273851e9727 0xd8a5cbc02b0869 0x2bd25ccc5831562)))))) (q (q (q (q (q (w 0x191419c866113fa 0x1bfe3a986fe9737 0x1a7a5cec0dd0201 0x18fc4f64b9f8cc2) (w 0x2bd63308af493db 0x1ad435985c71525 0x2e8619386b28b8f 0x2e8e2a7854b121d)) (q (w 0x16fc23189af0b8d 0x215c06788dc935f 0xa9c15580f2974b 0x2e9e24f896281e7) (w 0x2ea601682470369 0x2ea24b5c02f12d5 0x61c0f04ba9830a 0xac60c482b083c3))) (q (q (w 0x175a33cc57f0cf1 0x15ec2e945d78af6 0xe861ba83a08ba7 0xe2a274c37909d1) (w 0x61c0ef438b86e6 0x7960c381e483bf 0xe8a0f1c18703c5 0x15ec2ea43a386ea)) (q (w 0x168e2bc85a28bab 0x169a2d2c5790b49 0x6140da45a78af2 0x6c60c281b0836b) (w 0x6ca0dbc185036d 0x15ec51341b3830a 0x27ce0c289f2944f 0x1642595c57b1655)))) (q (q (q (w 0x5fc0e545918ae2 0x7360bf81cc8397 0x16ea211c36f0845 0xdac1c045bb8ae6) (w 0x16f62b985bc8703 0x6722dcc5730b71 0x2244516419d82fa 0x2d9e2968b66945b)) (q (w 0x1a825d5c64312f1 0x191c4e34bad8c76 0x2a0631c8a80938f 0x2bd2562c0cf1589) (w 0x191c16c4af58c8a 0x2e9e3228ba685b3 0x2a32371c6470dc5 0x14a41e34a8d844e))) (q (q (w 0x2cde2948b36878f 0x2e6252fc64714bd 0x19245b94b998c6a 0x2cbe2b98b2e96e7) (w 0xcea4e6c5291399 0x5f44ba433b8a6a 0x1b6e36d800492eb 0x12369c6d30009)) (q (w 0x1bac02040058db2 0x1b6638c821e8083 0x87a375c71b043d 0x1c9411e421f8e3e) (w 0x976393825c847b 0xc0238cc73f0601 0x1d0c180471b8e82 0x1c7e3b183b48603))))) (q (q (q (q (w 0xed2392c7650769 0x1dac1da47278ed2 0xf463b683d0876b 0x108a1f7c76f07dd) (w 0x1efc30f44238ee2 0x1d063e1861e8e7f 0x1bea30fc7c10c3d 0x1f9438c46fb8fca)) (q (w 0xfbe3f283ee8e33 0x1c6a11ec7db0479 0x1f6c1e8471b8fb6 0x1cfe3ed873e87a3) (w 0x972377c7b90ddd 0x1e1c37e425d8f72 0x1063c380408dfb 0x1b62180c7530601))) (q (q (w 0x1f4c38f46d98fa6 0x1b4e3ea86d28e3f 0x1c92375c7d50dd5 0x1f1438247258faa) (w 0x1c2e3e2870a8e0b 0x1df23a1c7c50ead 0x1eac00247538f8a 0x87e3d5821e800b)) (q (w 0x1bca376c7850dd9 0x1e1438046f38f0a 0x1d5e3c287588e03 0x1b6a3acc7850efd) (w 0x1e1439346db8f0a 0x1d8e47980188e4f 0x621dfc3bf0031 0xdcc00c437786ee)))) (q (q (q (w 0x1d96433801886e7 0x621b4c3690031 0xde400c437586ea 0xee61dc801886f3) (w 0x623b4c8990031 0x238c00c476b91d6 0x1dbe47f80188edb 0x623b8c9030031)) (q (w 0x239c00c477d91ee 0x1e1646580188eff 0x623c3c8ef0031 0x200400c47ab9166) (w 0x6641180188f73 0xf1200bc0170789 0x341e247bf90d6 0x4e00983c4801b))) (q (q (w 0x1d8a1e2c8810f7d 0x62c27447639102 0x1d960bd876489d3 0xde21b4c86906d1) (w 0x21743b443798316 0x1dae43b876a8ed3 0x1dba3b6c86f0ed9 0x22443b8476f911a)) (q (w 0x1df6442877c8ee3 0x1e123bfc8730efd 0x21ec3c3478590ca 0x1eae43087aa8f0f) (w 0x623dcc7f70f71 0x29ec17340199032 0xf1e32183c68f7f 0x29323e0c643166d)))))))) (q (q (q (q (q (q (q (w 0x341bb47c38c72 0x25ec2e287c58026 0x160428147d38852 0x10d423686270d0e) (w 0x28141b347d58872 0xcc44ee89888fb7 0x6544f482b68fcb 0x1f4c25987c48fef)) (q (w 0x10a421385790b32 0x1f162418433130a 0x241a3e9c339140d 0x2982400c54f0a8a) (w 0x64c40cc2a1053e 0x1fda411c2b50572 0x1fde31c89f50f16 0x34009801711f5))) (q (q (w 0x35c1b94867928e 0x35c47d486b81c2 0x2c2c15b489981c2 0x1f843ee87310f1a) (w 0x6542a085830cfe 0x33c16948b38c6e 0x18d45a248cb8662 0x1fbc39e82d291c7)) (q (w 0x33c14e834112ca 0x165c19248e78c7e 0xb2c16384ff0552 0x23ae2af81a716aa) (w 0x23be2ca84170bf5 0x23ce25484b30025 0x168c47bc24d0d29 0x10e41ed862311ff)))) (q (q (q (w 0x240e24189850866 0x1f9c4eec97311c5 0x281e330896513d3 0xb12526c3411311) (w 0x189433a8abb064a 0x19444f282b894f7 0xaac16349e5853a 0x27ec1714b0b834e)) (q (w 0x19445018360966f 0x2e225d7c339168b 0x22ea5c4c2890b06 0xd4a5d8c8b5071e) (w 0x19b452e86b304d6 0x1bc20683d09767 0x1be2c6847106fa 0xf4624e84970e4d))) (q (q (w 0x2ed646085ab1175 0x2ede19c833111bd 0xb1a502ca0512b9 0x14f446c4bb9834a) (w 0x150c4994bbb91a2 0x150c4234bbd922a 0x15244834bbf9096 0x150c4664bc18a7a)) (q (w 0x14f44a94bc391a2 0x23fc3484bc59262 0x18bc318893091ff 0x2f2620884d8978f) (w 0x10a41b94bcb8966 0x2f3e21c8433179b 0x2f4642383311199 0x2f4e31886331171))))) (q (q (q (q (w 0x2f5645a85431171 0x2f5e49885431225 0x25cc343851b11c5 0x2e242c187b30f16) (w 0x2b940a4451b8c6a 0x2b960a48083028a 0xcc414e8afd1311 0x38406b876895fb)) (q (w 0x38406b87aa97b3 0x2f760ea852097b7 0x1854397878f09e5 0x18e42a088b3056e) (w 0xada5efc583032a 0xdec21b49ff93fe 0x22cc30b8bde97c3 0x1d563aa83809167))) (q (q (w 0x29860df81c514c1 0x2dda5efc66d0d65 0xaa41884be38386 0x2f9e142836697cb) (w 0x2fa62b885730bc9 0x2fae0bf817d03dd 0x1f3a5f6c2a505a5 0x15044974bef9586)) (q (w 0x12e44334bf18a96 0x2fd602a81f497e7 0x2dda5fbc6710d29 0xc41c54bf98b56) (w 0x2ff60e1851097f7 0xb525ffc61705a1 0x4c3b84c018382 0x142a601c94f001a)))) (q (q (q (w 0x301e2728c058b56 0x21d2604c33d0d41 0x302e0be818309e6 0x2602606c6ff0289) (w 0x160c2784981931e 0xdc447488fd181f 0x19fc4a44c1186d6 0x238a609c5710aee)) (q (w 0xbc1c54c158cc2 0x15dc33e4c1787ba 0x306e33286809833 0x94e12982550d3d) (w 0x2f7a60ec6bb14b9 0x15d42794c1f869e 0x308e30d85109843 0x7c260cc5711831))) (q (q (w 0x1442612c17f02fa 0x9445bb4c27807a 0x1e3c3e74c2984aa 0x309e01d8c269857) (w 0x180a616c32705a1 0x13942784c2f8b7e 0xb2431286949863 0x15dc2b9869c9867)) (q (w 0xcb43348bac986b 0x30e630d84f0986f 0x2e3261dc425086d 0x15c46104b8d8c7a) (w 0x30f62c7867e9843 0x19fa61fc32d06c1 0xc41b94aad955a 0x310e19583609883)))))) (q (q (q (q (q (w 0x1daa622c02303e1 0x311e00680170026 0x7d2624c63d16ed 0x6146204bef97de) (w 0x312e19a83649883 0x2972626c6690d3d 0x2340554c4f8b8a 0x314e35d89a898a3)) (q (w 0x315639387a50b21 0x148262bc7af0b71 0x1dfa62cc5c303b2 0x247400b800d0026) (w 0xd0e3a2834298b7 0xd943a2ca5103e5 0x317e3a8836098bb 0x318617481b903e1))) (q (q (w 0x1a8e352860f0d45 0x1a8a352c3651392 0x25c44c04c639626 0x2d5e2928b569303) (w 0x7ca632c64b17c5 0x263c3504c678f26 0x2f8c1f5851098d3 0x70c32584e50a5e)) (q (w 0x2f8e1c6845087d7 0xf641c54c6b818a 0x24636c433086a 0x29265248b7098df) (w 0x1afc32c4c718666 0x31d6006838a98e7 0x31de219843507b2 0x31e635786210a3d)))) (q (q (q (w 0xd8263dc73d0f39 0x1ba43874a95952a 0x31f6528835c8dd3 0x300e4a780171805) (w 0x290a63fc6470d3d 0x155c32a4a43931e 0x1952641c6bf1903 0x319c2884c858d7e)) (q (w 0x14bc272864b0386 0x2abe2a68aae98cf 0x253a643c6b917bd 0xb0a644c57f0d5e) (w 0x3222161c189030a 0xe742274c898af6 0x32363258bfc9917 0x250c00b80130ef9))) (q (q (w 0x1d1c4b882d2991f 0x260632389809923 0x2ac62c58ab106cd 0xdd40c48a7f0789) (w 0xccc4c04a7f86f2 0x147c13381de9303 0x15f427442678a46 0x324e0e18c5c89d3)) (q (w 0xb3a64ac26b0ba5 0x28a41b24c97818a 0x117c33c4a298cc2 0x326e21683769933) (w 0x2a4264ec6610d39 0x12344c54c9f8b8a 0x23c0544ca18b32 0xc4c1624ca3851a))))) (q (q (q (q (w 0x329e1fa85d4994b 0x312a654c3530d6d 0x16342784c4b84ee 0xe2a1bec63506fa) (w 0x71c1684cab87b6 0xb52656c64b065e 0x9c0544caf8392 0xf4c4334cb18156)) (q (w 0x32d625c844a9967 0x147c05cc0b90a41 0xfec1d04cb78d36 0x3440e645178a2e) (w 0x2ac013807a9973 0x9a404d40278152 0xf04255815502a6 0x32f639f87e69977))) (q (q (w 0x190c2d5866115f5 0x32fe2e986b095f7 0xd6a660c6c70cb1 0x19621abc3570456) (w 0x1984511435b8d82 0x1b243484a238b06 0x331624184389987 0x271a663c5930d21)) (q (w 0xc1408f4cc98926 0x333602483a09997 0x333e226844f095a 0x2d3a4e0c0df1381) (w 0xa45654b4f808e 0xb94023810299a3 0x3356072844c99a7 0x335e3308a670fcd)))) (q (q (q (w 0x2f6266cc063020d 0x28542274bd980c6 0xfe41d04cdb81ca 0x10b4227844d19bb) (w 0x5b406d810499bf 0x16ac3514ce180ba 0x226c29b88a099c7 0xc427c81b499cb)) (q (w 0x33a6071810299cf 0x33ae0808045020d 0x6d2676cb550a01 0x13fa677c2c71576) (w 0x229a678c5970356 0xd2c5844cf38a92 0x33de27384fe99eb 0x13f267cc55d0cad))) (q (q (w 0x258a67dc55309ce 0x10942274cfd8c8a 0xa9c5c88abc99ff 0x34063628cf89723) (w 0x303a587c643161d 0x178a607c4e50c6a 0xaf62d58b0f057a 0x33fa681cb130d3d)) (q (w 0x14a42794d0581e2 0x6041684d0789ca 0x139c3164d0982fe 0x343619989009a17) (w 0xb2c16282ab1881 0x13743608d0c9a1f 0x1b8e37184469a1b 0x119c2194d11893e))))))) (q (q (q (q (q (q (w 0x2a6c34f4d1388c2 0x1f9c3eb835f1537 0xa7439f87bd0e92 0xccc330837106de) (w 0x2bd424f87ec9a2b 0x19341b7836d019e 0x345e0b784dc8fdb 0x30ae3288c2b09e1)) (q (w 0xdc41b586310a7a 0x346e2a488e09a33 0x291268cc5831a31 0x240433083330f7a) (w 0x136c26c815b0d86 0x291614e837106de 0x23a468ec54509e9 0xbdc0c681af112e))) (q (q (w 0x47c18682c50592 0xc361b8836b06d2 0x347e17b81a70595 0x1dea690c5bf0d5d) (w 0xe2463a4c0d981a 0x3496212898c9a47 0xdbc14e87bd1505 0x101c26d4a8386e2)) (q (w 0x1c5625687149a4f 0x46a694c07712fd 0x3442695c17502de 0x3446067836f06da) (w 0xdbc1b68c0d088d 0x34b622988e0981b 0x34c64f38d2f91ca 0x1ad2699c1f70a41)))) (q (q (q (w 0x34de2e28d358966 0x46c08e80170612 0x5c00683689a73 0xf5469ec4111a77) (w 0x121469c4d3f91e2 0x23c43618a1f0902 0x2a4110807a9a73 0x2cc00b8091063e)) (q (w 0x332c186407b8012 0x258c138849300f6 0x1d444c7878d06be 0x1f5c3ee88430ffe) (w 0x57c0b188b10fc2 0x2924541868102b6 0x23f4410862f0cc2 0x23c42418481090a))) (q (q (w 0x2404199864108da 0x344c6988d3f1a72 0xbfc083407b9192 0x140c01481a9035e) (w 0x89421a85a50c4e 0xda4695811f0712 0x114c472430d9a26 0x2dc44808b791997)) (q (w 0x152432887c912e6 0xc3405d80b311c2 0x121447e8d1911d2 0x11b432784830902) (w 0x23d446486411a62 0x120c47e407b80f6 0x34c403d830d8c5e 0x34e61fb815880f7))))) (q (q (q (q (w 0x65468e4d3f89c2 0x3476319837106d6 0x1cfc6a0c7c90ca1 0x172c2924d438cc2) (w 0xdc41b68bfc9a8b 0x34f620b8d3c97fb 0x1a5a6a3c4b70d69 0xf5c6914d498922)) (q (w 0x13742718cc5096a 0xc14090811f02d6 0x10cc31186950d22 0xda447886c70906) (w 0x352e17d82c49a47 0x1ec47c8d131a45 0x353617d86589a47 0x1e426a7c41309c1))) (q (q (w 0xfe42274d518e62 0x12344f34d53889a 0x355e05d87cc9aab 0x1a8462fcc5f0fdd) (w 0x5b403480fc9ab3 0x357638881f49ab7 0x10d2691cd571a45 0xada6abc43307b2)) (q (w 0x357e0ca8a811aa2 0x225a6b0c2930159 0xcc46064d6397fa 0x192c29d8bfc981b) (w 0x359e64883609acb 0x358e29385631ac5 0x34f26b4c28306c9 0xc242e34d3d91e2)))) (q (q (q (w 0x287c0ba811d044a 0x35ae4348d3d09c2 0x35b618783090d65 0x29126b7c661138d) (w 0x2a0c47a846d1a7a 0x22c4522c6371a2a 0x2a0e330864705f6 0x291633086471489)) (q (w 0x35c6476853311c1 0x23f452289a71161 0x1b0432a4a458a4e 0x149c52289011ae7) (w 0x26243268a52948b 0x210c4728331019e 0xdbc1b684b7095e 0x32f46b74d758926))) (q (q (w 0x35d448086470cc2 0xa741b8836f0926 0x197c5d04cbd8c6e 0x1e543a8873f06be) (w 0x23b46b2864b0f3a 0x23a432a855311c2 0x35ac47a82851166 0x32f454189010d82)) (q (w 0x225c458829d0c6e 0xdc41b782fd05f6 0x348c47e835b1507 0x2324689807b11f2) (w 0x2c4e589850a9743 0xdc41b685ab1756 0x35de3a8835e9ad7 0x225c60882850f22)))))) (q (q (q (q (q (w 0x196c474855b0c6a 0x23d46b588ed1696 0x198419986590d96 0x29145d089010c8e) (w 0x23e469188fd1506 0x29164648d1300f6 0x2e8647486351821 0x19846b588ed1696)) (q (w 0x238c4744d7991fa 0x35e46b88d7b9696 0x344c03d88f91506 0x25cc3c583330c8e) (w 0x291424989c70fce 0x232469188fd0cc2 0x19746b188ec9ae3 0x35c447a86cb162e))) (q (q (w 0x19844e387e90f2e 0x348c47e8a830c8e 0x2324689807b11f2 0x2402522ca450926) (w 0x2a0c5228d6386b6 0x348c47e8d131192 0x2c3a03dc07b11f2 0xdc41b685ab1626)) (q (w 0x1b2c32c4a458cc2 0x2c4e2a986549507 0x56c203846d09b5 0x1f7c1b285e90cfa) (w 0x1e2c3c787510f66 0x18d42c18c110f22 0x1952691c8fd11d2 0x120421c4d718d96)))) (q (q (q (w 0x35fe24289e69afb 0x360622580510899 0x11941cc8d570025 0x38c2128d81089e) (w 0xada6c1c07b11e2 0xe642284d858e62 0x36262128d809b0f 0x35aa6c5c5351ad5)) (q (w 0xffc2ea4d8d8666 0x35c4291851f03b6 0x148c0278b5908a2 0x13c22745d5873a) (w 0x149c2a98d2296b3 0x197c19382890caa 0x23d435786b50ffe 0x4c20885cb0826))) (q (q (w 0x1374270848b0912 0x3c478811f02d6 0x13726c7c6c11ada 0x11a423086b30296) (w 0xd4a0a5c6c11b1e 0x11a435786b30b9a 0x3c6b6814b0242 0x30320a5c6c100f6)) (q (w 0x3036067864d02b6 0x1ffc19881610289 0x1bfc60684e30832 0x122406784470ef6) (w 0x12dc47988430236 0x23c41b6849308ca 0x1934007810906de 0x1ec464814b0d82))))) (q (q (q (q (w 0x34520a2cd8311ca 0x3324691414b8c6e 0x225c3c48285131e 0x2d2c293855b1af2) (w 0x52c45882fb0cb6 0x23f447a86610666 0x240432686c70d96 0x332631c8d5e981b)) (q (w 0x156c2a9889711d2 0xa741b8836b0caa 0x357e32c82fb1162 0x23826b6c16b09b9) (w 0x23240a28c0d1abe 0xb4a0a2cd8311ca 0x3042606c29d0666 0x14cc6c64c118f1e))) (q (q (w 0x240447e88f50cc2 0x357e36086c70d96 0x19526c6c2c109fd 0xbf432c4d8f8aba) (w 0x331427b86549b23 0x357c4818d93930a 0x3656241864d11da 0x33142c985990715)) (q (w 0x19526cbc483130a 0x365c6ca4d998ac6 0x23b43268d5f000e 0xfcc20b80129b2b) (w 0x365e26e84e308ca 0x3c69580db02b1 0x47c25a80950612 0x120424280130236)))) (q (q (q (w 0x366e00788f108c2 0x23d448085331489 0x13746cb8493096e 0x367632688f102de) (w 0x8ac1878309197d 0x11941f981210986 0x3c26e84e31b2e 0x10742e38900861f)) (q (w 0x136411283090fda 0xf041dd84650232 0x21a4695817502f2 0x366c6ce830f1086) (w 0x23c46af8d9511fa 0x2394476864d001e 0xc3e24f8a448233 0x29163578c950d65))) (q (q (w 0x32563ce873d13ad 0x16ac6c585150c2e 0xccc0e1837106da 0x4644704515912e) (w 0x5144648d8300f6 0xa7431b82b88233 0x32fe0c687d4828b 0x1a341624d83856e)) (q (w 0x365621a84390c56 0x23e26cbc42513e1 0x188c34a4d2d9a5a 0x1194258811a9b37) (w 0x2eac30486508237 0x23926cec6410666 0x11942338d811a5a 0x332e0718cca9b3f))))))))) (q (q (q (q (q (q (q (q (w 0x10ca6d0c29d0571 0x114408d8da3890a 0x12407f411b884a 0x34ac22988e50236) (w 0x367c4708ccb001e 0x1ee08c88f900f6 0x34f208cc4651441 0x279c472411b8026)) (q (w 0x1f1c328446588a6 0x2f2665ca0f1443 0x34ae06c82ab085a 0x10ca69ec4af09b1) (w 0x4c69d4d9f8852 0x1044478811a9a77 0x34ea6d2c3d50237 0x2d0c6974d3b91e2))) (q (q (w 0x332a6d3c4751a76 0xe5c2254ccb861a 0x239423a84251a76 0x2ff447688e108a6) (w 0x151432084c91996 0x299a665c8e9112e 0x23f448087c90cc2 0x369c36486c30ca2)) (q (w 0xc3423686411996 0x120447488970a8a 0xe2a533cd311192 0x2bfc240810700ce) (w 0x238422988e505ee 0x369e50288429997 0x150c0ba816f1042 0x23a45338ccb11c2)))) (q (q (q (w 0x34c418688c90c82 0x299e0718d86861b 0x34ec1c48369095a 0x11d42408aff1a56) (w 0x2384665c45311ca 0xc3603d8d31061a 0x1192695c24f0b49 0x332c2324d878906)) (q (w 0x190403d8d1911d2 0x23244708d8711fa 0x34ea186c30d11ea 0xd7a232c4a7095a) (w 0x19cc2354ccb8666 0xfd435a4d878952 0x12ac69d4da987e6 0x36041ba4dab896a))) (q (q (w 0x23945bc896d01b2 0x10bc1c488e108a6 0x63448087d50966 0x25cc39f82b70cc2) (w 0x19443e887c90e62 0xa741b8836f10d2 0x120423a8d3b0c66 0x120c47e8d1911d2)) (q (w 0x2c8268ccd1b0c82 0x23b44728397084a 0x34ec470853708a6 0x350a68dc48108ea) (w 0x369a6a1c37106de 0x350c48086c3143e 0x208468c88f51a36 0x1904241848511fa))))) (q (q (q (q (w 0x23d268dc633053a 0x346c23a8da51a32 0x293268cc8b11a62 0x2792526c0cf14a6) (w 0x1a424f2c6330c82 0xf4c1eb84310c46 0x23241868d1894a7 0x1e2c2938d78861b)) (q (w 0xd8c17d8749134e 0x191c0a582891162 0x23f447a87ff0666 0x1b2c0ad81791202) (w 0x136426d86c10d8e 0x35344584d198902 0x34c60b784c29a37 0x35ec4768d5f11c1))) (q (q (w 0x19846b787e712e6 0x23d4323849311fa 0x240468c8d4d0d96 0x353436382fb06b6) (w 0x52e323814a9a87 0x1b2c48088fd11ea 0x130a6bcc6c10d8e 0x32f46ba88fd1aaa)) (q (w 0x22c46bc84e302de 0xedc68c84811a86 0xc3447c88c90776 0x34663258bfc997b) (w 0xbec458829d1991 0x23b42a988e111d2 0x23241b8836b1a32 0x149c507830d11f2)))) (q (q (q (w 0x346617e88969993 0xc3447c86591992 0x332618688f90caa 0x350e186865511f1) (w 0x23245798a1f1085 0x2ff43ce873d1162 0xd6c17d864b0386 0xc3447c8d430a4e)) (q (w 0x24041ad8d191192 0x23e25fec30d11f2 0x2ff428a830d05fa 0x179a28ac8c90c96) (w 0x19625fec289081e 0x145618688f90a2a 0x23a444b8a811a35 0x23b42a9855b11c2))) (q (q (w 0x33243c48d430a2a 0xc3447c837106d6 0x240452688428a2b 0xdbc1b684a90956) (w 0x35c447c4cc98926 0x28445404d19861a 0x238447488971aca 0x22c468c855d0ac6)) (q (w 0x23b41b8836b05f6 0x23e428a88f51902 0x23e432c88c9061a 0x36ac4214515861a) (w 0x1fb623288e50fda 0x225a508c24d0b49 0x35ac6c58527133a 0x267647e866111ea)))))) (q (q (q (q (q (w 0x156c44b82851a45 0x23b44d385270aa6 0x198419987ed133a 0x23f447a88b10c8e) (w 0x1b1c3658d791202 0x232465e85150d82 0x360228ac30d11f2 0x11d44be47ed8856)) (q (w 0x6e429288ec9503 0x1c5c50781f31aca 0x16c1d987610eb6 0x23843ff854d050e) (w 0x104c1fa83f111ea 0xdb45408d3b0236 0x145420388c906d6 0x23b458e8ba0997b))) (q (q (w 0x283c0f98d650372 0x1d743ad87170f16 0xa1c02d83b30ec2 0x23d447087ff0a9a) (w 0x34ec08d841307e2 0x19ec203836b06da 0x189c23a846a9a33 0x346403d8cbd0c42)) (q (w 0x232418688f90a2a 0x149431088fe80f7 0x35940dc88ed163a 0x1d6c38b8a0f03e6) (w 0xa1c02d83b30ec2 0xfc447a88e10ffe 0x34ec08d841307ea 0x1b1c203836b06da)))) (q (q (q (w 0x17c40bc841c850f 0xa1c1e0866f0d22 0x1954293848309ba 0x23f436385151192) (w 0x1ee18688f900f6 0x240442183411a21 0x34ec32684a90956 0x1ec23283f311ca)) (q (w 0x22c203dc5151192 0x196432682f91992 0xa1e23284cb11ca 0x23e4235c6cb1b31) (w 0x11dc47f45f1861a 0x29144808d1511fa 0x23b432588f50782 0x187a3b0c8e90c72))) (q (q (w 0x1d8432f866f1822 0x23b4474864b0c72 0x1954293855b0ac2 0xdbc17c88b1053a) (w 0xa1c2f888f506e2 0x232418688f90a2a 0x23e432c807b112e 0x156c32d461f861a)) (q (w 0x267417c88ed0ec3 0x240468688b10c8e 0x1b1c26884d71af2 0x17c430f899d8d82) (w 0xc3447c88c9050e 0xa1e03d88970a2a 0x46c1f9899d1b21 0x23e446482871a76))))) (q (q (q (q (w 0x1ec44b8515061a 0xc346c888f880f7 0xa1e1ea8a528237 0xa1c2f8cba111f9) (w 0x283c6b288ed19f6 0xecc3ae875b0f16 0x46c44b854d00b6 0x23e4464836b06da)) (q (w 0xf5c1e98407061a 0x1ffc20b88f511c2 0x46e28a807b0832 0x33ec474853f1a45) (w 0x19841448d5f11da 0x240447e8d0d0c8e 0x1b0436384d70996 0x238447a87ff0236))) (q (q (w 0xf4c20b83d70832 0x232428a807b07aa 0xada03dc30d11f2 0x179a08dc1950c72) (w 0x158457b430d850a 0x132e06f8a3886d7 0x15a226bc5c90bf9 0x19c1b4451583ce)) (q (w 0xe84225456980c2 0x1d6e06282d48c3f 0x1d7617481b903e5 0x28e2464c42b0899) (w 0x119403d899d81ca 0x2e86240843094a7 0x294e5298c11884a 0x10b417281d5199d)))) (q (q (q (w 0x1ec0728569055e 0x1ec17a8d2c8ad3 0x34ba65eca5311ca 0x196c47c4a5394a6) (w 0x334a65eccbd14a6 0xc3c6b14cc981c2 0x332459a80dd1086 0x23943248cc111fa)) (q (w 0x21a421a862b084a 0x2cd629388ed00f6 0x23d2669c1750201 0x15742b08b4b166a) (w 0xfe469d4b35997a 0x10c4227844d08ba 0x304607284251822 0x2cd4529ca5311f1))) (q (q (w 0x2cd417a8a52966b 0x1b244ed4a5380f6 0x16ee12c85ba966b 0x17c43c787df11c5) (w 0x149c48088f50cc2 0x196432d835b0d96 0x23f45298cbd91d2 0x294e03d82f51982)) (q (w 0xb8a686c28303e9 0x114c47c4d118c56 0x30444724a5394a6 0x294e03d88e114a6) (w 0x262a608c4830861 0x34662418d158d7a 0x1aa68dc02b0205 0x40c08081790ad2))))))) (q (q (q (q (q (q (w 0x1ec52980e51a36 0x11c0248cda8ad3 0x3942b4810319b7 0xa0c3ed456980f6) (w 0x15a62b48d2e9a47 0x23a43e4878b1a39 0x119431d83830ca2 0x11965bc844d1202)) (q (w 0x114c2a788e5085a 0xac07c836911c2 0x18cc178889714a6 0x1ec2b482ed1162) (w 0x1ffc31d8d2286d3 0x2de40ad81791202 0x2394072842501fe 0xbc444b84530a9e))) (q (q (w 0x15a417688b10c66 0xda6470836900f6 0x153c472842508c9 0xda407088e108a6) (w 0xbc445888970c66 0x294c03d856905da 0x355c22e8d3a86d3 0x113422783f913ce)) (q (w 0x119603d80e5084a 0xe2457a87e30be1 0x21a406e886b1086 0x239466088fd14a6) (w 0x240432d852708ca 0x196436588f506b6 0xda447c807b05ea 0x330465e88fc8ad3)))) (q (q (q (w 0x1ec1b488f905ea 0x1f8e0b781008be3 0x2d2c476830f1086 0x23d432285690be2) (w 0xd6c36585271202 0x119447286590cb6 0x23e417a8cc111fa 0xb1a187c07b06d2)) (q (w 0x12bc3574369834e 0x15a62598c4e88cb 0x17c61b8836d1809 0xba23ffc2470361) (w 0x69c5374843869e 0x104464f48e185d6 0x2f92472c6c3076e 0xe7464d48e98692))) (q (q (w 0xed2476c451089a 0x6c247ac3cd08b2 0x13f412288fd8062 0x1a4431084ff1203) (w 0x294e362859313b6 0x2f96306860705a5 0x47a602c4290dbd 0x1af45934c4f8612)) (q (w 0x152449c4c9b8c46 0x27ec5634c9f8a6e 0x34761818232997b 0x34b634a8691049a) (w 0x323e4a1800d191d 0x19fc01186dd11e9 0x23d615b86810572 0x32d240cc8190571))))) (q (q (q (q (w 0x313c0a94cb58856 0x34ee07284509a5f 0x1c140688c010339 0x350e390871d0db6) (w 0x174a6aac23b0d0d 0xada6afc26d0806 0x35564b989f51aaa 0xa14288879317d5)) (q (w 0x157443c8883071e 0x60c0bf85270aa6 0x5f40c082b69ac7 0x35ae06f81009acb) (w 0xd9402a815b01fd 0x25c4561874703da 0xa144eb83330e72 0xbf417a885b10c6))) (q (q (w 0x7b60be818102fe 0x216a6bac75106cd 0xa2414287f500d2 0x21d45a588789af3) (w 0x1f843f788e31756 0x5bc41c8d750672 0x40c0808d7902b6 0x222c447866103da)) (q (w 0x1b2c36386c11106 0x275c1998a4083db 0x1b04447818102fe 0x58403187f49aeb) (w 0x21c441c87651736 0x218c07280dd01ae 0x114360888f1aea 0x21c407288629aeb)))) (q (q (q (w 0x362e363888a9af7 0x1b2c4414d759aea 0x35926bacd751af2 0xbec42f4d658c6e) (w 0x5bc44581071aca 0xb5439a89f50d8e 0x37c43188710c9a 0x3140c0817f01ba)) (q (w 0x35946c54d799aea 0xcc4167873513ea 0x362e0bf82f510c6 0x5fc1988a2f059d) (w 0x1b044474a2f82b6 0x3594394898f15ea 0x39443886c71116 0x35d40838a2f10c6))) (q (q (w 0x3146bc88391b16 0xce462f8af4945f 0x1a9c5cd8d7a98bf 0x223c40b87f50512) (w 0x1b040ba81791106 0x6040bf815b0d96 0x222c6bc8839018a 0x217c17d81070d8e)) (q (w 0x7b60f68d75145e 0x1a9e3a3898f16c9 0x3302517c28517d5 0x16ac43c4d7585de) (w 0x35ee17786589af3 0x5fc324838f0a21 0xbbc1ad4d8b8306 0x20e41938b089b33)))))) (q (q (q (q (q (w 0x1e643f58af50d3e 0x60c0bf85ab0a1a 0x302a6d2c6450cc2 0x18d42c18beb1572) (w 0x154c42d8875050a 0x2af255cc5270ab6 0x1e6407287eb1552 0x16ac6d2850d10e2)) (q (w 0x220c55c88790c86 0x269c32c85270d96 0xbbc153818302fe 0x222c6cc888f0cc2) (w 0xdec21a4aa99aea 0x35d6177865a957b 0x21d42c18b1f1815 0x3696229886c963f))) (q (q (w 0x57c5a24da790e2 0x36b622988709b57 0xd826d2cda5110d 0x7645994daf82be) (w 0x106c0bc80aa9667 0x113426481009b63 0xbb407284250866 0x2aa655488871b4e)) (q (w 0x23cc00b800d0ec9 0x1cce39989d69b4f 0x21b26d9c54b145d 0x36de42d8db58a9e) (w 0x28826dcc48313cd 0x15244364a2192e2 0x362e6c5886c9b77 0x33044438db91b59)))) (q (q (q (w 0x36f631582c69b5b 0x21b26d6cdad10d9 0x36ec4414dbf8a86 0x223c3998db29b77) (w 0x5fc36486bd1106 0x12dc50447338302 0x275c562888f1072 0x6040bf870f12e2)) (q (w 0x4c00b87649b83 0xf8422e8dc3801a 0x2b427084e30802 0x1fd40bc841b1b62) (w 0x220c02a82710506 0x37046d98c2517d6 0x216c6da873310fa 0x36b417d82f7110e))) (q (q (w 0x2aa44318db910e2 0x155c6c588788e67 0xc9c563888e9b17 0x143468485a90b56) (w 0x28be517885a9b5b 0x2c7a631cc630a19 0x196c5a58527146a 0x222c35f888305f6)) (q (w 0x21c430786070e66 0x21e4323888f0c9a 0x2c7e55488630c96 0x2ae62ab8ab91105) (w 0x192c43c8b1f0caa 0x1ccc4458aa910c6 0xccc39b869e963f 0x6040bf866113ae))))) (q (q (q (q (w 0x1ccc4458aa910c6 0x37162b0865a9b83 0x220a6e3c2fb06b5 0x196c3658ab91af2) (w 0x371c4478dc10cb2 0xbec58f87331116 0x2c7e507850c9573 0x36926adc2f71ab5)) (q (w 0x14dc4364d799572 0x372621289c09b83 0x23aa6e5cd7910e2 0xbdc44188751afe) (w 0x21b46db85490a86 0x34244b887c70ca2 0x21c46e588390662 0x2aa443186411af2))) (q (q (w 0x222c55c88870c5e 0xfec56a47338e66 0x27d46b24aa98a42 0x220a55cc73310be) (w 0x158c43a8c0b0b06 0x217c31b85270ac2 0x359442f4d098e66 0x149c6c54d798e66)) (q (w 0x152c3284d8b990a 0x372e53a888e9b6f 0x35e265bc5bf196d 0x19626e6c7d10e62) (w 0xbcc32d4dcf85ea 0xf8c12785a29ba3 0x358e6b1886c9ba7 0x19526eac2f51981)))) (q (q (q (w 0x7b432a4dd78d8e 0x376e0f686589bb3 0x358c6ec4ddd85ea 0x376e17e8dda9ac7) (w 0x217c0be81811b09 0x362c6e54ddf8e66 0x1f0c394888312e2 0x216c0c0817f056e)) (q (w 0x1e746ee88631bb6 0x217c31c817d1bbe 0x358c43a4d8b8e66 0x36946ed885b1b16) (w 0x120c6cd87cc9ac7 0x366e1f984e29b17 0x369a6d2c33906c1 0x220a6d3c4a910fa))) (q (q (w 0x166443a8c0b0a7a 0x2f7c1ff8da70b3e 0x160412689fb197a 0x21f40bd89cb1316) (w 0x120c399885f0c66 0xc4615683109397 0x195e35f85570cad 0x156c43a87c310b5)) (q (w 0x217c0c0817f0aa6 0x221c32b88830e66 0x21e4322888f0c7e 0x221c32d8d630c92) (w 0x221c17a8d630c7e 0x358c32688630c7e 0x302e2ab8cb68caf 0x32de1fc81d50741)))))))) (q (q (q (q (q (q (q (w 0x358e33087e10d01 0x1cc43f08a3516e1 0x222c44786371aca 0x195c43886c50d7e) (w 0x218a6b2c73310be 0xe9c17a85110c96 0x2b0c3c781f109ea 0x5fc394872f141e)) (q (w 0x217c31c818302fa 0x21e431c82b70e66 0x15742ab887510da 0x359432c86550a4e) (w 0x1ccc42f817d0302 0x3594235885a9acb 0x1e2c55e84f49acb 0x16ac321850d0f2a))) (q (q (w 0x21d443c888f0c72 0x36442b0855b0d72 0x217c0c1817d02fe 0x149c6b288830e66) (w 0x2af632b8871084a 0x181c0f68dad10c5 0x154c15b8ddd10f2 0x21d44b88a0f0e5e)) (q (w 0x2fac3e1870f1586 0x5fc55e885b050a 0x217c0c1817d0302 0x149c6b288830e66) (w 0x181e6bc888a83db 0x3424517487583da 0x1c4443a872f0f1e 0x149c6b288831572)))) (q (q (q (w 0x7b66ec81ed1116 0xb5243ac87d1b85 0x31407288630c82 0x195c438818102fe) (w 0x223a43ec1ed110e 0x190431d88631396 0x7b444386330ca2 0x1e443e8873310be)) (q (w 0x272e0f688870a92 0x221c319817d056d 0x604399885f03da 0x21b44e58731145f) (w 0xfd42eb486d9106 0x221a2fec5fd0c0a 0x2d024e5c1ed1b6a 0x57c3fa88390836))) (q (q (w 0x21c41b0815b02c6 0x365c40b47f58cae 0x28bc4fa87490fea 0x1fd6436865710e2) (w 0x21d42cc848d0d21 0x21c433684bd0972 0x12c441c48178cae 0x21c440b888f0672)) (q (w 0x28e43fa886d0cae 0xada3fac65710e2 0x18cc0be881793ea 0x1ccc42f81ed110e) (w 0x20e643e87350302 0x105c30247f58fea 0x106c270486d8b32 0x1fd44454a2f82f2))))) (q (q (q (q (w 0x18f46e086508feb 0x1f24399885f0c66 0x7b44438d7913ea 0x36fc2c8488b8fea) (w 0xf3422d84230f46 0x2dc4328867f0f7a 0xc0c0863b0cc2 0x18cc32b821b0306)) (q (w 0x1ca4399885f0bb2 0x1cc43f089f50f92 0x1fd40f688871af2 0x25ec43e8b788007) (w 0xc44784af0b7e 0x195c438888b10f2 0x1fd46bc872912e2 0x60e1ee838a8007))) (q (q (w 0x217c3198dbb0ca1 0x7b444380030e66 0x223c0728b788007 0x21c4320863b10c6) (w 0x86e0f688870cae 0x1fd410d8dcd0005 0xe32b8871084a 0xada10dc8170e69)) (q (w 0x18cc0be81810e52 0x7b4443873310be 0x113465b82e482fb 0x1d942168b25055e) (w 0xbc40818cdb00ce 0x5f44b889d710c6 0x21c40c0817f1072 0x1094438417d8cae)))) (q (q (q (w 0x19c08144238cae 0x21d415781d30772 0x12e425e82e305ce 0x394178844d0d5a) (w 0x195c438817b0846 0x5ee0be888f0006 0x108e00186bd0c0d 0x108c0628a690e51)) (q (w 0x218c320842516f2 0x5fc0be888f02f6 0x221c32b88710302 0x272c42d417b83da) (w 0x1cf443e417d82f6 0x221c31986510fa2 0x5fe399885f03da 0x21c422684cf01fd))) (q (q (w 0x1c5c61280550cae 0x216c00186510fa2 0x7b4443863302f6 0x5f40bf873310be) (w 0x5f632b8871084a 0x220c3978ac31b65 0x18ec44786c30846 0x5ec42d800302fa)) (q (w 0x34aa001c1ed110e 0xbbc5c8417b87c6 0x5fe3618bca82fb 0x31220c0c52b1719) (w 0x190c2f841ed8a56 0xda617b83688847 0x301a22dc47b12f9 0x193446545f18a52)))))) (q (q (q (q (q (w 0x195e0af87e48c0f 0x29ea356c53f1711 0x3c66f47338cda 0x1e8e0b08c4a8ecb) (w 0x1f123f2c3c311c9 0x14c46ce47c58d86 0x205e31987da8feb 0x281241cc63b175d)) (q (w 0x18ec3e9485b8c82 0x217e31a8aac8fa7 0xda2431c2811561 0x14bc63243698556) (w 0x17c632185f090e3 0x294a43ac42918dd 0x151449348798aba 0x190c631487d8a72))) (q (q (w 0x65431c84f49107 0x2d34672488789ca 0x223e6e981389117 0x7ba465c29d1b09) (w 0x14bc614825b0dd2 0x1ba643881c30c96 0x9461380b10db5 0x25c415d84f505aa)) (q (w 0x1c4438789f50f16 0xb3403d829d0c72 0x14bc0ca864b09ca 0xe02012c0030386) (w 0x13cc01083a70796 0x7c4465879109ea 0x18e43908757004a 0x192c0e1852f0a22)))) (q (q (q (w 0x65414e86e909ca 0x9600188710ae6 0x108633584210e81 0xf2c3b387430701) (w 0x108436787548703 0xf2c11c80250702 0x1e4427a84f3074e 0xb3403d86391196)) (q (w 0x7bc438857307d6 0x14bc28881f1006e 0xc272864b0386 0xde35e8a5c804b) (w 0x4e4004816b0241 0x4de5d481b5026e 0x5ae337847f13d5 0x14321c0cd5109e9))) (q (q (w 0x13e41c543a794e2 0x1141bb43eb8062 0x18ac08381011672 0x18fc324893a8843) (w 0x19ae1c7850a88ff 0x24ac62346e989ca 0x166c18d86988e83 0x1d562578a2e8e87)) (q (w 0x1dc23abc2f70589 0x22b2465c0e301b2 0x31ec16a48e58a8a 0xd9a4e5c64d16ce) (w 0xa9416a4a05970a 0x9642de4a538192 0x18ec32088de94d3 0x24b42a1890e94e3))))) (q (q (q (q (w 0x19044674a7b9782 0x173435b4aad8c7e 0x236c32689208b9b 0x29b44714ab1955a) (w 0x2af66cd84dc9573 0x179a592c6b914b9 0x55a5a0c25104b2 0x32441af415786a2)) (q (w 0xccc323829d170b 0x9a41258d1c9713 0x5544ea8133026a 0xb4401d80d2826b) (w 0x2c2c43a426985a6 0x114024845093ab 0x268e4d186509617 0x2425880e911d9))) (q (q (w 0x2c1435140e9802a 0xf2c2c389e0960b 0xf2e00184f509e6 0x2e3633384950d39) (w 0xc24a849b13c1 0x2ebe6bb87e09723 0x2f2e20c84130019 0x19525f5c6bd183d)) (q (w 0xc0864c078d8a 0xcee001833a821b 0x208a597c003165d 0xc53048238006) (w 0x1b3e00186ce94c3 0x1b4a002c0030009 0xc36e46d38006 0x1b5600186d48dbb)))) (q (q (q (w 0x1c8236dc0030db5 0xc57247218006 0x1c8e001872295cb 0x1b6238ec0030e39) (w 0xc37546d98006 0x87e001821e8dd7 0x20624f0c00313c1 0xc47a48198006)) (q (w 0xe0018d4291eb 0x3742560c6131581 0x1c340e64c1f8ac2 0x1b6c390470d8db6) (w 0x1d4e3a98766984b 0x1ea2614c3930a21 0xb923d4c5b90daa 0x156c57b4c4792ee))) (q (q (w 0x245c0ca889c9893 0x318e034820c9897 0x2fe22ebc5d70bfd 0x8fc2ff4bf98372) (w 0x1b6c3834c658492 0x1c2c0e54c6f833a 0x186c28641cb8e3a 0xaee0ca82ba9923)) (q (w 0x32de31d863d127d 0x337e127824d0271 0x2ee05d8467023d 0x47e38f878108e5) (w 0x119e47683a108a1 0xadc15c802318dd 0x884115832088e7 0x75c1ce85228457))))))) (q (q (q (q (q (q (w 0x1e0612a85b88e3f 0x2572637c2ed16d9 0x339619882d3139e 0x7d2684c5510a41) (w 0x8146994d1d832a 0x147a695c57d0af6 0x15ec699c52100a6 0x3941724d438afa)) (q (w 0x35960e18a729aa3 0x288a4bcc66112f1 0x28c43284a238b56 0x7cc02a81069463) (w 0x35e645289430a6a 0x36166c484250c3d 0x27825f1cbe30a25 0x70c0f94d9b8b16))) (q (q (w 0x1c444fa8a6a9b3b 0x18b26d3c1ef032a 0xa9c2be857f084a 0x7d452582b69b5b) (w 0x18e40ca829d1b67 0x36ee0c684fe9b6b 0x36fe2bc857f0d21 0x23f627f88fd09f9)) (q (w 0x37062be8579044e 0x1ed26e1c0e115a9 0x57c3e947b5809e 0x253c318882f1b97) (w 0x138c3aa892b090a 0x5e42fb85f90aa2 0x8b41138295052e 0x41a2fcc52704e2)))) (q (q (q (w 0x82414c8dcd82f2 0x21442fc820b0ab2 0x114c48e84251382 0x17e61168227121a) (w 0x374e1e1843b15a9 0x1f6a6ecc0d90205 0x1f344958bc70a86 0x56c6ec83751596)) (q (w 0x24742128107121a 0x75446b86411ba6 0x22040fd8d2b03f2 0x147c6a1852104e2) (w 0x34ae2be857b0bf2 0x252c4b1862f1345 0x253c364863b0672 0x153c20d8b790bf6))) (q (q (w 0x267448688510926 0x15ec2128dc901ca 0xa5c0ef8ad50af2 0x147c69588a5052a) (w 0x89c2fc85211a86 0x15f41e1822d0af6 0x34ae229890c8bf3 0x17e44a34d43923a)) (q (w 0x374e0fc865a8bf3 0x15f42bd855b0a42 0x106c2fd4ddb8bf2 0xa5414b85570d96) (w 0x15ec11385f91bb6 0x33ba2fcc579045a 0x13fa6edc2a705da 0x8c4116892b138a))))) (q (q (q (q (w 0x2f724e2c57d0af2 0x290a5eec57d0af6 0x290e3e887c70e7a 0x1ada6eeca150899) (w 0x1ada6efc94f097e 0x37862bd857f095e 0x2142222c445059d 0xc9c19883331bbe)) (q (w 0x2bfa6efc57b0afe 0x24741de80670716 0x33a43b143bd9a56 0x84c0d28d431bb2) (w 0x271427583bd05ee 0x39417882e6877b 0xd7c1938ddf11ae 0x14dc4864ce984e2))) (q (q (w 0x1f443a88ce89bbf 0x24dc31e8ddf0ca2 0xef445f86330bf2 0x15fc23243bd9a86) (w 0x2bdc4a344658af6 0x374446b43bd877a 0x374607782e699d3 0x288a4dfc9bf06bd)) (q (w 0xccc6744a238a52 0x378e4d38dc099d3 0x70c0ca86391b4d 0xbec45f4da78a5e) (w 0x378c4958da79b4e 0x9c42fc8937114a 0xa845304de38cb6 0x2a7c46b4de5853e)))) (q (q (q (w 0x275a6f1c3bd1bc6 0x1cf432181c31846 0x379e3e38a0f0fa2 0x124c42883391759) (w 0x37a6212899d1382 0x235c6ce83ab1bcd 0x2434229891d1bd2 0x1f4438b866104e2)) (q (w 0x18bc32887c7131e 0x106c2fd86c91296 0xa5c2bd8579052a 0x229429c822d044e) (w 0xef42fc89370c86 0xba21d5cde3128e 0xd941938817154a 0x2a96077827102b6))) (q (q (w 0x17ea369c6d30de9 0x15e42bd841b0d86 0xa5414b83ab129e 0xeae1168227077a) (w 0x1f6a1dec6310ca1 0x82c104862f15de 0x251c14b894b0c7a 0x89c36085f70d7a)) (q (w 0x17e449b8271045a 0x350a105c3ab0a4e 0xb4237ac20b08ca 0x1743b14c239846) (w 0x373c1a94d43820a 0x251c35886af096e 0x15ec2bf820b0dea 0x369a105c231045a)))))) (q (q (q (q (q (w 0x1bd62fc893704e2 0x229437a82f511ad 0x89c14b855d1256 0x17dc32c83ab045a) (w 0xeac1168227052e 0x288c660894a8deb 0x24ac104864304e2 0x1bd42b189430ac2)) (q (w 0x24dc105894f0756 0x374446b4a238bf2 0xc9c19c833310a2 0x82c4a78a231b4f) (w 0x8261d586f50412 0x252c36384831b7d 0x283c3d885e50b06 0x190c29382710cd6))) (q (q (w 0x158449584e5121a 0x1bd42b189430b56 0x24dc105894f0756 0x82448e46f58bf2) (w 0x1d4466542098dea 0x9c4511c7d10deb 0x22926dfc20b129e 0x1fd40e189430abe)) (q (w 0x1d1c4b8898f13ae 0x27c4417815f06ca 0x18c44a5892b084a 0x36fc328860d0c5e) (w 0x190c1d5852704e2 0x253c19985f9126e 0x20be10489470416 0x20be4178dc910a1)))) (q (q (q (w 0x1f443a8827106bd 0x113c66680fe9b7f 0x3bc55282e90c56 0x36fc193833910a2) (w 0x190c1d585270786 0x8244a385f9126e 0x20bc46b820b129e 0x22fa552c7d10ea2)) (q (w 0x1942666c6331b5a 0x190c1d58527154a 0x82c4a785f9126e 0x251c41788d7199a) (w 0x34ac4a3420b8412 0x82c48e82090757 0x290c39e84448413 0xccc32187d11bce))) (q (q (w 0x3940f2420b8386 0x2472222c1050f6a 0x14c48684531a0a 0x17e411681e303c2) (w 0xc94165482f8412 0x5d440b88bf1b72 0x114c48e844502b6 0x8c411682270a6e)) (q (w 0x17e449b863d04e2 0x20bc0fb81f903f6 0xd4a0fbc90d0412 0x8b42578de1133a) (w 0x2d620fccd250462 0x1c8c3d741fb80a6 0x20be02983a0888b 0x374a521c5af13c1))))) (q (q (q (q (w 0x7dc4a3820903fa 0x251c2fb8a9e83fb 0x784113829703ee 0x17e4104822d03fa) (w 0x8b40fe81e11b9e 0x7dc4a385f90412 0x25c41428a3e83c3 0x7f6330867e83ef)) (q (w 0xb4c104c0b108e5 0x72414e8d650572 0x18dc53a8a9911c6 0x1fbc398873d0cc2) (w 0xccc4bc87e712e6 0x235c0dc8a74852f 0x15f42bd8bdd0a42 0x190c67489788bef))) (q (q (w 0x1f8439e85f7126e 0x198447187d7131e 0x269c45f86c1129e 0x375c4a586cb1286) (w 0x22cc45245f98caa 0x195436589430bf2 0x375c4a589a7117e 0x24ac57b8dc08bf3)) (q (w 0x1e522fcc9a70bf2 0x19aa4eec66113ba 0x198c4f049d993b2 0x13c41d285e2947f) (w 0x1f9c3f5878b0f6e 0x24740dc8da712f2 0x27742f886e916ee 0x33044a586350b06)))) (q (q (q (w 0xd6c4a786430b56 0x24ac486894309ca 0x156c2b08563126e 0xe962fc8527114a) (w 0x27822f1ca831285 0x2c3a552c5870b0a 0x252c33083671392 0xa141ad894f1982)) (q (w 0x2d6649b83a50bc6 0x35bc5eecd770fdd 0x10845cb8762999b 0x220443a8ceb020e) (w 0x22060b78d6a8843 0xa14210815b1409 0x22fc1ad894f0cc2 0x24ac660894b1166))) (q (q (w 0x35e2210c3a50bc6 0x402502c1e70386 0x281446b8ce981ca 0x2c3c0ad87ef0e2e) (w 0x178c14285d916b2 0x17e42a98937074a 0x33044a586610842 0x3612502c35b129e)) (q (w 0x154c1e18a050926 0x350a502c5f90842 0x140c2238389018a 0x7d4335818d0c32) (w 0x1c5c3ba87971016 0x1fbc3f4840f0762 0x2d645878b1102b6 0x19842d586430af2)))))))))) (q (q (w 0x235c2be852715ba 0xa14486838f0676 0x24742fc8553126e 0x253c660894b140a) (w 0x23c42f183a506b6 0x2d662bf84210ade 0x2144682c16f1739 0x235c5ac849f1a57)) (q (w 0x281448e838f0676 0x23c42b78cc11296 0x253c1d285e3050a 0x24342a9893706b6) (w 0x19dc5f90842 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,231980319633811849511895247523618401842687926962634756),(2,1805979735667294212),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(18,59488956659663841706005026728650768388),(19,515044718053547161499015979150),(27,140204713033950),(32,129659876868988179732037639),(55,126035128835749417312296977),(61,1491011),(92,75264413966151874183225470),(93,116010960257179),(116,127008022716563),(121,7896021713497137275014),(134,2150128559605231334346751075393563),(136,8117414171977224282269),(140,140752186507419),(141,1387164214124494889),(143,32039965719552235623956508),(154,4746633559128831132593560606687382),(155,4624934149143260406514033687306397),(162,1387177408398270484),(165,4686036006802551136309),(168,12950091770787864870978),(171,77077212287142677800280218),(181,1153060607526084765),(189,138554573168781),(190,1121500773102297223),(191,140203907580111),(192,13208413748962578186278),(193,125357547167876),(206,10773348923201055662084),(216,810742502202318980),(217,1026919682631073957),(218,1026915284316102788),(219,1026919682362613892),(229,262460819745340580137078677510),(230,10847144907794660253702),(239,819750800968704134),(240,1925297),(241,1035923583082487942),(242,1035927981531652230),(246,13208413752811003355174),(251,170981641928745),(252,17114685655),(253,118211594215559),(254,1711437685778710636),(260,419247151880939452737499316630907215060998),(261,113945944440104513876451369),(269,1400683259343814692),(271,1806001728584532012),(277,103915929854108),(286,15385070972624821321740),(289,8449626707038779580580),(297,14093884496544902029359),(302,128452426897000134244352014),(307,70126220951332925597876358),(308,6288235307460345300722147330867218),(323,140754468610253),(331,314474553264290111768712634421),(344,837769598330101906),(346,169328347742228),(349,93091568209844249846685716),(350,314473646385435442613838397520),(353,103366442524835),(359,1396149973036613654),(363,11437512780696078565398),(364,128150822743997068924469279),(384,15975429841075831193626),(390,13577312605488242360361),(391,67),(392,75564874335441879613825181),(393,8633927506343123763357),(395,9335106447525364908189),(399,628940642055360348704992313486),(413,16712032440),(417,120897230824728158263427102),(427,139650796011678),(429,17114800312),(436,125906229469331),(437,16711983273),(441,887298196832829572),(442,896305396087570564),(443,950348591616016516),(444,124804368744580),(446,107599010100150317097787465),(448,93393799678285097522987044),(453,125358017388676),(463,1802309),(464,126457663250566),(465,126458200121478),(467,7261870196599025378302320429162534),(468,911158025127196106314228301833),(469,16644923479),(474,15053020595190753755202),(476,923326993851793540),(478,1693419988264484965),(479,932334193106534532),(482,119860593524899),(483,38388006967746293204910118),(485,32519705027659348935003224510071125509804759826468),(488,122407650373614628820762655),(501,128106796458149),(503,124825649582289029129879566),(529,13208440776058102145091),(546,1652879341253935148),(548,1135011022027194523),(557,2072795),(561,1148548761762881695),(562,140754603040983),(563,67103316016394208050987140),(565,16712081577),(569,51177630844841241789245522049671249926),(575,136354877857879),(605,9408830389920510238877),(613,14899929247),(619,77380144848956864486310063),(628,15436906723),(650,1117020816129425449),(651,131407277514886),(653,4612194982366664007697),(692,1153061709319905487),(712,13429734148748914294828),(721,1080994217999302828),(722,1135039063399170220),(723,1135037413527748780),(732,13503521126143398363182),(733,13503584177088541343783),(734,13503584176538181550126),(739,77380661380303427791585442),(742,9408965504507206680751),(745,1080995317645164718),(746,9187523510829668032647),(747,5152328797761643523430703074508974),(760,13208440776058035019846),(763,93700422034810523014389813),(764,16712032488),(766,633902075796053850299794063534),(771,1396163716932059167),(783,8486502191235264528518),(811,3209981195945246973981),(821,886400735498763035597200875593),(828,1144052860663316666),(849,1720444884026638398),(850,4685968442362444513312),(851,1445725307562287135),(854,13577366650332836864017),(871,1751936540138848260),(872,27917680672),(873,25994340227052891329839108),(874,1787965337157812228),(875,67102393593621030745907350),(876,1751958533056086060),(877,1823994134176776196),(878,1842008532686258180),(879,945855437886111891),(880,15385147571205036220436),(881,2576158201926000357332444686770198),(882,1116968033195065393),(883,11843318661460032880688),(884,886400735498763035597402202185),(885,1769972931565568044),(886,3318031),(887,3481873),(889,3318037),(890,238052790689840),(891,3252503),(893,3383583),(894,3514655),(895,3547423),(896,3318049),(898,3252517),(901,3252519),(902,252559716987521837668862312452),(905,3449129),(906,990910129414660256),(907,3547433),(908,15237560078127449128986),(909,15385134030717125541914),(910,1783483730447679532),(911,8560329705974398263431),(912,1819512527466643500),(913,1842030525603495980),(914,14499618272979467206722),(915,14942340130748496445506),(917,113812809449629),(918,37783433390979284707196964),(920,3547445),(921,1148555906038276252),(923,3137847),(926,3547447),(927,126035018231867610875183154),(928,1026940575633997924),(929,9445872508950931742893),(930,11843278096073809510408),(936,3547457),(937,12728730841903350251586),(938,1153061708514386065),(939,103366241173673),(940,3318105),(941,11437661434118532382758),(942,6004063715210746853849495322828808),(943,3449161),(944,136904701313193),(945,129202415255684),(946,126458266828947),(947,14610298737421724516418),(948,756685010740740136),(949,1026900988382969956),(950,80273342496840),(951,1134987379439861884),(952,1143994578694602878),(953,3383639),(954,3449175),(956,3514711),(958,1080944183911415920),(959,963850593599782998),(960,13503521126143398363185),(962,819735405523927094),(963,1035908187637710950),(965,3416421),(966,3449189),(967,3481957),(969,2941225),(971,3449191),(972,3481959),(977,175925014814737),(980,2271904729128194831414527776571396),(981,810728206269186100),(986,101166278246535),(987,3481969),(988,657604719426961424),(990,124826092412252981700476978),(991,70730683699002957085638806),(992,4686036006804967432230),(993,4169419053361137000486),(994,140204713058466),(997,3121529),(998,2072786),(1001,38387859407305048609521695),(1002,14020556928097073471604),(1004,72845455256526777146785932),(1005,4464643554372395335712),(1009,12349333654),(1010,9408974517204690960591),(1014,122060489285767),(1018,115466288296764196480933943),(1019,15385052987364913618985),(1023,810740302977540228),(1024,125352446599209),(1035,4464643547771903016992),(1036,51177630859696522260652070948608983044),(1041,51177630859696522260652070950018383878),(1047,126457663250599),(1052,4686017994055791935519),(1057,9408663734191356371094),(1058,711649014467035166),(1069,4464634540572782354461),(1071,114861087508179586827198532),(1073,4612208498112744235040),(1075,1117012568181407864),(1077,887309742778802308),(1078,9445872508951737245872),(1080,13208364209366676987945),(1082,1867923),(1084,76473745654667421699965096),(1086,1035953266741813289),(1088,14429913247),(1089,314470019275912684102266372134),(1091,107598235332395619655786537),(1093,126455112474729),(1095,72544293960510362747142301),(1100,1116993323036344440),(1113,563012082606710825),(1124,122060489285782),(1125,1144032512986611838),(1136,125906363785385),(1137,1711436586065731685),(1138,9371702663459204046949),(1139,38388007003766291043885087),(1140,77078245219249011094184093),(1141,76171218997790647896055964),(1142,8523395679379461947524),(1143,9445818464106941554893),(1145,1148546562806874247),(1146,34714098371530974563728249003163271323870872879110),(1147,9445872513899875238061),(1149,1116972980930379896),(1150,71335183677961894102401192),(1151,77380587633869427754893516),(1152,584377824689863841435209760933),(1153,140754468864228),(1198,175925551685661),(1199,855785096552554646),(1200,846777897163497605),(1201,14093884498194169839678),(1202,14093884498192089145375),(1203,779213455983091866),(1204,13171484235866900856880),(1205,108313439240333),(1206,1148536116574019782),(1207,7261870196598804012851693875413014),(1208,3383607),(1209,3416445),(1210,28318010464902690997973752619012672195767316824068),(1211,1071984270166614182),(1212,115457101809206640602046526),(1213,1153061708313116883),(1214,1802459),(1215,66498963579883554308505740),(1216,1860056471401062422),(1217,2056412),(1218,140754468831452),(1219,11437512784544503603222),(1220,11437373172956055117855),(1221,1153061709319864540),(1222,140202162667679),(1223,3383679),(1224,4686036008453496561695),(1225,83021986971678),(1226,3121521),(1227,981885336094474395),(1228,1148557009912430812),(1229,8744567407048492089396),(1230,14899929271),(1231,101165741293704),(1232,108203214782563847118823494),(1233,1724945185656176744),(1234,3121473),(1235,16712007861),(1236,1153061709319733436),(1237,101712879058984),(1238,10671538312),(1239,5192928280801277920932169986097311),(1240,140204713124072),(1241,1693419988264484963),(1242,2941271),(1243,2548021),(1244,9445881521099398504638),(1245,9408668240539762811030),(1246,9408668240540568117398),(1247,20737146928),(1248,14430126239),(1249,1153061709319864508),(1250,1058473467928977508),(1251,1720444884831944759),(1252,3137857),(1253,255046176679795867854066466838),(1254,309521886412783883548009209894),(1255,2629943),(1256,833251701023899676),(1257,75867068878839691840135330),(1258,101167217844371),(1259,1396185707164614694),(1260,913635416363041401644981608521),(1261,9445872508951536042172),(1262,1616862093603905637),(1263,13171484234767120597040),(1264,262470492037476332793191841836),(1265,103366442524819),(1266,544992733207896084),(1267,1802455),(1268,1724947384947843173),(1269,9445872513898734067869),(1270,139654620700759),(1271,175934678630432),(1272,16980263069),(1273,1053947328648847525),(1274,3416373),(1275,101712006660136),(1276,101716167950390),(1277,9408893424920318804130),(1278,210560637861920),(1279,4279883343371878826016),(1280,3449209),(1281,3088705),(1283,38388006967745192753815583),(1284,140754468716703),(1285,10537320584),(1286,118210788843670),(1287,3383655),(1288,1135039063399170237),(1289,14093884494344268505150),(1290,950360688727212182),(1291,107900983300638041969311782),(1292,1153060607727632589),(1293,140748226535505),(1294,17114833084),(1295,140754602819743),(1296,1400686012485501032),(1297,207266465112112),(1298,1153060609606459549),(1299,1144045712428294318),(1300,38388006967746290587664416),(1301,101166009729078),(1302,1143997327339405366),(1303,140753663410321),(1304,37783433413511580723511388),(1305,37783433390979284707082260),(1306,1761373),(1307,15369650309),(1308,14899929238),(1309,38388006981251041686077478),(1310,136901613240372),(1311,2535605765745535260714062871642156),(1312,20871364656),(1313,18777597050402363529304283675741339692),(1314,77380661420845722727334094),(1315,571987392601571360),(1316,4686036008453496356896),(1317,2531625),(1318,2576158201926000357332444216991775),(1319,12349145111),(1320,2629929),(1321,11437512798288398827539),(1322,13540387581146570522690),(1323,2271904730338006202848682145497134),(1324,544759510679549847462653173906),(1325,1441221702968410143),(1326,1153061709319880926),(1327,38387896201690914952200230),(1328,2150190453584585897409895756611588),(1329,623994323983129723818510745796),(1330,9335106447525834768546),(1331,122060220784775),(1332,13503584176538181550119),(1333,1387172460595945508),(1334,107598936367221066481573924),(1335,101167352160420),(1336,139650191532151),(1337,11437512784544503603238),(1338,1396185707164639270),(1339,76775423450518397562142870),(1340,4503234731298638601069813579309198),(1341,131956697145449),(1342,14020097521899197530204),(1343,626461136084909589234153734276),(1344,219),(1345,16712081592),(1346,8855464076159572877366),(1347,4686035995256873599008),(1348,4279923877417926819872),(1349,4279923877417926787092),(1350,633898146676441616215547707565),(1351,9445818464106941382829),(1352,5192920853161189796119410466488524),(1353,1148555905367113890),(1354,4612235521360849780768),(1355,4612235516959112167456),(1356,14020088513050675388461),(1357,63478344428853673977804476590380793905),(1358,1080989263283986504),(1359,16712007863),(1360,114852565098911131373248581),(1361,846777897297813668),(1362,2292182188181463838263381710028846),(1363,15975411826677053276198),(1364,70126220951341722831732870),(1365,136901480063140),(1366,117659958976631),(1367,1080989261941514281),(1368,136353804632183),(1369,1157562001888608368),(1370,138001327235236),(1371,75566055071195379098968221),(1372,7708197100478817968404084491591716),(1373,101167217918125),(1374,140752254001312),(1375,9335097462319832473764),(1376,1720444882952634419),(1377,3481897),(1378,1396163716931960863),(1379,1153061709319880894),(1380,1720413),(1381,1044961022799282309),(1382,1711436586065690677),(1383,9408965508355497320607),(1384,89464237222577360865640456),(1385,4353710854812477997088),(1386,117661570228358),(1387,117661570228391),(1388,1711436585662906419),(1389,15369732229),(1390,137454121574547),(1391,7748434239113395355795),(1392,9298019301845659697308),(1393,7674566190327676371077),(1394,3189150858733424164177580376726053472253952017),(1395,8117553784115428581533),(1396,1134986279256465449),(1397,1135044007711178792),(1398,140754200363177),(1399,12349145121),(1400,12349259809),(1401,11437512780696078565407),(1402,1720444885033213983),(1403,16712007849),(1404,124258908332187),(1405,314474553079800153585719427120),(1406,4280036468508323995668),(1407,1761476),(1408,1153058409375260853),(1409,107598788793268476805161028),(1410,314470926191642825358326612016),(1411,21476155454),(1412,1121500773102272671),(1413,122060220211335),(1414,9445818464106941358256),(1415,14093884496544566927454),(1416,2576175540341064627155384631164976),(1417,140754200355045),(1418,136905372795064),(1419,136905372786872),(1420,139650795937950),(1421,1044962122512515238),(1422,1121523316177813670),(1423,124825944802264998271008806),(1424,118211594543302),(1425,14698602694),(1426,1148557009912447198),(1427,1153061709118161055),(1428,896317493198864519),(1429,1144046262788087982),(1430,8117414164280978440349),(1431,314470321470415540720478142508),(1432,108203214755541698256355366),(1433,8781695141208258961583),(1434,1139543212245614780),(1435,631420148985217471730276384918),(1436,828761849185173637),(1437,108203399286036679835312198),(1438,140751448309855),(1439,1153054010657857696),(1440,13577312602188096593959),(1441,1153054010188095648),(1442,4464643554372395450400),(1443,576949881706115761722038304918),(1444,1605725),(1445,136904701681848),(1446,126451958226985),(1447,1044962122310688903),(1448,7010483411371250794591),(1449,2576175539736601708340870654853168),(1450,124806919266468),(1451,5030626909475928572693020187893799),(1453,8523224525002509566087),(1454,9372026932528314458153),(1455,8855256897381701705751),(1456,886400735498763035596462563366),(1457,67102393539577835217404049),(1458,1720444884831887391),(1459,13208332683068834390054),(1460,348491517940605776222563223910101816721542),(1461,1135011021691650204),(1462,1031425481885761669),(1463,5192928284428055190603983178080418),(1464,1711437685778710620),(1465,38387564200843728252043295),(1466,228702579720224),(1467,108203214782563847118823462),(1468,140202162667670),(1469,963870386419851397),(1470,828762946816958503),(1471,111225861386506744800010288),(1472,1157547712129974408),(1473,131951059410985),(1474,4353710854812276752406),(1475,141302076735624),(1476,571987392802979862),(1477,631420148985217473379543826582),(1478,14093884494345342246999),(1479,9298239956233342033961),(1480,2576128491667288936085707345477676),(1481,140752253616223),(1482,1071984270167023814),(1483,14093983877),(1484,37783101282031964128673824),(1485,4686035992507624718367),(1486,101167351988383),(1487,14093884498194169970750),(1488,14094540996),(1489,131949516365865),(1490,9297978755151536250903),(1491,14093884498192089202719),(1492,125355601207437),(1493,14093884496544566927422),(1494,14093884496545103724606),(1495,25568985136),(1496,1035926876180766772),(1497,77380661434346623051677854),(1498,8855473082259450224692),(1499,139650191056927),(1500,828761849185247365),(1501,8855464076159304409142),(1502,1144039658134380649),(1503,1026907584580100126),(1504,125352446664809),(1505,1026920778719633462),(1506,9298240002412830990441),(1507,138553766912117),(1508,1153054010657964239),(1509,1053962173599064197),(1510,950367834143244420),(1511,120957151789188),(1512,100066161918015),(1513,125356406153333),(1514,1026919679208005684),(1515,1135032458745421929),(1516,6752265018737953939496),(1517,824257697989820468),(1518,25703202864),(1519,1153061709319749822),(1520,14765670469),(1521,7261652348470038079608838326902822),(1522,1396180210076278806),(1523,175929444081696),(1524,1657386792460812336),(1525,1148557008100057247),(1526,11437512784544503349267),(1527,13909313432329279275016),(1528,1117018059497611305),(1529,77078171589914098054824056),(1530,10921089541962830520356),(1531,1153060607593251003),(1532,886415545467305669203459891301),(1533,125358017388709),(1534,13577312605488242302993),(1535,11437535333329435811878),(1536,93696104699460626541625351),(1537,1144034165945630846),(1538,99516138307731),(1539,139104932995304),(1540,115457101795695840444506143),(1541,1148554810352263394),(1542,11437553347727475515414),(1543,107599010140684363347304516),(1544,16980263108),(1545,208924121661547),(1546,1711437685778686053),(1547,15302434957),(1548,1711436585663029340),(1549,1711436585662906427),(1550,1148557009375576286),(1551,136904567087273),(1552,13134604256868827963428),(1553,7261870196598804012851694345314342),(1554,262463237744553761983627837444),(1555,108203214755541699262603271),(1556,886400735277397600362601693191),(1557,299617157098871729127997325380),(1558,11437841578103627202598),(1559,77380661380308928101482672),(1560,107598678076773038438522948),(1561,9445872497403912167588),(1562,1720444884563615838),(1563,1720444884764835899),(1564,107598678076773038304034867),(1565,14765711556),(1566,14020088513050675290157),(1567,175930383753248),(1568,108312969494662),(1569,175925820129311),(1570,89464347758918367367462917),(1571,71939646596753318401589398),(1572,16711999657),(1573,8412679160296561352741),(1574,14093884494345342009403),(1575,981889732597473426),(1576,62871780364728737918419079),(1577,1148557009375428796),(1578,2271899778577775274351287710793772),(1579,15053047628335000698926),(1580,8892375605650314944687),(1581,981902380337037398),(1582,31434358922440823179313160),(1583,572025877991522335),(1584,6004063715210746853849494853025800),(1585,6789194545579406164113),(1586,8892402627796626940069),(1587,31133566412661804285370376),(1588,15237582629114894598206),(1589,122060219670551),(1590,15302541444),(1591,1031424932129947781),(1592,4686036008453496299552),(1593,140204444623032),(1594,8634103167071704154309),(1595,1053967671761715406),(1596,77380661366798129219485894),(1597,2941239),(1598,163281637867552),(1599,14093884496544365264951),(1600,140754200436967),(1601,140204444623079),(1602,140204444623080),(1603,1148557009912316094),(1604,140753260757118),(1605,1040449725516660871),(1606,108202698242201285109932073),(1607,1080983771162443888),(1608,108203214782563847118413862),(1609,257522660298858163390787092488),(1610,1616862088905768998),(1611,1396198901773951014),(1612,1144052860663341242),(1613,1148557007361917087),(1614,14093884498194169970782),(1615,1080990362527146057),(1616,1153061709319905485),(1617,72845455265533977341075596),(1618,70728949664524332602507421),(1619,1144046262788169902),(1620,631424986680919934991791931550),(1621,130307430326404),(1622,1396172513025081391),(1623,93696104915636158038458375),(1624,7674638256168252850309),(1625,9150566960191495512184),(1626,140202431144134),(1627,139653412757623),(1628,727939573918184966781059522583),(1629,66194592298161547586437254),(1630,633902378470239620021729198242),(1631,14020556928094456152101),(1632,16980582584),(1633,1139548160853377244),(1634,2072772),(1635,9445872513900143747292),(1636,101167352135815),(1637,175930383720496),(1638,4686035996356855128112),(1639,1035946125889290377),(1640,1044961022799061125),(1641,12349317270),(1642,122060220809399),(1643,1724948484660822108),(1644,101165808361605),(1645,968375087236456583),(1646,126458804101254),(1647,1067474069577007261),(1648,101165741252743),(1649,14093884491596093440062),(1650,4353679326864830865430),(1651,1049447026616762533),(1652,118209849516192),(1653,12349341831),(1654,8560320682280388829348),(1655,8412544059460740776068),(1656,8892375604550803300525),(1657,8855193826645483528232),(1658,1121496924476006559),(1659,1062977070912282788),(1660,1153058409979617464),(1661,1121526065091354820),(1662,14093884498192559169598),(1663,14430027926),(1664,1139547611097505976),(1665,13245334269154263154750),(1666,12349530271),(1667,107598678099293235598630948),(1668,8892402627248280846502),(1669,1126026915805282482),(1670,10920940888539705516040),(1671,887312493034512518),(1672,950363987329343638),(1673,1794203),(1674,140204713017564),(1675,140752388325535),(1676,17114833132),(1677,108314244595845),(1678,89464348029142593159110664),(1679,125906699329705),(1680,9445881521099398504670),(1681,36574359997418662120390673),(1682,17114521759),(1683,122060555944017),(1684,544759511306622051278887469189),(1685,129204965793822),(1686,633901773896631326170330546338),(1687,4503234731599910820776388678795406),(1688,9371950412022486253729),(1689,1071984270166999175),(1690,1153061708312993982),(1691,1153061708514320574),(1692,67103094659984316997820566),(1693,122060220711095),(1694,1153061707105099984),(1695,77379443742054581431165078),(1696,1873563973359403112),(1698,9408879933364501004454),(1699,1153061708312854687),(1700,1139548160517439645),(1701,136901815607474),(1702,17181909173),(1703,1153043564290375825),(1704,968375087236792486),(1705,118211594543254),(1706,126035128903311656718057517),(1707,1720525),(1708,4686022498754260090912),(1709,815244451958145169),(1710,15348159470078624301064),(1711,131957436235919),(1712,72845455238512378637287560),(1713,1945624866401976412),(1714,93696104915640006664953897),(1715,4353710854812276621334),(1716,1441185968370745361),(1718,1153043565162782877),(1719,1720444885033271351),(1720,16712081640),(1721,17114800360),(1722,136904768413877),(1723,29058646064),(1725,140754199961781),(1726,1679556),(1727,1761437),(1728,122060220809351),(1729,940927525594490895382987841586),(1731,1148538865957093530),(1732,14899929223),(1733,17181941948),(1734,71335183677961894706487477),(1735,140754200436965),(1736,17181909161),(1737,1153060609539743964),(1738,1157564205609975989),(1739,16980304029),(1740,140204444147893),(1741,20771479616327491572077834781940203566),(1742,89464348038150891925479432),(1743,1802387),(1744,1387172460595945492),(1745,1720477),(1746,175930383532063),(1748,1153061706366836926),(1749,36574359997418663529668637),(1751,175926021447709),(1752,1085464276951482504),(1753,287233523141098282320751001608),(1754,31435797800010367656861704),(1755,13872496543863466237993),(1756,2072791),(1757,1062977070778040357),(1758,116010826244260),(1761,963883583311110295),(1762,136904567095465),(1763,17114800309),(1764,1761439),(1765,38387859407305048609513501),(1766,12349218952),(1767,17181909175),(1770,16980582583),(1771,16980582632),(1772,118209849221256),(1773,1026921332502495364),(1774,8191322743814277611670),(1775,129200737296487),(1778,2150190453584401461496005454520324),(1779,113945944440104512735600681),(1780,115461086711286263396122745)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2739457,get4 s2739457 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2739457 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a4417d84910641 0x253c11882271386 0x15e419d86530afe 0x86c6b242278bf2) (w 0x22fc3258195053a 0x18d417a82fb11ae 0x24dc49582271296 0x158c2ab855d114a)) (q (w 0x253c35883271286 0x15fc2fc833b0ca6 0x46c49542278af6 0x27d46b289370aa6) (w 0xe963a3874912e2 0xa7448e835f0c9a 0x229445f84bf050a 0xbf417d88d706a6))) (q (q (w 0x1ac4193822705ea 0x15ec2bf894f1912 0xcec3298231045a 0xccc64942278bf2) (w 0x178e52881f48843 0x238a14bc643052d 0x2f744bc49c3975e 0x1341d04a058c86)) (q (w 0x65431c821a809b 0x157449b892b1aca 0x191c17e88a50aae 0xa742fc82270666) (w 0xbd446b82fb117e 0xe941af421b8676 0xa7410d8943050a 0x229445f86470666)))) (q (q (q (w 0xbd417e82fb11ae 0x86e2fc833b044e 0xada113c9c51149 0x2c4612433b853e) (w 0x1b643cf43a58046 0x64413d81f48bf3 0xabc0738ade9257 0xcb462640e78852)) (q (w 0x294612c8722938b 0x2b7e38e81c10da9 0xd7a5acc2850bd1 0x199433f4baf850a) (w 0x32263308b0e989b 0x18bc31d89a312c5 0xb4c14d862c9a87 0x15fc2128a39018a))) (q (q (w 0x86c4a386410afa 0x15fe140835e8afb 0x1c826b5c29f0e35 0xeaa6bcc337065a) (w 0x36e448e43ab8436 0x34aa4a5c94b0756 0x19443e3898f15ea 0x251c31d894b0c5e)) (q (w 0xd62695c2ed0436 0x2474072895f0fc6 0x8c411682ed1a56 0x35dc3e842318d36) (w 0x251c31d862f0ca2 0x11b426e495f8436 0x1b344af85dd0cfa 0x25cc33d869b0bb2))))) (q (q (q (q (w 0x263c330869f0f92 0x18ec31786510f8e 0x19f6249821b128e 0x17fc3b1855110e9) (w 0x10c04d841b00c6 0xf0c116857b01fe 0x8b418f81e10af2 0x6c3d4495f82de)) (q (w 0x1d8c15281bb0382 0x35406d82d3059e 0x82c49b895f018a 0x1f4439e869b11e2) (w 0x198434f83ed0926 0x21440b7867d1286 0x1f1c4c78d6f12ca 0x251c31d862f0ca2))) (q (q (w 0x8c446b83330436 0x18404d467d9296 0xf0c1168d5b01fa 0x3f6116831f05ee) (w 0x6e403381a50419 0x35406d82cf0ec6 0x229417b80fd018a 0x2594428816f0cfa)) (q (w 0x1f4439e869b03c2 0x235c6b784930666 0x19443e3898f0462 0x86c4a3863b0c5e) (w 0xccc2be40fd9296 0x3f448e8d6f0926 0x1f1c4c7823111ae 0x18bc32887d10e7a)))) (q (q (q (w 0x252c10d89470c76 0x8b60ad8da481fb 0x2472118c02b020d 0x1f1c4c783ab1bd2) (w 0x22fc31986510cc2 0x86c4a3863b01fa 0x4ac08f43c39296 0x1a7c1b083ed08b2)) (q (w 0x235c1998d6f13ca 0x19fc5b883cd0786 0x25cc4c7894b0cc2 0x1f443e487c70ea2) (w 0x18ec478856f0ca2 0x251c07e88bf0c66 0x7e448e40fd8436 0x3f607e894f0756))) (q (q (w 0x251c2a78543044d 0x3f448685270436 0x251c2a7890c83f3 0x251a113c0fd0436) (w 0xf0e07e821b1bbe 0x214440581611b49 0x250c2ff8dc90836 0x24344b885490e8e)) (q (w 0x15ec1d5891d0bee 0xf0c49b81e10af2 0x3f42938227114a 0x7e445f821b128e) (w 0x24342a4894283c3 0xeac48e84650d86 0x251c07e81e1129e 0xa0c40b40fd8436)))))) (q (q (q (q (q (w 0x7e630a850c83c3 0x1b5210dc5ab161e 0xca438e422781a2 0xd7c0f48a728757) (w 0x9a400286f88787 0xfb41f385e6800b 0x119625b8bea84d3 0x28922b7c6bd17bd)) (q (w 0x1b0c35a45798d92 0x15ee2df84b7069e 0x13722bec2890bd1 0xa8c39045f78d86) (w 0xe540df89e08cfb 0x1be60ee8522872b 0x237200ec01d1889 0x5e43f9476385da))) (q (q (w 0x63c15a47a982de 0x19a63348c089017 0x1a8a428c23903e9 0x63c4ba48a58b66) (w 0x2e5245fc195053a 0x1ada46bc5510b7e 0x2052201c1590806 0xb43ff48f182de)) (q (w 0x6240c382e08fff 0x1ef614f87bc921b 0x247627385bf1a11 0x1dba49bc1c30a25) (w 0x2e2c06b894381c2 0x29bc5b68abb030a 0x23744ad8763054e 0x251e07e88c51262)))) (q (q (q (w 0x13f24a5c62109f9 0x3245f6494f8aa2 0x25d6095836092bf 0x8ca4a7c4e7129d) (w 0x3f43df423381fa 0xc5e07e83168f7f 0x298a189c0fd0625 0x3f45484a2581fa)) (q (w 0x26be07e89ae94c7 0x27ea4f9c0fd13e5 0x3f453249fb81fa 0x29be07e8a7694cb) (w 0x2e2a53bc0fd16dd 0x3f459b4a9181fa 0x3607e800c966f 0x5a009c0fd0025))) (q (q (w 0x3f4479401781fa 0x2dbe07e8c7691e7 0x32925c5c0fd18e9 0x3f46964beb81fa) (w 0x302607e8cbc97db 0x4d25e5c0fd1795 0x3543b740fd81fa 0x311600687aa826b)) (q (w 0x1e1263ac32f0e41 0x1dba63bc00d002e 0x4c3c34ca5802e 0x1aba65ec00d002e) (w 0x157c6764d098c42 0x4c6224ced834e 0x1da2695c017188b 0x13ca696c00d002e))))) (q (q (q (q (w 0xd441194d5b89ca 0x2ece1548bb29aef 0x36c04a8d2f02b1 0x340098ca4812b) (w 0x11cc11b835e994b 0x6141634d2f856e 0x139427a4d858312 0x5e420d8d609b4f)) (q (w 0x357e6af81589ac3 0x1a5c03980750b45 0xd442e645a38272 0x23c60ba88f08b9b) (w 0x26a26d6c069020d 0x8ca4d4c6bd062e 0x6726dfc28b051e 0xd141194dc18e06))) (q (q (w 0xf8c03c43458696 0x67c2bc85a30d2e 0x347c09c82cb0c4a 0xbdc18e89610eae) (w 0x15e614e860680f3 0x1a622d1c3fb0d5d 0x43c07e4757848a 0x258613889ee821f)) (q (w 0xada4a1c94311b9 0x5e43f849ef8332 0x4c6964dd182ea 0x31de0098c769a5b) (w 0x8ca6e9c5af0bcd 0x732088c3170222 0x160427941cd84ae 0x37860ea82e09bbf)))) (q (q (q (w 0x1a7a087c0d5021d 0x540874de38b66 0x37a630a8baa821f 0x37ae25584b51a55) (w 0xd7a6f6c23b056d 0x8ca3c0c69f0f02 0xd7a36bc3450dae 0x164c4a5425384a6)) (q (w 0x2d9a4a5ccc70abe 0x2aa429149b5936a 0x14826f7c55b1553 0x5ec0194df19656) (w 0x22645484df38a0a 0x37d62c188c09523 0x238a6fbc1a3157d 0x36c47d4df9932a))) (q (q (w 0x170c2904dfb81aa 0x37f623c88668b87 0x37fe132826302b1 0x3806209841910cd) (w 0x23a61198a9311d1 0x219a701c41b09c5 0xf5c26f4e05896a 0x1af425b88ff0d22)) (q (w 0x45c65d4e078cda 0x32ee03088fa822f 0x2cea704c6c9198d 0x157c27f4b3b8b56) (w 0x9840ac4e0b8b26 0x383e1448b989c1b 0x267a708c0d50f09 0x2c524cfc06101b6))))))) (q (q (q (q (q (q (w 0x1843b74e138ac6 0xf6c2d24e1580ce 0x386628084ff1c2f 0xf5c2718d3109b1) (w 0x23fc34883b70776 0x386e3a887ba9a63 0x169261ccc3905a5 0x13fc12683db1c26)) (q (w 0x15845aa82cb0a02 0x67c1194e13834e 0x387616282cb0552 0x1eaa6cdc5891b35) (w 0x122400b4e1f81aa 0x18541e54e2188f2 0x17a41f485e48797 0x388e2e886b687d3))) (q (q (w 0x37f2712c5cb006d 0x12cc4334dfd8912 0xd6c4aa4e278952 0x11e47108c449c53) (w 0x94e19b8252988b 0x4d2710c0d50ef9 0xe3c2f8413581b6 0x38b621f8b0e9c57)) (q (w 0x34ba717c5cb15a9 0x3842718c7510e62 0x3543b84e1181b6 0x340c5bb4e3381b6) (w 0x2ca659483749c6b 0x84c71bc25f03c9 0x17e42c84e39842e 0x38ee20888668bf3)))) (q (q (q (w 0xb9271ec41709c5 0x3843b64e3f81ae 0x19344694e4181ae 0x12dc6b64e438c92) (w 0x391608981329adb 0x391e2b1855b1271 0xd7a724c1c91849 0x121c43346e78dce)) (q (w 0xcbc6124e4b88ee 0x2b542924e4d8652 0x31d61948c749c9f 0x338a4d4c48b1351) (w 0x37544694e518672 0x395617e835a9ca7 0x382e0c28e0b1109 0x22fa72bca0f0049))) (q (q (w 0x1c5c72b48bf8326 0x65427987910f12 0x2f7a72bc29d09ca 0x2f7e33686b107fe) (w 0x2ad2411c80b1045 0x19243354ab59752 0x16cc2d883ca8cd7 0xf2e33486a30d42)) (q (w 0x24ba2d9c0cf10a9 0x14fc4a84ba98a8e 0x13c2914e59925e 0x39765d1889a9cb7) (w 0x148a472c8e51265 0x6544974e5f9be2 0x34009876c9cc3 0x12d469f4e63802e))))) (q (q (q (q (w 0xc4618882329a7f 0x2b026adc52f1ab5 0xccc52383611392 0x1a741968b2e9583) (w 0xd246bb469d8d42 0x2cbe06e80fe8693 0x4c267bc55119ed 0x174c563424f849e)) (q (w 0x25a64b48d068ba7 0x2b1e17a80dd0209 0xd7a5cec2f51739 0xc42683c7f70e92) (w 0xc4634b85a1068a 0xada1aac22506a9 0x2c9c41f48bf917e 0x23fa6bbc3270662))) (q (q (w 0x5d42714e6587ae 0x174e5ef85d29ccf 0x1a42190c3030641 0x1d5c55f46919cca) (w 0x276449a45a18b42 0x1d5e2b9857517d2 0x138c27084871bd5 0x290a4ecc16f0d8e)) (q (w 0x357c5674a438b5a 0xada55fc34f01ba 0x172c4bd4acf831e 0x2fa602b81f297bf) (w 0xa7419989bf0571 0x39961cd85229abf 0x393a734c05d11f5 0x24e04b809304da)))) (q (q (q (w 0x384204bc2a718dd 0x1af42b44c6f81ba 0x221e29788868ad3 0x2e320abc4c102ad) (w 0x1b0c3aa4b8d8c8a 0x21b6364886c8eab 0x3272529c64d14a5 0x18bc53e4e118c76)) (q (w 0x257e326895e94fb 0x30326b0c0691ac1 0x62c7054c0d8c8e 0x36863198da09c17) (w 0x1ba26dbc62f1b6d 0x14c45bf46e98c92 0x367629c8d9c9c9f 0x35924bcc64312f1))) (q (q (w 0x192c49b4d658c96 0x39ae31b8a98926f 0x23a24f7c63913dd 0x5d403c43138626) (w 0x23a631b868680f3 0x384a08bc00f022d 0xb0c70e4e1385f2 0x355631b8d548587)) (q (w 0x2525d9c2a71765 0x15c46cd4095801e 0x2a962b88aa49b37 0x24a521c5731485) (w 0x3614537409384ca 0x3f60b380fc9c3b 0x395a10dc6430435 0x14a44b44e578a5e)))))) (q (q (q (q (q (w 0x960ca802492d3 0x2b921b6c36d0729 0x190c34e439582ba 0xe32680028d3b) (w 0x10ca47ac63711e9 0x12441628ae58c56 0x14b43744491863a 0x1e624580788dd3)) (q (w 0x395a04ac3c10129 0xc5c1884e578c72 0xc5e0ad8b928623 0x220c3f7861b154d) (w 0x24e2553c5ab19c6 0x34b25c9c54d0a76 0x127c7284e6d8826 0x1cde4c487371ca3))) (q (q (w 0x92737c9b71ac9 0x1cda738ca0f1586 0x189417447378666 0x38162558e049ce7) (w 0x1b5e1a28b630dad 0x2d8e1688c7b0a21 0x16f273ac53503dd 0xd447114445888a)) (q (w 0x2aec54845bd8982 0x222417682a7012e 0x388e03180fe9523 0x30cc3388249026d) (w 0x122c4f5816b0d32 0x2ad46a44137863a 0xc74245888f0272 0xc7a09bc1370d92)))) (q (q (q (w 0x381459f416b9c1a 0x3812243c4871c96 0x121c27184dd082e 0x2a94278448782de) (w 0x1cf43cc8c228917 0x2eaa278c77b0eee 0x1b14640469983f2 0xb0e53282c28eef)) (q (w 0x21f444f852b1141 0x2e8c6798e5c8ef7 0x11dc25584dc90fb 0x18a631482e2911f) (w 0x2406273890119ed 0x27ae5328bf70465 0x2a962a1852b1211 0x2a944838537124d))) (q (q (w 0x87610e8472954b 0x303255ac0db1c3d 0x14c44844bf7818a 0x151c45c4c23921e) (w 0x240459a4c339126 0x136a480c5510b26 0x12346964b358826 0x10a44f84cf388f6)) (q (w 0x19b447b898a9c1b 0x6240c382e491ef 0x39760ec82329c3f 0x12d473bc09102b1) (w 0x8ec11b85e89cf3 0x87e10f83429cf7 0x14921a1c2610465 0x2b2a653cca707e2))))) (q (q (q (q (w 0xe2a73ec4e70352 0xa7c15c4e7f87a6 0xaee31c82ba9d03 0x3a0e55e82871a55) (w 0x32e66068cb914e9 0xfc420e8bcb0715 0x5c1b94e8587a6 0xe0c743c3c50026)) (q (w 0xddc21b4e898712 0x4c0068b8b002e 0x63c0014b8b878a 0x15044834003832a) (w 0xa557caaf121e 0xe166807b053a 0x3a2e23d848d1a55 0x34414282790e19))) (q (q (w 0x1d446068ccb14ea 0x1c2c65c4e8d8e7a 0x1bc4061470b8e3a 0x136a65cc30f0d9e) (w 0x2f2c5c58ae30802 0x10e41c2802f0712 0x136a747c433084e 0x2cbc4bf4e9187fe)) (q (w 0x1fe2597c02f0056 0x1b6a749c2850512 0x28542194e95817e 0x32ea74bc1d50906) (w 0x3a6607f8cbb80ce 0x368415b80231d19 0x324398829d0c66 0x3002746c73d181a)))) (q (q (q (w 0xdcc6084c0181a2 0x3400b83c506ee 0x2af422d84170026 0x3a6e364848309c6) (w 0x1fda5f0cbe10fed 0x1c8c62b439f873e 0x292e52582b498af 0x46a4dfc9bf0235)) (q (w 0x18ac1704e9d853a 0xf14213862c9d3f 0x1802750c1890316 0x166e1f9859b0482) (w 0x3a8e110822506a5 0xd46336835117d9 0x1c5c398801d0575 0x65472b8d5b0f22))) (q (q (w 0x70c14e86390a5e 0x2d9c3c98ad0803b 0x252c3378e888577 0x302c43d4793998e) (w 0xf6c21c494b8316 0x19b44c588ff1817 0x186c6ef8cc291ff 0x120c5f0811b0c46)) (q (w 0x29724c5c1950f16 0x166e2e28c090b36 0x262a5f0c4a91a41 0x35a24c5c63913ea) (w 0x56c42a880f0672 0x377e74d848702f2 0x2452752c1791d35 0x70c5b34ea788a6)))))))) (q (q (q (q (q (q (q (w 0x21743e288ac96cf 0x1f140bf8ea09d53 0x25c461c4ea18906 0xd743a887470f22) (w 0x18c414180cf0662 0x24cc472881310b2 0xdec1ed85811d42 0x56c0bc816f0c46)) (q (w 0x3a6c2198cc5130a 0x3aa43c8c63f0906 0x30e601882c691cb 0x237c754c2ed1bb6) (w 0x188c31583db1d42 0x120c2198cc5130a 0x376c61c8cc49d43 0x2d5a61cc2a705da))) (q (q (w 0x2d5e06782cf0372 0xfe45ab8ea911b5 0x10442e4897109b2 0xce46ef88670e8e) (w 0x189c213859912b2 0x1f1466288550c56 0x22a42438433130a 0x120c3a1888913d6)) (q (w 0x16645fd82c6890f 0x1f344c28cc50c56 0xdfc27a45c98906 0x8ca27ac547032e) (w 0x19c46fb8dbf09ae 0x135e2af85930c42 0x116c4c285991715 0x398c65089148b33)))) (q (q (q (w 0x1662338c45308b6 0x5fc7534b578906 0x2ee41c54b8b8906 0x10cc17b8cc50c56) (w 0x135c3c94bb98906 0xfd44bd843289af 0x14923c9c4b309b2 0x173c0ed8ddb8736)) (q (w 0x308e64f8c2283b7 0x276c43c86211b19 0x15742c98cc71a02 0x276e31187cc90f3) (w 0x395c4568a4d1079 0x1e6416c4a4d8c9a 0x20fc46381c316ce 0x29361c78a4d1126))) (q (q (w 0x293444d801d1169 0x327e1418656949b 0x22ec42688091056 0x6c2498a4d1142) (w 0x15a42c08cab09b2 0x2614662841f0822 0x5e40ba87cd0b32 0x1ddc2418e9b02de)) (q (w 0x2edc1418b74949b 0x21043fe898b0f8a 0x5bc0bc889510ca 0x219674d8dcf02b6) (w 0x212c4038c9f1051 0x5bc0bc817511a2 0x353445c8e9b1b9e 0x276c3484cc7913e))))) (q (q (q (q (w 0x15746eb46918906 0x36362418d929a03 0x24226c9c3c506ed 0x2e4e5c9890f0a6a) (w 0x229c44d85331141 0x1cc474e4ddf9726 0x12cc7124df78f3a 0x1d0e3a189ea9c4b)) (q (w 0x9a4f5ce6f1d39 0x343272bc221051a 0x2440134d0d80b6 0x356c0f481ec804f) (w 0xa3411941ed8c62 0x393c2d581ec851b 0x1f1c50787c90f16 0x87a0f6c7cf0f6e))) (q (q (w 0x374537421f84b6 0x23c72b425b85da 0x356e13d836694df 0x1db272bc6270a05) (w 0x4ac4f24ea980c6 0x3ab62d58b8c9d57 0x1c2a757c0231971 0x40a12cc6a304b2)) (q (w 0x1ee2385c43910d6 0x440c2818718c6 0x89a3dcc0150016 0xca437542278192) (w 0x22d403c882498c7 0x23642a488cc9d63 0x3ad62a188289d67 0x3ade41285491061)))) (q (q (q (w 0x3ae649f85371229 0x3aee45d85371169 0x18c43c8820b0ca1 0x226c4838909119a) (w 0x1dec31f86c908a6 0x1b2456088e48ef7 0x210431888388f23 0x6e43c88ea111a2)) (q (w 0x17cc261840104de 0x1f1421383570bd6 0x10ec219816f130a 0x1b243a1849302b6) (w 0x114c45a426f8906 0x1b24241898486af 0x114c46645eb8b26 0x1d0e2f5877a8be7))) (q (q (w 0x26123bdc5931309 0xb1c66285c909f6 0xa9c364848305da 0x1e46229889a8b93) (w 0x348c3fd898b100d 0x2f4c32887c90f22 0x3a6c0bc815b0c7e 0x222c36484830ef6)) (q (w 0x240c2e4c7430b92 0x5bc5b988468e87 0x1e4c55e891502b6 0x10cc66284271d12) (w 0x226c48782850906 0x1d0e2e4874308a6 0x14345c689c506d9 0x263c2c385850be2)))))) (q (q (q (q (q (w 0x19443e381ed141e 0x245431884e50b56 0x226c487890b120e 0x172443e863f08a6) (w 0x30420f6c7430d7a 0x12ac74484fd0c4e 0x101c0b784db096a 0x393c18688470b02)) (q (w 0x1f3c4c787b71ca2 0x16ac14284830f8e 0x263c716850a86db 0x182c30485ab141e) (w 0xd9c0ad8cea8b0b 0x160434b84ff0582 0x16143a387b11c9e 0x189c21483890eda))) (q (q (w 0x22d42198cc50c46 0x18fc1b686510c66 0x243c48a82850906 0x1af40f684531136) (w 0x17242b5887d0e86 0x114c48441ed8c9e 0x23fa0f6c1ed0583 0x326a1b6c4830d7a)) (q (w 0x12ea1a8c6bd06a2 0x3b417444bb884e 0x233471588d881db 0x1b6c1138cae8b0b) (w 0x17261948c750e3a 0x214c42c8e2b108d 0x1b245c586708e87 0x26043a38da48ce3)))) (q (q (q (w 0x19c4423849f019e 0x114c74d815b02de 0x1104671890e91cb 0x1f1c39e898f181a) (w 0x18fc31986510fa2 0x2602560c33308a6 0x338a5b9c49f019e 0x263c48785f1087e)) (q (w 0x194421fc7c7141e 0xccc229863f0c62 0x23941b68915120e 0x8b474d48e588a6) (w 0x18c432887d10ea2 0x114c423863f120e 0x2e2e3388e9b02de 0x2e2c608c36d1d4d))) (q (q (w 0x37417881009937 0x1a6c3a1858502de 0x19443e38a0f0672 0x10fa2c2c6310c7e) (w 0x18c42c2865108a6 0x114c483443f8c7e 0x2e2c64d843f0b0b 0x10fe55281ed11ca)) (q (w 0x382c24184d71c11 0x102c1e844d78bb2 0x116c7448cc487a3 0x120c35e87930e87) (w 0x239621f8ea70f27 0x211a26bc6c909ad 0x39441788d239a0a 0x114c560890f119a))))) (q (q (q (q (w 0x19443e3898f11ca 0x10fc26b86330c7e 0x135c61148e583da 0x2b066f4866a89af) (w 0x69c21982f71b79 0x263c5604de9916a 0x37a2560c5ab141e 0x120c26b88e508a6)) (q (w 0x8720f6c1ed087e 0x19c41b6421d853e 0x7b60f682c0887f 0x135e28f8ad70a41) (w 0x19c6662837b0fed 0x239644d8907116a 0x239256bc33706bd 0x18fc32887c908a6))) (q (q (w 0x1a6c21f48e597a6 0x110461b8258887f 0x303453a833313de 0x242c45a8915053a) (w 0x141c21f8453120e 0x1cc44c781e703da 0x19443e887c70e7a 0x9664728bd30c7e)) (q (w 0x41c6d781751049 0x1d4442380670672 0x3a5c3e880dd1c82 0x233448a82f10ca2) (w 0x2f4c31f843f08a6 0x96612c88e503da 0x99a21fcb4f01fd 0x2c00383f904de)))) (q (q (q (w 0x330c2088cab09b2 0x7b43648e9b16ae 0x189c3118cc51872 0x9be12c84830866) (w 0x288c32844419822 0x241c4878631050a 0x18fc22084531136 0x96461c85f304de)) (q (w 0x3b60ee80ec84df 0x216c675816f108d 0x18c466283850772 0x21bc75882f71772) (w 0xacc2298875120e 0x2c12220c26f04b2 0x127c144840f0b52 0x21043fe85250672))) (q (q (w 0x5e446688d900a2 0x33ac664810302de 0xe141dc81d100c2 0x3614161862b0c4e) (w 0x10cc5dc8875198a 0x9640f6848305ee 0x110464d8b8b04de 0x147c1fc84d883a3)) (q (w 0x166431385c10822 0x7b436484830f9a 0x7460e88a7b0a4e 0xb2212cc0b11971) (w 0xb0e34b826f89f6 0x29921dcc3890a05 0xee2220c37303b6 0x1543ae43b9835e))))))) (q (q (q (q (q (q (w 0x3743e680ff0c56 0x56c1938339108e 0x3a341b3835f119a 0x1c5c3a8830f0a0e) (w 0x245444d890f050a 0x18fc32887d10f26 0x240445a863310fa 0x114c0e881ed0906)) (q (w 0xe2422082c289f7 0x10a42138cc51d12 0x13ec21986230c56 0x744273845310de) (w 0x3992161c48303da 0x109c1bb8e8903ae 0x139c3e68cc50852 0x114c43785551cfa))) (q (q (w 0x74616181ed03a2 0x21920ebcdf716cd 0x22a444f8a4d0a5a 0x35720f6c6c903a2) (w 0x6544c5828300b6 0x2192161c92f101e 0xb0c6638441949a 0x3a6c0bc81ed0a76)) (q (w 0x34c20f6c6c903a2 0xc3227dc48313b6 0x1ec40fa8887075a 0x1e5450787170f16) (w 0x16ac1428e2b0f3a 0x22a44ac8951032a 0xdb427d86c7125e 0x7b46ef81d10876)))) (q (q (q (w 0x159c5268e5283db 0x24ec49386c71bae 0x159a0f6c1d103da 0x1b1c2978dd70882) (w 0x244448489071136 0x28f20f6c1d103da 0x33046eb8567149a 0x7b446188b90d8e)) (q (w 0x74424381ed83a2 0x7b60f68d4d1206 0x161c3938d7906bd 0x17945c6840b0812) (w 0x1d443d887eb061a 0x38ac3ce8a0f0f32 0x25444ac82850b56 0x24bc454893b1bbe))) (q (q (w 0x1af447c89451222 0x7440f686c70d92 0x236c12d885483db 0x256444483330672) (w 0xccc14e89be84b7 0xd7c1d785e2875b 0xebe0ca85471a0e 0x2fea1e5ca130795)) (q (w 0x352c31584351aae 0x339c16344418596 0x1a3421984390c56 0x1d1a27dc4410636) (w 0xccc44a458796e6 0x1fdc3684599915a 0xbec27d89a68d2f 0x4040318e2089f7))))) (q (q (q (q (w 0x1b460b68ce1020e 0x240a3aec2f50201 0x1e4e0f686c71902 0x5e424382c31185) (w 0x22a449785471d36 0x7443c9891103a2 0x37ec21f42c39206 0x21544078e8f179e)) (q (w 0x4dc419815f02c6 0x10cc313888902b6 0x2d3c5e741378906 0x10fe21986270056) (w 0x99c2498e8509b5 0x3fc06280db1302 0x2dcc42a816f087e 0x236c09b83650e8e))) (q (q (w 0x96c6628627084e 0x120c0f684331872 0x1af44ac856d1112 0xb0c3648951050a) (w 0x4de0e887931152 0x16c44c8e8f101d 0x1c4460681f511b6 0x151c24186710e6a)) (q (w 0x74406281951222 0x3fc3888bf483db 0x24442a381ed0ce2 0x7b60ca828503a2) (w 0x5bc42a8339075d 0xa1409b88c303da 0x1b2435e895112b2 0x244449788a90586)))) (q (q (q (w 0xada09bc1d10f26 0x34431c870d0336 0x1cc4539895f05a6 0x2de2068c29d0e7a) (w 0x20bc17341ed884a 0xb0e257899c84b7 0x1f2c32843af91aa 0x25341d7891a887f)) (q (w 0x121e56688bc875f 0x15b62b885771599 0x1094225467192e6 0xc9c24986a28f97) (w 0xe823fbc2e71bba 0x113c0fd83f90a32 0xb8c3158a9f089a 0x2d1a0fdc2f501ca))) (q (q (w 0x149c4418935084a 0x121a417c5730aea 0x1f9c4b9882f134e 0x15cc2bb85710d46) (w 0xc9c0dc82f501ca 0x37544a481fb05ba 0x190c681850e85bb 0x2a7c2938519126a)) (q (w 0xb742498451071a 0x3942ba85730aee 0x7ee0fd83270372 0x22f43fb86710fcd) (w 0x25240fd82e5054e 0x3942b982f51baa 0x19442a7890a83f7 0x124c61a87e91402)))))) (q (q (q (q (q (w 0x18cc212863b089a 0x39417689f7117a 0xb7646a81fb128a 0xce46d789c90d3d) (w 0x5bc0ba884f105a 0x333a243c5730aee 0x121c674450f885a 0xb740fd89450c76)) (q (w 0x17045ca41fb91aa 0x246c0fd83ae85bb 0xa8c6cd867e83f7 0x14840dc82d10c1a) (w 0x22ec2d488b909ce 0x378c47184a10932 0x35bc3238bab0d3e 0x1b2c46388c10cc2))) (q (q (w 0x263c4b983310d82 0x25743a3874912e2 0x77c0628dfe875f 0x14840dc8053059e) (w 0x16a445c84e70a3e 0x35bc34f88e30926 0x1d244b8898f12e6 0x28141af88bb0e8e)) (q (w 0x19841998647050a 0x1b2c0b788c71182 0x28f41d7883f0d82 0xc3c40e88c51126) (w 0xbec17a865305fa 0x121e0dd8ade875f 0x7cc2ed85e107dd 0xd401c803d094a)))) (q (q (q (w 0x1bac6cd86d50f06 0x176c12e43ef8e3a 0x1b4c01a803903e6 0x29d4167864d07de) (w 0x4a438c848705a2 0xc3c566868108de 0x25cc3a389710e9a 0x64c0c7874b0e26)) (q (w 0x18dc15c80bf056e 0xd7c3a489f5053a 0x121c5394035850a 0xd401cc60f0cca) (w 0x1d1c4b8830f017e 0xadc0c9818f0572 0x1d244fa829d0c6e 0x2b3201ac28506be))) (q (q (w 0x20dc27f86610b02 0x20a441586c109ce 0xadc609818d006a 0xa744df86530c6e) (w 0x35943a4897313ea 0xa141af874712e2 0x9ac1368b50806b 0x14842d48b2b0d46)) (q (w 0x29d406281b9163a 0x1b040b7895b181a 0x24c442b893d09ce 0x26fc2ec8653006a) (w 0x25c46b2898f053a 0xebc142835f0e8e 0x124c2d486a4806b 0x3140dc8a390a42))))) (q (q (q (q (w 0x1b044ad8c0d14ea 0x24f449184e702be 0x26243298931106a 0xfbe1af874712e2) (w 0x32c06384a111e9 0xa743308c0d1ade 0x121c12e871c894b 0x63c47a871907da)) (q (w 0x18dc15b81930daa 0x32c0a18141053a 0x63c0c980c70072 0x25c414e8637056e) (w 0x1d9c2378cb88283 0x1c820a1c30f0daa 0x21e043813f0e32 0x51a09fc6c1106d))) (q (q (w 0x5040a180870252 0xe456686810b12 0xc3c06580c70db6 0x1d1c4b886fb0e9a) (w 0x64c0c782b912e6 0x27d414e8637056e 0x57c142835f0e92 0x121c085871a810f)) (q (w 0x21c05f82cf0072 0x63c0c984a5027e 0x18dc15b82b91826 0x25cc6b2803507de) (w 0x1d244b8898f13ea 0xa141af89bf0e8e 0xd61d7829d061e 0x254a01cc6cb1061)))) (q (q (q (w 0x63c24340878d96 0x1d1c5448a470e32 0xa7409489750256 0x22fa063c0c1017e) (w 0x70439e87310602 0x31c451d87e1024a 0xa7405f80c716e2 0x2782063c6610c6e)) (q (w 0xfb41e681270e32 0x1a7c5b88acd08b2 0x9ec4c787e11ade 0x357c394873104e6) (w 0x191c0638a8b0572 0x1b2c4a089550cc2 0x21c31b829d0d82 0xebc18780350072))) (q (q (w 0x1a7c2ee8acc806b 0x1ca4398898f0fc2 0x18dc14e82b91abe 0x36ea01cc6470cc2) (w 0x160444f8a8909ce 0x2dc456688e30256 0x1c32063c6610c6e 0x303453a8de30076)) (q (w 0x1f843eb873d131e 0xe405f80c1018e 0x198414b86471142 0x1b0436588ad114e) (w 0xc3c01a88ab1036 0xebc14e865305fa 0x31e6b98598806b 0x1cf43988003056d))))))))) (q (q (q (q (q (q (q (q (w 0x4ac343410b853a 0x31d43a4858b1ab6 0x300415b86db13ea 0x1f84326829d0006) (w 0x18dc05f80c10216 0x35ca092c32f0652 0x11d421941278ca6 0x9765408e888283)) (q (w 0x14d45218b1f0e51 0x63449f82b70386 0xfbe14e850519f6 0x1296255847509b5) (w 0x366c1f2825d07dd 0x1a0430786150cc6 0x22cc4998637061e 0x25542c4858b0b02))) (q (q (w 0xfbe4be8e8884bb 0xfbc27e86270861 0x11b42378d9b07ca 0x15d62c08955061e) (w 0x13fc49286271381 0xadc15c818d024a 0x9743f0873d0e62 0xa7418785810aea)) (q (w 0x21644a68329065e 0x22cc49986370662 0x249212ec33312aa 0x1cc415c81251b92) (w 0x253414e830f0e7a 0x18dc198833310b2 0x1f541f283ee824b 0xadc0c6818f13c2)))) (q (q (q (w 0x15d631b894d061e 0xfbc2edc4b51669 0xd9c0b188130872 0x11bc2ba89f50e92) (w 0x1f84343846d08e2 0x22cc499825d024a 0x18dc0b78955050a 0x49c4ad88590d96)) (q (w 0xcbc194813f018e 0xa7401a83330662 0xebc17a865305fa 0x12d469c84da806b) (w 0xd52092c3ef018f 0x2b342c088fd0442 0x1d24469897309ce 0x1984193835f140a))) (q (q (w 0x22cc468828511be 0x49421c4127912a 0xe24637412582de 0x1412092c439024a) (w 0x29c1c4802d02f6 0x39e404880f918de 0x1d441b381630ffa 0x13445b88c770fc2)) (q (w 0x49423684750902 0xa1431b881f02de 0x237446c88b311a2 0x28d446740a7912a) (w 0x57c5db8b9b1492 0xa1409380a71082 0x1b0436588df11b2 0x225440f88dd0c6e))))) (q (q (q (q (w 0xbd432982fd006a 0xba201ac3af05f6 0xa9c17240a781ca 0x160c2a085e4824b) (w 0xcfc0e38e34824f 0x14c0ef413f8c8e 0x24920e3c5210a3e 0x58c0f0425d9072)) (q (w 0x6240c5862c83c3 0xd561fd8600867f 0x39721f7c63b1249 0x15d62738525030e) (w 0x22744908545122d 0x112c31385248bc3 0xfc400983a08ce3 0x1b4e2568d4e8d47))) (q (q (w 0x1a0e34186090d0d 0x147a25dc47d0975 0x2f92343c5cb072e 0xccc5248361139e) (w 0x1c6663a8b848df7 0x147a2b7c4af0add 0x3aa23c1c4e70aa6 0x33ac423880301aa)) (q (w 0x2472416c1070202 0x2e82029c8d700a6 0x1214627482f9d12 0x355a427c4dd0232) (w 0xc1419248658c56 0x3ac05e412f825e 0x3202182c42d055e 0x19844e148838d96)))) (q (q (q (w 0x2c0c32848bd8666 0x1e363188a010f1a 0x19fc3c5860f1a81 0x1e343ee863110be) (w 0x1f762a7876c8f1b 0x25c45008be50ca1 0x35ea45fc7470e96 0x31a43a348e58d96)) (q (w 0x25d62a985009203 0x7643df826b188d 0x31f40fa47bf8442 0x373a0fac28300b6) (w 0x198c6cd49898d96 0xa14502498b8cca 0xedc1e985d69387 0x12f425c8d2a8baf))) (q (q (w 0x35dc20386e693b7 0x20fc45e88c7143e 0x160c2938623019e 0xa1451e8b131172) (w 0x19542ad88930cb2 0x109445b88831182 0x25fc0c1843893ef 0x1094213848516f6)) (q (w 0x286c5cc40b7816e 0x160c40e815f0dce 0x62c0c385248307 0x38e403482989427) (w 0x6140088223041e 0x20ea107c229030e 0xa243dc42999a4a 0x154c70c47b984e2)))))) (q (q (q (q (q (w 0x88c33d88b310ee 0x286e442818b030a 0x22343368425067d 0x1da443d894b1436) (w 0xd6c17d87ab05fa 0x252e00a800b0022 0x2c94511c51708a1 0x29364d884bf01be)) (q (w 0x174c4f5855d10ed 0x293442283530662 0x8bc11489b10d72 0xbec3d582fd0ed2) (w 0x2c1ad82f50f0a 0x252c28380150022 0x15745d78884949b 0x27d43a3811b10ee))) (q (q (w 0xcc4579873512e2 0x288c3574adf853a 0x264c4c684bf0c46 0x10ec3298adf1076) (w 0xbec3d582fd0ed2 0x4400582f50f0a 0x321470b44bf802a 0x46c43b850109fe)) (q (w 0x2114579873513ea 0x192c52684bf1a4a 0x1e1414e894b0386 0xbec17a87690f56) (w 0x614111835b05fa 0x4400580150316 0xa5c6b8877c897f 0x444d387ab10d2)))) (q (q (q (w 0x397a4a5c0150016 0x252c511c87b1106 0x6241ac80a70f0a 0x8bc114818b030e) (w 0x2c00a84bf1122 0x8c3864a4d8022 0x28aa56fc03b0162 0x2c00a878505ea)) (q (w 0x61c5114b038022 0x2c0c4a582290316 0x12fc4488a4d01be 0xccc7378a6a9297) (w 0x1e140728b029447 0x2936008800b002a 0x1dac3b481951445 0xa5c3be855d0ac6))) (q (q (w 0x21a4008800b002a 0x286c3b4477d8c6e 0x1df443d85570ab6 0x1df6008800b002a) (w 0x2184511c2fb1b09 0x12fc448894b0efa 0xeb43d5477d949a 0x22141428a4d1446)) (q (w 0x4400582fd0ed2 0xea428943ad802a 0x2b0c3cc87b703e6 0x16ac0e18d650e72) (w 0x21dc3638b130f0e 0x22142a68285075a 0x1eac44883330c8e 0xbf43b48a4d1446))))) (q (q (q (q (w 0xea600a80110016 0x15743c389eb0ed5 0x1da41d48c070eee 0x288c3d58cc105fa) (w 0x2934199877d111a 0x543b684bf1122 0x2d9a1d4c0110016 0x21721d6cd6518f6)) (q (w 0x12fe19983ad08d6 0x243470f8c6f06b1 0x2c00a878505ea 0x1df611782290022) (w 0x22443be84bf10dd 0x288c3d583a910e6 0x12fe00a800b0022 0x1e7406480590215))) (q (q (w 0x272c15d832f0652 0x70c3b683ad16ce 0xbd43b48785053a 0x21fc25f8c7305fa) (w 0x1eac31c83a910e6 0x5400580111446 0x14842e08ad480b3 0x16443d85570a46)) (q (w 0x22241d4818b030e 0x15746b840598022 0x222402c88770193 0x42e17e8cc080b3) (w 0x1a6c3be8297111a 0x222451187ab10d2 0x221400a800b0022 0x1fbc34c44bf80b2)))) (q (q (q (w 0x14d439c873d0f32 0x12fc3b481c31aca 0x1a6c2d5877d0666 0x2c0088a230f56) (w 0x192402c8885002a 0x12fe44483a910e6 0x288c3d58a411ac9 0x2c00a82851112)) (q (w 0x1a6602c88850022 0x5923bec6b90ba5 0x31d438086db017e 0xae40c9805b00ae) (w 0x1ca40f781f3159e 0xa7443f88690e1e 0x59631b83310386 0x283c28985a91a8d))) (q (q (w 0xd9a0f7c38f0c92 0x7ba0b2c74702ca 0x22343b681650d82 0xc9c198883b0efa) (w 0x70c29a82850d32 0x141c02c88850452 0x12fc3b883a910e6 0x544448a230f56)) (q (w 0x351a0b2c0110016 0x283c37485a90d82 0x198c52141ef864e 0x27bc1be85e50d33) (w 0x1ca43c487b10cfe 0x22342c181ef0fae 0xca4198877d1076 0x22144348229064e))))))) (q (q (q (q (q (q (w 0x139431c829d0a0e 0x19fc6268a3e83df 0x102c2048cad13de 0x1b9c4b889f512e6) (w 0xd7c2c187470e92 0x18e414e887f10d2 0x223435c8d908dd3 0x1db43b581ef0dd2)) (q (w 0x1ee410785270ac2 0xb340b2885d05fa 0x288c3d583a910e6 0x1dc42838059110a) (w 0x2c0088015097e 0x1b046e741659112 0x12fc3b881650f0a 0x5400580111112))) (q (q (w 0x61c0088dee82cb 0x26c46f841ef8316 0x22343c98553163a 0x21ec0f787691436) (w 0x288c3d5805902ca 0x61c44483a910e6 0x2c00a82290316 0x164c67b40598022)) (q (w 0xcc414c877082cb 0xc9c05387850666 0x18ec4d1869e814f 0x3a1a0f7c62f0cc2) (w 0x10cc21a8d5708ea 0x148c1cb84250016 0x83e43d818b030e 0x62c0c380111551)))) (q (q (q (w 0xa6622988728317 0x44005876d041e 0xa643b6420f802a 0xea600a80110016) (w 0x126425fc3cd023d 0x264c5b8867f12ba 0x11343a889730f0a 0xfb43e887c9133a)) (q (w 0x7bc6a186510926 0x21fc434862f0cc2 0x5400584250876 0x29fa35cc63b0022) (w 0x109435c888d1aae 0x1ae600880150016 0x10943398d570789 0x12bc4ce8ca8878b))) (q (q (w 0x1ae43b88d25078a 0x54005822f0452 0x61c0c480a70022 0x29e008800b002a) (w 0x29a0a8c1510945 0x21ec1d48a13072e 0x7ba053c20f0a4e 0x12bc4c988910672)) (q (w 0x2c21287cb089e 0x61e21d85a90a4e 0x145c0c38db91119 0xa6410780a70022) (w 0x4400580150eda 0x10e42368682814f 0x54229876c830f 0x83e02c80110016))))) (q (q (q (q (w 0x3944ce8cdd089d 0x13bc0c34229884a 0x14dc437418786f6 0x1a0432f833e8533) (w 0x18cc212843308da 0xcfc3e6888c867f 0x19443e48973084a 0x29c31e86330532)) (q (w 0x4400580150efe 0x120c2428324814f 0x29c43089e70592 0x8bc0c281890446) (w 0x4400580150efe 0x542005c059041e 0xfc41d040118b6a 0x1ca4738872e80b3))) (q (q (w 0x121421c40a7853a 0x238c4ca8126830b 0x159c6b94189850a 0x88e3398a44841f) (w 0x16ac3308df90bc9 0x1372117c5830a52 0xcfe253829988ea 0x19841998a9b1995)) (q (w 0x37c50643a98c5e 0x14c42d581ee878b 0x2c1b98afe8947 0xddc1b9843489df) (w 0xa746b345318016 0x1ba61228b2c8d73 0x90a380ccdf0a06 0x16ac3354243847e)))) (q (q (q (w 0x1df622988fa8ed7 0x25625a816f0129 0x36023c2c4ad1b01 0x5845cd4787894e) (w 0x30142148af88f27 0x20ee2a689508f73 0x9a613485b11c21 0x21a66bc88a50e41)) (q (w 0x360406c8a3706f1 0x1dfa1bcc627089a 0x1dfa43bc0d701c2 0x1dfa43dc06300ba) (w 0x35b243fc06100ce 0x35b2442c6c3090a 0x25cc34148918d82 0x2f9a4a5c749121b))) (q (q (w 0x10d24cac683134a 0xb2c1f5cd5707d6 0x25cc56c811a9347 0x5841b349b193ea) (w 0xf4c21c49eb8506 0x283625a84c51806 0x283c28886150d01 0x7cc388870f12e6)) (q (w 0x2c4c49f838f0386 0x256c31b8db51266 0x283426e846d0906 0x15344098b5d00b6) (w 0x284e3268955122a 0x286e20984191805 0x284c50684cb1249 0x35346e788c711be)))))) (q (q (q (q (q (w 0x26cc28844cb9436 0x1c3c5618a0f0f9e 0x28366c689029367 0x24940e88cc112b1) (w 0x353417b868d13ce 0x110617d81a70882 0x269c6ca84f909f5 0x110617d84411a9a)) (q (w 0xb1431589a30cb5 0x135459c44fb85f6 0xafc6a682fb19de 0x135467549a389f6) (w 0x196a3b8c4290ee2 0x1dc421a8a1399ce 0x353417d89a3035e 0x10e23b8c4fb048a))) (q (q (w 0x13ec12287711426 0x5e440944fb85f6 0x13cc3c587b30d5a 0x255448a81070b06) (w 0x269c2938563040e 0x24cc49f863509ca 0x256c27d81a70ec2 0x231c0c682fb0882)) (q (w 0xb761cb82dc8883 0x88411f82490bf9 0x11062208958847f 0xa142a686371b65) (w 0x1b2c363895512b6 0xc427c81b689f7 0xb5e0e182d68bfb 0x8fa3b8c0310871)))) (q (q (q (w 0xfdc052423f8aba 0x165427e40a5815a 0x1952509c55d1347 0x256c349862307d6) (w 0x9140c68a6b0c6e 0x92615981b10492 0x2554349c2851ce9 0x9243978ac3047e)) (q (w 0x634589893f0386 0xacc0d881b7115a 0x8fe0b680fe836f 0x256a124c6371511) (w 0x1dc40db4a1b9166 0x204a511c6c70906 0x13ec02a805b047e 0x1dc448a81b71c66))) (q (q (w 0x8fe14e88ad031a 0x6dc71980350201 0x8fc242816f1446 0x138420884ca836f) (w 0x6dc0148107006a 0x11d42428c03096a 0x21640b7823f0902 0x29ac39489710c0e)) (q (w 0xa74511895b0c6e 0x1dc20dbc8ad031a 0x344211fc029170e 0x13540b784311632) (w 0x8fc0d88a2d0202 0x373c54f82f50bfa 0x2552265c2b311be 0x359449f8883175e))))) (q (q (q (q (w 0x27d45db89710e92 0x270453588590e52 0x256c4928637084a 0x132c1668a23036e) (w 0x6de4ac818d115a 0x41a265ce330201 0x132e0b784cb0052 0x13ee17e823f0cb1)) (q (w 0x20dc14e864b19c9 0x40c0ba80c5145a 0x13ec57b8207020e 0x1d8449f84cb10b2) (w 0x11040db895905fa 0x10940188434836f 0x132e75389248883 0x129c7448ba11805))) (q (q (w 0x1a8a27dc425095a 0x137427084750902 0x232c27d844c8bfb 0x13ee21284350062) (w 0x113c22e83f91d11 0x11421fcc42511da 0x99a465c3fb07fe 0x11f40064a239cb6)) (q (w 0xe5c5904a2d891e 0x120423a800c946f 0x10946364a3f8ee2 0x110622084fb1483) (w 0x319227dc4250281 0x38f2513c221144e 0x2cc0984a438902 0x6dc22084ca8263)))) (q (q (q (w 0x110614287da836f 0x43a265cbef0ca1 0x112409c410f82ce 0x1d6c07f41338266) (w 0xd9a0f5c05503d6 0x1b2c67c444982c6 0x232625388c88eb7 0x293620886cb09b1)) (q (w 0x10ca4bac4e712e9 0x70c50b4a7f88fa 0x285e29784e5110e 0x46c50b837f014d) (w 0x1e0a1bfc64b053a 0x1a7a05cc4e70172 0x263c0a18d6f07da 0x1d1c01180bf0076))) (q (q (w 0x9245458d6708e2 0xa745238c7106c2 0x18dc19986470cc2 0x1e0e4b381b08493) (w 0x285e1ad8cc112b5 0x13c43cc8b31088d 0x22ac0e1853b05b2 0xe3c067849f0c8a)) (q (w 0x384c715893085b3 0x1cdc3f488c50f2e 0xb6423589531ca2 0x2dc2194a898672) (w 0x57c41a848519a6 0x26043a3836502b6 0x2d2c4a988ab050a 0x2a2449e8b171892)))))))) (q (q (q (q (q (q (q (w 0xce409d82cd019e 0x2de6608913093e 0x10cc21a84d50461 0x20440b081f48463) (w 0x1a5a4c0c8ab00c6 0x56c26a843906f6 0x23140ca8981020e 0x3304455823f1556)) (q (w 0x10a466483768d2f 0x2c34b8c6d0c56 0x2a7c2938dcf1226 0x22ac1428cc11262) (w 0x330419c8c491696 0x15845d788aa8d2f 0x1d1c3cb8e2b1262 0x24f46718ac10fd2))) (q (q (w 0x2a7c04385270d2e 0x244c05b88dd1b9e 0x330450b849f0672 0x28e466d8b80816f) (w 0x5bc05b88568d2f 0x359449e49819982 0x1d1c49889711696 0x26064c081009513)) (q (w 0x2a6e66080870cb1 0xa144df8a8906bd 0x38540834a89853a 0x1cdc42b80d502de) (w 0x24f450b8a9b1302 0xe2a39bccc10ec2 0x109457f8d570462 0x371439b89230cb2)))) (q (q (q (w 0xac5e647379982 0x61467581070866 0x22aa4c0c175090a 0xccc39b8a9b1512) (w 0x285239bccc1142e 0x1542198c5d0372 0x373c3ae810309aa 0x248a544ca9f0a4e)) (q (w 0x2a240728a9b816e 0x373c04388ab050a 0x215c0af8a170672 0x23744c088351a0a) (w 0x21e660888d0e6e 0x248c07286970451 0x215c0438761016e 0x1cdc46e8dcf1a0a))) (q (q (w 0x279c54d40879982 0x41c0b784d510ae 0x231432c89d51c2a 0xb1a05bccc1010e) (w 0x33ac1b980b507d6 0x10cc21a84d50202 0x339c26a84388453 0xddc55d82c719d6)) (q (w 0x8a6114862b0852 0x8a411f8dbd0461 0x3534118c65b0453 0x21c46280b70d2f) (w 0x35a2043ccc1111a 0x1b0c61740b782c2 0x339430b8a948e6f 0x399c271881d02b6))))) (q (q (q (q (w 0x1934240843907a6 0x20fc51e8d2b0662 0xd6c259856713ee 0x35cc3608e55096e) (w 0x109445b84270bb2 0x1d8645c85830c6a 0x20fa4fbc9e91171 0x2bd445783271612)) (q (w 0x191433089c70d42 0x1d84463866113ee 0x109445b862b0926 0x271e1c18d7c8ec3) (w 0x317250bc3331409 0x1fec544c05b02c6 0x34ac6d48413064e 0x137445a848108ea))) (q (q (w 0x285c46384b7143e 0x70c0b782850a6a 0x34aa54dcb131176 0x138426e841108ea) (w 0x2304554ca431bd6 0x5bc33d83af1536 0x2a6e32789ab103a 0x120c4ec888f1d05)) (q (w 0x2aa2447c16f0d8e 0x35ba4ecc6cb02de 0x2b6651e8aa999ae 0x12144e38deb09b9) (w 0x231451e816f1536 0x12147334a9b911e 0x243648687b29607 0x231c50f840716b2)))) (q (q (q (w 0x22e42c18541117a 0x223c4628a9b160b 0x27644608285147a 0x223e32786591356) (w 0x28f2584cb53118d 0x193c4d58285160a 0x2c1632c89d91182 0x2c6620c84131a55)) (q (w 0x224a576c56115d9 0x15744608aed03ee 0x145c1cc8a44963b 0x1134228862312f6) (w 0xb3c45b80c5095e 0x70c1988b1d158a 0x373c4578aed1126 0xe662ae8b131176))) (q (q (w 0x20fa111c3c10445 0xe661ad83991536 0xa141cc8a17118d 0x373c4578aed1126) (w 0x15744608b131176 0xe6450688c48733 0x16c21043998aba 0xe661cc86548843)) (q (w 0x70c29a8c9113ad 0x196a28bc5ab0c86 0x224c2b0864f1356 0x1cf43f487970a2e) (w 0x231419989790fde 0x230436088c70d8e 0x20fa28bc3990d96 0xc9c19c82e701ba)))))) (q (q (q (q (q (w 0x366a522c1b91386 0x2e342048337065a 0x1fac18685e512f2 0x144c50787990f62) (w 0x141c4588bb1148a 0xa1445a85ab0c86 0x291631589c09163 0xc9c19c82e3107e)) (q (w 0x2bc45144a9b81ca 0x22c445b80e51536 0x149c2b08893050a 0x145c4578a3d153e) (w 0x1b0446386cb1182 0x145e1cc86c7118a 0xccc47684931999 0xe1c38081329163))) (q (q (w 0x1224458807780ee 0x231443088c91a56 0x5d4449828509ce 0xeec2448d28870f) (w 0x13fc50881389163 0x289423c8c41005e 0x36427788b11a56 0x99c1cb838701be)) (q (w 0x231c36588c10baa 0x2a7c2738c490d82 0xebc0ba8a3d0aa6 0x1b1c28b88bb1696) (w 0x8840e343878732 0x2b5427f83fb0b4a 0x288c0288a251882 0x1da0e3c00909ce)))) (q (q (q (w 0x1de27381c70912 0xf6c0bd8a110261 0x2cc3c1897509fe 0x288c02880770f56) (w 0x2a7c2738c490d96 0x2d2c1d781750aa6 0xe6436385171176 0x1cac56a4077870e)) (q (w 0x312407f8b4f04ce 0x5d42a98a9f09ce 0x145c45d8b4b075e 0x1dc1c383990d8e) (w 0x2ce14288bc80ef 0x1b1c14288bd1189 0x22bc46388c11126 0x35cc4418c490caa))) (q (q (w 0x4c603b88b9153e 0xa240e3cdcd0ff5 0x9b404e438780ce 0x18c6d886030802) (w 0xa0c3fd841b145e 0x21c204ec00704e2 0xca136c6431a06 0x17ec0d983db07c6)) (q (w 0x10820d9ca63151e 0x106c3fd88b502c2 0xf7c07d84e28733 0xe6453185fb0366) (w 0x19ec4ec883f013a 0x9b42d4852f05fa 0x193c4d58a3d0666 0x22ec6b988c70cc2))))) (q (q (q (q (w 0x1b2c03b88b90262 0x28f4199826d176a 0x1dc45c864f1356 0x231c33081311176) (w 0x2a7c457409d9ae6 0x14a44ee8b770386 0x22e432e86cb1182 0x25a207dc64300ee)) (q (w 0x19c1c38213031a 0x2ddc0dc80fb1126 0x2ed42c1852913ba 0x27432e86cb1182) (w 0x18d46b988c70c86 0x4c445d80771172 0x2746eb88c4813b 0x36e409b88b6813b))) (q (q (w 0x1dc363865905fa 0x319c45d40fb918a 0xa0c02d838d072e 0x5e407b87fb08a2) (w 0x160c5844131895a 0x23045c1844b12f6 0x1b4c20383f107ea 0x12b409884e11686)) (q (w 0x22e407d86350a4e 0x28f432789ab00ee 0x60a098c09d0ca6 0x138420888c1090a) (w 0x22e43c988c70966 0x2c1441f83310a4e 0x3ec03b809d0ca6 0x11b409888b7147a)))) (q (q (q (w 0x26ac71187fb0506 0x2c140988b7b0c9e 0x1dc236809d0ca6 0x22ea0d9c2f501f6) (w 0x2304507888316ce 0xa0c1ae8e0f0e8e 0x6cc0ad81790ff6 0x26ac45c8131116e)) (q (w 0x2c1441f83310c9e 0x1dc236809d0ca6 0x22ea098ca3d01f6 0x1c4c44181f30386) (w 0xd74707874b1182 0x5e43fd828300b6 0x26ac29388b902b6 0x2c1441f83310c9e))) (q (q (w 0x3ec03b809d0ca6 0x324c45d41b3947a 0x1ab470d80b6870f 0x5841c385571182) (w 0x22d4293828300b6 0x22c462243878662 0x2d9c45b43998012 0x220c50787551176)) (q (w 0x60c1ae88c10e8e 0x27429380771172 0x20740af80fb0662 0x2b41f08d2a8307) (w 0x2304517841b0952 0x231c0c18271050a 0xe6440e815f1492 0x6cc1c387fb00c6))))))) (w 0x2c1441f83310262 0x193c4d58a3d0ca6 0x22e407d8635013a 0x4c645a846d00ee))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,421967749017621098016838501415330152333316),(2,421969742839352174943318742096617521856516),(5,163),(6,119860593524869),(8,21103746043025966491407435462085197854),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(14,3984960646211910934569),(18,7261835529744121302002566739337220),(19,4219253766397522424581977686638737),(26,1157563659410940060),(27,140204713033950),(28,38388006967723750129573908),(32,129659876868988179732037639),(38,126457663250575),(41,1148550411634647175),(44,126457864577158),(55,126035128835749417312296977),(59,136904567062580),(60,139100369002653),(61,1491011),(67,16711614588),(73,8523413693229088104591),(74,113810125062279),(75,125906363785349),(78,1121523862644760628),(82,7637744768020833730696),(83,93393320049403090404974596),(89,4686036006804832837673),(91,1441185968370737169),(92,9187550532977523728510),(93,116010960257179),(99,8117499742019411763350),(100,16712081637),(104,589388667689059115984668007373442166145064),(115,100615985537171),(116,127008022716563),(118,8523251546600273862791),(121,7896021713497137275014),(125,136901278269492),(126,67103500285674912744685718),(133,16980582569),(134,2150128559605231334346751075393563),(135,999920074226901139),(136,626464157218722869561577955485),(139,8080394567646404829328),(140,140752186507419),(141,1387164214124494889),(143,32039965719552235623956508),(146,828762948898177174),(147,111225787599531549271654441),(151,1135028614817218715),(152,9187473945941911838772),(153,76170444013856571874582668),(154,1134994527406293116),(155,139103523110999),(159,314473646274736963223181254703),(160,1794258),(161,2535563671855190644012429787316228),(162,1387177408398270484),(165,4686036006802551136309),(168,262472003637517751443241058334),(171,9408771818932743168154),(178,1139543212379906212),(181,628940642055373859503874424974),(189,138554573168781),(190,1121500773102297223),(191,140203907580111),(192,13208413748962578186278),(194,1605789),(195,1711436584656085029),(196,4612235519711716876329),(197,127558852722851),(206,10773348923201055662084),(216,810742502202318980),(218,1026915284316102788),(219,17047003262),(227,828761296609902608),(229,262460819745340580137078677510),(230,10847144917140509089798),(232,16979533911),(235,31133566489232894025179177),(237,1040455772629491847),(239,819750800968704134),(240,36574359943347429045411857),(241,1035923583082487942),(242,1035927981531652230),(245,767571185743399682469947285513),(246,17114521750),(247,4686036011203483729982),(250,31434764813860839438417937),(251,170981641928745),(252,108203399286036679835312166),(253,7181353014),(254,1711437685778710636),(260,419247151880939452737499316630907215060998),(261,113945944440104513876451369),(263,9408961005855918817448),(269,945894393560867997995703713830),(270,6247269390239409425124506778877958),(271,311994441502403637526588129310),(273,9445881515601102094555),(275,14647106643980540108804),(276,9482675893767104692386),(277,103915929854108),(278,175932666011679),(279,4686036006804967432240),(280,9482747951361142620322),(281,102266259734690),(286,15385070972624821321740),(287,141299593552005),(289,1031448572636569773),(292,38388006936194704312893469),(295,8744603462786767626394),(297,14094753694022032605231),(300,126113435359428612),(301,69520835582720337681768598),(302,628938221952957102884464623647),(307,70126220951332925597876358),(308,7748791630851859145610763730280496),(310,314473646274732458521425010729),(311,8744788123567508594866),(323,140754468610253),(326,8892168410377017901201),(331,38388006967746290856157237),(332,140752388317344),(344,837769598330101906),(346,169328347742228),(349,255046176679795866753950859272),(350,314473646385435442613838397520),(352,126451958202455),(353,17114521783),(359,1396149973036613654),(363,93696104915636158239940630),(364,41874089626512513956416921353924829215),(366,8892375605650516533455),(384,15975429841075831193626),(386,118209782169747),(390,13577312605488242360361),(391,67),(392,5132068668962635871980456785469597),(393,77075699505508196780597405),(395,140752253083681),(399,628940642055360348704992313486),(400,860291444757594268),(413,1387172460864380964),(415,140752186957984),(417,860289795288826018),(418,860288145685758111),(420,1148522919883980959),(424,9408979009258036412575),(426,77380144848943670346965168),(427,98964167385140),(429,17114800312),(436,125906229469331),(437,16711983273),(438,140204713050340),(441,887298196832829572),(442,896305396087570564),(443,950348591616016516),(444,125909316911319),(446,107599010100150317097787465),(447,31133566426180849974550569),(448,93393799678285097522987044),(451,41376947615939354184429660045058498577),(453,125358017388676),(458,389300641935232441916208542080267184160785),(463,15385575406573170630697),(464,126457663250566),(465,126458200121478),(466,2150098843603384418180325745795078),(467,7261870196599025378302320429162534),(468,7748821399743546596138311322837047),(469,14610298722576773791788),(470,255046176679795871702692831273),(474,15053020595190753755202),(476,1062975421308903557),(478,1693419988264484965),(479,932334193106534532),(481,792375321247374364508957253669),(482,14430027935),(483,38388006967746293204910118),(485,285878856063415881603858892392999180880836598174089247),(488,8214655695967844510660144619077663),(500,13577312604388730724400),(501,15638085797),(503,1144031961217425494),(508,571997517307447887335921991812),(513,631424986090556572836222460054),(529,13208440776058102145091),(543,1715937986401435752),(544,36574359997423614150647840),(546,311994441502579288907440308268),(548,175925081907217),(557,2072795),(561,1148548761762881695),(562,140204712583327),(563,67103316016394208050987140),(565,16712081577),(569,51177630844841241789245522049671249926),(575,136354877857879),(579,2150098843603716459575852614696964),(581,3969690555134157295794631275832247299990831150),(584,139100570427549),(593,4686036011203685048382),(594,120410483196063),(605,140202430685341),(607,32947139713126520039424028),(613,299617157098853683939135225864),(619,8781695141208057888974),(628,15436906723),(632,849262534098836176721727119398),(634,107598678045244540498288645),(637,1794263),(647,1035946121862733961),(650,1117020816129425449),(653,4612194982366664007697),(664,9798992004),(692,140204713058511),(694,208915598762037),(695,140204712845502),(698,71939609694265668510605484),(700,1396163716932083743),(701,1148550411634270367),(702,13577312604388730732561),(703,175929444253741),(706,125352446558295),(707,1445725305213214751),(712,13429734148748914294828),(716,1144014372185038888),(717,633902378470253115977607078050),(720,77380587552798587014054061),(721,9445881521098123239623),(722,1135039063399170220),(723,1135037413527748780),(729,9150296695277598728215),(732,13503521126143398363182),(733,13503584177088541343783),(734,1148555357825917087),(737,8892375605650314879142),(739,77380661380303427791585442),(740,28317910111549796496618446187082562889621564440580),(742,9408965504507206557855),(745,77380661434356521609183406),(747,5152328797761643523429053203087534),(749,990905728213704849),(752,9150611998933997396054),(753,11843278096073809494024),(757,16980517093),(760,13208440776058035019846),(761,100063679012918),(763,1148550411030593696),(764,277331515939669825596911108140),(766,1153047963343839392),(771,1396163716932059167),(783,8486502191235264528518),(788,1022421581367271574),(811,3209981195945246973981),(820,14093884494344268242975),(821,108202919607636519910301769),(824,8781690632659889864870),(828,1144052860663316666),(830,14905446623357811671084),(833,208915598770268),(835,9408884439714182652111),(840,1153060608935755985),(841,10920981455021548027940),(843,1121497474433089698),(844,2535605767862373051751216791896108),(846,7748194942240954539450896461873196),(849,1035947775090065607),(850,4685968442362444513312),(851,1445725307562287135),(854,13577366650332836864017),(860,4353710854812477947926),(871,1751936540138848260),(872,1080965076310171760),(873,1153039715999678609),(874,1787965337157812228),(875,4503148070054836992469201363058833),(876,1751958533056086060),(877,1823994134176776196),(878,1842008532686258180),(879,945855437886111891),(880,15385147571205036220436),(881,2576158201926000357332444686770198),(882,1116968033195065393),(883,4169450606598088540208),(884,990887036851585181),(885,1769972931565568044),(886,3318031),(887,3481873),(889,3318037),(890,238052790689840),(891,3252503),(892,8560329705973257527431),(893,4686035995256873549846),(894,3514655),(895,3547423),(896,69219342092158518741434525),(898,3252517),(901,8117396155379825574020),(902,252559716987521837668862312452),(905,3449129),(906,990910129414660256),(907,3547433),(908,1000291218965223362776088805398),(909,15385134030717125541914),(910,1783483730447679532),(911,8560329705974398263431),(912,1819512527466643500),(913,1842030525603495980),(914,14499618272979467206722),(915,14942340130748496445506),(918,37783433390979284707196964),(920,3547445),(921,1148555906038276252),(923,9408924972660920287408),(926,3547447),(927,126035018231867610875183154),(928,1026940575633997924),(929,16980418766),(930,11843278096073809510408),(936,3547457),(937,12728730841903350251586),(938,140203907539089),(939,569488085552399661013181997104),(940,3318105),(941,136905372770488),(942,136901479891094),(943,3449161),(944,616563056564035626122993344564),(945,1135008823070654518),(946,126458266828947),(947,14610298737421724516418),(948,756685010740740136),(949,886403455692537632955101274185),(950,80273342496840),(951,1134987379439861884),(952,14765301893),(953,3383639),(954,3449175),(955,139104932995303),(956,3514711),(957,1153060609002873052),(958,9150242659781671837769),(959,963850593599782998),(960,63478060952964682481485132554750771262),(962,118211594543239),(963,120410953367687),(965,3416421),(966,4612231013362907783236),(967,3481957),(968,92367097618472),(969,4686035992507624710161),(971,3449191),(972,3481959),(977,175925014814737),(980,10804772880),(981,810728206269186100),(986,101166278246535),(987,3481969),(988,1017916332270862483),(990,1022575349041176426090307477557),(991,8560329682882506645654),(992,4686036006804967432230),(993,4169419053361137000486),(994,140204713058466),(997,14899929286),(998,2072786),(1001,38387859407305048609521695),(1002,14020556928097073471604),(1004,72845455256526777146785932),(1005,4464643554372395335712),(1006,5387052824449145184297),(1009,12349333654),(1010,9408974517204690960591),(1014,122060489285767),(1018,115466288296764196480933943),(1019,945851176566060885467527635054),(1023,98967322140813),(1024,125352446599209),(1029,1387137825308483604),(1035,4464643547771903016992),(1036,51177630859696522260652070948608983044),(1041,6247269392052798127521004553142278),(1046,828750297198477328),(1047,1031444175529820365),(1052,4686017994055791935519),(1053,9150665990448251215913),(1057,9408663734191356371094),(1058,711649014467035166),(1063,9445732869870665818258),(1064,89464532510089730620424200),(1069,4464634540572782354461),(1071,114861087508179586827198532),(1073,4612208498112744235040),(1074,1679539),(1075,1117012568181407864),(1076,1000371008844342418965220769836),(1077,887309742778802308),(1078,1139543212446818480),(1080,13208364209366676987945),(1082,1867923),(1083,963870935705747542),(1084,77380587629366377950445736),(1085,963850594338021462),(1086,131952670613609),(1087,963863238788849750),(1088,14429913247),(1089,16712081639),(1090,140203907080349),(1091,13134545706772720951337),(1093,126455112474729),(1095,9445854461013223243828),(1096,1148554808942387357),(1100,1116993323036344440),(1106,14093884491595489198127),(1112,7563885733033251324037),(1113,563012082606710825),(1118,4686036006804832837680),(1119,97020761667621763777224726),(1124,14698602646),(1125,131406069620886),(1131,1148550411634647238),(1136,125906363785385),(1137,1711436586065731685),(1138,136905372393653),(1139,38388007003766291043885087),(1140,1711436585126035509),(1141,76171218997790647896055964),(1142,8523395679379461947524),(1143,9445818464106941554893),(1144,10804772892),(1145,140202699489415),(1146,4237560836368527143661732561939059442133909510),(1147,1153061709319733421),(1149,1116972980930379896),(1150,71335183677961894102401192),(1151,9445881522748598812892),(1152,11843381719552337100862),(1153,140754468864228),(1158,202868284817500),(1166,1148550411634647206),(1173,10920940921525658525704),(1179,108202919607636518030991401),(1185,9297839136966555172918),(1187,9297726534879094947892),(1189,176480005750876),(1191,1085497268072390852),(1198,175925551685661),(1199,1396163717401862163),(1200,175934679687200),(1201,14093884498194169839678),(1202,14093884498192089145375),(1203,779213455983091866),(1205,108313439240333),(1206,1148536116574019782),(1207,7261870196598804012851693875413014),(1208,3383607),(1209,3416445),(1210,1121523316177797284),(1211,1071984270166614182),(1212,14093884498193834369086),(1213,1153061708313116883),(1214,1802459),(1215,66498963579883554308505740),(1216,12349358237),(1217,2056412),(1218,140754468831452),(1219,11437512784544503603222),(1220,16712081591),(1221,37783470270965980770877486),(1222,140202162667679),(1223,3383679),(1224,4686036008453496561695),(1225,83021986971678),(1226,4612194984565083021344),(1227,981885336094474395),(1228,1148557009912430812),(1229,8744567407048492089396),(1230,14899929271),(1231,101166412456071),(1232,108203214782563847118823494),(1233,8892375604550803497156),(1234,3121473),(1235,16712007861),(1236,1148557004878659741),(1237,101712879058984),(1238,10671538312),(1239,633902378027486230457500319903),(1240,126035128903316607137652777),(1241,89767206749933991480573990),(1242,12654930360857547841574),(1243,2548021),(1244,9445881521099398504638),(1245,9408668240539762811030),(1246,9408668240540568117398),(1247,3726521555206640369705),(1248,14430126239),(1249,4686036006804967112745),(1250,1720444884563640379),(1251,1876173),(1252,3137857),(1253,255046176679795867854066466838),(1254,309521886412783883548009209894),(1255,2629943),(1256,833251701023899676),(1257,75867068878839691840135330),(1258,101167217844371),(1259,1396185707164614694),(1260,1121528810447298612),(1261,9408843898519966613556),(1262,1616862093603905637),(1263,13171484234767120597040),(1264,262470492037476332793191841836),(1265,103366442524819),(1266,544992733207896084),(1267,1802455),(1268,1724947384947843173),(1269,175924612161553),(1270,139654620700759),(1271,1387164214124494893),(1272,16980263069),(1273,105015844151461),(1274,3416373),(1275,115763059754115015625285684),(1276,101716167950390),(1277,1148522920622260386),(1278,210560637861920),(1279,4279883343371878826016),(1280,3449209),(1281,3088705),(1282,4686036006804967112752),(1283,38388006967745192753815583),(1284,140754468716703),(1285,10537320584),(1286,140754468937968),(1287,3383655),(1289,9187564042126802657476),(1290,950360688727212182),(1291,4686036006804967055408),(1292,1153060607727632589),(1293,76776087272057784441937961),(1294,17114833084),(1295,140754602819743),(1296,1400686012485501032),(1299,628946386297930153534623686821),(1300,38388006967746290587664416),(1301,101166009729078),(1302,121509860581509),(1303,140753663410321),(1304,37783433413511580723511388),(1305,37783433390979284707082260),(1306,1761373),(1307,127008023134415),(1308,14899929238),(1309,38388006981251041686077478),(1310,136901613240372),(1311,13825777797),(1312,15302582404),(1313,140753663271072),(1314,14429872287),(1315,571987392601571360),(1316,4686036008453496356896),(1317,163281033789460),(1318,1121528813266370767),(1319,12349145111),(1320,15089936610131060293671),(1321,1396163716931960851),(1322,13540387581146570522690),(1323,2271904730338006202848682145497134),(1324,544759510679549847462653173906),(1325,1441221702968410143),(1326,1153061709319880926),(1327,38387896201690914952200230),(1328,2150190453584585897409895756611588),(1330,1139514621721690274),(1331,122060220784775),(1332,13503584176538181550119),(1333,1387172460595945508),(1334,107598936367221066481573924),(1335,596749970605233053198351302801),(1336,139650191532151),(1337,11437512784544503603238),(1338,1396185707164639270),(1339,633902378470018916152197423266),(1340,4503234731298638601069813579309198),(1341,131956697145449),(1342,14020097521899533074524),(1343,14698561693),(1344,219),(1345,16712081592),(1346,8855464076159572877366),(1347,4686035995256873599008),(1348,257513593355179524626093154321),(1349,4279923877417926787092),(1350,633898146676441616215547707565),(1351,9445818464106941382829),(1352,9408956496205822992504),(1353,1148555905367113890),(1354,4612235521360849780768),(1355,4612235516959112167456),(1356,14020088513050675388461),(1358,1080989263283986504),(1359,16712007863),(1360,114852565098911131373248581),(1361,846777897297813668),(1362,126459139006569),(1363,2576158207669025284389225705693222),(1364,4686036008453630820407),(1365,136901480063140),(1366,117659958976631),(1367,131956697014313),(1368,136353804632183),(1369,1157562001888608368),(1370,810735354235617332),(1371,75566055071195379098968221),(1372,7708197100478817968404084491591716),(1373,101167217918125),(1374,140752254001312),(1375,631424986754742959874925396127),(1376,1022576860013929463193266626622),(1377,3481897),(1378,1396163716931960863),(1379,1121496923267915912),(1380,1720413),(1381,1044961022799282309),(1382,1711436586065690677),(1383,11363716796102272720937),(1384,89464237222577360865640456),(1385,4353710854812477997088),(1386,117661570228358),(1387,175930383663151),(1388,616550057069312561952724844596),(1389,15369732229),(1390,137454121574547),(1391,252559716987521837670137520149),(1392,9298019301845659697308),(1393,7674566190327676371077),(1394,1802419),(1395,8117553784115428581533),(1396,1134986279256465449),(1397,1135044007711178792),(1399,12349145121),(1400,12349259809),(1401,11437512780696078565407),(1402,1720444885033213983),(1403,16712007849),(1404,124258908332187),(1405,314474553079800153585719427120),(1406,4280036468508323995668),(1407,1761476),(1408,1153058409375260853),(1409,17181573277),(1411,21476155454),(1413,122060220211335),(1414,9445818464106941358256),(1415,14093884496544566927454),(1416,2576175540341064627155384631164976),(1417,140754200355045),(1418,136905372795064),(1419,136905372786872),(1420,981899629812654132),(1421,1044962122512515238),(1425,14698602694),(1427,1153061709118161055),(1428,60150848751903525773131908),(1429,1144046262788087982),(1431,544759511011577729990475792517),(1433,8781695141208258961583),(1435,77075810226508334890238102),(1436,828761849185173637),(1437,886403456061535570322036416582),(1438,140751448309855),(1439,1153054010657857696),(1440,13577312602188096593959),(1441,1153054010188095648),(1442,4464643554372395450400),(1444,1605725),(1445,136904701681848),(1446,126451958226985),(1447,1044962122310688903),(1449,2576175539736601708340870654853168),(1450,124806919266468),(1452,13577312604388730732585),(1453,8523224525002509566087),(1455,8855256897381701705751),(1456,886400735498763035596462563366),(1457,2393581855892524201324165458182182),(1458,1720444884831887391),(1459,108202661339699891323461673),(1460,348491517940605776222563223910101816721542),(1461,1135011021691650204),(1462,1031425481885761669),(1463,125358957019342),(1464,1711437685778710620),(1465,1860056470931300383),(1466,228702579720224),(1468,140202162667670),(1469,963870386419851397),(1470,828762946816958503),(1471,111225861386506744800010288),(1473,131951059410985),(1475,141302076735624),(1476,571987392802979862),(1478,1720444884026613847),(1479,9298239956233342033961),(1480,2576128491667288936085707345477676),(1481,131956831232041),(1483,14093983877),(1485,4686035992507624718367),(1486,136901479891103),(1487,14093884498194169970750),(1489,131949516365865),(1490,9297978755151536250903),(1491,14093884498192089202719),(1492,9150611947252722769961),(1494,14093884496545103724606),(1495,175929444253737),(1496,1035926876180766772),(1497,77380661434346622716108958),(1498,8855473082259450224692),(1499,139650191056927),(1501,8855464076159304409142),(1502,1144039658134380649),(1503,1026907584580100126),(1504,125352446664809),(1505,1026920778719633462),(1506,9298240002412830990441),(1507,138553766912117),(1508,1153054010657964239),(1509,119860794368133),(1511,120957151789188),(1512,100066161918015),(1513,125356406153333),(1514,1026919679208005684),(1515,1135032458745421929),(1516,6752265018737953939496),(1517,824257697989820468),(1518,25703202864),(1519,9445881510652762808527),(1520,9445881521099398504667),(1521,7261652348470038079608838326902822),(1522,1396180210076278806),(1523,175929444081696),(1524,89464347903039054343880711),(1525,6789217068525882196125),(1526,77380587633858430155210914),(1528,1117018059497611305),(1529,77078171589914098054824056),(1531,1396198906136027189),(1532,886415545467305669203459891301),(1534,13577312605488242302993),(1535,11437535333329435811878),(1536,93696104843578564000686087),(1540,77380661434355418943291554),(1541,15906603213),(1542,1396185707164639254),(1543,107599010140684363347304516),(1545,208924121661547),(1546,1711437685778686053),(1547,15302434957),(1548,1711436585663029340),(1549,1711436585662906427),(1550,1148557009375576286),(1551,136904567087273),(1552,13134604256868827963428),(1553,131956831363177),(1554,262463237744553761983627837444),(1555,108203214755541699262603271),(1556,886400735277397600362601693191),(1557,299617157098871729127997325380),(1558,11437841578103627202598),(1560,107598678076773038438522948),(1561,8412526037910505988148),(1565,14765711556),(1566,14020088513050675290157),(1567,175930383753248),(1568,108312969494662),(1569,175925820129311),(1571,71939646596753318401589398),(1572,16711999657),(1573,8412679160296561352741),(1574,1711436585663037499),(1576,62871780364728737918419079),(1577,1148557009375428796),(1578,2271899778577775274351287710793772),(1579,277332120402588641210264829996),(1580,8892375605650314944687),(1581,981902380337037398),(1583,572025877991522335),(1584,6004063715210746853849494853025800),(1585,14499618258134516482092),(1587,31133566412661804285370376),(1589,122060219670551),(1590,15302541444),(1591,87421308928054),(1592,4686036008453496299552),(1596,77380661366798129219485894),(1597,2941239),(1599,14093884496544365264951),(1600,140754200436967),(1601,140204444623079),(1603,1148557009912316094),(1604,14093884498193834369118),(1605,1040449725516660871),(1606,108202698242201285109932073),(1607,1080983771162443888),(1610,1616862088905768998),(1611,1396198901773951014),(1612,1144052860663341242),(1614,14093884498194169970782),(1615,26296165957179614920155153),(1616,1153061709319905485),(1617,72845455265533977341075596),(1618,1135026966690889852),(1619,628946084029563747881694118054),(1621,130307430326404),(1622,1396172513025081391),(1623,93696104915636158038458375),(1624,7674638256168252850309),(1625,9150566960191495512184),(1626,140202431144134),(1627,139653412757623),(1629,1116985626119446648),(1630,1035947774888738918),(1631,14020556928094456152101),(1632,16980582584),(1633,1139548160853377244),(1634,2072772),(1636,101167352135815),(1637,175930383720496),(1640,1044961022799061125),(1641,12349317270),(1642,122060220809399),(1644,101165808361605),(1647,1067474069577007261),(1648,101165741252743),(1649,14093884491596093440062),(1650,4353679326864830865430),(1652,118209849516192),(1653,12349341831),(1654,8892362075607160758441),(1655,8412544059460740776068),(1656,8892375604550803300525),(1657,1139532215585407016),(1658,1121496924476006559),(1659,1085497268072390820),(1661,1121526065091354820),(1662,14093884498192559169598),(1663,14430027926),(1664,139104932995301),(1666,12349530271),(1668,1153061708313157854),(1669,1126026915805282482),(1670,10920940906132227260433),(1671,887312493034512518),(1673,1794203),(1674,140204713017564),(1675,140752388325535),(1676,17114833132),(1677,108314244595845),(1678,89464348029142593159110664),(1679,125906699329705),(1680,9445881521099398504670),(1681,101167351267358),(1682,17114521759),(1683,122060555944017),(1685,981897982156111924),(1686,981897982156013608),(1687,435612607289646074475240797942137170837510),(1689,1071984270166999175),(1690,1153061708312993982),(1691,1153061708514320574),(1693,122060220711095),(1694,1153061707105099984),(1695,9445665315326499479702),(1696,1873563973359403112),(1697,4686036011203080994878),(1698,9408879933364501004454),(1700,1139548160517439645),(1702,17181909173),(1704,968375087236792486),(1705,118211594543254),(1706,15385147558008279416877),(1707,1720525),(1708,4686022498754260090912),(1709,175924880678944),(1712,132502493733004),(1713,1945624866401976412),(1714,11437445230550093045801),(1715,4353710854812276621334),(1717,15385134030717125566490),(1718,1153061707104641181),(1719,1720444885033271351),(1721,17114800360),(1722,136904768413877),(1724,1819524075560099884),(1725,140754199961781),(1727,1761437),(1728,122060220809351),(1729,940927525594490895382987841586),(1730,12349513891),(1731,1148538865957093530),(1732,14899929223),(1733,17181941948),(1734,140754468937957),(1735,140754200436965),(1737,65894242622850078675615876),(1739,16980304029),(1740,140204444147893),(1741,309519165997544756919495245870),(1742,89464975227449398050234376),(1743,1802387),(1744,1387175209375014932),(1745,1720477),(1746,175930383532063),(1747,107598678058758090038738980),(1748,1153061706366836926),(1749,36574359997418663529668637),(1750,101166412464273),(1751,175926021447709),(1752,1085464276951482504),(1754,31435797800010367656861704),(1755,13872514559911377379369),(1756,2072791),(1758,116010826244260),(1759,1085469776657326242),(1760,14315123785353289572356),(1761,963883583311110295),(1762,136904567095465),(1763,17114800309),(1764,1761439),(1765,38387859407305048609513501),(1766,12349218952),(1767,17181909175),(1768,10804756496),(1769,111225344837137533896097839),(1770,16980582583),(1772,118209849221256),(1773,8781690634858375987335),(1775,131956831748201),(1776,8523251547150365376681),(1777,115457101795695841719599151),(1778,2150190453584401461496005454520324),(1779,113945944440104512735600681),(1782,11363716826888799666221),(1785,623994323909329218578687262853),(1786,8855247872040303894580),(1789,1116980128896811128),(1790,1117014217448464504),(1792,1117012568382251128),(1793,1153054010523254929),(1794,1117015316825890936),(1795,77078356133923176580382879),(1796,1139548160853319900),(1798,16979828883),(1801,1135044010664435881),(1802,1135000024628928636),(1805,3023169),(1806,1144015472704266390),(1809,87970997739653),(1810,140204712976591),(1811,1148554259388268664),(1812,1121528260959649904),(1813,108203546837467422882717769),(1815,9408915964910768808070),(1816,71946818278980552635422414790740557830),(1819,1035927981732978822),(1821,9150670547930928742520),(1822,1153054010523623584),(1823,828762948696850579),(1824,100615448461384),(1825,126456051982423),(1826,8117553768722198667404),(1827,1121524411662205030),(1828,17614360195764928077432756408097587204),(1829,1139547059999326328),(1830,262463237929061735117369688068),(1832,14093884491596093382687),(1833,1139547610358267958),(1834,17114800297),(1835,1062975420302393508),(1836,9150666049822886010953),(1839,76775645027646455489609894),(1840,9150611947249232846885),(1841,119860593524808),(1843,140752254009501),(1844,9150242665829321703544),(1845,14020088513050473570349),(1846,8043721780620946448424),(1849,1130507972356915350),(1851,67103020796430335752716433),(1852,7637807818416556523665),(1853,13577312602188096577573),(1854,1044962122512277637),(1855,125358352932996),(1856,1387172460864380948),(1859,981897982156251268),(1860,125908712800453),(1861,1139532215585505332),(1863,120957017661573),(1864,1076481271180943520),(1865,92368641335345),(1866,122406174444905658178387972),(1868,9150346256867960963192),(1869,16980517024),(1870,1387164214258737193),(1871,950363987329343654),(1873,105015575683230),(1874,16980517009),(1875,139646433435735),(1877,36573843384974869593858077),(1878,14093884491596093415511),(1879,166648580784930822),(1881,1080963974248079414),(1882,8412417925680925843484),(1883,1080949680596918300),(1884,1144040757646008425),(1885,1035926878462746676)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2739457 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa0c3fd817919b1 0x37320c1c46b1126 0xa2444987fb00ce 0x60e0c188c1050a) (w 0x2d4c0d9c35b118d 0x41c03187fb081e 0x22d409881830c6a 0x3ec23688b90b06)) (q (w 0xe6603b809d0a4e 0x5e43fd890d0d59 0x1dc45c85830732 0xe6645a846d01f6) (w 0x29221d7c94b0891 0x58452443e18672 0x3ec31a8a2f0ff6 0xce423680771172))) (q (q (w 0xf8e36589d9107e 0xf8c2498bdd0d41 0x3ec33083390c86 0x2c5c45d89d9107e) (w 0x60c1cc88c10366 0x1b045ef41318262 0x2bd4682883e8307 0x22f44fb88af147a)) (q (w 0x34ac0c188c70cc2 0x109c3b08385116e 0x10cc21c8285084a 0x159c09880fb1172) (w 0x176404e807703ce 0xe343e588b68307 0x22d44ee85f11c56 0x22ec07d80771172)))) (q (q (q (w 0x3954463809d0ab6 0x71a0d9c1831126 0x6cc24982bd081e 0x22ec72a88c70cc2) (w 0x224c4d5855b00ce 0x22e432785830306 0x3ec04e852700ee 0x2ec43714183916a)) (q (w 0x22bc45b8333019e 0x10cc6e7841f084a 0x1b2c4ec883f0262 0x23042ab88bb0c86) (w 0x6ce249809d0306 0x22bc3c98d3b116d 0xe843fd83870506 0x22e40d98a4d145e))) (q (q (w 0x4c407d800700ee 0x11ac449809d0aae 0x230436589d9107e 0x19cc35741b38306) (w 0x136420b85ef1a56 0x28f432c41c782fe 0x138c0bc87fb070e 0x71c2548d2b082e)) (q (w 0x20fc0d988c702fe 0x11ac36589d91126 0x3ec09881831182 0x27603b88b9013a) (w 0x319c07dc989115d 0x22ec5d888b500b6 0x224c03b88b90aae 0xa0c6b9813188d6))))) (q (q (q (q (w 0x138c0bc81838ff6 0x1b0423584171126 0x2a5430b8d668367 0x23120e3c6350b06) (w 0x193406781c711fe 0x1dc45c8a3d0662 0x22dc0d988c10d82 0x1b0432c8161118e)) (q (w 0x2c6427141b3918e 0x6cc3fd42bd82f2 0x120446386c1057a 0x12bc259883f1a56) (w 0x6ce46384b70952 0x231431a8ad90cb1 0x124c03b88b90906 0xaf6263846d0366))) (q (q (w 0xe1e19c815f1491 0x2f6c32c84cf0201 0xe6604e88af147a 0x22e433089e91add) (w 0xe640d9849300ee 0xf8e0bc8e028733 0x2da200c2830f25 0x124c1a08d6f1392)) (q (w 0x20fc23588930366 0x1b2c1f187fb13b2 0x3ec15e83991182 0x195207dc3991182) (w 0xa0c4f388b70262 0x26ac15e83e30ff6 0x3ec46286c70cb2 0x1b1c50641318c9e)))) (q (q (q (w 0x4c407d88c50367 0x20fc19886e681f7 0x137426c816f080e 0x26540af883e8263) (w 0x11b4242888f103a 0x283446285830262 0x193c4d58541050a 0x230407d80771172)) (q (w 0x4c632c8dcf115e 0x60a15ec0d90f55 0x11ac44980fb145e 0x4dc46241838262) (w 0x1dc0c188c70f26 0x1fec14189d9107e 0x11ac44980fb145e 0x25c464b41838262))) (q (q (w 0x7cc1c6870f08a2 0x220c45d81c318ce 0x22dc45a8c3300b6 0x28f414183310306) (w 0x224c41f87fb0cb2 0x4c423589d9145e 0x4c607d80771172 0x17c20c1c0e30579)) (q (w 0xe3445d82bd93ba 0x21840c1845111da 0x20fc4fb89648733 0x19845ed8ab5115e) (w 0x1b1c4628399116e 0x1b2c46086c1118e 0x22e404e80fb0262 0x27a45d3442180ee)))))) (q (q (q (q (q (w 0x22dc267c6610672 0x231c36388c50732 0x4c436588c10d82 0x1dc45c809d01f6) (w 0x2743f1883e813b 0x22f451e409d8842 0x1dc45c86c7118a 0x193c04e89ab050a)) (q (w 0x1b2c46086c1118e 0x342429240778262 0x3ee1358232813b 0x70c3238bff04d9) (w 0x4c6438879d0e7a 0x190c19981c3154d 0x1e5c1d3426d8a6a 0x16427043998e7a))) (q (q (w 0xe9e25687850896 0x35ca210c3391451 0x93407d44ef8aba 0x3ee18186050c06) (w 0x121a077c0ef1471 0xe643f445178546 0xe66323869f0fde 0x2be431684690cf1)) (q (w 0x155e0b087d288d3 0x258a1abc357116d 0x20bc69545d593fa 0xfe405a862c8bdf) (w 0x1094219843508be 0x16544a740b589ce 0x34ac22fce8907f3 0x39f43d580b505ba)))) (q (q (q (w 0x139c44988c10e3e 0x22d475d854f0a92 0x2d65ea852710c2 0x109451b81410bdd) (w 0x18bc2c0867e8283 0x1764275899b0cc2 0x22ec31e80b5087e 0x13ac4cd862f0282)) (q (w 0x276c22645ef8bb2 0x16c20d87fa8be3 0x63451389b303e2 0x22bc27f88fd0386) (w 0x11444ce8379071a 0x50445d863d016a 0x17c446385ef1126 0x10941c183890306))) (q (q (w 0x17be74484a7116a 0x19e665a87ed0741 0x10942f781831aa5 0x8046ec45ef8712) (w 0x80627f85ff0406 0x266c317843f14f9 0x10cc23682010b02 0x232c53383f10f56)) (q (w 0x22ec31e84eb016a 0x17c446385d90282 0xde42f784250706 0x8061c4818308a2) (w 0x802101c4fb1d11 0x2b52100c203095a 0x216a101c8d700a6 0x25ec4b643798c5e))))) (q (q (q (q (w 0x17be03b88c289f7 0x17c61fa83f109f5 0x155a2ffc33318fd 0x10fc5b846e38512) (w 0x32ba373c62f0c76 0x12f460e471f984e 0x154416e472b8b8a 0xabc07582e485bb)) (q (w 0x1e0e1bc881c8ec3 0x2bfa3d5c3391a85 0x3a1a3e9c1830056 0x279c57f8d5708ba) (w 0x109451c8b971aa6 0x37d445c47d38fa6 0x1c456d8d610cfe 0x5e408382ff090a))) (q (q (w 0x19443e489730c9e 0x22bc3c186410c5e 0x1fec0b08b448f07 0x1cf416986170f06) (w 0x190419886510fa2 0x3143e9862f115e 0x37c41f80e50306 0x23120c1c5ef016a)) (q (w 0x7b40c1c1831b72 0x10c42538e888f07 0x18bc4628e8b17a6 0x157c10047fb884a) (w 0x142c0e18bb51126 0x182c31d80b50a22 0x8065e981411176 0x18bc4628e0917a5)))) (q (q (q (w 0x14443fa88c08a23 0x283c3cc87c70fd6 0x1144457838d0402 0x3a2433787fb133a) (w 0x60c2128e8b0862 0x18bc4628783118e 0x5065e981411176 0x60c0a084251aa5)) (q (w 0x20740af88388283 0x10944e08a0b107e 0x231c05a81830fa6 0x2d62f781410f06) (w 0x39120a0c47d156d 0x2df410d418388fa 0x18bc0fe420199c6 0x86e35d8ca083fb))) (q (q (w 0x1acc5f6826b14b9 0x5dc26d45118cda 0x1e0e35d85108cdf 0x1f4e3c5897310bd) (w 0x1fae0ba80091161 0x126c6bc83cd0e4d 0x327434f867f0d02 0x1cc44c787e1171a)) (q (w 0x1fee33086450e52 0xc0e18182410685 0x18dc54c8617159d 0x25cc3e887310687) (w 0x27b41f7481d8f92 0x20fe0e8891287df 0x18c43038b65128d 0x2804328860d0c12))))))) (q (q (q (q (q (q (w 0x1d1c3a58971131e 0xacc5f3885f8c7e 0x21860e889531156 0x21c619a832b0db1) (w 0x1b7a447c6571245 0xb6e15382c505b6 0x2ccc135c26b05d1 0x3ac56a46df83b2)) (q (w 0x148417483fb1127 0x18b4185800f0a46 0xb6c27382a70852 0x10a43168af9060e) (w 0xb2216dc2a709ce 0xc1e0d584ff049a 0xa9c27381d90466 0x1b7a457c2db002a))) (q (q (w 0xfec18382331126 0xb6c45785230a42 0xa9c273800f002a 0x3a244d18012802b) (w 0xba4185862d084e 0xa9c28e8ad500a2 0x139c62c8cf10466 0xdca16dc5c10316)) (q (w 0x1df2185c5011596 0x1dfc3b685ed1602 0x148c0ee830b035e 0x62c273801505b6) (w 0x7741858c4109fa 0x5427382db0a46 0x6bc18542db8316 0x148428f81dd06ea)))) (q (q (q (w 0xdce0c5801509ce 0xdd618581af0a61 0xba4595830713f5 0x77429180510dbe) (w 0x5415384e706ea 0xdcc16d83730316 0xc2c6208afe8317 0x2c273818b002a)) (q (w 0xb6e1ce86f8802b 0x56273818b002a 0x25c1768e3f1651 0x540058519054e) (w 0x6ac18d82c8802b 0x15d40ec826a8317 0x5400582a70466 0x541768aba802b))) (q (q (w 0x35c27382a70f72 0x76624f86a4802b 0xa9c17680e116b5 0x9ac04b853084d7) (w 0x2cdc70e4015802a 0x13f2135c2a71576 0x20ec48843079d12 0x244a185c87d1152)) (q (w 0xdd6491837388a6 0xe760ee839b1a89 0x1bac1b783710f79 0x8e42dc87a70e4a) (w 0x116412a85df079a 0x2dc45668c1307da 0x2eb434f835f0ca2 0x263c3a487c90fc2))))) (q (q (q (q (w 0x18ec39489f50e62 0xdbe330862f0cf6 0x17741f6845914ad 0xd7c5d6869f04aa) (w 0x263c3e887510c76 0xf3433d8c130f8e 0x18bc5b88661159a 0x34b212ac7c912e6)) (q (w 0x27ca1b8c4750902 0xa0c2244501855a 0x14760b784a48a33 0x19fc3c083cd14a9) (w 0x198431d862f0dce 0x1d44330868108b2 0x263c3e489730fa2 0x18bc31d86510f8e))) (q (q (w 0x15d60f78d4307da 0x268205cc5530171 0x16e631e81810b76 0x73616981cd05a9) (w 0x8e61af82390cfd 0x219a2ddc16f158d 0x2e6a2eec4750902 0x26945b845df82be)) (q (w 0xfba2f6c33306be 0x39443b43ef8c9e 0x3be25880ee8d4b 0x363236fc1711cf1) (w 0x10ac3c346eb8d8e 0x17c625e85f08857 0xa5a0a0c4270281 0x1934600414b8296)))) (q (q (q (w 0x166e35d859a852f 0x1daa35dc637159d 0xc0c07d46f98a66 0x13ee25e84fa81f7) (w 0x92392c57318ad 0x192c2784025853a 0x5a60b486d689e3 0x22fa36bc5331581)) (q (w 0xf6c2eb476b8c82 0x9ae6c2826a87b7 0x1c7a2ebc6351361 0x18ec1d4471f8c96) (w 0x34632680d08753 0x17221e5cc210795 0x332c46745c98c92 0x14dc49e476d924a))) (q (q (w 0x14ac498477d9226 0x14dc4694781927a 0x91409c4787919a 0x4ca09cc7ff0266) (w 0x4ca122c17b19be 0x19cc5f047a792d6 0x14e449e47b98d86 0x171e4fd85c68f7b)) (q (w 0x14823ffc00b13f5 0x97e3108a9304be 0x20aa41dc4110809 0x254a43bc8250a6e) (w 0x14c243ec9130a92 0x153c4554893801a 0x8845b548af9226 0x22de3618a1e9163)))))) (q (q (q (q (q (w 0x22e633184590d01 0x398a448c4851121 0x305245dc4130832 0x72a45fc7e712e6) (w 0xfc4c789c50bfe 0xaf43eb82790502 0x241c60a89cd045e 0x242432185ab1c26)) (q (w 0x243c48581e71892 0x1b1c48986610d96 0x22d417d835b122a 0xbec43782309183) (w 0xe62437c8b51182 0x21bc32c48c18666 0x3602437c8b505f6 0x120473148b5895e))) (q (q (w 0xaf446848c388ea 0x1952463c8dd11be 0x1bac2ec81371c8e 0x74449d86c70366) (w 0x762465cd971232 0xb5c46e41d98672 0x194216bc0c501ba 0xf5465248d78c82)) (q (w 0x287c59384dd0ce6 0xccc69f895b096e 0x24f247ec16f064e 0xfd41f88d650a4a) (w 0x19cc1ad8ca515d6 0x11d465248ff8c42 0xf5447f86af07ea 0x5bc25b8a1f09ba)))) (q (q (q (w 0x193447e8a730372 0x1de6a6807691ff 0x24c214cc4ab0531 0x9b449e89bf19f6) (w 0x10641e98953171e 0x32944ad83d7082e 0x137455e8493096e 0x24035426d853a)) (q (w 0x2540a980ff109e 0x32941fb84131a7e 0xa6413684c507aa 0x373c46e816f11fa) (w 0xbec4628aeb05fa 0x1f2c447426d810e 0x104420983f1171e 0x11d42428ca5106a))) (q (q (w 0x223a1ebc4c507aa 0x6142188835084a 0x105c20c83d3171e 0x2af44be8ca487ef) (w 0x204464f8922898b 0x5e426688351472 0xfdc262817501ee 0x373c46e885707ae)) (q (w 0x21c17d88c515d6 0x196407b84e107af 0x12bc3608a391a4a 0x13162f884e087ef) (w 0xf5626e83d509c1 0x21a266c1791b59 0x2ba432b484f95d6 0x138c447c83502f2))))) (q (q (q (q (w 0x1dc1eb84811cce 0x12cc2548857194a 0x23f642786c1096e 0x254c46282851711) (w 0x213c043888305f6 0x215c5d282d9127a 0xccc166884f03ce 0x3472486c8fd12b6)) (q (w 0xa144df49478a8e 0xeb449e888312a6 0x252e14e8333109e 0x23144a589c71261) (w 0x12d4652808705f6 0x23f44ad890d0956 0x3294208895291fb 0x137428984810b56))) (q (q (w 0x5bc3cc829909c2 0xb646b288570e72 0x24f40e1853b071e 0xd44a589311626) (w 0x23f4326884f03ce 0xb6617d88c50666 0x147c49883ad1279 0x9141f883f509fe)) (q (w 0x109c3658653194a 0x136c26e83d30c4e 0x12140c284330272 0xbec46282d902ea) (w 0xccc47e884f03ce 0xc9c6d442d9810e 0x215c16b88fe875b 0x1dc326884f0af2)))) (q (q (q (w 0x224413642d78d82 0x16a44bd426d943e 0xe3c2898389086a 0x24c46b989130a4e) (w 0x3543b7801b004a 0x193425b826d01b6 0x2b0c42781c300ee 0x9616b87390f32)) (q (w 0x12cc25484811949 0x3dc16bc4e109c6 0x24c228fc65907ae 0x2c4c141805b1b6a) (w 0x2f2c489893d1022 0x35414c876f004a 0x3dc2938a1f01b6 0x196432a851f11ba))) (q (q (w 0x248c03b884f1b9e 0xf5c16b402587ee 0x223a16bc02504da 0x237442b82d702ea) (w 0x1dc4278dcf04da 0x9601283f71246 0x21c17a82d911b9 0x944ad89231226)) (q (w 0x9b616c8912804b 0x28dc1d380f71aa5 0x279c23a8481194a 0x960128659084a) (w 0x12144f3826d1245 0x21c17a803511ba 0x9601286c112b6 0x2dfa136c6251379)))))))) (q (q (q (q (q (q (q (w 0xe2457f42d78a6a 0x944ab8bc705b3 0x1cf4507896e874f 0x38521ebc7d10f8e) (w 0x5bc08343f793aa 0x1cf43a883c28a3f 0x172665685c88787 0x250a312c1930db9)) (q (w 0xdcc4ab484f81ae 0x18ac59c488f804a 0x4d609a88c5972e 0x1dba427c84f11b9) (w 0x248a3b7c0e301b2 0x23fe3b788fd911e 0x244c2298dc91245 0x1b32486c2fb12ae))) (q (q (w 0x12b406284e103da 0x21841b289230ed6 0x215c1988957115e 0xa1417d8763121a) (w 0x250e17b88ab12a6 0x138c5e788f30d99 0x20d42428e8f09b6 0x250c0b0815f1022)) (q (w 0x215c17d888d076e 0x279c1ba48f3921a 0x250e01289570902 0xa5247ec9e711f9) (w 0x13dc2d3429584c2 0x10d414a86010c06 0x28bc35a897b1d46 0x104436184b30b8a)))) (q (q (q (w 0x18343058b62852b 0x70c3208de70ca2 0xb3c1d38a2089ef 0xe3422880c50ede) (w 0x255c320895b09ee 0x23ca1d3c1c3004a 0x25b414a80f700b2 0x299c49e83a703da)) (q (w 0x248c2128a37095a 0x22bc42b8331111e 0x1d8c17b890d1156 0x3294012895705da) (w 0x1daa02cca811286 0x248c1b281ed018a 0xa544a98861050a 0x250c65282cd0662))) (q (q (w 0x255c45788ab1502 0x2da227bc13b004a 0x2b841638861047e 0xa9c491884f01c2) (w 0x13dc46e899d04d6 0x22bc41a888d02be 0x3294259802512ae 0x12143998a811286)) (q (w 0x40211fc05911fa 0x1640b7851f026a 0x4d411f8856826b 0x41c46288fe847f) (w 0x24f227bc0590202 0x109451b88dd074e 0x2dc42f8923133a 0x5e426488110672))))) (q (q (q (q (w 0x22bc11f895b09ee 0x944ab82b31156 0x23f45408943194a 0x20e211fc13510ae) (w 0x254c4758bc70f02 0x1d2c4c78a010fea 0xe9e49e8da50e8e 0xe9c4ad85a312d9)) (q (w 0x223426a88b113a6 0x57451b802512ae 0x237441a84cd1022 0x223c49184ad19aa) (w 0x5741fb810682bb 0x10942568a671a1e 0x8fc447892315fe 0x121402c813510ae))) (q (q (w 0x2a044a18ca511fa 0x2e5c0148dbc80b3 0x5760ad87da826b 0x8fe06c842d16f1) (w 0x19043288a03016d 0x139461543a78662 0x24621fbc6310a56 0x29443d7442d802a)) (q (w 0x1d8e144844889ef 0x2d62f780b506ad 0xd5e2d781bf0a19 0x160c20589df06f9) (w 0xe161c2843886fb 0x1e9c112824b14b1 0xa32205c43912fe 0x1cc3ec428d8522)))) (q (q (q (w 0xe5c2568d3a80e7 0x17be23686e68523 0x15aa3b5c7510ec5 0x1dbe27e85030352) (w 0xb3a3c0c32f0db1 0x70c29c8de718d6 0x1ebe3e8873d0666 0x132337c4850cdd)) (q (w 0x18f4216404d87fa 0x2cfa1fec9211562 0x1b411e442d8966 0x1b62c7819104fa) (w 0x316a11ec3c91541 0x4a13ec4a90966 0x33c21e4c42b0f0a 0x1aca3ecc4e70aa2))) (q (q (w 0x1b2450c47f58ce6 0x217e176826a909f 0x3fc080806905fd 0x257c19783aa90c3) (w 0x1c1c38286f30186 0x2b9a1d5c023033a 0x10a4636447d88fa 0x27846f18c548de7)) (q (w 0x1c1e4b1869f07da 0xf0e39883c314d5 0x14c2447c4bd17e5 0x2cec58748af9916) (w 0xe16240838491d7 0x2d2479c0e31915 0x3d446247338e66 0x145e152851681eb)))))) (q (q (q (q (q (w 0x231615382ed058d 0x392247ec0d50a61 0x19044c382d504ae 0x343c57f4257853a) (w 0x24360e8895291ff 0x250e07880eb0a61 0x169a21fc43f03f9 0x18cc21f494b87be)) (q (w 0x18fc31e891892cb 0x25ae11d82b492d3 0x245a4b6c1d11231 0xbf45a5496f83a2) (w 0x13fc126824e9337 0x4e427f424f92ce 0xd40ba8485048a 0x154c27386cb12cf))) (q (q (w 0x266e4cd8b4b1626 0x2d2c4cd82b31479 0xd7c4d28acc9337 0x2c4c363899a9347) (w 0x26c602881589337 0x1fd24d9c6171599 0x2edc1e547f58952 0x1e2c3a3898f00f6)) (q (w 0x4dc46e43cb8e92 0x312444a88d91166 0x23724dec99b11a2 0x236445989c99b72) (w 0xe5c27d49cd91a2 0x273446744fb8b96 0x22544cd8a3d137a 0x346c57f49bd9892)))) (q (q (q (w 0x2d24e6c99b1482 0x196c46e88b30452 0x22544de8cc10cb2 0x2c4cd88d111b2) (w 0x8c46bd42299892 0x3124118c00b05de 0x2f6408349bd8452 0x1fe40bc82f50eba)) (q (w 0x30543ef87b70d5a 0xbd41ad889b115a 0x8a44de80b51166 0x3414425475d9892) (w 0x24cc4e689170bbe 0x20a411482f506b6 0x177c42549bd9336 0x26f407280dd122e))) (q (q (w 0xbd41ad89331052 0x2c4c0899b0452 0x227c142822905ea 0x177e624899b0eba) (w 0x20a23aec9b30571 0x106469649b39166 0x27366ea8024937b 0x214a2efc2290bbe)) (q (w 0x38a457a89d39a0a 0x1f9c212891f05ea 0x27524ecc39f13ab 0x27564ec846d0bae) (w 0x2bd44ecc6d110a5 0x335428c891f101a 0x276e24284c71062 0x10ca4ecc9d91019))))) (q (q (q (q (w 0x38a445389d513b6 0x175a4eacdcf05ea 0x27522ebc39f08da 0x229c2eb87490fce) (w 0x2d46ea8025155e 0x177c11888a7125a 0x8a61148c491336 0x248a118c943115d)) (q (w 0x18c29845df9166 0x4040838ceb01ae 0x1e2c4b98ab8915f 0x924cdc5830c6a) (w 0x2d24eac1371166 0x220c11449db9aea 0x277e6a98b6e8453 0x49a4d3c9a70169))) (q (q (w 0x9342d34127850a 0x27a602e83768b4f 0x10ca4f9c0ff1c46 0x6dc4fbc2fb1b7a) (w 0x24cc09b8a1a9407 0x259c5894a0d83ce 0x22b450685531696 0x6cc49286271892)) (q (w 0x280c05a89e70866 0x2dba4b3c88312aa 0x10bc501c475146e 0xd40834a1192ce) (w 0x312409b848509aa 0x31b40158a11124a 0xac2508c967085e 0xb34133800f05f6)))) (q (q (q (w 0x32646858af70452 0x169411082251656 0x2e45a584ff0d16 0x6dc50884e70aa6) (w 0x3e4b383d9085e 0x22cc05cc2fb0169 0x6cc4ad426792aa 0x156c49988ad04ce)) (q (w 0x3c32a86591626 0x283403b400f9106 0x156c32a426792aa 0x3c4ba8267115a) (w 0x2492133cc81036e 0x99e007826715fe 0x10d2158c00f15fd 0x283405a43d9801e))) (q (q (w 0x61401a88ad058e 0x6dc00789751892 0x99c36382b1124a 0xf64315888312aa) (w 0x99e47e8100801f 0xe2158c25101a1 0x38c29843d98666 0x16a432f8188885f)) (q (w 0x11120c4c6b50d66 0xb3a2adc333065e 0xb3403d82d30a2e 0x8a4199800e8a2f) (w 0x259e2e58d348d17 0x25d63b18e1b0d59 0x20f442989d51091 0x275625784b71096))))))) (q (q (q (q (q (q (w 0x212c41e818910a5 0x34b445987408313 0x6240b783d5191e 0x2d44ea8c87004a) (w 0x2c4c4b383311a9a 0x8a436087f51906 0x626624868b064e 0x61e3e981871335)) (q (w 0x86413989bf0b21 0xfb43938a570f4a 0x35bc34f8459079a 0x5e45c1835c8433) (w 0x1a44271468b82b6 0x1ddc0d946918906 0x27542bc891e8e83 0x1d2434584dd095e))) (q (q (w 0x3a7439489f512e2 0x8a43608c83125a 0x304c10c8acc8eef 0xf0c3f087ef16e2) (w 0xb3403d86470cc2 0x27210cc637053a 0x323a04ec5cb07e2 0x13841ea85f1067e)) (q (w 0x1b04326891f095e 0x12dc5af891e8be3 0x11d464747a5895e 0x1e9427083d5013a) (w 0x17c453982d30372 0x27d44b887490d16 0x1ddc4968e9d0e52 0x320c360829d059a)))) (q (q (q (w 0x1d040128219001e 0x141c11481891892 0x86400786c11626 0x1d0401282290a0e) (w 0x220c453409d8312 0x23b204ecc49013a 0xbec34b442f885e 0x3124005809d016a)) (q (w 0x31240058696813b 0x1cf45fb81008be3 0x238c54a87e102b6 0x1a2e31b86610b06) (w 0x29d42d881c111e9 0x25c44fa8d6f0bfe 0x1f843f780b10b63 0xf0c5c487470e92))) (q (q (w 0x24a444f8285175e 0xa7431b80390d16 0x1ec5a585f1016a 0x8a4323809d059a) (w 0x6243a080250cc2 0x15c42d845f19892 0x1d243f087ef0162 0xf0c5c489a30e8e)) (q (w 0xb3403d8285175e 0x18dc14e86610c8e 0x5d409c45b18072 0x154c58984ff006a) (w 0x1604236889f09ce 0x19845668681182a 0x9417d80b50c6e 0xadc6f18ade8273))))) (q (q (q (q (w 0x1cc44c78c0d14ea 0x4e43f087d70e7a 0xa7431b80390b62 0x19842f882fb016a) (w 0xb3403d85070c8e 0x1d04012809d0452 0x137209ccc490312 0x227425786d306e2)) (q (w 0x3a4c13c815b01a2 0x238c4d18a950fc2 0x160c31b82cd00f6 0x9e401d83a485f7) (w 0x29cc16982b70572 0x1cf4398835f0afe 0xa74166807b0ea2 0x12a44de43a58c6e))) (q (q (w 0x5e426e84e3157a 0x1fe4356889a8aa7 0x1f84474846d0aa6 0x183c33283a50f76) (w 0x228c44f858305f6 0x353405a8b130a0e 0x121a17dc2290d82 0x199453982d30162)) (q (w 0xa74166807b0c1e 0x1bc409480c2874b 0x2c424386cf0e36 0x1ec53982d30382) (w 0xadc0c983a5059a 0x27d435d86370572 0x245a061c971053a 0x11b4061864d13ce)))) (q (q (q (w 0xae40c983a50d02 0x27d44b986bb056e 0x1d1c3a4892912e2 0x18dc17d8baf1166) (w 0x2c4c6a680b5053a 0x27409c800f0d82 0x6241148741004a 0x23fc05a400f9892)) (q (w 0x10bc06c88ec813b 0x4a62138a7e8187 0x4e64b98583030d 0x39320c3c3330431) (w 0x1ec39e83c3052e 0x62614e864d059a 0x5b46708cd904cd 0x18d45368acc8433))) (q (q (w 0x61e33d81868453 0x31b2133ce8915fd 0x346c942978c4e 0x9be315826e85f7) (w 0xe9621987711b79 0x5e00b80131125 0x10be2e584bd14b9 0xbea2a9c9710a2d)) (q (w 0x167c13e40138026 0x1b1c43989990a22 0x11ec246801685f7 0x1e3c3f0822888f7) (w 0x18dc15b872f0e62 0x123619886b88453 0x15fe31b8ded0cfd 0x322217cc2f90169)))))) (q (q (q (q (q (w 0x4ac15c45b1917e 0x18dc14e824916e2 0x19963308a968be3 0x3304487814b0049) (w 0x242417e886f08d6 0x233472a8915001e 0x27140e5468b983e 0x1f5c13c8281131e)) (q (w 0x2b343e0822f007e 0x19842d5814b057a 0x21c4878907153a 0xbf4437846b0d16) (w 0x242c48489150c86 0x8be72a81e7001e 0x367a13cc28914b5 0x70c3494281890a))) (q (q (w 0x1a4e6b988ac8d17 0x87234bc3290f01 0xb4c36c81c90162 0x1d1c4b88cad14e6) (w 0x674381869706be 0x18dc15b82b90046 0x10c210ec64b053a 0x1f2a356c3711d12)) (q (w 0x88a2fec00f0bfa 0x303a111c00f0952 0x3a2461d46b98a52 0xb1616280b48d9f) (w 0x39da201c4c10805 0x12cc1b844c18982 0x1372378c4e109c6 0x10441b88d2d0952)))) (q (q (q (w 0x39b2378ca430de2 0x12141c184db0252 0x57c3fc881b030a 0x10ca381c15b02c2) (w 0x222c51b874186e2 0xde44554777884a 0x1b9c45647819036 0x12143c0883d131a)) (q (w 0x22ac3bb89e708da 0x159a3bbc4250f9a 0xe244568693052a 0x3640af87690df6) (w 0xf246a9881b018a 0x355c2368371090a 0x1ddc4548433086a 0x20f433d8425059a))) (q (q (w 0x16ac00788a0852b 0xf2645688a70d9a 0x1b7424b849d0769 0x1bc37e81c9072a) (w 0x1cd439d89cb04fe 0x33c32b80c1017e 0x206c57e85790662 0x5d444f883d0ff2)) (q (w 0x157444d816f02f2 0x228c44b86550de2 0xa7431b800f1142 0xbd444a864f1356) (w 0x105c427406f86b6 0x12762128d56892f 0x388a36ec6370dc1 0x12e433c46e182da))))) (q (q (q (q (w 0xaac05a46798782 0x196c27c8cee8557 0xe9421984390c56 0x2d432789ab13ee) (w 0x1bf617a8cc889f3 0x2e72210c1610841 0x774292473b82de 0xc6618c80b48ed3)) (q (w 0x2d20cfc19f0169 0xbbc05a42c7858e 0xb2616480b485df 0x2d2165c2cb0169) (w 0x69405a42f785ee 0xbae17580b4834b 0x2d2176c2ed0169 0xafc05a42a7854e))) (q (q (w 0xaa615480b4857f 0x2d218ac3150169 0x6ac05a41a7834e 0x6be0d780b48357) (w 0x6c217fc2b305fd 0xacc19141b18566 0xc7618e80b48647 0x2d218dc31b0169)) (q (w 0x2aac05a47819546 0x1eee55d80b48f4b 0x2d23e0cae10169 0x387405a47d394ca) (w 0x213e53b80b48feb 0x2d2441cb390169 0x2d5405a488b96da 0x3ce07980b49127)))) (q (q (q (w 0x2d245fcbeb0169 0x347c05a417d82fa 0x238647080b491db 0x2d21b4c3690169) (w 0xacc1154097812e 0x23d65d980b48457 0x2d247fcced0169 0x1e405a43138626)) (q (w 0x124624880b480f3 0xc824c6ca910169 0xee405a43218566 0x239647280b48773) (w 0x2d2099c2b30265 0x366405a499993c6 0x9ae13580b49337 0x2d23d3c2b30f4d))) (q (q (w 0x5405a418b8316 0x9161598244802b 0x2d2092c1250169 0x36f405a405980b2) (w 0x102e159840a9347 0x2d209ac1350169 0xff405a48c5918a 0x217e42f80b487fb)) (q (w 0x2d2159c2b310c1 0x1f6405a40f581ea 0x9be13780b48fb3 0x2d21d2c3a50169) (w 0x33c24640b59b8e 0x258c1f68150891b 0x9a2430c6610d3e 0x1f3c3db87c7131e))))))))) (q (q (q (q (q (q (q (q (w 0x10fe31d843e84d3 0x1ed43bf49ab8c5e 0x329c74885248f6b 0x189c0ed81dd0736) (w 0x272e3198838937b 0x1d224eac1390e91 0x2a524f1cbe70dba 0x118408e49f78b06)) (q (w 0xce414485d488c3 0xeec1db82668bab 0x1f9c4b98c15125e 0x5ec72b426792c6) (w 0x140a506c033086a 0x18ac15f843707be 0x183c0fc42bf8706 0x121c5f486da83f3))) (q (q (w 0x121e0e18a8687bf 0x215432b876911b5 0xe6e09180950736 0xe6c1df84290f99) (w 0x27d44b9875c8737 0x11bc00846db8c6e 0x4637381ef1a86 0x4600884710dcd)) (q (w 0x32323b4c493145d 0x1cf450782d10c36 0x1da508c7d10f8e 0x12bc2624a198d96) (w 0x70c3258a10898b 0x21460c788509423 0x1b1c36585df123d 0x2b341e685909437)))) (q (q (q (w 0x28c22c8c6370d02 0x22741f7862f0a9e 0x288648289250cc2 0x247c42484211249) (w 0xbd43ad8d0506b6 0xb1a511c00f1232 0x29d44eb80b90536 0x2d431b87d4944b)) (q (w 0x25cc4b88a25124a 0x70c0f987110e1e 0x1bac4918a23119e 0x15400789190506) (w 0x2414402853b113a 0xac033887b113a 0x2400789190052 0x40c0b780f29447))) (q (q (w 0x146c40240f3820e 0x245a513c533099a 0x375460f892312ea 0x5d44028b7b104e) (w 0x41c08184cd02de 0x8bc23582fd123e 0x10844cd89249463 0xa0c00789190bbe)) (q (w 0x262448f499b9246 0x2dec4028dd51336 0x40c0b781791092 0x2626518889d020e) (w 0x2e446780a71d39 0x3c48c898905ea 0x2626518889d0036 0x266e4c486eb122d))))) (q (q (q (q (w 0x2bcc06289ad1091 0x32fa51cc29d05aa 0x27d44b98a6b0712 0x245c31b8a390e6a) (w 0x22740e1864b1312 0x248c00789191462 0x3cc4454a399336 0x233a003c0070172)) (q (w 0x262448b80071472 0x20145c18420800f 0x21240bc891f124a 0x16ec083875b06b6) (w 0x266c491800705ea 0x3c48c8989122e 0x316a003ca31113a 0x286c6e740f387aa))) (q (q (w 0x245c01487a50843 0x1c033889d1446 0xd6c51289248b77 0xa0c0f9870f12e2) (w 0x21ec402802900aa 0x70c482853b0012 0x19c44e85bb119e 0x16ee0078919000e)) (q (w 0x312c31c80a714d5 0x16ec17a80b9119e 0x19c511889d122e 0x3c48c801b000e) (w 0x7c40108886800f 0x1cbc0538ac30f1e 0x6e29781c31d3a 0x312c00d8421119d)))) (q (q (q (w 0x245c0078919113a 0x375451389228037 0xbf4117800f1232 0x2492010c46b123e) (w 0x11ac48f814b1caa 0x84467800f1232 0x8466089228043 0x248448b801b05fa)) (q (w 0x247c51380868037 0x3c48c822f08d6 0x247a010c0b9122e 0x246436581310b56) (w 0x8444e8659001e 0xd6c49289170666 0x27745fc40218172 0x248c1728527123e))) (q (q (w 0x1a9415389db11ca 0x190c01088cf1baa 0x6c05c835b124a 0x2484003800f1232) (w 0x32540fc401b922e 0x8619983990c2e 0x247c5c989250b56 0x233c0e1875b06b6)) (q (w 0x29e00789191b9e 0x1ce41cc879903f1 0x4c61998a750b56 0x4c4492848305f5) (w 0x70c680891f0a6a 0x7c60078919113a 0x224474484130815 0x61458184850502)))))) (q (q (q (q (q (w 0xbee277822302ea 0xe664ae89cf15e5 0x254209806b01fd 0x12dc50f83d518b6) (w 0xe64424899302de 0x13bc11182fb104e 0x70c3258007124a 0x233c0f8800f1232)) (q (w 0x227405380b91b9e 0x102e236831685f7 0x198451d8a4714be 0x248c31b82fb0666) (w 0x29c05c829d03e2 0x24646e788cf0386 0x2302053c89d001e 0x5bc3da41f18386))) (q (q (w 0xb8c1738849055e 0xbd450283270672 0x16ac0f888cf0d4a 0x247c3308535050a) (w 0x1b043658923124a 0x246444e80a70d8e 0x248400d8007001e 0x1e490801b06d6)) (q (w 0x370200dc3311091 0x264c08040a78d2e 0xdae5bd810085f7 0x108619381f71ac9) (w 0x2f3a235c55d134d 0x16ee2418ceb15b6 0x18e61b4887f020d 0x233a34bc8731301)))) (q (q (q (w 0x248c352862f10b6 0x24142a785bb0202 0x18e444e800710e6 0xdaa2ddc697104e) (w 0xdae09d85bb012e 0x132c31787cd1245 0x20142a7828300b6 0x18ac3bf8ce1120a)) (q (w 0xb144cc818d035e 0x1c32783fd0596 0x18e64c987e28b77 0x212234bc849035e) (w 0x55c51646398c72 0xc940978a2102ce 0x1a3c23682331246 0xe241dc8437049a))) (q (q (w 0x268c16382a90c72 0x79c2dd86971126 0x4be424800710e6 0x23fc126868f0b49) (w 0x268c1c483b9086e 0x69c44982c7057e 0x55c4c9810282af 0x2274476836910fe)) (q (w 0x293c6b3412f825e 0xb1c43f83310536 0x23840d38369119e 0x56c003864f07fa) (w 0xde20abc12f06d6 0x241441389230a9e 0x268c46789810f9a 0x4bc0038873118a))))) (q (q (q (q (w 0x27aa0b3c157113a 0x2014141805b0bc6 0xdac003854f02f2 0x6340ab889d025e) (w 0x34a097c90502ce 0x275c167803d054a 0x1bdc0e185391422 0x1f4439e871d0e4a)) (q (w 0x17841de403d8666 0x2062069c64f122e 0x63c0c9861b06ae 0x374a0abc2b50572) (w 0x109c009416784ea 0x27ec35840138852 0x4b609680a284eb 0x34b215fce891cfd))) (q (q (w 0x1621b4cb431486 0x18cc317836b9b72 0x26742568740886f 0x16ee2128777112a) (w 0x34da2f0c17109b5 0x4c21945e38d86 0x1a3e21c83d30c73 0x16ee2dd87911139)) (q (w 0xae2164c1ab0591 0x3dc2fe46978c66 0x12bc1ad86c103da 0x16ec45488ad0bfb) (w 0x267414a88948def 0x1094007844d01be 0x16ec4548db91156 0x1d445838368852b)))) (q (q (q (w 0x258c2b387ef0d96 0x20f419c84a70d5a 0xa5424984b1095a 0x190c6dc88ab084a) (w 0x22a400788a10dee 0x121401a42958b76 0xa5432a865b13ce 0xa562dd88a91b72)) (q (w 0x1cc43fd87e11cd5 0x13e21b4c6370cc2 0x1be4305868108da 0x1fa44b987971136) (w 0x22540a585ff0fce 0x16ac3308295113a 0x16ec454800f1142 0x16ec39d88a88d5b))) (q (q (w 0x1a3c26d46ad8d5a 0x345a347c1710bb6 0x1bde2dd88a90d96 0x104437cc16f09c1) (w 0x229c36586f706e2 0x1ab62dd88a90d5a 0x1ab445686c11a2d 0x87237bc5bb1152)) (q (w 0x8d43a480b513ea 0xd243fc8449112a 0x104c74984eb069e 0x138445385671b52) (w 0x1bdc1b8816f0de2 0x1a4c36088911036 0x217445186ad115a 0x22a400788a1112e))))))) (q (q (q (q (q (q (w 0x1b1c504421d8b76 0x16ec454821d004a 0x229c24f85d4843b 0x22ac36086cb115a) (w 0x123444a8dd51b9e 0x56c0bc84f90ff2 0x228414a889d0c92 0x20f42dd88a9001e)) (q (w 0x317c44e4349843a 0x226a224c8ab052a 0x1124381889f1c56 0x229c57a87e90f2e) (w 0x1b0436588ab115a 0x22841a484dd0d8e 0x22a414a889d001e 0xd2610e883d0b76))) (q (q (w 0x2d417a848d1129 0x228414a889d0c92 0x16ec454835b001e 0xa5444e8c5f115a) (w 0x121440d88ab02be 0x87441e83490906 0x22a42ec81b2843b 0xffc2fd43498b76)) (q (w 0x164c43c8cf307e6 0x229c362821d0aba 0x4dc2dd88a90692 0x30321a4c295113a) (w 0x1f9c39e873f087a 0x16643308cfd0fde 0xa5444e8649115a 0x139431a821d0926)))) (q (q (q (w 0x16ec454800f1142 0x225414e83491156 0xfcc037820e87e7 0x22740078dcf00ee) (w 0x22a41a488ab052a 0x38c2037c89f0b76 0x1fbc0e4873d12be 0x18dc14e8d6f14be)) (q (w 0x373c03b88950b32 0x228444b88ad0cc2 0x22742dd88a9001e 0x22ac10e8493052a) (w 0x83e03784eb0692 0x12a41b88e890871 0x874037820f0966 0x1b2c2d888a680df))) (q (q (w 0x124c03786c1115a 0x22841a488ab043a 0x83e2dd88a9001e 0x13e401d82090571) (w 0x182c30c8a99088e 0xe3c33585130c36 0x1e5c107889b1bbe 0x1fa439889730eea)) (q (w 0x327433087ef0fce 0xf2426388ad114e 0x22ac03786c10d96 0x192410e84930692) (w 0x3c4508295113a 0x1be44b85bb1152 0x229201fc03f0395 0x8dc53541cb866e))))) (q (q (q (q (w 0x2c8c21583a08413 0x17e41f689c4841f 0x12841da421d98aa 0xf0410742958932) (w 0xec4c3420f801e 0x3c65e403b94e6 0x129c433434990ce 0x1ec1ef872086e3)) (q (w 0x2b9416243c9859a 0xbe466043df85ee 0x20ca1f9c95105f3 0x133440743ff85f2) (w 0x267c1bb442b85ee 0x10cc1d288551b3e 0x10f617b848305f2 0x21b41d2838b1989))) (q (q (w 0xbdc29f83f30906 0x36fc1f9438b8a4e 0x1f321c5c53f0716 0x5fc43343f39346) (w 0x3a6a224c4830436 0xcbc63144c782de 0x2c40e689870e12 0x2c6320829d0002)) (q (w 0x1f140ad825d1091 0x7364398e9b098e 0x201406281790565 0x1db44928289181a) (w 0x734481891f0d7a 0x1cf43a8864f059a 0x245c31886510fa2 0x267c42441cd8c82)))) (q (q (q (w 0xe944138bcf12ba 0x1d440e682f700f2 0x18c42a186510fa2 0x245c24180070c82) (w 0xf2c13c41cd90e6 0x330c4ac8951093e 0x32ac311818d1a32 0xfcc662815f0856)) (q (w 0xbe41d2843307fe 0x120c17b8079087a 0x215465d851e84bb 0xbe63e684291982) (w 0xd4407f8bf712b1 0xbf442a8cbb02de 0x181c3e6842905f2 0xa74241874712e2))) (q (q (w 0xacc7478dfa86a3 0xd7c144880f02de 0x381c4a889590666 0xb3442a816f098e) (w 0x42c21e83510906 0x4a460b897e86a3 0x20cc0ad8cc50502 0x193414e8ce51ace)) (q (w 0x33c198813b0906 0x182435382788277 0x330c12e895912a2 0x188c1c581631a32) (w 0x10ac1ff8cc51956 0x1e41d28433062a 0xd4409d83df05ee 0x120c005864d059a)))))) (q (q (q (q (q (w 0x734229810b125e 0x1e409b800680f3 0x247c75288048217 0x3a6a09dc2850506) (w 0x6c1b241cd82ba 0x1db200dc15b02de 0x73400d86910d7a 0x34c3e887510276)) (q (w 0x18c432082cd03a2 0x1e4037854f12de 0x389c28840798216 0x120c35e8d190b3e) (w 0x120c3bd807881a7 0x217a085c43b0d92 0x23143b8843910d6 0xe3c4da84468277))) (q (q (w 0x3a7c49d80c50372 0xac4fc8de10206 0x107c5f6892f026e 0x1a242c98cab0c56) (w 0x261421c87cd0456 0x27b474d81751b16 0x116c2248959093e 0x4ec26388550d92)) (q (w 0x2224241810b11b6 0x3a3c4f480fe8217 0x58c42a880f01ba 0xd7c1b3833902b6) (w 0x13320e6c4291112 0xa24037880f13f2 0x120c0e6425d850a 0x31c42a41cd8f9a)))) (q (q (q (w 0x226419383391d12 0xbc4597835f026e 0x734419898102ea 0x10a424184391112) (w 0x2ff20e6c7cd084e 0x203c49d83158b56 0xddc74489f3137a 0x2cbc09b830b1132)) (q (w 0x25444c0817505e2 0x10e446d88890216 0x1f3421384290906 0xe6c49d430b8d36) (w 0x57c0ec8e510b52 0x3a241bb809510aa 0x120c444813715b6 0x20cc21384290c4e))) (q (q (w 0x39641f2848a826f 0x182430a8667125e 0x2b6c1c2800d0396 0x1c2c24f8b650cd2) (w 0x4dc4fc8cbb05f2 0x263c3c587b70616 0x23e43a387490e9a 0x10e41bd88890276)) (q (w 0x1f3421384290906 0x42c4a888db04ba 0x236c12e81cd0c8a 0x240a006c10b12a2) (w 0x344ac86bd01a6 0x2152006c10b1112 0x56c0b783630b0e 0x76c08841378666))))) (q (q (q (q (w 0x1b5c42a893b012a 0x62c1af874716e6 0x219c09b862b0666 0x2b6c1bb8427138e) (w 0x1f3431384290906 0x1e444480d312b2 0x42c4a8800d0876 0xbfc0628e988223)) (q (w 0x4dc0888ceb1712 0xddc0698959059a 0x10a42418adb1112 0x10ec3e6800d00f2) (w 0x5e47008c5081a7 0x9c414486e5101e 0x109c1bb886701a6 0x22243e689c70852))) (q (q (w 0x1e456d810b12a2 0x3621d8483001a 0x34e326815f0919 0x19b42e9822b0d29) (w 0x17442e585d28217 0x2482088cc0913f6 0xeec20e4137801a 0x87434e418b8782)) (q (w 0x76614f8300839b 0x280427986110ca1 0x8763a4874b0f16 0x36aa115cac90d01) (w 0x298461442f98c5e 0xa7c150819302ae 0xae415a86130c36 0x11b44c841578a76)))) (q (q (q (w 0xad619982548543 0xc2e2908e2f0a45 0x15f21a8c5470bad 0x20c0a34363881e) (w 0x166c62d41478942 0x21cc22d8c530436 0x1e4482438b8906 0x17ac1ddc8cf0737)) (q (w 0x4bc17688ce8797 0x56c4e5892487bf 0x3a6c1c5813b1092 0x150c4398483098e) (w 0x1e44678007122e 0x39da1c5c9050bd6 0x85c03743f382da 0x69e0d3806e842f))) (q (q (w 0xb1a1ffc62b0589 0x3ad441244278556 0x10f663d8c8c8857 0x112606c80e311f5) (w 0x40c02483ff089d 0x371403740e381c6 0x41c014853087ff 0x184037402999d6)) (q (w 0x3c06c876480c3 0x18dc4b9822a889f 0x8bc459806e8457 0xd264178348845f) (w 0xdfe40f837f1051 0x122e0ca8a4b128d 0x1ba266c5970c01 0x94438642138426)))))))) (q (q (q (q (q (q (q (w 0x1cf41588a7284a3 0x1ac44b08b0c8563 0x966011825889f3 0x144e29985491275) (w 0x61228fc98f10c1 0x35c070801910d6 0x58c03187f28a47 0x1fc22bec815108a)) (q (w 0x57c0b0801900c6 0x33ac08380d70afa 0x3414176815b0202 0xbb4578401985da) (w 0x15f407a85228afb 0x64091800b05da 0x66176815b020e 0x34f22bec1d1119d))) (q (q (w 0x12bc13e45998d86 0x88e360822284fb 0x394a006c4530019 0x19044c3459b801e) (w 0x3d607c80f48b63 0x117a19dc6370675 0x5c42ed43b7876e 0x117e31a8c3c82e3)) (q (w 0xd5a1fbc63d07ed 0x2c06143578a6a 0x11162b984448187 0x17e201dc6410075) (w 0x14d40b345bb8ae2 0x17460bc8e8e82cf 0xf5a09fc5b7027d 0x14fc1be43d78c96)))) (q (q (q (w 0x14fe31d896486fb 0x156a2e9c6371551 0x57c4e5455b8ae6 0x9e60b082788bb7) (w 0x2cba10ec6310439 0x4c21a40098012 0x16e629585b88bd7 0x27ca129c66104a5)) (q (w 0x190c475417382e6 0x1236326848c8bf3 0xa2eac1610ba9 0xa7438c40038326) (w 0xb345158b368c17 0xbf617e806e8ccf 0x158c037465d8cba 0xa3e147806e8ac7))) (q (q (w 0x1ba0d0c1a100dd 0x1584037419f833e 0x157e2af806e8ac3 0x1ba2aac55500dd) (w 0xbcc03745598ab2 0xa4e149806e85e7 0x1ba145c28b00dd 0x1a40374205840a)) (q (w 0x19e033806e80d3 0x1ba032c06500dd 0x694037405f80be 0xbc6178806e834b) (w 0x1ba175c2eb00dd 0x75403741cf839e 0x68e0d1806e83ab 0x1ba0d4c1a900dd))))) (q (q (q (q (w 0x81c03741ff83fe 0x74e0e9806e840f 0x1ba17bc2f700dd 0x854037420d841a) (w 0x1be108806e842b 0x78a0efc1e703bd 0x79c0da41e383ce 0x6c60f381b0836b)) (q (w 0x159a108c1e70ad5 0x79c035456783ce 0x79e0f382fe80d7 0xf217fc5710e0d) (w 0xcc42d8456b8546 0x196e17e865a8d13 0x1a461de85d70f91 0xb120efc26303bd))) (q (q (w 0x2c52131c2a705da 0x1df2349c2fd0ac6 0x1ef234acbd71636 0x1ba0eec1d303ba) (w 0xb9234ec28f0346 0x1a7411982ad05e2 0x14402485c38b86 0x1df434a854f09ce)) (q (w 0x21f40ee891317ae 0x139c2e141dd911a 0x14c22e1c0e5111a 0x1a7617880670ec2) (w 0x14841fd8ad50b86 0x1df434a854f09ce 0x170e489887d17ae 0x170a34ac2f11aa1)))) (q (q (q (w 0x8ca0eec1d503ba 0xdc2145c28f0516 0x191c1694371895a 0xe0c28245c38666) (w 0x14cc48f45058b2a 0x10c43138a13120a 0x1204490800f1232 0x152448246a78706)) (q (w 0x13f42ca891f0d5b 0x149c1c184310c4e 0x12041c18c3b0d4e 0x2b402180a88863) (w 0x248c21f89248087 0x13f647383728153 0x23722cac46f1b35 0x1eaa353c57d15ea))) (q (q (w 0x744489849f1746 0x2bd448946c58bb2 0x36bc75b46c783a2 0x280432889810672) (w 0x1b1c3f787e90ea2 0x13f446686c505e2 0x18cc229884703a2 0x13f62ec800b0c76)) (q (w 0x96a362c475002d 0x96e2128cff1aa6 0x14c2082c0690209 0x23f2070c0e101ae) (w 0x151434846c781b6 0x19542b382fc8d23 0x2bca36bc00f0cb2 0x196a378c33103ee)))))) (q (q (q (q (q (w 0x110c646465b8ac2 0x19244b88a0f05aa 0x1a408342d58386 0x1c9c113860a8887) (w 0x1a0c33185890ece 0xa113c6370d02 0xdec65f460b8652 0x1d7c38983b31a1a)) (q (w 0x7dc56246f780b6 0x10e20fbc1c30662 0x13fa247c48f0706 0x1c0e21982450c4e) (w 0xa7474e82d50e51 0x50a16ac52f09ca 0x39412d4143817e 0xe240d687d484b7))) (q (q (w 0x10a437e8530835b 0x182c34546fd8c56 0x2b0c1688a53195a 0x192c394872f12e2) (w 0xb82305c1c3053a 0x33243e088b103c6 0x98e17682a704c6 0x16a430d8c2d0d6d)) (q (w 0x25c45078937191a 0x1972383c1c30c96 0x694462465d8d7e 0x158e2b1865c8e13) (w 0xef432ec1390f91 0x139c0d48aca8e17 0x6e45f1470d8aaa 0x263c10087f70926)))) (q (q (q (w 0x1aa100c5ab141e 0x5621f9cb9707e6 0x3592387c451009a 0xab4145443d887a) (w 0x1a561788695042a 0x2a7a38cc2f10205 0x69416545618ac2 0x231437e83ea8e3b)) (q (w 0x27f434f43eb93b6 0x1a760ea869c8d3f 0xb1a37ec2ed0fe9 0xbdc43a82ab034e) (w 0xfae04b83ea8e53 0x84a397c067020d 0x85210bc2171c6e 0x140617382e50a02))) (q (q (w 0xab417381cf0465 0xda2119cb3713f6 0x11a405e42ad8b56 0xea42ba43698852) (w 0xac469743a98666 0xec1af895f195a 0x18fc197829d0786 0xac6398873d0ea2)) (q (w 0x8560ea85590429 0x162419d86250769 0x109c29843b59b36 0x81e0308067040e) (w 0x11a60ea85551635 0x84a312c01917cd 0x16dc5cf45018a02 0x70c0984739866e))))) (q (q (q (q (w 0x66427941318a6a 0xd52279c6370b1e 0x634106435587e2 0x11de23b801687e3) (w 0x163e02d82831b39 0x26239fc4ad1791 0x299c1e2867104ca 0x12b41cb883b145e)) (q (w 0x10bc23d85108133 0xa2a1cbc4af0016 0x10be2fd86010a2a 0xc62d080310361) (w 0x157c2cb828f0c09 0x12bc45a861e8b43 0xe244a583548c0b 0x3a8c1a98aff04c2))) (q (q (w 0x22d411f899d0a62 0x178c0a6817f084a 0x1abc33a84c503da 0x53625787cb07f6) (w 0x6044d084f70b71 0x9862a888ee8303 0x16fc39b8a8f04bd 0x10cc6ab86c484bf)) (q (w 0x180c266851486a7 0x137a1aac4110b8a 0x5a262c4750952 0x167430044cd8822) (w 0x290c00b44df882e 0xcfe5a1833f09ef 0x167614c84b5002d 0x13fa2dcc4b3002d)))) (q (q (q (w 0x19c29846038346 0x19c6157861f80c2 0x492362c19f0f01 0x3c617581d301e2) (w 0x496175831b0d89 0x6760ce87050f41 0x9b2175c56d1291 0x9b625b8abf01ba)) (q (w 0x5a18dc2f7025d 0x10c0558075011a 0x106420980168087 0x9b2021c043011b) (w 0x125c00b426d82de 0x106624480168827 0x2d120cec19d0b21 0x7241eb46c582c6))) (q (q (w 0x1b6a065c3930196 0x212a1c9ce810b76 0x41a1ebc82912ba 0xc0c10646db82ea) (w 0x1904469430385be 0x1a74280463d8c7a 0xb6c0ea80e505e2 0xe5a16dc55509ce)) (q (w 0xec23943978d7a 0xa2c10a40a7814e 0xb8406b83470c3e 0x7544bb82f1188e) (w 0x5a10ac5bf0ab2 0x97c3438347882e 0x1b0c2578d210c42 0xa3c26f46878f72))))))) (q (q (q (w 0x1884357827504fa 0x15642df81d50a42 0x35430f42758d86 0x14428044df820e) (w 0x155458d830b0092 0x2a32024c1d509ce 0x118c4d78c790516 0x1ee42ac85bf096e)) (q (w 0xe3438340518d86 0xa2e22684510c46 0x78a311c15f102d 0x167c68a426584ca) (w 0x1c161988bae8d3b 0xa2e0e18c970515 0x1c163e887510e09 0xcc417c828b1055))) (q (w 0xc64164428b8c82 0x39cc02582648593 0x12e06e8159157e 0x1f443a8881d0c49) (w 0x4cb 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,51509734987502575441508606129801043986),(2,421969742839352174943318742096617521856516),(3,14362280022),(4,66498963746530484617977989),(5,163),(6,139104864624713),(7,2040039),(8,172884214037704915515960771081949860315165),(9,14161658060),(10,127008962437172),(11,14631420108),(12,12281348129),(13,11806880066010828169264),(14,3984960646211910934569),(16,4685968447862754172966),(18,16913473660),(19,4219253766397522424581977686638737),(20,101166144028818),(24,42540427889220429376047691204699529257),(26,1157563659410940060),(27,140204713033950),(28,38388006967723750129573908),(29,11437526295343385714695),(30,282116494062754068381933173276087810645080288526671902),(31,262464748901864310168371920935),(32,129659876868988179732037639),(33,65892951143573497557614727),(36,77077544427636638461911080),(37,5172608729671458778632950497140777),(38,15436669071),(40,9408924972106533560360),(41,1148550411634647175),(44,16912449588),(47,79723788034088),(48,9195020328),(50,79723788017704),(51,9195003944),(52,9731907624),(53,648593671881523241),(54,126035128835731822978768913),(55,8560081975006121230376),(57,72845455256526777952116878),(59,17181909044),(60,1139536064412196919),(61,1491011),(67,16711614588),(70,14631444625),(73,8523413693229088104591),(74,113810125062279),(75,125906363392052),(76,9445818464106874331343),(78,968377286326796340),(82,7637744768020833730696),(83,1900524954689802438263747720207782256056761546225855119364),(84,628949710179360364168284536918),(88,51510039270701649893425175606079954963),(89,4686036006804832837673),(90,17114800180),(91,1441185968370737169),(92,16711622708),(93,116010960257179),(97,127008492937348),(99,8117499742019411763350),(100,16712081637),(101,113945095885357028787609607),(104,71946534327728328598774704618162470952),(105,391843407708020765),(112,12282159236),(113,968377286326804532),(115,100615985537171),(116,127008022716563),(118,8523251546600273862791),(119,14429905055),(120,968374534258720808),(121,77379443791607374558789718),(122,83022322901044),(125,77380144830929270763659426),(126,67103500285674912744685718),(130,828750302433910824),(133,5192928284428276736200244093747253),(134,2150128559605231334346751075393563),(135,999920074226901139),(136,633902378470248612377576964258),(139,8080394567646404829328),(140,140752186507419),(141,1387164214124494889),(143,32039965719552235623956508),(146,1139511322648936488),(147,13577366650333441073193),(148,1794205),(150,5517045693220848859899575601864712),(151,1031441974760751156),(152,4685981958108659228713),(153,76170443977821177584386101),(154,101164264759348),(155,1139547059528859721),(156,1878069771674386533),(157,120958561304628),(159,38387896246749454301323311),(160,1126021967331451037),(161,20771337599837721755893946054090997764),(162,1387177408398270484),(163,708140088780875086135868735505),(165,4686036006804967055413),(166,9445881522198910001359),(168,262472003637517751443241058334),(171,3992252637689126252162794106061117518342594580),(174,5940396592168358969392),(178,1139543212379906212),(179,13577312601638340780073),(180,549700692145365843257385468049),(181,628940642055373859503874424974),(184,120960171892881),(185,7785255668566795108497),(189,138554573168781),(190,1121500773101920308),(191,140203907580111),(192,32702504246942734198629759040864032829052801204268),(193,986376289995956364),(194,1605789),(195,38388006963242140734758953),(196,71946818293842179709145534562295758852),(197,131956093886608),(206,63140865403075183619903355176106631172),(207,95118829191208),(208,95118829854760),(209,125905692565544),(210,90718635196456),(211,125905154768936),(212,125905155432488),(213,125905692565556),(214,14020556915450609377396),(215,125905155432500),(216,774709854475821097),(217,16980582640),(218,1026915284114505769),(219,17047003262),(227,309520677302442758594709684246),(229,1720444884227964975),(230,285857938265479719394820416768816821898496844333695020),(231,100617059360808),(232,16979533911),(233,100616522227752),(234,127005875298344),(235,31133566489232894025179177),(236,15975429841075831218202),(237,1040455772629491847),(238,623991906020589296004755169320),(239,860287595594170409),(240,36574359943347429045411857),(241,1035923583015108649),(242,1035927981531652230),(243,1116994424627699753),(245,767571185743399682469947285513),(246,17114521750),(247,4686036011203483729982),(248,38387896273771601955577897),(250,31434764813860839438417937),(251,4169428079252424957983),(252,13208422760010325221414),(253,7181353014),(254,1711437685778751596),(255,101716033871912),(256,68625756456078315395662742737931534439),(257,9408924972111030304974),(258,128104984256552),(259,1049439877441421352),(260,11363716797201985708077),(261,113945944440104513876451369),(262,6789194543930004275240),(263,16711901399),(264,1117024664621465641),(265,8560118003803140194344),(266,9408924972107942871080),(267,574473698252265853157117050920),(268,12349333649),(269,140204713058509),(270,11843354690257052016676),(271,311994441502403637526588129310),(273,140204444614875),(275,284361177856539911402049558135943037685206432252002308),(276,37782916828106973113630756),(277,1878116501724020789),(278,175932666011679),(279,9187041560789963571253),(280,8523364151434700537988),(281,77075810226505035684167720),(284,114859759342613977125863469),(286,14020088513050675093573),(287,17114521747),(289,1031448572636569773),(290,76171182140351087295832117),(292,38388006936194704312893469),(295,70126147164342885387837594),(296,252559717098202302111119622148),(297,14094753694022233931823),(298,933445177628180501812059029557),(299,3456780220052196516919280683034774613589639172),(300,166648580919173126),(301,1035946124547391671),(302,1116958685869293617),(303,633902378396466153429482995874),(304,9445818464106874446029),(305,9298194941679692578857),(306,13909669259035871125545),(307,41210429094990981283164359974097502270),(308,933445177628180507861923258416),(309,101167351906356),(310,9408920467958626967711),(311,8744788131264694026292),(314,77077913371508268000264232),(316,1441221707330478097),(318,140202699489366),(320,1286291),(323,140754468610253),(325,37728467976235937890182895225092143590483639476255),(326,1085469776657268881),(327,132503030833192),(328,127008023109815),(329,132503030603816),(330,123315119551120690450546719),(331,15302680708),(332,140752186507423),(336,8154032906459559944223),(339,12282388532),(340,12550823988),(341,12013690932),(342,6267579042081445952145536282279989),(344,1072092648307219135150948786223),(345,9150404803663116771381),(346,933445177628180501812058972213),(349,255046176679795866753950859272),(350,4686036006804967432262),(351,981899631557910660),(352,126451958202455),(353,17114521783),(354,103366442500148),(355,101167016476724),(356,1031422182813835316),(357,103366442385460),(359,1396149973036613654),(362,3800484190578979282985),(363,111225861386506744732450857),(364,15369691269),(365,1040457422433869864),(366,1085494519158989007),(373,208924121587765),(374,12416639028),(375,136901614297140),(376,12416639016),(377,136901614297128),(379,12415565864),(380,37783396506504934216425501),(381,828750301225467934),(382,16711622696),(383,34894767858756870447681648983888226573354873077804),(384,15975429841075831193626),(385,3874408231249658874001166062125096),(386,118209782169747),(387,8707908163813708087502),(389,77077581330138584218648710),(390,13577312605488242360361),(391,67),(392,5132068668962635871980456785469597),(393,77075441242078467832651828),(394,111225861386504545709400081),(395,140752253083681),(397,1031441968183803944),(398,139100905775156),(399,628940642055360348704992313486),(400,860291444220592181),(401,1135011022429847605),(413,1387177408666705956),(415,140753663352992),(417,114859316620751256066301993),(418,860288145685758111),(419,132505782591694),(420,8449590685940287733862),(424,15385147562957423943721),(425,1720526),(426,5192928282917156355162957279502377),(427,108203214796074095909134377),(429,17114800312),(433,13577312604388730675217),(436,9372081020807310131347),(437,14429421620),(438,140204713050340),(439,93394205601241306692567093),(440,1117015317564457080),(441,138546787590231),(442,138552827412601),(443,950348591616016516),(444,4612231011160595619869),(446,37783101282035263670394928),(447,4624840046958788058131017817727004),(448,93393799678285097522987044),(450,1679493),(451,4686036008453496102941),(453,139104395903062),(457,567642165837551512717201293312263805304852),(458,389300641935232441916208542080267184160785),(459,140204712976599),(460,4353679328514568085533),(461,1139536064412303415),(462,9408879933364500881543),(463,15385575406573170630697),(464,126457663250566),(465,126458200121478),(466,120958628175924),(467,36574286156372233718849553),(468,520014601475679303397908805705791305170999),(469,51509735019697781175080163643245166613),(470,1153061706366836799),(471,4612172457767900258321),(474,28135300469020532069232304747031250388287192449030),(475,1085494519159013581),(476,1062975421308510260),(477,1139536064413089878),(478,1693419988264484965),(479,932334193106534532),(481,130870573927336648942985257),(482,14430027935),(483,38388006967746293204910118),(484,3300654586387551407578436753094382396029157380),(485,1139543211238670422),(488,8214655695967844510660144619077663),(490,140752388202656),(491,11806943114761041903671),(492,4686036006801745813524),(493,628946386297930151885222052014),(495,1031441968183820340),(496,4686036008453496111135),(497,140753663393937),(500,13577312604388730724400),(501,136904567087156),(503,139652339015799),(504,6789194543928124440613),(505,4503214929396092337791630157332521),(507,544994935452770372),(508,1085494519158907076),(510,9150616502530336276532),(511,136904567095336),(512,4686035992507154948113),(513,77078245304819051872379030),(517,140743864459297),(521,1139543211775836366),(524,121510666289309),(528,7047165199543481835561),(529,13208440776058102145091),(531,101166076813364),(533,1026906485068472348),(534,1153061708514320544),(535,42540326499458052276906483848052162722),(536,125907839557718),(539,14429397109),(542,257522661627091298389806456873),(543,4686036011203886415976),(544,36574359997423614150647840),(545,101165808361512),(546,38085258954455229361668140),(548,1117010915222388856),(551,16711868563),(557,2072795),(559,1711436586065633325),(560,995397782834741403),(561,1148548761762881695),(562,140204712583327),(563,67103316016394208050987140),(564,1040457421293019176),(565,136905372770356),(569,51177630844841241789245522049671249926),(571,139103053660364),(573,16980353230),(574,986391683225870493),(575,136354877857879),(579,38388006922704246530187296),(581,30528070408621319537197064),(582,391843407708028959),(583,15369609373),(584,139100570230836),(587,139104395968717),(590,1761485),(593,4686036011203685048382),(594,120410483196063),(605,140202430685341),(607,32947139713126520039424028),(608,77076658808251026444042385),(610,1153061707037933728),(611,16980517023),(613,299617157098853683939135225864),(614,132505782591692),(615,4686036006804833099807),(619,8781695141208057888974),(623,828750303037939752),(628,15436906723),(631,140204444623077),(632,103669226418631032005124134),(633,107599010100150317097590829),(634,107598678045244540498288645),(635,1153054010389414048),(636,6491004975546894108331701077385248),(637,1153061707843297487),(638,5829743150972931858485),(640,70124486763717618589302824),(642,1085495068914720932),(647,1035946121862733961),(648,9445881522747390787746),(649,1117019159009239113),(650,1117020816129425449),(651,6287839163020111044943508718927876),(652,175924612145169),(653,4612194982366664007697),(654,14698545311),(655,562167574183416813526562373224940314279966),(657,824247802385170460),(664,9798992004),(671,4686036011203349512245),(681,8376927352196233098610075601387524),(682,128108608659496),(683,38387859407305048609513489),(684,132506789404712),(685,33551454981412405790564396),(687,132506789388328),(688,136904567087144),(689,140204444622888),(691,1080992019110461481),(692,140204713058511),(693,282116494062754068381933173276087699946601447759880222),(694,208915598762037),(695,140204712845502),(698,2576175541247722080363811120365630),(700,1396163716932083743),(701,1148550411634270367),(702,1139528365683712054),(703,114859316620756203868667949),(706,125352446558295),(707,1445725305213214751),(711,89464975227459294124646417),(712,940944446718709459339522252844),(714,2535581007851997329148947311476765),(716,1148550410896335056),(717,139104931856438),(718,1153044113844863135),(720,9445818459157528158248),(721,9445881521098123239623),(722,1135039063399170220),(723,1135037413527748797),(728,11437526295343385714710),(729,9150296695277598728215),(732,140202699604172),(733,33853944789819433645621292),(734,1148555357825917087),(737,1396185707164614678),(739,77380661380303427321823394),(740,421967749342211455522458759613479662010372),(742,9408965504507206557855),(744,14765138053),(745,4686035996358868394037),(746,38388006990269788430000145),(747,15385147564608570433577),(749,4686017987455299608605),(750,136354274590840),(751,76170222351147474696445993),(752,999920077515251857),(753,140203907473598),(757,13826097348),(758,4686036008453496299568),(759,995365345026842728),(760,940927521831035338323241902109),(761,100063679012918),(763,1148550411030593696),(764,945894393560867997995703713862),(766,17114800343),(767,1720444884832075831),(769,8707908163813707718696),(770,1148544363246797006),(771,1396163716932059167),(773,765081100343942785382335553577),(783,9799016488),(785,36574359943347429515190301),(786,1441252493656227881),(788,1022421581367271574),(796,14765637836),(798,126456051998839),(811,3209981195945246973981),(813,16711983144),(814,1697925786579566693),(818,4686036004052832485408),(819,9408668240540568223894),(820,14093884494344268242975),(821,108202919607636519910301769),(823,122059750613137),(824,100617327550504),(828,140203169374423),(830,14905446623357811671084),(833,208915598770268),(835,9408924972660920344738),(836,11437526291494960619542),(837,10920981455022487576612),(839,122060555935889),(840,4612231018860264202281),(841,16712081448),(842,596757224566015142690764685352),(843,1387175209240772628),(844,2535605767862373051751216791896108),(846,1148557008570122445),(847,38387896309803694757904416),(849,1035947775090065607),(850,100615448461398),(851,945850874260566779193022922783),(854,963836848294928470),(860,13134644792563942072388),(861,11363757328498919055401),(866,36574359997418663529652241),(867,10671546500),(871,1031445275578392782),(872,1080965076310171760),(873,1153039715999678609),(874,1787965337157812228),(875,140754200428772),(876,1751958533056086060),(877,12349317256),(878,1878069770264682516),(879,932349587141869713),(880,87421241925765),(881,38387859407310000169934865),(882,1116968033195065393),(883,572025880273813596),(884,990887036851585181),(885,16980582629),(886,3318031),(887,3481873),(888,35667480890519338327785503),(889,15302025348),(890,238052790689840),(891,573098648869641475285025693822791025238033),(892,140752388227231),(893,4686035995256873549846),(894,139650258878516),(895,3547423),(896,69219342092158518741434525),(897,5111761501465225066682998724993077),(898,1697919185616969759),(900,100614239846440),(901,4612231018861069926501),(902,127008962027560),(903,69521425950588288814538902),(905,3449129),(906,990910129414660256),(907,3547433),(908,100615381385256),(909,15385134030717125541914),(910,846777893941313576),(911,886458763716739102561779728391),(912,1819512527466643500),(913,1842030525603495980),(914,33854018585804027250196524),(915,14942340130748496445506),(916,9865429032),(917,1148557009375387855),(918,37783433390979284707196964),(919,101165808263208),(920,3547445),(921,1148555906038071348),(924,14093884498194169913391),(925,16711606431),(926,3547447),(927,1153054010523705551),(929,16980418766),(930,11843278096073809510408),(936,3547457),(937,12728730841903350251586),(938,140203907539089),(939,569488085552399661013181997104),(940,3318105),(941,136905372770488),(942,114859316620752909024796692),(943,3449161),(944,968375087236694163),(945,175929443983377),(947,14610298737421724516418),(948,140753662779487),(949,238051850952721),(951,614090803742624650714901151877),(953,3383639),(956,3514711),(959,963850593599782998),(960,846777897297674292),(961,9408979020803647176866),(962,118211594543239),(963,1035927977974374454),(965,3416421),(966,4612231013362907783236),(969,4686035992507624710161),(977,175925014814737),(979,623988277988702335302706004021),(980,10804772880),(983,933473892936837314568285249577),(987,3481969),(988,140203907670235),(989,101167016550452),(991,8560329682882506645654),(992,9298019301845458190388),(993,4169419053361137000486),(997,14899929286),(998,2072786),(1001,1139514621251829812),(1002,14020556928097073471604),(1004,1085494519158644788),(1005,4464643554372395335712),(1006,5387052824449145184297),(1009,12349333654),(1010,9408974517204690960591),(1013,112710546333829),(1014,122060489285767),(1018,1144015472704012340),(1023,140200551833772),(1024,125352446599209),(1029,1387137825308483604),(1041,6247269392052798127521004553142278),(1046,828750297198477328),(1052,4686017994055791935519),(1053,8892402622299001897102),(1055,68177841807432),(1057,9408663734191356371094),(1063,633902378470018916152197267508),(1064,89464532510094128935411720),(1069,4464634540572782354461),(1071,12282150964),(1072,519972560685220444057103921903401056059422),(1073,4612208498112744235040),(1074,1679539),(1075,1117012568181407864),(1076,1000371008844342418965220769836),(1077,887309742778802308),(1078,1139543212446818480),(1079,16710697012),(1080,1751958533391613983),(1082,1867923),(1083,1035913684323213340),(1088,14429913247),(1089,828760198709551156),(1090,140203907080349),(1095,9408956492909435781240),(1100,1116993323036344440),(1111,101167351988369),(1113,563012082606710825),(1114,140202162667655),(1115,140203907481759),(1116,1711436585662931035),(1117,119860794368072),(1118,4686036006804832837680),(1119,6789203555527171481652),(1121,14832746568),(1122,12282265652),(1123,628949710696143916159818317878),(1124,14698602646),(1125,139103657238630),(1131,1693419988130267191),(1137,1711436586065731685),(1139,38388007003766291043885087),(1140,1711436585126035509),(1144,10804772892),(1145,127008023134343),(1146,77380661434346622581719092),(1147,1153061709319733421),(1152,11843381719552337100862),(1158,1080932088410931287),(1166,1148550411634647206),(1173,10920940921525658525704),(1179,108202919607636518030991401),(1185,118209782145156),(1187,89464237222577361335427080),(1189,1135037413527888044),(1191,1085497268072390852),(1198,175925551685661),(1201,14093884498194169839678),(1203,1153061707843231934),(1204,126458199482487),(1205,1387168612170965012),(1206,1139537163924217958),(1207,1139536064412590180),(1208,3383607),(1209,3416445),(1210,4612194980715517157393),(1212,14093884498193834369086),(1213,1153061708313116883),(1214,1802459),(1215,66498963579883554308505740),(1216,12349358237),(1217,2056412),(1218,140754468831452),(1221,37783470270965980770877486),(1222,9408956496205822492724),(1223,3383679),(1224,4686036008453496561695),(1226,4612194984565083021344),(1227,981885336094474395),(1230,14899929271),(1232,108203214782563847118823494),(1233,116010826104884),(1234,3121473),(1235,16712007732),(1236,1148557004878659741),(1237,572025880273846376),(1238,10671538312),(1240,67102725648525156399825031),(1241,68914527665196939723743260),(1243,2548021),(1244,9445881521099398504638),(1245,9408668240539762811030),(1247,3726521555206640369705),(1248,14430126239),(1249,4686036006804967112745),(1251,1876173),(1252,118209714815030),(1254,16711606396),(1256,833251701023899676),(1257,1080965077920514078),(1258,1445724207446818917),(1259,1396185707164614694),(1260,1080965073155112976),(1262,1616862093603905637),(1263,1026940576238026902),(1264,262470492037476332793191841836),(1265,37783101241478125596180500),(1266,544992733207896084),(1267,1802455),(1270,139654620700759),(1271,1387164214124494893),(1272,16980263069),(1274,3416373),(1275,37783433390990832800612384),(1279,4279883343371878826016),(1281,1040456873080971474),(1282,4686036006804967112752),(1283,38388006967745192753815583),(1285,10537320584),(1286,76171182104309096405598341),(1287,3383655),(1290,950360688727212182),(1291,4686036006804967055408),(1292,16712081460),(1294,17114833084),(1295,140754602819743),(1300,38388006967746290587664416),(1303,140753663410321),(1305,37783433390979284707082260),(1306,1761373),(1307,127008023134415),(1309,38388006981251041686077478),(1310,136901613240372),(1311,13825777797),(1313,140753663271072),(1314,14429872287),(1316,4686036008453496356896),(1327,38387896201690914952200230),(1332,13503584176538181550119),(1333,1387172460595945508),(1335,596749970605233053198351302801),(1336,139650191532151),(1338,1396185707164639270),(1340,4503234731298638601069813579309198),(1341,131956697145449),(1344,219),(1345,16712081592),(1346,8855464076159572877366),(1348,257513593355179524626093154321),(1349,4279923877417926787092),(1351,9445818464106941382829),(1354,4612235521360849780768),(1355,4612235516959112167456),(1356,14020088513050675388461),(1359,16712007863),(1362,126459139006569),(1366,117659958976631),(1368,136353804632183),(1369,1157562001888608368),(1374,140752254001312),(1375,631424986754742959874925396127),(1378,1396163716931960863),(1382,1711436586065690677),(1384,89464237222577360865640456),(1385,4353710854812477997088),(1387,175930383663151),(1389,15369732229),(1390,137454121574547),(1393,7674566190327676371077),(1399,12349145121),(1401,11437512780696078565407),(1402,1720444885033213983),(1405,314474553079800153585719427120),(1407,1761476),(1413,122060220211335),(1416,2576175540341064627155384631164976),(1438,140751448309855),(1439,1153054010657857696),(1440,13577312602188096593959),(1442,4464643554372395450400),(1444,1605725),(1446,126451958226985),(1447,1044962122310688903),(1452,13577312604388730732585),(1456,886400735498763035596462563366),(1459,108202661339699891323461673),(1463,125358957019342),(1464,1711437685778710620),(1465,1860056470931300383),(1466,228702579720224),(1473,131951059410985),(1475,141302076735624),(1476,571987392802979862),(1480,2576128491667288936085707345477676),(1481,131956831232041),(1485,4686035992507624718367),(1487,14093884498194169970750),(1489,131949516365865),(1492,9150611947252722769961),(1495,175929444253737),(1499,139650191056927),(1501,8855464076159304409142),(1502,1144039658134380649),(1503,1026907584580100126),(1504,125352446664809),(1505,1026920778719633462),(1506,9298240002412830990441),(1507,138553766912117),(1511,120957151789188),(1512,100066161918015),(1515,1135032458745421929),(1518,25703202864),(1522,1396180210076278806),(1523,175929444081696),(1528,1117018059497611305),(1541,15906603213),(1542,1396185707164639254),(1545,208924121661547),(1546,1711437685778686053),(1548,1711436585663029340),(1549,1711436585662906427),(1553,131956831363177),(1554,262463237744553761983627837444),(1560,107598678076773038438522948),(1567,175930383753248),(1568,108312969494662),(1569,175925820129311),(1574,1711436585663037499),(1581,981902380337037398),(1583,572025877991522335),(1584,6004063715210746853849494853025800),(1590,15302541444),(1591,87421308928054),(1592,4686036008453496299552),(1606,108202698242201285109932073),(1615,26296165957179614920155153),(1617,72845455265533977341075596),(1621,130307430326404),(1624,7674638256168252850309),(1625,9150566960191495512184),(1627,139653412757623),(1632,16980582584),(1634,2072772),(1637,175930383720496),(1640,1044961022799061125),(1641,12349317270),(1642,122060220809399),(1650,4353679326864830865430),(1652,118209849516192),(1653,12349341831),(1658,1121496924476006559),(1659,1085497268072390820),(1664,139104932995301),(1666,12349530271),(1669,1126026915805282482),(1670,10920940906132227260433),(1673,1794203),(1676,17114833132),(1680,9445881521099398504670),(1681,101167351267358),(1682,17114521759),(1683,122060555944017),(1687,435612607289646074475240797942137170837510),(1689,1071984270166999175),(1695,9445665315326499479702),(1696,1873563973359403112),(1697,4686036011203080994878),(1700,1139548160517439645),(1706,15385147558008279416877),(1707,1720525),(1708,4686022498754260090912),(1709,175924880678944),(1713,1945624866401976412),(1717,15385134030717125566490),(1718,1153061707104641181),(1719,1720444885033271351),(1727,1761437),(1728,122060220809351),(1729,940927525594490895382987841586),(1731,1148538865957093530),(1732,14899929223),(1735,140754200436965),(1739,16980304029),(1741,309519165997544756919495245870),(1742,89464975227449398050234376),(1743,1802387),(1744,1387175209375014932),(1745,1720477),(1746,175930383532063),(1747,107598678058758090038738980),(1748,1153061706366836926),(1751,175926021447709),(1752,1085464276951482504),(1754,31435797800010367656861704),(1755,13872514559911377379369),(1756,2072791),(1761,963883583311110295),(1764,1761439),(1765,38387859407305048609513501),(1767,17181909175),(1768,10804756496),(1770,16980582583),(1773,8781690634858375987335),(1778,2150190453584401461496005454520324),(1785,623994323909329218578687262853),(1789,1116980128896811128),(1790,1117014217448464504),(1792,1117012568382251128),(1794,1117015316825890936),(1798,16979828883),(1810,140204712976591),(1811,1148554259388268664),(1812,1121528260959649904),(1813,108203546837467422882717769),(1816,71946818278980552635422414790740557830),(1821,9150670547930928742520),(1822,1153054010523623584),(1824,100615448461384),(1825,126456051982423),(1829,1139547059999326328),(1836,9150666049822886010953),(1839,76775645027646455489609894),(1840,9150611947249232846885),(1841,119860593524808),(1843,140752254009501),(1844,9150242665829321703544),(1853,13577312602188096577573),(1855,125358352932996),(1856,1387172460864380948),(1860,125908712800453),(1866,122406174444905658178387972),(1869,16980517024),(1870,1387164214258737193),(1871,950363987329343654),(1875,139646433435735),(1877,36573843384974869593858077),(1878,14093884491596093415511),(1879,166648580784930822),(1881,1080963974248079414),(1884,1144040757646008425)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2739457 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14e48e805303bd 0x12bc2b4845b0825 0xc6623c841883bf 0x5a209c7550ff9) (w 0x16fc36187b904c2 0x1a34071809c84c3 0x194298409d93ce 0x11dc3c1405f80be)) (q (w 0x215a032c21b0e56 0x2342071c8dd0d12 0x4e411f853105b2 0x106621288b511b2) (w 0x1adc23bc65f0455 0x109420c85b1064e 0x1f2c1fd81ed018a 0x38e69280e288f3))) (q (q (w 0xdc0f680c508f2 0x60201bc7cb07f6 0x1ae41fb8da70476 0x1c244a141818c5e) (w 0x1344d883a08477 0x1f2439e803688f3 0x308c31986510fa2 0x10942258d810742)) (q (w 0x85a01bc99d0c7a 0x310409a82d90aca 0x10d411f82f70a62 0x113432780370476) (w 0xd4a01bc4251b02 0xdc09ac425146e 0x215c42d8834806f 0x180a10bc63311ba)))) (q (q (q (w 0x25cc0ce423b8b2e 0x2c2ac8686833b 0x5360a6860486a7 0xdc03286c306a6) (w 0x38a01bc00b084a 0x27242d883270ade 0x1f4439e81ed018a 0xb641a888d080cb)) (q (w 0x109445a823f0a62 0x272403288d681c7 0x22cc46c40658c66 0x234451b80170f72) (w 0x19441c282d90c7a 0x38c11f87c90a62 0x1943198425116a 0x212a071c0370a9e))) (q (q (w 0x14c416c86910662 0x22d401b8d25047e 0x1cf42d88641084a 0x38c32086510fa2) (w 0x153c0f680c500ca 0x1062032c633006e 0x35fc40f85190826 0xf5c0c0884c81c7)) (q (w 0x14c416c828b1836 0xe3434d8d25047e 0xf9457f837b1afe 0x11d46ab8017146e) (w 0x1e2c3e8873d0ea2 0x25cc60c87c7141e 0x18bc01b86510f92 0x1f2c45a843308da))))) (q (q (q (q (w 0x1f443a880e3084a 0x28dc31e86510f92 0x5c6dc80590c5e 0x109421984751aae) (w 0x19601b854f00ca 0x35fc2198a030515 0x19443e887c70e7a 0x36e416c89131002)) (q (w 0x349411f88470a62 0x109445a8037086e 0x267403288cd0c82 0x19653d8650806f) (w 0x12f425c849d002d 0xe0408d4037806e 0x65434886130c22 0x1a543b0861e81c7))) (q (q (w 0x7ea0c0c55903aa 0x7ee2bb85730bfe 0x87e186821f175d 0x60211fc1d51375) (w 0x86c44741818016 0x13fa145c00b0f06 0x7141da43818aaa 0xf5e17a8ce8876b)) (q (w 0x3c2b38a9f11a1 0x1be0d4806e8827 0x366a20cc59f002d 0x190c57d8b110812) (w 0xce442044098b56 0x10de14289c3142e 0x112e32581c30de1 0x12e64188131103d)))) (q (q (q (w 0x14c225ecdc91081 0x5dc052804300e2 0x1d400b404380be 0x5dc7008043015a) (w 0x263c5cf404380be 0x116c39f801680bf 0x412038c6c9092e 0x9745ba407582f2)) (q (w 0xd244978e590272 0xce412482670c86 0x12c41b8885502be 0x251424984ad094e) (w 0x2964a88911084a 0x105c00b87b90cf1 0x1b3a056c59902fe 0x1122082c4a7095a))) (q (q (w 0x392c145417780ce 0x18dc63842678e56 0xd2600587d28517 0xdda24bc00b109d) (w 0x2c43543778016 0xefe00583be8acb 0x3f22b7c00b117d 0x2c23340fd8016)) (q (w 0xd16005834488cf 0x26a2189c00b0625 0x2c18845778016 0x5a600581688623) (w 0x144207dc00b01f5 0x2c2e345118016 0xa36005828c8b2f 0x2f3a0b9c00b02e5)))))) (q (q (q (q (q (w 0x2c4c045998016 0x148e00585228b3f 0x4ea088c00b0221 0x2c10a413b8016) (w 0xc0e0058302842b 0x10ba12fc00b04bd 0x2c343442f8016 0x9d600582748b8f)) (q (w 0x142119c00b0465 0x414038400b8016 0x8043d840518906 0x271c1b880c280e3) (w 0x36e44ab420185b2 0x180e4a8814b0bff 0x34940628ce510a9 0x192c14e860583da))) (q (q (w 0x20cc30189591276 0x1c42f346039276 0x2562038c5ab0c86 0x144c49d807103da) (w 0x1d4407840f0512 0x254448882f101ca 0xa2a038c60311b6 0x36e442a895702be)) (q (w 0xa2e51a84251382 0xcc44fb45e791b6 0x2154307892f02be 0x18dc69286050e1a) (w 0x12bc1cb80c312ae 0xa744a885e712b2 0x187c081439791b6 0x39417881d50ec2)))) (q (q (q (w 0x20cc03883970bcf 0x26fc100892e80e3 0x180c44088550662 0xa1446d81e7053a) (w 0x17fa038c95100e2 0x1c4419899d014a 0x1c61618070814b 0x1c603880a512b1)) (q (w 0xa7405f80c10009 0x1cf43988145000b 0x28ec0af87e10392 0xa74199824916e2) (w 0x532052c6370c96 0x255c05289590d86 0x28d421d84251b72 0x1c441988f9128a))) (q (q (w 0xf844ac40a59276 0x28d407781ed10aa 0x36e44ab863701ca 0xbc403a880f02c6) (w 0x29446d80e51066 0x6061788180829b 0x60446d828b1065 0x1c40a6835312b2)) (q (w 0xce431b8a48829b 0x21544ac895702be 0x28d407781ed1b72 0x72646d80e51066) (w 0x170404c40a5814a 0x17640c381c88133 0x294283814d00e2 0x236a0e4cdb912ae))))) (q (q (q (q (w 0x16c141892f1b6a 0x203c293855119aa 0x12bc3aa85c712f6 0x7244ac85bf0d86) (w 0x1c4488814d014a 0x26945d740719afe 0x262a052c33916e2 0x3bc425414d87ca)) (q (w 0x41424080168393 0x2944264105895a 0x55a0f6c637127e 0x1f840c784230e62) (w 0x1b743408a330f2a 0x279a0abc6370cc2 0xbf432c818f970e 0x806038844f0c3e))) (q (q (w 0x92145c785077d 0x10940d989c103da 0xf0c6b14353801e 0x1c3a1cbc3330c8e) (w 0x37c258816f0842 0xd4c098844b10b2 0x28d40388201001e 0xefe0b783d686a7)) (q (w 0x166c469802503da 0xbd412d41ed801e 0x2945028841064e 0x6cc4e080250c6e) (w 0x296142800f084a 0x24cc12dc1051339 0x237c6ea80251166 0x83c1a981ed014a)))) (q (q (q (w 0x29651a80710402 0xe5a0f6cd971061 0x6cc01283538c6e 0x1c44aa8201146a) (w 0xf840ad83d68403 0xefc01288530c6e 0x255410088d91baa 0x17f40388a35014a)) (q (w 0x1f0c49940a580e2 0x4c614e81310386 0x80621e861514bd 0x277a1cbc1871279) (w 0x1b2c19f8a8301ee 0x294212820f0192 0xb4099407180e2 0x9141c485030e02))) (q (q (w 0x38142f0402d8a62 0x3de2738380814b 0x271c016839d10cd 0x203a016c48509ce) (w 0x254413882890086 0x7542aa85208087 0x92c191413389ce 0x5040c1847d0cee)) (q (w 0x2dc425f867e8283 0x19cc433424b8cc2 0x173431080928647 0x17403183768127) (w 0x14ec0e18200867f 0x2eba100c29d071e 0x14021bbc6611202 0x15640ea82e50ce2))))))) (q (q (q (q (q (q (w 0x18c734438185e2 0x1be2af806e877f 0x3962013c415004d 0x254448885130092) (w 0xd9c4d2822687af 0xa1c700841c844f 0xa1e24184e3157a 0x203c2e9808d1679)) (q (w 0x92401c81630256 0x251414c828712ae 0x34c42a816f12a2 0xccc03889211066) (w 0xe400686cc8073 0x256403889211222 0x89a1f0c8db0073 0xc9c54588630182))) (q (q (w 0x36a431b81630512 0x11b44ab880f07ca 0x287c1438e0110ce 0x23e414c83d509ba) (w 0x5bc4a8829d128a 0x24840698855096e 0x37ec4d6441580e2 0x367c30f442195b6)) (q (w 0x189c3b744218842 0x6a4019843502f6 0x3fc6fd870d0712 0x89c06086dc8067) (w 0xa243b188630e92 0xcc034880f02c6 0x108423685dd07ca 0x5bc4a8894511f2)))) (q (q (q (w 0x18dc49080d310aa 0x20cc20a86bd12ae 0xf8446d80711562 0x10864be808c844f) (w 0x156a211c4b70d1d 0x179405f83290b92 0x1edc138814506be 0x2ac3a8873d0e62)) (q (w 0xf9404887e10fbe 0x11b42ee84d111d2 0x6640cd80690846 0x160c4ba8229101e) (w 0x251447c892f1cb2 0x21540b78951053a 0x255c490891101a6 0x2ac441984150d7a))) (q (q (w 0x89c1f088db00e2 0x138c55e8cb28333 0x37ec50542278532 0x1e47068adb0c3e) (w 0x236c03882270d9a 0x6640c2848502ea 0x1fbc6b789568453 0x15e424f873d001a)) (q (w 0x24844ac822910aa 0x146a114c07111b6 0xcc407892f1cb2 0x136c4ab861f1c02) (w 0x35b425b86bd021e 0x24440ba89510976 0xf4c7134033890a 0x10a1e9c4dd09c6))))) (q (q (q (q (w 0x1d1c1af82810252 0x21542bc833112e2 0x236c49082290066 0xce488819900e2) (w 0xaca021c14d0d01 0xa6471d414d82de 0x5bc36188b71486 0x2442ee84da8333)) (q (w 0x1a46d8814d029e 0x58c407841b0526 0x255c0cc89590492 0x236c4a2816f098e) (w 0x34c42a414f8066 0x236c0388921029e 0x60c71d84da829f 0x5d41c2802f1c0a))) (q (q (w 0x187a017c185090a 0x37ec0c1ca0b0502 0x1b0c1e94229805e 0x1cf43f78af512b2) (w 0x255c11488550af2 0x5d424281851d36 0x1c4490814f1066 0x3f2019c03311b6)) (q (w 0xbc468240fd8226 0x4de03881368227 0x6a4506414f9222 0xcc38c88990712) (w 0x6a428d892e8353 0x255c5cd895907ae 0x5e44078289029e 0x25441788921020e)))) (q (q (q (w 0x20cc0af80711222 0x6a6019811310aa 0x8cc11284610865 0x255c5cd822992b2) (w 0xabc12e87cd017a 0x6a430f842901ae 0x1c4490883302be 0x21544a882f1059a)) (q (w 0x187a0d4c0330226 0x976080810701ae 0xcc17881a902ea 0x37411f826c8353) (w 0x1c64019423f85e2 0x9fc37f839484db 0x26445cd87ef08e2 0xe5619c8af5093e))) (q (q (w 0xb7c2f183230d65 0x165c14781a1041a 0xe544ac86c31c4e 0x9b40628899070a) (w 0x20cc0a789570c6e 0x56c0bc8175101e 0x24844a288f9020e 0x21540d482f100e2)) (q (w 0x27820d0c0330226 0x9fc37f81471ad6 0x1f9c237847104ee 0x26443308b9b0fde) (w 0x18dc0b0833915ea 0x4240ba88330452 0x1f3405e810112ae 0x10a406b82af101e)))))) (q (q (q (q (q (w 0x21540d0861f00d2 0x24844a288f90226 0xce01982f100e2 0x344c05d83f310cd) (w 0x6120a3c0ff02aa 0xca0d0c48507a6 0x1f8c42a41a983ce 0x236c0d4892101a6)) (q (w 0x334c419422980e2 0xe20d4c1a90452 0xcc0f388db0b3e 0x203c3b587e08073) (w 0x24bc1df802b0faa 0x18dc45981070052 0x5bc06a8dfb12ae 0x34c20a88550d7a))) (q (q (w 0x254455888db1242 0xcc0f380710352 0x167c41940298072 0xa601981e70052) (w 0x5e442a8c9f101d 0xcc038892102de 0x3560f381008073 0x255c4fa89730be1)) (q (w 0xe42e18e9b0e6a 0x8a614e89451066 0x31411481e70b3d 0xa446d80330352) (w 0x389c517880e8353 0xe432b8a430506 0x1b0c01980711242 0x68201cc19910aa)))) (q (q (q (w 0x1b0c01c883302ea 0xa446d81a912b2 0x381407e88668053 0x3f609b89568073) (w 0x56c0b7885518be 0x256409bc0711242 0x1b3411384388343 0x53e48881a1029e)) (q (w 0xc9c0d4c751175d 0x18dc5b88d3f0fc2 0x177424189570d9a 0x684019814f08da) (w 0x53e488895112b2 0xce424f837701f9 0x27b44ac89110066 0x53a07ec0711242))) (q (q (w 0xa407e885501ba 0x62c4cb40fd92a2 0x3802045c08b01da 0x31c045809b1a26) (w 0x5bc0aa815909b6 0x19d40a3408b81ba 0x177424080950806 0x12c0ac80930116)) (q (w 0x5bc06e84b7069e 0xa407e803300e2 0x208c0a186808097 0x34644ab86371316) (w 0x20c0c98581079e 0xd8c051807f0102 0x16c20780a11a1a 0xa142a6894511f2))))) (q (q (q (q (w 0x1c4c3a4897313ea 0x1d343db86ef0e96 0x1fe019815f17ce 0x20635e845b050d) (w 0x137427184a90119 0x22e4e38e268107 0x22cc497842109b6 0x203c0bc808112ae)) (q (w 0x20cc025885500fe 0xcc07e89511222 0x15c04280408127 0x1b541c880cd037a) (w 0x1624331898b0ece 0x1a041f280bf0182 0x11b42ee89e3132a 0x2044ab86370126))) (q (q (w 0x25cc03f880f02f2 0x57c5f387490e9e 0x23e4419804b10aa 0x24440198921128a) (w 0x10603880fd12a2 0x1e9c4bf82470e05 0xb40b98abf0422 0x10cc09485231c4e)) (q (w 0x24bc56d848f0502 0x2044c189571166 0x48c0ba8485030a 0xa401980fd0082) (w 0x11c40e6402d92a2 0x1ce45b8885108de 0x263c4b985d70e26 0x19943a387490e96)))) (q (q (q (w 0x198414181630a32 0x23e474d89570c6e 0x27b401685d9128a 0x4dc29d80711242) (w 0x16c41989591276 0x10640789110066 0x10a405e81150519 0x14541df8ca307b6)) (q (w 0x271c07f886507ba 0x106c01980a50872 0x256409b802d0082 0x57c62f404b9222) (w 0x10142d48b9e80af 0x1f5c1d18327131e 0x25425a86df0122 0x12c23685dd16e2))) (q (q (w 0x18dc02b885501ba 0x24844f68e9b12ae 0x20cc4ac813700e2 0xb4020841b1222) (w 0xcdc17f40418052 0x6c419d82350b76 0x11c456d8cf7031a 0x2dc4497846d08de)) (q (w 0x263c4fa897306a2 0x19943a387490b02 0x203c14181630a32 0xb42ec803311f2) (w 0x255c330863713da 0x1c44908911001a 0x154630404b92b2 0x1a8419380ff10ca)))))))) (q (q (q (q (q (q (q (w 0x151c1a887110fce 0xedc249892f032a 0x19844f680a509b6 0x15c42a84a501ba) (w 0x2564014802d0836 0x2444019800d12ae 0x12c0bc80711242 0x1c9203fc8330082)) (q (w 0x8d4084825303b2 0x54c3a8898f173e 0x1f843eb8327068a 0xf9425a86df0122) (w 0x1fc23685dd16e2 0x5e402b885501ba 0x255c31b86610096 0x27b40208507001a))) (q (q (w 0x2444038892112b2 0x20cc01685d90052 0x24bc4e386388083 0xd9c3a4839f02fe) (w 0xa0c488853b005a 0x20cc02081630066 0x251c1cf87108097 0x136420b863880ff)) (q (w 0x1b0c03f892f0116 0xcc141891100b6 0x206016804102fe 0x37942dd810d0e35) (w 0xecc0f9840d037e 0x25cc3af87130d0a 0x1d2c0ca819306f6 0x197c28a82430e92)))) (q (q (q (w 0xd541ae81f50c42 0xc9c3578a8f046a 0x10442f185c50b2e 0x177442a83e50966) (w 0x17644a288f90332 0xe3c014802d0d86 0x244402d853b1242 0x1040b180330506)) (q (w 0x255c31b846d1066 0x1c449d804b0906 0x290c7138a2e8097 0x203c042c1790d86) (w 0xb4020804b0117 0x151c130892e8097 0x2444019808102fe 0x2060258041005a))) (q (q (w 0x149c2a88e6103e9 0x178c690832704be 0x244401984b30822 0x15ec42a815f0d86) (w 0x10401680290096 0x1774040404b9066 0xb4020808b0096 0xe420884da8083)) (q (w 0x24bc06e83831c0a 0x255c200807f10aa 0x248474d8485030a 0x244402d817500e2) (w 0xb402080330506 0x14ec4ac80398052 0x12e48880331276 0x148c14081730865))))) (q (q (q (q (w 0x5d409183c10012 0xefc505407f830a 0x130a040c0dd01ce 0x19bc03f80810252) (w 0x106c03880410052 0x12c4078081805a 0x24403981688117 0x264442a80dd1c0a)) (q (w 0x1ce23684891bfa 0x12c407841b0116 0x3a6c4ab86371242 0xb4020807102ea) (w 0xafa025c9590052 0xbc26d81410822 0x1040ba8e9b030a 0x203c2008855005a))) (q (q (w 0x5d474d89571242 0xcc016804100e2 0xedc5d4408b92b2 0x12ac02589110072) (w 0x248420088551c0a 0x1c40ba8e9b12ae 0x2564019802d0082 0x12140454033901e)) (q (w 0x204019c0410066 0x2564019841b00e6 0x3a6c4ab86371242 0xb4020807102ea) (w 0x38f471340298052 0xa401686c30bee 0x104242804102ea 0xb60b182488053)))) (q (q (q (w 0x41a019c3ff1265 0x5b401cc06905fa 0x1672020c8591026 0xa2025c4e30902) (w 0x1ce01480250366 0xd6c404802d127d 0x34c426816f0072 0x3c49a88d305fa)) (q (w 0x52c32d88c68073 0xe41c7867b0d36 0x1044ba80328073 0xce06982fd06b6) (w 0x237c020c2fd06b5 0x922019c0390066 0xe61a983d90256 0x25ec35784770e91))) (q (q (w 0x5c40483f50a32 0x12dc50f83d5011a 0xe449f86c10446 0x234c069884d02de) (w 0x2e442fc4039801e 0x162c2c48a0f131e 0xa145f38a970e8e 0x270c19b832d0cc2)) (q (w 0x23402584e08103 0x31ba025c16f0532 0xd4080810700c6 0x2040b187fd0096) (w 0xc3c0a5843702de 0xca4569408b8cf6 0x2b34237812b1b36 0x18542d685af0d02)))))) (q (q (q (q (q (w 0x1e743f08c8d126e 0xae405f80c10312 0xa740e1860b0d76 0x59c02140938c6e) (w 0x101c20e846d16b2 0x287c02583d509ba 0x3c5c9816f096e 0x1edc3a489730d82)) (q (w 0x103c37b40438e9a 0x1d244b9874b0c6e 0x12042dc84e08137 0x1b040bc8083011a) (w 0x26e04d85188107 0x234411180830ffa 0xe3c045809311be 0x1d5c459830f0072))) (q (q (w 0x2e4c0078e43050a 0xa400780730066 0x1462019c071000e 0x196c45d88030086) (w 0x211c3608223143e 0x8bc0698915120e 0x233403986370296 0xa400780331212)) (q (w 0xce0388007061e 0x24fa01cc9cd0051 0x44c1ad884d099e 0x3c2b0892705e6) (w 0x20e03880070052 0x201c045c1790885 0x44c425849f0baa 0x2682049c649057a)))) (q (q (q (w 0x13cc4718c4d0d32 0x1ec43c58973141e 0xa241b1837d0f66 0x13942c1808b1026) (w 0x15841ad80931266 0x19241798637061e 0xa40418533071e 0x241a041c071000e)) (q (w 0xa4041822f0ac2 0x15c682884c8107 0x3c17a835b127e 0x11c45c884088127) (w 0x28e0ab880b08de 0xb5c18683e70769 0x1edc2fc8b611d5a 0x1f5c3ef8a0f131e))) (q (q (w 0x28c05f812b16e2 0xab4040832d066e 0xa1431b85ab1386 0x22ba040c38f0c92) (w 0xd6c04d881302f2 0x1d5c04082f50826 0xc3c0498649071e 0x2e4c1668071000e)) (q (w 0x22cc1428029001e 0x348a040c0390106 0xbd41ad891500ae 0xa401980390102) (w 0x2762019c071000e 0x2504714802d00ae 0x16c3a285188073 0x214c025880d1706))))) (q (q (q (q (w 0xe417e81c301a6 0xd45c9800f1272 0x243c007803905fa 0xcc039867b0052) (w 0x274a01ac071000e 0x236417a8e2900ae 0x1c0198073006a 0x20da019c02900e2)) (q (w 0x15841ad8829057a 0xd6007882b05e6 0x52c41b89d106b5 0x209c1c78035103e) (w 0xa4007882b00e2 0xcc4188073104a 0x5c1d68bae806b 0x88c4e38043143e))) (q (q (w 0x112c41b88150d82 0x3c415881f0972 0xd44d986371042 0xa4019883100e6) (w 0xce468288148073 0xbd41ad88371386 0xe4007882b1062 0xa4019803500e6)) (q (w 0xd626f81008067 0xa401cc2fd0b3d 0x1ba40d840438066 0x3a2455e865309fe) (w 0x10cc313812915b6 0x1b0436b404b890a 0x91402589270262 0x19ec0ba81850b3e)))) (q (q (q (w 0x20600788b3090a 0x167c20982450095 0x2042428175030a 0x1cc33d80431166) (w 0x24b2040c0330052 0xbd402588d903ae 0x5d40c2859f048a 0x1cc33d890f0086)) (q (w 0x3c49c8033090a 0x1c4040891f0052 0x167459f80168067 0x2422021ca430532) (w 0x324483404b801e 0x206064893280e7 0x178c2e28a8f0ffd 0xae47578a6a8107))) (q (q (w 0x363c4994093853a 0x2acc6e788df03ae 0x1c400380330bb2 0x26e014800f127e) (w 0x24fa051c6f30a61 0x1764014800f072e 0x157448340a58066 0x7d205ec8cd153e)) (q (w 0x23440ad8339032a 0x373c74d88410ffa 0x149c04d84c707c6 0x120c680865500f2) (w 0xa401986cb004a 0xc5c569409b80e2 0xccc51d820108da 0x31e0e1829d0c6e))))))) (q (q (q (q (q (q (w 0x10e365816f0085 0x213474e89b70af1 0x1c014800f124e 0x116c00b40c980e2) (w 0x3092066c21b0ad2 0x71405f80c100da 0x122c38883350656 0xa0c68681f50576)) (q (w 0x5e41bf87fd00b6 0x2354187815b02ea 0x6540388007071e 0xa400788d311a2) (w 0x11d408c8d8680db 0x290c21680170026 0xca036c84100da 0x322060c0290d26))) (q (q (w 0x26142c08073003a 0x942418d01098e 0x30401480330d96 0xa40398032803b) (w 0x2bd42eb87e681cf 0x399c55e834681db 0x1b2c26e84a90d96 0x5d4216831902ea)) (q (w 0x26c06040fd8d96 0xb5406380808137 0x373c72180c1014a 0x19ec00780070d96) (w 0xa401980710136 0x11b41f187fc8103 0x237c42089910802 0x26c31b80430102)))) (q (q (q (w 0x1b2c6e780c1000e 0x206014803300e2 0x1b2c6e788cd003a 0x7604080290066) (w 0x1c05282d501cd 0x19ec04080710182 0x3b4420409b803a 0x12c05e80430a5e)) (q (w 0x20400e809b11be 0xcc01486cb1b9e 0x760608071000e 0x201c30c8769088d) (w 0xcc4141843d09e2 0xdfc4258657019e 0x3241c782d50386 0x373c721856309de))) (q (q (w 0x149c021800f000e 0x1c407e86bf0caa 0x1b40148033003a 0x19540668527004a) (w 0x373c2b184ef0086 0xa4019801d0d7e 0x12c16a88cc8087 0x1afc00380731b9e)) (q (w 0xcc00e80710ac6 0x24f200ec0430052 0x2d2460d402992da 0x1f244b9801d0c66) (w 0xcf409e83008067 0x263c3e8829f0cd2 0x198400e863b0f8e 0x142c01f850c8087))))) (q (q (q (q (w 0x12e0e782e0807f 0x1b600e86330eb9 0x1c6467803711bd 0x1ce49f80371231) (w 0x248a040c1dd11b9 0x216204dc95b006e 0x1332052c849006e 0xdc4a640bd882e)) (q (w 0x15f446e40c19236 0x1b64b5806c818f 0x32600e86331d01 0x7431982091995) (w 0x29ac01d8258819b 0xccc60685f1028a 0x72073c01d0c66 0x11ec01840ed88a6))) (q (q (w 0x15440b28593129e 0xc636482dd09ce 0x10444b3808300a5 0x14e36182030aa2) (w 0x20e49e88cb1055 0x3f64998037122d 0x42648f803712a9 0x2452086c1d11209)) (q (w 0xc840854115806e 0x46608a89048217 0x4c641b8037104d 0x25cc3e8873100d9) (w 0x1634618406d8f92 0x2c4874137847a 0x4f64848915108e 0x74319806d0725)))) (q (q (q (w 0x1b63e887310f92 0x50600e86331b05 0x50e4828543122d 0x2a9400e8a7b0302) (w 0x370c1c04147803a 0x11a416d83fb123e 0x232412d414b8266 0x52c48c814f81ca)) (q (w 0x2f0400e4147828e 0x308c16d890482af 0x51c2ec854902ae 0xe2c4914147803a) (w 0x5961498db082b3 0x109451b88c30865 0x11ca0b3c01d0286 0x1cc44b9803b0afe))) (q (q (w 0x258c3f787e70e7a 0x2bc06c84670926 0xc3c319861f00ce 0x198400e8641053a) (w 0x56c124842a81b3 0x5a600e80ff1416 0x2e2439a82370339 0x8c0b480c5181a)) (q (w 0x18cc1b78145056e 0x24a4330801d053a 0x2f5c0b3854301b2 0x27045df8db90682) (w 0x2f0c21288f3146e 0x50c01b8bbd028e 0x36600e8aa5003a 0x33401d80b11c61)))))) (q (q (q (q (q (w 0x7f43f087510e7a 0xae40c680f70b02 0x18cc199836f056e 0xa74275830f003a) (w 0x5a612f8d2082cf 0x1b0c218827d0822 0x149c0b389250406 0x247c46781591236)) (q (w 0x3fa0b6c14701b2 0x37c0b780e90c3e 0x30c253810481d3 0x3640c4c70d0187) (w 0x2c4697416d82da 0x1d2439a80cd0076 0xccc1b7822b0572 0x7414e830f0c66))) (q (q (w 0x24d427584250cc2 0x334028893c819b 0x1cc48c893911a6 0x51c00e80d902da) (w 0x144356801c80a3 0x33602881570312 0x7402885d91845 0xce44244051819a)) (q (w 0xe0449280dd0aea 0x246c187801d04ea 0xa5a066c91f1232 0x1f9400b84d7070a) (w 0xad449287b90b7e 0x3344678ab10ca2 0xc3c00e86330c9e 0x247c33d89190ab2)))) (q (q (q (w 0x336028891f02b2 0xad412a8bb70979 0x740c08037061e 0x36e46d1821681b3) (w 0x51e00e84251382 0xc3c2ed80050d2d 0xccc01d829d0e62 0x18cc32887d10e7a)) (q (w 0x3640a3416d803a 0x60453886330ca2 0xd7a06cc01d006e 0x2edc579803b04a2) (w 0x2c40cd80e910b2 0xc3c319814514d6 0xa744f7803714e2 0x9c40ae40e9803a))) (q (q (w 0x11ec20b886d09c6 0x1b2422d8099002e 0x3f403880e90136 0x1cf439880d90182) (w 0x18cc32887d10ea2 0x604538855900a2 0x214a04cc01d006e 0x236419c82f11102)) (q (w 0xc3c00e82b504aa 0x36bc3f5883081b3 0x214c1938231002e 0x285417387611192) (w 0xa440ea80e51102 0x5b40f6415d85e2 0x3644a9815d11b2 0x18cc32887d10ea2))))) (q (q (q (q (w 0x26400e81090c76 0x213204cc0cd00a2 0xc9c19c82e3148a 0x1b1404140d981ca) (w 0x1d440480d904aa 0x194418782f101ca 0x7401b8cb70c66 0x39c0b6808280eb)) (q (w 0x1cc44b9807511a6 0x19443e887c90e7a 0x1cc49a80510c66 0x1d600e8037196e) (w 0x2122041c0cd0132 0x26600e85db0226 0xbc4080872f0d49 0xeec04c882702ea))) (q (q (w 0x1f244b98c151246 0x74319863b0ca2 0x1d8c4024099922e 0x614178808b104e) (w 0x1e34328837b1562 0x160c09c87490f92 0x33600e86330c9e 0x1764066836d1245)) (q (w 0x14404c8925122e 0xbc444040998106 0x305419c8a851096 0x198415a8255159a) (w 0x25cc2ec830f003a 0x179c0a340d98f92 0x18cc03a865101b2 0x18ec04c808300a2)))) (q (q (q (w 0x36e404d4083803a 0x1d4406080e901b3 0x19443e887310e7a 0x179c538863300e2) (w 0x3f400e803700e6 0x7404c80510106 0x104425981688107 0x249410186c30133)) (q (w 0x233c5588651056a 0x247c0ac85550296 0x74319864f1232 0x3a60418051061e) (w 0x3a20a3c1890105 0x20c074818900ea 0x173c6e187be81d3 0x75409984691cbe))) (q (q (w 0x52e273855505e2 0x170c41380c50305 0x19443e8873d02da 0x14400e86330c76) (w 0x1a6c0a588cf053a 0x20c07485d91232 0x126178804882bb 0x169411a80b1014d)) (q (w 0x29ac0c6802301ee 0x18cc33d89e5138e 0xa74275830f003a 0x389422d8418814f) (w 0x1cc405389231a32 0x2ac432887d10e7a 0x5744928049119e 0x18cc327891b1232))))))))) (q (q (q (q (q (q (q (q (w 0x17640418051003a 0x1d40a3805181d2 0x15941c0405180a2 0x187c5778c5e80eb) (w 0xe0408980d7177e 0x20400e8bc305e2 0x2062ac801d03a2 0xbc40ea8e9f0865)) (q (w 0x1b9c193846d0be6 0x204328830f04aa 0x74028863f0c66 0x7402881d106e6) (w 0x214c0b08c5e8103 0xbc40458113101a 0x74404088d912a6 0x342040c01d00a2))) (q (q (w 0x13b456687e10562 0x19445358453120e 0x18cc33082b506de 0x74028863f061e) (w 0x740e883730666 0x192040c08100a2 0x741878633056a 0x212c144879280cb)) (q (w 0xbc40458113100e 0x742ec8bbb0a7a 0xce4089884a8107 0x10fc12a8583150a) (w 0xc3c31980830ca2 0x742ec80510c7e 0x204437188568107 0x2374178808b0226)))) (q (q (q (w 0x17643198083178a 0x20e00e805103a2 0x74028863f00c9 0x101c24986f880cb) (w 0x29d45a081cb10ae 0x3444c78b730f6e 0x1f443e387cf0e7a 0x1945e289310ca2)) (q (w 0x193c36680830666 0x1a6c31f830f0c66 0x14400e81d10bb2 0x8545de40658102) (w 0x20600e8bc3003a 0x6dc06b861f0425 0xbc40ea82150702 0x56c27c40838ab2))) (q (q (w 0x5c20b8a4304be 0x1ee436185bf0fca 0x1f443a8808311be 0x18cc2ac80810ca2) (w 0x29ec00e4081803a 0xadc30f83f08107 0x1cc4170829b055e 0x2d143e88271064e)) (q (w 0x58404186510fb6 0x8fc0458853101a 0x255446c82f103aa 0x20600e86330102) (w 0x2e00e800b1779 0x1b0c3f2815b09ed 0x2efc5de848d0f72 0x156400e81d10016))))) (q (q (q (q (w 0x181c229813c8017 0x194414e87d10e7a 0x18fc31980810016 0x74028806503a2) (w 0x2c229890e8017 0x3502005c01d00a2 0x4e42c240658272 0x18fc31986510f92)) (q (w 0xc2a040c051003a 0x2041b9408383fe 0x1440e8800b02ae 0xfe42f5400b803a) (w 0x1c3409980750b82 0x2062f9801c80eb 0x740b384531215 0x1d404080a786e6))) (q (q (w 0x74005805103a2 0xa6455e830680eb 0x13f4236858102de 0x3acc46c86e7087e) (w 0x1b3421d8633018e 0x1a6c00e864f03a2 0x10ec03a814b014e 0x740e884e70aaa)) (q (w 0x1d634d80510016 0x3a9c361809904c1 0x52a04cc01d0aaa 0x1d404c80810092) (w 0x126028843b0016 0x3fc08080610105 0x142041c16f122a 0x1b1c04140a781da)))) (q (q (q (w 0x29ac0c687028107 0x20940ad89f5090a 0x15e4069848d0e6a 0x18cc0538083108e) (w 0x74427385550876 0x1d404c801d0e1a 0xb0402480510016 0x141c005c01d00a2)) (q (w 0xadc12c82b88093 0x1c2a03ac01d0c66 0x2fc1d540838a7a 0x243c0418e7b08e6) (w 0x136c26e84070d86 0xa7400e830f0c66 0x211c25b816f028a 0x3a5439040838af2))) (q (q (w 0x11b42428c1b104a 0x242c158873d0106 0x1edc3e48973061e 0x1cc453580230f9e) (w 0x279431986510fa2 0x26600e81d11226 0x26400085c90075 0x1cf4485829d061e)) (q (w 0x1f443988a6b0046 0x744f286330ca2 0x185438f80828003 0x46aa857f08da) (w 0x25cc50787b714d6 0x1f1c3e7873d0e62 0x18cc32887d10f92 0x744489890b053a)))))) (q (q (q (q (q (w 0x10b47314001803a 0x1b0c0b782991486 0x4a42168e888107 0x1234412815b030a) (w 0x1b0c041884701a6 0x24540008aa51846 0x1244b4800b08a6 0x6b43634001803a)) (q (w 0x3343d38a0b01fa 0x43c084808d0c3e 0x121444284bb09b6 0x19443e48973030a) (w 0x7402489690c66 0x249425b816f0cf6 0x32c03a82d28133 0x1cf414e83790662))) (q (q (w 0x14dc32887d10e62 0x2012053c01d0c66 0x9f41b184dd02f2 0x1af468c869d0b02) (w 0x248c084848300f2 0x2c6492801d02b2 0x424361842d01e5 0x201430f8763022e)) (q (w 0xb3432782b301fe 0x249425b816f003a 0x8dc75583668197 0x16c419482571aaa) (w 0x209c05f80cb018a 0x29ac42480230132 0xc3c0588145014e 0x1d443e4891b053a)))) (q (q (q (w 0x1edc3e887310e7a 0x46429b86510f9e 0x25a4319800100e6 0x5a000c01d0092) (w 0x5bc14c8a43085a 0x260c35840238d86 0x185427285908133 0x26401fc5a9007e)) (q (w 0x1b0c2f1879f1186 0xa2413f890f10e2 0x310c1b08367064e 0x200c423815b0f46) (w 0xbc4045811304ba 0xbac07688cd122a 0x1f1c3a88973141e 0x18cc32887d10f92))) (q (q (w 0x8ea065c01d03a2 0x2b6c72082330c52 0x33617885e31186 0x141426984110c71) (w 0x3343ff81a30b42 0x3ae436182f104ba 0x2a9461187870a6e 0x25a400580cb0a4e)) (q (w 0xdcc000801d0092 0x262065c01d03a2 0x1e7c01f86b50992 0x9fc08488710d86) (w 0x2d143ed83270512 0x21240ad87a31886 0x22c089825d100a 0x233c178891b124a))))) (q (q (q (q (w 0x25cc3e887510002 0x19443e38a0f0f92 0x32c03981190a6e 0x7402489690c66) (w 0x167c47b810a807f 0x56424186bd143a 0x2494024803f1246 0x32c00088cf05e2)) (q (w 0x1254755811e8003 0x2d142b883cd0936 0x18cc21f86e71a86 0xfe199830f003a) (w 0x2b6c30f86c701fd 0x2660b784850502 0x36c04781e500dd 0x5340b282930d8e))) (q (q (w 0x2094016880300d2 0x14dc48588470132 0x239c01f8aa51846 0x2c00e80490c9e) (w 0x402489690102 0x740e88373003a 0x317c07688468017 0xbc412e815b0226)) (q (w 0x244a005c00b0002 0x740e8800b01da 0xf3422c851e8017 0x10fc3738d430f8e) (w 0x18cc29b80a70ca2 0xccc00e891b061e 0x8b4424403f920a 0x1f443a8811304ba)))) (q (q (q (w 0x18cc48285370ca2 0x246401f88cf05e2 0x7402489690002 0xec03a403f8016) (w 0x1cc4199816d181a 0x1be14e87d10e7a 0x241429b86510002 0x25a4319800b1232)) (q (w 0x201203ac01d0092 0x564045891f062a 0x18cc32887cf0f6e 0x31c178800112d2) (w 0x241429b803f00ea 0x74024800b1232 0x10c11c87228003 0x18cc19c8839052a))) (q (q (w 0x1d4400e8661061e 0x2e3e489730fa2 0x2bc01d80050125 0x3fc387861f064e) (w 0x29406f816f0962 0x4546dc809b014e 0xc3c49f80711b42 0x1f44398873d0876)) (q (w 0xdc65b86330ca2 0x16000801d0092 0x32dc319806f0ca1 0x10ec00e8049006e) (w 0x400289c90002 0xce40058d428077 0x2b343198681079a 0x1f244b9801d0cc2))))))) (q (q (q (q (q (q (w 0x282c008881e8017 0xe8423c8b0b064e 0x37c0b784b10e2a 0x11b40058841078a) (w 0x198407387390d02 0x1cf418781fb0076 0x1f244b987d10e62 0x18cc32887c7131e)) (q (w 0x740248037196e 0x421d8051000a 0x14dc6dc8912800b 0x14000843b00a2) (w 0x35fc43b4011803a 0xee000801d0092 0xe643a3850900bd 0xdc65b803b1b5e))) (q (q (w 0x144199801d0092 0x211a01dc0010876 0x534401403f8132 0x37c01f8877005a) (w 0xec552890b108e 0x12432780510a6e 0x1400e80010876 0x7402487870022)) (q (w 0x1240028eb9000a 0x1600e8001006e 0x187a008c5db0039 0x1407280490a1e) (w 0x39438c402d8002 0x60168001000a 0x16000827315ad 0x85c073800b1081)))) (q (q (q (w 0x1f244b987310e7a 0x143e3898f03f6 0x18ec32887d10ea2 0x20d2016c01d0c66) (w 0x1d4400280110016 0x18cc31d86510fa2 0x53c0e44005803a 0x215c373846d073e)) (q (w 0x1f246bf802d000a 0x19443e3898f03f6 0x10ec00086330c76 0x72002cdb9003a) (w 0x3f2005c00103c2 0x184c4fa811b04b6 0x428c800b0e92 0x216c46f80e51192))) (q (q (w 0xdc21d81310c66 0x1c44568402d803a 0x3f417485d70372 0xc1412d811d0612) (w 0x1740318531055e 0x407f811900aa 0x394464801d0876 0x237c016881302f2)) (q (w 0x294098863310b6 0x36400e80370876 0x35fc00e843b000a 0x37c32780d4800b) (w 0x74000800502de 0x244a002c00501de 0x4644668031030e 0x10ec5d18b4d1002))))) (q (q (q (q (w 0x7429c854b0a9e 0x2002016c0050002 0x14000801d029e 0x74442b4005805a) (w 0xb6002801d1092 0x7431983330785 0xdd400e40318002 0x2c4086403b800a)) (q (w 0x1f44018803b03a2 0x2ac432887cf0f6e 0x1406386330c9e 0x1cf40734031803a) (w 0x25cc2b687d10e62 0xe2417d403b8f92 0x245c052814102de 0xec1e186910662))) (q (q (w 0x25cc3e88731000a 0x431986510f92 0x20a201dc29d003a 0x14c401581850faa) (w 0x2fc4788ceb020e 0x29ac0c68003015e 0x514348832f0652 0x1cc439e83c30c0e)) (q (w 0x19443e489730fa2 0xa7400e80010c66 0x25cc2b681e70076 0x193c55886510f92) (w 0x7401880010c66 0x3b44674003800a 0xe00188cd000a 0x11b41c181710c71)))) (q (q (q (w 0x743198c1b0066 0x247a015c7c912e6 0x25ba018c00502b2 0xb40ca834b0622) (w 0x18cc31d85570996 0xc002801d0002 0x24941a685768067 0x15402382e90066)) (q (w 0x14c40b98a0b100a 0x260c004862b0d4a 0x61414089f10252 0x248c241800302ea) (w 0xc40008005050a 0xe7c3a1896e8013 0xb43e4880502e2 0x18ec00886510016))) (q (q (w 0x120c00e80010c66 0x1400488271246 0x27fc0ca896e8067 0x188c0af869d0c26) (w 0x934016811118b6 0x119435e8d1908b6 0x209c0198925143a 0xc40ac82850012)) (q (w 0x7400086330906 0x2600289230006 0x89417484b506b1 0x1e9c02384db0442) (w 0x5cc505817f0822 0x1a9431580130efe 0x271c1c484330502 0x12140c2800502ea)))))) (q (q (q (q (q (w 0x431980e2805b 0x8441274031803a 0x894421839d0242 0x2af43d380470d9a) (w 0x4c3bf81731416 0x4a4352862b0c4e 0xe2401684330502 0xdec0188917138e)) (q (w 0x743278185090a 0x5d4004867b0002 0x4e0028003104e 0x741f7805312d1) (w 0x316a016c0050002 0xce28e8031938e 0x44236884902e2 0x106c00e80090dce))) (q (q (w 0x4c016800b100a 0x290a008c005123e 0x1b0c517827d02f2 0x2c4028011124a) (w 0x1448f8013005a 0x11b41f188048023 0x1d2439686c30a32 0x175c309860f07de)) (q (w 0x4448b81950d22 0x740008633123e 0x4600280090026 0x1bbc15c812d0d01) (w 0x184c30789f512e6 0x103c02d87490e9a 0x18cc28c800b02c6 0xa140048013003a)))) (q (q (q (w 0x324434402d8002 0x5443938731131e 0x1f443e3812b08de 0x1b9c13485890b16) (w 0x2a432887db0c46 0xc3c31983ef124a 0x19ec002891b003a 0x414280090026)) (q (w 0x87c20380328077 0x3741a7802b0dbe 0x99442487510f6e 0x194431187d10f9e) (w 0xc166801d0c66 0x201414280131236 0x177c48b8905005a 0x14004867b0002))) (q (q (w 0xce008803b0d36 0x10cc07f8429067d 0x1a041c4846d0d4a 0x6342c089730a06) (w 0xd9c4ff8a970e92 0xc201fc01d0c66 0x12dc36f81551a26 0x57c42480dd069e)) (q (w 0x183c4b484e7007e 0x5e401d80330c26 0x245c482802d100a 0x7400885df050a) (w 0x19ec00180050002 0xdca004c0090026 0x74004801183a2 0xb6242807e8027))))) (q (q (q (q (w 0xd7c14180ed1005 0x282c02382e9064e 0x148c298802d0c56 0x4a41c48e890866) (w 0xc0c284850502 0x18fc32887d10ea2 0x7400480010c66 0x290c26280168063)) (q (w 0x2092019c6c3085a 0x24018803b88a6 0x18fc3488585003a 0x4c000801d0012) (w 0x7441f80088027 0x356c61f85ba8063 0x94c238806d0256 0x1f443a8853f0dce))) (q (q (w 0x18fc32887c7131e 0x7400086330012 0x16a40fc8908807f 0xadc4dc86b103d2) (w 0x1e7c2c886170cbe 0xc9c19a827b0db2 0x211c17c86230656 0x1f4439886c30046)) (q (w 0x25cc17587c7141e 0x175c01f891503a2 0x19443e480130062 0x431980090c7e) (w 0x165201fc90f003a 0x1b9c1298269065a 0x1f1c4c7830f0a7e 0x19443e88751175e)))) (q (q (q (w 0x7431980090c7e 0x349a021c001050a 0xac36f821f1186 0x245425b89071006) (w 0x56c42380dd0086 0xa145f383270c46 0xc166800b175e 0x175c3e787b70ea2)) (q (w 0xfc3e887310686 0x25cc00980311826 0x431f86510f92 0x74319800903a2) (w 0xe00e800908a6 0x260bc841b0065 0xc2a780050219 0x2412005c001003a))) (q (q (w 0x74001854f000a 0x61c48a40138002 0x152c5d18b4d00a6 0x153c00589130a72) (w 0x14000801d0006 0x400e80031002 0xb424786388057 0x2644401882508da)) (q (w 0x4c319840100ae 0x2c489802b119a 0x2d345d18053122a 0x4001854f000a) (w 0xabc1b44013803a 0x3fc5a78cd10a62 0x2e8c029800b0a4e 0x233406e8b4d09ce)))))))) (q (q (q (w 0x4c423816f0056 0x400e80030a9e 0x740018801000a 0x124c3d740018002) (w 0x16537831e8007 0x1ca4145400b8122 0x4e00082d9084a 0x1bf200ec00106d5)) (q (w 0xbb41e5402b81ca 0x7402c81d1025e 0xc746a4402d8002 0xc7413740318002) (w 0x376a018c0010062 0x16ac16880290372 0x1d1c34f89710b52 0x372c1b2860d0c12))) (q (q (w 0x1442014c15f0666 0xa449286bd04fa 0xc441380951092 0x16643138743138e) (w 0x10cc56d89830872 0xb448f82850906 0x4bc2a782ed018e 0x74408683fd0636)) (w 0x400e80590c9e 0x53 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,53),(1,933471774069999000500442685481),(2,2832522709305397053017337991178612572937134222),(3,14362280022),(4,17114734737),(5,2832522709305397060451628130560019175310540945),(6,139104864624713),(7,2040039),(8,8322490455),(9,125908511481896),(10,127008962437172),(11,14631420108),(12,12281348129),(13,11806880066010828169264),(14,1761404),(16,4685968447862754172966),(17,17114734751),(18,16913473660),(19,4888573283318027548572236979077265),(20,15368945785),(21,139652406632500),(23,9150670515491845480568),(25,140203907481760),(26,101165808476200),(27,17114521721),(28,16711393320),(29,85770027851804),(30,282116494062754068381933173276087810645080288526671902),(32,17114800168),(37,7010591510958326538280),(38,15436669071),(41,9408924972111030304809),(43,572025877991514141),(44,16912449588),(48,9195020328),(50,37783396506511534709342309),(51,9195003944),(52,9731907624),(53,648593671881523241),(56,819724409534857270),(57,1035897191648772182),(59,17181909044),(60,1139536064412196919),(61,1491011),(65,140203907080264),(66,1148554260595744888),(67,16711614588),(69,12349218856),(70,14631444625),(74,113810125062279),(75,125906363392052),(78,1157564206885044276),(81,15301918852),(82,711638018477965342),(84,628949710179360364168284536918),(86,140203907580119),(89,4686036006804832837673),(90,17114800180),(91,1441185968370737169),(92,16711622708),(93,116010960257179),(94,16175022289),(96,69277353599062),(97,127008962699396),(99,963870384137904182),(112,12282159236),(120,968374534258720808),(122,83022322901044),(125,9445818460806795747517),(126,1026889992394014806),(130,125909048443095),(132,1080933187922559062),(134,139102583201864),(138,118205956694088),(140,69277353427016),(146,1139511322648936488),(147,13577366650333441073193),(152,702630819223224348),(154,1892567),(155,7708197100479039342841568797958221),(156,1878069771674386533),(157,14765449268),(159,38387896246749454301323311),(161,1026938370905677910),(167,15369691319),(172,132505513459798),(181,628940642055373859503874424974),(187,9150553417502145052712),(189,138554573168781),(190,1121500773101920308),(194,1605789),(199,141301674082440),(204,1148554260595859576),(207,95118829191208),(210,90718635196456),(211,125905154768936),(212,238051851223081),(213,125905692565556),(215,125905155432500),(218,1026915284114505769),(219,17047003262),(227,309520677302442758594709684246),(231,100617059360808),(232,16979533911),(233,100616522227752),(234,127005875298344),(237,1040455772629491847),(239,140204713058519),(241,1035923583015108649),(245,767571185743399682469947285513),(247,4686036011203483729982),(248,38387896273771601955577897),(250,31434764813860839438417937),(251,4169428079252424957983),(258,128104984256552),(259,1049439877441421352),(261,113945944440104513876451369),(262,6789194543930004275240),(263,16711901399),(264,1117024664621465641),(268,12349333649),(270,11843354690257052016676),(284,114859759342613977125863469),(293,7707630123940825232703085951336476),(305,9298194941679692578857),(307,9408979024653212901496),(309,101167351906356),(316,1441221707330478097),(318,140202699489366),(320,1286291),(336,8154032906459559944223),(339,12282388532),(340,12550823988),(341,12013690932),(353,17114521783),(354,103366442500148),(355,101167016476724),(356,1031422182813835316),(357,103366442385460),(359,1396149973036613654),(364,15369691269),(374,12416639028),(375,136901614297140),(376,12416639016),(379,12415565864),(380,37783396506504934216425501),(382,16711622696),(385,472950223541218124266982146088),(390,13577312605488242360361),(391,67),(393,9408623198495705374772),(397,1031441968183803944),(399,628940642055360348704992313486),(418,105015642783903),(420,139100905914420),(427,108203214796074095909134377),(429,17114800312),(433,13577312604388730675217),(438,140204713050340),(440,1117015317564457080),(451,4686036008453496102941),(461,1139536064412303415),(465,126458200121478),(466,120958628175924),(467,36574286156372233718849553),(468,520014601475679303397908805705791305170999),(471,4612172457767900258321),(476,1062975421308510260),(478,1693419988264484965),(479,1116972981668618360),(483,38388006967746293204910118),(484,3300654586387551407578436753094382396029157380),(485,1139543211238670422),(488,8214655695967844510660144619077663),(495,1031441968183820340),(497,140753663393937),(500,13577312604388730724400),(501,136904567087156),(503,139652339015799),(507,544994935452770372),(517,140743864459297),(531,101166076813364),(533,1026906485068472348),(535,5192910949640875522083311016607930),(539,55011954535618799404376105),(543,4686036011203886415976),(544,36574359997423614150647840),(546,38085258954455229361668140),(548,1117010915222388856),(551,16711868563),(559,1711436586065633325),(561,1148548761762881695),(565,136905372770356),(575,136354877857879),(579,38388006922704246530187296),(584,139100570230836),(587,77380661434328480975609908),(590,1761485),(593,4686036011203685048382),(608,77076658808251026444042385),(611,16980517023),(615,4686036006804833099807),(628,15436906723),(632,103669226418631032005124134),(634,107598678045244540498288645),(637,1153061707843297487),(650,1117020816129425449),(651,6287839163020111044943508718927876),(652,175924612145169),(653,4612194982366664007697),(664,9798992004),(681,8376927352196233098610075601387524),(684,132506789404712),(685,33551454981412405790564396),(691,1080992019110461481),(693,282116494062754068381933173276087699946601447759880222),(695,828760199649271860),(698,2576175541247722080363811120365630),(706,125352446558295),(707,1445725305213214751),(711,89464975227459294124646417),(715,9445881516150320717996),(716,14765047940),(719,1507485),(721,9445881521098123239623),(723,1135037413527748797),(729,9150296695277598728215),(734,1148555357825917087),(744,14765138053),(750,136354274590840),(758,4686036008453496299568),(759,995365345026842728),(761,100063679012918),(771,1396163716932059167),(786,1441252493656227881),(798,126456051998839),(814,1697925786579566693),(819,9408668240540568223894),(821,108202919607636519910301769),(823,122059750613137),(828,140203169374423),(830,14905446623357811671084),(833,208915598770268),(837,10920981455022487576612),(849,1035947775090065607),(850,100615448461398),(851,945850874260566779193022922783),(867,10671546500),(872,1080965076310171760),(873,1153039715999678609),(877,12349317256),(879,932349587141869713),(880,87421241925765),(882,1116968033195065393),(883,572025880273813596),(885,16980582629),(886,3318031),(887,3481873),(890,238052790689840),(893,4686035995256873549846),(895,3547423),(898,1697919185616969759),(900,100614239846440),(907,3547433),(910,846777893941313576),(912,1819512527466643500),(919,101165808263208),(921,1148555906038071348),(925,16711606431),(926,3547447),(930,11843278096073809510408),(936,3547457),(937,12728730841903350251586),(940,3318105),(941,136905372770488),(945,175929443983377),(953,3383639),(956,3514711),(960,846777897297674292),(965,3416421),(980,10804772880),(987,3481969),(989,101167016550452),(992,9298019301845458190388),(997,14899929286),(1004,1085494519158644788),(1006,5387052824449145184297),(1010,9408974517204690960591),(1014,122060489285767),(1018,1144015472704012340),(1023,140200551833772),(1024,125352446599209),(1046,828750297198477328),(1052,4686017994055791935519),(1053,8892402622299001897102),(1069,4464634540572782354461),(1071,12282150964),(1072,519972560685220444057103921903401056059422),(1075,1117012568181407864),(1079,16710697012),(1082,1867923),(1088,14429913247),(1089,828760198709551156),(1095,9408956492909435781240),(1116,1711436585662931035),(1118,4686036006804832837680),(1122,12282265652),(1146,77380661434346622581719092),(1158,1080932088410931287),(1173,10920940921525658525704),(1189,1135037413527888044),(1198,175925551685661),(1201,14093884498194169839678),(1203,1153061707843231934),(1207,1139536064412590180),(1208,3383607),(1209,3416445),(1212,14093884498193834369086),(1217,2056412),(1218,140754468831452),(1221,37783470270965980770877486),(1222,9408956496205822492724),(1223,3383679),(1226,4612194984565083021344),(1233,116010826104884),(1235,16712007732),(1237,572025880273846376),(1238,10671538312),(1244,9445881521099398504638),(1251,1876173),(1258,1445724207446818917),(1259,1396185707164614694),(1262,1616862093603905637),(1267,1802455),(1283,38388006967745192753815583),(1285,10537320584),(1287,3383655),(1292,16712081460),(1294,17114833084),(1295,140754602819743),(1300,38388006967746290587664416),(1306,1761373),(1310,136901613240372),(1311,13825777797),(1332,13503584176538181550119),(1335,596749970605233053198351302801),(1336,139650191532151),(1340,4503234731298638601069813579309198),(1341,131956697145449),(1344,219),(1345,16712081592),(1346,8855464076159572877366),(1348,257513593355179524626093154321),(1354,4612235521360849780768),(1356,14020088513050675388461),(1362,126459139006569),(1366,117659958976631),(1368,136353804632183),(1374,140752254001312),(1378,1396163716931960863),(1389,15369732229),(1390,137454121574547),(1393,7674566190327676371077),(1402,1720444885033213983),(1407,1761476),(1442,4464643554372395450400),(1446,126451958226985),(1459,108202661339699891323461673),(1463,125358957019342),(1464,1711437685778710620),(1465,1860056470931300383),(1473,131951059410985),(1481,131956831232041),(1485,4686035992507624718367),(1489,131949516365865),(1495,175929444253737),(1501,8855464076159304409142),(1503,1026907584580100126),(1504,125352446664809),(1505,1026920778719633462),(1507,138553766912117),(1512,100066161918015),(1518,25703202864),(1522,1396180210076278806),(1523,175929444081696),(1528,1117018059497611305),(1541,15906603213),(1546,1711437685778686053),(1583,572025877991522335),(1590,15302541444),(1591,87421308928054),(1592,4686036008453496299552),(1621,130307430326404),(1624,7674638256168252850309),(1632,16980582584),(1634,2072772),(1650,4353679326864830865430),(1653,12349341831),(1658,1121496924476006559),(1659,1085497268072390820),(1666,12349530271),(1669,1126026915805282482),(1682,17114521759),(1689,1071984270166999175),(1697,4686036011203080994878),(1708,4686022498754260090912),(1727,1761437),(1732,14899929223),(1742,89464975227449398050234376),(1746,175930383532063),(1755,13872514559911377379369),(1756,2072791),(1764,1761439),(1768,10804756496),(1773,8781690634858375987335),(1785,623994323909329218578687262853),(1789,1116980128896811128),(1792,1117012568382251128),(1794,1117015316825890936),(1812,1121528260959649904),(1813,108203546837467422882717769),(1824,100615448461384),(1836,9150666049822886010953),(1855,125358352932996),(1875,139646433435735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2739457 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x37ea016c00107d5 0x3448840318772 0x7401480070dd6 0xc4a006c00100b2) (w 0x18ac2de80298592 0x14c422e87ec807f 0x279c16c8427002e 0xc6a009c2f70026)) (q (w 0x69c00940438002 0x40a009c49d0002 0x14c4030820d009e 0xaa419283890482) (w 0xb1c2cf8427086a 0x19ec17b82cb1346 0x11e00081a7001a 0x1b9a024c5ab03e1))) (q (q (w 0xb64061404f969a 0x203c002885480a3 0x121c0ad816302be 0x20cc351804d12a2) (w 0x2a04228853b0092 0xdc4224893b1afe 0x11b4028804f1222 0xb344f3849d05b2)) (q (w 0x1600686610d36 0xf4413846d070d 0xa8c0bc866f09b6 0x247c16888050822) (w 0x128c0e185b70b1e 0x124c1f281ef1236 0x8e438b873d1a86 0xccc33087d10ea2)))) (q (q (q (w 0x18bc32887c912e6 0xea400386470a9e 0x1f1c3a88973131e 0x194400b87d10f92) (w 0x18bc54089c70a9e 0x14003891b120a 0x191c166807b001a 0x82c2ba4005808e)) (q (w 0x1ec0f786510ae6 0x18bc1998647059a 0x2b6c69987dc807b 0x139c2938281090a) (w 0x9c401404d969a 0x31c42f6816304e2 0x5bc25a84db08da 0x1344128057108e))) (q (q (w 0x153c5a685c10fb2 0x5c2ec8411007a 0x3431789c71502 0xa1437a404d8002) (w 0x2e8c328803d0fa2 0x34323862f009a 0x38142d98446809b 0x10cc26d841f0926)) (q (w 0x203a027c175090a 0x20ec243809102c6 0x25426d83a308da 0x15c42a816f1c0a) (w 0x13c42d4804f1066 0x24ec1c781c303e2 0xccc21d86470cc2 0x2a0400b84111222))))) (q (q (q (q (w 0x2b6c6998598809f 0x33da02ec4e7090a 0x7d41d7818d0b02 0xc202fc1630506) (w 0x9c537831f0bea 0x11b402f880f0122 0x5bc70284e109b6 0x174419805710aa)) (q (w 0x139c2e087d90aa2 0x3434d82cd009e 0x104402689110666 0x44e38a81002e) (w 0x3fc1dc806a809f 0x1bec1d780c50b02 0x3404f81630506 0xc40b5405f8002))) (q (q (w 0x203c04880270bea 0x138426d846d00be 0x21540b78e05012a 0x1f6402e883300ae) (w 0x14ec49d84e70b82 0x34208804f0a4e 0x2a0400b869b059a 0x40268911138e)) (q (w 0x5d42428abc804f 0x380402f880e8063 0x25455e84e108da 0x15c42a816f1c0a) (w 0x24ec27380311066 0x1b344a8854d0092 0x19ec0268911004e 0x5c00686610d36)))) (q (q (q (w 0x11c00289c71502 0x35fc0198924800b 0x2a013c1311ba2 0x12d4492881301be) (w 0x216c05287a90046 0x18bc16680270246 0x2e54080170822 0x29402880231249)) (q (w 0x2c2c783a700e6 0x19443e88717138e 0x3431781190a9e 0x5e436940278c82) (w 0xc601b86cd1026 0xa9454c83570791 0x7ac30b861b0546 0x367400f80310036))) (q (q (w 0x30433d858f0d16 0x1f4438b873d0ea2 0x1f1c50787c912e6 0x1904317854f0ca2) (w 0x166200fc109050a 0x12140dc83b91bb6 0xd8c09881f30b02 0x4642a7876300b6)) (q (w 0x5c2e584e7050a 0x1444928a81138e 0xcbc4c540318002 0x11b45d786810d06) (w 0xc4402808d09b6 0x144492801b04fa 0x5c1f2801f00e6 0x4241428a81138e)))))) (q (q (q (q (q (w 0x1c5c4b987b7004e 0x1f443e487cf0ea2 0x1ec08c854f0ca2 0x1904006862f059a) (w 0x2d341d388028037 0x8c0298009108e 0x37ca00fc00d0c5e 0x3fc36380278712)) (q (w 0x63402a884702de 0x1a2c6ce8211158a 0xa1433d85070386 0x1f4438b873d121e) (w 0x343178ba30ca2 0x76c01440318c82 0x10cc56d85990c56 0x2a044e38017090a))) (q (q (w 0x1b7a014c00109ce 0x200c193809114f2 0xa44128519175e 0x1c14423816f08c6) (w 0x1d4401889090b96 0x2e8c48786510fa2 0x18bc48a84b3003e 0x6c21d8641001a)) (q (w 0x114c54089c7002e 0x6e00280470036 0x1aa405d82ab1a15 0x1b8426081530a62) (w 0x42e584630122 0x223c224844c803f 0x1c212849d05b2 0x2145d789508053)))) (q (q (q (w 0xc32018c0b7101e 0x1114390844707a2 0x14942a68a99071a 0x139c02985cb12a2) (w 0x6e40e181bb1276 0x2f9430b861d0546 0x25cc3db8607158a 0x1d243a689710ee6)) (q (w 0xb3403d80310e8e 0xcc4067864d0876 0x2a0443383e512b2 0x344a28911138e) (w 0x10cc4c1803e8063 0x1d1201fc001090a 0xa142a6876300b6 0x3e40d78026809b))) (q (q (w 0x101435586df1bf6 0x380410c8091143e 0x8441d1804d101e 0x3433d85070386) (w 0x6644a88e051222 0x219c01f80951066 0x9e0008a81138e 0x22453486ed0f59)) (q (w 0x1bbc3db80a1061a 0x1343a681c10376 0x1d8c207805b02c6 0x2b8a027c2850a9a) (w 0x7c6fd83b902f6 0x203c7008091143e 0x9c49d84e7009e 0xf9401f8833012a))))) (q (q (q (q (w 0x5bc702886712a2 0x215454089c70332 0x2564014843b0062 0x19ec023801b1222) (w 0x160008005001a 0xb3c16981bb0cf9 0x69c46288cc8037 0x4c02184530002)) (q (w 0x25c720885e8027 0x10ca00fc001119a 0x53c013c0710bde 0x7c2a7800d084a) (w 0x41ef401f8026 0x4015401f803e 0x7e002801e8053 0xae00f80050be5))) (q (q (w 0x11b433386e71229 0xbb409d8b4d0356 0x3446280971c82 0x114c00082a7002a) (w 0x7c002802b0026 0x317c68288548027 0x644ac82ed001a 0x236c4c680291242)) (q (w 0x160008013000a 0x14c2009c00108d6 0x83c0828d89089e 0x14327800705b2) (w 0x20345c18a88802b 0x20c402b88530da2 0x12443780b90b3e 0x1400781c31726)))) (q (q (q (w 0x343308047002a 0x7e00080130666 0x40408380f50d8d 0x20ac02b884d02de) (w 0x3400f80b90b3e 0x400a8005001e 0xae000886e803f 0x7dc409821910b1)) (q (w 0x167c7148837009a 0x70c00280b906b6 0x54002802b0002 0x4e00f8013008e) (w 0x3c00980b5127d 0x4e000801f000a 0x40028a3d0eb5 0x41c07a8c6e802b))) (q (q (w 0x237c21b816f0202 0x28f400a88d906b6 0x4c4698047001a 0xb40008005001e) (w 0xc6a14005800a 0xe19985390ca2 0xb12006c001058d 0x415340138002)) (q (w 0x7e00082a8802b 0x269a016c0010f01 0x43dd40318002 0x10e00087c0807f) (w 0x125a023c0010691 0x444140498002 0x13e0008732809b 0x5f2028c0010add))))))) (q (q (q (q (q (q (w 0x403b40538002 0x16e00087f480ab 0x9aa02ec00111e9 0x402c405f8002) (w 0x18600089a280b3 0x3d2031c0011189 0x4248406b8002 0x1be00082ec80db)) (q (w 0x2d2039c00105dd 0x405c40758002 0x1ee00083a480ef 0xbda03fc0011431) (w 0x40d240818002 0x660008018810b 0x67a044c0010275 0x4103408f8002))) (q (q (w 0x25e000871c8127 0x49204cc0010c49 0x4131409b8002 0x28600080f0813f) (w 0x272053c0010e11 0x1dc66040018002 0xae0158910813b 0x1f42057c02512ad)) (q (w 0x402058cdb70352 0x2040ba86db02ee 0x18ec32388da816b 0x2ee34d80288173) (w 0x4a042c0850019 0xd1417381cf008e 0x11e17880150136 0x21429880eb00bd)))) (q (q (q (w 0x26e00a82f10142 0x16442486a5008d 0x2f9c60a8da5014e 0x25cc3e887510032) (w 0x1a6c1f783bd0f92 0x11e00289170a7a 0xc2050c0e500b5 0x2fe00780a78ace)) (q (w 0x862d581c30041 0x236a060c03f0369 0x24344a840c3818e 0x31e3158c6c818b) (w 0x14497896f1261 0x146dc89168193 0x322065c0051262 0x24c4065843b013a))) (q (q (w 0xbe4425409d800a 0x146bf88811052 0x141c0018081154a 0x27431783330c8e) (w 0x245c496807f125e 0x4d44934003800a 0xe00289170006 0x245c00180bb11a1)) (q (w 0x5bc01a4003800a 0x20a402b884b006b 0x32600280810b3e 0xc06488010079) (w 0x212a065c005013a 0x640378d0518be 0xc04e80cb11a2 0x1fc4974003800a))))) (q (q (q (q (w 0xe002892d0006 0x247a04ecdb90795 0x33604e80cb9b72 0x3462958631026d) (w 0x350c17c84990495 0x1f244b981ef0ae6 0x2182069c63b0ca2 0x263c06880d31172)) (q (w 0x15cc2da878b12e6 0x7bc6a187c90f8e 0x18ec187852b0ca2 0x34633083330c62) (w 0x209a06ac0810b3d 0x115206bc82b026a 0x11bc2b884a10ea6 0x2a546ac854308e2))) (q (q (w 0x35c0af82f918e2 0xccc318863b061e 0x35e06a80d10cc2 0x36644081351099) (w 0x36448d81430ae9 0x34406b80050102 0xccc0668059061e 0x15aa068c003059a)) (q (w 0x70c09f89d701a6 0x7bc1f68573061e 0x1f4439e83331a86 0x19443e4897308be) (w 0x198431d86310a8a 0x7bc2b985750006 0x33402c80d10a8a 0xc18782cd0666)))) (q (q (q (w 0x32c6dc8158819b 0x109401340cb80b2 0x34144244027919e 0x26c00c82f11072) (w 0x145e140d1804e 0x34c04d814281a7 0x346002863101a2 0x151401385ef0111)) (q (w 0xc06680cb01a2 0x32e0408880804f 0x3360af8a3518e1 0x32c05a88551066) (w 0x1b6c066883081a3 0x2a0c01888530126 0x204001863501a2 0x26c46d40cb8196))) (q (q (w 0x2a0c05088d88137 0x1a6c04080cb0136 0x57c243409b803a 0x4d4419846d1276) (w 0x28603f8d7f13ce 0x1fc0508dc910a9 0x254200ec09b003a 0x1404d801d017e)) (q (w 0x1a6c01488da803b 0x3c03f80a68053 0x1404d801d0052 0x20b200ec027000e) (w 0x2d140ad816308a6 0x1f1c1998b73102a 0x191400186310ca2 0x1a9c4204027803a)))))) (q (q (q (q (q (w 0x17bc02c40298876 0x9c01481d10112 0x18c432887c7131e 0x9e00e86450006) (w 0xa604080d5006a 0x10aa04dc005177d 0x74402c809b00ae 0xa401a80050b3e)) (q (w 0x32aa014c01d0102 0x120c662898500f6 0x1ee00280810d92 0x215403d805700b1) (w 0x2042cf80351066 0x2442014c029003a 0x7204dc8db00f2 0x151401e40a18022))) (q (q (w 0x17cc01ec01d0006 0xa4050806f003a 0x9e2cf80268143 0x33ac080806b0145) (w 0x1ae002816f020e 0xa42a280a1004e 0x1bc03540278006 0x2dc2c388da8143)) (q (w 0x215440780890672 0x1b2424184c707c6 0x1d6427a8456814f 0x181c28b801b0c36) (w 0x1f5c3c4873d0472 0x2dcc06787ef0e8e 0x198400e864515ea 0x6e19980030c6a)))) (q (q (q (w 0x124c3728bdd12c5 0x39fc29884db1416 0xbc24281851bf6 0xbe002887502de) (w 0x11b44d685d11bf5 0x25cc4078b71077e 0x258c6ac87e702c6 0x24465840b78cc2)) (q (w 0x9c414180a3101e 0x11b42ee85ed012a 0x2f405b849309b6 0x5bc43a802f1066) (w 0x1914540801b10aa 0x29c02c8635128a 0xccc001801d0052 0x9c46d8005004e))) (q (q (w 0x215402b88328037 0xbe03780a10b3e 0x7405380590036 0x3200dc0270052) (w 0x6a013c0050182 0x15c418401b80fe 0xd42cf802990a6 0x2544062803d0102)) (q (w 0x214a01ec01b003a 0x236405080890542 0xc31880c5007a 0xe00d801d12a2) (w 0x21c2cf806b0051 0xc00d801d00ee 0x233a00dc0210007 0x141cd401d9b72))))) (q (q (q (q (w 0x7402c8db90043 0x102c5a2401d80b2 0x2f1c5e08d430dce 0x14199867b0006) (w 0x18d405980d08053 0x19ec3668029125e 0x1434d80030bb2 0x18c42c180a88053)) (q (w 0xa448b80070286 0xc00e867b0172 0x26aa014c0050d36 0x176446d8a851786) (w 0xa4002801d0006 0x2ec0238002803b 0x7405d8007003a 0x234400d8926803b))) (q (q (w 0x2cc001401b800a 0x159c049818e8053 0x176403b80550062 0x193c003800f0006) (w 0x112200ec005003a 0x7201ec1010e5e 0x32400e40118022 0x14f421f40478022)) (q (w 0x44001862f0b06 0xccc0588047808e 0x44001801d0c8a 0x2eec542843e80af) (w 0xc2ec862f00ae 0x110202bc0050022 0x15c00c80470a96 0x18bc00e86450006)))) (q (q (q (w 0x14d400d40118022 0x24bc00789270006 0x2aa00dc0050022 0x1f40bc808d00d2) (w 0x9e40a48271100e 0x127c0af80cf1736 0x2a0401a88291096 0x1bfc3a8801d0072)) (q (w 0x330401289790fde 0x24bc007892705fa 0x1400183330022 0x6e00288d10036) (w 0x26a012ccc10135 0x4400e843b05fa 0x7421d8025000a 0xaa012c0050022))) (q (q (w 0x7400189dd1c56 0x4401280af0036 0xd4267884c8073 0x2bc00e8003001e) (w 0x236a023c0110102 0xc01a8855140e 0x94057801b003a 0x11a02bc0110102)) (q (w 0x9400d80570072 0x7421d809a804b 0x2ba01cc0050022 0x4446d8039117a) (w 0xc01282850036 0x1ac21b88d28073 0x1dc66080af0052 0x940088039001e)))))))) (q (q (q (q (q (q (w 0x22400dc01b0006 0x9600880af0906 0x1a6c04280e100b5 0xa600d82f1002a) (w 0x6c008802f0039 0x1cec00d4011804a 0x33d4425402f8022 0xb840dc81e3078e)) (q (w 0x54514832700a6 0x2e6c0088073001e 0x740148003050a 0x1400d8019004a) (w 0xe4017884c8073 0xa145cd8011001e 0x9400e80290006 0x3f2001c01b0032))) (q (q (w 0x24bc00180050b0a 0x99c4ac4011800a 0x66001800712a2 0xc00c809d0211) (w 0x6403d80c48033 0x216c098401980b2 0x14a40388631014a 0xc040806d0022)) (q (w 0x18b4000805c8037 0x109424e866d111e 0x20400d800712b2 0x14001850709d2) (w 0x7441b689588003 0x16400c85d90002 0x1aa000c003000a 0x25c06340198102)))) (q (q (q (w 0x4e00280810026 0xbe2000c0190001 0x167c05281310662 0x1c400dc003006a) (w 0x4283863d0a56 0x7600180810022 0x13c00b84d50b45 0x12bc24e89e70f96)) (q (w 0x248405a803d0cf2 0x141c040801d12b2 0xd4423401d8006 0x114c412808112ba) (w 0x14ac1de87d10ea2 0x6600c8846804b 0x7423f80d50049 0x2f42012c0110a0e))) (q (q (w 0xd442082f908a6 0x9404080d5103e 0x14ac283847f0002 0x2542012c01d0022) (w 0x252c6054029838e 0xbe00285a7049a 0x107c3bc8493088d 0x17745b7879b09b2)) (q (w 0x11fc2d485c50cd6 0x2f44ac86c30a0e 0xc0028911071e 0x81400f800c8073) (w 0xe42fd8601085e 0x2444009852d005e 0x57c01486c3017a 0xd442a80cf0662))))) (q (q (q (q (w 0x11fc33d84e51502 0x20446d89590a0e 0x4400e80d51066 0xc0028001004a) (w 0x14c40278adc8003 0x214070805e8023 0x600082f1002a 0xbc400a834d0095)) (q (w 0x23c181802c803b 0xb9417080450ffe 0x214028801103a6 0x4600e82f1002a) (w 0x24940008135127d 0xc753401d8006 0x84467401d803a 0x6a00fc01d006e))) (q (q (w 0x20400f89230286 0x7401b8ab1119e 0x35401d401b800a 0x10c4dc401f8036) (w 0x339453d829b0d86 0x2f4400c82f9019e 0x13c0e880591212 0x1404080350246)) (q (w 0xdc558800108a6 0x17cc00e801b003e 0x4d449d40198036 0x6e00c89210002) (w 0x2f435880fb0025 0x2a042ac85bf0d86 0x203c28d89568027 0x244472c808b00f2)))) (q (q (q (w 0x354027801312a2 0x236c4ac892f0102 0x6c21d80011276 0x4e00180050032) (w 0xc2748011127d 0x23c0064011800a 0x754170801d0ffe 0xbc400a80010022)) (q (w 0xc0c04b400d8026 0x23c17880e100ce 0xb9417089590ffe 0xbc400a893b03aa) (w 0xc000800d0026 0x15426a84328003 0xbf40db810700c2 0xc2006c0030002))) (q (q (w 0x417e800d0126 0x2452000c0010082 0x2f4019400d8006 0x465408175121e) (w 0x211c400863110b5 0x241c46688250106 0x40068011121e 0x13544b34013800a)) (q (w 0x28fc02687ff013e 0x224013803f0906 0x4c00a806f00c6 0xac000800d0022) (w 0x1f4438b858e801b 0x29c431886510016 0x12744ac8059127e 0x249403f8db9026a)))))) (q (q (q (q (q (w 0x4499854711be 0x2562005c0050006 0x34005845300fe 0xe9c052400b8006) (w 0x240118631100a 0xdc400807101fa 0x4600280030002 0x13ec3f280550a29)) (q (w 0x2b42408475002e 0x1b0c008800703be 0x114c003c0050002 0x6440cb85528023) (w 0xcc41ae81f50e8e 0x56c2a38283019e 0x236c558880f10aa 0x2f40198945125e))) (q (q (w 0x2a0403a80090046 0x4400280010876 0x1e006800b000e 0x2600181b700c5) (w 0x2242cb84c90065 0x2a04037803f017a 0x1c00486c3002a 0x1b042b38654800f)) (q (w 0x2e0008005001e 0x2c4a884530211 0xc006800712aa 0x14d40078926800f) (w 0x140008bf10a82 0x364ea80988017 0x18fc02c865d1b6d 0x4544838119021a)))) (q (q (q (w 0xc00080070016 0x24ba007c02b000a 0x46001800501fa 0x36e400280790185) (w 0xfdc49f401380b2 0x249457f813506f6 0xe001801112b2 0x2c01b8aad00c9)) (q (w 0x57c4ca40158c6a 0x3494419846d10aa 0x544908d7f13ce 0x4c00885830006) (w 0xe0008007001e 0xc0078453125d 0xec44954015800a 0x17a41f483290ab6))) (q (q (w 0x1ecc1af8b67024e 0x4e43a487110f2a 0x42c182850016 0xc00a845311b6) (w 0xe00780070026 0x1af450e806f0091 0x63410e401380b2 0x160c00580630132)) (q (w 0x2400980070022 0x2482008c0010006 0xc00480110586 0x114c006892e8023) (w 0x2c00480130022 0x4001800f000e 0x2fc0004003800a 0xc00385d9000a))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2739457 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3905,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1026,(R u101 Z1999 101),Z2909⟩,⟨⟨Z308,Z4008,Z308,Z308⟩,(R u32 Z1197 32),(R u112 (R u106 Z2366 106) 112),(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),Z4101,(R (R u76 (R Z614 u74 74) 76) u108 108),(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,(R Z1470 u30 30),(R Z2591 u122 122),Z3473⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1734 u42 42),Z2753,Z3742⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3947,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1060 85),(R u57 Z2083 57),(R u121 Z2939 121)⟩,⟨⟨Z378,Z4027,Z378,Z378⟩,(R u57 Z1245 57),Z2402,(R Z3234 u64 64)⟩,⟨⟨(R Z670 u69 69),Z4130,(R Z670 u69 69),(R Z670 u69 69)⟩,(R Z1547 u96 96),(R Z2642 u123 123),Z3524⟩,⟨Z921,(R Z1814 u100 100),Z2797,Z3813⟩⟩,⟨⟨⟨Z113,Z3965,Z113,Z113⟩,(R u85 Z1104 85),(R u44 Z2177 44),(R u57 Z3003 57)⟩,⟨⟨Z476,Z4046,Z476,Z476⟩,Z1325,Z2428,(R u112 Z3296 112)⟩,⟨⟨Z737,Z4154,Z737,Z737⟩,Z1572,Z2660,Z3591⟩,⟨Z944,(R u101 Z1895 101),Z2838,Z3839⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3984,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1157 85),(R u101 Z2311 101),(R u57 Z3106 57)⟩,⟨⟨(R u76 Z546 76),(R Z4079 u100 100),(R u76 Z546 76),(R u76 Z546 76)⟩,(R Z1389 u123 123),(R u112 (R Z2486 u108 108) 112),Z3331⟩,⟨(R u32 Z785 32),(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),Z2688,Z3660⟩,⟨Z984,(R u101 Z1940 101),Z2871,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3911,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1033,Z2017,(R u57 Z2915 57)⟩,⟨⟨(R Z326 u5 5),Z4012,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u32 Z1202 32),(R u112 Z2370 112),Z3193⟩,⟨⟨Z618,(R Z4107 u100 100),Z618,Z618⟩,(R u85 Z1487 85),Z2601,Z3500⟩,⟨(R u85 (R u65 Z873 65) 85),(R u106 Z1758 106),Z2767,Z3775⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3953,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1065 85),(R u121 (R u106 Z2100 106) 121),(R u121 Z2943 121)⟩,⟨⟨Z403,Z4031,Z403,Z403⟩,(R u121 Z1268 121),(R u112 Z2411 112),Z3241⟩,⟨⟨Z678,Z4142,Z678,Z678⟩,(R u32 Z1554 32),Z2648,Z3563⟩,⟨Z925,Z1825,Z2806,Z3821⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3971,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1109 85),Z2207,(R u57 Z3013 57)⟩,⟨⟨Z528,Z4051,Z528,Z528⟩,(R (R Z1339 u74 74) u122 122),(R u112 Z2465 112),(R u112 Z3304 112)⟩,⟨⟨Z749,Z4158,Z749,Z749⟩,Z1595,Z2664,Z3615⟩,⟨Z956,(R u37 Z1910 37),Z2842,Z3859⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3991,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1169 85),(R u101 Z2322 101),(R u57 Z3118 57)⟩,⟨⟨Z551,Z4087,Z551,Z551⟩,(R Z1393 u123 123),Z2537,Z3341⟩,⟨Z805,Z1659,(R Z2697 u100 100),Z3668⟩,⟨Z990,(R u37 Z1961 37),(R Z2885 u64 64),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3916,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1038,(R u112 Z2045 112),(R u57 Z2920 57)⟩,⟨⟨Z335,Z4016,Z335,Z335⟩,Z1224,(R u106 Z2374 106),(R Z3205 u122 122)⟩,⟨⟨Z647,(R Z4111 u100 100),Z647,Z647⟩,Z1496,Z2618,Z3509⟩,⟨Z896,Z1774,Z2776,Z3783⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3957,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1073 85),(R (R (R u106 Z2164 106) u108 108) u122 122),(R u57 Z2948 57)⟩,⟨⟨(R u1 Z408 1),Z4036,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1282,(R u112 Z2415 112),(R Z3259 u123 123)⟩,⟨⟨(R Z718 u74 74),Z4146,(R Z718 u74 74),(R Z718 u74 74)⟩,(R u32 Z1559 32),Z2652,Z3570⟩,⟨Z930,(R u44 Z1836 44),Z2814,Z3826⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3976,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1130 21),(R (R Z2221 u108 108) u123 123),(R (R Z3074 u28 28) u64 64)⟩,⟨⟨Z532,Z4057,Z532,Z532⟩,(R Z1363 u28 28),(R u112 Z2475 112),Z3318⟩,⟨⟨Z771,Z4162,Z771,Z771⟩,Z1599,Z2674,Z3619⟩,⟨Z969,Z1931,Z2852,Z3864⟩⟩,⟨⟨⟨Z284,Z3997,Z284,Z284⟩,Z1182,Z2349,(R u121 Z3138 121)⟩,⟨⟨Z558,Z4092,Z558,Z558⟩,(R u76 Z1428 76),Z2562,Z3412⟩,⟨(R u112 Z812 112),(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2710 21) 37),Z3703⟩,⟨(R Z1013 u28 28),(R u101 Z1985 101),Z2897,Z3896⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3942,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1044 21),(R u112 Z2052 112),(R u57 Z2926 57)⟩,⟨⟨(R Z347 u69 69),Z4021,(R Z347 u69 69),(R Z347 u69 69)⟩,(R Z1232 u96 96),Z2398,(R Z3210 u122 122)⟩,⟨⟨(R Z665 u69 69),Z4126,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1543,Z2630,Z3517⟩,⟨Z901,Z1809,Z2793,Z3789⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3961,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1080 21),(R (R (R u106 (R Z2169 u74 74) 106) u108 108) u122 122),(R u57 Z2955 57)⟩,⟨⟨(R u65 Z449 65),Z4042,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1311 u28 28) u30 30),Z2420,Z3291⟩,⟨⟨(R Z723 u74 74),Z4150,(R Z723 u74 74),(R Z723 u74 74)⟩,(R u32 Z1563 32),Z2656,Z3577⟩,⟨Z936,(R u101 Z1890 101),Z2829,Z3830⟩⟩,⟨⟨⟨Z157,Z3980,Z157,Z157⟩,(R u21 Z1142 21),(R u37 Z2278 37),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R u76 Z542 76),Z4061,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1367,(R u112 (R Z2482 u108 108) 112),Z3323⟩,⟨⟨Z775,Z4166,Z775,Z775⟩,(R Z1603 u96 96),Z2680,Z3639⟩,⟨Z980,(R u101 Z1936 101),Z2859,Z3874⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4003,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u32 Z1191 32),(R u112 Z2359 112),Z3155⟩,⟨⟨(R u76 Z599 76),Z4097,(R u76 Z599 76),(R u76 Z599 76)⟩,Z1435,Z2583,Z3427⟩,⟨(R u112 (R u76 Z821 76) 112),(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2736 85) 101),Z3722⟩,⟨Z1020,(R u101 Z1995 101),Z2904,Z3900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3906 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1027,(R u101 Z2000 101),Z2910⟩,⟨⟨Z309,Z4009,Z309,Z309⟩,(R u32 Z1199 32),(R u112 (R u106 Z2367 106) 112),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),Z4102,(R (R u76 (R Z615 u74 74) 76) u108 108),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,(R u85 Z1475 85),(R Z2592 u122 122),Z3488⟩,⟨(R u21 (R u1 Z849 1) 21),(R u106 Z1755 106),Z2764,Z3752⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3948,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1061 85),(R Z2086 u42 42),(R u121 Z2940 121)⟩,⟨⟨Z379,Z4028,Z379,Z379⟩,(R u57 Z1248 57),(R Z2404 u48 48),(R Z3235 u64 64)⟩,⟨⟨Z671,Z4131,Z671,Z671⟩,(R Z1548 u96 96),(R Z2644 u123 123),Z3525⟩,⟨Z922,(R Z1815 u100 100),Z2802,Z3814⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3967,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1106 85),(R u44 Z2179 44),(R u57 Z3010 57)⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4047,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,(R Z1336 u122 122),Z2434,(R u112 Z3298 112)⟩,⟨⟨Z742,Z4155,Z742,Z742⟩,Z1579,Z2661,Z3596⟩,⟨Z945,(R u101 Z1896 101),Z2839,Z3841⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3985,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1166 85),(R u101 Z2316 101),(R u57 Z3111 57)⟩,⟨⟨(R u76 Z547 76),(R Z4080 u100 100),(R u76 Z547 76),(R u76 Z547 76)⟩,(R Z1390 u123 123),(R u112 (R Z2487 u108 108) 112),Z3333⟩,⟨(R u32 Z791 32),(R (R u32 (R Z1630 u30 30) 32) u64 64),Z2691,Z3661⟩,⟨Z985,(R u101 Z1941 101),(R Z2880 u64 64),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3913,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1034,Z2023,(R u57 Z2916 57)⟩,⟨⟨Z331,Z4013,Z331,Z331⟩,Z1215,(R u112 Z2371 112),Z3198⟩,⟨⟨Z621,(R Z4108 u100 100),Z621,Z621⟩,(R u85 Z1488 85),Z2615,Z3501⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1761 u100 100),Z2768,Z3776⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3954,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1066 85),(R u121 Z2102 121),(R u121 Z2944 121)⟩,⟨⟨Z404,Z4032,Z404,Z404⟩,(R u121 Z1271 121),(R u112 Z2412 112),Z3246⟩,⟨⟨Z684,Z4143,Z684,Z684⟩,(R u32 Z1556 32),Z2649,Z3564⟩,⟨Z927,(R u44 Z1827 44),Z2811,Z3823⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3973,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1110 85),(R (R Z2217 u108 108) u123 123),(R u57 Z3014 57)⟩,⟨⟨Z529,Z4052,Z529,Z529⟩,(R (R Z1340 u74 74) u122 122),(R u112 Z2469 112),(R u112 Z3307 112)⟩,⟨⟨Z753,Z4159,Z753,Z753⟩,Z1596,Z2665,Z3616⟩,⟨Z957,(R u37 Z1911 37),Z2849,Z3860⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3992,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1170 85),Z2325,(R u57 Z3124 57)⟩,⟨⟨Z554,Z4088,Z554,Z554⟩,Z1422,Z2541,Z3347⟩,⟨(R u112 Z807 112),(R u37 (R u1 Z1666 1) 37),(R Z2698 u100 100),Z3670⟩,⟨Z992,(R u37 Z1970 37),Z2886,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3917,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1039,(R u112 Z2046 112),(R u57 Z2922 57)⟩,⟨⟨Z343,Z4017,Z343,Z343⟩,Z1227,Z2382,(R Z3206 u122 122)⟩,⟨⟨Z648,(R Z4112 u100 100),Z648,Z648⟩,Z1532,Z2619,Z3510⟩,⟨Z897,Z1775,Z2790,Z3784⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3958,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u85 (R Z1075 u69 69) 85),(R (R (R u106 (R Z2166 u74 74) 106) u108 108) u122 122),(R u57 Z2950 57)⟩,⟨⟨(R u65 Z443 65),Z4037,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1288,(R u112 Z2416 112),(R Z3260 u123 123)⟩,⟨⟨(R Z719 u74 74),Z4147,(R Z719 u74 74),(R Z719 u74 74)⟩,(R u32 Z1560 32),Z2653,Z3572⟩,⟨Z931,Z1841,Z2815,Z3827⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3977,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1131 21),(R u44 Z2231 44),Z3096⟩,⟨⟨(R Z534 u12 12),Z4058,(R Z534 u12 12),(R Z534 u12 12)⟩,(R Z1364 u28 28),(R u112 Z2476 112),Z3319⟩,⟨⟨Z772,Z4163,Z772,Z772⟩,(R Z1600 u96 96),Z2675,Z3620⟩,⟨Z970,(R u101 Z1932 101),Z2855,Z3866⟩⟩,⟨⟨⟨Z287,Z3998,Z287,Z287⟩,(R u32 Z1187 32),(R (R Z2351 u42 42) u48 48),(R u121 Z3143 121)⟩,⟨⟨Z564,Z4094,Z564,Z564⟩,Z1429,Z2563,Z3418⟩,⟨(R u76 Z814 76),(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2716 21) 37),Z3716⟩,⟨(R Z1014 u28 28),(R u101 Z1986 101),Z2898,Z3897⟩⟩⟩,⟨⟨⟨⟨Z35,Z3943,Z35,Z35⟩,(R u21 Z1045 21),(R u112 Z2057 112),(R u57 Z2927 57)⟩,⟨⟨(R Z349 u69 69),(R Z4022 u100 100),(R Z349 u69 69),(R Z349 u69 69)⟩,Z1235,Z2399,Z3211⟩,⟨⟨(R Z666 u69 69),Z4127,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1544,Z2636,Z3519⟩,⟨Z903,Z1810,Z2794,Z3791⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3962,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1083 21),Z2170,(R u57 Z3000 57)⟩,⟨⟨(R u65 Z450 65),Z4043,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1312 u28 28),Z2424,Z3292⟩,⟨⟨Z724,Z4151,Z724,Z724⟩,Z1566,Z2657,Z3578⟩,⟨Z941,(R u101 Z1891 101),Z2830,Z3832⟩⟩,⟨⟨⟨Z160,Z3981,Z160,Z160⟩,(R u21 Z1144 21),(R u37 Z2281 37),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R u76 Z543 76),Z4062,(R u76 Z543 76),(R u76 Z543 76)⟩,Z1375,(R u112 (R Z2483 u108 108) 112),Z3325⟩,⟨⟨Z777,Z4167,Z777,Z777⟩,(R Z1604 u96 96),Z2682,Z3652⟩,⟨Z981,(R u101 Z1937 101),Z2860,Z3875⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4004,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u32 Z1193 32),(R u106 Z2361 106),Z3158⟩,⟨⟨(R u76 Z608 76),Z4098,(R u76 Z608 76),(R u76 Z608 76)⟩,(R u76 Z1436 76),Z2586,Z3460⟩,⟨Z830,Z1712,(R u101 (R u85 Z2742 85) 101),Z3724⟩,⟨Z1021,(R u101 Z1996 101),Z2906,Z3901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3908,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1028,Z2009,Z2911⟩,⟨⟨Z317,Z4010,Z317,Z317⟩,(R u32 Z1200 32),(R u112 (R u106 Z2368 106) 112),(R Z3183 u30 30)⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R Z4104 u100 100),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,(R u85 Z1481 85),(R Z2593 u122 122),Z3491⟩,⟨(R u85 (R u65 Z862 65) 85),(R u106 Z1756 106),Z2765,Z3756⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3949 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1062 85),(R u121 (R u106 Z2093 106) 121),(R u121 Z2941 121)⟩,⟨⟨Z400,Z4029,Z400,Z400⟩,(R u57 Z1251 57),(R Z2405 u48 48),(R Z3236 u64 64)⟩,⟨⟨Z672,Z4132,Z672,Z672⟩,(R Z1550 u96 96),(R Z2646 u123 123),Z3528⟩,⟨Z923,Z1819,Z2803,Z3816⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3968,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1107 85),Z2188,(R u57 Z3011 57)⟩,⟨⟨Z512,Z4048,Z512,Z512⟩,(R (R Z1337 u74 74) u122 122),(R u112 Z2463 112),Z3301⟩,⟨⟨Z747,Z4156,Z747,Z747⟩,Z1591,Z2662,Z3610⟩,⟨Z946,(R u101 (R Z1904 u69 69) 101),Z2840,Z3854⟩⟩,⟨⟨⟨Z179,Z3986,Z179,Z179⟩,(R u85 Z1167 85),(R u101 Z2317 101),(R u57 Z3112 57)⟩,⟨⟨(R u76 Z548 76),Z4083,(R u76 Z548 76),(R u76 Z548 76)⟩,(R Z1391 u123 123),(R u57 Z2490 57),Z3337⟩,⟨(R (R Z799 u12 12) u48 48),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z2694 u100 100),Z3663⟩,⟨Z988,Z1958,(R Z2881 u64 64),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3914,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1036,Z2024,(R u57 Z2918 57)⟩,⟨⟨Z333,Z4014,Z333,Z333⟩,Z1218,(R u106 Z2372 106),Z3200⟩,⟨⟨Z622,(R Z4109 u100 100),Z622,Z622⟩,(R u85 Z1490 85),Z2616,Z3505⟩,⟨Z883,Z1765,Z2770,Z3778⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3955,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1068 85),(R u121 Z2106 121),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z405,Z4033,Z405,Z405⟩,(R u121 Z1274 121),(R u112 Z2413 112),Z3247⟩,⟨⟨Z689,Z4144,Z689,Z689⟩,(R u32 Z1557 32),Z2650,Z3566⟩,⟨Z928,Z1831,Z2812,Z3824⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3974,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1111 85),(R (R Z2219 u108 108) u123 123),(R u57 Z3015 57)⟩,⟨⟨Z530,(R Z4053 u100 100),Z530,Z530⟩,Z1341,(R u112 Z2470 112),(R Z3312 u96 96)⟩,⟨⟨Z756,Z4160,Z756,Z756⟩,Z1597,Z2666,Z3617⟩,⟨Z959,(R u37 Z1913 37),Z2850,Z3861⟩⟩,⟨⟨⟨Z261,(R Z3993 u100 100),Z261,Z261⟩,(R u85 Z1171 85),Z2329,(R u121 Z3132 121)⟩,⟨⟨Z555,Z4089,Z555,Z555⟩,(R u76 Z1423 76),Z2554,Z3388⟩,⟨(R u76 Z808 76),(R u37 (R u1 Z1672 1) 37),(R Z2699 u100 100),Z3672⟩,⟨(R Z1010 u28 28),(R u37 Z1972 37),Z2887,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3940,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1040,Z2047,(R u57 Z2923 57)⟩,⟨⟨Z344,Z4018,Z344,Z344⟩,(R Z1229 u96 96),Z2394,(R Z3207 u122 122)⟩,⟨⟨Z656,(R Z4113 u100 100),Z656,Z656⟩,Z1533,Z2620,Z3512⟩,⟨Z898,Z1782,Z2791,Z3786⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3959,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1076,(R (R (R u106 (R Z2167 u74 74) 106) u108 108) u122 122),(R u57 Z2951 57)⟩,⟨⟨(R u65 Z446 65),(R Z4038 u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1309 u28 28) u30 30),(R u112 Z2417 112),(R Z3262 u123 123)⟩,⟨⟨(R Z720 u74 74),Z4148,(R Z720 u74 74),(R Z720 u74 74)⟩,(R u32 Z1561 32),Z2654,Z3574⟩,⟨Z932,(R u37 (R Z1888 u5 5) 37),Z2823,Z3828⟩⟩,⟨⟨⟨Z141,Z3978,Z141,Z141⟩,(R u21 Z1133 21),(R (R u44 (R (R Z2245 u12 12) u42 42) 44) u48 48),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R u76 Z539 76),Z4059,(R u76 Z539 76),(R u76 Z539 76)⟩,(R Z1365 u28 28),(R u112 Z2477 112),Z3321⟩,⟨⟨Z773,Z4164,Z773,Z773⟩,(R Z1601 u96 96),Z2677,Z3632⟩,⟨Z971,(R u101 Z1933 101),Z2856,Z3868⟩⟩,⟨⟨⟨Z288,Z4001,Z288,Z288⟩,Z1189,(R u112 (R u106 Z2356 106) 112),(R u121 Z3144 121)⟩,⟨⟨(R u76 Z596 76),Z4095,(R u76 Z596 76),(R u76 Z596 76)⟩,(R u76 Z1430 76),Z2565,Z3424⟩,⟨(R u112 (R u76 Z816 76) 112),(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2719 21) 37),Z3719⟩,⟨(R Z1015 u28 28),(R u101 Z1987 101),Z2900,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3944,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1046 21),(R Z2060 u100 100),(R u57 Z2928 57)⟩,⟨⟨(R Z352 u69 69),Z4024,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u57 Z1239 57),Z2400,(R Z3232 u64 64)⟩,⟨⟨(R Z668 u69 69),Z4128,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1545,Z2639,Z3521⟩,⟨Z906,Z1811,Z2795,Z3792⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3963,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1102 u30 30),(R u44 Z2174 44),(R u57 Z3001 57)⟩,⟨⟨(R Z455 u74 74),Z4044,(R Z455 u74 74),(R Z455 u74 74)⟩,(R (R Z1314 u28 28) u30 30),Z2425,(R u112 Z3293 112)⟩,⟨⟨Z728,Z4152,Z728,Z728⟩,Z1569,Z2658,Z3579⟩,⟨Z942,(R u101 Z1892 101),Z2832,Z3833⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3982,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1154,(R u101 Z2304 101),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨(R u76 Z544 76),Z4063,(R u76 Z544 76),(R u76 Z544 76)⟩,Z1378,(R u112 (R Z2484 u108 108) 112),Z3327⟩,⟨Z779,(R u32 (R (R Z1627 u28 28) u30 30) 32),Z2684,Z3653⟩,⟨Z982,(R u101 Z1938 101),Z2863,Z3876⟩⟩,⟨⟨⟨Z300,Z4006,Z300,Z300⟩,Z1194,(R u106 Z2362 106),(R Z3179 u64 64)⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z4099,(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,(R u76 Z1440 76),(R Z2588 u122 122),Z3465⟩,⟨(R u21 (R u1 Z836 1) 21),Z1724,(R u101 (R u85 Z2745 85) 101),Z3727⟩,⟨Z1022,(R u101 Z1997 101),Z2907,Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3910,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1031,Z2011,(R u57 Z2914 57)⟩,⟨⟨Z320,Z4011,Z320,Z320⟩,Z1201,(R u112 Z2369 112),(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u108 108),(R Z4106 u100 100),(R (R u76 (R Z617 u74 74) 76) u108 108),(R (R u76 (R Z617 u74 74) 76) u108 108)⟩,(R u85 Z1482 85),Z2594,Z3495⟩,⟨(R u85 (R u65 Z868 65) 85),Z1757,Z2766,Z3763⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3951,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1064 85),(R u121 (R u106 Z2096 106) 121),(R u121 Z2942 121)⟩,⟨⟨Z401,Z4030,Z401,Z401⟩,(R u121 Z1265 121),(R u112 Z2409 112),Z3240⟩,⟨⟨Z675,Z4141,Z675,Z675⟩,Z1553,Z2647,Z3540⟩,⟨Z924,Z1822,Z2804,Z3820⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3969 u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1108 85),Z2196,(R u57 Z3012 57)⟩,⟨⟨Z524,Z4049,Z524,Z524⟩,(R (R Z1338 u74 74) u122 122),(R u112 Z2464 112),(R u112 Z3302 112)⟩,⟨⟨Z748,Z4157,Z748,Z748⟩,Z1592,Z2663,Z3614⟩,⟨Z954,(R u37 Z1908 37),Z2841,Z3858⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3990,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1168 85),(R u101 Z2320 101),(R u57 Z3117 57)⟩,⟨⟨Z550,Z4084,Z550,Z550⟩,(R Z1392 u123 123),(R u121 Z2516 121),Z3339⟩,⟨(R u76 Z804 76),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R Z2696 u100 100),Z3665⟩,⟨Z989,(R u37 Z1960 37),(R Z2884 u64 64),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3915,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1037,Z2030,(R u57 Z2919 57)⟩,⟨⟨Z334,Z4015,Z334,Z334⟩,Z1221,(R u106 Z2373 106),Z3204⟩,⟨⟨Z645,(R Z4110 u100 100),Z645,Z645⟩,(R u85 Z1493 85),Z2617,Z3508⟩,⟨Z894,Z1773,Z2771,Z3780⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3956,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1069 85),(R u106 Z2148 106),(R u57 Z2947 57)⟩,⟨⟨Z406,Z4034,Z406,Z406⟩,(R u121 Z1277 121),(R u112 Z2414 112),(R Z3258 u123 123)⟩,⟨⟨Z707,Z4145,Z707,Z707⟩,(R u32 Z1558 32),Z2651,Z3568⟩,⟨Z929,(R u44 Z1833 44),Z2813,Z3825⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3975,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1112 85),(R (R Z2220 u108 108) u123 123),Z3052⟩,⟨⟨Z531,Z4055,Z531,Z531⟩,(R Z1362 u28 28),(R u112 Z2471 112),Z3317⟩,⟨⟨Z768,Z4161,Z768,Z768⟩,Z1598,Z2667,Z3618⟩,⟨Z967,(R u37 Z1915 37),Z2851,Z3862⟩⟩,⟨⟨⟨Z262,(R Z3994 u100 100),Z262,Z262⟩,Z1180,Z2339,(R u121 Z3137 121)⟩,⟨⟨Z557,Z4090,Z557,Z557⟩,Z1424,Z2560,Z3395⟩,⟨(R u112 (R u76 Z810 76) 112),(R u37 (R u1 Z1677 1) 37),Z2700,Z3680⟩,⟨(R Z1011 u28 28),Z1983,Z2891,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3941,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1041,(R u112 Z2051 112),(R u57 Z2925 57)⟩,⟨⟨Z346,Z4020,Z346,Z346⟩,(R Z1230 u96 96),Z2395,(R Z3209 u122 122)⟩,⟨⟨Z657,Z4125,Z657,Z657⟩,Z1536,Z2626,Z3515⟩,⟨Z899,Z1808,Z2792,Z3787⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3960,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1077 21),(R (R u106 (R Z2168 u74 74) 106) u122 122),(R u57 Z2953 57)⟩,⟨⟨(R u65 Z447 65),Z4040,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1310 u28 28) u30 30),(R u112 Z2418 112),(R Z3263 u123 123)⟩,⟨⟨(R Z722 u74 74),Z4149,(R Z722 u74 74),(R Z722 u74 74)⟩,(R u32 Z1562 32),Z2655,Z3575⟩,⟨Z933,(R u101 Z1889 101),Z2824,Z3829⟩⟩,⟨⟨⟨Z151,Z3979,Z151,Z151⟩,(R u21 Z1140 21),(R (R u44 (R (R Z2249 u12 12) u42 42) 44) u48 48),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u76 Z541 76),Z4060,(R u76 Z541 76),(R u76 Z541 76)⟩,(R Z1366 u28 28),(R u112 Z2481 112),Z3322⟩,⟨⟨Z774,Z4165,Z774,Z774⟩,(R Z1602 u96 96),Z2678,Z3635⟩,⟨Z972,(R u101 Z1934 101),Z2858,Z3873⟩⟩,⟨⟨⟨Z291,Z4002,Z291,Z291⟩,(R u32 Z1190 32),(R u112 Z2358 112),(R u121 Z3150 121)⟩,⟨⟨(R u76 Z597 76),Z4096,(R u76 Z597 76),(R u76 Z597 76)⟩,(R u76 Z1434 76),Z2579,Z3425⟩,⟨(R u112 Z818 112),(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2720 21) 37),Z3721⟩,⟨Z1016,(R u101 Z1988 101),Z2903,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3945,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 (R Z1059 u5 5) 21),Z2064,(R u57 Z2929 57)⟩,⟨⟨Z353,Z4026,Z353,Z353⟩,(R u57 Z1242 57),Z2401,(R Z3233 u64 64)⟩,⟨⟨(R Z669 u69 69),Z4129,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1546,(R Z2641 u123 123),Z3522⟩,⟨Z920,(R Z1813 u100 100),Z2796,Z3810⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3964,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1103 85),(R u44 Z2175 44),(R u57 Z3002 57)⟩,⟨⟨Z465,Z4045,Z465,Z465⟩,Z1319,Z2427,Z3295⟩,⟨⟨Z735,Z4153,Z735,Z735⟩,Z1571,Z2659,Z3589⟩,⟨Z943,(R u101 Z1894 101),Z2837,Z3835⟩⟩,⟨⟨⟨Z173,Z3983,Z173,Z173⟩,(R u85 Z1156 85),(R u101 Z2310 101),Z3105⟩,⟨⟨(R u76 Z545 76),Z4064,(R u76 Z545 76),(R u76 Z545 76)⟩,Z1384,(R u112 Z2485 112),Z3328⟩,⟨(R u32 Z780 32),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z2686,Z3654⟩,⟨Z983,(R u101 Z1939 101),Z2866,Z3877⟩⟩,⟨⟨⟨Z305,Z4007,Z305,Z305⟩,(R u32 Z1196 32),Z2365,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),Z4100,(R (R u76 (R Z613 u74 74) 76) u108 108),(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,(R Z1442 u96 96),(R Z2589 u122 122),Z3467⟩,⟨(R u21 (R u1 Z842 1) 21),Z1728,(R u101 (R u85 Z2746 85) 101),Z3730⟩,⟨Z1023,(R u101 Z1998 101),Z2908,Z3904⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
