import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (lf 57349) (lf 7449600047) (lf 5839151123) (lf 974903)) (node (lf 918828892453707908) (lf 12819325083) (lf 1810525) (lf 3195139)) (node (lf 118209782145159) (lf 55531042021381) (lf 53332622934096) (lf 3187075)) (node (lf 125905692565637) (lf 1794253) (lf 139104127590605) (lf 125358553464916))) (node (node (lf 9463472261) (lf 3288670225) (lf 121510330785941) (lf 8389615675)) (node (lf 3422740499) (lf 68723570810925) (lf 105180088500219139439820828) (lf 3227941)) (node (lf 3394471143134332141580) (lf 47834058006599) (lf 59930162520101) (lf 92369446043676)) (node (lf 127004935774343) (lf 14027432077) (lf 131407076245678) (lf 126459138850916))) (node (node (lf 9597689991) (lf 1482805) (lf 9076798002144061571270) (lf 563017031416119356)) (node (lf 46732801122309) (lf 4228309039) (lf 121510330736797) (lf 3227973)) (node (lf 6375858209) (lf 127008023109831) (lf 61029808365639) (lf 123156577386536)) (node (lf 15637815465) (lf 14027448519) (lf 2007267) (lf 15637815465))) (node (node (lf 9731907719) (lf 531454995955236886) (lf 1794139) (lf 572024230804963390)) (node (lf 117110136348821) (lf 4228358193) (lf 69825364418639) (lf 3178845)) (node (lf 123705863938193) (lf 110514274869385) (lf 57731273498665) (lf 123157516910646)) (node (lf 3984766962290204639244) (lf 12396576851988690042896) (lf 958517) (lf 3984766962290204639244)))) (node (node (node (lf 1106053) (lf 12819226791) (lf 14698602707) (lf 7986798679)) (node (lf 113809185431687) (lf 4094124061) (lf 68725718605909) (lf 3326211)) (node (lf 1220745) (lf 117111747322053) (lf 9445746397716005191888) (lf 3342715)) (node (lf 30239724216359) (lf 5436448837) (lf 138554371571884) (lf 139652204838996))) (node (node (lf 11074117765) (lf 97318457409704) (lf 9003002018649834406036) (lf 13946306041455445753914)) (node (lf 12013707411) (lf 139100906021045) (lf 139103322218715) (lf 3227943)) (node (lf 121506572181645) (lf 56629748359175) (lf 4280131071041755430980) (lf 116558702215196)) (node (lf 819750800968704134) (lf 15906611405) (lf 1007735) (lf 1884262))) (node (node (lf 10134610055) (lf 33538661720085) (lf 9076798002144061472918) (lf 141304224719037)) (node (lf 14295408787) (lf 8523341871) (lf 1826911) (lf 3211591)) (node (lf 279240770828025870) (lf 963883583378350214) (lf 4353927054535982596134) (lf 138549740404776)) (node (lf 483375) (lf 16040714439) (lf 2023651) (lf 483375))) (node (node (lf 110510650499205) (lf 9076653868811560468630) (lf 6241869851) (lf 9445881521099734106334)) (node (lf 5838659603) (lf 34088887386144) (lf 123710025195735) (lf 3318163)) (node (lf 29140078370853) (lf 114912455598217) (lf 7047258153) (lf 138550679928886)) (node (lf 11611185293) (lf 123709085573265) (lf 7852564565) (lf 11611185293)))) (node (node (node (lf 1089541) (lf 16040452239) (lf 1744981) (lf 17114783959)) (node (lf 7674566190327676371080) (lf 68723570860061) (lf 53332555767837) (lf 3227913)) (node (lf 119859250954395) (lf 117111478853765) (lf 9445746397715736690848) (lf 100065222246416)) (node (lf 56628540153895) (lf 7315497029) (lf 1648386740300070990) (lf 1753174))) (node (node (lf 13221798021) (lf 3557187603) (lf 1761367) (lf 17114816731)) (node (lf 7748434236364146507923) (lf 139100905971869) (lf 139103053766813) (lf 3195179)) (node (lf 8117414157133615939724) (lf 12027736546106405347334) (lf 130307497435301) (lf 126454307012636)) (node (lf 26940786663461) (lf 1695823) (lf 1007699) (lf 2080894))) (node (node (lf 13356032135) (lf 522446697188851732) (lf 14564384981) (lf 9445872513900345131196)) (node (lf 10537312389) (lf 8523341883) (lf 53332690001999) (lf 3162443)) (node (lf 6509830173) (lf 44535120453701) (lf 9076870068535266394310) (lf 116560312827956)) (node (lf 1532079) (lf 16040714383) (lf 2056371) (lf 1532079))) (node (node (lf 13490069641) (lf 12215287976) (lf 14967087323) (lf 9445881518900173848766)) (node (lf 5838921751) (lf 4026925088) (lf 140202833862863) (lf 3178861)) (node (lf 55528088969221) (lf 8560262138234951729288) (lf 128108608430249) (lf 123158724870216)) (node (lf 1433647) (lf 123709085524113) (lf 16980549845) (lf 1433647)))) (node (node (node (lf 2483200005) (lf 3288719377) (lf 522468140014780436) (lf 16577650871)) (node (lf 7674638256168252833928) (lf 4094009373) (lf 68725718556749) (lf 3227925)) (node (lf 33537319477269) (lf 125907840311429) (lf 15504023779) (lf 126453501706256)) (node (lf 10847144907794660253702) (lf 7315496973) (lf 140203773452463) (lf 126458870415456))) (node (node (lf 4764803079) (lf 12282405043) (lf 531476438915366934) (lf 68727731888189)) (node (lf 46732801122323) (lf 1564735) (lf 139103322218701) (lf 3178801)) (node (lf 6375612443) (lf 113812943986823) (lf 9003056068993060733092) (lf 98967321215016)) (node (lf 468400752277372964) (lf 6375989319) (lf 679987) (lf 468400752277372964))) (node (node (lf 40134925950981) (lf 1499191) (lf 123709622493385) (lf 9445872510601273245884)) (node (lf 14295408773) (lf 8523341871) (lf 6510338127) (lf 3293515)) (node (lf 6509830173) (lf 468418346611163144) (lf 9076870068535266164902) (lf 139650057355316)) (node (lf 7315267629) (lf 53331750412305) (lf 9224480056518695862450) (lf 7315267629))) (node (node (lf 95118293082253) (lf 8254890043) (lf 16846151899) (lf 17249059040)) (node (lf 12282159239) (lf 55531042054213) (lf 1144037465621479630) (lf 3285391)) (node (lf 10773348927599370608644) (lf 745549) (lf 68726792429645) (lf 138551887888456)) (node (lf 4228243495) (lf 5839167571) (lf 16443416757) (lf 4228243495))))) (node (node (node (node (lf 155653) (lf 4058562945784431820814) (lf 14430150867) (lf 8523800679)) (node (lf 3154255887) (lf 9224227824150620029082) (lf 53332555817045) (lf 3227907)) (node (lf 1237141) (lf 11953868503918762827780) (lf 53332622934048) (lf 3219847)) (node (lf 125906229436549) (lf 1794255) (lf 139104127590573) (lf 126458065109076))) (node (node (lf 10000343173) (lf 11215841098488869093392) (lf 121510330671253) (lf 8523833435)) (node (lf 3025491222364862709779) (lf 68723570810909) (lf 105181121531399715726917660) (lf 3309861)) (node (lf 88521223397525) (lf 56630151028807) (lf 55531981545509) (lf 98966515908636)) (node (lf 127005875364007) (lf 14832738501) (lf 139654017433774) (lf 1867876))) (node (node (lf 10134560903) (lf 33538661834789) (lf 8191327264458147414166) (lf 563017031415988284)) (node (lf 10182836931262867980292) (lf 516151) (lf 139103053717661) (lf 3260741)) (node (lf 4228079639) (lf 118211393151111) (lf 56631493189671) (lf 125355600674856)) (node (lf 8560081976655523119240) (lf 14966989007) (lf 2007251) (lf 8560081976655523119240))) (node (node (lf 11342520455) (lf 531458844581478422) (lf 6376104027) (lf 572024230268092478)) (node (lf 117110136283269) (lf 4228358177) (lf 6376054863) (lf 3277149)) (node (lf 15100813457) (lf 128107132035271) (lf 7047274569) (lf 125356540198966)) (node (lf 12685025453) (lf 12396644407632502292496) (lf 8389566565) (lf 12685025453)))) (node (node (node (lf 1204357) (lf 16040452263) (lf 14430134419) (lf 7986798647)) (node (lf 113261375774854) (lf 8389107771) (lf 51133398294557) (lf 3350935)) (node (lf 972865490509791368) (lf 125907840344261) (lf 8302034753247350751392) (lf 85771570872336)) (node (lf 25841275035655) (lf 6241787981) (lf 1957999) (lf 123159664394326))) (node (node (lf 13221601413) (lf 1466419) (lf 9002984002601856041108) (lf 17114833147)) (node (lf 10403111059) (lf 139100906021021) (lf 123709890977949) (lf 3309863)) (node (lf 6936696433977169445004) (lf 56630687948871) (lf 4280131071041755430948) (lf 117658213859356)) (node (lf 1035923583082487942) (lf 14832738445) (lf 974931) (lf 138553901154406))) (node (node (lf 13355835527) (lf 270245118056103956) (lf 9076798001593970114710) (lf 141304224653533)) (node (lf 99516339626131) (lf 1040447) (lf 53332690034775) (lf 3227975)) (node (lf 423372451980984334) (lf 1035941177416278150) (lf 4353900032388126785574) (lf 139649252048936)) (node (lf 163831125229612) (lf 13893165199) (lf 2023635) (lf 163831125229612))) (node (node (lf 11342520453) (lf 1499317) (lf 6376087635) (lf 9445881521099734106302)) (node (lf 47832446984211) (lf 4161241136) (lf 140202833862875) (lf 3162467)) (node (lf 55528357437477) (lf 8560262142083443769540) (lf 7047028777) (lf 139650191573046)) (node (lf 15906218149) (lf 123709085556937) (lf 7852564533) (lf 15906218149)))) (node (node (node (lf 1409359877) (lf 1450033) (lf 51132995624981) (lf 17114783927)) (node (lf 7674638247921714299016) (lf 4094074925) (lf 68725987057741) (lf 3293455)) (node (lf 119859250946194) (lf 125907571875973) (lf 9445746396616225063072) (lf 109960827043856)) (node (lf 56627600613383) (lf 5167947789) (lf 1648378493358686254) (lf 138552827412566))) (node (node (lf 7231862348606289805445) (lf 3959873587) (lf 52232641372183) (lf 17114816699)) (node (lf 1220629) (lf 139100905906333) (lf 123709890928845) (lf 3244331)) (node (lf 8117414155484147122316) (lf 12027736550504854511622) (lf 9003074085041039229124) (lf 1277980)) (node (lf 22542605918217) (lf 5436465223) (lf 1007667) (lf 139654889193596))) (node (node (lf 7305658333200028598407) (lf 522450545680875540) (lf 123709622509769) (lf 9445872513900345000124)) (node (lf 12147990677) (lf 4228309039) (lf 69825498701911) (lf 3195211)) (node (lf 270353) (lf 40136939708425) (lf 9076870068535266394278) (lf 123157382692916)) (node (lf 12483674284) (lf 8781650092566125265038) (lf 1859795) (lf 12483674284))) (node (node (lf 13490266249) (lf 4228358203) (lf 16846135515) (lf 9408965512754617893054)) (node (lf 47832446984199) (lf 1613893) (lf 140202699612375) (lf 3309933)) (node (lf 55528894341157) (lf 8560262142083443769480) (lf 128108474212521) (lf 125357748158536)) (node (lf 3288719399) (lf 941365585509941392) (lf 16980549813) (lf 3288719399)))) (node (node (node (lf 4630683653) (lf 3288703017) (lf 522464291522641940) (lf 2056315)) (node (lf 1543675923) (lf 8389107757) (lf 51132995575837) (lf 3293461)) (node (lf 33537050976269) (lf 125908377182341) (lf 15436906723) (lf 1179664)) (node (lf 10847144912193109417990) (lf 14027432133) (lf 131407143362735) (lf 1835104))) (node (node (lf 2617434119) (lf 12148170899) (lf 531472590289027094) (lf 68727329366109)) (node (lf 29139004465157) (lf 4228341815) (lf 123709890863261) (lf 3244337)) (node (lf 4228128791) (lf 127008023060679) (lf 9003074083391570215076) (lf 100066832859176)) (node (lf 468396903785332744) (lf 7449731143) (lf 4501537042519412064306) (lf 468396903785332744))) (node (node (lf 40134926016521) (lf 279253416822489110) (lf 15101272277) (lf 2089087)) (node (lf 14295670933) (lf 140200551866551) (lf 8523620447) (lf 3342667)) (node (lf 6509830161) (lf 468418346611146760) (lf 9076870067985174806694) (lf 109963377180726)) (node (lf 4094009381) (lf 53331750395977) (lf 1024117) (lf 4094009381))) (node (node (lf 112710479126669) (lf 4501284810151336230938) (lf 14967070875) (lf 17249042656)) (node (lf 14429642887) (lf 46734143692805) (lf 1144036915530088654) (lf 3309935)) (node (lf 125906229469349) (lf 745551) (lf 68726792429613) (lf 139651399532616)) (node (lf 3154436111) (lf 6107603027) (lf 1040503) (lf 3154436111))))) (node (node (node (node (lf 155655) (lf 12819243183) (lf 14698586323) (lf 8523800663)) (node (lf 9961593105863934074886) (lf 1548349) (lf 68725987057755) (lf 3252619)) (node (lf 1319063) (lf 11953940561512800755716) (lf 53332622835744) (lf 3277179)) (node (lf 810742502202318980) (lf 14631420108) (lf 130307497500845) (lf 1736788))) (node (node (lf 13221568645) (lf 97318524493969) (lf 9003002018649834406084) (lf 8523833403)) (node (lf 10134659219) (lf 68723570745373) (lf 105181121517887267174711324) (lf 3326245)) (node (lf 103914654638235) (lf 56630687899719) (lf 59930430971973) (lf 100066027552796)) (node (lf 127005338427527) (lf 15906480325) (lf 958547) (lf 138553766936676))) (node (node (lf 11208302727) (lf 33538661834773) (lf 9076798002144061571222) (lf 4612235521360850026556)) (node (lf 10182981046450943836164) (lf 8523341879) (lf 139103053652125) (lf 3293509)) (node (lf 6375858203) (lf 127007486173319) (lf 61029808136231) (lf 126455112319016)) (node (lf 385069) (lf 16040730831) (lf 2007219) (lf 385069))) (node (node (lf 13490004103) (lf 12282290327) (lf 6241869907) (lf 572022031244836926)) (node (lf 1237015) (lf 4228259873) (lf 8523604055) (lf 3293533)) (node (lf 123156108116112) (lf 114912455614601) (lf 7047274537) (lf 126456051843126)) (node (lf 11879686285) (lf 123709085573321) (lf 8389566549) (lf 11879686285)))) (node (node (node (lf 1204359) (lf 12819226767) (lf 14698569875) (lf 7986667575)) (node (lf 2951695242168969052172) (lf 33539064504349) (lf 53332555767885) (lf 3178761)) (node (lf 120407060603027) (lf 112713432342661) (lf 9445746397716005191840) (lf 92368640737296)) (node (lf 56628003282983) (lf 7315529805) (lf 69826438291535) (lf 125358687682646))) (node (node (lf 11074183301) (lf 3691421747) (lf 9003002017000365523092) (lf 16980599003)) (node (lf 12013723795) (lf 103915996946589) (lf 139103053766869) (lf 3326247)) (node (lf 8117288054694580748428) (lf 56630687883271) (lf 4280113054993776934948) (lf 123155772080156)) (node (lf 1035927981128999046) (lf 15906480269) (lf 974899) (lf 139653412798566))) (node (node (lf 11208417415) (lf 522450545680990244) (lf 123709622509781) (lf 139104127525053)) (node (lf 117108525670547) (lf 4228341815) (lf 69825498701915) (lf 3293511)) (node (lf 1318945) (lf 1035945575865442438) (lf 4353927054535982366758) (lf 100067638165556)) (node (lf 1433773) (lf 16040845519) (lf 2056419) (lf 1433773))) (node (node (lf 13490004101) (lf 1499305) (lf 8255168603) (lf 9445881521099733975230)) (node (lf 3691175943) (lf 4161241120) (lf 123710025162959) (lf 3309923)) (node (lf 29139809902597) (lf 7969930299079227113608) (lf 128108608659657) (lf 116561655005256)) (node (lf 15906349229) (lf 114912724066449) (lf 7852433461) (lf 15906349229)))) (node (node (node (lf 2483101701) (lf 3288719401) (lf 51132995510293) (lf 16577781975)) (node (lf 7674638256168252850316) (lf 4094074909) (lf 53332555702301) (lf 3326223)) (node (lf 33537051025429) (lf 125908377247941) (lf 6913040483) (lf 117657408552976)) (node (lf 56628540203047) (lf 7315628109) (lf 1648386740299874350) (lf 139652339056726))) (node (node (lf 1105927) (lf 3691405331) (lf 531476438915366982) (lf 2072701)) (node (lf 29139004465171) (lf 851282596235411612) (lf 139103322218709) (lf 3309867)) (node (lf 8117414157133615890572) (lf 118211393167559) (lf 9003074085041039229092) (lf 138548935098396)) (node (lf 26940786663433) (lf 6376005711) (lf 811091) (lf 26940786663433))) (node (node (lf 1122313) (lf 12685058213) (lf 15101272279) (lf 9445872513899808129212)) (node (lf 14295474325) (lf 69823216672815) (lf 6510338135) (lf 3244363)) (node (lf 6509830161) (lf 468418346611163204) (lf 8781695141208057757862) (lf 1474612)) (node (lf 3288703013) (lf 1712209) (lf 1859763) (lf 3288703013))) (node (node (lf 7379454313395251101828) (lf 4094124083) (lf 14832853147) (lf 141304359002337)) (node (lf 12282159251) (lf 46734412161093) (lf 140202699579599) (lf 3342701)) (node (lf 55528894275589) (lf 8560262142083443753096) (lf 128108407095464) (lf 126457259802696)) (node (lf 4228259887) (lf 1008921229322190992) (lf 16443547861) (lf 4228259887)))) (node (node (node (lf 4630814725) (lf 26941055115281) (lf 4280059003001081724948) (lf 8523849851)) (node (lf 1812111379) (lf 8389107741) (lf 68725718556701) (lf 3326229)) (node (lf 51131384569877) (lf 1026932878649892996) (lf 1876069) (lf 138548129792016)) (node (lf 127005338443943) (lf 14832771277) (lf 140203773255855) (lf 138553498501216))) (node (node (lf 4764917767) (lf 12550856883) (lf 531476438915268630) (lf 68726792364093)) (node (lf 46731190509573) (lf 516155) (lf 139103322218653) (lf 3350935)) (node (lf 6375612439) (lf 118210990497927) (lf 9003074085041038983332) (lf 109962437656616)) (node (lf 468400752277372936) (lf 7449862223) (lf 2023669) (lf 468400752277372936))) (node (node (lf 9740061023700435124228) (lf 531458844581576742) (lf 14564368585) (lf 572024230805094494)) (node (lf 99516339626117) (lf 140200551833775) (lf 6376087639) (lf 3178833)) (node (lf 10805813393) (lf 114912455614661) (lf 1908841) (lf 116560447045686)) (node (lf 7315234853) (lf 53331750395921) (lf 958565) (lf 7315234853))) (node (node (lf 112710479093893) (lf 12819341499) (lf 14698569883) (lf 3162371)) (node (lf 14429905047) (lf 55530236715013) (lf 1843297) (lf 3342703)) (node (lf 125905424130181) (lf 181425459019852) (lf 1639370194458083372) (lf 117661971955796)) (node (lf 7449468967) (lf 5704933395) (lf 974951) (lf 7449468967))))) (node (node (node (node (lf 141838207991812) (lf 11879702671) (lf 14295916691) (lf 8523800631)) (node (lf 96216999387271) (lf 4094124085) (lf 53332555816989) (lf 3293443)) (node (lf 1319061) (lf 11953940565911115702276) (lf 53332488618016) (lf 3309947)) (node (lf 1368103) (lf 1679437) (lf 130307430383788) (lf 138552693194836))) (node (node (lf 10000375941) (lf 97318390276241) (lf 8117540287063797563540) (lf 8255135803)) (node (lf 10403094675) (lf 103916399665309) (lf 123709890978005) (lf 3211559)) (node (lf 103914654638229) (lf 47833655336967) (lf 59930162274341) (lf 109961632350236)) (node (lf 127005875298439) (lf 13758931085) (lf 958515) (lf 139653278580836))) (node (node (lf 13355786375) (lf 29140480991253) (lf 9076770979996205891734) (lf 563013732344234044)) (node (lf 10537312403) (lf 516143) (lf 9298167940976811278492) (lf 3342661)) (node (lf 6375858199) (lf 127008023044231) (lf 4353927054535982596166) (lf 1376296)) (node (lf 483373) (lf 14966972615) (lf 2056439) (lf 483373))) (node (node (lf 9731907717) (lf 105015642742935) (lf 8255152219) (lf 140203773386943)) (node (lf 3691175955) (lf 4094042145) (lf 8523604047) (lf 3342685)) (node (lf 1351717) (lf 128106595147913) (lf 7047258185) (lf 1490998)) (node (lf 12684992677) (lf 114912858284177) (lf 8389566517) (lf 12684992677)))) (node (node (node (lf 9798992004) (lf 16040583343) (lf 981902380739747986) (lf 17114783975)) (node (lf 6493974569610265067656) (lf 68723570860085) (lf 68725987057749) (lf 3211529)) (node (lf 102265051635858) (lf 125908377215173) (lf 9445746397716005126304) (lf 98965710602256)) (node (lf 30239321546759) (lf 6241755205) (lf 69826438291503) (lf 126458199326806))) (node (node (lf 13221666949) (lf 3959857203) (lf 9003002018649834291348) (lf 16980598971)) (node (lf 14161240211) (lf 139100905971885) (lf 121510733455517) (lf 3162411)) (node (lf 8117414157133615939732) (lf 12027664488512367419398) (lf 4280131071041755185188) (lf 125354795368476)) (node (lf 1384489) (lf 8707854109071898083468) (lf 1007715) (lf 2064508))) (node (node (lf 13355901063) (lf 522450545680990228) (lf 119311441764553) (lf 9445872513900345131228)) (node (lf 117110136283283) (lf 69823216705591) (lf 6510338139) (lf 3342663)) (node (lf 270365) (lf 1646665) (lf 131407277777095) (lf 109963242962996)) (node (lf 1532077) (lf 14966972559) (lf 2056403) (lf 1532077))) (node (node (lf 11342585993) (lf 1482921) (lf 4501428942933745877018) (lf 9445881521099197104318)) (node (lf 5838659591) (lf 4161142816) (lf 140202833862871) (lf 3342691)) (node (lf 55528894308389) (lf 8560226109437932765320) (lf 128108608659625) (lf 117661166649416)) (node (lf 15906218125) (lf 123709085556881) (lf 16980549861) (lf 15906218125)))) (node (node (node (lf 4630585349) (lf 26941189333009) (lf 522468140014780484) (lf 16577781943)) (node (lf 7674638256168252850312) (lf 8389107765) (lf 68725987057693) (lf 3178773)) (node (lf 51131384569883) (lf 117111747289221) (lf 194620404039779) (lf 125353990062096)) (node (lf 56628540137479) (lf 6241755149) (lf 140203773452495) (lf 125359358771296))) (node (node (lf 1543577607) (lf 3959840787) (lf 423386199232135190) (lf 68727732019293)) (node (lf 46731190509587) (lf 1135011022429913260) (lf 123709890928797) (lf 3326251)) (node (lf 2214813719) (lf 127007486189767) (lf 8707908163813707907236) (lf 139648446742556)) (node (lf 26940786647049) (lf 7449747535) (lf 811059) (lf 26940786647049))) (node (node (lf 40134925950983) (lf 9002857884217955877012) (lf 14564384969) (lf 9335178535360133824700)) (node (lf 12147925125) (lf 8523341879) (lf 69825498701903) (lf 3260747)) (node (lf 794657) (lf 468414498119122952) (lf 9076843046387410583718) (lf 138550545711156)) (node (lf 4094042157) (lf 53331750412361) (lf 1728691) (lf 4094042157))) (node (node (lf 86321394720901) (lf 4094124059) (lf 14967070931) (lf 17249059068)) (node (lf 14429642899) (lf 55530505183301) (lf 1008928926708973774) (lf 3211631)) (node (lf 10773348923201055662084) (lf 647245) (lf 1941613) (lf 1638472)) (node (lf 7449485359) (lf 1728595) (lf 16443547829) (lf 7449485359)))) (node (node (node (lf 2508919334607006007301) (lf 3288702993) (lf 522468140014665748) (lf 8389615707)) (node (lf 3422724115) (lf 33538661785629) (lf 68725718491165) (lf 3178789)) (node (lf 51131384569869) (lf 1630279) (lf 59930162520133) (lf 139647641436176)) (node (lf 127005875314855) (lf 15906513101) (lf 139654017630414) (lf 139653010145376))) (node (node (lf 4765048839) (lf 12282388627) (lf 122609976533143) (lf 563017031416119388)) (node (lf 46732801187861) (lf 8523341883) (lf 139103053717709) (lf 3178821)) (node (lf 6375612431) (lf 127007083520135) (lf 1892455) (lf 117659019165736)) (node (lf 468400752277356552) (lf 6375989263) (lf 2056437) (lf 468400752277356552))) (node (node (lf 9740205138888510980100) (lf 531458844581576726) (lf 15101272265) (lf 572024230805094462)) (node (lf 117108525670533) (lf 105015844192430) (lf 8523604059) (lf 3293521)) (node (lf 15100813469) (lf 119310502125765) (lf 7047274597) (lf 117659958689846)) (node (lf 7315365933) (lf 53331750363153) (lf 958549) (lf 7315365933))) (node (node (lf 112711552966797) (lf 12685107355) (lf 9224371956933029675162) (lf 3187075)) (node (lf 118209782145171) (lf 55531042086981) (lf 53332555735073) (lf 3252619)) (node (lf 125906229502117) (lf 1695949) (lf 1639378441399271468) (lf 123159530176596)) (node (lf 4228243471) (lf 6107619411) (lf 974935) (lf 4228243471))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x53c3dac2c305d9 0x1ee619284348f6f 0x1eee19584d10869 0xb5c3dec61d0cc1) (w 0xfe421c47bf8c0e 0x16ac2d886608f83 0x10f42d584368f87 0x19642df8654886f)) (q (w 0x184427a8440887b 0x152c2db82608cab 0x1f1619284368cb3 0x14f23e3c4db0f7d) (w 0x19a229bc5370b82 0x43a29ec5cb0b9e 0x44a091c123014e 0x1706096813504fe))) (q (q (w 0x10e23e4c5b304bd 0x109a3e5c5ad0b72 0x10a2213c42f0b86 0x10be2f8864f0b9e) (w 0x3c43e6c22d04bd 0x17c4315864e8f9f 0x1f4e1fc84188fa3 0x190a3eac6110889)) (q (w 0x3c421d47d78c3a 0x11223ecc3f90c1a 0xcd4221c4430b96 0xc44215444989da) (w 0x14542a347db81c6 0x1f7e06d84288fbb 0x194a3f0c7030da5 0x11743bf47e38c56)))) (q (q (q (w 0x116c3b647e58ee2 0x1e2a3b6c7e508be 0x1dba3f2c77108ae 0x1f963f2845508be) (w 0x14ca3f3c33d00a5 0xcec22347e98ae6 0x1fb630e865c8fd7 0x107a3f7c22d04a1)) (q (w 0xc24212441f8bbe 0x1fce30e865e8fe3 0x110a3efc5f90fbd 0x11743ae47f5867a) (w 0x19d43f147f78eb6 0x10762ef841c8fc7 0x1ca23fcc5fb0cbd 0x1fba391c72301b6))) (q (q (w 0x7ec12e47298bc2 0xc2421341ff83fe 0x94c2d3824a8fdf 0x1d3406d875c8497) (w 0x169e2fd866084a7 0x1fee3aa80db0f09 0xdf435a86e90db1 0xcf400747fd8396)) (q (w 0x72c34586b68fff 0x200620184288d6f 0x14b2401c3f90835 0x17cc32948058b6e) (w 0x3543a848078562 0x10a2391c72301a6 0x1d323a8c4c30be2 0x1cea404c73904da))))) (q (q (q (q (w 0x2026404826f04d6 0x202e390826d0e49 0x20361b8839b06e5 0xc2426080cd084d) (w 0xb6e16d81d2901f 0x10f2408c5150a59 0x177c40148138aee 0x1fd627487f49007)) (q (w 0x198240ac15f0215 0x18b423f48178c46 0x206e2dc841a9033 0x11fa35ac6b50395) (w 0x10e2086c40d021a 0x3d400747c38f86 0x5bc125481d81f2 0x208623985d8903f))) (q (q (w 0x42a411c4c10fdd 0xb1412e482580e2 0x1f8437b48278c0e 0x1f862c986f786fa) (w 0x19a2414c2cb05dd 0x1bfc341482b8c56 0x20be00386b3105b 0x14cc29c81eb0b11)) (q (w 0xaa415781d29063 0x1c41686d48553 0x8b412642af86fa 0x20ce37f86d4905b) (w 0x10d241ac5af0a55 0x14ca41bc60509a6 0x8b412e48398b02 0x74a41ec6071077)))) (q (q (q (w 0x1a2241fc2ab0566 0x16d429446898d16 0x8f42ec468b882e 0x210e0b781b89083) (w 0x20f2422c61d0c7d 0x2fc20c483d858a 0x10d2423c5ed0922 0x1f3a424c3f90c1a)) (q (w 0xbe420b47cf8c1a 0x1a1434180069097 0xa5c2f286428d07 0x213635b86fc8d0b) (w 0x213e3b182f90eb5 0x74a428c3910c7d 0x20bc0e54853833a 0x21561ef8506905f))) (q (q (w 0x1a1414b85b3049d 0x1acc0e546858bca 0x215e2db825c8d67 0xdf242cc5af0a51) (w 0xa9c0e946d58daa 0x16c432142a7855a 0x4d242dc417055b 0x160c29a485d80ee)) (q (w 0x21862d9866090bf 0x1a431c48d082d 0x140a33ec67f0cfa 0xbcc20b467f8922) (w 0x1834161826290cb 0x21a6315866a90cf 0x96e13185ad04b5 0x8042c982bf1099)))))) (q (q (q (q (q (w 0x10a2131c65d0cc2 0x252435c0b30902 0x16cc321486d80f2 0x1762438c24f10df) (w 0x1f4a439c407047e 0x24243ac5ed0922 0x2fc43a487780ce 0x21e6261842890eb)) (q (w 0x140a43dc2c31075 0x100c222487d82a2 0x21de03b887690ff 0xbc2440c27f056d) (w 0xbcc21348838442 0x221e201842a910b 0x1982444c14d05d9 0x14aa445c4e50596))) (q (q (w 0x1062446c2510b6e 0x14642ab488f893a 0x224e27684409123 0x225620484e90881) (w 0x186407f840b088d 0x226628a8548912f 0x1ff244dc3c90b45 0x152a44ec58d0b1e)) (q (w 0x14642a9489f8b6a 0x228e27287be9143 0x229625c83eb0a25 0x151a453c31f0aad) (w 0x176c3eb48a98b16 0x1ef2456c4811157 0x113443f48af8bf6 0x22ce2c585509163)))) (q (q (q (w 0x227e192889f0869 0x12741fc85db0831 0x99c02681a8916b 0xc9421d42098412) (w 0x22de023855684cf 0x1f0245cc5df111d 0x36c21547c18bfe 0x22f627287c09177)) (q (w 0x183c2ad85cd0cd5 0x22fe30785568b9b 0x23062fc84031175 0x110a344c689000d) (w 0x13bc22148c389d2 0x231e2b487a2918b 0x222a464c0f10ecd 0xb7416d48cb8c0a))) (q (q (w 0x233618f843485b7 0x1f5219fc33f06e5 0x88438d47d589de 0x234628a854a919f) (w 0x222e302861d1115 0x22ca469c4b50851 0x2fc44748b3863e 0xa74392488f8bda)) (q (w 0xa7439848d58ed2 0x20cc36048d78f56 0x1dda419c30506fa 0x171c33848d98ad6) (w 0xbe43d2466f8cde 0x114c22446718ef2 0x230622888c08893 0x21da42fc5ef10bd))))) (q (q (q (q (w 0x17e445d487782ba 0x1ee630487b89177 0x219a3ddc6090f75 0x125c43e486781e2) (w 0x99e304826690fb 0x1a343c687000d 0x1abc0e540078d02 0x72e35881ca8d03)) (q (w 0xdf2357c6d106f9 0x1b5c1be46b18da6 0x1b4e36c837c8da3 0x145a1bec6db06f9) (w 0x1bb428b46d78dde 0x145e37585168db3 0x18a236dc7050c51 0x1c1c31446eb8e12))) (q (q (w 0x1a0638086808c53 0x145a357c7010d5d 0x1c0c00345178e02 0x72e38181ca800f) (w 0x1a42358c7030d61 0x1bfc34c46918dfe 0x1a8637f86a08d33 0x1b02354c6ff0d51)) (q (w 0x1bfc36546c18dfe 0x1b0e37c86c28d97 0x1a4a368c6f90da1 0x1ba434d46938dd2) (w 0x1b1637486c48d37 0x1b7a366c6e90d99 0x1ba437246df8dd2 0x1a1e37486868dcb)))) (q (q (q (w 0x1a52369c6e90da5 0x1af435246958d7a 0x1ab635e86ac8d4b 0x223234ec6bd0d39) (w 0xb0c3e746bd82de 0x1bb60b7852e8dd3 0x1bbe0b788050499 0x101c37cc311001d)) (q (w 0x17c425a8429084e 0xa5414b87348dff 0x15ac2b487728e03 0x8c4117882e8e07) (w 0x1c16125824f02da 0xbc2377c5eb0ddd 0x3c412f4707852a 0x155a402c2c30e13))) (q (q (w 0xe12446c19f0c2e 0x237627588db89e2 0x161c46fc1ed0ca5 0x238e1d285cf11c3) (w 0x10bc2f88429084e 0xb5c3e748e5896a 0x23a6116824e91cf 0x106a475c2cb05d9)) (q (w 0xa5447548ed817e 0x7641c887fc91df 0xb7a478c52b0a5a 0x18ac415866d041e) (w 0x1004193868291e7 0x1b4a47ac439086e 0x1ea247bc4e309ba 0x238432748f98abe))))))) (q (q (q (q (q (q (w 0x23ee161875a91c3 0x18ac21283a511c1 0x23f625a85f10fa2 0x1eda47fc29d0f6d) (w 0x17ac1264901852a 0xbcc216490382de 0x814106808e920b 0xff41fd82ae840b)) (q (w 0x24260f58586920f 0x20ba485c81b049d 0x19b2486c18d0326 0x136c281490f8c56) (w 0x244e16b825e9223 0x140a40bc4cd102d 0x8d412f4915899e 0x24662418914922f))) (q (q (w 0x140a48dc483082d 0x1844487491d899a 0x24862408812923f 0x24721d4c3a90b0d) (w 0xa64178491d890e 0x249626486609247 0xdb2493c1910a95 0xcd432a49298672)) (q (w 0x24b625f87f09257 0x1062497c5b304b9 0xb4433049318902 0x24d626c85049267) (w 0x24de1d3802b0639 0xbba49cc2330b75 0x1884321493b858e 0x19ca49fc291127b)))) (q (q (q (w 0x17e43ed49418c22 0x7d40fb865e8fb7 0x7d40fb86649287 0x1abc378857e928b) (w 0x25260ec838d128f 0x7d40f9892f1285 0x250e35786dc925f 0xcec220494b87c2)) (q (w 0x7642bf494d8c2a 0xc0c34486c6929f 0x113c22243038036 0x16dc2a549518806) (w 0x25560eb864692a7 0x1a2e2bc82ff0d15 0x152a49ec28b1279 0x7cc44c4957807a))) (q (q (w 0x1454295495983ee 0x107c17f890692b7 0xef42a349078832 0xec4ab495d8772) (w 0x1aee34186ba92af 0x14a24afc2b904b9 0xe5429749618a2a 0x17443294963871e)) (q (w 0x1adc37a45d184ae 0x169a4a7c94f12cb 0x14a24b3c2bf0c4a 0x17cc2e84969872a) (w 0x25ae19d85508ba3 0x17f44b6c51512ad 0x23462fe88d092df 0x19724b8c57b0a5d))))) (q (q (q (q (w 0x25ce26b8505076e 0x16ea4bac2bf05d9 0x1902290c6370a42 0xaf4176485990b2) (w 0x640dd49778516 0x25560ec895492f3 0x11124bdc67b0cd9 0x189432f497d8bae)) (q (w 0x10ac1d184c692ff 0x260e37e85929303 0x25d24c2c61f0c85 0x86c35a49758516) (w 0xb241774987842a 0x262e1fd84169313 0x198e33285a90cc5 0x2532317c62f0cad))) (q (q (w 0x6f2332c44f0806 0x125c281494d8316 0x10ac1d18384931b 0x1334369498f8852) (w 0xfec48d44cd89ae 0x181c32f43fb8da6 0x246e305892689af 0x141a493c4810a05)) (q (w 0xc7c22543dd87ba 0xcd41c2499181ca 0x33e067800e9327 0xbc23edc4030fb5) (w 0x82c0d449958536 0xdaa0d4c5570aa2 0x16824cbc373004a 0x247c4158999841e)))) (q (q (q (w 0x266e021836c923f 0x110c4cec0e504b5 0xc341f6836c933f 0x404221406980d2) (w 0x102c0074101867a 0x268603d813487db 0xbba49dc2191275 0xe9418e49a392b2)) (q (w 0x24d61eb8934934b 0xcba4aec95d0a09 0x23fc398432f807e 0xc1436286f2934f) (w 0x26ae00d89a98afa 0x26aa4d6c8ff0e5d 0x9724d5c41903be 0x26be30582c1032a))) (q (q (w 0x26c61db83b30a8d 0xb1c4d1495d92ba 0x26ce27984409347 0x19024dac2c304b5) (w 0xf241a549b7852e 0xf1c21f83489373 0x135428149bb809e 0x19fe0ac867e937b)) (q (w 0x2024dfc5b10f71 0x79401383ab0252 0x169a013c091012e 0x12d421340818992) (w 0x7962f188588253 0x22da42cc0470695 0x16c421c48b7808a 0x270e07e84449383)))))) (q (q (q (q (q (w 0x3a4e2c0e50871 0x65444c49c780ca 0x272e07887c09393 0x273633e86bf0609) (w 0x14124e7c4d50a01 0x212a4e8c15709aa 0x18143de484b8bd2 0x2756201844693a7)) (q (w 0x10924ebc2f30849 0xbc24ecc459061e 0x1fe24aac29b12aa 0x11ac20c47f98c3a) (w 0x180412f446b88c6 0xbc21449db845a 0x116c3ef49dd884a 0x37c188842693bf))) (q (q (w 0x278616189da81bf 0xcdc2a849e381ca 0x1eda19bc60f0b2e 0x1f42e049e5852e) (w 0x27a60a9882893cf 0xa5412749eb8442 0x177c11689ed817e 0x27c6189836c93df)) (q (w 0x1faa4f9c615088d 0x14c421647eb8c2a 0x27de187842a93eb 0x27e62f884c30cad) (w 0x195a4fdc5f111a5 0x8408549fd8b02 0x111a010c0d1026a 0x10aa4ffc445078e)))) (q (q (q (w 0x10a21d1c4290746 0xd0432a49819302 0x280e0ab85029403 0x1112502c22105dd) (w 0x161a503c441009e 0xd0c2214a09874a 0xb0c0ab82ee8687 0x19a44cc866c9417)) (q (w 0x8b42f3824e9333 0x27de2fa89f6941b 0x113c496c5f11259 0x18043e44a0f8806) (w 0x17c406a88788f93 0x2846201845110f3 0x281a509c33d1019 0x142a50ac5c70b9e))) (q (q (w 0xc2c1b64a1787d6 0x18044024a1987d6 0x286e1878426900b 0x1fd41c24a1d81b6) (w 0x101c21447f58892 0x13b407d8342943f 0xcf450c87f48687 0x16223fac06501f6)) (q (w 0x101c4fb4a1983de 0x288e28c85389443 0xbaa40cc4e91031 0x18c423f4a25858a) (w 0xf143374a2789d6 0x173c3274a298786 0x17c41cd839f084a 0x28b6036836c9457))))) (q (q (q (q (w 0x932489c22d1225 0x102c3f54a2f852e 0x1f6e22e87da9463 0xbb2519c1670a6d) (w 0xf0c1b64a3582b2 0x28de07d844300ca 0x110251cc0650215 0x117450e4a3b8696)) (q (w 0x28f62478416943b 0x1ed251fc15705d9 0x114440047b5829a 0x1024222480181b6) (w 0x28860648a209483 0x290e25a85f10849 0x291625a86750fa1 0x21fa523c27d0879))) (q (q (w 0x53c477487f8c32 0x29262ff843491df 0x1aaa0f4c1e90309 0xbb2525c3e30dbe) (w 0xd1c1f64a4d852e 0xfb630a8443088a 0x1542527c3f90875 0x118c1be4a518c1e)) (q (w 0x185c4204a53872a 0x295628c888c9083 0x18be0e9883f0c5d 0x295e05c80c10d11) (w 0x206252cc48f10b5 0xe1240cc4a90812 0x1ea252dc3e507d6 0x1f2c12f4a5d8ac6)))) (q (q (q (w 0x9f40e94a5f8c1a 0x2986329864f03da 0x26ce30884091365 0x1412531c2a10c85) (w 0x2242532c3df02aa 0x231c2b287a90676 0x110a448c55d11b2 0x2952533c0fd08aa)) (q (w 0x12cc3f84a558ade 0x29a60ee86468fe3 0x84610883d10b41 0x29a61508a690499) (w 0xade0e681d1056d 0x3cc130803f0875 0x29b61d9833094d7 0xbb2537c6d30c51))) (q (q (w 0x29ce14e8a71829e 0x228253ac4ef14cd 0x177c3e948a18346 0x17cc25a88008fa7) (w 0x29e6078826094ef 0x27da0bfc17f10bd 0x25aa42fc403089e 0x134c32e496b8a32)) (q (w 0x15f43204a7b8c3a 0x100c25b89de94fb 0x154c1e4834894ff 0xe7c2994349911a) (w 0x204e1428812911b 0x161a540c2cb0cc5 0x17bc541c3ad03de 0x2a16329843d026a)))))))) (q (q (q (q (q (q (q (w 0x42a442c0b31109 0xf0c2894a8780e6 0x2a2e31185ba9513 0x20da252c38b0949) (w 0x25ce4b983b30b62 0x2342450c6171141 0xa1449048d18abe 0x28c607b8a309243)) (q (w 0x1faa546c60104c1 0x113446947eb88ae 0x24da469c4030be2 0x4d421389378bea) (w 0x17d42144a8f8852 0xeb450c4a91896e 0x288622e8a209433 0x28c2400c5f91001))) (q (q (w 0x157c4b74a3188ae 0x27662fa89d892df 0x1bfa515c39d1455 0x17ac37646ff88b2) (w 0x24ee0a9893a8ddb 0x23f23fac4570fe9 0x17b448548fd8cea 0x216e2f2885a9217)) (q (w 0x24ba345c5e50d15 0x1694156492f8c0e 0x1696308891e855b 0x29aa48fc5ff149d) (w 0x17ac35e4a4f8c1a 0x148631d85208d7b 0x23b231dc60f12f5 0x17242ac48ed8bbe)))) (q (q (q (w 0x181453d45558aaa 0x23a62f088e88ab3 0x1ca2345c4990d15 0x12341be497b82de) (w 0x17ac2964a6b8906 0x27d253dc51502de 0x194c21e85d10b9e 0x27d607082b10986)) (q (w 0x173c0f58a090859 0xac440385d1087a 0x17462f884c301c2 0x4d2403c55f14f5) (w 0x2a0e21e8a099506 0x6e2549c5e1049d 0x5d4128495992b2 0x2a5633a882a82eb))) (q (q (w 0x29aa54bc19104c1 0x212c54cc41b14ae 0x1aec1114a9b8bda 0x9cc13a825c8d77) (w 0x7d442b8548953b 0x38c067485783ee 0x10b41af8428819f 0x102422540e3819e)) (q (w 0x122420b435f8c22 0x8d4130442d86fa 0x214420b4a9f81d6 0x1a5c0614aa18932) (w 0x7540bc4aa38cfa 0x17ec300876a954b 0x1e8c2b38776954f 0x139416b87c28acf))))) (q (q (q (q (w 0x55438542d781e2 0x2a24286415182a2 0x3ac0798aa282ab 0xf94278850e8f87) (w 0x143e14d864287cb 0x2a2602680510885 0x2aa602180470885 0x225630a833b1129)) (q (w 0xcc23e4c7c90cbd 0xfa41c24aab8d9e 0x160c32743ef87de 0xe2c2814aad91c2) (w 0xf5c3fe4aaf8a0a 0x16b62d688609563 0x218634386ab0331 0x1b8a559c26d0ed1))) (q (q (w 0x28fa252c4a50da2 0x15b44b54ab58596 0x2ade042814a92d7 0x29ec29583910afd) (w 0x29ee0b785eb0a2a 0xb401481130265 0x19f434641338016 0x5dc34386a29573)) (q (w 0x241c2338a6e9577 0x134c33149078b76 0x261a36dc5bb0db6 0x29be17682f10576) (w 0x2af613085b70a91 0x102c30c80ff0889 0x17ec2fe87ac81ff 0x7bc0f68134957f)))) (q (q (q (w 0x3ec554810a83db 0x2a2455487e69583 0x3f443f47e781f6 0x1abc37084a090ff) (w 0x93c00c8aba8943 0xc8421a4a89849a 0x1b5a270c5fb09c2 0x2b0e192832714ae)) (q (w 0x2b160e681d10569 0x2a8a563c4571049 0x132c36a4ac98136 0x7dc2c94acb89a2) (w 0x127405f88708b27 0x2b3616d867290e3 0xaba4f6c5ed13d9 0x123c5014acf85ea))) (q (q (w 0x2b4e22e842695a3 0xcc256ac31101b2 0x6f256bc6d50d96 0x137c44e4ad98322) (w 0xb5e2ff82d695b7 0x10e2555c6891555 0x53c4144add81d6 0xbc053800e95bf)) (q (w 0x2b86063800e814f 0x5740858ae381a2 0x2b9e2d6825c95cb 0x12d42f8840313b9) (w 0xdf4074868895d3 0x10ce219825a95d7 0x2bb60ed81df0a55 0xbe015802f0b81)))))) (q (q (q (q (q (w 0x2bbe14382930d6d 0x180c0c88953104d 0x2ae655c805e92a7 0x2bc630f84890c7d) (w 0x42a579c4c915cd 0x6e242cc44710b2 0x10cc5734af5921a 0x644162860312a6)) (q (w 0x2bde0a982f08867 0x8a2426c84d0b29 0x134c2804af9835e 0x2bf6025834a95f7) (w 0x1a1a57fc23304b9 0x250c1f1496f92de 0x5c4180852c87c7 0x64c19688d09287))) (q (q (w 0x234611a85ba8327 0x1a0a580c3f10a15 0x18fa581c6b3031e 0x200a582c61f08c6) (w 0x8bc13d4b0785e6 0x2c2e24685069613 0xbb20e5c1cb0d4d 0x72c0cc4b0d8572)) (q (w 0xb2415f86b48397 0x2c3e1fc8aa0857f 0xdf2588c025084d 0x4f41764b138776) (w 0x16bc2a44147828e 0xede1db87fc962b 0x257258bc18f1545 0x1f2c4024b198b6a)))) (q (q (q (w 0xf7258dc4d501e2 0x8042a443dd8926 0x6c41264b1d83f2 0x2c7e11682eb1076) (w 0xf6649d83d90ff9 0x211a590c15b1409 0x2a1a591c9ed0b72 0x3043414b2588ae)) (q (w 0xe401f81bc964f 0xa6415f4b298662 0xf45644b2b85e2 0xfe42ff87c1086a) (w 0x2ca404d891e965b 0x1b5434e86cb0186 0x4641754b2f86fa 0x3cc3444b3185de))) (q (q (w 0x2cd633a890e9667 0x25a617f8969082d 0x10b636383050859 0x128a59bc4670b75) (w 0x128a59cc6d10dc6 0x12244c24b3b86f6 0x120c36a49858bbe 0x10d455785030766)) (q (w 0x2cf61fc85ff0a0a 0x66a59fc57b0c81 0x2d060dd81bf03e6 0x6ea5a1c3b90d5d) (w 0x1b842514b45807e 0x1bc43108a7c968f 0x29f624486af0ffa 0x66a5a4c6210c81))))) (q (q (q (q (w 0x2a940bc81bd038a 0x29f45a341c59682 0x9dc0a44b478d5e 0x261c04282bd05da) (w 0x18a42dd4085842a 0x1a9c35181c48293 0x6f213bc0070d0e 0x2732314c1bb154a)) (q (w 0xbba5a5c01706a6 0x92a595c9871656 0x5cc1254b4d852a 0x119c58941738526) (w 0x1a1c15f85a70cc6 0x2cfe14d8b3e9627 0x272c5a7c26b0ecd 0xa2c5a34b518eaa))) (q (q (w 0x2d225a3c4890ffa 0xc841574b538516 0x146445f4b5585f6 0x1a2458948bf8ada) (w 0xcac0c687fc9627 0x2d661d989d096af 0xf825adc2790b75 0x744e881bf0442)) (q (w 0x1abc41986dd002e 0x1ea236ec483071e 0x22fe3d18777117e 0x2f4245849b055d) (w 0x25e6009897896bb 0x2d7e0098019037d 0xf8e19083e306b5 0x92a10bc2170d65)))) (q (q (q (w 0x16b25b0c1690526 0x94412581bf05c2 0x1aca5b1c017003a 0x92414981b903fa) (w 0x261c16582eb0cc6 0x30405c86830d0e 0xe3c5b18b1296cb 0x2c4e2ef841b16c2)) (q (w 0x2d8e0b481d70495 0x1aca312c6251265 0xdf2499cb63128a 0x198c33083bb0c46) (w 0x16dc5768b4a8cc3 0x5a4128824b037e 0x24cc33082d90d66 0x106420d838f0c4a))) (q (q (w 0xf434486830bbe 0x1f041fc85ff086a 0x188c1dd8b3885b3 0xb62499c5a70cc6) (w 0x2c4a16cc7c101d2 0x177c20c82d90006 0x1f041fc8435007a 0x259c5b242d98bfe)) (q (w 0xfe42ff8435007a 0x2a2a16cc2d90f82 0xbe417a8b551586 0x2d42545c0b907f2) (w 0xbe413b42d985b2 0x77c2bf42778036 0x2bb60b786bd0496 0x105c37689210ddd))))))) (q (q (q (q (q (q (w 0xd4c1928b409243 0x2d2e0468ab89627 0x1acc5ab86a91681 0x4ec2824b638376) (w 0x123453586610766 0x4ec1c4866096cb 0x261c16382ea96cf 0x16ec11782430d66)) (q (w 0xc945aa86d908ce 0x5bc3418687139a 0xf41c783f902da 0x2c4c55c81be8487) (w 0x1acc35389871276 0xf434180070d0e 0xdec2348ab696d3 0xb841738b630d26))) (q (q (w 0x6fc0f989870442 0x8bc5b480170376 0x2d8412182510496 0x106c121c03d071e) (w 0x17fc21a85df0832 0xc12170c7c107f2 0x1b8c35786c30642 0xdee1c784a30dc2)) (q (w 0xc8419286d30db1 0x1afc19585168d27 0x16ec34983051066 0xdee1c7837b0c72) (w 0xc8434986d30291 0x1f0407482e08293 0x54c17442e196a2 0x1acc0de82c71572)))) (q (q (q (w 0x1b863438683130e 0x150c37082bd04f5 0x11a42dd8ac30db2 0x2e434383f908ce) (w 0x91c0b4816f0182 0x24343704ab78492 0xa1c23386ea8dc3 0x9a25b1c24d0b76)) (q (w 0x122436a4b6b8c26 0x87410b4b6d8932 0x1e6c25e8732842f 0x261c0f086e0843b) (w 0x786343822f048a 0x85c0f98ab90375 0x1aca10bc6830d66 0x6f25b7c2bd058e))) (q (q (w 0x52c04181fb1572 0xba414481150d66 0x20e3418b6f029e 0x456192835304ed) (w 0x52e31082910c89 0xbac1c581b706b5 0x92455b8b6f0946 0x295c37380bf02d2)) (q (w 0xb1c0cd4277882a 0x9144c381b905d6 0x9dc5b18291845e 0x2b0c1928a5707f2) (w 0x165458a827a84ef 0x261c09b8aab16c7 0xbb41bb81b1042a 0x2adc5b784a305d6))))) (q (q (q (q (w 0x1a0c0b482470492 0x1bf404d80c10d0e 0x2fc01e8a570dce 0x2cee1bb8b3a956f) (w 0x54c2dd824505e1 0x6fc0dc8ab90a86 0x2dbc1438b089573 0x11a455c821b130e)) (q (w 0x11a6343868308ce 0xa4c143898715e9 0xe5c1ca81e1049a 0x2aac34384690946) (w 0xfe413b8ab71676 0x1a0c05f85ff0bbe 0x1a9c52b86e70d0e 0x26c01e80c1000e))) (q (q (w 0xbac5a4898684ef 0x9321cbcb6f0afa 0xcac1cb81690522 0xa5c4c2849906fa) (w 0x1a1c34185df04ee 0x1c3538a570dea 0x9de04d803d0182 0x258c14b82930afd)) (q (w 0x9dc0b786ed0dde 0x295c37a85df082a 0x261c1754277807a 0x16ec5aa8b6f0c4e) (w 0x2c4c0b482470492 0x1a0c1fc8ac305ea 0x30400386a70d0e 0x6c409b8b62872f)))) (q (q (q (w 0x1b8417582ed0392 0x5a4123824916de 0x2da209bc09b0d06 0x9340d8c293050e) (w 0xe4c555813703c2 0xe5c4e683770722 0x295c37e809b0182 0x261c55c4137807a)) (q (w 0x9342d9822f0522 0x4dc0b7884b0362 0x177c1fc8277082e 0x1c35386870bfe) (w 0x4de04d803d0182 0x6e20d8cb4b0379 0x4da0e4c90d042e 0x17fc21a82e105b2))) (q (q (w 0x292a09bc7c107f2 0xd6c5a082210716 0x2cb4009801916be 0xc9408a841716ba) (w 0x4561fc85df0642 0x2dbc4c3828905d9 0x53c34386830106 0x78610d89228107)) (q (w 0x26c596814f0106 0xfe42ff8435007a 0x58c41240838f82 0x1d4c3a7870f08be) (w 0x20c5af8221169e 0x26c07280b3022a 0x17fc21a803d05c2 0x20e09b87c107f2)))))) (q (q (q (q (q (w 0xc941be86ad0335 0x1b6459b41158642 0x106c0b7838f16aa 0xfe411687290832) (w 0x4de19285df0bfe 0x66e0dc81890d65 0x106420d838f1399 0x119c13c86ea84ef)) (q (w 0x3040b6872884f3 0x25ec09b82768523 0xa4434383f90bbe 0xb661a981be826f) (w 0x18fa170c3910c8d 0x119e12e83978b66 0x2742041c9cb0105 0x11a61fc843506a2))) (q (q (w 0x177c2348a99082d 0x10d419087c1007a 0x93a234c3f90bfe 0x2d54118814916b6) (w 0x295c20d83f90d26 0xfe4241848d14d6 0x145c36d41498642 0x1afc361828705c6)) (q (w 0xeec182824f0a0a 0xc11887bb0766 0x10d42ef82430dba 0x120c3e083f90bfe) (w 0x4da001c415091a 0x1f04001803d01d6 0x11a41fc85ff086a 0x55c59e4003882a)))) (q (q (q (w 0xf404d80c10d06 0x4de1fc85ff086a 0xc20d82438f82 0x1402001c5df07f2) (w 0x26c06089cd0712 0x177c0018419082e 0xfe42ff8435007a 0xe04184690f82)) (q (w 0x295c1d983890859 0x106420b85010182 0xf42348003091e 0x17fc2ef87c1086a) (w 0xe5a8808307f2 0x8c434486f515d9 0x944246848f0602 0x177c0b784190836))) (q (q (w 0x10d43e0803d0486 0xc1fc80830bfe 0x2d34251400396a2 0x1b4434486e302da) (w 0x138c07480ef06fa 0x184c16d890e8107 0x18ac32787670b06 0x19d43cd42438bde)) (q (w 0x261a216c24305c7 0x27b40a782e9045e 0x243c25182b9052a 0x1b4c36886130dc6) (w 0x10b43cb87630cea 0x10ec1dc87af0902 0x11ac26485ff0106 0xfe420d8419071e))))) (q (q (q (q (w 0x20e3d884d50bbe 0xba617a832716a9 0xb8c3d1821d0485 0x87626a80bf0992) (w 0xdf421d80ef14ad 0x2e41fc82f505d2 0x1eba216c4e309ba 0x1ec40018083043a)) (q (w 0x13443728b3a8107 0x15fc4a382950de6 0x11ac5b0824b12c6 0x5bc1fc84190d7a) (w 0x10ec01c8b44843b 0xdf452b803981de 0x11a61fc84e309ba 0xfe4171892105fe))) (q (q (w 0x17fc2ef84d502de 0x177c001821d0f5e 0xa041c0830f62 0x7a2041c08309ca) (w 0x7a629d80298052 0x143210ec0ef0875 0x8c434442e3897a 0x9441808a530947)) (q (w 0x5bc20c841b0d7a 0x28a28bc3f909c6 0x64455540a381d6 0x138c216843b04c2) (w 0x2e411683f901e2 0x20e37480828c4f 0x2d8433e86f10af9 0x93c118824b02da)))) (q (q (q (w 0x15c4c3894c8d27 0x1ab641986d30ffa 0x6f437882150d01 0x10ec01b803b0afa) (w 0x190434986ad0772 0x93c0b685b3045e 0x17fc14b8b610496 0x1ab6271837c8d27)) (q (w 0xc142a681b306b1 0x80a35fc6c70dae 0x1a4a0d9c1b70366 0x106420d846b0932) (w 0x11a20dbc3f90bbe 0x16cc20a86450722 0x11a2122c247048a 0x91420b86938932))) (q (q (w 0xfe42ff85df048e 0x9243234245836e 0x7ec09e808c848f 0xcc40dc805f0876) (w 0x1ad40e482171682 0x91c126828f0542 0x19f434686870bfe 0xe441c980070d4e)) (q (w 0x10b418283770712 0x30452b86c70d9e 0x17fc1fc82450172 0x2360db84150bbe) (w 0x726060842d1065 0x1b14379857d0c8d 0x10ec01b8359060a 0x3040e483b9076a))))))))) (q (q (q (q (q (q (q (q (w 0xe41248169082a 0x9244c282e107f2 0xfe420a808d0072 0x20c0db85df0bfe) (w 0x295c356408d8006 0xc9c02b835683f7 0x126410a8a7c848b 0xbac0a082f0848f)) (q (w 0x91e2ef824705c3 0x1a4c0b4824909c6 0x177c0db808d082e 0xfe404180030bfe) (w 0xe42348516811b 0x177c046816f0d16 0x20c00183f90bfe 0xef434486be811b))) (q (q (w 0x10ec57580eb076a 0x126431c837b0b76 0x1ca4235824f091e 0xa4444784190836) (w 0x8b452785df0bfe 0x6442a6416987f2 0xcc62718b6c836f 0x293c0b480b90d06)) (q (w 0xe4e14883f9045a 0x5a41c98627082d 0x17fc14880830006 0xfe41168a4f0bbe) (w 0x7d441d4169811a 0x1a1c35a81891086 0x93405c828f0542 0x293c0b4816f0e52)))) (q (q (q (w 0x20c046822d0522 0x20e1fc85ff0bbe 0x10ec13383530389 0x23618286890142) (w 0x1a8a050c3270439 0xd6431483050d8a 0xed421d80370076 0x10ea0b4c0010772)) (q (w 0xc9c02b86290076 0x5a436988330d46 0xcb459440578002 0x9140778aa50876) (w 0x2dc05e8b5d0072 0x1ac459c86a30d92 0x5a620a83f90da6 0x13742718057055d))) (q (q (w 0x8765a78754838b 0x872157c0b716b9 0x2d5456b43278106 0x201421d8191046a) (w 0xfe407884e310ce 0x17fc433818f065b 0x106420d838f08d6 0x245a1c9c3f90bbe)) (q (w 0xba4555446981d6 0x4c1ad45178036 0xe2c3d88aa3117e 0x145c20b8169055e) (w 0x11a40c3818f0322 0xc7c2ef82c310ce 0xfe42ff80f10876 0x137427184e50726))))) (q (q (q (q (w 0xabe2c1818482d3 0xc0418169064d 0x5a600184d50c6a 0xa28bc5df1479) (w 0x188449c454d89aa 0x18a624787d28c4f 0x91e123821b05c1 0x16ec0dc85430db1)) (q (w 0xa6c31c898702f2 0x1b4c35082470516 0x27c21d83b916da 0x177c1fc8aa31592) (w 0xc23180830bfe 0x138c5a341798932 0x2d7c170c2150436 0x1a3647f83268c73))) (q (q (w 0xb0c4338469162d 0x177c1fc84170036 0x1a3419380830bfe 0x5e40c788668d27) (w 0x18e4349868d064e 0x177c34686930932 0x10ea0bcc54d0006 0x3a4360808d06f6)) (q (w 0x1b541be86a30d56 0x15c27188f7038a 0x138c12340578bfe 0x11ac20d808300ae) (w 0x126445a86290006 0xfe42ef81790832 0x5c17081be80af 0x106c45a8629003a)))) (q (q (q (w 0x177c0bc84190932 0x15e02b83f90006 0x15a046c2c10d69 0x15e00181790726) (w 0x15e02b81690f5d 0x5a60de80370875 0x5e65ab89590ff9 0x2b5a0e2cb5712b1)) (q (w 0x2b2421d83b902f2 0x1884293857b0072 0xc4c286430c8e 0xc04425868b0106) (w 0x177c1fc85ff082e 0x27c551417980ae 0x149c28f80390b76 0x2d02123c46d160a))) (q (q (w 0x4c00c89430a2a 0x1ad2009c0c30002 0x15ec2dd8237038a 0x71628a852b0c6e) (w 0x6f41008b2100bd 0x1adc002818d1132 0x261c14d80c3165e 0xc040bc86910d32)) (q (w 0xdf4369884b127a 0x123c28b86291596 0x177c1fc84d10996 0x1a2c04180030bfe) (w 0x17c0de423780ae 0x1ff434889871276 0x2b5c5ab86d50da6 0x26c21d83b900bf)))))) (q (q (q (q (q (w 0x62c0b441bd800a 0x1abc34089870772 0x30c55186970d36 0xc0414d8247037a) (w 0x212c20b893d02f2 0x17fc2ef83f90fa6 0x15c34580830006 0x149c5a9805e82d3)) (q (w 0x10ec56b81c502d6 0x1423186d301d2 0x17fc2ef83f909c6 0xc040b4868b0006) (w 0x261a02fc05705f2 0x10ec2938b2916a6 0x1a0c07781930072 0x17fc36a86d30d96))) (q (q (w 0xc0417c805f09c6 0x15c34585df07f2 0x17e001816908c6 0x14540e285210a51) (w 0xbac0fc811482f3 0x50413d41158372 0x16c08a8085130e 0x14bc5a086370c7a)) (q (w 0x1a5436a86a90da6 0x118c1dc8ad706fa 0xf8c2c881b2810b 0xb1c49d82ef027e) (w 0x79414587fd130e 0x2b5c042816b0a42 0xee436986fb02f2 0x26c04f809d0876)))) (q (q (q (w 0x21623185ff000a 0xcc434c86a90025 0xfe402f841b010a 0x15c34580830bbe) (w 0x13940018169046e 0x7e435940138006 0x85c3418b310372 0x2f4293857b0072)) (q (w 0x212c20b8647016e 0x127414e893f116a 0x17fc2ef83f90026 0x137456b401380ae) (w 0x27616687fc810b 0xbe404e816b12e1 0x6240c883b915ae 0x3ac54f84690876))) (q (q (w 0x17fc2ef83f9000a 0x118c02b80130d16 0x27438441158006 0x15c009868b0bfe) (w 0x2a8c4bc818909c6 0x14b401c857b0b6e 0x118c04185ff0a5e 0x106c0b481150006)) (q (w 0x15c00983f900be 0x2d0c34b413f8bbe 0x643e180c30876 0x45402f841b027e) (w 0x177c1fc816908c6 0x1a2c04180030bfe 0x66a02fc0570026 0x15ec3138083842e))))) (q (q (q (q (w 0x20a08ac6830a3e 0xa9432240838d06 0x52c29580830b5e 0x20e2ff8039022a) (w 0x1a2c2938b050da9 0x2f404186830006 0x212c20b88b9016e 0xfe42ef805f093a)) (q (w 0x191a08ac01300ae 0x119a09fc5df093a 0x46408d81b103ea 0x4541da83bf027e) (w 0xc34186b30312 0x17fc291862702d6 0x2dc05e80830a4e 0xfe420b884b1172))) (q (q (w 0x15c009805f093a 0xe5c52741158bbe 0x2f40418527022a 0x22e44258417016e) (w 0x177c1fc805f093a 0x2012009c0570026 0xee4042405f8b6e 0x3ac54f843b0322)) (q (w 0x20e2ff83f9000a 0xbfc27184dd0da9 0x7d426e809c810b 0x96c0b583b91652) (w 0x63c01c81930876 0x214365868301e6 0xbfc18080830bfe 0xfe42ef884b082e)))) (q (q (q (w 0x7b42c3408380ae 0x21609a8657075a 0xfe459c805f12d1 0x153400980570bbe) (w 0x4e0018463064e 0xac431585f30109 0x17e22f82e280af 0x20e19380830005)) (q (w 0x126c5ae832d0835 0x219c0098469031e 0x177c1fc84e30586 0x20c23183270bfe) (w 0x8b452740038006 0x2a12041ca570027 0xfe404140858c56 0x2de14b86468107))) (q (q (w 0x93205ec74d0ed2 0x56c38f41158b66 0x1a7423480c28233 0x17fc1be82c311fe) (w 0x1a04160825a8237 0x30c5518697007e 0x150c35b86d6827f 0x2a7c2dd82c10a3e)) (q (w 0x10ec09f809f08d2 0x2614287829d0f86 0x138c08d846d160a 0x2c3c2d98804813f) (w 0x27c404411b8bbe 0x105c00d82410006 0x17fc49e87d307f2 0x175429c413f8bbe))))))) (q (q (q (q (q (q (w 0x17dc2b9828504ae 0x1d6c323873b02f6 0xbd41c8811b0ec6 0x2cc001813f05fe) (w 0xfe420b82f30fa6 0x15bc511413f8bbe 0x4fc13787488283 0x15bc3b2413f8006)) (q (w 0xee41de85370a8e 0x59c29381c90ec6 0x26142d985af049a 0x2f414b85770c86) (w 0x1064001873b0e9a 0x17fc09f841705e6 0x2a220a5c5df07f2 0xa5c534824d0a4e))) (q (q (w 0x2e4009822d016e 0x177c1fc84170832 0x6c001814b013e 0x24f41fc8419082e) (w 0x2f204fc5df0bfe 0x105c04f83910236 0x27e2ef83f9027e 0x66205ec45f150d)) (q (w 0xa4c35a411b8a86 0x1ba43ab414b850e 0x27e09f809f0ed2 0x27a09fc29d0e41) (w 0x454321416984d6 0x2dc14b852702d7 0x5e62ef826d0e72 0x1d142b683590e79)))) (q (q (q (w 0x10ec2a38537006e 0xee41da83bd02ce 0x16cc2d781c9049a 0xe44321898503f6) (w 0x1d0c05b82970aee 0x5a40bc82f30e72 0x17fc2ef83f9082e 0x9b4001809f0fa6)) (q (w 0x2acc3a44037813e 0x27c12c803702d3 0xc40440378006 0x5e60018746813f) (w 0x10b43ad418b84de 0x57c25e850d08be 0x1d8405f86750e4a 0x105c26485ff0e9a))) (q (q (w 0xfe42ef818b0832 0x17a0ccc4d5006e 0x1d0439e867502be 0x66e0c5875480bf) (w 0x66a0d8c58b0cdd 0x6660cc81b38dd2 0x1dac0dec6e90eb1 0x27a0c5c18b0332)) (q (w 0x1d0204fc18b04b2 0x1c820ccc00304da 0x2fc216826d00be 0x13543e98417013e) (w 0xc2ff85df07f2 0xde0c580370992 0x62c01b826d0e95 0x5ec0a040378006))))) (q (q (q (q (w 0x20fc042405f8bee 0xaf43fe40858cea 0xbb410c821f013f 0x2720a0c29705e2) (w 0x1f3c47482d30542 0x241a04ec37d0106 0x1a0c118824f050e 0x62e20d83010a2a)) (q (w 0x13540ccc1990ec1 0x75416387fc838b 0x92c17882ed045e 0x53c14a80bf13da) (w 0x66c37481c48393 0x85e34f8176838b 0x1cca0a0c4990281 0x54c0a0421982be))) (q (q (w 0x8de22f8b008283 0x106c12782fb0945 0x177c1fc80a103f6 0x286271837d0bfe) (w 0x9b438682370e79 0x50424c82970142 0x1324240846309c6 0x66c0e282190006)) (q (w 0x212050c767006e 0x1d2433a890f05ba 0x106c059826d0c26 0x2842718b39071e) (w 0xc2ef83f90ece 0x13f423184810992 0x202c01b81c50432 0x138c0e440858006)))) (q (q (q (w 0xdc23180850936 0x138c04e40858336 0x21401b849908c6 0x46c2dd409d8336) (w 0x20c00386eb0d4e 0xe3c20d80c10172 0x98421d82d3059a 0x138c07887cf1672)) (q (w 0x118c00185ff013a 0x4c0e284fd006e 0x177c042822d07f2 0x148c0bb40838336) (w 0x19f4375869f0b76 0x45c14f80a30d12 0x93c20d801d051a 0x20c05f849d0e52))) (q (q (w 0x66c0428013045a 0xc2ff85df07f2 0x1daa01bc03708c6 0xc3a5808384da) (w 0x9bc3a54085806e 0x2140de80370006 0xbe40a44037806e 0x19a2042c5ff0bbe)) (q (w 0xf3427b409d8792 0x16ea050c90f10d2 0x28e344852304f2 0x52419080851535) (w 0x123c2ff85df07f2 0x93c0ba80a2810b 0x2022051c41b04a2 0xdc3e0800301e2)))))) (q (q (q (q (q (w 0x15cc0c587a2822f 0xf541d9836f15ae 0x10d418f8505167a 0xfe420d82f30bfe) (w 0x1ddc03981570bbe 0x17fc21a803d026e 0x1234247848307f2 0x10d43e0803d010a)) (q (w 0x280c08b83f90bfe 0x1d6a042c179006e 0xdc3e0411b84da 0x2dbc176413781e2) (w 0x190429382768283 0x16cc118801d05d2 0xfe4127824b0836 0x1d820a4c9850bbe))) (q (q (w 0x2140cc418b84da 0x21601b87c101e2 0x6663388a550f55 0xc841748b6d082d) (w 0x2dba0dec5df07f2 0x54c17882ed043e 0x57c22f8824838b 0x726390873d0e1a)) (q (w 0x7ee0af81630e15 0x7240fd80bd0235 0x3c405980e5038a 0x2e40608683037a) (w 0x223c14b89850292 0x52601e800307f2 0x7120dec15f1015 0x20fa0e2c93b0296)))) (q (q (q (w 0x14643f18557033a 0x183c25e85ef0ade 0x173410680968433 0xacc4298599044a) (w 0xf5454182ab107e 0x174388806f06b6 0x1d9410c884f038a 0x1d6c33a84bd064a)) (q (w 0xc7c00187690e4a 0x1a0c34380bf0166 0x2e406080070d1e 0x1d1c0de80bd04da) (w 0x2cc0a480e50006 0x10d4078803d017e 0xdc3e083f90bfe 0x202a037c117010a))) (q (q (w 0x50205ec15f0006 0x74341827702e6 0x122c118824b05d2 0x53405e89ed052a) (w 0xfe420d8419007a 0x13ac1c240bd8bbe 0xf9428688a50283 0x2acc08d867508be)) (q (w 0xfe420c84810237 0x6660cc876882e7 0x1c9442782190ec9 0xd3c192819904da) (w 0xfe420d831f02e6 0x8c4174811a82e7 0x5e40b989ed0916 0x17fc21a8149017a))))) (q (q (q (q (w 0x120404280370f82 0xfe4037841b0832 0x2aea05ec5df022e 0x93c051801d0526) (w 0x2f411680eb0e52 0x52403784190836 0x2143e08435007a 0x17fc2ef83f9022e)) (q (w 0x20a01bc0370006 0xdc001874b026e 0x22f2037c4e5006f 0x117c51c408581e2) (w 0x2f617d8ace8147 0x95a075c1d505e1 0x40614117854e 0x46e1c5835a8187))) (q (q (w 0x4de32f859305d5 0x176330805d0235 0x30401e868916c9 0x1f0420d84350172) (w 0xdc2ff85df07f2 0x24ca08dc06f0336 0x5ce1c788ef0596 0xfe42ff8435006e)) (q (w 0xd444e8819b00de 0x1bc1fc85ff086a 0xafc44e866282f3 0x6641498ab48333) (w 0xcac1c78b390da6 0x6645ac8ad68333 0x6f613687668333 0x120c1c789670331)))) (q (q (q (w 0x11ba0ccc03d0922 0x2f433085b30286 0x105c17a84e11516 0x10d401e8a570172) (w 0xfe42ef84190bfe 0x1a0c34381c48287 0x714347805c841b 0x1a0c34380070596)) (q (w 0x106c05c80c114ae 0xdc2ef814902f2 0x17fc21a803d0336 0x1bc00187c107f2) (w 0x30410681c8800f 0x106c47680b30172 0x5240b980e50bbe 0x10d401e819b006e))) (q (q (w 0x1bc3e083f90bfe 0x6f4001800709fa 0x50c0e281c8800f 0x2fc06086830d0e) (w 0x1c20c80b30172 0x3940cd80370bbe 0xfe42ff8435007a 0x1bc00181bd0f82)) (q (w 0x93c0ed8176800f 0x29ac11886a504a2 0x138417d82f905d2 0x105424185df07f2) (w 0xdc247811b0332 0x1bc3e085ff086a 0x66c1fc80070e82 0x2d9a02ec003037a)))))))) (q (q (q (q (q (q (q (w 0x1064281850114ae 0x1c3a0805d082e 0xf40cd80370bbe 0x1f041fc85ff086a) (w 0x6cc0378003037a 0x1e44d85528007 0x280a01bc15b10a9 0x12ec1c2405d89aa)) (q (w 0x179420b406f8956 0x165c3078a948237 0x52619c83848287 0x242a0b9c58b0aa9) (w 0xf2c1b64179803a 0x126424487fc8333 0x6ce4b2857c8337 0x5ca0e2c197105d))) (q (q (w 0xaec0464173863e 0x12f441f87e2811b 0x19ac1e6890e8393 0x204c35e41db8c56) (w 0xabc29c420d8496 0x155a10cc5ef0a66 0x231c3a34225809a 0x1e0038556846f)) (q (w 0x256a123c30b1071 0x12c432b42778ac2 0x61c0b942798c5a 0xa7e2d08868851b) (w 0x26404882070451 0x8a6343814a840f 0xa862c084c50c9d 0x1ff2152c2c90e09)))) (q (q (q (w 0xe7c47042ab845e 0x76e0ed829e855f 0x193a14fc27d0569 0x166445042af855e) (w 0xb36068885c8567 0x103a169c47b0225 0x210414180af08fa 0x114c44a40af847a)) (q (w 0xb76279835e8507 0x21fa170c61512d5 0x113457442e388a2 0xbee2fb89f485d3) (w 0x1fb2190c4570fcd 0x176c42243278bf6 0xcb630389128657 0x253a150c5ef0541))) (q (q (w 0x179c531433183b2 0x5d62f5817486a3 0x2b321afc56515b1 0x182c0db436f8c26) (w 0xdee2f48942836f 0x2da1c5c5e7136d 0x179452c40b78bce 0xe5e2f38a688727)) (q (w 0x2a82071c5f901c5 0x182444f43bf8bca 0xf962f3887087c7 0x190a207c60715cd) (w 0x65442b44198bb6 0x119e2b08a7a885b 0x1742234c5fb0f91 0xa8c1f242fb85f6))))) (q (q (q (q (w 0x10b6305842c87cb 0x1ea2235c8b30cc5 0x26ec1b7446d8322 0x16642b682690ab6) (w 0x2bc0e982b30346 0x2be16d86130a32 0x1c92237c0670215 0x8f405740bf817e)) (q (w 0x11ee2b28746847b 0x18ac15982a9015d 0x5fc11c85f30f62 0x8dc23d87a90a32) (w 0x23643a340af8aba 0x103c146866282ff 0xa3630d88ca8473 0xe120e9c23d03a5))) (q (q (w 0x20fc0e9858304f2 0x74e159862b0bde 0xe1427584a90485 0x1ccc43a879b0cea) (w 0x1044218833703a6 0x15740bf8519048e 0x1ea412c82370bde 0x74e001875508f6)) (q (w 0xc7c2ab818710cd 0x3c4001855d123e 0x1ea428c87b10c1e 0x8f63b3823708f6) (w 0x1d540e986e90ecd 0x1394235843483a7 0xfe430b82438596 0x1ec42ff855d048f)))) (q (q (q (w 0x11ec3d4851903a6 0x1d9a13cc003046e 0x1ec413c8085810a 0x2bc11e41d383a6) (w 0xc218841103a6 0x1ea428c8246815f 0xc2ae823708f6 0x2bc04285ff015e)) (q (w 0x2be0608228810b 0x1e8a0e9c48100b9 0x9b4042423d91f2 0x1d9c3748754848f) (w 0x214137824704f3 0x71c1438a88810b 0x91e072832c838f 0x10d2106c16f0419))) (q (q (w 0x1b343698a6d08ca 0xb601684268567 0x17c431588df0fa1 0x11ae143898688cb) (w 0x2d0223ec2151311 0x5b4343448b82da 0x232c27289c08937 0x67c30b83488947)) (q (w 0xcc6198852a833f 0xd2614482990d69 0x92a255c39b0639 0x10da075c29301d6) (w 0x18340798261007e 0xf041f783f2807f 0x116450d40f38736 0x109c471842e89bb)))))) (q (q (q (q (q (w 0x10be26185f10ea2 0x10ea270c3150709 0x52c178443b914e 0x143e13f82b489ef) (w 0x145e01580250121 0x1a5c062451f863a 0x3bc47a40c58cfa 0x100456e40ef8d06)) (q (w 0x2d8415282ea8a47 0x9a415c8a70854b 0x3c07c8529834e 0x185c2f0824f0456) (w 0x36406a8733052a 0x142a295c0b30192 0x156c1ea84e1079a 0x22dc023835b0aea))) (q (q (w 0x3e40d3810b00aa 0x109c179834f0c2e 0xac2e0452d88b6 0x3c0bf852c8a87) (w 0x1ccc0af826d0a86 0x101c2e98427069e 0x116c25a8429080a 0x99421d45438be2)) (q (w 0x99630b810b01ca 0x58c38388cf0e8d 0x15d4132443b829a 0x14b4007831b004a) (w 0x109c2ff817f0876 0x101c136840507ee 0x150c1a7845b0ba6 0x17c425a845b0852)))) (q (q (q (w 0x1dea132c52b0f36 0x3e40078ad50946 0x28c37f44a381ca 0x128c399877702be) (w 0x27ec20384b50bfe 0x14ac04282650eda 0x185c294800e8147 0x14a614a84070bae)) (q (w 0x14a4012843b0215 0x12d42ff84a304da 0x28c4fd84070252 0x214132876d0a56) (w 0x130c50d842e804b 0x28c477872c8147 0x943cf86790ee2 0x21429582650eda))) (q (q (w 0x32406c800e804b 0x9601287548147 0x9e2132c8ef0e49 0xf141c24025804a) (w 0xa34329442f8736 0x128e0598904851b 0x5bc37788850495 0x14ae35b89828a53)) (q (w 0xc0a296c31d1485 0x1092181c24b0462 0x150e2f884ad080a 0x1bb22a6c22d152d) (w 0x11743ef44a38946 0x15ee14a87248ac3 0x7360e681cf05bd 0x1f4447083a5084d))))) (q (q (q (q (w 0xe122c8c62b0be2 0x14b22c9c4ad097e 0x14b625a85f113ba 0x16422ddc45d1259) (w 0x173625a845b01b6 0x289c4ef88790a1d 0x17c425a87e3080a 0x277c14f450f88b6)) (q (w 0x57c1e28a290a7a 0x13c422d81550a12 0x6941a2855a8ba3 0x29743bb41a58b36) (w 0x166e0838512868b 0x143e28785d10709 0x12d423285f10fc6 0x28ac2e7852c8ba3))) (q (q (w 0x14b625a85f1055e 0x49c14f8ac503b5 0x12d42f887e308ca 0x50e2788142824f) (w 0x6c4c380390d0d 0x92c2dc822f0462 0x15a40b789030dde 0xa5438381db8bfe)) (q (w 0x16400f429f82b2 0x29ba00fc17105fa 0x125428344658692 0x854177449587b6) (w 0x2caa278c4650582 0x98a2eac91d0da6 0x98e1ff86230f72 0x14bc1ad8949037d)))) (q (q (q (w 0x914343817100b2 0xbc20b8c6d305ee 0x101c4e342f78692 0x117456a84290216) (w 0x14be2ff897286b7 0x83217bc98705ed 0xdb2251c5f10946 0x117403883f7119a)) (q (w 0x76c3aa45bb8b76 0xbc43a381db8f46 0x148c1eb81708bd3 0x16ec3b3877714de) (w 0x233c1ea863504d6 0x23841d282f10f46 0x177431587d1090e 0x1d1c3d187b10e66))) (q (q (w 0x17fc2f885030a0a 0xa142f482fb046e 0x5c60e9815709aa 0x17542ddc2fb0e65) (w 0x2abc297874703b6 0x134c4b382f10a0a 0x5c6142817102ae 0x1ec431581d30ca5)) (q (w 0x16ec3aa41d38be2 0x8dc3d184a30baa 0x10f432985770b9e 0x141455784810a5e) (w 0x259c3a385f10a06 0x5c40ab81d309a6 0x128e22e842482e3 0x128a2ddc3f71389))))))) (q (q (q (q (q (q (w 0x6941c244a3861e 0xfc24d824c8bab 0x17fc0468523045a 0x128c3bb449b8bc2) (w 0x101415e87fd07ae 0x1d9c30980a108c2 0x141455782b90936 0xbc410a821b05da)) (q (w 0x27a050c5f10862 0x1414557848707ae 0xbc4176821b0a06 0x287439981f10eee) (w 0x2843aa82fb0552 0x249c3a3828502e2 0x27e0ab87b109aa 0x1b7c369826307c1))) (q (q (w 0x141455782bf0a5e 0xbc410d822105da 0x1d1c14284d30bfe 0x27da04fc09f02ae) (w 0x120414640a188ba 0x74c26985f10a06 0x27e3cd8157013e 0x15a0b8c14f0e0d)) (q (w 0x3ba02bc4c301c2 0xd6a074c8f501d2 0x3be22e84290b76 0x5bc48183030ddd) (w 0x130c50489f883a7 0xa362918b3284c7 0x1a2414687cb007d 0x141201fc5ff0a46)))) (q (q (q (w 0x47c00f42fb8a5e 0x140c537803f023a 0xfdc2b0401f82b2 0x1d5400f8b4e807f) (w 0x121c1be86d3053e 0x7e0ac8aaf0a06 0x2c843b382c108c9 0x1b4c00f894b04d6)) (q (w 0x140c2438505155e 0x7e14f875502b2 0xf5c21a803f0eed 0xa7c3aa801f0766) (w 0x140c24085050e8e 0x1bba00fc5ff02b2 0x76c3bb816f05b2 0x15c07782850eaa))) (q (q (w 0x17c439980d504c6 0xfe31585ff0ad2 0x119a02bc0570ea9 0xa4c35b82b30dea) (w 0x29943aa82870296 0x1c6c49d826b05e2 0xf40ae88c9119e 0xffc21a8439007e)) (q (w 0x21431a84ff094a 0x1ccc26189d10bfe 0x13f404f867900ba 0x15a01fc747003e) (w 0xe24399814d0dda 0x274401f8aaf071a 0x19e400f87470ad2 0x21e201fc4fd013e))))) (q (q (q (q (w 0x1ddc39983f708ba 0x27441d983d7086a 0x13542ff801f007e 0xfe26982fa803f) (w 0x86200fc01f0f45 0x15e1878a1d15aa 0x109a077c14906d9 0x192c02b411d81aa)) (q (w 0x1ea418785190a66 0x15e2ae85f102fe 0xc941fb89d706ad 0x11ec02b411f8f72) (w 0x165202bc4fd013e 0xf8c2da8547031a 0x1d520a4c7b9064a 0x2d040b681db84d6))) (q (q (w 0x3a400080590292 0x1b4c36a86ab0df6 0x135432d87670e8e 0x274424383d70cf2) (w 0x13f42ff8b1b00ba 0x17627e809f092a 0x52626584870a05 0xdb202ec05d0eed)) (q (w 0x10d418f816d938e 0xf5456a84a307ee 0x17fc28185050902 0x866510845d061e) (w 0x1c1c07582150e09 0x2cc01a85e1052a 0x2874213800f0eaa 0x288422e830f15aa)))) (q (q (q (w 0x86626a821884c7 0x17600f85f100ba 0x18404481a700a5 0x1dc03d800f070a) (w 0x35446488730b82 0x146430780e502ba 0x1ee421c831f0f52 0x1c6c23083ff1492)) (q (w 0x2abc1ef83d7094a 0x21431a85030a0a 0x1ddc31585ff0be2 0x7c26a87330986) (w 0x13f404f867900ba 0x14e00f85f10432 0x14a02ec30f15a5 0x15c00f405382ae))) (q (q (w 0x324007401f80a6 0x2c6c0de801e80a7 0x15e0d78808803f 0x1174039857306e9) (w 0x5c1834089861e 0x47200bc35906aa 0x13944df409f88ba 0x7c3cd411d9196)) (q (w 0x1a1c17b81fa834f 0x16c02c8273163a 0xbbc2da840112ae 0x1ee43e2811f05e2) (w 0x5340b184c9119e 0x116c29685130a12 0x1ddc2ff84b50be2 0x47e0d3817f0e8e)))))) (q (q (q (q (q (w 0x7ee06d845b11c9 0x86652285810ba1 0x86408ec11d0f61 0x47e08f81a70eee) (w 0x69c08f86750239 0x144a08ec7a90eee 0x173415785cb024e 0x18ac33a88fd0b22)) (q (w 0x74a08fc4b50be2 0x201c14a82770722 0x8343fd412782de 0x239405980850f46) (w 0x69c22c84b508f6 0x1cca106c11d0e8e 0x201c09382f3013e 0x1d9c0c9826b0eaa))) (q (q (w 0x1e8c3d885dd0866 0x12d423d834f010a 0x69c3a3820d0cea 0x10ec3994127823a) (w 0x1fec1c2809f02aa 0x150c26e808508b2 0x193c2c08459061e 0x4744ec85cf0be2)) (q (w 0x55609381a7096a 0x93c15282e50b59 0x10ec28584c904c6 0x1ccc01a8a5b052a) (w 0x2b5404f85e1001e 0xc3c22c87fb0f62 0x137405989d9080e 0x11641878543010a)))) (q (q (q (w 0x49c0aa8675096a 0x1ea408e8747034e 0x1ba41378752823b 0x29c2093c01f023a) (w 0x7c0c54155852a 0x1d62093c11d024e 0x1ba416b818b84de 0x49c22d811d023e)) (q (w 0x143a08fc11d037a 0x12d42f887e30cea 0x64e52285830b02 0x47408f82c30106) (w 0x1f3c041420d834e 0x47c0d3820d0326 0x239c0de4083823a 0x15a041c11d0106))) (q (q (w 0x20c0c9818b05ae 0x15e08e811f024e 0x1d92041c22f038d 0x166c472411d8f6e) (w 0x943158675055e 0x116c25a801f0be2 0xbaa08fc1a700ae 0x19d43d841278592)) (q (w 0x62e0d3811f03f6 0xf1c14288890a15 0x6a41c2825701e6 0x116c00483170062) (w 0x174c2eb85cb01b6 0xb142ba89df080a 0x132411c843481e7 0x17fc176814d0a16))))) (q (q (w 0x195c1cd8285058a 0x62c07989a5063a 0x4a413580570be2 0xfdc2e7845b01b6) (w 0x69c08f84b513be 0x90c3b540f38aea 0x7ec2ba867501e6 0x172c13580570bfe)) (w 0x12d44ef85d307ee 0x79c1a7023e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,6980034645),(3,76775866388575340004229286),(9,391858251249393671),(11,802216581217963559589350285382),(15,139102515896407),(16,66498889919009148548333701),(18,76776124638478873618284631),(19,66800826099900788803485832),(20,98967322140813),(22,8117540287062857785477),(23,66498963746517840032841861),(27,53332488560657),(28,35667148993257142550298631),(31,572010484829118496),(41,117107988676740),(43,139103657697367),(46,1031445275242733716),(47,1040457421158785193),(52,7969916788280344584325),(55,123709890871453),(64,122604070322238),(65,35062538383380505734299654),(66,16979255381),(68,1031441426616492201),(70,222105577119788),(78,77380661420849020725223623),(79,990909029500354717),(80,1031441426750709908),(81,14295408774),(83,108312298430598),(87,25691924408303932955312134),(91,68726725247029),(94,27203967239142594794635270),(95,6715317451105015078933),(97,10182836931262867980295),(98,3099179116718851145732),(103,117110136283270),(111,8117540287063193264261),(113,66498779337646440900370566),(116,14647246270964299276292),(117,29140078297108),(119,539807146797449369332682391687),(121,9335079439123485098071),(127,999917878961954963),(128,8191327264457543311495),(134,9224371956933029240979),(138,554006529867948068),(139,73751153519583464705466516),(140,1143993478645817377),(141,563000536661114948),(142,1035927976698937373),(143,1139536064345964631),(145,102265387180181),(147,69823015288879),(148,9335065929974743072916),(153,66498963705999737574629509),(155,906210496653208160523944181820),(159,756690507694317608),(160,1148541615004565708),(161,1148557008704381135),(163,6375833623),(164,436899197472735261),(165,222105442885678),(168,85771571437601),(170,4161183773),(180,138546787041320),(181,4612208486565724725284),(182,65289669010057028514758788),(184,3557163037),(185,1044962118283944007),(186,454892702778163205),(188,3136216737647807332357),(191,13423149161),(201,1148557008570163413),(204,65289669037080275546398856),(205,37782363340203724858834988),(207,574474002033391393988452622470),(210,9076838540037728886919),(211,139103255044183),(212,609136625549358428175966994566),(216,1153061707239112815),(217,4021840609816753848364),(219,4058752127206894788649),(226,255033179546521786635035754500),(228,9408979022453115568285),(229,30829748429675369062522886),(230,12819284141),(233,2109620688057955812204622354128902),(237,1499188),(240,24741763350557),(242,4612172464368527114300),(244,604186074244249544311061151885),(246,8744747577974843482260),(255,531454995955310607),(258,7047444454062500708488),(259,62870489056614781230874760),(260,105014636109975),(264,16040902799),(267,14315123785353289572356),(270,442420),(274,74357498236005667501695111),(276,2250741493062791380996),(283,15302197353),(286,15436906601),(290,3837314620635906121735),(291,83021651173429),(293,32988905898004),(297,819737051435286580),(301,34088551759894),(306,819740902611664949),(307,463918595878494230),(316,12215287895),(321,1040455223679312073),(326,123617018910583425987698692),(328,382836208453361669),(336,9445872513899338244253),(339,103915996954781),(340,139100905971886),(341,27203708975707367282163756),(342,68725651431484),(343,77380587633871626778149073),(347,138551150149807),(351,222109872152620),(358,8117414157133615865989),(361,122608030015634),(363,8523538487),(365,140200551833772),(366,1148538315932745878),(368,1071983720276877513),(369,122060220833975),(372,1139534415213011077),(400,999917328266281095),(403,69827377872990),(405,69827377856604),(406,69822679785494),(407,12027664488512367419431),(408,20605386951702276787986697789051879460),(411,9408884439714182586569),(415,70126220906302428157116551),(417,1013428677844263047),(418,15436677225),(420,222105442828317),(424,563017029805056045),(431,463901001410486280),(439,9408965508355497320620),(445,3837377684775725506565),(446,224306412503116),(453,68727664902197),(457,563003285440069692),(459,563000534513369133),(465,9002984002601856114836),(468,130307430523052),(475,33551012273072582468943916),(479,563017029335531597),(492,29319771904421380357455889),(494,563003284902903825),(498,68725181423645),(502,8523395679932774531204),(503,123709689569425),(509,122408019317502202889207876),(519,572008833883758630),(524,68727664771132),(526,414377900465750036),(527,50583239688212),(531,990910679573102740),(534,468430989786751023),(535,131406270963909),(539,51682885550102),(542,1153060608667254972),(545,999917878962077846),(548,1013428127551529110),(564,572017629976780822),(565,1819487788119498793),(566,126447528517671),(567,7969714098256210960517),(573,11275149415),(574,69822142816288),(581,5963285945831363350983996258435077),(586,436891499951816733),(592,29017651170518961356374044),(593,9003042553245503996105),(597,1026935627428962436),(614,1824027674583752780),(619,572024230267830327),(624,1031444175731146949),(632,1819484488779169821),(635,1819483389737418784),(651,7674732831760427630725),(655,564563529583925776382690467982),(656,309520677154868823049275588645),(660,544758907138607916221928480809),(661,4095636594410358423596),(667,1062977070777794724),(670,1153061708313116883),(678,4353895502397200211990),(682,1071984270166769830),(684,572025879535558743),(691,15302459497),(701,819740898182479925),(713,139103053717710),(722,77380661434351023514378446),(723,69827176415294),(726,69825297104947),(746,74357461319995124302078087),(786,69826907979835),(788,563003285574426644),(791,76473561164703735578198173),(797,77078319285472674971369662),(810,9408812373322977894598),(812,35667149065308140458000406),(817,69826371108926),(818,1040453574143418569),(823,1153061708313116862),(831,53332622876701),(832,213858904293420),(833,218254266122244),(834,563000536660877332),(835,222652312633348),(836,224851335888900),(844,3252501),(850,3350821),(852,3252519),(857,217707194990636),(858,222105241501740),(859,224854020571180),(861,121332028120386467543837097988),(862,3984965149811403989012),(864,3252549),(869,3252551),(870,3318087),(873,222657145061452),(874,217709342736460),(884,5838921781),(887,3837377668281373466665),(891,201766424133708),(892,959377234770149510),(895,9335065928324669931654),(896,138548934582325),(897,125357748199465),(898,287220224957064504802296365062),(899,29140279623709),(913,81919253839900),(916,30240126828564),(986,10805018679),(987,4026982429),(988,463922444504809545),(990,572025880072405054),(991,69827377741879),(992,51682885672982),(995,69827377766455),(998,531458844581601302),(1002,9408852906269715611798),(1003,572025879938170940),(1004,47834460635191),(1005,968391031363379333),(1006,4353927054535982620742),(1007,990910679573217461),(1008,4095636601008770613294),(1010,119303454769224),(1012,73753182891143743537709225),(1013,1040449725517078678),(1014,572025880072536158),(1015,8117540287063462060180),(1016,73752777004220180550230217),(1017,572025880072536126),(1018,1031448024156020871),(1019,977381180335259702),(1020,69827377872958),(1022,3320765255823988736044),(1023,968384434159108228),(1024,120960709206197),(1025,47834460618772),(1028,3624304680),(1030,8560262140434176327816),(1031,7969952819276588228755),(1032,4280113056093489889316),(1034,8302007697010540576904),(1035,572022030372397118),(1036,1139534415481462938),(1037,522464290582978580),(1038,12282159236),(1039,454896551270359060),(1040,74357940935342691024781490),(1041,7969952819276588228756),(1043,69822679760934),(1044,8523218976),(1045,9445881522749001547998),(1046,522450545815232548),(1048,76171329691790631067287748),(1049,30226466255621554296102916),(1050,4538421519069932724260),(1051,572010484829143110),(1053,531458844581601318),(1054,69822679785510),(1055,139100905914525),(1059,436895898602479645),(1060,423386199433461815),(1062,4649079449018291306540),(1064,4612235521359776161861),(1068,40878426359450087458638502489129926804),(1069,563000536661000252),(1071,1031442526463664276),(1072,30829305680793252013326340),(1073,4280081520999218651204),(1074,887272904441110610),(1077,9002984002601855197205),(1078,62870636653085369849487502),(1079,563013731270230067),(1083,936835043887792261),(1084,1139529467276443805),(1085,64874877460518),(1086,68725987065885),(1088,1135011022027194523),(1089,32988100558865),(1091,9002984003701568995476),(1093,8523849815),(1094,73753035317191154398240964),(1095,562996688168853533),(1096,1108003716974059561),(1097,74357239914028594649227462),(1099,972895730301067411),(1105,69827377684535),(1108,8818075149170713051206),(1109,69827377725500),(1110,121504558719036),(1111,69827377741886),(1112,9076811516241478590614),(1115,9076843046387410083975),(1116,562996688168656916),(1117,972894631594852533),(1120,118211795779765),(1121,8302021240249378193558),(1122,9408852906269715513494),(1123,15301681193),(1127,9664077865),(1128,36876591452319023630835731),(1129,1139534415213011092),(1130,1135007172124975158),(1131,1135033560404377661),(1132,13422633001),(1133,1148541615004664012),(1134,140202833862860),(1139,69824827285557),(1140,32989040254996),(1141,8523317280),(1143,8523259933),(1144,19275915559573569869821912760382242852),(1145,77380661434359819607163062),(1147,222657480679500),(1148,15435898981),(1149,109963377180735),(1151,8389058589),(1152,3691421725),(1153,454896551270432809),(1156,130307430383781),(1160,69825498677280),(1162,53332488708128),(1164,53332421550112),(1165,3837386691973973729321),(1166,572010485097168925),(1167,47834460635158),(1170,1004372544080232510),(1172,65289669037080275546341511),(1173,9408812373322977894601),(1175,69822679752751),(1176,995359295028215828),(1178,53331616145440),(1179,1103499020117516429),(1182,68727262117947),(1184,9408965508355497582782),(1186,572022030170726447),(1189,3320778767723590647824),(1192,9076798001594171465878),(1193,4685941425713019543593),(1194,563013731270107168),(1198,35667149065323536439697440),(1199,860252403705200678),(1200,4280131071041889673284),(1206,4353900032388327727111),(1207,14942326625993236824068),(1210,69827377455136),(1211,8389091360),(1212,468396903785209861),(1214,9076798002144061317270),(1215,572022031244574779),(1216,5111771402567281864138860839272596),(1218,68725584339004),(1219,222105241526313),(1221,522468140417458244),(1222,563003286043754525),(1223,73752518749803148616515732),(1224,9076798001593969074199),(1225,981902929958609095),(1226,68722698330144),(1227,8560262142083443769477),(1228,77380661420849021262217422),(1229,65289669010057028514799751),(1230,83017289097254),(1231,67103352950434537419497510),(1232,66498484090639526938181777),(1233,4353900032388327923744),(1235,1035913684591624247),(1236,32946918275626545650696196),(1237,19276016969143894476424433561640673341),(1238,1026906485336866871),(1239,56628540227631),(1240,4353900032388126875727),(1241,1148538315999994054),(1242,3691298838),(1244,1076486768202145926),(1246,53332488675360),(1249,9076798002144061571255),(1251,110510717608068),(1252,35667370430758769628995631),(1254,30225949719762040749342724),(1255,53332488675408),(1256,6510272592),(1257,572025878461734974),(1258,9076770979996407218326),(1260,8449622216635707965641),(1261,34088551882774),(1262,9003002018649834406021),(1263,1013430876733325493),(1264,3691421718),(1265,10133889077),(1266,68723168157725),(1267,544759511306622050728527675525),(1268,8523218961),(1269,8523161617),(1271,46732935602205),(1272,69218973103236599478550661),(1273,8523368657784919343254),(1275,8449581680390569533588),(1277,9335065929974743187604),(1278,76473782561666368001384636),(1279,9076770979996205965462),(1280,9408879927867479834831),(1282,34087612186641),(1283,9076798002144061571207),(1284,71637267518359673010102420),(1285,6510010416),(1286,562982942461566996),(1287,1139528917520589001),(1288,139102651064477),(1289,70125667499474967975755911),(1290,1130525566757953671),(1291,68010268698602297154412704),(1292,16913375373),(1294,1031445275242733749),(1295,9003002018649833898131),(1296,125908377215123),(1298,69823015346224),(1302,7969930299079227113605),(1303,563013728652902436),(1304,127008023060627),(1305,1062977070777794597),(1306,53330475188253),(1307,65289927291497307614773383),(1309,4990042282019735149658621567631494),(1310,4612208489316181753924),(1311,6510067772),(1312,9076798003793396162710),(1315,9445872506202152755387),(1318,68723637919776),(1320,9408911461862038323398),(1325,123709689569481),(1327,423386197889835030),(1328,77380587633871626241040558),(1330,53332622778385),(1331,1013431976379072695),(1333,1837521980522930254),(1337,8389115933),(1338,1148541614467629239),(1339,1139534415213011125),(1340,531472588476923942),(1343,1013428127954018461),(1344,8523726942),(1350,30239925518358),(1351,4462664967283387205360403575185556),(1352,69219305180665321144688788),(1353,32988906012692),(1354,9408979023553500029150),(1358,531458295094239270),(1363,17047142519),(1364,999917878961578119),(1366,77380587633871626241147053),(1367,53332622811168),(1368,240187571441019956135555612716),(1374,35667370430758766541848598),(1375,17047535735),(1376,8191327264454791561351),(1379,7933005263191206428817),(1384,68725987065941),(1386,120960574890117),(1387,30830929165428868883472390),(1389,38387490413871833339609132),(1391,8523218973),(1392,86321663099012),(1393,10537312390),(1394,7969700587457127448710),(1395,4686004471159463534630),(1399,224854221955118),(1400,563013732344225877),(1401,8227819878902483312678),(1403,4026925073),(1404,97318457409577),(1405,572010485164728400),(1406,1035941177416278159),(1407,531458844850053158),(1409,143617668984422448746939432964),(1410,563013732344258651),(1411,108307734503444),(1413,436895898468458528),(1414,12818284576),(1416,8117540287059636330629),(1418,4538430527368699109414),(1420,35667149065322985744359456),(1421,6510272567),(1423,35667591602512827207032873),(1424,53330475032593),(1425,53332018634781),(1426,7933005268139679858836),(1427,14647097629632178044934),(1434,9408979023552627589310),(1439,563017031416061997),(1456,29140078370836),(1461,9408695262138332397718),(1462,1783494178157273166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x62e32b890904ad 0x62c37f85d50551 0x174c20280f30612 0x4a42e585cf0bae) (w 0x17c422d80db13be 0x69c08f84b500ae 0x3cc137811e81e7 0x26e04d80c481e7)) (q (w 0x47e32b853104ad 0x920c5c31b0a75 0x3cc02b801f0326 0x3c0d282a8803f) (w 0x101418d84e1023e 0x172c2e785d7080e 0x116c06d89df0252 0x9625a85190be2))) (q (q (w 0x7a08fc1830315 0x69c0798057004a 0x9607e87ea803f 0x15e27784530881) (w 0x3ce201844d0881 0x1102094c15b1105 0x624581418b8b86 0x6962bb838a8327)) (q (w 0x26c41da85b50869 0x6f630389c8834f 0x43a0e3c6750b49 0x43e055827f024a) (w 0x7bc0f581230065 0xd741b2800f039e 0x17bc2208a070b0e 0x43c329843d0b7a)))) (q (q (q (w 0xe0c1f9410f8156 0x276415741238702 0x1014254862d0246 0x95415a41238be2) (w 0xabc556827f0a72 0x17241ae83630ca6 0x43c22284430b7a 0x18b41c084091032)) (q (w 0x12a4286815f0a12 0xd2a087c0850f22 0x58c1f94125940e 0x143428483810706) (w 0x43e08781eb8952 0x43c1f881230f09 0x43e254850903d6 0x1102091c05104d1))) (q (q (w 0x17ec3ca41eb866a 0x13b422981ea83f7 0x11042e9855a83d7 0x184454a420d8c2a) (w 0x8e61168a8c8433 0x62a121c4e9021d 0x184402b418b8b7a 0x111c23b84f880af)) (q (w 0xd0452842558886 0x5cc21a42638b2e 0x13bc59a41738fda 0x18ac33c42778c22) (w 0x111213fc43d0cae 0x171c2e7861b0102 0x17142eb83a28103 0xa961618a3e853f))))) (q (q (q (q (w 0xaa60bf830b046d 0xabe3af80850eb9 0x59c2d981a50a6d 0x69614b824b049e) (w 0xace042801f0efd 0xe1215ac5db145d 0xb9627a82d989e6 0x86217bc3950941)) (q (w 0xb14234421989de 0x71e27781c685f7 0x2822181c4bb142d 0xc2e26286570b02) (w 0x2c9a18ecb2504e1 0xf041a543598172 0xd6e22884408697 0x151a167c2cf12fd))) (q (q (w 0x109a197c549065e 0x13bc4584363896e 0x2a4c2d9841886cb 0xffc58284348737) (w 0xd8e22d836287bf 0x281a1f0c4ed140d 0x19d408743e389d2 0xdac4468830821f)) (q (w 0xfc606c842a86d7 0x93412780c102ed 0x240a0bbc287045e 0x88457b440190de) (w 0xf6c2498506880f 0xb6018802c8833 0x1382018c22d0569 0xfb42238471078e)))) (q (q (q (w 0x110a15ac6150806 0x6a21e6c3c9079a 0x12bc1c241a9844a 0xd0444942258982) (w 0x129c1c244338c2a 0x2132016c02d0966 0x14542a587dd03fa 0x77c0ec82f0886b)) (q (w 0x10ee23a811283bf 0x4d221ec4590a15 0x2902096c12d1102 0xc441f8446189d2) (w 0x1196257842887e3 0xa5439b88790f65 0x3541b14467852e 0x10f625b843c86c7))) (q (q (w 0x111a234c1531409 0xe0c263447581ee 0x1c8c214447786fe 0x126e2088481092e) (w 0xe061c084bb13cd 0x21da250c0d10215 0x66443b44a58796 0x144a0ccc06d07ce)) (q (w 0x8cc0c944b582c2 0x111423c85d88327 0x1762052c0a50152 0x10ac23982b5015a) (w 0x17d420180a50852 0x29600585190c2a 0x270a054c40306b5 0xf544e740ad8c32)))))) (q (q (q (q (q (w 0xf0429e8654856b 0xb1426b435b878a 0x11e626d8a8088e7 0x16d4220831f0a8d) (w 0x82c2ab44cb87ee 0x185419d85190ada 0x110a26ec59f0b46 0x271a27cc33b08ae)) (q (w 0xbd443144ff80da 0xd1e1a389f285eb 0x1ff2287c0d91621 0x35440a4523899e) (w 0x1094053847e8a5b 0x14be0eb82ee814f 0x20aa298c6311331 0x18ac3368a61041e))) (q (q (w 0x5860b0850a8a67 0x57c00580d10701 0x69e1d981a68703 0x7ea0f4c1e9075d) (w 0x7c3d741fb8bfe 0xb1c15e8680875f 0x103620688208767 0x3a29ec4bf0cad)) (q (w 0x9a2065c0cb01ba 0x7a206ec55b0cce 0xeac1d683a70742 0xef423187e08743) (w 0xbac2d3865f03ee 0x18741c583950bf6 0xe9e2ed82970fae 0x191c0fa838d0ff9)))) (q (q (q (w 0x255449e82f105da 0x151e2d988268a87 0x190409b83950ded 0x18742fd85db1156) (w 0x176c30e864308c6 0x4de3fc88af077a 0x2ac21b2c61106c9 0x2abc2818505090a)) (q (w 0x17bc33a85328a93 0x22a4339455b897a 0x27f22b0c61b0b5e 0x76432045758bde) (w 0x1fb20ecc29b05d6 0x1ea22c1c9d30402 0x13ac087458788f6 0xb360ae82cc821f))) (q (q (w 0x47a251c5f50945 0x11643f8411f8bee 0xf8e20483e289d7 0xb3a23ac40b08e9) (w 0x13d41ad42cf8c0e 0x14b622d852c86b7 0x2bc229ec5f10a79 0x183414645918bca)) (q (w 0xc2e315830a851b 0x5aa0d3c609034d 0x182c55e416b8bce 0x10062f184008b37) (w 0x2162265c5ab0995 0x17b40bb459f93fe 0x69658381a482ef 0x2b5c34c80050185))))) (q (q (q (q (w 0x126424e848916da 0xee41b582f3082e 0x21448f87c1063e 0xd3c001855d07f2) (w 0xe444e640058bbe 0x11ec07880048187 0x17dc22f80850f5e 0x1d5413587670a32)) (q (w 0x160018587046e 0xc0c18f84c91091 0x1ccc418836b02be 0x1440188b905e6) (w 0x1d542fb826b0ece 0x2143d7855d07f2 0x117c11b85870a32 0x15740d240058006))) (q (q (w 0x28ca0d2c5df0006 0x105405b816b0aee 0x4d2135c29705e6 0xa6014812d03ce) (w 0x79e50c81ed0259 0xd74085881d0351 0xcdc0a041a986d2 0x6a4289850b0cee)) (q (w 0x14d415483130b7a 0x120401481e70a6e 0x694059826b082e 0x904447873302be) (w 0x1ebc28c845f000a 0x15741fc82370b0e 0x162ef80850006 0x14137826d04f1)))) (q (q (q (w 0xa61378754800b 0x26142c889ab1315 0x177c1fc83790912 0x504292898a8283) (w 0x177c00184890b22 0x1d54432805e8283 0xd142b3817f07ca 0xc7c3ec405f893a)) (q (w 0x140bf826d0ece 0x32c08b41a58006 0x8b43aa85f702f6 0x29e42b3817f0456) (w 0x155c0c381a1033a 0x1ccc1368767034a 0x146430787af00be 0x17fc0bf8567068a))) (q (q (w 0x15741fc85df010a 0x1d9a02fc0050006 0x5fc218819f1146 0xd142b385190aba) (w 0x45e00180850f5e 0x45c0d084e502e5 0x5fc1a287af0f62 0x15741fc80850bfe)) (q (w 0x16002805f0006 0x17e30f84630c85 0x2c2a08bc0850f01 0x16841b7417387b6) (w 0x97a0bdc1cf03a2 0x281a0bfc27504e6 0x287a0cec61109de 0x7c3c140cd819a))))))) (q (q (q (q (q (q (w 0x13b4285419f810a 0x67c3c741a187d2 0xee41dd8326833f 0x6a61ad8510834b) (w 0x79e286839d0a21 0xd5a092c1250315 0x1b425040bd817a 0x15940c8865883db)) (q (w 0xc0c4c942378bfa 0x101425389d884df 0x9d62f0882c84e7 0x277a13cc061001d) (w 0x267a154c405094e 0x1f52189c953063e 0xc9e22a80f70816 0x25821aec2c308d1))) (q (q (w 0x26521b4c5dd0abe 0x134c2c1436b8436 0xee62648ad086f3 0x49218bc317084d) (w 0x55c48841258b86 0xcf40388ae48777 0x178c59f44158886 0x11ee1eb850488c7)) (q (w 0x1bd41be857d0b21 0xd042768a668913 0xeee24783ba8933 0x18fa24ec2591011) (w 0x15f40f981f7162a 0x1ff416389a305de 0x1bcc2fe897712aa 0x115c20a44a18da6)))) (q (q (q (w 0x11be068846e882b 0x141a0d3c1a706f9 0x125c14e84e58a86 0x12862ed84a08a1b) (w 0x124c280838d0c7d 0x122635b8488871b 0x16d413089910a95 0x1a02249c5b907ee)) (q (w 0x56428642c18582 0x6442b283128a03 0x12dc0b04313858a 0x14461c1853082c3) (w 0x2bf2137c45304dd 0x75c1db45138796 0x205c3128aaf0a0a 0xbbc4758479128a))) (q (q (w 0x21420ebc2cb02ae 0x151c26b438f871e 0xe121dbc2c50322 0x166a1f0c3e307c2) (w 0x18c433643e38322 0x7c08b44798c1e 0x27ec1748052822f 0x12cc18b44d78806)) (q (w 0xd1e07d8346862f 0x14420c9c2350325 0x10b4101423589e6 0xb540ff858f032a) (w 0x7c0428784832b 0x13cc08687fe83ff 0x1204200410d8c62 0xe461c889a88407))))) (q (q (q (q (w 0x10b635983590e51 0x115c518833b02d9 0x9840fc81c482db 0x71611686010f9a) (w 0x7e630884f31481 0x36c288c4b30fdd 0x7fc3d7445f88be 0x144022836c8a4b)) (q (w 0xcd427683d280a3 0x1e54002878887a7 0x116622c85108a63 0x1e2a011c023001d) (w 0x45c3c642b38566 0xc6618c8384822f 0x1ada288c5b30715 0x144412745358536))) (q (q (w 0x80e10185288a23 0xbc410d82150a91 0x14a626a815712ee 0x1eba2a1c22513b9) (w 0x12d22a3c0850c52 0x17c28644b5897a 0x42c23782788a1b 0x152e219898e84f3)) (q (w 0x10bc1b94557894e 0x2ba217c3710aaa 0xcb4126825101da 0x3a057c5ed045a) (w 0x64c12d425181f6 0x9441f6419384be 0x94407b83ec84a3 0xfb6202846484a3)))) (q (q (q (w 0xe2a19fc8b7067d 0x1caa232c5e3106a 0x296c4cb44c38986 0x4fe09f87488aab) (w 0x136021804d085d 0x10be2cb84f51055 0x12c625884c50709 0x1a2afc2870395)) (q (w 0x14fc0c381cb03e2 0x72e14b8a0c800f 0x16fc0c5809d0249 0x332092c4ef013b) (w 0xfe451e40cd896e 0xb0615d82c083e3 0x12b42f880a70851 0xf2441540a78c5a))) (q (q (w 0x12b630884f50caa 0x10aa2bec0d51045 0x28da2c1c5bf0b9e 0xa0c2aa4587866a) (w 0x23c023834a8b23 0x23e289807910da 0x75e2fd84db03ad 0x1d52047c213011d)) (q (w 0x3843aa434b94fe 0x144e268847a81c3 0x1d52069c0d30ea9 0xaac127423b8476) (w 0xbb417881f501d6 0x116c06c831681d7 0xe2c0ea81148557 0xa4c2f081df05e2)))))) (q (q (q (q (q (w 0x36e06d8754822b 0x1d520efc2570ea9 0x17cc3aa40d781ae 0xc5e2fc875484af) (w 0x1d522cdc5f70ea9 0x90413841838306 0x616120818484e3 0x1d52158c2b10ea9)) (q (w 0xa9c3aa45a18fbe 0x168e45d8754854f 0x1d522d2c8c10ea9 0x277c3aa45b5943a) (w 0x170653b87548b77 0x1d5215bc241056d 0x20043aa45c58fb6 0x38e07187548b8f))) (q (q (w 0x1d52067c0cf0ea9 0x90418e411f823e 0x4b6120812c863b 0x7a21d0c2410741) (w 0x32c3aa41e98482 0x90615487548197 0x5d2154c45f0ea9 0x92a180c3011036)) (q (w 0x2c520bcc0c102f2 0xa2c29a445f8b52 0xcec516816c8a6b 0x834104867282db) (w 0x110c19b85970ae2 0x185422085d30b9e 0x113c49542098676 0x78415f420d8806)))) (q (q (q (w 0xafe0ac86d3146a 0x275219bc5e70a21 0x14a288c33d1336 0x13ac2de851115aa) (w 0x114c1f5830908b2 0x230c1c243eb8806 0x3ec19e84530892 0xfac56a80c9001e)) (q (w 0xf8437c84268193 0x100c06484290b7a 0x11fa1f0c45307d6 0xe142748a410156) (w 0x16f42df81eb07c2 0x114c1f580c90852 0x3dc22440ab8806 0x2ac25984a7070a))) (q (q (w 0xdb455480228193 0xbec3d840238846 0xf4c2c5820d0ece 0x10ac188800f0092) (w 0x3940c586190046 0x264c22484ed03d6 0x100c229838514b6 0x32405584b3094e)) (q (w 0x12a425c89928047 0x9742db891a8093 0x22bc56d87f88157 0x97604287ae8193) (w 0x6a21e9c4dd05c1 0x182c05541a989de 0x6c40db40ab8322 0x982055c0ab0572))))) (q (q (q (q (w 0x42a0c7c18f01da 0x6c6032845701f6 0xa5c14a84c30f25 0x85e160821684c3) (w 0xb060608a3f105a 0x1a1414b826b0725 0x80441d426b891e 0x1622100c60103fa)) (q (w 0x35405043e18c9a 0x14ec0f780328143 0xdbc13841818302 0x59c0b587ae83df) (w 0x17d400f85890a76 0x12dc3ce436f8f22 0x20dc1f5c2970e02 0x12041b78261003e))) (q (q (w 0xdfc18f83f70f62 0x174c0c081ef00ba 0xf1c051800f0bea 0xc3c1b683c90672) (w 0x100c51084ff0112 0x77a0f7c45d0b9e 0x7bc0c1811f07c2 0x28c007805d0302)) (q (w 0x175c2fa837f0672 0x13fc22e836d0ba6 0x1432051c30f1442 0x4fc390850309a2) (w 0x47e2ed873f0e82 0xa74268805f0da5 0x1e6c399850309e2 0x47c2ed87910ece)))) (q (q (q (w 0x12fc08587af029a 0x36c15484810982 0xe1c04481db0b6a 0xd340278405070a) (w 0xdd42b684030146 0x13fc22e830f06da 0x2c34134411f9442 0x42c0a6870104e2)) (q (w 0x172c21084c1097e 0xd3402780510bae 0xdb41ba856d0806 0x47c27f845d061e) (w 0x288420280a3070a 0xcdc3ce413f8112 0x79c38082ed02a2 0xb6c10384fb0cee))) (q (q (w 0x13c13481070572 0x160413880b3069a 0x7a404f85770b0a 0x47c1d0813f00ba) (w 0x28c1c2834d00a2 0x2241ba836d0ada 0x172c22e830f0bea 0x100c20285d30bae)) (q (w 0x131a028ca2109fe 0xf041c24089873a 0x1d1c14b81288147 0x41c4e78714820f) (w 0xe141f387af0f36 0xf542018481073a 0x41e202805114b6 0x47e15184970735)))))))) (q (q (q (q (q (q (q (w 0x4fe3d7879b0e66 0x41c02e809f0166 0x10140288a5b061e 0xdc41cf80a280bb) (w 0xc3c2fa85730fd2 0x13fc20285d308ba 0x1e4204fc0511442 0x17420180a3803e)) (q (w 0x2bec08c405d813e 0x12041ea879b0a0e 0x2c8438a41078f22 0x19ec00f82b30e7e) (w 0x41c33486730572 0xe141e283e70786 0x27c02e85b5073a 0x1014201805114b6))) (q (q (w 0x11da028c5cb0b9e 0x1761ce83f50146 0x1e2c395811f0f25 0xce42c9813e813f) (w 0x3ba02ec05d06da 0xc3c13984b314b6 0x288400780650946 0x17d422e805107e2)) (q (w 0x41e1f3892881df 0x9a08cc14d1379 0x46415a836d0096 0x41c2c9809f0f36) (w 0x1204059845d00ba 0x11c4044402780ca 0x161c221836d0b26 0x19422e80fb067a)))) (q (q (q (w 0x3bc4fb85a3004e 0x11741f88a21001e 0x14405084a30bea 0x13c0914027861e) (w 0x14041da887c8097 0x125c321861f0a0e 0x14652d8508809f 0x20b202ec2b913b5)) (q (w 0x1154056409f83aa 0x2b61fe88d08143 0x3be0ad821f05dd 0xdf2083c52f05d9) (w 0x128208cc4df09ce 0xec3e6411f82ae 0xe5c160403b9076 0xa5c34285e5045a))) (q (q (w 0x4fe2d983968247 0x47e26784d9023d 0x2dc1c9852702d5 0xcba0a8c48f052e) (w 0x304180416b8b2a 0x19d408780508303 0x194a028c45309de 0x190a087c6510752)) (q (w 0x24d4291418390d6 0x143af41e78a92 0x15a0f4c7610eba 0xefc24440578676) (w 0xe941cf836c83df 0x9864dc8672840f 0x10e20f8c1f104b9 0x18c3a3427389c6))))) (q (q (q (q (w 0x179c0c18a0c80c7 0x1d8c013875a8307 0xad6518800e8567 0x1192160c4130a41) (w 0x29c4c9430182de 0x29e19e8403141e 0x11cc187c3bd0a55 0xcde2d985ad065f)) (q (w 0xec04dc0190135 0x4d219cc60113b6 0xe3c1b440cb8196 0x1dc21a6c5db0af2) (w 0x110400780a705d2 0xaba174c403140e 0x5da157c75f003e 0x123453587fd0d4a))) (q (q (w 0x57423741778906 0x8d6308823486df 0x8221b8c60f085d 0x18141bc420989ea) (w 0xe4e22d84d686f3 0x5b201dc6010075 0x163c0de416d88ae 0xe5e18b849a837b)) (q (w 0x19620a0c14104b9 0x17b40c0439b8c16 0x2762de809c8303 0x5d2092c6110249) (w 0x2c01741758182 0xbe2d485608017 0x65213cc15d04f1 0x16ac24941958c06)))) (q (q (q (w 0x89e1138746873b 0x1d1a1d0c56f0e8d 0x7043a343a98ae2 0x1ce03987468383) (w 0x1d1a035c06b0e8d 0x5f43a3426d84da 0xa6014874682fb 0x6b20e1c1c30e8d)) (q (w 0x6bc0d541ad835e 0x6160d781848357 0x9c203ac1af00e9 0x121448a41af835e) (w 0x74c2dc803884e3 0x7f419b41d3849a 0x7f612f825b0466 0x141c1da805f09c9))) (q (q (w 0x118c0fe405f8a06 0x7f630e82c508e6 0x2da19bc31703bd 0x6bc03943bf891e) (w 0x10404a43c78216 0x16424540418132 0x635480e90002 0xe9a02cc1d10115)) (q (w 0x265c00740958596 0x146426e83c5067e 0xcec30a82e10ada 0x37e11280de81d3) (w 0x37c4d984af0219 0xa5c101410d841a 0x37422142258ad2 0x9419d85d70ba6)))))) (q (q (q (q (q (w 0x109a06ec0fd0c22 0x2502170c4c1062a 0x246c2c585b712be 0x6de0c8860b036e) (w 0x169219fc31b110d 0x39c11443a78636 0xc4c264840e8453 0x11c4ea43c58322)) (q (w 0x6c39440438086 0x51c3dc401d803a 0x23457f414784ce 0x1fca133c21b130e) (w 0x43a164c2c90b1e 0x43e16f81cd04fa 0xc8427f89f1001d 0x12a41c241cd8816))) (q (q (w 0x8841af427d8972 0xe7c523422180b6 0x90c284838511e6 0x170c13b84550142) (w 0x18441b8827d0a66 0x734087424389de 0xd6c107862b14ea 0x86413e83d1095a)) (q (w 0x12422984ef0316 0x28ea024c27700a2 0x14630884ef033a 0x18e031806b001d) (w 0xdf2035c26d0ecd 0xa9448c893515de 0x1ea40b9822d135e 0x1ac3c281570eee)))) (q (q (q (w 0x54424781228317 0x73614b82a48247 0x1ea20c5c18b0f35 0x55c5688173023e) (w 0x62c014411f891e 0x28544dc84408317 0x1844336866f0b9e 0xa5c247805e85bf)) (q (w 0x25bc0e2405f8bbe 0xbb415d808d042e 0x2360188297022a 0x53417680fd0af5) (w 0x156c0d482b9079a 0x19d40e382770432 0x6a622a861109de 0x16741e680fd021d))) (q (q (w 0x9dc10c81a9013a 0x5a433a862b038e 0x23720b4c4ef08aa 0x18ac33a855b0542) (w 0x140b487908353 0x6a439941698316 0x6a64f787af0c22 0x86404e859d021d)) (q (w 0x19d431581c704ee 0x6a43d7845509de 0x140b4879104b2 0x278c085409d8316) (w 0x2e4059808d029a 0x18c03587a90396 0xa5c0bc832708aa 0x2740c580050f22))))) (q (q (q (q (w 0x23fc399409d8052 0x278c3da810a821f 0x9b43ae88e90166 0x5a6193845500c6) (w 0x14ca04ec09d0f09 0x65c1cd418b84fa 0x25020cbc32901da 0x173c22041a98b16)) (q (w 0xa8623a800e8433 0xe14258820704fd 0x110c22384f50b86 0x23a40fc87ff050a) (w 0x2cc08180c701a2 0xc72081c4570c22 0x1ebc4ed810301ca 0x96403981230586))) (q (q (w 0x5da091c09d00d6 0x60420f841b1632 0x1acc3438359003a 0xbb407382870296) (w 0xb0c07789db0076 0x18042f089af0e36 0x48c0ae814d045a 0x278c18e40ef80d6)) (q (w 0x3be07787a88247 0x1ac07789ef0e65 0x59c21640ef8f36 0x964081812282ef) (w 0x20c0bb81c28207 0x276c01d818701ce 0xb0c43d821f0426 0x17844d7871b1416)))) (q (q (q (w 0x1ea42ae822d0c02 0x9ac3d7810302ba 0x23e411e855d00e6 0x3bc3cd89ef0e66) (w 0x122041c09d00d6 0x72c3d740498cea 0x57c09140ef8092 0x40e02482590e6a)) (q (w 0x964046814d0245 0x2e406081030f52 0x1ac4f780ef0166 0x20e3c2809d0106) (w 0x972046c0030f21 0x2763cd879104d6 0x236046855d047a 0x2bbc36686fd02d5))) (q (q (w 0x14544d1895d0296 0x236041808c81df 0x20c04680050f21 0x9b4374875c811b) (w 0x20e04680830efa 0xa2046c6b90445 0x5640a440838106 0x1ec16c89408207)) (q (w 0x26604b80990422 0x84404c84f51281 0x18043b24097812e 0x41c2af40998bfa) (w 0x282c15281f30076 0x180443d81570586 0x20c083c7670a7e 0xe8404e41238f36))))))) (q (q (q (q (q (q (w 0x9b4091409d8106 0x170c18c85388247 0x90a0a4c7d503f2 0x278c0a4414d8cea) (w 0x1d9c22a825102fa 0x20c28c83a104c6 0x216a0a4c12309de 0xc414b81e50582)) (q (w 0x53417c87af0396 0x1d9c3d18601045a 0x20c0a485670eee 0x48c00287910246) (w 0x20341c2414984da 0x1cc22b89b30412 0x5240b5c33b0752 0x27604e81778106))) (q (q (w 0x4c05c80c10185 0xfe42a381f1077e 0x4e2ef878d04ba 0x4c0a885250f21) (w 0xd3c3cd809d0ece 0x4e13681770292 0x1554205804d001d 0xa0c19d8057118a)) (q (w 0x5241d4879108a6 0xa400980050106 0x95c0a1818a8027 0x136277860f0cea) (w 0x72c01882c30671 0x276374877c80af 0x9b43ae8083029a 0x5a2041c0130246)))) (q (q (q (w 0x2740918013052e 0x20c3c3826d0eba 0xbb2009c0290026 0x13da041c2ef08d6) (w 0x20c15e82c7130e 0x24640b989350da6 0x1e6c041c1570eee 0x4cc019409d8026)) (q (w 0x5ec186807d050a 0x13fc57182f1098a 0x233c4c983350ffe 0x105407f84430202) (w 0x115c0fc862b0026 0x15d43d1407d81fa 0x25a05cc28501de 0x84c15c807102ba))) (q (q (w 0x4a417882ed0e36 0xe1425883d50172 0x1f426484f50a0a 0x196c22b80fd03f2) (w 0x15942fe834f0c56 0x2c8c39980130f52 0x27404281570ece 0x1f604287910f36)) (q (w 0x1f40ab805f0f5d 0x11b443d407d8f36 0x1f603e80130c02 0x110c2e7831f036d) (w 0x24c204bc611088a 0x14cc2658a75017e 0x162c10783c90392 0x71c13b8049024a))))) (q (q (q (q (w 0x13bc3088675152a 0x82c0d5404988aa 0x12e025867316d6 0x9bc175808f0e35) (w 0xb6c0af829708d2 0xf9402587330572 0x1ebc2e785d70812 0x12453a80a101fa)) (q (w 0x12627786110ece 0x1534025c0e5012d 0x159427784550092 0x1f400985df0bfa) (w 0x1f400287910f52 0x1f60ae89a08093 0x1ccc41f84b10cad 0xe140d18847040e))) (q (q (w 0x3742e183f709fe 0x28c401282dd0412 0x3f4315833b08ae 0x1e6c02480130106) (w 0x8a458f40838f5e 0x21ec161818913b6 0x23e300822d031e 0x177c04187670522)) (q (w 0x55c02f40838026 0x1cca02fc0830f36 0x7e41c2838107ca 0x9443d7849901fa) (w 0x23a041c4ef08aa 0x20c12887670022 0x53427785df08aa 0x126024805f0026)))) (q (q (q (w 0x1e6c2ae826b118d 0x1e44002800304ba 0x6a2024c0130092 0x64412d83e30572) (w 0x6c403482b480bf 0x20e02481da80d3 0x165c31982811281 0x32c095806f0876)) (q (w 0x2603b800909de 0x173c31884330709 0x16641028940811f 0x19c03b8009054e) (w 0x23c06b832709de 0x25a004c4550702 0x29cc3988191133a 0x12410e40678586))) (q (q (w 0x99c1a983fa80ef 0x77c0b381b90376 0xc7c191844b0bae 0x17c0db82f501ca) (w 0x57418582e5073a 0x1e6c30882210e36 0x6442b285df0c02 0xac412b862b01a6)) (q (w 0x1594025805e813b 0x17e1ae871a8097 0x13d417284b100fa 0x2743bb84570096) (w 0x276069862b0562 0x15943cd811f0eed 0x2863d4809d0f5e 0x2ac025831f0431)))))) (q (q (q (q (q (w 0x115c1dc85650c22 0x2743d7867b0142 0x1b4a04ec7a90f36 0xe7420b83891232) (w 0x13c428384c9076a 0x1ccc24881590cfe 0x1ea42b28191013a 0x2762ef879b0c22)) (q (w 0x6d407383330179 0x8cc54e817f031e 0x5cc36a87fd0d96 0xa9449a82150436) (w 0x180450581571232 0x1e6c21880a18eee 0x4c03b809d0a7e 0x57403440ab8092))) (q (q (w 0x26cc1c28a0b119e 0x1a622b833b0412 0x34c03488d90155 0x12403b809d0f36) (w 0xc341c240698026 0x8240b682511366 0x282055c4570676 0x13241ea80ab11b2)) (q (w 0x12440ac867f0a0e 0x27429f80690e66 0x1dc3cd84310092 0x3944da40698026) (w 0x6442778455012e 0x17a03bc7a90aca 0x1154128815f0012 0x20c3b3807709de)))) (q (q (q (w 0x43c009804900d2 0x12403b804d0f5e 0x4c03480830ece 0x9cc14686c68013) (w 0xe1c419830509a2 0xbcc2a388310036 0x76c3b381410236 0x123c3d4859b0a32)) (q (w 0x15942b58569118e 0xfe4042879b0aba 0x17fc002800304ba 0x4c02480090f22) (w 0x4e20c81e68013 0xcc2004c0090f09 0x1bbc2db822f05fe 0x4a00dc16f1206))) (q (q (w 0xaf4178811503ea 0x12614b8157147e 0x74a009c2150025 0xdac009404d82de) (w 0x4e0ab8a0b12ee 0x18440548a0704c1 0x1cca02fc4510806 0xa1429e40699202)) (q (w 0x109405983a511d2 0x1de2f884bf0746 0x17c02ec0e500b9 0x184403b82e5088a) (w 0x18ac00484510806 0xb7c02e844480bf 0x17600484030c22 0xb0c0ab8a4d0f5d))))) (q (q (q (q (w 0x26c4ed408380be 0x5540cb81cb0062 0x20c3cc879d0586 0x17c1a280090822) (w 0x279419c80308107 0x20c3bc88fb0396 0x1d9c02f80090822 0x29c05440318052)) (q (w 0x11443088a0f05ca 0x3c06c85828107 0x2544503899901ee 0xc2422884030c22) (w 0x241068235070a 0x59402c8092810b 0x2c418e81c10222 0xdd43ff833d087e))) (q (q (w 0xeac044803306da 0x2cc0b3829f084e 0x1cc20188e904ea 0x11442be83090b4a) (w 0x1d9c042857d0e02 0x8d41c283090b4a 0xc410680830cf6 0xc6136800908a2)) (q (w 0x13a019c9e10ed1 0x2794396404f853a 0x16fc30d818280b3 0x1d9c4ed82b91282) (w 0x3942268403052e 0x184407983c906ca 0xd9407280330012 0x2407983c9152a)))) (q (q (q (w 0x14400482e30c22 0x1ce004844d0806 0x21618d8327001d 0xda440881dd0869) (w 0x2144d640898bb6 0xbcc1a5865b0112 0x12042ed893d110e 0x67406d83170852)) (q (w 0x269c0048403089a 0x100c02883b1068a 0x1d9c004834b089a 0x1cc24e87af0132) (w 0x3cc1e4831f152a 0x1844018844d00a2 0xc2028c0090806 0x14600480510046))) (q (q (w 0x944500859313b9 0x1ce2f8840308a2 0x21602881070f35 0x1a2027c159009d) (w 0x142c1f98227025a 0x19cc2a781c3020a 0x276c11c82b9030e 0x129c213802b0ece)) (q (w 0x364016808f070a 0xe4c12880630556 0x3cc0ce8665064e 0x100c22684330c22) (w 0x2141b280e500a2 0xa400482e30012 0x1ffc40789928057 0x83422780df021a))))))))) (q (q (q (q (q (q (q (q (w 0x1cd438087b6805b 0x73439240518ed2 0x190c017811c80c7 0x17840ab82ed0572) (w 0xbe03184970546 0x14401780590ec1 0x126024875a805f 0x38c11d840d1301)) (q (w 0x146c3ff80cf005a 0x9c2e28a070882 0xcc02f876680b3 0x100c228844501ca) (w 0x172019c6110012 0x2422880490cf6 0xce3cd80330c6a 0xcc041802d005d))) (q (q (w 0x281c18f81ad1122 0x100c30884510152 0x263a016c02b0012 0xae431d84790b7e) (w 0x2433d804913b6 0xce2fa833e805f 0x2804039802f0f5d 0x1844201844501ca)) (q (w 0x1994228825101b2 0xb8c3cd8009005a 0x894397402d8012 0x1d9c02587a8805f) (w 0x18ac015800908a2 0x1cc3d7404b8f5e 0x24171804b0012 0x150c1ea84a48097)))) (q (q (q (w 0x3dc00783550e22 0xc7c17980370e4a 0xe5c0278445140e 0x100c22880a90b4a) (w 0x4c0254037862e 0x2430880370056 0x15ac02585db005a 0xdac0c940138056)) (q (w 0x39407b800f0022 0x111450382c302ae 0x24201861108a2 0x4c3ad802b0c02) (w 0x199402c40138096 0xc5c2018611089e 0xbbc1638534806f 0xdf4369898705e2))) (q (q (w 0x10641388977126a 0xdc171801280b3 0xb4004804b0c6a 0x6bc01540138f36) (w 0x58c28b800e805b 0x1d9c11b8719064e 0xd94072835700b6 0x221c17983c10796)) (q (w 0xe8c1c28433063e 0x33c18b8429094e 0x1844079819d005a 0x15ac0048403089a) (w 0x19a01bc02b0026 0xc5c1a585bb0aae 0xcc3bc8703005a 0xc9c00782e901b2))))) (q (q (q (q (w 0x67401584fd0c22 0xdc3ad844d0806 0xb8c00480130046 0x114400440138012) (w 0x2431580768057 0x120406a807c805b 0x140c14287010e3a 0xb0c0ab82ed14ca)) (q (w 0x100c3b3802d0f3a 0xe1427784c90012 0xac00984f509e6 0x12fc2e3402b84da) (w 0x4c27a84f3070a 0xae01587af0012 0x15a016c0490ec1 0x1e6c2ed8411009e))) (q (q (w 0x13bc1a7802b005a 0xae13680090026 0x100c22880db0745 0xe14015802d862e) (w 0x2400984f509e6 0xa5424380ea8057 0x284421487330166 0x1ebc1eb84810be2)) (q (w 0x132420185050a06 0x13d42798385070e 0x2422885e10026 0x55c02c403382ae) (w 0xb40158033006f 0x13d427983850012 0x2844396402b8026 0xce14b82950f3a)))) (q (q (q (w 0x4c277802b0f35 0xe8c4ee80528057 0x11441a387790be2 0x232024c40302d6) (w 0xbc417682c70766 0xa5c4bb811507b2 0x1414240804904e2 0x132400480310a06)) (q (w 0x13cc1c2838709de 0xc6015801309ea 0x126508857d0ef1 0x2cc40f83150ee5) (w 0x12fc14a83a3084a 0x12e3bc87270be2 0xbc416382bd0661 0x943d5851505da))) (q (q (w 0x1c042b4816f00a2 0x12c50780270f4a 0xe141c384030092 0xac00984f509e6) (w 0x9600484510bc2 0x35417082250ee5 0x1244c687268093 0x13d427983850992)) (q (w 0x24228802b0026 0x2634017402b804a 0x15f401380250992 0x13cc1c284510056) (w 0xc4004801309ea 0xe14004802d02ae 0x1e6c00984f509e6 0x1ec2009c01309de)))))) (q (q (q (q (q (w 0xae009802583ae 0xb616a82010cc5 0x14aa017c0130f61 0x574563403183ee) (w 0x112423083848093 0xcec2c8404b88a6 0x167c205827880a3 0x3b4073868280a7)) (q (w 0x16622a834280af 0x18743eb82f70c81 0x21b4020808a80b7 0x4b415b81e300f2) (w 0x33413c405d826a 0x147c00585f5103a 0x57c1bf8383079e 0x3541b1845b02c2))) (q (q (w 0x1de401387a48017 0x18e0cf87aa80bf 0x1894168813904f5 0x18742fd828f045e) (w 0x1d7c009876a80cf 0x1de274838480e7 0x1e63d980130f25 0x20e3c580130f3d)) (q (w 0x2161c2807b00b9 0x113421389370851 0xabc3b440898806 0x133423d86d28117) (w 0x2360ac8495123a 0xa4c2f0809f1449 0x5c1ef81a6811f 0x178400185ff0366)))) (q (q (q (w 0x5e35b86c7064a 0x18c3d0885f0f05 0xbc3c840638eea 0x1e7c01187888127) (w 0x197204bc0130ef6 0x2662c7818d08be 0x2763b780130ef5 0x27e39b80130e55)) (q (w 0xd42050c0090f11 0xe5402640a7827e 0x17fc2b483010802 0x7aa054c2970bc2) (w 0x18541e980e90816 0x162c16740ab88a6 0xec0c380070aa6 0x1d9c162808f107a))) (q (q (w 0x185400985190126 0xb409e8828800f 0x39c0c08861125e 0xec3998a110f0a) (w 0xb1441e88ef065a 0x2543d7826d0ece 0xb63c887a30126 0xb41d0826d000d)) (q (w 0x1aa003c7a90f22 0x23a2016c0070dd2 0x2c605980d50e02 0x93a016c53f0059) (w 0x26e2f0824d0136 0x97a05cc6e90125 0x279416181970136 0x2f614b8563045a))))) (q (q (q (q (w 0xab408a849f002d 0x51c0a7897703ea 0x5e14b817102aa 0x222c035c0b900d5) (w 0x2e4473808a8173 0x1ada045c26d00d6 0x23ac08c806703b2 0xa5c30e85e10596)) (q (w 0x22e045879080cf 0x22c21881cd00e5 0x85c4b686868173 0xaec0ea86b5038a) (w 0x56451a80b505e2 0x2e403c8a11013e 0x643d6822d135e 0x1144233882d11d2))) (q (q (w 0xb40098abf0806 0x22c21880730bc2 0x234c05e80788033 0x104400c8083012e) (w 0x119c47480b30f5a 0x10c4039840308a2 0xb40458013157e 0x22ba03cc1d70033)) (q (w 0x22ac1ca82cb00ce 0xb24033c2970716 0x4c55f80070c3a 0x20e0458431005a) (w 0x2a3a04bca110e65 0x2c439a83eb02be 0xa140198023012e 0x23bc196803b0136)))) (q (q (q (w 0x1144208822d058a 0x992019c08b0806 0x20c01987691422 0x6600c808b00f2) (w 0x1aa019c61d00cd 0x5d43d1406783ae 0x3c0a587f50d0e 0x7b405980c711d2)) (q (w 0x1a4116815f063a 0x6422b87850f36 0x19c003822d032a 0x394162803b0862) (w 0x19e045832d01ce 0xd5c2d8854508e5 0x1a1c00e80150836 0x562f0814b0492))) (q (q (w 0x23ac17581530d75 0xb1401d808f02f2 0x1dda00ec32d01ce 0xec41e801d002a) (w 0xcb407380af058a 0x10c4003822d032a 0x6403387850116 0x22c21880930ece)) (q (w 0x7b457083c6802b 0x57c11e87f5048e 0x1ccc00a808b005a 0x1c2b187e50f36) (w 0x75c0458431002a 0x10c400385630eee 0x1d9c47780150116 0x100c06a8a90800f))))))) (q (q (q (q (q (q (w 0x10c40038092802b 0x6bc003c26d0116 0x760eb879a8033 0xb60038215024d) (w 0x74009802b0f3d 0x178401687048057 0x1d201dc00716c2 0x22428784ab00ba)) (q (w 0xd8c4fd804313fe 0x100c0118015096e 0x57c22a810b000e 0x1af44f58716802b) (w 0x14dc57786f50afe 0x1fc1d68099030a 0xa1414b81350f52 0x1c2fd8b6102be))) (q (q (w 0x8e26484bb070e 0x8c12782cb0b59 0x225c518836106ce 0x7b4181800f0992) (w 0x1864025804900ca 0x115400c80fd0216 0x8e2f0802b02be 0x11540d0807d0709)) (q (w 0x170c317404382be 0x111c0e781d1075a 0x2b0402382d3070a 0x10c03a800d00b2) (w 0x12f40108135025e 0x92446781be801b 0x54c38d4021800e 0x12401088cf05e2)))) (q (q (q (w 0x57c22a810b00aa 0xac00c80fd000e 0x126403740218046 0x11a438e80530086) (w 0x186423080070596 0xa140af845501fa 0x1c142800d052e 0x3f4085861908c2)) (q (w 0x212006c15f08aa 0xfbc029849900de 0x118420380330e3a 0x57c22a80fd0c32) (w 0x64010800d005a 0x1a011c0070056 0x14643d14033919e 0x8fc20585d90036))) (q (q (w 0x12d400786490f0a 0xdbc02980610086 0x204175803307de 0x115408584610596) (w 0x186407e801502be 0x64010800d005a 0x12f431a80070bc2 0x36017802b0046)) (q (w 0x1c46789e90e35 0x44c0e78af8802b 0x2440208131010e 0x12ec00a83ef00f6) (w 0x18642308109070a 0x1c01d82850032 0xd4059815f08aa 0x3c07d802b00b2))))) (q (q (q (q (w 0xbc00680c701a2 0x344778732801b 0x2362006c4310126 0x1eb200ac00700ca) (w 0x185400dc79903ae 0x110c1b983c304aa 0x15942ae8013067a 0x236400a80fb000e)) (q (w 0x28c400d4021800e 0x1594009806d001e 0x14415a4023800e 0x1c2b2801a8057) (w 0xdcc1e182548037 0x8c00d833b09f2 0x6e2ae80130042 0x562ae80151425))) (q (q (w 0x12c00a802b0f51 0x186400385650aba 0x3f430c801b01fa 0x64006800711b2) (w 0x1f940eb809c802b 0x15ac218801508ae 0x312006c007001a 0x16e411882fd0072)) (q (w 0x5bc48186ef0496 0x343c84015800e 0xc440cc80de8037 0x1df41dd87948043) (w 0xae1d7801a8047 0x2e25b83e90015 0xd3c01380a90e2d 0x6c14b81290006)))) (q (q (q (w 0x14a4389402d800e 0xac14b8129005a 0xb6003801b0f36 0x14a4017c0270eed) (w 0x6c3cd802b052e 0x840074033800e 0x1c408580f501f2 0x1c054877308ba)) (q (w 0x35400d80030032 0xa5c019852902ba 0x1c00d879b0056 0x540544021805a) (w 0x6c00185ff000e 0xcc3974015852e 0x5601580150042 0x9a415c88cf05d5))) (q (q (w 0x172c2eb852d008a 0x10a440e800f0016 0x3341f6831b09c2 0x6406a8363096e) (w 0x116c0158297000e 0x1ccc2fa8027002a 0x5422d82250f46 0x23c2005c02b000e)) (q (w 0x240c1bb85b7045e 0x17c10a816f009a 0xa540ac804f0e0e 0x17842ff80030206) (w 0x6c005801f000e 0xc1c12240158f36 0x2d411786891206 0x3ac3fe86c10176)))))) (q (q (q (q (q (w 0x144c10a837d0daa 0x564383849503c2 0x17840018103052a 0x6c3cd800b000e) (w 0xbc3d14015802a 0x1c01582a30406 0x8600a845b0016 0x127c0908399016d)) (q (w 0x1acc00088f7028a 0xaf4163821b130e 0x5c5398171029e 0x80c010801904b2) (w 0x2c151801508b6 0xac00d80070bfe 0x600d80030f0a 0x1c000802711b1))) (q (q (w 0xe0038001118e 0x2e3d781ff0035 0x3400180090046 0x1f8409d803e802b) (w 0xc7c41b843707fe 0x1ef41c6858b0aa2 0xde42ac85190c2e 0x1e243c1861d09a6)) (q (w 0x42b2855d0bc2 0x7ec003800b0032 0x5400680030012 0xe4419587b0802f) (w 0x151c0f880a70182 0x178400a8017091e 0x1c00085690ad6 0x5600580030012)))) (q (q (q (w 0x2c00480950a61 0x3400180150f36 0x2e00080070aca 0x1ebc00283bb0f35) (w 0x1e0408b878d0f4e 0x15a400180090016 0x6003800d0002 0xf12001c4c90625)) (q (w 0x1c943988007858a 0x64426d8ae68017 0x10441598063058a 0x40098aa701b6) (w 0x2341a482be801b 0x141c1ed847d123a 0x11440058159001a 0x164c1d884811422))) (q (q (w 0x2e00087af0b8e 0xa82006c0010051 0x5630a83470682 0x1e6c009800b0f61) (w 0x5400685c10a3a 0xe9c3d785c70b26 0x76c00084510806 0x28c3d7400b8002)) (q (w 0x5e3e3800b8016 0xc4c3cc834b11ad 0x18d445788ab0992 0x138200cc001058a) (w 0xd1c00780a5002a 0xe9c2d284510806 0x171c24080190002 0x1e44000800b08a2))))) (q (q (q (q (w 0x3e16b8017001a 0x560078b1b0125 0x1ccc26483ef02c1 0xb0c1ae8a5f0e36) (w 0x116c00bc0f111fe 0x543cd800b0482 0x4007800d0126 0x25d419787be8017)) (q (w 0x22b2007c61d08fa 0x18d403985a111aa 0x40ed40158002 0x6400587668033) (w 0xb1400188ae8017 0x64457983128007 0x24012401b858a 0x2c3c240218016))) (q (q (w 0x9600081de8047 0x35a013c00101c1 0x418b40298002 0xb6000859a8057) (w 0x94a017c0010561 0x41a540338002 0xe600080da806b 0x170201dc0010551)) (q (w 0x4120403f8002 0x10e00080d28083 0x1a000c001066d 0x343cd879108aa) (w 0x24c011825d0042 0x1072003c02304ba 0x324341838f12f2 0x8cc01e819b0d66)))) (q (q (q (w 0x96c0ec80ad0b72 0x163c2c68541104e 0x187416283b712a6 0x182c00485650a62) (w 0x7ba01ec1910bca 0x6940ec85b90466 0x254c16288270592 0x1794305861d0322)) (q (w 0x147400487b10aca 0x8c003800d0016 0x86010879a800f 0x1fe4145829b061d) (w 0x92022c137115e 0x62414281b902ce 0xb140228137042a 0x1f403b8250804b))) (q (q (w 0x6840218455059a 0x57c01784690e36 0x27f2017c455097a 0x13a42d383850c36) (w 0x10e13e802d0992 0x44023c0570325 0x854359804304a2 0x2b7c14282990512)) (q (w 0x1ccc22a82c50f6e 0xbea021c2c5005e 0x39414c82890062 0x13b422187b715be) (w 0x1ccc02183b10682 0x24c162800d005e 0x84002879108aa 0x8c0058009154e)))))))) (q (q (q (q (q (w 0x25f2018c0070f52 0x23640c9802501ca 0x9440088029001a 0x18743df81d90992) (w 0x185405580310f5e 0x24c162879108aa 0x2455385df000a 0x8c00380210f52)) (q (w 0x643b3800b005a 0x3c09e81fc800b 0x2e00287a2800f 0x100c01c80410a95) (w 0x1e42010c4550056 0x14d402d4023807e 0x13f453984df0232 0x961a688af003a))) (q (q (w 0x8639880210e55 0x1fe41de81bd0049 0x17742b482c5115e 0x2012c00b0c3a) (w 0x209c0b380270456 0xa740c481b90042 0x4dc02282e7050a 0x15a42318025001e)) (q (w 0x8c3d7861d001a 0x1044005801d058a 0x3e01187ae8003 0x1d7c201844d0029) (w 0x3c00c875f006a 0x2492000c01d0002 0x441bd82510b5e 0x7422a85690bf6)))) (q (q (q (w 0x85402386b2801f 0x1edc56f82990512 0x1e1400785fb058a 0x6c3d4802f0e66) (w 0x2c162801d08aa 0x1ebc000800d0bf6 0x643b3400f8f22 0x1efa007c00f0023)) (q (w 0x118c0018007800e 0x17ec005800f0c3a 0x3400e84550022 0x7401e80068007) (w 0x34007861d08c6 0xc3be85fb0016 0x640f440078002 0x7427e8003000e))) (q (q (w 0x222c29240018002 0xe04980018002 0x1ec2003c7af003e 0x4050400b8002) (w 0x4c58d8790801f 0xf62008c79b0016 0x56c1ee89d104e2 0xdac00681290516)) (q (w 0x34000807302b6 0x9c4557894a802b 0x540ab84d513a2 0xfb42be83850762) (w 0x1774019804f0e4a 0x1d8c039875b0fee 0x1c015879b0022 0x640028001001e))))) (q (q (w 0x296c46d843c8003 0x1ddc0af80410076 0x1e0098790800b 0x7c3d7810f0ecd) (w 0x2c0008005000e 0x1492000c00f0032 0x1e6c0068003006e 0x5c29240018002)) (q (w 0x34001804108b6 0x43c280190ece 0x2400540018822 0x2) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h32 h44 h56 h60 h64 h76 h92 h120 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1144 21),(R u57 Z2080 57),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R Z298 u69 69),(R u85 Z1487 85),Z2329,Z3319⟩,⟨Z558,Z1732,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3866⟩,⟨Z928,(R u101 Z1891 101),Z2796,Z4116⟩⟩,⟨⟨(R u65 Z62 65),(R u32 Z1199 32),Z2150,(R u57 Z3112 57)⟩,⟨(R u1 Z420 1),Z1518,Z2351,Z3491⟩,⟨(R Z695 u142 142),Z1770,Z2548,Z3943⟩,⟨Z972,(R u101 Z1935 101),(R (R Z2855 u117 117) u120 120),Z4141⟩⟩,⟨⟨(R u65 Z115 65),Z1288,Z2217,(R (R Z3180 u64 64) u190 190)⟩,⟨Z479,(R u32 Z1558 32),Z2373,Z3635⟩,⟨(R u15 Z734 15),Z1808,Z2606,Z4025⟩,⟨(R u92 Z1033 92),(R u101 Z1985 101),(R u121 Z2932 121),(R u92 Z1033 92)⟩⟩,⟨⟨(R u76 Z172 76),(R (R Z1365 u28 28) u155 155),Z2276,(R (R Z3234 u64 64) u191 191)⟩,⟨Z504,(R u32 Z1608 32),Z2399,Z3742⟩,⟨Z818,Z1848,Z2651,Z4056⟩,⟨(R Z1102 u150 150),(R Z2034 u56 56),(R u60 (R u57 Z2950 57) 60),(R Z1102 u150 150)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1166 85),(R u121 Z2102 121),(R u57 Z3013 57)⟩,⟨Z333,(R u32 Z1503 32),Z2335,Z3327⟩,⟨(R u92 (R u76 Z605 76) 92),Z1749,Z2482,Z3872⟩,⟨Z941,(R u37 Z1906 37),(R (R Z2803 u117 117) u120 120),Z4123⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1230 u96 96) u120 120),Z2166,(R Z3129 u53 53)⟩,⟨(R u65 Z440 65),Z1533,Z2358,Z3501⟩,⟨Z715,Z1775,(R Z2562 u178 178),Z3950⟩,⟨(R Z983 u81 81),(R u101 Z1939 101),(R u57 Z2919 57),(R (R Z4150 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z125 65),Z1305,Z2221,Z3197⟩,⟨(R u76 Z489 76),(R u32 Z1562 32),Z2382,Z3644⟩,⟨(R (R u15 Z745 15) u143 143),(R Z1813 u97 97),(R Z2616 u179 179),Z4032⟩,⟨(R u21 Z1050 21),(R u101 Z1996 101),(R u121 Z2936 121),(R u21 Z1050 21)⟩⟩,⟨⟨Z180,Z1393,(R u37 Z2285 37),Z3258⟩,⟨(R u15 Z525 15),(R (R u32 (R Z1627 u28 28) 32) u160 160),Z2409,Z3756⟩,⟨Z894,Z1857,(R u60 Z2662 60),Z4063⟩,⟨(R u85 Z1108 85),Z2046,(R u57 Z2954 57),(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1171 85),Z2117,(R u121 Z3037 121)⟩,⟨Z401,Z1510,Z2342,Z3353⟩,⟨(R (R Z668 u69 69) u79 79),Z1753,Z2486,Z3902⟩,⟨Z945,(R u37 Z1911 37),(R (R Z2827 u53 53) u56 56),(R (R Z4129 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1245 57),Z2170,(R u121 Z3143 121)⟩,⟨Z455,Z1545,Z2365,Z3519⟩,⟨Z721,(R Z1788 u33 33),Z2586,Z3954⟩,⟨Z990,Z1958,(R u57 Z2924 57),(R (R Z4164 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1312 u28 28) u154 154),(R u76 Z2253 76),Z3206⟩,⟨(R u76 Z496 76),(R u15 Z1569 15),Z2387,Z3661⟩,⟨(R u15 Z781 15),Z1819,Z2641,Z4039⟩,⟨(R u85 Z1066 85),(R u101 Z2000 101),(R u121 Z2941 121),(R u85 Z1066 85)⟩⟩,⟨⟨(R u76 Z185 76),(R (R (R u92 Z1442 92) u96 96) u124 124),(R u101 Z2304 101),Z3262⟩,⟨(R u15 Z531 15),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2416,Z3810⟩,⟨Z899,Z1868,Z2683,Z4105⟩,⟨Z1129,Z2055,(R u121 Z2978 121),Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u32 Z1190 32),(R (R Z2140 u44 44) u170 170),(R u121 Z3041 121)⟩,⟨Z405,(R u32 Z1514 32),Z2346,Z3415⟩,⟨Z683,Z1757,(R u121 Z2516 121),Z3911⟩,⟨(R Z959 u17 17),(R u37 Z1915 37),Z2850,Z4134⟩⟩,⟨⟨(R u1 Z92 1),(R u121 Z1265 121),(R (R Z2193 u44 44) u171 171),Z3168⟩,⟨Z469,Z1553,Z2369,Z3545⟩,⟨(R u15 Z728 15),Z1798,Z2591,Z4017⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1969 37),(R u57 Z2928 57),(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨Z157,Z1341,Z2260,Z3210⟩,⟨(R u76 Z500 76),(R u15 Z1573 15),(R u15 Z2391 15),Z3668⟩,⟨(R u32 Z793 32),(R (R Z1843 u44 44) u164 164),Z2645,Z4049⟩,⟨(R u21 Z1080 21),Z2020,(R u121 Z2945 121),(R u21 Z1080 21)⟩⟩,⟨⟨Z287,(R u21 Z1456 21),(R u101 Z2316 101),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩,⟨(R u76 Z546 76),Z1726,(R Z2432 u79 79),Z3823⟩,⟨(R Z908 u17 17),(R u37 Z1875 37),Z2770,Z4112⟩,⟨(R u21 Z1140 21),(R u57 Z2067 57),(R u121 Z2982 121),(R u21 Z1140 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R Z1154 u151 151),(R u121 Z2093 121),(R u57 Z3010 57)⟩,⟨(R u15 Z308 15),Z1496,Z2330,Z3321⟩,⟨(R u92 (R u76 Z594 76) 92),(R Z1734 u33 33),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3868⟩,⟨Z929,(R u101 Z1895 101),Z2797,Z4117⟩⟩,⟨⟨(R u65 Z63 65),(R Z1205 u56 56),Z2161,(R u57 Z3117 57)⟩,⟨(R Z429 u137 137),Z1519,Z2353,Z3495⟩,⟨Z698,Z1771,Z2551,Z3944⟩,⟨Z980,(R u101 Z1936 101),(R (R Z2856 u117 117) u120 120),(R (R Z4144 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z116 65),Z1293,Z2218,(R (R Z3181 u64 64) u190 190)⟩,⟨(R Z480 u12 12),(R u32 (R u15 Z1559 15) 32),Z2374,Z3637⟩,⟨(R u15 Z736 15),Z1809,Z2610,Z4026⟩,⟨Z1038,(R u101 Z1986 101),(R u121 Z2933 121),Z1038⟩⟩,⟨⟨(R u76 Z175 76),(R (R Z1366 u28 28) u155 155),(R u37 Z2278 37),(R (R Z3235 u64 64) u191 191)⟩,⟨Z505,(R u32 Z1609 32),(R u15 Z2400 15),Z3746⟩,⟨(R u76 Z821 76),Z1850,(R u60 Z2655 60),Z4057⟩,⟨(R u85 Z1104 85),(R Z2035 u56 56),(R u57 Z2951 57),(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1168 85),(R u121 Z2106 121),(R u57 Z3014 57)⟩,⟨(R (R Z352 u69 69) u79 79),(R u32 Z1504 32),Z2336,Z3328⟩,⟨(R u76 Z613 76),Z1750,Z2483,Z3896⟩,⟨Z942,(R u37 Z1907 37),Z2806,Z4124⟩⟩,⟨⟨(R u65 Z68 65),Z1235,Z2167,(R u121 Z3132 121)⟩,⟨(R u65 Z443 65),Z1536,Z2359,Z3505⟩,⟨Z718,Z1782,(R Z2563 u178 178),Z3951⟩,⟨(R Z985 u81 81),(R u101 Z1940 101),(R u57 Z2921 57),Z4152⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1309 u28 28) u154 154),Z2222,Z3198⟩,⟨Z491,(R u32 (R u15 Z1563 15) 32),Z2383,Z3645⟩,⟨(R (R u15 Z748 15) u143 143),(R Z1814 u97 97),(R Z2618 u179 179),Z4033⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1997 101),(R u121 Z2937 121),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u76 Z181 76),(R u92 (R u76 Z1423 76) 92),(R u37 Z2287 37),Z3259⟩,⟨Z528,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2411,Z3765⟩,⟨Z896,Z1865,(R u60 Z2667 60),Z4064⟩,⟨(R u85 Z1109 85),Z2048,(R u57 Z2955 57),(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1182,Z2124,(R u121 Z3038 121)⟩,⟨Z402,(R u32 Z1511 32),Z2343,Z3388⟩,⟨(R (R Z670 u69 69) u79 79),Z1754,Z2487,Z3906⟩,⟨Z946,(R u37 Z1912 37),(R (R Z2829 u53 53) u56 56),Z4131⟩⟩,⟨⟨Z87,(R u57 Z1248 57),Z2188,(R u121 Z3144 121)⟩,⟨Z459,Z1546,Z2366,Z3521⟩,⟨Z722,(R Z1791 u33 33),Z2588,(R (R Z3957 u56 56) u120 120)⟩,⟨Z992,(R u37 Z1959 37),(R u57 Z2925 57),Z4167⟩⟩,⟨⟨Z139,(R (R Z1314 u28 28) u154 154),Z2254,Z3207⟩,⟨(R u76 Z497 76),(R u15 Z1570 15),Z2388,Z3663⟩,⟨(R u32 (R u15 Z785 15) 32),Z1822,Z2642,Z4041⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2009,(R u121 Z2942 121),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u76 Z187 76),(R u21 Z1449 21),(R u101 Z2310 101),Z3263⟩,⟨Z532,Z1712,Z2420,Z3816⟩,⟨Z901,Z1869,Z2689,Z4106⟩,⟨(R u21 Z1130 21),(R Z2060 u120 120),(R u121 Z2979 121),(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u32 Z1193 32),(R (R Z2141 u44 44) u170 170),Z3105⟩,⟨(R u1 Z408 1),(R u32 Z1515 32),Z2347,Z3418⟩,⟨Z688,Z1758,(R (R (R Z2537 u81 81) u97 97) u117 117),(R (R Z3914 u56 56) u120 120)⟩,⟨(R Z962 u17 17),(R u101 Z1932 101),Z2851,(R (R Z4137 u56 56) u120 120)⟩⟩,⟨⟨(R u1 Z102 1),(R u121 Z1271 121),(R (R Z2194 u44 44) u171 171),Z3175⟩,⟨Z476,(R u32 Z1554 32),Z2370,Z3547⟩,⟨(R u15 Z730 15),Z1799,Z2592,Z4018⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1970 37),(R (R u57 Z2929 57) u185 185),(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨Z160,(R (R Z1362 u28 28) u155 155),(R u76 Z2262 76),Z3211⟩,⟨(R u76 Z501 76),Z1592,(R u15 Z2392 15),Z3670⟩,⟨(R u32 Z797 32),(R (R Z1844 u44 44) u164 164),Z2646,Z4053⟩,⟨(R u21 Z1081 21),Z2022,(R u60 (R u57 Z2947 57) 60),(R u21 Z1081 21)⟩⟩,⟨⟨Z288,(R Z1470 u157 157),(R u101 Z2317 101),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩,⟨(R u76 Z547 76),Z1727,(R Z2434 u79 79),Z3824⟩,⟨Z924,(R u37 Z1879 37),Z2771,Z4113⟩,⟨(R u21 Z1141 21),(R u57 Z2070 57),(R u60 (R u57 Z3000 57) 60),(R u21 Z1141 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1157 85),(R u121 Z2096 121),(R u57 Z3011 57)⟩,⟨(R Z323 u5 5),Z1500,Z2332,Z3322⟩,⟨(R u92 (R u76 Z597 76) 92),(R Z1735 u33 33),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3870⟩,⟨(R Z930 u81 81),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2798,(R (R Z4120 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z65 65),Z1214,Z2164,(R u57 Z3118 57)⟩,⟨(R u65 Z434 65),Z1520,Z2354,Z3496⟩,⟨Z700,Z1773,Z2553,Z3945⟩,⟨Z981,(R u101 Z1937 101),(R u57 Z2917 57),Z4146⟩⟩,⟨⟨(R u65 Z117 65),Z1294,Z2219,(R Z3183 u190 190)⟩,⟨(R Z481 u12 12),(R u32 Z1560 32),Z2375,Z3639⟩,⟨(R u15 Z740 15),Z1810,Z2613,Z4027⟩,⟨(R u21 Z1044 21),(R u101 Z1987 101),(R u121 Z2934 121),(R u21 Z1044 21)⟩⟩,⟨⟨(R u76 Z176 76),(R u92 Z1375 92),(R u37 Z2281 37),(R (R Z3236 u64 64) u191 191)⟩,⟨Z512,(R u32 Z1614 32),(R u15 Z2401 15),Z3747⟩,⟨(R (R Z827 u79 79) u96 96),Z1851,(R u60 Z2656 60),Z4058⟩,⟨(R u85 Z1105 85),Z2042,(R u57 Z2952 57),(R u85 Z1105 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1169 85),(R u121 Z2109 121),(R u57 Z3015 57)⟩,⟨(R Z377 u136 136),Z1506,Z2340,Z3351⟩,⟨Z651,Z1751,Z2484,Z3900⟩,⟨Z943,(R u37 Z1908 37),Z2823,Z4125⟩⟩,⟨⟨(R u65 Z69 65),(R u57 Z1239 57),Z2168,(R u121 Z3137 121)⟩,⟨(R u65 Z446 65),Z1543,Z2361,Z3506⟩,⟨Z719,Z1785,(R Z2565 u178 178),Z3952⟩,⟨(R Z986 u81 81),(R u101 Z1941 101),(R u57 Z2922 57),Z4153⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1310 u28 28) u154 154),Z2250,Z3204⟩,⟨Z492,(R u15 Z1565 15),Z2385,Z3649⟩,⟨Z777,(R Z1817 u97 97),(R Z2619 u179 179),Z4034⟩,⟨(R u85 Z1060 85),(R u101 Z1998 101),(R u121 Z2939 121),(R u85 Z1060 85)⟩⟩,⟨⟨(R u76 Z182 76),(R u92 (R u76 Z1428 76) 92),(R u37 Z2290 37),Z3260⟩,⟨(R u15 Z529 15),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2413,Z3773⟩,⟨Z897,Z1866,Z2676,Z4103⟩,⟨(R u85 Z1111 85),Z2050,(R u57 Z2956 57),(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u32 Z1187 32),Z2135,(R u121 Z3039 121)⟩,⟨Z403,(R u32 Z1512 32),Z2344,Z3390⟩,⟨Z677,Z1755,(R u57 Z2490 57),Z3908⟩,⟨Z954,(R u37 Z1913 37),(R (R Z2830 u53 53) u56 56),Z4132⟩⟩,⟨⟨Z88,(R u57 Z1251 57),(R (R Z2191 u44 44) u171 171),Z3158⟩,⟨Z465,(R Z1547 u96 96),Z2367,Z3524⟩,⟨Z723,Z1796,Z2589,Z3959⟩,⟨Z995,(R u37 Z1960 37),(R u57 Z2926 57),Z995⟩⟩,⟨⟨Z141,(R u92 Z1325 92),(R u76 Z2256 76),Z3208⟩,⟨(R u76 Z498 76),Z1571,(R u15 Z2389 15),Z3665⟩,⟨(R u15 Z786 15),(R (R Z1839 u44 44) u164 164),Z2643,(R (R Z4046 u56 56) u120 120)⟩,⟨(R u21 Z1077 21),Z2011,(R u121 Z2943 121),(R u21 Z1077 21)⟩⟩,⟨⟨Z190,(R u21 Z1452 21),(R u101 Z2311 101),Z3293⟩,⟨(R u76 Z541 76),Z1723,Z2425,Z3817⟩,⟨Z903,Z1870,(R (R Z2699 u120 120) u124 124),Z4107⟩,⟨(R u21 Z1131 21),(R Z2061 u120 120),(R u121 Z2980 121),(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1194,(R Z2142 u170 170),(R u57 Z3106 57)⟩,⟨(R u1 Z411 1),(R u32 Z1516 32),Z2348,Z3420⟩,⟨Z690,(R Z1761 u97 97),Z2541,Z3916⟩,⟨Z969,(R u101 Z1933 101),Z2852,Z4139⟩⟩,⟨⟨(R u1 Z103 1),(R u121 Z1274 121),(R (R Z2195 u44 44) u171 171),Z3178⟩,⟨Z477,(R u32 (R u15 Z1556 15) 32),Z2371,Z3613⟩,⟨(R u15 Z731 15),Z1800,Z2593,Z4022⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1972 37),(R u121 Z2930 121),(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R Z162 u12 12),(R (R Z1363 u28 28) u155 155),(R u76 Z2264 76),(R (R Z3232 u64 64) u191 191)⟩,⟨Z502,Z1597,(R u15 Z2395 15),Z3689⟩,⟨(R u76 Z814 76),Z1845,Z2647,Z4054⟩,⟨(R u21 Z1083 21),Z2026,(R u60 (R u57 Z2948 57) 60),(R u21 Z1083 21)⟩⟩,⟨⟨Z291,(R u85 Z1475 85),(R u101 Z2320 101),Z3317⟩,⟨(R u76 Z548 76),Z1728,Z2435,Z3825⟩,⟨Z925,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z2776 u53 53) u56 56),Z4114⟩,⟨(R u21 Z1142 21),(R u57 Z2074 57),(R u60 (R u57 Z3001 57) 60),(R u21 Z1142 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1158 85),(R u121 Z2100 121),(R u57 Z3012 57)⟩,⟨Z332,(R u32 Z1501 32),Z2333,Z3325⟩,⟨(R u92 (R u76 Z603 76) 92),(R Z1737 u33 33),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3871⟩,⟨Z936,Z1905,(R (R Z2802 u117 117) u120 120),Z4122⟩⟩,⟨⟨(R u65 Z66 65),Z1220,Z2165,(R u57 Z3124 57)⟩,⟨(R u65 Z437 65),Z1532,Z2356,Z3500⟩,⟨Z709,Z1774,Z2560,Z3949⟩,⟨Z982,(R u101 Z1938 101),(R u57 Z2918 57),Z4147⟩⟩,⟨⟨(R u65 Z118 65),Z1296,Z2220,(R (R Z3184 u64 64) u190 190)⟩,⟨(R u76 Z486 76),(R u32 (R u15 Z1561 15) 32),Z2379,Z3641⟩,⟨(R u15 Z743 15),Z1811,(R Z2615 u179 179),(R (R Z4030 u56 56) u120 120)⟩,⟨(R u21 Z1046 21),(R u101 Z1995 101),(R u121 Z2935 121),(R u21 Z1046 21)⟩⟩,⟨⟨(R u76 Z178 76),Z1384,(R u37 Z2284 37),Z3257⟩,⟨(R u15 Z524 15),(R u32 Z1620 32),(R u15 Z2402 15),Z3749⟩,⟨Z883,Z1854,(R u60 Z2661 60),(R (R Z4061 u56 56) u120 120)⟩,⟨(R u85 Z1107 85),Z2044,(R u57 Z2953 57),(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1170 85),(R Z2112 u97 97),(R u121 Z3036 121)⟩,⟨Z400,Z1507,Z2341,Z3352⟩,⟨(R (R Z665 u69 69) u79 79),Z1752,Z2485,Z3901⟩,⟨Z944,(R u37 Z1910 37),Z2824,Z4126⟩⟩,⟨⟨(R u65 Z70 65),(R u57 Z1242 57),Z2169,(R u121 Z3138 121)⟩,⟨(R u65 Z450 65),Z1544,Z2362,Z3517⟩,⟨Z720,(R Z1787 u33 33),(R Z2567 u178 178),Z3953⟩,⟨Z989,Z1957,(R u57 Z2923 57),(R (R Z4163 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1311 u28 28) u154 154),Z2251,Z3205⟩,⟨Z495,Z1566,(R u15 Z2386 15),Z3651⟩,⟨(R u32 (R u15 Z780 15) 32),Z1818,Z2626,Z4038⟩,⟨(R u85 Z1062 85),(R u101 Z1999 101),(R u121 Z2940 121),(R u85 Z1062 85)⟩⟩,⟨⟨(R u76 Z184 76),(R u92 (R u76 Z1434 76) 92),(R Z2299 u173 173),Z3261⟩,⟨(R u15 Z530 15),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2414,Z3774⟩,⟨Z898,Z1867,Z2677,Z4104⟩,⟨(R u85 Z1112 85),Z2052,(R u121 Z2977 121),(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1188,(R (R Z2138 u44 44) u170 170),(R u121 Z3040 121)⟩,⟨Z404,(R u32 Z1513 32),Z2345,Z3412⟩,⟨Z681,Z1756,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3910⟩,⟨Z956,(R u37 Z1914 37),Z2849,Z4133⟩⟩,⟨⟨(R u1 Z90 1),(R u57 Z1254 57),(R (R Z2192 u44 44) u171 171),Z3166⟩,⟨Z466,(R Z1548 u96 96),Z2368,Z3525⟩,⟨(R u15 Z725 15),Z1797,Z2590,Z3960⟩,⟨Z1001,(R u37 Z1961 37),(R u57 Z2927 57),Z1001⟩⟩,⟨⟨Z151,Z1339,(R u76 Z2258 76),Z3209⟩,⟨(R u76 Z499 76),(R u15 Z1572 15),Z2390,Z3666⟩,⟨(R u32 (R u15 Z787 15) 32),(R (R Z1842 u44 44) u164 164),Z2644,Z4048⟩,⟨(R u21 Z1078 21),Z2016,(R u121 Z2944 121),(R u21 Z1078 21)⟩⟩,⟨⟨Z284,(R u21 Z1455 21),(R u101 Z2313 101),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩,⟨(R u76 Z542 76),Z1724,(R Z2430 u79 79),Z3820⟩,⟨(R Z906 u17 17),(R u37 Z1873 37),Z2753,(R (R Z4110 u56 56) u120 120)⟩,⟨(R u21 Z1133 21),Z2064,(R u121 Z2981 121),(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),(R u32 Z1196 32),(R (R Z2143 u44 44) u170 170),(R u57 Z3111 57)⟩,⟨(R u1 Z414 1),Z1517,Z2349,Z3488⟩,⟨Z691,Z1765,Z2547,Z3917⟩,⟨Z971,(R u101 Z1934 101),(R (R Z2853 u117 117) u120 120),Z4140⟩⟩,⟨⟨(R u1 Z104 1),(R u121 Z1277 121),Z2214,(R (R Z3179 u64 64) u190 190)⟩,⟨Z478,(R u32 Z1557 32),Z2372,Z3632⟩,⟨(R u15 Z733 15),Z1801,Z2594,Z4024⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1973 37),(R u121 Z2931 121),(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R Z163 u12 12),(R (R Z1364 u28 28) u155 155),(R u76 Z2267 76),(R (R Z3233 u64 64) u191 191)⟩,⟨Z503,(R (R Z1600 u79 79) u96 96),(R u15 Z2398 15),Z3694⟩,⟨(R u76 Z816 76),Z1846,(R u60 Z2649 60),Z4055⟩,⟨(R u21 Z1085 21),Z2029,(R u60 (R u57 Z2949 57) 60),(R u21 Z1085 21)⟩⟩,⟨⟨Z293,(R u85 Z1481 85),Z2325,Z3318⟩,⟨Z554,Z1729,Z2450,Z3854⟩,⟨Z927,(R u101 Z1889 101),(R (R Z2777 u53 53) u56 56),Z4115⟩,⟨(R u21 Z1143 21),(R u57 Z2076 57),(R u60 (R u57 Z3002 57) 60),(R u21 Z1143 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
