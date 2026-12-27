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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117659824472116) (lf 57349) (lf 57349)) (lf 3557187603) (lf 522468140014780484) (lf 2056403)) (node (node (lf 3025491222364862709779) (lf 15033262176) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 4094074925) (lf 139103322218709) (lf 563013732344234044)) (node (lf 303139) (lf 55530236715013) (lf 4280131071041755185188) (lf 3309863)) (node (lf 10994736881380318609442) (lf 6241755205) (lf 2056427) (lf 123154966773776))) (node (node (node (lf 1409359877) (lf 12214689846) (lf 1409359877) (lf 1409359877)) (lf 33538661720085) (lf 1108007568553951430) (lf 16980549861)) (node (node (lf 47832446984199) (lf 17047576702) (lf 47832446984199) (lf 47832446984199)) (lf 139100905971869) (lf 6510338139) (lf 572024230805094494)) (node (lf 88253503491431971867082756) (lf 43435608825863) (lf 4353900032388126785574) (lf 3227973)) (node (lf 7315234853) (lf 7449747535) (lf 1135037413930401964) (lf 139648446742556))) (node (node (node (lf 4764917767) (lf 1597547) (lf 4764917767) (lf 4764917767)) (lf 531458844581478422) (lf 6376087635) (lf 7986667575)) (node (lf 51131384602653) (lf 8523341883) (lf 140202833862863) (lf 141304359002337)) (node (lf 56628003282983) (lf 7896134315035445444742) (lf 57731273498665) (lf 3178845)) (node (lf 7449468967) (lf 53331750412361) (lf 7449976881) (lf 15033172003))) (node (node (node (lf 9961593105863934074886) (lf 123159530176596) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 4501284810151336230938) (lf 53332555767885) (lf 16980599003)) (node (lf 6375612439) (lf 4161142816) (lf 15101321425) (lf 3293455)) (node (lf 26940786663461) (lf 876635) (lf 7047028777) (lf 3309935)) (node (lf 3288719401) (lf 1728595) (lf 1007699) (lf 13087604776)))) (node (node (node (node (lf 9518817198302440767492) (lf 12080472116) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 92484965266054652776169490) (lf 14832804051) (lf 1728691)) (node (node (lf 46732801122323) (lf 126459138850916) (lf 46732801122323) (lf 46732801122323)) (lf 8389107757) (lf 139103322218653) (lf 141304224719037)) (node (lf 1351843) (lf 97926681079912863791333380) (lf 9003074085041039229124) (lf 3244331)) (node (lf 1925293) (lf 6241755149) (lf 7315693613) (lf 10940022812))) (node (node (node (lf 2483200005) (lf 13422362691) (lf 2483200005) (lf 2483200005)) (lf 522446697188851732) (lf 1843415) (lf 16443547829)) (node (lf 6107144219) (lf 1564735) (lf 69825498701903) (lf 572022031244836926)) (node (lf 125905692598437) (lf 56630687948871) (lf 128108608413863) (lf 3162439)) (node (lf 12685025453) (lf 7449862223) (lf 7449927727) (lf 12080930868))) (node (node (node (lf 13356032135) (lf 17046683715) (lf 13356032135) (lf 13356032135)) (lf 1499317) (lf 14832853147) (lf 16577781975)) (node (lf 2213753419977885646860) (lf 8523341871) (lf 1144036915530088654) (lf 3187075)) (node (lf 56628540203047) (lf 40136939708425) (lf 7047274569) (lf 3318163)) (node (lf 11879702695) (lf 5436448841) (lf 60480388137008) (lf 15435874339))) (node (node (node (lf 44532435656713) (lf 15772319828) (lf 44532435656713) (lf 44532435656713)) (lf 12819325107) (lf 53332555702301) (lf 16846119099)) (node (lf 279240770828025870) (lf 581699) (lf 1859683) (lf 3277077)) (node (lf 468400752277372964) (lf 1794253) (lf 128108474212521) (lf 3219847)) (node (lf 26941055115281) (lf 6107619411) (lf 679987) (lf 123156577386536)))) (node (node (node (node (lf 1597573) (lf 12214362166) (lf 1597573) (lf 1597573)) (lf 12550856883) (lf 52232641470487) (lf 958549)) (node (node (lf 10182836931262867980292) (lf 139653278580836) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 68723570810909) (lf 139103053652125) (lf 9445872513900345131228)) (node (lf 1351717) (lf 125907571875973) (lf 9003074083391570215076) (lf 3277107)) (node (lf 1532067) (lf 15906480325) (lf 68726792429645) (lf 13087506460))) (node (node (node (lf 13221601413) (lf 14362001475) (lf 13221601413) (lf 13221601413)) (lf 1499191) (lf 1745097) (lf 974951)) (node (lf 119859250946194) (lf 4228309039) (lf 6376087639) (lf 140204578824383)) (node (lf 125905692565637) (lf 98531217821735768159698950) (lf 8781695141208057757862) (lf 3342663)) (node (lf 15906349229) (lf 14966989007) (lf 69826438291503) (lf 1335363))) (node (node (node (lf 40134926016521) (lf 123158724870216) (lf 40134926016521) (lf 40134926016521)) (lf 1531963) (lf 9224371956933029675162) (lf 8523849851)) (node (lf 120958896808090) (lf 139650796044462) (lf 53332689952801) (lf 3260675)) (node (lf 88859811120685952352403462) (lf 468414498119122952) (lf 7047258185) (lf 3342691)) (node (lf 11745419407) (lf 5436416017) (lf 958563) (lf 1925283))) (node (node (node (lf 114358941237388) (lf 125358687682646) (lf 114358941237388) (lf 114358941237388)) (lf 9224227824150620029082) (lf 68725718556701) (lf 68727731888189)) (node (lf 270353) (lf 1630403) (lf 1876069) (lf 3178789)) (node (lf 11879653543) (lf 1925327) (lf 1925227) (lf 85771570872336)) (node (lf 3288670225) (lf 14295916691) (lf 2007267) (lf 15771959336)))) (node (node (node (node (lf 1335443) (lf 117659958689846) (lf 1335443) (lf 1335443)) (lf 1482805) (lf 531476438915366934) (lf 8389566517)) (node (node (lf 47832446984211) (lf 139653412798566) (lf 47832446984211) (lf 47832446984211)) (lf 139100906021045) (lf 9298167940976408625308) (lf 9335178535360133824700)) (node (lf 55528894308389) (lf 7822338331541218279556) (lf 56631493189671) (lf 3309885)) (node (lf 3288703013) (lf 8707854109071898083468) (lf 139104127590573) (lf 123155772080156))) (node (node (node (lf 1543577607) (lf 15301640259) (lf 1543577607) (lf 1543577607)) (lf 279253416822489110) (lf 6376104027) (lf 8523800663)) (node (lf 51129237069845) (lf 8523341871) (lf 8523604055) (lf 9445881521099733975230)) (node (lf 8412490009117514285188) (lf 127008023109831) (lf 1908841) (lf 3260747)) (node (lf 4228259887) (lf 16040845519) (lf 140203773255855) (lf 14227767331))) (node (node (node (lf 95118293082253) (lf 15772221512) (lf 95118293082253) (lf 95118293082253)) (lf 8254890043) (lf 53332555816989) (lf 8523833403)) (node (lf 2214813719) (lf 4094042145) (lf 53332622934048) (lf 3178761)) (node (lf 127005875364007) (lf 647245) (lf 57731139051561) (lf 3309933)) (node (lf 16040452239) (lf 123709085556881) (lf 974947) (lf 17046986878))) (node (node (node (lf 1543675923) (lf 138552827412566) (lf 1543675923) (lf 1543675923)) (lf 8389107771) (lf 139103322218715) (lf 563017031416119356)) (node (lf 53328528777233) (lf 46734412161093) (lf 59930162274341) (lf 3309861)) (node (lf 483373) (lf 1679437) (lf 1007723) (lf 100065222246416)) (node (lf 97318524493969) (lf 8043744303020015894674) (lf 2023651) (lf 12080144436))))) (node (node (node (node (node (lf 155653) (lf 123157382692916) (lf 155653) (lf 155653)) (lf 3959873587) (lf 522468140014780436) (lf 2056371)) (node (node (lf 12013756563) (lf 15772418144) (lf 12013756563) (lf 12013756563)) (lf 4094074909) (lf 123709890928797) (lf 141304224768237)) (node (lf 319523) (lf 55531042086981) (lf 130307766132933) (lf 3326247)) (node (lf 1433773) (lf 7315497029) (lf 1941613) (lf 15771762704))) (node (node (node (lf 2483101701) (lf 15772074038) (lf 2483101701) (lf 2483101701)) (lf 270245118056103956) (lf 15101255893) (lf 16980549845)) (node (node (lf 1269787) (lf 139654889193596) (lf 1269787) (lf 1269787)) (lf 139100905906333) (lf 53332690001999) (lf 572024230805094462)) (node (lf 88255274378863047984037892) (lf 56630687899719) (lf 4353927054535982366758) (lf 3260741)) (node (lf 7315365933) (lf 6375989319) (lf 1957999) (lf 11274616867))) (node (node (node (lf 4765048839) (lf 1925315) (lf 4765048839) (lf 4765048839)) (lf 12819292339) (lf 8255168603) (lf 17114783975)) (node (lf 33537050976269) (lf 4228309039) (lf 140202699612375) (lf 17249059040)) (node (lf 30239321546759) (lf 8486430125394151096454) (lf 860263) (lf 3277149)) (node (lf 4228243471) (lf 5436465225) (lf 7449747505) (lf 15033720928))) (node (node (node (lf 113261375783055) (lf 125358553464916) (lf 113261375783055) (lf 113261375783055)) (lf 12819341499) (lf 68725987057749) (lf 16980598971)) (node (lf 6375858209) (lf 4026925088) (lf 17248821471) (lf 3326223)) (node (lf 22542605918217) (lf 12175328519692063703106) (lf 128108608659657) (lf 3342703)) (node (lf 3288719377) (lf 5839167571) (lf 1007667) (lf 109962437656616)))) (node (node (node (node (lf 1106053) (lf 15772057652) (lf 1106053) (lf 1106053)) (lf 12282405043) (lf 1098999269653364932) (lf 9224480056518695862450)) (node (node (lf 46731190509573) (lf 15301697636) (lf 46731190509573) (lf 46731190509573)) (lf 8389107741) (lf 139103053717709) (lf 141304224653533)) (node (lf 1368227) (lf 97926681115943859833552900) (lf 9003074085041039229092) (lf 3260715)) (node (lf 1433763) (lf 14027432133) (lf 8389501005) (lf 92369446043676))) (node (node (node (lf 4630683653) (lf 13423370312) (lf 4630683653) (lf 4630683653)) (lf 522450545680875540) (lf 1761481) (lf 16443416757)) (node (lf 10404369013426366930962) (lf 4228341815) (lf 6510338127) (lf 141304358887647)) (node (lf 125906229469349) (lf 56630687883271) (lf 131407143297191) (lf 3211591)) (node (lf 12684992677) (lf 6375989263) (lf 8523735119) (lf 12214255651))) (node (node (node (lf 108862792384647) (lf 17047249022) (lf 108862792384647) (lf 108862792384647)) (lf 1499305) (lf 14967070931) (lf 16577781943)) (node (lf 103914386186381) (lf 140200551866551) (lf 1843297) (lf 3195139)) (node (lf 56628540137479) (lf 44535120453641) (lf 7047274537) (lf 3162467)) (node (lf 12819243183) (lf 6510223437) (lf 60480119504944) (lf 15436374118))) (node (node (node (lf 2951695242168969052172) (lf 138552693194836) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 12819325083) (lf 68725987057693) (lf 2072701)) (node (lf 423372451980984334) (lf 680003) (lf 6913040483) (lf 3293461)) (node (lf 468396903785332744) (lf 1925325) (lf 128108541542600) (lf 3277179)) (node (lf 3288703017) (lf 5839151123) (lf 4501537042519412064306) (lf 125355600674856)))) (node (node (node (node (lf 1204359) (lf 13087719478) (lf 1204359) (lf 1204359)) (lf 12282388627) (lf 52232641372183) (lf 958517)) (node (node (lf 10182981046450943836164) (lf 15435915366) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 68723570745373) (lf 9298167940976811344076) (lf 9445872513900345131196)) (node (lf 29140078370853) (lf 125908377247941) (lf 9003074085041038983332) (lf 3309875)) (node (lf 1925307) (lf 13758931085) (lf 68726792429613) (lf 109961632350236))) (node (node (node (lf 13221798021) (lf 14362894422) (lf 13221798021) (lf 13221798021)) (lf 34638307680279) (lf 1843401) (lf 974935)) (node (lf 1286173) (lf 516151) (lf 8523604059) (lf 140203773386943)) (node (lf 125906229436549) (lf 127007486189767) (lf 9076843046387410583718) (lf 3162443)) (node (lf 15906218125) (lf 16040730831) (lf 110621361574202983892762670) (lf 1597603))) (node (node (node (lf 9740061023700435124228) (lf 125357748158536) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 4228358203) (lf 1810525) (lf 8389615707)) (node (lf 990895282651873420) (lf 4228358193) (lf 53332555735073) (lf 3293443)) (node (lf 127005338443943) (lf 468418346611163144) (lf 7047258153) (lf 3178861)) (node (lf 16040452263) (lf 6510223377) (lf 958547) (lf 16912449571))) (node (node (node (lf 114361021636750) (lf 126458199326806) (lf 114361021636750) (lf 114361021636750)) (lf 1548349) (lf 105180088500219139439820828) (lf 68727329366109)) (node (lf 6509830161) (lf 1728707) (lf 59930162520133) (lf 3195173)) (node (lf 11879653541) (lf 1794243) (lf 893035) (lf 10939924496)) (node (lf 401449) (lf 14698602707) (lf 2007251) (lf 138549740404776)))) (node (node (node (node (lf 1597587) (lf 123157516910646) (lf 1597587) (lf 1597587)) (lf 33538661834789) (lf 531472590289027094) (lf 7852564565)) (node (node (lf 3691175943) (lf 16912449643) (lf 3691175943) (lf 3691175943)) (lf 139100906021021) (lf 1826911) (lf 9445872510601273245884)) (node (lf 55528088969221) (lf 1630279) (lf 61029808136231) (lf 3326269)) (node (lf 4094042157) (lf 1695823) (lf 130307497500845) (lf 125354795368476))) (node (node (node (lf 2617319431) (lf 15302418532) (lf 2617319431) (lf 2617319431)) (lf 531458844581576742) (lf 6241869907) (lf 8523800631)) (node (lf 51131384569883) (lf 1040447) (lf 8523604047) (lf 9445881521099197104318)) (node (lf 1368103) (lf 118211393151111) (lf 7047274597) (lf 3293515)) (node (lf 7449485359) (lf 14966972559) (lf 1076488969238724782) (lf 14228414548))) (node (node (node (lf 112710479126669) (lf 138551887888456) (lf 112710479126669) (lf 112710479126669)) (lf 4228341811) (lf 68725718605909) (lf 8255135803)) (node (lf 4228128795) (lf 34088887386144) (lf 53332622835744) (lf 3211529)) (node (lf 127005875298439) (lf 876621) (lf 860233) (lf 3342701)) (node (lf 1450033) (lf 1008921229322191048) (lf 974931) (lf 98967321215016))) (node (node (node (lf 1812111379) (lf 139652339056726) (lf 1812111379) (lf 1812111379)) (lf 33539064504349) (lf 123709890977949) (lf 563017031415988284)) (node (lf 6509830173) (lf 55530505183301) (lf 4280131071041755430980) (lf 3326245)) (node (lf 483375) (lf 5436448837) (lf 1941739) (lf 13087408144)) (node (lf 1466419) (lf 1744981) (lf 2023635) (lf 13087703092))))) (node (node (node (node (node (lf 155655) (lf 125356405981236) (lf 155655) (lf 155655)) (lf 3691405331) (lf 522464291522641940) (lf 1859795)) (node (node (lf 14161240211) (lf 138553498501216) (lf 14161240211) (lf 14161240211)) (lf 8389107765) (lf 139103322218701) (lf 139105067180221)) (node (lf 417827) (lf 55531042021381) (lf 130307766132901) (lf 3162411)) (node (lf 1417379) (lf 5167947789) (lf 8389501029) (lf 138548129792016))) (node (node (node (lf 4630585349) (lf 138550679928886) (lf 4630585349) (lf 4630585349)) (lf 522450545680990244) (lf 1761493) (lf 16980549813)) (node (lf 1946378259) (lf 851282596235411612) (lf 69825498701911) (lf 572024230804963390)) (node (lf 88255274414894044026257412) (lf 47833655336967) (lf 135805726957799) (lf 3293509)) (node (lf 3984766962290204639244) (lf 7449731143) (lf 8523735143) (lf 11275624488))) (node (node (node (lf 11208351879) (lf 16912449603) (lf 11208351879) (lf 11208351879)) (lf 12282388647) (lf 4501428942933745877018) (lf 17114783959)) (node (lf 51129237020685) (lf 69823216672815) (lf 140202699579599) (lf 17249042656)) (node (lf 56628540153895) (lf 1646665) (lf 7047274569) (lf 3293533)) (node (lf 7449600047) (lf 6510223439) (lf 7315529777) (lf 15301640227))) (node (node (node (lf 113261375774854) (lf 126458065109076) (lf 113261375774854) (lf 113261375774854)) (lf 12685107379) (lf 53332555767837) (lf 17114816731)) (node (lf 4228079639) (lf 1597507) (lf 17248821469) (lf 3178773)) (node (lf 26940786663433) (lf 1695949) (lf 128108608659625) (lf 3252619)) (node (lf 401455) (lf 6107603027) (lf 811091) (lf 116559507521576)))) (node (node (node (node (lf 1204357) (lf 138550545711156) (lf 1204357) (lf 1204357)) (lf 12550840499) (lf 1761367) (lf 1024117)) (node (node (lf 46732801187861) (lf 15772450916) (lf 46732801187861) (lf 46732801187861)) (lf 33538661785629) (lf 121510330736797) (lf 141304224653501)) (node (lf 1466531) (lf 125907840344261) (lf 8707908163813707907236) (lf 3309867)) (node (lf 1532079) (lf 14027432077) (lf 8389500973) (lf 98966515908636))) (node (node (node (lf 4630814725) (lf 14227767363) (lf 4630814725) (lf 4630814725)) (lf 12148170917) (lf 15101239497) (lf 1135041811574325428)) (node (lf 120407060603027) (lf 516155) (lf 8523620447) (lf 141304358887615)) (node (lf 125905424130181) (lf 98530627489893313900199942) (lf 9076870068535266394310) (lf 3227975)) (node (lf 11611185293) (lf 7449731087) (lf 8523735087) (lf 12215148598))) (node (node (node (lf 40134925950983) (lf 116561655005256) (lf 40134925950983) (lf 40134925950983)) (lf 1482921) (lf 14967070875) (lf 16577650871)) (node (lf 103364630364300) (lf 140200551833775) (lf 53332690051153) (lf 3227907)) (node (lf 88858040197222780681601030) (lf 44535120437257) (lf 57731273269289) (lf 3228003)) (node (lf 16040468655) (lf 6510223433) (lf 59380607877168) (lf 1925155))) (node (node (node (lf 114908697059469) (lf 139652204838996) (lf 114908697059469) (lf 114908697059469)) (lf 12550824091) (lf 68725718556749) (lf 68727732019293)) (node (lf 270365) (lf 811075) (lf 106993846205060452603936802) (lf 3326229)) (node (lf 468400752277372936) (lf 1695939) (lf 128108541313192) (lf 3309947)) (node (lf 3288702993) (lf 14430150867) (lf 2023669) (lf 126455112319016)))) (node (node (node (node (lf 1335431) (lf 109963377180726) (lf 1335431) (lf 1335431)) (lf 12550824083) (lf 531476438915366982) (lf 8389566565)) (node (node (lf 3691175955) (lf 15772467302) (lf 3691175955) (lf 3691175955)) (lf 95509714816837451367415836) (lf 8265136760400524181660) (lf 9445872513900345000124)) (node (lf 55528357437477) (lf 125907840311429) (lf 1892455) (lf 3195197)) (node (lf 1053944579064430754) (lf 15906611405) (lf 110016824868412175078228012) (lf 116558702215196))) (node (node (node (lf 107763146522757) (lf 15033172035) (lf 107763146522757) (lf 107763146522757)) (lf 30239992635415) (lf 123159665344712) (lf 974903)) (node (lf 51129505521691) (lf 8523341879) (lf 69825364418639) (lf 9445881521099734106334)) (node (lf 6641602578041397330052) (lf 127008023060679) (lf 9076870068535266164902) (lf 3195211)) (node (lf 1433647) (lf 14966972615) (lf 140203773452495) (lf 13422362659))) (node (node (node (lf 9740205138888510980100) (lf 126457259802696) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 4094124083) (lf 53332555817045) (lf 8389615675)) (node (lf 990895282651873420) (lf 4228358177) (lf 53332622934096) (lf 3326211)) (node (lf 127005875314855) (lf 468418346611146760) (lf 7047258185) (lf 3244397)) (node (lf 12819226767) (lf 101553310987325458780586000) (lf 958515) (lf 16912769148))) (node (node (node (lf 114361021636748) (lf 14362173526) (lf 114361021636748) (lf 114361021636748)) (lf 4094124085) (lf 105181121531399715726917660) (lf 68726792364093)) (node (lf 794657) (lf 1859779) (lf 59930162520101) (lf 3227941)) (node (lf 1044931881915957412) (lf 1925339) (lf 909419) (lf 92368640737296)) (node (lf 3288670225) (lf 14430134419) (lf 2007219) (lf 139649252048936)))) (node (node (node (node (lf 873787397950718084) (lf 125356540198966) (lf 873787397950718084) (lf 873787397950718084)) (lf 33538661834773) (lf 531476438915268630) (lf 7852564533)) (node (node (lf 5838659591) (lf 16913358972) (lf 5838659591) (lf 5838659591)) (lf 103915996946589) (lf 53332690034775) (lf 2089087)) (node (lf 55528894341157) (lf 47834058006599) (lf 4353927054535982596166) (lf 3350935)) (node (lf 7315267629) (lf 5436465223) (lf 139104127393965) (lf 15771861020))) (node (node (node (lf 4764803079) (lf 15436636262) (lf 4764803079) (lf 4764803079)) (lf 531458844581576726) (lf 8255152219) (lf 7986798679)) (node (lf 33537319477269) (lf 4228341815) (lf 140202833862875) (lf 9445881518900173848766)) (node (lf 30239724216359) (lf 127007486173319) (lf 7047274597) (lf 3342667)) (node (lf 4228243495) (lf 16040714383) (lf 1144045712696787118) (lf 14362001443))) (node (node (node (lf 1171471) (lf 139651399532616) (lf 1171471) (lf 1171471)) (lf 8254906427) (lf 51133398294557) (lf 114248139091603012690067514)) (node (lf 6375612443) (lf 4161241136) (lf 53332488618016) (lf 3227913)) (node (lf 6715398561535624495238) (lf 745551) (lf 860201) (lf 3211631)) (node (lf 3288719401) (lf 1008921229322158224) (lf 974899) (lf 100066832859176))) (node (node (node (lf 3422724115) (lf 125359358771296) (lf 3422724115) (lf 3422724115)) (lf 68723570860085) (lf 139103053766869) (lf 563017030879117372)) (node (lf 6509830161) (lf 55531042054213) (lf 4280131071041755430948) (lf 3211559)) (node (lf 876591) (lf 6241787981) (lf 1958123) (lf 109960827043856)) (node (lf 3691421747) (lf 51132995624981) (lf 2023603) (lf 109963242962996))))) (node (node (node (node (node (lf 548883) (lf 126455917625396) (lf 548883) (lf 548883)) (lf 3959840787) (lf 522468140014665748) (lf 1859763)) (node (node (lf 46731190509587) (lf 139653010145376) (lf 46731190509587) (lf 46731190509587)) (lf 4094009373) (lf 123709890863261) (lf 141304224719085)) (node (lf 811043) (lf 97926090784102505085681668) (lf 130307497435301) (lf 3195179)) (node (lf 1532077) (lf 7315628109) (lf 7315693645) (lf 10469269532))) (node (node (node (lf 4630618117) (lf 139650191573046) (lf 4630618117) (lf 4630618117)) (lf 522450545680990228) (lf 15101255881) (lf 16443547861)) (node (lf 3959660571) (lf 1135011022429913260) (lf 6510338135) (lf 572024230268092478)) (node (lf 99517413531813) (lf 56629748359175) (lf 131407277777095) (lf 3342661)) (node (lf 11879686309) (lf 5302181903) (lf 7449927759) (lf 12080021539))) (node (node (node (lf 13355835527) (lf 16913031292) (lf 13355835527) (lf 13355835527)) (lf 1107989974220161190) (lf 14967087323) (lf 17114783927)) (node (lf 51131384569877) (lf 8523341879) (lf 1008928926708973774) (lf 3162371)) (node (lf 56627600613383) (lf 44535120453701) (lf 7047274537) (lf 3342685)) (node (lf 4058562945784431820814) (lf 53331750395977) (lf 60480388137040) (lf 15302156388))) (node (node (node (lf 26940249612297) (lf 14227955796) (lf 26940249612297) (lf 26940249612297)) (lf 12685107355) (lf 68725987057741) (lf 17114816699)) (node (lf 6375858199) (lf 565315) (lf 1153045214564942032) (lf 3227925)) (node (lf 26940786647049) (lf 1679555) (lf 128108608430249) (lf 3187075)) (node (lf 3288703017) (lf 5704933395) (lf 811059) (lf 117659019165736)))) (node (node (node (node (lf 1335429) (lf 139650057355316) (lf 1335429) (lf 1335429)) (lf 12148170899) (lf 52232641470535) (lf 958565)) (node (node (lf 46732801122309) (lf 138553766936676) (lf 46732801122309) (lf 46732801122309)) (lf 68723570810925) (lf 139103053717661) (lf 139104127525053)) (node (lf 1859747) (lf 125908377215173) (lf 9003056068993060733092) (lf 3326251)) (node (lf 1925295) (lf 14832738501) (lf 7315497005) (lf 100066027552796))) (node (node (node (lf 11074117765) (lf 14228676692) (lf 11074117765) (lf 11074117765)) (lf 1098981675319574692) (lf 1843413) (lf 1040503)) (node (lf 120409073885339) (lf 8523341883) (lf 69825364451415) (lf 141304358756543)) (node (lf 125906229502117) (lf 98531217785703672605851654) (lf 9076870068535266394278) (lf 3293511)) (node (lf 15906218149) (lf 4058707078566841466894) (lf 69826438291535) (lf 1597475))) (node (node (node (lf 40134925950981) (lf 117661166649416) (lf 40134925950981) (lf 40134925950981)) (lf 12215287976) (lf 14698569883) (lf 2056315)) (node (lf 120956816408716) (lf 105015844192430) (lf 53332690051105) (lf 3252619)) (node (lf 88859811084653856798556166) (lf 468418346611163204) (lf 860261) (lf 3309923)) (node (lf 12819226791) (lf 53331750363153) (lf 1007733) (lf 1335403))) (node (node (node (lf 96766755192972) (lf 123159664394326) (lf 96766755192972) (lf 96766755192972)) (lf 16845856923) (lf 51132995575837) (lf 68727732019261)) (node (lf 6509830173) (lf 1614019) (lf 15504023779) (lf 3326235)) (node (lf 468400752277356552) (lf 1794255) (lf 128108407095464) (lf 3342715)) (node (lf 401453) (lf 14698586323) (lf 2056437) (lf 11275165736)))) (node (node (node (node (lf 1597575) (lf 116560447045686) (lf 1597575) (lf 1597575)) (lf 6863008549520194945170) (lf 423386199232135190) (lf 8389566549)) (node (node (lf 5838659603) (lf 138553901154406) (lf 5838659603) (lf 5838659603)) (lf 103916399665309) (lf 9298167940976811344028) (lf 9445872513899808129212)) (node (lf 29139809902597) (lf 125908377182341) (lf 61029942616135) (lf 3277117)) (node (lf 1417261) (lf 15906480269) (lf 139104127590605) (lf 117658213859356))) (node (node (node (lf 1105927) (lf 15033983072) (lf 1105927) (lf 1105927)) (lf 34638307581975) (lf 1794139) (lf 8523800679)) (node (lf 33537051025429) (lf 516143) (lf 6376054863) (lf 9445881521099734106302)) (node (lf 8412526040113757855906) (lf 127007083520135) (lf 9076870067985174806694) (lf 3244363)) (node (lf 3288719399) (lf 16040714439) (lf 140203773452463) (lf 13423108168))) (node (node (node (lf 86321394720901) (lf 13422649416) (lf 86321394720901) (lf 86321394720901)) (lf 4094124059) (lf 68725987057755) (lf 8523833435)) (node (lf 120958896808076) (lf 4228259873) (lf 436900847076114464) (lf 3350935)) (node (lf 127004935774343) (lf 15638012103) (lf 7047258153) (lf 3260781)) (node (lf 16040583343) (lf 123709085573265) (lf 1007735) (lf 17046683683))) (node (node (node (lf 1204243) (lf 15772336214) (lf 1204243) (lf 1204243)) (lf 4094124061) (lf 105181121517887267174711324) (lf 563017031416119388)) (node (lf 2214830097) (lf 1613893) (lf 55531981545509) (lf 3260709)) (node (lf 385069) (lf 1053962173398220994) (lf 876643) (lf 98965710602256)) (node (lf 401425) (lf 14698569875) (lf 2056439) (lf 100067638165556)))) (node (node (node (node (lf 1089541) (lf 126456051843126) (lf 1089541) (lf 1089541)) (lf 29140480991253) (lf 14430134471) (lf 7852433461)) (node (node (lf 5838921751) (lf 17046683755) (lf 5838921751) (lf 5838921751)) (lf 139100905971885) (lf 69825498701915) (lf 69826438225983)) (node (lf 55528894275589) (lf 56630151028807) (lf 4353927054535982596134) (lf 3178821)) (node (lf 4094009381) (lf 6376005711) (lf 1067481769849749676) (lf 138548935098396))) (node (node (node (lf 2617434119) (lf 1925187) (lf 2617434119) (lf 2617434119)) (lf 531454995955236886) (lf 6241869851) (lf 7986798647)) (node (lf 51129505521685) (lf 69823216705591) (lf 140202833862871) (lf 9408965512754617893054)) (node (lf 25841275035655) (lf 127008023044231) (lf 57731273498697) (lf 3178833)) (node (lf 3154436111) (lf 1712209) (lf 7449976913) (lf 14362632278))) (node (node (node (lf 3154255887) (lf 117661971955796) (lf 3154255887) (lf 3154255887)) (lf 3959840795) (lf 68725718605853) (lf 17114833147)) (node (lf 4228128791) (lf 4161241120) (lf 15101321437) (lf 3326217)) (node (lf 1384489) (lf 876623) (lf 7047028777) (lf 3285391)) (node (lf 26941189333009) (lf 1008921229187940496) (lf 1007715) (lf 11274838056))) (node (node (node (lf 3422740499) (lf 126458870415456) (lf 3422740499) (lf 3422740499)) (lf 68723570860061) (lf 139103053766813) (lf 4612235521360850026556)) (node (lf 1335331) (lf 46734143692805) (lf 4280113054993776934948) (lf 3227943)) (node (lf 876603) (lf 7315529805) (lf 1925347) (lf 117657408552976)) (node (lf 3959857203) (lf 51132995510293) (lf 2056419) (lf 116560312827956))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb7a32ec5790cb9 0x1052452c0ed0566 0x128c20a48a78646 0x150c40f48a98652) (w 0x22b632886a49157 0x1062457c63b058e 0x178420048b187c6 0x178435248b38cee)) (q (w 0x63405848b58bb6 0x10742ed8416916f 0x1a6c2f78696882f 0x1a5e1918416883b) (w 0x91a34dc4ad115d 0x65416686b703a6 0x22e620e829b0546 0x143628685f10a25))) (q (q (w 0x1ad2289c5a50d45 0x2c22fdc5fb0c02 0x22ee06780d704ce 0x1a9445ec5e30479) (w 0x17742f48418917f 0x230e0fe823c9183 0x197c34848c5813e 0xf8c20148c78c46)) (q (w 0x232e328867a9193 0x1904466c09f0835 0x10c43ff48cf87c6 0x1d7c3ab48d18ffa) (w 0x234e32f86948eaf 0x2356428843110c1 0x2354219842f1099 0x235e2a185ca91ab)))) (q (q (q (w 0x2366428842b10dd 0x10a446dc433109d 0x13fa46cc8d911bb 0xcd429948df8bca) (w 0x238e32886a091c3 0x1a82472c1fd0451 0x23a620a88e78bc2 0x1a4a203c611080d)) (q (w 0x22340ca48eb8cbe 0x49e08481270256 0x23b640a8431102d 0x234a477c2b50d49) (w 0x18bc35148d38d82 0x239630988e491e3 0x8ea479c0230042 0x1a620e1c1c3037e))) (q (q (w 0x88a47ac4530b06 0x1ffa111c22b0baa 0x1a92115c6250c46 0x1d2439d48f78c5e) (w 0x23e60c083630e1a 0xeb61d383ad11d1 0x1c3e0c086d70e1d 0x1a52474c5e709fd)) (q (w 0x1fda47dc2a10c4a 0x1f7247ec7db0496 0x23f647e824d0492 0x23fe3c5824b0f1d) (w 0x24063f7824b1041 0x13fa481c2cb0329 0x160c20e490589d6 0x242632b86a4920f))))) (q (q (q (q (w 0x1012485c66108a1 0x1c340c0490d8bd2 0x243e2d286a88e1b 0x1a42488c48911f5) (w 0x22e645c89138bea 0x2b61fb80ad08a1 0xb7248ac8b50831 0xad411d49178566)) (q (w 0xc3c28749198c76 0x19a6334860a9237 0x5a248ec5e9044d 0xaec170491f8222) (w 0x1ad2491c0f51243 0x1d9436649258cbe 0x24a60048709124f 0x142428781af0b41))) (q (q (w 0xa6414f81949257 0x244938736853f 0xa2c33d492786c6 0x24be18b892a925b) (w 0x1cda498c1fd0449 0x177c27e49338eca 0x18e42528414926b 0x24e62cb8508926f)) (q (w 0x8ea49dc5970a15 0x24fe31d893d83fa 0x250614d82a30329 0x182a36ac6d70da9) (w 0x179427d46d78cca 0x182a4a2c4011287 0xbdc28449478422 0x252e08c81689293)))) (q (q (q (w 0x194433b494d8aa6 0x24fe15a893e929f 0x13fa4a8c6610c15 0x20724a9c1190ab2) (w 0x190446249558b0a 0x255e0f982e0918b 0x5c60e4817102b9 0xb8a0e4c6670329)) (q (w 0x163433c4959850a 0x25762e0867892b7 0x224afc2fd0801 0x19ea366c6cf0d9a) (w 0xfcc33446cf8c2e 0x1ff417e880492c3 0x1b3e14286ce92c7 0x259640e82fd1029))) (q (q (w 0x6524b3c3830ced 0x157c1a9496982a6 0x24a40c0496b879a 0xa142f182269253) (w 0x182a367c6170d9e 0xf341a7496d842a 0x1c26384818092df 0x1afa4b8c5e70475)) (q (w 0x177c27d49738552 0x1cde39b836292eb 0xa7614e82970329 0x10044bbc5e10cf5) (w 0xbf42a8834e92f3 0x25f6301822e92f7 0x85a4bfc1f31299 0x11943c640838106)))))) (q (q (q (q (q (w 0xf341e9877c842f 0x260602b80d68efb 0x1a924c1c5990a15 0x118420049858bc6) (w 0x1b243638008930f 0x1b2623284d88d8f 0x182a0e4c5810391 0xbdc200498987ee)) (q (w 0x190415982409317 0x263e32f86b6931b 0x8e20b8c10b02e1 0x1e3a11cc2410bba) (w 0x7f411f424188ca 0x264e18b850e9323 0x19da4cac5e90835 0x19ea4cbc6150b0a))) (q (q (w 0x1fd24ccc2270bc6 0x182a4cdc7e7094a 0xf6a4cec3f10426 0x267e037807300b6) (w 0x23430f84651191 0x23be31d88ee9343 0x182a4d1c2b31279 0x19e24d2c26f04da)) (q (w 0x1c24d3c58d051e 0x99c15349a980ae 0x57416586be84cf 0xa9e085818d0cce) (w 0x142a4d5c5830b91 0xaec35249ad8b06 0x179c27e49af8972 0x1924d9c2291363)))) (q (q (q (w 0x179428e41d183a2 0x169435049b58836 0x26e62388402936f 0x29e05380a911f1) (w 0x1442054c5b70329 0x186c20249bb85ee 0x26fe275851e937b 0x23e22dec3b70b79)) (q (w 0x14824e0c5af0b62 0x13bc29749c38bca 0x271e2d2851e938b 0x10124e4c4b9115d) (w 0x272e1a283e312c6 0x14024e6c5850cf1 0xc8c29049cf8b0a 0x183446549d189d6))) (q (q (w 0x274e4e1841a9197 0x13fa4eac62f1159 0x168c29649d785ee 0xc8c4e1841493b3) (w 0xf8c30684029387 0x152c42a49db88e2 0x169443249dd8ac2 0x243e317890e93bf)) (q (w 0x26e24f0c3230835 0x18cc45849e38c22 0x1ada4f3c4b913cb 0x27a632185370bfe) (w 0x14da4f5c6430a65 0x1b5400449ed8c92 0x27be02883548dab 0x26ba4f8c3d10b99))))) (q (q (q (q (w 0xb3448149f38c72 0xaa42d186b69207 0x27de2d285c893eb 0xaa44fcc5a30d7d) (w 0x27f601780d693f7 0x1a624ffc4eb0a41 0x19444d74a018c9e 0x18f44e849af8c72)) (q (w 0x276618d89d893a3 0x26e630f808d1371 0x1c82501c2a90d71 0x24ce18483631266) (w 0x1aee35d85f70d79 0x1af642d82fd111d 0x223e01781ad0271 0x223a022c04503a1))) (q (q (w 0x15f42dd41d18212 0xd0e17883428b77 0xfe21a0c2f10681 0xbbc18c43f985e6) (w 0x576085815c8633 0x16822cfc57b0b3d 0x42409c45a18af6 0x4d608481348273)) (q (w 0x20a09bc109026d 0x15f42de408384da 0x16562b9859484db 0x5420a6c1030299) (w 0x40c0a741518206 0x8260828208829f 0xc22185c2e70615 0xba4196430985ce)))) (q (q (q (w 0xcc61748330865b 0x482197c2e9065d 0xb9c18341218202 0x16ce2ba85b2860f) (w 0x48a276c57709d9 0x40409241238202 0x16f6310893a824b 0x260a447c6271235)) (q (w 0x189c4c9491b8c42 0x260e29f89d09277 0x144a453c63d114d 0x18f445445138c6e) (w 0x254e30e89529153 0xeb24c6c09f1319 0x189c49743ad896a 0x264e30b8676925f))) (q (q (w 0x22e24e0c5751381 0x18f44f048b98cbe 0x1b4e369800893a3 0x22365c6cb0011) (w 0x1c140c040098da2 0x1c1638381808da3 0x8220c0c70b0301 0x1c4c10447078e22)) (q (w 0x1c2e39983628413 0xd8a388c73506c5 0x1cec1b147138e72 0xd8e39e83628e67) (w 0x13b239ac74d09d9 0x1d3c27647398ea2 0x13b63a584ec8e77 0x197239ec76b0cb9))))))) (q (q (q (q (q (q (w 0x1db432e474b8ede 0x1ca63b387288cbb 0x1c2a368c7670da1 0x1d9c276470b8ece) (w 0x1bce3b486f289db 0x1b2a38ac7690e29 0x1da438246cb8ed2 0x1c463b487108e0b)) (q (w 0x1b9a36ec7650db9 0x1d9437a46e78eca 0x1bfe3b286fe8deb 0x1cb2390c7650e41) (w 0x1d9439a472d8eca 0x1bde3af86f68e6b 0x22391c75f0e45 0x1d7c0c040098ebe))) (q (q (w 0x1c4e3af87128303 0x1baa370c7490dc1 0x1d2439246eb8e92 0x1cbe3a4872e8e4b) (w 0x1b4a3a2c7490e89 0x1d2439946d38e92 0x1b8e38e86e28e67 0x1bba37dc71d0df5)) (q (w 0x1c7438146ef8e3a 0x1b7e38e86de8e07 0x1c6a376c71d0dd9 0x210c00e471b8e3a) (w 0xdb61b6801c8e3b 0x72179c2f30039 0x1ebc00e42ef85de 0x1d36420801c8e93)))) (q (q (q (w 0x72172c2e50039 0xbd400e42f185e2 0xd9e1b3801c85eb 0x721b9c3730039) (w 0x20ec00e474f8fc2 0x1d7e415801c8ea3 0x723b2c82f0039 0x212c00e4767908e)) (q (w 0x1dae419801c8ed3 0x723b6c8130039 0x20dc00e476f907a 0x1f863fd801c8f5f) (w 0x723bdc77b0039 0x6c1bb401d8f22 0x1e463d983768037 0xdda008c01106ed))) (q (q (w 0x1f443c84017802e 0x1c763e8871c86ef 0x1d22041c10d0105 0x1f3c3a6474981fe) (w 0xb963d882e48e9b 0x1ce217ac10f05e9 0x41c39d4739820e 0x13b608384ec8e77)) (q (w 0x1d3a39ac1070e69 0x1f1c3a8474f8f4a 0x1d7e3db875e8ea3 0x1d9a3b2c7bb0ec9) (w 0x1f643b447678faa 0x1dae3df876a8ed3 0x1dba3b6c7ad0ed9 0x1f0c3d7476f8f96))))) (q (q (q (q (w 0x1ebe3d487e08f23 0x723b9c7730ef5 0x18e41d6401d8f12 0x1dee00988b6875b) (w 0x8a23d9c6471171 0x4644d947d18bce 0x1fee2c185108fc3 0x1402409c2b31189)) (q (w 0x23a4112482b8232 0x1e7a419c119105f 0x24a241bc283050a 0x45c41dc20103fe) (w 0x20ca41ec223044e 0xa0c17148338c3a 0x210e30c89cc9083 0xacc423c09f0479))) (q (q (w 0x22de30a89cc9097 0x22e60aa864b0a65 0x167c474c1b10d29 0x273616388c49367) (w 0xb7a4f0c1fd044d 0x281e1418a058576 0x28263fe8323100d 0x249435c81d7059d)) (q (w 0xc943664a0b8cbe 0x283620c841707d6 0x283e25b84b10e65 0x209a508c5a5100d) (w 0xb82509c2bb0566 0x153c4024a1583ee 0x28662a78890942f 0x214a50dc54f1039)))) (q (q (q (w 0x205250ec54f0ab6 0x1e3250fc81d0aaa 0x1a42510c2850516 0xacc40a49b39366) (w 0x289614588a49447 0x14ba4f8c55b13e1 0x18741124a2782aa 0x210c2f18a298232)) (q (w 0x28ae13982e29087 0x72e0e581d500dd 0x185427e85df0ced 0xf9c1f28926945b) (w 0x28be1e68354924f 0x89a518c3cb09b9 0x51c4944a33921a 0x197c35c4a358282))) (q (q (w 0x28e625684d8946f 0x242251dc2c70479 0xf2c1b14a3d893e 0x161c2e34a3f878a) (w 0x290e0a289be9483 0x23d626e88f50b99 0x1ad2522c4a109b1 0x1a52523c5a30936)) (q (w 0x7cc1714a498c9e 0x15cc2ba85c89497 0x40c0808168949b 0x294622a8362949f) (w 0x1652529c7610b65 0x8f23acc7330eb2 0x11545224a55840a 0x296622a840094af)))))) (q (q (q (q (q (w 0x5a252dc49f09b1 0x191451b4a5d82a2 0x2986229890694bf 0x1472531c5e90479) (w 0x198c34a4a658c62 0xa540c0871694cf 0x1c5e2308a308303 0xb82518c45914b5)) (q (w 0xa1c1714a5b8566 0x29ae0a2852094d3 0x29b616384ad0d51 0x8fa537c5e30475) (w 0x114c2014a718286 0x1a9253ac69914e7 0x161427d4a778582 0x15e433c889a94f3))) (q (q (w 0x12ac26d4a7b8ae6 0x19da53fca3f14fb 0x80c2f54a818af2 0x2a1615b82e09507) (w 0x9fc543c6550cf5 0x2a2e32286be9513 0x2a362d481410a3d 0x2a3e0dc81bb0d45)) (q (w 0x2a4617582e70801 0x2a4e0dc81bb0d51 0x2a5620185e90475 0x6e40db8a6f151d) (w 0xc1c36a872694df 0x13f254bc2e70056 0x179c2904a998aee 0x6e40db82389537)))) (q (q (q (w 0x2a062b98a80953b 0x251254fc19b0d01 0x2a1a550c5910606 0x25d433b4a8784f2) (w 0x2a962c8837b1547 0x26fa553c0410a41 0x13f2554c1bb036e 0x2ab63078aab89d6)) (q (w 0x2a9a557c3a90a39 0x13ac27d4aa7807e 0xe041c385009563 0x8bc30186949567) (w 0x15e42ba86a0956b 0xabc32c88f6956f 0x2aee1c384fa9573 0x14b255ac6251569))) (q (q (w 0x9dc0644abd866a 0x27fe31889fe957f 0x1a82560c5930a01 0x2b0e25484db0742) (w 0x19e254cc5731531 0x17aa562c5930336 0x19e227ac66d09ea 0xcc177497592ea)) (q (w 0x9e415682de958f 0x164c49a8ac49593 0x2b2e014816a958b 0x4400d80170ea1) (w 0x2a7e0ce8a9e959b 0x26fa567c6c50d71 0x4ec0b649bf8c62 0x2b1e0848ac695a3))))) (q (q (q (q (w 0x2b4e1bd837f1289 0x13ea56ac64f0d7d 0x1a8a56bc5730aee 0x4ec1234ad98cb2) (w 0xdec1bf88b295b7 0x2b7e329867a95bb 0x2b860ee81e70e19 0x290a571c2b905c1)) (q (w 0x5c3b54ae58c6a 0x2b9e43b801b0022 0x1a9a574c3e50801 0x1482353c6a90bae) (w 0x13ac2a08a43074a 0x228a354c1450c7e 0x4fc0b64a43895a 0x2b1e00b8ac695d7))) (q (q (w 0x2962496c46b1259 0x18ec3514a5987ca 0x2bbe2d186a695db 0x1722535c63f14d5) (w 0x16142e64af18b66 0x2bd61db86be95e7 0x181621086050a65 0x251257bc4631049)) (q (w 0x2be630d84630b0a 0x19da45fc63b117d 0xa241714afb8ca6 0x22fe15a88be95fb) (w 0x1afa57fc05b01ad 0xe8c26d4b01859e 0x2a12581c3c1069e 0x2a7417041e383c6)))) (q (q (q (w 0xc7c5574a858566 0xbec2c884fa955f 0xf0453e4b058c2a 0xcb6021832c960f) (w 0x18542c883031165 0xac40a4823a8b23 0x52c11f4b098c7e 0xe841ce851c9617)) (q (w 0x2c3e18d834e961b 0x19e2588c1a10241 0xda424b4b13850a 0x3ec36444978932) (w 0x2c562f088a68933 0x1ca58bc2b505bd 0x191c4c7405d80ba 0x25d630a89749633))) (q (q (w 0xbf41a84b1b8b0a 0x2c7e2c1850c963b 0x1faa590c58309f5 0xf3426d4b238a9e) (w 0x169c18f851c964b 0xaec256890e964f 0x2cae04f89e49653 0x2cb63f185490fd9)) (q (w 0x1062597c323069d 0x1c7c1844b318c66 0x150c4fb4b338d8e 0x16b432c88f8966b) (w 0x105435386a5074a 0x2ce632c86a4966f 0x136a59dc4a709a9 0x257a59ec0f5094e)))))))) (q (q (q (q (q (q (q (w 0x18e44564b3f8c36 0x2d062d586a0915b 0x16ac18e83ad075d 0xebe31b89b6875b) (w 0x13fa4dbc61514f1 0xbf42034a7985fa 0x13ac29d84fc9687 0xa2454f82e28a77)) (q (w 0x23c632888f0953f 0x110621c84410805 0x2d1608181050475 0x2d1e0fe86350479) (w 0x2a42421c2851085 0x1a8a5a4c4630c2e 0x7f42f5495d92ba 0x20b417488ce9697))) (q (q (w 0x2d36214842f1062 0xb9c174855b12dd 0xbac17488cc969f 0x2d3440848cd8c6a) (w 0x2d461598b46969b 0x190c2da83330a59 0xbac17489368667 0x2046466881096a7)) (q (w 0x2852466c6491579 0xa0c1134b558566 0x7f45acc08d16af 0x16d429b4b5b8c22) (w 0x141e283840a96bb 0x2d7e311848f0d31 0xb825b0c0f509b1 0x9ac35c4b6383e2)))) (q (q (q (w 0xe442cf426b84de 0xe4607a82e084df 0x19bc27d4b658566 0x2da625288ae96cf) (w 0x2dae0fe8619044d 0x20a245ec6351179 0x20c4414cb4f0856 0x16c45d48119022)) (q (w 0x13bc0ab89ea969f 0x3c45aa49eb866e 0x2db62d288f096ab 0x1682425c6351095) (w 0x13bc2874b6f8366 0x2dce15a82dc96e3 0x28ea4adc28912b5 0xf442e54a3b83fa))) (q (q (w 0x7cc2e54b7583ee 0xb840f987de96ef 0x2dee142822496f3 0x21025bec1110a19) (w 0x3ec16f4b7f81f6 0x2e0e23184009703 0x20d25c2c0f505bd 0x2852408cb4d1022)) (q (w 0x3d426d4b4d81fa 0x2e260f982dc970f 0x160c2e64b8b8552 0x3b41714b8d8d32) (w 0x10a44148834971f 0x2de25c8c6331062 0x105407380e10496 0x204417582e90836))))) (q (q (q (q (w 0x20d421488311722 0x20c420a84a716f3 0x2e4417582e91052 0x1934123482996f2) (w 0x281e0768a0696f3 0x1a625c8c6330829 0x97416e4b9388a6 0x2e5637f815084bb)) (q (w 0x4d25cbc0f505c5 0xa1416f4b99835a 0x4400d87649737 0x24a25cec869002e) (w 0x2c2411f82ab00f2 0xf8c20d4b9f8476 0x2e8e321852c9743 0x14bc29886490681))) (q (q (w 0xe1c21c8362974b 0x251e3258946974f 0x5325d4c0330269 0x2eae28e85210382) (w 0x2c9a5d6c4ef1171 0x23c36a4b278a8a 0x118c4bc4baf8112 0x46414285949763)) (q (w 0x2c664818b189767 0x2ed632088c10479 0x1a440d882630329 0x20ec1134bb78d2a) (w 0x2ee6147867a9077 0xf3e1e780f309b5 0x2eb25ddc59b0a21 0x6843404bad8aca)))) (q (q (q (w 0x7641de85ba977b 0xa3c5de8224977f 0x8fc021841a977b 0xe741974bc18142) (w 0x4040828b7a9787 0x105a5e2c7a70c32 0x10ac3da4bc78636 0x2f2e07682de9793)) (q (w 0x29e25e6c1f3149d 0x2c6253cc1070202 0x16145164bcf8b46 0x27160ac89c497a3) (w 0x1062464c6111191 0x15745e648e791ce 0x2f4e04f823e979b 0x1d225eac1050206))) (q (q (w 0x1d2600880170036 0x2d125ebc12f1235 0x9243d586350566 0x160c139869897b3) (w 0x13742e682e308a6 0xf4e0fb83d301fa 0x1e8a55ec4ef1579 0x126c35d4a4f949e)) (q (w 0x40c4e34bdb8b46 0x129435049c7820e 0xd1c26a4bdd8ca2 0x14bc1db834097bf) (w 0x2f165ec8bc497c3 0x262a5f1cbe11171 0x155453c4be588a6 0x29e65ec87a70c3e)))))) (q (q (q (q (q (w 0x1a9a483c273120d 0x6cc2cf4be78576 0x35c3108be9872e 0x1e8a5f5c695083a) (w 0x1eac5f6cbcd0496 0x195c2f54bd597aa 0x2fc61be847697df 0x2b0c1ce85e1126d)) (q (w 0x2fce32589c49587 0x268a5eac63317a9 0x1f343a44bf58c6a 0x27fe29e89fe8e93) (w 0x271a530c27314c1 0x171a4e3c5430c62 0x23ac2c18599179e 0x18841128273179f))) (q (q (w 0x156c1e68a790f8a 0x18d431787ab0fae 0x4043e680ff020a 0x1f045ec87a70c26) (w 0x1ed421287b90852 0x2fde5ea87bd0856 0x18843e680ff179d 0xce0198318979f)) (q (w 0x107428585090922 0x198c4a34bf98c42 0x14b44e2841f032a 0x160c2cc85c70b46) (w 0x271c3e484ef17f2 0x3fc3268bcf0fae 0x29e43e286210f9a 0x9cc21487c1079a)))) (q (q (q (w 0x8a40468787044a 0x184c21587b50ab6 0x10943dc8101020a 0x2f643d38bd50f7a) (w 0x1a4c2ff8bf881ff 0x2d1416985cd0b06 0x9cc3c380ff0f56 0x4141148225011a)) (q (w 0x29e43e286210202 0x1f041e684250f72 0x10ac3da855b0852 0x184c5fb8bd50f7a) (w 0x293a07fcbd90f4e 0x1f145a2856505a6 0x10ac3dc87b514f2 0x1eac31a8225084a))) (q (q (w 0x1ef4080810517da 0x2f643d3861317aa 0x1d2220fc0ff0a72 0x1ad41ca84c3098a) (w 0x9cc2d1869511d6 0x41408182250a3e 0x1e9c30981070202 0x18c407f853917b2)) (q (w 0x197c5ea87bd0c8a 0x107c3e489c70fae 0x1884215856a820f 0x3fc5ea87bd020e) (w 0x3fe5e287d3083e 0x23d2083cbc50fa5 0x18d449e82d305aa 0x197c3d1824b0f56))))) (q (q (q (q (w 0x1f1431086c3179a 0xf341128a7904e6 0x40408281030ab6 0x3fc5ec87a70c26) (w 0x10a421287b90f82 0x2f240838bd50f7a 0x1cea07fcbd50f7a 0xbb439a410185da)) (q (w 0x41617687388207 0x2dba083c2ed09d9 0x14f44df441f872e 0x1cd62b98ba689db) (w 0x20aa39cc63b14d9 0x14f4556473b8c3a 0x164623685908e93 0x1dea0f1c0f103c5))) (q (q (w 0x187c519477b86de 0x1e8e30b89788f0f 0x25123acc5730eb1 0x185c55047a78c36) (w 0x1ed630d8ad28f57 0x25da3dcc63b14dd 0x18f44da47bd8ba6 0x1f162a789b68f83)) (q (w 0x2eca3e4c6331741 0x19045e047cd833e 0x1f5e30e87e08fa7 0x2b723f0c6151549) (w 0x664562482b8c2e 0x13d633984f4928b 0x239a1d6c4b50759 0x190c56746738c72)))) (q (q (q (w 0xf7c1b283dc91cf 0x14c42fc853487bb 0x14c62a08ae487bf 0x278229ac63917b9) (w 0x11b43d549778c26 0x1ed61be87b492f3 0x20aa3f0c37d0fc1 0x18544a2482b88da)) (q (w 0xeb61e183ac928b 0x10024dac11911c9 0x1344938baf14a2 0xd3c1a883c70782) (w 0xd8a4dbc0ff011e 0x13fa4dfc45508c2 0x271627581190c3a 0x107455a86010a0d))) (q (q (w 0x141e150848f0d2a 0x102a4e3c01b158d 0x107430081af04de 0x123c15088fb156a) (w 0x2774596426f8c46 0x293e29e89c49467 0x20cc59f8a610e75 0x2fa406b4a518aaa)) (q (w 0x89a536c41d14c3 0x2a9c4944a6f8c26 0x8940dc825300f2 0x24f411f81690452) (w 0x3fc0a2863f03fa 0x5a40cd82249253 0x24a60a281fd1252 0x8a253ccaa902d1))))))) (q (q (q (q (q (q (w 0x20440fe89290042 0x150430e816b0462 0x15d408c84eb028a 0x4142f549298a62) (w 0xc8c04c82330daa 0x105420c88ad064a 0x3fc31d82311022 0xf8c30b82fd05fe)) (q (w 0x2a861f186170802 0x2cca552c11f0451 0x1b044924aa981fe 0x2ad60a2823e955b) (w 0x2cfc2028baf137d 0x8ea562c0ff0c3e 0x147a563c25304aa 0x6ec0dc897192e2))) (q (q (w 0x2b4e191851c959f 0x22345664add89d6 0x197c323860a959b 0x17462e887d095cb) (w 0x174c17d858709f5 0xfcc21042fb8bca 0x116c20045d38c8a 0x81411f47d186c6)) (q (w 0x259c2004b2d8132 0x7042d9496788da 0x1b1c37280909667 0x6640924b4581fe) (w 0xd620f803496df 0x2e8625684a710f5 0x2e9e31986351031 0x27c25c82c71229)))) (q (q (q (w 0x24d649a88b6922b 0x3ce07780f30ee1 0x14dc054c57d0151 0x2845a247718c86) (w 0x122434c4bb38132 0x6dc0e085ca9783 0x17842ed8b40978b 0x172c0ce87588bb7)) (q (w 0xa2433d4b418b8e 0xe0c2c488f89793 0x2f3607f84ff09fa 0x2f3e32b84af0d41) (w 0xcba5eac8bd0d45 0x12d447c4bd98e62 0x1a425eec0ff095e 0x13625f6c9b30b32))) (q (q (w 0x29a5fbc4db06fa 0x3fc4e040a781fe 0x20f607f883c9383 0x1b1a51ac0ff1469) (w 0x3fc00446c781fe 0x1b2e07f86ca8013 0x1b52493c0ff124d 0x3fc36646d581fe)) (q (w 0x1b4e07f86d28d9b 0x1c3a386c0ff0e19 0x3fc384470f81fe 0x1b4607f86d08e13) (w 0x2832382c0ff0e09 0x3fc47c4a0d81fe 0x2b8607f8ae091f3 0x2a5a0c0c0ff0301))))) (q (q (q (q (w 0x3fc59b4a9781fe 0x2e7e07f8b9e966f 0x2eba41dc0ff1075 0xf0447c40ff81fe) (w 0x26162ee8984975f 0x2fe63698701029d 0x1d0a5fdc24b1049 0x2fc65f88bfd8e26)) (q (w 0x2af25ffc2bb1709 0x1b4c3864abd8ac6 0x148619385209803 0x1062601c06101d5) (w 0x15942974c05813a 0x1f9a603c4ef02aa 0x1b62604c8710232 0x1b4c37c4c0b8d8e))) (q (q (w 0x532607c123181b 0x172a0a6c7090dfe 0x12943534c11879a 0x1e4239ec5eb0e7a) (w 0x220c00d8011002e 0x305636a83629827 0xb7c17182ab15c1 0xf0418e834e982f)) (q (w 0x524162893c9833 0x307608c82289837 0x35a489c6031225 0x25a20d8c1b30362) (w 0x1d0423949698216 0xa46074c1f8e16 0x171a610c225044e 0x308e2d586a1073e)))) (q (q (q (w 0x155420282210a01 0x1052612c61305fa 0x18bc25a8c27863a 0xc9407f81049853) (w 0x4741124c2b8646 0xcfc2994c2d8c26 0x2d12617c64902ae 0x127439b4c3180f2)) (q (w 0x18e451e4c338946 0x11c40468998986b 0x30de48186be9333 0x30525acc61f16b1) (w 0x118c5b04c3985f2 0x30f60aa85369877 0xdac28480330a15 0x14ba019c57f0af6))) (q (q (w 0x192c6034c3f8276 0x310e23184029883 0x1352622c4a51159 0x156c42c4c47879a) (w 0x312e2ae87f09893 0x289a587c2f7161d 0x15942854a278c96 0x14bc024852c989b)) (q (w 0x31462bf857d189f 0x314e39b872d065d 0x8ea62ac1451305 0x12945504c57828a) (w 0x5140b64aa18ca2 0x315e0fe8c5698b3 0x142262dc4ad1825 0x15fc2bd830f0c4e)))))) (q (q (q (q (q (w 0x317e25684d498bb 0x126c43b8b2b1045 0x1adc35d86450c8e 0x23e2630c57d0b02) (w 0x15a462e4c638b1a 0x319626386be98bb 0x1ada633c6331229 0x1b545ec4c698c86)) (q (w 0x31ae325824697b3 0x31b644e8b5f0f39 0x2ea62858ba90a11 0x31be2bf857b0312) (w 0x17aa638c1fd17a5 0x1afc4504c7387d6 0x31de15d82dc98eb 0x63c44681270a15))) (q (q (w 0x49e2bf857b0326 0x289e2bf857d144d 0x2c9263cc9850475 0x192c61e4c7b81ea) (w 0x30b261ec57f0afa 0x275c2054c2d8502 0x191c159882293af 0xa0c1428c6c98fb)) (q (w 0x31b62bd858104e6 0xf8c2848be50d31 0x31b444e88690c42 0x15ec2c08273050a) (w 0x8842034be58afe 0xd8c04b86d498ff 0x223431481269903 0x320e2098238824f)))) (q (q (q (w 0x32160cf81a309f9 0x1c3a643c1c511f1 0x28d2644c2750502 0x142a645c1ff0402) (w 0xaec4ea4c8d8c4e 0x51454d8918991f 0xaec47b4a9b8c6e 0x324e17e89c49923)) (q (w 0x274a605cc0b00a9 0x1c224e9c32b0142 0x116c33b4c958dea 0x31f435b4c978ca6) (w 0x31f62be85810552 0x31e264cca3502d1 0xad431b8a9b1906 0x3c41714c83828a))) (q (q (w 0x327632386b49937 0x216264fc70f0ec5 0x10a421988770646 0x328e2d488f89943) (w 0x24fa652c6510cf1 0x289c29788230276 0x21a2653c57f0afa 0x161c47c4ca9884a)) (q (w 0xf242e64cab8b12 0x32be13982dc995b 0x1fc2658c45709a9 0x2c4427d4127824e) (w 0x7fc1124b1189fe 0xbf422d8ae89967 0x46c18284fe996b 0x51c19589fe996f))))) (q (q (q (q (w 0x32ee1578ad89973 0x160431282a11781 0x8142f54cbd8af6 0x330622088f8997f) (w 0x1c24661c1430d99 0x331e0a28894998b 0x332632984390ced 0x332e32a827d0cf1)) (q (w 0x1c22666c37f0b29 0x66c47c4ccf8b5a 0x13ac17e87c499a3 0x334e0f782dc8f8b) (w 0x1b0464e4cd58512 0x98264ec57d0b02 0x118426e4cd783fe 0x336e0f288f899b3))) (q (q (w 0x228266ec28104ea 0x18842884cdf895a 0x2252670c57f0af6 0x10c36a4c3d987a) (w 0x339638286fc99c7 0x171a673c37d0b99 0x33a62c5867706fa 0x2252675c3a3069d)) (q (w 0xe7c6754ced8c92 0x3396672814e99d7 0x33be15c82af0e19 0x1fc2657c1f3195d) (w 0x3b417081f3049a 0x1e741248823056a 0x32f64d7889d197a 0x21da4b3c3e312cd)))) (q (q (q (w 0x32f665e8cf18852 0x324c09d8ba51129 0x15f4446856f129a 0x21643f8857f06e2) (w 0x3384006831899e7 0x5a4305811107f2 0x192c29b813b048a 0x33cc3108c6f0ada)) (q (w 0x10cc217834110d2 0xdc41b5857d0b02 0x1fc4405857f06ea 0x192c297400d8496) (w 0x2534649813b112a 0x21a4670888d0ade 0x10cc21788590632 0x1fc42bf836b0afa))) (q (q (w 0x188409b800d0016 0x9cc141879d1782 0x1fc40f982bb05ba 0x15ec2c081890496) (w 0x22744418cbd1016 0x1964289400d881a 0x32f44e6880a826f 0x33c400688231106)) (q (w 0x220c67889af1106 0x6261d28362801b 0x91618d8ca11879 0x318261ec1f302d9) (w 0x63c3608c6f859e 0x32f621788690326 0x1f1444686290065 0x21a442c88950ada))))))))) (q (q (q (q (q (q (q (q (w 0xcc3218b008067 0x63c2be858109c6 0x1f16219842f0326 0x1f140c9818f18dd) (w 0x32f444e842f10d2 0x1f164508249049a 0x1f12580c1451319 0x2e8a3e2c883001a)) (q (w 0x91431088950ade 0x1054348831b1942 0x160464e849b09be 0x18cc2bf857b0afa) (w 0x10bc43483e30866 0x1b0463082cf0d82 0x10bc4348193031e 0x138c5c586be89bf))) (q (q (w 0x2e225c5c57d0b02 0x2e2e4508b8b18fa 0x39c630c0e105bd 0x9143e4841518df) (w 0x22843238b8b0fe2 0x10bc43483e30c66 0x9144098822848b 0x228426f889d050a)) (q (w 0x220c3e2880b001a 0x91612587f0801b 0x33c226fc2851711 0x49a006c883001a) (w 0x3429c854f0aba 0x1f162ae800c824f 0x892441c5430019 0x2645b98c210332)))) (q (q (q (w 0xf8c3e9823d17ca 0x223442c8c5d10d2 0x184c41f854f0ab6 0x18bc093880b03fa) (w 0x22545138823056a 0x14e43e287f11106 0x19246534b8b801a 0x220c44a8b8b10ee)) (q (w 0x3429c87c50fe2 0x21a2093c1271016 0x153c4468c5d119e 0x208c1b8840d0682) (w 0x31443e287f1144e 0x22843218ba30636 0x220c44a857f024e 0x49e00685390afa))) (q (q (w 0x49c43b88cd1891 0x3429c8883112a 0x248a006c57f0afa 0x34450812783e6) (w 0x147a3e2c24d0fe2 0xe8447c48838bbe 0xa045498bf7119b 0x3d459e86a7186a)) (q (w 0x2ae415d8bff1246 0x1294319883f0ae2 0x1f14405800d1142 0x16041548c648f8b) (w 0x191c1ba83710afa 0x3426587c5081a 0x2e2e07a89568f8b 0x2e2c3f84be5801a))))) (q (q (q (q (w 0x1f1612587c5001a 0x137261ac1431689 0x2f1c3b84c4981f6 0x27c460884a978f) (w 0x1b3262ec4a718a3 0x31744114c658142 0x274a3e2c00d0f8a 0x2e1400649d38296)) (q (w 0x5a40fd8ada98fb 0x7cc5cb4c9d844a 0x916122800d172f 0x91441182b318f9) (w 0x24f40b08224848b 0x25aa63ec1fd05ba 0x225432485370636 0x15fc2be813b028a))) (q (q (w 0x25ae3e28877001a 0x66c0ee84630301 0x15c417086c909b2 0xe42364c7f1001a) (w 0x1fc4006896b02ca 0x59612488230566 0x59456380f50d91 0xacc31a8245001a)) (q (w 0x32a440582491046 0x1f1443b842b10b2 0x29d20b2c80b049a 0x15ec2c085f307c2) (w 0x29d61598c568d93 0x46417e85d112a5 0x1f14215887698af 0x14dc09d897e9943)))) (q (q (q (w 0x22542e889b70636 0x46417e8c9312a6 0x20fc2bf85710afa 0x311a4a9c00d0c26) (w 0x1604310869908a6 0x26de00682730af6 0x22346498ced12a5 0x22743e28877136e)) (q (w 0x9146368869050a 0x21624a9c7f102ca 0x101a4a9c9531942 0x6dc47c49b785fe) (w 0x2fdc17084550782 0x20fc2b884d909b6 0xacc49e80f5001a 0x216412588230c6a))) (q (q (w 0xa043e288770856 0x914636886904ea 0x5964a98165001a 0x337a122c1a30b99) (w 0xfd4107860b0c8a 0x21dc006857f0b02 0x33822b8c1650f8a 0x2d0c203888d05ee)) (q (w 0x8f411d803f1862 0x202c41f81fb045a 0xbf446f48698c6a 0x4cc4468b3f11bf) (w 0x7c434822f0222 0x125405984530c22 0x15ec40586250d32 0xdd41fd836b0b02)))))) (q (q (q (q (q (w 0x8ea434c00d0996 0x10840fd833f198e 0x21dc2bf85810c16 0x18d40b2849b0f8a) (w 0x2d146188a5492a7 0x1b24623c40105fe 0x18d4308883f07c2 0x1a6424a80b308a6)) (q (w 0x16042bd880b0c4a 0x132c1ba83fb06d6 0xd242004495801a 0x2a6c11d816b0bd2) (w 0x228444a8111028a 0x17f43228649045e 0x1c7401b849512a6 0x1a64229857110d2))) (q (q (w 0x18442bd85810c4a 0xacc65088590c6a 0x125640587c510ee 0x17b42bdc4ad18e9) (w 0x15f42c08571059e 0x126c0068193031e 0x1345a2457182ca 0x2cfc5a1835107ce)) (q (w 0x1084446831b05fa 0x20fc2f685f30c52 0x59424d87c510ee 0x1443c146c99016) (w 0x35c11d805712d6 0x15fc2c0860b03f6 0x4cc44647838c6a 0x18241f0822f167e)))) (q (q (q (w 0x1e0c324803290d3 0x216400f86c910d2 0x1f1443b82b31942 0xdac1fd83750926) (w 0x125444e84630996 0x1fc440582491046 0x5aa019c0b3001a 0x2234027811b12d6)) (q (w 0xdae40586290d92 0x184441f8c470805 0x51467643758c6a 0x17a41f0823b12a6) (w 0x1c7401b836b06ea 0x18d405985710066 0x21dc1598ca110b2 0x125444e84630f8a))) (q (q (w 0x1fc440582491046 0xa2c5c04033801a 0x125444e80330f3a 0x208c159800d0fe2) (w 0x8ea019c80b0492 0x178c45e8375007e 0xa8444e867b0f7a 0xb7c07d84cf0f3a)) (q (w 0x34308816504e6 0xcc15986351016 0x9244118ca110b2 0xaa42bd40339016) (w 0x59424d857d0b02 0x1f1443b864d001a 0x3f607e8b6286d7 0x93c3f8836b17c9))))) (q (q (q (q (w 0x2a2a019c0330432 0x1f1443b857d0b02 0xdae66f81650936 0x1f1443b80331951) (w 0xb3c1b540338496 0x5940068193031e 0x59662580338066 0x14e451385431129)) (q (w 0x21da0c7c1650066 0x340c7882318ba 0x64e04786cc801b 0x152444a8c2f1749) (w 0x24f409d8ca110b2 0x34159824d1016 0x5940c788230c6a 0x14e42bf83710afa))) (q (q (w 0x454386400d8066 0x10c0b640338e66 0x172a0b2c32f007a 0x33ba0c7c3a9073e) (w 0xdc6171836b850e 0x279420a80411861 0xdd641483e30c66 0x5ba24ac11b02dd)) (q (w 0x2f416e4571805a 0x1b0451b457b85c2 0x96c12a82dc8afb 0x2aec200425b8412) (w 0x1c1c2f5457f8606 0x1f420bfc57902fe 0x17aa2c0c7270612 0x1d0c23a46c9887a)))) (q (q (q (w 0xd7423a47078e26 0x1e0e5e184148e3b 0x2b7a3cec57702fd 0x1cda3e2c61108b6) (w 0x2fdc26c839d08aa 0xf8c31984db082a 0x2cb42ba8c148fa3 0x542298c1450a62)) (q (w 0x1fc60b5816f036e 0x5aa405c3a30e15 0x129c3f448238086 0x21663198bce907f) (w 0x21a609281790411 0x21de34c864f0d41 0x542446c6550cf1 0x2dbc092816d02ee))) (q (q (w 0x95c07448958fe2 0x2b8403082ad05be 0x19742f5406183ba 0x1bf437c889481d3) (w 0x5aa12bc6cb0da6 0x1be40a28c5916de 0x5b232ec6d317b2 0x2aa244ec16b16de)) (q (w 0x1732450c0250692 0xdc4170495383ee 0x88a1b8cab915c2 0x1a9a4b5c1190506) (w 0xd8423a4a278a36 0xa0408e82229537 0x1a9c21e81889577 0x6263698cef11ee))))))) (q (q (q (q (q (q (w 0x96a5d2c15b18d5 0x17ac03f86d303e6 0xa5416e425b89d6 0x5ec0bb81bd179f) (w 0x1540f8816902a2 0x1c0c36f84f70fe2 0x1cac39885eb0e2a 0x96c5ec832f00fe)) (q (w 0x18cc20a80411052 0x5a408a8bce82f7 0x17ac119820315c2 0x2f6438c84eb028a) (w 0x20a40bd80990da6 0x116c31984150082 0x18441ae843d08ba 0xbf418289e507c6))) (q (q (w 0xe044148c8082f7 0x101418280410806 0x2092119c61107c6 0xe745bb425b8492) (w 0x5ec1198715874a 0x27943088403080a 0x5ee1f18633082a 0x240bf853117b1)) (q (w 0xd842bb85eb00fe 0xbf40bd857906be 0x10141c08829060a 0x105402086110806) (w 0x5ee4f283e30c66 0x1cdc37886ff1129 0x7cc0b7417f8e16 0x20a404b8aa88467)))) (q (q (q (w 0x17ac11a889c8a63 0x1bc43818894846b 0xf7a38cc107020a 0xe042984aef95de) (w 0x10f40bf45318082 0x95c03f87190bd6 0x1be421e823482ff 0x1b543698363020a)) (q (w 0xd24191817f0132 0x20a41f18531063a 0x8ca0bfc0410702 0x5fc119c025005a) (w 0x18cc20a89e50c22 0x9e4446417f87c6 0xbfc18e8c14846b 0x100c0bf84048a63))) (q (q (w 0x5ee0bd83e30c22 0x5ec0bfc1f31499 0x62636a818882f7 0x1c66194814111f1) (w 0x209a5e7cb950e11 0xe7459e4be58492 0x311e12c85ea985f 0x24ca2b8c0250ae1)) (q (w 0x11541c088290466 0x11742378c149897 0x845654c6d8116 0x84014816e9597) (w 0x1fc415d8a2698eb 0x7740f387090dfe 0x840148c7502d6 0x1b044884a278082))))) (q (q (q (q (w 0x328632f881b0f1e 0xdd4653c1f318e9 0x5b403580549953 0xadc156815115c2) (w 0xe9c18e832901d6 0x1bf43ce8c6d073a 0x1b2c36980090db6 0x22c05f80c50172)) (q (w 0x1e441486111952 0xf8c31984150082 0x15dc2f540b993ca 0x2cac05c40c58af2) (w 0x32a610c83a782f6 0x32f61ce83a50b8d 0x1e741b8c0ed06e1 0x10400486d30432))) (q (q (w 0x2cac4148633082a 0x10040158c3100f2 0x105402088291952 0x8640bd89e507c6) (w 0x1c22654c6110c66 0xa0411141df83be 0xb4c4c24cc78226 0xb4114822302de)) (q (w 0x7043844cdf804a 0x1a9c110828102d2 0x1b4c57082bb05ba 0x20a404780890d9a) (w 0xe0466f818899c3 0x6263088405198e 0x289c61886d306e1 0x2ae403c80411052)))) (q (q (q (w 0x32a40bd88091656 0x27941f18633082a 0x44c0cd822286e3 0x29de32c8a76944f) (w 0x289e5138a930e11 0x1a941d2865706c5 0x32144504ca98d4e 0x8a4111816f0bce)) (q (w 0x32a416487090226 0x5ba450ca77144e 0xe044504a27833a 0x1b343088403080a) (w 0x18cc20a80410daa 0x2adc41489e507c6 0xe9438348a18c66 0x337e47b86a70cae))) (q (q (w 0x22864f280971141 0x100c45080030311 0x105402088290c22 0x18cc55b89e507c6) (w 0x2adc55c8ce08313 0xf8c31984150082 0x2fba0c4c18913ca 0xbf417c85311856)) (q (w 0xdc2450c08907c6 0xbf412b41898312 0x16b435342578056 0xd2419187f086e3) (w 0x33860358c0a97df 0x2ce2528c2fd14a1 0x1bfc3f84b39857e 0x33b60b587090e32)))))) (q (q (q (q (q (w 0x32a41ce80df09b5 0x196412986a499e3 0x118467889be99e7 0xdec6544cf1956e) (w 0xadc16e4cf581be 0x86c3848ae119ef 0x40421e85eb03fe 0x1b4c55483230a62)) (q (w 0xf8c08b81190d9a 0x86e02083811052 0x78c5f78c0b02dd 0x1b4c38486fd15c2) (w 0x10441486cd0d96 0xd7421f8c0299f3 0xb4c16c8ced0dc2 0x5bc0db8ae103e2))) (q (q (w 0x7fc67c802502d6 0x331c10d82290446 0x86e02083811052 0x10543088403080a) (w 0xd764f283e30c66 0x1c2c391831d0611 0xe0423a87410e86 0x300e39981008dc3)) (q (w 0x41a676c31d0646 0xc24499871f0652 0x1b8433885eb19da 0x1ccc07446e18702) (w 0xd72074c31d19da 0x5ec0bf89e5012e 0x302c07882da86bb 0x2b84384816d056e)))) (q (q (q (w 0x33ee41486d30d9a 0x146467d82ad04c1 0x10fc2f58c2b0202 0x22436983e3087a) (w 0x44c08c808f1052 0x33ea67ec221043e 0x1d2a67dc829146a 0x8942f58275087a)) (q (w 0x2a6e1ad8a9a99ff 0x1c22680c647048d 0x1652681c1eb03c2 0x116c39b4d05870e) (w 0x7a40ef4d0788da 0x2b840d28cfa83bf 0x20a436981ff043a 0x6dc605816a834b))) (q (q (w 0x20a4366870903be 0x7a613e8cb283bf 0x32ce15682b70e11 0x17c0df8c0b02d9) (w 0x9dc05b870901d6 0x1b3465980ed05b6 0xd2412b405f9052 0x9fc33f40b78646)) (q (w 0x59c1aa42578caa 0x32cc23a82dd06fa 0x234089822119fa 0xffc41480ff0e8e) (w 0xb7415b815084ff 0x7fc10e8ae102d2 0xf8c13f8cff05b7 0x30ac191882901fe))))) (q (q (q (q (w 0x20a407f87471536 0xd6438e427f811a 0x17ac10e82e28e3b 0x5a4605851901e2) (w 0x335a67dc82902de 0x79c5708cb304ea 0x1b3421e843f19f6 0x326221fc8290da6)) (q (w 0x894140827515c2 0x11d41c48387034a 0x2f6454d86d3087e 0x2e221c4c8290e3a) (w 0x10fe08982211966 0xf8c54d827f0712 0x1b3404686330c22 0x1bf407f87470da6))) (q (q (w 0x1e4020808f0d96 0x1c541b1427f9052 0xa143e2846d14f6 0x3fc308827f0cd6) (w 0x25fa13fc8290082 0xe24384834b178a 0x1fc4142828104ea 0x46456b89c51066)) (q (w 0x18441f183ff04fe 0x1d1c366808d0c66 0x23c36586fd01fe 0x9fe41480790082) (w 0x32cc32d8ae105b9 0x88406285eb0a62 0xbe45f78113043e 0x1b4c36683e31856)))) (q (q (q (w 0xe2604786cb0dfa 0x20a403c86cd087d 0xa0413a8cf8887f 0x10fc0d282250cb7) (w 0xd6c1c1838517b2 0x23c1c48aa906b2 0x696020882900f2 0x7fc16d8ae119f5)) (q (w 0x2a6432d82250bc6 0x10040d28119167e 0x18cc30883e304fe 0x23c36586fd0da6) (w 0x69641480790082 0x9fe0de81bf01d5 0x98216dcce102d9 0x5a21adc0df01b2))) (q (q (w 0xe264148a3503be 0x10541ae81890349 0x6264f283e30c66 0x2dc05cc0b90801) (w 0x69641483e30c22 0x2b8421fc27705bd 0x1b4c366805f1966 0x29a202fc0ed1052)) (q (w 0x1e7402f865b83ce 0x20a41ba800901da 0x184420a804100f2 0x264f283e30c66) (w 0x694004802b0171 0x1054020835d00f2 0x27941f186330c22 0x20a416d40098312)))))))) (q (q (q (q (q (q (q (w 0xd8c381815080bf 0x1b2205cc31d0646 0x4641c085310202 0x3144728403080a) (w 0x184431983e303fa 0x4f438441898646 0xe0455441a582d2 0x1d2a16dc403080a)) (q (w 0x14421aec43d04b2 0x239221ec6210d1e 0xb6a364c08f022e 0xf8c30889b50312) (w 0x1a020c4c6c90da6 0x178c33b47038706 0x223cec23b0e2b 0xd1c59e40099656))) (q (q (w 0x26fa4dac3e3082a 0x100420280ff02fe 0x1044148611136a 0x18cc20a831d13ca) (w 0x311c11349b587c6 0x33b4298820101d2 0x26fc07f840507c6 0xc741f1845508c2)) (q (w 0xb54083873c81d3 0x136c38f872304ea 0xe741d28309044e 0x312c00182011152) (w 0x18cc20a86110436 0x118422a89e507c6 0x2640c4421b87fe 0x5fc10d41898082)))) (q (q (q (w 0x10544f288290312 0xffc4da83e30c66 0x1b3407a87d08313 0x1044148079011e) (w 0x86e1f18633082a 0x87c67d472393ca 0x15e41af80c517b2 0x10441486110e46)) (q (w 0x1e41f18633082a 0x26d40f9808f13ca 0x18441f18189080a 0x2aa41bd84d48313) (w 0x100c2008079011e 0x10441486110312 0x27941f18633082a 0x16020c4c009136a))) (q (q (w 0x23c07f839d06f6 0x100c2008a8109aa 0x1044da818908c6 0x18cc30889e5082a) (w 0x626004882907c6 0xdec26b435f874e 0x20a405b8aa901de 0x2de020802b00f2)) (q (w 0x197426b80f91815 0x20a4554835906f6 0x1041ba80b717be 0x1e420084150056) (w 0xf8c319861113ca 0xd7c0c4817b0012 0x252c5e18bc4816f 0xe2438681df0e62))))) (q (q (q (q (w 0x8040ff86d50da6 0x88c18282fd0346 0x20a420287d70452 0x1c8c30881191532) (w 0x18cc20a89e50082 0xf8c00481191532 0xe9c07cc0b70c22 0xc1424c83748313)) (q (w 0x2430881890802 0xf8c07c817b016e 0xbe419285308013 0x106c04e80fe816f) (w 0xf8c17c80b706c6 0x3e625b84b10112 0x27420d803d1045 0x12c41b180ff02f7))) (q (q (w 0xc0c0c4c3e3096e 0x210407182dc86bf 0x173426687070506 0x110466383810eb2) (w 0x5fc3088403080a 0x17321bac1f3031e 0x135e1bd83a78706 0x23c0c780f91266)) (q (w 0xe1c67345818962 0x1604200865d8e0e 0x2340c783e30962 0xbe0178b988b03) (w 0x19760c784390cb9 0xe9e51f83a706c5 0x13442e683830eb1 0x5ec089822105c6)))) (q (q (q (w 0x63c0bf83a701fe 0x18cc1f1837503e6 0x8840bd4723893a 0x26fc26780ff05c6) (w 0x5fc30887230802 0xf8c1ba81f3031e 0x5fc1ba85810c66 0xf8c319861103e6)) (q (w 0x106a1bac0091052 0x1341a94581813a 0x1cf610086d48e47 0x1f5c11483050e6a) (w 0x12dc08c8403080a 0xd7a411c82907c6 0x20a430888231532 0x18cc1f1811902f6))) (q (q (w 0x10e4619847486bf 0x1d1c1af84011566 0x23c04480ff0d9a 0x2a640bd8823011a) (w 0x18cc30883750232 0xd7e004882907c6 0x106a1bac0990101 0x5145ec48a98132)) (q (w 0x12dc07c841b047e 0x2240fe83e3013e 0x7740c78362936b 0x45c663883d0daa) (w 0x20f611382010446 0x23e40268ae115d5 0x2dda4e2c9330e66 0x20f44e2839f0752)))))) (q (q (q (q (q (w 0x89c53d811703fe 0x19ac1428cc70446 0x271625b8362907b 0xc24291816306a5) (w 0x20f2534c727020a 0x100c202844108da 0x20f61f188290c22 0x19fc2b983830311)) (q (w 0x87c10e85e307fe 0x20a40c44a9b9052 0x100453d8ab388da 0x184410f821d1536) (w 0x20f41f1866b0c66 0x31441480f8843b 0x8843404a7b87c6 0x6fc070806a9537))) (q (q (w 0xcbc0b480550836 0x1c341c481df0fe2 0x2a6c112827d051e 0x1b1c36c86d30c66) (w 0xe1441486cb0dfa 0xc241ac837b0706 0x3fc393873114f6 0x314044808f1052)) (q (w 0x184431983e3043a 0x24ca035c83d07fe 0x340a0dfc08f01f2 0x1c8408385eb0caa) (w 0x5b429183090e3e 0x106c01c803f06a6 0x6fc1d1839f0752 0xf8c062808f1052)))) (q (q (q (w 0x5ec11087c50e06 0xf8c10e83ff00d6 0xd7c41e86110c66 0x3fc4e2406b8012) (w 0x1341a841079052 0x38c1714359864a 0x8841c2c1f305ba 0x31403584011566)) (q (w 0x18cc308883d043a 0x1ae1f1835f0012 0x2a640bd81891045 0x1844035811912f2) (w 0x2441483e30c66 0x1b54534406b86be 0x320404c839f0752 0x19c437085eb0836))) (q (q (w 0x1104113846308da 0x26e4201840511ca 0x184431980c50d92 0x6261f181fd0fa6) (w 0x31410ec4b71a0d 0x22436686110c66 0xf8c0fe87d30312 0x10021c4c6c91052)) (q (w 0x20a40c48389136a 0x314364835f0012 0x7f43e986110c66 0x24f20c4c06b07c6) (w 0x1c3409e894b0372 0x22413e828f0da6 0x62408c88e5044a 0x7f436480c50fa6))))) (q (q (q (q (w 0x18cc308835f00d6 0x2252035c82907c6 0x62620d89d10692 0xd2618486d500fe) (w 0x1d0c23a80ed0191 0x95425388290e26 0xc013820904be 0x1be4380871f0692)) (q (w 0x18cc399870b06c6 0x10141c084411052 0x12dc1f186110806 0x82637c88688193) (w 0xc241d1839f0e45 0x5ec10487250e66 0xe0406480050002 0x184420184050882))) (q (q (w 0x2441483e30c66 0x202064c17f00d6 0x2afa040c0a5012e 0x5040f38ae1014e) (w 0x9c3f8816b02de 0x20436a802d004a 0xd8c383870101da 0x20a425b83810e66)) (q (w 0x2061b582e0804f 0x18cc06480c5004d 0x100c20280090882 0x1602013c3e30c22) (w 0x449980a5864a 0xc2439286f8814f 0xe401f8353113a 0x41d1839f0836)))) (q (q (q (w 0x227401f841a82d7 0x24cc37c8325009a 0x5ae000816b0e66 0x11042018381004e) (w 0x184406480c5080a 0xf8c414800900d6 0x9e00484a70c66 0x2dbc20d832b02c9)) (q (w 0x31b40bd8359013a 0x1be439580870116 0xf8c39987110e0e 0x11bc32e40c987fe) (w 0x12dc0bf81f30192 0x32631988290872 0x3052104c25b1019 0x97e25884b702d6))) (q (q (w 0x1e437c87010311 0x97c507816b1266 0x62625884b70056 0x5fc184c1f309ae) (w 0x32420088290c66 0x31b2064c61107c6 0x324004432b810e 0x24253802700d6)) (q (w 0x8142988c52804f 0x2634425841b028a 0x3261f1809f096e 0x2dcc060c0c105c1) (w 0x50c0bf80c886bf 0xe042208633131a 0xf8c3088403080a 0x190c2db8aac86d7))))))) (q (q (q (q (q (q (w 0x135e04c8a548713 0x2d12298c82906d5 0x20a40f98c750af6 0xacc4c684d70286) (w 0x4d2298c5310c66 0x7cc2e645818b32 0x1ac29880268e07 0x340ca40278012)) (q (w 0x14c600687b2832b 0x2502388c00d125d 0x3414e4713801a 0x1c8e006892a853b) (w 0xa7a3d9c00d1205 0x34008429f801a 0x5e00680168023 0x2eda00dc00d0035))) (q (q (w 0x3458c4823801a 0x21a600689c6907b 0x25a244ac00d186d 0x6ec2d9400d801a) (w 0x24ae0cf8a5c9207 0x22497c1a10249 0x9244104933894e 0xe444e49419012)) (q (w 0x1bdc1d1841b007e 0x250437286e90e16 0x20a400280010122 0x1bde32a8a828dd3) (w 0x1eba44ec4631191 0xe0c0c449698022 0xa2c4a084010d02 0x18cc30883e308e2)))) (q (q (q (w 0x626414806b0012 0xc224dac2491035 0x20a403580090c66 0xc2630883e30802) (w 0x17ac0b485190201 0xa243388ae1024a 0x1ccc37a838504f2 0x1f420d83a31a0e)) (q (w 0x18441f18b451862 0x10e4414806b0c66 0x329c080c46d0012 0xc2421c846d0dd2) (w 0x1ac004863307c6 0x62603589410312 0x135c61a4309944a 0x100401582b3131a))) (q (q (w 0x1ac319861107c6 0x19c618481891052 0x62408081431319 0x5fc65386710612) (w 0xd24370841a8203 0x1be438080970e42 0x283c12f873706c6 0x18cc414816b096e)) (q (w 0x1104202806b070a 0x11b44ed889d0012 0xf8c30881010806 0x404119840482d7) (w 0x25040b583e30c22 0xac4386416b80d6 0x4041b5816a8313 0x9e01380091052))))) (q (q (q (q (w 0x4060b680390835 0x5ae38c8a7911f1 0x314a119c71914f1 0x30c420d83a302d6) (w 0x195427c859302f6 0x243e2867b0d02 0x2cfc4bc882900d6 0xf8c3198401060a)) (q (w 0x2d120b5c0270c22 0x13cc0bd85eb00fa 0x20a42218cc909f2 0x5b41a585cc84bf) (w 0x32dc27587f08613 0x24400080210052 0x81c119870c8693 0x13f433685930bd6))) (q (q (w 0x1540b6420789d6 0x23e436e8ae103c6 0x314c38c87370e66 0x1e420d83a30467) (w 0x4021b5c829000a 0x1b4457083a3027e 0x2d1437286eb0e16 0x97c1b588290122)) (q (w 0x2a1c0b583050512 0xf8c4648b3f0802 0x1ac00486330c22 0x8ca080c02712f2) (w 0x45427c82351052 0x25c20d8c53040e 0x1421c88290e66 0x18cc30883e3096e)))) (q (q (q (w 0xc1408089790012 0x2b8209fc02705fa 0x106c27c8165046a 0x1b3404e8cb902f6) (w 0x18cc39b87330e5a 0xc1417e813f096e 0x25e4414861107c6 0x240808439004e)) (q (w 0x81c27a84fa827f 0x6f405c416b89d6 0x98205cc16905ba 0x2e40308ae101c6) (w 0x1fc4336867500a2 0x1cdc37f87330a02 0xe8c62983630dc6 0x58c18440618872))) (q (q (w 0x5b459985c88173 0x25d413c8ae10172 0x5ac629806109ea 0x106c1d187330ec2) (w 0x1403c807d00f6 0xd22030c4390c66 0x18410e86e70dfe 0x18441f1813f080a)) (q (w 0x9c4bc882900d6 0x2425c80090202 0x5a40de870880c3 0x5ec0ef86cd0af6) (w 0x21c04584f90b26 0x276c59f84010d02 0x184238828b1512 0x20a4319861107c6)))))) (q (q (q (q (q (w 0x1860358941004e 0x23e203dc4b118a5 0x45456040b9857a 0xe8c62982fd0172) (w 0x135c20d813d028a 0xf8c0028099165a 0x25e441486330c22 0x2421c802700c2)) (q (w 0x18cc05c884682c7 0x9c03089791052 0x2d14565813d096e 0x13fc0bd85930bce) (w 0x20a403586330a02 0x4040b180090872 0x1841f1813f080a 0x1b920b5c611004e))) (q (q (w 0x2ecc048841b1016 0x4fc202816b0052 0xf8c080843902c6 0x1ac00486330c22) (w 0x9c03089791052 0x4fe0ef81a48203 0x1b3427985930dee 0x1b3409f41639052)) (q (w 0xa4c33f413f9052 0x95c27e813f0bbe 0x4fe319817b02c6 0x25e427c8cc90e6d) (w 0x4fc41486cd0012 0x10044f180870116 0x18440808471167e 0x58e030802707c6)))) (q (q (q (w 0x5ae30884710d01 0x30c02f81b90f39 0xe7c1d5816b017a 0x1b34384813d02c6) (w 0x1bdc08a80091052 0x4fc27c863309ee 0x2cfc4f180870116 0x40423883e30802)) (q (w 0x17e308802700c2 0x13e402f87150fa5 0x1004043808b027e 0x40423889e3167e) (w 0x9c030861107c6 0x1862f3884a80bf 0x1ea02fc17f00bd 0x2cb420d81450746))) (q (q (w 0x18cc1f180050132 0x12c439b40059052 0x1ee1818829096e 0x5940dc84b10171) (w 0x106c11c81150746 0x2840a1817b1972 0x18cc03d872d0d9a 0xc0c4148305000a)) (q (w 0xf8c3088b3f0802 0xcac2024005804e 0xe5c0d8859e80f7 0x822061c0d70d32) (w 0x1db2080c05f00d6 0x59209fc0110036 0x32e404e841b03e6 0x18cc65080870d9a))))) (q (q (q (q (w 0xc1459f84031266 0xc0c25b87370e5a 0x9c30883e30802 0x92441480090962) (w 0x1ff2080c10117ca 0x1ac08088030866 0x9c1f18b3f1266 0x96a080c0090972)) (q (w 0x10cc4b2416380be 0x190c40f84eb09f6 0x1a4414c85831416 0x209c360865f11a6) (w 0x114c278849b0c22 0x58c4da82490c4a 0x244998101004e 0x168c3da8b7682c7))) (q (q (w 0xd6419589ca82cb 0x1c1c21987fd12c6 0x191c25b8aad02ca 0x200c40687f7101e) (w 0x20a4035861102c6 0x17c01384f10936 0x2408084391266 0x30606082dc80d7)) (q (w 0x1ae00484b900d5 0xf8c38380610afd 0x17c01388290c22 0x2421c806b1266) (w 0x197c31280c2804f 0x14004405f8542 0x324202400580d6 0x135c0a1846f18da)))) (q (q (q (w 0x12dc159898d004e 0x20a4319861107c6 0x24002843900d6 0x7f43e9400582fe) (w 0x2172013c0ff0013 0x5c4b44061967e 0x6c3a7406b8036 0x197c5f540c38022)) (q (w 0x9e1f180268193 0x48a080caa71755 0xa14340416389f2 0x5ae3fb882502cb) (w 0x2420d2c5e30449 0xacc51286ed09ae 0x8e20efc63306c6 0x1b9402186d10562))) (q (q (w 0x412048c091168a 0xac427985190e1e 0x1f426b8b2d0bd6 0xa2c5d9841b0122) (w 0x110c66487c51792 0x106a048c4b703be 0x27c4c684d719c6 0x12c40efc3630566)) (q (w 0x178c4254207896e 0x23f2104c61112ce 0x86440880050122 0x23241f184010056) (w 0x8763088633150e 0x0 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,57180443811881),(4,391858251249393671),(6,1040433780048076967),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(19,123615875171906914477318165),(23,98967322140813),(25,17614319690372888063741565640026431525),(26,1135037411379937413),(34,13825794191),(46,114361021636623),(47,9408979013656687059101),(48,76774168810667520975085650),(53,981897982156111924),(61,19275956104581807240535029031027056646),(64,122106193731487367698841629),(65,100067639189659),(72,51427943711483152101309425345339367085256531247137628910222745604),(82,531472590289051655),(83,160630891486090920759429394964380205465607),(84,9408915964908889538722),(86,9224371956933029240979),(91,2150158273491421285300415744196626),(92,2150158270771006118244576951386156),(96,51131451834397),(97,8043708269822064246824),(98,531488534885449778),(100,9445881522747256307869),(116,772470551192227011810342507170034688536692214218575224838),(121,85771571437601),(124,19608263108480400939470256204157460501),(126,53330475032593),(127,15089819494550180372486),(128,5963320608758734235036160794886167),(129,218259904036963),(130,224307217989731),(131,2150170653798582344836374688079878),(144,10773132750418941878276),(145,10773348923201055662084),(146,10773348927599370608644),(147,8523620393),(154,810742502202318980),(155,69825901084731),(156,1026915284316102788),(159,8043708269823003770934),(166,262460819745340580137078677510),(167,10847144907794660253702),(168,10847144912193109417990),(174,819750800968704134),(177,88255606532848564664836100),(178,563013732344234037),(181,76169042061276180132888630),(184,100067437764742),(189,35667148993257142550298631),(191,7181500457),(192,307041168527758110209454997532),(196,14905446627756328017964),(199,57180980633648),(201,119989023840511190087385094),(202,102266259734690),(210,554006529867948068),(216,130306893258909),(223,10779756650939664321236299883729308835633409990677),(225,531454995955310607),(228,1148555905367113890),(229,105015105691788),(232,125355601207437),(239,19608263096101000435958510859336474628),(241,385041),(244,563013729055580196),(259,2393586805234423929297277943209988),(260,562997787882004535),(267,6641530481409864146996),(269,262472608248006018793879035925),(270,30243608329762147253823861351332356172),(273,32988905898004),(277,139104663273524),(282,68727262249019),(284,34088551759894),(288,6715317457704702353462),(290,468418345805676589),(301,138550612820022),(302,67623992123440),(307,1135011022027194523),(309,9445881518899099820187),(310,139654017376430),(311,9445872501803636400285),(319,423364206113587226),(334,851279847053607069),(335,1139514621721690274),(339,631423777755100320911433457798),(365,19275834390316237638592738916032364548),(370,80273342496835),(375,887298196832829572),(376,896305396087570564),(377,950348591616016516),(378,124804368744580),(381,468429892154400841),(387,11953868503918762827780),(389,11953940565911115702276),(396,954875284611965060),(405,262471398990104467994314973190),(406,12027664488512367419431),(407,12027736546106405347334),(408,12027736550504854511622),(409,9408884439714182586569),(416,963883583378350214),(417,1035941177416278150),(428,3837314620635906121735),(429,4501275802401721557015),(430,15053110685878018875453),(431,4685891863576123408413),(433,15053020595190753755202),(435,923326993851793540),(438,932334193106534532),(440,69825297104943),(441,986377388634980484),(442,26297162090371741957390355),(443,119860593524899),(452,9408979015306290380975),(456,6510067760),(467,8275485593013860417286267382284336),(470,69824827482185),(471,69827176489054),(487,53332622778385),(489,9335178535351274446865),(494,123159329702032),(495,1071984270166769830),(508,981902380739747986),(515,50583239688212),(523,51682885550102),(526,1153060608667254972),(527,16913375373),(542,76473007717346079250292900),(543,34088820146205),(544,522469789684899860),(586,3837377657284981751813),(587,1135030266232471708),(588,53332622876701),(619,531472588946726931),(623,68723637919785),(630,60480052568102),(643,77380587606841781669765277),(646,1062977070777794724),(649,69827176489022),(656,35667149065323534828748807),(664,633902378470230605125892980893),(666,572025879535558743),(669,522476937315917860),(696,468412297619251205),(701,34088081924117),(702,9408979023552627589310),(703,35062686146509021792321613),(704,76473302878739515617616004),(712,68726255427661),(714,13429788191944442740780),(719,130307430383788),(720,138554371571884),(729,13503584176538181550126),(733,131407076245678),(734,9335097462319832735908),(744,54429382639636),(745,1148539965468762310),(749,69825297277007),(765,1153061708313116883),(770,74357498236003469619675302),(813,24741763350557),(814,2515281265576749145923344870539292),(820,74357940935341590908985522),(825,572017632124526614),(843,463922444504735766),(845,69827377766455),(851,69826371108926),(852,463926292258414633),(861,1153061708313116862),(862,9298185943824139460677),(867,1751936540138848260),(868,382836208453361669),(869,1769950938648330244),(870,1787965337157812228),(871,563000536660877332),(872,1751958533056086060),(873,1823994134176776196),(874,1842008532686258180),(875,77078097897519443577815218),(879,3350793),(887,3350811),(889,3219749),(890,3252517),(893,3350821),(895,3252519),(897,59380607877161),(898,1769972931565568044),(899,2515281263158786803703400460992540),(900,1783483730447679532),(901,14352044320389790793794),(902,1819512527466643500),(903,1842030525603495980),(904,76170886956420413016080517),(905,1139514621251829917),(906,563013732344234035),(907,53332018831392),(909,3350845),(910,12839492374438441771036),(912,3252549),(913,76171329691790631067287748),(914,3318085),(916,3187015),(918,3252551),(919,3318087),(921,14942340130748496445506),(922,15053034108739421585474),(923,14610298737421724516418),(924,69826371133495),(925,3984965149812410720297),(926,15089733919010300411908),(930,3318109),(932,59380540940324),(933,15053110685878018850874),(934,80273342496875),(935,756685010740740136),(936,1026900988382969956),(939,3285357),(940,307042076661112988414421516332),(943,900800198816596040),(946,954843394345042004),(947,1134987379439861884),(948,1143994578694602878),(949,963850593599782998),(950,819735405523927094),(951,1035908187637710950),(952,631419243840446821342454792354),(953,657604719426961424),(957,113811198795911),(958,109960827248721),(961,6612357715470792687868834457649158),(963,382843355748802580),(968,1008886589873487968),(977,563000536661000252),(979,3984965149814021595204),(981,4612154448320146350157),(983,810728206269186100),(985,1148522920622260386),(988,69822679752751),(990,68725651431484),(992,4058752127208035762198),(994,68725584339004),(996,47834460635158),(998,110016271317446433922424869),(1000,980480551227332701892322541600),(1001,391858251249369095),(1003,3984965149811403989012),(1008,563007134804615245),(1021,9003042556542897651821),(1032,1491011),(1033,5838921781),(1041,633901773896676362166604251298),(1044,67),(1045,68725181653069),(1047,35062686146492527439945764),(1049,3837377668281373466665),(1051,138548934582325),(1053,19275956037725488262696618093675855876),(1054,77380661434355418943291554),(1055,1008898681883779112),(1056,29140279623709),(1057,68726255165481),(1061,5838921778),(1068,69826371084375),(1076,981897982156251301),(1083,5132053815797784654234915712122974),(1089,4538430527368699109414),(1094,563013732343971899),(1095,8560320698775009566884),(1098,631424986976139917556459077794),(1102,563003285574426644),(1104,95043462333967462457727414593742225031099345015054342),(1106,4026982429),(1107,463922444504809545),(1108,4353823459647710224403),(1109,126456051867702),(1110,572025878461734974),(1111,69827377741879),(1112,531476438915391510),(1113,4612208495363965493316),(1114,69825297276990),(1115,68727664844860),(1116,8560329705973257527465),(1117,990911775326224524),(1118,67624126308374),(1119,69825297047574),(1120,51682885394454),(1121,531458844581601302),(1122,47832917008437),(1123,9445881522748330311893),(1124,50583374045204),(1125,69827377725500),(1126,2251609936497483573855380341899308),(1127,47834460635191),(1128,98961684234292),(1129,9408979022453115945148),(1130,6443139144),(1131,60480052396080),(1132,6443155528),(1133,123709420126280),(1134,15100198984),(1135,35062686146501874832449572),(1136,74357498236005668642955430),(1137,572025880072536158),(1138,30240126828564),(1139,77078319285472674971369662),(1140,77380587633871627382128813),(1141,9445881522748867313852),(1142,100061195862070),(1143,69827176415287),(1144,69827377872958),(1145,30240126607365),(1146,5132068673494926748087891515539488),(1147,69827176415294),(1148,262470492037476332793191841836),(1149,9445872513898734067869),(1150,3624304680),(1151,85765531172892),(1152,7181090856),(1153,13503584176538181550129),(1154,4280113056093489889316),(1155,1153060607592603709),(1156,572022030171070526),(1157,9335052421375286984858),(1158,522464290582978580),(1159,69825901346878),(1160,9445872513899069612189),(1161,1153060608667254963),(1162,69826907922487),(1163,4026982448),(1164,69822679760934),(1165,9335097462319832473764),(1166,522463190534496276),(1167,743151116342337574),(1168,8523218976),(1169,8523620400),(1170,9445881522749001547998),(1171,262468981064678267941168398340),(1172,463926290647785513),(1173,48851238468252644228370257188305051654),(1174,563017031416029213),(1175,10773389486384832880644),(1176,522450545815232548),(1178,37783211994028203464687652),(1179,572010484829143110),(1180,76473561146694288360972484),(1181,8560320698775009263749),(1182,531458844581601318),(1183,69822679785510),(1185,4280131071041755308100),(1186,563007134804353069),(1187,75566866777478066511241399),(1188,9003074085041039228997),(1189,3837377660034230853670),(1190,454892702644117542),(1191,572025879938302044),(1192,76473634987712128990462130),(1193,59380607877137),(1194,1026920778988101686),(1195,4161085472),(1196,68723033899040),(1197,68727664967725),(1198,314474553411886589503083085873),(1199,4280099539246220197961),(1200,74357940935341591244529842),(1201,8412616116498780954676),(1202,8412616117598292582454),(1205,454892702174257172),(1206,75566940623001156505264275),(1207,468427692459999300),(1208,35667370430758767011749926),(1209,9408965512754617892927),(1210,4612172464368527114300),(1211,32989040254996),(1212,563007134804648013),(1213,454910296977907782),(1214,1130537659506532516),(1215,55528894308390),(1216,990895282651799685),(1217,463926292795432998),(1218,69825297104947),(1219,4280081520999218651204),(1220,75566940623001157109170323),(1221,887272904441110610),(1222,5838921766),(1223,9445881522749001547966),(1224,531454996156563478),(1225,563017030879117397),(1226,531472589483565078),(1227,68727664844892),(1228,4612208482717434028061),(1229,9371909852130196578344),(1230,75566940623001156706558099),(1231,67707446857794295153434766),(1232,436896998315434013),(1233,64874877460518),(1234,9076897086833086128283),(1235,563017031415668781),(1236,936835043887792261),(1237,130299510718512),(1238,9003056068993060470893),(1239,8523849815),(1240,4280131071041755045924),(1241,77380587633871626778149068),(1242,123157449801782),(1243,414377899861377029),(1245,9003074083391569952837),(1246,454910297112084500),(1247,123314344747336099095494722),(1248,314470321470415540720478142508),(1249,35667149065321336745304102),(1252,69827377684535),(1254,69824827285557),(1255,4612208493165546078244),(1256,463918595878494230),(1257,4353900032387388465159),(1258,69827377741886),(1259,4949452701291341200228784651649060),(1260,9076843046387409870919),(1262,126457259827241),(1263,1035944471051493460),(1264,522450545815232532),(1266,51682885672982),(1267,69824827531286),(1268,77380661366797577248817318),(1269,77077581330140232613699719),(1270,8781690634858913120422),(1271,3837283095438514528273),(1272,59378527240209),(1273,8523825239),(1274,9445881521099733065791),(1275,572016533284118576),(1276,9408965512753543889007),(1277,9408965512753543241791),(1278,990895283188768901),(1279,56631627399206),(1280,9335151509363249086587),(1281,9445881521099733975103),(1282,8523317280),(1283,8523259933),(1284,8486403092793753395252),(1286,982960057972650308992139182084),(1287,14942340133497879494722),(1288,1035926878865449012),(1289,17047142463),(1290,4161011729),(1291,125356406022196),(1292,139653278580841),(1293,125356540239926),(1294,15302459497),(1295,1026930678417924150),(1296,98966516506685),(1297,109963377180735),(1298,8389058589),(1299,4021858607171692167176),(1300,454896551270432809),(1301,12683968544),(1302,4612172464368527310884),(1303,468427692459982856),(1304,572010485097168925),(1305,126457260343401),(1306,2150190453584585897409895756611588),(1307,9445881522749001416894),(1308,69825498677280),(1309,572022027553513494),(1310,572022030372397118),(1311,15053020599039849799746),(1312,495453140394049613),(1313,1144052852139499615),(1314,53332488708128),(1315,9445881521099733065823),(1316,9445872510600199241851),(1317,4026867744),(1318,7181500464),(1319,463926291520200745),(1320,633901768398830479986183807017),(1321,14905536726140107472942),(1323,53332421550112),(1324,522470889196527684),(1325,3691380768),(1327,9445881522747390746814),(1328,1067478470777864349),(1329,531470389923471382),(1330,495453140528414790),(1331,9445872510600199241915),(1333,3837386691973973729321),(1334,9445872501804106219677),(1335,32988906012692),(1336,4353679326865501896711),(1337,995359295028215828),(1338,531481384569970729),(1339,69826907979835),(1342,53331683303456),(1343,123314344747334449425301536),(1344,68727262240860),(1346,30239724142614),(1347,68727262117947),(1349,9408965508355497582782),(1350,4353900032388126597161),(1351,572024230804594735),(1352,63777849122883),(1353,572022030170726447),(1354,292188911514702318741695545364),(1355,25390246441303524251942918),(1356,522476387627212836),(1358,30239858483222),(1359,563013731270107168),(1360,314474552489432276285918879799),(1361,37783211994028203464949828),(1362,4280099517803394138117),(1363,4353900032388126400519),(1364,247610980104290664207699984388),(1365,4280131071041889673252),(1366,9408979023553500029150),(1367,35667149065323536305479753),(1368,4280131071041889673284),(1370,4353895502396998885398),(1371,69826908086366),(1372,8523595835),(1373,55528894341140),(1374,9076870067985376272585),(1377,38387748641262869798314016),(1378,144296507045528899218114112860379381407750),(1379,531458295094239270),(1380,8389091360),(1381,468396903785209861),(1382,1026940575633997924),(1383,35667149065299893718212646),(1384,752158315597078536),(1385,35667370430758769427931209),(1386,9408947493956987895931),(1387,522476387627212868),(1388,572022031244574779),(1389,1107989974220161063),(1390,35667370430758769629257801),(1391,563013731270484028),(1392,1819512527466668073),(1393,69822209974304),(1394,77078356151936474907336882),(1395,981902380337037398),(1396,522468140417458244),(1398,572024230267830327),(1399,70126220825214540153864254),(1400,906210193905181372407999758382),(1401,563007134804607024),(1402,77078245480477032680317118),(1403,9297978721614351212598),(1404,4612154448320481894468),(1405,563013732344234075),(1406,68722698330144),(1407,990904630581108881),(1408,56630687752233),(1409,3837359659931050475552),(1410,4612154448320548937801),(1411,53331616145440),(1412,56628540227631),(1413,4353895502396998729735),(1414,4353900032388126875727),(1415,896324634722041929),(1416,5922750837791199965689772211765252),(1417,563017031416119349),(1418,553999385324347465),(1419,69823015346208),(1421,563007134804508732),(1422,3837377677628094857224),(1423,1044961020786016365),(1424,8744279165676485886020),(1425,125355600715816),(1426,53332622778400),(1427,531481387455864905),(1428,8523669601),(1429,51682885673015),(1430,531472588476825619),(1431,3837386685927331012676),(1432,51682885648406),(1433,13503584176538181550119),(1434,69826236964912),(1435,172883050658942744867023392294504266973228),(1436,572022030170808375),(1437,53332488675408),(1438,6510272592),(1439,454914145604223049),(1440,2515291169097210980392989583048770),(1441,454914145604149268),(1442,19949194611137382822494212),(1443,34088551882774),(1444,68725986992195),(1445,36876591452319023630835765),(1446,6510067729),(1447,8117549289861448614033),(1448,3691421718),(1449,69825498636355),(1450,450577),(1451,522446697188794388),(1452,46732801359901),(1453,46732935602205),(1454,77078097838972647616594086),(1455,9335178530960543547549),(1456,6510329948),(1457,34087612186641),(1458,6510010416),(1459,309522188570411273565680205885),(1460,572025878663061559),(1461,562982942461566996),(1462,69827377815614),(1464,9003056070092773687460),(1465,69823015346224),(1466,60480119447569),(1467,60480119504937),(1468,968378385771675814),(1469,563013728652902436),(1470,1062977070777794597),(1471,53329871110173),(1472,53330475188253),(1473,4612208489316181753924),(1474,6510067772),(1475,6510329936),(1476,4161241129),(1477,6510067753),(1478,626473226745130336671731679280),(1479,4026925085),(1480,51682885648454),(1481,9335178535360133562461),(1482,14647174191377277050886),(1483,6510051369),(1485,68723637919776),(1486,981901280825409620),(1487,160630891546878718775911406301994719166468),(1488,139652338819167),(1489,9408911461862038323398),(1490,1040435979809603719),(1491,14362787959),(1492,604186074354943536044875022504),(1494,1040457421293019305),(1495,17614238560735380151456110419145769004),(1496,4612208489316181639228),(1498,423386197889835030),(1500,4612235521359775965229),(1501,73752924623204367514050724),(1502,4612208486565254938669),(1503,16040902799),(1504,76473782561670216627486877),(1505,12027736547755672788998),(1506,57179973738535),(1507,42373828161867756138708394333491093526),(1509,4161241117),(1510,157908632631880289472034510006674132418596),(1511,262474118076966323544475885574),(1512,563007134804705316),(1513,531472588476923942),(1514,4686004479955556556822),(1515,9335097462319832539309),(1517,1153061705090981983),(1518,2576128491667288936085707345477676),(1520,4990047236500344315685013342699654),(1521,40878466961410820634091620507504132230),(1523,8523726942),(1524,15906668685),(1526,77380587633871626241147053),(1528,20605184100368234344513846969725632540),(1529,8781695141208258961583),(1530,3691421734),(1531,53332622811168),(1532,252559716987521837668862312452),(1533,138549807513654),(1534,12876304794493026664514),(1535,8523620412),(1536,262463237744553761983627837444),(1537,262474119626695511910847709250),(1538,531476438915366919),(1539,9076870067985376010409),(1540,8412679160296561352741),(1541,21763099804354644795244548),(1542,1319590975911280644),(1543,247607956756593339174915981316),(1544,495453140125556784),(1545,1008926177124515936),(1546,262470492037476332790507159556),(1547,14905446626106859135008),(1548,3837359664329499680836),(1549,4686004476106796081199),(1550,4280099517803394310164),(1551,2150173130585465956269840052797468),(1552,19275834343267866352692088810019897350),(1553,4686022498755199959119),(1554,32644723754748930249170997),(1555,4353854987594686390345),(1556,572004986935435337),(1558,55528894382125),(1559,53332153065543),(1560,19949194611138482535448580),(1561,119687567288493311217205314),(1564,17614096571487847391846150224063021060),(1565,68725987065941),(1566,57177356419080),(1567,9076870068535266394151),(1568,1071983720276615337),(1569,4612208489316181753876),(1570,572025878663061566),(1572,53332488618013),(1574,73753182900152593737392292),(1575,9076870068535266394247),(1576,6308945975),(1577,2150187984958800258232302042628102),(1578,3800484190580187258921),(1579,3726625148993387438100),(1580,3837386668332997222408),(1581,8265123243004034801759),(1582,6510272567),(1583,69825498677328),(1584,52230963560471),(1585,2535571103424878000936832075251758),(1586,119989097627488584571437060),(1587,8523538487),(1588,9445881521099197178046),(1589,1040435979809603750),(1591,6375833623),(1592,531472588476948518),(1593,36876591452319023966339091),(1594,468400752277233669),(1595,8523317296),(1596,4686004471159463534630),(1597,6510329929),(1598,35667591602512827207032873),(1599,3394583752918373408805),(1601,4685941425714160394281),(1602,4280113054993776877613),(1603,2251609936497372893390938420232236),(1604,1842030525804879918),(1605,2150190453584401461496005454520324),(1606,8707908163813708046500),(1607,8523849822),(1608,8523825246),(1609,31435871794169839217975337),(1610,1319612968828518444),(1611,563013732344225877),(1613,4026925073),(1614,40877614981331973973583634390019547172),(1615,1652879341253935148),(1617,2251609940426824538008949281472556),(1618,572025879938302012),(1620,8275537590727082831315641160974398),(1621,269902968825080357342314709038),(1622,486445939528638512),(1623,12684083241),(1624,563003286044237904),(1625,217710416355372),(1626,4612208491515607687241),(1627,35062686146509021791985669),(1629,69826908110907),(1630,59380607868999),(1631,36876591452319023630835731),(1632,157908632449298982912766683067547977613332),(1633,119988322814690197361541124),(1634,17613609726801645310645872814238875652),(1635,29140078370836),(1636,563013732344258651),(1637,563013732343963701),(1638,13429788191944442781740),(1639,14610393324560650289196),(1640,2150158270771006118243477641109550),(1641,4161241133),(1642,8389115949),(1644,436895898468458528),(1645,262470492037476332793191866412),(1646,262470492037476332793393225777),(1647,172884047579944536523232365190066219761692),(1650,262474118076930293647676858374),(1652,4612235521360984342605),(1653,468426593351049284),(1654,2150183035919168982243682177048642),(1655,1819524075560099884),(1656,67793203943233542471120168365641449495),(1657,572022030170824763),(1658,555361926702991462843680771187019614527511),(1659,4026925103),(1664,1148522370866495654),(1665,1783483730447704105),(1666,13429788191944442880044),(1667,119688268305299409180672066)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9cc11786070a1d 0x1f7409586290ad2 0x82440e88150d02 0x87418182f90706) (w 0xf8c20082f7000a 0x15945b8421d8c22 0x87412687f28467 0x159440f421d800a)) (q (w 0xe8c1d4850d0a3a 0x44427c81bf103a 0x1f142f185df044a 0x5ac14285830cf6) (w 0x204400287dd0fee 0x87420082f70806 0x95e30883e30c66 0x2ef411284f91841))) (q (q (w 0x240fe8165050a 0xf8c20084030112 0x1412b80910c22 0x100c200802b1022) (w 0x18443198a8707c6 0xe0c104816a8123 0xf8c10e84010122 0x66416e40918c22)) (q (w 0x53a0b5c2251842 0xa0438642098a32 0x204c406425784ea 0x24610e8091104a) (w 0x24210ec28b0f15 0x69433d425f8492 0x59414284f90533 0xc26308824b0fb6)))) (q (q (q (w 0x1fb42b183530fc5 0x106c28e850d0072 0xe8c1cf83a90222 0x178c2ef81bf044a) (w 0xe0c33d87c5020e 0x1fac0b282850b06 0xc2417b8a910fb6 0x18441f1840104be)) (q (w 0x1404888c90c66 0x1fca0dfc0910496 0x24411881bf17f6 0xc9420d4091800a) (w 0xf8c10387dc837f 0x93441480050c66 0xf8c2008303060a 0x1447e425f8c22))) (q (q (w 0x1f8a1a4c2190613 0x7bc2ca436b8866 0x2ab42d185c70b96 0x1b343f687550c86) (w 0x19ac1a383250646 0xbe40028829119e 0x24443c5808706d6 0x1fd43f4865f0d82)) (q (w 0x934015849b000a 0x97c1a484030802 0x24430883e3094e 0x16c2cf40918492) (w 0x97e06b869900b2 0x206c21980f91029 0x100440886330fee 0xf8c30880910806))))) (q (q (q (q (w 0xdac3f44349894e 0x6fe05081be870b 0x10cc3fe82f9040d 0xac40886331006) (w 0x184404884030802 0x204c1a484a707c6 0x204c40740918692 0x2441188308840f)) (q (w 0x1412587e88693 0x3e41258384872f 0x20a446484010692 0x18cc30883e3094e) (w 0x1722048c091000a 0x70407cc2dd0cea 0x1fa21a4c8f9153a 0xeae2538005049a))) (q (q (w 0x212c1018cd50691 0x12dc21c82b3131a 0x8ca1a4c09f08da 0x3e2221c6290256) (w 0xc8c599814f153a 0x24468386ff000a 0xc2207cc7c90086 0x53e40880910692)) (q (w 0x23ec13988a50f15 0x197c31286c111a6 0x24422980050fe6 0xeac0a78309049a) (w 0x3e44c6414f8492 0xe8c39987610566 0x10e431983e30836 0x1ff404f809108da)))) (q (q (q (w 0x118c40187f90866 0x200a07cc14f0122 0x233a1a4c14f094e 0x3221d5c3891412) (w 0x1012064c6c10e26 0x18440ef832b05fe 0xf8c31981bf0872 0x1fe43c684b708de)) (q (w 0xd2404884330ffa 0x10cc1d580c9029e 0x126c07c880d0692 0x53c3d4809108a6) (w 0x1412587da81f3 0x3e60a780f90fee 0x25dc161828f0171 0x2e61b18027118a))) (q (q (w 0x206a053c4f9014d 0x6fe253814f872e 0x7fc0cc82b711f1 0x2d6411182e305be) (w 0x77e0768283011a 0x6fe07c8813037d 0x2052195c6f10245 0x106c19283498866)) (q (w 0x18cc1f18107013a 0x19e405386d4864b 0x88c2f18201005a 0xd8c1928405044e) (w 0xf8c2368285096e 0x20a421c86330c22 0x29e04880f9037e 0x7bc3ab8d050b8d)))))) (q (q (q (q (q (w 0x1c1c32e87430752 0x10e41c082fd08ea 0xe2440f4325902a 0xc941a783230192) (w 0x139c21983bf102a 0x1eb405388250d82 0x20a426584530936 0x1cf2053c091037e)) (q (w 0x41c202822705fe 0x18cc30883e3014a 0x29641484b706c6 0xa14052824b06d5) (w 0x6fc002843908da 0x296053809101f2 0x1b0451b82cd0191 0x92c32387a50fe6))) (q (q (w 0x126c00280a7014a 0x23fc04881bf08a6 0x12dc0ef40a5800a 0x10e4052846f1052) (w 0x2e2052c0f90122 0x8c44088439096e 0x3e4052809108da 0x1bf410485ea814f)) (q (w 0x22401386cb0e96 0xaf41c08405011e 0x1c1c11f841b0586 0x29c25b809f118a) (w 0x24421c80050c66 0xf8c00481bf0996 0x294118881103fa 0x48a013c0f90c22)))) (q (q (q (w 0x1d2c37885eb09ee 0xa341ba86d50d8e 0x1014016827b0176 0x23423888e5044e) (w 0x240fe8811004e 0xf8c07c80a50462 0x10e400286330c22 0x92c41340278122)) (q (w 0x9c00287f50123 0x1412687f4814b 0x9c0528207004e 0x184417e80e8804f) (w 0xd742f540a58c66 0x2b12053c6d509ee 0xf8c074831d014a 0x29623186330c22))) (q (q (w 0x8a41138aa5014d 0x9243ed40a7880a 0x27c47e40b98fba 0x2ee01389e5000a) (w 0x2ac13f85a90a3d 0x88c0ff828111f2 0x101401682290ba2 0x1b3462986ef01fe)) (q (w 0x25c3e8839d147e 0x10441480f5167a 0xf8c3198611082a 0x1194230845513ca) (w 0x279402080a516c2 0x2ec1f18633082a 0x296414802716c2 0x2792055c24b1029))))) (q (q (q (q (w 0x1ea074c09f004e 0x18441f1831d016e 0x13e416d407b88ba 0x80401680b70cf2) (w 0x89c11184050bc6 0x3e63e2861107c6 0x1fa4083c24b1035 0x27c052814e837f)) (q (w 0x225a0a7c02713ca 0x3220efc6bd175a 0x341c20042078712 0x18441f1831d016e) (w 0xb7c0f68cb28413 0x2aa0f6c0f105c6 0x27c1b5827b8866 0x22404786cd0412))) (q (q (w 0x1414287c501f2 0x1fb207cc0411052 0x1c3419182510152 0x17240f281ef06d6) (w 0x160c0d8883d0b46 0x1e2c36084890a62 0x2a63d287dd0fe6 0x7b60f1825703d9)) (q (w 0x234c29981530e25 0x1224310856509de 0x75403942098c86 0x342db81f913d2) (w 0x29b414d87130546 0x14c3bc8355077e 0x8244b281ed0f5a 0x1b042448323103e)))) (q (q (q (w 0x1eb4412878f102a 0x1b4c046831b000a 0x23c36586db0d9a 0x10cc12580891052) (w 0x23407c80050152 0x224020808f0da6 0x122410340a99052 0x105404f80a8840f)) (q (w 0x9c4f283e30c66 0x30a054c0bb029e 0x1d7448140c3802e 0xd1c36585c70b9a) (w 0x32f41c2832305fe 0x20a43c585310b06 0x101420184530082 0x1b043d286110152))) (q (q (w 0x105407c80050fe6 0x9c4f283e30c66 0x2960a780a50176 0x25c052807b06d5) (w 0x10441480050fba 0x105405486110806 0x9c4f283e30c66 0x5c09f407b829e)) (q (w 0x4fe0ef8824814b 0x1eb44b28209103d 0xc8c09f824b0f1e 0x101418d827b068a) (w 0x2dc13d413f87c6 0x4fc5ac845d0402 0x105407c882900f6 0x53c01389e50c66))))))) (q (q (q (q (q (q (w 0xf8c05484050806 0x303a03dc6110176 0x89c053802d0502 0x1ec0fe809911ca) (w 0x3e40548403080a 0x20a44f284150082 0x18441f180bb029e 0x9e01380050c66)) (q (w 0xb8203dcc2512e9 0x242053c2b103ca 0x9c00287f501d2 0x22e2048c4b9004f) (w 0x279a054c76f0ace 0xbfc61c40bb813e 0xbd4054875e81d3 0x4fe14e822e8153))) (q (q (w 0xd520a7c5ad0d45 0x9b460341df86fa 0xc22104c64b175a 0x9ee0138633122a) (w 0x58a13fca8f05b9 0x19e411181a1005a 0x16b42e44163850a 0x23c3668d06851b)) (q (w 0xa7620284010112 0xffc68386f502c5 0x238c1d2829d0ca2 0x18cc41484150082) (w 0x30020b1c3e30c22 0x33cc14ec089011e 0x58c46584031772 0x10544718041038a)))) (q (q (q (w 0x19444ea882913ca 0x14319861107c6 0x58e048827b004e 0x77e654805303bd) (w 0x10cc40a82bb03da 0x1b4c36686d50db6 0x22404780410d96 0xf8c4f28405082a)) (q (w 0x9c00286330c22 0x92c414809104f6 0x279410d8404857b 0xf8c12582bd1036) (w 0x86e048827b0c22 0x23c02086d519e1 0x279420284150112 0x18cc30883e31052))) (q (q (w 0xaf6048827b004e 0xb9c50382bb19bd 0x18cc20a80270702 0x2cf413d809107c6) (w 0xf8c3198415068e 0x270435342c38122 0xa045ff42db99de 0xb9c383873305b6)) (q (w 0x314a16dc3290702 0x86a16dc2db185e 0xd24184c1630586 0x2ae416d43258496) (w 0x119422a838105ce 0x279420a82db8082 0xf8c18483251036 0x24413d80270c66))))) (q (q (q (q (w 0x58e125821b02c6 0x32a42f180e50889 0xbe461488a101d2 0x10407f80890802) (w 0x18442018633082a 0x2d8440d40e587c6 0x279407288150866 0x92c4148091004e)) (q (w 0x77a0b1c27b02c6 0x1b2c15d81ed0db6 0x23c07f86cd0da6 0x3e416184050112) (w 0x1f7c13d80270c22 0xf8c31984150082 0x244002816313ca 0x3e60b1800506d6))) (q (q (w 0x9c07c80e506d5 0x58c4f287df04f6 0x48a072c091000a 0x3e61148227033e) (w 0x2dc4df82010df6 0xf8c61482ff05fa 0xb6c1ff84550c22 0x1f7c0138463057a)) (q (w 0x2444f28633082a 0x9ec1f180e50fd2 0x33d205bc00502c6 0x100c26c84d501fe) (w 0x3943f480b70802 0x1f7c13d80270c22 0xf8c31984150082 0x244002816313ca)))) (q (q (q (w 0x2de1be834e8123 0x24413d89cd004d 0x1fbc1268808804f 0x2402048c027000a) (w 0x18441f185eb03fa 0x9c2bb85790c66 0x14ca002c091000a 0x9b4297402797c2)) (q (w 0x39616688228123 0x9b20b1c0350a19 0xe0438341df83ae 0x4a6094891a83db) (w 0x263a10dc4a716c1 0x118c550426d8d82 0xaf62328b3e84f7 0xb0e35185a30a5d))) (q (q (w 0x65216dc5bd0631 0x52428f41b5836a 0x162c63143098b52 0x11ec243801a864b) (w 0xd1e2ef8bcc8653 0xd762e683a10b91 0x2ab21b5c1d70e25 0x9fa1bac5b50c86)) (q (w 0x794146427f8572 0xe162d183de86fb 0x14321cbc2f7163d 0xd42b4812d0622) (w 0x1e1a01ac12d0622 0x17e4287439d805a 0xeae09683110bda 0x1116236845b11f1)))))) (q (q (q (q (q (w 0x23e222dc78309a9 0xc6c1c2446f823a 0x12de2b489ea870b 0x100a279cc950245) (w 0x6220f6c40503da 0xaec48741898556 0xeae2b483aa89eb 0x1c1a27bc05306a9)) (q (w 0xb642e645198792 0x15a604687a08a63 0x164e20e85830e75 0x197c35b83b9146d) (w 0x3a617380e88ba3 0x181e11189070fad 0x2b4a0e8c1d112f9 0x187c5a546718c7a))) (q (q (w 0x1af60d581348cff 0x1a942d685ab068d 0x143a1a3ca770d4e 0x160631085090b02) (w 0x100c22d80ff0e61 0x116e308863307c6 0x1f8a36ec55d1645 0x15743c546e18aba)) (q (w 0x1b9e2ae87ec8dc7 0x1e92374c55d0fe9 0x153c43e46eb8aba 0x1bbe2db852e8ddb) (w 0x8ca37bc55d0fb5 0x2caa37cc311025a 0x14ca37ec40d1742 0x5c3af40918122)))) (q (q (q (w 0x222238cc01b0022 0x34377473d8a86 0x24e2377c643032a 0x15045554743861a) (w 0x2ea40d5850a8a83 0x198423f86988e97 0x1d5e09d83848eab 0x1c4a3aec48911a5)) (q (w 0x1e0e151883d0b6e 0x95a3cec5bb131d 0x4f44bf47b58da6 0x165c24886908fa3) (w 0x202e1bf87588fe3 0xa923cec5d10f39 0x197c4698bed04c6 0x211e4058b76854b))) (q (q (w 0x3c08482db0b01 0x22260f2825685b7 0x32ca450c5b717e5 0xacc45cc2b7172a) (w 0x23ee2d38ca29193 0x5bc140803b1171 0x7cc17182e112fe 0x89245cc5530232)) (q (w 0x113405849038226 0x21422783f8889b 0x8444a38271010b 0x241e026816c889f) (w 0x174a48ac6210eb9 0x192455e45d38986 0xbee2a882fa9267 0x2cb2283c6290a0d))))) (q (q (q (q (w 0x18bc47149398c82 0x253e306894e9283 0x5fa26bc64109ad 0x18ec51d417f8aba) (w 0x1fc631087f092cf 0x2d12493c2eb124d 0x187455249699052 0x26e631e8adc92fb)) (q (w 0x31624e0c2e71551 0x191c44a49c58a96 0x271e2ac8c92912b 0x302a302c6490c09) (w 0x20a461849cb9052 0x278e30d8cb693b7 0x32d24d3c619134d 0x18544e749e58c36))) (q (q (w 0x279e30c8b12939f 0xc220b2c61902c9 0x185c5d843098c7e 0x27ae30c8bbc93d3) (w 0x26624e1c63d1385 0x18ec60d49998c32 0x282e31d8c789413 0x314a4e9c64113a5)) (q (w 0xbb46764a3b85d2 0xc962b9832485db 0x23ea52ac5731955 0x183433d48fb8aea) (w 0x29a60a48ace94bb 0x15fa53cc61b09fd 0x1224064457f8c36 0x29ee3178bd48193)))) (q (q (q (w 0x1972173c2e7074d 0x18fc5cf43a7949a 0x18e631c8b368cbb 0x26e2137c50704dd) (w 0xa444cc45078a7e 0xbb62bb82ec8523 0xb9a2bbc63f14d1 0xbf44de42e7949a)) (q (w 0xf240278c149333 0x17dc30182469373 0x29360d185c8937b 0x157c1a789b906a1) (w 0x29a62a381689373 0x1a9a541cc9f0b65 0x195c47c4a8993b2 0x6540ac82469523))) (q (q (w 0x1ecc32384ef089e 0x1e3e046878e889f 0x298406b81d11781 0x74615084890c4a) (w 0x2a6e0f781e50e1d 0x113a54ec211089d 0x197c37588a1053e 0x2f5c10586250dd2)) (q (w 0x1b742a186e709de 0x15743f4420b8a72 0x1b862ad86e0889f 0x2a861f18c2f126d) (w 0x116c23084551475 0x18cc1f184190082 0xf8c25289371542 0x282c3ab86a688b7)))))))) (q (q (q (q (q (q (q (w 0x6523abc4a5126e 0x1d544344a3b953a 0x28ec2cc891b0a12 0x197c27786210e26) (w 0xa9451b47559142 0x157406184bd08f2 0x1b8c4d0844f0d82 0xfec20683330eaa)) (q (w 0x1b8427787430dd6 0x192c36e86210a72 0x1437b85430dce 0x129455b845a854b) (w 0x15743ee445b8c66 0x14cc09d898c8eab 0x1429c87c90636 0x1ba43e4c643013e))) (q (q (w 0x1b742a186e709de 0xad43ab491b8eaa 0xa9440987549343 0x116a152c0050dee) (w 0x2a2420a445b9052 0xf8c32582bb0972 0x1ba431985391477 0x150c37384ef054a)) (q (w 0x1d52544c0050dba 0x1ba45448a9d8176 0x246a152c005054a 0x10341fd82a50416) (w 0x13bc51d420b800a 0x14e436e85430dce 0x2a74319820b000a 0x200a105c0050416)))) (q (q (q (w 0x1ed2152c7f71342 0x114c10d491b811e 0x145e28b84149343 0x189414f8a670329) (w 0x1cf62a7873c9477 0x285a533c24b0415 0x145338a1b1026 0x82250bc20b049a)) (q (w 0x150c4034a8983ae 0x1db41fb896c953b 0xccc37784b7014a 0x1d0c413865f0c86) (w 0x156c40a845b0df2 0x4a428a86210f5a 0x14e450b820b09de 0x9d461040a5800a))) (q (q (w 0x3174052445b82f2 0x262400d40a594ce 0xccc25b87af042a 0x190c37786f90e86) (w 0x156c40787fd0cbe 0x18841f187a9054a 0x82c277812914ce 0xa960028539142e)) (q (w 0xa9405288131035 0x204c45540a594ce 0x299c05282a5953a 0x204c1a440a5800a) (w 0x142ad8a67014a 0x2ec3e4880e814b 0x285c27780a50fee 0x299c00282a514ce))))) (q (q (q (q (w 0x294126820a814b 0x2ee2a18854814b 0x20ea105c1190c0d 0x187455d8223023e) (w 0x2f0c21d8414854b 0x5421a4c72f0e66 0x122c06141518076 0x27f42c040c388fa)) (q (w 0x123c2b1830f111e 0x23a4463430f89de 0x321a21dc6230cbe 0x19cc1f488b5074a) (w 0x2ae45fb8419082e 0x21da2c0c633094a 0x2b8a303c5830b7e 0x2224170467383ba))) (q (q (w 0x1f26677872f85be 0x2e7243bc2b9029d 0x223a444c479090a 0x1442447c4ef0ac6) (w 0x23a631185970626 0x25b60aa864b17c5 0x24ea4c4c1ef19dd 0x1e5249dc4ef025a)) (q (w 0x31024fec4810912 0x95c1524a179512 0x9dc143870c94cf 0xb7c4c482e29513) (w 0xfa417d87369313 0x95a17dc419141a 0x1f263e4898902ee 0x12943e483c50691)))) (q (q (q (w 0x9cc16c8b8c8f93 0x2a961e68b3c9543 0x1c0a554c61d1839 0xa044f04aab879a) (w 0x129445a875693c3 0x2ace18d83508eaf 0x17dc2ff864f0585 0x17fe2ad85c68587)) (q (w 0xbba55dc1f102dd 0xc4c1bb80170036 0x1c7c1854abd862e 0x26240f98080957f) (w 0x26ae0e289aa8103 0x131a056c0ad0035 0x1062560c36506d2 0x1b940494ac587d2))) (q (q (w 0x333a567c8290d8e 0xf242e685cb0b1e 0x28322c7c7371a06 0x2dfa569c6cd013a) (w 0x128c1974add83e6 0x1e43948b310836 0x1544e586d907d6 0x31d40b4816f0076)) (q (w 0x15631983d303e6 0x23dc45a86570c71 0x156c55082d50792 0x248416e864f0502) (w 0xcbe25c82bb13e6 0x123c12587e903e6 0x220431188290f32 0x10bc4438a07110e)))))) (q (q (q (q (q (w 0xb8231cc0a511aa 0x10bc401472981da 0x29c231cc63915c7 0x273440d4a718142) (w 0x18e42178803110e 0x2bae13988328c73 0x26c608c89b11451 0x219c414832f11a9)) (q (w 0x1f9443680a503e6 0x218414189fd0496 0x77c299432f814a 0x10cc123856f0a5e) (w 0x1884431894d0276 0x7cc19785f10bea 0x192c430824b0fca 0x7cc63b41df814a))) (q (q (w 0x77c12587e5065f 0x29431c886d0ffe 0x77c633881683bf 0x77e052863910da) (w 0x29b22f8c5831375 0x7f451449bb891e 0x2c661398a289627 0x270a55ac1fd1569)) (q (w 0x17944eb49c3828a 0xfbc30549d787c2 0xfbe086810f06ee 0x60e0c18187059d) (w 0x156408d830109fd 0x11f42458c1289ff 0x2ee2ad80ba88fb 0xbca58fc5650ddd)))) (q (q (q (w 0x13041ba4b2386ee 0x212c2f489d086eb 0x165c5ce4b2b813e 0x2a2460b4b2d8d22) (w 0xf1c23484dc966f 0xac40ee82e0968b 0x14455d4b37966e 0xabe157843e9577)) (q (w 0x136454b84530b25 0x2baa21fc0a517ee 0x5ec03c843f152e 0x114c10589d71662) (w 0x188c0528bf709b2 0x464319860f0aae 0x15040b084ec82f7 0x18cc56141618c1e))) (q (q (w 0x123c0768798887f 0x164e06f88c089db 0x1f8a4ddc9bb0f15 0x1f724ebcb250862) (w 0xde432387330312 0x128c24e89b30d72 0x275c0f7865f0936 0x7cc3ef87ef0fea)) (q (w 0xb7c15482e30c46 0x26ce4d080f504e6 0x26242e188590e65 0x136c5fb843f05c6) (w 0x12943198ab716a6 0x9cc4d980f51313 0x197c4d086949367 0x24da54bc6231343))))) (q (q (q (q (w 0x23e41a483e90082 0x6540cb858119de 0x1fb43ee8c6b02b2 0x1a941d788ef0552) (w 0xdf4301864f0cc6 0x114c303843f0d2a 0x136426d8bf7164a 0x1fbc3d287df0c66)) (q (w 0x3ec4dd45819572 0x2a5c3fa899b0b02 0x181e36e8623081a 0x1e8422c87331511) (w 0x7140bd880f04de 0x197c2e488911092 0xf1420e86950b06 0x136c5fb8b2508a6))) (q (q (w 0xb8c0bf862309b2 0x17220bdc1f305c2 0x129c0bd47a1838a 0x5ee07a86070dba) (w 0x2fdc0408a310e65 0x604380892a8103 0x106402087c90692 0x2045f883e9126e)) (q (w 0x23bc1698b25075e 0x10fc34a864f0d4a 0x136426d8bf708a6 0x29433589890ce6) (w 0x2adc5a986070c46 0x5ec2528ab90c66 0x2064d980f50dba 0x5ee17482eb0829)))) (q (q (q (w 0x29c40a28939159d 0x25dc565863303fa 0x10c442e42e9828a 0x275a1d7c4a7164a) (w 0x129c4eb443f894a 0x3d41398a4b0c0f 0xc3e137830e8f93 0x212631189a10fe9)) (q (w 0x114c2e48bdb09b1 0x197c47586950b06 0x188c17082a9075e 0x1f2442480f503e6) (w 0x13bc19980c2875f 0x1b8432f86e70d2a 0x14e42ae86e90a86 0x1f240408623075e))) (q (q (w 0x129431185808187 0xc3c37143af81ea 0x1b84373843f01f6 0x30c09383af0a86) (w 0x28aa040c0810f92 0x2043f481f301da 0x21fc174881a8187 0xaa42d18c69107a)) (q (w 0x9bc40182dd0b92 0x10ec2c180c30f32 0x113c3e180a5118e 0x221c0f9865f04e6) (w 0x28ac27680810fd2 0x49e04087e903e6 0x30c3cc826f0c71 0x30e04081270d3a))))))) (q (q (q (q (q (q (w 0x7cc093c0ed1081 0x123c3cc87e905d3 0x188c443865f0d2a 0x8ba187c0810186) (w 0xb8415485d10bfa 0x167c0d781f301da 0x11f447583950fd2 0x197c34a848f0f32)) (q (w 0x20440180c30c46 0xe560118124835f 0x271438481690dea 0x1ca21d7c5a9028a) (w 0xebc43f8c690552 0x206c452828704ee 0x22042e485a3107a 0x16640f9865f0f86))) (q (q (w 0x1fa418781af09e2 0x1e644758583089e 0x221c32f8695091e 0x30e04080c30c46) (w 0x30c34e82190c71 0xad439441af8102 0x9bc3cc87e903e6 0x30c0d78803136a)) (q (w 0x7bc0c440818102 0x181a061c2e305be 0x25c56941af81ea 0x2ff423b426f941a) (w 0x13c1808a2e861f 0x123c5308b5e875f 0x1a644d588f88877 0xa1c13b82e10cbe)))) (q (q (q (w 0x5fc1e286c304e6 0x114c22c8a4b03e6 0x3ec5fb84d909b6 0x155c26580810c46) (w 0x15221fc829035e 0x25fc08c87d70a36 0x1562ab81f30b92 0x4543a4834914a5)) (q (w 0x17240e280550302 0x106434c80410b06 0xfa41398253082a 0x134c5f88a4b05c2) (w 0x155c052866b08a6 0xf340f988290c66 0x197c34e86230436 0x2043618b3d02fe))) (q (q (w 0xf2c0d7843f0996 0xf1459e4055967a 0x27e42e4405580aa 0x1562538054887f) (w 0x92439981891039 0x86c41c888b08b2 0x9cc14388f5078a 0x2b7452582e1100a)) (q (w 0x1b0c32f862301f6 0x1540f984cb0102 0x10ea227c6dd035e 0x1e6c32f8a4b04e6) (w 0x1b0c0d7844f01ea 0x15602a84cb0102 0x15602a83cb1679 0x15b20d7c4310dc1))))) (q (q (q (q (w 0x444288850d09de 0x17340b782f70b06 0xd140fa805113de 0x7d62538b2480a3) (w 0x113e24e845909b1 0x9dc38787590f41 0x28fc1e282e1050e 0x2fdc26d81f31496)) (q (w 0x129c42b844f0cd6 0x15427881f50fc6 0x5a202ac4311052 0x1b4c227c51b022e) (w 0x9243fe82570692 0x215c41480971446 0x160c2e481c50082 0xfa45af8419082a))) (q (q (w 0x292c5f882e104e6 0x1f8c42b879303e6 0x136c5fb8b25078a 0x18cc052866b09b2) (w 0x1b0c32f80551052 0x10c425384cb0102 0x216202ac1af01ea 0x29c54441af8b4a)) (q (w 0x23f21a4c7330186 0x10c4055447782be 0x3d402a8c5d164a 0x2ae18e82fa80ab) (w 0x319217dc36f133d 0x15d42e340998132 0x94185436f8ae6 0x30ca23ec353069e)))) (q (q (q (w 0x22a2276c47d0e42 0x14c36d86cb07d6 0x274c1a78353004a 0x267a2c0c8290646) (w 0x1522dcc5b903b2 0x95c0614055894e 0xe1c18740c38e66 0x181e2ad885c8ba3)) (q (w 0x1e4a371c55b1029 0x1ecc50b46e98ab6 0x27cc25c8b148e53 0x37c07186968f37) (w 0x229a34bc2e305ba 0xf2447d83e90962 0x1a642c187030b92 0x1a5c13982750502))) (q (q (w 0x197c41a862303e6 0x1a5a3d0c05510fe 0x1e8424787990506 0x200c02a887f03e6) (w 0x20436187e910a2 0x26d23d0c6e100aa 0x1fa43d080551602 0x10c4217805510fe)) (q (w 0x1f2653189d08f43 0x1e84409824d1005 0xa0c5e547d780aa 0x41a424c7991073) (w 0x1e863d087d700aa 0x1c2436980991615 0x1e823ebc2ab0312 0x7fc22d47a1885e)))))) (q (q (q (q (q (w 0x3214076818088b7 0x80c09e82e105ba 0x212c4c682b30bce 0x1241a048a98c1e) (w 0x22a2463c52d0a5e 0x204c0f988810cd6 0x22a602a87e910fa 0x26c416e85891191)) (q (w 0x3b43cc843b04e6 0x5bc01d88811172 0x21f44bf81f30232 0x924401443b8cbe) (w 0x1454454881b0876 0x221c3d0887d0c1e 0x77a21dc0550fd2 0x1e8402a843b0d3a))) (q (q (w 0x154454881b0492 0x15440988028877 0x2ae05584169153 0x15421d88a9020d) (w 0x22a4126843a9153 0x10ee21780550dda 0x1d2a454c2b905b9 0xba4401474b8d1a)) (q (w 0xbc2174c0550fd2 0x14bc296898102b6 0x17244f885a30f02 0x13bc3a586990b06) (w 0x22e63f485610f86 0x56407180df178d 0x1c4c14d82e305ba 0x2b3a464c2730546)))) (q (q (q (w 0x2e943c848f580f2 0x102c3c086091302 0x166428189f10f66 0x1543e186990b06) (w 0x190c21d84ef133a 0x232432f86230f42 0x1f0c17487991172 0x7cc409881b133a)) (q (w 0x13bc3f488030102 0x197c31186430876 0xba63d080550c72 0xba424781270f31) (w 0x1543f4880303e6 0x10ee0768a5a85d3 0x140e02a87e903e6 0x2ed45998a0f0ec1))) (q (q (w 0xf0c04f82b3131a 0x160c2e685c90792 0x7cc34e865f16be 0x140c3cc82a10d86) (w 0x158444088350a2a 0x214417489b50fd2 0x20602a87a10102 0x1544018813020d)) (q (w 0x1562178081049a 0x182a040c1cd02e9 0x10c402a41078c96 0x1c0c27c816e80ab) (w 0x7361e681f3145e 0x1f72174c909068d 0x16ea1a3c7f5056a 0x10840e9852b076e))))) (q (q (q (q (w 0x1ae435d8601137a 0xbf457c43b78c8e 0x112424944f98aa2 0xdbe1e6836e8927) (w 0x2992281c2fd14f1 0x118c52e45bb8a96 0x1e4636088228c73 0x20223d0c17f1201)) (q (w 0xbf456b48b993ce 0x247420148c98c1e 0x242609e8cc49203 0x1cdc683845f159d) (w 0x13ca22fc8290d9a 0x157c60844f38052 0x16142a985c8923b 0x14b4024815c9257))) (q (q (w 0x17e4391415d8a5e 0xa0c3c345f98bda 0x18842cf4937811a 0x20e4501886c8b3f) (w 0x26262f6822b140e 0x28ea4cdc06500dd 0x8ac3ff838917da 0x21b43e488c510ca)) (q (w 0xda4633809f0566 0x11e43dd84cb11aa 0x10bc42f86330cc2 0x3243ca422b8852) (w 0x28dc16688231312 0x32621787bb0c8e 0x21b40ef879b10c9 0x205c06484cb0492)))) (q (q (q (w 0x10a446a885f0456 0x11e42658661085e 0x434087860a8193 0x1ffc05288008457) (w 0x15405287648713 0x1f2617e8ab08f37 0x6b628581ad1751 0x2e72462c62f10f5)) (q (w 0x2ab24c4cae7014a 0x184c3ff49a18c8a 0x175438a49ab8c22 0x19f42e786808e2b) (w 0x12a42d586a68cfb 0x26ce2a28b2e9363 0x26d62da83391745 0x26ee2c685851841))) (q (q (w 0xe1647183850829 0x15f24ebc8371019 0x1b0a2bec645097e 0x27be20e86990cbe) (w 0x19f2481c28f1205 0x2d460f49f18b06 0x2da425784b504c2 0x2d600289d517ba)) (q (w 0x2e124f9c8a50ed9 0x29440b49f98566 0xf440284a039032 0x1c3c3ad859480a3) (w 0x285e1e58a40941b 0x28ae32a86530649 0x1f063e08a47082d 0x28c6052805510c1))))))))) (q (q (q (q (q (q (q (q (w 0x14ca51dc60d16f5 0x192419a810b021e 0x1541c44a418f7e 0x6740b443899002) (w 0x27b22a0c1150a82 0xb724f6c10f0216 0x188c1154a47850a 0x10a43e1422b87da)) (q (w 0x5d40ed8c1107db 0x1e6c3b5810b0212 0x5400780190ab6 0x7cc48e83ec94a7) (w 0x1e6c3b58a530e9e 0x168c00a8019001e 0x1e6c3b586490a5e 0x1d7c087810b0faa))) (q (q (w 0x294e00c8015001e 0x91c531c2b30ed9 0xe5c3e34a658552 0xf3427c85c7069e) (w 0xc6c21487c30212 0x14bc2d187bb0a66 0x156c085810f0c92 0x54007875f084a)) (q (w 0xe5e3e58a530032 0x43c0858015004d 0x1f64633876c804f 0x1efc01386430c96) (w 0x5400787cb072e 0x18ac11740278032 0x43413982850f52 0x6400787650212)))) (q (q (q (w 0xaa46304397802a 0x2e4420d864f0d7e 0x1f5431987bd14ba 0x190c29b831b0f36) (w 0x3c00a80190ed2 0x294e085810f0f96 0x29c61f484391721 0x336a05bc381016d)) (q (w 0x1e942b28751128a 0x54007801915c2 0x1f3c3d887330a72 0x16142e2847c928b) (w 0xe5c16e8945111a 0x2dc39b8721000a 0x14dc18d8a710f62 0x43c3e587690c86))) (q (q (w 0x1f5429c860d0216 0x3c00c80150f36 0x37c20b4a798f9e 0xab44a282e301c6) (w 0x294c53880b714f2 0x190c29b831b076a 0x1f2c087810b0ed2 0x543cd87d5072e)) (q (w 0x14e4002800f0032 0x9c3af89af0736 0x3c00c879b0faa 0x80c05a4a53802a) (w 0x1ee40ce8387128a 0x19e425a84af05be 0x232c47782b516e6 0x192c3ec876d0ca2))))) (q (q (q (q (w 0x294c1a085370c86 0x143ea860d072e 0x43c08587bf0f36 0x3c3e587cf0f62) (w 0x9c29c8019002a 0x294e2128764816b 0x29c600a8019001e 0x2992115c65f0455)) (q (w 0x1f2c324810b021a 0x6400a800f016a 0x17342f8834e94cb 0x18843a781f3079a) (w 0x5400780190aca 0x17c629c810f0212 0x17c43a882fd12dd 0x14e400a800f0032))) (q (q (w 0x1a6c1f64a798faa 0x2a2453c83ec9513 0x1a7416882470eda 0x6440c5810b021a) (w 0x19244f68a710636 0x1d7c01380b50f96 0xb4600c8015001e 0x1f0a4d0c4bf1341)) (q (w 0xfb253cc9a118f6 0x29e653c87d51876 0xb3c12585f10add 0x197c4d086bf0f86) (w 0x27b418d81910316 0x54007875f0c92 0x20ac4a245f18032 0x12ac54382e109ba)))) (q (q (q (w 0xfb423180f50942 0x29e424d85f10faa 0x184453282d10ed2 0x1d7c3e580b514e2) (w 0x9c00c8015001e 0xad4123876c816b 0x15943e342d18552 0x2ddc2e387a50b0a)) (q (w 0x10a43e183cd0be3 0x29ea532c5a30a72 0x12b43534a71856a 0x168c3ec84290f86) (w 0x641684a79816a 0x42c00a800f021a 0x1f2c29287d914f2 0x30a168c0b5004e))) (q (q (w 0x31ec6758b4701c2 0x1db40f287cf0f62 0x15943a885870496 0x9343d785c70f96) (w 0xf345bb87a51822 0x6400780150a72 0xb5c58180c294f3 0x161c3d78a5914f2)) (q (w 0x1db43a8824d05fa 0x7943d2824b0aca 0xf346088b770b8e 0x1eec30884290f86) (w 0x29943ea82d10456 0x3c3af87cf0f62 0x542d185390032 0x1f2c01380b50a4a)))))) (q (q (q (q (q (w 0x8ae29c85f08187 0x2af4189866507dd 0x7cc2e485830a22 0x642b286270e9e) (w 0x43c0848015001e 0x194c4a242d18a72 0x161445b85c9111a 0xf241e182d10ea2)) (q (w 0x3c00c85b50456 0x14942d18539002a 0x8ac4d787d88457 0x1f543b283970c1a) (w 0x30c3df879b000a 0x1d7c0138539016a 0x1f2c00a800f0032 0x2d60f9892a804f))) (q (q (w 0x158c2b387510e9e 0x30e00a800f0032 0x8ae00284310ec9 0x3c00c80c31482) (w 0x291c3d740c3802a 0x1bac0ba824d03b6 0x42400a800f0032 0x1f2c06185390216)) (q (w 0x1bac1258a6285a3 0x3c00c80c305a2 0x30e01387cb002a 0x1e6c168c42b0ed5) (w 0x642d180c30faa 0x30e0138015001e 0x1d421f7c33513d9 0x1d941cb888f116e)))) (q (q (q (w 0x19443e58109000a 0x6400a879b0faa 0x27243ea4525801e 0x541f787bf0f36) (w 0x17c63e5800f0032 0x1db2292c5390a49 0x1494297864b0be2 0x42c00a800f0032)) (q (w 0x1f2c1f787bf021e 0x14bc1ab853687df 0x30c1f787690c86 0x43c08587cb004e) (w 0x9e00a800f0032 0x1eec061c5430009 0x32321abc0270862 0x1f521f7c10f0212))) (q (q (w 0x6400a879b0b0a 0x2640804525801e 0x23e439b8701022a 0x27445c883a90e66) (w 0x13f418085e10ca6 0x14945588679111a 0x141c4c18b050382 0xc8c3e787b109d6)) (q (w 0x15243068005072e 0x543cd87d50c62 0x1682080c00f0032 0x189c1f7850f0626) (w 0x4240c281010f8e 0x15240028765021e 0x3c00c80150f36 0x11f42e186968203))))) (q (q (q (q (w 0x2e441d4870b0e3e 0x178432980b70ce2 0x1ec433c867d0bbe 0x183400283230f9e) (w 0x543cd87d50a92 0x1f0a0c2c00f0032 0x29745c884cd085e 0xd3c28e85df0bca)) (q (w 0x6142c1851105ee 0x189c0878109072e 0x152400287650f8e 0x6400a879b0faa) (w 0x16fc1918631001e 0x160c28882f7069e 0x4243e38627030a 0x1d941cb8323021e))) (q (q (w 0x1e6c3ea8549000a 0x6401383570ebe 0x15aa0c2c015001e 0x1d7c080818509e2) (w 0x54007801906ae 0xd3a080c0270a2a 0x1daa0c2cb0d063e 0x5400c800f14a6)) (q (w 0xc7e07d8b168627 0x6400a89f30039 0x276a00ec273001e 0x177c015823f154e) (w 0x29744f484030bc6 0x184431884630f7a 0x3c214876a86af 0xd5c3e180150032)))) (q (q (q (w 0x7405982a10faa 0x9343a7854b028a 0x424086822f04e6 0x1ea40808313004e) (w 0x6400a800f0eda 0x152c12687a4803b 0x266403e823a8213 0x1ccc49386cd0312)) (q (w 0x279458283270e6e 0x27fc27587cf0f62 0x10ac3db43578c62 0x278c354854106ae) (w 0x13ac126874f028a 0x189431487d50ea2 0x643b5876d003a 0xc4c3088015001e))) (q (q (w 0x9c3d481090202 0x137a00ec7a90492 0x3c16841098552 0xb6a168c0150032) (w 0x4243ea810f0ada 0xb443af89c70f8e 0x1934123824b0e9e 0x9c28a810b021a)) (q (w 0x5400780190ed6 0x42610c831307f6 0x124434c859714c1 0x6440c582ce8217) (w 0x436080801d0212 0x195c28e83a311f1 0x144c2d2890f0bbe 0x43e3e787b1056a))))))) (q (q (q (q (q (q (w 0x34c5a6805b0ee5 0x15f43e180b10566 0x1e24248810f0ed2 0xa0c13a82810faa) (w 0x6444bb8273050a 0x150c584836906f2 0x3c3b681fd0c62 0x268a087c019002a)) (q (w 0x1ec412b86d30296 0x16c4cd41918f9e 0x62c0ed81f70ee6 0x7f45ac878906ca) (w 0x74084876d0626 0x6400a800f0202 0x2240478191122e 0xc4c0fe8b09021e))) (q (q (w 0x74084876d021a 0x9c31881010ed6 0x43600a800f0032 0xddc2e9842b0685) (w 0x3d41f6410f802a 0x1db43b582b305be 0x5400781010212 0x235a0c5c01d0032)) (q (w 0x169451f871705b2 0x28f447c87cf0f62 0xa0438787b1056a 0x10a43e18b0904ea) (w 0x7f401383130c62 0x62c3e781090eda 0x3c00c81010ed6 0x64a0c8c01d002a)))) (q (q (q (w 0x16bc39c41938112 0x145408787d90322 0x42421487c30eda 0x1dac0868027003a) (w 0x5400780190202 0x13741e388f8821b 0x1ec44df80f514ae 0x10ac3af87cf0e1e)) (q (w 0x1f0c584810d0736 0x62c13a82810852 0x74084876d03fa 0x9c080876b0626) (w 0x5600a800f0032 0x100a00cc3e70805 0xafc56c401d8f7a 0x406074834e804f))) (q (q (w 0x42617c858b1165 0x43628f832d0a39 0x1ada087c45715f5 0x1fec33b418b8d8a) (w 0xe4c1c580748323 0x184400e41f78632 0xad44ae8b72803b 0xb72168c60d0ca2)) (q (w 0x3d460942db84ae 0xd9c1b683730852 0x126c2104313802a 0x5417982f1164a) (w 0x10a460983130c8a 0x541b9836706da 0xcb42158718865b 0x541b9836706da))))) (q (q (q (q (w 0xd0e592875e865b 0x1dba1abc58b0ced 0xbd429c85430a66 0x4221bbc01505e2) (w 0xd0c609410988da 0xd9c18984290856 0xc4e00a837306da 0xdb41b9842918b5)) (q (w 0xcb43b4831306ce 0x1c8c5664313802a 0x2b32196c5390a9e 0xd0e2a7832d0c52) (w 0xc4c573855d0455 0x541b9836706da 0xd9c1b683730e32 0x128c47c4397802a))) (q (q (w 0x136c0dd846708ae 0xea62e385cd09ba 0x269c147811d0349 0x10c438c43ed8c3a) (w 0x541b3836d06e6 0x4ec638876c87df 0x18cc2a183770152 0xbbc56685f9000a)) (q (w 0x1d941cb874f05e2 0xc4c1f7898915ce 0x541b6836706e6 0x14316832c8153) (w 0x1d9457382ef05ea 0xd9c1b983131312 0x2a4278801506da 0x12054c3ef0432)))) (q (q (q (w 0xc4c57380a90a72 0x541b3836d06e6 0x102a054c3ef0eca 0x8aa196c62b08a6) (w 0xbbc05487af0686 0xc4c573879b05ea 0xd9c1b683730e32 0xbf403d40a9802a)) (q (w 0x29bc2f18a5c80f7 0xd0e2d286708457 0x14dc29681550add 0xfa4664841486ef) (w 0xfbe2178c12872f 0x127426a451f88ae 0x147c2178c13079a 0x1d9c2ad80050eca))) (q (q (w 0xdb41898ae70f36 0x2a400a837306ce 0x7845e281688a3f 0x159412a874f064a) (w 0x103c176876f0bd6 0x1c84088847d0646 0x30cc31387230a22 0x2b342c1858b0946)) (q (w 0x265c33d867709aa 0xbbc172874d05ea 0x156c00287650c1a 0x2b9c319879b0ece) (w 0xdcc1b3836d0626 0x2a41e6851f002a 0xc0404c876c83c3 0xc7460c8377082e)))))) (q (q (q (q (q (w 0x1c2447c876f099e 0x168c0dd88fb0752 0x16142e385cd1996 0x102c2f686270ea2) (w 0x119c19687af134e 0xbd41e681e108a6 0xbc417782e50e9a 0x1d94306834505e6)) (q (w 0x1e6c3b3855b000a 0xd9c1b6831315ce 0x147c054801506e6 0x156c002876507de) (w 0xd9c1b6831315ce 0x786054801506e6 0x2b9c05483cd1675 0xdcc1b3836d0626))) (q (q (w 0x143b283ef002a 0xc4c57380a90ab6 0x541b9836706da 0xbc6315840a85db) (w 0x23e4267831d1721 0x173408e81bb0752 0xf3423384fd0b8e 0x10bc3138c130ea2)) (q (w 0x1834172874d0816 0x19542f085df0a3e 0x1e6c3b381e10cda 0xbb422982f10f5e) (w 0x2a42ad80050eca 0xd9c1b6831315ce 0x5417782f306e6 0x33bc1b8870c8153)))) (q (q (q (w 0xc94149867883c3 0x173c4af42938e1e 0x23c09142e58bc2 0x9d40ff8225044e) (w 0x236417e885e85db 0x2432177c4cb085e 0x482178cb59011a 0x19bc37887e10e06)) (q (w 0x1c0c086d111f2 0x326a001c2590006 0x118c451400783e2 0x10020f8c0a50243) (w 0x137212cc61b11be 0x29a2179c3c708ce 0x178c45b42f583e6 0xd9e0fe8a3a865b))) (q (q (w 0xdb60d1819d05c5 0x35a1b9c4490161 0x2b7a067c0cf04ce 0xf0c1e4873708be) (w 0xf0c28c42678d9a 0xea62ef8b6686ef 0x13721f7c0f116c5 0x192207c4631056)) (q (w 0xad4487406583b2 0x105e1e68b7683b3 0x25ec517804d0661 0x1112224c3cd0abe) (w 0x66429d445f8582 0x147e3078589166a 0x2422292c0851349 0xb4369453b8406))))) (q (q (q (q (w 0xb9617289928a83 0x7ae2af81eb0b99 0x14b4297804902e1 0x5c62ad87fc8093) (w 0x1ffa032c3bd00c9 0x10bc2b5c801000a 0x3d426e456d8852 0xac02089da8b7f)) (q (w 0x8fa2f8c4151162 0x17e62f483e71212 0x101a316ca211149 0xad43fb466f85f2) (w 0x1aa615a8aec8d2f 0x3b43168a4b11f9 0x3122316c28b0166 0x108c40146eb879a))) (q (q (w 0xdec18184d50ffe 0xc0e40683890702 0xc1c21183cd1005 0x1c0640683890ffe) (w 0x1734380842b12c5 0x1c2c47c871f0332 0x295427d802d0606 0x1fe417485ad0b56)) (q (w 0x177c3538b391012 0xe2416386a50cae 0x13c431d88af101a 0x1c065538b0a8607) (w 0xe2238cc4ad17cd 0x2e2c3ed47218856 0x1d3e10182608e9b 0xd423a8c2f9130d)))) (q (q (q (w 0xf4198475f8662 0x23e23b2c34f06aa 0x147c1848a17004e 0x23e2184c5a509d6) (w 0x67c280451f8942 0x1da60cd82e08ecf 0x2db44d883091681 0x20243fc8a11079a)) (q (w 0xc263178a3d100e 0xe623b5c60d1949 0x75c49243dd87ba 0x75e32f86b91046) (w 0xad42d2888315d9 0x1594094476f8c7e 0xe4c18c477389de 0x250c4cc43198062))) (q (q (w 0x23e21c9c2fd0b0a 0xab406f80e3158a 0xfac4dc4789856e 0xf0c3c4479b87d2) (w 0xa14525882d10ce 0x172c1bf8633148e 0x7cc2ae85c90b1a 0x256c2f189028f63)) (q (w 0x18cc46247b78c32 0x43e30a810e8f77 0x2bd2183c025060d 0x1b421dac341076a) (w 0x19a23e1c2b7055a 0xfcc4a843f787ee 0x122e24586988cd3 0x2eea3e3cc3d0fcd)))))))) (q (q (q (q (q (q (w 0x1f9a3e5c629025e 0x1a623e7c7e5014a 0x10f2272c69309ca 0x75c349838f0d7a) (w 0x197c31086b30d5a 0x1af4245443d8b2e 0x14dc19f83f911d2 0x91c3d98773087a)) (q (w 0x924277864b15ca 0x165c32f862102b6 0x1394245843487f3 0x10d41c78790887b) (w 0x10f435e88e90a22 0x13bc16687b30ee6 0x165c32f86210492 0x149c1368434859b))) (q (q (w 0x1884277850b11d2 0x197c21e426d8b2e 0x1af40d58b1e8917 0xcdc166826d0916) (w 0x924277864b067e 0x10820d5c5970c42 0x197c349843d0d56 0x14440fb806284db)) (q (w 0x9b435e81a911d2 0x1dc42b185b70096 0x6ac2998bad0a6e 0x192c1fc86090422) (w 0x18840ad824909de 0x892025c0170b2e 0x292a031c613106e 0x18c40687db1442)))) (q (q (q (w 0x182c35882468353 0x9b607887808357 0x180c12184c711cd 0x192c29b84090356) (w 0x6ae217842502b6 0x90e0318b770fb5 0x24b44eb42cd83f6 0x2ddc3f443f99702)) (q (w 0xfe45bb88fe8813 0x90c2ea85e30812 0x34c16682470552 0x6ac1cc83bf0162) (w 0xbc09a8187085e 0x2af428881110d7a 0x5c12482310c4e 0x168c2998539175a))) (q (q (w 0x56c277864b0a6e 0x61e05480150096 0x6ae3f384df10f1 0x1e5c3bf8487169d) (w 0x236443c829116ea 0x1426584290ada 0x26ec1338b768487 0x19f40148089043e)) (q (w 0x87e142801d0532 0x118c3c08b4f0f31 0xdc5ba821f08a6 0x2244e0421f8522) (w 0x118c4f4801d0056 0xa1410f800511b2 0x764148379006e 0x1fcc42d84171109))))) (q (q (q (q (w 0x1f6c20b8802843f 0x90c10f801d0ffa 0x14e427882310f42 0x158c4d585370b46) (w 0x2eb4277864b0a66 0x7612480a902b6 0x10a442f86330f11 0x2ddc60883c310c2)) (q (w 0xa143db8a4705c6 0x213443587ff03e6 0x20a400e88670fca 0x5c1bc8249030e) (w 0x14e45d680150096 0x14dc2d185330ac6 0x2a40ad84ef0c96 0x1ecc1088246803b))) (q (q (w 0x16dc00e859b032a 0x56c277864b0a6e 0x7600a80a9002e 0x6a407988491005) (w 0x1b1456086bb0552 0x20e40798798830f 0x1e32079c83705be 0x3cc4068803125a)) (q (w 0x1aec2ea85e30552 0x1bc3628ac1030e 0x267c1ee40f3885e 0x142429380f3091a) (w 0xbc09a81a70b36 0x5c12484ef0222 0xcdc19f80150096 0x189c054801d008e)))) (q (q (q (w 0x62a017c42f157a 0x166c29387b3137a 0x10bc01785110a1e 0x13bc3258627157a) (w 0x54025801702b6 0x15b2017c0a9003a 0x44435e80d700c6 0x142428581ad071e)) (q (w 0x17d410881950b36 0x18e12484ef03f6 0x1f9442687b110d5 0xaa42b681ab000a) (w 0x14bc2d18063048e 0x924277864b1142 0x54025801702b6 0x1b8419f802f086a))) (q (q (w 0x18e054801d066e 0x3ce3f284df10d5 0x26f435f84e30d6d 0x3cc00281aa826b) (w 0x92421a86e10ada 0x18c29381350552 0x56c325802f086a 0xcdc19f80150096)) (q (w 0x7612580a9003a 0x56c325833d16b9 0xdf466488f8805f 0xbf43d3404b915e) (w 0xb742e086a280c7 0xa1432889e70c5e 0x6e41bf88f881e7 0x2a1c17182df0d02)))))) (q (q (q (q (q (w 0x2d1447c4135953e 0x178c48c4187855e 0x136c22b8bae8317 0x75a0d3cbf709b2) (w 0x6a624486210d82 0x1c843fe855b0ad9 0x20344d788008357 0x67433c41ad8712)) (q (w 0x238a10fc28905ba 0x1b9a121c8ad038a 0x120444442478a86 0xabe2b2893a84cf) (w 0x332a166c6210e85 0x18ec59c43378c32 0xbbe21482ee867b 0x325a013c63b004d))) (q (q (w 0x54394437f8c2e 0xfe62aa8b1c87bb 0x2832204c61b0f91 0x173c1d444178ae6) (w 0xd0e2a283428753 0x1d2a1d7c559075d 0x197c085443d8d12 0xa6630c82988217)) (q (w 0x9ba12cc2fd04b1 0x18fc380426f82f6 0xbb630f82ec8917 0x732168c62f05a1) (w 0x5ec05541cd8ab2 0x5ee2af858e8157 0x17e2246c6191375 0x18f42c042eb85d6)))) (q (q (q (w 0xba654c82e8898f 0x4d2271c63d0fad 0x57c02841359502 0x21ec5b9881880a3) (w 0x149e2ae87f289cb 0x2df22c0c3831381 0xffc0b282990b06 0x33a2c7c28505ee)) (q (w 0x22e22cdc41f0362 0x145c47145d58ae6 0x17e600a87b28a2f 0x110a31ec55b10b5) (w 0x1b8414881711316 0x110e23880bb143a 0x92c371831b119d 0x11c600284330dc2))) (q (q (w 0x4fa340c0110151 0x7f40b886290256 0x2f4c50e86e103f6 0x11c4299813b02a6) (w 0x110c374824b0dc6 0x2ec27786430c7a 0x18cc00a86e1143a 0x14e41f18611014a)) (q (w 0x1b8a095c433000a 0x1b84206896d1392 0x2ec50e84ef0a72 0x4fe00280a50c7a) (w 0x3160628c030bd5 0x4fc0ab84b90709 0x1b8405d863d0c0e 0x14e41f180a50c66))))) (q (q (q (w 0x4ae219812b000a 0x4fe40a82490ff9 0x2e609f85610171 0xa3c3b581a11261) (w 0x11cc4a7413f8c1a 0x194430683250526 0x55e385874106c6 0xa3e32984390cf5)) (q (w 0x3362149c0a510c5 0xa8406b4385878e 0x94c11e43c78912 0x158c470444384aa) (w 0x2192238c64909de 0x21cc344c0a500aa 0xd5e1c083568d27 0x1ac63f980550fc9))) (q (w 0x6f60de81c50a45 0x27da291c1450edd 0x317444245478a8e 0x142938bfb0256) (w 0xd67 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,11236475918051086274884515321050398507188598571027),(2,6980034645),(3,4026867729),(4,391858251249393671),(6,1040433780048076967),(8,119860593524869),(10,163),(11,119860593524871),(12,522468140014272531),(13,119860593524883),(14,631419243951217368773113823364),(19,69826370822199),(23,9408879933364500881543),(25,17614319690372888063741565640026431525),(26,1135033013669011589),(34,13825794191),(36,74357719601440902302056625),(37,1416267480566151740312447612972859512242757676),(40,9003042489464432959505),(42,16980287575),(46,114361021636623),(47,9408979013656687059101),(48,76774168810667520975085650),(49,3984965149814021595209),(50,16040190086),(53,981897982156111924),(61,309517654655852341341196984373),(64,8818588598565325815972),(65,100067639189659),(66,117661972979867),(72,76775866388575340004229286),(76,14647106643980540108804),(82,16979255381),(83,3691372576),(84,9798992004),(85,292185889532235221637280219140),(86,75566055071188231870718099),(90,68726859538473),(91,468425493705203782),(92,900812291497705524),(93,15436677225),(96,51131451834397),(97,6912925781),(98,166077403523367881697326399971855178416178),(100,9445872500154973249620),(103,9298149904035226034316),(114,5192928284428645734132113135296674),(116,262470492295739760873408970758),(121,69827377479733),(124,722992045481018437799791198212),(126,53330475032593),(127,15089819494550180372486),(128,17614380537603814786565167115988516870),(129,218259904036963),(130,224307217989731),(131,75566866777478066511208626),(132,563013730800607305),(133,9408979022451773505693),(134,6612357717889013334045957464637512),(135,563009333828001883),(144,9372080965826292457557),(145,10773348923201055662084),(146,10773348927599370608644),(147,3557163037),(148,9335097462319832473769),(149,15100207189),(154,2535588430354187641121376945274912),(155,69825901084731),(156,1026915284316102788),(159,572025875844210733),(166,262460819745340580137078677510),(167,572024230804701231),(168,10847144912193109417993),(171,172884213733444008428458626167940841947182),(174,609138438975003871658447847592),(176,4058770141607484596265),(177,9298203974170400030853),(178,68726725247029),(181,19275834343268471073869827253957967878),(184,109963243233332),(189,8032148671855894959514784274792489),(191,876585),(192,307041168527758110209454997532),(193,12819284141),(194,35667149065323535231688772),(195,172881056634397473912740679974149811339293),(196,1819512527802261548),(197,69827243204646),(199,57180980633648),(200,4949474988140540958171542181544028),(201,14647097636781151133702),(202,102266259734690),(210,554006529867948068),(211,20771337609746077662833545067477958688),(212,631425893670464097783578378397),(213,139103321882676),(214,117659824807988),(215,69825901322327),(216,130306893258909),(218,102266125434927),(222,4353900032386247680047),(223,123151745204264),(225,531454995955310607),(228,1148555905367113890),(229,105015105691788),(230,454916893577650184),(232,9335079445719279796381),(235,633902378470275654318923940002),(236,69825901346871),(239,9372085527155850346583),(240,14905541226990418739244),(241,385041),(244,563013729055580196),(245,486432745120440361),(246,168799329948897488836578025599462247989268),(248,9371513496330056687701),(250,53332153016352),(251,7822320315492031668356),(259,77078356093389130800840861),(260,9371986446864738533545),(261,633901772789241148365995319316),(267,6641530481409864146996),(269,6510313559),(270,756690507694317608),(271,563017031415742509),(273,32988905898004),(277,563000534983155732),(281,9003051565391419875492),(282,68727262249019),(284,34088551759894),(288,6715317457704702353462),(289,4686036009553142407215),(290,468418345805676589),(291,15436415081),(299,1819512527668027438),(300,3837377681477190885412),(301,138550612820022),(302,67623992123440),(303,626473226745166383066574463121),(307,1139534415615606868),(309,9445881518899099820187),(310,123154966773793),(311,14647246270964299276292),(317,38388006895679902000422967),(319,572024230804684847),(326,572016533283668015),(327,563013731471810620),(328,68725181423645),(329,1139536064278200407),(332,563000534983155748),(334,2150145887743171664255145149112326),(335,1139514621721690274),(338,262473816140686350512724017158),(339,631423777755100320911433457798),(343,1040457422299537541),(350,3726679198787932069917),(353,75868655510490963856244798),(358,9335097462319832735945),(360,69827377463351),(365,14905446627206236602414),(370,4612172462718655832137),(371,123314270960358154520010800),(372,2576158208575719640092998600474660),(373,19608263083720390231737777557818490884),(374,88255274563521079140515880),(375,123701836824645),(376,522464290582994973),(377,563003284903239712),(378,56627600605220),(381,67707926473140211601776782),(385,445696801817622718433490034740),(387,11953868503918762827785),(388,38218956027013194275467997678880088116),(389,11953940565911115702276),(391,2515281262251981731506388558430236),(393,118207298977924),(396,116561655931021),(399,572010483016982557),(402,37782953658532082238308398),(404,1013431426018943123),(405,14315123785353289572356),(406,68726255222835),(407,8523317289),(408,12027736550504854511622),(409,9408884439714182586569),(411,68726724976693),(414,69825297080375),(416,963883583378350214),(417,572013784102264905),(419,1144014372185038888),(420,262470492037476332792990400541),(427,563017031415865413),(428,3837314620635906121735),(429,4501275802401721557015),(430,59380607868976),(431,4685891863576123408413),(433,15053020595190753755202),(435,68723168157732),(437,9335128966624020021405),(438,7315234848),(439,58830852202569),(440,69825297104943),(441,121508518387858),(442,1148557008704381135),(443,2515281263158786803705049527107612),(446,69826236973103),(447,68726725238869),(450,436895898267099168),(452,139102583685172),(456,6510067760),(457,37783211976012154614128660),(458,10773348927599370608649),(459,37783285817035493674246214),(462,3136216737647807332357),(467,307040565356287043782079545372),(468,4612240018362937671741),(469,1112515015532159109),(470,69824827482185),(471,454916893577650181),(474,631424986976031819071848169606),(475,9445881505704490549431),(483,1139534412930850956),(487,53332622778385),(489,9335178535351274446865),(494,8523427191384123474089),(495,1071984270166769830),(502,68726255165485),(503,4161085457),(507,74357940935341589365407891),(508,454910296508121096),(515,50583239688212),(516,3984965150914137202761),(519,563003285440143392),(523,37480722248663321169739820),(526,1153060608667254972),(527,16913375373),(541,3691380765),(542,636377653311096785366848798888),(543,631424986976067842365201383472),(544,522469789684899860),(545,531458295094239254),(546,2535563671855448907461402672087084),(548,54168109884108101851208680145387290665),(550,122608030015634),(551,274854124593013465284138573829),(557,287232314694934548753382785030),(559,21104029996757394931255398484958101548),(567,17614319690372888063741565640496234533),(568,1040457422434017446),(571,11341840436),(574,802216581217963559589350285382),(581,3837386691972967055367),(582,2535571091334512887541831674511366),(585,9298167940976408625307),(586,3837377657284981751813),(587,1135030266232471708),(588,53332622876701),(603,9408879935013365555335),(611,257522661221307970811783872528),(619,47832917008403),(623,68723637919785),(625,144296839149656701945826493130459018575876),(626,9371909859826039488560),(630,1182081069604079713180101155827970467391127618),(633,262473513614020486333089488917),(634,8523669598),(635,5354813651073422274213364413546500),(636,563005485268770889),(639,4280099542543949438981),(641,3837377684775725768740),(643,495452590638293065),(646,1062977070777794724),(649,69827176489022),(651,314474553264254082973572980818),(652,20605184107796781495951768475314700316),(655,2150175607069564678944540112306220),(656,35667149065323534828748807),(657,572014334193360937),(658,74357940935338842264133787),(659,138549740404841),(664,486445939729866785),(666,572025879535558743),(669,2150098842696874520912291057254404),(672,14942173484365392265222),(675,572016533216559145),(692,9371648620261259255829),(693,963886880570277940),(694,123707138572340),(696,468412297619251205),(699,468430989786751023),(701,34088081924117),(702,1148557008301646014),(703,3837377684775725842509),(704,32946918257610494450909188),(711,70126146709430938404036629),(712,68726255427661),(713,423386197956911137),(714,13429788191944442740780),(717,1135037412990681245),(719,1139545411805610156),(720,138554371571884),(729,13503584176538181550126),(732,631421661618308076007863853201),(733,495452590436827177),(734,9335097462319832735908),(735,6510313552),(744,2515288693821337065024921461604380),(745,140202431144134),(746,98964436107371),(749,69825297277007),(760,2393557092255555653961277946167317),(764,140200551833772),(765,1153061708313116883),(767,60480387940425),(770,8560329703775375245478),(771,139651399532649),(790,98964435533853),(796,563017030140862524),(798,138551887888489),(813,24741763350557),(814,17614360195764021198591594200123359236),(820,76473634987712128990503090),(823,414377900130246676),(824,4058752127208774099017),(825,69822142816288),(830,68726725247036),(831,36876591371247083512586293),(832,981897982155833478),(836,139103656788055),(841,139103657705574),(843,819754096751271988),(845,69827377766455),(851,69826371108926),(852,69827176546359),(856,756672912958324776),(857,138546787311701),(861,1153061708313116862),(867,1751936540138848260),(868,382836208453361669),(869,1769950938648330244),(870,1787965337157812228),(871,563000536660877332),(872,1751958533056086060),(873,1823994134176776196),(874,1842008532686258180),(875,77078097897519443577815218),(878,15302197353),(879,3350793),(880,13423149161),(881,109963377451062),(885,53332488560669),(886,125359358812256),(887,631419546256495266526410383522),(889,3219749),(890,3252517),(891,98967321649204),(892,9003051565391755419781),(893,3350821),(894,1143967637505220663),(895,3252519),(897,59380607877161),(898,1769972931565568044),(899,2515281263158786803703400460992540),(900,1783483730447679532),(901,14352044320389790793794),(902,1819512527466643500),(903,1842030525603495980),(904,76170886956420413016080517),(905,1139514621251829917),(906,68726725247027),(907,53332018831392),(908,8523726945),(909,3350845),(910,12839492374438441771036),(912,139101711269940),(913,76171329691790631067287748),(914,3318085),(918,3252551),(919,1819512527735136288),(921,14942340130748496445506),(922,15053034108739421585474),(923,14610298737421724516418),(924,69826371133495),(925,3984965149812410720297),(926,15436906601),(930,3318109),(932,59380540940324),(934,810740298413490228),(935,4501284810151336271898),(936,4280081520999218651209),(938,100066833276982),(939,70126220505421030774784055),(940,307042076661112988414421516332),(942,9408979022453115682973),(943,6612323053149397508778612607746054),(946,807168341448901064183173947460),(947,35062833733974058477264941),(948,34088954470432),(949,69827377856572),(950,819735405523927094),(953,1139537714687090857),(957,113811198795911),(958,109960827248721),(961,633902378470208070085325897885),(963,382843355748802580),(967,6715317451105015078933),(973,17614035719307276279697861985073176582),(974,77380661434359820144066734),(976,876598),(977,563000536661000252),(981,4612154448320146350157),(983,810728206269186100),(985,1148522920622260386),(986,262463237855265752722788368388),(987,68723033874473),(988,69822679752751),(989,17047404663),(990,68725651431484),(992,5192928283521803164900275335512086),(993,213862125658156),(994,68725584339004),(995,7895963125465462652936),(997,8449626711987857039533),(998,110016271317446433922424869),(999,1139528367697362984),(1000,454893802491338793),(1001,391858251249369095),(1008,563007134804615245),(1016,9445872513899338244253),(1029,307042076661112990063823175724),(1032,1491011),(1033,5838921781),(1041,633901773896676362166604251298),(1044,67),(1045,68725181653069),(1047,35062686146492527439945764),(1049,3837377668281373466665),(1053,19275956037725488262696618093675855876),(1054,77380661434355418943291554),(1055,1008898681883779112),(1056,29140279623709),(1057,68726255165481),(1059,20605265269624962039032705512294940713),(1061,5838921778),(1068,69826371084375),(1076,981897982156251301),(1083,69827176611887),(1089,4538430527368699109414),(1094,563013732343971899),(1098,77078245444448234050519202),(1102,563003285574426644),(1106,4026982429),(1107,463922444504809545),(1108,69823015288879),(1109,126456051867702),(1111,69827377741879),(1114,69825297276990),(1115,68727664844860),(1117,990911775326224524),(1118,67624126308374),(1119,69825297047574),(1120,51682885394454),(1121,531458844581601302),(1123,609138438975003871660595593416),(1124,481942341511979081),(1125,69827377725500),(1126,2251609936497483573855380341899308),(1128,98961684234292),(1129,9408979022453115945148),(1130,6443139144),(1131,60480052396080),(1132,6443155528),(1133,123709420126280),(1134,15100198984),(1137,572025880072536158),(1138,30240126828564),(1139,77078319285472674971369662),(1141,9445881522748867313852),(1142,100061195862070),(1143,69827176415287),(1144,69827377872958),(1145,30240126607365),(1146,3099179117818564100100),(1147,69827176415294),(1148,262470492037476332793191841836),(1149,33551491928950896100589612),(1150,3624304680),(1152,4280059002999605207060),(1154,4280113056093489889316),(1155,3837251556495415623687),(1156,2150098843603716459575852614696964),(1157,9335052421375286984858),(1158,522464290582978580),(1159,69825901346878),(1160,9445872513899069612189),(1161,1153060608667254963),(1162,9408979014206778474653),(1164,69822679760934),(1165,2150145887743282344719585862893574),(1166,495449290224042025),(1167,743151116342337574),(1168,8523218976),(1169,8523620400),(1171,32039670540121858879045636),(1172,463926290647785513),(1173,563010433339228201),(1175,10773389486384832880644),(1176,522450545815232548),(1177,1071983720276877513),(1178,37783211994028203464687652),(1179,46733808017437),(1180,47832447107091),(1182,531458844581601318),(1183,69822679785510),(1184,69827377872990),(1187,75566866777478066511241399),(1188,9003074085041039228997),(1189,3837377660034230853670),(1190,454892702644117542),(1191,69827377856604),(1193,59380607877137),(1194,1026920778988101686),(1195,4161085472),(1196,68723033899040),(1197,68727664967725),(1200,74357940935341591244529842),(1201,8412616116498780954676),(1202,8412616117598292582454),(1203,69822679785494),(1204,1918587496001439842308),(1205,454892702174257172),(1206,574474002033391393988452622470),(1207,468427692459999300),(1208,35667370430758767011749926),(1209,9408965512754617892927),(1210,4612172464368527114300),(1211,32989040254996),(1212,563007134804648013),(1213,454910296977907782),(1214,454892702778163205),(1215,55528894308390),(1216,990895282651799685),(1217,463926292795432998),(1218,69825297104947),(1220,9335034403677772824780),(1222,5838921766),(1223,9445881522749001547966),(1224,531454996156563478),(1226,531472589483565078),(1227,68727664844892),(1228,454910297112125460),(1230,75566940623001156706558099),(1231,67707446857794295153434766),(1232,1148557009174143191),(1233,64874877460518),(1234,9076897086833086128283),(1236,936835043887792261),(1237,14228553845),(1238,9003056068993060470893),(1239,8523849815),(1240,69825498570814),(1241,463918595744276548),(1242,9408884439714182652111),(1243,414377899861377029),(1244,17614096554155175573891340048665821190),(1246,138001461469350),(1247,123314344747336099095494722),(1249,31435871762645741338026025),(1250,463901001410486280),(1251,3800484189480675614761),(1252,69827377684535),(1253,2656412220204165152772),(1254,69824827285557),(1255,563007134804508708),(1256,463918595878494230),(1257,468430991934283783),(1258,69827377741886),(1260,9076843046387409870919),(1261,1918587497101152796676),(1262,126457259827241),(1263,1035944471051493460),(1264,522447796901879828),(1265,3837377684775725506565),(1267,68727664902197),(1268,563003285440069692),(1269,563000534513369133),(1271,9335151509363517784252),(1272,130300517253180),(1274,9445881521099733065791),(1276,6510051383),(1277,9408965512753543241791),(1278,1139534415614607388),(1280,9335151509363249086587),(1281,1139528367697477686),(1282,8523317280),(1283,8523259933),(1284,572013781216305199),(1285,572008833883758630),(1287,14942340133497879494722),(1288,1035926878865449012),(1289,17047142463),(1290,4161011729),(1292,139653278580841),(1293,125356540239926),(1294,15302459497),(1295,1026930678417924150),(1296,98966516506685),(1297,109963377180735),(1298,8389058589),(1299,4021858607171692167176),(1300,454896551270432809),(1301,4612240021110173220910),(1302,4612172464368527310884),(1303,468427692459982856),(1304,139103254085719),(1305,126457260343401),(1306,2150190453584585897409895756611588),(1307,9445881522749001416894),(1308,69825498677280),(1309,68723033915428),(1310,572022030372397118),(1311,15053020599039849799746),(1313,1144052852139499615),(1314,53332488708128),(1315,68723637919792),(1316,9445872510600199241851),(1317,4026867744),(1318,495453137709432877),(1319,463926291520200745),(1320,633901768398830479986183807017),(1322,32946955232168386186657838),(1323,53332421550112),(1324,522470889196527684),(1325,3691380768),(1326,68727664771132),(1327,9445881522747390746814),(1331,1000287592003346619396503273478),(1333,3837386691973973729321),(1334,9445872501804106219677),(1335,32988906012692),(1336,69826370789398),(1337,995359295028215828),(1338,531481384569970729),(1339,69826907979835),(1342,53331683303456),(1343,123314344747334449425301536),(1345,311994441502579288907440308268),(1346,30239724142614),(1347,68727262117947),(1349,9408965508355497582782),(1350,4353900032388126597161),(1351,572024230804594735),(1352,2576170584952838601561957374214188),(1353,572022030170726447),(1354,292188911514702318741695545364),(1357,224857241894961),(1358,126455917649972),(1359,563013731270107168),(1360,626473226745130290490632544289),(1361,37783211994028203464949828),(1362,6510272585),(1364,454892702778335252),(1365,486445940870815785),(1366,9408979023553500029150),(1367,35667149065323536305479753),(1368,4280131071041889673284),(1369,896273505350877192),(1370,4353895502397200211990),(1372,8523595835),(1373,468414496172703761),(1374,1031444175731146949),(1375,14315123807345938309124),(1378,531476439183843350),(1379,531458295094239270),(1380,8389091360),(1383,3099179116718851145732),(1384,752158315597078536),(1386,9408947493956987895931),(1388,572022031244574779),(1389,1107989974220161063),(1390,53329871052829),(1392,1819512527466668073),(1393,117110068740148),(1395,981902380337037398),(1396,522468140417458244),(1399,70126220825214540153864254),(1400,906210193905181372407999758382),(1401,563007134804607024),(1403,9297978721614351212598),(1406,68722698330144),(1407,990904630581108881),(1409,3837359659931050475552),(1411,53331616145440),(1412,56628540227631),(1415,896324634722041929),(1416,5922750837791199965689772211765252),(1417,454896551404675113),(1420,851235858467405865),(1421,563007134804508732),(1424,8744279165676485886020),(1425,65894242622850078675615876),(1426,53332622778400),(1427,531481387455864905),(1428,8523669601),(1429,56630687899703),(1430,42540427933790804372825411950757920852),(1433,13503584176538181550119),(1434,69826236964912),(1435,14905446623357140467741),(1438,6510272592),(1439,454914145604223049),(1440,2515291169097210980392989583048770),(1441,454914145604149268),(1443,34088551882774),(1444,68725986992195),(1448,3691421718),(1450,450577),(1451,522446697188794388),(1452,46732801359901),(1453,46732935602205),(1458,6510010416),(1460,572025878663061559),(1461,562982942461566996),(1462,69827377815614),(1465,69823015346224),(1466,60480119447569),(1467,60480119504937),(1468,968378385771675814),(1473,4612208489316181753924),(1474,6510067772),(1475,6510329936),(1476,4161241129),(1477,6510067753),(1479,4026925085),(1480,51682885648454),(1481,9335178535360133562461),(1483,6510051369),(1485,68723637919776),(1486,981901280825409620),(1488,139652338819167),(1489,9408911461862038323398),(1491,14362787959),(1498,423386197889835030),(1501,73752924623204367514050724),(1503,16040902799),(1504,76473782561670216627486877),(1506,57179973738535),(1511,262474118076966323544475885574),(1512,563007134804705316),(1524,15906668685),(1530,3691421734),(1531,53332622811168),(1532,252559716987521837668862312452),(1538,531476438915366919),(1540,8412679160296561352741),(1542,1319590975911280644),(1544,495453140125556784),(1548,3837359664329499680836),(1551,2150173130585465956269840052797468),(1552,19275834343267866352692088810019897350),(1553,4686022498755199959119),(1555,4353854987594686390345),(1558,55528894382125),(1565,68725987065941),(1567,9076870068535266394151),(1568,1071983720276615337),(1569,4612208489316181753876),(1570,572025878663061566),(1574,73753182900152593737392292),(1575,9076870068535266394247),(1576,6308945975),(1578,3800484190580187258921),(1579,3726625148993387438100),(1582,6510272567),(1583,69825498677328),(1587,8523538487),(1588,9445881521099197178046),(1591,6375833623),(1593,36876591452319023966339091),(1594,468400752277233669),(1596,4686004471159463534630),(1597,6510329929),(1598,35667591602512827207032873),(1599,3394583752918373408805),(1601,4685941425714160394281),(1602,4280113054993776877613),(1604,1842030525804879918),(1605,2150190453584401461496005454520324),(1607,8523849822),(1608,8523825246),(1610,1319612968828518444),(1614,40877614981331973973583634390019547172),(1622,486445939528638512),(1623,12684083241),(1624,563003286044237904),(1625,217710416355372),(1629,69826908110907),(1630,59380607868999),(1631,36876591452319023630835731),(1632,157908632449298982912766683067547977613332),(1633,119988322814690197361541124),(1635,29140078370836),(1636,563013732344258651),(1638,13429788191944442781740),(1640,2150158270771006118243477641109550),(1641,4161241133),(1642,8389115949),(1646,262470492037476332793393225777),(1650,262474118076930293647676858374),(1652,4612235521360984342605),(1653,468426593351049284),(1659,4026925103),(1664,1148522370866495654)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2462271cb0909c5 0x2c9442d46b79212 0x1b9e21788848d7b 0x21e43738c5d04b5) (w 0x114c06846e7884a 0x21ac24c84d90f3e 0x66c0c046e98dce 0x2a1416f84430e03)) (q (w 0xacc31a80f505c2 0xf941f380e88e53 0x21e23a0c4070806 0x1b9c43586b30856) (w 0x19cc32d81868e87 0x61e24c80fb0952 0x4f44fc87011245 0x61c5218ab91416))) (q (q (w 0x226c2148885147a 0x1acc43c8219108a 0x21ac12687f30c5e 0x1d0c42d82b50dce) (w 0x1baa0c3c25b1146 0xfc4ed449988ca 0xbfc0c08443158e 0x100420181dd03ce)) (q (w 0x134426682df05c2 0xd52266c6110c6a 0x1cdc07486cd009e 0x128425580950136) (w 0x211444d84cd0e52 0x1d4410c87f30932 0x1844126852704b6 0x3aa266c6e710d6)))) (q (q (q (w 0x76c05183bf00ba 0x9cc17086e909b6 0x3f43c289f901ea 0x176126825b0fe6) (w 0x3a40278ab30841 0x1334255892707c2 0xe1404a809b0936 0x3d43948a5700ba)) (q (w 0x1acc43c86451136 0x149c0c3825b0932 0x1b9c435824d0fe6 0x221412d82b30432) (w 0x174215885a80bb 0x1b9c43586b310f2 0x1acc214887880bb 0x17602e86e710d6))) (q (q (w 0x28e307853d1561 0x101c4cc8387124d 0x79c57e40eb85fa 0x61e62e88fc81fb) (w 0x79e328861512b5 0x24142f5800304b9 0x18c427585a911f6 0x1cb415e807d0892)) (q (w 0xd8c39b89270daa 0x25ec52c83a501d6 0x162421287ff05fa 0x1c0c5bb804d0b0e) (w 0x20241e681cd075e 0x1c843fe85530ff2 0x20341c4840d0c1e 0x6ac406400383e6))))) (q (q (q (q (w 0x200c2a9856c80fb 0x15b440140038006 0xea42698996839b 0x71418382e105ba) (w 0x1c7c59985b302da 0xf34399870b0ec2 0x16143fc8809021e 0xc3f083a103e6)) (q (w 0xcc27e425b8aa6 0xb742ef8653038a 0xe8430a888d116e 0x1c0c3f081f31256) (w 0x1ff2019c5530b0a 0x1a7412d8803085a 0x1ffc38181f31256 0x9762a980030b0a))) (q (q (w 0xc6c1a58ad107bd 0xea41a6816c857b 0x307c47c89970382 0xd142b782bd072e) (w 0xa2c13c828904ba 0xe843f0825b0066 0x18cc49587030b46 0x20243ff84251002)) (q (w 0x154c0af84f10ff2 0xc40385850c2a 0x73212dc69d03e6 0x154c2c2806308c6) (w 0x109c401425d8006 0xaf61fd856b08c6 0x1ff41fd84270ad5 0x30ea1cbc55304ba)))) (q (q (q (w 0x193c2d186b50936 0x200c36289971256 0x9743fe82bd072e 0x19ac2a9864304b6) (w 0x96e0f98003100e 0x1f8447c8cc9191d 0x8d46118703051a 0x203c32881e70c5e)) (q (w 0x154c3fc880904b6 0x7cc00185850c2a 0x16140b0892a83cf 0x43c57187fe82c3) (w 0x5843f088fb06fe 0xcc13c82890e06 0x16142a987f91012 0x8f2001c00303ce))) (q (q (w 0x1ad2019c641132a 0x12ac47c410f8bde 0x79e07a8a3882c3 0x203a12dc4291005) (w 0x20040d5880d135e 0x79a0d5c80304b6 0x203c3ff81e788c6 0x1a7c170425d8356)) (q (w 0x7cc1e68b77164a 0x2e407a87210ffa 0x203c0af82310e42 0x97440641ab8356) (w 0x10940d641ab8356 0x8c447e880f0356 0x6b611888fc8357 0x1f6a12ec23108ed)))))) (q (q (q (q (q (w 0x1aa001c25d0006 0xa363138abd1776 0xaf60ca81c9128d 0x97437b84310ad5) (w 0x26e42588414872f 0xbdc03b83590f36 0xe6c38887230f5e 0xc6c0ad834106ca)) (q (w 0x1fe44048ba30a5e 0x13bc3ed81ab0c96 0x8c405c856b0c4e 0x1ff4319838904ba) (w 0x26f41da43659002 0xd9429484ef005e 0x6ac1cb8003100a 0x12f4362402f8c96))) (q (q (w 0x744de86bf18d2 0xbc1a080130016 0xd941c4864b0a52 0xc40283970356) (w 0xa340f9891e8027 0xfc44ce82bd0cca 0x15ac31387db0f5e 0x6ac12e82310172)) (q (w 0x56409d83970f52 0x192c009853702b6 0x76001880509de 0x19940e481310519) (w 0x15b4362402f8f52 0x740178c690712 0x192c009853702b2 0x8c41cb80b90ad6)))) (q (q (q (w 0xc40284ef04ba 0x26a43c6401d8356 0xf3c592877701de 0xec41dd84c11006) (w 0x114c0c8402f8936 0x193c0e4840b0262 0xc5c01786bf0c02 0xbe313860d0f52)) (q (w 0x13c0268c0d0249 0x65c0f9816902da 0x1ebc03b83f1057a 0x5640ad801d005e) (w 0x1ea400985370276 0x1f6c0d5864b0ff2 0x1ff42778389101a 0xe5c05c856b0c4e))) (q (q (w 0xc402825d0462 0x7cc48e81cc8007 0x97411880b90fb6 0xe5c3fe80030b46) (w 0x4e21587fc8007 0x76210852b0d7d 0x1b12017c49b170d 0xedc35f80b98cbe)) (q (w 0xf345bb85a3005e 0x4c2b0864b0996 0x9743ed80030356 0xc0098561039a) (w 0x35a001c25d0fb6 0x288424180ef80b2 0xfbc16e877704e6 0xe2440687ff03e6))))) (q (q (q (q (w 0x4945c58802824b 0x4963ed87ff084a 0x2b2420781611875 0x1d32098c0f514ae) (w 0x56e12e80030552 0x49409584291001 0x97400182a90bf2 0xe0ad88030356)) (q (w 0x118c26e83cd0025 0x2a741fd856b01ea 0xfec2b5825b0006 0x27ba009c003153a) (w 0x168c44a82a30b32 0x25ec4b18b410c42 0x197c3fc87a9069e 0x2a7440183cd005e))) (q (q (w 0x203439087fd0006 0x27bc0d980d2824b 0x225416582a30162 0x114c32f87a90d7e) (w 0x1c843fe83cd09ba 0x2ddc47e40d39006 0x17cc1fa80d30b46 0x49418d85d30842)) (q (w 0xe1452b864d0462 0x1374229802f160e 0x1f440180f5079a 0xfec0018a9d0ad6) (w 0x4c40687210ffa 0x3d41e684dd042e 0x1c843fe807d1006 0x96a009c013101a)))) (q (q (q (w 0x203c00188071652 0xc54e856b0026 0x7d4400400387f6 0x234407a87ff084a) (w 0x4d426e40138006 0x200a017c46b0516 0xc3ff842f0026 0xc34d87f68007)) (q (w 0x1f615886d08027 0x93a069c3cd0b7d 0xf3462f41258006 0x196415f874e826b) (w 0x5862c681ea82b7 0x200c39080131019 0x14b458785088027 0x168c508864909de))) (q (q (w 0x1a8c2f087508323 0x13c431081911682 0x10944d587ff0ff2 0xc3fb8635147a) (w 0x1ff20c8c3cd101a 0x4d64018013026a 0xc3fb84ad0605 0x26ac0b881ab900a)) (q (w 0x7360098803084a 0x17fc162819d082d 0x284418488d7004e 0x13c42b2880703d7) (w 0x118c0b88461039a 0x1fdc09281350ffe 0x200c1e684250006 0x7aa0e6c0130ffa))))))) (q (q (q (q (q (q (w 0xf3400187f70a2a 0x7d6001869683d7 0x1ac38980af01a1 0x14bc19c8153001a) (w 0x2d042cb85a30a5a 0x1dcc0fa89b10322 0x7ac403864909de 0x11843fc87a909e2)) (q (w 0x1e340b8880d08aa 0x114c3ff846308ca 0xf342128125026a 0x73400987fd1006) (w 0x10944d581710356 0x2032009c0131006 0x4c4008389188a 0xc3fb82c71006))) (q (q (w 0xf1425184d48027 0xc62e87f680d7 0x3d440141359006 0x203423184d90323) (w 0x10943ff88030e42 0x1ff20d5c1351002 0x6ae40181ab18f6 0x73650a89fb16e9)) (q (w 0x76c36f818f05cd 0xd4c4cf82ff00a6 0xc6c19d8047069e 0x1012023c037079a) (w 0x3a436a8a2f0042 0x12ac3948095137e 0xf841fa87af006e 0x1fdc0d587f91012)))) (q (q (q (w 0x115423189ab0006 0x200421287ff1006 0x26c0744037826a 0x1ebc03b84ab0e52) (w 0x108418d8047069e 0x19140af8809006e 0x6ac24d8013101e 0x5c400187f70f1a)) (q (w 0x115423187fd079a 0x200421287ff1006 0xde0928777026a 0x7e40e585b90d7d) (w 0xdc4c080570e26 0x203432f81cd0eee 0xf3426e845308c6 0x4943d487fd02e2))) (q (q (w 0x126c009880f0c8a 0x200421287ff0356 0x4e401878d026a 0x20342318a9f0261) (w 0x1fe440480130e42 0xc3fb80a70ffe 0x4d440084251356 0x18b440640039006)) (q (w 0x13741e687fd0e42 0x1ffc401800308ca 0x64409a8801084a 0x1ffc09588008007) (w 0xe001842f0852 0xf242c585310cf1 0xde49384048027 0x2fdc26d819b1199))))) (q (q (q (q (w 0x1c645498a3d14ee 0xaec07a82e1140a 0x15e1d1851c808f 0x2b9a03bc4bd0191) (w 0xa4a064c4bd0982 0x81429d412580aa 0x21e4359886a8263 0x5c6052886c826b)) (q (w 0x16c40a48577038d 0x71a0c8c2c50386 0x70c2d881490f72 0x91c0024149858a) (w 0x70e1008c728357 0x71e319863110e5 0x73643d812b10d9 0x7ae3cb812b0f29))) (q (q (w 0x7d6573812b1739 0x7e6439812b10c9 0x21ba10bc33711f1 0x494438425b9462) (w 0x24141c1830684bb 0xfdc00d428d8e92 0xa8e1d983da8527 0x279a15ec3150021)) (q (w 0x161417242bf8bc6 0xa8e1c682a285cb 0x1c3a173c4890839 0xafc11343038512) (w 0x1e540528796860f 0x161430a89348613 0xcde41588f8862f 0xcee052889d0d65)))) (q (q (q (w 0xba1a0c4930199 0x1274562402f851e 0x161430a8aa2851f 0x28401486d286cb) (w 0x8941138c2d0312 0x204449e823f1272 0xe0e32081fd0462 0x894114809b1235)) (q (w 0x7f4118881112ce 0x20429742298c3e 0x1812006c00d032a 0x1ea040c93f0276) (w 0x16141b2839307fa 0xac4541407b8aa2 0x4c411c4365856a 0x4c61188811047a))) (q (q (w 0x321447c8a551959 0x177c32b85ad0b56 0xcf435286a70b9e 0xe2631d82311022) (w 0x1f4455481430539 0x7f413a8281129a 0xa760f982311022 0x5c00d83131311)) (q (w 0xc4e24284810022 0x22ea1c6c1b705b9 0xbf43f243978922 0x123c3cb43a98fc6) (w 0x460088b22875f 0x1a0210ec21d0fe5 0xca423d83b1802e 0x6c1d84329890e)))))) (q (q (q (q (q (w 0x4c42f384fe8037 0x127465843b1847a 0xa4c00b80108767 0x4c42c687148023) (w 0x124400d4017847a 0x9d467243b588fe 0x85610a829287e3 0xa4e39d837b0b99)) (q (w 0x2afa1bdc28516d5 0xffc33e43f78e16 0xcb430c8975044e 0x18dc28b432d8b0a) (w 0x102e1f18b8287ff 0x1f217ac14505e9 0x167c34a407d8556 0x4ac3f2440f883a))) (q (q (w 0x12d41628156885b 0x2504478802719d2 0x9e328860d10b2 0x11263f280050fcd) (w 0x11e31784ad008d 0x11de3c5821d1149 0xa23dc12b0fcd 0x115c26c420f841e)) (q (w 0x16b454785ca8903 0x226c02a88668907 0x279c0cc81a4890b 0xa04309836d05c6) (w 0x55c1e68160834b 0xf241aa436d91f2 0x1fc20d448786ae 0x1b340de879b018a)))) (q (q (q (w 0x33a4495834b069a 0x2a3c0a7848302f6 0x18342b0817d0b5a 0x13431783ad0ca2) (w 0x1c0a03fc829009e 0xc940bf836d0792 0x20a41d6856100fe 0x584137870880ff)) (q (w 0x12bc5c882430696 0x18bc03f836107d2 0x8bc001407f809e 0x8be312800282fb) (w 0xa121c62b0005 0x934001426f8c52 0x9261248002849b 0xa116c22d0005))) (q (q (w 0xa5c001420d841a 0x4be0978002852f 0x93a099c1330005 0xa84001424f8432) (w 0x20e10c80828543 0xa14fc29f0005 0x17c00143619222 0x7460e8800280bf)) (q (w 0x10f20efc21903bd 0x864067436d8432 0x106e10c85d4819f 0x166a21ec7cb0005) (w 0xf1c00142198432 0xe02e8002878f 0x176182890d12f9 0x153c174857f08dd))))) (q (q (q (q (w 0x1a942ef88b50c22 0xc1635385ad0b56 0xe76047839d0445 0x33241298a8f19a1) (w 0x23c43b58c230b92 0x18343178ce911c6 0x2e435d446f8ca2 0x182a05cc6430d7e)) (q (w 0x23e2249c667041a 0x1c0c0e283a10fc2 0x23e21d0c585016a 0x16141bf84450f56) (w 0x83414b817c8933 0x12762eb8882852f 0x1b4a181c2790605 0x24ba25ac909120e))) (q (q (w 0x13362c2858d192a 0x217a183c619060d 0x14d401344d198ce 0x13bc1378c4c804f) (w 0x136e05286b289a7 0x96227fc62f10ed 0x187c48045178ab2 0x36406d823c8a3b)) (q (w 0x50c04d823e81b3 0x8fe0898a2681b7 0x12562ac804f0929 0x3392028c56100a1) (w 0x116e22d816b0502 0xa1414183af10f1 0x1e5c1738878875f 0xb9e1398283050a)))) (q (q (q (w 0x27a203ec07d0655 0x118c36782850b1e 0x7040e2893c8a4f 0x3b43cb41c58c6a) (w 0x1364251802e8a53 0x1f9c3f4821d0f16 0x2a3441d402f8c1a 0x89c08981170bce)) (q (w 0x27c4286421d8446 0x14ae30686768947 0x39632f86af01c9 0x3ec3ef802f0fe5) (w 0x1fcc23587e90f16 0x1ac2017c4cb0166 0x4bc0be446b89b6 0x10bc0c387e88a63))) (q (q (w 0x6e41e288f8830f 0xb7c5fb84811592 0x3d459e81a512b2 0x1f7c3f784a7050a) (w 0x61c21787e908d6 0x61c21287e6830f 0x11ae3098b56830f 0x7bc11281a10b91)) (q (w 0x68c16e41a18502 0x1f8a240c1ef0b92 0x3d459285358856 0x1f9428a81ab0fce) (w 0x194c52e41ab830e 0x1fa229dc8f9088a 0x11ec0d5853d8852 0x61c3f281ab0fd2)))))))) (q (q (q (q (q (q (q (w 0xae615c83708357 0x27820ccc1991261 0xfc22d8ce500f2 0x246415c8ab9056a) (w 0x1f8a1b8c1fd117e 0x1b84224853d18f6 0x17c4621447b830e 0x1fa401785270816)) (q (w 0x136c1f1812b0c66 0x1f9430887e70f9e 0x11ec2b1842b030e 0x27a2017c1ab0fda) (w 0x171c16c85831292 0x1b841e68c1109ba 0x1f8c277852704de 0x61c3f287f308c6))) (q (q (w 0x149c12441ab8b46 0x11ee0c387e50fe6 0x253c33b8ad50fe9 0x154e0c387e50c22) (w 0x142417b86e112dd 0x149c13785530b06 0xc6c23d815d039e 0x126c0d5852d0a5e)) (q (w 0x1f8c32484ef005e 0x1f943f984630856 0xf342ff41ab830e 0x154e256802e88f7) (w 0x160c4f7836d053d 0x75c37083cd0b8e 0x168c2a987f50b6e 0x13bc017849b0f4a)))) (q (q (q (w 0x132c21587e30c92 0x27ba14fc1ab0c42 0x654124859906da 0xa9c05c81cf02ba) (w 0x126c3d287f503ae 0x14bc6278621005e 0x6ac14f84ad09de 0x14f4324802f0996)) (q (w 0x6ae23185be82bb 0x10f40ca8251082e 0x1e941ed83790716 0xf340c387e509e2) (w 0x11da0ebc7e30fd2 0xe642ca805b0cd6 0xf8400887530ea2 0x83424986d112c2))) (q (q (w 0x1444097819504a2 0x160c30884f10fde 0x30440f781e503ae 0x10a43f483cd0b8e) (w 0x1f8c2d18b750eea 0x16dc2da81870fca 0x192421585390fea 0x7dc0ae87a509de)) (q (w 0x10a43f48c1103b6 0x57429c8b750eea 0x168c0c3842b0fc6 0x144418c80748023) (w 0x160c0ed80110266 0x30440f781e503ae 0x10a43f483cd0b8e 0x1f8c2d18b750eea))))) (q (q (q (q (w 0x1fd42db85b5030e 0x13bc215815d0a72 0x75417d40118fba 0x3440ca820f0162) (w 0x6c4128850502fa 0x1e2c0c0865f0d32 0x9cc0ed81ef0fe6 0xb7c170846308ca)) (q (w 0x1e943f780a709ba 0x132c0c387e50fea 0x10ac3f1815d079a 0x132c05c80f50552) (w 0x14f401787f50936 0x2c45aa87748163 0x4612787dd0022 0x46008824f04dd))) (q (q (w 0x2e141c28cdd05c1 0x2c625084ab01ea 0xaa45a085a30171 0x12ac07a80b1070a) (w 0x13c43ef87ef0942 0x1f94124802f0936 0x6ac3f483cd030e 0x4421487e9079a)) (q (w 0x1f8c0ae85390fea 0x460c387e50856 0xbc21484ad0fd1 0xf9c65f40118022) (w 0x19c1938052825f 0x101c517834f0042 0x118417c83850db6 0xc940ce8b410e0a)))) (q (q (q (w 0x127c254847b1822 0x1f943ef87ef079a 0x1fb42d28545030e 0x44278802f0a7a) (w 0xb0409b87ec8043 0x120c5e2849c80cf 0xdf2099c5a50c6e 0x1f7c1e488f10eb2)) (q (w 0x5dc3f685a50a8a 0x8416484bb0966 0x13c4017801100ce 0x151403380210266) (w 0xb7a010c0110fda 0x12ec01740678ed2 0x4dc27f845e826f 0x16942378b6d0b1a))) (q (q (w 0x61c3f287df0fde 0x4de32880110fda 0x57625984bb06c5 0x2db412982c90e1e) (w 0x1f7c3f785a519d2 0x253c328867b0346 0x4dc0c387e50c22 0x4de00887ed005e)) (q (w 0x1c142ef872b0219 0x43631b8ad90d46 0x434099880b06f9 0x12ec2d282bb0902) (w 0x1f7c3f781370966 0x1fb4206802f09e2 0x91a010c0210022 0x34a010c0210022)))))) (q (q (q (q (q (w 0x10ac3f187f308c6 0x1f8a099c1870fca 0x402069c42b01a6 0x8ec04a809b0a36) (w 0x92412a87dd047a 0xb7c03380b1052a 0x1c6c2d186bf0552 0x118423289bf1682)) (q (w 0x18c40698455099e 0x19ac32f8a33079a 0x13c43ef87ef0266 0x443f6802f0936) (w 0x1f8c01087f50c8a 0x12ac0c387e50856 0x20fa008c53d005e 0x443f3802f0256))) (q (q (w 0x1f9a008c1870fca 0x61c3f2812b0852 0xbe0c3842c8043 0x2c632683f50841) (w 0xfe49e803f1185 0xf0426a81e5031d 0x48c37886d10e16 0x149c14c87510a72)) (q (w 0x18e42f086530caa 0x23c142861709e2 0x178c4f540d38d9e 0x34e142863901a6) (w 0x125c18c838f0681 0x4422985be8203 0x1f8c01087e9079a 0x187c0c987408043)))) (q (q (q (w 0x4ce21580208247 0x114c099821b0fcd 0xbc3f440118022 0x109c3f3402f8022) (w 0x8400887e9005e 0x1262010c6dd0023 0x256c11a837d1846 0xbe30d85850ca2)) (q (w 0x1734099c3cd06ed 0x15442c481ef00c6 0x26640c98248826f 0x176c1a3803d0e12) (w 0x1a9c1aa834f0572 0x16ac1e18ceb1976 0x1544317869d0752 0x1f9400887eb0fc6))) (q (q (w 0x5de3f787df030e 0x195c57484390d41 0x171c2e581e514aa 0x1b520cec61b1976) (w 0x8c0758b110112 0x1bcc274850309f6 0x192439587310a5a 0x168c2d287ed0eca)) (q (w 0xd3c01e831b033a 0x186c3ef87ef06aa 0x154420681870fca 0x14f20cec0110fd6) (w 0xea40bb819d079a 0x10ac3f181870ade 0x5de31780110fd6 0x10e408e88ef11f9))))) (q (q (q (q (w 0x4dc03185010cae 0x1fbc01781770b12 0xea4059861b0fbe 0x1f8c2a881870fca) (w 0x18bc00887eb0856 0xa41f38968805f 0x2cfc12c834f007a 0x114c1e68a2f1686)) (q (w 0x8bc5e086990fd2 0xea405987e50542 0x1fac3f18551030e 0xf3c029411d8022) (w 0x1b2c39b86db19d6 0x172a09bc0890326 0x1e1c1d28b0305b2 0x15441e6834f01d6))) (q (q (w 0x154430d8a59026e 0xdac20e41778b0e 0x122436089a10afa 0xd3c01e8176833b) (w 0x1720bbc551079a 0x28bc0bb805d811e 0x197c08e819d0fd2 0x1fbc2c185850fe6)) (q (w 0xea430d87df0f4a 0x1f8c2a881870fca 0x1fd400887eb0856 0xf409b411d805e) (w 0x29645178461069e 0x12fc1034137879a 0x1ec3f981370fd2 0x1fd43ef87a50fde)))) (q (q (q (w 0x10243f68063005e 0x13ec2f289990052 0xea430d811d0a02 0x1f8c2a881870fca) (w 0x1ee00887eb0856 0x1fa427c805f0fe5 0x18c229807b0852 0x1f9401787f5023a)) (q (w 0x10ac3f18551030e 0x1a62017c0110fd6 0x17e32785df1642 0x96203dc1a30ecd) (w 0xcc41fc411d98fe 0xbc36e8448833b 0x1122008c1870022 0x860c3840d0042))) (q (q (w 0x3ec26e83cd0a69 0x1e2c0c387e508ca 0x14f401087e70022 0xc4a008c0210fce) (w 0x1584483402188f2 0x215c464888a805f 0x204425a870c830f 0x319c43641a38462)) (q (w 0x6c6217885e8357 0x13da075c87501d6 0xb7c16e80f10b8a 0x1c2436582ab0db6) (w 0x10bc42f81930112 0x61408f80eb0442 0x122c17780a3120a 0x8c440884eb1612))))))) (q (q (q (q (q (q (w 0x184c31a8c2d02be 0x9742aa824d03fa 0x10c1fc40eb90ea 0xac41c6411f8076) (w 0x204408f8bf9030b 0x14c1fc41d58462 0x1c74170833101e2 0x1d1c15881b70db6)) (q (w 0x2fe4365811d0e62 0x2fd408f81d501fe 0x20445ad805d0112 0xbbc33584cb0462) (w 0x57c0d885550c26 0x1d140f081cc81e3 0x1c1c23a86c119d6 0x13ec2c1838705ce))) (q (q (w 0x266420385e507ca 0x89c13a842f10be 0x204417780f108d6 0x30b433584cb0462) (w 0x155412681fd0c26 0x3ae075887504ba 0x138c11b83eb13a1 0x131a078c2311022)) (q (w 0x135c56780f70b86 0x141c07882df05ba 0x212c07540f193a6 0x234a075c24d03fa) (w 0x26e207bc37504ce 0x28420980990602 0xa1c13b83b102f6 0x12bc26b82311022)))) (q (q (q (w 0x2840e883088143 0x3dc43683ad0712 0x12140f98b8904e6 0x315434982b30cd6) (w 0x158412e860f0c6a 0x8bc05280eb0022 0xa7458940a19026 0x5ee43a801101ef)) (q (w 0x59c175804107f1 0x96459f84b50da6 0x2f413b80c7166e 0x15841188811050e) (w 0x229404580870c6a 0x3ac008825d10ea 0xac415581a28083 0x140c08a81f30182))) (q (q (w 0x101c2f283e713c6 0x7443cb80411332 0x21d442f82fd02f6 0x442b0825d0142) (w 0x1d72020c42f01d6 0xb740e6830904e6 0x7cc1598c6701da 0xb8402a80410c42)) (q (w 0x932043c1f30566 0x2cac349408b83be 0xdd41338b2c8143 0x6ac310865f00ee) (w 0x5aa03bc0a500aa 0x8c440881fd0c26 0x1dc360808a817b 0x21c00880a10996))))) (q (q (q (q (w 0x9ec26d40778082 0x22e142832c810f 0x2a1c11584f30531 0x2c1c28f40a1850a) (w 0x28d429040c1834e 0x7fc1008117043a 0x89c11185dd0bce 0x14fc20440c78a9a)) (q (w 0xd3c4ec85c681d7 0xad407941678ab6 0x1e4c1de83b482f7 0x213403a8b5b0092) (w 0xefc1e6877d00e2 0x269406640498462 0x2d6c200879307c2 0x1a3c0248167109a))) (q (q (w 0xbdc37c861308a6 0xabc28585830062 0x542b28129001a 0x1884096823309de) (w 0x4ec16b893c8093 0x173426e81db02ea 0x142c2c1855b079a 0x18d427785650c42)) (q (w 0x59e57b881680e3 0x27ac49e82b10141 0x58a0d3c1fd0c32 0x1594277850f0c42) (w 0x71410b41ab825a 0x171c65e824d032e 0x74641485830b42 0x19d4246807916d5)))) (q (q (q (w 0x168c09d85c71322 0x7f42f6852d0a66 0xf40e884d30a16 0xc541a78a2f0636) (w 0x156c1e6816305ee 0x13bc0af8035109a 0x92c0b386351052 0x115c233812d0aca)) (q (w 0x1e6157846310ce 0x101407c83e71819 0xd3c5178137007a 0x226c414863d079a) (w 0xbdc188885b0c26 0x21ac00f84f102be 0x59c03c824d03fa 0x7e0d582af0496))) (q (q (w 0x76c2728b7302e1 0x21b203cca0302ea 0x1c4c1848b5b063e 0x190c501807902a6) (w 0x3c2b286490c96 0x9cc126812d055e 0x24fc2b4886c80f3 0xaf2048c0910276)) (q (w 0x263c51b85b50896 0x7f4048822681f3 0x4a4006818d055e 0x4b4277800f0aca) (w 0x90440b40918c26 0x54c048824c82a7 0x98c30580f90412 0x340c6829b04ca)))))) (q (q (q (q (q (w 0x9cc346868500f2 0x142c09482af001e 0x188411984ef0aca 0x6a03cc12d003e) (w 0x3540578525136a 0x11a443383488123 0xc245ad80fb08b2 0x8c4408839b136a)) (q (w 0x9c4304890a815f 0x149446386ad0d56 0x242a06ac6630d2a 0x19a41f984c30106) (w 0x24405782bd01aa 0x16f426582310d86 0x93401882af0df2 0x4a400686630d2a))) (q (q (w 0x8cc277800f0aca 0x1e42298621025a 0x8445bc4091803e 0x13bc0aa83dd12da) (w 0x35c0a940af8aca 0x3c0068091015e 0x159409484530016 0xc415784ef0df2)) (q (w 0x7c09686210466 0x1b0c34a409180f2 0x2442fb864301ab 0x114c00f862100f2) (w 0x29443d401f8996 0x1b8c002407990da 0x10d2048c819102e 0x132c15786490756)))) (q (q (q (w 0xabc265843481f3 0x28da0a9c6210df2 0x20c134890b0d16 0xaf433483f30986) (w 0x55631084ef136a 0xfcc48580f90091 0x54c15e86690106 0x3e4119800d015e)) (q (w 0x4a409686f9001e 0x2c310856509de 0x12422380d48093 0x132c15e866904ca) (w 0x198c057815302aa 0x3c006800b0df2 0x1884119850b0252 0x4b4277856501f2))) (q (q (w 0x1004038884c8093 0xee4309842107c2 0xabc02483390a5a 0x1be40a982f7003e) (w 0x4b407c86210466 0x332024c56509de 0x1e3c1f089a50536 0x205c30984070802)) (q (w 0xc400680af0092 0x4a437c823305ee 0x3c2b284ef0c42 0x7c09682af0016) (w 0x1594293400b81f2 0x20941578817001b 0x35a007c00b0496 0x58c13980310202))))) (q (q (q (q (w 0x2d643cf89f9006a 0x132c09682af0aca 0x3400781fd0016 0x69c0c280a0801b) (w 0x219c43589eb050a 0x7f43098635001a 0x13c40af800b001e 0x2e126801f055e)) (q (w 0x206c40b812b1031 0x3e2db82ce801b 0x254a00fc0f510dd 0x20f440c403187a2) (w 0x16742cb84c90082 0xb6a01ac7bf06d2 0x21ec39985ad0576 0xd400d80c9086e))) (q (q (w 0xd62d1883110ea 0xb7435282811521 0x1eec2d68ab90576 0x126c01a84c110f6) (w 0xd741df83c909ce 0x20c443a85c90b9a 0xd142c1855b086a 0xeec039403587f6)) (q (w 0x2062024c3d709ce 0x21ec12584f506e2 0x16c5f480c909e2 0x21d427380750936) (w 0x1c600886131062 0xc14368832b0449 0xe743098ab9130a 0x20e125881880eb)))) (q (q (q (w 0x1eec03a80e11186 0x44418887510f6 0x17b40e5882280eb 0x1b403a8aad0d76) (w 0x198421b85a30f7e 0x1b602483d90036 0x32c03a85fb08a1 0x1b403781b3081e)) (q (w 0x6c2d184370cc2 0xefc27083d90b8e 0xb64024858300e2 0x7cc16b81ef03ca) (w 0xd1421a803503b6 0x156c018877f07f6 0x1e5a01ac5290b06 0x21c417e82f104be))) (q (q (w 0xfc0b540498c26 0x8a415a82211712 0x17642f380890c26 0x7cc1d38c9080db) (w 0x1b440c824b0022 0x21ec361837d0996 0x1b62ef883110ea 0x1b044378aab026d)) (q (w 0x19ac2f2840100da 0xbc42ad883110ea 0x41a036c08f0c26 0x19fc2f5881903f6) (w 0x21d420083770cae 0x10c1a840719062 0x1c4493802f009a 0x1eec2a3869309de))))))))) (q (q (q (q (q (q (q (q (w 0x96c1e486c110f6 0x7cc555870306ba 0xbc42ad88750cd6 0x8840b540438c26) (w 0xdf415a8229007e 0x1c60fe80890c26 0x21ec00fc6c1003d 0x92c40c8ba700e2)) (q (w 0x21403680430022 0x20c443a808f01a2 0x1dfc02484f107f6 0x1a34341855b0062) (w 0xbc43cb85830d0e 0x1462021c613006a 0x2a841f2835d079a 0x1e1c203840505b2))) (q (q (w 0x21d433582f10086 0x1a1c2c186131062 0x10e01a855b0d06 0x23e432b844111ed) (w 0xb5413a828106ba 0x1b61be861305b2 0x192c6208adb0f8d 0x168c1a682a90d26)) (q (w 0x17242e682dd166a 0x2064309822703f6 0x261203ac55b12ee 0x1d416b81ef1982) (w 0x89c2f181ff1846 0x21ec3dd837d00da 0x156c309883110ea 0x1dfc024801f05f2)))) (q (q (q (w 0x1a34341855b0062 0x10c2c180350d0e 0x44038808280db 0x21ea038c83110ea) (w 0xd340b78221065e 0x1eec03881f30e06 0x10c036801f10f6 0xc43bf804909e2)) (q (w 0x1a1c34686830ab6 0x1a4200fc583006a 0x206201ac65f0d82 0x92c60440438492) (w 0x21c430782e7105e 0x2244030886c8093 0x136a030c8cb0f7a 0x2724006406d8816))) (q (q (w 0x214c043881c80e3 0x1203ac87d1122 0x10c440a40838aba 0x286628886e810f) (w 0x315c1fe811d1065 0x5ba057ca5105fa 0x1bfc08c894b02a2 0x35638484170197)) (q (w 0x9b2014c02911e9 0x8543b640f981ea 0x12dc16683330dde 0x190c31084ef0ee6) (w 0x14e44558a1b0eaa 0x10ac40a41018f5a 0x41e2be881b164a 0x286c083849b087d))))) (q (q (q (q (w 0xb5432f85830b2e 0x284c154864505a6 0x1b8c0058100820f 0x2e4558a1b0eaa) (w 0x1afc47c85a31499 0xf2c26c849b0942 0x1914080c4dd078a 0x114c32f88211022)) (q (w 0x154501411d8016 0x206c08e81299032 0x197c47586990d82 0x131400d411d84e6) (w 0x168c35f812d8986 0x191432f81070b92 0xacc169800b0252 0x41e2c182a91426))) (q (q (w 0xa046448a7f11f1 0x41c08e413781ea 0x118422a8137045e 0xadc40882d30202) (w 0x191432f8821055a 0x15f440d800b01ea 0x284c15982a90252 0x3fc53382ec8017)) (q (w 0x26fc39988f90df6 0x28bc1a7803d197a 0x171c0dd845508c2 0xf61e685cd03de) (w 0x1212083c369072d 0x12fc064411d89b6 0x5462bc841a8193 0x2a0a0a9c61903d1)))) (q (q (q (w 0x18d401f41558aea 0x18e2aa8062807f 0x1720b1c54d1385 0x15d41b2405d8c3e) (w 0x5c6142830682d7 0x4220bac5730999 0x5e417641098c2e 0x61630d839282f3)) (q (w 0xe0a00ec6430039 0x194413f418d8c3a 0x17e2e7805e834f 0x6420d5c54f17a1) (w 0x18fc0a441918c6e 0x6ce2c382928293 0x420ddc5650021 0x92c00841cb8ace))) (q (q (w 0x5ce0b9801083a3 0x4e2008c24d0021 0x57c2b7413982be 0x57e0af824e83ab) (w 0x2912013c005004d 0xafc51d41d788ae 0x103403b825a83c3 0x66308801883d3)) (q (w 0x5920f7c24302f9 0x18ec11e41f788c6 0x283c38641fb856a 0x21e43b5887a8403) (w 0x3ce15d80f2840f 0x2c6a104c28119a5 0x2e22108c87d0dda 0x92440d42158566)))))) (q (q (q (q (q (w 0x87604a87b4842f 0x2212115c3c9082d 0x8ce206825b135e 0x206c4c6813d0021) (w 0x79467b42378492 0x96c4428237050a 0xac4724237881a 0x2dc295402b805a)) (q (w 0x3e452d423b8b16 0x274463788a68483 0x9e414489088487 0x70c1218104848f) (w 0xc2c1ac86d307d6 0x20d4387870d0e4e 0x1edc11b860d1102 0x18cc04188d5050a))) (q (q (w 0x2214336858b0aba 0xab4082c40d04b6 0x103412d888509be 0x2fc60f41c3822e) (w 0x5c41ae83c90ca6 0x20d40e187030cf2 0x15740f9860d1102 0xa14525808311aa)) (q (w 0x2fe206825b110a 0x2974515818f184d 0x18cc14287bd02ca 0x88c63a810482cb) (w 0x59405f81e102a6 0x7cc041855d11aa 0x22141428237106a 0x164a05fc40d04b6)))) (q (q (q (w 0x28ec52389590402 0x7842c6858b02a6 0x2fc40981be820b 0x1cca0a9c011017f) (w 0x12c4101870d0026 0x335445e82e1031e 0xacc050884b013e 0x8dc3068881106a)) (q (w 0x96c442855d03e6 0x21842188851081a 0x296a009c1530106 0x4c40d40a183e6) (w 0xe82009c0bf0492 0x194c0088b89022a 0x220441a88b7062e 0x18342c282350a9e))) (q (q (w 0x28c2a08748817f 0x17241ae815513a6 0xb5416c870d09ae 0x16142a782350512) (w 0x2fc00941538c1a 0x2fe206825b110a 0x6341f680f119c9 0x1f4c05f8843054a)) (q (w 0x178c2f0802d11aa 0x20d445b83170422 0x1427882371102 0x4c2c2854f046a) (w 0x103412d88850c1a 0x2d44fa82e0805b 0x442fe860303e6 0x26405540bf83de))))) (q (q (q (q (w 0x11cc4288cc90602 0x273c51683810862 0x1c243a380bf0222 0xa2c144830302a6) (w 0x20d40168273050a 0x8dc11988871102 0x8d400288610d8a 0x4c2c286330a9e)) (q (w 0x103412d88850c1a 0x742055c217005b 0x221400980ab1086 0xb440d840d04b6) (w 0xb60a289708027 0x1ba055c5ed021d 0x235c0ed80730546 0x1cba037c5a3177e))) (q (q (w 0x295c592873301ce 0x1ce07a8b07070a 0x1ccc24d89730e5d 0xe1452b8b07164a) (w 0xf4c3bc806f01ea 0x206c40a8817079a 0x197c3d086450176 0xd52037c6c50c42)) (q (w 0x2074051805d02ee 0x205c0378965079a 0x1e8405d881b102a 0x1be0e88829103e) (w 0x1bc051c1d10251 0x215a037c0110d8a 0xaa439740bf86de 0x295c24d873314be)))) (q (q (q (w 0x3d45838b25070a 0x20a40378815102e 0x28c0df81d10f42 0x13e4069881c80df) (w 0x205440b882502ce 0x1e84037882903a2 0x4c437406f837e 0x1be03780108147)) (q (w 0x34e40b80051031 0x2d42073ca9b06c5 0x1ce118881100e6 0x1c5c52b8275026d) (w 0x288c42a82df1612 0x7f4118881100e6 0x1ce07a80bb017e 0x171c187851b016d))) (q (q (w 0xa0c64487350942 0x27e45838b2509ba 0x204431a89a301ea 0xf340fe8b090462) (w 0x2fc039884d10ca 0x912078c66b0176 0x3c4037410f8336 0x54e14289f881e3)) (q (w 0x1bc078807310d6 0xf94099835480e7 0x239420384050046 0x8c4408808f0056) (w 0x17141aa40f18c26 0x5e416e80eb05fa 0x1bc4384825700a6 0x1b1c36686d30db2))))))) (q (q (q (q (q (q (w 0x52c5a38209012a 0x18d44d182b316aa 0x3c458482311022 0x30820b2c1fd16b2) (w 0x824142808b012a 0xacc0b2814b168e 0x218443f88511346 0x204431a80731102)) (q (w 0x2ec0fe86130462 0x226a037c01100de 0x52c05e407382a2 0x2f631889a30566) (w 0x1b040d487f10191 0x39c5c7414b8cbe 0x7fc1c0845d164e 0x2d6449b851d0bce))) (q (q (w 0x5463188283011a 0xbf407585830091 0x5440f5814b04ba 0x3409a86470d82) (w 0x5426587a10852 0x20a4037812b0176 0x10a443a81648093 0x1bc09580bb0092)) (q (w 0x12421481f88093 0x22405e404980de 0xcb40e880d306f6 0x2ec142842903f2) (w 0x2372024c04900de 0x4403780490256 0x2f6214806e8093 0x217c03b81d1102d)))) (q (q (q (w 0x279c593832481d7 0xab42f085e507d2 0x18c419181bd0486 0x279c2e0867082cb) (w 0x5942f085e5148e 0x3ac43581658486 0x2ec432885f105a 0x16a40a640eb909a)) (q (w 0x49404e85071306 0x1d742f686210f82 0x1e54360865f00ee 0xa04141827510d6) (w 0x2ec0758273050a 0x213442f832310ce 0x2cac426407790ca 0x1dc43281ad102e))) (q (q (w 0x12405e885f00de 0xac4798a2e8093 0x2e00582e080df 0x10ac024407785c6) (w 0x2f61e28a7c813b 0xab409b80e705c5 0x2f4399872f056e 0x2f652b88290e2e)) (q (w 0x3ae43a80e781ea 0x4de002812590de 0x21fc3498527112d 0x4dc29c873d0a86) (w 0x10cc0244137813a 0x204c40b4049826e 0x12404e885f03a2 0xcdc2e640498022))))) (q (q (q (q (w 0xd8204ec37f06ba 0x150c34941378cbe 0x1e8c17b84a2829b 0x5c645580d282cf) (w 0x30e43f80c310dd 0x5e63188635103d 0xf60bb803d00c5 0x20744b2805d145e)) (q (w 0x204440a88211036 0x5de0c380e680c7 0x2f1402983c30339 0x1b1c5fc87310db2) (w 0x47c5a380950daa 0x18d44d182b316aa 0x2144029c87d00ba 0x14e40dd8176823f))) (q (q (w 0x14e42068515023e 0xf41aa411f8376 0xf603783cd05fa 0x14e40dd811f00c5) (w 0x39c40d40639022 0xcfc032411f9042 0x116022852f0a66 0x6dc01f806707e1)) (q (w 0x3d41598b6513f2 0x19e31a80659346 0x12408f80bf0a2a 0x5de42b80e6817f) (w 0x26b205fc0bf0ab6 0x22142e481730c42 0x116c4cf828503ca 0x14bc04a85a31842)))) (q (q (q (w 0x8245a3803f0f02 0x268c1598b550276 0x7f431a8515008a 0x13c4428855b1102) (w 0x190c27789b509de 0x14c3088b5b0f32 0x47c05f88510ab6 0x2044024851500c6)) (q (w 0x136c0754045881a 0x1240dd80538a4e 0xf44384063808a 0x28740c38005109e) (w 0x28c048881100c6 0x39a01ec1d1008a 0x1407540458f42 0x2fe01f8c2080c7))) (q (q (w 0x2fa075c4290079 0xc64067819700fa 0x22422982190a1a 0xdec088839d02ce) (w 0x52c09a8367050a 0x190c00a84f10376 0x21d440886110092 0x2d6c0f581fd0256)) (q (w 0x1f6075803d0122 0x21c4020808b0269 0x244427855b00fa 0x74401e812b01d6) (w 0x14a020c42b007b 0xf405180490396 0x23c2c040538082 0x1b40fb80090112)))))) (q (q (q (q (q (w 0x21c426d83e30676 0x18c50d854f0c22 0xf41a280a300a6 0xf2004c1d10082) (w 0x2600880090866 0x14540e88067102d 0x2443088670092 0x10a4409885e807b)) (q (w 0x2401e81d1102e 0xf625e81f48013 0x1722004c0090021 0x2a2c2d18b770456) (w 0xa0413a82a9056e 0x197c3358a4b05c2 0x179c2dd404183e6 0x105c11f81a10696))) (q (q (w 0x168c5bb85c90792 0xaa415682b71516 0x14e0f9865f0cd6 0x114c201802f01fd) (w 0x1a641f281410eb6 0x160c3ac84170b2a 0x2ddc2e483c90786 0x271c0f9866b0c22)) (q (w 0x2e2413a82730412 0x19e0a3802e80c7 0x1c242cc8b930245 0x168c2d485a7112a) (w 0x824031827304ea 0x184400a80531712 0x19c31089c70cbe 0x31a029c00903e6)))) (q (q (q (w 0x3272031ccb30326 0x9cc16e80630226 0x7cc32f80e50d32 0x544248879880db) (w 0x130c00d859700da 0x18840338053098a 0x21440f989c710fa 0x54073887f1036)) (q (w 0x20a432287a10c22 0x14e215800913ba 0x1e8402980e710dd 0x19c0314053814a) (w 0xa1426f842b10a2 0x22140f980c30f6e 0x11441a888110fe 0x14e004861100a6))) (q (q (w 0x18e004817f01cd 0x18d40318a7510fd 0x10a4029c00900a6 0x1b615984de80cf) (w 0x17245c4858305cd 0x2ab451b85a30552 0x340203ec6c103e6 0x168c2e485831226)) (q (w 0x7cc3ce898f03a6 0x1f426080210d82 0x240fc854b0c8e 0x2e242ce82e68117) (w 0x32404582a90f66 0x152c00a86c100fa 0x22e323800903f2 0x2ddc21983c3109d))))) (q (q (q (q (w 0xab404e83250b4e 0x152c43a8831056e 0x7e43e2812b03e6 0xa143db84df0012) (w 0x14c095808b026a 0x19c0b8800900ce 0x9cc48a81348117 0x44c32e883b06f6)) (q (w 0x21c40f580390046 0x2c245ad89c505ea 0x7f40a28ab51252 0x20c443a81f30116) (w 0x4ac03381c703f2 0xe6004861100a6 0x17cc2fa801d1a01 0x1c4c00ec58313de))) (q (q (w 0x16d42db85c9076a 0xaa43cc80b90b46 0x545258b8901da 0x240f9865f0aba) (w 0x32cc065804080a7 0x1e842ae82b705aa 0x1722020c28103e6 0x197c05c85a3003a)) (q (w 0x7407787b2803b 0x1641b980cc80cf 0x2e444a80b10596 0x19c1da85b50672) (w 0x1e6402082e101f2 0x39c02982730506 0x157401c8515002a 0x7cc08f865f0f42)))) (q (q (q (w 0x39c42840418012 0x1722020c7a10082 0x168c3a98b77199a 0xab408980b90da2) (w 0x28a411282a9056e 0xed2029c1f31712 0x7605c801d0b6a 0x41a020c42b0081)) (q (w 0x1c4c06b40678426 0xed40338d0102b2 0x3e4154879900b6 0x19e5258b8901da) (w 0x3543b1835d15e1 0xa040f9855d1912 0x46420b408b84ea 0x1e0455d803103c6))) (q (q (w 0xed446c837915fe 0xa0413a82830f32 0x54073806704e6 0x10343d0855d0072) (w 0x1314261801b023e 0x2212018c0090082 0xc63d0803101ce 0x137c36282a9076d)) (q (w 0x64c41d40418cd6 0x134190835280cf 0x10ac42880918786 0xab465988f900ce) (w 0xe743e28045056e 0x184414287b709be 0xde43d0855d1052 0x10426284c30036)))))))) (q (q (q (q (q (w 0xc6004811f0062 0x82413a80950345 0xacc029813d168e 0x7f431a855d1346) (w 0x214407881f302fe 0x2d6c0bf80390856 0x18c004855d0c22 0x24018806d0062)) (q (w 0xacc65786988083 0x197c1da86210b2e 0x18c442879910fa 0x130c262801b16b6) (w 0x1b4004817f01ee 0xc601880090082 0x2b42e9833f0151 0x10600d86650036))) (q (q (w 0x4f45a3821d18f9 0x7f406d89a30566 0x10a401840538c6a 0x2404181250063) (w 0x18842cb803480c7 0x78c12b8006806b 0xec04489cb0da6 0x25fc057820b02de)) (q (w 0xd4438811900ba 0x20c42ae807d0192 0x1b040f9808310ea 0x190c1ba80090042) (w 0x19c04888da800f 0xab4659809d064a 0x1edc52387c5056e 0x20c42ae8611073a)))) (q (q (q (w 0x4d414281f310ea 0x20c0318039000e 0x292a003c0310012 0x2e0f980f50016) (w 0x1c00180219036 0x16a40c040318012 0x514016819f158e 0x2e2443f80ed05ea)) (q (w 0x15741598b6505c2 0x5fc0bc803103e6 0xc600380090492 0x1c00482490041) (w 0x24124800a8043 0x102005c0070006 0x8bc08583b51302 0x5a40888296806b))) (q (q (w 0xe609d81cf032a 0xf7c29b84ef03a9 0xce405c81830072 0x8bc32280350b6a) (w 0x1e64085812d0856 0xb845c480ed04e6 0x8bc00a82410566 0x242ae81f30492)) (q (w 0xc40058021000e 0x402005c0070006 0xb841548253056e 0x295c15b83248043) (w 0xe7c35c864f0cee 0x136426e82a90936 0x2d240f9864505c2 0xc62318611150e))))) (q (q (q (q (w 0x8c01ac1750139 0xb417a89c50b52 0xb62ae8cd503e6 0x2436280f50061) (w 0xd2018c00b0cd6 0x292c053828904f2 0xb201ac1f30aba 0xb63188b8904f2)) (q (w 0xd401682d50429 0x206c17a89c50046 0x220441a81f30492 0x24003803590fe) (w 0x92201cc0310016 0x14c443e4041800e 0x16dc2f786030392 0x27405c88e70b0a))) (q (q (w 0x9cc14482790552 0x540538a4b05c2 0x157444088350cd6 0x176004800703e6) (w 0x27402c826b0369 0x114c33a80d701a2 0x3c35a406384e6 0x3e301820d11ce)) (q (w 0x13c0988095048d 0x21f409d847110a2 0x15740d5816902de 0x7cc31a8881106a) (w 0x168c05a40678566 0x1b613780ab10fa 0x5f4031811100cd 0x33545c4827304f2)))) (q (w 0xacc07c800f0f32 0x19ac3228015144a 0x1b40f98881106a 0x174004855d1036) (w 0x2c33580070d8a 0xc4020881b0072 0x1f 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,16912449588),(2,6980034645),(3,140201960316981),(4,17114497064),(5,9408848402120130396245),(6,963886880704430134),(7,9408848405968623140949),(8,426024),(9,15033172055),(10,163),(11,2535593386345658852688934509658116),(12,50583239294995),(13,14631420108),(14,2843689416953980628021857035260433820103278640),(15,5132036479801309560133411154599969),(16,347129557623960748575960161158451658358816),(19,314474552969110681943133405239),(20,3099219652964123844614),(21,37936842579973),(22,2535563674877763402452580855873577),(23,328789163828887559),(24,9408848402120130175061),(25,391851654649405462),(26,69521499332188935108853801),(27,2353021983004473970993484833800196),(30,77077323039686158062305484),(31,34088551882759),(33,117653515976756),(34,53332018642997),(35,69826102698050),(36,140203169316904),(37,1416267480566151740312447612972859512242757676),(40,1099004208059064337),(41,35062759775835688024743940),(42,16980287575),(43,35667370430758769427996751),(47,626471412470813048267707555908),(48,76775202215699644704063548),(50,35667222847795679075934248),(51,314458129779856696697144076492505027518500),(53,53332488675407),(55,3837359656631307509765),(56,64685353588594873255854167),(57,16912310325),(58,628942456993733378521336307797),(59,1139510766987509792),(60,1144053407936053374),(61,4280113054991763611693),(63,314474552120461358316315287561),(64,574474001885821943895132921909),(65,5839167529),(66,117661972979867),(67,117110202761270),(69,20937856214877396546448170452636778537),(76,14647106643980540108804),(78,20771378196851228430582132252265005100),(80,3691323424),(81,15034138720),(83,3691372576),(84,9798992004),(91,468425493705203782),(93,15436677225),(94,477434892519907360),(96,20771337609740637496645279236191780896),(98,166077403523367881697326399971855178416178),(105,963886880704495670),(108,531454995955195931),(109,531454995955261447),(115,58280626528309),(116,262470492295739760873408970758),(121,8523849781),(126,68722496970784),(129,218259904036963),(130,309517049565595591939058941988),(132,68725181620297),(134,172881721430971722680908198335741566500908),(135,57179973853229),(142,8322375767),(144,9372080965826292457557),(145,8052379083746471807875246555832326),(147,3557163037),(148,139102583701558),(149,15100207189),(150,140202699579596),(151,36876591452319023832162323),(152,292185888093213519860820262916),(153,307041169708493862059672879132),(154,138552828133500),(155,9445881522747591598132),(156,1026915284114505769),(159,572025875844210733),(164,572013781216280623),(166,139103657705577),(167,572024230804701231),(169,68725986746421),(170,38085258954455229361668140),(171,172884213733444008428458626167940841947182),(173,571990141984759834),(174,15053115179580162408514),(175,12214247465),(176,562993938785738793),(177,3800452665382795665449),(178,309516445693076181571676373045),(181,33551454981412405790564396),(187,900773257492889653),(189,69827377422389),(190,1098981675118133300),(191,876585),(192,307041168527758110209454997532),(194,4612154448319676489748),(196,1819512527802261548),(197,69827243204646),(199,57180980633648),(200,4685941425712012869679),(201,14647097636781151133702),(202,102266259734690),(204,4279914871318385139757),(208,4280140078237788553261),(209,144297005019182631150448742424893144055812),(210,68723033874464),(211,572025880072126511),(212,631425893670464097783578378397),(215,69825901322327),(216,123709420126292),(217,3837377673228705988649),(221,128108608659496),(226,61026586763311),(227,15436791927),(229,128108608430120),(230,1144038014773264510),(232,1499176),(235,68725987041312),(236,69825901346871),(239,9372085527150213128245),(243,69827377766485),(244,1139463488121937975),(245,1013427578130890780),(246,168799329948897488836578025599462247989268),(248,9371513496330056687701),(252,1035951623716372582),(253,69822679760918),(259,9372081014205542219836),(260,4161183789),(262,12550823988),(263,12013690932),(266,4026982441),(269,6510313559),(271,563017031415742509),(276,314468809648900597147781857298),(278,12013838388),(279,16980549684),(281,123153825923159),(284,34088551759894),(285,4612235514761699729478),(288,123154966437936),(291,2535563663694314077750581084176388),(292,1499188),(299,1819512527668027438),(302,139103523487844),(311,16443547700),(326,6571787945108127219751975408402441),(327,531478088451285014),(328,68725181423645),(331,1098981124422737972),(336,139100905775156),(353,75868655510490963856244798),(360,69827377463351),(370,563005484933226569),(372,2576158208575719640092998600474660),(377,563003284903239712),(385,1842040974185308206),(388,1139528367697264668),(391,2515281262251981731506388558430236),(396,116561655931021),(399,572010483016982557),(402,37782953658532082238308398),(404,123709890871453),(408,12027736550504854511622),(409,9408884439714182586569),(414,69825297080375),(417,572013784102264905),(427,563017031415865413),(429,4501275802401721557015),(430,59380607868976),(431,4685891863576123408413),(433,15053020595190753755202),(439,58830852202569),(447,68726725238869),(456,6510067760),(458,10773348927599370608649),(467,307040565356287043782079545372),(470,69824827482185),(471,8154424768003639320629),(473,563003285842878544),(483,1139534411320098868),(503,4161085457),(507,2150183033198864486649485104529412),(511,38388006931717495716503634),(515,50583239688212),(523,37480722248663321169739820),(526,1153060608667254972),(527,16913375373),(541,3691380765),(545,531458295094239254),(546,2535563671855448907461402672087084),(550,122608030015634),(551,274854124593013465284138573829),(567,38388006954238243437871170),(574,802216581217963559589350285382),(579,37783433390985883387764744),(586,454903697760395269),(616,963886877013344311),(621,8322211925),(623,68723637919785),(630,1182081069604079713180101155827970467391127618),(634,8523669598),(649,69827176489022),(651,3726656680789190975524),(654,414377898989232148),(657,572014334193360937),(659,8560320643241886785589),(669,20771337580030681127386425495774412844),(675,572016533216559145),(696,468412297619251205),(701,34088081924117),(712,68726255427661),(744,2515288693821337065024921461604380),(771,139651399532649),(823,414377900130246676),(836,139103656788055),(841,139103657705574),(845,69827377766455),(851,69826371108926),(852,69827176546359),(859,21103644531929143198834536181731049476),(862,9298059801251319365664),(868,382836208453361669),(870,1787965337157812228),(873,1823994134176776196),(874,1842008532686258180),(875,77078097897519443577815218),(881,109963377451062),(886,125359358812256),(890,3252517),(894,1143967637505220663),(897,59380607877161),(899,2515281263158786803703400460992540),(900,1783483730447679532),(901,14352044320389790793794),(902,1819512527466643500),(903,1842030525603495980),(914,3318085),(918,3252551),(921,14942340130748496445506),(923,14610298737421724516418),(924,69826371133495),(928,287234129043011769866463117318),(939,70126220505421030774784055),(943,6612323053149397508778612607746054),(949,69827377856572),(957,113811198795911),(961,633902378470208070085325897885),(963,382843355748802580),(976,876598),(987,68723033874473),(989,17047404663),(993,213862125658156),(998,110016271317446433922424869),(1016,9445872513899338244253),(1032,1491011),(1033,5838921781),(1044,67),(1056,29140279623709),(1059,20605265269624962039032705512294940713),(1061,5838921778),(1076,981897982156251301),(1083,69827176611887),(1108,69823015288879),(1111,69827377741879),(1118,67624126308374),(1120,51682885394454),(1125,69827377725500),(1130,6443139144),(1132,6443155528),(1142,100061195862070),(1143,69827176415287),(1144,69827377872958),(1147,69827176415294),(1148,262470492037476332793191841836),(1159,69825901346878),(1164,69822679760934),(1168,8523218976),(1171,32039670540121858879045636),(1177,1071983720276877513),(1179,46733808017437),(1183,69822679785510),(1191,69827377856604),(1194,1026920778988101686),(1195,4161085472),(1196,68723033899040),(1203,69822679785494),(1204,1918587496001439842308),(1205,454892702174257172),(1212,563007134804648013),(1215,55528894308390),(1216,990895282651799685),(1218,69825297104947),(1220,9335034403677772824780),(1222,5838921766),(1239,8523849815),(1241,463918595744276548),(1243,414377899861377029),(1252,69827377684535),(1254,69824827285557),(1258,69827377741886),(1261,1918587497101152796676),(1263,1035944471051493460),(1267,68727664902197),(1271,9335151509363517784252),(1276,6510051383),(1278,1139534415614607388),(1280,9335151509363249086587),(1282,8523317280),(1283,8523259933),(1284,572013781216305199),(1285,572008833883758630),(1292,139653278580841),(1294,15302459497),(1295,1026930678417924150),(1298,8389058589),(1303,468427692459982856),(1306,2150190453584585897409895756611588),(1311,15053020599039849799746),(1316,9445872510600199241851),(1317,4026867744),(1319,463926291520200745),(1326,68727664771132),(1333,3837386691973973729321),(1334,9445872501804106219677),(1335,32988906012692),(1336,69826370789398),(1337,995359295028215828),(1339,69826907979835),(1354,292188911514702318741695545364),(1360,626473226745130290490632544289),(1362,6510272585),(1367,35667149065323536305479753),(1372,8523595835),(1379,531458295094239270),(1380,8389091360),(1390,53329871052829),(1392,1819512527466668073),(1399,70126220825214540153864254),(1401,563007134804607024),(1407,990904630581108881),(1411,53331616145440),(1412,56628540227631),(1420,851235858467405865),(1426,53332622778400),(1438,6510272592),(1439,454914145604223049),(1443,34088551882774),(1452,46732801359901),(1453,46732935602205),(1458,6510010416),(1460,572025878663061559),(1462,69827377815614),(1465,69823015346224),(1467,60480119504937),(1474,6510067772),(1476,4161241129),(1483,6510051369),(1485,68723637919776),(1488,139652338819167),(1491,14362787959),(1498,423386197889835030),(1504,76473782561670216627486877),(1511,262474118076966323544475885574),(1538,531476438915366919),(1548,3837359664329499680836),(1553,4686022498755199959119),(1567,9076870068535266394151),(1579,3726625148993387438100),(1582,6510272567),(1587,8523538487),(1594,468400752277233669),(1596,4686004471159463534630),(1601,4685941425714160394281),(1602,4280113054993776877613),(1605,2150190453584401461496005454520324),(1629,69826908110907),(1633,119988322814690197361541124),(1635,29140078370836),(1642,8389115949),(1650,262474118076930293647676858374)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1132016c2b30059 0x21f201cc20d041e 0xe40be826f05ca 0x19c215811110a2) (w 0x9cc57f80cd08a6 0x1e6466a8b8900b6 0x206c51282b30482 0xd409681f30492)) (q (w 0x1c0058031001e 0x4da005c4290012 0x20c021400f8d82 0xc600580070012) (w 0x21bc01ac1f316c9 0x24018800b0106 0x10663a89b68073 0x16e00480a10061))) (q (q (w 0x1bd40b6839502d1 0xd7404e8737027a 0x91c54a405d86fe 0x5c04d809513b6) (w 0x8e200bc1f30082 0x12540c2802f13b6 0x42404e805d027a 0x19d400b405d8aba)) (q (w 0xb54144827900ba 0x20c43a8831042a 0x18442ae863503e6 0x17610a8008802f) (w 0x8b418686d710d1 0x107c042850b0a12 0xccc19480d701a2 0x3c13784ef0ac6)))) (q (q (q (w 0x1a41ea40638c86 0x1c2c09e873f02da 0xdfc381835d013a 0x18c438858512f2) (w 0x174139828904f2 0xb44398017109e 0x2cc007813500b6 0x132c43a8831000e)) (q (w 0xe40f9855d0062 0x1e004800b0106 0x8c409a80ed00ed 0x2400581f30062) (w 0xc40038797144a 0x1e00480830016 0x240038b9710c1 0x5e215884c8017))) (q (q (w 0x1c2ae8703079a 0x10e42e8402d8012 0xf3459284dd031e 0x1f34146816e8063) (w 0xe1c38f8753082e 0x184c01087c3056e 0xb5401882750502 0x862ae81f30506)) (q (w 0x19144168867005a 0x2194004886b0cbe 0x240f98391000e 0x126c5928016805b) (w 0x218415482d5003a 0x24003855d03e6 0xb41c8800b04e6 0x218400582830f2a))))) (q (q (q (q (w 0x24003886b03e6 0x205c1248007102e 0xbcc060400b800e 0x292c1428248802f) (w 0x205c00580f50012 0x2e214800710c2 0x218400580350011 0x1722005c429000e)) (q (w 0x25c01086d3089e 0x1c340458c05082a 0x9d415b83e9051e 0xb84420830f0502) (w 0x3d41e283cb1496 0x197c0f9821b167a 0x20b4433869d10d6 0x129c40b86470aba))) (q (q (w 0x2c42f86330012 0x256200ec00710c2 0x74010c1f301ea 0x76003800910c2) (w 0x74004803510c1 0x205a00ec249000e 0x7cc430801d16ca 0xf200ec009000e)) (q (w 0x540d487f10982 0x197c00e86c10016 0x322c58c841c805b 0x13f401285830b12) (w 0x184c2ae8a4f09d6 0x1e0c43240258232 0x25fc0b7802514da 0x27f401688630232)))) (q (q (q (w 0x219c00a81270f2a 0x15740f986c1105a 0x1c00e86470012 0x3b43ca40258492) (w 0x204c159800f05c2 0x2c42f8025102e 0x24003801d03e6 0x24a007c00710d6)) (q (w 0x1b9411383eb022e 0x1f0c4608419020a 0x183406f80e3056e 0x137c3db828512b2) (w 0x217c41688670c66 0x2400780070016 0x92400481f3024e 0x55419285c8803b))) (q (q (w 0x4f40a283a30962 0x33540198bb50406 0xacc04f884b131a 0x205c012c1f30aba) (w 0x3c416869d003a 0x24003800b10be 0x6940dc8016800f 0x3d45c282ad05c6)) (q (w 0x3f40ee80168013 0x2e07a8b651592 0xc0a007c425000d 0x2b8417182e1056e) (w 0x2b2458383630e66 0x28fa00bc2f303ae 0x69416f82b70e1e 0x760eb82851592)))))) (q (q (q (q (q (w 0x2c9425680bd10d9 0x2132016c36f001e 0x1e82016c02d02ee 0xc62bc85750d52) (w 0x1a9a016c0f50059 0x11a019c2c5038a 0xf641480398f42 0x16e01681d10dc5)) (q (w 0x11a02ec00f0c0d 0x30fc50540638062 0x12b439c82c70b46 0x2ec50e864909de) (w 0x16c016805d0a72 0x16e4088062805b 0x14a02ec829008d 0x20a4309800f113e))) (q (q (w 0x18c01680450d92 0x48443640459052 0x5600a819480a7 0x1b32033c66f11f1) (w 0xc7a034c09b012a 0x264098406d8506 0x6bc423854680ef 0x339203ec1f30b4a)) (q (w 0x1a4c44b4085807e 0x1e7c02a87968117 0x24e18e847c8123 0x29dc16080dd04c1) (w 0x1944317827d03fe 0x29c0708032812f 0x56c06c82de8067 0xfc0198ce504ea)))) (q (q (q (w 0x246415a81fb0412 0x19a019c62f03fa 0x1a9425984bb074e 0x21ea033c62f10ee) (w 0x1c4368887008a 0x20640078826808b 0x226400788728133 0x21bc00788868137)) (q (w 0x9d40ff8a6e813b 0x21d4007889e813f 0x29609488248143 0xa04309819916e5) (w 0xad4042893e814f 0x22440078870810b 0x4ec24d8aee8157 0x20615a893f0102))) (q (q (w 0x2b642784db1099 0x1e2057c11d10e9 0x177c02b40b1800e 0xc4354810d0d4e) (w 0x3c42e4057856a 0x1c43640b5909e 0x18bc05380568173 0x2fe1f183fe817b)) (q (w 0x30643d842f000d 0x22040e880331035 0x21d401940c3813a 0x10a406081d11032) (w 0x77c09a40338186 0x1a74019840d02f6 0x30e21780b88183 0x31e019842f0025))))) (q (q (q (q (w 0x21b406081d10019 0x4ac20680c7000e 0x22a060c0330026 0x22e40f840d1392) (w 0x3040e88813103d 0x74404c40c18066 0x3260e88818818f 0x304063c03d018d)) (q (w 0x20a400e40cb8a2a 0x129c59e86bd01ea 0x1454060807301ea 0x7621880cb00aa) (w 0x7428a8c5d0181 0x18d403280c080e7 0x145403980a100cb 0xa41134073803a))) (q (q (w 0x2e82014c613044a 0x2140e086a7084a 0xfc018802904ea 0x2d1c03680a71232) (w 0x7f41fd85150182 0x1cc00e82b50d3a 0x149c59f8074803b 0x21b4029885d07c6)) (q (w 0x8c400384cb16d2 0x3cc43d40298cd6 0x145406080070052 0x11c03c4029803a) (w 0x6ec029806080db 0x19ac014817b050a 0x7428a80c1000e 0x4d4057806c8053)))) (q (q (q (w 0x30400388290052 0x2862014c01d0a2a 0x21b443d80050a4e 0x192029c17b000e) (w 0xa40e58053015e 0xa600e85150182 0x74003889f00c9 0xcd404040538a2a)) (q (w 0xa401681cb00a6 0xa600e85150182 0x21b443d81f10435 0x7428a80c1000e) (w 0x30401488290072 0x1034063401d8a2a 0x14540608029003a 0xb4c0348b46803b))) (q (q (w 0x160c1e6806f0b9a 0x9d41d787090d32 0x2c2443a882904e6 0x197c311854903fa) (w 0x54c43c89f910f6 0x204c05a801d0136 0xa414089f88053 0xb6217886e8053)) (q (w 0xa621888130052 0x224c060800910a9 0x26142801d1052 0xe6142882902c9) (w 0x2ec01c81d11029 0x26014801d0012 0x2401cc1d10149 0xa406484310052))))))) (q (q (q (q (q (q (w 0x292014c9af0013 0x7440048029139a 0x14e43a805c8053 0x2443a805d0059) (w 0x1bf405140098052 0x12443681cd104e 0x22a014c01d0012 0x34a030c029003a)) (q (w 0x1846338817017e 0x1c40148009094a 0x292030c0290012 0x744014806118ce) (w 0x2e6c1ad89668053 0x23c423685af0a76 0x7f4414813f14ba 0xad414286511412))) (q (q (w 0x12443d887310ea 0xa4004885f003a 0x25c10f870e80c3 0x184c15d8a0502ba) (w 0x19614286511052 0x18601480610191 0x124014805310f5 0x7b2036c01d0012)) (q (w 0x195c55787090326 0x32ec02b85df0bc2 0x1b42d28513121e 0x21d40e388290c26) (w 0x7f40a480a700c2 0x21ec15a803f10e6 0x217c5ad801d0092 0x4d40a680090052)))) (q (q (q (w 0xe400e800900c2 0xa6212800980c2 0x275201cc82900c5 0x232c1c382bb00ca) (w 0x126328828513ce 0x24007889f01cd 0x24007803910da 0x146c35440578052)) (q (w 0x8c20283510bc2 0x95c11086d30056 0x2182011c8290c26 0x8c502402b8852) (w 0x169427a80bd01c2 0xa404a802b0452 0x64449f89670062 0x103402b803303fa))) (q (q (w 0x8e00482b5007e 0x24014c4291035 0x272011c0570046 0x103401180570852) (w 0x150c01940238012 0x8c004840d0072 0xac2a188988057 0x24007801d0046)) (q (w 0x760af800983a2 0x8e00e82310079 0xae00481dd1151 0x109421580230089) (w 0x7cc4904023881a 0xce004840d008a 0x20a43618a4900cd 0x331c04f82bb0166))))) (q (q (q (q (w 0x315c43e88850c42 0xba01ec00910c2 0x249c35188f90382 0xbe42f083e50736) (w 0x101c20180410036 0xf4229849108fe 0x9cc14282d9110a 0x218431788290c26)) (q (w 0x24663809f0576 0x261417c815c8037 0xac11387870e1e 0x27c66380330036) (w 0x1e8400788290c26 0x2364004801d0462 0x11401182bb10c2 0x3e20684250856))) (q (q (w 0xcc407480b70801 0x12ec259815d0bc2 0x70439886a70d46 0x28d40268bcf0daa) (w 0xb64110816902de 0x20a4309828104ea 0xaec004862f0f42 0x2e2400dc08f0112)) (q (w 0x8c415d800f0066 0x242158045003a 0x8c430840d11b2 0x308c47c400f884a) (w 0x25ac17c845d082e 0x14742f181ff198e 0x23414889370056 0x18bc414828316b2)))) (q (q (q (w 0x3c3cc402b8012 0x8c46c88610056 0x1e84212842b008a 0x10a4206801d0462) (w 0x3c2ae8008801f 0x8e02980a2801f 0xae007805d0145 0x160c4f78273172d)) (q (w 0x10c442783cd0e06 0x2443c8623091e 0x217c048800f0146 0x240518add001e) (w 0x3c0d8402f801e 0x14c058402f805e 0x21e401783fb0146 0x28040334033801e))) (q (q (w 0x10cc056801b003e 0x2e24104827304ea 0x8c441482bb1242 0x7cc0588875003a) (w 0xc2424484cb0012 0x1884019802f07f6 0x2b200dc00f10f2 0xe9c21987370246)) (q (w 0xaec17484bb0966 0x6cc26580b11052 0x7cc08c816f0076 0xfec00387bb12fe) (w 0x9740048613001e 0x3c43c88750036 0x2c45038033005e 0x3c43c802f07f6)))))) (q (q (q (q (q (w 0x20a400b884e8037 0x3d400788750012 0x3c051801b0862 0x217c0f3887a803b) (w 0x6c051801d000e 0x7e217801d801e 0x7343dd81a70091 0x74142801f000e)) (q (w 0x6e00d800f10ea 0x28c2188aa510b5 0x10bc00d8055001e 0x3c01080a2803b) (w 0x76217801d0012 0x219c003802b10d9 0x7e00d8005003a 0x132c00d800511a9))) (q (q (w 0x179c0d04021803e 0x7e44ef834300fa 0x13c401081df075a 0x24309800f1052) (w 0x74435800710da 0x7c265801b000a 0x12e415d82e8801f 0x21b430986331052)) (q (w 0x3c4318119000e 0x2400e801b000a 0x74003886d135e 0x242ae801b000a) (w 0x28a007c0110013 0x9240528035085e 0x4600484250022 0x42001c0090005)))) (q (q (q (w 0x1094016401b8d36 0x9a00dcc670036 0x157411888110b4a 0x8f420880c4803b) (w 0x8c440881570406 0x12bc306863b0ca2 0x104c221807e803f 0x162c11d84870ed6)) (q (w 0x183432889d5003e 0x16b431d83ad003a 0x8c4408855d004e 0x8c4408800a803b) (w 0x4421880b50142 0x2c217809c8017 0x13c0c480768017 0x306451787370e66))) (q (q (w 0x9200fc2311022 0x2c00882311022 0xd5a005c01b001e 0x26cc53584ed0bbe) (w 0x8c4408832302c6 0x1c94049401b879a 0x1c0c0c4816b0b16 0x86155816116ee)) (q (w 0x206a012c0090085 0x1e844148099008e 0xb600482488057 0x2c01284230056) (w 0x28c07a8016804b 0x3c410840d1052 0x44012800b010e 0x262005c02d085e))))) (q (q (q (q (w 0x3a008c821008e 0x464088011006a 0xad464187570d11 0xf340878180802f) (w 0x3ec0568b73067a 0x5c170813d0ac6 0x15740f9868918f2 0xad409a811d03b2)) (q (w 0x1294206800b16d2 0x20c40b40178012 0x5c041886c804b 0x10345d3800f004a) (w 0x5e00580070022 0x83a012c00902f9 0x24117402b8012 0xce004826e805f))) (q (q (w 0x60201ac0090541 0x244b4403b8012 0xfe00489da807b 0xa5a021c009078d) (w 0xad41af40098012 0x195c21c88f6808b 0xcc2fe8024808f 0x14e00b88d88093)) (q (w 0x3842214057881a 0xea02ec63b1572 0x5b40b7813d033e 0x1a5401f8a7280c3) (w 0x184432785e1117a 0xf2031c0350166 0x3843a081fb040a 0x1aa447785ab074e)))) (q (q (q (w 0x184026804f00c6 0xb842af800300ba 0xad43088b8903e6 0x1b0c44080330166) (w 0x2184408869d00ae 0x13600b800f0016 0x100c00c85e90d6d 0x15ec14382770082)) (q (w 0x2e240268799008a 0x7cc02b855f0c22 0x2c4308811001e 0x6600b82b51102) (w 0x2144181810902b9 0x16b449982d1115e 0x2db4478887f0b46 0x218440882b50032))) (q (q (w 0x28c00b88810016 0x11c0994019802e 0xf241a689270802 0x16b42d5803b021e) (w 0x384353404d8c22 0x6202bc2b514e2 0x16ac5bb40618852 0x53a031c55f0786)) (q (w 0xad431d813d0316 0x19e1d3874080cb 0x22f411c812f1985 0x1a6308810300d2) (w 0x402782ff0ebd 0x15d439b872d00d2 0x22bc47884bb0966 0x6084863b058e)))))))) (q (q (q (q (q (q (w 0x1b6030800b09a1 0x64036812b00a5 0xd3401f803680a7 0x143c088816f009e) (w 0x35c55083190792 0x2c01981eb0912 0x7cc308855f068a 0x1143a0403784e6)) (q (w 0xb0c01b80458af6 0x7cc170813b0286 0xad45c4863b0c22 0x148c0fc84ef00c6) (w 0x68a01bc00b0abe 0x2b1c0278205033e 0x18ec0b6891902d2 0x68c143804c80db))) (q (q (w 0x124088816f009e 0x110c2d182050a5e 0x204401b8a7103f6 0x7e427782730c76) (w 0x50c09d80190a46 0x19415a8b8900da 0x3c029855f03e6 0xde0058061026a)) (q (w 0x4cc39b804100d1 0xf243bd8989086e 0x180c0158aa10152 0x13c40048025002a) (w 0x157c29188751022 0x16457f898100c6 0xcc028877f0086 0x9cc09a848901a2)))) (q (q (q (w 0x3c0f982e11712 0x18ec42f82b500a6 0x2c030801903d6 0xfc03388ee8013) (w 0x5bc5e0804f0c9e 0x7ac00481110a0a 0x18c00b88110066 0x2e24036814304e6)) (q (w 0x18440f98065056a 0x4d400780530abe 0x217c43a8019006e 0x11200ac00b00c2) (w 0x13200cc2b50c22 0x29c4221816f009e 0x204400480150222 0x1b40a180190c76))) (q (q (w 0x157c03282b51712 0x21d400781f300c6 0x14c005806110be 0x13c442f85230002) (w 0x157c03088110016 0x23ba000c053001e 0x1944013801d0d3e 0x140f48867026a)) (q (w 0x5c408800b09e2 0x14c007855f00c2 0x1c43d40018002 0x4e009809c8013) (w 0x5600b80010852 0x4c00a80070399 0x60058001002e 0x400680170052))))) (q (q (q (q (w 0x6016800b002e 0xe4430842510dd 0x182418d8420801b 0x1c1c01280b70bfa) (w 0x16424d84bb0272 0x17c4c080d711de 0xbc15a8453008e 0xf200ac001006a)) (q (w 0x17a41f3811b01b6 0x5420084070a2e 0xfbc3c088810f32 0x21f417e8611056a) (w 0x12a00ac0010006 0x5403d85850b22 0x16ac215885105fa 0x21f421d805d00ae))) (q (q (w 0x7cc17086ed1712 0x3c0008611056a 0x2044018805b1036 0x8c016800d0c5e) (w 0x4016881c801b 0xe4119800c802b 0x5e2118818801b 0x21c200cc0291031)) (q (w 0x76000800d0852 0xba42f380e103f5 0x17401d8115190a 0x15c03285751712) (w 0x7cc15d860f1242 0x642ae8829003a 0x3c317800d0996 0x3b44ab800e8033)))) (q (q (q (w 0x3200cc2bb0032 0x10a4006401d8866 0xa2422281b08047 0x253c2d685ab04f2) (w 0x21d42c288f1040e 0x3415a802310e2 0x1a7400c866b1052 0x111440b40238002)) (q (w 0x16b42d582790512 0x253c237876b002e 0x343d08955143e 0x400e80191052) (w 0x292006c02d0046 0x319c0064017805a 0x26bc006840d002e 0x3174009400d801a))) (q (q (w 0x6600680b8802f 0x760f98b650131 0x4c008800d002d 0x3a00bc8ed001a) (w 0xb400b40238aba 0x2aa00bc019085e 0x4200cc00d0002 0x34001801300aa)) (q (w 0x2bcc00c4003805a 0x4c1e681f30046 0xfda008c00d001e 0x2e242b8867500d6) (w 0x6c2c58021003e 0x58457985cd103a 0x8c30683b302fe 0x3c00b83cd03e6)))))) (q (q (q (w 0x442068ba70002 0x5c00980031052 0x2bcc00a4011801a 0x5c1e681f30046) (w 0x4c0088231001e 0x3405c800d0006 0xc00680c28007 0x155c002801c8007)) (q (w 0x3c00680031122 0x1404e802d0002 0x3400188910aae 0x22008c001001e) (w 0x22442ab80050852 0x2c001800f001a 0x2c00380110002 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h32 h44 h56 h60 h64 h76 h92 h108 h120 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u92 (R u76 Z601 76) 92) 108)
  have u74 := (R u108 (R u92 (R u76 Z607 76) 92) 108)
  have u80 := (R u108 (R u92 (R u76 Z610 76) 92) 108)
  have u68 := (R u108 (R u92 (R u76 Z611 76) 92) 108)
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
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4040,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u57 Z1245 57),(R (R Z2138 u44 44) u170 170),(R u121 Z2940 121)⟩,⟨⟨(R Z429 u137 137),Z4135,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u32 Z1511 32),Z2367,(R (R Z3184 u64 64) u190 190)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1728,(R Z2567 u178 178),Z3505⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1910 37),(R u101 (R u85 Z2746 85) 101),Z3909⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4059,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1305,(R Z2222 u75 75),(R u121 Z2977 121)⟩,⟨⟨Z532,Z4161,Z532,Z532⟩,Z1545,(R u15 Z2386 15),(R (R Z3232 u64 64) u191 191)⟩,⟨Z904,Z1772,(R Z2618 u179 179),Z3635⟩,⟨(R u21 Z1083 21),(R u37 Z1961 37),(R Z2803 u120 120),Z3960⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4093,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1366 u28 28) u155 155),(R u37 Z2287 37),(R u57 Z3015 57)⟩,⟨Z687,(R u15 Z1569 15),Z2416,Z3293⟩,⟨Z943,Z1813,Z2651,Z3742⟩,⟨(R u21 Z1142 21),Z2016,(R u56 Z2863 56),Z3999⟩⟩,⟨⟨⟨(R Z323 u5 5),Z4115,(R Z323 u5 5),(R Z323 u5 5)⟩,(R Z1470 u157 157),Z2340,(R u121 Z3137 121)⟩,⟨(R u15 Z731 15),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R u108 Z2466 108),Z3388⟩,⟨Z990,(R u37 Z1885 37),(R u60 Z2667 60),Z3824⟩,⟨(R u56 Z1189 56),Z2064,(R u57 Z2924 57),Z4021⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4044,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1256,(R u108 Z2144 108),(R u121 Z2944 121)⟩,⟨⟨Z469,Z4141,Z469,Z469⟩,(R u32 Z1515 32),Z2371,Z3197⟩,⟨(R u85 (R u65 Z862 65) 85),Z1735,Z2588,Z3521⟩,⟨(R u85 Z1064 85),(R u37 Z1914 37),(R u56 Z2766 56),Z3942⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4079,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1312 u28 28) u154 154),(R u108 (R u76 Z2256 76) 108),(R u121 Z2981 121)⟩,⟨(R u15 Z622 15),Z1553,Z2390,(R (R Z3236 u64 64) u191 191)⟩,⟨Z922,Z1782,Z2630,Z3642⟩,⟨(R u85 Z1104 85),(R u37 Z1972 37),(R u56 Z2813 56),Z3984⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4101,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u92 (R u76 Z1423 76) 92),(R u101 Z2311 101),(R u121 Z3039 121)⟩,⟨(R Z692 u142 142),(R u15 Z1573 15),(R Z2434 u79 79),Z3318⟩,⟨Z954,Z1822,(R u60 Z2655 60),Z3756⟩,⟨(R u85 Z1156 85),(R u56 Z2023 56),(R (R (R u56 Z2881 56) u64 64) u184 184),Z4003⟩⟩,⟨⟨⟨Z371,Z4119,Z371,Z371⟩,(R u85 Z1484 85),Z2344,(R u121 Z3150 121)⟩,⟨(R (R u15 Z745 15) u143 143),(R u37 (R u1 Z1672 1) 37),Z2488,Z3417⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1891 101),Z2689,Z3868⟩,⟨Z1194,(R u57 Z2076 57),(R u57 Z2928 57),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4051,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u121 Z1274 121),Z2183,(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨(R Z480 u12 12),Z4147,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1519,Z2375,Z3205⟩,⟨Z883,Z1754,Z2592,Z3559⟩,⟨(R u85 Z1069 85),(R u101 Z1937 101),Z2770,Z3948⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4083,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1341,(R u108 (R u76 Z2264 76) 108),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R (R Z670 u69 69) u79 79),(R u32 Z1558 32),(R u15 Z2395 15),Z3252⟩,⟨Z928,Z1791,Z2643,Z3651⟩,⟨(R u85 Z1111 85),(R u101 Z1986 101),Z2824,Z3991⟩⟩,⟨⟨⟨Z160,Z4105,Z160,Z160⟩,Z1447,Z2325,(R u57 Z3106 57)⟩,⟨(R (R Z720 u74 74) u80 80),(R (R Z1603 u79 79) u96 96),Z2444,Z3323⟩,⟨Z962,(R (R Z1842 u44 44) u164 164),(R u56 Z2659 56),Z3774⟩,⟨(R u85 Z1167 85),(R u56 Z2030 56),(R u57 Z2916 57),Z4008⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u80 80),Z4125,(R (R Z401 u68 68) u80 80),(R (R Z401 u68 68) u80 80)⟩,Z1496,Z2348,Z3168⟩,⟨(R u32 (R u15 Z785 15) 32),(R u101 (R u65 Z1698 65) 101),Z2541,Z3488⟩,⟨(R u92 Z1020 92),(R u101 Z1896 101),Z2700,Z3896⟩,⟨(R u32 Z1199 32),(R u121 Z2100 121),(R u121 Z2932 121),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4055,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1288,(R (R Z2193 u44 44) u171 171),(R u57 Z2953 57)⟩,⟨⟨Z528,Z4153,Z528,Z528⟩,Z1533,Z2381,Z3209⟩,⟨Z898,Z1760,Z2610,Z3603⟩,⟨(R u21 Z1077 21),Z1957,Z2797,Z3952⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4087,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R Z1362 u28 28) u155 155),(R u37 Z2278 37),(R u57 Z3011 57)⟩,⟨Z678,(R u32 Z1562 32),(R u15 Z2401 15),Z3260⟩,⟨Z932,Z1808,Z2647,Z3666⟩,⟨(R u21 Z1131 21),(R u101 Z1998 101),Z2852,Z3995⟩⟩,⟨⟨⟨Z287,Z4109,Z287,Z287⟩,(R u21 Z1456 21),Z2333,(R u57 Z3118 57)⟩,⟨(R u15 Z725 15),(R u32 Z1620 32),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3351⟩,⟨Z980,(R u37 Z1873 37),Z2663,Z3816⟩,⟨(R u85 Z1171 85),Z2052,(R u57 Z2920 57),Z4016⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4131,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u32 Z1504 32),Z2358,(R (R Z3180 u64 64) u190 190)⟩,⟨Z792,Z1723,Z2560,Z3495⟩,⟨(R u21 Z1046 21),Z1905,(R u37 (R u21 Z2720 21) 37),Z3902⟩,⟨Z1214,Z2112,(R u121 Z2936 121),Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4041,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u57 Z1248 57),(R (R Z2140 u44 44) u170 170),(R u121 Z2941 121)⟩,⟨⟨(R u65 Z449 65),Z4136,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u32 Z1512 32),Z2368,Z3186⟩,⟨(R u21 (R u1 Z842 1) 21),Z1729,Z2579,Z3506⟩,⟨(R u85 Z1060 85),(R u37 Z1911 37),Z2753,Z3913⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4060,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1309 u28 28) u154 154),(R u108 Z2250 108),(R u121 Z2978 121)⟩,⟨⟨Z618,Z4167,Z618,Z618⟩,Z1546,Z2387,(R (R Z3233 u64 64) u191 191)⟩,⟨Z906,Z1773,(R Z2619 u179 179),Z3637⟩,⟨(R u21 Z1085 21),(R u37 Z1969 37),Z2806,Z3981⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4094,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u92 Z1368 92),(R u37 Z2290 37),(R u121 Z3036 121)⟩,⟨Z688,(R u15 Z1570 15),Z2420,(R (R (R Z3315 u96 96) u120 120) u124 124)⟩,⟨Z944,Z1814,(R u60 (R u56 Z2652 56) 60),Z3746⟩,⟨(R u21 Z1143 21),(R u56 Z2017 56),(R u56 Z2869 56),Z4000⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u79 79),Z4116,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,(R u85 Z1475 85),Z2341,(R u121 Z3138 121)⟩,⟨(R u15 Z734 15),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R u108 Z2467 108),Z3390⟩,⟨Z992,(R u37 (R Z1888 u5 5) 37),Z2676,Z3825⟩,⟨(R u32 Z1190 32),(R u57 Z2067 57),(R u57 Z2925 57),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4045,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u121 Z1265 121),(R Z2168 u74 74),(R u121 Z2945 121)⟩,⟨⟨Z477,Z4142,Z477,Z477⟩,(R u32 Z1516 32),Z2372,Z3198⟩,⟨(R u85 (R u65 Z868 65) 85),Z1737,Z2589,Z3522⟩,⟨(R u85 Z1065 85),(R u101 Z1932 101),(R u56 Z2767 56),Z3943⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4080,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1314 u28 28) u154 154),(R u108 (R u76 Z2258 76) 108),(R u121 Z2982 121)⟩,⟨(R Z643 u5 5),(R u32 Z1554 32),(R u15 Z2391 15),Z3245⟩,⟨Z924,Z1785,Z2639,Z3644⟩,⟨(R u85 Z1107 85),(R u37 Z1973 37),(R u56 Z2814 56),Z3985⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z4102,(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,(R u92 (R u76 Z1428 76) 92),(R u101 Z2313 101),(R u121 Z3040 121)⟩,⟨Z705,Z1592,Z2435,Z3319⟩,⟨Z956,Z1825,(R u60 Z2656 60),Z3765⟩,⟨(R u85 Z1157 85),(R u56 Z2025 56),(R (R (R u56 Z2884 56) u64 64) u184 184),Z4004⟩⟩,⟨⟨⟨(R Z377 u136 136),Z4122,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u85 Z1487 85),Z2345,Z3158⟩,⟨(R (R u15 Z748 15) u143 143),(R u37 (R u1 Z1677 1) 37),(R u57 Z2490 57),Z3418⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1892 101),(R (R Z2694 u120 120) u124 124),Z3870⟩,⟨(R u56 Z1195 56),(R u57 Z2080 57),(R (R u57 Z2929 57) u185 185),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4052,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u121 Z1277 121),Z2188,(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨(R Z481 u12 12),Z4148,(R Z481 u12 12),(R Z481 u12 12)⟩,Z1520,Z2376,Z3206⟩,⟨Z894,Z1755,Z2593,Z3560⟩,⟨(R u85 Z1073 85),(R u101 Z1938 101),Z2771,Z3949⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4084,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1353,(R u108 (R u76 Z2267 76) 108),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z671,(R u32 (R u15 Z1559 15) 32),(R u15 Z2398 15),Z3257⟩,⟨Z929,Z1797,Z2644,Z3661⟩,⟨(R u85 Z1112 85),(R u101 Z1987 101),Z2832,Z3992⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4106,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u21 Z1449 21),Z2329,(R u57 Z3111 57)⟩,⟨(R Z721 u80 80),(R u32 Z1608 32),Z2450,Z3325⟩,⟨Z969,(R (R Z1843 u44 44) u164 164),(R u56 Z2660 56),Z3810⟩,⟨(R u85 Z1168 85),(R u56 Z2031 56),(R u57 Z2917 57),Z4013⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u80 80),Z4126,(R (R Z404 u68 68) u80 80),(R (R Z404 u68 68) u80 80)⟩,Z1500,Z2351,Z3175⟩,⟨(R u15 Z786 15),(R u101 (R u65 Z1703 65) 101),Z2547,Z3489⟩,⟨(R u92 Z1026 92),(R u101 Z1898 101),(R u37 (R u21 Z2710 21) 37),Z3899⟩,⟨(R u56 (R u32 Z1200 32) 56),(R u121 Z2102 121),(R u121 Z2933 121),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4056,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1293,(R (R Z2194 u44 44) u171 171),(R u57 Z2954 57)⟩,⟨⟨(R u15 Z529 15),Z4158,(R u15 Z529 15),(R u15 Z529 15)⟩,Z1536,Z2382,Z3210⟩,⟨Z899,Z1765,Z2613,Z3604⟩,⟨(R u21 Z1078 21),Z1958,Z2798,Z3953⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4088,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1363 u28 28) u155 155),(R u37 Z2281 37),(R u57 Z3012 57)⟩,⟨Z681,(R u32 (R u15 Z1563 15) 32),(R u15 Z2402 15),Z3261⟩,⟨Z936,Z1809,(R u56 Z2648 56),Z3668⟩,⟨(R u21 Z1133 21),(R u101 Z1999 101),(R Z2855 u120 120),Z3996⟩⟩,⟨⟨⟨Z288,Z4112,Z288,Z288⟩,(R u21 Z1458 21),Z2335,(R u57 Z3124 57)⟩,⟨(R u15 Z727 15),(R (R u32 (R Z1627 u28 28) 32) u160 160),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3352⟩,⟨Z982,(R u37 Z1876 37),(R u60 (R u56 Z2664 56) 60),Z3817⟩,⟨Z1182,(R Z2058 u120 120),(R u57 Z2921 57),Z4017⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4132,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1506,Z2359,(R (R Z3181 u64 64) u190 190)⟩,⟨(R u32 Z793 32),Z1724,(R Z2562 u178 178),Z3496⟩,⟨(R u21 Z1050 21),(R u37 Z1906 37),(R u101 (R u85 Z2736 85) 101),Z3905⟩,⟨Z1235,Z2117,(R u121 Z2937 121),Z4037⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4042,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u57 Z1251 57),(R (R Z2141 u44 44) u170 170),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z450 65),Z4139,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u32 Z1513 32),Z2369,Z3193⟩,⟨(R u21 (R u1 Z847 1) 21),Z1732,Z2580,Z3517⟩,⟨(R u85 Z1061 85),(R u37 Z1912 37),(R u56 Z2764 56),Z3916⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4063,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1310 u28 28) u154 154),(R u108 (R u76 Z2253 76) 108),(R u121 Z2979 121)⟩,⟨(R u15 Z619 15),(R Z1547 u96 96),Z2388,(R (R Z3234 u64 64) u191 191)⟩,⟨Z908,Z1774,Z2625,Z3639⟩,⟨(R Z1102 u150 150),(R u37 Z1970 37),(R u56 Z2811 56),Z3982⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4099,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u92 Z1369 92),(R Z2299 u173 173),(R u121 Z3037 121)⟩,⟨Z689,Z1571,Z2425,(R (R (R Z3316 u96 96) u120 120) u124 124)⟩,⟨Z945,Z1818,(R u56 Z2653 56),Z3747⟩,⟨(R u21 Z1144 21),(R u56 Z2019 56),(R u56 Z2875 56),Z4001⟩⟩,⟨⟨⟨(R (R Z352 u69 69) u79 79),Z4117,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u85 Z1478 85),Z2342,(R u121 Z3143 121)⟩,⟨(R u15 Z736 15),Z1659,(R u108 Z2473 108),Z3412⟩,⟨Z995,(R u101 Z1889 101),Z2677,Z3854⟩,⟨(R u56 (R u32 Z1191 32) 56),(R u57 Z2070 57),(R u57 Z2926 57),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4048,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u121 Z1268 121),Z2170,(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨Z478,Z4143,Z478,Z478⟩,Z1517,Z2373,Z3199⟩,⟨(R u85 (R u65 Z873 65) 85),Z1750,Z2590,Z3524⟩,⟨(R u85 Z1066 85),(R u101 Z1935 101),(R u56 Z2768 56),Z3944⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4081,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u92 Z1316 92),(R u108 Z2260 108),(R Z2998 u124 124)⟩,⟨Z651,(R u32 (R u15 Z1556 15) 32),(R u15 Z2392 15),Z3246⟩,⟨Z925,Z1787,Z2641,Z3645⟩,⟨(R u85 Z1108 85),(R u37 Z1974 37),(R u56 Z2815 56),Z3986⟩⟩,⟨⟨⟨Z151,Z4103,Z151,Z151⟩,(R u92 (R u76 Z1434 76) 92),(R u101 Z2317 101),(R u121 Z3041 121)⟩,⟨(R (R Z718 u74 74) u80 80),Z1597,Z2437,Z3321⟩,⟨Z957,Z1831,Z2657,Z3769⟩,⟨(R u85 Z1159 85),(R u56 Z2028 56),(R (R (R u56 Z2885 56) u64 64) u184 184),Z4006⟩⟩,⟨⟨⟨Z383,Z4123,Z383,Z383⟩,(R u85 Z1490 85),Z2346,Z3166⟩,⟨(R u32 (R u15 Z780 15) 32),(R u37 (R u1 Z1678 1) 37),Z2511,Z3420⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1894 101),(R (R Z2698 u120 120) u124 124),Z3871⟩,⟨(R u32 Z1196 32),(R u121 Z2093 121),(R u121 Z2930 121),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4053,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u121 Z1280 121),(R (R Z2191 u44 44) u171 171),(R u57 Z2951 57)⟩,⟨⟨(R u15 Z524 15),Z4149,(R u15 Z524 15),(R u15 Z524 15)⟩,Z1525,Z2377,Z3207⟩,⟨Z896,Z1757,Z2594,Z3599⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1939 101),Z2778,Z3950⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z4085,(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,Z1355,(R (R u108 Z2270 108) u124 124),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z675,(R u32 Z1560 32),Z2399,Z3258⟩,⟨Z930,Z1799,Z2645,Z3663⟩,⟨Z1129,(R u101 Z1995 101),Z2849,Z3993⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4107,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u21 Z1452 21),Z2330,(R u57 Z3112 57)⟩,⟨(R Z722 u74 74),(R u32 Z1609 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3327⟩,⟨Z971,(R (R Z1844 u44 44) u164 164),(R u60 Z2661 60),Z3813⟩,⟨(R u85 Z1169 85),Z2033,(R u57 Z2918 57),Z4014⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u80 80),Z4127,(R (R Z405 u68 68) u80 80),(R (R Z405 u68 68) u80 80)⟩,(R u32 Z1501 32),Z2353,Z3178⟩,⟨(R u32 (R u15 Z787 15) 32),(R u101 (R u65 Z1704 65) 101),Z2548,Z3491⟩,⟨(R Z1038 u68 68),(R u101 Z1901 101),(R u37 (R u21 Z2716 21) 37),Z3900⟩,⟨(R u56 Z1201 56),(R u121 Z2106 121),(R u121 Z2934 121),Z4033⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4057,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1294,(R (R Z2195 u44 44) u171 171),(R u57 Z2955 57)⟩,⟨⟨(R u15 Z530 15),Z4159,(R u15 Z530 15),(R u15 Z530 15)⟩,Z1543,Z2383,Z3211⟩,⟨Z901,Z1770,(R Z2615 u179 179),Z3613⟩,⟨(R u21 Z1080 21),(R u37 Z1959 37),Z2799,Z3956⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4090,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z1364 u28 28) u155 155),(R u37 Z2284 37),(R u57 Z3013 57)⟩,⟨Z683,(R u15 Z1565 15),Z2411,Z3262⟩,⟨Z941,Z1810,(R u60 Z2649 60),Z3670⟩,⟨(R u21 Z1140 21),(R u101 Z2000 101),(R Z2856 u120 120),Z3997⟩⟩,⟨⟨⟨Z300,Z4113,Z300,Z300⟩,(R u21 Z1462 21),Z2336,Z3129⟩,⟨(R u15 Z728 15),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3353⟩,⟨Z983,(R u37 Z1879 37),(R u60 (R u56 Z2665 56) 60),Z3820⟩,⟨(R u32 Z1187 32),(R Z2062 u120 120),(R u57 Z2922 57),Z4018⟩⟩,⟨⟨⟨(R u1 Z414 1),Z4133,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1507,Z2361,(R (R Z3182 u64 64) u190 190)⟩,⟨(R u32 Z797 32),Z1726,(R Z2563 u178 178),Z3500⟩,⟨(R u21 Z1052 21),(R u37 Z1907 37),(R u101 (R u85 Z2742 85) 101),Z3906⟩,⟨(R u57 Z1239 57),Z2124,(R u121 Z2938 121),Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4043,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u57 Z1254 57),(R (R Z2143 u44 44) u170 170),(R u121 Z2943 121)⟩,⟨⟨Z466,Z4140,Z466,Z466⟩,(R u32 Z1514 32),Z2370,Z3195⟩,⟨(R u21 (R u1 Z849 1) 21),Z1734,Z2586,Z3519⟩,⟨(R u85 Z1062 85),(R u37 Z1913 37),(R u56 Z2765 56),Z3941⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4064,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1311 u28 28) u154 154),(R u108 Z2254 108),(R u121 Z2980 121)⟩,⟨(R u15 Z621 15),(R Z1548 u96 96),(R u15 Z2389 15),(R (R Z3235 u64 64) u191 191)⟩,⟨Z920,Z1775,Z2626,Z3641⟩,⟨(R u85 Z1103 85),(R u37 Z1971 37),(R u56 Z2812 56),Z3983⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4100,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1393 u75 75),(R u101 Z2304 101),(R u121 Z3038 121)⟩,⟨Z690,(R u15 Z1572 15),(R Z2430 u79 79),Z3317⟩,⟨Z946,Z1819,(R u56 Z2654 56),Z3749⟩,⟨(R Z1154 u151 151),Z2022,(R (R (R u56 Z2880 56) u64 64) u184 184),Z4002⟩⟩,⟨⟨⟨Z370,Z4118,Z370,Z370⟩,(R u85 Z1481 85),Z2343,(R u121 Z3144 121)⟩,⟨(R u15 Z743 15),(R u37 (R u1 Z1666 1) 37),(R Z2485 u80 80),Z3415⟩,⟨Z1001,(R u101 Z1890 101),Z2683,Z3866⟩,⟨(R u32 Z1193 32),(R u57 Z2074 57),(R u57 Z2927 57),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4049,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u121 Z1271 121),Z2181,(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨Z479,Z4146,Z479,Z479⟩,Z1518,Z2374,Z3204⟩,⟨(R u85 (R u65 Z875 65) 85),Z1752,Z2591,Z3525⟩,⟨(R u85 Z1068 85),(R u101 Z1936 101),(R u56 Z2769 56),Z3945⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4082,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1339 u74 74),(R u108 (R u76 Z2262 76) 108),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z654,(R u32 Z1557 32),Z2394,Z3247⟩,⟨Z927,Z1788,Z2642,Z3649⟩,⟨(R u85 Z1109 85),(R Z1983 u167 167),Z2823,Z3990⟩⟩,⟨⟨⟨Z157,Z4104,Z157,Z157⟩,(R (R (R u92 Z1442 92) u96 96) u124 124),(R u101 Z2320 101),Z3105⟩,⟨(R (R Z719 u74 74) u80 80),(R (R Z1600 u79 79) u96 96),Z2439,Z3322⟩,⟨Z959,(R (R Z1839 u44 44) u164 164),(R u60 (R u56 Z2658 56) 60),Z3773⟩,⟨(R u85 Z1166 85),Z2029,(R u57 Z2915 57),Z4007⟩⟩,⟨⟨⟨(R (R Z400 u68 68) u80 80),Z4124,(R (R Z400 u68 68) u80 80),(R (R Z400 u68 68) u80 80)⟩,(R u85 Z1493 85),Z2347,Z3167⟩,⟨(R u15 Z781 15),(R u101 (R u65 Z1692 65) 101),(R u121 Z2516 121),Z3449⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1895 101),(R (R Z2699 u120 120) u124 124),Z3872⟩,⟨(R u56 (R u32 Z1197 32) 56),(R u121 Z2096 121),(R u121 Z2931 121),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4054,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1282,(R (R Z2192 u44 44) u171 171),(R u57 Z2952 57)⟩,⟨⟨(R u15 Z525 15),Z4152,(R u15 Z525 15),(R u15 Z525 15)⟩,Z1532,Z2378,Z3208⟩,⟨Z897,Z1758,Z2600,Z3602⟩,⟨Z1076,(R u101 Z1941 101),Z2796,Z3951⟩⟩,⟨⟨⟨Z88,Z4086,Z88,Z88⟩,Z1358,Z2276,(R u57 Z3010 57)⟩,⟨Z677,(R u32 (R u15 Z1561 15) 32),(R u15 Z2400 15),Z3259⟩,⟨Z931,Z1801,Z2646,Z3665⟩,⟨(R u21 Z1130 21),(R u101 Z1996 101),Z2850,Z3994⟩⟩,⟨⟨⟨Z284,Z4108,Z284,Z284⟩,(R u21 Z1455 21),Z2332,(R u57 Z3117 57)⟩,⟨(R (R Z723 u74 74) u80 80),(R u32 Z1614 32),(R (R Z2457 u44 44) u176 176),Z3328⟩,⟨Z972,(R u108 Z1852 108),(R u60 Z2662 60),Z3814⟩,⟨(R u85 Z1170 85),Z2046,(R u57 Z2919 57),Z4015⟩⟩,⟨⟨⟨Z406,Z4128,Z406,Z406⟩,(R u32 Z1503 32),Z2354,(R (R Z3179 u64 64) u190 190)⟩,⟨(R u32 Z791 32),Z1712,Z2551,Z3493⟩,⟨(R u21 Z1044 21),(R u101 (R Z1904 u69 69) 101),(R u37 (R u21 Z2719 21) 37),Z3901⟩,⟨(R u56 (R u32 Z1202 32) 56),(R u121 Z2109 121),(R u121 Z2935 121),Z4034⟩⟩⟩,⟨⟨⟨⟨Z35,Z4058,Z35,Z35⟩,Z1296,(R u108 Z2198 108),(R u57 Z2956 57)⟩,⟨⟨(R u15 Z531 15),Z4160,(R u15 Z531 15),(R u15 Z531 15)⟩,Z1544,Z2385,Z3231⟩,⟨Z903,Z1771,(R Z2616 u179 179),Z3632⟩,⟨(R u21 Z1081 21),(R u37 Z1960 37),(R Z2802 u120 120),Z3959⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4092,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1365 u28 28) u155 155),(R u37 Z2285 37),(R u57 Z3014 57)⟩,⟨Z684,Z1566,Z2414,Z3263⟩,⟨Z942,Z1811,Z2650,Z3689⟩,⟨(R u21 Z1141 21),Z2011,(R u56 Z2862 56),Z3998⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4114,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u21 Z1464 21),Z2339,(R u121 Z3132 121)⟩,⟨(R u15 Z730 15),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R u108 Z2462 108),Z3359⟩,⟨Z989,(R u37 Z1880 37),(R u56 Z2666 56),Z3823⟩,⟨Z1188,(R Z2063 u120 120),(R u57 Z2923 57),Z4020⟩⟩,⟨⟨⟨(R u1 Z420 1),Z4134,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1510,Z2365,(R Z3183 u190 190)⟩,⟨Z830,Z1727,(R Z2565 u178 178),Z3501⟩,⟨(R u21 Z1057 21),(R u37 Z1908 37),(R u101 (R u85 Z2745 85) 101),Z3908⟩,⟨(R u57 Z1242 57),Z2135,(R u121 Z2939 121),Z4039⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
