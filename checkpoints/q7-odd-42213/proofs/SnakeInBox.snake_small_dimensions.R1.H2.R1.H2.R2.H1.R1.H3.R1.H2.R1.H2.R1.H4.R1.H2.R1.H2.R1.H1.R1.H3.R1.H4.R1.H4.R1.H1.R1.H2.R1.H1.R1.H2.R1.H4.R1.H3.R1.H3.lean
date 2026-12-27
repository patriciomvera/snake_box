import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s1876627 : Store4 := (node (node (node (node (node (lf 57349) (lf 1153027620231151776) (lf 15638257865) (lf 1736788)) (node (lf 5838659591) (lf 15906480325) (lf 16443547829) (lf 5838659591)) (node (lf 56628003282983) (lf 15101272277) (lf 3162371) (lf 56628003282983)) (node (lf 12617949332) (lf 140202833862871) (lf 3227975) (lf 12617949332))) (node (node (lf 4765048839) (lf 125358017413317) (lf 1957999) (lf 139649252048936)) (node (lf 51129237069845) (lf 1712209) (lf 8389615707) (lf 51129237069845)) (node (lf 127555161366664) (lf 53332555816989) (lf 3244303) (lf 127555161366664)) (node (lf 3959840795) (lf 9445746397716005191840) (lf 3277149) (lf 3959840795))) (node (node (lf 26939175854089) (lf 126457663258823) (lf 958515) (lf 125357748158536)) (node (lf 1812127759) (lf 1728595) (lf 563017031415988284) (lf 1812127759)) (node (lf 4228243495) (lf 123709890977949) (lf 3309861) (lf 4228243495)) (node (lf 68723570810909) (lf 134156258181349) (lf 3342703) (lf 68723570810909))) (node (node (lf 1220629) (lf 745549) (lf 2056403) (lf 139654889193596)) (node (lf 12953329821) (lf 9003002018649834406036) (lf 9445881521099734106334) (lf 12953329821)) (node (lf 12953460905) (lf 1826911) (lf 3309875) (lf 12953460905)) (node (lf 8523341871) (lf 135255904026855) (lf 1277980) (lf 8523341871)))) (node (node (node (lf 1409359877) (lf 46734412161093) (lf 15638012073) (lf 1884262)) (node (lf 87970997764232) (lf 5436465223) (lf 974935) (lf 87970997764232)) (node (lf 1384489) (lf 6376104027) (lf 3252619) (lf 1384489)) (node (lf 134153036538004) (lf 1144036915530088654) (lf 3195211) (lf 134153036538004))) (node (node (lf 9740061023700435124228) (lf 47834058006599) (lf 1648378493358686254) (lf 123157382692916)) (node (lf 51129237020685) (lf 12396644407632502292552) (lf 8255135803) (lf 51129237020685)) (node (lf 163831125229612) (lf 68725987057749) (lf 3227925) (lf 163831125229612)) (node (lf 35738222026805) (lf 6913040483) (lf 3162467) (lf 35738222026805))) (node (node (lf 44533509529617) (lf 40136939708425) (lf 1007715) (lf 138552693194836)) (node (lf 423372451980984334) (lf 5839151123) (lf 9445872513900345131228) (lf 423372451980984334)) (node (lf 7449468943) (lf 139103322218709) (lf 3227943) (lf 7449468943)) (node (lf 95509714816837451367415836) (lf 1892455) (lf 3277179) (lf 95509714816837451367415836))) (node (node (lf 29139004465157) (lf 14631420108) (lf 958549) (lf 29139004465157)) (node (lf 15100813457) (lf 1761367) (lf 9445881518900173848766) (lf 15100813457)) (node (lf 3959840787) (lf 53332690001999) (lf 3244349) (lf 3959840787)) (node (lf 1581121) (lf 1908841) (lf 109961632350236) (lf 1581121)))) (node (node (node (lf 4630683653) (lf 55530236715013) (lf 68726792429613) (lf 105564391079976)) (node (lf 118757994446984) (lf 7449731143) (lf 17114783975) (lf 118757994446984)) (node (lf 26940786647049) (lf 8255168603) (lf 3350935) (lf 26940786647049)) (node (lf 2015382) (lf 53332555735073) (lf 3342667) (lf 2015382))) (node (node (lf 13490266249) (lf 56630687948871) (lf 17114718415) (lf 139650057355316)) (node (lf 8117414157133615890572) (lf 15101206735) (lf 17114816731) (lf 8117414157133615890572)) (node (lf 4094009381) (lf 68725987057693) (lf 3244315) (lf 4094009381)) (node (lf 68723570860061) (lf 59930162520101) (lf 3178861) (lf 68723570860061))) (node (node (lf 2951695242168969035784) (lf 468418346611146760) (lf 811059) (lf 126458870415456)) (node (lf 4362346513) (lf 1744981) (lf 9445872510601273245884) (lf 4362346513)) (node (lf 26941189333009) (lf 139103322218653) (lf 3195179) (lf 26941189333009)) (node (lf 139100905971869) (lf 61029808136231) (lf 1179664) (lf 139100905971869))) (node (node (lf 10182836931262867980292) (lf 7315529805) (lf 8389566517) (lf 10182836931262867980292)) (node (lf 29139809902597) (lf 531472590289027094) (lf 141304359002305) (lf 29139809902597)) (node (lf 33538661834773) (lf 6510338127) (lf 3350935) (lf 33538661834773)) (node (lf 35738221944865) (lf 7047274569) (lf 125354795368476) (lf 35738221944865)))) (node (node (node (lf 4764803079) (lf 11953940561512800755716) (lf 16980484325) (lf 123156577386536)) (node (lf 6107144219) (lf 14966989007) (lf 2023655) (lf 6107144219)) (node (lf 468400752277356552) (lf 14832853147) (lf 3293449) (lf 468400752277356552)) (node (lf 4094124059) (lf 53332622835744) (lf 3342673) (lf 4094124059))) (node (node (lf 3154255887) (lf 127007486189767) (lf 1153052362329948336) (lf 126456722931776)) (node (lf 4228128791) (lf 15101206729) (lf 68727329366109) (lf 4228128791)) (node (lf 3288719399) (lf 105180088500219139439820828) (lf 3178789) (lf 3288719399)) (node (lf 35738221912093) (lf 4280131071041755430980) (lf 3211631) (lf 35738221912093))) (node (node (lf 3422724115) (lf 8560262138234951729288) (lf 2056437) (lf 138553766936676)) (node (lf 53330676293661) (lf 522464291522641940) (lf 572024230805094462) (lf 53330676293661)) (node (lf 35737416605713) (lf 139103053652125) (lf 3244337) (lf 35737416605713)) (node (lf 4362592303) (lf 4353927054535982366758) (lf 123154966773776) (lf 4362592303))) (node (node (lf 14295670933) (lf 7315628109) (lf 16980549861) (lf 14295670933)) (node (lf 55528894275589) (lf 9076798002144061472918) (lf 17249050849) (lf 55528894275589)) (node (lf 522450545680990244) (lf 69825364418639) (lf 3293509) (lf 522450545680990244)) (node (lf 292768064666468384) (lf 7047028777) (lf 1376296) (lf 292768064666468384))))) (node (node (node (node (lf 155653) (lf 1153027620231053472) (lf 15638257833) (lf 1753174)) (node (lf 1761431) (lf 13758931085) (lf 16443416757) (lf 1761431)) (node (lf 56627600613383) (lf 14564368585) (lf 3187075) (lf 56627600613383)) (node (lf 16376103093) (lf 140202833862863) (lf 3293511) (lf 16376103093))) (node (node (lf 1122313) (lf 125358554284229) (lf 69826438291535) (lf 105565196386356)) (node (lf 33537319477269) (lf 53331750412361) (lf 8389615675) (lf 33537319477269)) (node (lf 385069) (lf 68725718605909) (lf 3293455) (lf 385069)) (node (lf 8254873627) (lf 9445746397716005126304) (lf 3293533) (lf 8254873627))) (node (node (lf 44533509398543) (lf 126458200178887) (lf 1007735) (lf 126457259802696)) (node (lf 4228079639) (lf 5839167571) (lf 563017030879117372) (lf 4228079639)) (node (lf 3154436111) (lf 139103053766869) (lf 3326245) (lf 3154436111)) (node (lf 68723570745373) (lf 129757943210180) (lf 3252619) (lf 68723570745373))) (node (node (lf 29139004465171) (lf 745551) (lf 137455464251602) (lf 29139004465171)) (node (lf 15100813469) (lf 9002984002601856041108) (lf 9445881521099734106302) (lf 15100813469)) (node (lf 12953460881) (lf 53332690034775) (lf 3326259) (lf 12953460881)) (node (lf 11732696719620923932718) (lf 130857454854342) (lf 92369446043676) (lf 11732696719620923932718)))) (node (node (node (lf 4630585349) (lf 55530505183301) (lf 1049465172316979368) (lf 2064508)) (node (lf 972865490509791368) (lf 6376005711) (lf 8523800679) (lf 972865490509791368)) (node (lf 26940786663461) (lf 8255152219) (lf 3260675) (lf 26940786663461)) (node (lf 1556630) (lf 1843297) (lf 3244363) (lf 1556630))) (node (node (lf 9740205138888510980100) (lf 56630151028807) (lf 1648386740299874350) (lf 125356405981236)) (node (lf 51131384569877) (lf 12396576851988690042896) (lf 13946306041455445753914) (lf 51131384569877)) (node (lf 3288703013) (lf 53332555767837) (lf 3277077) (lf 3288703013)) (node (lf 35738222026781) (lf 194620404039779) (lf 3228003) (lf 35738222026781))) (node (node (lf 2951623176328392572936) (lf 468418346611163204) (lf 1007699) (lf 138552827412566)) (node (lf 1318945) (lf 14430150867) (lf 9445872513900345131196) (lf 1318945)) (node (lf 4058562945784431820814) (lf 123709890928797) (lf 3309863) (lf 4058562945784431820814)) (node (lf 106115557138589) (lf 61029942616135) (lf 3309947) (lf 106115557138589))) (node (node (lf 46731190509573) (lf 1679437) (lf 958517) (lf 46731190509573)) (node (lf 15101075617) (lf 531476438915366982) (lf 9408965512754617893054) (lf 15101075617)) (node (lf 1378133375302656018) (lf 69825498701911) (lf 3277117) (lf 1378133375302656018)) (node (lf 35738356260913) (lf 7047274597) (lf 116558702215196) (lf 35738356260913)))) (node (node (node (lf 4630814725) (lf 55531042086981) (lf 1639378441399468108) (lf 109962437656616)) (node (lf 118757994430600) (lf 5302181903) (lf 17114783959) (lf 118757994430600)) (node (lf 468400752277372964) (lf 8255135771) (lf 3178761) (lf 468400752277372964)) (node (lf 16510337174) (lf 53332622934096) (lf 3178833) (lf 16510337174))) (node (node (lf 9887797121271134789636) (lf 56630687883271) (lf 16040960209) (lf 109964048269376)) (node (lf 2214813719) (lf 123709085556937) (lf 2072701) (lf 2214813719)) (node (lf 7315234853) (lf 68725718556749) (lf 3326235) (lf 7315234853)) (node (lf 35738221977645) (lf 55531981545509) (lf 3195245) (lf 35738221977645))) (node (node (lf 7674638256168252833928) (lf 114912455614661) (lf 679987) (lf 138553498501216)) (node (lf 6509830161) (lf 51132995510293) (lf 2089087) (lf 6509830161)) (node (lf 35737416622097) (lf 139103053717709) (lf 3244331) (lf 35737416622097)) (node (lf 1564735) (lf 4353927054535982596166) (lf 92368640737296) (lf 1564735))) (node (node (lf 10182981046450943836164) (lf 6241755205) (lf 7852564565) (lf 10182981046450943836164)) (node (lf 55528894308389) (lf 531476438915268630) (lf 17249067233) (lf 55528894308389)) (node (lf 29140480991253) (lf 8523620447) (lf 3178821) (lf 29140480991253)) (node (lf 292768064666468384) (lf 7047274537) (lf 126454307012636) (lf 292768064666468384)))) (node (node (node (lf 4764852231) (lf 117111747322053) (lf 15906676941) (lf 125355600674856)) (node (lf 6107389979) (lf 14966972615) (lf 2023639) (lf 6107389979)) (node (lf 15570698409) (lf 1810525) (lf 3326217) (lf 15570698409)) (node (lf 8254890043) (lf 53332488618016) (lf 3178845) (lf 8254890043))) (node (node (lf 3154239495) (lf 127008023060679) (lf 1153052362061512880) (lf 138551351017536)) (node (lf 6375612439) (lf 123709085524113) (lf 68726792364093) (lf 6375612439)) (node (lf 4228259887) (lf 105181121531399715726917660) (lf 3195173) (lf 4228259887)) (node (lf 68723839311917) (lf 4280131071041755430948) (lf 3244399) (lf 68723839311917))) (node (node (lf 5570207763) (lf 8560262142083443769480) (lf 2007251) (lf 139653278580836)) (node (lf 53330676293649) (lf 522468140014665748) (lf 572024230804963390) (lf 53330676293649)) (node (lf 35737416572945) (lf 9298167940976811344076) (lf 3309873) (lf 35737416572945)) (node (lf 69823350956079) (lf 135805726957799) (lf 125353990062096) (lf 69823350956079))) (node (node (lf 117110136348821) (lf 6241755149) (lf 16980549845) (lf 117110136348821)) (node (lf 10773348923201055662084) (lf 14564384981) (lf 17249050817) (lf 10773348923201055662084)) (node (lf 522450545680990228) (lf 6376054863) (lf 3342661) (lf 522450545680990228)) (node (lf 35738289045536) (lf 15638257893) (lf 1474612) (lf 35738289045536))))) (node (node (node (node (lf 155655) (lf 1153027620096835744) (lf 15638241481) (lf 1835104)) (node (lf 10805764245) (lf 15906611405) (lf 1040503) (lf 10805764245)) (node (lf 1324083581899038726) (lf 15101272265) (lf 3195139) (lf 1324083581899038726)) (node (lf 134153036538004) (lf 140202699612375) (lf 3342663) (lf 134153036538004))) (node (node (lf 40134925950983) (lf 125358554316997) (lf 69826438291503) (lf 109963242962996)) (node (lf 51129505521685) (lf 53331750395977) (lf 8523833435) (lf 51129505521685)) (node (lf 483373) (lf 51133398294557) (lf 3326223) (lf 483373)) (node (lf 4501284810151336230938) (lf 9445746397715736690848) (lf 3342685) (lf 4501284810151336230938))) (node (node (lf 18143082815497) (lf 1646665) (lf 974931) (lf 138551887888456)) (node (lf 4228046863) (lf 6107603027) (lf 4612235521360850026556) (lf 4228046863)) (node (lf 7449468967) (lf 121510733455517) (lf 3162407) (lf 7449468967)) (node (lf 95507501207548606221221916) (lf 134155989721284) (lf 3187075) (lf 95507501207548606221221916))) (node (node (lf 46731190509587) (lf 181425459019852) (lf 1024117) (lf 46731190509587)) (node (lf 123708011454621) (lf 9003002017000365523092) (lf 9445881521099733975230) (lf 123708011454621)) (node (lf 3959857203) (lf 69825498701915) (lf 3178813) (lf 3959857203)) (node (lf 17114341567) (lf 135255501365446) (lf 98966515908636) (lf 17114341567)))) (node (node (node (lf 4630618117) (lf 55531042054213) (lf 1941613) (lf 2080894)) (node (lf 118757994446996) (lf 7449747535) (lf 8523800663) (lf 118757994446996)) (node (lf 22542605918217) (lf 6241869851) (lf 3293443) (lf 22542605918217)) (node (lf 2015422) (lf 53332690051153) (lf 3260747) (lf 2015422))) (node (node (lf 11342585993) (lf 56630687899719) (lf 17114718439) (lf 126455917625396)) (node (lf 2213753419977885646860) (lf 12396644407632502292496) (lf 17114833147) (lf 2213753419977885646860)) (node (lf 4094042157) (lf 68725987057741) (lf 3293461) (lf 4094042157)) (node (lf 68723839311931) (lf 1876069) (lf 3309923) (lf 68723839311931))) (node (node (lf 2951695233922430500872) (lf 468414498119122952) (lf 1007667) (lf 139652339056726)) (node (lf 4362346525) (lf 14698586323) (lf 9445872513900345000124) (lf 4362346525)) (node (lf 1450033) (lf 139103322218701) (lf 3326247) (lf 1450033)) (node (lf 139101174472885) (lf 61029808365639) (lf 3342715) (lf 139101174472885))) (node (node (lf 46732801187861) (lf 5436448837) (lf 8389566565) (lf 46732801187861)) (node (lf 29140078370853) (lf 423386199232135190) (lf 17249067261) (lf 29140078370853)) (node (lf 1482805) (lf 6510338135) (lf 3326269) (lf 1482805)) (node (lf 35738356260897) (lf 57731273498697) (lf 117658213859356) (lf 35738356260897)))) (node (node (node (lf 1543577607) (lf 55531042021381) (lf 1639370194458083372) (lf 116559507521576)) (node (lf 1946378259) (lf 7449862223) (lf 2089207) (lf 1946378259)) (node (lf 468396903785332744) (lf 4501428942933745877018) (lf 3211529) (lf 468396903785332744)) (node (lf 4228358203) (lf 436900847076114464) (lf 3211601) (lf 4228358203))) (node (node (lf 112710479126669) (lf 12027736546106405347334) (lf 1153052362330144976) (lf 123158187999296)) (node (lf 6375612443) (lf 15101206733) (lf 68727732019293) (lf 6375612443)) (node (lf 7315365933) (lf 51132995575837) (lf 3244321) (lf 7315365933)) (node (lf 35738221977629) (lf 59930430971973) (lf 3309933) (lf 35738221977629))) (node (node (lf 1543675923) (lf 8560262142083443769540) (lf 4501537042519412064306) (lf 139653010145376)) (node (lf 6510092321) (lf 522468140014780484) (lf 69826438225983) (lf 6510092321)) (node (lf 35737416605737) (lf 121510330736797) (lf 3309867) (lf 35737416605737)) (node (lf 4362592315) (lf 4353927054535982596134) (lf 98965710602256) (lf 4362592315))) (node (node (lf 12147990677) (lf 7315497029) (lf 7852564533) (lf 12147990677)) (node (lf 55528088969221) (lf 8191327264458147414166) (lf 17249067201) (lf 55528088969221)) (node (lf 33538661720085) (lf 69825364451415) (lf 3227973) (lf 33538661720085)) (node (lf 35738289143856) (lf 7047258185) (lf 138548935098396) (lf 35738289143856)))) (node (node (node (lf 2617434119) (lf 125908377215173) (lf 16980484301) (lf 126455112319016)) (node (lf 10404369013426366930962) (lf 16040714439) (lf 2056315) (lf 10404369013426366930962)) (node (lf 127555161366664) (lf 53332555817045) (lf 3244301) (lf 127555161366664)) (node (lf 4228341811) (lf 9445746397716005191888) (lf 3195229) (lf 4228341811))) (node (node (lf 9961593105863934074886) (lf 127008023109831) (lf 1007733) (lf 139650862661696)) (node (lf 6375612431) (lf 14027399313) (lf 563017031416119388) (lf 6375612431)) (node (lf 3288719375) (lf 105181121517887267174711324) (lf 3227941) (lf 3288719375)) (node (lf 68723839311901) (lf 4280113054993776934948) (lf 3285391) (lf 68723839311901))) (node (node (lf 3422740499) (lf 8560262142083443753096) (lf 2056439) (lf 138553901154406)) (node (lf 10625756967207516209168) (lf 9003002018649834406084) (lf 572024230268092478) (lf 10625756967207516209168)) (node (lf 11215841098488869093392) (lf 9298167940976811344028) (lf 3326257) (lf 11215841098488869093392)) (node (lf 8523358271) (lf 131407277777095) (lf 138548129792016) (lf 8523358271))) (node (node (lf 1237015) (lf 14027432133) (lf 16980549813) (lf 1237015)) (node (lf 10773348927599370608644) (lf 15101272279) (lf 141304224555201) (lf 10773348927599370608644)) (node (lf 522446697188851732) (lf 8523604055) (lf 3162439) (lf 522446697188851732)) (node (lf 35738154827808) (lf 128108608659657) (lf 1572928) (lf 35738154827808))))) (node (node (node (node (lf 141838207991812) (lf 1613893) (lf 15638241449) (lf 1867876)) (node (lf 14563860629) (lf 1695823) (lf 974951) (lf 14563860629)) (node (lf 1324114368627269638) (lf 1008925627905638600) (lf 3227907) (lf 1324114368627269638)) (node (lf 16376045716) (lf 1008928926708973774) (lf 3162443) (lf 16376045716))) (node (node (lf 40134926016521) (lf 1630279) (lf 1648386740300070990) (lf 116560312827956)) (node (lf 51131384602653) (lf 53331750363153) (lf 8523833403) (lf 51131384602653)) (node (lf 483375) (lf 53332555767885) (lf 3178773) (lf 483375)) (node (lf 1548349) (lf 9445746396616225063072) (lf 3318163) (lf 1548349))) (node (node (lf 26940249612297) (lf 44535120453701) (lf 974899) (lf 139651399532616)) (node (lf 279240770828025870) (lf 6107619411) (lf 563013732344234044) (lf 279240770828025870)) (node (lf 7449600047) (lf 123709890928845) (lf 3211559) (lf 7449600047)) (node (lf 95509714830349899919622172) (lf 134156258156740) (lf 3219847) (lf 95509714830349899919622172))) (node (node (lf 46732801122323) (lf 1794253) (lf 958565) (lf 46732801122323)) (node (lf 12953329809) (lf 9003002018649834291348) (lf 9445881521099197104318) (lf 12953329809)) (node (lf 3557187603) (lf 6510338139) (lf 3195197) (lf 3557187603)) (node (lf 17047224511) (lf 135255904018630) (lf 105563585773596) (lf 17047224511)))) (node (node (node (lf 2483200005) (lf 46734143692805) (lf 68726792429645) (lf 98967321215016)) (node (lf 118757323341960) (lf 6375989319) (lf 7986798679) (lf 118757323341960)) (node (lf 26940786663433) (lf 6376087635) (lf 3326211) (lf 26940786663433)) (node (lf 16510337174) (lf 53332690051105) (lf 3293515) (lf 16510337174))) (node (node (lf 13490069641) (lf 47833655336967) (lf 16040911055) (lf 138550545711156)) (node (lf 6936696433977169445004) (lf 123709085573321) (lf 16980599003) (lf 6936696433977169445004)) (node (lf 7315267629) (lf 53332555702301) (lf 3326229) (lf 7315267629)) (node (lf 68723570860085) (lf 59930162520133) (lf 3342691) (lf 68723570860085))) (node (node (lf 2951695242168969052172) (lf 468418346611163144) (lf 811091) (lf 125359358771296)) (node (lf 6509830173) (lf 14698602707) (lf 9445872513899808129212) (lf 6509830173)) (node (lf 35737416622121) (lf 123709890863261) (lf 3162411) (lf 35737416622121)) (node (lf 139101174472861) (lf 56631493189671) (lf 85771570872336) (lf 139101174472861))) (node (node (lf 46732801122309) (lf 6241787981) (lf 8389566549) (lf 46732801122309)) (node (lf 55528357437477) (lf 531476438915366934) (lf 141304359002337) (lf 55528357437477)) (node (lf 33538661834789) (lf 69825498701903) (lf 3244351) (lf 33538661834789)) (node (lf 35738356162593) (lf 57731273498665) (lf 123155772080156) (lf 35738356162593)))) (node (node (node (lf 2617319431) (lf 11953868503918762827780) (lf 1639378441399271468) (lf 117659019165736)) (node (lf 3959660571) (lf 14027448519) (lf 16577781975) (lf 3959660571)) (node (lf 468400752277372936) (lf 14967087323) (lf 3227913) (lf 468400752277372936)) (node (lf 4094124083) (lf 53332622934048) (lf 3293521) (lf 4094124083))) (node (node (lf 13691486349) (lf 12027736550504854511622) (lf 1071986469257216176) (lf 125357211287616)) (node (lf 2214780943) (lf 123709085556881) (lf 68727731888189) (lf 2214780943)) (node (lf 3984766962290204639244) (lf 68725718556701) (lf 3326241) (lf 3984766962290204639244)) (node (lf 68723839311925) (lf 59930162274341) (lf 3342701) (lf 68723839311925))) (node (node (lf 1812111379) (lf 8560226109437932765320) (lf 2023669) (lf 126459138850916)) (node (lf 35736342732817) (lf 522468140014780436) (lf 572024230805094494) (lf 35736342732817)) (node (lf 26941055115281) (lf 139103053717661) (lf 3326251) (lf 26941055115281)) (node (lf 69823350956091) (lf 4353900032388126785574) (lf 109960827043856) (lf 69823350956091))) (node (node (lf 14295474325) (lf 5167947789) (lf 7852433461) (lf 14295474325)) (node (lf 55528894341157) (lf 9076798002144061571222) (lf 141304358772929) (lf 55528894341157)) (node (lf 270245118056103956) (lf 6376087639) (lf 3260741) (lf 270245118056103956)) (node (lf 35738289143840) (lf 7047258153) (lf 139648446742556) (lf 35738289143840)))) (node (node (node (lf 4764917767) (lf 116561924391109) (lf 138554371768524) (lf 138549740404776)) (node (lf 33537051025429) (lf 16040845519) (lf 8523849851) (lf 33537051025429)) (node (lf 15570641032) (lf 68725987057755) (lf 3326221) (lf 15570641032)) (node (lf 8254906427) (lf 8302034753247350751392) (lf 3244381) (lf 8254906427))) (node (node (lf 9346855575561) (lf 117661570236615) (lf 958547) (lf 123158724870216)) (node (lf 6375858209) (lf 15101206673) (lf 563017031416119356) (lf 6375858209)) (node (lf 7449485359) (lf 123709890978005) (lf 3260709) (lf 7449485359)) (node (lf 68723570810925) (lf 4280131071041755185188) (lf 3309935) (lf 68723570810925))) (node (node (lf 3025491222364862709779) (lf 647245) (lf 2023635) (lf 139653412798566)) (node (lf 10805813393) (lf 8117540287063797563540) (lf 572022031244836926) (lf 10805813393)) (node (lf 11215908654132681342992) (lf 9298167940976408625308) (lf 3227955) (lf 11215908654132681342992)) (node (lf 8523341883) (lf 1108016365787996358) (lf 139647641436176) (lf 8523341883))) (node (node (lf 5838659603) (lf 14832738501) (lf 16443547861) (lf 5838659603)) (node (lf 25841275035655) (lf 123709622493385) (lf 17248821441) (lf 25841275035655)) (node (lf 522450545680875540) (lf 140202833862875) (lf 3211591) (lf 522450545680875540)) (node (lf 869299194305052832) (lf 128108608659625) (lf 1638472) (lf 869299194305052832))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbaa331c22d05d5 0x136a332c23106d2 0xb0c1774667893e 0x12f422582d48cd3) (w 0x111422584da8cd7 0x19be27b83a68cdb 0xbb6179844505d9 0xbce2688459099d)) (q (w 0x882222c22d05d9 0x12bc26482dd0832 0xb7a22cc2cd08f6 0x132216fc2e708b6) (w 0xb5a173c47b095a 0x127c26044af8586 0xbd422f82f8899f 0xbe61d483d285eb))) (q (q (w 0x134625684f10999 0xe72338c5c70b11 0x12b426646738572 0x73423e84d08ceb) (w 0x19e624f84d68cef 0x18d216dc46905b5 0x195233dc633060a 0x132a33ec647060a)) (q (w 0xfac327467f895a 0x1a0e24284d88d03 0x1a162f280790bd5 0x81210dc21b05bd) (w 0xae41d3468782c2 0x17a418285ee8d13 0x5fc22081768d17 0x185403c860e82ef)))) (q (q (q (w 0x110620c82f282ff 0x136a30ac48509b5 0x169c2c7468d893a 0x1a3e09482650aaa) (w 0x1332348c1cd0999 0x14442ab4693834e 0x12540c745578252 0x1a5e16182d88d2b)) (q (w 0x189a34cc4510779 0x189e342807500ee 0xd661ac841d05e5 0x188a342c1d10309) (w 0x48234dc62901d6 0x38431a412182c2 0x1034179469d81c6 0x1a5e23486968d3f))) (q (q (w 0x47a350c4a509b5 0x12540c846a38812 0x15562aa81288d4b 0xa6c18b827f04d1) (w 0xbba353c3a5074e 0x126c0c846a98cda 0x1a1623e86848d57 0x812090c4090241)) (q (w 0x86a356c0e1039e 0xbc045421b86aa 0x1ac601780908d5f 0x16e2359c21d0789) (w 0x10a4338c2650ce2 0x1ade0ee81fa8d6b 0x12b427046b981aa 0x1af62e185068d77))))) (q (q (q (q (w 0x162a35fc0070aa6 0x1af613280070d7a 0xeea360c5c30b15 0xdac17546c38892) (w 0x144428746c5891a 0xb5422783b88a1f 0x1a360e9868c8a23 0x12f2363c0f30225)) (q (w 0x1b416b46c9893e 0x10d2365c4770656 0x83416a441f883e 0x142428380068d9b) (w 0x1894106862a8a0f 0x1b3e2ab85c08a13 0x4a2368c2750979 0x154c09446bf8d7e))) (q (q (w 0x1b4e22483b88aa7 0x13022c5c58b04c9 0x1b5e16a86d58896 0x1a36cc44d09b5) (w 0xe5a280c5030a02 0x1f417645038656 0x138e25684e28db7 0x51c21481d70d9d)) (q (w 0x130236ec4d709b6 0xdac31046df889a 0xd5c17046178c2e 0x1b86067839685c3) (w 0x24a371c2cb05ed 0x1f417846e58062 0x1ba610382de8dcf 0x1bae1be81dd09b5)))) (q (q (q (w 0x5f4376c4510775 0x8b41be82ec8ddf 0x1bce19b82d68de3 0x26604b80990d1d) (w 0x130237ac3a907a9 0x1bde237849f066e 0x1be621184250d1d 0xe9a37dc44f07ad)) (q (w 0x142416c46fd8566 0x1aaa37fc2450586 0xdf433046ab8106 0x1840c2464b8c96) (w 0x8b41eb470185b2 0x119426747038752 0x1c1e21084d68e0b 0xdf4384c4850ccd))) (q (q (w 0x12540f2818c8e17 0x1c3e10383bc8e1b 0xbaa388c42107bd 0xb5a37dc22d0df6) (w 0x1c4e19b82c308ca 0xbc2265c4190995 0x12243344715845a 0x1c5e24b83e68cd3)) (q (w 0xf82287c50f000d 0x125c1f247198922 0x9c128471b87f6 0x1c2e0e9870a8e3b) (w 0x63a38fc48d0dd5 0x89c17547218932 0x1c960f3818e8e47 0xf5a393c1d30315)))))) (q (q (q (q (q (w 0x127c37547298752 0x123c38146eb891a 0x1cae0f286948e07 0x1bca388c2270e21) (w 0x15d2379c47700da 0x1b0610c82650d82 0x139e273845d09d1 0x13a6322820d0cb1)) (q (w 0x1c0a359c47f0d65 0x123c331470387da 0x199624786648cc7 0x1b82396c479078d) (w 0x11f4380472f8662 0x1c5624787148e03 0x1a286c50d000d 0x142c00345058a0a))) (q (q (w 0x142e2a78128800f 0x5aa094c5510251 0x15840b5454f8abe 0x5ae2b1816a8aa3) (w 0x9922afc58704c9 0x163413245618b12 0x161e2c782648ac7 0xeaa132c59104c9)) (q (w 0x16bc1d545898b56 0x163e2d683aa8b1b 0x12aa1d5c5a90755 0x173425545918b92) (w 0x12ae2e584aa8b53 0x15f22a2c5c50a89 0x1714285457d8b8a 0x157e2e2855e8a17)))) (q (q (q (w 0x14ea1d5c5c50755 0x171c2b3453b8b8e 0x16762e3859c8acf 0x14122d5c5c70b65) (w 0x171c09445058b8e 0x15862e385608253 0x14a228bc5c30a2d 0x170c29e45298b86)) (q (w 0x15262e185488a7b 0x16022bac5c30ae9 0x170c2a745818b86 0x16262e185888a9f) (w 0x15da29fc5bd0a7d 0x16f400345778b7a 0x158e2de8562800f 0x148a28cc5a70a31))) (q (q (w 0x169c29645238b4e 0x15e62d385788a5b 0x165a2c1c5a70b05 0x169c2d145978b4e) (w 0x14362d3850c8b47 0x14922c3c5a70b0d 0x15c42a145258ae2 0x14ce2b885328a87)) (q (w 0x146a2a6c5710a99 0x15c4297451b8ae2 0x15b62b8856c8a5f 0x14da28fc5710a3d) (w 0x15c42ae45378ae2 0x5ae2b8816a8abb 0x1bba22cc26708b1 0x10341e3457181e6))))) (q (q (q (q (w 0xc6c2d6c4c70b4f 0xefa2d7c47f05be 0x1a640bc45b381e6 0x59435f45bd81e6) (w 0x11d42de45c382ce 0x17160da81fc8b7b 0x7da2e3c49907c9 0x102412d45c983ba)) (q (w 0x6d42e4425b8572 0x1894116862c8b97 0xb2411785068b9b 0x161a377c2ef05da) (w 0x191a398c37b06ee 0x196a399c65b041a 0x179239ac64707ea 0xe7239bc1b7037a))) (q (q (w 0x18aa158c3830562 0xf8239cc46708d6 0x11d40bc473b885a 0x81c172473d81e6) (w 0xeec22484bc8e7f 0x40c35f474188da 0x12b427246bf8202 0x7fe0e981fe8e87)) (q (w 0x1152350c3650d41 0xc7416a4745875e 0xd961b283968e8f 0x1a7a3a4c1070225) (w 0xc841b2474b8636 0x1d360dc81fc86cb 0x136a3a7c4f10e85 0x7640fd41df83be)))) (q (q (q (w 0x1d4e25184c08ea3 0x4fc26c41b18362 0x4fc26f44d98276 0x16c420b47558276) (w 0x4bc13887578abe 0x1d6e09787568eb3 0x164a3aec011077d 0x1d86155875f8abe)) (q (w 0x15ea3b1c12f082d 0x1d9600882170a1e 0x11523b3c4ed0d75 0xea422a4769832e) (w 0x103c10985108ed7 0x1d4e0d687528a23 0x1bd23b6c01f07ad 0xeea3b7c13f0272))) (q (q (w 0x1dce23387718752 0xa3c3bac29507a5 0x7340e585f48eef 0x11f40e681848ef3) (w 0x1db600e876c8ef7 0x1d723bec09d0191 0xa8c2c5475d81ea 0x11f40e681828eff)) (q (w 0x9cc13c83be8f03 0x1e1613c875a8f07 0x1e1e3b185570b6d 0x1e260eb84a70c29) (w 0x1e2e27684fb0c79 0x1e2c31d84f50cc1 0x1e3613c83b88f17 0x1ca23c7c1ab0159))))))) (q (q (q (q (q (q (w 0xa3426b4729890e 0x12fa3c8c36f0732 0x11523c9c411025a 0x12fa1d8c4b50762) (w 0x4f43be46d38da6 0x4ec09e80c68efb 0x104436187928f2b 0x95e20082568d87)) (q (w 0x7343054793857a 0x1e660e984da8f2f 0x64a33ac4ed0ce9 0x9c4335479b80fa) (w 0x1704214479d84da 0x1e8625084c08f3f 0x1e8e0a781550aa9 0x136c26e848b0851))) (q (q (w 0x1a3c2dc81d7094e 0x27c18a448b8ac2 0x1e9e16282d48f4b 0x110e26f844309b9) (w 0x1782162c2c50e8d 0x72c0c0407b80f6 0xd601a80b089bb 0x107620e835305cd)) (q (w 0x1dd226fc1530ea1 0x103c1dc422b8456 0xe623a3c46d0416 0x15e42da47518eee) (w 0x4d400884150432 0x84c335477585ae 0xf4a3bbc46d081e 0x1d44146c28d0512)))) (q (q (q (w 0x1ea62dc842a8ea3 0x90239dc4030e75 0xe5a120c3dd053a 0x99c1ae43dd86da) (w 0x364281435d86be 0x1eae1b0861486bf 0x1eb620c84f90991 0x13223d7c36105d5)) (q (w 0x11b436947b18832 0x1ece20683c28da7 0x8623dac48905dd 0x6123dbc5010ae6) (w 0x1f40c547b98906 0xdb41cc47bb83a6 0x11cc36647bd81aa 0x199e24686668d9b))) (q (q (w 0xe92341c49f0d05 0xc3c16b47bf8572 0xdac1af430f8612 0x1f061b686e086bf) (w 0x138215fc2bf0745 0x139a270c491085a 0x5ea218c4310706 0x16ba3e1c06d036a)) (q (w 0x73c17945af843a 0x1f1e0b086ac8f8b 0x11e43e4c1cf0999 0x3ac04647cb89e2) (w 0x1f3e06a83968f9b 0xf023e8c15b03f5 0x1dc17047d38832 0x11e43d842e188f6))))) (q (q (q (q (w 0x22e030808a8f63 0x132a348c4fd0d21 0x74422044cb88f2 0x12b40e884ca8fab) (w 0x132e19482d483a3 0xbda3ebc0d503ed 0x116c1e242cf859e 0x1f6615c825c88b7)) (q (w 0x11023edc0db03f9 0x13b426447dd89f2 0x1f7e23c84ad0832 0x61a3f0c7990315) (w 0x17123f1c0790906 0x126c37147e582b6 0x172e06685ca8937 0x1dea371c48905d5))) (q (q (w 0x12040c347e780f2 0xc1401880908fd3 0x1fb60cf81f48fd7 0x152a3f7c549020d) (w 0x8923f8c2ad0b2e 0x632140c2550502 0xb0c17847f38932 0x1fde24883de8feb)) (q (w 0xf841f18497047d 0x9e418482648ff3 0xf5c0a281048ff7 0x1bc28747fd87a6) (w 0xca436b47ff80ce 0x170e2e1817a8daf 0xc1a049c3030125 0x2006044808d005e)))) (q (q (q (w 0xbd604182fd05e9 0x131a1ffc3ff0b8d 0x200e0df81790266 0x1722402c2890469) (w 0x6f40fb4807834e 0x202e11d871a9013 0x1b82257c469095d 0x124427146e18656)) (q (w 0xdac26b480d885a 0x105425f480f893e 0xf8c14b87f89023 0x205612383929027) (w 0x8fa40bc6710855 0xa762e383e1053a 0xffa1eec31b07b9 0xc143444819844e))) (q (q (w 0x1a7e0d3869e8d13 0xc1a372c3050dc9 0x206e04680890062 0x71c10c85770ad5) (w 0x1ba603086e88ad7 0xe5a14cc299074d 0x129422a481d86d6 0x2086137833c903f)) (q (w 0x208e15c82ff074d 0x1e44144844b0d89 0x1ca61f587288f23 0x1ab23a5c1a70e95) (w 0x13b44064825829a 0x209e03c8600901b 0x1cea158c4f30561 0x11f4348473b8922)))))) (q (q (q (q (q (w 0x74627681d08d23 0x16ca22cc34308b1 0xfac3b945b388ea 0x1dde19987768ee7) (w 0x144226fc0d109bd 0x10fc36a451188de 0x1fd624487f48dab 0x1e722b8c4750ae1)) (q (w 0x4ac361479d88de 0xec625c83b08d87 0x144225cc48d101d 0xccc3ce45118666) (w 0x1b0e23686c28f3b 0x203e1f983f70cad 0x20a618e832704c9 0xea407984750779))) (q (q (w 0x1f561a887d49057 0x44a416c3eb1055 0x16ec215482f8ede 0x20c607c817c8b77) (w 0xafa419c4ef0d75 0xa8412742bf89e6 0x20de11683d2906b 0xb0439f48398752)) (q (w 0x41241dc2eb0496 0x3140d2483d802e 0x188204dc4a90136 0xc8c16a483f87ee) (w 0x1b4416a484184ca 0x149c03846d18666 0x4ac07e48438a02 0xdcc1b6864c908b)))) (q (q (q (w 0x120c03c81848c9b 0x21261d48650908f 0x212e06780d30b9d 0xe8a14cc2990741) (w 0x135a157c2af0706 0x8d21c1c4a506ea 0xde4347484d8b0a 0x9bc1cb484f86ea)) (q (w 0xa8c34748518732 0x111e22386d890a7 0x208436cc5630b41 0x215e0ee87d690ab) (w 0x1db4286854b0209 0x564347410580aa 0xe6442888598ec2 0x217601e80c890b7))) (q (q (w 0x1df242fc5010a25 0x143428385550a62 0x21861bc84428efb 0x11542c8836b0885) (w 0x218e14486bc8b23 0x219607582fd074d 0x126a433c083031d 0x166c19c449b8106)) (q (w 0x8a417543398abe 0x1632434c48506f2 0x21ae116822f0ffe 0x21b623580f702f1) (w 0x162a437c0551085 0x1a82438c36906c6 0x4fc2144873891a 0x11de23b87c2827f))))) (q (q (q (q (w 0x6423e1c2090d79 0xca43e748758932 0x21e618182de90ef 0x8d243dc3fb07c1) (w 0x213243ec58b0b02 0x89c36d484d8a1e 0x12641f386db8326 0x220624c83e090ff)) (q (w 0x61a441c0cd0d6d 0x6cc436488588fa 0x1c3e38782e490db 0x994443c07f0a1d) (w 0x4c409a83ba9113 0x222e23f83c08263 0xaa446c0f10231 0xc8c25e485f90be))) (q (q (w 0x1f4045488f8942 0x22e161866905ae 0x12fa448c6bf0225 0x5940bc4893893e) (w 0x83419187a6912b 0x22661e88114912f 0x226e07781550231 0xef23afc75f0559)) (q (w 0x1ca244ec0f5042a 0xef2081c1030466 0x654341489f801e 0xaee15d839e9143) (w 0x12f625083090979 0x228e25181af097d 0x1552452c1650349 0x1b42453c1db03ae)))) (q (q (q (w 0x22ae23288a98586 0x7da456c29104c9 0x214442948af8176 0x1ef2429c155029e) (w 0x1d440d48b18542 0x22d610685bc9167 0x93a45bc44907a9 0x12040c248b9804e)) (q (w 0x22f620286b29177 0x45a3e8c0db0fa1 0x22fe11a80190042 0x23060fe81b9114d) (w 0xbac461c01f10dd 0x231616184890cd2 0x1c445f80550fe9 0x9942c5852f0b02))) (q (q (w 0x2407a8118918f 0x7ec05181f481eb 0x15e445388609193 0x7d2465c2190d82) (w 0x23362a8819d032e 0x1e36109878d05a9 0x1bd439482910855 0x17043b187730216)) (q (w 0x2102394c76f0b6e 0x1be2420c57b0432 0x233e37a811301de 0xde417582910cf1) (w 0x158c2d0833a91a3 0x2356131833a91a7 0x1e82402c80505d5 0x162a3d0c4690646)))))))) (q (q (q (q (q (q (q (w 0x21441cb8289063a 0xb0c244839905d6 0x99444b823491af 0x84c16a48978b0a) (w 0x143c414826511b3 0x17dc39585e691b7 0x6760ce855091bb 0x45408c8139020d)) (q (w 0x238627b820091bf 0xe0a471c0210229 0x166c19d48e58912 0x3f4092855091cf) (w 0x195427c87d491d3 0x128c40847d58cb6 0x157c34785b111d7 0x128c25f48ed8646))) (q (q (w 0x45c091810691df 0x23c646f884501fa 0x994479c54d11bd 0x239a47ac3d10522) (w 0x23aa47bc55f11da 0x66406348eb835a 0x1e8c01e81d503ee 0x12ac22a48f9829e)) (q (w 0x151c2a088f091f7 0x17da47ec5050a1a 0x23823eac6610faa 0x196c0e580e503ca) (w 0x45a072c5f10c9e 0x1eda470c115108a 0x197a47fc00b0492 0x24060c88499092a)))) (q (q (q (w 0x23063d188c103f5 0x6d40bb49038f12 0x241e1e88442920b 0x1a3a484c3d111bd) (w 0x1a3a485c6790522 0x14342a8490d8462 0x127c4548264921f 0x237a488c37506f2)) (q (w 0x4a414a854707a6 0x45408c81390d1e 0x6cc07b81769227 0x110c18588ac922b) (w 0x1434456c8a70c2a 0x1c240a3890a922f 0x1c7c2fe490b8cf2 0x226c45349198616))) (q (q (w 0x35c053802b03ea 0x161c28d87a31206 0x2182053c78904ca 0x246e24c818f03a6) (w 0xbac11886390522 0x143c13282c30912 0xbac00f807d00fe 0x247610a82c30912)) (q (w 0x29e2af80a711cd 0x1e8c08380ef0225 0x22b63c4854b115a 0x2182473c4f90d11) (w 0x2474053829103ba 0x1224175801f04e6 0x83410a86690586 0x1743b58234814f))))) (q (q (q (q (w 0x9942c5850f0b02 0x7c33c849f0522 0x9cc48c80a7123b 0x19a424482eb05ae) (w 0xb0c16c820d042a 0x1ca446640a788d2 0x115402e850d0a1e 0x7240fa47298752)) (q (w 0x41c09381230282 0x237c015815b0226 0x159c2a6851b0766 0x1742bf858508aa) (w 0x7c394884d046a 0x9cc24482eb0393 0xc2c19283230bfa 0x19a4161846904c6))) (q (q (w 0x1bd22b3c20d042a 0x1d6c21587730216 0xb5c13988888e53 0xb0c16c8215003e) (w 0xae412a475b88d2 0x1f448048cd8802 0x159c3ad82310cd2 0x29c23482d705b2)) (q (w 0xb0c24482eb0cd2 0x1ccc466865e814f 0x8341d682070cfa 0x1d6e3c0860a8acf) (w 0x2466317869b11cd 0xeb43ad86290a12 0x1d426e475b83d2 0x24860f488dd123f)))) (q (q (q (w 0x9a2491c91f0bdd 0x19bc1d082b306fe 0xabe18284f7055e 0x18a4284869b0c62) (w 0x1c4c191891d1242 0x1f405381e90eb6 0xc6c24482eb0cd2 0x8541d682d704e6)) (q (w 0x11a416182d9041a 0x8d41e68454814f 0xace131830b0706 0x240c47880d70055) (w 0xacc360833b0462 0x15f42a1851b0b3e 0x15ec2bc85750a8a 0x1edc10c805d0ae6))) (q (q (w 0x1224175801f04e6 0x14e42a488f089ef 0x1eda2bec55f0b16 0x1534478459f80fe) (w 0x924116857c8eb7 0x8b4478491d8452 0x15342a186c10492 0x226443e492584ca)) (q (w 0x2494107800b0026 0x249e19186790522 0x179c342c0750d09 0x15f431183251253) (w 0x167c1148249045a 0x24ae00f82730c76 0xeac2c685390eb5 0xc2c48e84f68a73)))))) (q (q (q (q (q (w 0xbac00f82730e3e 0x19a4234892b0912 0x13de161848905d6 0x74c24c89070c71) (w 0xbac03e818b0322 0x24323adc2c30912 0x154c2a781070566 0x1e8c2c181290a8e)) (q (w 0x4e43ad878902aa 0x2c0098119022a 0x11a427b8003041e 0x1224175801f04e6) (w 0x9cc49386690586 0xb0c24482eb003e 0x9cc2cf42b38cd2 0xc2c2be44f7803e))) (q (q (w 0x23f402e853908aa 0x8a4124822d0a73 0x9cc16184f789ee 0x1a943ea454f803e) (w 0x160e25687b08afb 0x18bc318862b09de 0x15f6192857c8eb7 0x33404c81d50191)) (q (w 0x166c292833b007a 0x24362af82650d1e 0x16323adc75b0c51 0x163608a83cf11e6) (w 0x3340ea80970191 0x151c2ce81290676 0x2434149823111be 0x4e400f807d0afa)))) (q (q (q (w 0x4640aa815b022a 0x2c00985fd0eb6 0xc6c33484690a9e 0xb0c24482eb04e6) (w 0x6b447b40978566 0x23ba159c3230d1e 0x23ac094454f835a 0x8c446f85470b56)) (q (w 0x45409c81550566 0x9cc00580130232 0x122423485fd09ee 0x13de00f82730586) (w 0x15f610782290d79 0xb6404b871309ed 0x1224175846905ae 0x25e05386690586))) (q (q (w 0x11542a183cf11c1 0x86402e830b0af6 0x7c13987b70d82 0x13fc3cb820489ef) (w 0x13ec22045ab81d6 0x16ac3278653039a 0x18a448c86248883 0x4c08c814d0882)) (q (w 0xc6c23484f70883 0x8c411681e90cd2 0x13de161848905d6 0xc2c22a83cd11c9) (w 0x2c47f86c100ba 0x11a4116823109ee 0x1224175801f04e6 0x23c227bc6690586))))) (q (q (q (q (w 0x15cc2bd85450a86 0x11060f484410432 0x110410782290a71 0xc6c161848908d2) (w 0x23fa220c01f04e6 0x9cc27b844100fe 0xb0c24482eb003e 0x117434844418cd2)) (q (w 0x1cac0c886550cc2 0x150e395863089ef 0xc6c03e84f789ee 0x8d2220c6690882) (w 0x160410780131132 0x19e4148858b124a 0xb0c24482eb003e 0x72c45d45ab8cd2))) (q (q (w 0x7a446e80e500ea 0x1f42d580e58a86 0x1104191866904e6 0xa4433c80e48a87) (w 0x150c00582490d82 0x25c22087130646 0xb5c16c827300fa 0xb0c24482eb08d2)) (q (w 0x245a04bc0a70cd2 0x24a431d40a78a1e 0xe640f7886081cb 0x53c34782890522) (w 0x40434741ef8f12 0x1fbc2a944418462 0x21f4148886103b6 0x226c0f781170882)))) (q (q (q (w 0xbac00f80e50f12 0xc7433482c30912 0x7ba2a1c32b0652 0x1f6c01541ef82aa) (w 0x20a4220851b0262 0x11a41d48231119e 0x22b22d5c31d0912 0x76c015851b0a32)) (q (w 0xa441cc886101b6 0x7bc2d5887d0512 0xbac00f80e50f12 0xc7433482c30912) (w 0x14662a1832b0652 0x18b424c840107c9 0x9cc44d81170882 0x1e2424482eb044e))) (q (q (w 0x36c3c985d48a87 0x21f431682890732 0x7bc2a180230b56 0x146431185090f12) (w 0x7c1138273040e 0x19a4161848905d6 0x83410a83ad063a 0x21f42df872881b7)) (q (w 0x17da28cc14f0b0e 0xa243de45438d0a 0x1a4624485190b57 0x724255819b0fd9) (w 0x1a440e4c5ab0b0e 0x12ae00f848901ca 0x12aa348c19b08a9 0x1224175827308d2))))))) (q (q (q (q (q (q (w 0xca418e86690586 0x36c10682150656 0xaf412b862c8957 0x14642ea8665005e) (w 0x95e113848902b6 0x142412b84890391 0x83406d84ab0c46 0x81c23483ad042a)) (q (w 0x1224175801f04e6 0xca418e86690586 0x92429c40db8656 0xb0c331820f0452) (w 0x1ae20e4c01f04e6 0xbac139831d03de 0x188a0f7c2c30912 0xca40f7825781ca))) (q (q (w 0x74431e41ef8656 0x188c31b863b0bce 0x4640ad82aa83a3 0x164c00580130f7a) (w 0xc74139855f0d82 0x7bc0e885ab057b 0xbac23480db0392 0xca433482c30912)) (q (w 0x221c41440db8656 0x1c842f941d1803e 0xa4443081d3123e 0xbac03e81d10cca) (w 0x18b20f7c32b0586 0x74433282911236 0x7bc16182eb00fa 0x63a0e8c6690912)))) (q (q (q (w 0x19dc2fb41ef83ca 0x7ba255c91f0bea 0x13c40e784cd08ae 0x18bc31885e5095a) (w 0x1f410a81d10956 0xcac19486690636 0x7c2cf41d181b6 0xf4443e41ef85d6)) (q (w 0x62c0e984430522 0x7bc0058013022a 0x1224175801f00fa 0xca418d84aa83df) (w 0x12b43e544ab8656 0x18bc318862b0bca 0x7440e481ef0956 0xbac334846901b6))) (q (q (w 0x9cc18d82c30912 0x25c1958329063a 0xb0c23482d705b2 0x13343468200812f) (w 0xc9419a86bc81b7 0x3c08c41c980d6 0x8c431c41d18012 0x39439281c90932)) (q (w 0x25c02a807d0966 0xb0c24482eb003e 0x2422072c4d30cd2 0x3c2c381150a96) (w 0x19e446282910012 0x18ec19b83330646 0xbac00f809701ca 0x39633482c30912))))) (q (q (q (q (w 0x152446f81dd120d 0x4540a781550aa6 0x7c004800f03a2 0x29405585c883df) (w 0x3943c481ef10de 0x1224175801f012e 0x150a055c6690586 0x1a9433040e58d4a)) (q (w 0xf3c44e82b28957 0x146619989010462 0x14e6114875f04a1 0x55407285190955) (w 0x3c0e88115029e 0x1f423488c50012 0xb0c24482eb0cd2 0x45c027802a8a33))) (q (q (w 0x7640ea81070f46 0xa4c11482310192 0x14542a381c90512 0x2a405085050a1a) (w 0x15428c806b014a 0xb0c24482eb003e 0x2ac2fe80a18cd2 0x1f407240a5812e)) (q (w 0x17d2054c07d0956 0x23d433c40ab923e 0x7c05583330646 0x2314004800f022a) (w 0xb0c175816d012e 0x1843bd84890cd2 0x2ae0b680a5012e 0xb4c23481cd0e01)))) (q (q (q (w 0xc1432240e58586 0x3ac0e4808d0452 0x2ac19b80e50ca6 0x1f402a82eb003e) (w 0xb0c2448669014a 0x2960b6809700c2 0x22a055c0cd1205 0xb5401182490cf6)) (q (w 0xb0c24482eb08d2 0x39610482648117 0x5b404b80611109 0x70c0a385528957) (w 0x1bdc33c87090362 0x11a4055863b0387 0xbac00f850d0a0e 0x12ac33482c30912))) (q (q (w 0x29416a801110de 0x5b404b805508d2 0xb0c24482eb003e 0x5442a944ab8cd2) (w 0x25c030877a8a33 0x13a22a1c4ab02da 0x6040d386f70fd2 0x1f4075808d060a)) (q (w 0x13a40e1865289d3 0x7c283846905aa 0x19a4161848905d6 0x7c43784ab0a86) (w 0x15416a82eb0022 0xb0c24484690cd2 0x2940b6809700c2 0x3b40d98176814b)))))) (q (q (q (q (q (w 0x4640f584468387 0x2c009817d02ee 0x44c0a285528957 0x7d422181750366) (w 0x141c28687a303ba 0x29a274c06f00ce 0xb640e182730956 0x143405540a788d2)) (q (w 0x15400f81ef10de 0x29404b86230f12 0x19a4161848905d6 0x3b409681768157) (w 0x77e25381de83df 0x12ae0f787550aa5 0x136c14884a504c9 0x4c447f45438886))) (q (q (w 0x5f40bb811908a2 0x150c0f0855301da 0xb6413981df0956 0x143c283846905ae) (w 0xb0c24482eb003e 0x155c2a141e18cd2 0x234a255c14f03d6 0x185422184a50522)) (q (w 0x8b408381168b3f 0x15e42a482190492 0x167c0ed88a70aa6 0x12ae3c484770956) (w 0x16ae334807f03c1 0x18d431b81a70fb9 0x3c410a80a702ee 0xb6418d85ab0006)))) (q (q (q (w 0xbac00f846905ae 0x185624486690586 0xefc2de8135038d 0x17f43c484e88cef) (w 0xb0c24482eb003e 0x207a30ac6150cd2 0x834104857d10d6 0x2aa346c0670586)) (q (w 0x83447e40ab8c2a 0x20940e846158022 0xb540e488c50bca 0x1894114822d0c2a) (w 0x23404483050046 0xbac00f807d08d2 0x15403082c30912 0x952380c4fd0cd2))) (q (q (w 0x95618282b9080a 0x25c314869b0e01 0x1c0605581e9014a 0x15c40bb8135082d) (w 0x1f74303472181e6 0x8540bb81a70e4b 0xc6c16c85ab01e2 0x1ca6161846905ae)) (q (w 0x9923bdc0eb0111 0x45411883d10706 0x84c3bd802311be 0x1d2c2de43838912) (w 0xe0c3a5c2d50b66 0x13f4161846901e6 0x1dee12a85e88707 0x1dec0e783510e49))))) (q (q (q (q (w 0x81c34687258c0e 0x1b4113848908d2 0x1ec422e81908ef7 0xb5418d84fd0c0e) (w 0x11a40b9877b0323 0x1bc28285470706 0x7c03087ff00ce 0x1f4161848905d6)) (q (w 0x8b446f477b8cd2 0x1c943e5c2490f27 0xe0c0368227040e 0x19c03785050a8e) (w 0xbac00f80610ffe 0x19a403e82c30912 0x11a41c1877b0322 0x151c3ff806100fa))) (q (q (w 0xbac00f806f0a0a 0x19c33482c30912 0x13c42f41918e52 0x1c040c880aa8707) (w 0x5f40b381e08157 0xb0c16c80f3042a 0x2ac302419188d2 0x18bc39387088157)) (q (w 0x2ac334807d014a 0x7c255863a814b 0xb64139866905d6 0x5ec24482c305ae) (w 0x6bc48544ab88d2 0x59c0bd84ab0646 0x3c407980ed03c2 0xb5c16c827305d6)))) (q (q (q (w 0x12ae24482c308d2 0x18ec19181bf1215 0x5dc0b38165014e 0xbac00f84ab02fa) (w 0xb6413986690912 0x12ae161846905ae 0x110433c8325038d 0x15242b288df07a2)) (q (w 0x4e40f785530a16 0x5dc08a811902ca 0x7c078800b02fa 0x9cc334848905d6) (w 0xb0c23482d705b2 0x12ac0f485ab0e03 0x162c191831483d3 0x19e436880c30522))) (q (q (w 0x18ec255c49f0e12 0x141c23481df09d2 0x13a600f806f00ce 0x115413784a50b15) (w 0x1a3443582d504a2 0xc1401186450452 0x194c075808d0112 0x19c28380610586)) (q (w 0x1b4448545ab80de 0x16ac24f87a103be 0x3cc076817302ea 0x13a400f807d08d2) (w 0xb0c33482eb03d2 0x1e4c32245ab8912 0x23404483050046 0x16ac255865301d6))))))))) (q (q (q (q (q (q (q (q (w 0x141c282854709d2 0x7a4030806f00ce 0xbac00f807d08d2 0x29424486690586) (w 0xa442c340a58156 0x113422384d7033a 0x11042a488de8157 0xe620cec1150aa6)) (q (w 0x1d8422181e98172 0x12ae332866307a2 0x7a62a1828903d1 0x237c2a3854d0ac2) (w 0x77c0ce81570956 0xb541628755064e 0x4400781d1022a 0x7c37088c50012))) (q (q (w 0xb0c244846905d6 0xb1605280970cd2 0x12ae33286630d81 0x129e253819509b5) (w 0x45c45381450885 0x15b41248755038e 0x20a443e85870d1e 0x129c1948327063a)) (q (w 0x8a4465856a89d3 0x12ac25384e90522 0x3b40f0816702f6 0x19a4175801f01e2) (w 0xc9c18e82d90d96 0xb0c16b83290322 0x7820c8c48908d2 0x5f40b380a70e02)))) (q (q (q (w 0xbac00f82d70322 0x19a4161848908d2 0xc9c0f48828814f 0x2e413685428323) (w 0x64416a83970726 0xbac00f80a70ffe 0x19a4161848908d2 0x1cb2052c0a5058a)) (q (w 0x78630380a78832 0x7640fa41e9840e 0x5940b785530f46 0x15f42c7830b08aa) (w 0x141c28687b7045a 0x9cc16180f101e6 0x217c08c42c5803e 0x151c3d184df0f96))) (q (q (w 0x141c282850d0aa6 0xc3442e44e9803e 0x7c40ce852304c6 0x4e43d1815b03d6) (w 0x13a400581150232 0xb140be817702ca 0x7c600f82730386 0x7a4330872b0c75)) (q (w 0x3cc3db857d0646 0x105a0f4c27301e2 0x1edc2b881310976 0x14142db85470f96) (w 0xb5c16c82730a1e 0xb0c24482eb003e 0x5f422881770cd2 0xc8c0e342c588d2))))) (q (q (q (q (w 0x142c0ce8565064a 0x45408c81ef0272 0x5dc0b282c50016 0x1f40f881e902fa) (w 0x11a416b82d904e6 0xb0c24482eb003e 0x8a410c41e98cd2 0x166c2d0855f0aee)) (q (w 0x163a162c2730676 0x8a411685238b0e 0x15cc11883aa8acb 0x11542b282190d82) (w 0x15ae13982c5096e 0x45c01582a9009d 0x15942c388fa8b57 0x1fc0f446d18452))) (q (q (w 0x7a605280970cd2 0x76442f80d103e5 0x141c3d18553022e 0x7540d247018a1a) (w 0x21ac2c783cf0e02 0xb0c185830d08aa 0x3cc03780670a1a 0x1ca60ba817301da)) (q (w 0x1902380c6bf0e01 0x17c4071864f11ce 0x160c306472b8c9e 0x38c344472d8e56) (w 0x6a418585a88ef7 0x1f323c9c17908aa 0x19f631e86550cfa 0x162a3e6c1e50bf9)))) (q (q (q (w 0x1a523edc3330646 0x55c28c47dd8f9a 0x193c1a885f082af 0x18fc1a885e88a33) (w 0x106420283c28fdb 0x1e8c09b87008fdf 0x207e286816502e2 0x22a412c0dd10b9)) (q (w 0x179a045c69503ca 0x64c0f2808b0d3a 0x125408c866900fa 0x4e442f81148117) (w 0x64e283855302ae 0x41a430c1af1129 0x1dae093819b0ed6 0x154a442c85f11bd))) (q (q (w 0x45a443c1d503b2 0x32401c814310be 0x7cc0d5809f0aa6 0x22562838887019a) (w 0x185611682490c29 0x233212bc4f704ad 0x18d431986390cf6 0x9bc088825089ef)) (q (w 0x1ca4443833b03ea 0x169403680ed02ea 0x41a44cc2d30ffe 0x1e8c08981f503b2) (w 0x1e4c44dc16502e2 0x8b43ff82c31132 0x22dc0d2479390d6 0x2cc42688998856)))))) (q (q (q (q (q (w 0x97c085814f0f46 0x221c19d81f503ee 0x3b40b981750e52 0x154037850d0a0e) (w 0x7c3ff85a50b82 0x97c46a472980da 0x11540b881fc915b 0x44c42f83cf01a2)) (q (w 0x6a445248b78232 0x22dc0aa87a3110e 0x1434283830b061a 0x6a43d18890914b) (w 0x9e440f81790366 0x1434452833b04f6 0x1e4c39488ad109a 0x1b424484690586))) (q (q (w 0x1ffc2d2850d0a0e 0x7c03785050a8e 0x23bc3d1472980aa 0x1e4e443841503ea) (w 0x1e4c076889b02f1 0x1e8419982650462 0x141c2348729036e 0x151c3ff85b70a1a)) (q (w 0x15400f806f0a0a 0x6dc0d984168e53 0x3cc2d985bd0f06 0x16dc23482d30e52) (w 0x7d2394c01f0ffe 0x15f444384a90f46 0x3b40b9817508aa 0xb0c43582090f96)))) (q (q (q (w 0x14142a3850d0a0e 0x2cc44c479380de 0x7d40fb81270216 0x5cc0ba88870e02) (w 0x1c0602a850701da 0x13a60d981a909d1 0x2134380881f02f2 0x1edc12f827504ee)) (q (w 0x170402a806f0f26 0x22da380c01f0ffe 0x11340b2889b0f46 0x3cc36684e902f2) (w 0xb0c39482d50e02 0x151c286848908d2 0x15400f806f0a0a 0x944013882489d3))) (q (q (w 0xcec093819f04de 0x169418585a90346 0x5040a180c88e03 0x4f409d80c88e53) (w 0x21723c9c7290226 0x27240fc79303c6 0x9c06e881f061a 0x11540b2817311be)) (q (w 0x8b443587db0e02 0x1ffc16182eb0452 0x14d429885210ade 0x1bc28285470a0e) (w 0x52a380c2d300da 0x217c01c85ab0172 0x21762828515022e 0x4f409d80dd0191))))) (q (q (q (q (w 0x154c42e813d82ae 0x141c28e80330a6a 0xaa4025815e90bb 0x69405c85ab0222) (w 0xf3442e81270136 0xc2c1868455079e 0x156428e833b0066 0x213428285150a0e)) (q (w 0x13a04dc01f115a 0x217c01c814b0172 0xf3409e8039822e 0x1afc2a9809d08aa) (w 0x141c29a85310b52 0xe0c08b45ab803e 0x6941e780c10166 0x1321c1c01f08aa))) (q (q (w 0xf2026c0dd016e 0x43402680c900a2 0xe0c22481a307aa 0x213428385350a42) (w 0x45a028c127003e 0x13c22a885f079e 0x14405c80c5033e 0x49c00f884d0856)) (q (w 0x49c21583d480a3 0x2e405981a4816f 0x31406081a48167 0x11240af80b30096) (w 0x1440858111016e 0x9bc025c5ab024e 0x5d404d826104f6 0x17042cc80ed02e6)))) (q (q (q (w 0x22b442685070ab2 0x14602a801f0b4a 0x26e35f81930225 0x114059c413026d) (w 0x32401f80b2808b 0xfe08c885f008a 0x1160ab80dd103d 0x26c09181e3007e)) (q (w 0x14842b7816502e2 0xfe42685070a6a 0x1040ab81950191 0xf3c42f8113008e) (w 0xfc0bc84550b1a 0x141c19d830b061a 0x4da01fc8ad109a 0x5c404e809b008a))) (q (q (w 0x14c4290856f02ca 0x44a022c5070a6a 0x16a40968455079e 0x10406440b3838e) (w 0x217c0898041808e 0x66422a858d079e 0x2cc023c19b032a 0x9ec13c804502f2)) (q (w 0x2134028803f04c2 0x15a42db85a5115a 0xfe00f80550a0e 0x434026c04d0e51) (w 0xe628385350072 0x55c09d80dd0ef9 0x128c04e85530072 0x3b40b9803308aa))))))) (q (q (q (q (q (q (w 0x141c29a85310a3a 0x32c044403980aa 0x55c08981070e52 0x1f42838531013a) (w 0x151c46f885f0046 0x1224175801f0a0a 0xe443086690586 0xa2414882310b1e)) (q (w 0xfc19983230fb6 0x141c3ff80610e02 0x7c02a806f0a1a 0x122423482eb09d2) (w 0xe603686690586 0x154c09e804d022d 0xcc22a83130952 0x1f2c2be80ed02e6))) (q (q (w 0x924123886b0412 0x14d428e806d0586 0x1bc28285470a0e 0x12a01fc055003e) (w 0x3b40b98175098e 0x213428385590b82 0x2ca025c055003e 0x141c2b4809b037e)) (q (w 0x12c0228179008e 0x9b413a8277109a 0xfc3db825f04c2 0x1bc3ff803905aa) (w 0xbac2748055003e 0x19a4161848908d2 0x654412403980da 0x19dc013830d024e)))) (q (q (q (w 0x1f6c46f87830676 0x8b410686cd116a 0x14d429082c30452 0x22b201fc0f30ad2) (w 0x20ac2de884d0976 0x1bc03682d30b66 0x22a022c7ff0b4a 0x3cc46f885f02ae)) (q (w 0x114030807d0cfa 0x14142a384e9007e 0x1bc28387ff0b4a 0x7c052803900da) (w 0x7a4334805505d6 0x11e23482c30912 0x1dcc04d812f0115 0x18403e867d01e6))) (q (q (w 0x151c274803f008a 0x141c3ff85a50a0a 0x29401c806d00de 0x19a402a82eb003e) (w 0x11a4161848903d2 0x10442f4045808e 0x6540cc86c7022a 0x1140b281790ed6)) (q (w 0x13a401c80f3007e 0x141c28285a50a8e 0x294036806f0ffe 0xbac00f81e900aa) (w 0x19a4161848908d2 0x56c13787f08073 0x3c0e8825111be 0xb540e488c50012))))) (q (q (q (q (w 0x11a4114822d0c2a 0x6ac0fb403f8586 0x141c44a88870f46 0x1d32020c0cd0a1a) (w 0x2314066804102aa 0x1224175801f00aa 0x1aba020c6690586 0x18942ea830501d2)) (q (w 0xb540ad80a10c52 0xfc020801103a2 0x15403e8061014a 0x11a4175801f03d2) (w 0xe433482c30912 0x18540e482d4807f 0x19f2020c2c30452 0x2314020807d0d4a))) (q (q (w 0xbac00f805500c2 0x19a4161848908d2 0x9942a681068083 0xaba022c229045a) (w 0x248431486250d36 0xccc19180450cfa 0x4e418d85fd04ae 0x3c0e8811505aa)) (q (w 0x10403580090022 0x1f40f48061014a 0x122423482eb003e 0xfc01c86690586) (w 0xfe07282d48073 0x1e92020c275098d 0xcdc16187a10942 0x12e40a82d4808f)))) (q (q (q (w 0x59c368869102f5 0x13616185650afa 0xc9c41487ff05b2 0x12c11482c3063a) (w 0x1224175801f08d2 0x12a028c2c30cd2 0xbac23480510652 0x1642025c2c30912)) (q (w 0x15dc0d481ed0756 0x8640bd83990ae6 0x59c33282890522 0x11a40f882bd0006) (w 0x19a4161848905d6 0x12c1698327063a 0x1edc47f888c80a3 0x1154255858e8117))) (q (q (w 0x3b42b681c70336 0x5ec0be857b0af2 0x28600181670432 0x4540b281390339) (w 0x22c07881ef02fa 0x14405087b711fe 0x7c365846905a6 0x19a4161848905d6)) (q (w 0x146193831d0096 0x22e28380d511ad 0xbac00f805500de 0xb6433482c30912) (w 0x28623482c300a2 0x2740898793020d 0x322059c16502e6 0x11542d481a3033e)))))) (q (q (q (q (q (w 0x49c2c840b38166 0x45c08c810702e6 0x2cc05c80d310be 0x151c2838531000e) (w 0xa4c2c780550a0a 0x15428686650522 0x1e24482eb003e 0x5940b981571109)) (q (w 0x2ce28285470a0e 0x49c06480d302bd 0x16a40d1819f024a 0x141c2ac80b308aa) (w 0x1c02a850d0b1e 0x28441486650526 0x14416c806f0ffe 0x7c3658469063a))) (q (q (w 0x19a4161848905d6 0x9b41c940078096 0xb5402a806f0f6e 0x7c234800705ae) (w 0x19a4161848905d6 0x1e05280390096 0x1ffc144826d1081 0xb5c16a839300de)) (q (w 0x7c02580070652 0x1224234866905d6 0x1e01c80a50586 0x18c431587df0c5d) (w 0xc6c05286690152 0x1c01c832b0652 0x33c13683948097 0x4402a86150f6e)))) (q (q (q (w 0xbac00888c5003e 0x1224234866905aa 0x1c04b80390586 0x4446140078096) (w 0x11a433482d505d6 0x1c82025c2c30912 0x8540b3850f0b6e 0x5f4193832900a3)) (q (w 0x11a407982d705b2 0xbac00f808a8143 0x22e33482c30912 0x29403e87dd0c19) (w 0x28403780670116 0x12241758669003e 0x22e00382c30072 0x1d8c2d88545020d))) (q (q (w 0x4541d48139003e 0x3c07a889d0eba 0xc9c19588c50012 0x25c003803908d2) (w 0x122417586690116 0x1e5c0c040a18586 0x85437088c4814b 0xe423480a105aa)) (q (w 0xb0c0458097000e 0x85402388628143 0x1ddc16a804b0726 0xbac00f80a10652) (w 0x1224234866900aa 0x25c00380390586 0x241419d40078116 0x158c28785a101e2))))) (q (q (q (q (w 0xdec03f808104ca 0x191415088b88073 0xafc34483a30bba 0x5943d1404789e6) (w 0x6d423b80cd03e6 0x16843a1833b03a6 0x13bc2c38563092a 0x12e18d87df0c9e)) (q (w 0x136322822f0099 0x12c329865904aa 0xe41788227051e 0x9cc18783610912) (w 0xb0c16c820705ae 0x86201cc36d08d2 0x29c32d408b849e 0xb6410380390cc2))) (q (q (w 0x176a01cc2c308d2 0x9440718027057e 0x160c327872b0be2 0xdec025826f09da) (w 0xc6c169830906da 0x1fb2025c06d06c2 0x99410480978fde 0x19c03780810a1e)) (q (w 0xddc1bd806d040e 0x824117857c8143 0xddc05082f1014f 0x1fbc3f680670586) (w 0x181c2c1806d040e 0x12c16a836d09da 0x2043ff404b8586 0x824053826505e2)))) (q (q (q (w 0x1efa050c0670586 0xddc05040a9860a 0xa8438e40a186f6 0xc6c15f83a30bba) (w 0x2a432280a105aa 0xd8416184f301c6 0x194a059c06d0bea 0x12c05bc0b306da)) (q (w 0x1c01c848908d2 0x168c45640398c1a 0x1d5c0da85b506d2 0x70c0bb8783082e) (w 0xb0c16b8571061e 0xd443bd404b81e6 0xbc400c88e28183 0x9943ff80c58102))) (q (q (w 0x34e161837b06ee 0xb0c276874b0426 0x2dc244846901e6 0x1c0258489016f) (w 0x30439940e588d2 0x3d61d684f90e96 0xda41b180c511b5 0x19842fb80f50caa)) (q (w 0x1b4037806701ca 0x11a401c80f30096 0xe600382c30912 0xe601c837d000d) (w 0x12e132878311b1 0x3ac054804d008d 0x784330863b0ca6 0x9cc1b682070f16)))))))) (q (q (q (q (q (q (q (w 0xb5c16c830f0636 0x1462023c3610586 0x1b4050872d012e 0x2cc329404d840e) (w 0x1e2c0268661012f 0x2ce2c18606809b 0x13416a831b012e 0xdb43c5860d0586)) (q (w 0x142023c37d008e 0xb5c16c817d0f06 0x2dc306404d81e6 0x11c07980c5009a) (w 0xb0c24480070072 0xde4025405188d2 0x1343ff805106ea 0xe402380f3018a))) (q (q (w 0x1c161848908d2 0x12540f2874e8073 0x12e04082f0808f 0x136089816f08a9) (w 0x18d2028c4fd0ca9 0x18f204bc4f109de 0x93a028c09700a2 0x59c2874097804a)) (q (w 0x5f410a87fb016f 0x3cc16b82d90ae2 0x992072c2c306f6 0x59c28780f586f6) (w 0x444086814a8247 0xbc41bd8888821b 0x1224091817b0ad6 0xb5c19983290de6)))) (q (q (q (w 0x11a416182d9061e 0x45c0a882ac8223 0x942ca80ff049e 0x1b042b0868f045e) (w 0x15e42da88108247 0xbc400a824f0432 0x5bc091828f0516 0x314076844d02ca)) (q (w 0x15e42c741258912 0x7412783d90432 0xbc41458295002a 0x12dc2b5812308aa) (w 0x3b4092817b035e 0x1bcc2448111018a 0xc3c16b83330652 0x44623482c305b2))) (q (q (w 0x6fc09c819d1225 0x45408c845102ca 0x3c4005817d02ee 0xc3c19981110002) (w 0x122423482d705b2 0x9d406940f18586 0x5c422682d3098a 0xccc069411182e6)) (q (w 0x5cc08882d50247 0x3c4161848908d2 0x1244216887a8223 0x12540f284e4824b) (w 0x4de0ba84c6825b 0xbc40a180bb009d 0x237c11a81130056 0x6fc2aa809b0326))))) (q (q (q (q (w 0x122409b8179035e 0x151c28085130a1a 0x9b413a82770a0a 0x1614050821904be) (w 0x19c03787ff0af6 0x11a424482c30222 0x1b0204dc0f105a6 0x131a05dc06f0142)) (q (w 0x8642bc85b5082a 0xa2c1788015049e 0xb4c03780bb051e 0xb0c062817501da) (w 0x3140ba87a10082 0x122416182d30136 0x1c01c80f108d2 0x26e3ff80f48083))) (q (q (w 0x3d611780250499 0x4de199814f11d9 0x4e60fa80bf03f9 0xdec09bc469026e) (w 0x4ec06e80c6827b 0x128c347809d02a2 0x6c08b858908aa 0xbc400c80210466)) (q (w 0x99429b85330102 0x11a424482c30fb6 0xdec19983090652 0x3b40ba809b027a) (w 0xb5418483330246 0x3c403381110082 0x1bcc003848908d2 0x39200dc2c30072)))) (q (q (q (w 0x3cc28880c501a6 0xb0c24484690036 0x1f6a00dc039000e 0x924478402186f6) (w 0x17401cc2f10e2a 0x1832020c2190a1e 0xdf42fe80d38e1a 0xcec05680cd01cb)) (q (w 0x65c1b685630b42 0xc00685510342 0x15042a585730082 0x12242c3855f04ca) (w 0xb5c16c8273061e 0xe1bd82c308d2 0x25a056c54111d1 0x161c10c828f0516))) (q (q (w 0x406280ad0af2 0xc3c1398003000a 0x122423482d705b2 0xe00d80070586) (w 0x25604a807f00bd 0x5543d180990f1d 0x237c08a81190202 0x143c009800b001a)) (q (w 0x234c2a580cd012a 0xdec139858704ca 0xb64003830f0006 0xe161846905ae) (w 0x1b04006c22f0095 0x15e42a0404b8002 0x7412788e10432 0xa3c14582f1002a)))))) (q (q (q (q (q (w 0x7417840958002 0x1504117802511c2 0x404a85870d82 0x25400180e4812b) (w 0xb6418782d704e6 0xb0c003801b08d2 0xe003836d0912 0x22fa04bc31b0eb5)) (q (w 0x20442282f10466 0x1ac0e480c501ea 0x234c2a0857f00ca 0xb4c16185870ac2) (w 0x2b627680b28133 0xcd404c40b38faa 0xdec184831b0166 0x196204bc489012e))) (q (q (w 0x1af204cc62f0fd2 0x2ce1bb837b012a 0x1542a0854b0071 0x2cc39880950d82) (w 0xe61bb837b0022 0x82430387ef0bfd 0x18404c82c30072 0x25c16a8489040e)) (q (w 0x11a416180610132 0x26603281c8812f 0x6c003837d012d 0xe003836d0006) (w 0x25e137800904a1 0x3b6295853f01f9 0x1a078c4690995 0x54470411186da)))) (q (q (q (w 0x31a00ec2f1003a 0x182204fc09f0146 0x28e303860d024a 0x157c29f828f0039) (w 0x403885270a56 0x154038401d800a 0x994360852f0e2a 0x39400341158022)) (q (w 0x38407585ee81cb 0x49619484ae8247 0xb5426382750071 0x11a41618337037a) (w 0x39400d80070912 0x52e040886e827b 0x146c47884df0055 0x161429d81290a9a))) (q (q (w 0x1c2094c2350afe 0x3b600280c501da 0x54603088bb0c0d 0x173431482550c55) (w 0x3b409483c902a2 0x6ec0a582f1044e 0x82413a84c7034e 0x6c00384890072)) (q (w 0x81c3a9813d0222 0xb0c07282d50022 0xe6003837b08d2 0x3b609b81550271) (w 0x115408983cf0b1d 0x6ec25b87a301fa 0x161c29e80ed035a 0x164178828f0fb6))))) (q (q (q (q (w 0x11a4161884310de 0xc24072801b0912 0xaca07ec333000e 0x4a60a7815506f6) (w 0xccc00e80fd03a2 0x11a416180390612 0x39400d80070912 0xbc200ec13d0222)) (q (w 0x1fc2ba80410ad6 0x162c13285410a96 0x2541bd87310166 0xdec07640398912) (w 0xc3c16c801b0072 0xccc3898125000e 0xb0c234801d05ae 0x4a408c403981ca))) (q (q (w 0x1c4c09280130016 0x7416b833305b2 0xb0c00380e508d2 0xbc2001c0030072) (w 0x22fa00ec117002a 0x20404f82f10276 0x1604283803b0206 0xe6244858b0d1e)) (q (w 0xebc062890f08a9 0xee18884bd076e 0x3bc1db8039098d 0x6c42c58507018a) (w 0x6c01d837b0912 0x14440358065000e 0xb0c16a80030d9a 0xee23484890362)))) (q (q (q (w 0x106284869b0151 0x1a3a04ac1310389 0x20ba04fc441105e 0x27c43e40b38882) (w 0x31443782f1051e 0x131c25183b70822 0x6c00387a10982 0xb5410a86cd0a22)) (q (w 0xc23482c30912 0x11542518094813f 0x1402c887d0752 0x14a42b682f100e2) (w 0x3b62c582650296 0x31422a80591085 0xc4425e83b7075e 0x3f41bd80ec81fb))) (q (q (w 0xec003801b013e 0xb5410a86cd0a22 0xc23482c30912 0x248c31a403b895e) (w 0x50406340ed8c52 0x4663ca81130286 0x37408c815f0e91 0xea446f887d004e)) (q (w 0x16402b84550762 0x15741788071000a 0x52c29485490a6e 0x12d4184858b04ca) (w 0x152a08cc37b0822 0x22741d488df0e62 0x4640008009001e 0x122423482c30da6))))))) (q (q (q (q (w 0xca419b8333000e 0xec169801b0006 0x37401e80c68233 0x10c02480c6807b) (w 0xf438e8027022e 0x71409381950ed6 0x14942a6856d0a6e 0xbc4147889710fa)) (q (w 0xb0c002805500ae 0xccc00383090912 0x3bc1dc83a908a2 0xcdc16984bb077e) (w 0x11a400d803b0652 0xdec2af403d8006 0x1d7401e80710a4e 0xc2423481190976))) (q (q (w 0xc19b8333000e 0x1a0a01ec03b0036 0x136408981450282 0xea446f4049893e) (w 0x4004800f113a 0x2cc2aa400180e2 0x12d4208845502d2 0x13a059c3a90776)) (q (w 0x1134154805f016a 0x1bd425f802b0292 0x1dbc0808095022e 0x13e1d48005024e) (w 0x1a3c251876911dd 0x3bc1db8033009e 0xbc443e83a90166 0x145c2b6851f0b26)))) (w 0x9942c3855f00fe 0xce00283090b16 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,400217924217895248710821973930039031537682),(1,468429342667087913),(3,468426044132204585),(6,531472590289051655),(13,468422195707027497),(14,2393581851056230627047592532688903),(16,14610384308564430348373),(25,231610868135459629335362020741018302110576008811291174569043332251670246789898244),(26,66498484090639526938181777),(28,5223167839394171492407880695112602908896133646804674003746820),(29,37782769200103493474975785),(30,37782769177584394417020949),(31,1010194134300245408827520434249),(32,42539920811647060216448480359607697460),(34,222855504012178968678792224774),(35,140204712902849),(36,38388006990264837473640484),(37,2393571948442795230216792868167687),(38,166077403523372832852725389191122885353510),(40,1157564200911634496),(61,117110136283164),(69,6571758233337409888185670548127748),(73,959377232287137928),(74,52506858850540257737624025690123173916),(75,31435502751195376564477957),(76,3431477246561202905094),(77,235235811505279897966051762182),(79,2535558719793134129534838335832085),(80,292182564469681907249686421525),(81,8456552548),(82,106115019997308),(83,27204041057644087159070738),(84,1153045214564786336),(85,2576158201926111010775838264549394),(86,140204712886372),(89,20288359144848865140779893783825316319869764962870456450580499),(91,1842001388075270148),(93,160629894463682034054377045453790995980309),(96,1153060607928901789),(98,35667148993257142550298631),(105,1581182),(109,42540427918928269018173440490214441054),(114,468422195707117609),(118,1008859097384517660),(120,563003285440184388),(122,3837314620635906121735),(126,766336079112912059899112121201868273164440551316131061764),(129,463926292795170823),(130,19608222563471557371704759905662705668),(134,33247747647359167246745609),(136,468427693399646249),(138,140212952347006249076664966660132163518485),(144,110513871986824),(145,106113677393948),(146,563003285574426644),(150,1153061709118423233),(152,4280113054993776877613),(159,1648378493358686257),(165,3209967671400791711748),(181,1842004136921817106),(187,32988905898004),(191,756686656652083240),(200,8275537590726750789931661177446423),(201,17281424422311224789912552945005674500),(216,563013731270221853),(232,468400752277233669),(239,69826907979835),(255,869298093987987519),(269,7969952819276588228756),(277,35667149065323536305479753),(288,131407277523143),(298,1031448023216472260),(301,8302007721203017785480),(306,224306412503116),(320,586853704731496090487578239174),(326,4353900032388126875727),(332,9445746396616225054880),(334,1108013067185864904),(344,1148541614803321039),(349,68010268698602296885641361),(351,9408852909568585629841),(354,20605062413339159585956242541011763204),(359,9076798003793396162710),(365,50583239688212),(367,990910679573102740),(368,1139529467276443805),(371,9445881522748330311893),(374,51682885550102),(377,1153060608667254972),(378,123709958054086),(380,4353927054535982620742),(412,29017651170518961356374044),(428,1153060606586618013),(430,1135030266232471708),(431,4685909891720541642781),(434,572010485097168925),(472,309520677154868823049275588645),(494,121502545141792),(511,127008962560169),(526,1153061709319676109),(527,77380550686333686760734924),(536,1153061707440578750),(544,2089311044680134223620899460161575),(545,69826371108926),(546,463922444504735766),(547,69825297104947),(556,9445872496856035664072),(557,127558718480580),(571,382841706011574301),(581,314465183056012789434441646124),(589,122060287959253),(595,572022030170824763),(599,50583374045204),(604,572025879535558743),(613,4612208489316181753924),(615,572025879938170940),(616,9408979022452780179644),(622,106115020071060),(623,4362461201),(624,1153061709118496990),(625,9445881522749001547966),(627,1153061708313116862),(635,59849060059348248283381824),(640,213856219611140),(641,436900846605959197),(642,216055242866692),(643,218254266122244),(644,8412616116498780954676),(645,213858904293420),(646,222652312633348),(647,224851335888900),(648,563007134804648013),(651,3252489),(657,3763586205431351590988),(658,3350799),(660,3252501),(662,3318037),(665,3350811),(668,17281911279381360920289159400036368392),(673,123315119605163336223219774),(676,3252519),(678,3350823),(679,563013732344012859),(681,217707194990636),(682,222105241501740),(683,224854020571180),(687,213861052039244),(688,216060075294796),(691,5152289172191679818659719159652421),(694,3350845),(696,3984965149811403989012),(700,3318085),(704,3252551),(707,222657145061452),(709,217709342736460),(715,3318097),(718,3219805),(719,2576173057811192995662985037332508),(721,3318109),(723,134155788124269),(726,73752924488052392858452028),(727,567041827846181636176853499964),(729,3984965149812410720297),(733,1783494729120989230),(734,3837377668281373466665),(737,287220224957064504800886964228),(738,292763116058705949),(739,15571148998),(740,69823350931488),(741,69823350874141),(779,9371909852130196578344),(787,81919253839900),(805,1144052858179518559),(806,139652338819167),(817,463922444504809545),(819,572025878461734974),(820,51682885672982),(821,4612208495363965493316),(822,69825297276990),(823,77077323026176458423279776),(824,201766424133708),(825,9445746397716005191881),(826,1148557009576755388),(828,572025880072536158),(829,977386678698704960),(831,9445881522748867313852),(832,1026943867390058592),(833,69827377872958),(834,16980025501),(835,1153027620096778400),(836,1153045214430568608),(837,977366887489404956),(838,1416257952659451971430942870031014231900594182),(839,3320765255823988736044),(841,9445872513900344999997),(842,17114316950),(843,47834460618772),(844,4280113054991763529764),(845,810736450055700532),(846,88521222914112),(847,1153060607592603709),(848,572022030372397118),(849,13490266248),(850,2089110),(851,77379554463061318557016224),(852,4686004471161141313558),(853,215),(854,1153060605781213341),(856,972888031169265809),(857,127558718496969),(858,4095636601008770613294),(859,69823350833184),(860,69825498456112),(861,9445881522749001547998),(864,30226466255621554296102916),(865,563007134804353069),(866,572010484829143110),(868,572025879938302044),(869,436895898602479645),(870,454914145604223049),(871,201764276387884),(873,4612172464368527114300),(874,68725651431484),(875,4612208489316181639228),(876,191870819483724),(877,1107994922491560023),(878,314473646569875856253933592620),(879,563013731270230067),(881,51682885648454),(882,1013420428419661972),(883,680108420758126662),(884,990910679572062229),(885,69827377684545),(886,4280131071041755045924),(887,119990241451739539671531524),(888,572013783363952662),(890,4353927054535982620710),(891,572025877857533981),(892,38387490413869084560539692),(893,35667149065321336745304102),(894,77379554481080115515695264),(895,564555063856052548669203185684),(897,463926292795432998),(898,69827377725500),(899,1076430138118160478),(900,69827377741886),(901,105011884302423),(902,2089153),(903,40545916528978668292919869428718125092),(904,1108013067185020999),(905,562997787881611284),(906,463918595878494230),(907,130857387614406),(908,140203706351847),(909,127008962699462),(910,3837283095438514528273),(911,69827176357953),(913,896281203341713490),(914,626465669261549206815564693532),(915,1228863),(919,68725987065885),(922,1144039663100477545),(923,810733703222796349),(924,15302295669),(925,17114652841),(926,454896551270432809),(927,9003002017000365129797),(928,4612172464368527310884),(929,9445881522749001416894),(930,302093037177446991626880196658),(931,4612154448320548937801),(936,35667149065323536439697440),(937,563013731270271035),(938,572022030170726447),(939,4575283472122610548780),(940,4575283472122811891761),(943,3542180230654153293840),(944,3320778767723590647824),(946,25390246441303524251942918),(947,1148557009711120606),(950,4353900032388126400519),(951,4353900032388327940143),(952,4280131071041889673252),(953,59380540940324),(954,19276016969143894476424433561640673341),(956,869298644079050780),(959,14610258205025279508553),(960,16980123829),(962,4575283473772683313201),(963,37480722140567033904218156),(964,69825297129531),(966,35062686146509021792321613),(968,38387748641262869798314016),(972,860257356004376670),(973,16510337047),(974,68725181653069),(975,1837529677708247086),(976,68725584339004),(977,1819489987478298665),(979,522468140417458244),(980,1765480330611507246),(981,122604070322238),(982,9335178535359664103644),(983,1004367593928802374),(984,1153060609606852828),(985,127558718357613),(986,51682885648406),(988,117110606307476),(989,516119),(990,53332153073729),(992,53332488675357),(993,222854899623056136557652131844),(994,9445872506202152771741),(995,1153060605781155997),(996,77380587633871626241056925),(998,17114325056),(999,53332622934081),(1000,436884902143926289),(1001,139104597377253),(1003,53330676531260),(1004,8560302678878136598664),(1007,140204712960220),(1008,675609771282186334),(1009,1745077),(1010,2398315442904628437009),(1011,139102516682933),(1012,15369412756),(1013,1013420428419661974),(1014,9335047906772287815708),(1017,1892542),(1018,47834460635158),(1019,1148548762434330822),(1020,1071984270166835400),(1022,727944410248868925175312482310),(1023,1842018980395655174),(1024,67707742059733873471946897),(1025,4612208486565254938669),(1026,6612357715470792687868834457649158),(1027,103912372183072),(1028,562985691710226461),(1029,127008962699465),(1030,140204712976574),(1031,126459138875433),(1033,1071984270166859976),(1035,4649079455616703496238),(1036,127008962322503),(1037,67707742059738821945376916),(1038,572010485164728352),(1040,105181121517887267174752284),(1041,9445746396616023679136),(1043,12147925076),(1044,1837521980522930254),(1046,463926291520200745),(1048,4280099517803394138117),(1049,9408979023553500029150),(1050,941309501624598536),(1051,35667370430758769427931209),(1052,35667370430758769629257801),(1053,332152148205239737023341769194789487059014),(1054,1324083581899038729),(1055,1144006672785416293),(1057,1918587496001439842308),(1059,14295728309),(1060,1035951066376331360),(1061,85771571437601),(1063,38386900045993434027507756),(1064,53332622811168),(1065,16118796218248538728711557996649717792),(1066,307037240588872628475169177628),(1067,69825498456124),(1068,1825617434191872281639170223775790),(1069,16118796218247631997453358877349625888),(1072,563013729055580196),(1074,9445746396616157954241),(1075,16510542014),(1076,572004986935435337),(1078,454899300049502253),(1079,1918587497101152796676),(1080,1783478785128718412),(1081,572010485097619518),(1082,1892502),(1083,563003286044188737),(1084,990909029500354708),(1086,30830929165428868883472390),(1087,1071983717658640471),(1088,15973810407),(1089,69823350833181),(1091,217707664891948),(1093,129757943210197),(1095,563013732344225877),(1097,572025879938302012),(1103,35062686146509020650971141),(1104,572025879535263803),(1105,563013732343963701),(1107,1819524072808636460),(1108,4612235521359440683085),(1109,563017029469773901),(1111,427877702889340951),(1112,114905475375169),(1113,554661822953434477520529629334),(1118,15369674953),(1119,807168341448865030987638505513),(1120,122106193546838133239447581),(1123,77831357261185869416809557770142315871913926390358020),(1124,292768063861006357),(1128,4686036009552672604239),(1129,37480242601799905253621788),(1135,88859885123832280323784710),(1138,69826371084375),(1143,563013732343971899),(1148,67131490230869530513710367312277798918),(1160,123315119636700629517918293),(1162,454899300049461268),(1167,12953493661)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1876627,get4 s1876627 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1876627 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x102027c4b50e89 0xca020c62309fe 0xccc003848906f6 0xf416c820d042a) (w 0xec19483370586 0xce00184690036 0x48c054891f0bd1 0x159c27b804109e6)) (q (w 0x83410383ad01da 0x40c04082f1044e 0x1224161858b0a0e 0x85400d800706c2) (w 0xc24019837b0006 0xf416c8333000e 0xec19483370586 0xedc059403388d2))) (q (q (w 0x17404a82f1097e 0x1061d4845502d2 0x1b0c09f88a10aa9 0xecc02481070226) (w 0x1740278455097e 0x14020887d05e2 0x161c2df849f0912 0x12fc0cb816a8083)) (q (w 0x3141d983b708aa 0x15342b680410a1e 0xcc1bc849f1222 0xf416c8215041a) (w 0xec18483370666 0x1c24484690586 0xaa019c0030036 0x1bd408b81470fa2)))) (q (q (q (w 0x231c2ab80050202 0x14a43d181bb00e2 0x1d4c10a809f0a2e 0x21c413285870d9a) (w 0xd8c19480f1024a 0x122423482c306d2 0xc288801b000e 0x137c01581168077)) (q (w 0x161c34785170f46 0xae43e84410b16 0x1402a82f1051e 0xa3c07f801c807b) (w 0x14b42af850b0f46 0xf403888430a4e 0x27c10a81bb01fa 0x12bc36682d50ea6))) (q (q (w 0x1c24484690586 0x7600185110036 0x3bc1db854f0055 0x1fc178887d0166) (w 0xdec00283090b0e 0x1c24484690586 0x854019801d0a22 0x1e8a015c003041a)) (q (w 0xbc41db88bf0a9e 0x141c0408103018a 0x12242c585870b02 0x854106802b06f6) (w 0xc28884690586 0x1c019801d0612 0x2cc1d883b88057 0x504022403d8752))))) (q (q (q (q (w 0x692020c11303ea 0x10447c87a3017e 0x237c25a84bb004e 0x162c2a48587077e) (w 0xa3c43e82650a4a 0x109c08640418612 0x137c0fd80bd0a72 0x6b434787a303b2)) (q (w 0x10407783b10da6 0x161c2df803d10fa 0x16402b82f1051e 0xc24244800500aa) (w 0x14a42a48000800b 0xac16c80050042 0x144400d84690586 0xcc00e803b0006))) (q (q (w 0x6003837d000e 0x232408981410aa5 0x104406281930a0e 0x131c032806b076e) (w 0x6c438986cd05aa 0xb0c0008337037a 0xcc001848908d2 0x1604c82d88003)) (q (w 0x61a00ec0010c15 0xb0c23482d700c2 0xae00e802188fa 0x7cc0dc81ab0071) (w 0x17542f2815b00ca 0xe9406580e901c6 0xc143a181d30572 0x1254277837b06ee)))) (q (q (q (w 0xac31486310c4a 0x1c1b0801b003a 0x85436682d70222 0xb0c07282d50426) (w 0x1c1be800308d2 0x21404383a08057 0x11f427781870d4a 0x74302860d0067)) (q (w 0xd84088802b0636 0x10b4316401d800e 0xe6234878d0752 0x1bfa01dc3050ce5) (w 0x189428480f50132 0x20cc01c88d30076 0x18c4277849506f6 0xb0c00e86290c5e))) (q (q (w 0xeb41b0801b08d2 0xc6c08880010006 0xdf4003802b0612 0x108421d4001800e) (w 0x1e00085f88007 0x17fa00dc0eb0c09 0x7630286e50d9a 0x18400382c30036)) (q (w 0x1f6200dc36d095e 0x81c015c0310812 0x1b3416a86330cf6 0x89c37340398c6a) (w 0xc14018825b011e 0x11a416180388077 0xdb400d80010c22 0xe63f486068037)))))) (q (q (q (q (q (w 0x1b4091403d80c2 0x79410140418d36 0x13d40b0836d0082 0xf600d8007007a) (w 0x12040c081a70b59 0x1140508630808b 0x195407586e50c8e 0x196c16a820706da)) (q (w 0xb0c030803d0cc2 0x1c00d848908d2 0x284319403d895e 0x179c34e86350dca) (w 0x81c022862300da 0x18424482c305aa 0x4308863b0c6e 0x6c01e836d08d2))) (q (q (w 0x10400e401b895e 0x1c16b80610f02 0x6c23482c306da 0x73c1a884d0803b) (w 0x181430385e108f2 0x1e0416b85fb00da 0x11a4161801d06da 0x734343401d8036)) (q (w 0x7600e860c807b 0xd8424a87cd09c9 0x6c028863d095a 0x61200dc01d06da) (w 0x1db43fe401d88ae 0x1160db84c68083 0x175a024c44d02f1 0x6cc2aa404f805a)))) (q (q (q (w 0x122401d40518352 0xdb430285ff0586 0x18416186cd000e 0x1f43524057895e) (w 0x18402b803880bb 0x1242604039895e 0x12602281b7076e 0xec28440578c1e)) (q (w 0xeb424482c30c52 0x12623480570092 0x18741fe824f0c25 0xbc41e983c3002a) (w 0x2ec147828b052a 0x13043d0809b0892 0x1140db840d04ea 0x124103860f0c36))) (q (q (w 0x11a416182d50072 0xdb425780610912 0x18b202bc0010036 0x15408a82f11032) (w 0x162c025850700ca 0x18ac00884890586 0x1b9407187368097 0x82413a8625098e)) (q (w 0x18a41bd83770096 0xb0c16a80390092 0xdb4257806108d2 0x12e02b80010036) (w 0x150400a85790115 0xa3c14580fb05e2 0x113405d880302f2 0x9d426087a10136))))) (q (q (q (q (w 0x1240258045036e 0x18416a80110072 0x122423482c3095e 0x561b6801b0002) (w 0x6e182803104b5 0xaa00ac0150c15 0x8400a402b860a 0x178c01d85e88043)) (q (w 0xb0c050860501c6 0xe603680610912 0x84c17c82330135 0x2a432187ed015a) (w 0x18141bb80a1085a 0xb5c16a806d0072 0x13b435d84210bf6 0x424484690586))) (q (q (w 0x54010836d092a 0x284323401586c2 0x193432a80e30dca 0xb54030806d0bee) (w 0x54310863105ae 0x11a416182e90042 0x7da00ac0010912 0xafc2eb4021835a)) (q (w 0xee1b686048073 0x1c54024c73b0c11 0x1b942ff86a500fa 0x1784161807501c6) (w 0xec00a8337000e 0xc4182808e8097 0x12c019860a80af 0xd8400a831b0076)))) (q (q (q (w 0xee27983a08067 0x1a3a019c0330bf5 0x7dc0a9815903aa 0x1812025c1b703fa) (w 0x212202fc0150652 0x2b4276878d09c2 0xc6c23482c3095a 0xc241b0837b11a6)) (q (w 0xdb402f8653002a 0x4ac0ec868e80e3 0x5dc0fe81f702ca 0x3340da806d08ee) (w 0xcd40238635010b 0xc241b0837b00e2 0xdb43298033002a 0x38c2f3405f80be))) (q (q (w 0x1c342fe407181d6 0x11e02385fc810f 0x1782025c3330095 0x344025408b81c6) (w 0x25618282ba8097 0xb640bd820f016d 0x11a4161800d0136 0x361bd82650912)) (q (w 0x2562e980950c25 0x25403086e50071 0x12c19981b7001a 0xd8418d830906f6) (w 0xedc36040398002 0x5dc2268013097e 0x3401c82d902f6 0xb0c19981b706f6))))))) (q (q (q (q (q (q (w 0x21c045830908d2 0x3600a803300be 0x17fc125822d0091 0xb6403085f90dca) (w 0xdec469826f04e6 0x423482c3001a 0x17c045838b0612 0xdec042400d802a)) (q (w 0xd84023860a8027 0x4c00a800d066e 0x54184800d066a 0x206a006c60d0066) (w 0x1841cb80138196 0xe2c17482d1095e 0x138c14f8386802b 0x1f400a40338e86))) (q (q (w 0xc435140158cd2 0xb601685d08073 0x36006805d0cd1 0x12023c2070055) (w 0x11a41618229014e 0xffc3274005864a 0x564443404b8ca2 0x17606881fd03ee)) (q (w 0x17e07180e90b9d 0x17626f805100b9 0x52042c7eb0c89 0x34306408b8652) (w 0xf204ac37d001b 0xf3443e403d89fa 0x1fc05580a708aa 0x135c148801f08d2)))) (q (q (q (w 0xb64161848905d6 0x12bc33483330646 0x3423482c3093e 0x264287803e8137) (w 0x63a01fc06b00ca 0xcac2f0401d803a 0x3ac30280e1002a 0x36a032c095000e)) (q (w 0x22cc2fa847d09f6 0xc6c195807d0ef2 0xe2c00a808b0cd2 0x3424482e905a2) (w 0xc8c11686b480d7 0x72c37b87050d16 0xa440a38181034e 0x22a404682eb0cf2))) (q (q (w 0x127c384866900fa 0x3424484690586 0x1c04a806500d6 0x1ac302408b814a) (w 0x1ac01e860a80d7 0x19404580610136 0x17ec2fe8095000e 0x19610787c2807b)) (q (w 0x1ae32080570c9d 0x167a045c6eb0019 0xfc16a886f012e 0x1c7c0ee84a500ca) (w 0x15404582eb003e 0x11a416188690cd2 0xf404a800d0912 0xe64153802c807f))))) (q (q (q (q (w 0xc1c40d808f0196 0xba4168803f0716 0x1c04a866900fa 0x142cf403f848a) (w 0x7c37581dd00fe 0xe2c00983988117 0xb6413982470116 0xba4168803f095e)) (q (w 0x122423482c305d6 0xf404a866900fa 0xbaa009c007001a 0xb6413986690116) (w 0x12bc23484890586 0x91c3de800d00c2 0xbac009806105b2 0x11a401e82c3012a))) (q (q (w 0x1fa403540138912 0x143c008889e807f 0xa4401f878d04ca 0x77422484a50886) (w 0x7c03e80070e3e 0x122423482c305d6 0x25433480550026 0x602035c00d007a)) (q (w 0x10c045c1f9034e 0x77404e82ab0192 0x20a42b085330b2a 0x206c06583990512) (w 0xd7c3e78327063a 0xb4402a806b0716 0xbac03e878905d2 0x25433484890586)))) (q (q (q (w 0x4c003800d007a 0x1fc28785428087 0x1f401f821503ba 0xb0c24482eb003e) (w 0x216c045403f84e6 0x21f40ee8443084a 0x206c06583990512 0x9cc01f838b063a)) (q (w 0xb4402184af05b2 0x7c03e878905d2 0x122423482c305d6 0x3401e80950cd2) (w 0x1eb201fc013000e 0xc14042864108fa 0x6c2eb40438122 0xb4113804301d2))) (q (q (w 0x6e40fc81590c0a 0x143c43e82150df2 0x167c2a18291019a 0x1fc24e84a50886) (w 0x1e24375871f03ba 0xb0c175801f00fa 0xc6c00686690912 0xd7c2f0402d84e6)) (q (w 0x1d425782d9005a 0x1c009803f00c2 0x3401e82c3012a 0x19a2003c5fb08d2) (w 0x25400687090f76 0x224128804e8027 0x150c014805f04de 0xa602b81dd00ba)))))) (q (q (q (q (q (w 0x94404287250c65 0x9ac137878d043e 0x1c9c26d85430892 0xa403880890046) (w 0x1434283850f0a2a 0x89c00f80570a0a 0x184033806d00de 0x19a403e82d905d6)) (q (w 0x122423482c305a2 0x254003800d0002 0x21d430440298026 0xf63f585fe805b) (w 0x176201fc01b0c65 0x17bc34e80df00ba 0x1434283850f0322 0x1b4037801f1036))) (q (q (w 0xb64175806100ce 0xba4168866900fa 0x3424484690586 0xa60148095000e) (w 0x9cc2e581dd0b3d 0xb0c24482eb0716 0xb1425287e08087 0x1fc002404f8716)) (q (w 0x1224107820d009e 0xfa002c01f00fa 0x10c002803d01d6 0x19a403e82eb044e) (w 0x1c00684890586 0x160148013012a 0x12c18e807f014d 0x14014820d045a)))) (q (q (q (w 0xb0c24482eb044e 0x110a01fc0950cd2 0x215a021c8a70df2 0x234c2c380430366) (w 0x129438f404384e6 0x10e11880428097 0x21f414887270885 0x1e242e5804b0086)) (q (w 0x10e00f807d04e6 0x19142f484fb0f8d 0x181201cc0390c66 0x10c16180390d96) (w 0xb0c33482eb007e 0x254003800d0912 0x1600280290026 0x150c22680c30629))) (q (q (w 0x824434868d00ca 0x7c3ff806705aa 0x11a416b848905d6 0x38c01e40138586) (w 0x1f402b80130bd2 0x18404a800d0cd2 0xb0c23482d700da 0x172006c007000a)) (q (w 0x7c2ec85070a1a 0x17bc17580df0d3a 0x19c036806f1036 0x12bc00a807d00c2) (w 0x1c17482d10cd2 0x25400682c30912 0x600085f9000a 0x1f3a002c26f0495))))) (q (q (q (q (w 0x101c1e0400786da 0x99c1c4400d8832 0xae41ce82250536 0x4e27c802b0036) (w 0xac009834d0449 0x56208884e8027 0x96412e82970485 0xe60d381fe8053)) (q (w 0xae400d86a70055 0xfe4028392807b 0x16ca021c06d0bed 0x1c72027c2f3081a) (w 0x1a7c2b8405d854e 0x123c41b405f82ee 0x19e21783e280cb 0x1064035c3fb0781))) (q (q (w 0x1612037c47900db 0xb0c16b803f0ffe 0x193a01fc4690912 0x1f4a038c61907ee) (w 0xfdc303808588f2 0x4044c3e90bf2 0x23e0b0811a8117 0x24600083e90116)) (q (w 0x23a04ac83f0cb5 0xc408f409787d2 0x7342fd40998bfe 0x3623c800c8137) (w 0x17f204ec0990bf1 0x8e403340918122 0x27e1f7877080cf 0x1802050c49d0d25)))) (q (q (q (w 0xbec24d40a580ee 0x19e2008066814f 0x1b22055c4850cf1 0x13e406040ad88ca) (w 0x2d609787868167 0x20e205bc4751061 0x11c402240bb891e 0xf6182803c808b)) (q (w 0x1bea05ec46f0dad 0x119426040c1891e 0x4e18280128187 0x17ca05dc3ed0175) (w 0x110a063c65106be 0x10c31840c98e22 0x186c1f5861c8087 0xc7443e40db901e))) (q (q (w 0xbbc00f803f064e 0x1c7a01fc4890586 0x9f410f40dd893a 0x77422140df84a6) (w 0xd8439187f681cb 0xdf406482ea81db 0xa2401f40c983ba 0x19341fa87bd05d6)) (q (w 0xb0c174865b0c62 0xfe32a80010912 0x3b621680ed09c1 0xb0c01f84ad09da) (w 0xf2400083e90122 0x2cc021403f8912 0x10c02386968087 0x10e04580010e6a)))))))) (q (q (q (q (q (q (q (w 0x13e402184ad01d9 0xfa424482c3007e 0x1a04328403f8002 0x41f586088087) (w 0xfe01f80478c0e 0x1264362822707c9 0x122416180c88167 0xfc000849907d2)) (q (w 0x1a01fc0470122 0xf2c17540478636 0x22c006803e8193 0x3b639d860c807f) (w 0x3c630483eb0c0d 0x3b6045800101da 0x41f482c30165 0x17c207ac0ed0c0a))) (q (q (w 0xd7c34280c707d6 0xfc00080430122 0x22c00680f501da 0x4c1fa85fe807f) (w 0xba407684d30c0e 0xfc045800105a2 0x183421687188027 0x181c1fa8098807f)) (q (w 0x34009404387d2 0x3cc02f40138116 0x5dc07c85c280bf 0x17a2045c475122a) (w 0x69c0da84cd06ae 0x2661ab87c48123 0xa72063c3fd0d65 0x1b6c1f140ed8932)))) (q (q (q (w 0x19b426b81d30842 0x12641b580b30896 0x6ac0dc85548167 0x2dc108869881eb) (w 0x9f411040b781f2 0x3ee226871e81f3 0x123424e870710fd 0x3f624e848d0f32)) (q (w 0x2ce201848d0165 0x1ca07fc48d0d51 0x1bba039c5010a4e 0x1dfa083c5070102) (w 0x436428839906ca 0xa6422c82b504d1 0xd2401e8111874e 0x63201ec4f90602))) (q (q (w 0x46c0a681fb03a6 0x1264201803d0196 0x4463448110807b 0x44e27c83010692) (w 0x133208ac5cb0bc5 0x45e2e481a701ba 0x1f942ef41198196 0x38c08c85f70c42)) (q (w 0xf408980cb01d2 0xf627c834908f6 0x442074c1a70b79 0xd2401e85fd01d6) (w 0x1cf201ec4f90602 0x193c20680f30dda 0x1cfa088c7b10992 0x11ec02f85bd00c2))))) (q (q (q (q (w 0x16f437481768233 0x155c3cf411b81e6 0x17ec01e8604823f 0x3ee07d873c807b) (w 0xf6009803d0c01 0x48e0bb81670ec9 0xf9c200829b047d 0xc40904125807e)) (q (w 0x5ec00781048243 0x114c21f844f02f2 0x8b4060866305da 0xb04227870e824f) (w 0x12540f280328253 0xba404d84d10686 0x118a04dc38b08f6 0x4de134812b859a))) (q (q (w 0x4e623d83570f91 0x44209ec0eb0225 0x44623d811908c2 0x103417282070b65) (w 0x69c26682f308c2 0x11ec02f80610222 0xc04158860c8223 0x3ac33741198692)) (q (w 0x4c43ab41418602 0x20b439e87730416 0x4c61d483f501e6 0x198c0a2822b0b75) (w 0x1d9428380bb0e06 0x5dc22980590022 0x103433f81a70e7a 0x40c416877304ea)))) (q (q (q (w 0x1224269801301e6 0x31428640598752 0x5940b380110f46 0x1cf42de817708a6) (w 0x50e24483f701e6 0x42c0a680030de9 0x10340d3809f03fa 0xa8418d82e7099a)) (q (w 0xdb406a87bd072e 0x122423384ad08f6 0xf2420585f907d6 0x1822001c0870c0a) (w 0x7dc0e9809f901a 0xe5c18d84cd034e 0x12b423d836d01aa 0x181c04386050006))) (q (q (w 0xb1c21181308007 0x11ac33180bb08a6 0x17c0e882168217 0x157c18d87850ae6) (w 0x33c1b283970ea2 0x42c31980990bd2 0xfac1d480130966 0x1dcc13a840d0912)) (q (w 0x17e4306882d01e6 0x41a04cc2e90c9a 0xc6c02f806300d2 0x18e0678397021a) (w 0x3f403181390bc1 0x17f430685ff0c12 0xba432685f907ee 0xc30280990912)))))) (q (q (q (q (q (w 0x22c421a40638c0e 0x2ec3b98421081a 0x266310864701e6 0x184c331844b0e3d) (w 0x1a843a887588263 0x77406a87bd0d72 0xfac09880f30ee6 0x264244836b0752)) (q (w 0x26625983c90816 0xd5c42b80fd0d25 0x18741b5847b022a 0x1ae4350885281fb) (w 0xdac0ee80d50f7a 0x4e424e80908273 0x1e2423d80fb0e3e 0x183407e848906d6))) (q (q (w 0x24603180030132 0x6d426a814303e9 0x19442f7810b0176 0x44432a803d06ae) (w 0x24430c80710c7e 0x11ac0b680030966 0x1e2409c403d80c6 0x190430d865b06d6)) (q (w 0x1224031803d0c9e 0x1f9c31840038006 0x1f8c2fd403d8c7a 0xe6a001c00300c7) (w 0x2302038c2a5065e 0x1b72048c3650b0e 0x26616384a50cc6 0xe5c3b2831b009d)))) (q (q (q (w 0x2032027c01310a2 0x1c3431c40fb8f9a 0xfdc23d805901f6 0x13c3b280e880b3) (w 0x4a43da80c500aa 0xe5c18d805f00c2 0xfdc23d801310a2 0x13e079848908ce)) (q (w 0x188a02cc0590c19 0x17e402c803d0136 0xf404d85fc80b3 0x23201ec05902da) (w 0x4a43da807d0606 0x119c23d805f00c2 0x16606580f307ee 0x58c017803700a5))) (q (q (w 0xd4c1c9884b0542 0x32c02c831b06ae 0x17f4122836b009e 0xdc3f385fa806f) (w 0x1f8c31140538bf2 0xf402985f9006e 0xde30286070006 0xdb401ec0d5009d)) (q (w 0xdc00182450bf2 0x12540958032809f 0x7dc0e984ad08f6 0x13340d382e901aa) (w 0xce02384ad08f6 0x13c01987e30c61 0xd5c0504033806e 0x11ec08a88570e3e))))) (q (q (q (q (w 0xf61b58245007a 0x1e42027c7e30c1d 0x12c42a40538912 0x2144029809100b3) (w 0x4c2598399072e 0xf4027836b0f12 0xdc001803301aa 0x61a001c6050c0e)) (q (w 0x1f7c306403380f2 0x17da01ec3dd006f 0xdc1ab8087019e 0x11740c6403d807a) (w 0x1ec424e84db03a6 0x13e01e836b0912 0xe5c1ab80cf0bc1 0xf41b5804f0636))) (q (q (w 0x3743d8403d8006 0xc01e8047006e 0xc0c16e40038c0a 0x60c2fd4037843a) (w 0x161c04c82aa807b 0x214445380530b2e 0x5540ad81f70732 0x11e1b5848903fa)) (q (w 0xe2c00184fb0c21 0xc2768620809f 0x1bb4436405f8716 0x4ec05a88a701ee) (w 0x119c0da85c503ee 0x5fc4038184810f 0x5643b040998c1e 0x7f40fb83f5114e)))) (q (q (q (w 0x161c04c81b5010e 0x1e24428839900a6 0x12cc02f836b06ca 0x36430d847b0026) (w 0x14c02c405f809e 0x12cc42883970732 0x13b430b86210026 0x354174838b0006)) (q (w 0x41a027c05f009e 0xcf202fc6ef00fe 0x13ec2fe40878db2 0x16f204cc38b0006) (w 0x26e079873d0246 0x244029c0530731 0x36442880918f12 0x376276860c8143))) (q (q (w 0x264050838b0006 0x21c003404f809e 0x13c04c80130966 0x13c02580dc809f) (w 0x12e04c838b0006 0x26402580d510a1 0x183406a80528097 0x12c1c5800309da)) (q (w 0xc0c170404b8132 0x12e1b6804a809f 0x21e06c836b0121 0xbb2048c36b00a5) (w 0x198c116866d0f76 0x135c0a384288143 0xbbc00f887c81bb 0x1dc16f40e985d6))))))) (q (q (q (q (q (q (w 0x874181835701f7 0x10aa07ec6470bee 0x30422783d30202 0x110a060c663045a) (w 0x4c40ee8883027e 0x1ac32f41018c42 0x16fc08080870182 0xa8c3ef84190b0e)) (q (w 0x1c3de831b0642 0x1e038848906da 0x8b4227804105d9 0x11ec00340718cc6) (w 0xe5a003c0990096 0x191a060c3630642 0xdb4428808709da 0xe2c00180070c26))) (q (q (w 0x101422d40078132 0x8741cb831b006e 0x11ec003803786da 0x13b400140078096) (w 0x1c7c30640038716 0x12cc15188550616 0xe5c42880070026 0x132043c3990132)) (q (w 0x190c0f583d1079a 0x1894036846b008e 0x21cc472868505d6 0x24442a82c70616) (w 0x21c30980fd0bd2 0x12cc1cb839910a2 0x12c244847b0026 0xdb404c8003000e)))) (q (q (q (w 0xe025847b006e 0xa003c21d10f1 0xe044809901aa 0x2da01bc1210bfd) (w 0x2cc32b404780d2 0x12c023805e8097 0x424086854900e2 0x13ec0b086ad0bc2)) (q (w 0x12e2448739006e 0x3c00f80cf00e5 0x5ec0bc82eb00aa 0x74c223866d01fe) (w 0x32c1028203034e 0x122400980d30096 0x58427d87e30e72 0x3e3f185fb0006))) (q (q (w 0x7e2fb804f0c8d 0x162a025c00f0bf9 0x27c32d804700be 0x7dc09d81d3024e) (w 0x122406081b50b8a 0x214423580030212 0x2082023c3990546 0x1c416385470b3a)) (q (w 0x124306404d8cc6 0x4c2598047009a 0x12c00181090912 0x12c06a83970732) (w 0x11ec01985fa808f 0x18e2023c0470067 0x3d2024c0b30142 0x161c2e486b70eaa))))) (q (q (q (q (w 0x2144029848906ca 0xe641cb885100b2 0x11c02480d500a6 0x3c00180130966) (w 0x22c3b283b8808f 0xbac03f8081089e 0x181c42c828905da 0x4c25981d5016a)) (q (w 0x304428839908d6 0x7dc24485c50276 0x3c02385fd036a 0xea43a8855e8093) (w 0x7a025c8210b36 0x7e0c7869508be 0x5bc3b780b50ee5 0x7c0e981f703f6))) (q (q (w 0xbbc22a807d02ca 0xea402582c70616 0x11ac24480130966 0x7e1cc8851072e) (w 0x21b407b812f0dd9 0x754028850b03fa 0x168c2cd846b03b2 0x69c33a860c8097)) (q (w 0x12cc410804b03ee 0x181c1cc847b0026 0x17f402483970636 0x1f4016404b801e) (w 0x7c02582c705de 0x11c2fe84890c0e 0x17f406a8049001e 0x216200fc033001e)))) (q (q (q (w 0x77435c88730eaa 0xe6442885fd03be 0x7c023800f00a6 0x3542fe401f8912) (w 0xa007c00f003e 0x1ea2007c00f001a 0x1c0c00fc561028a 0xdb4007402d8176)) (q (w 0xc00680030086 0x197c1f886468007 0x3e18180fa801b 0x7d405c80bf0889) (w 0xc302403383fa 0xc09e85fc8007 0x107424a81368087 0x11ec08c860d095a))) (q (q (w 0x11ec08b404789f2 0x44c06584f90692 0xe00180470086 0xd6a021c0cb073d) (w 0x10bc1ef40478632 0xa2c22782ea8093 0x20c167404b851a 0x13e1bf812c809b)) (q (w 0xc028c0130c01 0x1aac028860280a7 0x124c4194051827a 0x130c21e84c680ab) (w 0x12743d582f680b3 0xe7a02fc45d08c2 0x7d418d810f106a 0x169c25f40698982)))))) (q (q (q (q (q (w 0xf92036c21d08fe 0x1c630184970476 0x180a03fc34104d1 0x21e02980818d56) (w 0x226165847b08c5 0x219a043c0870c15 0x26624b809183a6 0xfa03fc34f00fd)) (q (w 0x125c1f084210d06 0x1a0c051409f8132 0x182404f80868143 0x1ee204fc60901da) (w 0x6dc0de85fb0c4e 0x22ba059c601034e 0xbc424e84eb03a6 0x122436a80c30dc6))) (q (q (w 0xf9c11380530c16 0x2d6304860d0922 0x2de16383090dc5 0x17e2002c2730009) (w 0x3062c387a30806 0x17ec31384831075 0x50c06c838f0722 0x10e427985f90c0a)) (q (w 0x23bc20680a30806 0x7d40fb814d0182 0xc6c00080b30c02 0xf9c11380b7000a) (w 0x1194304860d0922 0x14c305848907d2 0x2fc05c82ec819f 0x33c0ea80c103fa)))) (q (q (q (w 0xa5c05a80b7000a 0x12441f382270536 0x182c05986090c1a 0xa1c1f4800100a6) (w 0x182c04f85ff0dd6 0xf9a05ac5fd00a6 0x180c05a823f0932 0xd8405340b58c12)) (q (w 0x17a05cc6010e12 0x2e430580890106 0x22202fc60105f6 0xe040534089895a) (w 0x182c05987d70c0a 0x17f402f860d0112 0x182202fc0910c02 0x219a044c0b50132))) (q (q (w 0x182424b84d303ce 0xe0402a4099816a 0xd641c2826880ab 0x1f5c0d384ed09c2) (w 0x8f425680550c0a 0x1fc01d40a78e2e 0xe0417e803b81c6 0x29c30588770c0a)) (q (w 0x1812053c717047a 0x202430580550a06 0x15605385e1019a 0x302053c4970ecd) (w 0x1d4c0fd839b0f3a 0xca406a836706e2 0x202401d85e08173 0xadc02682688077))))) (q (q (q (q (w 0x17842e8807f073e 0xec06580cd01a2 0x182c05c860505fa 0x183402a8361014e) (w 0x17c23480890132 0x2d424b8717047a 0xee04f86090bfa 0x13617a836101c9)) (q (w 0x13430283730885 0x108404f82410c1a 0xf6c04885fd0076 0x10b401d809f0c12) (w 0x1832026c6090076 0x14c305842d0dd6 0x17f401d804d0c06 0x9e400a403b8c12))) (q (q (w 0x2ac0eb81db097e 0xfc341849f099e 0x180405980c70c0e 0x119420080710002) (w 0xfa41fb809c802b 0x5412280a1009b 0x77405140558c12 0x17f400a804d00aa)) (q (w 0x5601d82450c12 0x14c026c40100e1 0x182421080150c16 0x8ec38b40158076) (w 0x4fc207867080bf 0x31c30381f5097e 0x1804059837906ea 0x15423280010e12)))) (q (q (q (w 0x182c24f860903ba 0x180c44083e900a6 0xf8202ac60900be 0x15430684910802) (w 0x17f4304803b002a 0xee20485f8802b 0x1134036860701e6 0x1e42fd817b02ee)) (q (w 0x3cc031405580c2 0xea41de84090bf2 0x1c16f8607040e 0xc0c1f484c10636) (w 0x181c39e803a800f 0x11343f185fb0b5e 0x2cc1818055000e 0x541f480010c02))) (q (q (w 0x17f4029860b08ca 0x1f8c39e85fa800f 0xc6c2fc84c1089a 0xba401482df0062) (w 0x181c16880b30606 0x542fe83c90d66 0xa6029860b08ca 0x18c018c0f30139)) (q (w 0xea40148207077a 0xf24359860701e2 0x14c3058465002a 0x272014c007048a) (w 0x156000803b87e6 0x91400a80290c02 0x91402a4029800e 0x181c018817680ab))))))))) (q (q (q (q (q (q (q (w 0x2cc41386b30bf6 0xa403080550c02 0x14c3058015000e 0x1802003c2450bfa) (w 0x1a40ae40298002 0x7d4065830101ae 0x842ad86050672 0x161c1b0836b09aa)) (q (w 0x1094211848b0df2 0x181c05d87030822 0x2dc13c840d1116 0x8b424f8705097e) (w 0x119400086010166 0xc6029860b07e2 0x8c087811d0bf1 0x53421b82a1049e))) (q (q (w 0x2cc116840d0066 0x2ec38184210002 0x8e029860b07e2 0x1a3c2a580ef0081) (w 0x1c5437182950b0e 0x23bc1dd844b0942 0x1d1c0a28023097e 0x8b41d480bb0e06)) (q (w 0xfc423280010166 0x8e029860b090e 0xa34032801f07ad 0x92c22484a1000a) (w 0x103410384bf00b2 0x181c23f888b078a 0x180411680310046 0xfc423280010166)))) (q (q (q (w 0x7e029860b090e 0x1b8c0a28295102d 0x1284002806507ae 0x164224844b093e) (w 0xfc4232822d097e 0x16029860b090e 0x101c2fc810f0065 0xf1c103824d003e)) (q (w 0x11fc0598005081a 0x8b400086010c0e 0x14c305801507e2 0x8e00385ff0bfa) (w 0x9c05b838d0ebd 0x113c2fc80c30dc6 0x8c1eb84070892 0x92c12682710096))) (q (q (w 0x1420683c7040e 0x2cc116860708fe 0x121c1f880010c02 0x17fc00f80530c16) (w 0x162fe8015000e 0x229c18080430041 0x161c01686050df2 0xc6c05b838d0822)) (q (w 0x180405980c3097e 0xea43a380bb0002 0xfc4232804b0542 0x8b424380530c16) (w 0x1284016402186c2 0x122c0164023893e 0x12fc01080b70822 0x8b402580230186))))) (q (q (q (q (w 0xea43a380010166 0x119405d8703028a 0x14c305848707e2 0xbc416485048043) (w 0x22c41e81050a8e 0x2c00b87e30bf6 0x424010824f0496 0x2ec381840b028a)) (q (w 0x7c00283ad0752 0xfc400086010166 0x182c00385ff045a 0x121c1e485fd00a6) (w 0x1acc2ff4005802a 0x202003c3e907e2 0x1c0784005800a 0x7042f040078792))) (q (q (w 0xfa41f8803a8017 0xd1c37e40158002 0x1834385818c802f 0x180c029860b0e1a) (w 0x2a00fc0050d56 0x9d4171809b014a 0x20b41dd8103040e 0x182c23585f901e6)) (q (w 0xea4300800700a6 0x115c1818245006e 0x54300801f08be 0x1e00286ab0c06) (w 0x180400388bd0c0d 0x1e3558603002a 0x1c2c0c5807d0de1 0x14c30580070bfe)))) (q (q (q (w 0x1c3430686ab0c06 0x540404007800a 0x1c2fd87e30c02 0x73423e803c800f) (w 0x1ec0c4400b8bf6 0x1c30440158bf6 0x31c0148070803f 0xd2c16f402187fa)) (q (w 0x6dc0de80148047 0x247c0024015834e 0xd1c19f8268804f 0x8e18080228053) (w 0x122016c6df0e79 0x1dc0114031847a 0x9601282368047 0x1b02018c4970061))) (q (q (w 0xfec01840338022 0xde06e84da8063 0xa8c26b82910495 0xa8c1c9403b86de) (w 0x1194449403d86de 0x10e141821e8083 0xdc25381470d9d 0x127c1ba88e50cce)) (q (w 0x1bc3054049891a 0x14e200803e8097 0x17ea01fc03f003d 0x5600a81b70906) (w 0x1561fa83f10145 0x17e33381470cf1 0x13a032c0830c05 0x11c4451404f8962)))))) (q (q (q (q (q (w 0x1b6237888e80d3 0x1972016c46d0059 0x112037c64507e2 0x11610382d30f66) (w 0x1a0c3fa81d30f35 0x122417482eb0c96 0x89c26982c30026 0xfa41f084210b8e)) (q (w 0x2a2038c4990002 0xb5a03dc4ff01d6 0x3a2019c2d50066 0x1dd43d3407f86fa) (w 0x98419187a100da 0x14a041c4690586 0xfcc308407180e2 0x234403f40898c72))) (q (q (w 0x19e203fc49f1156 0x182a045c37d0192 0x81c12a40918026 0xc6c17582d5044e) (w 0x3ac03d868906c2 0x17e203dc2c309fe 0xb0c17582270036 0x266244800107e6)) (q (w 0x13cc071837d0bed 0xc6c19b839d073e 0xd8418280910572 0x1640de814a8137) (w 0x90c143803304ea 0x22411380450fea 0x81c008802b04aa 0x26404d82d705aa)))) (q (q (q (w 0x1224174808300f6 0x9141f482c308d2 0x40488071075a 0x1f403080568067) (w 0x89c10387f50d2e 0x182200dc01b0056 0x1e9a015c0710066 0xc8c0368083076a)) (q (w 0x36a019c4690002 0x116000802b0036 0x914161803300fd 0xce24480450792) (w 0x15e32c83f70c3d 0xa1411387af0739 0x13cc20f84350502 0x15c0198095085a))) (q (q (w 0xb44244801b060a 0x41f482c30026 0x6e022802b0572 0x6c26980550bfd) (w 0x148c22a402b8002 0x6c1f480ec8067 0x1822022c00105d2 0x156022800107e2)) (q (w 0x1bc02a808b0c85 0x6c0158045001a 0x122400080130586 0xbc03c8092801b) (w 0xae1b5805e8027 0x1aa017c0e70d61 0x113c1dd404588fe 0x17ac194877880ab))))) (q (q (q (q (w 0xcc4195864880af 0x72c00e405780ae 0xdac46880e8803b 0x72c02b881c80b3) (w 0x17e18d802c80af 0x1b61d28317074d 0x6e300801b0c05 0x794027843104d1)) (q (w 0x69c100404f89fe 0x119438481d30982 0xc6c1b0860b093e 0x18340758823074a) (w 0xbfc15c84ff00a2 0x9a2027c01b009e 0x1aac027405180da 0xbfc0758016809f))) (q (q (w 0x13fc02786ab0036 0x5da00dc5ff002f 0x13e0df80410266 0x32c42580750119) (w 0x3843f185ea80db 0xca41988627011a 0x1934017806d072e 0xbe26985fb0d56)) (q (w 0xcc431384dd0bd5 0x72036c5fb0652 0x1214400884b0f32 0x32c269864d093e) (w 0x1c2401c8704803b 0x7403a884b02c6 0xc0c03683970196 0x1aac269864d005e)))) (q (q (q (w 0x7600d85ff0bf6 0x18042f083290f81 0xcc42f5402f80ca 0x211c1cb80398652) (w 0x15a032c4d30c9a 0x19430180578fc6 0x19635580cb01c2 0x1b60e5872f0bd9)) (q (w 0x212c00980390e09 0x69c0e5806d00ae 0xba009c4d30c9a 0x1940098027108e) (w 0x17fc30586ab003a 0x34c00d86050bf6 0x17c08d400b8016 0x6e14f83e28027))) (q (q (w 0x132a00ec047015d 0x16e401b40278586 0xbe151838d0ac2 0x139a01bc4810bf5) (w 0x64287403983ca 0xd61aa80348033 0xd74021827f0039 0x92c0048018803b)) (q (w 0x74058400984a2 0x2e1fc800a8033 0x200ec0270121 0x9e303860107ee) (w 0x1802023c053003d 0x25c000805380c6 0x2c00040578102 0x20402b85f900a6))))))) (q (q (q (q (q (w 0x2e026801e8003 0x10cc022405385d2 0x1c6c1f086a701be 0xbf427f80eb092e) (w 0x7a02bc005003e 0x15e02b805f87f6 0x141a384ff10c9 0x15c07c82230442)) (q (w 0x1fcc00f405380a6 0x180c001860b0e16 0x504002405780a6 0x9fc13e80570c1a) (w 0x10cc409801e80af 0x15c15c82211116 0x15c15c822100be 0x1a9c00d802880cb))) (q (q (w 0xc0407583a7074a 0x19427f805f003e 0x6c00b82208037 0x180200bc00500ae) (w 0x14c3018017001a 0x2e0058222802f 0x5c30282070039 0x2c303860108e6)) (q (w 0x14201808e8017 0xd42e8401b803e 0x69c2ff822100ba 0x178407082d1014a) (w 0x5c30285bd0382 0x181c00d85f907ee 0xc3058063040e 0xa6002800b0102)))) (q (q (q (w 0x11c02c88d10091 0x103c2278029048a 0x16f42d983bd026a 0x3cc00184890c16) (w 0x18c2fc847507ee 0x181410380070036 0x2040058607002e 0x5404785fc8007)) (q (w 0x182c1fc85f90082 0x103445e85ff010a 0x2e1f480031116 0x18242ff801d0099) (w 0x5623783f307f2 0x5400ec01b0bf1 0x1814103800b0c02 0xfa4042860b002e))) (q (q (w 0x2e1f4803f0006 0x5624284870145 0x19ac206806b003d 0x7a014c4690652) (w 0xfe00180358096 0x38401080430031 0x1842fe85e1003e 0xb6c0d381b70382)) (q (w 0xca40148037017a 0x81c300803f0966 0xc00580170c0a 0xcc02d80088033) (w 0xc7c017817104ca 0x10340568041065a 0x28c022849f0076 0x54003801f00c6))))) (q (q (q (q (w 0x22f42ff8207075a 0xc00b86050032 0x160401240098016 0x162c128824b0056) (w 0xcb418f802f0d1e 0xec20680ad00d2 0x1142fc849f009e 0x7c00d80630146)) (q (w 0x2c1038009000e 0x22f42ff83ad002a 0x5c30280030032 0xd2004c003006a) (w 0xe001800908ca 0xaa004c47110c1 0x98c024400b891a 0x5e1988072802b))) (q (q (w 0xfe430388bd0bfd 0x5c302401987ee 0x59c1808011018a 0x16f4016817708a6) (w 0x21c079873d0026 0x17c1e2401185a2 0x4a00bc00308fe 0x5c303801d0032)) (q (w 0x8c2f081c10602 0x9a2009c0870006 0x3c10d834500ce 0x3e03b80030606) (w 0x1d04207803d0d69 0x12ec02a88688037 0x12e400a801b023e 0xe2005c4650016)))) (q (q (q (w 0x13d4248842d024a 0x3c2ff800b0c1a 0x6fc2f080070c12 0x181400880090382) (w 0xba400c80870026 0x3cc00280810912 0x2600e80170c0e 0x600480010009)) (q (w 0x28c1fd87b30159 0xc1948007003e 0x181c0008601010e 0x106c2198050800f) (w 0x3ac27f83c30ff2 0x1440583fb0062 0x3430182fd003e 0xc30380070c0a))) (q (w 0x202001c0010c02 0x400183ad004e 0x3a 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h44 h60 h64 h76 h81 h91 h92 h120 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u93 := (R u85 (R u81 Z1069 81) 85)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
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
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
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
  have good : Claims4 f s1876627 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1655 u92 92),(R u120 Z2679 120),(R u81 Z3996 81)⟩,⟨(R u15 Z530 15),(R u101 Z1937 101),(R u121 Z2981 121),(R u15 Z530 15)⟩,⟨Z943,(R u76 Z2262 76),Z3317,Z943⟩,⟨(R (R (R Z1335 u82 82) u89 89) u92 92),Z2414,Z3645,(R (R (R Z1335 u82 82) u89 89) u92 92)⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1761 u66 66) u97 97),Z2806,Z4033⟩,⟨Z678,Z2011,(R u57 Z3111 57),Z678⟩,⟨(R (R Z1041 u82 82) u92 92),Z2333,Z3385,(R (R Z1041 u82 82) u92 92)⟩,⟨(R u21 Z1464 21),Z2484,Z3746,(R u21 Z1464 21)⟩⟩,⟨⟨Z359,(R (R Z1814 u67 67) u97 97),(R u57 Z2918 57),Z4106⟩,⟨(R u15 Z735 15),Z2064,(R (R Z3181 u64 64) u190 190),(R u15 Z735 15)⟩,⟨(R u21 Z1140 21),Z2359,Z3495,(R u21 Z1140 21)⟩,⟨Z1519,(R (R Z2589 u82 82) u113 113),Z3825,Z1519⟩⟩,⟨⟨Z459,(R u37 Z1875 37),(R u121 Z2940 121),Z4167⟩,⟨(R u76 Z815 76),Z2166,Z3258,(R u76 Z815 76)⟩,⟨(R u120 Z1226 120),Z2382,Z3560,(R u120 Z1226 120)⟩,⟨(R u15 Z1573 15),(R (R Z2642 u83 83) u113 113),(R u81 Z3942 81),(R u15 Z1573 15)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1723,(R u120 Z2692 120),(R u81 Z4004 81)⟩,⟨(R (R u76 Z612 76) u92 92),(R u37 Z1959 37),(R u60 (R u57 Z3002 57) 60),(R (R u76 Z612 76) u92 92)⟩,⟨Z989,(R u37 Z2278 37),Z3322,Z989⟩,⟨(R (R Z1339 u82 82) u89 89),(R Z2434 u79 79),Z3663,(R (R Z1339 u82 82) u89 89)⟩⟩,⟨⟨(R Z162 u12 12),Z1770,(R (R Z2829 u53 53) u56 56),Z4041⟩,⟨Z689,(R Z2032 u56 56),(R u57 Z3124 57),Z689⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2341,Z3415,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1501,(R u57 Z2490 57),Z3765,Z1501⟩⟩,⟨⟨Z373,Z1822,(R u57 Z2923 57),Z4122⟩,⟨(R (R u15 Z748 15) u143 143),(R u57 Z2080 57),Z3205,(R (R u15 Z748 15) u143 143)⟩,⟨(R u21 Z1145 21),Z2367,Z3501,(R u21 Z1145 21)⟩,⟨Z1525,Z2594,Z3870,Z1525⟩⟩,⟨⟨Z476,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u60 (R u57 Z2949 57) 60),Z476⟩,⟨(R u76 Z821 76),Z2170,Z3262,(R u76 Z821 76)⟩,⟨(R u57 Z1254 57),Z2387,Z3601,(R u57 Z1254 57)⟩,⟨Z1606,Z2647,Z3949,Z1606⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1728,Z2771,Z4019⟩,⟨(R (R u76 Z616 76) u92 92),(R u37 Z1970 37),(R u121 Z3036 121),(R (R u76 Z616 76) u92 92)⟩,⟨Z1001,(R u37 Z2290 37),Z3328,Z1001⟩,⟨(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u92 92),Z2450,Z3670,(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u92 92)⟩⟩,⟨⟨(R u76 Z187 76),Z1782,(R u120 Z2840 120),Z4049⟩,⟨Z723,(R u120 Z2045 120),(R u121 Z3143 121),Z723⟩,⟨(R u21 Z1081 21),Z2345,Z3445,(R u21 Z1081 21)⟩,⟨Z1510,Z2548,Z3810,Z1510⟩⟩,⟨⟨(R Z379 u136 136),(R (R Z1844 u44 44) u164 164),(R u57 Z2927 57),Z4134⟩,⟨(R u15 Z785 15),Z2117,Z3210,(R u15 Z785 15)⟩,⟨Z1188,Z2371,Z3519,Z1188⟩,⟨Z1545,Z2613,(R u81 Z3899 81),Z1545⟩⟩,⟨⟨(R Z480 u12 12),(R u37 Z1908 37),(R u57 Z2953 57),(R Z480 u12 12)⟩,⟨Z897,(R (R Z2194 u44 44) u171 171),Z3294,Z897⟩,⟨Z1294,(R u15 Z2391 15),Z3613,Z1294⟩,⟨Z1620,(R u60 Z2655 60),Z3953,Z1620⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z1735 u33 33),(R u120 Z2790 120),Z4025⟩,⟨(R u15 Z622 15),(R u101 Z1986 101),(R u121 (R u91 Z3040 91) 121),(R u15 Z622 15)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z2311 101),Z3357,(R (R Z1015 u28 28) u148 148)⟩,⟨(R u21 Z1455 21),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3696,(R u21 Z1455 21)⟩⟩,⟨⟨(R u15 Z308 15),Z1797,(R u120 Z2909 120),Z4072⟩,⟨(R u15 Z730 15),(R u120 Z2054 120),Z3175,(R u15 Z730 15)⟩,⟨(R u21 Z1130 21),Z2351,Z3488,(R u21 Z1130 21)⟩,⟨Z1514,(R Z2562 u178 178),Z3820,Z1514⟩⟩,⟨⟨(R u1 Z414 1),Z1868,(R u121 Z2931 121),Z4146⟩,⟨Z793,(R (R Z2141 u44 44) u170 170),(R (R Z3233 u64 64) u191 191),Z793⟩,⟨Z1196,Z2375,Z3547,Z1196⟩,⟨(R u15 Z1561 15),(R Z2619 u179 179),Z3909,(R u15 Z1561 15)⟩⟩,⟨⟨(R u76 Z501 76),(R u37 Z1913 37),(R u121 Z2977 121),(R u76 Z501 76)⟩,⟨Z903,Z2221,(R u120 Z3304 120),Z903⟩,⟨(R (R Z1310 u28 28) u154 154),Z2399,Z3639,(R (R Z1310 u28 28) u154 154)⟩,⟨(R (R Z1630 u64 64) u160 160),(R u60 Z2667 60),(R u81 Z3982 81),(R (R Z1630 u64 64) u160 160)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R Z1657 u92 92),(R u120 Z2680 120),(R u81 Z3998 81)⟩,⟨(R u91 (R u76 Z548 76) 91),(R u101 Z1938 101),(R u121 Z2982 121),(R u91 (R u76 Z548 76) 91)⟩,⟨Z946,(R u76 Z2264 76),Z3318,Z946⟩,⟨(R (R (R Z1336 u82 82) u89 89) u92 92),Z2416,Z3649,(R (R (R Z1336 u82 82) u89 89) u92 92)⟩⟩,⟨⟨Z141,(R (R Z1762 u66 66) u97 97),Z2823,Z4035⟩,⟨Z683,Z2016,(R u57 Z3112 57),Z683⟩,⟨(R u21 Z1044 21),Z2335,Z3388,(R u21 Z1044 21)⟩,⟨(R u21 Z1467 21),Z2485,Z3747,(R u21 Z1467 21)⟩⟩,⟨⟨Z363,(R (R Z1817 u67 67) u97 97),(R u57 Z2919 57),Z4107⟩,⟨(R u15 Z736 15),(R u57 Z2067 57),(R (R Z3182 u64 64) u190 190),(R u15 Z736 15)⟩,⟨(R u21 Z1141 21),Z2361,Z3496,(R u21 Z1141 21)⟩,⟨Z1520,(R (R Z2590 u82 82) u113 113),Z3854,Z1520⟩⟩,⟨⟨Z465,(R u37 Z1879 37),(R u121 (R (R Z2945 u89 89) u113 113) 121),Z465⟩,⟨(R u76 Z816 76),Z2167,Z3259,(R u76 Z816 76)⟩,⟨(R u120 Z1228 120),Z2383,Z3561,(R u120 Z1228 120)⟩,⟨(R Z1575 u27 27),(R (R Z2643 u83 83) u113 113),Z3943,(R Z1575 u27 27)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1724,(R Z2697 u124 124),(R u81 Z4014 81)⟩,⟨(R u76 Z613 76),(R u37 Z1960 37),(R u57 Z3010 57),(R u76 Z613 76)⟩,⟨Z990,(R u37 Z2284 37),Z3323,Z990⟩,⟨(R (R u91 (R (R Z1388 u83 83) u89 89) 91) u92 92),Z2435,Z3665,(R (R u91 (R (R Z1388 u83 83) u89 89) 91) u92 92)⟩⟩,⟨⟨(R Z163 u12 12),Z1771,(R (R Z2830 u53 53) u56 56),Z4042⟩,⟨Z690,(R Z2034 u56 56),(R Z3129 u53 53),Z690⟩,⟨(R u21 Z1077 21),Z2342,Z3417,(R u21 Z1077 21)⟩,⟨Z1503,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3769,Z1503⟩⟩,⟨⟨(R Z375 u136 136),(R (R Z1839 u44 44) u164 164),(R u57 Z2924 57),Z4131⟩,⟨Z777,(R u121 Z2093 121),Z3206,Z777⟩,⟨(R Z1154 u151 151),Z2368,Z3505,(R Z1154 u151 151)⟩,⟨Z1538,Z2600,Z3871,Z1538⟩⟩,⟨⟨Z477,Z1905,(R u60 (R u57 Z2950 57) 60),Z477⟩,⟨(R u76 Z822 76),(R (R Z2191 u44 44) u171 171),Z3263,(R u76 Z822 76)⟩,⟨(R (R Z1256 u17 17) u27 27),Z2388,Z3602,(R (R Z1256 u17 17) u27 27)⟩,⟨Z1608,(R u60 Z2649 60),Z3950,Z1608⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1729,(R (R Z2774 u53 53) u56 56),Z4022⟩,⟨(R (R u76 Z617 76) u92 92),(R u37 Z1971 37),(R u121 Z3037 121),(R (R u76 Z617 76) u92 92)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z2296 37),Z3351,(R (R Z1011 u28 28) u148 148)⟩,⟨(R u91 (R (R Z1393 u83 83) u89 89) 91),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3689,(R u91 (R (R Z1393 u83 83) u89 89) 91)⟩⟩,⟨⟨(R Z272 u5 5),Z1785,(R u120 Z2888 120),Z4067⟩,⟨(R u15 Z725 15),Z2048,Z3158,(R u15 Z725 15)⟩,⟨(R u21 Z1083 21),Z2346,Z3449,(R u21 Z1083 21)⟩,⟨Z1511,Z2551,Z3811,Z1511⟩⟩,⟨⟨Z405,Z1845,(R u57 Z2928 57),Z4139⟩,⟨(R u15 Z786 15),Z2135,Z3211,(R u15 Z786 15)⟩,⟨Z1190,Z2372,Z3521,Z1190⟩,⟨Z1553,(R Z2615 u179 179),Z3900,Z1553⟩⟩,⟨⟨(R Z481 u12 12),(R u37 Z1910 37),(R u57 Z2954 57),(R Z481 u12 12)⟩,⟨Z898,(R (R Z2195 u44 44) u171 171),(R u120 Z3298 120),Z898⟩,⟨Z1296,(R u15 Z2392 15),Z3632,Z1296⟩,⟨(R (R Z1627 u28 28) u160 160),(R u60 Z2656 60),Z3954,(R (R Z1627 u28 28) u160 160)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1749,(R u120 Z2791 120),Z4026⟩,⟨(R u15 Z634 15),(R u101 Z1995 101),(R u121 (R u91 Z3041 91) 121),(R u15 Z634 15)⟩,⟨(R (R (R Z1037 u82 82) u83 83) u92 92),Z2329,Z3359,(R (R (R Z1037 u82 82) u83 83) u92 92)⟩,⟨(R u21 Z1456 21),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3742,(R u21 Z1456 21)⟩⟩,⟨⟨(R u15 Z317 15),Z1799,(R u120 Z2910 120),Z4077⟩,⟨(R u15 Z731 15),Z2055,Z3178,(R u15 Z731 15)⟩,⟨(R u21 Z1131 21),Z2353,Z3489,(R u21 Z1131 21)⟩,⟨Z1515,(R Z2563 u178 178),Z3821,Z1515⟩⟩,⟨⟨(R u1 Z415 1),Z1869,(R u121 Z2933 121),Z4147⟩,⟨Z797,(R (R Z2143 u44 44) u170 170),(R (R Z3234 u64 64) u191 191),Z797⟩,⟨Z1199,Z2376,Z3550,Z1199⟩,⟨Z1562,Z2625,Z3910,Z1562⟩⟩,⟨⟨Z504,(R u37 Z1914 37),(R u121 Z2978 121),Z504⟩,⟨(R Z906 u17 17),(R u76 Z2253 76),(R u120 Z3305 120),(R Z906 u17 17)⟩,⟨(R (R Z1311 u28 28) u154 154),(R u15 Z2400 15),Z3641,(R (R Z1311 u28 28) u154 154)⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),(R u120 Z2674 120),(R u81 Z3984 81),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z1658 u92 92),(R u120 Z2685 120),(R u81 Z4000 81)⟩,⟨(R u76 Z592 76),(R u101 Z1939 101),(R u60 (R u57 Z3000 57) 60),(R u76 Z592 76)⟩,⟨(R (R Z957 u17 17) u27 27),(R u76 Z2267 76),Z3319,(R (R Z957 u17 17) u27 27)⟩,⟨(R (R Z1337 u89 89) u92 92),Z2420,Z3651,(R (R Z1337 u89 89) u92 92)⟩⟩,⟨⟨Z151,(R (R Z1763 u66 66) u97 97),Z2824,Z4038⟩,⟨Z684,Z2022,(R u57 Z3117 57),Z684⟩,⟨(R u21 Z1046 21),Z2336,Z3390,(R u21 Z1046 21)⟩,⟨(R Z1470 u157 157),Z2486,Z3749,(R Z1470 u157 157)⟩⟩,⟨⟨Z364,Z1818,(R u57 Z2921 57),Z4112⟩,⟨(R u15 Z741 15),(R u57 Z2070 57),(R Z3183 u190 190),(R u15 Z741 15)⟩,⟨(R u21 Z1142 21),Z2362,Z3498,(R u21 Z1142 21)⟩,⟨Z1521,(R (R Z2591 u82 82) u113 113),Z3866,Z1521⟩⟩,⟨⟨Z466,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u60 (R u57 Z2947 57) 60),Z466⟩,⟨Z819,Z2168,Z3260,Z819⟩,⟨(R u57 Z1242 57),Z2385,Z3598,(R u57 Z1242 57)⟩,⟨(R u91 Z1586 91),(R (R Z2644 u83 83) u113 113),Z3944,(R u91 Z1586 91)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1726,Z2753,(R u81 Z4016 81)⟩,⟨(R (R u76 Z614 76) u92 92),(R u37 Z1961 37),(R u57 Z3011 57),(R (R u76 Z614 76) u92 92)⟩,⟨Z992,(R u37 Z2285 37),Z3325,Z992⟩,⟨(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u92 92),Z2437,Z3666,(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u92 92)⟩⟩,⟨⟨(R u76 Z184 76),Z1773,(R u120 Z2837 120),Z4043⟩,⟨(R Z692 u142 142),(R Z2035 u56 56),(R u121 Z3132 121),(R Z692 u142 142)⟩,⟨(R u21 Z1078 21),Z2343,Z3418,(R u21 Z1078 21)⟩,⟨Z1504,Z2541,Z3773,Z1504⟩⟩,⟨⟨(R Z376 u136 136),(R (R Z1842 u44 44) u164 164),(R u57 Z2925 57),Z4132⟩,⟨(R u15 Z780 15),(R u121 Z2096 121),Z3207,(R u15 Z780 15)⟩,⟨Z1182,Z2369,Z3506,Z1182⟩,⟨Z1539,Z2606,Z3872,Z1539⟩⟩,⟨⟨Z478,(R u37 Z1906 37),(R u57 Z2951 57),Z478⟩,⟨Z894,(R (R Z2192 u44 44) u171 171),(R u120 Z3292 120),Z894⟩,⟨Z1288,(R u15 Z2389 15),Z3604,Z1288⟩,⟨Z1609,Z2650,Z3951,Z1609⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z1732,(R (R Z2776 u53 53) u56 56),Z4023⟩,⟨(R u15 Z619 15),(R u37 Z1972 37),(R u121 (R u91 Z3038 91) 121),(R u15 Z619 15)⟩,⟨(R (R Z1013 u28 28) u148 148),(R Z2299 u173 173),Z3352,(R (R Z1013 u28 28) u148 148)⟩,⟨(R u21 Z1449 21),(R (R Z2457 u44 44) u176 176),Z3690,(R u21 Z1449 21)⟩⟩,⟨⟨Z288,(R Z1788 u33 33),(R u120 Z2906 120),Z4070⟩,⟨(R u15 Z728 15),(R u120 Z2051 120),Z3166,(R u15 Z728 15)⟩,⟨(R u21 Z1085 21),Z2347,Z3471,(R u21 Z1085 21)⟩,⟨Z1512,Z2553,Z3816,Z1512⟩⟩,⟨⟨(R u1 Z408 1),Z1865,(R (R u57 Z2929 57) u185 185),Z4140⟩,⟨(R u15 Z787 15),(R (R Z2138 u44 44) u170 170),Z3231,(R u15 Z787 15)⟩,⟨Z1193,Z2373,Z3524,Z1193⟩,⟨(R u15 Z1556 15),(R Z2616 u179 179),Z3901,(R u15 Z1556 15)⟩⟩,⟨⟨(R u76 Z497 76),(R u37 Z1911 37),(R u57 Z2955 57),(R u76 Z497 76)⟩,⟨Z899,Z2218,(R u120 Z3299 120),Z899⟩,⟨Z1305,Z2394,Z3635,Z1305⟩,⟨(R (R (R Z1628 u28 28) u64 64) u160 160),(R u60 Z2661 60),Z3959,(R (R (R Z1628 u28 28) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1752,(R u120 Z2793 120),Z4027⟩,⟨(R Z643 u5 5),(R u101 Z1996 101),Z3105,(R Z643 u5 5)⟩,⟨(R (R Z1038 u82 82) u83 83),Z2330,Z3375,(R (R Z1038 u82 82) u83 83)⟩,⟨(R u21 Z1458 21),Z2482,Z3743,(R u21 Z1458 21)⟩⟩,⟨⟨(R Z323 u5 5),Z1808,(R u57 Z2915 57),Z4078⟩,⟨(R u15 Z733 15),(R u120 Z2056 120),(R (R Z3179 u64 64) u190 190),(R u15 Z733 15)⟩,⟨(R u21 Z1132 21),Z2354,Z3491,(R u21 Z1132 21)⟩,⟨Z1516,(R Z2565 u178 178),Z3823,Z1516⟩⟩,⟨⟨(R u1 Z420 1),Z1870,(R u121 Z2935 121),Z4152⟩,⟨(R Z803 u12 12),Z2164,(R (R Z3235 u64 64) u191 191),(R Z803 u12 12)⟩,⟨(R Z1205 u56 56),Z2378,Z3551,(R Z1205 u56 56)⟩,⟨(R u15 Z1563 15),Z2626,Z3916,(R u15 Z1563 15)⟩⟩,⟨⟨Z512,(R u101 Z1932 101),(R u121 Z2979 121),Z512⟩,⟨(R Z908 u17 17),(R u76 Z2256 76),Z3306,(R Z908 u17 17)⟩,⟨(R (R Z1312 u28 28) u154 154),(R u15 Z2401 15),Z3642,(R (R Z1312 u28 28) u154 154)⟩,⟨(R (R (R Z1632 u28 28) u64 64) u160 160),Z2676,(R u81 Z3988 81),(R (R (R Z1632 u28 28) u64 64) u160 160)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1712,(R u120 Z2686 120),(R u81 Z4002 81)⟩,⟨(R u76 Z595 76),Z1958,(R u60 (R u57 Z3001 57) 60),(R u76 Z595 76)⟩,⟨(R (R Z962 u17 17) u27 27),(R Z2270 u124 124),Z3321,(R (R Z962 u17 17) u27 27)⟩,⟨(R (R (R Z1338 u82 82) u89 89) u92 92),(R Z2430 u79 79),Z3661,(R (R (R Z1338 u82 82) u89 89) u92 92)⟩⟩,⟨⟨Z160,Z1765,(R (R Z2827 u53 53) u56 56),Z4039⟩,⟨Z687,Z2029,(R u57 Z3118 57),Z687⟩,⟨(R u21 Z1050 21),Z2340,Z3412,(R u21 Z1050 21)⟩,⟨Z1500,Z2487,Z3756,Z1500⟩⟩,⟨⟨Z370,Z1819,(R u57 Z2922 57),Z4113⟩,⟨(R (R u15 Z745 15) u143 143),(R u57 Z2076 57),(R (R Z3184 u64 64) u190 190),(R (R u15 Z745 15) u143 143)⟩,⟨(R u21 Z1144 21),Z2366,Z3500,(R u21 Z1144 21)⟩,⟨Z1524,(R (R Z2592 u82 82) u113 113),Z3868,Z1524⟩⟩,⟨⟨Z469,(R u101 Z1891 101),(R u60 (R u57 Z2948 57) 60),Z469⟩,⟨(R u76 Z820 76),Z2169,Z3261,(R u76 Z820 76)⟩,⟨(R u57 Z1245 57),(R u15 Z2386 15),Z3599,(R u57 Z1245 57)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u93 93),(R (R Z2646 u83 83) u113 113),Z3946,(R (R (R Z1603 u79 79) u87 87) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1727,Z2770,Z4017⟩,⟨(R (R u76 Z615 76) u92 92),(R u37 Z1969 37),(R u57 Z3013 57),(R (R u76 Z615 76) u92 92)⟩,⟨Z995,(R u37 Z2287 37),Z3327,Z995⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u92 92),Z2439,Z3668,(R (R u91 (R Z1390 u89 89) 91) u92 92)⟩⟩,⟨⟨(R u76 Z185 76),Z1774,(R u120 Z2838 120),Z4048⟩,⟨Z718,Z2042,(R u121 Z3137 121),Z718⟩,⟨(R u21 Z1080 21),Z2344,Z3420,(R u21 Z1080 21)⟩,⟨Z1507,Z2547,Z3774,Z1507⟩⟩,⟨⟨(R Z377 u136 136),(R (R Z1843 u44 44) u164 164),(R u57 Z2926 57),Z4133⟩,⟨(R u15 Z781 15),(R u121 Z2102 121),Z3208,(R u15 Z781 15)⟩,⟨Z1187,Z2370,Z3517,Z1187⟩,⟨Z1542,Z2610,Z3896,Z1542⟩⟩,⟨⟨Z479,(R u37 Z1907 37),(R u57 Z2952 57),Z479⟩,⟨Z896,(R (R Z2193 u44 44) u171 171),Z3293,Z896⟩,⟨Z1293,Z2390,Z3609,Z1293⟩,⟨Z1614,Z2651,Z3952,Z1614⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z1734 u33 33),(R (R Z2777 u53 53) u56 56),Z4024⟩,⟨(R u15 Z621 15),(R u101 Z1985 101),(R u121 Z3039 121),(R u15 Z621 15)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z2304 101),Z3353,(R (R Z1014 u28 28) u148 148)⟩,⟨(R u21 Z1452 21),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3694,(R u21 Z1452 21)⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),(R Z1791 u33 33),(R u120 Z2908 120),Z4071⟩,⟨(R u15 Z729 15),Z2052,Z3168,(R u15 Z729 15)⟩,⟨(R Z1102 u150 150),Z2348,Z3475,(R Z1102 u150 150)⟩,⟨Z1513,Z2560,Z3817,Z1513⟩⟩,⟨⟨(R u1 Z411 1),Z1867,(R u121 Z2930 121),Z4141⟩,⟨Z791,(R (R Z2140 u44 44) u170 170),(R (R Z3232 u64 64) u191 191),Z791⟩,⟨Z1194,Z2374,Z3525,Z1194⟩,⟨Z1557,(R Z2618 u179 179),Z3906,Z1557⟩⟩,⟨⟨(R u76 Z498 76),(R u37 Z1912 37),(R u57 Z2956 57),(R u76 Z498 76)⟩,⟨Z901,Z2219,Z3300,Z901⟩,⟨(R (R Z1309 u28 28) u154 154),(R u15 Z2395 15),Z3637,(R (R Z1309 u28 28) u154 154)⟩,⟨(R (R (R Z1629 u28 28) u64 64) u160 160),(R u60 Z2662 60),Z3960,(R (R (R Z1629 u28 28) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1760 u66 66) u97 97),(R (R Z2804 u86 86) u117 117),Z4032⟩,⟨Z677,(R u101 Z1998 101),(R u57 Z3106 57),Z677⟩,⟨(R (R (R Z1039 u82 82) u83 83) u92 92),Z2332,Z3380,(R (R (R Z1039 u82 82) u83 83) u92 92)⟩,⟨(R u21 Z1462 21),Z2483,Z3745,(R u21 Z1462 21)⟩⟩,⟨⟨Z354,(R (R Z1813 u67 67) u97 97),(R u57 Z2917 57),Z4105⟩,⟨(R u15 Z734 15),(R u120 Z2057 120),(R (R Z3180 u64 64) u190 190),(R u15 Z734 15)⟩,⟨(R u21 Z1133 21),Z2356,Z3493,(R u21 Z1133 21)⟩,⟨Z1518,(R Z2567 u178 178),Z3824,Z1518⟩⟩,⟨⟨(R Z429 u137 137),(R u37 Z1873 37),(R u121 Z2937 121),Z4153⟩,⟨(R u76 Z814 76),Z2165,(R (R Z3236 u64 64) u191 191),(R u76 Z814 76)⟩,⟨(R Z1206 u56 56),Z2381,Z3557,(R Z1206 u56 56)⟩,⟨(R u15 Z1569 15),(R Z2641 u113 113),Z3917,(R u15 Z1569 15)⟩⟩,⟨⟨(R u15 Z525 15),(R u101 Z1936 101),(R u121 Z2980 121),(R u15 Z525 15)⟩,⟨Z942,Z2260,(R u120 Z3310 120),Z942⟩,⟨(R (R Z1314 u28 28) u154 154),Z2411,Z3644,(R (R Z1314 u28 28) u154 154)⟩,⟨(R Z1653 u92 92),Z2677,(R u81 Z3994 81),(R Z1653 u92 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
