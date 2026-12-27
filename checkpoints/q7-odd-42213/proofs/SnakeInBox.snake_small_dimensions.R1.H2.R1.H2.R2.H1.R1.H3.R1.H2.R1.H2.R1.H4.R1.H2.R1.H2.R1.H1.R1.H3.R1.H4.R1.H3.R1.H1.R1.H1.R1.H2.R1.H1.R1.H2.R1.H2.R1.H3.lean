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
private def s2506352 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16107044916) (lf 155653) (lf 155653)) (lf 102266796662946) (lf 6510338081) (lf 1157564759124410592)) (node (node (lf 12282224791) (lf 139653010145376) (lf 12282224791) (lf 12282224791)) (lf 21475344416) (lf 66527500738633) (lf 3547567)) (node (lf 1368227) (lf 15906480269) (lf 132507192058063) (lf 3539321)) (node (lf 1925293) (lf 6241869907) (lf 8523800631) (lf 123155906297886))) (node (node (node (lf 11208302727) (lf 139650191573046) (lf 11208302727) (lf 11208302727)) (lf 828762948696850582) (lf 1153045214430625952) (lf 3522823)) (node (node (lf 12416458889) (lf 16643981419) (lf 12416458889) (lf 12416458889)) (lf 11953832472922519257092) (lf 136905372803241) (lf 3277139)) (node (lf 30239724216359) (lf 16040845519) (lf 13577312605488510992432) (lf 3539327)) (node (lf 11611185293) (lf 68725987057741) (lf 8523833435) (lf 1335363))) (node (node (node (lf 1155085) (lf 16643981379) (lf 1155085) (lf 1155085)) (lf 12685099180) (lf 1062975421309026468) (lf 3408169)) (node (lf 1279072873654468620) (lf 44535120453701) (lf 62129722662989) (lf 3375461)) (node (lf 127005338427527) (lf 123709085556881) (lf 9445818463007429755056) (lf 131951059927056)) (node (lf 16040583343) (lf 69825498701911) (lf 1153060609606910172) (lf 16107462768))) (node (node (node (lf 82209907429036952849072136) (lf 123159664394326) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 34638307647519) (lf 1071984270166769830) (lf 3522869)) (node (lf 2214846481) (lf 1925327) (lf 139104127590573) (lf 3285391)) (node (lf 128104984289447) (lf 6376054855) (lf 1859795) (lf 15435874332)) (node (lf 132503030849705) (lf 123710025162911) (lf 1153061709118554334) (lf 11275165736)))) (node (node (node (node (lf 1597575) (lf 12214362166) (lf 1597575) (lf 1597575)) (lf 1387172460461703204) (lf 123710025212113) (lf 3162371)) (node (node (lf 14429905047) (lf 131956697071716) (lf 14429905047) (lf 14429905047)) (lf 1597507) (lf 66528037642281) (lf 3293511)) (node (lf 29140078370853) (lf 6376005711) (lf 132507191861423) (lf 3391869)) (node (lf 1532067) (lf 104576584825608357357961242) (lf 2039929) (lf 15771877406))) (node (node (node (lf 11208417415) (lf 14362894422) (lf 11208417415) (lf 11208417415)) (lf 136901614297257) (lf 1876069) (lf 3277079)) (node (node (lf 32437673631771) (lf 17046683755) (lf 32437673631771) (lf 32437673631771)) (lf 56630151028807) (lf 1117024664621465768) (lf 3539287)) (node (lf 56627600613383) (lf 53331750412361) (lf 132507192107241) (lf 10939924496)) (node (lf 15906218125) (lf 12839366271999406604316) (lf 16980599003) (lf 14362001443))) (node (node (node (lf 9887797121270329483268) (lf 17046683715) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4228341815) (lf 108203214782563847118798918) (lf 3162411)) (node (lf 52229017165847) (lf 44535120453641) (lf 68726792429645) (lf 3539301)) (node (lf 8486285992611741450374) (lf 1080978823360118928) (lf 958515) (lf 10603446300)) (node (lf 62125695688745) (lf 69825498701855) (lf 1153060608667254972) (lf 16912769148))) (node (node (node (lf 7674638247921714299016) (lf 15772336214) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 105015911309471) (lf 66527500755045) (lf 3473719)) (node (lf 6509830161) (lf 1679437) (lf 9298240007368015970476) (lf 3457393)) (node (lf 6789194545579406164104) (lf 122609976533143) (lf 8389599349) (lf 16643981340)) (node (lf 132503030833297) (lf 140202699612375) (lf 1148555359906676926) (lf 138549740404776)))) (node (node (node (node (lf 4630585349) (lf 123157516910646) (lf 4630585349) (lf 4630585349)) (lf 11437260579116744491030) (lf 141302345490593) (lf 3293443)) (node (node (lf 118209782145159) (lf 15435915366) (lf 118209782145159) (lf 118209782145159)) (lf 811075) (lf 136904835916005) (lf 3490121)) (node (lf 55528894341157) (lf 100949364644900102929432590) (lf 140203773255855) (lf 3506557)) (node (lf 3288703013) (lf 16846151899) (lf 140754200363192) (lf 139648580960286))) (node (node (node (lf 1122313) (lf 15302418532) (lf 1122313) (lf 1122313)) (lf 8254873627) (lf 107598678058756990325784612) (lf 3522845)) (node (node (lf 120409073901723) (lf 139654083887216) (lf 120409073901723) (lf 120409073901723)) (lf 98530627489893313900199942) (lf 876643) (lf 3211615)) (node (lf 88859811084653856798556166) (lf 62128917192781) (lf 132507057856721) (lf 9664225296)) (node (lf 4228243495) (lf 15101305037) (lf 9372081034554964132026) (lf 15301640227))) (node (node (node (lf 17043571204103) (lf 15301640264) (lf 17043571204103) (lf 17043571204103)) (lf 4228309023) (lf 108203214782563847118569510) (lf 3309867)) (node (lf 7010483411371519295630) (lf 5436416009) (lf 110016824868412175078228012) (lf 3457383)) (node (lf 26940786647049) (lf 12470404365078690807826) (lf 1007667) (lf 426012)) (node (lf 62125695672361) (lf 69825364418591) (lf 14093884496544902398014) (lf 100066832859176))) (node (node (node (lf 10109185075051814371347) (lf 139652339056726) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 140200551833775) (lf 62129454243913) (lf 3522875)) (node (lf 15100813457) (lf 7315496973) (lf 62129856897103) (lf 3391859)) (node (lf 8560118009301034123400) (lf 122060220711062) (lf 8389566517) (lf 10940039198)) (node (lf 1080961229026328720) (lf 122609976598687) (lf 141304358969585) (lf 1597492)))) (node (node (node (node (lf 4765048839) (lf 15772074038) (lf 4765048839) (lf 4765048839)) (lf 11437512784544503480342) (lf 1013431976714698912) (lf 3449251)) (node (node (lf 12416458903) (lf 138553901154406) (lf 12416458903) (lf 12416458903)) (lf 1859779) (lf 136904835915945) (lf 3244363)) (node (lf 94569275629730) (lf 14027448463) (lf 1974385) (lf 3408255)) (node (lf 11879686309) (lf 1810525) (lf 2056315) (lf 1335348))) (node (node (node (lf 9731907719) (lf 1597547) (lf 9731907719) (lf 9731907719)) (lf 12685107355) (lf 130307497435301) (lf 3211559)) (node (lf 119859250970779) (lf 1035945575865442498) (lf 1925347) (lf 3473761)) (node (lf 100616656707719) (lf 62128917192721) (lf 9445818464107210014896) (lf 123154966773776)) (node (lf 12819243183) (lf 1135030266232520908) (lf 1711436586065756252) (lf 1925155))) (node (node (node (lf 113810124955783) (lf 16107044936) (lf 113810124955783) (lf 113810124955783)) (lf 8523341855) (lf 131407143297191) (lf 3391797)) (node (lf 8191210140077751713934) (lf 1679555) (lf 139104396091597) (lf 3260781)) (node (lf 10920940892388331913224) (lf 1728709) (lf 111830139851395718072385586) (lf 589852)) (node (lf 7583703081) (lf 140202833862875) (lf 141304358887647) (lf 117659019165736))) (node (node (node (lf 47832447049751) (lf 15772418144) (lf 47832447049751) (lf 47832447049751)) (lf 1144019321196298414) (lf 57731273269289) (lf 3440961)) (node (lf 319523) (lf 14832738501) (lf 69826438291535) (lf 3408249)) (node (lf 10994736881380318609442) (lf 8120885321) (lf 8121147479) (lf 10603749406)) (node (lf 3557187603) (lf 9371954918371161129118) (lf 141304224751841) (lf 15301640244))))) (node (node (node (node (node (lf 286739) (lf 16643981364) (lf 286739) (lf 286739)) (lf 169328347856932) (lf 6510321697) (lf 1157564759124345056)) (node (node (lf 14429708439) (lf 126459138850916) (lf 14429708439) (lf 14429708439)) (lf 175926021586976) (lf 66527500738601) (lf 3178821)) (node (lf 1466531) (lf 8707854109071898083468) (lf 132507192058031) (lf 3187075)) (node (lf 1433763) (lf 8255152219) (lf 7986798679) (lf 125354929586206))) (node (node (node (lf 13355786375) (lf 589891) (lf 13355786375) (lf 13355786375)) (lf 855785096552431766) (lf 6913040483) (lf 3293453)) (node (node (lf 101165808402568) (lf 16644923512) (lf 101165808402568) (lf 101165808402568)) (lf 15369609413) (lf 1117024664621465828) (lf 3424599)) (node (lf 56628003282983) (lf 16040714383) (lf 13577312605488510795824) (lf 9663905808)) (node (lf 15906218149) (lf 53332555702301) (lf 8523833403) (lf 1597603))) (node (node (node (lf 24740957921293) (lf 16644595832) (lf 24740957921293) (lf 24740957921293)) (lf 16912982202) (lf 1062977070777794724) (lf 3424553)) (node (lf 1279072873855819788) (lf 4899528773) (lf 62129722662957) (lf 3391845)) (node (lf 127005875298439) (lf 132505178579089) (lf 974965) (lf 136349106503696)) (node (lf 16040452239) (lf 53332690001951) (lf 1153060609606910140) (lf 16643981347))) (node (node (node (lf 82209907429036952849055752) (lf 125358687682646) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 69823216672815) (lf 1071983720075411622) (lf 3359031)) (node (lf 6509830175) (lf 1794243) (lf 130307497500845) (lf 3342703)) (node (lf 101716705222821) (lf 6376054807) (lf 1859763) (lf 876572)) (node (lf 132503030849681) (lf 140202833862863) (lf 1153061709118554302) (lf 15771959336)))) (node (node (node (node (lf 13020446854) (lf 13087719478) (lf 13020446854) (lf 13020446854)) (lf 1387172460461703204) (lf 141302345490653) (lf 3187075)) (node (node (lf 100615985488007) (lf 136354743648356) (lf 100615985488007) (lf 100615985488007)) (lf 565315) (lf 62129453998121) (lf 3375433)) (node (lf 29139809902597) (lf 7449747535) (lf 140203773452495) (lf 3416479)) (node (lf 1925307) (lf 14967087323) (lf 1693419988264583272) (lf 131951999451166))) (node (node (node (lf 13355901063) (lf 15033172035) (lf 13355901063) (lf 13355901063)) (lf 16711622839) (lf 59930430971941) (lf 3293467)) (node (node (lf 50029859676187) (lf 17047576702) (lf 50029859676187) (lf 50029859676187)) (lf 56630687899719) (lf 1925227) (lf 3359067)) (node (lf 56628540203047) (lf 62127843434569) (lf 141303419363565) (lf 92368640737296)) (node (lf 3288719399) (lf 15101305051) (lf 16980598971) (lf 14362632278))) (node (node (node (lf 112711552868493) (lf 17047249022) (lf 112711552868493) (lf 112711552868493)) (lf 4228341791) (lf 108203214782563847118798886) (lf 3195179)) (node (lf 52229017165839) (lf 4899528713) (lf 68726792429613) (lf 3359079)) (node (lf 8486322024707295297670) (lf 6107619411) (lf 1007735) (lf 286748)) (node (lf 3288719377) (lf 69825364451415) (lf 2089087) (lf 17046683683))) (node (node (node (lf 7674638256168252850312) (lf 131955757547606) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 140200551866551) (lf 57731273498697) (lf 3506487)) (node (lf 10805829777) (lf 7315529805) (lf 9298226494919463764140) (lf 3482023)) (node (lf 8560118009301034123428) (lf 122060220809414) (lf 8121131109) (lf 16912449564)) (node (lf 132503030800529) (lf 122610245099679) (lf 141304359002361) (lf 139649252048936)))) (node (node (node (node (lf 1105927) (lf 125356540198966) (lf 1105927) (lf 1105927)) (lf 11437512784544503578662) (lf 141302345474209) (lf 3326211)) (node (node (lf 1319063) (lf 15772467302) (lf 1319063) (lf 1319063)) (lf 1614019) (lf 128108608659625) (lf 3539273)) (node (lf 55528894275589) (lf 14027448519) (lf 8855513644349823500462) (lf 3539325)) (node (lf 7315267629) (lf 14967070875) (lf 17181909176) (lf 11274616867))) (node (node (node (lf 40133315338245) (lf 15435874371) (lf 40133315338245) (lf 40133315338245)) (lf 11585104751532957909018) (lf 128108474425541) (lf 3227941)) (node (node (lf 12483543195) (lf 138555109113976) (lf 12483543195) (lf 12483543195)) (lf 127008023109831) (lf 1007723) (lf 3318163)) (node (lf 88859811120685952352403462) (lf 62128917192777) (lf 141303419314385) (lf 13087408144)) (node (lf 7449468967) (lf 16980386013) (lf 2072701) (lf 15302156388))) (node (node (node (lf 25840603766799) (lf 15435874376) (lf 25840603766799) (lf 25840603766799)) (lf 8523341879) (lf 108203214782563297027211302) (lf 3326251)) (node (lf 8191075032088930599054) (lf 99135754491495030974873608) (lf 139104396091621) (lf 3506535)) (node (lf 10920940892388331929636) (lf 1761491) (lf 811091) (lf 12214255644)) (node (lf 3288702993) (lf 69825364353055) (lf 14093884496544365527102) (lf 11274838056))) (node (node (node (lf 1237015) (lf 125359358771296) (lf 1237015) (lf 1237015)) (lf 140200551833759) (lf 62129454243881) (lf 3277119)) (node (lf 123156108132496) (lf 14027432133) (lf 62129856897071) (lf 3539315)) (node (lf 8560118009301034107016) (lf 999917328870719638) (lf 7852564533) (lf 92369580261406)) (node (lf 1466419) (lf 140202699579551) (lf 141304358969569) (lf 589876)))) (node (node (node (node (lf 79187223900077411688054791) (lf 131953610063926) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 93696104730988573316399126) (lf 1153045214564941984) (lf 3514795)) (node (node (lf 1319049) (lf 139653412798566) (lf 1319049) (lf 1319049)) (lf 1613893) (lf 136905372803301) (lf 3293515)) (node (lf 125355601207458) (lf 14966972615) (lf 62129856946225) (lf 3441023)) (node (lf 12685025453) (lf 68725987057755) (lf 8523849851) (lf 12214255651))) (node (node (node (lf 92918464454791) (lf 1925315) (lf 92918464454791) (lf 92918464454791)) (lf 12819325083) (lf 1062977070778040516) (lf 3227943)) (node (lf 51129505521691) (lf 963883583311200390) (lf 2056427) (lf 3490145)) (node (lf 127005875314855) (lf 132506252353743) (lf 8892402629997261095088) (lf 125353990062096)) (node (lf 12819226791) (lf 1826911) (lf 1711436586065690716) (lf 1335403))) (node (node (node (lf 783713206245908614) (lf 16643981384) (lf 783713206245908614) (lf 783713206245908614)) (lf 34638576148511) (lf 1071984270166999238) (lf 3424565)) (node (lf 1318945) (lf 1794253) (lf 139104396091565) (lf 3309933)) (node (lf 128104447402149) (lf 1810629) (lf 2056419) (lf 14362001436)) (node (lf 62125695639569) (lf 123710025195679) (lf 141304358887615) (lf 123156577386536))) (node (node (node (lf 47832446984199) (lf 131956428636256) (lf 47832446984199) (lf 47832446984199)) (lf 1144019321196232862) (lf 66528037642341) (lf 3473729)) (node (lf 417827) (lf 15906480325) (lf 69826438291503) (lf 3424633)) (node (lf 1433773) (lf 8120967241) (lf 8121147447) (lf 13087522846)) (node (lf 3959873587) (lf 9371950412022486253726) (lf 141304224686305) (lf 15435874356))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16912449588) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1387172460461703204) (lf 6510223393) (lf 1157564758855909600)) (node (node (lf 12282159239) (lf 15301697636) (lf 12282159239) (lf 12282159239)) (lf 175926021586976) (lf 57731139051561) (lf 3227973)) (node (lf 1859747) (lf 1695823) (lf 140203907735759) (lf 3219847)) (node (lf 1532079) (lf 6376087579) (lf 7986798647) (lf 126454441230366))) (node (node (node (lf 11208351879) (lf 1597512) (lf 11208351879) (lf 11208351879)) (lf 855784546461073558) (lf 15504023779) (lf 3457297)) (node (node (lf 1269787) (lf 16912449643) (lf 1269787) (lf 1269787)) (lf 125358017388738) (lf 1080992019110461608) (lf 3473751)) (node (lf 30239321546759) (lf 8781650092566125265038) (lf 13577312605488242360368) (lf 86871082516496)) (node (lf 12684992653) (lf 68725987057693) (lf 8255135803) (lf 589859))) (node (node (node (lf 42333143965709) (lf 16912449603) (lf 42333143965709) (lf 42333143965709)) (lf 16912982188) (lf 1892455) (lf 3457321)) (node (lf 1302559) (lf 40136939708425) (lf 68727060930637) (lf 3424613)) (node (lf 6715398561535624495238) (lf 132506252353681) (lf 1007733) (lf 138548129792016)) (node (lf 1450033) (lf 69825498701903) (lf 1153060609606779068) (lf 16644333688))) (node (node (node (lf 6493974569610265067656) (lf 126458199326806) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 69823216672799) (lf 1908841) (lf 3408183)) (node (lf 2214830097) (lf 1925339) (lf 139104127393965) (lf 3375473)) (node (lf 128105521225897) (lf 5839052823) (lf 1728691) (lf 1925148)) (node (lf 97318390276241) (lf 123710025097375) (lf 1153061709118423230) (lf 131952670539816)))) (node (node (node (node (lf 872488965) (lf 12214403126) (lf 872488965) (lf 872488965)) (lf 169332575739940) (lf 141302345490641) (lf 3227907)) (node (node (lf 118208171532423) (lf 138553766936676) (lf 118208171532423) (lf 118208171532423)) (lf 581699) (lf 66527500509225) (lf 3408201)) (node (lf 55528894308389) (lf 7449731143) (lf 140203773452463) (lf 3441021)) (node (lf 1053944579064430754) (lf 16846135515) (lf 141303956185273) (lf 136350046027806))) (node (node (node (lf 13356032135) (lf 15033983072) (lf 13356032135) (lf 13356032135)) (lf 16711622825) (lf 107598678076773038304280644) (lf 3391773)) (node (node (lf 32437539397651) (lf 136355548954736) (lf 32437539397651) (lf 32437539397651)) (lf 56629748359175) (lf 893035) (lf 3539291)) (node (lf 56628540137479) (lf 62128917192783) (lf 132507192107217) (lf 9664102416)) (node (lf 4228259887) (lf 139103322218715) (lf 17114816731) (lf 15033172003))) (node (node (node (lf 11543904397) (lf 14362001480) (lf 11543904397) (lf 11543904397)) (lf 8523341883) (lf 108202919607636519910162470) (lf 3244331)) (node (lf 105014166282395) (lf 44535120437257) (lf 110016382146554406048989228) (lf 3408231)) (node (lf 1384489) (lf 5839151123) (lf 974899) (lf 1335324)) (node (lf 7583703087) (lf 69825364451359) (lf 14093884496544902529118) (lf 17046986878))) (node (node (node (lf 1812127763) (lf 136353804124246) (lf 1812127763) (lf 1812127763)) (lf 140200551866527) (lf 57731273498665) (lf 3522871)) (node (lf 15100813471) (lf 7315497029) (lf 1957999) (lf 3539313)) (node (lf 8560081976655523119240) (lf 122060220809366) (lf 8121131061) (lf 17046683676)) (node (lf 797232803100295312) (lf 140202699612319) (lf 141304359002353) (lf 12214255668)))) (node (node (node (node (lf 1543577607) (lf 126456051843126) (lf 1543577607) (lf 1543577607)) (lf 11437512784544503578646) (lf 141302345375905) (lf 3350935)) (node (node (lf 1515671) (lf 131956831289446) (lf 1515671) (lf 1515671)) (lf 1630403) (lf 136905372803303) (lf 3162443)) (node (lf 88255274378863047984037892) (lf 14966989007) (lf 9372026984762365821102) (lf 3359103)) (node (lf 7315234853) (lf 16846119067) (lf 16712007864) (lf 11275624488))) (node (node (node (lf 40134925950981) (lf 15436636262) (lf 40134925950981) (lf 40134925950981)) (lf 12819341499) (lf 130307766132933) (lf 3309861)) (node (node (lf 14631026843) (lf 139654620758136) (lf 14631026843) (lf 14631026843)) (lf 118211393151111) (lf 1941739) (lf 3375457)) (node (lf 100617059377319) (lf 53331750363153) (lf 141303419314353) (lf 9664266256)) (node (lf 7449600047) (lf 139103322218701) (lf 14020088513050675347548) (lf 15435874339))) (node (node (node (lf 87420906365063) (lf 876616) (lf 87420906365063) (lf 87420906365063)) (lf 4228243487) (lf 131407277777095) (lf 3457325)) (node (lf 8191210140627843104918) (lf 12175328519692063703106) (lf 132507057823949) (lf 3539303)) (node (lf 10920940888539839889416) (lf 1794259) (lf 811059) (lf 548892)) (node (lf 7583703085) (lf 105784551419033653416149022) (lf 14093884494345342271550) (lf 13087604776))) (node (node (node (lf 47830836371475) (lf 126458870415456) (lf 47830836371475) (lf 47830836371475)) (lf 140200551768223) (lf 66527500755017) (lf 3375425)) (node (lf 1335331) (lf 14832771277) (lf 69826572574799) (lf 3252619)) (node (lf 385069) (lf 6510272585) (lf 8523817079) (lf 10603626526)) (node (lf 3691421747) (lf 140202699514015) (lf 141304358904033) (lf 14362001460)))) (node (node (node (node (lf 9597689991) (lf 136351656640566) (lf 9597689991) (lf 9597689991)) (lf 855785096552530086) (lf 9445746397716005126304) (lf 3547567)) (node (node (lf 1515681) (lf 16107044971) (lf 1515681) (lf 1515681)) (lf 55530505183301) (lf 132506789388457) (lf 3342667)) (node (lf 125355869642914) (lf 16040714439) (lf 62129856913457) (lf 3473791)) (node (lf 15906250925) (lf 53332555816989) (lf 8389615707) (lf 12215148598))) (node (node (node (lf 11342520455) (lf 16107044931) (lf 11342520455) (lf 11342520455)) (lf 12550824091) (lf 1062977070778040484) (lf 3309863)) (node (lf 51129505521677) (lf 1035941177349128326) (lf 1941613) (lf 3514795)) (node (lf 127004935774343) (lf 123709085573265) (lf 9445818464107209818288) (lf 126453501706256)) (node (lf 11745419407) (lf 69825498701915) (lf 1711436585663037532) (lf 1925283))) (node (node (node (lf 1187857) (lf 16912449608) (lf 1187857) (lf 1187857)) (lf 69823216705591) (lf 1071984270166999206) (lf 3473717)) (node (lf 18144022470673) (lf 1695939) (lf 132507057627309) (lf 3342701)) (node (lf 101716705222823) (lf 14765670596) (lf 2056403) (lf 15033171996)) (node (lf 7583703057) (lf 123710025162959) (lf 141304358756543) (lf 125355600674856))) (node (node (node (lf 10256777031044682629126) (lf 136354475212896) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 175926021586976) (lf 62129454227529) (lf 3506497)) (node (lf 811043) (lf 13758931085) (lf 110620845065368920025317422) (lf 3449251)) (node (lf 1417379) (lf 1794139) (lf 8523800679) (lf 10603790366)) (node (lf 3691405331) (lf 1843297) (lf 141303956250849) (lf 876596))))) (node (node (node (node (node (lf 1335431) (lf 17046683700) (lf 1335431) (lf 1335431)) (lf 169332575739954) (lf 12986944728738600452128) (lf 1157563659344281824)) (node (node (lf 14429642887) (lf 15772450916) (lf 14429642887) (lf 14429642887)) (lf 21475229728) (lf 66528037642313) (lf 3293509)) (node (lf 1351717) (lf 5436465223) (lf 140203907735727) (lf 3375485)) (node (lf 1925295) (lf 8255135771) (lf 7986667575) (lf 10604077086))) (node (node (node (lf 13355835527) (lf 14362001475) (lf 13355835527) (lf 13355835527)) (lf 12416639145) (lf 8634112179769926238370) (lf 3490067)) (node (node (lf 17044376608787) (lf 16913358972) (lf 17044376608787) (lf 17044376608787)) (lf 1630279) (lf 1117020816129425576) (lf 3490135)) (node (lf 56628540153895) (lf 1712209) (lf 13577312604388730732592) (lf 9663963152)) (node (lf 15906349229) (lf 68725718491165) (lf 17114833147) (lf 1335368))) (node (node (node (lf 24740957888517) (lf 16913031292) (lf 24740957888517) (lf 24740957888517)) (lf 1564735) (lf 61029942616103) (lf 3522857)) (node (lf 52229017165851) (lf 5436416071) (lf 68727060930605) (lf 3457381)) (node (lf 8486322024707362447522) (lf 1080987069898670284) (lf 958563) (lf 139647641436176)) (node (lf 3288719401) (lf 53332689936415) (lf 1139548160517701820) (lf 16912449571))) (node (node (node (lf 7674566190327676371080) (lf 14362173526) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 96114251522628260181950494) (lf 62129454243941) (lf 3424567)) (node (lf 6509830173) (lf 1053962173398220994) (lf 8855504637150434525356) (lf 3408241)) (node (lf 128104984289417) (lf 103367511432038389123694614) (lf 137454121795762) (lf 16107044892)) (node (lf 132503030833321) (lf 140202833862815) (lf 1153061708313116862) (lf 136350717116456)))) (node (node (node (node (lf 2483101701) (lf 117659958689846) (lf 2483101701) (lf 2483101701)) (lf 1499191) (lf 123710025113761) (lf 3260675)) (node (node (lf 118209782210711) (lf 139653278580836) (lf 118209782210711) (lf 118209782210711)) (lf 680003) (lf 132506789404901) (lf 3424585)) (node (lf 55528088969221) (lf 7449862223) (lf 131407143362735) (lf 3473789)) (node (lf 1417261) (lf 14832853147) (lf 17181909224) (lf 138549069316126))) (node (node (node (lf 7305658333200028598407) (lf 15301640259) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 136351858475176) (lf 107598678076773038304280612) (lf 3490077)) (node (node (lf 10404369013426501148690) (lf 138554572243056) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 56630687948871) (lf 909419) (lf 3178845)) (node (lf 88858040197222780681601030) (lf 62127843418185) (lf 141303419363537) (lf 100065222246416)) (node (lf 7449485359) (lf 16980353243) (lf 17114816699) (lf 15033720928))) (node (node (node (lf 13691617421) (lf 15033172040) (lf 13691617421) (lf 13691617421)) (lf 4228309039) (lf 108203214755541699262988326) (lf 3260715)) (node (lf 122608365609119) (lf 4899512329) (lf 110016824881924623630434348) (lf 3424615)) (node (lf 26940786663461) (lf 6107586579) (lf 1007715) (lf 11274616860)) (node (lf 3288703017) (lf 69825364418639) (lf 14093884496544902529086) (lf 11274715176))) (node (node (node (lf 5570224147) (lf 138552827412566) (lf 5570224147) (lf 5570224147)) (lf 105015642808479) (lf 66528037642343) (lf 3359035)) (node (lf 123705863954577) (lf 7315628109) (lf 69826572574823) (lf 3359091)) (node (lf 8560118005452542083208) (lf 118211594469526) (lf 8389566565) (lf 10603487262)) (node (lf 1080961229026328744) (lf 140202699579599) (lf 141304359002337) (lf 548916)))) (node (node (node (node (lf 4764803079) (lf 12214689846) (lf 4764803079) (lf 4764803079)) (lf 11437512780695877238806) (lf 1153045214564942032) (lf 3416479)) (node (node (lf 10805764233) (lf 136354877866086) (lf 10805764233) (lf 10805764233)) (lf 1728707) (lf 132506789404841) (lf 3195211)) (node (lf 125905692598437) (lf 16040730831) (lf 9372022478413690945710) (lf 3383707)) (node (lf 11068532859376786243596) (lf 9224371956933029675162) (lf 140754200363192) (lf 426019))) (node (node (node (lf 40134926016521) (lf 1925187) (lf 40134926016521) (lf 40134926016521)) (lf 12685107379) (lf 128108474179749) (lf 3162407)) (node (node (lf 14631256219) (lf 139654889193596) (lf 14631256219) (lf 14631256219)) (lf 127008023044231) (lf 1958123) (lf 3408225)) (node (lf 127005338443943) (lf 62127843385361) (lf 9445818464107210014928) (lf 117657408552976)) (node (lf 11879702695) (lf 16980353229) (lf 1711436586065756268) (lf 15436374118))) (node (node (node (lf 113810124972175) (lf 1925192) (lf 113810124972175) (lf 113810124972175)) (lf 8523341871) (lf 128108608413863) (lf 3375413)) (node (lf 8191210140627843072142) (lf 1695949) (lf 132507057823917) (lf 3178861)) (node (lf 10920940892388331929608) (lf 14698602707) (lf 679987) (lf 1597468)) (node (lf 3288670225) (lf 123710025195735) (lf 141304358985967) (lf 11274879016))) (node (node (node (lf 47832446984211) (lf 15033262176) (lf 47832446984211) (lf 47832446984211)) (lf 860289795624386718) (lf 66527500754985) (lf 3408193)) (node (lf 303139) (lf 15906513101) (lf 69826572574767) (lf 3375481)) (node (lf 368675) (lf 8120967255) (lf 8121147495) (lf 100066161770526)) (node (lf 3959857203) (lf 8265145767599913156766) (lf 141304224751857) (lf 15033172020)))) (node (node (node (node (lf 10134560903) (lf 138550679928886) (lf 10134560903) (lf 10134560903)) (lf 855785096552530070) (lf 1153045214564843680) (lf 3383707)) (node (node (lf 1515657) (lf 16108052592) (lf 1515657) (lf 1515657)) (lf 55530236715013) (lf 136904835899561) (lf 3490127)) (node (lf 1368103) (lf 13893165199) (lf 13577312605488510992464) (lf 3506559)) (node (lf 12684992677) (lf 68725718605853) (lf 8389615675) (lf 1597475))) (node (node (node (lf 11342585993) (lf 16107724912) (lf 11342585993) (lf 11342585993)) (lf 16845856923) (lf 1044961022799544484) (lf 3375401)) (node (lf 1279072873855819802) (lf 1035945575395639430) (lf 68727060930661) (lf 3539297)) (node (lf 127005875364007) (lf 132506252353741) (lf 9445818464106941382832) (lf 15771762704)) (node (lf 16040452263) (lf 53332690034719) (lf 141304224653533) (lf 16107044899))) (node (node (node (lf 26939175854089) (lf 17046683720) (lf 26939175854089) (lf 26939175854089)) (lf 69823216705567) (lf 1044962122311188646) (lf 3506485)) (node (lf 2214846493) (lf 1794255) (lf 139104127590605) (lf 3211631)) (node (lf 97318121824393) (lf 1761367) (lf 2056371) (lf 15301640220)) (node (lf 97318524493969) (lf 140202833862871) (lf 140203773386943) (lf 126455112319016))) (node (node (node (lf 10671546503) (lf 138553498501216) (lf 10671546503) (lf 10671546503)) (lf 21475344432) (lf 62129454227497) (lf 3522881)) (node (lf 1351843) (lf 15906611405) (lf 140203907735783) (lf 3473785)) (node (lf 1532077) (lf 6376104027) (lf 8523800663) (lf 117658348077086)) (node (lf 12550856883) (lf 53332690051105) (lf 1157564759124410608) (lf 1925172))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22e606f82510501 0x99445dc59b0ba1 0x1c2c36148bd8b02 0xdaa45fc6e70d87) (w 0x1c5c33148c187de 0x23161e488bc9187 0x1adc463c70b0e11 0x232e09082129193)) (q (w 0x173a466c56308b9 0x15742f048cf89de 0xd7426982a491a3 0x234e1aa85a90b82) (w 0x23562e885510429 0x186430d871b0cd6 0x1f9a30cc6a30d4e 0xe401e874303ae))) (q (q (w 0x1e40fa821491af 0x236e2d385c091b3 0x1c5246ec08306d9 0x238638388df8e2e) (w 0x15fc1e885b90ba2 0x1fc00548e38b36 0x239e46386e691cb 0x2da474c51f0b6a)) (q (w 0x17ac46d48eb83fe 0x200c402880711db 0x201426987f891df 0x3b405148f19002) (w 0x23d6211844891e7 0x1bda316c70b0c59 0x19da47bc7150e2e 0x1c1434b48f98e16)))) (q (q (q (w 0x1b6637086d891f7 0x156247ec5a70b89 0x632377c61f0dde 0x17ac2c748ff84ea) (w 0x196e37e865a9203 0x201c1a983f306d9 0x162a481c7f50eea 0x230c32b49058a8e)) (q (w 0x242627f85e2920f 0x87a485c2730445 0x134c21d490d84e6 0x1aee35e86ba921f) (w 0x9f4488c8f90cb1 0x101a48ac2031227 0x246638f89178d76 0x2be1c38231015d))) (q (q (w 0x1ada118c3e106d9 0x8b440143878e16 0x169c2e1491b8f9e 0x247612985d08b87) (w 0x23f248fc7170ce9 0x1c5c38349218bde 0x249646186749247 0x152433c865b0419)) (q (w 0x1d3a48ac91504fa 0x84a493c769045a 0x7d410449298cc6 0x24b60fa82029257) (w 0x80e10685490405 0x1b2c106c7170dc9 0x24c626985c8925f 0x18ba499c9250509))))) (q (q (q (q (w 0x22fc293461b8c36 0x1944359869a8c5f 0x194a49ac17905aa 0x1be2329c1790c2a) (w 0x88a49bc6590e16 0x155421849398272 0x24f62bf88b49277 0x237249fc2470509)) (q (w 0x89c3f648dd87e6 0x6640c649418f9e 0x251638586589287 0x210e3e288430015) (w 0x251e3f08227102d 0x2526113822d1039 0x6324a5c4d90b91 0x247c38a494d84d6))) (q (q (w 0xa1a4a7c285123f 0x1bf437d49519222 0x162c4aac67912a7 0x106a4acc28512af) (w 0xdc24adc0ed0766 0x1c5c365495d87c2 0x17424b0c6c112bf 0x159411049638b42)) (q (w 0x259e4b0844e92cb 0x8824b4c3b5082d 0x19440bc496b83e6 0x25b61d989208ca3) (w 0x25be07683e7083d 0x25c63ed822d10f9 0x106a106c20d0e29 0x8342e74715871e)))) (q (q (q (w 0x25d618e851692e7 0x25de2be891f119d 0x1dee3b8877b0015 0x1dfa4bcc083010e) (w 0x25e43d5882911ca 0x40c110879c91cb 0x214005497b8202 0xa024bec84b1042)) (q (w 0x196c386497f924a 0x260637e870c8cb7 0x80c4c1c65b0b71 0x7644a88202930b) (w 0xe942dc4987821a 0x262e48882069313 0x149a4c6c0db050d 0xd4c1b6498f8dce))) (q (q (w 0x264e14a800a9323 0x16e24cac8c30e0d 0x19d438382810806 0x160410986630e2e) (w 0x84a4cbc59b04a6 0x94c2c085b9132a 0x4044c949958b36 0x8ac3f64999805a)) (q (w 0x267633a827e9337 0x84a4cfc6630c3e 0x19d414049a184a6 0x94c4bf82129347) (w 0x23e438449a58b02 0x19024d3c28111f3 0x8140a986590e16 0x26a608681d908fe)))))) (q (q (q (q (q (w 0x26ae32186fd0cf1 0xa1a4cbc571132d 0x260c10249ad9316 0x26be2b883a51307) (w 0x1b7a4d8c0e71349 0x13f44d9c2d511f6 0x1a8e37e86a2936b 0x26de07182590509)) (q (w 0x1782347c6fd0d1d 0x1bf433349b98b4e 0x174410986678e36 0x193437a860c9377) (w 0x68c274460d800a 0x190a4dec43b087e 0x1c242dc46438dfa 0x198c10b49bf8c2e))) (q (q (w 0x153c21749c18c3e 0x187e30f89289387 0x84a494c5811341 0x7d410949a18aaa) (w 0x10c24e3c581138b 0x8ec13c49c9821a 0x184a4e5c0d701a6 0x7fc2b346138c2a)) (q (w 0x1a9e35e86a68c2b 0x273623f810d02a5 0x16d24e7c1ff0319 0x94c4e349d18b36) (w 0x274e2d48566938f 0x10c21c3c3870cb1 0x16e24eac10d090a 0xe1c10349d78e0e)))) (q (q (q (w 0x204c25f881a870f 0x276e4d385b893b3 0x81c4eec9110501 0xc4c26e82e693bf) (w 0x278614a853f0a72 0x278e29f819d0a6d 0x13aa46cc58711b1 0x632275c53713c6)) (q (w 0x23e42db49e58b5e 0x55a4f3c571050e 0x131c2db49e983b2 0x1a4635e869093d7) (w 0x279a4f6c51b0b6d 0x26924f7c1d9097e 0x12fc42c49f183ea 0x273c10f49f390a2))) (q (q (w 0x191a4e7c101027e 0x187433646478c3a 0x6324fac2130cdb 0x18743304137826e) (w 0x183630681788cc3 0x2222326c64d02f1 0x1a6416a49f7890a 0x27e647c85bc8d33)) (q (w 0x1ae4374c6eb0dd1 0x22342f5888e93f7 0x17ac2f888ae93fb 0x22dc2fb88b093ff) (w 0x16ac30a49ff93fe 0x6dc0ae818d028a 0x2806080853f13c6 0x1bb24e6c1d91399))))) (q (q (q (q (w 0x187633f85270c3a 0x280e19983390e69 0x1742502c4e10879 0x18240024a078aa2) (w 0x19dc14346098c16 0x191637586448c17 0x8624f2c4bb13c9 0x178a504c58704a2)) (q (w 0x15341084a0b8b4e 0x15c42db42118432 0x28360ec89e68433 0x552507c2730bd1) (w 0x2712508c10d090a 0xa5415d4a1392fe 0x81c2a885b88577 0x185c32c8709142b))) (q (q (w 0x196612389de8c2f 0x7cc10f470983e6 0x286613685e8942f 0x15c4388865f1429) (w 0x286e38b863e942b 0x75c3a246638cc6 0x287e11687e8943b 0x2712510c22d0b2d)) (q (w 0x27741024a2384a2 0x289612c85d093bb 0x1652513c4bf0b69 0x8f42b34a29845a) (w 0x23ec3584a2b847e 0x16bc50c46b185aa 0x28660ee828291f7 0x912516c1d7050d)))) (q (q (q (w 0x1482121c24302fe 0x2472122c5cd041a 0x28be2bf83c10b36 0x1062518c907040d) (w 0x8ac2ca4a338626 0x28de4b88594946b 0x289251cc0db0501 0x20410f4a2587a2)) (q (w 0x15542174a3b8456 0x14fc17b8538947b 0x25ce4b98520947f 0x24d2520c4ef0b99) (w 0x1492521c0a90156 0x29162e6820d841a 0x1642523c6fd0e35 0x292e24a8a498bfa))) (q (q (w 0x29360bd817f04f5 0x1244527c42508bd 0x294e4c086c494a3 0xf741b54a558b6e) (w 0xd5c1eb836a94af 0x296e151835c94b3 0x1b2a52ec3e70bc9 0x112c491c5b71246)) (q (w 0x297e2b78423097e 0x2986015802d0441 0x24d2531c31d0a29 0x113a532c4f909f6) (w 0x109422e4a678aa6 0x29ae0dd814894d3 0x97413183cb1269 0x173418482eb098e))))))) (q (q (q (q (q (q (w 0x1c6c29285210b9e 0x1b3c38b86fd0dca 0x166c09384510d96 0x28a12ec4ef0afa) (w 0x298453542638042 0x2241b78221043e 0x166c2778a5e94d7 0x22f61e888bc94bf)) (q (w 0x1a9410d855706cd 0x22fc290421b8cd2 0x29b62a784488aaf 0x99403c83d10435) (w 0x1b1637e86c48437 0x1b3a164c2c90a49 0x166c5224a47948e 0x1b4637586d0948b))) (q (q (w 0x107a537c33b083d 0x2244bd4a7187c2 0x107a535ca6b14e7 0x1b2a53ac33b07ba) (w 0x12fc2db46cb9436 0xdbc22b82209437 0x1bac3634a778112 0x29e624885948d8f)) (q (w 0x214a37dc9810df5 0x250a4c0c48d08ee 0x8c22f49438372 0x29f61dd80d694f7) (w 0x108253fc55b0bc5 0xc040274a8185ee 0x184e30980049507 0x2fc06180431485)))) (q (q (q (w 0xf7c1b8404381ba 0x2a160a1822081bb 0x2a1e40d80790f15 0x2532471c25911c5) (w 0x247c2ea494d84e2 0x112a544c4ef0506 0xf7c1b64a8b8846 0x1c7c3538366951b)) (q (w 0x2a3e0ec8a888d4f 0x2a461e882591511 0x47c549c2470445 0x2a5e2778520952b) (w 0x1d0254cc4110145 0x19fa54dc1d903ae 0x2a76141867f8d02 0x113a54fc3370a4d))) (q (q (w 0x2a862c182ab0846 0x22ba551c59b0b71 0x1b3a552c74503b6 0x83c53946cf8dfa) (w 0x29ce1dd841a8dfb 0x116a553c55f0bc5 0x253c5124aa9884a 0x2aae2bf82590b36)) (q (w 0x24f2556c59b0b9d 0x166c512493d8af2 0x179428389e4944b 0x122442c4aaf8bce) (w 0x23fc5574ab1891a 0x207a47fc4ff11f6 0x22ea559c78f00f2 0x4040a34ab587a2))))) (q (q (q (q (w 0x2ade0818200828f 0x145a2d8c4bb0b61 0x12dc2894517896e 0xae614a82b88a27) (w 0x109a15ec2950579 0xa4c15244278532 0x5160808144854b 0x5220a5c1010295)) (q (w 0xa5415f41498202 0xafe25b8514852b 0x13a2273c4b509cd 0x3fc08c44e9896a) (w 0x46e07f811a8233 0x25d208ec0ff0239 0x8f41004515896e 0x8f607f89428403))) (q (q (w 0x13424a1c4b714c5 0x12b426744d1895a 0x133625684cc899f 0x4ca097c0f9025d) (w 0x3e4098413381f2 0xd4614783508263 0xa82158c28d0561 0x12bc27e42a18516)) (q (w 0x45607b811489fb 0x25f24bac56d1255 0x11ac550497d8f9a 0x2a862be88ce94c7) (w 0x247255cc5750ba1 0x15cc4ea491d8b02 0x282603c8a0893ab 0x86a512c57f1449)))) (q (q (q (w 0x15fc55a421b8b02 0x18662c08618956b 0x297a4f0c18113c1 0xb8c4694a5f88ce) (w 0x26ee2c089ba91a7 0x2a3a548c5831521 0x15f45444a8f8afa 0x29962578a649513)) (q (w 0x972535c20f14d5 0x1844002425d88e6 0x1630780048c23 0x1c200dc6210035) (w 0x19240bc40718c4e 0x188632581788c1f 0x65a0bcc64f02f1 0x19bc11941978caa))) (q (q (w 0x8ce33882328c4f 0xb52324c69505a9 0x1a6c16a464b8d2e 0xb5634e82d48c9f) (w 0xd42188c69f0621 0x1aac1c443518d42 0xe2635683888cab 0x1562337c6f10ab1)) (q (w 0x1c5c31345598de6 0x195638b86548c4f 0x1892337c70b0cdd 0x1bac0cb46258dd6) (w 0x1c635e8070832f 0x18c2188c6bd0621 0x1a0400d46318d02 0x8ce34082328037)))))) (q (q (q (q (q (w 0x183a31bc7030c6d 0x1c0c324460f8e06 0x188638286208c93 0x18ca325c7050c95) (w 0x1bd431d46338dea 0x19c637a86848c77 0x5e2002c6e10009 0x1acc31141798dc2)) (q (w 0x18ae359862a8c47 0x1a22340c6b30d0d 0x1acc30846858d66 0x193e359864e8c23) (w 0x2a343c83b0015 0xa5c00542dd85ba 0xa4e149800a852f 0x2a344c79f0015))) (q (q (w 0xa2400546959072 0xa6614c800a8513 0x2a16cc2d90015 0x1f5400542e385c6) (w 0x1a6e418800a8d2f 0x2a34ec8250015 0x212c005469f908e 0x1aae41f800a8d43)) (q (w 0x2a356c8290015 0x20d400546b39016 0x1b86416800a8d7b 0x2a375c7f10015) (w 0x1d5c00546f18e66 0x1bce3d182e68017 0x1bca004c00905cd 0x1ef434342e78f7a)))) (q (q (q (w 0x109e08284268d0f 0x1a22100c1030401 0x1eec34a468981ea 0xa263d082888d2b) (w 0x1a5a14cc1050531 0x1ecc34d46978f2a 0x1a763d3869c8d37 0x1a8234fc7c90d3d)) (q (w 0x1f0435546a18f9a 0x1ab63d586ac8d57 0x1af2359c79d0d65 0x1ebc37046bd8f6e) (w 0x1bae3cc86ea8dc3 0x2a378c7290de1 0x273c111400b8e9a 0x1bd62be8a5e8de7))) (q (q (w 0x26a2381c2db11a5 0x255c14347058ae6 0x94449988d88e17 0x43449d82048e2f) (w 0x1cce12c89588e53 0x1d5e246848310a1 0x1e7e0fc81f70c19 0x1e8e10182070216)) (q (w 0x15cc4a286c30e51 0x228c00488428e53 0x19dc361842e8fab 0x12fc4f782870a9e) (w 0x1fc623f8573021a 0x210a405c0850525 0x28f41024825810a 0x1c4c38686610d8a))))) (q (q (q (q (w 0x43423f84bf0b6e 0x1e410a48298ae2 0x15bc50d482d84a2 0x20d609d845e9063) (w 0x22f4390866d0429 0x15e403c81f504ca 0x135419f85369073 0xf641f180089077)) (q (w 0x211e0d385c4907f 0x231c418484b89ce 0x472499c71911a7 0x24dc10349a98332) (w 0x87a4e7c1f50b16 0x255414049ef929a 0x286e12c89558b16 0x28f60ee84bf153d))) (q (q (w 0x297e3f982ab0ff5 0x2aee40084ef0ff5 0x2af612c82511041 0x22e24acc1dd12b1) (w 0x11ec40d495792ae 0x12044474abf9026 0x12043be4ac190be 0x121c4284ac38f06)) (q (w 0x12044064ac588f6 0x11ec4574ac79026 0x4e414b4ac9911a 0x212c2e04acb92ca) (w 0x2b3619d84169097 0x9444064acf87c6 0x15b43fc4ad18efa 0xbec4254ad38ad6)))) (q (q (q (w 0x236c2d38ad586ba 0x12043fc4ad78766 0x28c446c4ad98fe6 0x1baa518c25103ea) (w 0x4ec22e4adb810a 0x1974363842e95bb 0x11fc41482050a9e 0x2b7e25f810d0ae6)) (q (w 0x1fc2570c9510409 0x154456f47f183b2 0x1a0c15048299052 0x10b4324810f0d07) (w 0xe84199832d085e 0x16f4293854f0b3a 0x1b0c46386e91062 0x11fc14386770cf6))) (q (q (w 0x2b7e0ec84bf0ade 0x231c217854f0b69 0x1832571c56f0d86 0x1792306c1230252) (w 0x49c2254ae58b4e 0x258a573c42309de 0xcc416a43bd877a 0x49c5454963865a)) (q (w 0x2bae0ec828695d3 0x2bb625684af0a41 0x2bbe07c80f702a5 0x2bc632786db09a1) (w 0x2b92579c1fd0429 0x2bde3c18af587e6 0xa4a57cc3e90fa9 0xbf40274afb80aa)))))))) (q (q (q (q (q (q (q (w 0x2bfe093844e95fb 0x2c0613283c90ba9 0xdbc1dd807311a9 0x2b9a581c58106d6) (w 0xbfc2e24ae78b02 0xfc41f587d4960b 0x2c26039836c960f 0x1a82092c125042d)) (q (w 0x1122585c8ab0012 0x2c3e2118b0d89de 0x1ec2588c25f0ba1 0x2c4e07b80fd085e) (w 0x235258ac0910d41 0x12fc21648d591be 0xa2c148882f108a 0x12cc2db88a4962f))) (q (q (w 0x166c4184b19895a 0x2c761f883709637 0x210a58fc59f0b71 0x2444214b21811a) (w 0x6b40d785ce9647 0x2c9e2f689b8964b 0x113a594c27315c9 0x6ac5454b2b8aaa)) (q (w 0xfcc3c74b2d835e 0x91c1094b2f916e 0x2cce27f853e9663 0x2cd625984af0b99) (w 0x2cde12685a31571 0x18de36b86370265 0x16da59cc4bd0b81 0x92c1404b3b8996)))) (q (q (q (w 0x2cfe004869a967b 0x8925a0c5771515 0x91c2e84b438286 0x2d1e07f8292968b) (w 0xdc25a4c08f0449 0xa125a5c2a70776 0x168c2e74b4d84aa 0x2d4628289b8969f)) (q (w 0x23f25a9c4db0b85 0x1b6c2664b558bda 0x1b8c27e4b578c9e 0x71c0e786508dc7) (w 0x140c09f845c96b3 0x21a400486ac8a07 0x174c2be84fc96b7 0x19cc1334b5d8ba2))) (q (q (w 0x19ce4d5815684cf 0x2c8c1b64b5f850a 0x2d8633f82809647 0x1b7c12685a316b9) (w 0x174a5aec64b126a 0x247c2e9c5d50a96 0x291c2e945d5850a 0x235646188d496c7)) (q (w 0x55a5b2c58515d1 0x237c2e84b678d96 0x294e529842c96d3 0x11b4574830d089d) (w 0xc3609385850846 0x2a8a574c2a706e1 0x2dae12989a7934e 0x11725b6c5f10b25))))) (q (q (q (q (w 0x17c427f85e10ab6 0x156c22d4b6f892a 0x13fc4cc8b718bc2 0x2dbe2f8849516de) (w 0x276a5b9c66d0da9 0x187c31f49db874a 0x2dd64d5827c8c3f 0x1df25bbc5810b9d)) (q (w 0x163a5bcc85f07e6 0x2df62f88b7b892a 0x1de25bfc5f10b1d 0x113a5c0c84907e6) (w 0x108c2c2812716ce 0x17ac2e14b6788da 0x27de24589f69707 0xd1a5c2c5eb15c9))) (q (q (w 0x17844554b878626 0xdba5c4c4b70976 0x161457f4b8b856e 0x227c00486aa971b) (w 0x19d44618214971f 0x23562c088d49723 0x27ee29389fb080d 0x27e626389f9050d)) (q (w 0x264c08189d305cd 0x94c46a49d38532 0x116c0df814491ab 0x12e42134b9388be) (w 0x2e5e0938b5e972b 0x2e0a5ccc1c10a25 0x1cc1084b05960a 0x166c4bb82849737)))) (q (q (q (w 0x2e762cd85cc92ef 0x236a275c50509d5 0x17525cfc4d9076e 0x17a25d0c3c904b2) (w 0x72c5a64ba384ee 0xa74264842c8397 0xbec15244c98ade 0xac600c82b0969b)) (q (w 0x1614127812b0425 0xc2c1838448974b 0xc2e17987d4860f 0x11725d3c3e906d5) (w 0xaf25d4c45b1332 0x115622a8bab863a 0x4c25d6c02b1325 0x166c1224baf80f6))) (q (q (w 0x178a122c57d09de 0x17e42c94bb18a26 0x2ed62f985929767 0x25ce25f859b12e5) (w 0x17025dbc3bb1571 0x9ec10f4bb98bf6 0x2ef601086969777 0x17825dfc4d30b81)) (q (w 0x20c1184bc188aa 0x29ee0108a7a9787 0x16f25e2c8c9080d 0x294e2b984bf14a6) (w 0x6e40348533170d 0x3cc13d82db009e 0x177406783f9149a 0xb401381ff0446)))))) (q (q (q (q (q (w 0xdbc1b68a61056a 0x2241b6453386a6 0x166c4df8718970f 0x2f261d288bb178f) (w 0xb40df84590291 0x2f3624a85949797 0xdba5e7c5f70b25 0x28a5e8c08912ca)) (q (w 0x17c42cb4bbd977a 0x2f5618d82bc97a7 0x28a5ebc36f06da 0x2f6601c80eb00fe) (w 0x28a5edc4ef0ba5 0x11d43ef4bdd810e 0x121c3f24bdf8fae 0x2f8e212843c97c3))) (q (q (w 0x2f962f8849b0b21 0x2f9e24884250875 0xdba5f4c57f1175 0x10945d44beb86a6) (w 0x15f45204bed8922 0x2fbe1a9835c9483 0x173a5f8c3b30b91 0x2445f54bf3948e)) (q (w 0x108c233842e97eb 0x2fe646186f697ef 0x21225fdc4250acd 0x126415e4bfd84a6) (w 0x106c2f98bfc97ff 0xf4430c836697fb 0x30061ba88228c33 0x27420d4c03904e)))) (q (q (q (w 0x9fc4f685ce980b 0x1bbc33b87190e0e 0xa4414781f50cde 0x2fb24f6c2530b36) (w 0xf443534c0789da 0xa3c1468079144a 0x3b420d46a78b0e 0x208a605c5f91813)) (q (w 0x2c244134c0d890e 0x2c26128882d042a 0x20ac607c37b1045 0x304e24184309823) (w 0x237260ac4ff0bc1 0x1bbc4eb4c1786a6 0x275e148828f03ea 0x28ca60cc3270831))) (q (q (w 0x3b405a4a3387ba 0xa3c14686189837 0xde4411461980f2 0x179a60fc827183b) (w 0x308e2828c2187c6 0x107c18cc31901ad 0xa2c0868c12984b 0x162a609c56d0522)) (q (w 0x166c3378c278df2 0x30a60d181188cdf 0x2bfe148828d15fd 0x81a615c3e70bcd) (w 0xa2c4e44c2d8cc2 0xcf420f49c98522 0x30c633086c8985f 0xc6c1b74c338412))))) (q (q (q (q (w 0x195c1034c3586da 0x2d865b08720986f 0x30044154c398ba2 0x30f632081589877) (w 0x30fe0868c3313a9 0x2bfa620c3ef06d9 0xa02621c58508f2 0x75c1424c459722)) (q (w 0x1fbc0938a22988f 0x31262c2822d0fa6 0x25fe128897f1445 0x312e11f823b0bc9) (w 0x208a626c59b1239 0x17cc2c74c4f88e2 0x314e523844898a3 0xa4414684ef1542))) (q (q (w 0x315e33f827e98ab 0x3166417856f162d 0xa342778c531481 0x164a629c59b0522) (w 0x12442c74c5b8bfa 0xc9c1cc841898bb 0xa1429385b501b6 0x1b1c33f86e70e1e)) (q (w 0x12fc58b86c90d86 0x2c5e422882f0ade 0x163a62fc4650b29 0x4346194c618bfa) (w 0xac1b649c99392 0x12444194c3386d6 0xe4c1f980b898c7 0x31961a98c331456)))) (q (q (q (w 0x2e0424d8c531079 0x2d451580c5172a 0xe4c15b8833016e 0xd4c619836f0776) (w 0x11941448845010e 0xa8c2138a2a98cf 0x241db835d016e 0x21c1b782b7056a)) (q (w 0x319c1a98c330726 0x812213c8370512 0xad41b84c678cc2 0x944071828498d3) (w 0x31b61a98c3298d7 0x1b52637c47318a9 0x15c44118c43185a 0x1f4a638c7ef03ea))) (q (q (w 0x1122638cc711452 0x2124277825316c6 0x31ce2fb85eb107a 0x31d6148828d0b1e) (w 0x163c2fb8c4f1079 0x313e40483bb18ea 0x31ca63ac25318a9 0x2112639c291051a)) (q (w 0x20246368c71189e 0xafa627c4270512 0x117c22d81410642 0x31c6043836e8283) (w 0x50263bc2b70ac2 0xa406e837118c2 0x10f206ec2b708be 0xa45f5414189a6))))))) (q (q (q (q (q (q (w 0x20cc15b8c7708be 0x109e1448427189e 0x3192627c02906dd 0x1604419884918ee) (w 0xa2440484270b0a 0x17cc62580b6884f 0x1794066841a98cb 0x17cc6328395071e)) (q (w 0x17942868276819b 0x33405c83950bc2 0x2d2066c5f31896 0x336066839307ce) (w 0xe5621688bf0a3d 0x1b0c0ec8333131d 0x126421687d31046 0x12fc148828b08ca))) (q (q (w 0x20a43f748bf8ade 0x4624c7c22d0fa6 0x22fc4174c4b89c6 0x209c0668c3a917f) (w 0x15c44f640cd884e 0x20f4632c7ef13db 0x20ac2fc85fd108a 0x31de42485871802)) (q (w 0x30fa63cc3751055 0x1f4c4178c3f8ae6 0xa2c2c784990922 0x208c3f781f50522) (w 0x209c40480cd18ee 0x94c10a40cd884e 0x11c463a4c7783ea 0x2124422883d0b36)))) (q (q (q (w 0x31d62f985f90bfa 0x164a63dc49b0b1d 0x31d42528c7d845a 0x2fc263fc5871066) (w 0x2405b84df0472 0x1de460583e50726 0x1b54336821700f2 0x127c3e9812715fe)) (q (w 0x161c63a883718fe 0x20ac1d987ef03ea 0x163c419883d08e2 0x20ac419858718ea) (w 0x31fe250858e9817 0x11ac2b989c90fa6 0x2da4e4c7ef105e 0x1c0c4e489310472))) (q (q (w 0x20ac63a83b31816 0x20cc3f781f50b0e 0xc5419f80089393 0x302e20d84210726) (w 0x8ec60d807f01ad 0x2d405b83e500b2 0x20dc1c783b10012 0x11c4629438f9056)) (q (w 0xeec1f3883d1092 0x20dc076841b1816 0x8ec5d84c818b0e 0x2e41fd8185047e) (w 0x10846058393062a 0x2abc42440b98836 0x5fc11d86a70692 0xb6c1c980b3082e))))) (q (q (q (q (w 0x1e8460d80f105be 0xe3c64080b90ef2 0x20dc63a89c9108a 0x209c419882b0b0e) (w 0x8fe1e88c528173 0xe3e2f08b990bc9 0x154436a866d1251 0x13bc63784530d4f)) (q (w 0x94c0938291051a 0x208a4e4c7d308a7 0x202421382890172 0x109c60140b9819a) (w 0x15c410340b98172 0x2102213c1f5019b 0x2ec605c8b99981e 0x2102601c5050bcd))) (q (q (w 0x306e05c8c0b983a 0x2d61c983e10169 0x162a629c55d1865 0x15ec1298aa10a8a) (w 0x32062b689ce98df 0x208c41984750fde 0x21c05a8371056e 0x15ec1448c1b104e)) (q (w 0x20ac40480b91082 0x249441640b59762 0x3b43bc87551172 0x2ec60fa82068173) (w 0x307a38ac3930e29 0x241444c1b86a6 0x321637b858a9907 0xcec641c8371905)))) (q (q (q (w 0x1de2644c2f5190f 0x21c6344c8b92ae 0xf5c1ee8c8298d3 0x323e129827e991b) (w 0x32461ec85ad072d 0x324e18a83170bcd 0x303464ac57b1901 0xacc1a98a56981b)) (q (w 0x11d41bc8833104e 0xec41d58c831046 0xa44147866e992f 0x17d44b78c8a8cdf) (w 0x20f464b866f1092 0xecc4228755181a 0x19be2b681f50af6 0x20f24ebc59b13ad))) (q (q (w 0x19bc1d58c89181a 0xdc404382888cdf 0xc4c4118379104e 0x230c5844c0d862a) (w 0x1d543bc88b90cea 0xd4c1ee841901da 0x7d42bd8379104e 0x1fbc411866f181a)) (q (w 0x20bc2408c949613 0x3036411835d0546 0x209c1a983d71906 0x2c243f7866f183a) (w 0x15742e04c1d9012 0x322617982f706ba 0xe5c2cc86ef186d 0x15b4148828f06aa)))))) (q (q (q (q (q (w 0x320c60d8c0c9917 0x19bc5848c1d1916 0x20242bd87ef03ea 0x1604632466f816a) (w 0x17f44248845107a 0xfea584c5f30bf2 0x16044f64c0d81da 0x17f44248845107a)) (q (w 0x20ca4f6c5f30bf2 0x306e24a88231886 0x2bfa60ecc63105d 0x7d461f4c638b0a) (w 0x1244411882f0fde 0xa441458c631066 0x257c33788411012 0x8b43e94c3f88ca))) (q (q (w 0x21042c98c3f18c7 0x19bc420858f0cde 0x19bc2c78840987f 0x288c4b7877898cb) (w 0x1b5433687ef1012 0x11942c2812715fe 0x2ed4631880918ca 0x2bfe33788411092)) (q (w 0x2724337822d1081 0x2726404858515fe 0x149257fc58508a5 0x164a631c1dd066e) (w 0x272633788411392 0x1f4c645c9d50fdd 0x124424c8823105e 0x1b0463289c91066)))) (q (q (q (w 0x2104148828b187e 0x318442049c98cde 0x25844ea4c3f8cde 0x208c41787d31886) (w 0x1fbc61f849b0942 0x2dec41982910516 0x19bc42089c9107a 0x21044048b091012)) (q (w 0xd5c61949618cde 0x27b405c841a9393 0x161c1d587ef03ea 0x210440489c9104e) (w 0x20ca05cc2890cde 0x55c621811f08c6 0x1a4c345864712be 0x122c0ed803705a6))) (q (q (w 0xc4c41e88230e62 0x320c643833d062e 0x2024145828d0172 0x316205cc961064e) (w 0x310c08f883314a2 0x191c361895f02ae 0xb4c349868d0d16 0x1cc424581db006e)) (q (w 0xcf4189883d1046 0xa2c1468c83190e 0xe5a4f6c5b3064e 0x2e42ad85610756) (w 0x21044b089ed016a 0x212a05ac8090cde 0x20cc52884630ab6 0x257c0ab8c43023e))))) (q (q (q (q (w 0xb4c349868b0c8e 0x208c39881db006e 0xcf418b8313107a 0xa2c1468c83190e) (w 0xd2205cc5f9064e 0x16a42e0853101e2 0xecc20d80b905be 0x2584404858f08ca)) (q (w 0x210405a88450bf2 0x99430c40b58cde 0xf641ed88490ef2 0xc544138c830b0e) (w 0x258440480b5191a 0x2e62fe8c7e816b 0x31f20edc4990b29 0x19bc42088091612))) (q (q (w 0x210205ac0b50fa6 0x3222298c66f18fa 0x3164422461985ea 0x20cc5f386190d27) (w 0x1a2c361895f1886 0x122c01b82d30d1a 0xa2c14685310fa6 0xc9c33788411012)) (q (w 0x20f441182f705e6 0x2d41a08731067e 0x11f458b453192c2 0x31d44198be7105e) (w 0x2ff42c0859b03ba 0x10542068849108a 0x1cc429885f30bf2 0xbdc1a08823107a)))) (q (q (q (w 0x2d417a82f3067e 0x19bc420880912c2 0x310c4ea8c1c816b 0x164c11687d30fde) (w 0x1b1c40482910516 0x2e02206c8230da2 0xd4c1b68c4908a6 0x1cc1ba88270b26)) (q (w 0x19a42c28127042e 0x2d44158823081a 0x105640487ef03ea 0x114e08685730409) (w 0x10544198491105e 0x197440487ef03ea 0x31f43e9440d881a 0x2d461d440d881a))) (q (q (w 0x1036206858e882b 0x352298c1d90a49 0x257c227466f848e 0x2c0c15b82888d17) (w 0xa0433a88c311be 0x2d4415875501ce 0x94c20a882706a6 0x202420685eb1092)) (q (w 0xdb403982148d1b 0x31cc36a83bb0cda 0xd4c1468467161e 0x17ac42482530b02) (w 0x275624f8a2892c3 0x2bfc3e98961105e 0x17ac424868d1066 0x209c40481f5081a))))))))) (q (q (q (q (q (q (q (q (w 0x127c3e9468d882a 0x257c6248c430b2a 0x94414086751186 0x208c60b877901c6) (w 0x202420a88271056 0x146405a868d0c06 0x30b43644961881a 0x20bc25f8467085a)) (q (w 0x7d4148828b12c2 0x1a3442285711012 0x165453c88be92c3 0x30cc14448bf931e) (w 0x22fc4178bed0bb2 0x21144b088330c06 0x2d441583530d1a 0x1054413840d0a32))) (q (q (w 0x16044eb440d8fde 0x322a20ac5f11092 0x202460d86cd0d86 0x12843e982911046) (w 0x103441e849b105e 0xe943aa468d8516 0x20243f78571082a 0x17dc42280b51056)) (q (w 0x1a342c7840d107a 0x10562848538881b 0xa02284c14d094d 0x2d4608468d81ce) (w 0xdaa05ac40d1082 0xdec415440d857a 0x22fe07182809013 0xdb24b0c2470449)))) (q (q (q (w 0x3234404498f86ae 0x27b6044899093af 0x28d442089d7016a 0x20224ebc823016a) (w 0x20261a9835d0762 0x2d451a884113ae 0x30a421d49d79046 0x2c0e2b08aff887e)) (q (w 0x209c05a822b1815 0x275c60f4b0993ae 0x275c2ca884093af 0x2ecc61d49d79612) (w 0x19fc0ec82829613 0x113c05186d501b6 0x47c01082470b06 0xd4c4b2821f104e))) (q (q (w 0x214148828d0aca 0x104c63c4b17816a 0x1a4450a4b819046 0xe4398833705a6) (w 0xa345c080a30062 0x2d404288230516 0x14cc051428b8732 0x31b4011840b0a67)) (q (w 0x2112398c08517ea 0x1cc44138b090516 0xa243f78b1706ba 0x1f4c05a859308ca) (w 0x127c53c883d1066 0x320a145c9d70936 0xdbc1b6838b0636 0x2241a9880906ba))))) (q (q (q (q (w 0xa2c4208809816a 0xa2c4208c1f1046 0x210440488228517 0x307c05a828b0456) (w 0x2d4145822b1082 0x20262fd89308517 0x169c26985ed0b81 0x2c2608f844e93af)) (q (w 0x2e6258bc5eb0b25 0xa225c0c0b50456 0x16541a9835d0e62 0x21045c080b50b26) (w 0x1cc66008827181e 0x1a4c363870f1061 0x1194424883d0b36 0x164c2ca8bb50bfa))) (q (q (w 0x21141458693905e 0x8ac398882b1766 0x75c0ac428b816a 0x2e662b2821e9703) (w 0xa2e14583791081 0x32345fec3b106b9 0x209c044835306da 0x20ac05a88230516)) (q (w 0xecc1ae428b8e62 0x30062f788da8e63 0x4ec1104c0b8766 0x15d423a8a1a981f) (w 0xadc42488231066 0x1de41ac8bf5151a 0x15b405188f301b6 0xa2c05a80890fde)))) (q (q (q (w 0x840118bd09837 0x2d41448c1b183b 0x30a60eb870a9837 0x304a60dcc1b183d) (w 0x162c41786f90d86 0x212464685750546 0x209c1a98a8d06da 0x2144118379091a)) (q (w 0x1fbc3e9856d0512 0xa2c05a8c1b044e 0xb6c1fc482f9822 0x14ce60e85329823) (w 0x8ac2ca85930512 0x2d441788410112 0x20ac4118375104e 0x28c01182889827))) (q (q (w 0xd4c1b6836f0822 0x20bc420822b0b26 0x306e05a80891826 0x2d414587a11015) (w 0x2ecc34988448517 0x20bc420822b1826 0x841444693816a 0x1de412388f30446)) (q (w 0x29e4419823f18aa 0x15fc2cd828b0d26 0x17f42328849107a 0x209c2c98595176a) (w 0x304c5d988451836 0x2d441788410456 0xa262508594847f 0x1782145c0db0145)))))) (q (q (q (q (q (w 0xf8c5a8469387be 0xa441468b0c8ef3 0x4ce31d81329017 0x17d416b833b09d5) (w 0xdb415b829689d7 0x126c51a482f86e2 0x20f60cf81189067 0x24c42e0855b087a)) (q (w 0x20d2498c5f709a6 0x150c10a4b51884a 0x8ec05b4c138a92 0x11d424388948477) (w 0x307e4a68a0a9837 0x17040d382350319 0x1e7c1034c3b8b8a 0x2e9e1ab8ba68f3f))) (q (q (w 0x262211dc23b01a5 0x2241b849898b36 0x2d462498b50987f 0x18cc03d81250229) (w 0x18ce328864d0c22 0x310e0e183230a25 0x76422786cb15dd 0x126c3da87bf0556)) (q (w 0x3f407c84650922 0x3dc07d82049893 0x23745ec829698ab 0x319633f828698b3) (w 0x289262ac57118a9 0x2bba639c25916c2 0x1a2c33a4c7583b2 0x160c155844e8d17)))) (q (q (q (w 0xdba63cc0fd01f2 0x29dc5354c838112 0x29de1bc87a494d7 0x1e92643c0df12a9) (w 0x29dc3e14c8986f6 0x323657186f89917 0x29a264bc0df0501 0x3c40354a69827e)) (q (w 0x20fc3444c99868a 0x32762448c749937 0x1e9264fc48d0f49 0x31e43d24ca1890e) (w 0x1e92652c4651947 0x32843df4ca78902 0x32a600486889943 0x328e24a8ca30f69))) (q (q (w 0x1eb2655c4ff1415 0x3e44944c899912 0x31d43c94cad81f6 0x2d8e5b1844a995f) (w 0x1652658c4bd17c5 0x12845e94cb3893e 0x32d64af844a97a7 0x1ee41f583f11951)) (q (w 0x290460387b4996f 0xf042e64c078b9a 0x11d43d24cb98b36 0x32f61a98bc29977) (w 0x323625f8c8d0b15 0x117465fc31d0575 0x1e5c4a28c549983 0x2c4c25f87be9987))))) (q (q (q (q (w 0x119424f84a10f62 0x1e5a662c7970ae2 0x330441a4c5598aa 0x2dfc2328ca2998f) (w 0x1eb4073874a9947 0xa1c232858f0be6 0x328c3df81d918ea 0x1f2c645822d0f26)) (q (w 0x190433b8797138e 0x330c332879b0d9a 0x8ac6454c7581f2 0x27343d84c7598ea) (w 0x1ed424884990f26 0x3e42ca87a518f2 0x330c36686410f2e 0x273653b87c318ea))) (q (q (w 0x2f343da8ca50b29 0x330c36689cd0f7e 0x273653b87c318ea 0x273263cc9c70f95) (w 0x31d453b87c318be 0x29de27f8ba8939b 0x31d6380866118a9 0x1652664c22b0b25)) (q (w 0x31243d24ccb8452 0x33361158bb29893 0x333e36a866d138d 0x1f1c668c5f90b1d) (w 0x15141044cd3939a 0x94c33289bb128a 0x3dc07d80f91252 0x28d43cd4cd58f2e)))) (q (q (q (w 0x17ac3e583c119aa 0x1eb44e687c70b1e 0x198436a4cd399a6 0x15cc6528cd58412) (w 0x127c24c87b10f6a 0x334c3cb80f701f6 0x15cc60387b0994b 0x251446f82090a8a)) (q (w 0x76457786410c7e 0x1efc1e08ca50f26 0x1eb458b8bcf0f96 0x3dc07d8ccd0456) (w 0x11944e687c70f2e 0x312466949cd99a6 0x3dc07d8c66980f 0x328c63c4c498f2e))) (q (q (w 0x1c1432b87bf1186 0x1e4c07d80f9040a 0x1b544e6879b194a 0x1e5c2b980f71892) (w 0x273460387b0939b 0x27366458ca50f26 0xa02603c3150841 0x1ee464d4c4984b2)) (q (w 0x2c4c23d87be98f3 0x31e426f84d90f62 0x12f40d3894d15ca 0x1ee407a892111b6) (w 0x2c4e1d987970ada 0x31e62f884950b21 0x12643d887050f25 0x1e5c07d80f90922))))))) (q (q (q (q (q (q (w 0x15e43e18c790f7e 0x160c3da857f0f96 0x15e43e18595139a 0x15e43e1822b139a) (w 0x27364e685870f36 0x16e253bc49514ed 0x1d2a645c59b0e26 0x1eb43e5859b135e)) (q (w 0x17dc2fe85f10f8e 0x326e3cb80f701f6 0x8ac22785850f35 0x1b1c0aa8431058a) (w 0x195c32e895f0c8a 0x15cc07e80f701f2 0x1ed42b982050f2e 0x126c24a87b10f4a))) (q (q (w 0x326c2c9858f08ca 0x326e3cb80f701f6 0x1e4c651c4a11451 0x122c3d24c9b9936) (w 0x15f466a844a994b 0x1ed43e5857309de 0x127c24c85eb0f62 0x3dc07d80f918fa)) (q (w 0x326c3df879701fa 0x197410147b188ca 0x7645778cd38c8a 0x1e5c07b87b10f26) (w 0x1ec62328c9b0f7e 0x1ec466acc550f8d 0x1b1c6628cae99af 0x330c3208cd70cba)))) (q (q (q (w 0x1f1c2328c9b0f7e 0x3dc10147b18f62 0x32945774caf8f2e 0x764657865d0c8a) (w 0x1ec42ca822d0f26 0x32a23d8cc9b0f7e 0x15ec10b4aef8f72 0x3e403980890f36)) (q (w 0x1f0c4e687a901f6 0xdec3e14c9b8f62 0x2c4c3e54ca58f62 0x162c2bd85750f36) (w 0x1e5c3d887c30ada 0x1b243808ca50f5a 0x2c4e3d887c3090e 0x1e945898661195d))) (q (q (w 0xc5c28b4b138f7e 0x1f0a654c5390a82 0x1d2a64fc7b1193e 0xd145384cc38d1a) (w 0x39406f87270ede 0x27343d4828101b6 0x19dc66187ad0e96 0x1c9e5898caf128a)) (q (w 0x1364657c3b70b81 0x169c1f783e915de 0x182a661c9cd0f52 0x1d2c4a281c501ce) (w 0x170417a82050a82 0x1f0c2b680f701f6 0x1d2e26c87970f62 0x6dc2e4819b03d9))))) (q (q (q (q (w 0x280451f82f50686 0x894113802d1796 0x15742af836f043e 0x1eb426c874b0ab6) (w 0x1dbc3cd83e1196e 0x330c3e5825904a6 0x2c4c4e687a90f72 0x1ea44c88727048e)) (q (w 0x25141024727939a 0x1f0c2b680f70e97 0x199407d87970f62 0x1c9e39387b99936) (w 0x28064e689ed0f51 0x27143e5824715c9 0x162c380866d195a 0x1c9c232856d01f2))) (q (q (w 0x1ec43e1857b0f2e 0x107a500ca010f36 0x32225e5c0f1068a 0x1ea42ba87cb07be) (w 0x28043d887c3139a 0x329665287a4995b 0xcfc21080db1435 0x1f2c577876f076a)) (q (w 0xf7c1ee83e107ae 0x28046568ca50f5a 0x1f1c39384651626 0x1f0c2b689cd0f52) (w 0x162a393c7970f62 0x1e5c2b685771976 0x1f0c62a89450df2 0x13323b7c7270f62)))) (q (q (q (w 0xe041a886d9194e 0x162c2db86ef05de 0x3ec2ba859b1546 0x27340bb80fd0006) (w 0x195c3cb85190ada 0x198438989450df2 0x1c9c3d887c318aa 0x234464d8a8c8007)) (q (w 0xc3e583df09fe 0x27343d4876f0f6a 0x1c9c62a86571186 0x162a001cca50f5a) (w 0xc3cb856d1942 0x2a32001c7b10f86 0x15d43cd87cb0112 0x1f0c4e687a90af6))) (q (q (w 0x31d400140fd8f62 0x32943d6872701fa 0xe4e687a906a6 0x199207eca471481) (w 0x11d43da41778e96 0x27343d482b70f4a 0xdbc34487b10f86 0x15d44a286f90b16)) (q (w 0x8243dc89cd0f52 0x1e5c07d80f70ada 0x89c56587b10f86 0x230c494879b0f72) (w 0x3ec07c82090cae 0x1f0c2b680f701ea 0x1ea21a8c7970f62 0xb621c0c9cd06a6)))))) (q (q (q (q (q (w 0xfbc1118aef0272 0x89c1b685dd07d2 0x1ea407a83810112 0xd443e58003139a) (w 0xc2f78cd481eb 0x1a2665287ac8703 0xe0403989c10cad 0x15ec1a98689151a)) (q (w 0xd443e580f50f36 0x27343d480fb01f2 0x1e4a07ac7b10f86 0x1c0207cc0f5193e) (w 0x1f0c2b6858b18ce 0x3dc3cb80fb0f62 0x191464e40f781f2 0x17d41c087bf0cba))) (q (q (w 0xc07b85750f96 0x1ec43e180f50f26 0xe3d887c31912 0x2b3a07ac5ed1955) (w 0x11a45a040f78bea 0x3ee1a98c4081f3 0x1c0a1a8c57d1015 0x16045804381875e)) (q (w 0x1b662398ae68d13 0x20b2381c467161d 0x37c38b47278b0e 0x1dbe23e8a3c8e2f) (w 0x72a3c9c5a71609 0xb8427541cb81c2 0x1e5e2b8898889d7 0x2bc23cdc5ef15ad)))) (q (q (q (w 0x39c4ed47a5895a 0x1eb60718ba08f53 0x1c2a3d8c46f18dd 0x15d450d47b58ada) (w 0x1efe2bd89568f73 0x27e2399c5750e65 0x11b45b247c383aa 0x1c0e2be87028f8f)) (q (w 0x32e23c9c5eb0f25 0x126c49847cb8afe 0x20b62b88bc89017 0x24c61b7897b1595) (w 0x10c24abc57d16c5 0x2626211810d0ae6 0x139a4e0c98117bd 0x7d463349cd8602))) (q (q (w 0x6d430f815293b7 0x49c2c2846d165a 0x1d2c320461f8f8e 0x4340fa85730e97) (w 0xb1417682a093f3 0x1b24218842f0022 0x1a044fc815513b6 0x11b422785730ca2)) (q (w 0x187c2118585024e 0x1f1c257810d03ea 0xd3c2ac461f8006 0x19c4150434f8b4a) (w 0x1a0a150c2ed0d32 0x187c150834f0c12 0x10bc16282ed0326 0x15cc4ed86c90862))))) (q (q (q (q (w 0x12bc186820f016a 0x55400b81530f8e 0x1614093846d089e 0x82200bc0030846) (w 0x17bc4dc42a18226 0xbb61148590858b 0x31ea186c2fb0b91 0x1284176434f8bee)) (q (w 0x824618843085db 0x268422542098ae6 0x15e42c188968ab3 0x169615584488b23) (w 0x221c59f46098846 0x1a061ef8bca8ce3 0x1a0e01e813902dd 0x85a34cc0870d41))) (q (q (w 0x26862c38a6316e6 0x85a06cc0b701b1 0x20824edc07703fa 0x21624fcc5750af6) (w 0x280656288890902 0x203a2ebc5d70acd 0x21b250dc5790af6 0x286e50d881d0b0e)) (q (w 0x28f61bb837b1099 0x106a4cbc1f5132d 0x17ac4dc4acf980e 0x6ac0d9852495af) (w 0x7d45c8827e95cf 0xdc2577c2530b02 0xdc2578c029005a 0x162a580c01f0046)))) (q (q (q (w 0x8342e948f791ee 0x16841e585cc841b 0xf2c1e789348b43 0x315c3894b058006) (w 0x2c4e2f78b28961f 0x290a594c5f70b1d 0xc0214a438006 0x976001825c8087)) (q (w 0x1e8a532c00314c9 0xc30647a38006 0x1600180048c1b 0x1842309c0030c25) (w 0xc32846118006 0x194e00186528ca3 0x183a326c0030c99 0xc310460f8006))) (q (q (w 0x5e600181788c43 0x24d2596c00316b9 0xc5ac49358006 0x1e7e001879e967f) (w 0x281a001c0030c65 0x127c66546338a9a 0xf409c8170940f 0x2d66526811c9683)) (q (w 0x277a176c5f705d9 0x15143198b5d81c6 0x2d8e12c83c90ba2 0x18f6308863d0261) (w 0x216a5b2c38b07f1 0x17dc63f4b9186ea 0x2f26156844e9743 0x8825efc4991995)))))))) (q (q (q (q (q (q (q (w 0x124c22e4c07919a 0x28a2620c4250276 0x150c4ef4c558932 0x38c1e4863316c6) (w 0x4343ec4b6384b2 0xfc0b44c6790c6 0x9645b08b6298df 0x66429d4b6381c6)) (q (w 0x184431a4c758346 0xfc0514115822a 0x193431d812e8c6b 0x836199820c825f) (w 0x1b8263fc3330a49 0x112a644c8790012 0xbe41864c9b8aaa 0xc362af85c085f3))) (q (q (w 0x32762ba85771135 0xea209bc101026d 0xdc21d4c6490d5e 0x902324c82f057a) (w 0x117a357c17b030a 0x13f264fc13d056e 0x25342f44ca1835e 0x85449288b8994b)) (q (w 0x8c15d4ca784a2 0x32b6247845c9957 0x116a65bc10d02b1 0x12dc65cc45d005a) (w 0x2241104cbb8972 0x198e33181569987 0x2712662c0850d0d 0x166c4674cd5824e)))) (q (q (q (w 0x25ce2778972919f 0x335e05180870d0d 0xd646628ab70acd 0x41c01884410146) (w 0x62c25d815302ae 0x227c23984b9096a 0xd4c2064cc58fc6 0x2ba42284cd998da)) (q (w 0x336e263893495d3 0x1c0a66ec12702ad 0x4341014cdf854e 0x19044a2892a99c3) (w 0x562671c153021a 0x4340fa874b8e96 0x12ec2e04ce58ae6 0x46421e4ce7896a))) (q (q (w 0x12e425a818119d3 0x33b604282ba99d7 0x33be015802701b1 0x215c1bd8cbd10f1) (w 0x98e014826299e3 0x1d94679c0df0e65 0x1a0444388ab0ad6 0x7b40f78535091e)) (q (w 0x11940e281870302 0x7c40788cd699eb 0x33d40b3849702ca 0x21e41a98bc30f12) (w 0x215c1bc837b10d2 0x21e267ac1870302 0x1ef44c94cf786f6 0x12dc67a845b1976))))) (q (q (q (q (w 0xde442b4cbb8972 0x228a67cc86919eb 0x5742ca4cbb9976 0x12dc24c845d19f7) (w 0x2ea267eccbb0972 0x32ec67e81ef092a 0x12e40c384b70302 0x33f604480a29977)) (q (w 0x2b7625c84b715b9 0xdb267fc3530e61 0x2041114d0192ca 0xfcc2f44d03844e) (w 0xf7c2f44d059156 0x1e22683c4b70976 0x91c12882531a0a 0x88a682c4b70976))) (q (q (w 0x341440c8089044e 0x34260e2827f048e 0x3422685c47510ad 0x342c2c587010cfe) (w 0x15b465d88930aee 0x1a4a684ccf90ffe 0x228a349c4b70976 0x2062684cd091452)) (q (w 0x23c1114ccb9996 0x343e488827e9a1b 0x332a4b9c46712e5 0xdd442b4ccb84a6) (w 0x4342b98ce29a23 0x1ffc671c46d024e 0x1f8c67588871a27 0x34560e28cbb1126)))) (q (q (q (w 0x342468a8a351031 0x49c59589289a2b 0x257c380866d0afa 0x96455c4d178dee) (w 0x27b45e183bb0f12 0xb2c68b4d1986a6 0x21a468c881919ba 0x166c0e2885706f2)) (q (w 0x1bdc46f87010c8e 0x17ec45385690b16 0x12d40f683450a6e 0x61c0c081ef096e) (w 0x15f43f1847710f2 0x228c6848cbb1126 0x1ed43ff42cb9a2a 0xdec42b4cdd81b6))) (q (q (w 0x345445182cb1a2f 0xd142fa85368597 0x22ac67b84b5096e 0x34240f681ef0596) (w 0x33de42b81870302 0xfcc68ac37510d1 0x346e0c5818704ee 0x22ac67b8b7f1145)) (q (w 0x60468481ef0596 0x332468d42cb830e 0x12dc25d85e10bc6 0x33dc1bd88a299ef) (w 0x12fc4534cf790ae 0x342624f85eb110e 0x149c54eca9d0dd9 0x71468488570666)))))) (q (q (q (q (q (w 0x14d40f7889f08ca 0x162a68dc1870302 0x345c4514d1d8ad6 0xb2c67b8d1b1a3f) (w 0x348607387649a37 0x229c1dd83a513f5 0x347c2f58d090bd2 0x12dc25d88570666)) (q (w 0x91c44f8465038a 0x61c0f78d211a36 0xb2c67b85350302 0x7cc10e4cf78eca) (w 0x91c64a82071032 0x19fc33087ff04fe 0x5942b4858b0e02 0x228c0f788a70aee))) (q (q (w 0x6042f985350bde 0x32ec44981c5030e 0x33dc43c82cb08ca 0x346c3498cf89a37) (w 0x84a67cccf710f2 0xe43434b2b9656 0x332413b4d1f8146 0x228c2f185e107ce)) (q (w 0x33dc43c8d1b19f2 0x62c0c384b70976 0x224c0e28d1299ef 0x8ac40c4cf99976) (w 0x126c44387e319f2 0xb2c0c3818103de 0x6040f785350b26 0xa1267cc2cb030e)))) (q (q (q (w 0x834376867f0802 0x229c5d9887918fe 0x15f423281c512e6 0x215c24f888702ca) (w 0x33e4250889f09de 0x224c67b88ab0596 0x343440c49739976 0x91c12c82530f12)) (q (w 0x33dc45589731a1b 0x25ce1658cf902ca 0x17e4673c3b319cd 0x148443c84bf114e) (w 0x16944af86e518fe 0x215c2be8465038a 0x13bc24f88870846 0xb2c67c84a1113e))) (q (q (w 0x32ec4498cf71156 0x33e44b9886899f3 0x1c0433f8c8e92e7 0x33e667b88ab038a) (w 0x162c689c56d0ffd 0x15f4165846519f2 0x33dc4558cbb1126 0x9fa67cc9731146)) (q (w 0x346e380867f038a 0x1ffc691c56d040d 0x1e24047822503e6 0x228c68d824704b2) (w 0x206467b88ab12e6 0x162c380866119f2 0x224c2be82cb08ca 0x344c67b88ab1976))))) (q (q (q (q (w 0x228a165c9731146 0x21a44b98cf599ea 0x2240a542cb8596 0x21a24b9c0a304c6) (w 0xb442b837917ea 0x32ec0c38149028e 0x33744b94cf78596 0x61c23a837910d2)) (q (w 0x32ec4498577038a 0xb2c67b815d02be 0x27b413b415d90ae 0x62c0c383df1a0e) (w 0xb45fa415f982e 0x313a4b9c149028e 0xb415e4c4f805a 0x33de279893499bb))) (q (q (w 0x228c165816119f5 0x14d451a416182ba 0x6040f7815d1146 0xb2c0c38161028e) (w 0x5840a38cc91976 0x228c65d82cb030e 0x7644ce414782ba 0x20a4443415d9186)) (q (w 0x5863f187ff19d6 0x221a0f7c59b0b6d 0x33ac3ff81d919c6 0x8ac11688190fc6) (w 0x224c2fb889f0b2a 0x12e425b858f1752 0x265c2f888aa8597 0x1ffc0b08127113e)))) (q (q (q (w 0x8ac11688190fc6 0x12dc5d488930b2a 0xb2c453858f0972 0x2676330842682c3) (w 0x32ee12988cf0e42 0x117440c811f138d 0x2b7625c84b715ba 0x224c2be8ccb119d)) (q (w 0x237c389866d15ba 0x22ac2cd88310e0e 0x17f444f87ff0be6 0xb2c453816110f2) (w 0x20a43f14ccb8b1e 0x163c2fe889f1996 0x229c0b088790ffe 0x28a467541618596))) (q (q (w 0x29920b0c161110e 0x7d44ee42cb8736 0x338e152835c9997 0x1b323b2c3a50ec9) (w 0x1692469c59b11a6 0x167449a492f925e 0xee61dc835c99d7 0x5a4161854b1611)) (q (w 0xfc21685b5020e 0x1b0c4638ae312be 0x77435b86b50e7e 0x108c0a389fb080e) (w 0xeec3b2856f0666 0x34444348d2119b2 0x2c5c6848879114e 0x224c23282e10be6))))))) (q (q (q (q (q (q (w 0x215c24f88870932 0x1f8c2c984a1113e 0x14cc55b45b582c2 0xfe4041836f17fe) (w 0x21a41a98cd90ace 0x12ec2fc887906ea 0x12e417282e10316 0x1f8c2c988570932)) (q (w 0x147a299c5b502c2 0x1b0c374842d0582 0x343446787190e3a 0x18245458869023e) (w 0x15bc25f88d30e06 0x15f42778533114e 0x227c21185b51156 0x1284449888710ae))) (q (q (w 0x11943f18499093e 0x344443c42c182c2 0x14ce44f85930bfa 0xaf4530827919dd) (w 0x20c1b683710aca 0x61c1dd83c90f12 0x22ac17282e10316 0x33c11188188b6b)) (q (w 0x8c2278cd7024e 0xdbc36782a7057a 0xfe42e880830e36 0xd4c4b98cd91a1a) (w 0x166c29988690b6a 0x22ac43c88a70afa 0x164c2f885fd0bee 0x126c44988870846)))) (q (q (q (w 0xb840c3889f092a 0x5340b0846505ca 0x1fc43ff45338582 0xb046908b17114e) (w 0x319435f45b58a66 0x1d9466c83bb080e 0xdd458b8869114e 0xccc16081d905c2)) (q (w 0x584248853310ae 0x34522dac5b5110e 0x1ef4074873f18b2 0x16d4071878910ae) (w 0x130c26089348b6b 0xef429385a30ecb 0x19ec46f86e9123a 0xa1427b84f50cea))) (q (q (w 0x12ac2c08d050baa 0x34344ee43bd906e 0x1ffc4cc810d0ae6 0xef440c808906de) (w 0x7640b08465110e 0x22ac29983330582 0xd4c2b381f30b6a 0xdd443484b90976)) (q (w 0x343410643bd90ae 0x1244449897309de 0x5842328187077a 0x14cc16081d9029a) (w 0xdd443485b51156 0x20c3c443bd90ae 0xef41dd83c906da 0x215c1ba886906a6))))) (q (q (q (q (w 0xef669085b51156 0x12e61de8bb510f1 0x166c143891f1481 0x2ed44558bb3114e) (w 0xef443c853303b2 0x1c822dac8930582 0x20c41747bd98ae 0x229c41487fe8fe3)) (q (w 0xef443c88871766 0x33124b9c2c10a66 0x1a1a4fdc14d024e 0x224571c0a3183a) (w 0x1c8432389fb1032 0x14642da8a4101b6 0x224c160853303b2 0x166c4b981610922))) (q (q (w 0xef443c8bb3114e 0x33624fdc4b91156 0x124417089fb0776 0x347a170c16112e6) (w 0x16942a9836700e6 0xcdc35186cf0e7e 0x290452280db0e36 0x166c277857d0b6a)) (q (w 0x76442b82ab08ca 0x21a40b084911126 0x21e45d988a705c2 0xb0425c88ab077a) (w 0x34a2dac9730a66 0x23cc34380b7003a 0xf443c480ed0102 0x97440c85b50776)))) (q (q (q (w 0x229c17088690556 0x12ac172818b1766 0xb0429981d9106e 0x12e445583bd10f2) (w 0x25cc42b84911126 0x9042e1401d82c2 0x1634455818b0302 0x6060b084b5003a)) (q (w 0x4340fa817719a9 0x8ac40c87ff0b0a 0x221c0c088a70ade 0x125424d87e31126) (w 0x178c123889f0942 0x58400e858d1156 0x221a0c0c4b70976 0x3354449849108a6))) (q (q (w 0x19d433b88c3128a 0x21a413f858704bb 0x1ffc1f981d903ea 0x8b440c82770fc6) (w 0x178c12381810456 0x12dc25d88ab1712 0x742c6818b030e 0x94c5cb418182c2)) (q (w 0xb064d58158830f 0x20c2170c57d1975 0x1ef446743bd961e 0x9c15e44ab8afa) (w 0x4342b981768973 0x224c4438cd502ef 0x8b43f184950936 0x5840c082530b02)))))) (q (q (q (q (q (w 0x8ac40c87ff03ea 0x97413f44bb803a 0x7d425d889f03b2 0x1f8c3ff858104a6) (w 0x604115822d1032 0x81200ec161003a 0x13e42e6416183ee 0x183c36b4181878a)) (q (w 0xf161268b4e84bb 0x9fa25dc1d90a4d 0x167c2db453383b2 0x1a8e2cd8a408b6b) (w 0x15a42ba88f71175 0x221e0e68650906f 0x13dc09886210c71 0x95c12686508263))) (q (q (w 0x25ce5368aa08c73 0x7467a49ab89de 0x2c26072828093f7 0x1cca587c0db1891) (w 0x3c43c4873f03ba 0x1ffc2b680db01da 0x228a5a7c01d1146 0x30fa5c4c01d192a)) (q (w 0x9643c483e119de 0x9fc172818b048e 0x89c3f181d90d0e 0x15b42c587010cfe) (w 0x7445185750ffe 0x62e0448b4f15c6 0x62c44f85fb19cd 0x4c609885d28317)))) (q (q (q (w 0x62c40c8b890ffd 0x21e445389fb10d2 0x27ec68c88688317 0x162c2cd86f711be) (w 0x15d443c87ff0ada 0x62e0c5801d1146 0x1ffc0c58c951031 0x21a20c5c01d1146)) (q (w 0x62c45589fb02be 0x123442b415f90f2 0x62e0af801d1146 0x57c00e8d0b1145) (w 0x1cfc0708c4885cb 0x14ec67883450f12 0x230c2438675113e 0x27ec4348add10ae))) (q (q (w 0x21e40a384b5096e 0x62c3f182e51126 0x74451815f08ca 0x121c44f41478ffe) (w 0x21a434985f510ae 0x57c0a388ab13f6 0x51e00e88a310f2 0x112a0afc1d70f69)) (q (w 0x13bc520818b8a9e 0x9fc0a789c485cb 0x6c40da844a896b 0x228c68b81468363) (w 0xc24292401d803a 0xf9c5894147861e 0x9cc2fa85e68613 0x227225bc4ff07ce))))) (q (q (q (q (w 0x774293453b8a3e 0x1a4e08882028d0f 0xabe15781231269 0x117a099c1330c99) (w 0x2d1410f473f8286 0x42410147898b32 0x1ffe2d18b108fc7 0x174a40cc19302b1)) (q (w 0x154017485789ee 0x123c27f8aa8805f 0x21e6076874890d3 0x224e08181010439) (w 0x1c2377c1f70ddd 0x13fc656489f80ee 0x49c22848a3884a 0x29c03a8070914f))) (q (q (w 0x1fdc2fd880080e3 0x29e2ad843a80eb 0x2bca455c48f0875 0x109445549fb80ee) (w 0x63600e818c9157 0x26f2379c01d0de5 0x7447f49bd803a 0x8f600e823c91ff)) (q (w 0x27ba4a6c01d1299 0x7400449ef803a 0x20fe00e883e8013 0x307a56ec01d1875) (w 0x746524ae3803a 0x7600e813695e7 0x194209bc08b0445 0x13bc2984b11849e)))) (q (q (q (w 0x2d3e2ad85e09627 0x10ba5c4c0090dd5 0x9d40c64b978846 0x16411d80d684eb) (w 0x2434f405980fe 0x307e211843097ff 0x1d7261dcc4301ad 0x3ac391487990f2)) (q (w 0x21449c4c578e92 0x7840f3818c9273 0x144c16f80d898b3 0x9a40c640d99886) (w 0x7d4393426984de 0x282c19083f6994b 0x67c2e443f795ca 0x24fe0e2893e833f))) (q (q (w 0x1a5a656c1110409 0x243594cbb8012 0x335e2798524998b 0x339e60785631069) (w 0x173a09bc139026d 0x153c5504cef89ee 0x2d444a18c4099e3 0xf6c1f28b8899eb)) (q (w 0x173c28d827e99f3 0x166c2db89eb0c72 0x173c650827e99f7 0x2c96592827e9943) (w 0x339a682c4f70a41 0x134c0534ce7892e 0x1a72053cbbf093a 0x330422f4d07807a)))))))))) (q (q (q (q (w 0x250c22e4cc18932 0x342e1388adc9a13 0x34360428ccd0d3d 0x5c247ec5eb11f9) (w 0x45c5024d119956 0x345647388309a27 0x35a68bc07f1085 0x1f5268cc1bd0376)) (q (w 0x108268dc33d0682 0xf943ea4d1f868a 0x170417b841c9a43 0x169c2f783e71096) (w 0x349601e8842883b 0x29b2693c5fb177d 0x127421e4a6d89de 0x6e406b4d2989a6))) (q (q (w 0xf403f88f29a57 0x34be2508a489a5b 0x13a2698c03d0d41 0x34d621e8d3385f6) (w 0x303420b4d37887e 0xb5c16d82f70842 0x1bb2606c84b0b82 0x139c5c14d398cfe)) (q (w 0x13b422e4b838f26 0x213a69ec5cf1a77 0x1b6c2674d3f9766 0x15442e744cf8c22) (w 0x131466d4d41842a 0xf641f187d499b7 0x21ec5da88b09a87 0xeb41da8b889a8b)))) (w 0xc7462c8d109a8f 0x303c67381ff119a 0xce78276 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,231980319633811849511895247523618401842687926962634756),(2,1805979735667294212),(4,119860593524871),(5,1097756),(11,59488956659663841706005026728650768388),(13,130868802688602808906743815),(14,1040433780048076967),(23,59847953106111429574983815),(33,47189744013587044651344906969040527377),(44,8191336267255999881351),(56,129660504256460463764906003),(58,1157564199972110388),(83,77380587593330983257538729),(87,1270082716897075218),(90,1491011),(92,136905372737705),(102,169333179719730),(108,4868370109736605151514842136567958),(110,75264192600716641195188359),(122,1148557009375518910),(123,1148550411231920335),(124,13208413752811003355174),(125,140202162643094),(126,13245334269153927553118),(138,247607956756593339174915981316),(140,11544101029),(141,15302197413),(142,15302230181),(146,93696104699460626541625351),(151,262460819745340580137078677510),(152,4259615215139240485220865424843643496329175046),(153,262474118076966323544475885574),(155,7010591510957722427527),(160,9335137996365948010660),(162,819750800968704134),(163,13577312602189103489072),(164,1035923583082487942),(165,1035927981531652230),(174,170981641928745),(175,36574359943347429045436433),(176,1387172460864380964),(187,1400675013006606377),(188,1806001728584532012),(192,115457101795695841048797263),(195,314468205850073573737623715848),(197,108203399286036679835312166),(198,102266259734690),(203,15680218877804174147596),(207,9445872506202152607909),(216,108203214755541699262930991),(229,175925014814737),(237,136904701313193),(247,1711437685778710636),(256,12215279771),(257,20669964324),(260,31435797993673398306619428),(262,2576145827361938038853907807453232),(264,1396149973036613654),(268,1711436586065690677),(269,128150822743997068924469279),(280,1013428127752511638),(281,15975429841075831193626),(285,67103426629303556990222478),(286,105015844151461),(287,67),(289,2064573),(290,314474553079800153585719427120),(302,1643872141999194156),(305,101166278246535),(307,120897230824728158263427102),(308,860288145685758111),(314,9408699767386824523935),(324,136905372401833),(325,101165137199137),(329,13221773446),(330,126458200121478),(331,14161297542),(332,1859718),(336,11363716822490753155077),(338,15302492357),(343,144296839210555928168030771995941166981159),(344,12027664488512367419431),(348,126458200178887),(349,117661570228358),(350,126457663250566),(351,1144046262788145326),(352,11843278096073809494024),(354,1148557009174143198),(356,911158025127196106314228301833),(357,21104030009139818081447655068085469228),(362,15053020595190753755202),(364,13758644358),(366,13892862086),(368,4686036006804967055413),(369,14698168454),(370,7748766872050815147554488925798438),(371,119860593524899),(374,1139547611097129129),(380,1153060606586691772),(387,108203214755541699263078479),(388,1148557008301383839),(389,9150566960191495512184),(390,1153060608667254963),(392,129661352860747545828704270),(396,67103094659984316997820566),(423,139104932995301),(424,13208440776058102145091),(448,140754468872411),(451,194071587364914),(452,130568489947322884614144026),(455,77380661420845722727334094),(458,2353039321721917269672125079879748),(468,262472305979671133941301526556),(476,9298167939327006965956),(478,4612235519711112577072),(482,1720444884563640379),(507,633902378470176560832933511326),(518,8486502191235264528518),(522,77380144848956864486310063),(526,631425893449098665299302154399),(531,169333179736117),(553,1387164214124494889),(554,131407277514886),(597,4686036006804967112752),(602,792375321247374364508957253669),(603,9408924972110761615519),(604,126457663250575),(605,13577312604388730732585),(612,107599010100150317097787465),(614,13429734148748914294828),(615,2515296122367639844610651296153604),(616,13429788191944442740780),(627,1080994217999302828),(628,1135039063399170220),(629,77078319244940828349309135),(638,13503521126143398363182),(641,8892375605650314944687),(644,1117020816129425449),(649,1080995317645164718),(650,1144045712428294318),(651,1144045712428351662),(664,13577312605488242360361),(665,175929444253737),(669,111230030337156604477898832),(683,13171484235866900856880),(684,7261870196599025378302320429162534),(712,136354877857879),(720,14093884494345342246999),(722,886400735498763035597200875593),(728,1144052860663316666),(730,1711436585663037499),(737,1153061709319864508),(745,1720444884026638398),(746,4685968442362444513312),(747,9482775003198496850098),(772,886400735498763035597402202185),(773,27917680672),(774,2150190453584585897409895756611588),(775,1751958533056086060),(776,1823994134176776196),(777,1842008532686258180),(778,1126024165750956215),(779,1878069771875614773),(780,140754468610253),(781,3514653),(782,11843318661460032880688),(783,886396201694690895436865437737),(784,1769972931565568044),(785,3318029),(786,3481873),(787,15237560078127449128986),(789,3318043),(790,3416349),(791,13171484234767120597040),(792,3547421),(793,1720444882952634419),(794,828755250907365521),(795,13466582570659865747462),(796,1819524075560099884),(797,3252519),(798,252559716987521837668862312452),(801,3449129),(802,3481897),(803,3547433),(804,8191322755907496099974),(805,14499618272979467206722),(806,1783483730447679532),(807,14942340130748496445506),(808,1819512527466643500),(809,1842030525603495980),(810,124826092304153396034289690),(812,860251304059355168),(813,3121461),(816,3547445),(817,11474343214599618478088),(819,3137847),(822,3547447),(823,8191075032088930598975),(824,1026940575633997924),(825,11843278096073809510408),(831,3547457),(832,9445881516150522306705),(833,8560118013149324804231),(834,3318087),(835,13577312604388730732561),(836,14093884489946423025695),(837,97020650924106379396956198),(838,175928370511901),(839,3449161),(840,3514697),(841,169331569106989),(842,1097835),(843,11275386920),(844,139652406370430),(845,15301918820),(846,1097800),(847,16912531580),(848,17046749310),(849,14093884498193834369118),(851,1616862093469212710),(853,16107225200),(854,14362394710),(855,1548463),(856,12950091770787864870978),(857,12214911030),(861,3514721),(862,15436136550),(865,3416421),(866,3449189),(867,3481957),(869,2941225),(871,3449191),(872,3481959),(876,108203546837467422882455593),(880,15033483360),(881,15053047628335000698926),(884,3481969),(885,1097780),(887,1022575349041176426090307477557),(888,9664774160),(889,8523251547150365327510),(890,4686036006804967432230),(893,3121529),(894,118209849516195),(897,13208440776058035019846),(898,4169419053361137000486),(900,860285942903513120),(901,4464643554372395335712),(906,1153045214363123867),(907,3209981195945246973981),(915,1396163716932059167),(916,15385052987364913618985),(920,139103322128580),(921,38387859407305048609521695),(927,8560329705973257527431),(933,287233523141098282320751001608),(939,125352446599209),(946,2292182188181463838263381710028846),(951,13577366650332836864017),(956,9445881522748665897167),(957,10604298270),(964,7748501970111999375172974651818078),(969,1148557009912176828),(971,14020097521897922011165),(973,9408979020254294057170),(975,6247269392052798127521004754354180),(977,6247269392052798127521004754640902),(978,307042076661112988414421516332),(980,4612235521360111583261),(982,572017632325533727),(984,115466288296764196480933943),(986,4464643547771903016992),(988,4686017994055791935519),(990,25703202864),(991,4464634540572782354461),(993,4612208498112744235040),(995,13208364209366676987945),(997,14093884498193632993367),(1002,1117012568181407864),(1009,169328347815977),(1016,1040453574143000735),(1023,14093884494344268242975),(1028,9335137994716412084412),(1029,9335174030110769250472),(1036,89464532510089730620424200),(1042,136351724003448),(1044,563012082606710825),(1046,314474553264218049226603929629),(1047,1040453574143000726),(1048,1711436586065731685),(1049,136905372770487),(1050,8560329705973257527465),(1051,4686036011203080994878),(1052,38388007003766291043885087),(1053,77380144857964065217847501),(1054,12684951717),(1055,1148541615004549255),(1057,16644096120),(1059,9445872513899875238061),(1061,77380587633869427754893516),(1067,14093884491595489198127),(1076,1148550411634647238),(1084,88517128732700),(1091,14905478176593219559468),(1097,104465954168995),(1103,129660504256463213819019283),(1105,1148550411634647206),(1107,886400735498763035595321565225),(1109,1085497268072390852),(1116,175925551685661),(1117,14093884498194169839678),(1118,14093884498192089145375),(1119,175928370511903),(1120,1148536116574019782),(1121,3383607),(1122,14093884498192760234015),(1123,3416445),(1124,3121505),(1125,93696104730988573316472873),(1126,1071984270166614182),(1127,115457101809206640602046526),(1128,1153061708313116883),(1129,1616862093603905637),(1130,1860056471401062422),(1131,1116968033195065393),(1132,11437373172956055117855),(1133,1153061709319864540),(1134,140202162667679),(1135,3383679),(1136,3137917),(1137,4686036008453496561695),(1138,10134143006),(1139,3121521),(1140,2535603292889062664220725840937040),(1141,119859049816219),(1142,1148557009912430812),(1143,8707854063986484903988),(1144,1067421288924741684),(1145,1013411081899655304),(1146,108203214782563847118823494),(1147,1724945185656176744),(1148,3121473),(1149,1148548761762881695),(1150,1148557009912299708),(1151,633902378027486230457500319903),(1152,140204713124072),(1153,675609219109912606),(1154,1693419988264484963),(1155,2548021),(1156,9445881521099398504638),(1157,9408668240539762811030),(1158,9408668240540568117398),(1159,9335137996365948010692),(1160,2629941),(1161,169878707634208),(1162,279252317176627232),(1163,15827743316089871400992),(1164,14130642861308592652320),(1165,101712879058984),(1166,1720444884831944759),(1167,3137857),(1168,1148557008301686972),(1169,1616860993890975852),(1170,2629943),(1171,101712878960668),(1172,1396185707164614694),(1173,1387172460595945508),(1174,169328482099236),(1175,913635416363041401644981608521),(1176,64987068543702455215636534),(1177,1724947384947843173),(1178,262470492037476332793191841836),(1179,3088693),(1180,855785096552456327),(1181,107598678058756988312379428),(1182,139654620700759),(1183,175934679687200),(1184,101708449873960),(1185,1144046262788087982),(1186,3416373),(1187,101712006660136),(1188,101716167950390),(1189,9445872508950931939516),(1190,1148522920622260386),(1191,210560637861920),(1192,20737032224),(1193,3449209),(1194,4464643554372395450400),(1195,314470019275912684102266372134),(1196,299617157098894247123516391441),(1197,1153060607929073823),(1198,1013428126947205270),(1199,3383655),(1200,824256599484973119),(1201,123314603042287727034376258),(1202,950360688727212182),(1203,107900983300638041969311782),(1204,9445872500154973159629),(1205,828762947891413043),(1206,140204712927420),(1207,1153061707440586911),(1208,1008908029410410536),(1209,63477898215840277688793395428265082942),(1210,1387175209375014948),(1211,38388006967746290587664416),(1212,14429642782),(1213,101166009729078),(1214,139648111198262),(1215,4353679328514568093727),(1216,126451958226985),(1217,37783433390979284707196964),(1218,4612235521359775965220),(1219,508962286787174432),(1220,107598235332395619655786537),(1221,176479401320498),(1222,21476155440),(1223,122060489285782),(1224,14899929238),(1225,13355991174),(1226,38388006981251041686077478),(1227,4686035998005652791334),(1228,1630375),(1229,136901613240372),(1230,238052656472117),(1231,20871364656),(1232,255046176679795867854066466838),(1233,27649359904),(1234,571987392601571360),(1235,4686036008453496356896),(1236,15302271141),(1237,7748766872050815147554488925601854),(1238,522446697188950048),(1239,37783433305389451108974621),(1240,4685909874126006566941),(1241,13540387581146570522690),(1242,2271904730338006202848682145497134),(1243,1441221706256875551),(1244,1153061709319880926),(1245,38387896201690914952200230),(1246,76171182117838041390874820),(1247,1878069772278464604),(1248,126455112474729),(1249,107598936367221066481573924),(1250,11437512784544503603238),(1251,1396185707164639270),(1252,122060489285767),(1253,628940642055360348704992313486),(1254,1080994217999040653),(1255,4464643554372395393077),(1256,14020097521899197530204),(1257,9334998370482170421382),(1258,16711983273),(1259,1148557009375502556),(1260,8855464076159572877366),(1261,11437512798288398827539),(1262,4279923877417926819872),(1263,522451645192618016),(1264,633898146676441616215547707565),(1265,9445818464106941382829),(1266,1148555905367113890),(1267,4612235516959112167456),(1268,10920981455571303841800),(1269,14020088513050675388461),(1270,14899929271),(1271,77075810226508334890238102),(1272,571987392802897952),(1273,1080989263283986504),(1274,15975411826677053276198),(1275,1080989261941514281),(1276,139650191532151),(1277,11437512798288868728851),(1278,9482747975546707083364),(1279,1157562001888608368),(1280,131956697145449),(1281,79172421296209),(1282,9335097462319832473764),(1283,136904567087273),(1284,1396163716931960863),(1285,1153061709319880894),(1286,37783433377477281918033952),(1287,9408965508355497320607),(1288,89464237222577360865640456),(1289,4353710854812477997088),(1290,235303877705781),(1291,855785096552300595),(1292,1441214007326539793),(1293,136353804632183),(1294,1134986279256465449),(1295,1135044007711178792),(1296,140754200363177),(1297,11437512780696078565407),(1298,1720444885033213983),(1299,114852565098911132782731356),(1300,16712007849),(1301,124258908332187),(1302,175924612169745),(1303,14093884498192760496183),(1304,522465389222207519),(1305,8302025743298712887456),(1306,16712007863),(1307,9187523506974262820904),(1308,21476155454),(1309,1121500773102272671),(1310,14362288225),(1311,9445818464106941358256),(1312,14093884496544566927454),(1313,2150128559605231334346751075393563),(1314,2576175540341064627155384631164976),(1315,3137895),(1316,1121528813937500344),(1317,1121528813870391480),(1318,139650795937950),(1319,1044962122512515238),(1320,1121523316177813670),(1321,309519165813126866775161995317),(1322,1607853794636234860),(1323,1013428127752904902),(1324,123709756727494),(1325,125908847050957),(1326,9445881521098324426911),(1327,126449676247092),(1328,896317493198864519),(1329,13208332683068834390054),(1330,314470321470415540720478142508),(1331,108203214755541698256355366),(1332,8781695141208258961583),(1333,70427862038360933633769640),(1334,886403456061535570322036416582),(1335,9445818456959444705440),(1336,9445746393866908729503),(1337,1153045214430232671),(1338,9445818456958974943392),(1339,1148554810352263394),(1340,136904701681848),(1341,1044962122310688903),(1342,7010483411371250794591),(1343,1153061708313157822),(1344,9445800442560800989344),(1345,15906209933),(1346,8523224525002509566087),(1347,8855256897381701705751),(1348,38387564200847577482395680),(1349,108203214782563847118823462),(1350,1148541614467727510),(1351,38387564200847577482338336),(1352,38387564200843728252043295),(1353,828762947891413055),(1354,828762946816958503),(1355,111225861386506744800010288),(1356,9482639886410763649160),(1357,131951059410985),(1358,202864056467488),(1359,111225344855152481691631633),(1360,14093884496544566927422),(1361,1711437685778710620),(1362,9298239956233342033961),(1363,1153061708312854707),(1364,1071984270167023814),(1365,4686035992507624718367),(1366,14093884498194169970750),(1367,77380661380303427791585442),(1368,131949516365865),(1369,9297978755151536250903),(1370,14093884498192089202719),(1371,12483739827),(1372,14093884496545103724606),(1373,1080990362929848372),(1374,139650191056927),(1375,8855464076159304409142),(1376,1144039658134380649),(1377,1026907584580100126),(1378,125352446664809),(1379,1026920778719633462),(1380,9298240002412830990441),(1381,7785354762053523619990),(1382,9445818456959444811983),(1383,1153045214430617760),(1384,100066161918015),(1385,15301812341),(1386,633901773896658357116427010258),(1387,1148557009912447198),(1388,125352446599220),(1389,12282159156),(1390,77380587633858430155210914),(1391,309519165886913842518499336224),(1392,4279883343371878826016),(1393,77380661434355418943291554),(1394,1153061709319749822),(1395,13577312602188096593959),(1396,7261652348470038079608838326902822),(1397,175929444081696),(1398,1657386792460812336),(1399,571987392802979862),(1400,122060220457095),(1401,77078245444448234050519202),(1402,9445881522746920779935),(1403,633902378470194573580564201502),(1404,77078171589914098054824056),(1405,887298197705334927),(1406,13221855373),(1407,1044961022799544488),(1408,122060220211335),(1409,1044961021792911528),(1410,2576128491667288936085707345477676),(1411,9150589481488032718968),(1412,175926021431313),(1413,1144034165945630846),(1414,886403455877045606638934573126),(1415,175932666011679),(1416,14905446627756328017964),(1417,111225861386504545709457449),(1418,1144032515134251134),(1419,140204713124024),(1420,208924121661547),(1421,1711437685778686053),(1422,968387732626989206),(1423,1711436585662906427),(1424,1117010915759415416),(1425,9150584977888808198264),(1426,115464222261428491102175279),(1427,1148557009375576286),(1428,139104932995304),(1429,7261870196598804012851694345314342),(1430,519972560421519405021911862392804667146284),(1431,9298163434072474353694),(1432,11437841578103627202598),(1433,77380661380308928101482672),(1434,1720444884563615838),(1435,1720444884764835899),(1436,1153060609606778989),(1437,14020088513050675290157),(1438,175925820129311),(1439,1819512527466668073),(1440,8560118013149794607239),(1441,8523251546600273789063),(1442,14094172729670101811294),(1443,13221798022),(1444,7932955736241568268447),(1445,118207567093831),(1446,15906668741),(1447,1153061708313157854),(1448,1040457421293019305),(1449,9445881522748665594029),(1450,1148557009375428796),(1451,2271899778577775274351287710793772),(1452,1144039662496817310),(1453,981902380337037398),(1454,4280081508352888553503),(1455,31434358922440823179313160),(1456,25703202848),(1457,69825498357791),(1458,9371954918371362455710),(1459,31133566412661804285370376),(1460,15237582629114894598206),(1461,4686036008453496299552),(1462,140204444623032),(1463,1148554810352263390),(1464,77380661366798129219485894),(1465,2941239),(1466,163281637867552),(1467,14093884496544365264951),(1468,1004420922859913246),(1469,140754200436967),(1470,140204444623079),(1471,140204444623080),(1472,10920940888539705516040),(1473,77078356174462170833584300),(1474,1148557009912316094),(1475,122060220809399),(1476,119860593524788),(1477,1040449725516660871),(1478,108202698242201285109932073),(1479,1080983771162443888),(1480,136347495702615),(1481,70126220951332925597876358),(1482,15436906723),(1483,107598678076773038438522916),(1484,950363987329343638),(1485,1396198901773951014),(1486,14093884498194169970782),(1487,1153061709319905485),(1488,139104932995241),(1489,631424986680919934991791931550),(1490,1396172513025081391),(1491,140202431144134),(1492,130857454854370),(1493,131407076188294),(1494,13355991191),(1495,727939573918184966781059522583),(1496,169332575756341),(1497,139104932864184),(1498,140204444491960),(1499,14094316844858177691710),(1500,9335178533710866424028),(1501,628929761796811335630515847318),(1502,6789158515682472804392),(1503,9445872513900143747292),(1504,77380661420841873899577478),(1505,123709488251039),(1506,14056855885013754445856),(1507,1724948484660822108),(1508,886400735277397600362601693191),(1509,1153054010859307153),(1510,136905372786872),(1511,139104932995256),(1512,968382783885336742),(1513,1148554810351878313),(1514,126458804101254),(1515,1035946125889290374),(1516,101165741252743),(1517,14093884491596093440062),(1518,968375085692944519),(1519,136904701305001),(1520,8855193826645483528232),(1521,1062977070912282788),(1522,1148554810352246968),(1523,1121526065091354820),(1524,14093884498192559169598),(1525,14430027926),(1526,136905171460325),(1527,14765711556),(1528,1153060608667295932),(1529,13245334269154263154750),(1530,118210789040263),(1531,107598678099293235598630948),(1532,3088695),(1533,1126026915805282482),(1534,123709152665796),(1535,1135026966690889852),(1536,1148557009039925468),(1537,9445881516150320914622),(1538,1153045214564942009),(1539,71939646596753318401589398),(1540,1153045214564941983),(1541,140204713017569),(1542,5192925808548567145361565156081878),(1543,8523224525002509721750),(1544,9371954918370355814558),(1545,1396180210076278806),(1546,9445881521099398504670),(1547,17114521759),(1548,1013431976714305617),(1549,1080990362527146057),(1550,968375087236456583),(1551,107598678058758090038738980),(1552,9445881514501254799550),(1553,9445881516150522241214),(1554,633893310382754741953678794902),(1555,1873563973359403112),(1556,36574359997418662120390673),(1557,9445881514501254660255),(1558,238052052475954),(1559,9445746397715132317841),(1560,2924853),(1561,122060220809351),(1562,118211594543254),(1563,226507180384306),(1564,4686022498754260090912),(1565,594283460661206683532781674646),(1566,15348159470078624301064),(1567,122060220711095),(1568,1071983720276615337),(1569,131957436235919),(1570,4353710854812276621334),(1571,1441185968370745361),(1572,175930383532063),(1573,1067479019526881445),(1574,1720444885033271351),(1575,118211594215559),(1576,140204444549345),(1577,138003609215111),(1578,16711999657),(1579,88512699531280),(1580,1085469776657326242),(1581,136905372737720),(1582,140754200355045),(1583,16711614569),(1584,136905372795105),(1585,13577312605488242302993),(1586,29058531360),(1587,8412679160296561352741),(1588,122060220784775),(1589,1441205210763886623),(1590,14899929223),(1591,6789194545579406164113),(1592,118211594469511),(1593,572025877991522335),(1594,8892402627796626940069),(1595,11437553347727475515414),(1596,1148554810352263352),(1597,140754200436965),(1598,17181909161),(1599,111225344864159682557190192),(1600,545000433077641269),(1601,118211594469559),(1602,1855549574849921128),(1603,36574359997418663529668637),(1604,1008926177124515936),(1605,1945624866401976412),(1606,2535600817613557697240532544880676),(1607,175930383720496),(1608,9408852908469007302810),(1609,1153061706366836926),(1610,66527433252917),(1611,175926021447709),(1612,8892344050210917433480),(1613,108203214782563847118413862),(1614,139653412757623),(1615,8560329705974398263431),(1616,63478060952964682481485132554750771262),(1617,16712081577),(1618,1396163716932083743),(1619,4353679326864830865430),(1620,633902075796053850299794063534),(1621,117661570228361),(1622,11363716822490753155117),(1623,1153060609606910157),(1624,1044962122512236653),(1625,136904567095465),(1626,124825944802264998271008806),(1627,89464348029142593159110664),(1628,1071984270166999175),(1629,981897982156013608),(1630,15101255839),(1631,131406002446470),(1632,75264155684703894810968198),(1633,968375087236792486),(1634,981897982156128310),(1635,574474002033391384641664237702),(1636,17181909175),(1637,4279923878517639774240),(1638,139104932864183),(1639,1616862088905793574),(1640,139104932921569),(1641,19931766820),(1642,93696104915640006664953897),(1643,111225344837137533896097839),(1644,126458737123534),(1645,2535581007852476998544656895000622),(1646,126457663250599),(1647,13208765042928458195045),(1648,169331569106985),(1649,125359091237068),(1650,31435797800010367656861704),(1651,4888635188481643106590171373781142),(1652,8707908163813707710632),(1653,2535605765745535260714062871642156),(1654,963883583311110295),(1655,115457101795695841719599151),(1656,14093884491596093481022),(1657,38387859407305048609513501),(1658,76775645023141753464930473),(1659,18777597050402363529304283675741339692),(1660,1013432525396369460),(1661,67133762608537995128238393206078578794),(1662,968375087236645000),(1663,139103322169540),(1664,8191322743814277611670),(1665,855784545857093791),(1666,111225861386506744799559727),(1667,11342520392),(1668,628946084066479763372562038950),(1669,633902378470293655521213210786),(1670,1121520014555537532),(1671,20737146928),(1673,9335097462319832473769),(1674,1661896990164656229),(1675,136350113390712),(1676,8191142590481790394518),(1677,9150598490336890331256),(1678,1693419988264484965),(1679,9445818456959310102673),(1680,74961702855362755492569208),(1681,169332911284274),(1682,136350784364664),(1683,9335178533710396661980),(1684,9335137994716478775460),(1685,67101913924231918769062030),(1686,1013411082570817671),(1687,1121528813467402409),(1688,139649319247998),(1689,1135039063399112876),(1690,623994323909329235073576566948),(1691,76171182117838041390612644),(1692,3023169),(1693,1044962122310926447),(1694,7748454942596971277128920061624382),(1695,1139547607271211080),(1696,945879886451055143739527192598),(1697,9408956494009484279928),(1698,9187559513781452013664),(1699,1139534415615606836)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2506352,get4 s2506352 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2506352 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3412592c2571649 0xaac3814d05839a 0x352628582ba9a23 0x310e06b8c430bd1) (w 0x1a826a5c07f0d65 0x29844c94d4d80fe 0x5bc0db814a9a9f 0x974266414b82e6)) (q (w 0x354619d87d484bb 0x238655188e1145d 0x298a6a9c33f0841 0x21434e4d558d9a) (w 0x160c2c388149aaf 0x356e1398a3a9ab3 0x357607f810102d5 0x2f6a6afc56308c5))) (q (q (w 0x7041114d61948e 0x358e09d8c4119ea 0x286219cc3390a49 0x187413f4d6581d2) (w 0x7940ef818c9acf 0x35ae07482869ad3 0x35b61d683b50fa9 0x2f6a588c2491621)) (q (w 0x7745444d6f84b2 0x35c64a18bec9513 0x35ce40a8ccd10e9 0x1f026bac22d1769) (w 0x3352694c0ff1a52 0xaea6bbc66d04a6 0xc8c4e54d79804e 0x220a6bdc50f0642)))) (q (q (q (w 0x206a6bec4950936 0x2b926bfc8130936 0x2b962d385e30642 0x31fa65fccbf1725) (w 0x6fc1114d818dd2 0x36163f187a29b07 0x160c2d24d878cc2 0x222c23e88ac8b4b)) (q (w 0xa6014845e9b13 0x1e5424181410f65 0x362e23280ff020a 0x339a6c6cab10fad) (w 0x357409d8171012e 0x339e286845c812f 0x35764af88df05c9 0x23aa6c7cd0908bd))) (q (q (w 0x364606b80d107b6 0x1f026c9c10d1115 0x362e244814d1b16 0x30926cac0090d39) (w 0x8d410e4c2587ca 0x339a6cbcc59046e 0x63200ec18d003a 0x16ac28185c909b6)) (q (w 0x2e5a281c5c50ab6 0x247c3194b9788da 0x94c4d2828119cf 0x33a40cc843c9b33) (w 0x17341268a649b37 0x237c5a24a658ba2 0x9b61368274968b 0x2f8a13ac8df1239))))) (q (q (q (q (w 0x1c845ed4be3891e 0x144c5054d779aee 0x1704540884a9b3b 0x155e2ab8bf69503) (w 0x28a6cfc2690de5 0x9fa6d0c22b0102 0x9e26d1c7290cee 0x193c31c427982fe)) (q (w 0x17042ad8ce89b4b 0xbae17587a49b4f 0x36726d4c2f71095 0x8d41204d9d95ca) (w 0x36a66d485c09b57 0x28123dec7bd1541 0x22420cfc4e1033e 0x12bc2588aed125e))) (q (q (w 0x107c1da8cf8925f 0x2bb607685f90842 0x33da286c50d14d1 0x30ec5074a6989e2) (w 0x319261dc2730102 0x4241024c6583b2 0x36b6687820299ef 0x81a673cce713bd)) (q (w 0x19dc46f89450c66 0x81a6d7c27f0cea 0x36c60fa82531a1e 0x24e26d9c0391085) (w 0x2046a54939844e 0x1a0e11386829a97 0x26223bcc5ef0ef1 0x15fc2d0498988da)))) (q (q (q (w 0x1a062fa86808b43 0x2d024edc58713b5 0x15d45ce4b41844e 0x27462b489d09b6b) (w 0x31da4fdc58713f5 0x4146944c778b02 0x2ec62b68bb09a53 0x18226dbc5730541)) (q (w 0x11bc54b46098b06 0x233e2be88ce9b73 0x229a66ac58519a9 0x15c44f548a78b0a) (w 0x7f60fe889e9b77 0x1c20c0c57d0301 0x15cc6564071869a 0x32b62b885bc913f))) (q (q (w 0x24c2513c56f144d 0xf843f84931841e 0x35ee2858d7a9b7b 0x1d9266dc4ad19b5) (w 0x15f46ae4765895a 0x29a62578a689abb 0x1e22172c57d05c9 0x119c2ab47898abe)) (q (w 0x5e08680168aaf 0x35da146c28d055d 0x15f453242af8b02 0xe2c3800294cb) (w 0x7f2304c46b0c11 0xb7c02c41fd869a 0xd362b88cfa80b3 0x29ca548c0df1521)))))) (q (q (q (q (q (w 0x15544fa4a7381b6 0x13bc5ed89570e42 0x122c23c889492af 0x33ee1e88d6e93eb) (w 0x35de2d483ad1819 0x36fe46c866719f5 0x5a6e0c90719a9 0x36fa00bc95f0c8a)) (q (w 0x157c1124dbf84a6 0x34861ed8d209b87 0x210a6e2c47302a5 0x339c1404dc78026) (w 0x31dc1b2870299cf 0x1c8438d866d0d9e 0x11245b98c769b93 0x37245ed836106c6))) (q (q (w 0x94c21184ef08ce 0x12442858ba89b93 0x8d413b4dcb884a 0xaba11ac6af1b3a) (w 0x34ac4e542af84a6 0x19b43688b2a9397 0x19a2352c6a90d4a 0x62c55046a98dd2)) (q (w 0x34ae2fb8b7a9657 0x1f726e6c7570fad 0x37363ab8dcd0902 0x2f865588be11b19) (w 0x106a6c5cd8b0f29 0x87a6c6c3ad07b6 0x20f45f14dcf8ac6 0x31644f0801c907b)))) (q (q (q (w 0x223c234889a803b 0x374e04586a09ba3 0x11a6240846910a5 0x11a442884751105) (w 0x1f3427f845c88d3 0x33d26eac101020a 0x1fc3754cf58382 0x37660398c769baf)) (q (w 0x11be42c846f10a5 0x376e3e784850ff1 0x377608689450405 0x1a4c10181130f3d) (w 0x20f44044ddf8ae6 0xcf420c483d89a6 0xebc1db8cba9bc3 0x37961ba87f69bc7))) (q (q (w 0x236a0a8c1510405 0x882423c5a7108e 0x285a6f3c1030202 0x33ba50bc207048e) (w 0x379c6cf4de984ae 0xf9402b80d69b3f 0x37b647580d09bd7 0x37be26f82a30881)) (q (w 0x1f520bcc17904cd 0x331a133c3af076e 0x264c41a4cc78276 0x33d462048358532) (w 0x159456a830c9883 0xa7c49d4cf58abe 0x81a49dc1131b6e 0x18645c44db783ee))))) (q (q (q (q (w 0x7546d84df1959e 0xd8c59b81309be7 0x94c63b89c700f6 0x31dc5d789c68263) (w 0x156c2cc8d3c975f 0x37d62b282249a7b 0xa8c17380090525 0x43408480029bef)) (q (w 0x216423f88509bf3 0x93459f49f793ee 0x37e259fc2870502 0x37e610780b503ea) (w 0xfd628583f515ad 0x37ee1d783b71711 0x2eba6fec2390481 0x12ea31dc64d0c76))) (q (q (w 0x170421084bd064e 0x2ebe02a8d908c9b 0x81c6c285511bd1 0x7640ee872a9bd3) (w 0x23cc52682409bff 0xa4c5a6803d0b8e 0x157c0ff87311882 0x379c60789650446)) (q (w 0x1aca4b2c13b0766 0x1540334c419762 0x380e3308bb09c03 0x20d2092c07b0249) (w 0xe0419f82e70012 0x17ec1d98421159e 0x365c04b4835892e 0x4ec11388350a06)))) (q (q (q (w 0x25e2fd83b3092e 0xb9c14b82930e61 0x2b3c1c0833f0012 0x140e2fd83b30842) (w 0x1cc2371c6530dc5 0x365e2ae8835854a 0x10846068e058c32 0xecc2fc809d0922)) (q (w 0x381e6958bb319a2 0x28c0188cd302b1 0x382e00987a29c13 0x114a687cd0f08a5) (w 0xd541ae4e0d83ea 0x5da708c3af1c1f 0xd542b3417783ea 0x136c0cd853c9c27))) (q (q (w 0x9da26dc3150337 0x2e0a70ac17b02fe 0x2d341ae4b839b56 0x19842294e178b82) (w 0x4345cb86c91c33 0x284270dc1f50ae6 0x37da365ca630d96 0x29e5df80a70b52)) (q (w 0x28460828a770f6d 0x213a70ec3b71615 0x15741ae4e1f86f2 0x388e6ee86f89c43) (w 0x26e2618cc310405 0x136e2828ae309b6 0x1cc2712c3d91829 0x3c42814e27852e))))))) (q (q (q (q (q (q (w 0x38ae1bc885e9c53 0x10c2716c12714c5 0x1214087c10f053e 0xebc1db8c889c5f) (w 0x316420a818c9c63 0x134c2ad85ab1a26 0x2e7c42f4415893a 0xde4689c3811b2a)) (q (w 0xecc07b8e2a9c67 0x29e20a80a69c6b 0x24841aa8dfd1921 0x36ac64944158766) (w 0x16926fec3e3082e 0x306c2374e378aaa 0x4f40f8816888df 0x274357811d046a))) (q (q (w 0x108404d829701e2 0x211c490896f0f36 0x306e1d985a71b52 0x306c3b88a310f31) (w 0x169c6d4896f041e 0x25ec60d4e398766 0x27471c8dab043e 0x33d42108ad30126)) (q (w 0x169c6d488471242 0xdc39c4c1b8766 0x19043c081591c02 0x15cc0868ddd1462) (w 0x1fdc370809f013a 0x169c6d488730b26 0xc043ed887b03b2 0x33244084cf591b6)))) (q (q (q (w 0xfd470a4cf599ea 0x31f42c78b83094a 0x2a021facae51992 0xecc703809d0b4e) (w 0x15743984e079766 0x38ee0eb87169c73 0x2ecc71ec09d0a05 0xecc7028da89c7f)) (q (w 0x390624d8cd09c0b 0x2fc42e284351c71 0xb9c14b4bf18766 0x2fc65f88cd09c73) (w 0x27d442c847310a5 0x1f5c23887de93eb 0x3672721c9f50fca 0x24844238dab0d5e))) (q (q (w 0x3832723c3b31c8b 0x1b52724c6d50cc2 0x37047064e199c32 0x387e1bb8e1e9c97) (w 0x3e25c0c0371701 0x3e62b58b97029e 0x213a0f1c1e30319 0x13bc07c4b97891a)) (q (w 0x257c37c86c31b72 0x3e637f86e90dee 0x171259cc5991671 0x49c6ae4e219c42) (w 0x393e1238ae49c9b 0x36e20bcc1b502f1 0x1bdc46f8a411672 0x369a0dac6ff0dd2))))) (q (q (q (q (w 0x11146dc84bd0952 0x73c1434b398b12 0x2c0e581835c9b4f 0x18ee2e981b30c75) (w 0x3fc0808c6f0de1 0x12bc29d4c6f800e 0x154350453b895a 0x206c243880c9ca3)) (q (w 0xbdc179843a9ca7 0x121c3b34347868e 0x11d442f4e558eb2 0x11d43f94e579136) (w 0x22e43b94e598ff6 0xde43f94e5b8e9e 0x203272fcc951cbb 0x270472f8e6186f2))) (q (q (w 0x2740498bba9cbf 0x275c18686af0b56 0x202626988091a4e 0x1cea5ddc3790fad) (w 0x2eec614872d1bba 0x15e4569858b0df2 0x202428180f101b6 0x17ec1d9850301da)) (q (w 0x20264e08e1f1cbe 0xde43f98ddd10a1 0x15e4569858b0df2 0x20245f08c299776) (w 0x169c4c6864c9cbf 0x63c175464d83b2 0x36e429885a1079e 0x217c27781b51672)))) (q (q (q (w 0x19fc46f86e90c9a 0x162c38086f70dfe 0x21643f981d90ada 0x16cc11f83790fae) (w 0x10a41d98be10af2 0x6d672f8e1f1012 0x112c2d083c50519 0x237c26184c10e06)) (q (w 0x162c37b80f912be 0x217c2b5842309de 0x1f5c42c885510a2 0x20245f0857906f2) (w 0x3e670f81b50bde 0x37dc21d85610e61 0x3b420c83e507b6 0x14c43be84bd064e))) (q (q (w 0x237c3748cfb1b72 0x7641d986f70dfe 0x15b43f9428d89de 0x217c2bc828d0b16) (w 0x3e41bc87d710b2 0x12a45f081b50bde 0x3e670f85891012 0x3e40dac37910a5)) (q (w 0xa362f78e4681f3 0x206a175c08b0449 0x1df2260c80d1a22 0x19363c587911a22) (w 0x20262fd8e351c65 0x1e446a86751891 0x3b4404877d07a2 0x26361bc850301b6)))))) (q (q (q (q (q (w 0x31dc1b18bdb10b1 0x1c0437b866d11be 0xde42bc856d0b16 0x1e446a4b3984a6) (w 0xd845ed4c4987a2 0x257c46f88590e06 0x15ac2c583618dee 0x214412983790af2)) (q (w 0x387c4c6828d10be 0x2c3c281498d86f2 0x15ac2c587010cfe 0xde43be857910a2) (w 0x387c404850301da 0x387c1468e2a9b73 0x298c34e4e339b72 0x13046818939023e))) (q (q (w 0x91c12c85cb0c9a 0x15e42c586f712be 0xde41b044c18ad6 0x15e42b584c10b16) (w 0x13061bc885086c3 0x26346dc8e3306c2 0x349a1b0c46901f2 0x146469483b3014e)) (q (w 0x37dc1738e26814f 0x17bc6fe84150012 0x138426f83b31242 0x387c71582e79816) (w 0x17ec053441586c2 0x20468388f2814f 0x203467d82270efa 0x10541bc8b3910b2)))) (q (q (q (w 0x15e42c586f711be 0xd8470f80a70ada 0x29c427441581f2 0x1692270c46f08ea) (w 0x13bc4af88df19e2 0x138420a8e5c8c9b 0x3e607c836106ee 0xd8640485ef1835)) (q (w 0x213a07cc0f90369 0x9fa20ac8730902 0xafc6af44e184ae 0x387c2e583609013) (w 0xd8c59b863a86c3 0x31dc4e38253113e 0x21543f9885f03ea 0x11141b0837910a2))) (q (q (w 0x198446f814d01f2 0x162c38086f70cda 0x18ee6148ad30af2 0x24861138d5712c9) (w 0xde43d3880d012e 0x387c07c835f06c2 0x90204bc63b1852 0x50c175463b8312)) (q (w 0x259612c8ce685d7 0x2b0c1b08ac107a2 0x2b6428180db01da 0x37345008e1f15a6) (w 0x12043d34097812e 0x382c34e43618f66 0x8fc13f82570fc6 0x21640ec867f10aa))))) (q (q (q (q (w 0x1984173885f0fae 0x2f842bc858b0e02 0xecc41e87f30ada 0xde404b8e1f01f2) (w 0x1c844838130907b 0x15b47018df31762 0x4c4490880c8263 0x1fcc42c82e710be)) (q (w 0x534222837910aa 0x3e404b8e1f014e 0x39247164097907a 0x4c65c8887c81f3) (w 0x4c241ec0e713b9 0x94c7254921812e 0x21443eb87f310be 0x163c490498d90a6))) (q (q (w 0x21641e082ae94c7 0x213c3eb87f310be 0x372443d42af90a6 0x21d443987f71102) (w 0x17ac2fb82af06ea 0x25c2c38a630262 0x298e1ba880c855f 0x248451a8b379022)) (q (w 0xdd43ed42af855e 0x21d407c88729673 0x2e4659c8de506ea 0x1fcc6898e4f1c95) (w 0x2e4442988510fae 0x129c25285f70b96 0x333c7164b91855e 0x21d44398881024e)))) (q (q (q (w 0x2e446f28b3906ea 0x332459b8b91131a 0xabc25384a50bee 0x129e67a884a855f) (w 0x263604b8e3f0fcd 0x37740eb80371879 0x2cde4458743021a 0x3c44c684791c7e)) (q (w 0xfea4c6c0970a06 0x1574076883505ae 0x35dc60684170842 0x14c21fdc3b31c0a) (w 0x1b940ac8989059a 0x1b344af86470d86 0x13bc0ec8d110daa 0x1f9c45a88ad021a))) (q (q (w 0xa341fd85f91116 0x2634721809706be 0x38fc252428d855e 0xa3444b82cd99a2) (w 0x216a146c2af012e 0xabc04b828d059a 0xa341668802851b 0x2482146c097055e)) (q (w 0x38c2157c28d1a56 0xabc42784a707ea 0x169c490858f08ca 0x39c0748722859b) (w 0x1fcc4c3885887f7 0xfec1ba88510fae 0xa5c5c183f71c02 0x273416d809d013e)))))))) (q (q (q (q (q (q (q (w 0x211c4258da91c2e 0x164c157835f11b6 0x27e16685a71242 0xedc1fa83751b29) (w 0x18ec04f43f5875e 0xb341fa88470b8a 0x27e49082af0b4e 0x39c143891108a5)) (q (w 0x7d40ec876d059b 0x223c3f588211162 0x332404f8881100e 0x1d6204fc2af1242) (w 0x7d453143f586ea 0xfde0ec83f5059a 0xfdc1fdc3750fe5 0x129e1ba885087ef))) (q (q (w 0x94c66543f787ee 0x206c086857301ce 0xfdc44488010ece 0x18ee1ba87d687ef) (w 0x24841578cc907ee 0x7d468743f7813e 0x1fdc408864784a6 0x7644398cc90e47)) (q (w 0x27c1fb87db10f6 0x1e0204fc2af1242 0x9641fbc2230102 0x1c14687811f048e) (w 0x1e02425c1d903e6 0x236e12382591476 0x368c13f82cf0581 0x236c160c10d090a)))) (q (q (q (w 0x220443987f71096 0xb3e3ed81d90bd6 0x204412982c10fed 0x21cc2f58881059e) (w 0xabc43d81d9109e 0xb3e490809f0fb6 0x21cc167822b0e45 0x21ec0ec85eb1102)) (q (w 0x248404f87db055e 0x1c8e1ba869c859f 0x212e3f582530fa1 0x182a46dc37510bd) (w 0x2f64355460b8e52 0x26361ba82ce9223 0x237c51d82470c65 0x7d43be8675101a))) (q (q (w 0xb345b1828703e6 0xf040ec875901ce 0x1f5c3f9885f10b2 0x17ac167898d10a2) (w 0x27e49082af013e 0xd7c2fc8b7b1c0d 0x261a157c09f051a 0x3814401842101b6)) (q (w 0x222c04f83b3115a 0xb3e04b82af0fce 0x140c0788b371005 0x25c3f3888b090a) (w 0x27c04b82af10b6 0x1c5c40e42cf859e 0x345c41287690f1a 0x2ebc5a14921812e))))) (q (q (q (q (w 0x2074123878d0e86 0x36c46d680df01ca 0x7644218769130e 0x25c4908573021a) (w 0x964160492183b2 0x200c49080ed0f1a 0x17bc45688b503b2 0x222c3f382cf0bf6)) (q (w 0xa3404f82af10b6 0xa8431e409f812e 0x27ec10a807b0ae6 0x7d43368661138a) (w 0x116418e851280f7 0x15746e18373037e 0x14ea0dfc5e50bce 0x2272146c89d0666))) (q (q (w 0x17ac2f888a5141a 0x2212150c4b3095a 0x29e444e88a51052 0xb061158c79162e) (w 0xb3e42a837b10ed 0x11661a98089151a 0x2f7c3f082c10ff9 0xd4c54642c19122)) (q (w 0x116416088a08a27 0xb064548867102e 0xdbc22cccdd0445 0xd4c2c980fb0bba) (w 0x224222822b13da 0x14ee2b6858a81f7 0x3ec450837b10a9 0xb04454881710ce)))) (q (q (q (w 0xb061ef89ec81f7 0x1bec2c5463d902e 0x3ec31e88768df7 0x1ff207dc8a910ce) (w 0x12cc10c463d8432 0x24864638885895a 0x1a524c6c35306d5 0xa3442a4695983a)) (q (w 0xeec2e9428d88ca 0x27361118d01048e 0xeec448845706e1 0x12bc25985d31542) (w 0x15944cc836e93f7 0x27344fd8247043e 0x227414686e511be 0x33345e78877146a))) (q (q (w 0xa361158089095e 0x313c18d84570579 0x159451a836d06de 0x26661158089043e) (w 0x174c38c88c70c79 0x91c25784b3095a 0x18f614688a51332 0x22442be8bf30899)) (q (w 0xa9c51a846508ae 0x12cc31e83bb06e2 0x47c04484b1095e 0x1c62226c999048e) (w 0x11343fe89cd1242 0x12bc115828d114a 0x1a54051428d8112 0x123442a444d8112)))))) (q (q (q (q (q (w 0x2cd438d89530b16 0xd4c2ba836d0776 0x2244a387fd0ada 0x115e40b828d1142) (w 0x96464b891f0b9d 0x12cc07687870ec6 0x22842ba844d095e 0xa3445082cf051a)) (q (w 0x2aa2146c81708ae 0xa3407d42cf8a02 0x2d8c3bb40fb90ce 0x27fc5b1878e851b) (w 0x9440ec87d0889b 0x115e0718281050e 0x15240fd8cdb0b6d 0x109422e811f0426))) (q (q (w 0xf343fd84ed0ff2 0x173c677883107a6 0x166c62685811542 0x17cc2fe88071002) (w 0xf1c20341fb84a2 0x194c66d8963078f 0x152c2ce82130242 0x16f458f87c30aa2)) (q (w 0x230c12880df0f52 0x1aec33b88c70cea 0x4861d288b90cfa 0x26443fd85d917d9) (w 0x84c03987f5024e 0x15242a18c130e4e 0x200456f87f90242 0x1fdc46288070be2)))) (q (q (q (w 0x230c46f88c703f6 0x94445c86750cee 0x240a0fdc7fd01be 0x13b42e787f306ea) (w 0x1cc09387fb17da 0x230c46f8c130426 0x150c2a482810cea 0x12c62b787f90a8a)) (q (w 0x201c60b83fb0fe9 0x8b43e784b104a6 0x1fca258c7751336 0x258c20381470916) (w 0x1ff411f865319b6 0x150c12788ca8a87 0x2c7c2a8854b0b3a 0x1ba435d85b90b7a))) (q (q (w 0x19ec33e88c3118e 0x1f0c14386750cee 0x201c2f8880103b2 0x39c1d284b116d6) (w 0x8b43e7899b03f6 0x3462258c23f0b1a 0xb4108814500e6 0x109422d845d023e)) (q (w 0x20c41dd84ed0ff2 0x237c4638c4d0b9e 0x1fec33a86771186 0x16040ec84ab04fe) (w 0x201c400859b04a6 0x1fdc2f985fd01da 0x266c0fd87750962 0x8fc3a888050f9e))))) (q (q (q (q (w 0x7ee115858d045a 0x19dc2a1c945084d 0x18f60ec827f0a93 0x29f234ac4bd0431) (w 0x250c2e981c10386 0x47c528845d09da 0x22dc63b89c700e6 0x226421285f301da)) (q (w 0x18f4446887f0f1e 0x7d468785190b1a 0x19d44618cd511be 0x70e0fd81d904fe) (w 0x11741dd84ed0ba9 0x271c039811f1322 0x37c2f988b718ee 0x21fc44c886f084a))) (q (q (w 0x23642c6888d0ed6 0x1e1e13f86751186 0x1ff63ae85f30ed9 0x33540e180cd0f0d) (w 0x19d433b88c3128a 0x7d40ec827f1a1e 0x17f43b341c383f6 0x15c44ef47878eba)) (q (w 0x22ba448c0df03ea 0x24d2465c87f0bfa 0xc3c17780bb0c4e 0x173c551821906fe) (w 0x73c46f8713189a 0x36c432b8661038e 0x166c2c089df040e 0x17f444e88b111b3)))) (q (q (q (w 0x22762b881f50be6 0x21ec2f888d91101 0x232c2b8889d10ee 0x7d411f81c30f0e) (w 0x146c10c41c383f6 0x198446f87130b9e 0x7d41038db10cae 0x1e1e2c0859b0ae2)) (q (w 0x17cc2fe87eb0fca 0x8b40e187e90fb6 0x31443ed41c383f6 0x37e4102489d9096) (w 0x23660fa866d0cc2 0x10f421f82fb1911 0xdc406b8561063e 0xfcc04188dd131e))) (q (q (w 0x41c084800310c2 0x21cc43b81f5047e 0x35c01386e08007 0x31441f9808306e2) (w 0x65c05e85bc9243 0xc3088b11098e 0x9241278247047e 0x20a4128878110ee)) (q (w 0x1c4c32b88c30cba 0x19dc14380db0cc2 0x15c40fa8207128a 0x11c0cb400383b2) (w 0x37dc5814047898e 0x15406b83ed017b 0x24d418286e100fe 0x8fc1cc83a7073e))))))) (q (q (q (q (q (q (w 0x122c427419790ee 0x2bc060800d02b2 0x2c4431581970b72 0x91c001810b008e) (w 0x1e0443b8249049e 0x1914414887304a2 0x1c4c32f861b0cba 0x39439c80db0cc2)) (q (w 0x81c4a28677050e 0x31440ec857103ea 0x11e03f80d48007 0x2ea421e85d9168e) (w 0x21d425e842517ce 0x29405d81270b7a 0x49400181fd13b6 0x36c49088610b0e))) (q (q (w 0x230c33b8713050e 0x195c32f89450cc2 0x7644148873040e 0x21fc3c0887b0ae2) (w 0x7ec0fa85f118a2 0x94c3fe8251048e 0x163411581c3113a 0xf6c0234003845a)) (q (w 0x3040528df70d42 0x40248a150c36 0x122c42f400181da 0x124085800d02b2) (w 0x197430d86450182 0x2bc2b88207142a 0x195a000c7910002 0x49c2398a69196a)))) (q (q (q (w 0x2f9c083889b040a 0x1062006c1f50886 0xd24023c3db0756 0x402e82a31bee) (w 0x167466d8305001a 0x8fc2dc854b0a9e 0x1e44076857103ea 0x12f4414888f03b2)) (q (w 0x645884c5098e 0xd2404a8e5101ad 0xa8c6fb83db0832 0x15841ae400d81da) (w 0x336c182800d0876 0x22c411f8399073e 0x30b43894049897a 0x188c31580490002))) (q (q (w 0x91c0fa84c71622 0x1e444548249049e 0x20a4447857104a2 0x30b2000c2531162) (w 0xf946f0404983ea 0x1d1c581800d00bb 0x251433b828701ca 0x1c4c2de8399019a)) (q (w 0x20a44478001133a 0x15c407688b103b2 0x220445b87910bfa 0x9443fe889d0006) (w 0x7d40e1824704a6 0x7ec115858d045a 0xf9418c84188003 0x35c57d83488007))))) (q (q (q (q (w 0xc6fb83db0832 0x5ec13c40038546 0x109410c84bd19d2 0x12ac33b8815118e) (w 0x20842cd824704fe 0x1f44414881303b2 0x3b40018b02801b 0x352c6f540039a96)) (q (w 0x19fc14380e50e5e 0xec45518cc50e26 0x3b400183990756 0x7642b887530f3a) (w 0x207c40d88291026 0x37435940038fa2 0x12ac4078815084a 0x1ddc06f8abd1556))) (q (q (w 0x20a4409800d0006 0x17f4410881b03b2 0x1d4c40f88110be6 0x163411680010fa2) (w 0x19da000c1fb0456 0x17c440d84570c2e 0xe942b88b631042 0xe3a9881f0eee)) (q (w 0x26b2006c945040d 0x2be2b881f501ce 0x33542de8cb10ec1 0x19dc08388c3118e) (w 0x38c22b89dd0cea 0x2bc3a4892704a2 0x7d4115822d0b12 0x9445ae40af8ae2)))) (q (q (q (w 0x7d41d287490177 0x9444ef40cd8ae2 0x1d3c3b980e701bb 0x8b406680af03b2) (w 0x2242057c57103ea 0x1e2c3b3812584a2 0x31fa057c0af032f 0x13b442e81c38916)) (q (w 0x1ba466a889917da 0x22e433a867b1186 0x27fc3c781d904a2 0xc05787e90ed6) (w 0x8b42c6822b03f6 0x41fe86030b96 0x9e60ec82cc815f 0x1fa4446876b13fe))) (q (q (w 0x20a409087828633 0x48607385710542 0x19dc25f88c70b79 0x1d7a150ce5b0fba) (w 0x33415088290242 0x2bc18c81970ae2 0x8b4115800303ea 0x180c2e581fb047e)) (q (w 0x1e42057c00107fa 0x39c1d28b6b024a 0x2d8c3b640cd8ae2 0x17c422680cd0e92) (w 0x8b400180af0a32 0xe00081fb0456 0xaf2057c0890449 0x3361b6836f07e2)))))) (q (q (q (q (q (w 0x48625f847f0a41 0xb6c16f83810691 0x65e69c8522824b 0x105c20d80f10249) (w 0x34e425d4125875a 0x57e072815e8543 0xc6608181050acd 0x21c2226c02d0449)) (q (w 0x120c43144578aea 0x118a291c7d910da 0xaf2311c36b0ac2 0x33fa315c3130012) (w 0xf7461747fd8526 0x22761eb81249123 0x16ee2dd85450b79 0x16f628582b308b5))) (q (q (w 0x3ca454c0910525 0x3404067827b07be 0x6e46b481670146 0x8840ff86fd0446) (w 0x8f43418089044e 0x224111822103fe 0x1bf44c94167844e 0x18120b3c167044e)) (q (w 0x6e62e485c70b4e 0xb6434802d1145 0xdb2302cdf717f9 0x24862ae8599176e) (w 0x251e4c9829706d5 0x13b427f85cf0d41 0x27ee2fe8b7a9333 0xef6129859b0779)))) (q (q (q (w 0x231c20b83991959 0x9fc6b38677064e 0x163c22a836a941b 0x91c2f285e70aba) (w 0x1a841ef85f3141a 0x1502506c4bf077a 0x123434e4a3b8c02 0x194c36e84d094fb)) (q (w 0x2aa65b486748dbb 0xa2a56fc491087d 0x704603428b8062 0x4fe0bd813f0de6) (w 0x562379c5f11991 0x2bee0eb803716ea 0x336a581c5fd1991 0x2c7c2dc8b358b3a))) (q (q (w 0x167c59a4b1f874a 0x2cde3018cc8966b 0x110a5a1c1d90955 0x81c08385510d2a) (w 0xfa45c446958406 0x25c3fa4b5d87de 0x2bfe24d8afe96d3 0x174c5b5c3bb13d9)) (q (w 0x15d42c586f711be 0xa6422e84ed1baa 0x40c08080af048e 0x414080846296eb) (w 0x1a6c70c87c69723 0x52c01f81f0976f 0x3fc003817d02d6 0x35aa0a5c1830202))))) (q (q (q (q (w 0x283437687af0cfe 0x11f400381dd18c6 0x36c47280a282d7 0x19fc13f828704a2) (w 0xfc0e285210dda 0x12fc0b586f118de 0x1bf4359835f08fa 0x32cc3d9416b800e)) (q (w 0x30b4376416b82d6 0x7645da87af0386 0x1acc0fa816b0d2e 0x1f242b880070dfa) (w 0x2edc34b416b962e 0x1aac5e98be51422 0x1bf435981f502d6 0x2394145416b800e))) (q (q (w 0x19dc5118157050e 0x19744a288c30c8a 0x49c2c282070cae 0x7643d98a790d7a) (w 0x7d400388290916 0x305c3b841f18ae2 0xccc6b382510517 0x11c40038a0d0f5e)) (q (w 0x77463746f1897e 0x127c3d94a0d838a 0x283422286f10296 0x1f041af81f10f2a) (w 0x1bf435987c916da 0x1c34e8b170dd6 0x1edc24c845c8de3 0x1f040f887950de2)))) (q (q (q (w 0x1bac0b584ed16da 0x1bf458b86b30f92 0x1a741af81050202 0x124469b416b800e) (w 0x5f42d988290f66 0x7c63e0810501fe 0x169c378c3530631 0x28440f887c9176f)) (q (w 0x1bac11686970f6e 0xdc2508c00702d6 0x20c56b8bdf88aa 0x1eca603c90107e6) (w 0x9446ce8e4b0936 0x17ac603877b04ee 0x1a5c0c481831202 0x8ac35986eb045a))) (q (q (w 0x2844222800702d6 0x126c29987c084ef 0x251433a84530f66 0x94451186651186) (w 0x2f7c2f04c0783ea 0x239446e83f30aba 0xd7c2c68c070ee2 0x1acc375822d0d2e)) (q (w 0x34ca5efc0070456 0x1ecc21f843d16fe 0x288c332894508a6 0x9dc5ef8c170ef6) (w 0x7d450881270b0a 0x8ac34b86eb0d66 0x3fc0be816b045a 0x1aaa0b5c007020a))))))))) (q (q (q (q (q (q (q (q (w 0x1c37582e118c2 0x1edc4fd8d8e82fb 0x2bc3d786b302fa 0x40c3bd827b16c6) (w 0x6240c181050202 0x1c375816b0f9a 0x2846616872084ef 0x160412981f51332)) (q (w 0x1edc2b8859b000e 0x1acc115897a9333 0x26644a1497b800e 0x4043db845f08ba) (w 0x26663e68183020a 0x265c0938a290f29 0x25ec4cc817d0f5e 0x1c37582770106))) (q (q (w 0x24aa0bec16b0f9a 0x25ea13bc2531b82 0x25ee00386b30112 0x1a5c13bc10d04ed) (w 0x1aac24d84a10d36 0x26662b8800705c2 0x125424c81f10d2d 0x1e6400389990f6e)) (q (w 0x25ec0b587cd02fa 0x13bc6c0866882fb 0x1a5c35e8cd503b2 0x94c003849f14f2) (w 0x257c66f499988ca 0xeec47286e506e2 0x283410687ad18fe 0xd7c22284ef094a)))) (q (q (q (w 0x1a6c23287c10d3a 0xb343a64bdf800e 0x1edc24c869703b2 0x1f044cc869b17be) (w 0x2ecc5e785950f5e 0x1bac0fa87cd04a6 0xb364bd80070d3a 0x7644bd86470dd5)) (q (w 0x1c11686970f82 0x4046b88a508933 0x1aa429846478306 0x191c35e84ef19aa) (w 0x1f3412980070666 0x1142323c7c10916 0x1b4437481570592 0x49c66a86690c8a))) (q (q (w 0x17e462e86bd09de 0x12643d986470f5e 0x16043e0848b03b2 0x25ec37587cd04a6) (w 0xb26003822d0d2e 0x126c35e8e4b0d35 0x1a5c1648b291a56 0x1f2437582cd045a)) (q (w 0x1f344bd825302fa 0x5ae003869d02d6 0x5f666a8b731c59 0x2e4164c3750f5d) (w 0xb36129817d0f2a 0x224c6f38d4b04f5 0x60c00386b30456 0xb343d344998312))))) (q (q (q (q (w 0x5ac3d587cd0932 0x2362166c0070dd6 0x92436a8077006a 0x38b44d086cb049e) (w 0x7d4093869d02fa 0x8b411586970d66 0x1eac3dd82cd16da 0x1c375857302d6)) (q (w 0x117428082ba806b 0xd43db849508be 0x1f140b581050202 0x17f41644035800e) (w 0x126c003869d0b1e 0x5ac3d580350f66 0x1c8c3d740358f8a 0x5ac3d5822d1766))) (q (q (w 0x172c24c82e10f92 0x1f0400387c50dd6 0x1c845954077806a 0x11cc334866d0da2) (w 0x1dc34b812719aa 0x172c277849904a6 0xd43e080070dd6 0x1f140b587ab0b06)) (q (w 0x1bac4cf8cd480ef 0xd43e0800703b2 0x12662f58d9c859b 0x191e2b881f5186d) (w 0x13b42f383e70591 0xaac2c1895f08a2 0x1aa42f982c88d53 0x12643e4869d0c8e)))) (q (q (q (w 0xb3412382510ee2 0x1f040c1812708e6 0x5ac3d58445006a 0x1f1437580770d42) (w 0x17cc61542c9800e 0x182427683750f5e 0x29a2166c24712be 0x132429086478b3a)) (q (w 0x1b0437285b7113e 0x12fc16687070cae 0x94424c87710f92 0x1e840c182470492) (w 0x15cc0fa84450f82 0x16d467542cd8846 0xcac5d2889f0b6e 0x230c4a288c7065e))) (q (q (w 0x12fc33a86771ace 0x7d43dd87a104fe 0x17ac63e46a98ae6 0x1a6c16686a90f92) (w 0x52c232849f0d3a 0xb243ca822d141a 0x1bac0b587ab041e 0x1a8422280350f82)) (q (w 0x52e3e2800700ee 0x17cc3d783750f4d 0x1a840a586b31992 0x1f140b587ab00ee) (w 0x1c6604077800e 0x34220a5c1050202 0xabc2488a511202 0x52c34b81f10f92)))))) (q (q (q (q (q (w 0x1bac01a80770f6e 0x4043e2816b0f56 0xd60038183020a 0x1aca03bc4d317c5) (w 0x19840868b7512ea 0x1c2b6858b0e02 0x34f4378414b8aea 0x362c0a5879882d7)) (q (w 0x1dc34d87cd0d2e 0x117422f81831286 0x40408280970d5a 0x1bf20a5c00701fe) (w 0x237c0b541f1844e 0x1acc129858b0dee 0x15ac0a5836103e2 0x250c2ba80770d36))) (q (q (w 0x117c0c180ff0f9a 0x1f2404b86ad08ba 0x2edc0808105000e 0x1c3e480970d5a) (w 0x94414586a08297 0x91c05786b304a6 0x4040038103015f 0xe4420b87ae82d7)) (q (w 0x14ac296837b071a 0xc645f184ff0b62 0x3fc1b084870d56 0x1c34e87b70312) (w 0x23dc2e741f18b66 0xa2e2b4859b0aea 0x1acc10a81f50f31 0xf7c4c889ed00e6)))) (q (q (q (w 0x15ec35942af800e 0x1ebc1ef82af13da 0x1a74380866d06f6 0xb0435942af800e) (w 0xdec2bd82c98f5e 0xa2c35082af0b16 0x13b40b5835303e2 0x1a74082810108ba)) (q (w 0x1edc0a58569000e 0x5ae1bc87aa8297 0x52e003869d0296 0x7c6003816b0d39) (w 0x23141e682ef0751 0x239455185b71172 0x19fc46388df0d66 0x1be437b89ed06da))) (q (q (w 0x162c1dd830f0e02 0x15a42cd828b106e 0xd4c1af87bb0f42 0x2482157c575000e) (w 0x325446f86b30112 0x15ac375858b0dee 0x1bc44e98def0d36 0x3fc2ba82af0f92)) (q (w 0x4160038353020a 0x2c64a87a90591 0x15a400385990dd6 0xf7c4f68ba2855f) (w 0x1f24157837b0f5e 0x4143508c17176e 0x2bc00381890306 0x2be00381010206))))) (q (q (q (q (w 0xb12080c6b107a9 0xacc057410387be 0x1a743db81f11722 0x2be0a58465000e) (w 0x23943e682590515 0xd4c4c6836f07be 0x13b4232837b0f5e 0x140c15f410586be)) (q (w 0x2edc1b783210126 0xdec3d78353131a 0x1a7408287c90306 0x52c057800708aa) (w 0x2be003869d02d6 0xd400383790d39 0x27b45ea836e820b 0x1e9a0a5c3530112))) (q (q (w 0x52c620416b88ea 0x162c3808661000e 0x15dc222856d02d6 0x1e6400386ad015e) (w 0x402003c035020a 0xc4c15e403589f2 0x41654e8c7e815f 0x11220b5c4ef0f59)) (q (w 0x19720c1c44b0562 0x5e0fa8657002e 0x294422e8c511285 0xbd420d41898922) (w 0x20c4473812083e3 0x16b41c7412183b2 0x166c68a8520855f 0xac625f846709de)))) (q (q (q (w 0xf5c162c3ab0835 0xb36041895c8593 0x1ff218cc007128d 0x31dc3754361800e) (w 0x1acc62687210cda 0x1a841b780730112 0x1a7c18c83bb07be 0x1c14b899306c2)) (q (w 0xa5c4c9836e8633 0x38c4728361800e 0xb7417183191912 0xc661af800705b2) (w 0x3104375438d8502 0xdba1b0c3610112 0x1f542f58593012a 0xe3433b894506c2))) (q (q (w 0xb6416e899305c6 0x320a1b0c007052e 0xe3600382971326 0x277a1d4c1f51889) (w 0x15c435983d583ea 0x264c1b786eb0112 0xd8434f8319052e 0xfcc4a34361800e)) (q (w 0xe3435982510ef6 0x268a1b0c361000e 0x1cc04486b311aa 0xc6414b899306de) (w 0xeec00383610d42 0xdba18cc007128e 0x1a8418c825911ca 0x1c14b899306c2))))))) (q (q (q (q (q (q (w 0x11cc726431986be 0xe361ef836a86c3 0x1102296c49f1379 0x3442274c11909d2) (w 0x12fc2b8859b1246 0x1a7c29686bd0d36 0x35d43988c550d42 0xa6428c83751912)) (q (w 0xc645ad82970526 0x1c17182d905ba 0x2d6a296c6eb0d3a 0x19ba2d8c31906ea) (w 0x1c5c3bd863d07ce 0x25404e86b303b2 0xc645ad8bb50456 0x19c4274817f016e))) (q (q (w 0x1a5c34f800b1052 0x14b439882dd0dd6 0xb8c28c829905b2 0x2de0038293052e) (w 0x257c274ce37040d 0x16e438987070cc2 0x2dc350859b09de 0x19c44de84910d7a)) (q (w 0xe6434f85711052 0xa6428c835d0e62 0xc645ad82970526 0x1c17182d905ba) (w 0x14b434b848b0dd6 0x16c464440b78d3a 0xb8c16c82dd016e 0x169205bc69d000e)))) (q (q (q (w 0xde45ad452d89de 0xb8c16c82dd0632 0x2dc42180070b63 0x3b402c40b78d3a) (w 0xf74619405987ca 0x1aa61eb8c328cdf 0x116a358c0e11555 0x156c2d685af003a)) (q (w 0x17d460a84ff092e 0x116e2d68e12803b 0x4922d7c48b1159 0x13d46da46cb8bde) (w 0x215c3284147828e 0x30cc14c46f18c72 0x21435646fd8ac2 0x1cc601c86ac8e47))) (q (q (w 0x2baa3a6c8c70b75 0x8223b8c5bb11f2 0x28b23d0c82103ea 0x38414347a781d2) (w 0x153c2dc47b383ae 0x1bfc482844e8f6f 0x1eee31f864512be 0x22023e0c8db10e1)) (q (w 0xdd443847fd86ea 0x23166e982209127 0x217a167c2b3059d 0x68c65448d988f2) (w 0x226a46dc17b0332 0x15c43a548e5979a 0x22c445b81d90916 0x46a3a5c5fd0bf2))))) (q (q (q (q (w 0x2bac4ff48e7886e 0x236e24d88da91ef 0x241624d84d50875 0xd74301838b1c39) (w 0x2644473849b0636 0x1a641a9859506de 0x164c1fe87c10236 0x1f0608382028637)) (q (w 0x22c4490c1d91b89 0x1f0432e864511b6 0x41c62e889b024e 0x1f0608c811b0fd6) (w 0x7642398cd302a5 0x54e3f581271162 0x236e0758e5100c9 0x236c01888d902a9))) (q (q (w 0x288c3d387910e8e 0x251446186450cee 0x15c449586570cba 0x49c0a9851913fe) (w 0x263a0a9c7eb0b0a 0x37dc65588d987d6 0x28453d8d7b1726 0x15c44ff40a1884a)) (q (w 0x2514374892b0386 0x75c3d386770cf6 0x1fac05088db0e8e 0x13b42c6822b1042) (w 0x2772050c85f17da 0x122c08249238ae2 0x248c4ff894383b2 0x20840fa80e3157a)))) (q (q (q (w 0x1e446a680a092bb 0x2f9c276885f12ba 0x1f040a9889b17da 0x4640cc81a30342) (w 0x20843f581070236 0x22da050c31b0456 0x17e43e041539052 0x1d1a18dc0a11102)) (q (w 0x1d2c018803711b6 0x4643e081990342 0x22043f5810710be 0x1c9c3c881f50142) (w 0x15c449586571186 0x41c0fa831b116e 0xd745268b988063 0x25f4704841301da))) (q (q (w 0x239c45881d90232 0x28d411585fd08ca 0x1fac08388211992 0x22c2209c0a11102) (w 0x335444d89fb0a66 0x251455e88c30cee 0x2f0c49587910cae 0x22dc438857106a6)) (q (w 0x104c107831b0062 0x41c3f580a11102 0x34c40514031916a 0xc6e07680a19a9a) (w 0x24e4330892d1041 0x29345fb86a10d92 0x127c447811d097e 0x22dc2b8831b1452)))))) (q (q (q (q (q (w 0x41c6978bb31162 0x76e11681db1136 0x223c2b9883d0ed9 0x2af40fa8a29093e) (w 0x224a18dc7911042 0x2d6411144138112 0x217c24f815b0826 0x8b4083831b146a)) (q (w 0xc445a81db1102 0x91c489820a83b7 0xc6e4628d0303e6 0xc6c41089511259) (w 0x2f6406d874703ba 0x223c2b986a10142 0x128424f815b1162 0x76c11681071452))) (q (q (w 0x20c2018c031116a 0x198438782050aa2 0x12fc5fb86c90d8e 0xc440340a18ae2) (w 0x56e04686a08063 0x1faa0edce2b10e1 0x395c2468425193e 0x327218dc85f08ca)) (q (w 0x15b440344139716 0x37dc5fe8b0a8e97 0x1f061a983dd07ae 0x27e218dc31b0d41) (w 0x1d2c3e0858b13da 0xc6c42f837b1102 0xdec440431b8062 0x1f064f687c10e97)))) (q (q (q (w 0x107c1d583b10c55 0x1be418d48938836 0x1f044108975128a 0x217c0188107100e) (w 0x1f061bd885e8637 0x231618e832106e1 0x295a014c0291725 0xc6c08d48db8566)) (q (w 0x89c4b582088237 0xa9c227811f100e 0x327408d835306de 0x108c21886c112be) (w 0x15ac14d81071136 0x10c6018831b111e 0x226c21884230f41 0xc6c14d888f020e))) (q (q (w 0xadc3504431900e 0xd4c473c36f0f43 0x244c6e884309227 0x822218c0310636) (w 0x1a6421849138846 0x5ec28a8c748863 0x24b664688b68a2b 0x15ac4968cff0e95)) (q (w 0x1a823a5c3991162 0x1d2c4fc8b150826 0x1d2e1a9810706ba 0x19840838203100d) (w 0x15ac560858b0e02 0x24b6018831b111e 0x2c2a4a8c3b11aa5 0xd741db8b15186a))))) (q (q (q (q (w 0x28ea4aec3531c22 0xec417f82f50332 0x30d41c58b0b023a 0xd4c1ae8b1506da) (w 0x1d2c2c4895d092e 0x27e464e888f1582 0x46c218885f125a 0x16ea08dc0310636)) (q (w 0x46c0ed4199898e 0x39414340318062 0x76e08689128237 0x105a18dc3d7131d) (w 0x2b7a218c33b0bfa 0x56c118474b884a 0x244e1f58df68463 0xd4c0ad8991186a))) (q (q (w 0x1aec0738406925b 0x22c41998807142a 0x110c3b6849b10be 0x2c2c1db82ff116e) (w 0x264461a83bb07d6 0xc4118815b1102 0xd4c496835d0732 0x15c402486c882b7)) (q (w 0x7d42298017021e 0x223c211856f08f2 0x36c32c410f900e 0x307405188070446) (w 0x52c04481f3189e 0x15bc087882114d6 0x164c24d89ff111e 0xdd4438859506a6)))) (q (q (q (w 0x111414487eb10be 0x22d2087c51911ca 0x259a087c10f0f82 0x11b42118989024e) (w 0x8c414f80168463 0x8c62c281f508a6 0x2ca4001c0030b1d 0x226a0adc49b02b6)) (q (w 0x56c44782310f42 0x217c34c836f054e 0x8b43f5822b1042 0x21c445a8353100e) (w 0x43c42f837506f6 0x56e12983d4821f 0x2ed443f42898ae2 0x2ecc45b429f962e))) (q (q (w 0xd9a1eac29f1102 0x86c35286d114ce 0x15fc3f4812708f2 0x86e155807907a2) (w 0x2e44578dbf1009 0x1daa229c2590436 0x235433a828501be 0x315445787e903b2)) (q (w 0x1e422988991496 0x2ecc42e83d104b2 0x20142b98dae88a7 0x29e43f4888d03b2) (w 0x1b265d9825918aa 0x223424f85330fd1 0x1c6c33a86cf1a22 0x1b2444c8bdb0c9a)))))))) (q (q (q (q (q (q (w 0x332451a88cb08ca 0x96442e8453103e 0x114e5d983d507a2 0x1b264c88c1d1531) (w 0x62433a864d1131 0x9bc0728285111a 0x1fa43a28a9b1a1e 0x7cc2b182470f1e)) (q (w 0x2174229803d0072 0x98c05182210446 0x232c2fe876b07aa 0x20141fe8a3508ca) (w 0x332468686c910de 0x1e3a0c4cbb30d3e 0x21bc0c480ed08a6 0xff46648d0d0d92))) (q (q (w 0x22620c4cbb30d3e 0x22344618a7919aa 0x245413e810d0cea 0x1dac12981d701ca) (w 0x1d145ec878e84df 0x36c44ef81dd01be 0x2232229c25303ea 0x22bc22985731966)) (q (w 0xf543b5869f0172 0x114e5d9880507fa 0x1e3c0518073194d 0x1d145ec80f10072) (w 0x1dac22987e904de 0x2ecc402869f03ea 0x9be1fe83d50b02 0x2ecc1378189103d)))) (q (q (q (w 0x9be0708c468313 0x110a1eac5f51665 0xc060278afd0602 0x1fe2229c3a50ea1) (w 0x94c25546c99266 0xdc0728b5e8f43 0x324c19e82470e5a 0x1fcc1d883ab1712)) (q (w 0x201c1f3896f0836 0x3b40ec84730f42 0x232e62e87fb024e 0x106c19d83ab1711) (w 0x23964a88cf9083e 0x16cc0fd88cb1002 0x162448d875101da 0x2bb46c68df09197))) (q (q (w 0x245607685f90766 0x23962fe80ed11c9 0x266c496cbc71899 0x2014465899a92bb) (w 0x1d3437348cb922a 0x201c4b783270976 0x1fe425f847f077a 0x266c48a88051196)) (q (w 0x246c472880103b2 0x2e223a6c5890b26 0x28824b3c341067a 0x5743e7496b893e) (w 0x25ee24d880112d6 0x234422a82b5071d 0xf7c1b683710aba 0x282410887f500e6))))) (q (q (q (q (w 0x1f3c093825112f6 0x1fec66487ed12d6 0xaba15ac49b18ba 0x232c3ba42af85be) (w 0x201a15acbb5056a 0x1f3c0ec82b50f42 0x1fec66487ed12d6 0xad624d880118ba)) (q (w 0x1dd43a88a91100d 0x1fec3fa891505ce 0xad40ec880518ba 0x126c400896b0f9e) (w 0x107c057837085cf 0x1ef222ac3dd18d2 0x1704477859904a6 0x20146a38b8909be))) (q (q (w 0x26418983708f7b 0x232e1ee8acf082e 0x201c3968037030d 0x115408180db01e2) (w 0x7643f987fb118a 0xdc33141039002 0x2244128872d0422 0x1cc04180990eea)) (q (w 0xb9c44e87bd0206 0xad440281d90b26 0x119424d88010fe6 0x25ac3e781270b12) (w 0x31743fd8cc90fda 0x326c49441038b1e 0x13bc2be812708e6 0x162448d8594830f)))) (q (q (q (w 0x61c15ac7cf093e 0x1c84336871b0d9e 0x17e44028253119e 0x17f440085f3100e) (w 0x2043ba41878206 0x2d0c12382590446 0x93466d42e7823e 0x233c2d0832b04ae)) (q (w 0x1b9438e85310a42 0xb9c228895f0da2 0x15f422287ef14be 0xb9e0ec87f309de) (w 0x1dd422ac5651785 0x2241238259043e 0x28c60e83188cc7 0x224331897701b6))) (q (q (w 0x1f3c0ec82e70fea 0x266c51a8465093e 0x17f440081870fda 0x17e440285f3100e) (w 0x7ec53c41878206 0x40c2fc81870ff6 0x61e15d8b928207 0x7ee2be8bf30f8d)) (q (w 0xb9e3b78d3904dd 0x1fb218cc259134d 0xdc5b386639606 0x12543fd8a5f0fe6) (w 0x2e43e781030ff2 0x1ef639681d718a2 0xcfc3e7842101e2 0x23ba3e3c5f30172)))))) (q (q (q (q (q (w 0xb9e17b87f305ce 0xb9c448c09d0841 0x1fe42c4899b04a2 0x1f1c40085f30206) (w 0x17cc2c988070fea 0x259c21042e7900e 0xb9c3e747c781e2 0x17cc3e3872d18fa)) (q (w 0x1dd45c483b1100e 0xf9c1ec83df07c6 0x25742c942e7900e 0x1fe41d988050ade) (w 0xe6417383bb0206 0x307437547c78816 0x28c2088cc8918b 0x2fa2462cadb118a))) (q (q (w 0x1bac46f82631526 0x10443fa88310e0e 0x266c56d8593118a 0x1fe42cd83bb0fda) (w 0x3132462c2e70206 0x40c3fc859b1266 0x231646282e70776 0x1ac2477c0f11a3d)) (q (w 0x247c137491583ae 0xb9c1dd8265189a 0x23943ba80b90f9e 0x20042fe88ef0e5a) (w 0x200433187c7118a 0x38fc402426f918a 0x16a45c442e784de 0x10845678da90c32)))) (q (q (q (w 0x164c3e38103013a 0xb9c13788050bf2 0xb9e1d98c0484df 0xc9c3ba82511acd) (w 0x198e20d841701da 0x1d443b880df0ee9 0x12fc33183990e9a 0x11fc0ec82e7100a)) (q (w 0x40c3fc85891236 0x33243f6880104de 0x2f2c3de42e78b26 0xb9c05c87cf04de) (w 0x1ac404f880488ff 0x1dd4081847f100e 0x2f2c39681d711ca 0xb9c05c87cf04de))) (q (q (w 0xdc44618b9a88ff 0x2d9c0ab82a70c7e 0xdc4fd87fb024e 0x11fc3fa87f31bb6) (w 0x164c4cd81d704a2 0x2f2c3e787750e5a 0x1fe417380b911ca 0x1baa173c26f0206)) (q (w 0x234c381447f810e 0x20bc15387fb0cc7 0x1d363cc847f06e2 0x162448d86d91335) (w 0x234c52f88f48db3 0x15fc3fd8abb08ce 0x17e4402874d0fea 0x1fe413785fd1002))))) (q (w 0xb9c2f988070206 0x1dd436488bc8ee3 0x166c56d8dd70fda 0x17e4402874d0fea) (w 0x17f440085f3100e 0x40c3fc826f05ce 0xd93 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1157563659410940000),(1,1135044010865795230),(2,1805979735667294212),(3,163),(4,119860593524871),(5,1097756),(6,229255959453746),(11,93393320049403090404974596),(13,130868802688602808906743815),(14,77077913371531361771659426),(20,70126220951332925597876375),(22,1148550411634647175),(23,59847953106111429574983815),(24,17047003262),(26,172881887584468717800025651669693069017118),(33,47189744013587044651344906969040527377),(35,1013430326641557663),(36,238052052492341),(44,123708950962311),(46,8302025738897511932049),(56,15827698255900247826451),(58,1157564199972110388),(59,1139543212379906212),(61,589388667689059115984668007373442166145064),(75,16979533911),(79,139103523110999),(80,4612194981816908029988),(83,1139543212245655721),(87,126457864577158),(90,1491011),(91,1097841),(92,136905372737705),(93,4280081504504597856287),(94,8560320695476810268840),(102,8486470663285670854790),(108,4868370109736605151514842136567958),(110,4279892352220535193631),(122,1148557009375518910),(123,1148550411231920335),(124,31133566489232894025179177),(125,7181353014),(126,13245334269153927553118),(128,2150173131189928875084353894891550),(129,136904567431220),(130,279807698175895001061283725344),(135,139654150996065),(138,247607956756593339174915981316),(140,11544101029),(141,175925081907217),(142,15302230181),(144,4612235519711716876329),(146,1153060607929073883),(151,262460819745340580137078677510),(152,136354475212887),(153,262474118076966323544475885574),(155,7010591510957722427527),(159,8560329682882506645654),(160,9335137996365948010660),(162,819750800968704134),(163,7748791630851859145610763730280496),(164,1035923583082487942),(165,126458267099270),(168,1387137825576919049),(169,76776087272057784441937961),(173,572020928041885728),(174,170981641928745),(175,36574359943347429045411857),(176,1387172460864380964),(179,7932996268638147518630),(181,4685981958111477760031),(187,1400675013140848681),(188,311994441502403637526588129310),(190,255046176679795871702692831273),(192,14093884496543895789647),(193,59489565169092874325779411905010057288),(195,574474002033391397286920388742),(196,136904298659964),(197,108203399286036679835312166),(198,102266259734690),(203,11843318662559812943920),(204,1711436585461579821),(205,77380587593335930254500013),(207,77380587552798587014054061),(216,108203214755541699262930991),(218,126451958202455),(220,76473708756679523212951740),(223,633902377990552206066352316566),(225,111225344864155832655675433),(229,175925014814737),(237,31435871794160492026937385),(241,8892168410377017901201),(247,1711437685778710636),(248,9445746397715266904224),(253,314473646274732458521425010729),(254,1932092072588951571),(256,12215279771),(257,20669964324),(260,31435797993673398306619428),(262,2576145827361938038853907807453232),(264,1396149973036613654),(268,1711436586065690677),(269,41874089626512513956416921353924829215),(280,31133566426180849974550569),(281,15975429841075831193626),(282,633902378470248625022363418782),(285,67103426629303556990222478),(286,105015844151461),(287,67),(289,2064573),(290,314474553079800153585719427120),(302,277331515939669825596911108140),(305,101166278246535),(307,1139547059999326328),(308,860288145685758111),(310,1148522919883980959),(311,136904298979380),(314,1860056473280430135),(315,38387674881315867560681513),(316,34155881083294467783729181),(324,572025875844210720),(325,4686036011203483729982),(326,6715326481396899692597),(329,13221773446),(330,126458200121478),(331,14161297542),(332,1859718),(335,1148554806526181472),(336,11843318661460032880681),(338,15302492357),(343,9445881515601102094555),(344,4686036006804967432240),(346,136904566013992),(348,126458200178887),(349,117661570228358),(350,126457663250566),(351,1144046262788145326),(352,140202833797303),(354,1153045214564933792),(356,1153045214363574432),(357,21104030009139818081447655068085469228),(358,123709488152735),(359,8892375605650516533455),(362,15053020595190753755202),(364,13758644358),(366,13892862086),(368,4686036006804967055413),(369,14698168454),(370,945894393560867997995703713830),(371,140754200305716),(373,8523251546600273862791),(374,1139547611097129129),(380,1153060606586691772),(384,1044961019175403661),(387,108203214755541699263078479),(388,1148557008301383839),(389,9150566960191495512184),(390,1153060608667254963),(392,129661352860747545828704270),(396,4686036008453496111135),(397,123709756727446),(412,111225344864159682556985361),(419,72544109497576526230200526),(422,67133762608537995128238393205877194805),(423,139104932995301),(424,13208440776058102145091),(432,124826276857168573564903465),(448,140754468872411),(451,194071587364914),(452,130568489947322884614144026),(454,1148541614467727558),(455,77380661420845722727334094),(458,2353039321721917269672125079879748),(468,4353710854812477947926),(476,9298167939327006965956),(478,4686036006804832837680),(482,1720444884563640379),(483,106389051208812818512216095),(490,77077913376038260135559344),(506,6510272540),(507,67706856489930191304130590),(509,6510272564),(518,8486502191235264528518),(521,76774722591319041881612407),(522,1026943868463816800),(526,631425893449098665299302154399),(531,169333179736117),(536,9187564039927511089359),(550,7342659925882862485639),(553,68725987057716),(554,123709487997087),(555,1144031961217425494),(556,69520835582720337681768598),(557,140202900938930),(564,126459139006569),(567,131956831363177),(575,14429642804),(588,77078356174462170967818414),(595,125351037247575),(597,4686036006804967112752),(600,77682671222023288881840157),(602,792375321247374364508957253669),(603,9408924972110761615519),(604,126457663250575),(605,13577312604388730732585),(608,125352446558295),(612,107599010100150317097787465),(614,13429734148748914294828),(615,2515296122367639844610651296153604),(616,13429788191944442740780),(621,633902378470253115977607078050),(624,175930383663151),(627,1080994217999302828),(628,7261865244234405326973907923181621),(629,77078319244940828349309135),(638,13503521126143398363182),(641,139104395993248),(644,1117020816129425449),(646,9408884439714383716527),(649,140202833797270),(650,628946386297930153534623686821),(651,1144045712428351662),(657,9150611998933997396054),(662,886403455692537632955101274185),(664,13577312605488242360361),(665,175929444253737),(669,1693419988264484917),(673,229256563449909),(676,176480005316661),(683,287236245327382478658266857508),(684,7261870196599025378302320429162534),(712,136354877857879),(720,1720444884026613847),(722,108202919607636519910301769),(727,9150665990448251215913),(728,89069435428937),(730,1711436585663037499),(733,208915598770268),(734,9408884439714182652111),(737,1153061709319864508),(745,1720444884026638398),(746,4685968442362444513312),(747,9482775003198496850098),(770,8449622215535994978509),(772,13208364209366677250121),(773,31435797858557162812678176),(774,2150190453584585897409895756611588),(775,1751958533056086060),(776,1823994134176776196),(777,1842008532686258180),(778,1126024165750956215),(779,1878069771875614773),(780,140754468610253),(781,3514653),(782,11843318661460032880688),(783,886396201694690895436865437737),(784,1769972931565568044),(785,8781690632659889864870),(786,3481873),(787,15237560078127449128986),(789,1035947775090065607),(790,3416349),(791,13171484234767120597040),(792,3547421),(793,1720444882952634419),(794,828755250907365521),(795,13466582570659865747462),(796,1819524075560099884),(797,92365487005736),(798,4612194959273832652841),(801,3449129),(802,3481897),(803,2535605767862373051751216791896108),(804,8191322755907496099974),(805,14499618272979467206722),(806,1022576860013929463193266626622),(807,14942340130748496445506),(808,1819512527466643500),(809,1842030525603495980),(810,124826092304153396034289690),(812,860251304059355168),(813,3121461),(816,3547445),(817,4686036006804967432262),(819,3137847),(822,3547447),(823,1013428127752904839),(824,1026940575633997924),(825,11843278096073809510408),(831,3547457),(832,1148550411231879313),(833,1044935730206638215),(834,3318087),(835,13577312604388730732561),(836,14093884489946423025695),(837,97020650924106379396956198),(838,175928370511901),(839,3449161),(840,3514697),(841,169331569106989),(842,940927525705320017646215659573),(843,11275386920),(844,139652406370430),(845,15301918820),(846,1097800),(847,16912531580),(848,17046749310),(849,14093884498193834369118),(850,849262534098836176721727119398),(851,1616862093469212710),(852,1013430327111729287),(853,16107225200),(854,14362394710),(855,1548463),(856,4686035992507624710161),(857,12214911030),(861,3514721),(862,15436136550),(865,3416421),(866,3449189),(867,3481957),(868,136904298389556),(869,1148557008301703387),(871,3449191),(872,3481959),(876,886440330586470614048428564532),(878,307042076882518952194490089516),(880,15033483360),(881,277332120402588641210264829996),(884,3481969),(885,1097780),(887,1022575349041176426090307477557),(888,1000371008844342418965220769836),(889,140204444623031),(890,4686036006804967432230),(893,1715937986401435752),(894,15235530967),(897,13208440776058035019846),(898,4169419053361137000486),(900,860285942903513120),(901,4464643554372395335712),(906,1153045214363123867),(907,3209981195945246973981),(913,117660026331222),(915,1396163716932059167),(916,15385052987364913618985),(920,117657476079702),(921,38387859407305048609521695),(927,8560329705973257527431),(933,1121523316177797284),(934,67103315660589494040305716),(939,125352446599209),(946,279807395833728110513388732462),(951,13577366650332836864017),(952,136904634540084),(956,1148557009375469775),(957,10604298270),(963,4686036006802215591989),(964,945862056898437408332463390814),(969,1148557009912176828),(971,14020097521897922011165),(973,9408979020254294057170),(975,6247269392052798127521004754354180),(976,4686036006804967055408),(977,6247269392052798127521004754640902),(978,307042076661112988414421516332),(979,175928370339857),(980,4612235521360111583261),(982,572017632325533727),(984,115466288296764196480933943),(985,175924612161553),(986,4464643547771903016992),(987,1711436585662963804),(988,4686017994055791935519),(989,89767206749933991480573990),(991,4464634540572782354461),(992,139646433435745),(993,4612208498112744235040),(997,14093884498193632993367),(1002,1117012568181407864),(1009,169328347815977),(1016,1040453574143000735),(1022,1144037459110846537),(1023,14093884494344268242975),(1028,628946084029473669839953707174),(1029,9335174030110769250472),(1036,89464532510089730620424200),(1042,136351724003448),(1044,563012082606710825),(1046,314474553264218049226603929629),(1047,1040453574143000726),(1048,1711436586065731685),(1049,136905372770487),(1050,1139536065151516876),(1051,4686036011203080994878),(1052,38388007003766291043885087),(1053,77380144857964065217847501),(1054,35062427716426863030337565),(1055,1148541615004549255),(1057,16644096120),(1059,1153061709319733421),(1061,1144014372185038888),(1067,14093884491595489198127),(1076,1148550411634647238),(1084,88517128732700),(1090,208915598762037),(1091,14905478176593219559468),(1096,1153045214430625977),(1097,9445768917363543564448),(1102,1153060607929049303),(1103,1387164214124494893),(1105,1148550411634647206),(1107,108202919607636518030991401),(1108,968382234062241943),(1109,1085497268072390852),(1116,175925551685661),(1117,14093884498194169839678),(1119,175928370511903),(1120,1148536116574019782),(1121,3383607),(1123,3416445),(1124,3121505),(1125,9445746396616157946041),(1126,1071984270166614182),(1127,14093884498193834369086),(1128,1153061708313116883),(1129,1616862093603905637),(1130,1860056471401062422),(1131,1116968033195065393),(1132,120410952949910),(1133,1040455223410835663),(1134,140202162667679),(1135,3383679),(1136,38388006981253792948478007),(1137,4686036008453496561695),(1139,9371986439169968881790),(1140,2535603292889062664220725840937040),(1141,119859049816219),(1142,1148557009912430812),(1143,1153054010859290769),(1144,1067421288924741684),(1145,1013411081899655304),(1146,108203214782563847118823494),(1147,96723548317089805455663136),(1148,3121473),(1149,1148548761762881695),(1150,1148557009912299708),(1151,633902378027486230457500319903),(1152,140204713124072),(1153,675609219109912606),(1154,9187564042126802657476),(1155,2548021),(1156,9445881521099398504638),(1157,9408668240539762811030),(1158,9408668240540568117398),(1159,9335137996365948010692),(1160,1080965076310171760),(1161,8449613206687204286623),(1162,4686035992507154948113),(1163,15827743316089871400992),(1164,14130642861308592652320),(1165,101712879058984),(1166,1720444884831944759),(1168,10920981455021548027940),(1169,4611965270744698748960),(1170,2629943),(1171,101712878960668),(1172,1396185707164614694),(1173,1387172460595945508),(1174,4686036008453630820407),(1175,569488085552399661013181997104),(1176,7932991765588678615190),(1177,1724947384947843173),(1178,262470492037476332793191841836),(1179,3088693),(1180,104465886945415),(1181,881506399539414137166727913477),(1182,139654620700759),(1183,175934679687200),(1184,101708449873960),(1185,34156213124698790477242400),(1186,3416373),(1187,122060220416134),(1188,101716167950390),(1189,9445872508950931939516),(1190,1148522920622260386),(1191,210560637861920),(1192,1153054010859167904),(1193,3449209),(1194,4464643554372395450400),(1195,2576158207669025284389225705693222),(1196,299617157098894247123516391441),(1197,1153060607929073823),(1198,616550057069312561952724844596),(1199,3383655),(1200,824256599484973119),(1201,123314603042287727034376258),(1202,4685995463959604625439),(1204,9445872500154973159629),(1206,140204712927420),(1207,1153061707440586911),(1208,1008908029410410536),(1209,63477898215840277688793395428265082942),(1210,1387175209375014948),(1212,14429642782),(1215,4353679328514568093727),(1216,126451958226985),(1217,37783433390979284707196964),(1218,4612235521359775965220),(1219,508962286787174432),(1220,13134545706772720951337),(1221,176479401320498),(1222,14899929286),(1223,122060489285782),(1224,14899929238),(1225,13355991174),(1226,38388006981251041686077478),(1227,4686035998005652791334),(1229,136901613240372),(1230,238052656472117),(1234,571987392601571360),(1235,4686036008453496356896),(1236,15302271141),(1237,7748766872050815147554488925601854),(1238,522446697188950048),(1239,37783433305389451108974621),(1240,4685909874126006566941),(1241,13540387581146570522690),(1242,2271904730338006202848682145497134),(1243,1441221706256875551),(1244,1153061709319880926),(1245,38387896201690914952200230),(1246,76171182117838041390874820),(1247,1878069772278464604),(1248,126455112474729),(1249,107598936367221066481573924),(1250,11437512784544503603238),(1251,1396185707164639270),(1252,122060489285767),(1253,628940642055373859503874424974),(1254,945851176566060885467527635054),(1255,4464643554372395393077),(1256,14020097521899533074524),(1258,16711983273),(1259,1148557009375502556),(1260,8855464076159572877366),(1261,1396163716931960851),(1263,522451645192618016),(1264,633898146676441616215547707565),(1265,9445818464106941382829),(1266,1148555905367113890),(1267,4612235516959112167456),(1268,10920981455571303841800),(1269,14020088513050675388461),(1270,14899929271),(1271,77075810226508334890238102),(1272,571987392802897952),(1273,1080989263283986504),(1274,131956831232041),(1275,131956697014313),(1276,139650191532151),(1277,136905372786913),(1278,9482747975546707083364),(1279,1157562001888608368),(1280,131956697145449),(1281,79172421296209),(1282,9335097462319832473764),(1283,136904567087273),(1285,1153061709319880894),(1287,9408965508355497320607),(1288,210564261781554),(1289,4353710854812477997088),(1290,235303877705781),(1291,93094077336386774533398581),(1292,1441214007326539793),(1293,136353804632183),(1294,1134986279256465449),(1295,1135044007711178792),(1297,11437512780696078565407),(1298,1720444885033213983),(1299,14020088513050473963612),(1300,16712007849),(1301,124258908332187),(1303,14093884498192760496183),(1304,522465389222207519),(1305,8302025743298712887456),(1306,16712007863),(1307,9187523506974262820904),(1308,21476155454),(1310,14362288225),(1311,9445818464106941358256),(1312,14093884496544566927454),(1313,2150128559605231334346751075393563),(1314,2576175540341064627155384631164976),(1315,3137895),(1316,1121528813937500344),(1318,139650795937950),(1319,1044962122512515238),(1320,1121523316177813670),(1321,309519165813126866775161995317),(1322,1607853794636234860),(1324,123709756727494),(1325,125908847050957),(1326,9445881521098324426911),(1328,896317493198864519),(1329,100062068400182),(1330,7748194942240954539450896461873196),(1332,279808000370424893023302664236),(1334,886403456061535570322036416582),(1335,9445818456959444705440),(1336,9445746393866908729503),(1337,1153045214429700129),(1338,9445818456958974943392),(1339,1148554810352263394),(1340,136904701681848),(1341,1044962122310688903),(1342,73675400093737),(1343,1153061708313157822),(1344,633901773896658352168423358624),(1345,15906209933),(1346,8523224525002509566087),(1347,8855256897381701705751),(1348,38387564200847577482264593),(1349,108203214782563847118823462),(1350,1148541614467727510),(1351,38387564200847577482338336),(1354,828762946816958503),(1355,111225861386506744800010288),(1357,131951059410985),(1359,111225344855152481691631633),(1360,14093884496544566927422),(1361,1711437685778710620),(1362,9298239956233342033961),(1363,1153061708312854707),(1364,11843381719552337100862),(1365,4686035992507624718367),(1366,14093884498194169970750),(1367,77380661380303427791585442),(1368,131949516365865),(1369,9297978755151536250903),(1370,14093884498192089202719),(1371,12483739827),(1372,14093884496545103724606),(1373,1080990362929848372),(1375,8855464076159304409142),(1376,1144039658134380649),(1377,1026907584580100126),(1378,125352446664809),(1379,1026920778719633462),(1380,9298240002412830990441),(1381,7785354762053523619990),(1382,9445818456959444811983),(1383,1153045214430617760),(1384,100066161918015),(1385,15301812341),(1386,633901773896658357116427010258),(1387,1148557009912447198),(1388,125352446599220),(1390,77380587633858430155210914),(1392,4279883343371878826016),(1393,77380661434355418943291554),(1394,1153061709319626942),(1395,13577312602188096593959),(1396,7261652348470038079608838326902822),(1397,175929444081696),(1399,571987392802979862),(1400,122060220457095),(1401,77078245444448234050519202),(1402,9445881522746920779935),(1403,633902378470194573580564201502),(1404,77078171589914098054824056),(1405,31434764813860839438417937),(1407,9187564042126802583720),(1408,122060220211335),(1410,2576128491667288936085707345477676),(1411,9150589481488032718968),(1412,175926021431313),(1414,886403455877045606638934573126),(1415,175932666011679),(1416,1819512527802261548),(1417,111225861386504545709457449),(1419,140204713124024),(1420,208924121661547),(1421,1711437685778686053),(1422,968387732626989206),(1423,63140865388220205712173265938429624349),(1424,1117010915759415416),(1425,9150584977888808198264),(1426,14094753694022032605231),(1427,1148557009375576286),(1428,139104932995304),(1430,519972560421519405021911862392804667146284),(1431,9298163434072474353694),(1432,11437841578103627202598),(1434,37783470270965980770877486),(1435,9372081033455855206583),(1436,1008898681346793512),(1437,14020088513050675290157),(1438,175925820129311),(1439,14906410433264178503712),(1440,1044935730676441223),(1441,4686036006804967112745),(1442,15237870862240094011486),(1443,13221798022),(1444,7932955736241568268447),(1445,118207567093831),(1446,15906668741),(1447,1153061708313157854),(1448,1040457421293019305),(1449,9445881522748665594029),(1450,1148557009375428796),(1451,2271899778577775274351287710793772),(1453,981902380337037398),(1454,1148540514956050484),(1456,25703202848),(1457,69825498357791),(1458,9371954918371362455710),(1460,139102583201844),(1461,14429904991),(1463,1148554810352263390),(1464,77380661366798129219485894),(1465,2941239),(1467,14093884496544365264951),(1468,1004420922859913246),(1469,140754200436967),(1470,140204444623079),(1471,140204444623080),(1472,10920940906132227260433),(1473,77078356174462170833608876),(1474,1148557009912316094),(1475,122060220809399),(1476,119860593524788),(1477,1040449725516660871),(1478,108202698242201285109932073),(1479,1080983771162443888),(1481,70126220951332925597876358),(1482,15436906723),(1483,1008872844031688745),(1486,14093884498194169970782),(1487,1153061709319905485),(1488,139104932995241),(1490,1396172513025081391),(1491,140202431144134),(1492,130857454854370),(1493,131407076188294),(1494,13355991191),(1495,4564012633351515192303627590049927),(1496,169332911300661),(1497,139104932864184),(1498,140204444491960),(1500,9335178533710866424028),(1501,92367097618472),(1502,6789158515682472804392),(1503,9445872513900143747292),(1504,77380661420841873899577478),(1505,123709488251039),(1506,14056855885013754445856),(1508,886400735277397600362601693191),(1509,1153054010859307153),(1510,136905372786872),(1511,139104932995256),(1512,968382783885336742),(1513,1148554810351878313),(1515,1035946125889290374),(1516,101165741252743),(1517,14093884491596093440062),(1518,968375085692944519),(1520,131952670613609),(1521,1085497268072390820),(1522,1148554810352246968),(1523,1121526065091354820),(1524,14093884498192559169598),(1525,14430027926),(1526,136905171460325),(1527,14765711556),(1528,9445872513349582594236),(1530,118210789040263),(1531,107598678099293235598630948),(1532,3088695),(1533,1126026915805282482),(1535,1135026966690889852),(1536,1148557009039925468),(1537,9445881516150320914622),(1540,1153045214564941983),(1541,140204713017569),(1543,8523224525002509721750),(1544,9371954918370355814558),(1546,9445881521099398504670),(1547,17114521759),(1548,1013431976714305617),(1551,107598678058758090038738980),(1552,9445881514501254799550),(1553,9445881516150522241214),(1554,77379554422519023688474774),(1555,1873563973359403112),(1560,23958298660),(1561,122060220809351),(1562,118211594543254),(1564,4686022498754260090912),(1565,631424986754742959874925396127),(1567,122060220711095),(1569,5172633491494854327299237135769750),(1570,4353710854812276621334),(1572,1860056470931300383),(1573,1067479019526881445),(1574,1720444885033271351),(1575,118211594215559),(1576,140204444549345),(1577,138003609215111),(1578,16711999657),(1579,88512699531280),(1580,1085469776657326242),(1581,136905372737720),(1582,140754200355045),(1583,16711614569),(1584,136905372795105),(1585,13577312605488242302993),(1586,238051851051040),(1587,8412679160296561352741),(1588,122060220784775),(1589,1441205210763886623),(1590,14899929223),(1592,118211594469511),(1593,572025877991522335),(1595,1396185707164639254),(1597,140754200436965),(1598,17181909161),(1599,111225344864159682557190192),(1600,545000433077641269),(1601,118211594469559),(1602,1855549574849921128),(1603,36574359997418663529668637),(1604,1008926177124515936),(1605,1945624866401976412),(1607,175930383720496),(1608,9408852908469007302810),(1609,1153061706366836926),(1610,66527433252917),(1611,175926021447709),(1612,8892344050210917433480),(1614,139653412757623),(1615,8560329705974398263431),(1616,63478060952964682481485132554750771262),(1617,16712081577),(1618,1396163716932083743),(1619,4353679326864830865430),(1622,1711436585126035509),(1623,1153060609606910157),(1625,136904567095465),(1627,89464348029142593159110664),(1628,1071984270166999175),(1629,981897982156013608),(1630,15101255839),(1631,591805464999363113123472277638),(1633,968375087236792486),(1634,981897982156128310),(1635,70126220951341721758015622),(1636,17181909175),(1638,139104932864183),(1640,139104932921569),(1641,19931766820),(1642,11437445230550093045801),(1643,111225344837137533896097839),(1644,126458737123534),(1645,309519165997544756919495245870),(1646,126457663250599),(1648,169331569106985),(1649,125359091237068),(1650,31435797800010367656861704),(1651,4685995463960208777248),(1652,8707908163813707710632),(1654,963883583311110295),(1655,115457101795695841719599151),(1657,38387859407305048609513501),(1659,11363716796102272720937),(1661,14093884491596093382687),(1662,968375087236645000),(1663,139103322169540),(1666,13577375657532561621039),(1669,633902378470293655521213210786),(1671,3726521555206640369705),(1675,136350113390712),(1677,9150598490336890331256),(1678,1693419988264484965),(1680,9150598493085333971064),(1681,169332911284274),(1682,136350784364664),(1683,9335178533710396661980),(1685,139104932995303),(1686,1013411082570817671),(1690,623994323909329235073576566948),(1692,3023169),(1693,1044962122310926447),(1695,1139547607271211080),(1696,945879886451055143739527192598),(1697,9408956494009484279928),(1698,9187559513781452013664),(1699,1139534415615606836),(1700,9408915964910768808070),(1703,896317493198864546),(1704,74962293160180313788874872),(1705,9445818456959310471328),(1706,15348154995619142377510),(1707,12282159176),(1708,126456051982423),(1709,1148554806459515039),(1710,124826276857169123925016614),(1712,13245334264205454065726),(1713,628946084029577244935070228630),(1714,1441214009675595793),(1715,4169450606598088540208),(1718,9335169517714511872120),(1719,14093884491596093440031),(1721,9335174024054931456054),(1722,140204444491945),(1724,117661570228367),(1725,72241841050081336164081814),(1726,1121528814003601508),(1727,9187527987483609169974),(1729,8818399452329718177942),(1730,762606126959570083925903876102),(1731,1072091136780915152650684932102),(1732,9150666049822886010953),(1734,9445872500154771439775),(1735,76775645027646455489609894),(1736,557130448407167381873001414798),(1737,9150611947249232846885),(1738,119860593524808),(1739,1139548709736685772),(1740,572008833413857312),(1741,8707908163813707751592),(1742,77380661434356521609183406),(1743,8523224525002106986646),(1744,1121496923267915912),(1746,314468809833471633322033012780),(1747,175924880678944),(1749,12819341484),(1752,572020928041885744),(1753,136349173751928),(1755,169332575789109),(1757,14020088513050473570349),(1758,1040455223410442399),(1759,38387564200843728721977375),(1761,1130507972356915350),(1763,16643981319),(1765,1148554809681158351),(1766,125355600846953),(1767,1022421581367271574),(1772,1396198906136027189),(1774,229254952820777),(1775,93091199274969922682601478),(1777,1139532215585407016),(1780,520002634509189900009194900716492094251014),(1781,68009715161141307633746065),(1782,539799287857172058024413675662),(1786,950363987262095510),(1787,125908712800453),(1788,421967749017621098016838501415330152333316),(1789,139103053660212),(1791,92368641335345),(1792,62870046294216368882516103),(1794,9445872508401713160401),(1796,455610297024296151944257675300),(1798,1387164214258737193),(1799,14765744324),(1802,105015575683230),(1803,9445872513899271258322),(1805,3984960646211910934569),(1807,15033376855),(1808,1153060607593316540),(1809,207264720265257),(1810,77380661420846272550281435),(1812,139104395993233),(1813,139646433435735),(1815,107598678045244540498288645),(1816,1139533865859792992),(1820,981900731069595782),(1821,26296165957179614920155153),(1822,139104395993273),(1824,1139547611097506017),(1825,131956831748201),(1826,77380661434356521609470172),(1833,1080963974248079414),(1834,131949516365852),(1835,1144040757646008425),(1836,126451958226996),(1838,8120885300),(1840,100063679012918)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2506352 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x166c12c89331569 0x20143a687f50f7b 0x20042f988070bf2 0x1fe413782e70bfa) (w 0x1ba454f426f8206 0xe438781d90e5a 0x315437588310f9e 0x17e4402859b097e)) (q (w 0x11f43b885f3100e 0x17f440081030ff2 0x9bc3ba88f305ce 0x266a137c7f30d92) (w 0x1fe42fc8805077a 0x9bc48d81d90206 0x20042f988070b12 0x1fd2081c2e70bfa))) (q (q (w 0xb9e3fb826f86ea 0xb9a231cb4f08c5 0x7ea173c7f30206 0x13bc36c82530d4e) (w 0x266c2c4891b024e 0x2e241db835c83f7 0x2e1457283e91bee 0x1a9e1a988050bd6)) (q (w 0x170c14284bd0541 0x1dd411a833301c6 0x40c1158c170fee 0x1fcc353824703b2) (w 0x124424f88010f9e 0x164c2c784650936 0x2e22150c8050bd6 0x14a41d78ad707de)))) (q (q (q (w 0x2e0c3c985c30b8a 0x8ac60b8e151b56 0x17ac2c9858f0b4e 0x385a294c2a1100a) (w 0x2b941f48b89076e 0xd4c1508529170a 0xb9c40285eb0b4e 0xb9e04187748543)) (q (w 0x15f4129812712ad 0x764106452988e6 0xf241738990841b 0x11fc1b742e78776) (w 0x1b3c38182a70b87 0x1fe41738bdb0e36 0x201c1a98a29093e 0x1fd45d088010542))) (q (q (w 0x332353c80507f6 0x1dd4114808f026e 0x91c12982590fda 0xa8440383530d4e) (w 0x4de22283fb0fea 0x4de09b8c550ff5 0x1a9e1fd847f0fe9 0xd3c4008abb0419)) (q (w 0xfe412c82db054a 0x201c40283fd0eea 0x1f3c3fd84790542 0x3662106c7f3026e) (w 0xd3e5e7899b024e 0x200425281fb0b29 0xfac6fb87f9069e 0x1bac15b87fb041a))))) (q (q (q (q (w 0xdbc61a8dfb06ba 0xd4c17386a71322 0xa8440381370f9e 0xfec3fa880501ce) (w 0x1b3c2ac41378ea2 0x354c5c441fb8cda 0x83644e8a751a8e 0xa8619d833f1711)) (q (w 0x19bc1b580af083d 0x40c3fb40af87ba 0x126c3fc4137826e 0xb9e09b856f0b1e) (w 0x31421a7ccdd0449 0x23c4c843f98936 0x156615b8bf487f7 0x1c6a353ca7f1751))) (q (q (w 0x16042e7872103f6 0x122c0e8852683f7 0x1b2651387f883a3 0x1fca36cc0e10e65) (w 0x1d363fb873386f6 0x1d423b8ce5d0fe9 0x162c380867f0236 0x26fa3e3c5690aea)) (q (w 0x46c38586770a96 0x22f62b4875101ca 0x16dc21284bd1b35 0x152c2bb88c70ff6) (w 0x39408d870b0cee 0x15a40e2814d0ea2 0x1fd41ef801c918b 0x15dc2bc87f70ff6)))) (q (q (q (w 0x1e6445e870b074a 0x763a880e50ad2 0x201a3fac94f1175 0x1f3c0e2801d0f8e) (w 0x18145c4401d918a 0x37dc26a88aa8c0b 0x1f3c64f86ea8f8f 0x1fcc72c848d084a)) (q (w 0x1baa455cad908ca 0xd4c46d86050d52 0x1bac15b85c28c0b 0x1816302874c8b87) (w 0x166c2b484bd0b6d 0x1bec28c842911e2 0x18143fd85771156 0x146421488f10ad2))) (q (q (w 0x23165ae836c917b 0xd14472c37b0fed 0x1eec0aa80370e5a 0x33a409381070a2a) (w 0x1bf415387ed087a 0x15dc455837113da 0x22f43e786050ff6 0xa8c23f88c5100e)) (q (w 0x1d3228ac7f306a6 0x37dc28a87bb87ae 0x2e9c4e482bc8a2b 0x145423f8c34917b) (w 0x31a4375451586a6 0x7ac00e872c8dd7 0x10a4478843902da 0x15a4402401d8a32)))))) (q (q (q (q (q (w 0x8e43ba85c719e6 0xd6c3a883970162 0x2c63cc81c518b2 0x1cb211cc0a711c9) (w 0x180464c87511612 0x314c01380b10a72 0x13b41a98589007a 0x20dc1dd83710516)) (q (w 0x19244558807100a 0xeec380867f0163 0x20142b488370b16 0x1e644a082530472) (w 0x18143fd85771156 0x2314403814d0fe6 0x14541a982a308fe 0xeec05844399bee))) (q (q (w 0x37dc3cc8253189a 0x237c380867f0b66 0x22ac2b4858b0dee 0x201c30287fb0aee) (w 0xd4c151847f118a 0x59c5a040b18a2a 0xd4c498814b189e 0x2c411c880482cf)) (q (w 0x10e40b387ed0fe6 0x2c6302851508fe 0x720b3c3d711c9 0x59c3248af1007a) (w 0x22ac3cc8df70162 0x7628a847f0fe6 0x7437583dd11c9 0x23c1b9401d8fe6)))) (q (q (q (w 0x21a401682ba8163 0x8e62b487be82cf 0x200a15dc8d11181 0xc4c15d43738206) (w 0x94c5bb4439862e 0x14e6041898e8a2b 0x1b62300c0f10c69 0x237c4b9463583ba)) (q (w 0x2a8a324c4ef12be 0x1b662b485750df6 0x200c5b480ed0419 0x3042375c805026e) (w 0x36c3dc472d85ae 0x14141f78b268f33 0xb3e24782ce90d3 0x200a478c0391c01))) (q (q (w 0x247e2d981370e66 0x1bac10687990ee9 0x120448f87f700ea 0x2b4c5b487f90fe6) (w 0x14642d981371006 0x1b2c1508416841b 0x200c5b48d4707be 0x23942f685b3026e)) (q (w 0x200c3f9820d100e 0x13a106c5b3026e 0x96441b41a5834a 0xd4c546874c8543) (w 0x1eec6fb46eb88fe 0x20146fd8ad306ba 0x723a6c3530ad2 0x49c55d87cf093a))))) (q (q (q (q (w 0x15d4455844f0892 0x2b4c30287fb0a8e 0x2b4c69388e4803b 0x1e662b488050fe6) (w 0x1c743cc87b11001 0x744af86d10dee 0x27b41b887ed054e 0xd746fb85a90e9a)) (q (w 0x201c23f83531bf6 0x1fec2b488050dd6 0x30d200ecad30c0a 0x11fc00e860586a6) (w 0xedc52d820c803b 0xecc5df820c8e9b 0x1ccc3fb851900ea 0xd4c3a68b890b52))) (q (q (w 0x1d441d286d880eb 0x30d403a88051156 0x1bac403847f06a6 0x1d4406f87b880eb) (w 0x1d43fb8bc30eea 0x1bac40388ab06a6 0x2d2c6b74075803a 0x96464288df0c92)) (q (w 0x32f42e187750ff6 0x1d440087330fee 0x1bac4038575003a 0x76455847f06a6) (w 0x22e409384230d15 0x1fb448d87f90b0a 0x33242c984650936 0xdbc15385f116fe)))) (q (q (q (w 0x1fec3a8835f1206 0xd4c23f88070b86 0xad203ac01d1006 0x12fc53487f90a62) (w 0x16ec0cc80ab0152 0x18c446386e9017e 0x101c35f86b70d72 0x1d440084710666)) (q (w 0x1d442e187fb0fe6 0x240c46280e305d2 0xeec1af87ef100e 0xd4c229847f1322) (w 0x200c09b81030fee 0x31743644075803a 0x14a438c87fb118e 0x164c3f6891b189a))) (q (q (w 0x16cc40086031992 0x114c23f89910776 0x166c2e581030fee 0x74401813700ea) (w 0x1c1c5a282228157 0x15bc4968aa30fda 0x1fec66e87f90afa 0x166c2ca8bcd0936)) (q (w 0xb9c4ae4199826e 0x2ac3a881990962 0xeec3fb845300ea 0x2644081836f186a) (w 0x11fc00e8803026e 0x31b44c9401d86a6 0x2a541724075931a 0x15a40f740ab97b6))))))) (q (q (q (q (q (q (w 0x6662f68b9e8207 0x179456e81c11371 0x7be2f681c18b4e 0x318a027c04f00d1) (w 0x291c381420d88fa 0xbbc32742b59ade 0x16dc2dc83cf0c72 0x1c4c2d08b9d0b9e)) (q (w 0x15fc32b866111be 0x154467b42e58b36 0x115a173c57113d6 0x25c42e43cf927a) (w 0x954125860e88a7 0x11fe38b886e88af 0x1cfa258c0b70d55 0x27a443545a1856e))) (q (q (w 0x4c443645c38fb2 0x142c22d80088c63 0x1a2e6fb843a88b7 0x2f843f385af10b5) (w 0x1ade1bc885c8b5f 0x312c3a546b990de 0x12442128df70d16 0xa3c14886ee8d7f)) (q (w 0x13f436f864b0c42 0x6bc28e82ef0326 0x86458c830f06fe 0x173c13f858b1546) (w 0x19dc37c87131572 0x195c4a2866111be 0x166c2b485b30aea 0xc3c1bf89b4851f)))) (q (q (q (w 0x2ae42e781af0a36 0x1c0433f857504fe 0x16cc58c86f711be 0x2a8c2cd821905de) (w 0x6be37c88c70ad2 0xa461d583b11975 0x46a11ec1ff0479 0x2fe410844fd83ae)) (q (w 0x15ec2b482650b16 0x328417789b28423 0x15d42b486d90b6e 0x166c2dc837f0b36) (w 0x1be446387010cfe 0x15d42c586f711be 0xa2c41b830f0ad2 0x9fc0c985b68a37))) (q (q (w 0x14760768da08327 0x18861d583b10fa9 0x26ea325c0df1555 0xf3a364c1f504ca) (w 0xecc71843cf8b12 0x4c670f81308dbf 0xfea375c0890e45 0xf6436543fb87c2)) (q (w 0x14e61f585388d97 0x2fc2377c0ef1bd5 0x17b45a947238bf2 0x1aa61ab86a88e67) (w 0x136a21cc3ef0871 0x12b436e44db8bda 0x14b6238852c8dbb 0xaea209c413079d))))) (q (q (q (q (w 0x12bc37142bb87de 0x1a962c286a48dc7 0x76a326c4710c99 0x15f432441db88da) (w 0x1cfe2b9893a8c93 0x90a045c08b175d 0x161c03d4235846a 0x21c4647880e80f7)) (q (w 0x203423a88148487 0x17d42d68e248e9b 0x1dd64a68aae8ea3 0x11723ccc0071299) (w 0x6de2ad89e5036e 0x1d823d8c33b0649 0x25ba3ddc75908ea 0x320c35947ed8bea))) (q (q (w 0x16e23f7c993052e 0x289a3fcc59d06fe 0x21c37047fb8b36 0xcf41a08d949003) (w 0x1c644638b1a9157 0x239612981fa918b 0x3652481c3df1865 0x318248dc3ab0762)) (q (w 0x7c4538491f8936 0x198c40941f187c2 0x1032498c81f1042 0x24ce2ae82d718a6) (w 0x2ffa49dc0910449 0x297420d85ad05ea 0x309445b83e712de 0x2506076824704a6)))) (q (q (q (w 0x2232162c3db0589 0x14a444c8d0f17ce 0xd0417988af154a 0x2ffc45b82f7067e) (w 0x106c56783bb07ce 0x16416e42f783ea 0xbdc17a8bff0a53 0x1f240768941058a)) (q (w 0x201450f8cc9103e 0x263423f42f78312 0xcec19e8313154a 0xbd41d58bff0ed6) (w 0xd4c23f44098812 0xbcc552835d0ed6 0x1daa23fc33f0682 0x21bc5598587194e))) (q (q (w 0x106c5678bff07ae 0x332440f880503ea 0x38ec43747c98f1e 0x103c3b589910e8a) (w 0x11fc3e4809901e2 0x332440f878f0812 0x10260c48805143e 0x305c2c98099083e)) (q (w 0x11fe1ef85f31322 0x107a3e4c439083d 0x350217ac41b05ea 0x1b54368866d0e3a) (w 0x192433a494184a6 0x255e50f8188929f 0x1dac0788a1d0e2d 0x10241d8842112bb)))))) (q (q (q (q (q (w 0xf643c78bff026e 0x255c2f983e707c6 0x20140ec8aee92cf 0x22644ab89fb115e) (w 0x5343c78ab30436 0x22dc129820f12ae 0x121465b496792ce 0x22bc0ec8d0e92d7)) (q (w 0x255c0be889913f6 0x10820bec1f504a6 0xec404a800105ee 0xf6c1f28bff0312) (w 0xf6e1fe896701da 0x13bc5ff833b115d 0x107c20d84510762 0x19a407686d1058a))) (q (q (w 0xaac10d8cd50f1e 0x317444c812708f2 0xff4000817d111a 0xf6c2c38957029a) (w 0x5f60c4880504a6 0x2ffa10dc2f712dd 0x10841f183d90762 0x102404c82f7883e)) (q (w 0x1fc34f43db8b26 0x102417b43db87b6 0x1e3c4ae83db0436 0x255c664821b103e) (w 0xf6c23f886f026e 0x29c41898bfe8437 0x3b4166853903e2 0x8ac0be881e85ef)))) (q (q (q (w 0x22dc437885d0312 0x86e17b817d8436 0x236c05780991869 0x22441d583b117fe) (w 0x164c10d83530812 0x40c440af82fa 0x2432057c3fd015e 0x11cc54b417d8abe)) (q (w 0x19b433f84b48437 0x17c427f86a685ef 0x10261ba885c87b7 0x46a23fc0db0e15) (w 0x743b844b583ba 0x1fcc00e826e8d4f 0x7635383730fee 0x9be27981230895))) (q (q (w 0x12fc197862f0991 0x78e0f481e286e7 0x2f020f4c6030b1d 0xbf403344c98b1a) (w 0x18be24d8b7e8b1b 0x1852353c2530d19 0x1a2a3b8c18d13ca 0x131c0e844e389c6)) (q (w 0x6a60d48a8283a3 0x15ec12880e112b1 0xc7e18f84b88fef 0x49225cc3e314dd) (w 0xf8c5ad480587b2 0x16b42f2490d87b2 0x25662fd896892af 0x1a0e34189a91681))))) (q (q (q (q (w 0xc3c49a8cef16ad 0x24aa49ac8bb0b9e 0x2be217bc66105ee 0x2e2c258495d87de) (w 0x25a65368a4092cf 0x2fb24b9c0871715 0xfa44c7497789fe 0x25f604884b092f7)) (q (w 0x15b4081c6fb0205 0x15e42bb88648df7 0x8400f82229333 0x26860ca8202933f) (w 0x218a4d1c09710c1 0xe8416549a9812e 0x109469a874a8597 0x8b453c43a18922))) (q (q (w 0xe8608c83a09367 0x175a271c4e31989 0x5fc2718355156e 0x180c6e583a1084a) (w 0x10945d489b318ba 0xb9410144e38922 0x33a421e818f020e 0x138c2f8852b1042)) (q (w 0x12442128ba909da 0x26cc62e8817016a 0x207c00e8571101e 0x138c1fe800089c7) (w 0x2e2a271ca7918ba 0x1acc15bc2b70052 0x109424889b306a6 0x203a271c4e30baf)))) (q (q (q (w 0x17e440885d714c6 0x33a2271cc5d09c6 0x35a2ebc2bf02f6 0x65c14348178056) (w 0x28d20cbc33303b2 0x2272271c4e30922 0x154410c49b38bf2 0x274e057887e937f)) (q (w 0x207a4abc3d912ad 0x1f4440d8829013e 0x2776271881318aa 0xaea4b3c35312cd) (w 0x259a15dc50b0566 0x266c4ee880f012a 0x1c04387ee812b 0x266e5c587ee92cf))) (q (q (w 0x1c4b389dd86a6 0x259c1ba880e92cf 0x724b3c80d1022 0x2ecc40f89e59052) (w 0x206c3e8809512ce 0x25662a84e31026 0x341434b80131bbd 0x1c4c38786610dd2)) (q (w 0x2ed423287eb1636 0x20a43f0822b146a 0x8fc62a8095003a 0xdc4b54967897e) (w 0x8c02c880893d3 0x5ec34d8143150a 0x192c3c1851d1b3e 0x223c00389dd10c6)))))))) (q (q (q (q (q (q (q (w 0x1d7c04a822b176a 0x192c3c1480989c6 0x2024044808110c6 0x8ac5da888f0ebe) (w 0x1f740ec84e3012a 0x192e62a84e312ce 0x32ea404c9bf040d 0x333405749678682)) (q (w 0x192e04a864b137f 0x1ca433b8c970ecd 0x1f945da88b104b2 0x1c6de878b0456) (w 0x20454286aa8e53 0x8ac6a28a250f16 0xd4c435856507fa 0x1e2a355cddd0e32))) (q (q (w 0x1d0451289eb9222 0x2e1c504c4fd10d6 0x1d02205c40b0ece 0x28243b349eb93d6) (w 0x102c1ae829b0e52 0xff46a287e50d56 0x19dc38c8cc90456 0x2bc4fb87e51bba)) (q (w 0x1f94444801d199a 0x25462a84e30c96 0x192e1ba88588817 0x2772355c40b10f6) (w 0x21ac394c0070112 0x252355c0950d56 0xdd443147298e52 0x2826115809493bb)))) (q (q (q (w 0x28363eb83750fb1 0x27c428882910b9 0x36c5754a1d909a 0x1cdc32189e89443) (w 0x382451080eb0cf2 0x4345b1877f0102 0x27c58b887103b2 0x289e414886e93d3)) (q (w 0x28744fb89e906ea 0x138c62a8a090e52 0x28744ee80950d56 0x1aac2718c550e52) (w 0x2543948a0c812b 0x274a04ac01d18aa 0x21844eec09f1052 0x21cc00e87db0e52))) (q (q (w 0x102c2718c550d56 0x125451a4095812a 0x125451a88108817 0x102c04a44e3812a) (w 0x138c4fd80948817 0x266a355c37509c7 0x20845b187770106 0x1aac407835316fa)) (q (w 0x743ce84e3012a 0xacc2304095901a 0x102c04a44618a02 0x102e62a87ea812b) (w 0x8260fa810d0411 0x138e00e81f504f1 0x153c5bd89af11ed 0x377410488b10cee))))) (q (q (q (q (w 0x217c242810d04f2 0x826073809503ea 0x12f429581971161 0x2fb462e843d09da) (w 0x82444784250922 0xc400e876d01ce 0xa6c205888110be 0x2ecc2fc8890832f)) (q (w 0x223c1798829116e 0x236c1eb8df7054a 0x27ec45887cd00ea 0x8261ac801d032e) (w 0x534447809f02a5 0x3174668800082a7 0x21c40a9849114f2 0x27ec45883fd0412))) (q (q (w 0xd6c205801d032e 0xd4c34c88e6832f 0x31540a987ea8413 0x22c41048871100e) (w 0xc40cb874b13f6 0x824438885f0ffa 0x65e46485ba82a7 0x6ae13f81ab00f5)) (q (w 0x1e1a104c3f30fe1 0x199c63b435984a6 0xdbc1dd80730ba6 0x12c21adc25306d6) (w 0x1664090440b810e 0x4862f385e509da 0x121604a825302a5 0x1dba333c50b1841)))) (q (q (q (w 0x1dfa34cc4b51a72 0x1e0c3b9878b13ba 0x1e2a355c3df07ce 0x4863c187730242) (w 0x2e3c65d88290ce1 0x274c09080ed05ea 0x94400e86ab170a 0x255c5be8c5d0cce)) (q (w 0x48612380950be6 0x274c57a809f10c1 0x21ec439801d1052 0x91c3ed8b7d18ba) (w 0x48404a82510f02 0x29e2394cc55090a 0x1f6c41488730002 0x17c443d85eb13a6))) (q (q (w 0x3ac34c87388f3b 0x723e6c78110f2 0x121409087290f3a 0x343c439412198aa) (w 0x1f6c5be887b03b2 0x121604a801d03ea 0x213c25e848b0a41 0x1ba41028107087a)) (q (w 0x15c433b867b128a 0x240427689d304fe 0x1214212849117da 0x21ec0ec801d03ea) (w 0x48404a87db16fa 0x3174439448598aa 0x14640ec8603077a 0x16cc04a8c550fb6)))))) (q (q (q (q (q (w 0x13321dec48502a6 0x1b6c0ba81c71a1e 0xbbc187864f136a 0x5d662685cf06fe) (w 0x1c4c3908aa30b6e 0x740fa857105ee 0x48410780b5088a 0x160462a87db10ee)) (q (w 0x12140a9859b012a 0x200441743bd877a 0x47c69d85d28b6f 0x2bbc4e383630db7) (w 0x10940a98095003a 0x1b6c4e347298922 0x21842db801d0776 0x54c21284910e52))) (q (q (w 0x9fc33a88df1186 0x1f6c695887b03b2 0x383400e45b7812a 0x19dc4a285b710e6) (w 0x21ec0ec809504fe 0xef44e987db1a56 0x4840038c55090a 0x3c454d827c877b)) (q (w 0x3814210427d81b6 0x2ecc04e84858766 0x17e462e8d2b0b6f 0x1aac652886a8db7) (w 0x19dc13e841b07be 0x383432b89451186 0x2542f98b7d1112 0x2c640ba82188d57)))) (q (q (q (w 0xbdc38987211546 0x83c05a85810b36 0x189a0bac57103ea 0xc3c37189b5070a) (w 0x142c1898462870b 0x10e41648b8e88c7 0x21ac1ef841f05ea 0x21aa394c5f30b0e)) (q (w 0x1e761ef83e7150e 0xbd423183ab171d 0x85408f879d083e 0x19dc13e8729138a) (w 0x383432b89451186 0x7d410786ab1112 0x5d40a98b7d0be6 0x48462a86db13a6))) (q (q (w 0x31741de8445012a 0x11140ba81530be6 0xef436d89d3012a 0x27ec3f2427d8242) (w 0x9f662a83bd04fa 0x72205c40b105d 0x1e1c00e427d84fa 0x1b6c4e9809504fa)) (q (w 0x259a231c121077a 0x106c2108acf07b2 0x1dbc3eb46ab81e2 0x32b41cc86ab0e56) (w 0x12fc4ce86ed0e26 0x17cc00e8c5d0fba 0x262c29946ab812a 0x740fa85710d56))))) (q (q (q (q (w 0x274c13e846302a6 0x315409080950db6 0x25cc1494121877a 0x2ada13ec35317de) (w 0x312c4de43bd82fe 0x10942488be70e96 0x1aae0418b1c88c7 0xa4a36dc0731869)) (q (w 0x83c1a98bef056e 0x12442128c55012a 0x1e765be81528e53 0x23c23fec5710039) (w 0x94c0ba480781d6 0xef61de845a905f 0x163c29586030742 0x315404a820f087a))) (q (q (w 0x2fb4248842507fa 0x237c51748798242 0x7d410281530cae 0x5fc55b801d08b6) (w 0x2fb42128095041e 0x21e408c81070242 0x2ea222dc5b318aa 0x224604a820f197e)) (q (w 0x2dba464c7130b75 0x315435f43ed87da 0x32fc22d82d705b6 0x109462a8095041e) (w 0x1ff42538bed0922 0xd1c2c6445b8242 0x35ec02a874b10f2 0x24ac06d8737020e)))) (q (q (q (w 0x19fc3308aeb0f4e 0x70c53d807f0dda 0xff4107884d197e 0x124421280950b66) (w 0x4844318bed09da 0x21ac0ec801d0ae2 0x1dfc62a845b0fb2 0x20bc0a9434788b6)) (q (w 0x254222851914ee 0x2ec1a344a78b66 0x740fa8571094e 0x116c3ec8863084a) (w 0x2ee0908c55012a 0x7d41a3c10d1245 0x48412880e3003a 0x25462a87d90176))) (q (q (w 0x14fc18a8b5a88b7 0x2dbc1f684ff147e 0x343c0a981c50be2 0x2ec2d9844502ea) (w 0x116c3bf8c550fb2 0x2540fa84950a32 0x94c1ed815287db 0xf6e24a8095048e)) (q (w 0xfb61ed83ed0039 0x1f641f689e510d5 0x18ea1f6c0bb18aa 0x48462a864b13ca) (w 0x18ea22dc3ed0176 0x2ec0908c551052 0x862253c01d07da 0x6aa29fc56f1386))))))) (q (q (q (q (q (q (w 0x265c0ba87210cfe 0x16cc10780b5145e 0x48404a84450f3a 0xf6c25383ed0176) (w 0x1d2205dc45b003a 0x54a0d5c12101ce 0x1c10483ed86b2 0x1d9c00e80bb012a)) (q (w 0x6ae09080e70356 0x54a104c5b3105d 0x111400e8209182e 0x31543f280bb012a) (w 0xfb460b80ba88b7 0xfb604a801d08b6 0x1ba427681c30ef9 0x2bac3c1867b17da))) (q (q (w 0x1dcc0ec81211052 0xfb43c5801d18aa 0x7d406e41ab8356 0xfb6071857101bb) (w 0x4840d58095003a 0x116e2ec840a8357 0x16cc22281750e9d 0x74090868d0a32)) (q (w 0x25462a81ab07b6 0x16365be81aa894f 0x227c17481b30709 0x251465d88bb0b9e) (w 0x19dc230853911be 0x47c3f087730cea 0x2d8c4cb8175094e 0x16340a985810b36)))) (q (q (q (w 0x2d4222801d03ea 0x16cc04a8c55041e 0x125428c80bb0242 0x1a2a05ac1ab07b6) (w 0x2fb462e85390a56 0x1f743b98461084a 0x2d8c4cb8175023e 0x25462a8445003a)) (q (w 0x146405d81210b66 0x2d40d583db092a 0x32ba05ac1ab0f3a 0x7642d38d67097a) (w 0xfa44e484c88177 0x94457b4175974e 0xaec33880bb048e 0x1194428833302ea))) (q (q (w 0x27f458b89010b4e 0x48444688890fba 0x172c05a809518aa 0x116c62e40bb96fa) (w 0x1c5be80bb17da 0xe8415183bc8177 0x83c48084631122 0x12442128c55012a)) (q (w 0x218a0bac97717da 0x5d444681ab813e 0x2ee05a8c550176 0x1cc5288d7b0f05) (w 0x15441098215023e 0x36c33688df0b9e 0x31fc4a186ed0dca 0x94c2c0820f0916))))) (q (q (q (q (w 0x4840ec87ad063a 0x13b404a80bb02a6 0xf043f8884c82eb 0xa46bd80db0baa) (w 0x21443be84250922 0x83c0ec87ad02ea 0x2541298c55000e 0x13b409080bb02a6)) (q (w 0x1f620bac31d0642 0x1244014837506e2 0x5d43ee87d7084a 0x48404a8c55041e) (w 0x28120bac31d0642 0x2a6c034804f0342 0x1aac435404f838a 0x35ec06d85d50782))) (q (q (w 0x8402787ad0f16 0x124452880291726 0x22bc3f28889084a 0xc8c18e831702ea) (w 0x315410784ed0a02 0x54c04a8253016a 0xa616b81210176 0x19d446a80730c09)) (q (w 0x1aac3c183c9136e 0x76404f88630566 0x22343ee8d2b1112 0x25462a802917da) (w 0x48405d8153016a 0x218c1db827c8053 0x31544468671013e 0x13e01480b5000e)))) (q (q (q (w 0xd4c2df82ff0771 0xff43948df70d16 0x124421280070242 0x34ac2eb417598ba) (w 0x13c01481748577 0x61c35f800882eb 0x315404a820f02ea 0x13c24884250052)) (q (w 0x124421282ba8053 0x263c1c5827c809f 0x26dc33a88d500e6 0x1c29c87830792) (w 0x48405d8153012a 0x34ac44481d90052 0x31543ee80b5111a 0x2d462a888d0356))) (q (q (w 0x61455b8bfa82a7 0x34ac2d482bf06aa 0x5d616f8095041e 0x2d40ba840910dd) (w 0x54c0908bed0176 0x16fc13e41758052 0xb7c05d8007009e 0x317462a8bed0052)) (q (w 0x2f9a027c15302ea 0x180c295843d168e 0xd5c62e82b7009e 0x10942488bed02ea) (w 0x83c05d802902a6 0x4841fe8c55012a 0x15cc41e876a8053 0x7408681f507b6)))))) (q (q (q (q (q (w 0x315405a80290fd2 0x1daa027c121012a 0x7d402788af04f2 0x2d401487e9003a) (w 0x13e090809518aa 0x12c205ac5eb0381 0x34ac05dc35312e6 0x138c3ad4153809e)) (q (w 0x10a404f87d910d6 0xa40908c55012a 0xa60a9804f1a56 0x38e2027c0090961) (w 0xe2c02740958012 0x169c2f587930b8a 0x70426f890c8243 0x54e2fc87ab11da))) (q (q (w 0x5d61d783b7009d 0x198436387130a7d 0x61e2b882050cba 0x1a8a0d5c2510751) (w 0x166c4f34279918a 0x1a140c8863884fb 0x60c4678bf70a42 0xc1c46f86c50dd2)) (q (w 0x23a4383870d0e1e 0x234c211857d0ff6 0x166c23384bf09de 0x216417080ae8307) (w 0x8b43f980b91766 0x35d442f802910a6 0x4ba0c8ca07101a 0x7340ea88df078a)))) (q (q (q (w 0x1bd415880190e0e 0x13bc17086630432 0x216442889f30b36 0x1fcc05c81910312) (w 0x214c42f857d045a 0x35d40a6802910aa 0x130c08885568313 0x49c490419183aa)) (q (w 0x1a240718b60839b 0x20c3e8884b0ee6 0x1f943ed84ef0112 0x17ac2fb85f90fd6) (w 0x75601487df0fd2 0x32ea158c5a70991 0x227420f82f50626 0x7542c9809906d2))) (q (q (w 0x2d8c3ed42bb8b66 0x20c09b87730576 0x164c2c782b10fd6 0xda401585b303aa) (w 0x1b542be89aa826f 0xfa465d41d58e42 0xaee6fb835c8563 0x224c4c642bf8522)) (q (w 0xf6415742ff8052 0x37dc5f742af8052 0x26e2189c175060f 0xc5e1f788c1063a) (w 0xa42191c37b0fad 0xd5e20f842107c6 0xa4465d83d90835 0xd5e4a883570676))))) (q (q (q (q (w 0xda64e082cf1b99 0x21a40f781990561 0x37c3a742b18f2a 0x109415b8696870b) (w 0x162c23282b79b9a 0xe2e1a9801d0ada 0xd4c23282b71381 0x1cc5c58696856f)) (q (w 0x1c040fa866d042a 0x1dcc1c58265003a 0x15ec1a9820f1786 0xe8606f82888717) (w 0x1a5c481874f0fd6 0xef63b983530f9e 0xf6e1c282890f9d 0x28c43ec80870a25))) (q (q (w 0x1fac3e786970ae2 0x150c3e743db87b6 0x1f6c07182810cee 0x1f7a1edc25107b6) (w 0x1f942ff84ef0052 0xed46a944098fd6 0x10c222dca751976 0x2a4313446187ba)) (q (w 0x118e19f89588153 0x1dcc1ed8cc90fa1 0x17c466c83f307b7 0x1f72248c2d70052) (w 0xb2c5f78b3b0546 0x1c8455185cd0732 0x1f7c2be87d30e26 0x339c126859b0052)))) (q (q (q (w 0x1f4404789910776 0x15c45b1877302b6 0x81c0f9834e892b 0x339c12384950cc2) (w 0x23c5f589910776 0xb5c014815b0fa2 0x1fac5b187730ae2 0x1d3a1a7c7e90922)) (q (w 0xd3e00e834f01ce 0x1f5c50a8333122d 0x1d3c1dd83a501ce 0x1f943e7869718da) (w 0x185a1a7c7e9069e 0xd3c50644918ae2 0x1fac5b18772869f 0x30d465d83e907d6))) (q (q (w 0xd4c34b8c33010e 0xd3c31d87d90f9e 0xb7c1f488bc869f 0x129e1f88cba892b) (w 0x8ac0408bbd0445 0x15444ef44c981da 0x138e2b887a901ce 0x6aa290c1f3040d)) (q (w 0x237c0a341ab80f2 0x51e37f86e90dee 0x1f412d82610ca1 0x1600286110c52) (w 0x358c5a8802b198d 0x40a03ec493084a 0x98c356425b8aea 0x98e2b687b884c3))))))))) (q (q (q (q (q (q (q (q (w 0x12d2295caeb0fcd 0x124433b453f8cee 0x7743fa455795d6 0x1884183458d84b2) (w 0x722dfc2db05ae 0x222c2df887d105a 0x22ec38c88c71636 0x62e2a5818a8b7f)) (q (w 0x1e5a2e6c3c11ab9 0x303a2eac3a5178a 0x148440e8949104a 0x19dc46f8945123a) (w 0xdfc1c182870cea 0x371c3094383916a 0x2514056820b0226 0xa0c33a86770c4e))) (q (q (w 0x1d9431c85a303ee 0x2104450864f05aa 0xe0c26182ef0ae6 0x2022056c8b50ae6) (w 0xe0e2b88945118e 0x130e2c584910df1 0xa2c41b839f0069 0xe9c36c40358db2)) (q (w 0xeec5e54035806a 0x5c3638e2e8517 0xc6c6fb45218cba 0x168e1a98cff186a) (w 0x20622ebc3df0f91 0x35b421045d98212 0x289c435460594ea 0x203a309c5f90bfa)))) (q (q (q (w 0xbbc2664617946a 0x13362b885b90432 0x185c313c127132d 0x17f4438886f10c2) (w 0xa44328b7f0bee 0x7a430bc7d90b1e 0x7a61fe85b30b96 0x1cdc07587311b41)) (q (w 0x218c6ee86770f4e 0x16cc66486030936 0x1dfc2e581e907fa 0x1f64313880f16c6) (w 0xffc3f18b2c83d3 0x6043278b3f069a 0x198446388df164a 0x1bdc177839b0cfe))) (q (q (w 0x40c36c87010df2 0x7a443684770b16 0x1f6441388670afa 0x21b2081c59b0ae2) (w 0x40c4328029147a 0x6063098cc88207 0x1b1c0aa80111311 0x383432e80170c8a)) (q (w 0x203a008c46d024e 0x1f6463380110302 0x46431802910ca 0x1b9c3b786010e6d) (w 0x1bac43784bf0706 0x21ac1168189199a 0x35d443841558172 0x219405c886b05c2))))) (q (q (q (q (w 0x2e60aa880f0052 0x8b405c8bb310dd 0x7443688630022 0x2e646288ce8023) (w 0x19a40fd86d10315 0x55612989c709de 0x55443883b302a5 0x49c720886b08e6)) (q (w 0x54e01488650fb2 0x60645c89251445 0xf9c17a852916b5 0x1d6c0c0877f01da) (w 0x1eac43883f9055e 0xa443281270b0a 0x1f6400e8cc9101e 0x26ec1cc8a7283d3))) (q (q (w 0x94c2cd8995134a 0x54c437857103d2 0x203c093801d03ea 0x1f6401488651992) (w 0x7a609388e482a7 0x88c3bf80ed04c1 0x8ac255824704b2 0x13bc0f4880f0dd6)) (q (w 0x21ac2cd847303b2 0x17cc2fe886f10e2 0x21943ec81530bf2 0x275443680110052) (w 0x21b2008c86d0022 0x4430181539946 0x21b463e85cb0b66 0x986128877e83f7)))) (q (q (q (w 0x1d6c33083a51191 0x218c25f8571040e 0x28a45e9849f10d6 0x44430886d045a) (w 0x7ec438801d03ea 0xd365ec86ac83f7 0x4160ee80e90209 0x1cdc1a68b630efd)) (q (w 0x4443081050737 0x2c5c43884ef04a6 0x2e844358471045a 0x21b4014886510de) (w 0x41642681fb003a 0x101c1df8b3d14d1 0xd343ad877f01ce 0x1dbc28f81110e6e))) (q (q (w 0x1b1437486bb085e 0x1c3438787110cfe 0x294c2dd829d0e26 0x11ac211822d104e) (w 0x21ac19984bf0ae6 0x203c503886302a6 0x44430884d020a 0x54e436802910ca)) (q (w 0x21840a983a50eb5 0x6c414141538022 0x2a2c1e282ad025e 0x19fc4af88df0e06) (w 0x3a463186ed0dca 0x534430886703ba 0x15f4426846b0846 0x219443884ef0322)))))) (q (q (q (q (q (w 0x218c2b9886b0052 0xbb41168b17140e 0x203c436815310de 0x21841cd8011020a) (w 0x21bc58b88710022 0x74436822d02a6 0x54e5b1801c81d3 0x1d6a0d8c22b179d)) (q (w 0x7ee27984f1163e 0x1bb2141c1b110d9 0xccc277853118ca 0x2194426828310d6) (w 0x1f6400888610052 0x1d6a141c86d01d2 0x2184141829d81ce 0x2c5c43842838022))) (q (q (w 0xa0e436822b0506 0x112c156c547040d 0x1bb4372866112be 0x44430884d0386) (w 0xa443281270b0a 0x21b4141880f03ea 0x3a43ec886b03b2 0x91c0ae8cd48387)) (q (w 0x70c2768a0b05db 0x1f64014886510d6 0x17ac141880f01d2 0x24020e1c86d10e2) (w 0x1484706434d8936 0xd3443184230ae6 0x219443881c3109a 0x3a43ec886d0052)))) (q (q (q (w 0x185a0e1c283101e 0x3834431834d8936 0x554332886b128a 0x203c09381c3138e) (w 0x21b401488650506 0x21b20e1c0e90fb2 0x92430f42838de6 0x195c461895f138a)) (q (w 0x49c70d8e0d0996 0xa0c407839b8b0a 0x21944318a2710d6 0x21c43ec886d0052) (w 0x21840e1886f0206 0xd34141c0e90022 0x2cd21a6c86d01d2 0x32b42dc853109e2))) (q (q (w 0x2bac1278403080a 0x231c37486750a66 0x15c433286691186 0x70c2a1886e849f) (w 0x193c59a8388877f 0x13c4262806f00da 0x149c0028b110cc2 0x5408484270a62)) (q (w 0x100c2008405001e 0x1b9c57585c3039a 0x85c1df86770c82 0x76412789c5174a) (w 0x49c0fa834d10d6 0x219441388670b0a 0x3a43ec886d0052 0x70c437801110c2))))) (q (q (q (q (w 0x1f6414e8aea800b 0x3e008886101d2 0x1ba463f81fb0a4d 0x3c33b867b118e) (w 0x15c40148865104e 0x21ac0ec884d0666 0x14407822b17ca 0x70c437810310e2)) (q (w 0xa0c436801110c2 0x2132002c0e90fb2 0xa4432800508f2 0x1607487d910da) (w 0x565d8800f803a 0x162443185231a39 0x1be09389f080db 0x42c2aa826f0f3d))) (q (q (w 0x3a610182070212 0x1242081c1c919ad 0xecc4d141c3874a 0x2561aa80948393) (w 0x178a0fdc02b0899 0x1774685424f929a 0x254465d426f8b4e 0x1f1c65d428394ea)) (q (w 0xa764e08dcd06d2 0x144a1a6c56d0039 0x17d41ab83698126 0x36c13143898fd6) (w 0x1f421dfc01d0a06 0xeec5c383bd877a 0xe241df87e90542 0x23ca150c0c506a6)))) (q (q (q (w 0x20c34b8b01045e 0x1dcc1c4c3fb07c2 0xe22150c5890542 0x8bc05143898b12) (w 0x162434b8b01010e 0x2f6c3ef43bf841e 0xf7c3f582650716 0x1bdc46f83bf0776)) (q (w 0x1dcc1a6857b0b16 0xe2e15087e50712 0x25a43ef85590d2d 0x162c37b895f11be) (w 0x2fac3f582a70aea 0x27b404483bb07be 0x1f941a6838b0fa2 0xb043f5438b8542))) (q (q (w 0x7743fb8cf30fa2 0xe2c078874f0e56 0x1dcc1a682a10fca 0x22418d42a18712) (w 0xa845f082b7053a 0xa860778418853b 0x1f6215bc5f51845 0x1f6a14ec29d1776)) (q (w 0x129a14ec29d0646 0x21a46f142c187d6 0x23434b42b18562 0x1a2046c35306de) (w 0x318c63f872b038a 0x13bc381895f0dca 0xc8e01487df08d6 0x1cfc21681f9099d))))))) (q (q (q (q (q (q (w 0x195c36082070d26 0x91c0fd43898ae6 0x237c48e85d10fa2 0x170400e85990712) (w 0xc8c3f285f7061a 0xbec3ee846b0846 0xa6c17e8df705e6 0x15f41ae80130046)) (q (w 0x1fac6f182bd05d2 0xfac1f882c10fb6 0x1f4c1dd83e107e6 0x1f5c2d983530fbe) (w 0xa4046831f054e 0xdb20fdc29d0fce 0xd4c04681fb026e 0x1dca046c29d0fce))) (q (q (w 0x35ba09bc08d02a6 0xc5c18941539232 0x19fc12c88be83f7 0x1f7c3f28d6f0e42) (w 0x1a5c61983bb0052 0x1dcc14e87e706a6 0x19bc15f42c1811a 0xd4c16087db1366)) (q (w 0xb0634b829d0fce 0x1f7415a82a718e1 0xa43ef87e50582 0x30cc1dd808d0ee6) (w 0xd4c14e87e70d2e 0x1f6c04e845a811b 0x17dc5e78381026e 0x23614e87e7011a)))) (q (q (q (w 0x24041f783130949 0x2343f582b1092a 0xd4c01486971866 0xbfa046c29d0fce) (w 0x2ed42f985130132 0x1f6c3f5809987be 0xa743f3808d069e 0x20c4f683bc826f)) (q (w 0x1f6c3f4835306da 0xa743f3808d069e 0x19fc51c82828563 0x22ec25287210bfa) (w 0x1dcc12c83d7057e 0xac41dd83e107ba 0xd3c3ed87e906a6 0x1f7c09b857d011a))) (q (q (w 0xa0e14e87e70052 0xafc12c80b90fb9 0xf841ee83d70ee6 0x1fa41a980290fbe) (w 0xa0c63087e5026e 0x1f9c046834f0fb6 0x2363ca8075053a 0x198417287131b75)) (q (w 0x7205cc5710b36 0xa43ef87d105c2 0x132209bc29d0fce 0x1f642c185cf048e) (w 0x1f7c277859b011a 0x4dc14e87e70052 0xa0e2aa8206826f 0x1c6c36787d70a5a))))) (q (q (q (q (w 0x742b880b9026e 0x1f7c3e987e109de 0x1f9c04687d90052 0x17f46044137853a) (w 0x107a158c29d0fce 0xa4419d82bf81da 0x4dc3f285fd0562 0x302209bc29d0fce)) (q (w 0x1f9c09b87eb0be6 0x150c00e42b1853a 0x1cac08d87d10cee 0x324c19e8dff04e6) (w 0x3b41ab841f0fca 0x17cc3a782b10522 0xa743f381370fd6 0x2bc2fc895a8237))) (q (q (w 0x46e14e87e70236 0x1fac3f283d10b19 0x33243f485f30bfa 0x1cac0d587d1199a) (w 0x160c06d80f1003a 0xa43ef808d0fb2 0x46c3b9829d0fce 0x23463987d8826f)) (q (w 0x17cc3f583850fd2 0x1f9c09b841b0bf2 0x4de08d8773053a 0x7411581ab0fa1) (w 0x1f7c04687d90b06 0xa743f38bb50052 0x2343ec8c730fd6 0xecc3a787e901be)))) (q (q (q (w 0x46e08d8773026e 0x17dc2c7849b013d 0x1f6c0468a0c826f 0x333459c411b8236) (w 0x2343ec829d0fce 0x7d415642918fae 0x1c6c367801d0a5a 0x212c0ea8bdb0cc2)) (q (w 0x390c08d83bb0fd6 0x1f643eb82ab0a32 0x1f9c01487df011a 0x75614887d1053a) (w 0xa439183e70469 0x1f9c0ea8b390bd6 0x1f5c28c811b053a 0xa4404687d9013e))) (q (q (w 0xc54190853683ab 0x126c269880b1bc6 0x7543f285f70236 0x1f6404f829d0fce) (w 0x284462641d5811a 0x743e8857103ea 0xa743f387eb1992 0x7543f4811b0776)) (q (w 0x8d41f383da846b 0xd3c3ed87e90236 0x8d614e87e703aa 0x15542a382070039) (w 0x1f5c72185a50523 0x1c8438d86610d9e 0x17f420487eb173a 0xd3c3ed82350be6)))))) (q (q (q (q (q (w 0x46c1dd81d50fd2 0x1f7c04687d90b06 0x23614e87e70052 0x215a00cc019025d) (w 0x1aa415e411b84ae 0x24cc31541d594b2 0x8d62ae836b082e 0x2d5c12e830f0789)) (q (w 0xf341e982d4853b 0xa416f81d4855b 0xac61da894a83ab 0x1f52160c3d70fa9) (w 0xb561d9819901ee 0x2eca172c0ed0a05 0xbe46cb42f3845a 0xbe61d98e210b8a))) (q (q (w 0x4142408c950039 0x7d44c5410590c6 0xd0404a883485ff 0x174421805500d6) (w 0x7140ee8743007e 0x22b445a825304fe 0x1e3407682e5083a 0x15cc17f430d8766)) (q (w 0xbcc445801d061a 0x222c2b98a3085ff 0xde417982ff003a 0x27c0084105820a) (w 0x38a439b4011820a 0xbce0ec81d710d6 0xa1217fc47f0a05 0x98606d80ed04c2)))) (q (q (q (w 0x98424285ef0485 0x1c0433f82f305fe 0x15ec107809700da 0x23424689a90ad6) (w 0x702008c011020a 0x17bc60584df1a86 0x38a4098406d8766 0x1e340d58802820b)) (q (w 0x24f428180db05ca 0x4c42fd838105aa 0x19d446f87888383 0x23404f87b31a4e) (w 0xbe2121c3d10766 0x24e40538a4d1b56 0x27404988430486 0x22d449e81c1103a))) (q (q (w 0x1e343a1838105aa 0xb9408285fb0a06 0x2b402141058262 0x149c45a84f709ea) (w 0x1e6c10684a305d2 0x222c34188351b12 0x77419b88a11082 0x19ec37486770c5a)) (q (w 0x743b488ad1432 0x10e4218939048e 0x1f445a864d112d 0x286433a804300da) (w 0x1e3406d80f10e86 0x2b2c1238d2d0146 0x22b449c89491a4a 0x20744218825020a))))) (q (q (q (q (w 0x10e3e2835f0262 0x18c3f182f10db9 0x18946b387ff0236 0xcdc01b88df128a) (w 0x19dc33d825907a2 0x14ac3c687430cea 0x76406d80ed01e2 0x18dc268407d811a)) (q (w 0x149c573804509de 0x1f8c0ab806318c6 0x251432186250dd2 0x14ac33b86790cf6) (w 0x7640728337006e 0xf2c2e84045811a 0x1b743d28545049a 0x149427b84f51b0a))) (q (q (w 0x19d446f81d90a4e 0x25143f1867b0dd2 0x9342e840638cee 0x25a46c281330a8a) (w 0x10640ab83bb0236 0x76419382c705a2 0x190c33a88df12be 0x19dc4a287e30cf2)) (q (w 0xbbc17880c2815b 0x1ba4056852700c6 0x14ac33b867b0c5a 0x2340ec88a11082) (w 0x34a099c13100fa 0xbc469080c1014a 0x149c03182e905de 0x19ec056862d0dd2)))) (q (q (q (w 0x4c445088410cee 0x12a405e406383b2 0x34406b82eb0726 0x18c13f82471b22) (w 0x37c3c6805900aa 0x1f402287430266 0x10a403688b5127a 0x23404f85af03b2)) (q (w 0x1da442180130086 0x41445685b3104a 0x20743e283b3003a 0x16a42e340438262) (w 0xd0468d81a50352 0x6aa022c06b00ca 0x9d2031c58701be 0xd8c032c6750a8a))) (q (q (w 0x161c622828102b6 0x201a03ec1f504a6 0x272c1808d210682 0x1140b2816303ca) (w 0xe45ec8055045e 0x345c03e80e50e86 0x210c031878d01da 0x1b445a88030ed2)) (q (w 0xecc021820f0022 0x10e1af87c50262 0x169c6ce86af0b89 0x1f607e870280db) (w 0x2534288850b1b39 0x10c436409f95c6 0xb7c16d8348815b 0x30614e8a64817b)))))))) (q (q (q (q (q (q (w 0x257c46f818b1541 0x7dc11940d189de 0x4162b48c8681fb 0x42c074860d1791) (w 0x15342aa81f703f2 0x3a623c82070406 0x117a099c253035d 0x14b20b1c45d1a92)) (q (w 0x1c6c33086cf0522 0x10c45986a30e42 0x59643688b5112e 0x4820d2c589001d) (w 0x2e140bd81850482 0x17ac014849915ca 0x61619b86868243 0x1dfa0e0c34d0f71))) (q (q (w 0x213424681c105ca 0xecc06d89d710e2 0x66426d8b5a8383 0xecc3d5880516aa) (w 0x4442641f98bf6 0x704046420d901e 0x140c0d2886d014e 0x36c1318870814f)) (q (w 0x140c0fc801d0efe 0x3c431848105ca 0x21340538011101e 0x5ce0b9808c814f) (w 0x210a0e0cb731719 0x34437241f9810e 0x13bc12981270a62 0x90e659808c8483)))) (q (q (q (w 0x170201ec03d0119 0x65c203426195aa 0x36844cf86e0832f 0x3a13ac8110f02) (w 0xa161dd83c113da 0x6260c488290119 0xa463a982310ebd 0x8c635982310d35)) (q (w 0xb560868cd312d5 0x203216dc3a50b75 0x5bc04642df86f6 0xedc1d7800882df) (w 0x178c49f8a3e85e3 0xfc41f58c8885e7 0x11c4243889685f3 0x39c071874885ff))) (q (q (w 0xac62fd82b08603 0x13a186c097101d 0x243a027c3e907de 0x1c149430f893a) (w 0xc561bd88428527 0x12c41878aff0d3a 0x1dea187c2930532 0x1a9c45c810f182e)) (q (w 0x15cc10389450cee 0x2c0fa830f0d36 0x12c467f86e10fde 0xc3e34f80070526) (w 0x25c3ea8ba1026d 0xb74258830f0d5a 0x1a7c00382d905c6 0xf7c4864137803a))))) (q (q (q (q (w 0xabe2f982ae861f 0xbe2021c3790085 0xa46b942f987c2 0x5862b88160862f) (w 0x17216bc2d70f8d 0xa41c7405d81de 0xc8e003840a8643 0x40a12ec4ad04b9)) (q (w 0x3bc045410388e6 0x3be2c089408117 0xdca1a6c4ad16ad 0x15d437d434f88fa) (w 0xd8e2b8892c86af 0x98a0c8c5730321 0x166c592426381be 0xe162be896886e7))) (q (q (w 0x16320d5c5870355 0x42c6fc438981c2 0xe3e2b886948717 0x165c116c22d0119) (w 0xebe250808c8727 0x2320f2c1e50119 0x127c04641e783ce 0xefe24e808c877b)) (q (w 0x2321e2c4930119 0x8a404643cb892e 0x7ae0f5808c8453 0x2320f0c1e10119) (w 0xfc04641df83be 0xee01d808c807f 0x232113c2270119 0x4f40464135826a)))) (q (q (q (w 0x4ee09d808c827b 0x23208bc1170119 0x5a404641398272 0x5c60b8808c82d3) (w 0x512046c16d0119 0x5340a44145829a 0x4660a681188293 0x12a20b6c14d03d9)) (q (w 0x53425241ed829a 0x5360a6822e879b 0x1a82117c4ad1269 0x251c039830f0422) (w 0xa5c4c9813706de 0x52a108c35f05b2 0x1dea1e9c4b1091e 0xdec37082cd0422))) (q (q (w 0x210c34e84651326 0xf4c35981270936 0x12c41df848f0d7a 0xd7c187836a8423) (w 0x10fc0d1811887a7 0xa4c14c81a38876 0x8b42ca43db8422 0xc56108831507f3)) (q (w 0xa6442181a307f1 0x27421ffc2110526 0x1a8408389750cb6 0xf4c21f84bd0732) (w 0x1b843f7868b06ba 0xa5c4c98137062a 0xffc16e82e305b2 0xa4c10883db003a)))))) (q (q (q (q (w 0x10fa108c69d0532 0x2740b942dd877e 0x388c68e409b8136 0xc56553821c82e7) (w 0xb7434e80ff0b61 0x3fe14c82930962 0x15e42bd87ef0d59 0xb3411c877a85bb)) (q (w 0x8e64c981370fde 0x120411c83790d59 0x1b8400580ff0d36 0x2e003869d06f6) (w 0xb742c58e230d35 0x15a435680070422 0x3fe0058a7d026e 0x1104108c4bd0705))) (q (q (w 0x377434d8203020e 0x162c38086f90cc2 0x4dc2b482990526 0x3fc2bc800b14fa) (w 0x3fe0dd81448017 0x2922005c00b0039 0xee20a2c22d075e 0x16cc149829705b2)) (q (w 0x5140ddc00705c6 0x4dc258800b1086 0x68c1cd869a8473 0x4dc115801d0d66) (w 0xa435e82990526 0xa6611c800b1086 0xa642cb85fd0375 0x4dc00588430962)))) (q (w 0x8ac62d83b88377 0x16cc14982770d66 0xb8c16c82970d7a 0x1a6c2b78029000e) (w 0x4dc25881bb0936 0x2c4218239003a 0x533 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1157563659410940000),(1,1135044010865795230),(2,117655797940277),(3,163),(4,119860593524871),(5,1097849),(6,229255959453746),(7,14362280022),(8,9335079445721493610551),(10,1387226338746097717),(11,93393320049403090404974596),(12,262464748901864310168371920935),(13,130868802688602808906743815),(14,52),(20,2040039),(22,1148550411634647175),(23,59847953106111429574983815),(24,17047003262),(26,1416267481396878667906751005728288923611021341),(29,79723788034088),(30,9195020328),(31,9731907624),(33,139104864624713),(34,42041865961419185187322535119164604536),(35,1013430326641557663),(36,238052052492341),(39,1148549861341847756),(44,123708950962311),(46,1013430876330254481),(49,391843407708020765),(50,1445725307226800183),(54,77380661434356521609429182),(55,4685936895723972141088),(56,15827698255900247826451),(58,14899929250),(59,1139543212379906212),(61,71946534327728328598774704618162470952),(62,38387896287281850947977286),(69,68009087940328049477820551),(70,8560081975006121230376),(74,14161658060),(75,16979533911),(76,140204444491991),(77,1044931881580372008),(79,633902378470248612377576964258),(80,4612194981816908029988),(83,1139543211977130070),(84,124826092160020063264694301),(85,63477898356985088577031112086896042078),(86,1139547059528859721),(87,138555177050236),(88,8191322758108935544991),(90,9408979025201693687970),(91,1097841),(92,6267579042081445970161584059203637),(93,16108019927),(94,131956093886608),(96,285857938265479719394820416768816821898496844333695020),(102,8486470663285670854790),(104,124826276857169123924754470),(108,4868370109736605151514842136567958),(110,522447796901773343),(116,487335527061660919453466077400038759563305),(119,1616862092596797462),(122,1148557009375518910),(123,1148550411231920335),(124,31133566489232894025179177),(125,7181353014),(126,15975429841075831218202),(127,860287595594170409),(128,2150173131189928875084353894891550),(129,13577312601638340780073),(130,37783396506504934216425501),(135,139654150996065),(138,247607956756593339174915981316),(139,125905692565544),(140,11544076329),(141,1720444884227964975),(142,15302230181),(144,1148557009912463550),(146,1153060607929073883),(151,262460819745340580137078677510),(152,16644833367),(153,933445177628180501812058972213),(154,100617059360808),(155,1097852),(156,100616522227752),(157,127005875298344),(158,127004801294376),(159,8560329682882506645654),(160,9335137996365948010660),(162,136905372737576),(163,933445177628180507861923258416),(164,1035923583015108649),(165,126458267099270),(166,136351858475049),(168,1387137825576919049),(169,2576145825246059586599376893771807),(170,38387564205356124442370086),(173,572020928041885728),(174,170981641928745),(175,36574359943347429045411857),(176,1387177408666705956),(177,77077581330138584218648710),(178,628948501844255396862519656521),(179,9408924972111030304974),(180,6789194543930004275240),(181,4685981958111477760031),(182,797232803100098601),(183,8560118003803140194344),(184,8560118009300832550952),(185,4464643547775124283433),(186,139104328851662),(187,1400675013140848681),(188,311994441502403637526588129310),(190,9408969982265693298838),(192,4353679328514568085533),(193,21104030021522241120936937458699518024),(194,13577312604388730675217),(195,37782916828106973113630756),(196,75263933868855918030553141),(197,13208422760010325221414),(198,102266259734690),(200,4169459613248996679725),(201,114859759342613977125863469),(203,37782916796577930048831520),(204,140204713058509),(205,77380587593335930254500013),(207,77380587552798587014054061),(209,1044961022799544361),(210,16711860310),(212,1941645),(213,391843407708028959),(215,933445177628180501812059029557),(216,139104932995255),(218,126451958202455),(219,631425288912419899384035377314),(220,76473708756679523212951740),(221,1900678),(223,633902377990552206066352316566),(224,93997819861729392307134505),(225,1878069770600226845),(228,1139532216121892960),(229,175925014814737),(230,10920981455022487576612),(232,111225787599515054718165033),(234,136904298946775),(237,3800484180133484576809),(239,97318524297256),(240,132503030849576),(241,1085469776657268881),(242,97318390079528),(243,132503030833192),(244,38387896273771601955577897),(245,132503030603816),(246,1117024664621465641),(247,9408979020803647176866),(248,9445746393866707402911),(252,136353871487096),(253,633902378470248624474554032338),(254,1932092072588951571),(256,12215279771),(257,20669964324),(260,38388006963242140734758953),(262,9335079445721494503510),(264,229264080216117),(268,1711436586065690677),(269,111225861386506744732450857),(275,12416639016),(276,136901614297128),(278,16711622696),(279,34894767858756870447681648983888226573354873077804),(280,564555668983117193634101239849),(281,15975429841075831193626),(282,633901168695811224612172939479),(284,1097768),(285,67103426629303556990222478),(286,860288146155643045),(287,67),(288,38387564205356126120108073),(289,136904567095336),(290,314474553079800153585719427120),(295,77380661420844620061180066),(301,4686036011203886415976),(302,33853944789819433645621292),(304,77380587633869427754893522),(305,4686017987455299608605),(307,1139547059999326328),(308,860288145685758111),(310,1148522919883980959),(311,77078356057357582922604706),(314,616561846420609294441986310174),(315,38387674881315867560681513),(316,4686036006804967432286),(318,4686036004052832485408),(321,169332576116789),(322,824228558851022943),(324,572025875844210720),(325,1153054010858676319),(326,6715326481396899692597),(327,93394205601241306692567093),(328,564555667839283951424879534108),(329,1613958),(330,126458200121478),(331,14161297542),(332,1097855),(334,34894767849227302456351526789156392205895061585964),(335,1148554806526181472),(336,8302034753246813479057),(338,15302492357),(342,123315119551120690450546719),(343,1148554810285105371),(344,1139543211977056444),(346,38387564200851427920756767),(347,1148550411231813822),(348,126458200178887),(349,1031445275578351822),(350,126457663250566),(351,1153045214564843679),(352,74961702855361106359713912),(354,1153045214363123871),(356,1153045214363574432),(357,2576175538225075449395465035399212),(358,123709488152735),(359,1085494519158989007),(362,3726571094802407170056),(363,1085494519159013581),(364,13758644358),(365,1711436585126076445),(367,100063679094838),(368,4686036006804967055413),(369,14698168454),(370,139104395993247),(371,114859316620751256066301993),(373,8523251546600273862791),(374,7047165199543481835561),(376,139103053660295),(377,6491004975546894108331701077385248),(378,1153045214564819104),(379,130870573927336648942985257),(380,1004420928095117408),(383,1117019159009239113),(384,10603995169),(387,1031445275578392782),(388,1148557008301383839),(389,9150566960191495512184),(390,1139528365683712054),(391,1148541615004549206),(392,129661352860747545828704270),(393,9335133491116314910926),(394,77380661366775036320866470),(395,1139547601768284214),(396,4686036008453496111135),(397,123709756727446),(399,15436669071),(400,77380661420850671200747726),(401,131956899299543),(412,111225344864159682556985361),(419,37782658384512368349880352),(422,277331515718263861816842534956),(423,37783101282035263670394928),(424,13208440776058102145091),(427,4686036011203349512245),(428,572025879736541237),(429,64987511328579828742283317),(432,124826276857168573564903465),(433,4686035996358868394037),(436,140202833797281),(441,14094753694022233931823),(448,140754468872411),(449,229256563884085),(450,945894393560867997995703713862),(451,194071587364914),(452,38388006990269788430000145),(453,51509734987502575441508606129801043986),(454,1148541614467727558),(455,114859317102700197466578997),(457,140754200363048),(458,2353039321721917269672125079879748),(464,4686035974915774210077),(468,4353710854812477947926),(471,136905372803112),(476,9298167939327006965956),(478,136904835899432),(479,132506789388328),(482,128108608659496),(483,106389051208812818512216095),(485,132506789404712),(486,1080992019110461481),(487,139652339015799),(490,77077913376038260135559344),(502,563003283426680863),(506,6510272540),(507,67706856489930191304130590),(508,16712007720),(509,123709488029855),(518,8486502191235264528518),(521,9371891827838632796279),(522,1026943868463816800),(531,169333179736117),(536,9187564039927511089359),(540,1153061706769506511),(553,68177841807432),(554,123709487997087),(555,1751958533391613983),(556,69520835582720337681768598),(560,9187564039927376830671),(561,1139543211977195725),(564,126459139006569),(567,131956831363177),(584,229256563753013),(586,140203169374423),(597,4686036006804967112752),(600,1966214),(602,175929443983377),(603,9408924972110761615519),(604,9445881516150522241184),(605,13577312604388730732585),(608,125352446558295),(609,37783396506511534105264181),(614,940944446718709459339522252844),(621,77078356138415229255475362),(624,175930383663151),(625,563003283896442909),(627,1080994217999302828),(628,7261865244234405326973907923181621),(629,77078319244940828349309135),(638,175924612145169),(641,139104395993248),(644,1117020816129425449),(646,9408884439714383716527),(649,140202833797270),(650,1720444884832075831),(651,1144045712428351662),(653,2576175541247722080363811120365630),(654,1121520014555603080),(664,13577312605488242360361),(665,175929444253737),(668,14698602655),(669,1693419988264484917),(671,228706002116625),(673,229256563449909),(676,176480005316661),(683,4612194975766372753440),(684,127008022913159),(712,136354877857879),(720,8560329705974398378119),(721,1139536614907371670),(722,108202919607636519910301769),(730,1711436585663037499),(731,9445872513350320816353),(734,9408884439714182652111),(735,337595835146166118671682436907806738595869),(742,1022576860013929463193937829926),(745,1720444884026638398),(746,314474552489441279634735104029),(747,9445881507353758130336),(748,89464532510094128935411720),(770,5192923331156999191128259740041336),(772,13208364209366677250121),(773,31435797858557162812678176),(775,1751958533056086060),(776,1823994134176776196),(778,1126024165750956215),(780,140754468610253),(781,3514653),(782,11843318661460032880688),(783,886396201694690895436865437737),(784,1117016417478754424),(785,8781690632659889864870),(786,3481873),(787,38388006922706995309355049),(789,1035947775090065607),(791,140204444623077),(792,136354475982968),(793,1720444882952634419),(794,38387859407310000169934865),(798,4612194959273832652841),(801,3449129),(802,3481897),(803,2535605767862373051751216791896108),(804,124826276857169123924820030),(806,124826276857168573095288894),(807,14942340130748496445506),(809,1842030525603495980),(810,124826092304153396034289690),(812,860251304059355168),(816,3547445),(817,4686036006804967432262),(819,9445881510652964102334),(822,3547447),(825,11843278096073809510408),(831,3547457),(832,1148550411231879313),(837,8707908163813708087502),(839,3449161),(840,3514697),(844,4612194980715517157393),(846,1097800),(848,17046749310),(850,103669226418631032005124134),(851,1441221706256932893),(855,1548463),(856,4686035992507624710161),(859,138546787590231),(860,138552827412601),(861,3514721),(862,15436136550),(865,3416421),(867,3481957),(868,38387896201687066527186975),(869,140204712927451),(872,3481959),(876,572025880273813596),(877,118211594543127),(878,37480722248663321169739820),(879,139103053660256),(880,15033483360),(881,33854018585804027250196524),(884,3481969),(887,8301967182756440096913),(888,1000371008844342418965220769836),(894,15235530967),(897,13208440776058035019846),(898,4169419053361137000486),(900,860285942903513120),(901,4464643554372395335712),(906,1153045214363123867),(907,3209981195945246973981),(915,1396163716932059167),(918,1144037465621373086),(921,1148557009375166637),(934,1035927977974374454),(936,1148550411634614491),(939,125352446599209),(951,13577366650332836864017),(952,77077359874610465344946338),(954,77380661380303427321823394),(956,1148557009375469775),(963,4686036006802215591989),(972,140200551833772),(973,9408979020254294057170),(975,6247269392052798127521004754354180),(976,4686036006804967055408),(977,6247269392052798127521004754640902),(978,307042076661112988414421516332),(979,175928370339857),(984,72846562295392469364818062),(986,4464643547771903016992),(987,1711436585662963804),(988,4686017994055791935519),(989,126451958226972),(990,4686036006804833099807),(991,4464634540572782354461),(992,139646433435745),(993,4612208498112744235040),(997,14093884498193632993367),(998,554645801476284832696150597662),(1002,1117012568181407864),(1009,169328347815977),(1014,1148550411231821983),(1016,1040453574143000735),(1020,1711436585662931035),(1023,14093884494344268242975),(1024,123159731953760),(1027,936836143399403655),(1028,14020912673431751589941),(1035,67102725648525156399825031),(1042,136351724003448),(1044,563012082606710825),(1046,314474553264218049226603929629),(1048,1711436586065731685),(1049,136905372770487),(1051,4686036011203080994878),(1052,38388007003766291043885087),(1053,77380144857964065217847501),(1055,1148541615004549255),(1057,16644096120),(1059,1153061709319733421),(1076,1148557009375387855),(1090,208915598762037),(1091,14905478176593219559468),(1102,1153060607929049303),(1105,1148550411634647206),(1107,108202919607636518030991401),(1108,968382234062241943),(1109,1013429776952729672),(1116,175925551685661),(1119,175928370511903),(1121,3383607),(1123,3416445),(1125,9445746396616157946041),(1126,1071984270166614182),(1128,1153061708313116883),(1131,1116968033195065393),(1132,120410952949910),(1134,140202162667679),(1135,3383679),(1136,38388006981253792948478007),(1137,4686036008453496561695),(1141,119859049816219),(1142,1148557009912430812),(1143,1153054010859290769),(1145,1013411081899655304),(1146,108203214782563847118823494),(1148,3121473),(1149,1148548761762881695),(1150,1148557009912299708),(1151,633902378027486230457500319903),(1152,140204713124072),(1153,1148541614467727495),(1154,9187564042126802657476),(1155,2548021),(1156,9445881521099398504638),(1157,9408668240539762811030),(1160,1080965076310171760),(1161,8449613206687204286623),(1162,4686035992507154948113),(1163,15827743316089871400992),(1165,123709890871368),(1166,1720444884831944759),(1167,136905372770529),(1170,2629943),(1171,101712878960668),(1172,1396185707164614694),(1173,1387172460595945508),(1175,569488085552399661013181997104),(1176,628949710696143916159818317878),(1179,3088693),(1181,7932955736241568268423),(1182,139654620700759),(1186,3416373),(1190,1148522920622260386),(1191,97020983006032652906577982),(1192,1153054010859167904),(1193,3449209),(1194,4464643554372395450400),(1198,9408956492909435781240),(1199,3383655),(1200,824256599484973119),(1201,123314603042287727034376258),(1202,4685995463959604625439),(1206,140204712927420),(1207,1153061707440586911),(1208,1008908029410410536),(1209,127008023134343),(1212,14429642782),(1213,140202431144086),(1214,131955825238167),(1215,4353679328514568093727),(1216,126451958226985),(1217,37783433390979284707196964),(1218,4612235521359775965220),(1219,508962286787174432),(1220,13134545706772720951337),(1224,14899929238),(1225,13355991174),(1226,38388006981251041686077478),(1228,126458199482487),(1230,238052656472117),(1231,855785096552194183),(1232,169332105977901),(1234,571987392601571360),(1235,4686036008453496356896),(1236,1139536064412590180),(1238,522446697188950048),(1240,4685909874126006566941),(1241,1139547610023682263),(1245,38387896201690914952200230),(1247,136904298651772),(1250,11437512784544503603238),(1251,1396185707164639270),(1254,945851176566060885467527635054),(1255,4464643554372395393077),(1257,138555176222816),(1259,1148557009375502556),(1260,8855464076159572877366),(1261,1396163716931960851),(1263,522451645192618016),(1264,633898146676441616215547707565),(1265,9445818464106941382829),(1267,4612235516959112167456),(1269,1080965073155112976),(1270,14899929271),(1271,77075810226508334890238102),(1273,1080989263283986504),(1274,131956831232041),(1276,139650191532151),(1279,1157562001888608368),(1280,131956697145449),(1281,79172421296209),(1285,1153061709319880894),(1287,9408965508355497320607),(1289,4353710854812477997088),(1290,235303877705781),(1291,93094077336386774533398581),(1292,1441214007326539793),(1293,136353804632183),(1295,1135044007711178792),(1296,175932665897001),(1297,11437512780696078565407),(1298,1720444885033213983),(1301,124258908332187),(1304,522465389222207519),(1305,8302025743298712887456),(1306,16712007863),(1307,9187523506974262820904),(1310,14362288225),(1311,9445818464106941358256),(1313,2150128559605231334346751075393563),(1314,2576175540341064627155384631164976),(1318,139650795937950),(1319,1044962122512515238),(1322,1607853794636234860),(1328,896317493198864519),(1335,9445818456959444705440),(1336,9445746393866908729503),(1337,1153045214429700129),(1338,9445818456958974943392),(1344,633901773896658352168423358624),(1348,38387564200847577482264593),(1349,108203214782563847118823462),(1351,38387564200847577482338336),(1357,131951059410985),(1361,1711437685778710620),(1364,11843381719552337100862),(1365,4686035992507624718367),(1366,14093884498194169970750),(1368,131949516365865),(1371,12483739827),(1372,14093884496545103724606),(1375,8855464076159304409142),(1376,1144039658134380649),(1377,1026907584580100126),(1378,125352446664809),(1379,1026920778719633462),(1380,9298240002412830990441),(1382,9445818456959444811983),(1383,1153045214430617760),(1384,100066161918015),(1392,4279883343371878826016),(1394,1153061709319626942),(1395,13577312602188096593959),(1396,7261652348470038079608838326902822),(1397,175929444081696),(1400,122060220457095),(1401,77078245444448234050519202),(1405,31434764813860839438417937),(1408,122060220211335),(1410,2576128491667288936085707345477676),(1411,9150589481488032718968),(1414,886403455877045606638934573126),(1415,175932666011679),(1417,111225861386504545709457449),(1419,140204713124024),(1420,208924121661547),(1421,1711437685778686053),(1424,1117010915759415416),(1425,9150584977888808198264),(1428,139104932995304),(1431,9298163434072474353694),(1432,11437841578103627202598),(1434,37783470270965980770877486),(1435,9372081033455855206583),(1438,175925820129311),(1441,4686036006804967112745),(1444,7932955736241568268447),(1445,118207567093831),(1446,15906668741),(1453,981902380337037398),(1457,69825498357791),(1458,9371954918371362455710),(1461,14429904991),(1464,77380661366798129219485894),(1468,1004420922859913246),(1471,140204444623080),(1472,10920940906132227260433),(1475,122060220809399),(1478,108202698242201285109932073),(1482,15436906723),(1483,1008872844031688745),(1490,1396172513025081391),(1493,131407076188294),(1494,13355991191),(1496,169332911300661),(1497,139104932864184),(1498,140204444491960),(1500,9335178533710866424028),(1505,123709488251039),(1509,1153054010859307153),(1511,139104932995256),(1512,968382783885336742),(1515,1035946125889290374),(1516,101165741252743),(1517,14093884491596093440062),(1518,968375085692944519),(1521,1085497268072390820),(1524,14093884498192559169598),(1525,14430027926),(1527,14765711556),(1530,118210789040263),(1536,1148557009039925468),(1537,9445881516150320914622),(1541,140204713017569),(1546,9445881521099398504670),(1547,17114521759),(1548,1013431976714305617),(1551,107598678058758090038738980),(1554,77379554422519023688474774),(1555,1873563973359403112),(1560,23958298660),(1561,122060220809351),(1562,118211594543254),(1564,4686022498754260090912),(1565,631424986754742959874925396127),(1567,122060220711095),(1569,5172633491494854327299237135769750),(1572,1860056470931300383),(1575,118211594215559),(1577,138003609215111),(1579,88512699531280),(1581,136905372737720),(1583,16711614569),(1584,136905372795105),(1585,13577312605488242302993),(1588,122060220784775),(1589,1441205210763886623),(1593,572025877991522335),(1597,140754200436965),(1599,111225344864159682557190192),(1600,545000433077641269),(1604,1008926177124515936),(1605,1945624866401976412),(1608,9408852908469007302810),(1609,1153061706366836926),(1610,66527433252917),(1611,175926021447709),(1612,8892344050210917433480),(1614,139653412757623),(1618,1396163716932083743),(1619,4353679326864830865430),(1622,1711436585126035509),(1628,1071984270166999175),(1630,15101255839),(1633,968375087236792486),(1636,17181909175),(1638,139104932864183),(1642,11437445230550093045801),(1645,309519165997544756919495245870),(1646,126457663250599),(1648,169331569106985),(1649,125359091237068),(1650,31435797800010367656861704),(1651,4685995463960208777248),(1654,963883583311110295),(1661,14093884491596093382687),(1662,968375087236645000),(1663,139103322169540),(1671,3726521555206640369705),(1675,136350113390712),(1677,9150598490336890331256),(1678,1693419988264484965),(1680,9150598493085333971064),(1681,169332911284274),(1692,3023169),(1695,1139547607271211080),(1697,9408956494009484279928),(1698,9187559513781452013664),(1703,896317493198864546),(1704,74962293160180313788874872),(1706,15348154995619142377510),(1707,12282159176),(1708,126456051982423),(1709,1148554806459515039),(1712,13245334264205454065726),(1714,1441214009675595793),(1718,9335169517714511872120),(1724,117661570228367),(1726,1121528814003601508),(1727,9187527987483609169974),(1729,8818399452329718177942),(1730,762606126959570083925903876102),(1731,1072091136780915152650684932102),(1732,9150666049822886010953),(1734,9445872500154771439775),(1735,76775645027646455489609894),(1737,9150611947249232846885),(1738,119860593524808),(1744,1121496923267915912),(1746,314468809833471633322033012780),(1747,175924880678944),(1749,12819341484),(1752,572020928041885744),(1753,136349173751928),(1755,169332575789109),(1758,1040455223410442399),(1759,38387564200843728721977375),(1761,1130507972356915350),(1767,1022421581367271574),(1772,1396198906136027189),(1774,229254952820777),(1775,93091199274969922682601478),(1780,520002634509189900009194900716492094251014),(1782,539799287857172058024413675662),(1786,950363987262095510),(1787,125908712800453),(1798,1387164214258737193),(1799,14765744324),(1805,3984960646211910934569),(1807,15033376855),(1813,139646433435735),(1815,107598678045244540498288645),(1821,26296165957179614920155153),(1822,139104395993273),(1824,1139547611097506017),(1826,77380661434356521609470172),(1833,1080963974248079414),(1834,131949516365852),(1835,1144040757646008425),(1840,100063679012918)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2506352 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1af41558cc90461 0x8e400e869d0052 0x1a842f881bb0936 0x2c42184b10532) (w 0x141c683b88377 0x7414c86a10376 0xa5c4c982d905c6 0x16cc149800b000e)) (q (w 0x89c6614005826e 0x4de09c80048017 0x6ee0f381e10319 0x78638f86d30709) (w 0x1b944af88df0709 0xc44169805f18fe 0xaa419a81e10d22 0x2494635405f89e2))) (q (q (w 0x8c612881d919aa 0x1211cc32d078d 0x4e418a4293807a 0xf741604297844e) (w 0x94c2c082148533 0xaa60048004842b 0x2414426847110d5 0xa4432835d0ac2)) (q (w 0xb0615183b110da 0x21ac16cc4871099 0xd742b0843b09aa 0x2fbc16084650546) (w 0x462160c3b10546 0x68622083030342 0xb76437825b10e1 0xb8e19f84d50341)))) (q (q (q (w 0x12188c39f19b5 0xcb60518315810a 0xe36196899f0009 0xe6e04b8a2510b9) (w 0x162c12c8c971ca9 0x1c8438d867f12a6 0x15b41bc877d0736 0x121cdc5190aea)) (q (w 0xa9c1c243b98ab2 0x24411143c78776 0x30d422c40918272 0x28a1e9c35317d6) (w 0x1fc00243db807e 0x5ce241817287ff 0x100611185dd0b25 0x2e1c115836f19ba))) (q (q (w 0x101661a80290112 0xf3411644098112 0x102e01485930b1e 0x9c42ee8af10291) (w 0x28d4110821f077a 0xa4044822b1992 0x9440ae8a22883b 0x10b61de83f882bb)) (q (w 0x257c10b83651719 0x85e09385831186 0x1652124c2490715 0xd96480858f0002) (w 0x21821c5c56d0f7d 0xe2c3ae443b8262 0x11e460b878110fa 0x11361b2813110c2))))) (q (q (q (q (w 0x21fc49d82470209 0xd740d183b70ac6 0x116664483531bee 0x313c22c817310e5) (w 0x2044044814b186a 0x1e041a9875d089a 0x21f42bb8479182e 0xd940988861092a)) (q (w 0x25cc370444d888a 0x113422dc87508b3 0xd94098886106a6 0x383410b8656889b) (w 0x85e236842303ea 0x5ca226c44d109d 0x130a235c8750aee 0xd741cc847d8ada))) (q (q (w 0x12544008c351bee 0x21d42bb846b10e6 0x21fc1a9844d08ca 0x1162235c35308b2) (w 0x21a40f6445986a6 0x25ec6fb850888ff 0x11fc36f835d1002 0x11341a9846b08b2)) (q (w 0x387c43044598b12 0x13a222cc45908d7 0x251433a895f0ae2 0x4a46c2447f8cee) (w 0x13cc33b89450ae2 0x120c141844e8907 0x15c4155858308fe 0x19dc4a2867512be)))) (q (q (q (w 0xf4e04483d28507 0x8ac06d80df04e9 0xa0c57542759022 0x20ac1e9886104ea) (w 0x213c014887510ee 0xa7c66485f110f6 0x3a213ac8110456 0x19d433b895f128a)) (q (w 0x91c4a6827f031e 0x21ec0ec884f04ea 0x332414f85f10ae2 0x1ebc41588110456) (w 0xa443a846510ee 0x73213ac87d0eba 0x84c4ed8ba50492 0x195c32e88c30c8a))) (q (q (w 0x109c09381f50b0a 0x1e0460b8861039b 0x21dc24d887b02ba 0x21d413a81270b0a) (w 0x2b42124c87d0052 0x84c60b86c71c5e 0x5dc430865d002e 0x21cc21182171c1a)) (q (w 0x161410785710492 0x113413a812703ea 0x116443e802910ea 0x85c43481a4802f) (w 0x6641c088731912 0x17ac01488750c5e 0x21ec17681208427 0x7ea124c02910ea)))))) (q (q (q (q (q (w 0x84c12441fb86a6 0x21f413a801713a6 0x5e00e844d08b2 0x257c38987b71719) (w 0x17a2109c6570cc2 0x2e3427685551662 0x1614461895f114e 0x17c41c94249824e)) (q (w 0x1e0460b843a84eb 0x1fc3e680a28507 0x213c43d86e1007a 0xef41d7829f10e6) (w 0x5c1418365045a 0x88c408407f8f02 0x3744008c4f0bba 0xd4c370801d00ea))) (q (q (w 0x1d742c980df0f5e 0x5a40f2894c8507 0x28409c81070446 0x28c370801d01e6) (w 0x72050c7af0526 0x284408838180c6 0x21ec0148875018a 0xa0c430875d075e)) (q (w 0xef4439829f0ade 0x28643e897106ca 0xe0440880850dc1 0x15bc14188610142) (w 0xd941de8873053e 0x2163ae887d12e2 0x1c22034c34300d1 0x746a780910ada)))) (q (q (q (w 0x89c0448beb0dc2 0x11d41c540a18f5e 0x1b8400e897310ea 0x2184050881106a6) (w 0x5c42780851c3e 0x5e3ae807f01be 0x2ba203fc3af04e9 0x2ac4e683bb023e)) (q (w 0x216277895f11be 0x2861b8831f01ad 0x6ea055c1c119a9 0x89c005817103fe) (w 0x316131875c8017 0x220400e884f091a 0x339a0e0c781002e 0x5c44089ed0776))) (q (q (w 0x74051856d01b6 0x1e0412c81c1044e 0xdc20e0c0171102 0x277c1dd81f31a9e) (w 0x33213ac56d19ce 0x87c11185650276 0x36c13a82470122 0x1ebc113801d0146)) (q (w 0x162a048c0171102 0x15d413ac6f9172e 0x1b82141c0171102 0xa0c4a28d850026) (w 0xa0e2b688771056 0xa0a13ac94504e9 0x24400b888104ae 0x22042ba82748507))))) (q (q (q (q (w 0x18ca13ac56d002e 0xa0c13a8d2316d6 0x70404880171102 0x2e5c29d41c1803a) (w 0x15d43968091003a 0x2464f680171102 0x1e0412c8c970eb9 0x27b404882f904eb)) (q (w 0x1bdc33a80171102 0x11ac04481c111be 0xd4c23a845a8123 0x2204062884f08d6) (w 0x31600e8781002e 0x70638086611a45 0x20442ba8c810039 0xa0e00b88810122))) (q (q (w 0x1fc446c82d705f1 0x121c23a887b10ea 0x1ebc42780c50506 0x2d2c32440c588d6) (w 0x312141c8df17b6 0x1054062c46b1002 0xa7c0e08d1c853f 0x220406288730aea)) (q (w 0x24440881f5002e 0x317c43e4091803a 0x150c33240c58122 0x314116801d19aa) (w 0x2044129802910ea 0x24443e8465146a 0xe4a062c0171102 0x11c423c887b0bee)))) (q (q (q (w 0x213c232802910ea 0x24443e80c510fe 0x33540bb8872818b 0x94c594801d0936) (w 0x22042fb8cc91022 0x7060148875002e 0x344168863f02ad 0x76412981270482)) (q (w 0x28c33a8a2081a3 0x8ac2be8089010a 0x213c43d80d11022 0x70400b888110ea) (w 0x21f401480c510fe 0x93429942418122 0x55c0ca81230dba 0x86c19782d102b2))) (q (q (w 0x19d431f86e50a4a 0xa443a81d909de 0xfda0acc0171102 0x114467d8247023e) (w 0x257c46f8649032b 0x90443082ab02b2 0x8ac51a83cd0852 0x21ec27780d11022)) (q (w 0x21d42be884f0382 0x31400b88810052 0x86e048887d10fe 0x2044120c3bd1469) (w 0x1934304825310e6 0x21d400b888109de 0x85214fc95f0052 0x1454141855100e6))))))) (q (q (q (q (q (q (w 0x47c5e8881104a6 0x21cc47a8a8b054e 0x237c14f8861085a 0x13bc2be88c312be) (w 0xa443a80171102 0x307c2b9801c853f 0x14940e28169020e 0x2a2c16182c7023e)) (q (w 0x2204277857d11ea 0x10b44398971002e 0x24443e802910ea 0x174c1dd899085a3) (w 0x1c7412980ef00e6 0xa443a84ef0da2 0x5c440809110fa 0x28c075827485f3))) (q (q (w 0xb4417c88110112 0x318c39c86c10cea 0x86c4b8829f0dca 0x21d400b888109de) (w 0x314048887d0052 0xb465ec86e084eb 0x28d400e8dbf1021 0xf4415a8873077a)) (q (w 0x218415582d10f02 0x1b94631873904ea 0x5c44084ef053e 0x21f4062802910ea) (w 0x9d6048821b12e2 0xa7e2fb83af0725 0xa7c43d8275109d 0x24443e887f0436)))) (q (q (q (w 0xb0c16383948437 0x108c2b78663097e 0xe4c1de884f10e6 0x21d428c84ef0c06) (w 0x5c44085b30052 0x21ec1d78a3684eb 0x24443e80c504ea 0x28d443e42758436)) (q (w 0x126c59b42c38122 0x964168878085f3 0x19dc5c082810e72 0x80c32e89450c8a) (w 0x220406280a301b6 0xb4613a810d002e 0xcbe5128ddd0e31 0x22404088610f02))) (q (q (w 0x8ac13a888105a2 0x16cc16182f910e6 0x5c048887d0436 0xa72161c01d109e) (w 0x19d410c819305de 0x230c38987210ff2 0x9dc17b89bb132a 0x742b881f519aa)) (q (w 0x49c0f484fb09de 0x9d4161881104a6 0x20ac062821b0b36 0xa443a857d10ee) (w 0x5c440809110fa 0xeec6b087028123 0x3165f58991054e 0x2faa10dc35317ad))))) (q (q (q (q (w 0xd4c06682758046 0x7c13a40cd8052 0x9d604886e1003f 0x8640c982ef0699) (w 0x230c389837f0cea 0x335417b89951376 0x13e400e857103ea 0x94c09380d103d2)) (q (w 0x22042cd857f1056 0x21d44278479002e 0x2184235887d0052 0xbe451a41e984ea) (w 0x5c2d981e91022 0x9d4439846b10fa 0x237c0ca864c83d3 0x2184155857f12be))) (q (q (w 0x5c44084ef04ea 0x8ac2fb887b02b2 0x21fc42784791992 0x21f4014887503d2) (w 0x21ea0acc27508d6 0x56440880d10382 0x7a443f884f08f2 0x11ac43e802910ea)) (q (w 0x34613a80171102 0x2e0439c80390dc1 0x740868ddd0c82 0xa443a846d109e) (w 0x218409880d10122 0xf437040d184ea 0x5c2048c0d10122 0x3461118221047a)))) (q (q (q (w 0x7fc11181350319 0x242a098c9ef129a 0x13bc05c4135826e 0x4ec1e581708173) (w 0x4ec1e28a4e826f 0x346068816e82b3 0x65612b84fb1559 0x556239812702a9)) (q (w 0x15c42658111085d 0x15c42658a550383 0x8f6083816883d3 0x9d61da83ad0551) (w 0x16a13bc3dd1599 0x31a41668623037a 0xf7415987b11796 0x66c0b6853c80b7))) (q (q (w 0x14240dd416d8a2e 0x4620cdc5370a7a 0x79c2a0419f833e 0x103214ec3bf09ae) (w 0x175a159c3df1206 0xb8c14e42c386d2 0xd741818561009a 0xcfc4778df709aa)) (q (w 0x1b543308202809b 0x123c41d429d821a 0xf544f181b685a3 0x137429e41b789fe) (w 0x254415442e3867e 0xb2653a82c905f3 0xc0e16283e50551 0x10f21a6c3e30551)))))) (q (q (q (q (q (w 0xa4c0514365822e 0x5a21bfc22706d3 0x6fa01dc1390076 0x23e1f98273011e) (w 0x15746298bab06d5 0x22920dfc5e50bce 0x89c67e436b910a 0x30ec040817c8703)) (q (w 0xaa20bec0ed07ce 0x1364154438b88c6 0xe562bd89548727 0xce21d6c0e512a9) (w 0x9741c1433983ba 0x168400243b59b6e 0x4da1dec3c5084a 0x87413582930376))) (q (q (w 0xf2c09d88cd044e 0x38c06e413789fe 0xfde19f82a887ab 0x30542ad81b70b7a) (w 0x10363a885f507be 0x93c18781e705c5 0x4ec22e855b0bc2 0x93e2fa83cb09fe)) (q (w 0x58c011802b01a1 0x4ec21283c5149e 0x2dc40dd89e08057 0x13fc1f388fb11fe) (w 0x58e2fa87510796 0x5ec1388d8315e5 0x1574153824882f7 0x1ed2124c36d06e2)))) (q (q (q (w 0x6f40a4427181be 0x15ec12882f68293 0x105626f8c00837b 0x14cc06d82471885) (w 0x15dc23e442f95d6 0x9601281488877 0x20406b8c3b1b86 0x228c01680fe8293)) (q (w 0x1de4092838a805b 0xaa207fc3df0bea 0x13fc2fa875105a2 0xb4611383d2824b) (w 0xaf618f88170579 0x207c3c787bf0ed5 0x135c1b2438b8ada 0x1c1e5840c86cb))) (q (q (w 0xace16182b2887b 0xb0e1a98c330009 0x11361a989030009 0xa8c228ca010b15) (w 0xedc4a2835d0df2 0x15ec2b681991762 0xb4409d822288b3 0x204222dc2270112)) (q (w 0xdec00b446b85be 0x1dc223ec2c307be 0x10946fb843f022e 0x1c2328a010a1a) (w 0x11a426a868a887f 0xfbc1f482a90b42 0x28fa23fc4650586 0x177c2ee826b0376))))) (q (q (q (q (w 0x119423f85631276 0xb0c1f783e90552 0x116a0ddc0070272 0xedc22c880d04de) (w 0xfa4154835310ba 0x1c23e82c307de 0x214c1d2843a84d7 0xd4c00289730eb2)) (q (w 0x9ae135843b88fa 0x11bc21f80dd08d5 0xf7c1a9826b0ada 0x2de416183ef07d2) (w 0x9ae23e82c30b96 0x255412382d115a1 0xb0c1f988530aee 0x2b441ca443f88fa))) (q (q (w 0xf7c21f813708d6 0x15b423e82c307e6 0x6ec2354395800e 0x15b41ef80dd000a) (w 0x172c5bc82c3072a 0x6ee135847d0586 0xd744c382a310a1 0x21740cc83b710b2)) (q (w 0xfbc1f482a906a6 0x10ea135c47d0586 0x1d5a1cac26b1562 0x10ec1dbc98105ae) (w 0xfbc1f482a9072a 0x6ee0dd826b0586 0x172c0dd80e316f1 0x5c00e847d0586)))) (q (q (q (w 0x2a00bc2c307be 0x2e1e5813b0526 0x3ea08ec3bf0239 0x6ee25984af0a2a) (w 0x14ca135c3331625 0x18ca0bcc53102f2 0x2082161c1f312c2 0x242a1cac81d162e)) (q (w 0x34e419c443b8276 0x2d8c3be443f9aca 0x2e003800a88b3 0x2572235c55f0b8d) (w 0x11f600381ef0332 0x207422d80cf0701 0xa8c445857302b6 0x14619845b960e))) (q (q (w 0x1e341a980e70526 0xd4c1ae847f96c6 0x120e3b4847d116a 0x159c11b82d1156d) (w 0x9845ca81b90bba 0x1f546fb897305f6 0x25ec1b68c35000a 0xd4c1ae85a703f2)) (q (w 0x120c1fe88b50373 0x1a9c129894e846f 0x27b41b8881d054e 0x144b9889708b6) (w 0x2c841a980e70526 0x8dc1ae8b630f1a 0xd4c3b48483115a 0x98617f885a846f)))))))) (q (q (q (q (q (q (q (w 0xbee1a989730009 0x8dc24188ad04c2 0xfa41c942378732 0x1c43488ed016a) (w 0x1b42728daa8727 0x2d447e85eb009e 0xe4c003802911da 0x94c168875280db)) (q (w 0x1404380c5048e 0xa43b0842d0ebe 0x26b205ac76d0ece 0xfa62b981dd03ea) (w 0x22c44478747072a 0x206c2b9815a872b 0x1940ad445b9112 0x6446d240658d4e))) (q (q (w 0x1cbc27780c500be 0x3ec40a880d1026 0xe741ca845b00ca 0x36c06782d1016a) (w 0xba439680a317b2 0xa4c00282a5010e 0x8b42ca823f08ca 0xa6c036829f085a)) (q (w 0xa403a8bef0776 0xff41cc835f046e 0xe943b4405f800e 0x100205ac05f1166) (w 0x86a0c8c22912fa 0x1d4c4be81910272 0x1d245b180dd0eda 0x1d7a0c8c0290602)))) (q (q (q (w 0xfac3b68df704f2 0x1d9c0c883f307e2 0xeec5f780290ec2 0xe94003857100ea) (w 0x37440f41918732 0xb442b980e7165e 0x1774446876b0b96 0x287c2c9842d0c06)) (q (w 0xa41fe80750322 0x17e02f80b5000e 0x17c0c8c3af07f1 0x30c44c4405f816a) (w 0x18bc02740b5821a 0x8de1f88912809f 0x13c3b68b630e92 0x1d8405a875f0546))) (q (q (w 0xa403a8bef0536 0xe641d28769000e 0x13c43d2404f80be 0x1ba43f185270a62) (w 0x2bac33b867b128a 0x11e407381d90666 0xfae09389a484f3 0x8dc5c3806f1039)) (q (w 0x11f445a8b630f1a 0xd4c4208279115a 0x2d4445885b01ce 0x225c45987690536) (w 0xd7417d83a3073a 0x17c1cc83530ed2 0x8dc3c243f1809e 0x182c44d888316c6))))) (q (q (q (q (w 0xa6c3b080e700da 0x764014807517de 0xe644fa83f3800e 0x2254027889900be) (w 0x20521fcc3f10052 0x1c642cc891d0456 0x35f45a68ddd0b82 0x163c2c983bb0936)) (q (w 0x226c2fb807517de 0xfe400380290726 0x13c02f83991132 0x1f21c9c3f10052) (w 0x217203ec1db0aa2 0xe74073898704f2 0x2114457876b0746 0x261c13c885e83b7))) (q (q (w 0x22c41d1839d01ce 0x204a1cec76d1092 0xfe601483cd146a 0x1d241be83a304f1) (w 0xfe411b8df70efa 0x7640aa807d02d6 0x2fbc14d80750776 0x2fac1538c35047e)) (q (w 0xe641a98005010e 0x8dc444407d800e 0x1f45b180b50f16 0xe7403a8bef0536) (w 0x76c003839900da 0xe4c1f8804f00be 0x10742b2840480fb 0x19d421741db8112)))) (q (q (q (w 0x237404182490aba 0x7d409389b08493 0x126c6bf875f111e 0x1b42fb8b291992) (w 0xc2ca42798a32 0x1d45f7849b046e 0xe0038279111a 0xc5f7829b0169)) (q (w 0xfc4027805f0732 0x21ca001c07d0726 0xfda027c8810c5e 0x2d4447405f83aa) (w 0x10e411a832080fb 0x17cc15783df082e 0x230c6ec8282846b 0xcac66d427984a6))) (q (q (w 0x13bc2be8245148a 0xcf41a082a8848b 0x8d601482348507 0x2d0c3d082590eed) (w 0x49c0ae432183b2 0x78c171415d8b0a 0x5b42d5818d0a2e 0xcfc1588bb90d5e)) (q (w 0xa423082a909b2 0x1c4d985f900da 0x105c218805e80db 0x17e2f983df046a) (w 0x78e3b381550ea5 0x26cc5f78df70b6d 0x8d65d985f91196 0x33243bb406d80da)))))) (q (q (q (q (q (w 0x36c673825304b2 0x105c21083bb07c2 0x17f40ea82a9067e 0x2d444442e388c2) (w 0xf741eb829b1bee 0xcae003807517de 0x8ac03a84110719 0x1dda19ec0071992)) (q (w 0x91c12c833d197a 0xb8c19581551686 0x37dc441432b8ae2 0x2fbc41483dd07ae) (w 0xb8c195889500ea 0xa403689d30ae2 0x1f2036c0070122 0xf741eb829b1bee))) (q (q (w 0x1b444d807517de 0x1c048805f0052 0x10441498bdc80bf 0x8b403a8593000a) (w 0x24402f806d800e 0x222a02fc0030732 0x168c1dd82a7056a 0x25f45918bf50f1a)) (q (w 0x113445a835307f6 0x237c5564075915a 0x106c19f829880fb 0x36aa15ac5fb0c0a) (w 0x9dc15442e3949a 0x9de2fd8463113a 0xbec2d585170335 0xf742fd804d1772)))) (q (q (q (w 0x136415a840f07ae 0x1abc00382770532 0x172c13b82990562 0x15cc0ad881c8337) (w 0x37dc44b888b00ea 0xd4c2588cff12e6 0xad607883da8563 0x37c1eb83dd0561)) (q (w 0x1d0a158c3e10f1a 0x318c06d81c5008a 0x19d4372828104fe 0x94c13c831f09de) (w 0x20741b8889704c2 0x216c0438b0112e6 0x22b41a984b113da 0x1163b4819b0562))) (q (q (w 0xc02f887d0732 0x1e3406f896484c3 0xc43e83bb07c2 0x1da413088b30ae2) (w 0xd143a142b180be 0xa2406d80e50832 0xe6415889ed103a 0x984459800310fa)) (q (w 0x225a158c05f0ed2 0x9642df857d05f6 0xeec1f082990f1a 0x36c1444299915a) (w 0xa644f6841b103a 0x98445982b10bfe 0x21f43b483990b96 0x144a130c00300be))))) (q (q (q (q (w 0x21f413088b503f2 0xc1a001c00300be 0x11f202fc3d707ba 0x300a0fcc86904ce) (w 0x94112426187de 0x9618f80b10aca 0x2eb2058c0070319 0x1c6de418d800e)) (q (w 0x9a600382688563 0x22a2183c00709b5 0x1c136432b800e 0x7be00381ee84db) (w 0x9ba19ec0070ee9 0x1c04f426f800e 0x4de0038136813f 0x10320dbc007036d))) (q (q (w 0x1c1274341800e 0x4c60038130849f 0x5ea0b1c00702c5 0x17c13b4007800e) (w 0x5d415d417b8766 0x9de1a98c3511b2 0x1b92012c02501ad 0x19d435342bb810a)) (q (w 0x89c40e837184f2 0x1ad4142840686fb 0xdf41b8881d010a 0x2d8c2be878d0106) (w 0x225c19980e70006 0x1b6c653428585fe 0x305c0dc878d02ea 0xdf62c281f506a6)))) (q (q (q (w 0x52c0dc8c3505e1 0xdf440e808906a6 0x216c44b8285116a 0x3720dcc8ad10fa) (w 0x1e321bec57101ce 0x22cc3b4837d182e 0x79408b803a86fb 0xcb406880f30946)) (q (w 0x2240a5803d0272 0x89c098808f044e 0x181c1be881d0112 0x1da414288b50372) (w 0xf643e88ad10b6 0x27b43c682311039 0x101c45a83bb182e 0x19f437486bb04d6))) (q (q (w 0xf40ec82870cf6 0x39c001889705fe 0x22b442d83330ed2 0xce201ec2fb10fa) (w 0x15f427780850dca 0x22cc1d98044811f 0x6e601e88ad05c2 0x305c0398ca70f19)) (q (w 0x225c2c281f50a26 0x1da401e81b9116a 0xaec29241b9912e 0x22d2142c4ef0afa) (w 0xbfc44b82850a26 0xad43a1833703ba 0x22b442d82270112 0x2ec01e81b9103a))))))) (q (q (q (q (q (q (w 0x12c404385a28177 0x222c4a284271166 0x94445c8d0f0cee 0x7d40dc82b10f1a) (w 0xf405d81d9103a 0x22ca05dc8ad0ed2 0x52c4f6829900ea 0x8ec0124075912e)) (q (w 0xc7c044831b01da 0x1d401e4025987e 0xf203ac0bb0ed2 0xf605d80890a26) (w 0xf601e80751169 0x2ec01e85590961 0x2ac1638406807b 0x11e409386c90a9e))) (q (q (w 0x335433586bb0792 0x1bf40a0407584ca 0x19410183bb020e 0x1a9c33b894501ce) (w 0x25146ef888b077e 0x269433b812d0256 0x22840fc88b50d4e 0x39c0fa803d1082)) (q (w 0x3743c640bb8ed2 0x15c414488b5182e 0xfac45a412b81ce 0x4ac45981f90176) (w 0x1da407381f5007a 0xecc02288b48177 0x1c4a022c03d01fe 0x15c4551812b933a)))) (q (q (q (w 0x22d42fa82b2825b 0xd4c02288b3025a 0x2ec43e803d0006 0x2d444540bb912e) (w 0xa6c23f878d046e 0xbc445a835d16c6 0xd4c3b4803d03f2 0x2d240758dec816b)) (q (w 0xcd446c82470e86 0x15f42ea878d105a 0x1da4073885b16c6 0xeec5f58027189e) (w 0xd4c61a80b51166 0x20740a589ed0112 0x1a2096c8970176 0x4c407981e70096))) (q (q (w 0x1a604482270702 0x101c6d383291485 0x1aec33b8255017e 0x28540e184e30c36) (w 0xba403480bf81ce 0x22d460b895d0f1a 0xeec05a88b3025a 0x2fac61a801f004e)) (q (w 0xc1a9814b13da 0xf43b488411142 0x2074044889710b6 0x11400fc87d0176) (w 0x1e3418c88b4804f 0x22400183fb0a26 0x39401388b30ae2 0x1da411382b50e86))))) (q (q (q (q (w 0x7c05d881d0112 0x7e17d801e804f 0x2f0c45983a10f19 0x20743b48353008a) (w 0x9c21e88b50016 0x269a013c03d003e 0x22cc06f82590ae2 0x144c022878d116a)) (q (w 0x7c3b4800307f6 0x2ec022c81d0112 0x35b4280805a80d3 0x17ec07f88b50336) (w 0x16e034801f007a 0xf428c82090089 0x22cc0348445004e 0x339440e404580b6))) (q (q (w 0x2e1c01b81d71116 0x23443a18465091e 0x17d41ef86810682 0x1a402288b509fe) (w 0xf442d801f004e 0x38c1e48152803f 0x1614093897e804f 0x2a8c47c8532807b)) (q (w 0x17ac0fd404584b2 0x1a61828b3480b7 0xa9c03980ef0e05 0xd4c129835b018a) (w 0x56c40a40b589de 0x3161fd87828177 0xf7402f83b10551 0x226c022878480bf)))) (q (q (q (w 0x198407440ef8ae2 0x1b34389810906a2 0x166c24885b9130a 0xb4405d40ff8ae2) (w 0x20c0518991019e 0x15cc0738b630f0a 0xa444d88830ec2 0x2ee149822d085a)) (q (w 0xa9c06d891703c1 0x1d7a096cbeb0146 0x4b205ac371016a 0x1dda096c9910776) (w 0x20c0448027016a 0x329c3c840b5825a 0x1e42096c0730106 0x86c06e839517b2))) (q (q (w 0x20840fa8585025a 0x15cc3b6822d0052 0x37600f842d111e 0x1cb417184e708d5) (w 0x33c5308175149a 0x27b41c08beb186a 0xd4c04482d10296 0x1db407380dc825b)) (q (w 0x2d206ec01f0176 0x39c4ef40b58666 0x1d9c0fa82530ae6 0x37405a881b1112) (w 0xa400180bb025a 0x16542328293085a 0x28a05ac01f045a 0xdc421f8c5712f2)))))) (q (q (q (q (q (w 0x102a05dc4ef04a6 0x7c21680b50c06 0xeec0cb40b58122 0x376051899101b6) (w 0x4b644683ed0f05 0x36c1dd8387080d 0x2da0a0c0a31322 0x15cc0a080b7810e)) (q (w 0xa4c19981f5025a 0x372096c42d045a 0x10b440f89d9016e 0x102205bc293045a) (w 0x4b405b40dd86a6 0x305c1168b170666 0xfb440d40b781ba 0x37405b88af0f16))) (q (q (w 0x2441168b17182e 0x1b400f8003016a 0x19d445f406d803e 0x119c12982790176) (w 0x1cd40758458816b 0x20340448381011e 0x21745d9884f016a 0x8b41af885f0306)) (q (w 0x119c2b988550526 0x214c42c842d10a2 0xf54406408f8052 0x213c60b80dd0efa) (w 0x23c58b885d0312 0x1b442c88510ae6 0x7c001842d045a 0x39c36d83a880db)))) (q (q (q (w 0xa41f9876102ea 0x18f444c408f86a6 0x226c2c08253011e 0x84c213408f8052) (w 0xa9c5978571016b 0x223c5f5899104ee 0x49c3c887050106 0x7d404781550462)) (q (w 0x2642047c02913ea 0x257c46f8beb078e 0x9ac3bb86e50106 0xa44108815004e) (w 0x10d42e340278666 0x5d42af82e31c1e 0x180c53082770626 0xf4c5f58c35079a))) (q (q (w 0x8ac0a58a351992 0xd4c04780270112 0xe32013c02913ea 0x14cc047c0db048e) (w 0x8ac042867515d6 0x15f40aa88110112 0x27d401388751102 0xecc11a40278052)) (q (w 0x29c40f8862a810b 0x3bc05740b7859a 0xa41a980851786 0x160417b8c8a8177) (w 0x3b405b412d84a6 0x3b417680a0816f 0x5743c8808307c2 0x1b401480bb02aa))))) (q (q (q (q (w 0x92050c003003e 0x2bc077802587c2 0xff40148317102a 0x91c11583d28177) (w 0x15c402284ab0eee 0xd4c0428bc3015e 0x27b2022c1d90052 0xa401240ef80be)) (q (w 0x20a4077888e804b 0x1144108ccd015e 0x9c0ea80a10176 0x9e001801f00da) (w 0x230c33a86a70ecd 0x22540fa81271252 0x2d8c3c540a18052 0x28d430183cd04ee))) (q (q (w 0x28440d80891992 0x286458802910f6 0x21405785710259 0x7c458806d0006) (w 0xc6406f8766810b 0x94057878b0ae2 0x284042881b199a 0x7c00180271162)) (q (w 0xa9c05a402580da 0x15c4002808717d6 0x17ac02d840a804f 0x1e1202dc029092a) (w 0xa443a889907da 0x5743c04085982e 0x8c4013878e810f 0x305c0428087182e)))) (q (q (q (w 0x9e01489f500b6 0x204440f80e30aad 0x16c60b80dd0eee 0xf2013c099004e) (w 0x305c3c5403d81c6 0x28d202dc895007a 0x21601481db079a 0x206c014805b10f5)) (q (w 0x9404c8027010a 0x96036801f0006 0x280c3be8bd90d39 0x114427402782d6) (w 0x2241158285004e 0x27d442f8155101a 0x21640ec802910a6 0x1df45bc8248804f))) (q (q (w 0xa442989f50462 0x21440685cb10b2 0x2dc0ae877c808b 0x2034022884f0be6) (w 0x21640138495010a 0xc036802510a6 0x187a012c01f0052 0x66415440278b3e)) (q (w 0x314439404590d2 0x368406783d280b7 0x2d94671406d8456 0xd4c4f68c350e5a) (w 0x19c0b640858112 0xd742e482fd0d5e 0xbc426c8619013a 0x19e01485f7179e))))))))) (q (q (q (q (q (q (q (q (w 0x1dac032c0e700c9 0x201a043c8b7103e 0x39c06183430082 0x84a020c7530e5e) (w 0x109c44d885f08f2 0x186c3d3804106c6 0x15c42488a150cee 0x24033806d010e)) (q (w 0x30d41dd82a7063e 0x26445f5821b019a 0x20c0c8802906a6 0x153c4dd40098a72) (w 0xeec15380418156 0x49c0fa836d06de 0x1b6104889880cf 0xa32043cb630f09))) (q (q (w 0x1be180808700de 0x49c043c1771445 0x1e4444780998b0a 0x126c037889b1042) (w 0xa42fb8b291992 0x286036881480df 0x1e3c42e80e300e9 0x1d6050828d0c4e)) (q (w 0x1e42042c8330109 0x1d444d8821007a 0x1464014806f010a 0x26004819107fa) (w 0x14e401485fd016d 0x316a037c0090122 0x1d62fe82c9013a 0x964408880100cd)))) (q (q (q (w 0x21d43c0808508f2 0xd4c03a8881109e 0x2403781910052 0x94407183468013) (w 0x22643c2888303ea 0x21c4464067902a 0x1be2c281270f1e 0xa744c184cb004d)) (q (w 0xf43c1810d1c36 0x9e0fa806f0ae2 0xeec17480bf0ea5 0x91c13081bf0552) (w 0x38c6ee86770502 0x207c40687771026 0xebc033802701f6 0x305c06e8b7f008a))) (q (q (w 0x18bc2f8823f06be 0x9e0148009092a 0x21d402780991021 0x172c60b80750f02) (w 0x17c4664807f0052 0x7c0128009004e 0x348415040038006 0x4ec1e2845c8013)) (q (w 0x1874143401f884a 0x11e40938040804b 0x18c2013c1f50556 0x30e201ec3fd0006) (w 0x15c42cd88e10806 0x166c55485328083 0x4ec14980d0808b 0x12027c2270796))))) (q (q (q (q (w 0xac6c4406780aa 0x1be456885b05fe 0x7bc2f0850504cd 0x2c203ac5ed0b4e) (w 0x275c4238b950c2a 0x282c13380950a0e 0x17b42d380f515ca 0x2f6400240858332)) (q (w 0x16741a58654810f 0x194c19889631486 0x2cf411c840704aa 0x1c4433f86bb192e) (w 0xb6c3e187130e0e 0xc1c1334099874a 0x2143cc826f0e66 0x19c035407580ea))) (q (q (w 0x346c1a4406b81d6 0xecc2108acf0c32 0x2143c388b2810b 0x1e3407688ad058a) (w 0xc436876900c6 0x28601e887d04a6 0x216c05080430bfd 0x207445a800310da)) (q (w 0x15c407286588143 0x1f5445987431926 0xbd44b780851a36 0xf9c07681f5058a) (w 0xc43680630f1a 0x232057c03d10fa 0x79408b811f0866 0x91c13689c50ace)))) (q (q (q (w 0xe5c06b835d0402 0xa0c02a85ad06aa 0x230c33b84b50e86 0x142138657128a) (w 0x22cc40e80031436 0x3b41f384190bde 0xa4c01e887d1a2e 0x188402c8004811b)) (q (w 0x221a046c08d0163 0x1c4c29386110b6a 0x197c33086e703fa 0x1421383830026) (w 0xd541cb80a50ae2 0x106419382830b5a 0x44c08883e701da 0x2d60fa84bf030e))) (q (q (w 0x2d41cc812b1959 0x362425f86990e86 0x22b445088411116 0x21b442d80630f1a) (w 0x1da405785ef1166 0x21f4050881d0006 0x22b4057808d007a 0x20743b480630f1a)) (q (w 0xf443e800310da 0x2b3c185408d8142 0x16e205ac2c50842 0x19c64c406980d2) (w 0x3542033c1eb007e 0x17d43f68951058a 0x19c3a140bb81da 0x2ec45a828901ca)))))) (q (q (q (q (q (w 0x23440e82e51166 0x1e32046c03d10fa 0xc436808d00c6 0xcb2046c769103a) (w 0x89c07680bf8526 0x2b600180ac8187 0xcc08a40c590b6 0x1a3c038820b05a6)) (q (w 0x19dc33c867d128a 0x91c2208a190536 0x88c0ce81f30ac6 0x4c09c81690442) (w 0x4c4002818f022e 0x10a419b80df044e 0xac44b82ab104a 0x1bc2b8885b1082))) (q (q (w 0x7744598aab116a 0x22b419680f10e86 0x30c3c680df10da 0x234113803d10fa) (w 0x4e411140338006 0x28640028093048e 0x222c3b786ed0cfe 0x1d0c06288b30066)) (q (w 0x22b4113832d01e2 0x1e343b480df10b6 0xf443e808d0186 0x10ec0be40338526) (w 0x5c2037c2270102 0x2aac0e28169023a 0xc43688b5149a 0x1e34019808d044e)))) (q (q (q (w 0x4bc2cf80a880e3 0x257c2d2844f0366 0x41c211820b0cae 0x11941df81691116) (w 0x3440c781e703e6 0x91c03881310442 0x4c09c82ab0446 0x13c00288970b22)) (q (w 0x83c001886d1142 0x36c061878d0066 0x234113832d0ed2 0x20942b8803d10fa) (w 0x23442d80c51166 0x1c60a680338526 0x36cc4a2853f0e85 0x17bc47988b3084e))) (q (q (w 0x21b403180af0f1a 0x1c401e887d115a 0x1da4001881d0142 0x18c68b878c80e3) (w 0xc038881d10da 0x38ec3a140718ed2 0x21b407680f10f1a 0xcc01e887d0006)) (q (w 0x15c446b8db0811b 0x140c05188b3000a 0xcc3b4814d011a 0x28601e887d103a) (w 0x140c33285431165 0x21f43b4808d042a 0x28403981f5007a 0x1d0a039c071103a))))) (q (q (q (q (w 0x25440eb8d431796 0xc436808d0e2e 0x2ec3c685f50066 0x22d43b4803d10fa) (w 0x1c6038881d00e6 0x31cc039c0ad1165 0x21b406d80ed0f1a 0x23601e887d0006)) (q (w 0x91c6fa40a1916a 0x114002835d0286 0x106c05a83bb02ca 0xcc06288b30bfe) (w 0x24f401e887d00e2 0x22d400180a110da 0x14ca051c85b115a 0x309438982470cfe))) (q (q (w 0x22cc2ff85711546 0x28c1cc86210766 0x284019803d10fa 0x28642d88ad116a) (w 0x9641e8804500e5 0x24f445a885b0066 0x282022c00310da 0x1c4022878d0102)) (q (w 0x2f44754045915a 0x1064002805505d6 0x20407680d501ae 0xf9c13981490162) (w 0x21f4022803301da 0x361202ac071007a 0x12f460588b30ae2 0x1840c2805100a6)))) (q (q (q (w 0x22844208037066e 0x19dc4a281d90916 0x2bac33d86e90c4a 0xcc01e887d01be) (w 0x17bc365808480a3 0x10841ec828280a7 0x74407440618836 0x2162b8832700e7)) (q (w 0x10646a182a3071d 0x210444b81ed010a 0x251433a895f1142 0x19ec3748677118e) (w 0x20a444580df15d6 0x1d0c07880531166 0x1da402a878d00a2 0x21f402288ad10b6))) (q (q (w 0x2ca042c033007a 0x2861aa8c911456 0x350c15182110341 0x10940508d1b0832) (w 0x37c5758677010a 0x14c45988291116 0x1e34028874301e2 0x22b442d876900aa)) (q (w 0xcc01e887d008a 0x2141cc8556810b 0x1d0c07880531166 0x1543c680df00a2) (w 0x22b442d80330ed2 0x11601e887d008a 0x17641cf83a70181 0x377432181951546))))))) (q (q (q (q (q (q (w 0x19dc33c88df118e 0x39427e827d0cea 0x22cc2b8859b03ae 0x21f445088410a06) (w 0x24f40228519007a 0x23423c800310da 0xdc3b488b5112e 0x1463a1885b0066)) (q (w 0x110c4458ddd1aa9 0xbf408f85350232 0xbc03581a90096 0x21b40028db3100e) (w 0x23bc42d80330006 0x21f402283450012 0xc02e82b9007a 0xf443e889700a2))) (q (q (w 0x12e06f8c72805f 0x237c19284ed1559 0x15c3838295048e 0x2a8c02c83e50dde) (w 0x20401783990c42 0x22cc2b8804b0f1a 0xc436893d0a06 0x216c3b488b5011a)) (q (w 0x1c40228051068a 0x8ba017c03d10fa 0x5840c7825d04ae 0xe9c5f181070232) (w 0x3774551888b073e 0x12f446f8945118e 0x13f413e86750cee 0x21043a181d701ca)))) (q (q (q (w 0x24f402285190066 0x10c459859b0ae2 0x22d4001886d10b6 0x1404582ea80a3) (w 0x1c642e8824700a7 0xb5c1dd888b1bba 0x166c49e80090832 0xd14025878d008e)) (q (w 0x22cc45a8071008a 0x21b442d80330086 0xbc02880f10006 0x2601e887d0ed2) (w 0x2941b980fd0dc5 0x19fc46f8aad031e 0x1c1c123826901a6 0xf9437780570e26))) (q (q (w 0xe643108aa3060a 0x12c3c680810012 0x15c42cd805101e2 0xbc22280431166) (w 0xc43688b5127a 0x1c442d803d10fa 0x263b480450a32 0x42c09481230f3d)) (q (w 0x2e040ab85710212 0x1d44a286431166 0x210414386770cf2 0x11e402280711142) (w 0xcc0eb885b006e 0xbe3b4800901ca 0x17d46a183d90099 0x2540598c908087))))) (q (q (q (q (w 0xcf419f817f0faa 0xb544458043082e 0xdc2fa80710176 0x3dc01981d710b6) (w 0x11401e887d0012 0xbe01788968087 0x17d44a88d431795 0xbc026c74301e2)) (q (w 0x114004803d10fa 0x123c6c98afa805f 0x305412381b708ca 0xcc1f1833b056e) (w 0x1e3406f85f510b6 0x114038802f096e 0x1da4004803d10fa 0xbc3108042805f))) (q (q (w 0x24026803d10fa 0x26022803d10fa 0x1cd2017c0e50511 0xce39b873906ea) (w 0xce408f85cd0dc9 0x28d404084650446 0x91c129880d0456 0x1df407580331512)) (q (w 0x217c2778b630782 0x36c1ba885310b2 0xa4001800f0122 0x90c44740338012) (w 0xc1ba800e807b 0x3c1e080648087 0x91c54740458006 0x3684002837f133e)))) (q (q (q (w 0x114406822b0102 0x217c1e08b630efa 0x39c021885310b2 0xa4001800f07ea) (w 0xce01980910012 0x48446182471389 0x8b457581270cea 0x21643ac8b1701ce)) (q (w 0x3564021880d10a6 0xcc2f580291992 0x2440048003034a 0x1361168086808b) (w 0x283a028c0810269 0x157c0ff800701b2 0x1e6ad82730102 0x21441f4804d0e69))) (q (q (w 0x1df42ab80e7085a 0x213400480e700c6 0x21743ac83a50006 0x1560218859008a) (w 0xeec1e180070ef9 0x262003c22b0052 0x144216877d13e6 0x21642b888551046)) (q (w 0x213400380e70456 0x39c2ab80090006 0x1d641d28055101a 0xcc021885910ba) (w 0x1d1a003c091008a 0xc0a019c791009a 0x2eca021c4210762 0xa0c1a44045845a)))))) (q (q (q (q (q (w 0x36342108acf0c32 0x2ecc3c2809d00a3 0xa418b80630766 0x17e4001800f07fa) (w 0xd843c840558012 0x12ec06f86e50eee 0xe442e084bd004a 0xeec181883f0552)) (q (w 0x106c56783270c32 0x2ecc04e80050842 0x960ec85f90766 0x274c02289f500aa) (w 0x1161fe80090052 0x2ed439e802f1135 0x8b40318785009a 0x24c2026c029102a))) (q (q (w 0x16cc2e582e1085a 0xf2026c04d0556 0x8b45da80330d32 0x8b45da403380c6) (w 0xce02680331042 0xa0c39e854909f9 0x226c2f982af12de 0x2054031878506b2)) (q (w 0x2c141c2403d8052 0x131c262895f11be 0x76457589e70cea 0x2d0c12b824d0b36) (w 0xa0c021841e809b 0x21a021c0ed058a 0x39439780430002 0xff41708321009a)))) (q (q (q (w 0x1a202ac5b3047e 0xd241cc84bb0206 0x10c17a841b064e 0x27d407683e712de) (w 0x19dc46385f30052 0x1ca02bc67b0dd2 0x19d44af8571066e 0x19ec3748677128a)) (q (w 0xec41a6841e80bb 0x17cc07880610506 0x17602e84fc80c3 0x208415780610e5e) (w 0xf41558055039a 0x35640ec892f047e 0x11401989f50052 0x3c00380090052))) (q (q (w 0x27d401240338006 0xff44e98bb3045a 0x96004802910a6 0x22ac39a805709f9) (w 0x17cc157896f085a 0x18c42f88510efa 0x942b882e10312 0xa40198853101a)) (q (w 0x3c11f80070012 0x26fc00440258006 0x1e143de889a8067 0x220c11480c3176a) (w 0x3c00480290482 0xfc196403d8006 0xe2439d803f81e2 0x198c061878307a2))))) (q (q (q (q (w 0x191c47a40458b06 0x257c0e088310b6a 0x1b9c37286c3118e 0x1d1c0ee8185069e) (w 0x223c21184bf007e 0x8fc1208bb5008a 0xaac2c182290ae2 0x3c004803d08e2)) (q (w 0x904428403d8006 0xf6004803d0312 0x394022c1f313bd 0x8439e82470442) (w 0x2040028039133e 0x226c02587850a3a 0x15c4014822b176a 0xe9c582824480ab))) (q (q (w 0x95c07f87e3073e 0x7645a180b9049a 0xcb401c800480af 0x2ed402e874701e2) (w 0x160c49780570456 0xc007823f00aa 0x764004802913ea 0xe3201cc033007a)) (q (w 0x12c123877d01da 0x8ac5da885f1686 0xcc01e803910a6 0x1c0048029004a) (w 0x1e2a012c003001e 0x2ecc031809d00a2 0x17e4666881b0766 0xce00483fd13a6)))) (q (q (q (w 0x3514017804b13d5 0xdc33984fc8073 0x1e2c02187411536 0xe4116812700c6) (w 0x27d4014889507fa 0xff401c822d0002 0x16cc00488590052 0xc00780250066)) (q (w 0x1141104001800e 0x3944cf8021048e 0x2044888741000a 0x3514025878b0a3a) (w 0x206c115857107fa 0x3c01280330002 0x600380090006 0xff44e989271765))) (q (q (w 0x1db430c883e8043 0x140f184210836 0xa43b08ccd013a 0xecc0108bb30bf2) (w 0x1c00483fd13a6 0x198c3b640218002 0x8a41208bb50ebe 0x2ed2012c0290ec2)) (q (w 0x1d4c170876d124e 0xc3ad82ab004a 0x1d6400480290ec2 0x43b380070042) (w 0x1d6c0e68752804b 0x1d8c01487610006 0x43b38021004a 0x23c5a140338012)))))))) (q (q (q (q (q (w 0x8ac5da876d009a 0x11cc3b187550556 0x1d6401487610ece 0x1c001875b0066) (w 0x2400080250042 0xc0c53782a88003 0x214a003c951058a 0x9600480218052)) (q (w 0x213a019cd3f13a5 0xe6428849b18c2 0xf6447891f1101 0xadc28289e30f31) (w 0x3e463d888e8087 0x14644ff8cc91042 0x226c001800f0002 0x2172022c0090052))) (q (q (w 0x1b444d404d853e 0x428c80090052 0x144313885e80a3 0x126c42840558b66) (w 0x2bea02bc80d146a 0x204c06d8259021a 0x332428187770e5e 0x119402282e511de)) (q (w 0xecc720858f0022 0x2400085fd13a6 0x284a022c0030122 0x2654013839914e6) (w 0x49c0fa857104a6 0x17f40768006804f 0x38344838ca4800f 0x2401488830f0a)))) (q (q (q (w 0xb5202ec003001e 0x3c4397803703ae 0x1c5464840379026 0x12e415480950756) (w 0xca01bc03712a2 0x24400089d31c7a 0xe400040338012 0xdd402640618012)) (q (w 0x400481450122 0x94c0208003001e 0x240a280910782 0xc007857f0002) (w 0x10451a880c8083 0x5140488375021e 0x3c0008009075e 0xb2c4c240418006))) (q (q (w 0x1c643e58be9049a 0x1d62026cddd03d2 0x335446186750d4e 0x3c1ba8041004a) (w 0x408782530006 0x21740d8880c804b 0x3c0008375004a 0x132012c0090006)) (q (w 0x15c086842308da 0x15c42cd80550042 0xdd408783c1004a 0x3c11f80010012) (w 0x102012c0410006 0xf2022c025008a 0x1040288217004e 0x3c2fe8cc91ab2))))) (w 0x24402285b30052 0x240008003004a 0x4f 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16107110453),(1,14429388853),(2,134),(3,136905372737695),(4,16643981365),(5,1085494518219202600),(6,229255959453746),(7,14362280022),(8,9335079445721493610551),(10,1387226338746097717),(11,17114521721),(12,262464748901864310168371920935),(13,130868802688602808906743815),(14,52),(15,1071983720276615208),(16,16710942792),(18,139646030585909),(19,1143980280949170229),(20,2040039),(21,77077544427636638461911080),(22,77077913371533558714646569),(23,4686035974915774193681),(24,17047003262),(25,558512330934648885),(26,1416267481396878667906751005728288923611021341),(27,42540468476322255118005787279663472681),(28,1121528805078073416),(29,55617340003327623834951720),(31,1013411083510226984),(32,139646030225448),(33,633902378027490735708811419831),(34,1143982483126689845),(35,1013430326641557663),(36,238052052492341),(37,572025877991514141),(39,1085494516071448616),(40,76776087245030136276754473),(41,8523409176435858071697),(43,1121528805077876790),(44,123708950962311),(45,8412683672143465807902),(46,68914601429649189245460521),(47,1031448024693031127),(48,540486937308889141),(51,1085491215925911592),(55,9408920465209780592680),(59,1139543212379906212),(61,71946534327728328598774704618162470952),(62,15237582630764162170942),(63,140204444622888),(72,1835104),(75,16979533911),(77,1044931881580372008),(79,77380661434356520065622188),(83,1139543211977130070),(85,257522661627091298389806456873),(91,9445768917363275260063),(95,101167351988264),(97,123707340349480),(104,70124486763717618589302824),(119,1031448024357462199),(125,7181353014),(128,2150173131189928875084353894891550),(130,37783396506504934216425501),(139,125905692565544),(141,1720444884227964975),(146,9408924972111030395086),(152,9408668240540165390376),(153,933445177628180501812058972213),(155,1148550411634270248),(156,100616522227752),(157,127005875298344),(158,127004801294376),(159,8560329682882506645654),(163,933445177628180507861923258416),(164,5172608729671458778632950497140777),(165,126458267099270),(166,136351858475049),(168,1387137825576919049),(172,1040457421293019176),(173,572020928041885728),(175,36574359943347429045411857),(177,9408924972110761418792),(179,9408924972111030304974),(183,8560118003803140194344),(185,545000432876298281),(188,4103772698896926567648166270208567318061326366),(189,1139543212245655767),(192,4353679328514568085533),(194,13577312604388730675217),(197,13208422760010325221414),(198,1630359),(201,114859759342613977125863469),(202,14093884498194169913391),(207,633901773232526024819130802217),(209,1044961022799544361),(213,391843407708028959),(215,933445177628180501812059029557),(218,126451958202455),(219,633902378396466153429483135184),(221,210015244607574),(222,130870684607797242775281695),(228,1139532216121892960),(229,175925014814737),(239,97318524297256),(243,132503030833192),(257,20669964324),(260,38388006963242140734758953),(262,9335079445721494503510),(267,3800484190578979282985),(268,1711436586065690677),(275,12416639016),(281,15975429841075831193626),(286,6789194543928124440613),(287,67),(295,77077913371531359153733672),(301,4686036011203886415976),(305,4686017987455299608605),(312,36574359943347429515190301),(314,139103322218702),(325,1153054010858676319),(327,93394205601241306692567093),(328,564555667839283951424879534108),(329,1122344),(331,77380661366775036253364264),(338,15302492357),(340,14631420108),(342,123315119551120690450546719),(346,1013411081295634472),(350,69521425910060841983803551),(351,1153045214564843679),(352,1031448023484145750),(353,115459168029208073919512627),(354,1153045214363123871),(358,123709488152735),(359,1085494519158989007),(360,1035946124547383336),(364,963836848294928470),(366,628949710179360364168284536918),(367,100063679094838),(370,139104395993247),(371,114859316620751256066301993),(377,6491004975546894108331701077385248),(379,130870573927336648942985257),(380,9445818456959176261792),(381,1892567),(388,1148557008301383839),(390,1139528365683712054),(391,1148541615004549206),(392,2535581007851997329148947311476765),(394,1499287),(397,123709756727446),(401,131956899299543),(405,118210721931415),(407,38388006913694298362159135),(427,4686036011203349512245),(434,8892375604550803234856),(436,101165808402472),(437,208924121587765),(441,14094753694022233931823),(448,968374535937130536),(449,229256563884085),(453,76169041962201387249762357),(461,5829743150972931858485),(470,36574359997418663529652241),(474,69292256571966737392236486000032202796),(475,8892312540954833526825),(476,15503909047),(478,1040457422433869864),(482,128108608659496),(485,132506789404712),(487,139652339015799),(509,123709488029855),(511,1302679),(521,9371891827838632796279),(522,9408979014206778736845),(531,169333179736117),(552,13873032532692598440052),(553,68177841807432),(554,123709487997087),(555,1751958533391613983),(564,126459139006569),(567,131956831363177),(602,175929443983377),(604,9445881516150522241184),(608,125352446558295),(614,940944446718709459339522252844),(624,175930383663151),(629,77078319244940828349309135),(638,175924612145169),(653,2576175541247722080363811120365630),(665,175929444253737),(721,1139536614907371670),(775,1751958533056086060),(791,140204444623077),(794,38387859407310000169934865),(807,14942340130748496445506),(809,1842030525603495980),(816,3547445),(819,9445881510652964102334),(822,3547447),(831,3547457),(837,8707908163813708087502),(850,103669226418631032005124134),(856,4686035992507624710161),(859,138546787590231),(860,138552827412601),(869,140204712927451),(876,572025880273813596),(884,3481969),(887,8301967182756440096913),(888,1000371008844342418965220769836),(901,4464643554372395335712),(907,3209981195945246973981),(915,1396163716932059167),(918,1144037465621373086),(934,1035927977974374454),(936,1148550411634614491),(939,125352446599209),(951,13577366650332836864017),(972,140200551833772),(973,9408979020254294057170),(977,6247269392052798127521004754640902),(988,4686017994055791935519),(989,126451958226972),(991,4464634540572782354461),(992,139646433435745),(1009,169328347815977),(1023,14093884494344268242975),(1028,14020912673431751589941),(1051,4686036011203080994878),(1052,38388007003766291043885087),(1102,1153060607929049303),(1123,3416445),(1132,120410952949910),(1135,3383679),(1137,4686036008453496561695),(1143,1153054010859290769),(1145,1013411081899655304),(1156,9445881521099398504638),(1162,4686035992507154948113),(1165,123709890871368),(1173,1387172460595945508),(1179,3088693),(1192,1153054010859167904),(1194,4464643554372395450400),(1199,3383655),(1206,140204712927420),(1216,126451958226985),(1217,37783433390979284707196964),(1228,126458199482487),(1230,238052656472117),(1232,169332105977901),(1236,1139536064412590180),(1238,522446697188950048),(1251,1396185707164639270),(1255,4464643554372395393077),(1260,8855464076159572877366),(1270,14899929271),(1276,139650191532151),(1280,131956697145449),(1291,93094077336386774533398581),(1293,136353804632183),(1304,522465389222207519),(1305,8302025743298712887456),(1310,14362288225),(1328,896317493198864519),(1344,633901773896658352168423358624),(1368,131949516365865),(1372,14093884496545103724606),(1375,8855464076159304409142),(1376,1144039658134380649),(1377,1026907584580100126),(1378,125352446664809),(1379,1026920778719633462),(1380,9298240002412830990441),(1383,1153045214430617760),(1392,4279883343371878826016),(1395,13577312602188096593959),(1397,175929444081696),(1414,886403455877045606638934573126),(1415,175932666011679),(1420,208924121661547),(1421,1711437685778686053),(1438,175925820129311),(1453,981902380337037398),(1457,69825498357791),(1458,9371954918371362455710),(1496,169332911300661),(1509,1153054010859307153),(1525,14430027926),(1541,140204713017569),(1546,9445881521099398504670),(1548,1013431976714305617),(1555,1873563973359403112),(1562,118211594543254),(1567,122060220711095),(1572,1860056470931300383),(1593,572025877991522335),(1600,545000433077641269),(1610,66527433252917),(1611,175926021447709),(1614,139653412757623),(1628,1071984270166999175),(1636,17181909175),(1646,126457663250599),(1648,169331569106985),(1654,963883583311110295),(1663,139103322169540),(1707,12282159176),(1708,126456051982423),(1724,117661570228367),(1731,1072091136780915152650684932102),(1735,76775645027646455489609894),(1738,119860593524808),(1749,12819341484),(1755,169332575789109),(1767,1022421581367271574),(1774,229254952820777),(1780,520002634509189900009194900716492094251014),(1787,125908712800453),(1807,15033376855),(1813,139646433435735),(1826,77380661434356521609470172),(1833,1080963974248079414),(1835,1144040757646008425),(1840,100063679012918)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2506352 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x24541cc88ef0e5d 0x9c410877711c6 0x3c0228571000e 0x2442fe8cc90082) (w 0x240008003004a 0xce0128033004f 0x3c028821700c1 0x9c00180250082)) (q (w 0x1dda01ec0330b66 0x208402b8007065e 0x33240138033007a 0x2401280910bfa) (w 0x104001800f0002 0x203410b8850804b 0x17c4664807f0c5e 0xc00783750042))) (q (q (w 0x9e0048001004a 0x1cec2a9828b06cd 0x9440eb80ab0d4a 0xa443c1871700f2) (w 0x1741558217024e 0x33246ac807f0c5e 0x11940038029001e 0x9c04885f10b1e)) (q (w 0x2400080250006 0x24403f862f006e 0x942f88cc9004e 0x2032003c0090002) (w 0xe46648021042e 0x9c03f85f1001e 0x2400080250006 0x25c3ad4001800e)))) (q (q (q (w 0x31c11940038ed6 0x1c040fb87ff04be 0x42ba86f711be 0x6422540078b36) (w 0x15b46f440098892 0x15b4404400f8002 0xcac2d140198002 0x5c410402199fe)) (q (w 0x5c4324025901e 0x5c3c840279136 0xc3440f40298efe 0x664d080188067) (w 0xde000856d1b6d 0x67a01cc3790001 0x1094247807704ea 0xb201ec5fb059e))) (q (q (w 0x123c19d86670086 0x22c2016c5f502ce 0x2132020c86b002e 0x5c42f4043812e) (w 0x5c3ad4045909a 0x198400c404d8eda 0x6637c88c70e02 0x217c3be816310b1)) (q (w 0x641da405190a6 0x198437c80010ada 0x12fc1c140198e02 0x15e1bb800080ab) (w 0x176426848110c5 0x11a40008a010016 0x33b4027400b8002 0x5641de831d10d6))))) (q (q (q (q (w 0xc6c0774061803e 0x2194032c08900c7 0x2e005806110ea 0x2132030cac50001) (w 0x121c030846f077a 0x2e000800b0a32 0x1a604880a710dd 0x11a400082fb00b9)) (q (w 0xa3c103405d8002 0x7d4000856d04a6 0x1b60db8c1480d7 0x17d4160830f0676) (w 0x1194035887102ce 0x244435880f00d2 0x17a038c00b00ba 0x1c202fc32307ae))) (q (q (w 0x5ec44c407185f6 0x219444a881500d6 0x1740388875004e 0x2005c00b0002) (w 0x213a02ec00b05b2 0x4243851900be 0x176005806100ba 0x4005851908dd)) (q (w 0x9643bf400b80ba 0x13c43880810a36 0x219c11f8001049e 0x203a02ec86b10ca) (w 0x1a4000805d192a 0x176005809110d6 0x17202fcc810001 0x11543c2407185f6)))) (q (q (q (w 0x2241238259043e 0x1cc1d6876080e7 0x89c04482b50e7a 0x400b8c9d0ada) (w 0x1cc02f881480e7 0x5c64e80270016 0x17403880738002 0x1dfa038c09100bb)) (q (w 0x1d6c00082630186 0x2c6c437820d0122 0x15d42c586f9118e 0x218c00080910ada) (w 0x1d6c25a873680eb 0x162c50d8227007e 0x162402a86770df2 0x9203bc0010ada))) (q (q (w 0x36ac09e8093044a 0x69c0028a81192a 0x1e6c4b681c90aca 0x21bc60585ef0b4e) (w 0x21c4431851900ee 0x2194048800100ea 0x1ca038c0710016 0x244038807385f6)) (q (w 0xcec1f1806c80e3 0x143c676813e80db 0x4ec00f81591b1e 0x7e21283c5044e) (w 0x2c000857500bd 0x21942e5801f101e 0x176038805d0a32 0x2015c2270055)))))) (q (q (q (q (q (w 0xac4078075992a 0x2c432805d10e2 0x2e048807300e2 0x2c7308315009d) (w 0x384639405d8002 0xfc06187410f16 0x17440d88af044e 0x40058091012e)) (q (w 0x864024871280bb 0x24ac1bc88510856 0x166c099828f0b16 0x2c2bc823f0ada) (w 0x25c35b82530002 0x12602e800b0002 0x8fc2b6813308a1 0x774358405d8002))) (q (q (w 0xfc061873b0f06 0x146455f847b044e 0x30c3c140718002 0x6bc25f89d904b2) (w 0x15b4038858b04b6 0x2c0488579047e 0x1e3a038c0010a32 0xfc06187450c6a)) (q (w 0x1c4564881f044e 0x24404b85190ada 0x172038c0010016 0x176000800b0af2) (w 0x1e3c19383bb057d 0x1ba44e38ae70236 0x19b403d88df1892 0x162c38086f70dfe)))) (q (q (q (w 0x94c02e8ac9111a 0x15b42c485ff00e2 0x14642e58579047e 0x2c0488001012e) (w 0x4dc56040498092 0x1760008ac70002 0x4dc018829302dd 0xc61e582270276)) (q (w 0x25440db80db05e5 0x13fc27582a9067e 0xc441087510bea 0x1742c587010cfe) (w 0xc6000856d0796 0x8f202eca010001 0x8740f982050526 0x1c040e282470cc2))) (q (q (w 0x1742c5870b12aa 0xfc3c5874101c2 0x206c113813b00de 0x42b680311162) (w 0x40b18ac08063 0x13ac06d82f880df 0x2b040d587510bea 0x404b806f1586)) (q (w 0xde4028406f8796 0x7d4380866d0e4e 0x15b4018806f0b16 0x24402480970af2) (w 0x2162018c0010016 0x4005803106f2 0x2afc02a8c268063 0xd7c2b680331026))))) (q (q (q (q (w 0x12628c80010af2 0x1e3c3c1876f0ef9 0x15426040518e4a 0x15e42b6858b0df2) (w 0x9c400140558002 0x14402a874503ba 0x1742c586ff0dd2 0x15b4113803f0186)) (q (w 0x404b857906be 0x18403a40038a32 0x24401880030092 0x63402740038016) (w 0x3984000403182b2 0x13e03586b68093 0x2c04b80310092 0x1a2a018c0010006))) (q (q (w 0x12f407682c5159e 0x1b6412d839b0732 0x15b40198e531036 0x162404b85ff06be) (w 0x7c02785cb0002 0x10941e2835f0062 0x2440018001012e 0x492018c5cb0016)) (q (w 0xf1471585f500da 0xac00f404f8002 0x244018804f0092 0x7e005835f0006) (w 0x106c6bc85db01ad 0x4f465c891b08be 0xf9c076800500b2 0xe4005402b90be)))) (q (q (q (w 0xae1ff802a809f 0xac028ca310ef9 0xf141af856d009e 0xc0188001084a) (w 0x6d400f800b0122 0x2001c0010016 0xc17d801f947a 0x39c0ad402b888a)) (q (w 0x3652018c0010ada 0x3b416289510972 0x1d423780510bea 0x7c048837910be) (w 0x13e000802b0ada 0x42b68475139d 0x106c078873680a3 0x105425e830f030a))) (q (q (w 0x72400885ef1816 0x4034886f0082 0x52008c86110e2 0x11d42c587010cc2) (w 0x15b40278027008a 0x56000802b1332 0x13e0008a3d0005 0xb144a884b90551)) (q (w 0x1202ac5f501da 0x108c266405d852e 0x17427680090a9e 0x2622b85f50dae) (w 0x91c0ee81d310b2 0x72c59e8281050e 0x2fc39a877d01b6 0x217c113803f0186))))))) (q (q (q (q (q (q (w 0x257c1b58039101a 0x1be437b867f118e 0x25c2b6858b0e02 0x373c1b2405d8002) (w 0x1861138d570262 0x1e6408b81e70135 0x395c11380bf00c2 0x11a4237874d08ea)) (q (w 0x7c048805d08ca 0x40158999009e 0x404b86b7002a 0x74c0048040809f) (w 0x2554385824703ba 0x1dfc06d81cb167a 0xfc06180bf0e6e 0x219c438801f10c2))) (q (q (w 0x19fc00a880f044e 0x257c37c88c70e02 0x11423a858b0dee 0x26642b6804f004e) (w 0x3912004c0010056 0x218403481c90bde 0x4004886f003e 0x2602788710056)) (q (w 0x5601780670e69 0x11bc23a877d0eb2 0x4015883900ea 0x15c04880490006) (w 0x404b86b70012 0x31cc01c877c8007 0x89c05f80db0186 0xc00480570122)))) (q (q (q (w 0xc01c885c8007 0x2132001c001012e 0x2c3c3bf402780a2 0x7c43080c3017e) (w 0x11d42c587010cfe 0x203c113856d109a 0x26640048865004e 0xe00180010056)) (q (w 0xab400381930ca5 0x8fc2b682590f72 0x1c0433f80010b36 0x1f02003c6f9118e) (w 0x2ec40124009802e 0x162c380866106be 0xac00b8c9d0ada 0x3202012c0030002))) (q (q (w 0x40158017193a 0xdec40680278006 0x2c3440d402f8002 0x1ddc16682e5054e) (w 0x1d4c10382630aaa 0x1c043308027103e 0x15b42c586f712be 0x40158017193a)) (q (w 0xc1af800b004a 0x20da013c02f0122 0x16e41778259000e 0x42cd82190ada) (w 0x1d4a003c6f9118e 0x28cc15e8247006a 0x1ddc16680ed07c2 0x6542dc8399000e))))) (q (q (q (q (w 0x6ec013859b084e 0x231c3808661047e 0x162c37b88df0df2 0xac00b8c9d0ada) (w 0xd7c00580250002 0x96001802f0122 0x2013c89d016d 0xc4017c02b0f76)) (q (w 0x11d43ac4035804a 0xc1af80350016 0x56a01fc001004a 0x42b6803f01be) (w 0x1df42fd8026807f 0xfc42e846f109e 0x401a800b08ea 0x94001835f0056))) (q (q (w 0x9401580010e9a 0x19d4223807c804f 0x32740178c970302 0x94c000802b002e) (w 0xbe001835f0016 0x213c3be80150f75 0x2c23a802f08de 0xc1af802b006a)) (q (w 0x1d3401380250002 0x395c01280010056 0xc00b802b004a 0x98c000400b8002) (w 0x77c21b803a802b 0xd7413d82a501e6 0x2d9406881ff0e5a 0xa4c09c8a61019e)))) (q (q (q (w 0xb444f68beb186a 0xff41a983690296 0x89c00080170056 0x96001800b0112) (w 0xe0406d8a1712a9 0xac00b8c9d0ada 0xc0058089044e 0x9404840278002)) (q (w 0x162c49b8026804b 0x5c64e856d0526 0x9e00180010056 0x9418d80ef08d1) (w 0x2c044802b0002 0xb7a001c0270006 0x400b89f900be 0xb0c103400b8122))) (q (q (w 0x237c330856d19ba 0xd4c61a8beb0dee 0x1c044f683bb0112 0x15d42c583b90002) (w 0x2e00580010ada 0x9600181c709c1 0x400b80091101 0x6b46c340098016)) (q (w 0x162c4aa870b0e02 0xd4c00284130026 0x5c001823f0ada 0x83c07d80890002) (w 0x943d1400b86be 0x1f8c000823f0ada 0xa9c00d40278006 0xeec06580c9187e)))))) (q (q (q (q (q (w 0x1ee413f8ab9029e 0x80c37b88df04b2 0x83c07d867f004e 0x1984103855106be) (w 0x15b42ba858b0e02 0x1dda00dc0010006 0x19841c58427000e 0x9437b88df0376)) (q (w 0x15d42c587010cfe 0x1daa013c0010ada 0x19fc0128015000e 0x15b42ba858b0e02) (w 0x19402d40078002 0xff401380071bba 0x237c0dd86f90012 0x15b42ba858b0dee))) (q (q (w 0x1e000835f0006 0x1c0400a81bd0ea5 0xc2b685750b16 0x17c3bb40158002) (w 0x5600a80010aea 0x96413f81510035 0x162c38086610cfe 0x4001856d0aea)) (q (w 0x57c000401b802a 0x843c140258006 0x1c00a801b19c2 0x15d42c587010cc2) (w 0x2400080030ada 0x208406f800a800f 0x1c014804d0f7e 0x400b835f0ada)))) (q (q (q (w 0x23cc0118004800f 0x20c1668589029a 0x40018009000e 0x1e004800707f6) (w 0x11440680310eb1 0x4246835f109e 0x82442e40098006 0x1d5c022880d007a)) (q (w 0xd7c0048ab11302 0x423b8489091a 0x112004c0070006 0x2e000835f16c6) (w 0x1df40058063109d 0x43ab848d0112 0x2e00480070006 0x2c46c83b70551))) (q (q (w 0x2ac44c08757059e 0x2240008003000e 0x25c3c740078012 0x2600380010efe) (w 0xbda005c007003d 0xc000856d04a6 0x1c35c8000802b 0x25c0088042802f)) (q (w 0x1c040058015002e 0x286c2c586ff0dd2 0x1c019856d0b12 0x267438040118002) (w 0x286c000856d0b16 0x1c00080110b12 0x1c01c880e8023 0xda008c011101a))))) (q (q (q (q (w 0x21aa00ac7010cc2 0x24200bc00700d2 0x6e0008007147a 0x237c0028013001d) (w 0x162c38086f70cc2 0xc11f856d0aea 0xff400b88670002 0x26a2007c0070036)) (q (w 0x10542a68ae1021a 0x27c5ad827101be 0x302c36581a70012 0x21c44b683090bde) (w 0x1a40ec875b001e 0x6c1fe83b3002e 0x4400080030ada 0x1d6a004c00710de))) (q (q (w 0xb44cc400f800e 0x1c0018001079e 0xdcc1d380188027 0x10a400480178db2) (w 0x1bdc46f87010cfe 0x4c000856d0b16 0x21ac0058091001e 0x3c44a84019800e)) (q (w 0x21c42fa8bcb061e 0x4c01287370032 0x21ac0058091001e 0x23bc39b4013800e) (w 0x260c2fa84fd0732 0x15342a583cf0cee 0x218c08681731bba 0xc2b6886b0026)))) (q (q (q (w 0x244004800f0002 0x32009c0070016 0x13f401286770a9a 0xc00780010ada) (w 0x237c01b86f0801b 0xe7c080864f0cc2 0x131426387010dee 0x162c13886d9028e)) (q (w 0x15b41e7887105ba 0x1c4338001047e 0x764004800f0b66 0x14c0a440098006) (w 0x9c43bf827307ce 0x146400780110002 0x3439b80f103b2 0x2400380910006))) (q (q (w 0x26b200cc00b0026 0x14a00dc0010ada 0x6c06f877f04e6 0x2400c854d1332) (w 0x4c0ec800d0e6e 0xc000800b0122 0x260078011000e 0x1d62006c0011c3e)) (q (w 0x3e000800906f2 0x4e00084530011 0x237c380867f002d 0x242bc858b0dee) (w 0x214a00bc0010ada 0x178c0a784ed0316 0x15442cc82051212 0x73c30786d7099a)))))))) (q (q (q (q (w 0x9c4125824704aa 0x17d402a877d020a 0x1bdc4af87010cc2 0x217c04b88c706d6) (w 0x4c0068ddd002e 0x15e42c586f9001e 0x4001856d0012 0x934188401790b2)) (q (w 0xd5c36c8373028e 0x14cc37b88df047e 0x15e42c587010cfe 0x764000856d0012) (w 0x246c60c40198006 0x1cd400a86ef02f2 0x20400c885f07ce 0x91c13880db0efa))) (q (q (w 0x9429981d915d6 0x1ba433f8011041e 0x1984173800d0dfe 0x4c58c80170e02) (w 0x162c37c88c7001e 0x2404b80030af2 0x241bc80010ada 0x1c02140098002)) (q (w 0xc0008009091a 0x1234003884c801b 0x3e00180010012 0x2174007804b0eb1) (w 0x2ac4016885f001a 0x1c00580911302 0x40018009091a 0x11c29782c4800f)))) (q (w 0x68c02c8cb91bee 0x1c3be80ed000a 0x11945588981084a 0x24246800b0122) (w 0x243ab80030002 0xe80030002 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  intro h28 h30 h32 h44 h64 h74 h76 h100 h106 h122 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u73 := (R u106 (R u76 (R u74 Z489 74) 76) 106)
  have u78 := (R u106 (R u76 (R u74 Z498 74) 76) 106)
  have u66 := (R u106 (R u76 (R u74 Z500 74) 76) 106)
  have u90 := (R u106 (R u76 (R u74 Z501 74) 76) 106)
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
  have good : Claims4 f s2506352 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4046 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z1282 u73 73) u90 90),(R u44 Z2442 44),(R Z3313 u96 96)⟩,⟨⟨(R u76 Z544 76),Z4140,(R u76 Z544 76),(R u76 Z544 76)⟩,(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),Z2661,Z3620⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1941 101),Z2838,Z3864⟩,⟨(R u85 Z1064 85),(R u37 Z2281 37),(R u57 Z3012 57),Z3972⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4064,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1391 u123 123),(R Z2487 u108 108),Z3349⟩,⟨⟨(R u76 Z608 76),Z4156,(R u76 Z608 76),(R u76 Z608 76)⟩,(R Z1734 u42 42),Z2691,Z3703⟩,⟨Z941,(R u101 Z1998 101),(R Z2881 u64 64),Z3886⟩,⟨(R u85 Z1108 85),Z2343,(R u57 Z3117 57),Z3991⟩⟩,⟨⟨⟨Z247,Z4097,Z247,Z247⟩,(R (R (R Z1547 u78 78) u90 90) u96 96),(R Z2592 u122 122),Z3509⟩,⟨(R (R Z696 u10 10) u30 30),Z1819,Z2765,Z3775⟩,⟨Z981,Z2052,Z2911,Z3914⟩,⟨(R u85 Z1170 85),Z2388,(R Z3205 u122 122),Z4010⟩⟩,⟨⟨⟨Z378,Z4124,Z378,Z378⟩,Z1570,(R Z2645 u123 123),Z3570⟩,⟨(R u32 Z785 32),(R u101 Z1896 101),Z2797,Z3823⟩,⟨Z1022,(R u44 Z2175 44),(R u121 Z2942 121),(R Z3954 u78 78)⟩,⟨Z1215,Z2415,(R Z3258 u123 123),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4051,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1312 u10 10) u28 28),Z2463,Z3317⟩,⟨⟨(R u76 Z548 76),Z4144,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1659,Z2665,Z3649⟩,⟨Z894,(R u37 Z1960 37),Z2842,Z3874⟩,⟨(R u85 Z1069 85),Z2299,Z3052,Z3976⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4084,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1429,Z2541,Z3427⟩,⟨⟨Z621,Z4160,Z621,Z621⟩,Z1771,(R Z2698 u100 100),Z3724⟩,⟨Z946,Z2016,Z2886,Z3899⟩,⟨(R u85 Z1112 85),(R Z2351 u42 42),(R u121 Z3137 121),Z3997⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4101,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u32 Z1554 32),Z2615,Z3517⟩,⟨Z731,Z1825,Z2770,Z3783⟩,⟨Z985,(R Z2060 u100 100),(R u57 Z2918 57),(R Z3940 u78 78)⟩,⟨Z1189,Z2392,(R Z3210 u122 122),Z4014⟩⟩,⟨⟨⟨Z402,Z4128,Z402,Z402⟩,Z1591,Z2649,Z3577⟩,⟨(R u32 Z797 32),Z1905,Z2803,Z3829⟩,⟨Z1036,Z2214,(R u57 Z2947 57),(R Z3958 u78 78)⟩,⟨Z1224,Z2420,(R Z3263 u123 123),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4056,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1362 u28 28),Z2471,Z3325⟩,⟨⟨Z558,Z4148,Z558,Z558⟩,(R u37 (R u1 Z1678 1) 37),Z2675,Z3658⟩,⟨Z901,Z1983,Z2852,Z3878⟩,⟨(R u21 Z1077 21),(R u101 Z2316 101),(R (R Z3100 u122 122) u123 123),Z3980⟩⟩,⟨⟨⟨Z141,Z4088,Z141,Z141⟩,(R u21 Z1467 21),Z2565,Z3458⟩,⟨⟨Z660,Z4164,Z660,Z660⟩,Z1787,(R u37 (R u21 Z2719 21) 37),Z3752⟩,⟨Z959,Z2025,Z2897,Z3904⟩,⟨(R u21 Z1140 21),(R u106 Z2366 106),Z3155,Z4001⟩⟩,⟨⟨⟨Z305,(R Z4106 u100 100),Z305,Z305⟩,(R u32 Z1559 32),Z2619,Z3524⟩,⟨Z771,(R u44 Z1836 44),Z2778,Z3789⟩,⟨Z1001,(R Z2086 u42 42),(R u57 Z2925 57),(R (R Z3944 u78 78) u90 90)⟩,⟨Z1195,Z2401,(R Z3234 u64 64),Z4018⟩⟩,⟨⟨⟨(R Z429 u10 10),Z4132,(R Z429 u10 10),(R Z429 u10 10)⟩,Z1597,Z2653,Z3596⟩,⟨(R u76 Z821 76),(R u37 Z1915 37),Z2812,Z3835⟩,⟨Z1040,(R (R Z2221 u108 108) u123 123),(R u57 Z2953 57),Z3962⟩,⟨(R Z1232 u96 96),Z2426,Z3295,(R Z4037 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4060,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1366 u28 28),(R Z2483 u108 108),Z3333⟩,⟨⟨(R u76 Z597 76),Z4152,(R u76 Z597 76),(R u76 Z597 76)⟩,(R u101 (R u65 Z1704 65) 101),Z2682,Z3665⟩,⟨(R (R Z930 u66 66) u90 90),(R u101 Z1988 101),Z2859,Z3882⟩,⟨(R u85 Z1103 85),Z2329,Z3105,(R Z3984 u90 90)⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4093,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1481 85),Z2586,Z3500⟩,⟨(R (R Z670 u69 69) u73 73),(R Z1812 u100 100),(R u101 (R u85 Z2745 85) 101),Z3761⟩,⟨Z970,Z2031,Z2907,Z3909⟩,⟨(R u85 Z1157 85),(R Z2379 u78 78),(R (R Z3181 u30 30) u64 64),Z4006⟩⟩,⟨⟨⟨Z344,(R Z4110 u100 100),Z344,Z344⟩,(R u32 Z1563 32),Z2639,Z3564⟩,⟨Z776,(R u101 Z1890 101),Z2793,Z3814⟩,⟨(R Z1015 u28 28),(R u106 (R u74 Z2152 74) 106),(R u57 Z2929 57),(R (R Z3949 u78 78) u100 100)⟩,⟨(R u32 Z1200 32),Z2411,Z3245,Z4024⟩⟩,⟨⟨⟨Z531,Z4136,Z531,Z531⟩,(R Z1601 u96 96),Z2657,Z3616⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1936 101),Z2823,Z3859⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u44 Z2231 44),(R u57 Z3002 57),Z3967⟩,⟨(R u57 Z1245 57),Z2432,Z3302,(R Z4042 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4047 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R (R Z1309 u10 10) u28 28) u30 30),(R u44 Z2448 44),(R Z3314 u96 96)⟩,⟨⟨(R u76 Z545 76),Z4141,(R u76 Z545 76),(R u76 Z545 76)⟩,(R (R u32 (R Z1630 u30 30) 32) u64 64),Z2662,Z3632⟩,⟨(R u85 (R u65 Z873 65) 85),Z1957,Z2839,Z3866⟩,⟨(R u85 Z1065 85),(R u37 Z2284 37),(R u57 Z3013 57),Z3973⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4079 u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1392 u123 123),(R u57 Z2490 57),Z3378⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4157,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,(R u106 Z1755 106),(R Z2694 u100 100),Z3719⟩,⟨Z943,(R u101 Z2000 101),(R Z2883 u64 64),(R Z3896 u78 78)⟩,⟨(R u85 Z1109 85),Z2344,(R u57 Z3118 57),Z3992⟩⟩,⟨⟨⟨Z261,Z4098,Z261,Z261⟩,(R (R (R Z1549 u78 78) u90 90) u96 96),(R Z2593 u122 122),Z3510⟩,⟨(R (R Z697 u10 10) u30 30),(R u44 Z1820 44),Z2766,Z3776⟩,⟨Z982,Z2053,(R u57 Z2914 57),Z3915⟩,⟨(R u85 Z1171 85),Z2389,(R Z3206 u122 122),Z4011⟩⟩,⟨⟨⟨Z379,Z4125,Z379,Z379⟩,Z1571,(R Z2646 u123 123),Z3572⟩,⟨(R u32 Z787 32),(R u101 Z1898 101),Z2798,Z3825⟩,⟨Z1026,(R u44 Z2177 44),(R u121 Z2943 121),(R Z3955 u78 78)⟩,⟨Z1218,Z2416,(R Z3259 u123 123),Z4029⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),Z4052,(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73)⟩,(R (R Z1313 u10 10) u30 30),Z2464,Z3318⟩,⟨⟨Z555,Z4145,Z555,Z555⟩,(R u37 (R u1 Z1666 1) 37),Z2666,Z3652⟩,⟨Z897,(R u37 Z1961 37),Z2849,Z3875⟩,⟨(R u85 Z1073 85),(R u101 Z2304 101),(R (R Z3074 u28 28) u64 64),Z3977⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4085,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u76 Z1430 76),Z2554,Z3447⟩,⟨⟨Z622,Z4161,Z622,Z622⟩,Z1773,Z2700,Z3733⟩,⟨Z954,Z2017,Z2887,Z3900⟩,⟨(R u21 Z1130 21),(R u106 Z2356 106),(R u121 Z3138 121),Z3998⟩⟩,⟨⟨⟨Z289,Z4102,Z289,Z289⟩,(R u32 Z1556 32),Z2616,Z3519⟩,⟨Z733,(R u44 Z1827 44),Z2771,Z3784⟩,⟨Z988,(R u57 Z2076 57),(R u57 Z2919 57),(R Z3941 u78 78)⟩,⟨(R u32 Z1190 32),Z2394,Z3211,Z4015⟩⟩,⟨⟨⟨Z404,Z4129,Z404,Z404⟩,Z1592,Z2650,Z3578⟩,⟨(R u76 Z808 76),(R u37 Z1908 37),Z2804,Z3830⟩,⟨Z1037,(R (R Z2217 u108 108) u123 123),(R u57 Z2948 57),(R Z3959 u78 78)⟩,⟨Z1227,Z2421,Z3291,Z4033⟩⟩⟩,⟨⟨⟨⟨Z88,Z4057,Z88,Z88⟩,(R Z1363 u28 28),Z2477,Z3327⟩,⟨⟨(R u76 (R u74 Z592 74) 76),Z4149,(R u76 (R u74 Z592 74) 76),(R u76 (R u74 Z592 74) 76)⟩,(R u101 (R u65 Z1692 65) 101),Z2677,Z3660⟩,⟨Z903,(R u101 Z1985 101),Z2855,Z3879⟩,⟨(R u21 Z1080 21),(R u101 Z2317 101),(R (R (R Z3101 u108 108) u122 122) u123 123),Z3981⟩⟩,⟨⟨⟨Z154,Z4089,Z154,Z154⟩,(R Z1470 u30 30),Z2570,Z3491⟩,⟨⟨(R (R (R Z665 u69 69) u73 73) u78 78),Z4165,(R (R (R Z665 u69 69) u73 73) u78 78),(R (R (R Z665 u69 69) u73 73) u78 78)⟩,Z1808,(R u37 (R u21 Z2720 21) 37),Z3756⟩,⟨Z962,Z2028,Z2902,Z3905⟩,⟨(R u21 Z1142 21),(R u106 Z2367 106),Z3158,Z4002⟩⟩,⟨⟨⟨Z308,(R Z4107 u100 100),Z308,Z308⟩,(R u32 Z1560 32),Z2620,Z3525⟩,⟨Z772,Z1841,Z2790,Z3791⟩,⟨(R Z1011 u28 28),(R u121 (R u106 Z2093 106) 121),(R u57 Z2926 57),(R Z3945 u78 78)⟩,⟨(R u32 Z1196 32),Z2402,(R Z3235 u64 64),Z4020⟩⟩,⟨⟨⟨Z512,Z4133,Z512,Z512⟩,Z1598,Z2654,Z3610⟩,⟨(R (R Z827 u78 78) u96 96),(R u101 Z1932 101),Z2813,Z3841⟩,⟨Z1041,(R Z2222 u123 123),(R u57 Z2955 57),Z3963⟩,⟨Z1235,Z2427,Z3296,(R (R Z4038 u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨Z113,Z4061,Z113,Z113⟩,Z1367,(R Z2484 u108 108),Z3337⟩,⟨⟨(R u76 (R u74 Z602 74) 76),Z4153,(R u76 (R u74 Z602 74) 76),(R u76 (R u74 Z602 74) 76)⟩,Z1712,Z2684,Z3668⟩,⟨(R (R Z933 u66 66) u90 90),(R u101 Z1995 101),Z2863,Z3883⟩,⟨(R u85 Z1104 85),Z2332,(R u57 Z3106 57),Z3985⟩⟩,⟨⟨⟨Z173,Z4094,Z173,Z173⟩,(R u85 Z1487 85),(R Z2588 u122 122),Z3501⟩,⟨Z675,(R Z1813 u100 100),(R u101 (R u85 Z2746 85) 101),Z3762⟩,⟨Z971,Z2045,Z2908,Z3910⟩,⟨(R u85 Z1166 85),Z2382,(R (R Z3182 u30 30) u64 64),Z4007⟩⟩,⟨⟨⟨(R Z347 u69 69),(R Z4111 u100 100),(R Z347 u69 69),(R Z347 u69 69)⟩,Z1565,(R Z2641 u123 123),Z3566⟩,⟨Z777,(R u101 Z1891 101),Z2794,Z3816⟩,⟨Z1019,(R u106 (R u74 Z2161 74) 106),(R u121 Z2939 121),(R Z3951 u78 78)⟩,⟨Z1201,Z2412,Z3246,Z4025⟩⟩,⟨⟨⟨Z532,Z4137,Z532,Z532⟩,(R Z1603 u96 96),Z2658,Z3617⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1937 101),Z2824,Z3860⟩,⟨(R u85 Z1060 85),(R u44 Z2240 44),(R u57 Z3003 57),Z3968⟩,⟨(R u57 Z1248 57),Z2434,Z3304,(R Z4043 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4048 u90 90),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1310 u28 28) u30 30),(R u44 Z2453 44),(R Z3315 u96 96)⟩,⟨⟨(R u76 Z546 76),Z4142,(R u76 Z546 76),(R u76 Z546 76)⟩,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2663,Z3635⟩,⟨(R u85 (R u65 Z875 65) 85),Z1958,Z2840,Z3868⟩,⟨(R u85 Z1066 85),(R u37 Z2291 37),(R u57 Z3014 57),Z3974⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4080 u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1393 u123 123),(R u121 Z2516 121),Z3395⟩,⟨⟨Z618,Z4158,Z618,Z618⟩,(R (R Z1761 u66 66) u100 100),(R Z2696 u100 100),Z3721⟩,⟨Z944,Z2009,(R Z2884 u64 64),Z3897⟩,⟨(R u85 Z1110 85),Z2345,(R u57 Z3124 57),(R Z3993 u100 100)⟩⟩,⟨⟨⟨Z262,Z4099,Z262,Z262⟩,(R (R (R Z1552 u78 78) u90 90) u96 96),Z2594,Z3512⟩,⟨Z724,Z1822,Z2767,Z3778⟩,⟨Z983,Z2057,(R u57 Z2915 57),Z3916⟩,⟨Z1182,Z2390,(R Z3207 u122 122),Z4012⟩⟩,⟨⟨⟨Z400,Z4126,Z400,Z400⟩,Z1572,Z2647,Z3574⟩,⟨(R u32 Z791 32),(R u101 Z1901 101),Z2799,Z3826⟩,⟨Z1033,(R u44 Z2179 44),(R u121 Z2944 121),(R Z3956 u78 78)⟩,⟨Z1220,Z2417,(R Z3260 u123 123),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4053 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R (R Z1314 u10 10) u28 28) u30 30),Z2469,Z3321⟩,⟨⟨Z556,Z4146,Z556,Z556⟩,(R u37 (R u1 Z1672 1) 37),Z2667,Z3653⟩,⟨Z898,(R u37 Z1970 37),Z2850,Z3876⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z2310 101),Z3096,Z3978⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4086,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u76 Z1440 76),Z2562,Z3452⟩,⟨⟨Z624,Z4162,Z624,Z624⟩,Z1775,(R u37 (R u21 Z2710 21) 37),Z3741⟩,⟨Z956,Z2019,Z2888,(R Z3901 u90 90)⟩,⟨(R u21 Z1131 21),Z2358,(R u121 Z3143 121),Z3999⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u78 78),(R Z4104 u100 100),(R (R (R Z294 u66 66) u69 69) u78 78),(R (R (R Z294 u66 66) u69 69) u78 78)⟩,(R u32 Z1557 32),Z2617,Z3521⟩,⟨Z753,Z1831,Z2776,Z3786⟩,⟨Z989,(R u57 Z2080 57),(R u57 Z2922 57),(R Z3942 u78 78)⟩,⟨(R u32 Z1191 32),Z2398,(R Z3232 u64 64),Z4016⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4130,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1595,Z2651,Z3579⟩,⟨(R u76 Z810 76),(R u37 Z1911 37),Z2806,Z3832⟩,⟨Z1038,(R (R Z2219 u108 108) u123 123),(R u57 Z2950 57),(R Z3960 u78 78)⟩,⟨(R Z1229 u96 96),Z2424,Z3292,(R Z4034 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4058,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1364 u28 28),Z2481,Z3328⟩,⟨⟨(R u76 (R u74 Z594 74) 76),Z4150,(R u76 (R u74 Z594 74) 76),(R u76 (R u74 Z594 74) 76)⟩,(R u101 (R u65 Z1698 65) 101),Z2678,Z3661⟩,⟨Z906,(R u101 Z1986 101),Z2856,Z3880⟩,⟨(R u21 Z1083 21),(R u101 Z2322 101),(R (R (R Z3102 u108 108) u122 122) u123 123),Z3982⟩⟩,⟨⟨⟨Z157,Z4090,Z157,Z157⟩,(R u85 Z1475 85),Z2579,Z3495⟩,⟨⟨(R (R (R Z666 u69 69) u73 73) u78 78),Z4166,(R (R (R Z666 u69 69) u73 73) u78 78),(R (R (R Z666 u69 69) u73 73) u78 78)⟩,Z1809,(R u101 (R u85 Z2736 85) 101),Z3758⟩,⟨Z967,Z2029,Z2903,(R Z3906 u100 100)⟩,⟨(R u21 Z1144 21),Z2369,(R Z3179 u64 64),Z4003⟩⟩,⟨⟨⟨Z331,(R Z4108 u100 100),Z331,Z331⟩,(R u32 Z1561 32),Z2626,Z3531⟩,⟨Z773,(R u37 (R Z1888 u5 5) 37),Z2791,Z3792⟩,⟨(R Z1013 u28 28),(R u121 (R u106 Z2096 106) 121),(R u57 Z2927 57),(R Z3947 u78 78)⟩,⟨(R u32 Z1197 32),Z2404,(R Z3236 u64 64),Z4021⟩⟩,⟨⟨⟨Z525,Z4134,Z525,Z525⟩,Z1599,Z2655,Z3614⟩,⟨Z830,(R u101 Z1933 101),Z2814,Z3854⟩,⟨(R u21 Z1044 21),(R u44 Z2228 44),(R u57 Z3000 57),(R Z3964 u90 90)⟩,⟨(R u57 Z1239 57),Z2428,Z3298,(R Z4040 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4062,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1389 u123 123),Z2485,Z3339⟩,⟨⟨(R u76 (R u74 Z603 74) 76),Z4154,(R u76 (R u74 Z603 74) 76),(R u76 (R u74 Z603 74) 76)⟩,Z1724,Z2686,Z3670⟩,⟨(R (R Z934 u66 66) u90 90),(R u101 Z1996 101),Z2866,Z3884⟩,⟨(R u85 Z1106 85),Z2333,(R u57 Z3111 57),Z3986⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4095,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1490 85),(R Z2589 u122 122),Z3505⟩,⟨Z686,(R Z1814 u100 100),Z2753,Z3763⟩,⟨Z972,Z2046,Z2909,Z3911⟩,⟨(R u85 Z1167 85),Z2385,(R (R Z3184 u30 30) u64 64),Z4008⟩⟩,⟨⟨⟨Z353,(R Z4112 u100 100),Z353,Z353⟩,Z1566,(R Z2642 u123 123),Z3568⟩,⟨Z779,(R u101 Z1894 101),Z2795,Z3817⟩,⟨Z1020,(R (R (R u106 Z2164 106) u108 108) u122 122),(R u121 Z2940 121),(R Z3952 u78 78)⟩,⟨(R u32 Z1202 32),Z2413,Z3247,Z4026⟩⟩,⟨⟨⟨(R Z534 u12 12),Z4138,(R Z534 u12 12),(R Z534 u12 12)⟩,(R u32 (R (R Z1627 u28 28) u30 30) 32),Z2659,Z3618⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1938 101),Z2829,Z3861⟩,⟨(R u85 Z1061 85),Z2276,(R u57 Z3010 57),(R Z3969 u100 100)⟩,⟨(R u57 Z1251 57),Z2435,Z3307,(R Z4044 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4049 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R (R Z1311 u10 10) u28 28) u30 30),(R Z2459 u64 64),(R Z3316 u96 96)⟩,⟨⟨(R u76 Z547 76),Z4143,(R u76 Z547 76),(R u76 Z547 76)⟩,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),Z2664,Z3639⟩,⟨Z883,(R u37 Z1959 37),Z2841,Z3873⟩,⟨(R u85 Z1068 85),(R u37 Z2296 37),(R u57 Z3015 57),Z3975⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4083,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u76 Z1428 76),Z2537,Z3408⟩,⟨⟨Z619,Z4159,Z619,Z619⟩,Z1765,(R Z2697 u100 100),Z3722⟩,⟨Z945,Z2011,(R Z2885 u64 64),Z3898⟩,⟨(R u85 Z1111 85),Z2349,(R u121 Z3132 121),(R Z3994 u100 100)⟩⟩,⟨⟨⟨Z264,Z4100,Z264,Z264⟩,Z1553,Z2601,Z3515⟩,⟨Z728,(R u44 Z1823 44),Z2768,Z3780⟩,⟨Z984,(R Z2058 u100 100),(R u57 Z2916 57),Z3917⟩,⟨(R u32 Z1187 32),Z2391,(R Z3209 u122 122),Z4013⟩⟩,⟨⟨⟨Z401,Z4127,Z401,Z401⟩,Z1579,Z2648,Z3575⟩,⟨(R u32 Z793 32),(R u101 (R Z1904 u69 69) 101),Z2802,Z3827⟩,⟨Z1034,Z2196,(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z3957 u78 78)⟩,⟨Z1221,Z2418,(R Z3262 u123 123),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4055,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1341,Z2470,Z3323⟩,⟨⟨Z557,Z4147,Z557,Z557⟩,(R u37 (R u1 Z1677 1) 37),Z2674,Z3654⟩,⟨Z899,(R u37 Z1972 37),Z2851,Z3877⟩,⟨Z1076,(R u101 Z2311 101),(R (R (R Z3099 u108 108) u122 122) u123 123),Z3979⟩⟩,⟨⟨⟨Z139,Z4087,Z139,Z139⟩,(R (R Z1442 u90 90) u96 96),Z2563,Z3456⟩,⟨⟨(R Z644 u5 5),Z4163,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1782,(R u37 (R u21 Z2716 21) 37),Z3742⟩,⟨Z957,Z2023,Z2893,Z3902⟩,⟨(R u21 Z1133 21),(R u106 Z2361 106),(R u121 Z3144 121),Z4000⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u78 78),(R Z4105 u100 100),(R (R (R Z298 u66 66) u69 69) u78 78),(R (R (R Z298 u66 66) u69 69) u78 78)⟩,(R u32 Z1558 32),Z2618,Z3522⟩,⟨Z760,(R u44 Z1833 44),Z2777,Z3787⟩,⟨Z990,(R u57 Z2083 57),(R u57 Z2923 57),(R Z3943 u78 78)⟩,⟨(R u32 Z1193 32),Z2399,(R Z3233 u64 64),(R Z4017 u90 90)⟩⟩,⟨⟨⟨(R u1 Z421 1),Z4131,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1596,Z2652,Z3589⟩,⟨Z812,(R u37 Z1913 37),Z2811,Z3833⟩,⟨Z1039,(R (R Z2220 u108 108) u123 123),(R u57 Z2951 57),Z3961⟩,⟨(R Z1230 u96 96),Z2425,Z3293,(R Z4036 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4059,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1365 u28 28),(R Z2482 u108 108),Z3331⟩,⟨⟨(R u76 Z596 76),Z4151,(R u76 Z596 76),(R u76 Z596 76)⟩,(R u101 (R u65 Z1703 65) 101),Z2680,Z3663⟩,⟨Z922,(R u101 Z1987 101),Z2858,Z3881⟩,⟨(R Z1102 u30 30),Z2325,(R (R Z3104 u108 108) u122 122),(R Z3983 u90 90)⟩⟩,⟨⟨⟨Z160,Z4092,Z160,Z160⟩,(R u85 Z1478 85),Z2583,Z3498⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u78 78),Z4167,(R (R (R Z669 u69 69) u73 73) u78 78),(R (R (R Z669 u69 69) u73 73) u78 78)⟩,Z1811,(R u101 (R u85 Z2742 85) 101),Z3759⟩,⟨Z969,Z2030,Z2906,Z3908⟩,⟨(R u85 Z1156 85),(R u106 Z2372 106),(R (R Z3180 u30 30) u64 64),Z4004⟩⟩,⟨⟨⟨Z335,(R Z4109 u100 100),Z335,Z335⟩,(R u32 Z1562 32),Z2630,Z3563⟩,⟨Z775,(R u101 Z1889 101),Z2792,Z3810⟩,⟨(R Z1014 u28 28),(R u121 Z2102 121),(R u57 Z2928 57),(R Z3948 u78 78)⟩,⟨(R u32 Z1199 32),Z2409,Z3239,(R Z4022 u100 100)⟩⟩,⟨⟨⟨Z528,Z4135,Z528,Z528⟩,(R Z1600 u96 96),Z2656,Z3615⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1934 101),Z2815,Z3858⟩,⟨(R u21 Z1045 21),(R u44 Z2229 44),(R u57 Z3001 57),Z3965⟩,⟨(R u57 Z1242 57),Z2430,Z3301,(R Z4041 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4063,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1390 u123 123),(R Z2486 u108 108),Z3341⟩,⟨⟨(R u76 (R u74 Z605 74) 76),Z4155,(R u76 (R u74 Z605 74) 76),(R u76 (R u74 Z605 74) 76)⟩,Z1728,Z2688,Z3686⟩,⟨Z936,(R u101 Z1997 101),(R Z2880 u64 64),Z3885⟩,⟨(R u85 Z1107 85),Z2339,(R u57 Z3112 57),Z3990⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4096,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1493 85),(R Z2591 u122 122),Z3508⟩,⟨(R (R Z694 u10 10) u30 30),(R Z1815 u100 100),Z2764,Z3764⟩,⟨Z980,Z2051,Z2910,Z3913⟩,⟨(R u85 Z1168 85),Z2386,Z3198,Z4009⟩⟩,⟨⟨⟨Z359,(R Z4113 u100 100),Z359,Z359⟩,Z1569,(R Z2644 u123 123),Z3569⟩,⟨(R u32 Z780 32),(R u101 Z1895 101),Z2796,Z3820⟩,⟨Z1021,Z2170,(R u121 Z2941 121),(R Z3953 u78 78)⟩,⟨Z1214,Z2414,Z3257,Z4027⟩⟩,⟨⟨⟨(R u76 Z543 76),Z4139,(R u76 Z543 76),(R u76 Z543 76)⟩,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z2660,Z3619⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1939 101),Z2837,Z3862⟩,⟨(R u85 Z1062 85),(R u37 Z2278 37),(R u57 Z3011 57),Z3971⟩,⟨(R u121 Z1274 121),Z2439,(R Z3312 u96 96),(R Z4045 u90 90)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
