import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2753261 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 99517749035156) (lf 69825498701855) (lf 3309861)) (node (lf 14161207443) (lf 140200551768223) (lf 8121032805) (lf 3424613)) (node (lf 105014031999119) (lf 7449862223) (lf 8892402629997261095088) (lf 131951865233436)) (node (lf 163831125229612) (lf 999917878962176150) (lf 68726792364093) (lf 163831125229612))) (node (node (lf 11074183301) (lf 434217) (lf 140202699612319) (lf 3506485)) (node (lf 810733704834072708) (lf 5704818693) (lf 131957033566376) (lf 3482023)) (node (lf 88521357631633) (lf 7584096337) (lf 111830139851395718072385586) (lf 136351522422836)) (node (lf 15906349229) (lf 136904298930389) (lf 14093884496544902529086) (lf 15906349229))) (node (node (lf 13356032135) (lf 68723570860061) (lf 141302345490641) (lf 3490121)) (node (lf 963857191810515078) (lf 118211393151111) (lf 139104396091565) (lf 3441021)) (node (lf 99517413499013) (lf 6107619411) (lf 7852433461) (lf 138553498501216)) (node (lf 1450033) (lf 68725987057749) (lf 141304358969569) (lf 1450033))) (node (node (lf 87420906365063) (lf 1135011022429847708) (lf 107598678076773038304034852) (lf 3490135)) (node (lf 85837127663781805736230924) (lf 7315529805) (lf 140203773255855) (lf 1474612)) (node (lf 1384489) (lf 119311307415701) (lf 140754200363224) (lf 1384489)) (node (lf 3557187603) (lf 123709890863261) (lf 3482023) (lf 3557187603)))) (node (node (node (lf 9798992004) (lf 3691307031) (lf 52232641437727) (lf 3326247)) (node (lf 46732801122323) (lf 4228358193) (lf 925801) (lf 3359079)) (node (lf 8191210140627843104918) (lf 14027448463) (lf 958563) (lf 100066161770526)) (node (lf 12483674284) (lf 1777753) (lf 14020088513050138345532) (lf 12483674284))) (node (node (lf 1105927) (lf 4228358203) (lf 140202699514015) (lf 3309881)) (node (lf 47830836371463) (lf 117111747289221) (lf 62129722662957) (lf 3375481)) (node (lf 123156108132508) (lf 123709085573265) (lf 1859795) (lf 125356540198966)) (node (lf 4228259887) (lf 104576584825608357357961242) (lf 141304358756543) (lf 4228259887))) (node (node (lf 2751537157) (lf 8389107757) (lf 9445746397716005191888) (lf 3293515)) (node (lf 50029859676187) (lf 4765294601) (lf 1957999) (lf 3359103)) (node (lf 1026919682362613892) (lf 14295916691) (lf 1040503) (lf 138553766936676)) (node (lf 7583703057) (lf 68725987057693) (lf 141303956250849) (lf 7583703057))) (node (node (lf 6493974569610265067656) (lf 8523341879) (lf 130307497435301) (lf 3178845)) (node (lf 8117414157133615939724) (lf 7315496973) (lf 62129856946257) (lf 1835104)) (node (lf 2751782921) (lf 990909030104334484) (lf 8389615675) (lf 2751782921)) (node (lf 12550856883) (lf 139103053717661) (lf 3178761) (lf 12550856883)))) (node (node (node (lf 2483134469) (lf 104465887019174) (lf 140202833862875) (lf 3162411)) (node (lf 10182836931262867980292) (lf 499761) (lf 66528037642341) (lf 3506535)) (node (lf 2214846493) (lf 8781650092566125265038) (lf 974931) (lf 138549069316126)) (node (lf 7315234853) (lf 6510288983) (lf 141304224522429) (lf 7315234853))) (node (node (lf 4764917767) (lf 16845873339) (lf 53332690051105) (lf 3408193)) (node (lf 100615985488019) (lf 1630279) (lf 68726792429613) (lf 3473785)) (node (lf 10773132750418941878276) (lf 132505178579089) (lf 8389599349) (lf 125358553464916)) (node (lf 7449600047) (lf 1810525) (lf 1153061709118554302) (lf 7449600047))) (node (node (lf 92918464454789) (lf 103916399665309) (lf 827491) (lf 3424597)) (node (lf 102815008792731) (lf 12101532535098593296392) (lf 69826572574799) (lf 3473791)) (node (lf 3691372583) (lf 1744981) (lf 974903) (lf 139654083887216)) (node (lf 132503030849681) (lf 105180088500219139439820828) (lf 3195139) (lf 132503030849681))) (node (node (lf 7674638256168252850312) (lf 69823216672815) (lf 1062975421309026468) (lf 3408225)) (node (lf 34636696870935) (lf 14832738501) (lf 13577312605488510992432) (lf 2064508)) (node (lf 7046832169) (lf 103367511432038939215151174) (lf 16980599003) (lf 7046832169)) (node (lf 3557187605) (lf 53332690034775) (lf 3178773) (lf 3557187605)))) (node (node (node (lf 10000343173) (lf 450613) (lf 140202833862863) (lf 3391789)) (node (lf 99516339626117) (lf 1613893) (lf 136905372803301) (lf 3375473)) (node (lf 2214830097) (lf 62128917192783) (lf 1007667) (lf 100067638165556)) (node (lf 11879686309) (lf 8120901717) (lf 1139548160517701820) (lf 11879686309))) (node (node (lf 13355786375) (lf 4094124085) (lf 12986944728738332016672) (lf 3375433)) (node (lf 118208171532423) (lf 5839052807) (lf 139104396091621) (lf 3219847)) (node (lf 125905692598437) (lf 1728595) (lf 8389566549) (lf 136353804124246)) (node (lf 11745419407) (lf 68725718605909) (lf 141304359002361) (lf 11745419407))) (node (node (lf 95117487743109) (lf 139100905971885) (lf 55531981545509) (lf 3359063)) (node (lf 1286173) (lf 1794253) (lf 13503584177088541343790) (lf 86871082516496)) (node (lf 96218610196615) (lf 102762974726248130400632852) (lf 140754200363224) (lf 96218610196615)) (node (lf 132503030800529) (lf 121510733455517) (lf 3326211) (lf 132503030800529))) (node (node (lf 82814444134824463330082835) (lf 140200551866527) (lf 13208400238713250562086) (lf 3514795)) (node (lf 122606352326807) (lf 1695823) (lf 132507192107185) (lf 116558702215196)) (node (lf 8560081976655523119240) (lf 103367511432038939215052822) (lf 2072701) (lf 8560081976655523119240)) (node (lf 93091568025196665124454420) (lf 69825498701911) (lf 3522845) (lf 93091568025196665124454420))))) (node (node (node (node (lf 1106053) (lf 103366241058964) (lf 69825364451415) (lf 3211559)) (node (lf 7748434236364146507923) (lf 860289795624386718) (lf 860261) (lf 3457381)) (node (lf 122608365592727) (lf 14027448519) (lf 9445818464107209818288) (lf 138548935098396)) (node (lf 1433773) (lf 972895731106496662) (lf 14020088513050675347548) (lf 1433773))) (node (node (lf 13221666949) (lf 991285) (lf 140202699579599) (lf 3522869)) (node (lf 954848892909928580) (lf 6778560517) (lf 1941613) (lf 3359091)) (node (lf 123705863954589) (lf 6510223377) (lf 2056419) (lf 138550545711156)) (node (lf 15906218125) (lf 123159866687700) (lf 14093884496544902398014) (lf 15906218125))) (node (node (lf 1122313) (lf 4094074925) (lf 141302345490593) (lf 3162443)) (node (lf 963870386419851410) (lf 13826056326) (lf 139104127590573) (lf 3473789)) (node (lf 125906229502117) (lf 5839151123) (lf 8523817079) (lf 139653010145376)) (node (lf 7583703087) (lf 53332555767837) (lf 141304224751857) (lf 7583703087))) (node (node (lf 113809185431687) (lf 1564735) (lf 130307497681061) (lf 3539287)) (node (lf 6936696433977169445004) (lf 6241755205) (lf 131957436039342) (lf 1490998)) (node (lf 2751782949) (lf 990910679573217476) (lf 2056315) (lf 2751782949)) (node (lf 12282405043) (lf 139103322218653) (lf 3514795) (lf 12282405043)))) (node (node (node (lf 1409359877) (lf 93696104730988573316399126) (lf 69825364418591) (lf 3375401)) (node (lf 46731190509573) (lf 4228358177) (lf 7584161833) (lf 3408231)) (node (lf 8191210140627843104910) (lf 14966972615) (lf 958547) (lf 123155906297886)) (node (lf 1417261) (lf 53332287348821) (lf 114852565098911132447113276) (lf 1417261))) (node (node (lf 1543577607) (lf 94905178124558541550665754) (lf 9371954918371161194702) (lf 3522875)) (node (lf 47832447049751) (lf 125908377182341) (lf 68727060930637) (lf 3408249)) (node (lf 1351717) (lf 132505178595473) (lf 1859763) (lf 136351656640566)) (node (lf 7449485359) (lf 14832853147) (lf 140204578693311) (lf 7449485359))) (node (node (lf 2751602697) (lf 8389107741) (lf 8302034753247350751392) (lf 3342667)) (node (lf 32437673615379) (lf 5973352517) (lf 8523751535) (lf 3383707)) (node (lf 1368103) (lf 14698602707) (lf 8523800663) (lf 139653278580836)) (node (lf 91882494582086001678942224) (lf 68725718556749) (lf 1157564759124345056) (lf 91882494582086001678942224))) (node (node (lf 7674566190327676371080) (lf 8523341871) (lf 1062977070778040516) (lf 3211615)) (node (lf 8117414157133615890572) (lf 14027432133) (lf 62129856716849) (lf 1867876)) (node (lf 3288670245) (lf 990910679573102740) (lf 8523833435) (lf 3288670245)) (node (lf 12282388627) (lf 139103053652125) (lf 3211529) (lf 12282388627)))) (node (node (node (lf 2483200005) (lf 104465887019158) (lf 123710025162959) (lf 3244331)) (node (lf 99516339626131) (lf 499745) (lf 7584161893) (lf 3178861)) (node (lf 2214846481) (lf 1712209) (lf 974899) (lf 98967321215016)) (node (lf 7315365933) (lf 66526963769431) (lf 1153060609606910172) (lf 7315365933))) (node (node (lf 4765048839) (lf 16845889723) (lf 12986944728738600517712) (lf 3440961)) (node (lf 118208171532435) (lf 5839118407) (lf 13429734148748914294828) (lf 3506553)) (node (lf 10773348923201055662084) (lf 132506252353681) (lf 8121131109) (lf 136353669906516)) (node (lf 11879702695) (lf 53332555817045) (lf 1153061709118423230) (lf 11879702695))) (node (node (lf 1155085) (lf 139100906021045) (lf 1868003) (lf 3473749)) (node (lf 120407194837147) (lf 12101532535098593280008) (lf 69826572574767) (lf 3506559)) (node (lf 3691307015) (lf 51132995510293) (lf 7986667575) (lf 139654889193596)) (node (lf 97318390276241) (lf 139103322218715) (lf 3227907) (lf 97318390276241))) (node (node (lf 7674638256168252833928) (lf 69823216672799) (lf 1062977070777794724) (lf 3440993)) (node (lf 52231030431771) (lf 15906480325) (lf 13577312605488242360368) (lf 2080894)) (node (lf 89464347790445215167578120) (lf 103366625961301253300994070) (lf 16980598971) (lf 89464347790445215167578120)) (node (lf 29140480991253) (lf 69825498701915) (lf 3211543) (lf 29140480991253)))) (node (node (node (lf 11074084997) (lf 8120623157) (lf 140202833862815) (lf 3309873)) (node (lf 117108525670533) (lf 5704884293) (lf 132506789388457) (lf 3408241)) (node (lf 6509830173) (lf 6510223437) (lf 811091) (lf 123157382692916)) (node (lf 12685025453) (lf 123709622509781) (lf 1153060608667254972) (lf 12685025453))) (node (node (lf 11208351879) (lf 4094124061) (lf 12986944727638820388896) (lf 3408201)) (node (lf 118209782210711) (lf 581639) (lf 132507057823949) (lf 3375485)) (node (lf 99517145063557) (lf 5839167571) (lf 8389566517) (lf 139652339056726)) (node (lf 16040452263) (lf 51133398294557) (lf 141304359002353) (lf 16040452263))) (node (node (lf 95118293082253) (lf 139100905971869) (lf 107598678076773038304280644) (lf 3408215)) (node (lf 33537051025429) (lf 1794255) (lf 140203907735759) (lf 1277980)) (node (lf 100616656707719) (lf 102762974708232082422267924) (lf 17181909224) (lf 100616656707719)) (node (lf 1080961229026328744) (lf 139103053766813) (lf 3350935) (lf 1080961229026328744))) (node (node (lf 10134659219) (lf 105015642808479) (lf 13208400242012188098598) (lf 3539297)) (node (lf 87421577519247) (lf 5436465223) (lf 141303419347177) (lf 117658213859356)) (node (lf 1044928033423917192) (lf 122610110882003) (lf 68727732019293) (lf 1044928033423917192)) (node (lf 103915996881045) (lf 53332690001951) (lf 3522847) (lf 103915996881045))))) (node (node (node (node (lf 1204357) (lf 1499191) (lf 69825364451359) (lf 3227943)) (node (lf 1220629) (lf 1144019321196232862) (lf 7047258153) (lf 3506533)) (node (lf 7010483411371519295630) (lf 14966989007) (lf 974965) (lf 139648446742556)) (node (lf 1532077) (lf 999917878962077846) (lf 14020088513050675347516) (lf 1532077))) (node (node (lf 13221798021) (lf 991273) (lf 122609976598687) (lf 3359031)) (node (lf 1237015) (lf 55531042086981) (lf 68727060930661) (lf 3391859)) (node (lf 123705863938193) (lf 7583965201) (lf 2056403) (lf 139650057355316)) (node (lf 8707709976289488437388) (lf 6376104027) (lf 14093884496544365527102) (lf 8707709976289488437388))) (node (node (lf 1140924423) (lf 4094074909) (lf 141302345474265) (lf 3195211)) (node (lf 1269787) (lf 14362927238) (lf 1080994217999302828) (lf 3506557)) (node (lf 125906229436549) (lf 14430150867) (lf 991351) (lf 131956697071716)) (node (lf 7583703085) (lf 68725987057741) (lf 141304224751841) (lf 7583703085))) (node (node (lf 96217938927759) (lf 8523341883) (lf 130307766132901) (lf 3391835)) (node (lf 8117288054694580748428) (lf 7315497029) (lf 139654017433774) (lf 1736788)) (node (lf 22542605918217) (lf 990910679573217428) (lf 8523849851) (lf 22542605918217)) (node (lf 12550840499) (lf 139103053717709) (lf 3547567) (lf 12550840499)))) (node (node (node (lf 2483101701) (lf 100617327796375) (lf 105785658228184424664121374) (lf 3424553)) (node (lf 46732801187861) (lf 516145) (lf 991337) (lf 3424615)) (node (lf 8191210140627843072142) (lf 16040714439) (lf 1007735) (lf 125354929586206)) (node (lf 3288703013) (lf 5973401685) (lf 14020088509751603462204) (lf 3288703013))) (node (node (lf 2617319431) (lf 12819341499) (lf 9371954918371161129118) (lf 3350935)) (node (lf 47832446984199) (lf 116561924366468) (lf 68727060930605) (lf 3424633)) (node (lf 55528357437477) (lf 132506252353741) (lf 1728691) (lf 138550679928886)) (node (lf 4228243495) (lf 14967070875) (lf 140203773386943) (lf 4228243495))) (node (node (lf 9740061023700435124228) (lf 68723570810909) (lf 9445746397716005126304) (lf 3375445)) (node (lf 10404224882845128286226) (lf 12101532535098593296452) (lf 7584211023) (lf 3408255)) (node (lf 3154452519) (lf 14430134419) (lf 8523800631) (lf 136355548954736)) (node (lf 97318524493969) (lf 51132995575837) (lf 3162371) (lf 97318524493969))) (node (node (lf 7674638247921714299016) (lf 8523341855) (lf 1062977070778040484) (lf 3318163)) (node (lf 1302559) (lf 14832771277) (lf 62129722499121) (lf 1966192)) (node (lf 2751766537) (lf 1761367) (lf 8523833403) (lf 2751766537)) (node (lf 1482805) (lf 9298167940976811278492) (lf 3178765) (lf 1482805)))) (node (node (node (lf 4630683653) (lf 100617260679318) (lf 140202833862871) (lf 3309867)) (node (lf 117108525670547) (lf 401441) (lf 8121098345) (lf 3309933)) (node (lf 53328528793617) (lf 6510223439) (lf 1007715) (lf 100066832859176)) (node (lf 7315234829) (lf 8120901719) (lf 1153060609606910140) (lf 7315234829))) (node (node (lf 10134560903) (lf 9224227824150620029082) (lf 12986944728738600517664) (lf 3522881)) (node (lf 118209782145171) (lf 647239) (lf 13429788193594314162220) (lf 3539321)) (node (lf 99517413531813) (lf 1080987069898670284) (lf 8121131093) (lf 138552693194836)) (node (lf 12819243183) (lf 68725987057755) (lf 1153061708313116862) (lf 12819243183))) (node (node (lf 9887797121270329483268) (lf 139100906021021) (lf 1876069) (lf 3490133)) (node (lf 837756402579759250) (lf 181425459019852) (lf 8523735119) (lf 3539327)) (node (lf 10846928735012546469894) (lf 102762974726248130400632900) (lf 2039929) (lf 10846928735012546469894)) (node (lf 132503030833321) (lf 123709890977949) (lf 3252619) (lf 132503030833321))) (node (node (lf 1543675923) (lf 105015911309471) (lf 13208400242012188328006) (lf 3473761)) (node (lf 52231030431767) (lf 15906611405) (lf 13577312604388730732592) (lf 86871887822876)) (node (lf 792726454291169416) (lf 103367511432038939215151126) (lf 17114816731) (lf 792726454291169416)) (node (lf 4094074901) (lf 53332690034719) (lf 3293467) (lf 4094074901)))) (node (node (node (lf 13221568645) (lf 450601) (lf 140202699612375) (lf 3326257)) (node (lf 117110136348821) (lf 6778626117) (lf 136904835899561) (lf 3441009)) (node (lf 6509830161) (lf 7583965261) (lf 811059) (lf 125356405981236)) (node (lf 12684992677) (lf 136903762043093) (lf 2089087) (lf 12684992677))) (node (node (lf 11208417415) (lf 8389107771) (lf 123710025212121) (lf 3424585)) (node (lf 118209782145159) (lf 5839118407) (lf 132507057823917) (lf 3391869)) (node (lf 125906229469349) (lf 6107603027) (lf 7852564565) (lf 125359358771296)) (node (lf 12819226767) (lf 68725718605853) (lf 141304359002337) (lf 12819226767))) (node (node (lf 112710479126669) (lf 139100905906333) (lf 107598678076773038304280612) (lf 3424599)) (node (lf 51129505521685) (lf 14631420108) (lf 140203907735727) (lf 1294366)) (node (lf 95668787273862) (lf 102762974726248130400518164) (lf 17181909208) (lf 95668787273862)) (node (lf 1466419) (lf 139103322218709) (lf 3416479) (lf 1466419))) (node (node (lf 14161191059) (lf 140200551833775) (lf 1908841) (lf 3375461)) (node (lf 105014032031895) (lf 6376005711) (lf 141303419347121) (lf 123155772080156)) (node (lf 1044931881915957384) (lf 122610110881943) (lf 68727329366109) (lf 1044931881915957384)) (node (lf 103366241173668) (lf 69825498701903) (lf 3326241) (lf 103366241173668))))) (node (node (node (node (lf 1204359) (lf 4228309031) (lf 69825364418639) (lf 3309863)) (node (lf 46731190509587) (lf 516157) (lf 8121098345) (lf 3539301)) (node (lf 8191075032088930599054) (lf 16040730831) (lf 1007733) (lf 98966650126366)) (node (lf 1532079) (lf 999917328870719638) (lf 14020088513050675216444) (lf 1532079))) (node (node (lf 7231862348606289805445) (lf 1405189058061565992) (lf 140202699579551) (lf 3227961)) (node (lf 47832446984211) (lf 125908377247941) (lf 62129722662989) (lf 3252619)) (node (lf 88521290514576) (lf 132506252353743) (lf 2056371) (lf 123157516910646)) (node (lf 3288719399) (lf 8255168603) (lf 14093884494345342271550) (lf 3288719399))) (node (node (lf 2751537159) (lf 8389107765) (lf 141302345441441) (lf 3244363)) (node (lf 32437673631771) (lf 5436399685) (lf 1135039063399170220) (lf 3539325)) (node (lf 1026915284316102788) (lf 14698586323) (lf 8121147479) (lf 136354743648356)) (node (lf 7583703081) (lf 53332555702301) (lf 141304224686305) (lf 7583703081))) (node (node (lf 113810124972175) (lf 4228309023) (lf 128108474179749) (lf 3440987)) (node (lf 8117414157133615939732) (lf 7315628109) (lf 1974385) (lf 1753174)) (node (lf 3288670247) (lf 972894631594852500) (lf 8389615707) (lf 3288670247)) (node (lf 12148170899) (lf 121510330736797) (lf 3383707) (lf 12148170899)))) (node (node (node (lf 4630585349) (lf 105015642742935) (lf 123710025195735) (lf 3457321)) (node (lf 46732801122309) (lf 516129) (lf 860201) (lf 3457383)) (node (lf 1318945) (lf 16040714383) (lf 974947) (lf 131951999451166)) (node (lf 7315267629) (lf 66526426882133) (lf 141304224653501) (lf 7315267629))) (node (node (lf 2617434119) (lf 12685107355) (lf 1843297) (lf 3375425)) (node (lf 10256632915856606773254) (lf 125358017388676) (lf 68726792429645) (lf 3449251)) (node (lf 55528894341157) (lf 123709085556881) (lf 137454121795762) (lf 117661971955796)) (node (lf 7449468967) (lf 9224371956933029675162) (lf 1153061709118554334) (lf 7449468967))) (node (node (lf 92918464454791) (lf 68723570745373) (lf 1859683) (lf 3391829)) (node (lf 87421711769747) (lf 12101532535097922191368) (lf 7584210991) (lf 3441023)) (node (lf 3691323431) (lf 981902380739747986) (lf 974935) (lf 138554572243056)) (node (lf 132503030849705) (lf 68725718556701) (lf 3187075) (lf 132503030849705))) (node (node (lf 7674638256168252850316) (lf 69823216705567) (lf 1044961022799544484) (lf 3375457)) (node (lf 52229017165847) (lf 15906513101) (lf 13577312605488510992464) (lf 2031736)) (node (lf 3288670217) (lf 52232641372183) (lf 17114833147) (lf 3288670217)) (node (lf 3557187621) (lf 1826911) (lf 3522835) (lf 3557187621)))) (node (node (node (lf 9463472261) (lf 104465886920854) (lf 123710025162911) (lf 3326251)) (node (lf 117110136283283) (lf 1441185969645944864) (lf 7584161833) (lf 3211631)) (node (lf 6509830175) (lf 7583965263) (lf 1007699) (lf 136350717116456)) (node (lf 90673421238059478307602444) (lf 6510288981) (lf 1153060609606779068) (lf 90673421238059478307602444))) (node (node (lf 11208302727) (lf 1548349) (lf 12986944728738600452128) (lf 3547567)) (node (lf 100615985488007) (lf 712775) (lf 13429788191944442740780) (lf 3187075)) (node (lf 95119098552453) (lf 1080978823360118928) (lf 8389566565) (lf 131955757547606)) (node (lf 12819226791) (lf 53332555816989) (lf 1148555359906676926) (lf 12819226791))) (node (node (lf 86321394720901) (lf 103915996946589) (lf 59930162520101) (lf 3539285)) (node (lf 981886983952621714) (lf 1695949) (lf 8523735087) (lf 1179664)) (node (lf 100617059377319) (lf 102762089264516544363790356) (lf 13872496543863466164312) (lf 100617059377319)) (node (lf 132503030833297) (lf 139103053766869) (lf 3293443) (lf 132503030833297))) (node (node (lf 1812111379) (lf 140200551866551) (lf 13208400242012188327974) (lf 3490145)) (node (lf 86441664369572614550798358) (lf 15906480269) (lf 132507192107241) (lf 100066027552796)) (node (lf 1044931881915957412) (lf 103367511405016791359471638) (lf 17114816699) (lf 1044931881915957412)) (node (lf 3557072917) (lf 53332690001999) (lf 3440925) (lf 3557072917)))) (node (node (node (lf 11074117765) (lf 991287) (lf 122610245099679) (lf 3424565)) (node (lf 117110136283269) (lf 6778691653) (lf 136905372803241) (lf 3457393)) (node (lf 10625756950164884652048) (lf 62128917192781) (lf 679987) (lf 131953475846196)) (node (lf 15906218149) (lf 136904298930391) (lf 14093884496544902529118) (lf 15906218149))) (node (node (lf 13355901063) (lf 68723570860085) (lf 141302345490649) (lf 3457353)) (node (lf 819742003734659206) (lf 5839052807) (lf 139104396091597) (lf 3416479)) (node (lf 125905424130181) (lf 5704933395) (lf 7852564533) (lf 131956428636256)) (node (lf 16040583343) (lf 53332555767885) (lf 141304358969585) (lf 16040583343))) (node (node (lf 918828892453707908) (lf 1135011022429913260) (lf 107598678058756990325784612) (lf 3473751)) (node (lf 85837127663781805736280084) (lf 6241787981) (lf 132507191861423) (lf 1376296)) (node (lf 100067236438150) (lf 121510599237781) (lf 16712007896) (lf 100067236438150)) (node (lf 3959857203) (lf 123709890928797) (lf 3449251) (lf 3959857203))) (node (node (lf 10403111059) (lf 140200551833759) (lf 7584161893) (lf 3391845)) (node (lf 122606218076311) (lf 6375989319) (lf 9445818464107210014896) (lf 125354795368476)) (node (lf 1044931881915941000) (lf 999917878962176198) (lf 68727329366077) (lf 1044931881915941000)) (node (lf 103366241173652) (lf 53332689936415) (lf 3227941) (lf 103366241173652))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d5615b839106e1 0x2640a082570405 0x1d5e0f182128283 0x1d6604c813b0405) (w 0x9cc3adc5650b45 0xcec1ba42738a9a 0x160c28b83548ebb 0x178436086530ebf)) (q (w 0x118434086830bbe 0x1786252829f0926 0x1d8628885170b45 0x1a6c3b1c6bf0cfd) (w 0xde428883728ecb 0xde6211837e86e7 0x18e43b3c6cb0cb1 0x1dae35f86bc8ed3))) (q (q (w 0x132c2d0476d8ce2 0x17c031806c8edf 0x14942d7406385ba 0x144c28f83748ee3) (w 0x1dce2b785928a27 0x1dd619d838d06b1 0x1aec3bbc6cb0d91 0x102c2c385a30ef3)) (q (w 0xdda3bdc5650a96 0xcec2a9838d0156 0x1dfe3b5869a8efb 0x1dca3c0c4ef0b06) (w 0x1c8c39287838b72 0x114423a47858e42 0x1b2436586a88f0f 0x1964365864c8f13)))) (q (q (q (w 0x1e362b785968f17 0x1b243c7c6cb0cdd 0x14823c9c4390f23 0x165a351c5e70d46) (w 0x1e562de856f04b2 0x1e5e34786a10cbd 0x117a3ccc27f042d 0x9fc109479b8a36)) (q (w 0x1e7e35f864e8f3b 0x1e7437947a18ce2 0x1e963c786588f47 0x19e433b47a786e2) (w 0x1b4c3d4c4370cef 0x1e8e3d186e28f57 0xe023d6c6af0ca1 0x15bc2ca47af882e))) (q (q (w 0x1ece13485a28f63 0x1e323dac6cb0c5d 0x1b2c35d47b78b7a 0x2be2f980ae8f73) (w 0x1a622f9c1350311 0x1ef634487bb8d96 0x10e23dfc76509e9 0x19b432447c18cde)) (q (w 0x1f0e0c082d50c2a 0x7fa3e2c15b0429 0x1f2604b87c783ce 0x80a3e5c0970011) (w 0x142c1ae47cd826a 0x176c30b435786ae 0x19c421d46178302 0x1f4612d85968f9f))))) (q (q (q (q (w 0x7fa3e9c3e906c9 0x6640c447d583c6 0x1a0c35086528333 0x117c3ecc35b0faf) (w 0x1f763d0843a8fb7 0x1f7e37684910dd5 0x85a3f0c25b03fd 0x9dc0c447e382ae)) (q (w 0x1ed63da86c884ef 0x19521aec7dd06b9 0x16e42ad47e58cf2 0x1fa61e086f08fcf) (w 0x1aaa3f5c6af0d59 0x1b2c34447ed8f3e 0x1fc62b585a28fdf 0x6023f9c52d0429))) (q (q (w 0x1eec36447f58c2a 0x155a3fbc5a10f77 0x78c3f047f98fda 0x1fee35786c08fc3) (w 0x161a3fec09f0f95 0x1de42c247ff8a1a 0x200e1cb86e49003 0x10aa402c3890abd)) (q (w 0x45c36e43ad875a 0x201e357865c8857 0x202e1b888098d9e 0x19cc31ec6af0c79) (w 0x10e4407c2d1101b 0x204e2b785ae9023 0x62240ac6a70ba5 0x191a40bc25304b2)))) (q (q (q (w 0x205616a8001102a 0x161a40cc21d0dc5 0x161a40dc5dd0d7a 0x207e21d881d8eda) (w 0x82c21c878f0c49 0x82e08b826707f6 0x1172312c5f30401 0x78c100478f8a2a)) (q (w 0x152c1fc83709043 0x193c35f863a9047 0x209e1d1855e904b 0x622414c2190dc5) (w 0x168a12ac25504ba 0x100421c882b8f22 0x176c2ec482d84da 0x17b435b86428bb3))) (q (q (w 0x146c22d45db85aa 0x193c33f83550bdb 0x92c14b467f8bba 0x9d40ce8188905f) (w 0x78c3ab820103fe 0x26404980089063 0x1b6c0f181ff1067 0x8dc123824b0dc2)) (q (w 0x20de3b386ba906b 0x1f1a41cc6790cc1 0x24c3f047c78126 0x20f60f481889077) (w 0x1d6a41fc0990fc1 0x1b3c21a85870516 0x179c2ef866f0d76 0x152c1b886590cba)))))) (q (q (q (q (q (w 0xf0429c85650676 0x179e2b285828517 0x1b8c420c7570dc1 0x21162b8852e9087) (w 0x10d23b6c76d0875 0x154c1b847a78f4e 0xc8421d48478676 0x212e40e84349093)) (q (w 0x622426c7a50869 0x12b42c2484f8aee 0x1902429c24710a3 0xa7c1aa46418cf2) (w 0x215e3d686c090ab 0x128c14c858306ae 0x216629c846d08de 0x19542c3851706b1))) (q (q (w 0x18842ef85e30d82 0x174c00045e38c3e 0x14e42f145d58baa 0x177c32883588bc7) (w 0x42606881088bbf 0x1c72145c3f90515 0xb942c1461f853e 0x216e18985008c43)) (q (w 0xb4242ec1e303f9 0x188a42fc321092e 0x50c42e45e58bca 0x2186406843a8c47) (w 0xd62309c6130301 0x145422d486390ae 0x219e32382d490cb 0x21a612b82510311)))) (q (q (q (w 0x8c629382310c49 0xd54312c5170b0d 0x17762ee864f0d7a 0x19d434fc6a10d3d) (w 0x21b621d84f510d7 0x203621d880d0599 0x21be190829f0926 0x117c438c12b0405)) (q (w 0x124c16648738a36 0x16e43a54875853e 0x34c1d748778e92 0x18ea210c5750842) (w 0x840ff48798ec6 0x21f60ce81fe90f7 0x18fa43fc5c30ab5 0x1f741ab463f8d42))) (q (q (w 0x2206261846c8fbb 0x2441c3bf06a9 0x14ba2e6c5cf0b9a 0x15bc2d845cf8102) (w 0x221e155846e910b 0x22444c39d0abd 0x91c2c2488b804a 0x16da447c53b111b)) (q (w 0x16c037489184fe 0xdcc3d284389127 0xd240f5852e912b 0x22660678082912f) (w 0x1b2c31c489b812a 0x19e43428460913b 0x228613685a2913f 0xe02451c4a50b05))))) (q (q (q (q (w 0x201c1b848a5868a 0x21263388848914f 0xa5a117c22f04bd 0x196c1bb425f8392) (w 0x22ae10e87189153 0x982456c6c51145 0x15943d948af833a 0x112a458c54b07f2)) (q (w 0x215c1aa444b8606 0x14ba459c29f0b1a 0x1b2c33e48b5869a 0x228620588a0916f) (w 0xf3c3ba88570b0d 0x22e629d824d011a 0x11d23fbc7f709e1 0x22f61bb88bb8a36))) (q (q (w 0x28a45fc3cf0ee9 0xe7c2ae48c180f6 0x2316265859e9187 0x1f0a463c3cf06b1) (w 0x13ca464c0c70192 0x232e2cf87bb8f76 0x1572466c6af0d9d 0x6140ed48cf8742)) (q (w 0x3020edc1b5050a 0x30a468c0050006 0x6740ff81e703c6 0x30e4688149028e) (w 0x16140a4c7fb0d01 0x21ec42e419d88c2 0x103c1bf487b83c6 0xd341c148d38696)))) (q (q (q (w 0x1e6c1ad48d5816a 0x2246bc53d053e 0x1e2c1ac48d9816a 0x106c2d948db8eba) (w 0x16143dc868891bb 0x1ee622884a508ee 0xf3c431c8630b0d 0x238629c856511bf)) (q (w 0x11ec471c79706ed 0x1ee629b87b891cb 0x239e01f80410429 0x23a626a84d70f85) (w 0xb3a475c51b08f1 0x1abc34e48ed8ed2 0x23c634684f111df 0x1fcc10981b702b9))) (q (q (w 0x23c423b48f38a5a 0x159426587b891e3 0x1dd43c583768f73 0xcec2a782b7071a) (w 0x132c25288f08eeb 0x102c139478b88a2 0x23d63b284f084e7 0x5b422f48f788ba)) (q (w 0x1b2c31c867d059e 0x145423a416d8d12 0x1bb424c86ea91f3 0x11ec23c84cb08a2) (w 0x1abc34048fb88fa 0x23f63eb845a8d03 0x14dc252816311ed 0x1e2e26584510f16))))))) (q (q (q (q (q (q (w 0x1a3247bc4a30b29 0x159446548cd919a 0x1a3e350868e9197 0x16123c5c5490f15) (w 0x21447048ff894a 0xa7c252819c9203 0x129444f8654833b 0x11840a4858a8cab)) (q (w 0x227e05282148b17 0x19740b983750296 0x1b3c36586af0c16 0x1a84341460b8d92) (w 0x7fc11688ae8d07 0x149c0ff48af8402 0xec404285971207 0x1182482c35506b6))) (q (q (w 0x7fc095852711ee 0x1fec35648f78406 0x15943fdc5570b0e 0x23ac1bb49078a62) (w 0x242e3b386a89213 0xd941b580811115 0x1e263c48556921b 0x242e2ab890b06e9)) (q (w 0x1d72487c0d10469 0x1e243ad49119012 0xe6c45247898a86 0x229647380088737) (w 0x244e1c0838500fa 0x80a48ac29908bd 0x21c248bc0190036 0x1fb41ac4871810a)))) (q (q (q (w 0x22dc32c47ed8aae 0xa7c1bb845f116f 0x66248cc451056e 0x24441394199836a) (w 0x9ce2a980ab0816 0x24462c1877f09e9 0x80248dc52b03f9 0x1764000491d8a56)) (q (w 0x247e02582d28bb3 0x11ea490c68b08ed 0x1940864923856e 0x249e2a588a0924b) (w 0x1dea142c22d0509 0x9f413b477b84da 0x24a60c3826084ef 0x842495c1450401))) (q (q (w 0x9f42d8892d8376 0x6dc10a492f8ade 0x169a498c1e30eae 0x1ed626582970f6a) (w 0x24ce2b989310311 0xa1249ac45108ed 0x231a142c7571262 0x14d419d838f0ff2)) (q (w 0x21f643e82008ff3 0x1ed2356c8ef0d59 0x85a477c40b04da 0x1fe249bc14b04c6) (w 0xe3447047f98a8e 0x18d631b863491c3 0xa5a49cc6d5052e 0x6e4086493b84da))))) (q (q (q (q (w 0x13d20dcc27b042e 0x9dc3ab493d864a 0xadc2288478927f 0x228440483749283) (w 0x250e2a585650816 0x7fc49888310509 0x153c4a0494583c6 0x251e2b285869283)) (q (w 0x23924a4c0bd11b1 0x252e2a584cb056e 0x25360f1892f102d 0x253e01b803b00d1) (w 0x1baa4a8c07d0a5d 0x14f419d84991232 0xe8424c86e50dd6 0x1b9c2ae855b0712))) (q (q (w 0x227416749539186 0xadc4a0829f0d12 0xe241d086eb0dca 0x156c2ae86e70932) (w 0x59c37685c91186 0x1bbc0b78171038e 0x14f40b64167844a 0xadc2288941053e)) (q (w 0x5b623e84990dd6 0xa140b7c0a51295 0x5c619d847d0b3a 0xddc07a80ef052d) (w 0x1a84319865f06e2 0x3be306860f0d5e 0x40c080cb00f1 0x1a9c33685d30c2a)))) (q (q (q (w 0xb34323864906a6 0xee425684e905aa 0x14542c385850796 0x1a442f784790a3a) (w 0x19e431b86bb0c72 0x196433086630d96 0x23941bb84cd099e 0xadc2a785390676)) (q (w 0x32e00180a280f3 0x21a443e80f5800e 0x24c410a893f02ba 0x1240238079014a) (w 0x153c15b80ef02e6 0x1b9419d81e302c2 0x842024c47d046e 0x3be0608079807a))) (q (q (w 0x21a4049827d1262 0x3c43ae417383c6 0x161c06f80f30a1a 0x196c36085f7052e) (w 0x194435f86af0c62 0x4441e788c70c9e 0x208404281730db6 0x1bc429c80490256)) (q (w 0x1bb40b886f3129a 0x156c1b6816702da 0xe84372833b0712 0x1bbc10e86e30aba) (w 0x12636e8237044a 0x3c6377854f12a5 0x1bcc088854b11dd 0x8dc12d894d0db6)))))) (q (q (q (q (q (w 0x21f412b88c081e7 0x1bc44a186f304ee 0x234407886ed01e6 0x58c10a8211014a) (w 0x78c36e80490296 0x156c23e836d02ce 0xe84372833b0712 0x1bbc10e86e30aba)) (q (w 0x227c48c4049844a 0x52c0b1854f0a7a 0x11f424c816d0dd6 0x5bc37940f18676) (w 0x3ce40b894d1262 0x1dba0b6c5390339 0x1d5c35782630d9e 0x252c47d80a50d1a))) (q (q (w 0x11f42a58565056e 0x6ec0ae416f8676 0x9fc20d82110b6a 0x1b8c3d186f3016e) (w 0x3cc0b786f082e3 0x15741c4855b08fa 0x240443e40f38676 0x21a40c486f10db6)) (q (w 0x78c116827b102e 0x52c0794173846e 0x1240b881730422 0x3c4376833b02c2) (w 0x15741c483a10dca 0x87437181e30ab6 0x169a024c2250dde 0xadc265847b119a)))) (q (q (q (w 0x11f4136840b0a96 0x1312079c6dd0ab6 0x1edc0cf846505ea 0x156c07986f30f62) (w 0x3ba079c85d0dda 0x78c49f827700f6 0xa7c3ec846081df 0x3bc0a186eb094a)) (q (w 0x1bc429c816f0de6 0x156c23e836d01e6 0xe84372833b0712 0x217409586ed0aba) (w 0x3ce0f181ff010a 0x249c1f185630fa1 0x102c4a1860b0de2 0xd6a0b7c1e30a96))) (q (q (w 0x14f437881718caa 0x67c37587b1053e 0x5bc37980ef0286 0x854052807b0146) (w 0x1b74079814b02d2 0xcec23e836d02ce 0xe8437280f10dda 0x21ec2ad855d0712)) (q (w 0x7fc042885d0256 0x87437181e30092 0x22077c2250dde 0x5be05880f3816e) (w 0x9d40c481430941 0x3bc0b789310eae 0x3c4024887b10ba 0x15741c483a10dca))))) (q (q (q (q (w 0x89437781610ab6 0x12610e86e303c6 0xdaa077c38d0eb9 0x157c41080c308ce) (w 0x1b941d0809d07be 0x29408886db01de 0xdb411b8285052e 0x1b74205826d0a96)) (q (w 0xb241ad40c38de6 0xe3429c83710c16 0x1b24365864d0676 0x3be36786af0cba) (w 0x27436d8111105d 0x4ac04280ef0dca 0x1974061885d03fe 0x1b3c36586af0c5e))) (q (q (w 0x9b420588a10d92 0x152c0f181610dba 0x252a061c6f30aca 0x210c10880a50296) (w 0x7b419d838d02e6 0x22a2077c6e303c6 0x244435e82c70d7e 0x129419c89470b16)) (q (w 0x1bac1b383b10a6e 0x20844958025121a 0x29405b816f0ffa 0x3c62b2854b03c6) (w 0x23ea0b9c6af0d19 0x98c15b876f119a 0x676379854b0eae 0x3c43fe812b1041)))) (q (q (q (w 0x52c0ce40f1816e 0x24420cec1e3042a 0x14dc252858b0596 0x4ac48686eb0762) (w 0x3c43fe88211256 0x157c0ce80b702de 0x8dc07786e50742 0x1bcc2b286e303c6)) (q (w 0x50c3c586ea81df 0x24c43ab82750312 0x3bc43d885d02de 0x1bc437684970186) (w 0x17042e285c90de6 0x1b8c11286ef0092 0x24e2024c167043a 0x152436d85a10222))) (q (q (w 0x9b449580990996 0x1b6c08882968187 0x208435f80990c62 0x5b42c2812b0d7a) (w 0x2082077c4a50a72 0xd143fe8367004a 0x30c37580ef0dca 0xa1405e80b50012)) (q (w 0x157c23e81e3046e 0x1bcc36e826d0aca 0x1c419286d68187 0x152401b803b1196) (w 0x110c220815d0996 0x85448981db07de 0x7fc4a489310eae 0x11f40f180c310f6)))))))) (q (q (q (q (q (q (q (w 0x1704379839f0abe 0x172437685c50de2 0x239c47940c39186 0x2ec20b83850702) (w 0x124373839f0186 0x1bbc37181e302ce 0x1260b08225043a 0x236a061c5310f11)) (q (w 0xadc1b840ef8676 0x1b3c20588a681e3 0x59e2b2816c8287 0x1d6a0b6c6370bf5) (w 0x124370419d9002 0x159445040498442 0x16cc26e884e83b7 0x9e42d942858b6a))) (q (q (w 0x1d22164c84f0312 0x120c4a042cb853e 0x11062a7875487bf 0x1eca221c5490edd) (w 0x14e4463458b8a9a 0x76e2a581da8ba7 0x1ee22f7c543120d 0x124c0b345f788fe)) (q (w 0x178629b85e082cf 0xa2a2fdc39710dd 0x153c472428b8716 0x18362a487b48c17) (w 0x20c2307c4891295 0x154c10546159262 0x18ce2a789188417 0x22ebc5d70001)))) (q (q (q (w 0x18440c040018ba2 0x65e30c81968303 0xb52115c62b0455 0x191416a45d18c86) (w 0x186632482d48c23 0xea216ac64b05a9 0x199c1d4462b8cca 0x148635285208753)) (q (w 0x18aa0cbc6bf032d 0x1afc290462b8d7e 0x17e631b85f88a43 0x602115c6370455) (w 0x1adc2e841818d6e 0x635c80008ba3 0x17fa308c6b90c21 0x1a9c30245ff8d4e))) (q (q (w 0x189e35386268c0b 0x175a2fac66d0be9 0x19b430c45d78cda 0x182631686088c33) (w 0x18722fec62d0bf9 0x15242fb461d8c5a 0x18b608b882c8bef 0x82a031c00300c5)) (q (w 0x120c319420b8156 0x163425184708c67 0x18de29b88fe88e3 0x1314321c1a10b2d) (w 0x21f413081fe8c8b 0x84a130c5270aee 0x129449e457784ee 0x88c38c46478392))))) (q (q (q (q (w 0x6fc1414649843e 0xa0e2b788130b66 0xdcc1a182b90ba9 0xa7c3a542b986ea) (w 0x193e09d82008c97 0x56c004465183c6 0x164a32cc7f30cab 0x1ab427a46458c8a)) (q (w 0x197624a83250aae 0x2052330c02103f9 0xb4a19fc33f067a 0x218416946658642) (w 0xd54042887285a7 0x1d8c333c53d06ae 0xe742ae466d8f3e 0x1a262b785b28cf3))) (q (q (w 0xb52346c3f30fe1 0x166218fc319063e 0xfd421a46a18a4e 0x1a960f2890e87eb) (w 0x1a9e26483ef0b5d 0x79c1a680b30105 0x12da041c093019e 0x10d2059c6190d2a)) (q (w 0xfcc34680cf8f22 0xecc1fa434d8766 0x12de2b9859687eb 0xd9217ac2f50b2d) (w 0x132c23a46ad813e 0x9bc2d146af88a2 0x1ade2b2863684df 0x168235cc5690b0d)))) (q (q (q (w 0x204a0d4c1a90356 0x9fc34441ab8b76 0x1afe2dd86888d7b 0x1ac2364c03108f1) (w 0xc0423a46cb8d06 0xbc364430185fe 0x1d56228845a8d93 0x15143c4c4510d91)) (q (w 0x1ece25185928f17 0x15ee2bd84570d45 0x16823dac8650b09 0xbc41f647b98ada) (w 0x1a3c35843ed86ce 0x96426087b08fb3 0x19c195806e8fe3 0x20b62dd878c9003))) (q (q (w 0x10ea417c5490b45 0x15b4417480f901e 0xd52417c7c304ca 0x14342d24831867a) (w 0x169e3bb85a58b4e 0x116a430c8cd0b49 0xce41aa48658292 0x21ce13887f490df)) (q (w 0xe1244ec68b08f1 0xbc4157489f8562 0x25c450c36506ce 0x33c3ad48a7800a) (w 0x204c0df82c8819f 0x51a164c7f10d12 0x212a3f8c85d10f6 0x16ac29748a98aca)))))) (q (q (q (q (q (w 0xdec1be84530eae 0xdee0f185bf0aba 0xd941b382f105b9 0xff41f986188b57) (w 0xff41f988669183 0x232e2a685a0918f 0xd922d3c5a70cdd 0x1e7246dc345073a)) (q (w 0x16e43d848e58176 0x23be0cf885c91cf 0x165c25183b10cfd 0x13d247dc56f11ce) (w 0x149c10048ff894a 0xf04252867e9203 0x14f447d49078a7a 0x24360e8806e91f7))) (q (q (w 0xd5a487c5670b05 0x1e841ac49138f42 0x7fa49ec4351233 0x6fc27146618cc2) (w 0x252e17a88e69283 0x23924a9c5650b3d 0xf943b9495583c6 0x1940374957897e)) (q (w 0x1fc64a687f092b3 0x256e04e886903fd 0x25343f888ef0b29 0x17822cac5b90ade) (w 0x12bc22d45e18782 0xaba3f8c537053a 0xa943af48ef85e6 0x1dac3cf8537095e)))) (q (q (q (w 0x136634b84d892bb 0x1a5e038801700dd 0x8421ffc3ff0871 0x10741bf495f82ae) (w 0x4c60c8813092c3 0x14542db84c908ed 0x1fea4b1c5870ac6 0x155a3fdc5110a2e)) (q (w 0x2041a749658fd6 0x25a6191843892cf 0x1bc038801700bd 0x17e0528216802f) (w 0x1be26585650f01 0x15723c0c5c50ab9 0x15943fb496b8b82 0xcec3f647f7894a))) (q (q (w 0x18d449d47ed871e 0x12e42e385929277 0x25be0f1821492db 0x1ffa4b8c4b90b25) (w 0x1aac3f285570d8a 0x1ddc22147ff8f3e 0x25d615b837692e7 0x16324bbc51706e9)) (q (w 0x14fc12384a510ca 0x25e63b3844090cb 0x1e941ba497b8cde 0x12542ab497d886a) (w 0x25e64bc864c892b 0x16924bfc5c30ab9 0x260e13689818996 0xe0c1c0830b0585))))) (q (q (q (q (w 0x133415a8474930b 0x18b6190862c930f 0x262613684011301 0x262e279886b0875) (w 0x25f24c6c29f06b9 0x16324c7c84b0a2e 0xd1c1b4476d8eda 0x23ae47584409323)) (q (w 0x14f414f897906a9 0xd6c0fb845e92f3 0x264e29e879f0ec6 0x265608b83fb0871) (w 0x156a42ac53d10a9 0x26662df89978932 0x266e03281b300d1 0x24b24cec54b0eb5))) (q (q (w 0xd141c1492d837e 0x78c03c8756933f 0x26862e1899680f3 0x15bc2dc894d0b2d) (w 0x269601e815c9347 0x11d2415c82b0869 0x152446249a78f2e 0x16cc496884e918b)) (q (w 0x1f6a4d4c2770b6a 0x1fbc45e47db853e 0x23342d048bd8ece 0x26ae47e835a8b43) (w 0x183a311c2570c45 0x26449549ad8676 0x25ce4b986ba935f 0x8524d8c0bd133d)))) (q (q (q (w 0x15944b949b3816e 0x17b62f6835a92e7 0x26d61cb829f06ad 0x26de228847f08b9) (w 0x3e607c80ff01c9 0x155a07fc34112f9 0x8c1b246cb8d96 0xb0c1bf49b986c6)) (q (w 0x7fc0f3888a9377 0x10d2445c3690406 0xe2c1fc83c30236 0x26fe26e85b4937b) (w 0x16d2209c4130895 0xc2c1c1444b8836 0xe741c0430b8702 0x1ebe1cf87ae9383))) (q (q (w 0xd9a4e1c5b90d11 0xd92178c36505e2 0x108c4e043ed87da 0x162e2b2858a938b) (w 0x156a461c5c11185 0xfc1c049c78b82 0xb041c2403f86fe 0xe7401f42c18172)) (q (w 0x17242ac49c9868a 0xe0a4e6c39f1397 0x1d94277403d807a 0x127c2ad438388b6) (w 0x274624e855a939f 0x25062d789410b65 0x155a4e9c525007d 0x6d428149d58902))))))) (q (q (q (q (q (q (w 0x27660d184c693af 0xebe2088575075d 0x13ca124c24910a1 0x131a192c1c9064a) (w 0xd2c01f48518342 0x172424f856093b7 0xf4e1e986448ac3 0x16324eec1c709e5)) (q (w 0x1e4c2d249df848e 0xcc402e807293c3 0xb262dd82c880bb 0x113227fc4df09fd) (w 0x278e1d883ef0626 0x1eca4f2c5b90ab9 0x14823d9c45b0762 0x16fc2ad49e783e6))) (q (q (w 0x1f663ec855693d3 0x10b24f5c0410585 0x1d9c1b8442d85b2 0x27be09e882093db) (w 0x1a924f8c36108dd 0x7940fe46a584f2 0x59416749f3827a 0xb520b2c3df056e)) (q (w 0x5524fac2e7074a 0x27de23a8479035e 0x14cc25286cb08b5 0x78c04e82008d97) (w 0x261e244898693f3 0x27ee044808f0bb1 0x22124fec3c10bb9 0x8b40c449ff84ee)))) (q (q (q (w 0x28062cb85930342 0x280e010801902e9 0x10e24b0c34b12c1 0x18ca08ac323022a) (w 0x1e5c1b946338676 0x212a502c2b707be 0x2542503c3c90496 0x66c50142338466)) (q (w 0x238e471847892a3 0x10ca504c321101d 0x11e24bdc32112f6 0x27c3274a0b856e) (w 0x1f1605e87c48c9f 0x5ea506c29f08bd 0x802507c13b0032 0xb941664a118a5a))) (q (q (w 0x218643084769427 0x216250ac2f30559 0xfe42cf4859810a 0xc8c21d4a178aca) (w 0x286e29283689433 0x276250ec8cd1189 0xd144e049d985ee 0x1e2e240878a9383)) (q (w 0x1aba4e2c3451389 0x124c32346af88fe 0x9862b782608c8f 0x252a4aec3cb12b9) (w 0xe5c2f0494b8ade 0x18ce1c686328bc3 0x19fa2eec5390bb9 0x151c3f6467f8a7a))))) (q (q (q (q (w 0x1ffe29887fe8fdb 0x26b23fdc50b0ff5 0x153c45e49ad871a 0x124624886ca917b) (w 0x15ea365c5370f69 0x16e447d457b8afa 0x1ed611286de8afb 0x229a357c5490d5d)) (q (w 0x16e44a548a78692 0x252e2a58a1691f7 0x1fb2319c53d0c65 0x152443047ed8a6a) (w 0x96c48187d090c3 0xd6a481c3e9013a 0x8a447449e793ce 0x160c4ce859f0326))) (q (q (w 0x20e43b5862b0da6 0x29c03b875d0cb6 0x1de19d85390a9a 0x26740c9822910e5) (w 0x20e43b586d30b06 0x175c07888738cb6 0x332474c54d015a 0x134430c83a901b6)) (q (w 0x9c40c086930966 0x26742cf81930452 0x1dac36985f50b06 0x196c41c880710e6) (w 0x153403b88e90eba 0xe34139833b0a72 0x1de14d82a1053e 0x1534066c76701e1)))) (q (q (q (w 0x161c03b835881b7 0x14e406d86bb0c9a 0x193203bc33b071a 0x153403b8355019a) (w 0x1de19d838d0a72 0x117a06dc49f10fd 0x18fc341816582ca 0x215432686530fde)) (q (w 0x14f4228838d0676 0x9423382ae8303 0xc84252876c8327 0x9ce15b84748453) (w 0x102c38643a988a2 0x17d62b7852e88cf 0x166e26082590b35 0x1032349c02d02a9))) (q (q (w 0x25d2206c6110cd6 0x129c22d466b8a9e 0x146c285829d10e7 0x25d61a5838691d3) (w 0x1e7c1e5862106a9 0x17c404846218ed6 0xabc1b440918b9a 0x1e3e3c786368be3)) (q (w 0x204a485c3931215 0x2b40484a178b72 0xa8419f4a1f814e 0x1604255835906ae) (w 0x69c0d784f29443 0x13cc0c780b29447 0x1e4c46240b389de 0x1eee3dd85a4944b)))))) (q (q (q (q (q (w 0x117417284a90f85 0xca416e4a2788be 0x16f435e4a29865e 0x14a629483689457) (w 0x28b621c82df0869 0x157a517c5c30ab1 0xe743734a31893a 0x28d63728a338dde)) (q (w 0x28de37680db0de1 0x1b7a51cc2230ddd 0x28c437f4a3b8442 0x175c3038154947b) (w 0x1bc251fc0750d92 0x155451a4a4190fe 0x28ec4c48a36946b 0x28e413684010eb6))) (q (q (w 0x26e40044a378a92 0xec41a288d51362 0x10dc37383891006 0xc8415882b70872) (w 0x127437586ed0d5e 0x1b3c0b98401093e 0x28dc51d86d30cee 0xf7a21bc829022e)) (q (w 0x1b9c0e584b3034e 0x63c444861d0d2a 0x161437282d50c32 0x14ec2b283c1076a) (w 0xc5419086ed1482 0x201421c8a2d022a 0x5cc366876b0802 0xa5c36986770d9e)))) (q (q (q (w 0x1b5431a84370442 0x45608b826d146e 0x10dc08a88050869 0x45c51b86d30cee) (w 0xd144c241158802 0x10de2728500834f 0x45611181150ddd 0x1144265847f10c1)) (q (w 0x18762e685e889cb 0x552430c9cf0e9d 0x16920aac6130c0a 0xe7c3c04613880e) (w 0x1eee19087ba91ab 0x1a2a4c2c32109e5 0x11441d4829f1326 0x11443ed49938a9e))) (q (q (w 0xfac1ed82dc8fb7 0x19cc285896487b7 0x22ce29b88b287d7 0x68e0d181a101d5) (w 0xf462e8866907a1 0x219a057c001015d 0x20f22e8c3f707e2 0x19a610b821302ae)) (q (w 0x1cba41ec2770b6d 0x2052397c3950732 0xfe403b49658536 0x15943b740778aca) (w 0x1fde26587f68edf 0x1f0a44fc89f08f5 0x26941094a2d895a 0xadc16649a58422))))) (q (q (q (q (w 0x28e61a18520946f 0x219a520c0490dbd 0x175404883bb079a 0xe063f983808123) (w 0x23aa3fbc47f0fed 0x2b448448eb856e 0x1fcc1c34909857e 0x98c02f47f38176)) (q (w 0xf6020803c80bf 0x23ae3b387ef11d5 0x10d2521c4cf0f85 0x602522c3c10716) (w 0x15942c24a47891e 0x14543f782729493 0x122421c8a250cde 0xfe426585490642))) (q (q (w 0x292e3b3866a944b 0x5cc220851b04e5 0xfe44a586cf100e 0xfe4219494b8a92) (w 0x110a526c3210722 0x1b4431b84f10512 0x1fbc347876b0d32 0x159426584a50d16)) (q (w 0x116c43c82cc8513 0x28961c88a2490f3 0x160c527c85710a9 0x152440588c494a3) (w 0x146c0b982729017 0x1524462880b0d9e 0x12ca529c2b70996 0x4c422d44b3831e)))) (q (q (q (w 0x13542cf413188be 0xee4418459f87fa 0x2c444d4a55853e 0x1ee244dc34903d6) (w 0x71c27a47b984ca 0x29661a185d494af 0x296e2b4823f0b09 0x124252ec5651189)) (q (w 0x10ea248c451053e 0xb7c2774a5f877e 0x1aac3b584ab0b06 0x1fd2358c6b10d3e) (w 0x110a3fac26b04ca 0xcec31048f991f2 0x85c0a5847a8c43 0x298e28a847694c3))) (q (q (w 0x1752532c4cb118a 0x54c4844a67815a 0x6b40d884769213 0x7600e82ac835b) (w 0x22620d8c29f0f35 0x23c2ea42ad83d6 0x226620d8a2a8f37 0x1612515c2bf06ed)) (q (w 0x188416a45858ad2 0x188620184070aca 0x260211ec23d0b09 0x20522c2ca65126e) (w 0xf3604583bb079a 0x219a137c56d04dd 0x13d240ac3cb0772 0xb9618f82d505ca))))))))) (q (q (q (q (q (q (q (q (w 0x11ea18fc0a706ed 0x148c23544f5829e 0x29ae0b087b494d3 0x85a03ac075015d) (w 0x24b440b40af816e 0x29b643e81ff107a 0x15bc3ca82770b65 0x1bcc37886e30b7a)) (q (w 0x21523cac6e10dd2 0xbf41664a6f8f3e 0x12f423942fd85fe 0x11c217fc49b0272) (w 0x4f4101891d046e 0xe9c180840c88e3 0xa044df43018a2a 0xa040c443a7902e))) (q (q (w 0x29ce4a687d494e3 0x1baa53ac1e50505 0x1b244fb4a7790aa 0x29ee10f86e294f3) (w 0xa7c39684710e51 0x1fb40428a6b0e2a 0x1e7c1aa82990ed6 0xcec2a385570d56)) (q (w 0x192410f838f0a6a 0x1ed44f78a7688e3 0x1aac3cf87ed010a 0x14d419d85470aae) (w 0x1b82238c471071e 0x11c623886498446 0x55c00488690eb1 0x1e7410880b70162)))) (q (q (q (w 0x29de0f1871584fe 0x29f624d84b908e5 0x15bc3f6808514d9 0xfbc53d81e30de6) (w 0x114422f447188e2 0x29fe140868894db 0x2a0636d808d0dc1 0x1922541c0ad1455)) (q (w 0xe9c416447188e2 0x29dc38143a78b76 0x56c10847118e22 0x217409a82770012) (w 0x78c12d883b107e 0xfec3da87110db6 0x29ec23883c30782 0x11862528460905b))) (q (q (w 0x1b7241dc82d0dd1 0x1b6c0f187b50e2a 0x257a38ac471079e 0x95c4348a7784ee) (w 0x1b5a542c1e30faa 0xa5c2c086ed0cba 0x4d40ba81c103aa 0xd4108826304ee)) (q (w 0x18d40f180c102b6 0x8542c0c5570d6a 0x24c04c800902b6 0x151c29a8125150a) (w 0x3b423887b5071e 0x29ec0f1883b0e2a 0x1f3232ec10f06da 0x1ad613e827710d2))))) (q (q (q (q (w 0x304434807f01cd 0x1d5c108815b02ae 0x1b5a073c1e30d6a 0x5d40e985810226) (w 0x84401a8277026a 0x264004815b042a 0x1b6c32e80e70126 0x14d41b6871501da)) (q (w 0x1ed40f1838f0a8e 0x11c41d88a7b079e 0x39c102879481cf 0xec41f7882d14f6) (w 0x19403440e788e2 0x88c07386e088e3 0x73c0ea818881cf 0x19760548a2a8b03))) (q (q (w 0x21722bdc57b0d95 0x9d40c44715827a 0x11444fb479584f6 0x39e07386f28f9b) (w 0x217203ac08f00e9 0x205c2cb482d826a 0x27de41986da9077 0x14d42ab80cd0d51)) (q (w 0x33619d8547071e 0xd40ba40e781ce 0x116622c86a29457 0x1f8a057c15b015d) (w 0x964542c8170f2a 0x25961508964950f 0x1f5443e816f1509 0x292c35447d58ca2)))) (q (q (q (w 0xe3c2a385570676 0x2c40044a4b8a6a 0x78c3ea86f0950b 0x1d243f086fe8fab) (w 0x1f563ea86dc9513 0x1e2e375878b0f99 0x1aac53586210c12 0x14d42ab86a90fde)) (q (w 0xdbc0738547071e 0x1ed453d8a4b13de 0x102c3da8a7b0faa 0x26ca304c21f01ce) (w 0x1b8c4fb81e302b6 0x21420587f90dba 0x2a1c38a462181ce 0xe3c19d866a8ff3))) (q (q (w 0x1fe43c549b38ece 0x1bc44d980a506de 0x29ac2a386dd0dc6 0x1864303840b0fde) (w 0x188407384070806 0xd6c3f682e30d52 0x1aac3cf833b010a 0x14d41c785470aae)) (q (w 0x39e3da8609043e 0xdbe40b81b502e9 0x88c37080e70199 0x171c193844c819b) (w 0x1e54084818881cf 0xe3e1318a608213 0x2052226c4d309e1 0xd54044808f0baa)))))) (q (q (q (q (q (w 0x23b41b8460986b6 0x12e45344621856e 0xb323c5c9710936 0x1e544af47ed85be) (w 0x78c0ff887d10d2 0x19ac3cb83de91db 0x21447686e092bf 0x1c3405286329367)) (q (w 0x20844f789450256 0x5ba525c59d0e0e 0x2a0441086150276 0x2142058a4b1366) (w 0x9f4319874a8c2b 0x55c4988211014a 0x20840ff812b10d2 0x271a4d9c1e313de))) (q (q (w 0x26cc3704a61893a 0xd3c16d84e294d3 0x9a1a7c52f0b6e 0x22f24ecc47313b2) (w 0x21ac2794a6b856e 0x114c2e7834e950f 0x26a441e85bf125a 0x1bcc130893f04ee)) (q (w 0x78c4f786ef10fa 0x214066836d06a2 0x18545348a8107de 0x334377434f810a) (w 0xb2e165845e8b9f 0x26742d187490a2a 0x21a40ab821104c6 0x7fc4f7854b0fc2)))) (q (q (q (w 0x214410812b03c6 0x292c03c8a848b47 0xcec2bc8943115e 0x2940f188210276) (w 0x1d2230ac59d128a 0xb641e942cb8596 0x1714229852f12ce 0x158c28a82cb01b6)) (q (w 0x1f52165c1e306a2 0xdb430a82cb124e 0x168c410812b13de 0x196c3b188390da6) (w 0x16744a280a50eba 0x1bf2165c54b010a 0xb664a383cf0782 0xf4e38189bd0e81))) (q (q (w 0x185637a89bd0e15 0x265438084eb052d 0x185437489bd0856 0x844131827b0b4a) (w 0xf4c06d881702ae 0x1b4c2d182cb05b2 0x18d43b1876b0cde 0x198c32d87671072)) (q (w 0x251411b80a50eba 0x2140f185cf03fe 0xb2e2a5859d069e 0xb66367880701e1) (w 0x22165c2cb0dc1 0x206229852f0102 0x98449f827700f2 0x208443e813b0de6))))) (q (q (q (q (w 0x2140f189ef1366 0x20b2165c2cb0dc2 0xd3e13d879510d2 0xcec4de83c31231) (w 0xdbe0fd836e89d7 0x168e2b2824b11bd 0xfbc3f786c512c5 0x174c077864d0fca)) (q (w 0x250c52540ef879e 0x23b437886158676 0x28ac06046638fc2 0x55c108834f036a) (w 0x7ec1a7c1e310d2 0x1bf6049836d03f7 0x250c07987db0e19 0x1c2e09580a50676))) (q (q (w 0x15ac26984d1144d 0x249c13785a50a2a 0x196c41c87630da6 0x36c20586ed0eba) (w 0x152c37886eb0dba 0x30403c826304df 0x1c54095870b01e6 0x24c04c86fd10ba)) (q (w 0xb2c1b680a50cc6 0x20cc4a246638b9e 0x1674331821502b6 0x24c0fd466383c6) (w 0x9dc3ed874a83f7 0x304385c0790dfb 0x1c54095813501e6 0xcec1b681fb10ba)))) (q (q (q (w 0x24fa0fdc0990126 0x852416c85d026a 0x24c04c81fb0caa 0x78c16586631366) (w 0x1e5430a826e83f7 0x21f44f780a504c6 0x173c410812b03c6 0x55c118808084df)) (q (w 0x9bc03c82110103 0x27bc41081ff0276 0x25443ca423183c6 0x257c37f426f841e) (w 0x132c4784615814a 0x70427e844f0e02 0x156c0bf846f0946 0x168c30a849d08e6))) (q (q (w 0x218230ac54b0676 0x1d044d6874f0b92 0x205c30a870309d6 0x9bc108814b02ae) (w 0x234409d80190046 0x8c403d80a310f6 0x78c165836d06a2 0x8c605281fb0b9e)) (q (w 0x11ea275c5c9139d 0x1856265876f119a 0x1bc419d85a30db5 0x1f4499852e8b47) (w 0x1c54051813508a6 0x168c40b887b10ba 0x16741188931128a 0x7ec0f182cb06a2))))))) (q (q (q (q (q (q (w 0xcec37e821080fb 0x4ac0f1887d13de 0x7fc4f780811042 0x1c2c410813b03c6) (w 0x27bc410887d0256 0x302040c1e30676 0x8c603d80a304de 0x8c4137c87b0011)) (q (w 0x8c603d81e30422 0x1c143a983cf0ee9 0x28f453083a28b47 0x3bc1b6895f0dfe) (w 0x8dc19d83510a9e 0xf0c530874081df 0xcec4af87750e92 0x3b42d180ef0e22))) (q (q (w 0x29440b800911a2 0x83c0ab814b00f6 0x1f416580810462 0xd441b685cf03f6) (w 0x1f4040807b04de 0x1ec06540ed8596 0xd4404080ed0197 0x1f603e81fb0596)) (q (w 0x2060ff8817115d 0x3b619d88df0db5 0x174c32687ef1415 0x3b42a786db0a2a) (w 0x8dc40b86f10676 0x78c49882150296 0x624119800881db 0x217438a813508a6)))) (q (q (q (w 0x56c04080ed10f6 0x1f43ab8931042a 0x1b840f182cb03f6 0x3b62dc878c80fb) (w 0x2122077c14303b5 0xe3403e41438f3e 0x7ee4f78a8880fb 0x1d1405b846714a5)) (q (w 0xd3c38a42318012 0x13ac1184233827a 0x1cf431687448463 0x2dc11880db0e1a) (w 0xdb411987490012 0x3640fd80990126 0x8540ad88328463 0x78c06c81fb0462))) (q (q (w 0x197c347827283f7 0x8c63a2866b0996 0x1d3c507814b1359 0x156c03d85c50146) (w 0x13ac118849d13de 0x28e052833b06a2 0xfe41e1811b12f9 0x141419d86ff0e7a)) (q (w 0x127441342318a7a 0x29405182310467 0x14f4377850906da 0xd4406685050a72) (w 0x1d3c3fc870e8147 0x13ac1e942318e8a 0x110c118849f10fe 0x1a3c33b86d1124e))))) (q (q (q (q (w 0x52c15b84790d22 0x28c3ab821504c6 0x1bbc0f1850903f6 0x141428385390a7a) (w 0x32c06040a3819a 0x29cc44c83e300f6 0x1d2443b874b1346 0x156c2e287528183)) (q (w 0x20b2065c49d14c2 0x21dc3a580c1129a 0x1572060c0cb0e92 0x30443b80cb8746) (w 0x1bbc05180c10466 0x14e4066836d06a2 0x2202051c38d0a7a 0xb6446240c18272))) (q (q (w 0x16e438d872507f2 0x157c2ad83890b8a 0x1c7406d849d0e3e 0x14f405187210e46) (w 0x1f428285070a72 0x18da03ec0cd0676 0x213c35240a38efe 0x47450c41fb8312)) (q (w 0x73c0ac817c8463 0x9be18088468467 0x6220a1c14310a9 0x205c4f9891b1102) (w 0xb2e0bd817f0366 0xb661018a7f102d 0x1da180ca4f0b0d 0x1df413740778782)))) (q (q (q (w 0x19f43b387ef0d46 0x194c3418a6c84df 0x19ac0098a1e869f 0x1d8c3b3835b08be) (w 0xb3431d86390f3e 0x4e19d8451056e 0x50e1e1811b0285 0x116c1f789ed0cf9)) (q (w 0x164c16b84a31282 0xa0a1e9c5b90c8a 0x94e101825305b2 0x14f447b87d71209) (w 0xbf400580908507 0x1f9442382cf10aa 0x19f434287670c82 0x18cc22f80a7015a))) (q (q (w 0xcec22882b70fb6 0x239a005c29f0a7a 0x2152048c8fb098a 0x1e9441142d98f42) (w 0x4f416542fd949a 0x14842b286f08597 0x152c37686af0d16 0x8040ee82b708a2)) (q (w 0x1fbc35786ec87c7 0xa7c15b835b0c9a 0x214233c53d0676 0xcec2e483e30a0b) (w 0xcec1f145098a7a 0x156c24f85050a7a 0xf8e37585cf0a12 0x22cc22d83cb04dd)))))) (q (q (q (q (q (w 0x114415b86ed094a 0x80c100823703ba 0x154c29e842f0676 0x129437641dd853e) (w 0x194c341845108b6 0xcec0ee808506b6 0x13ac378829f0a7a 0x9be29e89aa83bb)) (q (w 0xf8c37581dd0dc5 0xea20eec5cf00fa 0x129443c43e38f2e 0x114415b85058642) (w 0x14f4284c6ed0dd2 0x127c37586f1053e 0xd440ee83a30abe 0x11320eec5cf06da))) (q (q (w 0x2c37141a98352 0x7760ee812b00fa 0x110a0b8c53d02e1 0x1baa226c66b1012) (w 0x127c51741dd83ba 0x2a0c30983cc8b47 0x1e7c41c86d110aa 0x1abc34586910d1e)) (q (w 0x154c19d82690996 0x94a1e6c087056e 0xf3437983d3087a 0x1b6c3c080db0dda) (w 0xa0c100825b0a4e 0xa7c29e833b010a 0xadc22885c50aa6 0x175c34a84b484a7)))) (q (q (q (w 0x29c00682e109d2 0x19ac1d482cf059a 0x1d9c3f7863f1506 0x9bc32686530322) (w 0x2c095825306b6 0xa7c29e85790676 0x173c15b84510aa6 0x374009400b80fa)) (q (w 0x119c51282fd0642 0xcec37486f30dda 0x168c15b829f0a7a 0x1b8c00583a313ca) (w 0x173c03e836d06a2 0x131a005c6eb03ba 0x11b40d082f309d6 0x127448e820308de))) (q (q (w 0x8c50a4013827a 0x1dba06ec46f08da 0x9cc134868f0da2 0x1bcc2a986ed0996) (w 0x113c27586e30de2 0x1274530801301ba 0xe8c2e28351027a 0x2c24e855f0ab6)) (q (w 0x173c03e836d06a2 0x80c0f285f28017 0x12ac516401383fe 0x1b841c6800a80fb) (w 0xf541f082dc8017 0x68647e83548323 0x6843f285151159 0x776252853906aa))))) (q (q (q (q (w 0x94e29e87b306a9 0x682141c4e10b6d 0x1e7c4f341a1853e 0xcec33586330cb6) (w 0x114414f838d0a82 0xd6c0f9845e85fb 0x15043cf87630a42 0xf362e486ec83e7)) (q (w 0xd6a0b3c1670de5 0x59c0fb81ef08b2 0x18dc35d86c10f5a 0x150419d86f30aca) (w 0x7be0058167848e 0x2c2e081670799 0x1a04325845a82cf 0x1d4425286370d82))) (q (q (w 0x59c286850f0a96 0x91c2e485c10a82 0x132c4c941678016 0xf3600587530676) (w 0x1d3a1e9c2b70d5d 0x17040b385c9079a 0x1f444641678b9e 0x9ac13284070ed6)) (q (w 0x19ac2268a530cb6 0x59c37543cd8aca 0xb43054167871a 0xb3c18b84e90c12) (w 0x22342c38353059a 0x1e7c15b82470a82 0x197c31f865b0ed6 0xf321eac33b0cd6)))) (q (q (q (w 0x15943768a530806 0x150419d80a5079b 0x22321f0c6f30016 0xa64251835b10ae) (w 0x10f62a0846f08da 0x2c2a0833b0799 0x113c290868a879b 0x68c017846d08f6)) (q (w 0x1504042807503e2 0x9cc13185a08347 0x10f4295844f0426 0x6e408481390346) (w 0xadc529840b0dba 0xcec37686db0996 0x22e42a58205093a 0x1e5433441a38aca))) (q (q (w 0xf340d1800a8373 0x111c222843f0de6 0x12742e485c10abe 0x7c6414800a8347) (w 0x17040b383e10346 0xe3437885cf0b92 0x68e286884a82cf 0xfe44a388370eb9)) (q (w 0x1d42ef43cd8782 0x4544a380310d82 0x91c2a0833b0516 0x18ec43a40318782) (w 0x10f62d0893487c3 0xf3221fc1670dd1 0xc612385410062 0x22ca1e6c12b136d)))))))) (q (q (q (q (q (q (q (w 0x1bcc2df86ed094a 0x91c19d82050062 0x2c414800b0782 0xc428683008063) (w 0x91c21f83c10dd6 0x173c00585410676 0xc061f184408063 0x1d21f1c33b12f1)) (q (w 0xd6c1bb86c9132a 0x1e7c3b387ef0cea 0x21d431d86390c7e 0xcec14f8321056e) (w 0x2a03ac4510a82 0x1bc221fc72d0432 0xb423c40318062 0x18fc3478515059e))) (q (q (w 0x1974054865f07aa 0xb32016c2b70676 0x102418b83710ed2 0xd4c01685d905aa) (w 0xadc19d83cb0772 0xe8a016c08f0112 0x2a62af836d06a2 0x59c2e78031093a)) (q (w 0x59e02186208063 0x772018c38d0061 0x14544d341dd853e 0x294c15b844106a7) (w 0x22c21eac4cb07f2 0x273a204c9470ef2 0x1bb2222c5cf0062 0x11142a786eb03de)))) (q (q (q (w 0x7be01885cf13a2 0x1e7435d80a514d5 0x149c2b184c90c6e 0x23742da86ed0dd6) (w 0x111e4e8841b04fe 0x1bb436e802d03b9 0x2744375800b0676 0x173c0058247088e)) (q (w 0x1b142bd402d8062 0x194c3f2851d0d06 0xd6c0b8826f0c9a 0x1bac0ee84a5053e) (w 0x150419d802d0dda 0x173c005824713a2 0x11140f7854f0062 0x1422016c6f103e2))) (q (q (w 0x11140058541053e 0xc42e789d10dd6 0x1d43a74171805a 0x27443a4854f088a) (w 0xb43a0800b040a 0x10fc0b880310b9e 0xf3c36d402d82e2 0xb61c6802c8063)) (q (w 0xb3a03ac8cd1301 0x153c0784171801a 0xb42e286e881e3 0xcec1ea41dd8b9e) (w 0x170c0ee854b0dda 0xf520eec5cf005a 0x77437941ef8a96 0x7762e7802d0b72))))) (q (q (q (q (w 0xdc20f8c0db0dd9 0x132c15b880b06a6 0x1d8c12942cf8a96 0xbf432d85630f3e) (w 0xa7c2a7833b0cd6 0x158c12942fd88a2 0x7ce3cf876303e6 0xf7c3c384cf147d)) (q (w 0x114417e81f30d16 0xadc2a7833b053e 0x27443754253811e 0x7c40b0825305fb) (w 0x21d4274878684a7 0x9bc0f9863b0d16 0x94c17e829f08a2 0xcec2a782b703e2))) (q (q (w 0x2c01685cf03ba 0x77612a8596805b 0x7c6277886b0871 0xb600582190059) (w 0x1ddc1ba80a50b09 0x7ce2a587670fde 0x247a129c2d90865 0x1a3c0b2426f8646)) (q (w 0x196c32f87630c7e 0x187c411853d08a2 0xcec389871b0e3a 0xf5438f4165856e) (w 0x187c0c042d98e36 0x152c16c41818e3a 0x6ee0dd821685b3 0x1f0a139c54f04e5)))) (q (q (q (w 0x124c3a642fd89a6 0x19c421943538e8e 0x130427b89fe86b7 0xec43c285c307ab) (w 0x8840b281810e4a 0x170c2bc855b08fa 0x9e45384165885e 0x59411088aa8303)) (q (w 0x9e6520871a82cb 0x170c4cb81650442 0x88438b41658dbe 0x26da0b2c1650e42) (w 0x128c52b443f91ea 0x11e023885e888b 0x1e12223c76514ad 0x197c1d8869f088a))) (q (q (w 0xc8424b837112f6 0x13d2222c54f056e 0x277438c86990fde 0x270c38384c904fe) (w 0x11141f783fb142e 0x125c2bc82b70a9e 0x1c7c19d83210e4a 0x59451d871304f2)) (q (w 0xcec21782d8888b 0x111413c871f092e 0x5960b28a3b0e26 0x193a13cc4cd1485) (w 0x124c47442d983c6 0x113629885e6888b 0xea2164c4270591 0x14c424a43a98a9e)))))) (q (q (q (q (q (w 0x119e2a487f688b3 0x1dba144c47f0511 0x14ec429447b8a92 0x12d62a4859e892b) (w 0x1182263c53d14a9 0x21a40fd44618a6e 0x134e29d89de83f7 0xf52270c5371145)) (q (w 0x14e44fe43d589f6 0x13d62a788ea89d3 0x124227bc5531211 0x78c53a44918a8a) (w 0xf8e1c583e289f7 0x2992284c5471215 0x1224529450f8a92 0x14861c8897a8a3b))) (q (q (w 0x10fa167c489059d 0x15fc510443f88fe 0x15fe12d87c68af7 0x11a4445800311dd) (w 0x149c2cc852d06d2 0x27410183e903fe 0x1714467458584b6 0xea624183a88b2f)) (q (w 0x12422cfc29f148d 0xe440f744918732 0x8a629b822883df 0x253413b84c311cd) (w 0x16e449789a50b2a 0x5960b286f303c6 0x1b7a2cac33b1279 0x25fa0b2c1651032)))) (q (q (q (w 0x16861a8836d0746 0x1ba4376848f03dd 0x1b7c52085a10676 0x17142ad416582ca) (w 0x6e605b81b883df 0xb2054c1ef0151 0x1bb2054c0a908fa 0x2a40b241ef8912)) (q (w 0x59602486e88153 0x2a22d0c21d0e4d 0x422054c6ef071a 0xe9a084c795124a) (w 0xbd43d843a78836 0x106e08d86da85eb 0xa0e21482810505 0x168e0e281c30c2d))) (q (q (w 0x84a009c8170025 0x1234066452b8a56 0x1baa054c0a90b9f 0x12dc0c444818902) (w 0x2a1c21c44b7902e 0x2541a487d28bbf 0x17ce010836a8bcf 0x18262b786430ee5)) (q (w 0x34c07d8a2900d5 0x434182807080d7 0x6d40c440fb80ce 0x15c091806a836b) (w 0xd04222886680d7 0x25da15cc3750572 0x772222c9270816 0xa9c16e41dd87d2))))) (q (q (q (q (w 0xf5c1f282dc8c17 0xf9610d86e287af 0x432309c52d0421 0x19407d8105075a) (w 0xe601c806281f7 0xc14260819b0a05 0x52c0528a0480c7 0x182a082c2110426)) (q (w 0x4364b8878b0ae2 0x204a182c59b0f29 0x18e26d89ff00c6 0x3042c084ff0311) (w 0x126c25c85230ae6 0x86e10d86e08183 0x9dc16e84110d11 0x1bcc37189570c12))) (q (q (w 0x17c210dc21b07ba 0xebc06a8005012e 0x255c1d382dd068e 0x166c25b81871206) (w 0xf9206ac6f307ba 0x1b8437987b700c6 0xe4162406387ba 0x39c09381bd0622)) (q (w 0xb5c20c83a70b6a 0x12dc26f832705b6 0x12dc0e786f30b36 0x18c481859b06da) (w 0x304086403987ba 0x3c428d827280c7 0x39e03d80a08183 0x12da086c7630799)))) (q (q (q (w 0x12fc00b41278b36 0x10d41f587a6802f 0x622162c3930a8e 0x145c0f9431183a2) (w 0x145c16741f3918a 0x13241d442cf8a3a 0x133415e8786874f 0x146c53c8372875b)) (q (w 0x3c21d7c0f1056e 0x74407d43cd8ec2 0x181425a886681f7 0x11041d785170682) (w 0xebe3bb87ef0ece 0xf3215cc2b30571 0x14221e6c7670eee 0x29c53343e5814a))) (q (q (w 0x18440d784d8814f 0xc7a1f5c3a907be 0x1342f580010686 0x13dc16682d1001e) (w 0x81453d431f856e 0xce41f286588833 0x114c29988970bea 0x1b8c2b787b50dd6)) (q (w 0x29dc40b43e58832 0xf9225bc1e304b2 0x1ed416c84b70e2a 0xf9620c86e303c6) (w 0xadc1d783c70589 0x4a162c3930a8e 0x85c3f1815b0f96 0x2bc542401385b2))))))) (q (q (q (q (q (q (w 0x4c05284450dba 0x4e3bb876705b2 0x161436d81610589 0xf9437984190f6a) (w 0x59a162c2230dc2 0x126c53e82cb0532 0x142c29986eb027a 0x151c16286a90aae)) (q (w 0x1ed411186e10726 0xe4c16741678dda 0x1b841f286f302ce 0x2bc3e541678446) (w 0x9fc32482d90faa 0xfe41fd86f30dba 0x1b8c3da857902ce 0x161432440af8832))) (q (q (w 0x2be057811b0db6 0x59e354877703e5 0x2ba0f9c4870dd9 0x145c07840af891a) (w 0x1ddc3b389270816 0xb2e1a38420858b 0x151c1ca87d90751 0x2bc37443478a66)) (q (w 0x171c01c821a815f 0x171c01c80d48437 0xc1400940398436 0x1aa416286dd0c92) (w 0x171c1ee85470aae 0x1bac1ca85330dc6 0x87c05787b50072 0x27fc26483468027)))) (q (q (q (w 0x1b8c37985bd0c12 0x87c05783dd0dd6 0x1bb426583468073 0x123400980390dd6) (w 0xf74031896c8027 0x151c0b385568073 0xe62e3803880c7 0xb3c20581b90db9)) (q (w 0x96425b80090de6 0x27bc16c8715012e 0x1b841ca821f0dc6 0x88c05780390dda) (w 0xdca009c0130f6a 0x61c09340398572 0x121422389b6815f 0x59e1fc82ce81ab))) (q (q (w 0x61e1c886f30dda 0x138a0dcc0130ddd 0xa7c483421b861a 0x27c49542598926) (w 0x67c1ea84c48573 0x217447388fb08ca 0x16920cfc55b129a 0x85c1c0826307de)) (q (w 0x1561748054858b 0x10f2174c3c90451 0x5462a6827102a2 0x1d52138c7630ea9) (w 0xc0c16e4305853e 0x2fe00180be861b 0xd1e2c485070b19 0x28da165c3d90595))))) (q (q (q (q (w 0xe5c1ae43938912 0xc1445b80f0875f 0x221a1e3c33b071a 0xf4a0a2c145123a) (w 0x91c08a43d58512 0x15a42b3807c87bb 0xfec27a866e87cb 0xe440b34419932a)) (q (w 0x22f4353837282cf 0xbac21b44218ece 0x107416e42eb85ae 0x225221ec423086f) (w 0x111615b83210722 0x1fb2223c11707f6 0xad4166446585c6 0x121e044879a859b))) (q (q (w 0x22404782bb0ba9 0x11ec02f88bc896f 0xd6202fc7770996 0x9641ad44b98ff6) (w 0x10ca1adc3210782 0x12ac3af44c19226 0xed448744c58536 0x159405184f089b3)) (q (w 0x28e252847f0996 0x161a25cc5350971 0xe5c1ad43b98772 0xb1e163845a86b7) (w 0x1f0a1e5c3cb0989 0xe741b3445b930e 0x137e0f1852e898b 0x2942271c3a112d5)))) (q (q (q (w 0x9641f044f18a72 0x103c01f42598642 0xd544128392807f 0x5d21f0c33b071a) (w 0x141c0d0440f82b6 0x185a0d0c5170a2a 0x6a6120824f0352 0xcfa120c1a10b05)) (q (w 0x64c1b3424f8576 0x147c431419385e2 0x14e42f181f90a32 0x13d628a858685e3) (w 0x13de05483c10ea5 0x1e7c3b181b106a9 0x942f941b18a7a 0x1cc184806889ff))) (q (q (w 0x126425d846a8613 0xfdc18a889488d7 0x141e28c86368977 0xd1401280210989) (w 0xf9c1ec82dc8043 0x1ec03f80e2804b 0x35e1d580d687b3 0x8be072822f01d5)) (q (w 0xc9e19385c90891 0x1794361850703f1 0x14ec4db86870d06 0x25c1b241f9894a) (w 0xfe445443ab8692 0x13160d084f087cf 0x1aba18bc31709dd 0xc05044f18512)))))) (q (q (q (q (q (w 0x28605d839a8007 0x1fbc34082c70f0d 0xb1e22886bb0d82 0x17840d0816b1221) (w 0x14dc19084970782 0x14e42ca416b894a 0x207421941a18782 0x34606880e28737)) (q (w 0xb0a24bc9390eb5 0xde2283c96113b6 0xc0e18383030ee2 0x23e21bcc2691195) (w 0x142626587ef0eee 0x12e228cc61d0099 0x8341c344b98ffe 0xb5c216420d8a5a))) (q (q (w 0x136c21181aa885b 0x136e14d88828357 0x14761fe83150865 0x147e0f580b50429) (w 0x13542208a5910cd 0x9c434d452f87f2 0x14dc2418647094a 0x14d62e5867884e3)) (q (w 0x27244e0807b0011 0xe00380028ae3 0x143e4c089370a1d 0x25022b9c5311491) (w 0x16a410b45818aea 0x28040df88128b07 0x236a0dfc56f0b66 0xd141ce89b90ae2)))) (q (q (q (w 0xffe18a83fe8b13 0x16363b1876b0d95 0x1e7c14f84a50bd9 0x233435745958ec6) (w 0x13e423945a59306 0x126c00c802302fe 0x6d227cc13b13de 0x5d40cdc22d0336)) (q (w 0x16a608d8a06836b 0xa8c1a087890a5d 0x1fc422f80f106e6 0x1b3c3b1880702e6) (w 0x14dc1fc85490d9a 0x120c4a582b708a2 0x14bc151817088bf 0xdcc3f8802f0682))) (q (q (w 0x120c1ef80f10752 0x1d8c1fc82b708be 0x5cc31e88070d9a 0xbe1c484510d9e) (w 0x29e2078c53709b1 0x1d9c1b983710a36 0xd2c42241718fde 0x117e3da86ee82e7)) (q (w 0x78c43e85771289 0x1b9405486e689b3 0x1ccc05487388a5f 0x16f60f481988b6b) (w 0x119422682e11425 0x1acc32086ab0ed6 0xb8629885430aae 0x28202ac19500a9))))) (q (q (q (q (w 0x27c0a240a1882e 0x65629d8a5a828b 0xc0a01fc34b007d 0x153c1d643038846) (w 0xc1629e83048697 0x28320cfc5b9033d 0xe5c12c43ad8a7a 0x108e1cb84da84b3)) (q (w 0xf1a084c1210211 0xbcc17543c78a7a 0x6861c581a085d7 0x6c2159c2b30975) (w 0xe5c0b541b1853e 0x11362a4850882d7 0xb1a180c54f0601 0xe4420c42c78906))) (q (q (w 0x90629e82408833 0xa1218fc54f063d 0x34c16e428584ee 0x136e0c189288977) (w 0xe962b383a50b0d 0x287a284c31b14bd 0x1e7c1aa80150432 0x291449e897d0ce2)) (q (w 0x561e0838b0676 0x13820c6c18d08b9 0x12644e643558aca 0xcce199890c89c3) (w 0x149416b89d31375 0x14a6294846e85af 0x150e3cf876311ad 0x238a129c32104a5)))) (q (q (q (w 0x2b62a982bf015a 0x9ca15fc4db1349 0x1efc3f845c784f2 0x269218ec4a5063a) (w 0x75c18845e1925a 0x45c200882a83af 0x524182431184da 0x92c17441498482)) (q (w 0x145c40d42418236 0x2574338850885d3 0xc5415a880c8bc7 0xfc41a087a6856b) (w 0x141629b85048bcb 0x25a22f5c2631339 0xe5406145ed823a 0x57a2f8c26d0816))) (q (q (w 0xb6c2c0415f806e 0xd961c483648b03 0x80a2efc4cb0bbd 0x1cd22f9c91b13e2) (w 0xe542ab45f58786 0x98437046118a8e 0x18761e0835884c3 0x25604d80950011)) (q (w 0x6820cec5650339 0x78451c41a187f2 0xdc01a821683c3 0xeac27f80088c3f) (w 0xf041e486f88757 0x18b642683728c43 0x131625284930989 0xac41f7833906fd)))))))))) (q (q (q (q (w 0xf0412c835b098a 0xd6e1f488da84b3 0x14dc3b1876b0f1d 0x35c0714633894a) (w 0x14e429b873081af 0xcec1c5861c8c6f 0x18fe05486f10a72 0x19061a2839d06c5)) (q (w 0xe6e1da85670735 0xfe420482930029 0x561e085390aa6 0xa4e252829f0b19) (w 0x1b8212cc39704b1 0x7fc37044098cce 0x16362b2831083ff 0xf04336823709d1))) (q (q (w 0x6fe2dc81be8c87 0x1ab404f84ff1421 0x39402b833689ff 0x13444f040e58976) (w 0x118411b8870866f 0x14f43b182930b2a 0x3fa149c493053e 0x10d207fc3f1076e)) (q (w 0x1de435b43b78b4e 0x219225dca5d08c3 0x10fa2cac45108fe 0x7160e284a9025e) (w 0x10fe05488bf0de1 0x1b82208c4110b01 0x15a40f044a98cc2 0x27604e86e083c3)))) (q (q (q (w 0x137626e89d70b61 0x16322c0c3b50bc9 0x1074283458d8a92 0x79c370450785b6) (w 0x159c1da884a83cf 0x42c0cd80688b4f 0x42e3cf842280d3 0x1b82211c87b0dc1)) (q (w 0x4d4370425784ae 0x7f60fe86e0826b 0x1b82100c2010dc1 0x80c37041418282) (w 0x17963ac86e08407 0x1b8204cc0990dc1 0x25c37040938126 0x27e04f86e0812f))) (q (q (w 0x1b8209dc13b0dc1 0x79437041e383c6 0x94612886e083cb 0x1b8209ec13d0dc1) (w 0x1f84370425b84b6 0x19263e886e08c8b 0x1b82325c85d0dc1 0x21a4370464f907e)) (q (w 0x197641086e08cab 0x1b82330c9170dc1 0x22bc370466390fa 0x19a640b86e08ccf) (w 0x1b82343c9450dc1 0x6899262 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,216055242866692),(1,98966516703367),(5,761165517469425716),(9,139102516093015),(10,38388006895679902000275484),(11,42041724014258893791073901641265717390),(14,116561924366473),(16,1121514519010779269),(18,121510330744989),(22,761165517536550997),(23,115762653687054612355096663),(24,85770296336469),(28,59157582688701210367923951931446444036),(30,972895731106242695),(31,1013430327178879111),(35,99136086609457797749088263),(36,1843241),(42,1207024624592855044),(46,72845344589573134576918664),(47,68625107374388231244060619942556000326),(49,3711995430812520371103743320195159),(52,4503162921708420250694875018789000),(53,557121078272726585324201902213),(55,314474553190503138225203937360),(58,1616862092798443582),(59,4686035998007800537143),(60,104465887043719),(62,37783101318059662709833774),(64,7047471485557815869588),(65,968373436358566035),(72,77078356174462170833584300),(73,86321663205428),(74,117108525670534),(75,117107988783156),(76,86321663090740),(78,117108525670452),(79,117107988668468),(80,1013428127954034847),(81,4686036006804832878640),(83,1787976884513071108),(84,16979255381),(86,257521150100958470817928495111),(87,9445872508950931792053),(89,61147003104704681136616215439278194764),(95,819742003734659205),(96,108211478923908868393861207),(97,38388007003775639510253630),(101,1153058408838643924),(102,66527433515093),(103,2576175540340474259280834415018016),(104,56826413324834500674486412),(106,35063018219429194887405604),(107,4482878044082744748514611005898892),(109,139104932995241),(110,8560320698774942154901),(114,39881302521181483182598833949612605573),(115,810733704968315012),(118,1148557009912299708),(119,314474553264177512983009214495),(120,14020088505353087230043),(121,824246153117843588),(122,116558702747783),(124,67405731727066671241920652),(125,345766932328836146454681658844254324269192),(127,292183169080179185646930468886),(130,57430728741722128812539991),(132,67102135271649454511538321),(133,15385107028362559897677),(134,15385327715191540777061),(138,572010483016966175),(147,9445872508950931742894),(152,59156568563266547544185103954687098884),(154,95119098552372),(157,92919806599220),(158,125905424130100),(160,95118292983860),(161,34155881083313711586361373),(162,1044961021927006341),(164,37782916828106975731187797),(168,38387896273771601821360175),(170,17531416839961858464342022),(175,100067236438153),(178,786473),(179,69826572460119),(181,4612194980717128228905),(182,3547423),(183,100615985488004),(184,68627358603005040340807655671644733480),(185,1139534965237276850),(192,140200551743647),(195,139654083649623),(198,881448370804924729788666880045),(200,123709890871453),(201,8597155632980245651604),(202,1711436585125765173),(203,126034501461787381667758092),(204,105015844151461),(205,12819341489),(206,314474553264303625318252920892),(207,1148557009911996597),(208,38388006895679902000087060),(209,2535595865248236584062326535585824),(211,972895731307430022),(212,4561022405703231608063906751659594192173637661),(213,1148557009375387855),(214,13208400238713250504751),(216,126034354072506568855429156),(218,7047507509406495703176),(220,139104865656919),(221,1076464776828543126),(223,1148557009912316124),(226,4280153592338426798125),(235,132503634845841),(237,1720444885033213983),(238,9445872513898264248477),(240,8458074325400159676511986035105811),(241,12282388532),(242,12550823988),(243,12013690932),(247,1966185),(248,2292184664666116030829683314130976),(249,16107118697),(252,37783101282014371338551316),(253,9408654724793481027741),(254,103366039732276),(255,103366039601204),(256,97867541938228),(257,103365100077108),(261,240186967199489082207850774559),(262,8191322751510859112615),(269,131957435981998),(276,309519165702428384635591819296),(277,130870721258093759498174490),(279,623988277361513036796581281932),(280,1585320401323098129),(281,8892375574860163776647),(286,1711436585663037499),(288,4612194980717128253469),(292,14020088513050675388461),(295,3136320334185749864452),(296,103916399468596),(297,279804977834532950761930399826),(298,139100905914525),(299,103915459944500),(300,65289926922153753148399701),(301,139100905775156),(303,11806425148020893155345),(304,1148555904158957620),(311,99135754568064470842941457),(312,563012082606833681),(313,1612349146718290007),(315,140200551833772),(316,4169464109700120789036),(321,1148555357825917087),(322,9445881516150320717996),(324,1616862093603905637),(325,4686035998007800537158),(329,126037194979191856927801429),(342,63475357754257671850197139),(345,3579064714900919287830),(346,31435650392710207727239200),(348,1031441424804364421),(351,76169337249750594469822620),(352,8191327264457945768071),(354,945851479941213921694813511790),(355,115154538272372861508034641),(356,9408979020803177095327),(357,1148538315798208669),(358,12101532535098593370180),(359,572019281391976535),(361,257520848017082022251299340296),(362,224306412503116),(363,1130525566757953741),(364,959367338091946117),(368,38388007003775639107510342),(370,8276134276314787336632057165553712),(372,15385147571205036466236),(373,76775681921120307311411374),(376,309512818362206001125912772628),(378,9445881522749269713084),(382,314470926228473254314601037868),(383,1085493417432424617),(384,33249297417086528878469202),(385,9445881502405955821775),(386,1603340847951945813),(388,7637744768020833730696),(389,972895731106570390),(390,119860794851527),(392,38387896309796549945917471),(395,13577312605488510992463),(398,37783101295547713229266992),(399,59489890207579535273268610724471832592),(402,1657386792662138897),(403,75264524615086170844102863),(409,72846082454832482526281868),(411,2576145823432560149684795973550112),(415,3136320334185749331972),(419,1711436585126035516),(421,13208377720715315175503),(422,314472436869243447634991497248),(423,12581201933008072376356),(425,1117024664285020265),(426,14020097521898996146268),(427,12544200349672429617172),(429,9335174015816043831444),(430,2352999702199755993894608833871892),(434,990909030103941209),(439,626455393059973521956687487112),(441,12617996333166656798742),(444,1720444884832075831),(445,631424684560172537717699567797),(448,8191327264456335212694),(449,2353039321721917269672125079879748),(455,886420382019134353461530378303),(457,12101573067495709474884),(461,309520072249205631669158674492),(466,14020088509750731038780),(467,196828621217879),(468,196819964174423),(469,8117540287061851152518),(470,13134550210374361849892),(471,287231408959917638049996210196),(475,314470019017617731374748778528),(476,114852565098911131306205244),(483,3984965149814155829333),(485,940937193163764750515660562509),(486,15237582613719718486078),(488,29017651170518961356374044),(489,1612358493171130455),(490,572025879736918103),(491,139103053717710),(492,6936696433976968110220),(493,139103053660317),(494,572025878662783007),(495,196819360079910),(496,35063018147363904603947076),(497,3726679203736405598293),(498,4612240023311276949550),(499,2576175539736011340464121482543136),(501,886403153424175723203942531148),(502,623989487689483388551901184148),(506,106389051204313617334009887),(511,12986944725439192760351),(516,59157542297190888481433202407789592628),(518,38084705520614419095715870),(519,6752301057431852613767),(520,1153061708447359195),(521,68010194893611054185111712),(524,3837359664329566502943),(525,10469777441),(528,8377269068686498840683173393252374),(529,103366375022644),(533,10603995169),(534,1144037465621373086),(539,1148540514956067020),(542,140202699579596),(543,12544308435513730375700),(544,1540284405183602770),(545,1720444884832100414),(546,4169401061505098842134),(547,508960090045538326),(549,9445881514501254660255),(550,15237582624166152552510),(556,13872514559911377379416),(557,7261394826112339732835465209167916),(559,2031784),(560,14130777986341253455932),(562,12101532537847909294150),(563,4686036006804832895024),(565,9187564042126802657476),(568,53199193144132843315757192),(573,1720444885033427006),(576,15301812329),(579,1787975784867209222),(584,563016481458921557),(586,14020088513050473570349),(587,314474553264204520835401515040),(596,103366039478324),(601,13429734148748914294833),(602,1720444884831969359),(603,1787975786075430933),(604,309521583664725558138837106708),(605,4686036006804833157180),(608,240188780772721990180415242260),(610,37783101282031965873807442),(611,12544348975607361241173),(617,1711436585126035509),(620,100617461874836),(621,138551150108828),(622,77380661420846272885686447),(623,1126024165750923445),(624,1121528813736173783),(625,140204444491989),(626,4685981957011764920358),(628,126035128817741066922393660),(629,136905372737705),(632,572025879736918086),(634,14020088509750999482428),(635,9371513496330056687701),(636,72846599206873573071593605),(637,77380661434346622716108958),(639,990910679572979845),(642,2535581006341135292624877187022916),(643,140202431152343),(644,12986944725439595782176),(647,945894395627069980082441093214),(649,12617996333166656643094),(652,1475820599486753849348),(654,12987079838376689074255),(655,118209782268051),(656,4169401061505434837074),(660,70126147137343280272146580),(661,124807321936022),(663,16980295892),(666,76776087826070365852590293),(673,126034354072504369630445588),(688,1121528813467664553),(696,9187478466036428349572),(697,14020097521899533074492),(699,1148518522240204950),(701,56494725401866776411305040066793078790),(702,69291181921210593498186680938554630212),(703,139100368904339),(704,309520676712101926535529283616),(705,9482774994399517786262),(706,139102516584605),(708,1121518367771648213),(709,1720444885033271351),(710,4686035998008136106015),(714,4612194980716792545333),(715,139104932864213),(717,9445872508950931742893),(719,454914145738465321),(720,123157516910633),(721,224857711657009),(722,4685981957011764985887),(723,309520072249205631669158510624),(724,37783433390982036238041117),(725,8043753310768959438996),(730,1139547059529613432),(734,860288146155643045),(739,7261382443991863784905849096847404),(742,213856219611140),(743,8120885333),(744,1783478785128718412),(745,102763306749625409193877524),(746,218254266122244),(747,222652312633348),(748,224851335888900),(749,147890354372684),(750,126035128795223068785541180),(751,2576145825548291041500835164323872),(752,1076464776828567720),(753,37782658542157599110438944),(754,846769649215381556),(755,1139529467276009619),(757,14094172729670302941271),(758,1585320401457315857),(759,38388007003775639376035900),(760,4686036011203080937503),(761,70126147123832480853303460),(762,9298113844446847803421),(763,4686036006804832878630),(764,3547421),(765,34155881083315910609518624),(766,3350817),(767,3252517),(770,3252519),(772,1153061709319733421),(773,1031444175731146949),(774,38387564160297588515799072),(775,38387564133289736123236374),(776,1693419988130267223),(777,116011228913830),(778,314474553264290112318736941094),(779,224854020571180),(780,222657145061452),(782,841837009926003066741801500692),(783,104465886683271),(784,954848891298914397),(785,1031424932129906845),(786,14020088509750529646652),(787,3252537),(789,126035018123768025208995866),(790,240188780772721991279255486486),(793,126035128889807458127020068),(794,3547457),(795,125358553669749),(798,3449161),(799,1531277205459083284),(800,1121517267924459716),(801,8458212976799737115086905150185540),(802,1139511321575981108),(803,1657393389933207569),(804,9445872513898733871156),(805,103366375276596),(807,1139511321575858228),(808,824258248953725061),(810,103915527053364),(812,7785350250756039655556),(814,100616321007668),(816,103363288014900),(817,97868145918004),(818,99136086640987944151187464),(819,9298019298545446846516),(820,139100905914420),(821,1540279456911474710),(822,8458230324885248585012813404741700),(827,3514721),(828,140754200223957),(831,1032474637598514425730978979908),(832,3449189),(833,3481957),(835,1144014920733589556),(836,100617059221556),(838,14093884494344469831742),(839,3481959),(841,10846928735012546469897),(843,7674638256168252850309),(847,3481969),(848,1139540462862303411),(855,1612358493171130438),(856,933444573054567718107344601165),(858,77076068480927015890034836),(859,14020097521898996146236),(860,14020088509750529458235),(862,9445881522747390484639),(863,1148557009375445182),(906,1031427681043259561),(919,117661972242521),(941,14093884498194169839678),(943,7708157486397560813708492415868996),(945,3416421),(947,3383639),(949,3416445),(950,2535588435190149223542019976560672),(954,4280059004100794302484),(955,3383679),(957,38388006981251043833643039),(958,12617964806318856790047),(960,139104932864216),(961,1148557009912430812),(968,3137889),(969,14130642861308324216864),(970,105015642783903),(972,1148518521434792086),(974,1148518522240098454),(975,3416405),(977,801728154913718326),(979,2393564522011669832017055712854048),(980,15827743316089871400992),(981,14130642861308592652320),(982,3449173),(983,9187491976835109216406),(988,1720444884563640379),(989,314470926191642827008533577776),(990,3023207),(992,15200554017583478210592),(993,3320765255823988736044),(994,968374537145360519),(995,103366241001619),(996,117110606307475),(998,7261830582517546871675697781604358),(999,15348127969073642995744),(1006,240188176162224716727684694036),(1007,131956697145449),(1010,3514709),(1011,140204713124072),(1012,138544975421525),(1013,3449209),(1015,3383655),(1017,8191322751510859006111),(1018,222109872152620),(1021,37783396443447944108728380),(1022,117110136283270),(1023,103065538353158300222816316),(1024,72845418376549429549342860),(1025,14227873881),(1026,16712007769),(1027,3449175),(1029,314473646385372383421888348230),(1031,257520848017082022251433558024),(1032,257520848090868998546271764488),(1034,1783494178157273166),(1036,1490985),(1039,2535603292888472287334577115463712),(1043,1121523865598214356),(1044,1490997),(1045,2576168112700238546999185020272672),(1047,945824576877196547209141010476),(1048,102762974726249779869425732),(1049,99516339626118),(1050,100614307553341),(1052,3514711),(1053,9445872513898734067886),(1054,9408965508355497320620),(1056,104465886789684),(1057,104463671410740),(1060,15348200029416728494112),(1061,2535603292888472296343975930331168),(1064,1135039063399170237),(1066,12544240884268300673106),(1068,38552257109160265760026323714493317205),(1069,8892402629997260832849),(1075,217709342736460),(1078,2292179711696774792755625400336416),(1079,102766479715710725496938564),(1081,881448370989392170525762625604),(1082,99136086627472197265522758),(1084,2353026940507877405001654595010628),(1087,139104932995304),(1090,1153061709319880894),(1092,136904768676053),(1095,1711436586065690677),(1096,9408965508355497320607),(1097,62870636653085369849487502),(1098,240188780625143531241661005846),(1099,1126024165952250003),(1101,959367336615452819),(1102,15348222551263558549542),(1103,7261652348774667755361664387317798),(1104,8412688192243149996164),(1106,896316943107244164),(1107,1026939476591943827),(1113,309517654545131346151762182204),(1114,1126024166086426771),(1116,4612235505416387600413),(1117,13208400242012188205126),(1120,1824027674583752780),(1121,140204444491991),(1122,1720444884832100446),(1123,1783495277937418316),(1124,23576857594774246954082331),(1128,117658348609669),(1129,1013430327178879174),(1130,139104932864215),(1132,968374535333134468),(1133,1121517267924459668),(1136,314474552120465866863879102484),(1138,1148536114761842847),(1144,292188005484524000307417841702),(1145,950360137964634246),(1151,111225787599528250737033264),(1152,138000857333908),(1153,1153060607123431581),(1162,107601666485341776270606372),(1165,124807187701924),(1166,124806717800596),(1168,15348222554562496315430),(1169,13208400242012188237862),(1171,1720444884831887391),(1173,1031423832416747653),(1174,131403921899695),(1177,9335183005420965167254),(1178,13208400242012188352550),(1181,15975452357973718073375),(1182,2352999702804366491168061698342932),(1184,9445881521099331322062),(1187,14020097521899197399100),(1188,118209782145156),(1189,4686036005155767066711),(1191,6494006103054195196039),(1193,14093884498194169970782),(1194,1148536114761867423),(1196,62870636662092569238446220),(1197,959366238379032733),(1202,3320796782121629925382),(1205,140204444491992),(1207,100617462005910),(1209,1715941285406056510),(1210,999919528229519510),(1214,2393564522011669832017055712542742),(1217,1720444884227964959),(1218,13577312605488242499632),(1219,1612353545368780879),(1220,1720444884227989535),(1221,2292184663456931934276724996833312),(1222,2353009607231375138921232638148628),(1223,170160791926406762045179126039182974386198),(1224,990912328840544404),(1226,12986944725439730024479),(1228,140204444623077),(1229,52896666541324006669254792),(1230,14093884498192559169598),(1231,972895731307823254),(1232,139104932995301),(1239,1031423832416821381),(1240,7969961830873688367239),(1242,12544240887017348177940),(1243,13134604260167631282212),(1244,990910679573217413),(1247,9445881516150320775343),(1248,1121518367436087446),(1249,1148557009912316094),(1250,9408960992110882447510),(1251,140204444549345),(1253,1121528813937500376),(1254,1121528813937500375),(1258,13872496543863466139736),(1260,5111761501465224958596606862622853),(1264,314470019017617729175188652064),(1265,9445746363622755115089),(1266,140204713124056),(1268,140204444623080),(1269,13826056359),(1271,1031424932129874068),(1274,1837528577726980174),(1275,99515802632220),(1276,959367338091905181),(1277,1842018980395655174),(1281,792726454291046533),(1284,279805884528888652334325039112),(1288,116010624778388),(1291,1148557009912447198),(1293,1130524467044843668),(1294,1616862093402579038),(1297,13577312602188096593959),(1299,484581366593525060521805575663115454234660),(1304,136904567357609),(1305,119311306784854),(1306,136903760986196),(1312,1843368),(1329,13208422764408774393894),(1334,13134604255219358924836),(1335,15385039471619571621970),(1340,7261830582517546858164898899492887),(1341,1491065),(1342,9335137994714465509540),(1344,98966516178965)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753261,get4 s2753261 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753261 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b82348c92b0dc1 0x247437046a39236 0x20e04186e08d4b 0x1b82328c6510dc1) (w 0xb24370466d8cda 0x1a9e45386e08593 0x1b821bdc37b0dc1 0x1ff437046ad92b6)) (q (w 0x1e603c86e08d67 0x1b82364c9550dc1 0x26bc37046238c46 0x1be64f786e08d97) (w 0x1b8237ec9f90dc1 0x240c370459b8b36 0xb6616c86e08e0f 0x1b82385c9330dc1))) (q (q (w 0x13ec370470d92de 0x1c460f68a8089f7 0x1b82389c9f70dc1 0x7ec370436f86de) (w 0x20604086e083f7 0x1b8238bc7c70dc1 0x1ad437047158e2a 0x16162c286e08d6b)) (q (w 0x1b822bfc57f0dc1 0x49c37040af815e 0x5160a286e0824f 0x1b820cfc19f0dc1) (w 0x7b407347199076 0x8be0f6822e81cf 0x1b8226fc4df0dc1 0x13e4370471b8f92)))) (q (q (q (w 0x136626c86e089f3 0xa38ec8330dc1 0xae4370400383da 0xae648086e083db) (w 0x1b8238fca110dc1 0xeac37045f38be6 0x190e32186e08757 0x1b8227fc4ff0dc1)) (q (w 0xf3c25c42938526 0x1c86352846e8dc3 0x161a391c50d14c5 0x16a2392c24b0a72) (w 0x632393c50b0a2e 0x10742d7418d831e 0x2a4378418f8aea 0x31606280e8883b))) (q (q (w 0x223a06bc0d701d5 0x85c0f1826312e6 0xa2449a814b042a 0x12942a484cb0aca) (w 0x3ae230847a81d3 0x52624484a50291 0x16c2144c3c1072e 0x22ec1b8446184ee)) (q (w 0x133415e87670fde 0x1eac4c1437187ee 0xce01981548aeb 0xb0a0aac3cf0e49) (w 0xfe1cf88d3007e 0xdfc22482d70619 0x1a4c16842c38a4a 0xfe16d803e85af))))) (q (q (q (q (w 0x10720d6c1ad08b5 0xec43e74015802a 0xc841d742db8afa 0x2fa186c3c30236) (w 0xe643724005800a 0xdfe38886e4817f 0x16d21d7c5970a5d 0x14961d7845b843e)) (q (w 0xebc29281b90dcd 0xebe10f87388373 0x149629785970ddd 0x1aba2bec71f06d1) (w 0x120c1a745b5943a 0xd3e29e89b5053e 0x137a03bc0770839 0x1be4130834908a6))) (q (q (w 0x8440ad86b30012 0x8521a4c2d903c6 0x7540ad840f006a 0x199c13b86b3026a) (w 0x22d226fc1e30692 0x114c09a80090e16 0x19a438a864b0952 0x1c2e34481e30f8a)) (q (w 0xf3c05f848d0971 0x1acc38986e50496 0x78c3e284d9010a 0x117c111870b0de2) (w 0x1b92246ca7b0aaa 0x1c4616c84b98b9e 0x56c0bb819b042d 0x126c2e786e50d66)))) (q (q (q (w 0x29ec38a86f9027a 0x181c3e6471f8446 0xef420387ef0c32 0x17bc06182e10d52) (w 0x98c1ca82b713aa 0x1b6c26f82170de6 0x1acc04e802902b6 0x14cc2a2821f044a)) (q (w 0x1b9400986f10dd6 0x117c38f8481019a 0x1b9c53d82230aaa 0x29ec26c8237091a) (w 0x24541b142e18446 0xec436683890ec6 0x102c3bd81db0186 0x92c13187950dba))) (q (q (w 0x56c36d86f3042e 0x1acc04e86590aee 0x7fc38d812b026a 0x4c37882e10c96) (w 0x14cc22880cd0dca 0x1c4438f86eb0902 0x155422f848d0dce 0xb8653d822303c6)) (q (w 0x1b3c3f5839513a9 0x137c36e86f303b6 0x1acc04e86f1016e 0x155422f8a7b0026) (w 0x151c29982e10446 0x123624080cc877b 0x123437283bd03fd 0x29ec38a86eb03c6)))))) (q (q (q (q (q (w 0x1516111855508be 0x1f1405a84a90011 0x155422f85450dce 0xb8453d822303c6) (w 0x1fec3ff88548a8b 0x1c4c10045ef846e 0x1b9c3e285ef079e 0x88c09d8a7b03c6)) (q (w 0x1f1400485450732 0x88c0f1855508be 0xb8453d86e7016a 0x55c0e78a028733) (w 0xe6437886690ca2 0x1f1405a80090902 0x155422f848d0dce 0xb8453d822303c6))) (q (q (w 0x221ccc6eb0a8a 0x55c373851f0f8a 0xb640f186690026 0x2362246ca7b0446) (w 0x1ad410845ef8f8a 0x12042ab460783c6 0x1b3c1d587eb0712 0x1bcc3bd81db0762)) (q (w 0x151c37585330c0e 0xeaa0edc1e30402 0x12041d880c30712 0x1bcc3bd840b04da) (w 0x1bc4299823709be 0xef41008545091a 0x78c37585ef0dce 0xb6400480b10dba)))) (q (q (q (w 0x117c11183990dca 0xeae1708a7b0aaa 0xeac356815703b5 0x8dc00480b10dba) (w 0xef42a2848d0de2 0xb8416c85ef0dce 0x155422f822303c6 0x1bac1cc86e514f6)) (q (w 0x1bcc23e85f083b7 0x78c35686070466 0xd94061423382b6 0x102c13684810762) (w 0x199c37986130ef6 0xd436e823309be 0xef40ed80b702b6 0x123437885ef0dce))) (q (q (w 0x14cc1cc86e505b2 0x78c2aa845f0dd6 0x8dc1708a7b0446 0xd40bd40c38a8a) (w 0x24ec36e41db82b6 0x1bc42b980bb0d8e 0x29f437981190dce 0x76423086d70972)) (q (w 0x148c25184fd0382 0xbfc237847302fe 0x1c4c27c80230032 0x1ec0ed80090d66) (w 0x30c37c813d0936 0x29ec1708545046e 0x8e111855508be 0x2524501819b0421))))) (q (q (q (q (w 0x1bc4334870b02ae 0x33437380bf0dc2 0x117c38a823703e6 0x8c53d81e30aaa) (w 0x88c38980850dca 0x55c1b7821080f7 0x252425480190cd2 0x1b82061c1e30e16)) (q (w 0x30c378824b017e 0x1ec3ef80cd0dce 0x88c2aa845f0e26 0x214372802314f6) (w 0x2fe0da821080f7 0x17bc38584910de1 0x1ec37c86eb0ca2 0x1b9406686e70f8a))) (q (q (w 0x1bb40f1855508be 0x29ec111802303e6 0x78c2f784d880f7 0x30c30886e68187) (w 0x14cc37886330d56 0x1bac11b848d0256 0x78c37c81ff0402 0xb6401181f30dda)) (q (w 0x117c53d822300f6 0x2fc32540c38aaa 0x85413b8035026a 0x2fe0ad81e30692) (w 0x186412487f508f5 0x100c203876b0eee 0x18c35586a90d62 0x159429885470aae)))) (q (q (q (w 0x2fc37983950996 0x1f1437380130de2 0x1ec06186b3013a 0x78c01186ed03e6) (w 0x155453d845f0446 0x18e52086e88047 0x1fbc3bb87230885 0x1c5436f407b8996)) (q (w 0x30e2b383b8817f 0x1bba066c4830609 0x17d438141b58046 0x1dac3af41db8c42) (w 0x36c36f41f38f3e 0x1e0c25181f081b7 0x1b7a119c4c907de 0x4f436f417f82fe))) (q (q (w 0xa7c191835c827b 0x1022124c53d072e 0x8d2170c7ad0d02 0x149c0ff423583ca) (w 0xc1651886de85ff 0x11ea0bdc17b0dbd 0x1ddc0ca8495035a 0x1a6c34c876b0fde)) (q (w 0x1bc27783c5076a 0x159429d84a508a2 0x122426585490642 0x8440ab8654832b) (w 0x6c4cd41ad83c6 0x198c00481fb00ae 0x84438980b10cba 0x9fc0f180791082))))))) (q (q (q (q (q (q (w 0x10a401280f88693 0x1b5c1a4841a81f3 0x43c08d811d0856 0x11f401685e08693) (w 0x25ac4e3844b0712 0x78c2e786ef0b82 0xafc254402d84fe 0xb6452042bf83c6)) (q (w 0x1b9c004802d0dca 0x1ba405d80b70162 0xb613f88410692 0x35a031c34900c5) (w 0x61412b805b07b2 0x2403f823481af 0x35c2f282ff0312 0x181c42081ad02ae))) (q (q (w 0x1fe36d87130d6a 0x9dc0e98135081d 0x1fc0ad804f0422 0x44408986d700c6) (w 0x43c0f1802d0dba 0x1b6c08886dc805b 0x1fe21586e880c7 0x106c37440d78176)) (q (w 0x198403580e2830b 0x474374406b80ae 0x192c0cc894e81c7 0x24c32a805b0012) (w 0x1a243ca82750132 0x78c4208687042a 0x1b5c03f802d021e 0x266c108419981c6)))) (q (q (q (w 0x15c3ca86550036 0x2433181ff0402 0x2c406c81e30e26 0x38c36b8199016e) (w 0x3920ccc10f00fe 0xccc194832f0322 0x19404c80570d2e 0x2c405b81b30012)) (q (w 0x1960f1827b0422 0x19540b7809900d5 0x29040cc406580ca 0xe2451886ea80d7) (w 0x102c15b82cf0b4a 0x2524389865081cb 0x1bb407286e7017a 0x1b74379806b09d6))) (q (q (w 0xb408780650dde 0x1960cc802301b2 0x1c4c00486511481 0x44c36e80b70162) (w 0x1940cc80d90dae 0x1ae0ad8a4080cb 0x78c34382150e26 0x1940cc80d9005a)) (q (w 0x614035821480cb 0x19403180b703c6 0x1bac2fb86ec80d7 0x28c42b0814b106a) (w 0xe7c38686f111e6 0x39605d88d50f5e 0x1b9400584eb03dd 0x85434486b302ba))))) (q (q (q (q (w 0x2382005c1e30d0e 0x1bc437280850676 0x1b9c29282d90ca2 0x44e0f184a9046e) (w 0x1acc2cb8667057d 0x64034416f83c6 0x40c07e810100b2 0xafc26d87950102)) (q (w 0x12a4089816f0a5e 0x1b9c00580b10012 0x1b6c08c86d701ca 0xb408781e30de6) (w 0x1bbc035818500c6 0xbd2005c0650046 0xe942d3402d8ade 0x1962e0841080c7))) (q (q (w 0x1b5a034c4250581 0xa2c20e406b81c6 0x38e23f834a8103 0x1072072c0b10559) (w 0x14e406140fd8342 0x40645c841c8187 0xaca081c483078d 0xe5c28441138722)) (q (w 0x5be29c861c8233 0x50a0c8c4830601 0x135c0a84143872e 0x6661cb85e282a3) (w 0xc72056c1530159 0x14fc0e241538926 0x6b62a783708343 0x3e20d9c53903e5)))) (q (q (q (w 0x14e41e540f98136 0x7ce1cb8252838b 0x5c211ac4930a09 0x11fc07441718a9e) (w 0x94e24f86de81d3 0x1b7a0e9c1d30dbd 0x4dc36f41d583aa 0x4d609a86de826f)) (q (w 0x1b7a145c49d0dbd 0x76436f42ad8936 0x73e0e786de83b3 0x1b7a0e6c1cd0dbd) (w 0x13c36f405180a2 0x4ee09d86de809f 0x1b7a0abc1570dbd 0x4e436f415982b2))) (q (q (w 0x4fe09f86de8273 0x1b7a0adc15b0dbd 0x5d436f417782ee 0x5f60be86de82eb) (w 0x5720bcc1790dbd 0x5840a3415d82c2 0x5860b084a0828f 0x157a159c2530ab5)) (q (w 0x94c44442bf84a6 0x5c615b81708583 0x1640e9805100e5 0xbd60ad800885b3) (w 0x50415c828303f5 0xf0426940998132 0x6c00c852883f7 0x6e26683168033)))))) (q (q (q (q (q (w 0x1b92180c1cd12b1 0x15c2009c6f10026 0xa2c44443178136 0x136c0ae8210863b) (w 0x44446480de8653 0xcbe0ec817e8223 0xb141f7814b113d 0x132c3f787770a1e)) (q (w 0x22944d88008858b 0x27c010865c8667 0xfbc03a86ae8043 0x1d64cf89c10562) (w 0xd6c2f3809b0011 0x84c0db815c8693 0x6de0f580b50a3e 0x85c10a85bd02f9))) (q (q (w 0xd2e0ab818882fb 0x15dc13b81e9042e 0x1e640f582f486cb 0xa7c13841eb8f3a) (w 0xdbe244861484e3 0x132c3f7838f0899 0xe3e09e865c86e3 0x4d4004827700f1)) (q (w 0x94c4f443958276 0x8440cd81768733 0xcbe028832e874b 0x14ec258812f08b9) (w 0x19a417684dc8757 0x15bc25f802d0b26 0x62409a817e805b 0x152176c159006e)))) (q (q (q (w 0x38406480110bb6 0xbb40bb401181be 0x16c0e981a480ab 0x4e423640df8272) (w 0x4dc17a40e18986 0x13c0ba417d82fa 0x2f438642ed82b6 0x168c16a40bd82b6)) (q (w 0xed600586e285eb 0xb721dcc14b1245 0x130c06f43bd80ce 0xf1e152887281bf) (w 0x30c43384ab068d 0x18940b740c3902a 0x5be1e0879f0ed6 0x5d6107819b02e9))) (q (q (w 0xc240d282ef0669 0xb72039c05b00e6 0x96437541a5865a 0x63c16e420f8dda) (w 0x63e0d585bb005a 0x6ce25182990365 0x60c13e81bb1079 0x16dc10d820c8377)) (q (w 0x6ee0dd82170426 0x6ea023c2bb008d 0x1a8c06e41bb8a4e 0x4641ff8618841b) (w 0xb421b411987ea 0x86e2dd86bf0356 0x224a11fc23f0d71 0x19c183818103a6))))) (q (q (q (q (w 0x19e4a085b30b5e 0x96602780510011 0x5e609e82ad02f1 0x1baa0ddc1bb0425) (w 0x1ba437686f10452 0x6ee05d81ba865b 0x48402e83bd00e1 0xef419582dc877b)) (q (w 0x1b7202ec1d900ba 0x259443743bd8176 0xe1e15882bb070e 0x1bbc0df837d13c9) (w 0x97407686ee86fb 0x1bcc1d8837d06ca 0x3b61e086f10dc6 0x85c0c581e90695))) (q (q (w 0x13440f8434b8426 0x128c3fa87c31182 0x9540c485990316 0x85c29381e902ae) (w 0x9ac13282630426 0x7c61fe83368317 0x1ec158814b0fe5 0x132c4c2869906e2)) (q (w 0x31411542658a92 0x42436a825d00b6 0x15b40ef87b90242 0x72414882f50dae) (w 0x132c4f083ef04ca 0x31619081f10a92 0x10c414a84cb0f75 0xec41de86dd018a)))) (q (q (q (w 0x3161cb83bf0766 0x90c11c81f105f9 0x100408a811713c2 0xe5c1df83b3018a) (w 0xef40c540c58642 0xec4062828f04da 0xc841cb83bf0766 0x316376820501da)) (q (w 0x20a2019ca230065 0x48402e40c5818a 0xc5426a89e080bb 0x36c37740ed87fa) (w 0x21fa062c0c50213 0x31437781ef08fa 0x1e0c37940c58dca 0x10f4379418b85e6))) (q (q (w 0x62e2c486410316 0x98c13482170dc5 0x10b437580b900ea 0xd141ce803d054e) (w 0xc7415741df8b3a 0x62c0efc42f03be 0xe744dc83490dda 0x3141a285890c82)) (q (w 0x3161d886ef0212 0x31437283c30db5 0x39c00181a68213 0xd141ce88db1372) (w 0x31437781090007 0x160c33c40c58762 0x1bcc37180e79292 0x25401e89b90b12)))))))) (q (q (q (q (q (q (q (w 0xf61a2839d11b6 0x86401e83dd0db9 0xf42138534807b 0x69a01ec589085e) (w 0x1bdc4a480e702b6 0x1bd408a82190e0a 0x12ec37f40e7873a 0x109420f87050c16)) (q (w 0xf438080e7084e 0xe741a289b90c82 0xf24123858907de 0x1b9201ec6f10762) (w 0x9fc0dd40e78782 0x1bbc01e80e68213 0xa2c2ad403d818a 0x31401e86f081cf))) (q (q (w 0x98c1a587f4807b 0x1bbc16086e48317 0x84a01ec3c1007a 0x6ee3ca818903d2) (w 0x884062803d0de1 0x71c19085de807b 0xfc0d240c5891e 0xc0c1618940807f)) (q (w 0x170403284150892 0x37e12e80de80cb 0x23540d2c03d0dd1 0x1e00381b683d3) (w 0xe7c0dbc2531395 0xe1420989ea83df 0xe7c20b80bb0702 0x3aa091c1231052)))) (q (q (q (w 0xc1436e86eb04da 0x48c0f8c2470dda 0x192091c1ef073e 0x48c3798065873e) (w 0x1bc40d2822103de 0x1b92091c3b103d2 0x55c0dd41a58006 0x386295821701c2)) (q (w 0x1942248327007d 0xfe1cf85c1082a 0x19637488d50de1 0x2ec18280e90dfd) (w 0x1c040f882190dee 0x1941e7870503de 0x1ba41cf803f0442 0x48c01e83b1034a))) (q (q (w 0x55c10b403d8dde 0x1960e68470807f 0x1b92074c1950dd5 0x1e4c25a41238fd2) (w 0xc437241a5862a 0x7a6190898c8063 0x152427982c50d31 0xc5416641ef8996)) (q (w 0x45c200857483e3 0x12d43c8851c842f 0x135c08587c28457 0x8e407685170ce2) (w 0xd3421a83b70486 0x100408a826d0622 0x3b62a08549022e 0x622085c3ef0f51))))) (q (q (q (q (w 0x346032825501a2 0x9540e9813700e5 0x19602b806501a2 0x122426589870165) (w 0xd64288851b067a 0x19d43cf87ef0d3e 0x10ec14d86710cde 0x7a42a0832106ba)) (q (w 0xdfc37285410dda 0x1ce37981850dd2 0x2ce377839d0dc9 0x1b8c3ca83bd01c1) (w 0x72436b821901be 0x1b7426583211316 0x1e5407040d18516 0x37c414828b01ae))) (q (q (w 0xe7c37580d100d6 0x3461c480ed0dba 0xaec04780890a31 0x17ec1ae82d30392) (w 0xa7c19085411316 0x1ee4511861681bf 0x1ddc34f82d5126a 0x194c1fe83f30fde)) (q (w 0xc844da84c10c9a 0x38614f85490996 0x96401480650011 0xce411580e5067e) (w 0x1961cf83890a2e 0x193446384b706e1 0x35c032885503e6 0x21404782190dc6)))) (q (q (q (w 0x37c087806b01c2 0x11440d08383094e 0x3b436e80d1053e 0xc8424484cb0a92) (w 0x1bb42a0839f0712 0x1ba4377803d0166 0x1cc37986ef073e 0xe741c4803d0af2)) (q (w 0x1baa032c6ef073e 0x1bc40ca807381ce 0x1bbc1cf86ed0b96 0x1bbc1cf86e900ca) (w 0x1ca032c2210de6 0xf42dc835d053e 0x150437683210dde 0x19c4123816e8167))) (q (q (w 0xf405986f10876 0x2ce2a086ed0642 0x10ac035842700cd 0x43c2b785b9030a) (w 0x109c08486e280cf 0x2cc068c42b0432 0x1bbc2dc80728167 0xf1c15a824e80e7)) (q (w 0xa7c22885fb10aa 0x19c43cf876300e6 0xc84244803d0876 0x11d2039c5410dda) (w 0x143428a87230066 0x207c031821904f2 0x8fc2698247095a 0x1dac3f7869f038a)))))) (q (q (q (q (q (w 0x19c433786750f3e 0xf403986f10876 0x150437683210912 0x28d4059808f01a2) (w 0x194377838906da 0x18e0e0886c8067 0x1bbc1cf80330dd1 0xa2c2ac40338442)) (q (w 0x1bbc019830480cb 0x26c0ef836280e7 0xd6c1a483e9062e 0xd1437786ed0066) (w 0x1b8c1de830a811f 0x23c001821907ae 0xe3778033068a 0x7c441883ef070d))) (q (q (w 0x1934337843310ea 0x1b8c1de82c50c72 0x129c07080890432 0x200c372829f0706) (w 0x14fc22881a10006 0x122401980730dd6 0xc8410b85490996 0xe01e86ed0de6)) (q (w 0x172c378806501d1 0x1bbc37686f30006 0x1bba001c42f0066 0xe001803313ca) (w 0x2541de81110db5 0x1b5c37182ed034e 0x86409581c10386 0x26dc47f86470036)))) (q (q (q (w 0x1a0434f80850756 0x1b0436183670bf2 0x134c14c829d0d8e 0x1b941a282470b2a) (w 0x1bac1078451094a 0xc378853b00e6 0xf437684890642 0x1ba2001c2210066)) (q (w 0x1bbc01980030f02 0x1524163806e80e7 0x1be25283550996 0x1ddc36e826d08f5) (w 0x251c37186bb0142 0x1ba437982470432 0x22637686f10a76 0x1cc04488c30dd1))) (q (q (w 0x226377803d0006 0x1bc047c3050dd5 0xcc01e86f30912 0x1bbc03986f10a76) (w 0xa7c2ca40a18dda 0x1b942e080650dd6 0x230c39f40658dd2 0x1bc404480a100ca)) (q (w 0xcc377803d00e6 0xc0b240338006 0xbac00e40038066 0x12f409c817f08e6) (w 0x5fa00ec18303aa 0x2712019c17702be 0xd1445085ab000a 0x2222002c39d0a0e))))) (q (q (q (q (w 0x1e5401f40658932 0x1b8c1de801d0376 0x200c07686dd0432 0x1bcc37480650dca) (w 0xfe110849909c2 0x1a041ab81f714d9 0x91c4a386c10f5a 0x200c14f80db0de2)) (q (w 0x120c29f82c10dca 0x1944e686e880cb 0xfc12986f30dd6 0xc377803d0442) (w 0xf41108398807b 0x17a001c0030dde 0xadc26587ef0772 0xaf4203880a807b))) (q (q (w 0xb8c16f8382807f 0xaf420385b480bf 0xb9c02f40658aca 0x6b418c87c080bf) (w 0x2260d1898e80e7 0x10cc29082e90ce1 0x123c40840a18642 0x12c19180b3856e)) (q (w 0x34613d80fa8097 0xcd2025c11d0095 0x4dc18480270552 0x9e0e982d900b2) (w 0x46c1e487270f4d 0x9341e4881e80b3 0x59c37640d78a76 0xc0c386e681bf)))) (q (q (q (w 0xe4437340e18dd2 0x10c03886d881cb 0x262c50481c10392 0xc3c1d88129060e) (w 0x6fc35e89410992 0x16e41f783fb142e 0x132038c3210ade 0xb942f4825f038e)) (q (w 0x22142ec85cd04c6 0xd041a184c9001e 0x1a7c22080c10726 0x18d43b387ef0c7a) (w 0x19bc33986750056 0x111403988110cf6 0x122412280710872 0x16e43738321056e))) (q (q (w 0x20a400180e50dde 0x1b6c08d86ed01c2 0xc373404d8dd2 0x1a7c511847680e3) (w 0xfdc03e82790fde 0x12b4255866f0cea 0x10ec05085150ad2 0xf2406b85810eda)) (q (w 0x1224378853b049a 0xc841c8854f056e 0x1fbc1d340738236 0x1c403986ec8183) (w 0x13637486db009a 0x1ddc491820708f5 0x1ce265854f0fde 0x1bc420e85970dc9))))))) (q (q (q (q (q (q (w 0xc070c6e701af 0x13c437540e98dde 0xe84182896b0de6 0x6bc03e40ed856e) (w 0x9cc23c898709a6 0x159c2b487ef0d8a 0x40432687e50a2a 0x1b9404683cf087e)) (q (w 0x153c15b848901da 0x14ec00186e70dde 0x1bb402680e90092 0x9c117404d8db6) (w 0x1bca013c09b00ae 0xfbc02bc3e9037e 0x2360b3844500fb 0x221423081810e11))) (q (q (w 0x128c34c84ef0992 0x16e43c184210c12 0x23408b86f30ade 0x59c19083910432) (w 0x2361f482b70912 0xbbc17b830100d5 0x43c165842905ba 0x16e40ee83e90f06)) (q (w 0x2074c07f0ade 0x180c1c98343001e 0x1d9c0b8863d0882 0x10e4015866f0ce6) (w 0xc8424482b71022 0x3a437940018722 0x86403e800100ae 0x1343738167011a)))) (q (q (q (w 0x1bc400186e90dde 0x14bc39a400f8442 0xc02bc6e7083a 0xc07086ed001e) (w 0x644ec400f8dde 0x6604d813f0556 0x7aa000c0010889 0x964013407d81e6)) (q (w 0x134090889b00fa 0x6a013c00f0af2 0x6e24480e30f7a 0x10c028806b101d) (w 0xaac00c89d90762 0x226c03e809b027e 0x1bac14582190dc6 0x12241c4800f0af2))) (q (q (w 0xadc1fc86f30dba 0x1bbc02686e707f6 0x6600186e90642 0xc7c16884cf0d25) (w 0x1fbc31e83a907be 0x134c35d86c10ece 0xc8415b811d0862 0x3044484043894a)) (q (w 0x26c3238a1b0d32 0x226c013807d0dae 0xcb41d882190dc6 0xa742e886050086) (w 0x115422882350532 0x1b7437982b70032 0x91c2bc83890912 0x1b9c37483fb07f2))))) (q (q (q (q (w 0x3c02683ef0006 0x1b8c05b81ea8033 0xdac04a809b0dba 0x181402182290762) (w 0x8d414c829d0ba2 0x1bcc18286eb08a2 0x122415b82470432 0xfec1fc86ef0032)) (q (w 0x13400186e70dd2 0x1b9c3748391001e 0x86400040198006 0x9c0354043822e) (w 0x1b7410c80010dc6 0x91c05083b10086 0x14ec1c481670de6 0xc374800f0dce))) (q (q (w 0x78413c40018032 0x64409785d50cb6 0xce40fc80290882 0xdac1b18085012a) (w 0x6c14c82a310ce 0x23c22884a5046a 0x28415b83b1078a 0x14ec190839b0a9e)) (q (w 0x1b9c02686ef048e 0x6400186e9001e 0x1ba437383910002 0x637682210006) (w 0x1bbc00180ed0dcd 0x200cc001001e 0x637680190092 0x2b43b581f509e9)))) (q (q (q (w 0x1dd41bb84870cb6 0xcec15b853b014e 0xe8c04740198a9e 0x1b1425681fa8037) (w 0x18fc17887e50266 0x171a013c3c1048e 0x161c11f84ad0a2a 0x197c3b5868f03f6)) (q (w 0xa6c24482470cb6 0xfc429d832107c2 0xa61e0833b0a42 0x1fbc2c3851514f1) (w 0xb4431d86390ed6 0x27ec014866b0056 0x17fc3028019004e 0xfc41fb85d105aa))) (q (q (w 0xf84290829b0542 0xe44372833b0782 0x14ec24482b70642 0x3c000854f048e) (w 0x6600186e70dd2 0x3c00082890dc9 0x6611086e90032 0x1bb2000c0010dc9)) (q (w 0x13b416b40198032 0x1fd41b782970386 0x122406186050c32 0xc944fa85fd023e) (w 0x251c447849508ca 0x18bc35d86390d32 0xfc20186e3007a 0xadc1c682cf01de)))))) (q (q (q (q (q (w 0x10bc29d80d90912 0x8642a7833b048e 0x1c400084cb0aca 0x9e026800f0032) (w 0x170407382710dd5 0xa609286f30dae 0x40c26289e310f1 0xcec2528451053e)) (q (w 0x1bac1c682b70912 0xa437985c101ce 0x6403880010a76 0x9c377804d001e) (w 0x637680190092 0x6ea007c3fd0349 0x7640bf80d102fa 0x182c235401984b2))) (q (q (w 0xcc416e402785ba 0x1bbc2e186f08053 0x64035402b8002 0xf743784019821e) (w 0x216c44a403d8dba 0x1b5c14784c903b2 0x17b43ad89530946 0x1dac33786d3111e)) (q (w 0xdcc32d87671072 0xfe4377800104a6 0xfe2b280030dce 0x67424b802f0965) (w 0x186434a818b0eb6 0x16041f3800f078a 0x157c01f80a50032 0x139c37186db1136)))) (q (q (q (w 0x1642b282470a76 0x156c2a7802b07f2 0x10bc00082530432 0xc37382b70dde) (w 0x1bcc01e86e50de6 0x1bbc129855b0b86 0x41cc82210002 0xfdc1f540198dde)) (q (w 0x88400c402b87e2 0xe840db80008033 0x1ba402486ef0dd2 0x6a00cc6e50032) (w 0xc00c8351085e 0x1a2c1f5403d8dde 0x13a41f883f7095e 0xf414f83e31166))) (q (q (w 0x139c12382b70102 0x10741e0833b0002 0x88400c80030dce 0xf62e482b28033) (w 0x437780190dd2 0x6600c86e90092 0x1ba201fc9990de5 0xc37380190722)) (q (w 0x94c00c83891396 0x88c11086ef0002 0xe0ab82108003 0x1b72009c41d0025) (w 0x13c0bc401987f6 0x10e00081cf02b2 0xc12026c0070665 0x14601186ef1466))))) (q (q (q (q (w 0x268406f407186da 0x165c3f386e90de6 0x6d403886e70516 0x25240f740718de2) (w 0x71c19086e7146a 0x7b424786ed02ce 0x87437181e31342 0x1bc42cb86e906a2)) (q (w 0x1f60008071036a 0x1f4379819f1031 0x437881b500e2 0x1ce03986a880e3) (w 0x80203ec0ab088d 0x20600081e7012e 0x5dc0bd819b0c3d 0xc140da408d82b6))) (q (q (w 0xa9c428846c811f 0x1c42bc87210d4a 0x195402180958002 0x240c2806b013a) (w 0xa2c0a2813d0102 0x15204dc001036a 0x432a8251039e 0x204046800880ab)) (q (w 0x78c0f6813d017e 0x13418240a18002 0x7b41a88a350dce 0x29e00081b503c6) (w 0x2860da828b0141 0x1e7405880790011 0x2b600081e304fe 0x40f1839d0099)))) (q (q (q (w 0x14640c8050809b 0x1bb402c80550db5 0x15615b816707f2 0xf2401984a300c5) (w 0xc8436d84db08e6 0x1bb404e83610912 0x1543798399012a 0xe442a780710af2)) (q (w 0x514040800900a2 0x23c09e85f30136 0x421781b50516 0xe8437440519032) (w 0x15602881b5011e 0x14402a80490b41 0x484029880080a3 0x1b741468197004e))) (q (q (w 0x249c3ad882f1322 0x1b4c251846308d2 0x196c41c83b10a02 0xdcc31683130636) (w 0x7440528237112a 0x1ab409584d903fe 0x1b5c36d86fd013a 0x12c02c84c909ae)) (q (w 0x15941fc894b001e 0x123c24c89990de6 0xe4400582b70b02 0x1c40f180490dd2) (w 0x28405381b50a9e 0x2ca007c00100a2 0x1b741fd841902d2 0x59c19086f3015a))))))))) (q (q (q (q (q (q (q (q (w 0xe44247800f0dda 0x12400580a70dd2 0x14405081e303da 0x29ec377400f8002) (w 0x5408d80ce804f 0xf041c583f904d2 0x1a8c42c4015883a 0x11b2028c0010406)) (q (w 0x1bb2029c46f0366 0x9c37880559342 0x10c041800880c7 0x764197803309b6) (w 0x1b1433b82310dae 0x4f40288237128e 0x163436e85650a72 0x1b9437180770dce))) (q (q (w 0x3c09180270932 0x1b8c10e80010af2 0xfc031800f1006 0x80a019c6ed004e) (w 0x3c372403f841a 0x4007803e8087 0xf0c04287dc807f 0x11cc36d86a50532)) (q (w 0xfc2c7825b08da 0xa2c07388030642 0x4378800f027a 0x9c0218033043a) (w 0x5bc04286a480a3 0xc8421d867100a6 0xfc18282370712 0xcc013813d0516)))) (q (q (q (w 0x87400083c10a72 0xfa019c04300a2 0xfe000813d0516 0x734041825902fd) (w 0xfc2af86550746 0x4007813d0516 0x1fc20d806b043a 0x1b8c013842f0066)) (q (w 0xfe20e86e68067 0x7f2028c00104ad 0x410040538002 0x1ae000814080c7) (w 0x7fa038c0011081 0x410140778002 0x206000809c80ff 0x27a047c001012d))) (q (q (w 0x411340958002 0x26e00081e2812f 0x96a04ec00103c9 0x4322409f8002) (w 0x29e00086488143 0x210a058c0010c95 0x432740b38002 0x30e00086548183)) (q (w 0x108a068c0010cb9 0x433140df8002 0x3a6000866881c3 0x1a42076c0010d11) (w 0x404140ef8002 0x3ce000866c8107 0xb2207dc00104c1 0x435341018002))))) (q (q (q (q (w 0x43e000837a8213 0x1e2088c0010d59 0x425440798002 0x45e00086c8822b) (w 0x1b2a08ec0010c45 0x437e411f8002 0x4be000859a824b 0x1c32099c0010e0d)) (q (w 0x434341378002 0x4fe00084fa8273 0x1c5a0a0c0010e25 0x42bf41458002) (w 0x2be00080ae82b3 0x67a093c001024d 0x438c415f8002 0x5c6000858482d3))) (q (q (w 0x13620bbc0010e35 0x409841798002 0x5ee00086b28263 0x24a0bec0010571) (w 0x432140938002 0x60600084fe82ff 0xa4a0c1c0010e39 0x409e41878002)) (q (w 0x62e00082e0827b 0x4ea0c8c00105fd 0x4005413b8002 0x4d600081348017) (w 0x2fa016c0010059 0x41c740bf8002 0x65e0008394832b 0x2620cdc0010af9)))) (q (q (q (w 0x405e40998002 0x860008020817b 0x86a0cec0010769 0x40c7419f8002) (w 0x1ba44e680268003 0x39a0c7c2ad0066 0x173c37781a18b92 0xcc374818f0dce)) (q (w 0x63e376821d0086 0x1b8a0d1c39f0609 0xcc374418f831e 0x3c1d18304834b) (w 0x68c10f86ee834f 0x6b60d28049034a 0xeec19e80c90c55 0x1162064c56b080a))) (q (q (w 0x1534399872f00e6 0x173c37740738912 0x63c22d86f100e6 0x1ce0d683af001e) (w 0x1b3c10488070cd5 0xadc134837906de 0xcec2b2854d0996 0x171437886e50dce)) (q (w 0xa2c2af80e70712 0x6940d6804900e6 0x1ba2039c18f001e 0x271c37940e78346) (w 0x1cc14580330dd2 0xce371821d036a 0x55c1d282ad0dd9 0x4f404d86f101d2)))))) (q (q (q (q (q (w 0x1c2039c033017e 0x16340c483bd045a 0x39c3798389003a 0x136c0da89990abe) (w 0x50415680d9079e 0x2fc00780bd0dda 0x10c2bc8033032a 0x173c373401d80e6)) (q (w 0x1bb40d0801a80e7 0x10c00e80730dde 0x2200dc00f08aa 0x65404d811f0126) (w 0x3a4378401d8066 0x26c09e83a502ae 0xcc0da828b017e 0xc40b788488127))) (q (q (w 0x55206cc5390dd2 0x1e7c3b585d30a2e 0xe2406c809281cf 0x3c02181b5060a) (w 0x65404280bf046e 0x2f400e800b0036 0x68c0da40d98066 0x10c03980d981b2)) (q (w 0x3640d340738dde 0x1224490414180e6 0x1bec265854901ce 0x98c03841558e76) (w 0xadc307836f014a 0x22720abc54f0676 0x1c140738489056e 0x113c0aa854f02ae)))) (q (q (q (w 0x52c0a089c701ba 0xe2404683a5003a 0x24c03983050516 0x26c00780d90086) (w 0x65404280bf027a 0x89400dc01b0066 0x3bc4a48178803b 0x1bba039c0330136)) (q (w 0xcac014401d803a 0x12400d402980da 0x2361cb86e880db 0x1bcc37483c10b19) (w 0x1bb400e80431332 0x7404680550de2 0x4743ca40558086 0xcc00786dd01ea))) (q (q (w 0x5e409b80ed02ba 0x154046c3bd00e2 0x15603680330036 0x1b600788030dd1) (w 0x74019815f0de5 0x2c062801a803b 0x1ba4200803300aa 0x15ea00ec06d003a)) (q (w 0x207c3cf863d008e 0x13341f286710ce6 0x262c436843b099e 0x1b437483c10642) (w 0x2c00e86f10a72 0x6c24781c70086 0xcc02a8073010a 0xcc046801a803b))))) (q (q (q (q (w 0x7600d8049003a 0x5e411b80a50111 0xf0449e808500ee 0x107419d838b0a72) (w 0x3c37483fb0dca 0x74373800b0136 0x3e00d80490066 0x11e042823700ed)) (q (w 0x212a00ec01d0dcd 0xfe407e83c1008e 0x10742b280330136 0x11e20e85390716) (w 0xca202ac4db02b9 0x6a036c0df023e 0x74021804702ca 0x1b72023c0330016))) (q (q (w 0x2dc036400f801e 0x1bcc3d180ad04fe 0xcc00d809b040a 0x11c00e80430152) (w 0x34c02e400f801e 0x2e4030804f020e 0x454004401b8242 0x4ec031401d82ee)) (q (w 0x2d40bc4033812a 0x2f40198009011e 0x180409840438136 0x13e11b80f2808f) (w 0x10d4338851714dd 0x11a02ec3971056 0x6c433f85d708ae 0x22c04380450ec6)))) (q (q (q (w 0x8c412482d30ce2 0x46c1e1853d0646 0x1e52022c29f072e 0x20c109800900d6) (w 0x11e05e809b0176 0x1860ac80c10011 0x2404a813b00fd 0x29409c406b82ee)) (q (w 0x129c33f406d810a 0x4ec1974073854a 0x1b5c1f7801b0012 0x1b3437182310b16) (w 0x5fc02380830ce2 0x1634241829f0dba 0x28d437586f10246 0x94c2af83891112))) (q (q (w 0x4ec46c401b801e 0x2f40c180d10272 0x6e00d81b4808f 0x8dc03c818300ed) (w 0x1594415884b04c6 0x6c37340838136 0x1a040c681ca8037 0x18c430d86c1052e)) (q (w 0x54402288c1128e 0x120c0cc824b09d2 0x1bac36d8451053e 0x9a40678565146a) (w 0x3c2a683890836 0x139c378800f0c6e 0x157c00d888903b6 0x25a022c1b504a6))))))) (q (q (q (q (q (q (w 0x6642d488c70c4e 0x155451a86eb0db6 0x3c0ce85650712 0x114378800f0c6e) (w 0x6d412988890abe 0x1bb200dc6e70036 0x3c51a86eb0512 0x6c2e5855d0de2)) (q (w 0x177200dc1b50b3a 0x6c3744045809e 0x13e00786ea8037 0x5ec15780b90859) (w 0x236c4dc86410b12 0x21e007839d068a 0x85c03580690db9 0x21c1d8859107ae))) (q (q (w 0x167437680750642 0x9a41ce867901b6 0x13c0da86e70dc6 0x10e00d86e70086) (w 0x21409585430d99 0x158c0c880530886 0x1a624985990d42 0x26143dc868d05e9)) (q (w 0x62c17c869d0d9e 0x129c03483b107b6 0x132c13483830946 0x14f4249829f0642) (w 0x27c37286ed0dc6 0x13c22885491006 0x1b9c06d859d008e 0x11e02181b50036)))) (q (q (q (w 0x176200826d00b9 0xad404584a7049d 0xf0c18683830bf6 0x1b6c29e829f0286) (w 0xc84401841b0dca 0x1144376847f0996 0x6c021804f01b6 0x6e3748047036a)) (q (w 0xe7404d80210665 0x42400d88190087 0x11e00781b5073a 0xa2034c21d0035) (w 0x1b5c0eb805b12ea 0x57401b80410076 0x3b413782750f2a 0x18ec1f78071026e))) (q (q (w 0x11404186dd077a 0x200c09186f10b1a 0x1bac14f84850a7a 0xa600785490dca) (w 0x51c1a783b1025d 0x30405880850256 0xa404f85c30142 0x1bac034819d0dc6)) (q (w 0x6c0da86e50dda 0x572014c00f008e 0x4dc09c80ed01ea 0x1b8c02e8037877a) (w 0x1b6c2a483c3043a 0x167420d86e50dd6 0x11c00d8029001e 0x19f41d640298dd2))))) (q (q (q (q (w 0x4dc131814b00f6 0x14c4a480790256 0x1bc404f80c100c2 0x1c02186e50512) (w 0x1b8c22884850136 0x6c0da80690dd6 0x289a01dc00f0052 0x8ec0a687630192)) (q (w 0x139436682fb02c6 0x26242d282170c1a 0x71c245840104da 0xdc1e1853d08a2) (w 0x67400380430dca 0x167437586e30db6 0x6c014821d0076 0x1b9c374800f036a))) (q (q (w 0x1bc406d86ec800f 0xbc375401b836a 0x1c1fc858b057e 0x6c0da86ed001e) (w 0xde12988048053 0x157c082802f0bd5 0xfe437586e30136 0x1c1298037001e)) (q (w 0xa400d81b50dda 0x3c1f187288037 0x3f4036897c8053 0x152c2ce833b0782) (w 0x894377403787f2 0x3840a3403b8036 0x4a400b85028083 0x1e540eb892d037a)))) (q (q (q (w 0xc4c09780af024e 0x19bc21a84390762 0x26c0828263079a 0x4cc371819d0dae) (w 0x1bac2e1821d0096 0xfe437883910dda 0x3c01d801b000e 0xbc0c08146802f)) (q (w 0x20c4ce80e10762 0x1b6c1318081024a 0x14dc04d85a9020a 0x87437586e3033a) (w 0x1c1fc854b0722 0x3c00b85650036 0x6e1b68056802f 0xda017c38b0dc9))) (q (q (w 0xf0400a80290016 0x152c00d802f0dca 0x5600b800707f2 0x1fa009c0130ddd) (w 0x59c00a4017826a 0x6d2003c6e9000e 0x1bb40038049007a 0x3c0208062802b)) (q (w 0x84402a801c8053 0x3aa00ec09b00f2 0xbe00a84670522 0x9b405983bd0dc5) (w 0x1bac017826304d2 0x1b9c0da88d50de2 0x28a01bc00f000e 0xa1c233403b851a)))))) (q (q (q (q (q (w 0xba01ec0150522 0xbe01e80150076 0xdb42cb81b90e55 0xee0038023006e) (w 0x1bc4017c02f009d 0x6c01b403b8076 0xda00dc03b005e 0x43405840138026)) (q (w 0x12ec46282370d9a 0x129429b85650036 0x8c3a380150026 0x6a435b401b801e) (w 0x1a6436882d507a2 0x1a3c02f84030ed6 0x1bc00d868b0fde 0x132c032845107a6))) (q (q (w 0xdc2a58007085e 0x4c25285370aca 0x5427383530e8e 0x6e1a8800f0046) (w 0xe340c3868b07a5 0x1d1c01b801b0e66 0x3c00a80130046 0xdc06b80068027)) (q (w 0xf5437540078026 0x3c0038037002a 0xb7409f8172800f 0x16ec0d5802d0b5a) (w 0xcfa000c001033e 0x22c15d867100e6 0xc342fd82b50876 0x11fc29e83c30286)))) (q (q (q (w 0x4e1908397053e 0x225a000c1010001 0xa004c00901f6 0x22001c09b04fa) (w 0x5d4058400982f6 0x84401a8277026a 0x444004815b042a 0x26001809b0066)) (q (w 0x1994511800d144d 0xa8c105850b0a36 0xe42898375018e 0x1d9c31e869f01ee) (w 0x19cc33a816d0ec6 0x3fc33d86710cde 0x99c1fd89950226 0x46c19085530156))) (q (q (w 0x5600386f2801b 0x3c1cc80170121 0x16c41eb8232802f 0x15bc14082831386) (w 0xd7c00b401b8b72 0x1b7400d80e902d2 0xe245198321001a 0x16e437486db030a)) (q (w 0x165c2b7817113ca 0xe64376847f0aaa 0x3600781b50dd6 0x22841f680990b55) (w 0x222428380050326 0x1b943738a35068a 0xa0c0124005801e 0x2740c48369002f))))) (q (q (q (q (w 0x1fc03b81350a5a 0x5c0cd401b8322 0x191c18f401782fa 0x18ec32d868b0d36) (w 0x30c00b812b0c66 0x1b6c14c801b046e 0xadc36e8241046a 0x1144002807d0722)) (q (w 0x3437886eb08fe 0x1b9437483210dc6 0x6d400a83990dda 0x42c2b84005801e) (w 0x9041a380e50d8a 0x1b6c0c283c90496 0xc840028081012a 0x3437884a50dd2))) (q (q (w 0xe6437686e30dca 0x3c37581b5002a 0x540da86e509c6 0x27c16d80a6800b) (w 0xc8403380130db6 0x16e43748389053e 0x1bc4461856f13ca 0xe64376847f007e)) (q (w 0x3600786eb036a 0xadc081877d0819 0x1b9c07184c7038a 0x1fbc3f286c30712) (w 0x1a0c4b588c30ece 0x334374867d0d0a 0x1400684a50512 0xe6437186eb0dda)))) (q (q (q (w 0x3c00381b5002a 0x1d2c1cc8744800b 0x65a006c007001e 0xc06180b1028a) (w 0x243724003800a 0x3c0028453002a 0x8142aa80968013 0x45c38781190c52)) (q (w 0x66421a802b0e6e 0x114338800b0d16 0xc37881db053e 0x120c002815f06a2) (w 0x6d400a8399001a 0x360038009072e 0x61c37f824b0659 0x34190843b0ce2))) (q (q (w 0xe6400181db0de2 0xd441cb801502be 0x14005842f0012 0x1bb2006c00f036a) (w 0x4e0da80150732 0xd4437580310291 0x1ba44b58389001e 0x57c00186f10026)) (q (w 0x140068009002a 0x3e44684003836a 0x5e413e89bf003e 0x49404081110052) (w 0x16001809b0b7e 0x62004c8190005 0x1b6c00e805904fe 0x28d4002854f056e)))))))) (q (q (q (q (w 0x157433c86f10712 0x1ba437785bf02be 0xc00a80090046 0xc010804c800b) (w 0x1bb400286e4801b 0x52002c0030092 0x1bc401381610fce 0xc007800509ce)) (q (w 0x540af81b48027 0x1f0a009c0130de2 0x1334267823d01e2 0x54c478812d0ed6) (w 0x53c2a880d50d36 0x129429b88ff08a2 0x71c24486eb0dc6 0x5e00780030642))) (q (q (w 0x39409282410db5 0xc8406a800d0256 0x1ba400b84a50a6e 0x1400981b50dd6) (w 0x124372800f0006 0x361a880058006 0x14406680110db5 0x2c42fc8683046e)) (q (w 0x26d409586570ca6 0xa7c1a78249056a 0x1bc436e81230332 0x38404286e90dd6) (w 0x156c1c4828508fa 0x2c2ae88e5021e 0x16fc00080090136 0x1400a81b508a6)))) (q (q (w 0x1bb2000c00f001a 0x1bc437486eb02d6 0x6d4000800902be 0x3c0028003002a) (w 0x60da80151186 0x1cec3a184f70b3d 0xc00280010e96 0x32a002c00f000e)) (q (w 0x6d400285bf0002 0x44134005801a 0xc0da800502c2 0xc024800f001a) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h32 h36 h51 h64 h76 h100 h115 h122 h123
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have good : Claims4 f s2753261 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z1338 u92 92) u122 122),Z2392,Z3495⟩,⟨(R u65 Z447 65),Z1599,(R u51 Z2649 51),Z3778⟩,⟨Z767,(R u37 Z1972 37),Z2908,Z3957⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2219 u123 123),Z3178,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u65 Z69 65),(R u32 (R u28 Z1405 28) 32),Z2424,Z3569⟩,⟨(R Z506 u76 76),(R u36 Z1727 36),(R (R Z2696 u100 100) u115 115),Z3830⟩,⟨Z805,(R u36 Z2028 36),(R u57 Z2929 57),Z4047⟩,⟨(R u85 Z1111 85),Z2261,(R Z3233 u64 64),(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1510,Z2469,Z3658⟩,⟨(R Z560 u76 76),Z1809,Z2794,Z3876⟩,⟨Z926,(R u57 Z2076 57),(R u57 Z2956 57),Z4139⟩,⟨Z1182,Z2341,Z3296,Z1182⟩⟩,⟨⟨Z331,(R Z1550 u96 96),Z2567,Z3722⟩,⟨Z697,(R u37 Z1908 37),Z2852,(R (R Z3923 u12 12) u76 76)⟩,⟨Z989,Z2158,(R (R Z3104 u92 92) u122 122),Z989⟩,⟨(R u57 Z1245 57),Z2370,Z3335,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u28 Z1349 28),Z2400,Z3506⟩,⟨Z469,(R u32 Z1608 32),(R u51 (R u36 Z2653 36) 51),Z3784⟩,⟨Z773,(R u101 Z1988 101),(R u57 Z2916 57),Z3965⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2223,(R Z3182 u64 64),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z88,(R u21 Z1449 21),Z2428,Z3586⟩,⟨Z530,Z1756,Z2766,Z3858⟩,⟨(R (R Z826 u76 76) u96 96),Z2046,(R u121 Z2942 121),Z4057⟩,⟨(R u21 Z1131 21),Z2299,Z3247,(R u21 Z1131 21)⟩⟩,⟨⟨(R u36 Z157 36),(R u32 Z1515 32),Z2482,Z3668⟩,⟨Z622,(R u36 Z1822 36),Z2806,Z3880⟩,⟨(R Z933 u81 81),(R u121 Z2100 121),(R u57 (R u51 Z3010 51) 57),Z4146⟩,⟨(R u32 Z1202 32),Z2345,Z3307,(R u32 Z1202 32)⟩⟩,⟨⟨Z400,(R u32 Z1560 32),Z2586,Z3742⟩,⟨Z721,(R u37 Z1915 37),Z2862,(R (R Z3931 u12 12) u76 76)⟩,⟨(R u28 Z997 28),(R Z2168 u122 122),(R u57 Z3112 57),(R u28 Z997 28)⟩,⟨(R u121 Z1274 121),Z2374,Z3351,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z1389 u92 92) u123 123),Z2411,Z3517⟩,⟨(R Z480 u12 12),(R u32 (R u28 Z1617 28) 32),Z2658,Z3791⟩,⟨(R u32 Z780 32),Z2009,(R u57 Z2921 57),Z3979⟩,⟨(R u21 Z1083 21),(R u36 Z2228 36),Z3200,(R u21 Z1083 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1482 85),Z2439,Z3615⟩,⟨Z550,Z1765,Z2771,Z3862⟩,⟨(R Z904 u17 17),Z2053,(R u57 Z2947 57),Z4116⟩,⟨(R u21 Z1144 21),Z2329,(R Z3259 u123 123),(R u21 Z1144 21)⟩⟩,⟨⟨Z179,Z1532,(R u57 (R u51 Z2490 51) 57),Z3710⟩,⟨Z647,(R u36 Z1843 36),Z2814,Z3884⟩,⟨(R u51 Z954 51),Z2117,(R u57 (R u51 Z3014 51) 57),Z4164⟩,⟨Z1218,Z2351,Z3319,Z1218⟩⟩,⟨⟨Z404,Z1571,(R Z2592 u122 122),Z3759⟩,⟨Z736,(R u101 Z1936 101),(R Z2881 u64 64),(R (R Z3938 u12 12) u76 76)⟩,⟨(R u28 Z1007 28),Z2191,(R u121 Z3137 121),(R u28 Z1007 28)⟩,⟨(R u28 Z1291 28),Z2383,Z3412,(R u28 Z1291 28)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u32 (R u28 Z1395 28) 32),Z2416,Z3528⟩,⟨Z502,Z1712,Z2684,Z3826⟩,⟨(R u32 Z791 32),Z2019,(R u57 Z2925 57),Z4034⟩,⟨(R u85 Z1103 85),(R u36 Z2237 36),(R Z3209 u122 122),(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1501 32),(R Z2460 u64 64),Z3652⟩,⟨Z556,(R u36 Z1774 36),Z2790,Z3868⟩,⟨Z922,Z2064,(R u57 Z2952 57),Z4130⟩,⟨(R u85 Z1167 85),Z2335,Z3291,(R u85 Z1167 85)⟩⟩,⟨⟨Z285,Z1544,Z2551,Z3716⟩,⟨Z671,(R u101 Z1891 101),(R Z2830 u53 53),Z3897⟩,⟨Z968,Z2140,(R (R Z3099 u122 122) u123 123),Z968⟩,⟨Z1227,Z2362,Z3327,Z1227⟩⟩,⟨⟨Z429,Z1595,(R u51 Z2618 51),Z3763⟩,⟨Z757,Z1958,Z2889,Z3950⟩,⟨Z1038,Z2195,Z3158,Z1038⟩,⟨Z1313,Z2388,Z3458,Z1313⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1340 u92 92) u122 122),Z2394,Z3500⟩,⟨Z455,(R Z1600 u96 96),(R u51 (R u36 Z2650 36) 51),Z3780⟩,⟨Z769,(R u101 Z1985 101),Z2909,Z3959⟩,⟨(R u85 Z1060 85),(R Z2220 u123 123),(R Z3179 u64 64),(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z70 65),(R u32 (R u28 Z1407 28) 32),Z2425,Z3570⟩,⟨(R Z507 u76 76),(R u36 Z1728 36),Z2753,Z3833⟩,⟨Z807,(R u36 Z2029 36),(R u121 Z2939 121),Z4048⟩,⟨(R u85 Z1112 85),(R (R Z2271 u76 76) u100 100),(R Z3234 u64 64),(R u85 Z1112 85)⟩⟩,⟨⟨Z141,(R u32 Z1511 32),Z2471,Z3661⟩,⟨(R Z561 u76 76),(R (R (R Z1814 u97 97) u100 100) u115 115),Z2797,Z3877⟩,⟨Z927,(R u57 Z2080 57),(R u57 Z3000 57),Z4140⟩,⟨(R u32 Z1191 32),Z2342,Z3301,(R u32 Z1191 32)⟩⟩,⟨⟨Z333,Z1553,Z2574,Z3724⟩,⟨Z718,(R u37 Z1910 37),(R (R Z2855 u115 115) u117 117),(R (R Z3924 u12 12) u76 76)⟩,⟨(R u28 Z991 28),(R Z2164 u122 122),Z3105,(R u28 Z991 28)⟩,⟨(R u121 Z1265 121),Z2371,Z3337,(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1367,Z2401,Z3508⟩,⟨Z477,(R u32 Z1609 32),(R u51 Z2654 51),Z3786⟩,⟨Z774,(R u101 Z1995 101),(R u57 Z2917 57),Z3972⟩,⟨Z1076,Z2224,Z3183,Z1076⟩⟩,⟨⟨(R u1 Z90 1),Z1470,Z2429,Z3596⟩,⟨Z531,Z1758,Z2767,Z3859⟩,⟨Z883,Z2047,(R u121 Z2943 121),Z4062⟩,⟨(R u21 Z1133 21),(R u101 Z2311 101),Z3253,(R u21 Z1133 21)⟩⟩,⟨⟨(R u36 Z160 36),(R u32 Z1516 32),Z2483,Z3670⟩,⟨Z630,(R u36 Z1829 36),(R u51 Z2811 51),Z3881⟩,⟨Z936,(R u121 Z2102 121),(R u57 Z3011 57),Z4147⟩,⟨Z1205,Z2346,(R Z3314 u96 96),Z1205⟩⟩,⟨⟨Z401,(R u32 Z1562 32),(R Z2588 u122 122),Z3752⟩,⟨Z723,(R u101 Z1932 101),Z2869,(R (R Z3932 u12 12) u76 76)⟩,⟨(R u28 Z1000 28),(R Z2169 u122 122),(R u57 Z3117 57),(R u28 Z1000 28)⟩,⟨(R u121 Z1277 121),Z2375,Z3352,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1390 u92 92) u123 123),Z2413,Z3521⟩,⟨Z491,(R u32 (R u28 Z1618 28) 32),(R u36 Z2659 36),Z3810⟩,⟨(R u32 Z785 32),Z2011,(R u57 Z2922 57),Z4017⟩,⟨(R u21 Z1085 21),Z2229,(R Z3205 u122 122),(R u21 Z1085 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1488 85),(R Z2456 u64 64),Z3616⟩,⟨Z551,(R u36 Z1770 36),(R Z2776 u53 53),Z3863⟩,⟨(R Z906 u17 17),Z2057,(R u57 Z2948 57),Z4121⟩,⟨(R u85 Z1156 85),Z2330,(R Z3260 u123 123),(R u85 Z1156 85)⟩⟩,⟨⟨Z247,Z1533,(R (R (R (R Z2537 u81 81) u97 97) u115 115) u117 117),Z3712⟩,⟨Z648,(R u36 Z1844 36),Z2815,Z3885⟩,⟨(R u51 Z956 51),Z2135,(R u57 Z3015 57),Z4167⟩,⟨Z1220,Z2358,Z3321,Z1220⟩⟩,⟨⟨Z405,Z1572,(R Z2593 u122 122),Z3760⟩,⟨Z740,(R u101 Z1937 101),(R Z2884 u64 64),(R (R Z3939 u12 12) u76 76)⟩,⟨Z1012,Z2192,(R u121 Z3138 121),Z1012⟩,⟨Z1296,Z2385,Z3424,Z1296⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u28 Z1398 28),Z2418,Z3550⟩,⟨Z503,(R u36 Z1723 36),Z2686,Z3827⟩,⟨(R u32 Z793 32),(R u36 Z2022 36),(R u57 Z2926 57),Z4041⟩,⟨(R u85 Z1104 85),Z2250,(R Z3210 u122 122),(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1503 32),(R Z2461 u64 64),Z3653⟩,⟨Z557,(R u51 (R u36 Z1775 36) 51),Z2791,Z3873⟩,⟨Z923,(R u57 Z2067 57),(R u57 Z2953 57),Z4132⟩,⟨(R u85 Z1168 85),Z2336,Z3292,(R u85 Z1168 85)⟩⟩,⟨⟨Z287,Z1545,Z2562,Z3718⟩,⟨Z677,(R u101 Z1895 101),Z2840,(R (R Z3918 u12 12) u76 76)⟩,⟨Z970,Z2141,(R (R (R Z3100 u92 92) u122 122) u123 123),Z970⟩,⟨(R Z1230 u96 96),Z2365,Z3328,(R Z1230 u96 96)⟩⟩,⟨⟨(R u65 Z434 65),Z1596,(R u51 Z2619 51),Z3764⟩,⟨Z761,(R u37 Z1959 37),Z2896,Z3951⟩,⟨(R Z1039 u92 92),Z2197,Z3166,(R Z1039 u92 92)⟩,⟨Z1331,Z2389,Z3467,Z1331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1341,Z2398,Z3501⟩,⟨Z459,(R Z1603 u96 96),(R u51 Z2651 51),Z3782⟩,⟨Z771,(R u101 Z1986 101),(R u57 Z2914 57),Z3960⟩,⟨(R u85 Z1062 85),(R Z2221 u123 123),(R Z3180 u64 64),(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u32 (R u28 Z1412 28) 32),Z2426,Z3572⟩,⟨Z512,Z1729,Z2764,Z3835⟩,⟨Z818,(R u36 Z2030 36),(R u121 Z2940 121),Z4049⟩,⟨Z1128,(R u37 Z2278 37),(R Z3235 u64 64),Z1128⟩⟩,⟨⟨(R u36 Z148 36),(R u32 Z1512 32),Z2473,Z3663⟩,⟨Z618,(R (R (R Z1815 u97 97) u100 100) u115 115),(R Z2802 u117 117),Z3878⟩,⟨Z929,(R u121 Z2093 121),(R u57 (R u51 Z3001 51) 57),Z4144⟩,⟨(R u32 Z1197 32),Z2343,Z3302,(R u32 Z1197 32)⟩⟩,⟨⟨Z334,(R u32 Z1557 32),Z2580,Z3735⟩,⟨Z719,(R u37 Z1911 37),(R (R Z2858 u115 115) u117 117),(R (R Z3929 u12 12) u76 76)⟩,⟨Z992,(R Z2166 u122 122),(R u57 Z3106 57),Z992⟩,⟨(R u121 Z1268 121),Z2372,Z3339,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1381,Z2406,Z3510⟩,⟨Z478,(R u32 (R u28 Z1611 28) 32),(R u51 (R u36 Z2655 36) 51),Z3787⟩,⟨Z775,(R u101 Z1996 101),(R u57 Z2919 57),Z3973⟩,⟨(R u21 Z1077 21),(R u36 Z2225 36),(R Z3184 u64 64),(R u21 Z1077 21)⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1475 85),Z2432,Z3613⟩,⟨Z532,(R (R Z1760 u97 97) u100 100),Z2768,Z3860⟩,⟨Z896,Z2051,(R u121 Z2944 121),Z4063⟩,⟨(R u21 Z1140 21),(R u101 Z2317 101),Z3257,(R u21 Z1140 21)⟩⟩,⟨⟨(R Z162 u12 12),Z1519,Z2485,Z3707⟩,⟨(R Z639 u5 5),(R u36 Z1839 36),(R u51 Z2812 51),Z3882⟩,⟨(R u51 Z943 51),(R u121 Z2106 121),(R u57 Z3012 57),Z4162⟩,⟨Z1214,Z2347,Z3317,Z1214⟩⟩,⟨⟨Z402,(R u32 Z1563 32),(R Z2589 u122 122),Z3756⟩,⟨Z724,(R u101 Z1933 101),Z2875,(R (R Z3936 u12 12) u76 76)⟩,⟨(R u28 Z1003 28),Z2170,(R u57 Z3118 57),(R u28 Z1003 28)⟩,⟨Z1288,Z2379,Z3372,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1391 u92 92) u123 123),Z2414,Z3524⟩,⟨Z492,(R u32 (R u28 Z1623 28) 32),(R u36 Z2664 36),Z3816⟩,⟨Z786,(R u36 Z2016 36),(R u57 Z2923 57),Z4018⟩,⟨(R u21 Z1086 21),(R u36 Z2231 36),(R Z3206 u122 122),(R u21 Z1086 21)⟩⟩,⟨⟨(R u65 Z116 65),Z1496,(R Z2458 u64 64),Z3619⟩,⟨Z554,(R u51 (R u36 Z1771 36) 51),(R Z2777 u53 53),Z3864⟩,⟨Z920,(R Z2058 u100 100),(R u57 Z2949 57),Z4122⟩,⟨(R u85 Z1157 85),Z2332,(R Z3262 u123 123),(R u85 Z1157 85)⟩⟩,⟨⟨(R Z270 u5 5),Z1536,Z2541,Z3713⟩,⟨(R Z665 u69 69),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u51 Z2823 51),Z3886⟩,⟨(R Z957 u17 17),Z2138,Z3052,(R Z957 u17 17)⟩,⟨Z1221,Z2359,Z3322,Z1221⟩⟩,⟨⟨(R u1 Z408 1),Z1591,(R u51 Z2615 51),Z3761⟩,⟨Z743,(R u101 Z1939 101),(R Z2885 u64 64),Z3940⟩,⟨(R Z1036 u92 92),Z2193,(R u121 Z3143 121),(R Z1036 u92 92)⟩,⟨(R u28 Z1300 28),Z2386,Z3447,(R u28 Z1300 28)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u32 (R u28 Z1399 28) 32),Z2420,Z3551⟩,⟨Z504,(R u36 Z1724 36),Z2688,Z3828⟩,⟨(R u32 Z797 32),(R u36 Z2023 36),(R u57 Z2927 57),Z4042⟩,⟨(R u85 Z1107 85),Z2252,Z3211,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u32 Z1504 32),Z2462,Z3654⟩,⟨Z558,(R u51 Z1782 51),Z2792,Z3874⟩,⟨Z924,(R u57 Z2070 57),(R u57 Z2954 57),Z4133⟩,⟨(R u85 Z1169 85),Z2339,Z3293,(R u85 Z1169 85)⟩⟩,⟨⟨Z288,Z1546,Z2563,Z3719⟩,⟨Z684,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2841,(R (R Z3919 u12 12) u76 76)⟩,⟨(R (R Z985 u81 81) u115 115),Z2143,(R (R (R Z3101 u92 92) u122 122) u123 123),(R (R Z985 u81 81) u115 115)⟩,⟨Z1235,Z2367,Z3331,Z1235⟩⟩,⟨⟨(R u65 Z441 65),Z1597,Z2647,Z3775⟩,⟨Z762,(R u37 Z1960 37),Z2900,Z3952⟩,⟨(R Z1040 u92 92),Z2203,Z3175,(R Z1040 u92 92)⟩,⟨(R (R Z1336 u92 92) u122 122),Z2390,Z3475,(R (R Z1336 u92 92) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u28 Z1346 28),Z2399,Z3505⟩,⟨Z466,(R u32 (R u28 Z1607 28) 32),(R u51 Z2652 51),Z3783⟩,⟨Z772,(R u101 Z1987 101),(R u57 Z2915 57),Z3964⟩,⟨(R u85 Z1066 85),(R Z2222 u123 123),(R Z3181 u64 64),(R u85 Z1066 85)⟩⟩,⟨⟨Z87,(R u28 (R Z1418 u12 12) 28),Z2427,Z3583⟩,⟨Z528,Z1755,Z2765,Z3854⟩,⟨(R (R Z824 u76 76) u96 96),Z2045,(R u121 Z2941 121),Z4056⟩,⟨(R u21 Z1130 21),(R u37 Z2290 37),(R Z3236 u64 64),(R u21 Z1130 21)⟩⟩,⟨⟨(R u36 Z151 36),(R u32 Z1513 32),Z2480,Z3665⟩,⟨Z621,(R u36 Z1819 36),(R Z2803 u117 117),Z3879⟩,⟨(R Z932 u81 81),(R u121 Z2096 121),(R u57 Z3002 57),Z4145⟩,⟨(R u32 Z1200 32),Z2344,Z3304,(R u32 Z1200 32)⟩⟩,⟨⟨Z335,(R u32 Z1559 32),Z2583,Z3737⟩,⟨Z720,(R u37 Z1913 37),Z2859,(R (R Z3930 u12 12) u76 76)⟩,⟨(R u28 Z994 28),(R Z2167 u122 122),(R u57 Z3111 57),(R u28 Z994 28)⟩,⟨(R u121 Z1271 121),Z2373,Z3341,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1384,Z2409,Z3512⟩,⟨Z479,(R u32 (R u28 Z1612 28) 32),(R u51 (R u36 Z2657 36) 51),Z3789⟩,⟨Z777,(R u101 Z2000 101),(R u57 Z2920 57),Z3977⟩,⟨(R u21 Z1080 21),Z2226,Z3199,(R u21 Z1080 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1481 85),Z2435,Z3614⟩,⟨(R Z533 u12 12),(R (R Z1761 u97 97) u100 100),Z2770,Z3861⟩,⟨Z901,Z2052,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4114⟩,⟨(R u21 Z1142 21),Z2325,(R Z3258 u123 123),(R u21 Z1142 21)⟩⟩,⟨⟨Z173,Z1520,Z2488,Z3708⟩,⟨Z645,(R u36 Z1842 36),(R u51 Z2813 51),Z3883⟩,⟨(R u51 Z945 51),(R Z2112 u97 97),(R u57 (R u51 Z3013 51) 57),Z4163⟩,⟨Z1215,Z2348,Z3318,Z1215⟩⟩,⟨⟨Z403,Z1569,(R Z2591 u122 122),Z3758⟩,⟨Z731,(R u101 Z1934 101),(R Z2880 u64 64),(R (R Z3937 u12 12) u76 76)⟩,⟨(R u28 Z1006 28),Z2188,(R u121 Z3132 121),(R u28 Z1006 28)⟩,⟨(R u28 Z1290 28),Z2382,Z3410,(R u28 Z1290 28)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z1392 u92 92) u123 123),Z2415,Z3525⟩,⟨Z495,(R (R u32 Z1630 32) u64 64),(R u36 Z2666 36),Z3820⟩,⟨(R u32 Z787 32),(R u36 Z2017 36),(R u57 Z2924 57),Z4031⟩,⟨Z1102,(R u36 Z2234 36),(R Z3207 u122 122),Z1102⟩⟩,⟨⟨(R u65 Z117 65),Z1500,(R Z2459 u64 64),Z3620⟩,⟨Z555,(R u51 (R u36 Z1773 36) 51),(R Z2778 u53 53),Z3866⟩,⟨Z921,(R Z2060 u100 100),(R u57 Z2951 57),Z4129⟩,⟨(R u85 Z1166 85),Z2333,(R Z3263 u123 123),(R u85 Z1166 85)⟩⟩,⟨⟨Z284,Z1543,Z2548,Z3715⟩,⟨(R Z670 u69 69),(R u101 Z1889 101),(R u51 Z2824 51),(R (R Z3895 u12 12) u76 76)⟩,⟨Z967,Z2139,(R Z3073 u64 64),Z967⟩,⟨Z1224,Z2361,Z3325,Z1224⟩⟩,⟨⟨(R u1 Z411 1),Z1592,(R u51 Z2616 51),Z3762⟩,⟨Z747,(R u101 Z1941 101),Z2886,Z3945⟩,⟨(R Z1037 u92 92),Z2194,(R u121 Z3144 121),(R Z1037 u92 92)⟩,⟨(R u28 Z1302 28),Z2387,Z3454,(R u28 Z1302 28)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u32 (R u28 Z1401 28) 32),Z2421,Z3566⟩,⟨Z505,(R u36 Z1726 36),Z2691,Z3829⟩,⟨(R Z799 u12 12),Z2025,(R u57 Z2928 57),Z4046⟩,⟨(R u85 Z1109 85),Z2255,(R Z3232 u64 64),(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1507,Z2467,Z3656⟩,⟨(R Z559 u76 76),(R u51 Z1785 51),Z2793,Z3875⟩,⟨Z925,(R u57 Z2074 57),(R u57 Z2955 57),Z4137⟩,⟨(R u85 Z1170 85),Z2340,Z3295,(R u85 Z1170 85)⟩⟩,⟨⟨(R Z298 u69 69),(R Z1548 u96 96),Z2565,Z3721⟩,⟨Z694,(R u37 Z1907 37),Z2842,(R (R Z3922 u12 12) u76 76)⟩,⟨(R (R Z988 u81 81) u115 115),Z2156,(R (R (R Z3102 u92 92) u122 122) u123 123),(R (R Z988 u81 81) u115 115)⟩,⟨(R u57 Z1242 57),Z2368,Z3333,(R u57 Z1242 57)⟩⟩,⟨⟨(R u65 Z443 65),Z1598,(R u51 Z2648 51),Z3776⟩,⟨Z763,(R u37 Z1969 37),Z2907,Z3953⟩,⟨(R Z1041 u92 92),(R Z2217 u123 123),Z3176,(R Z1041 u92 92)⟩,⟨(R (R Z1337 u92 92) u122 122),Z2391,Z3491,(R (R Z1337 u92 92) u122 122)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
