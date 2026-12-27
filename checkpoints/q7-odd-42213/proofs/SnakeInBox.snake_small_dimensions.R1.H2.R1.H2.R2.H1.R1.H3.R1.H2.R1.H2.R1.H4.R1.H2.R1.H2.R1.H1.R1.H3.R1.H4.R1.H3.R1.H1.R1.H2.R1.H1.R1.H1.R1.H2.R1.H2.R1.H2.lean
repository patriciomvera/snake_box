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
private def s2715734 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17046683683) (lf 57349) (lf 57349)) (lf 1433647) (lf 6510288981) (lf 16980599003)) (node (node (lf 112710479126669) (lf 15772319828) (lf 112710479126669) (lf 112710479126669)) (lf 16845889723) (lf 53332690034719) (lf 3547567)) (node (lf 1543675913) (lf 581639) (lf 125909316706469) (lf 3391835)) (node (lf 303139) (lf 7583965261) (lf 140203907735759) (lf 131951059927056))) (node (node (node (lf 4630585349) (lf 1491124) (lf 4630585349) (lf 4630585349)) (lf 16040583343) (lf 14967087323) (lf 141304224653501)) (node (node (lf 114908697043081) (lf 131956428636256) (lf 114908697043081) (lf 114908697043081)) (lf 1135011022429847708) (lf 123710025195735) (lf 3522847)) (node (lf 981886983818403986) (lf 1679555) (lf 13208400242011785445414) (lf 3506533)) (node (lf 99517413499013) (lf 5704933395) (lf 141303419347177) (lf 10469859356))) (node (node (node (lf 2617319431) (lf 14362787926) (lf 2617319431) (lf 2617319431)) (lf 1378133375235407890) (lf 68725987057741) (lf 141304358756543)) (node (node (lf 1946329107) (lf 17046683755) (lf 1946329107) (lf 1946329107)) (lf 4228358193) (lf 9371954918371161194702) (lf 3277107)) (node (lf 1302559) (lf 7315628109) (lf 1941739) (lf 3506545)) (node (lf 128104984289445) (lf 102762974726248130400518164) (lf 1007715) (lf 125354929586206))) (node (node (node (lf 7305658333200028598407) (lf 15302418532) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 103366241058964) (lf 123709890928845) (lf 141303956250849)) (node (lf 2080563219) (lf 5704818693) (lf 141302345441441) (lf 3244363)) (node (lf 270367) (lf 5302181903) (lf 132507057823917) (lf 3383707)) (node (lf 1925307) (lf 119311441748119) (lf 1040503) (lf 14228414548)))) (node (node (node (node (lf 1204357) (lf 1376323) (lf 1204357) (lf 1204357)) (lf 7449485359) (lf 123709622509781) (lf 16846119099)) (node (node (lf 43433863667727) (lf 139652204838996) (lf 43433863667727) (lf 43433863667727)) (lf 68723570860061) (lf 69825498701903) (lf 3244301)) (node (lf 172041) (lf 113263053914246) (lf 1062977070778040516) (lf 3318163)) (node (lf 1351843) (lf 7583965201) (lf 1080995317913600174) (lf 86871887822876))) (node (node (node (lf 10000343173) (lf 14362771542) (lf 10000343173) (lf 10000343173)) (lf 7583703087) (lf 16846151899) (lf 1153060609606910140)) (node (node (lf 7674638256168252850312) (lf 15301697636) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8523341855) (lf 140202833862871) (lf 3326245)) (node (lf 85837127663781805736230924) (lf 1794255) (lf 925801) (lf 3457383)) (node (lf 8412526040113556504708) (lf 14698586323) (lf 9445818464107210014896) (lf 138548935098396))) (node (node (node (lf 4765048839) (lf 1925302) (lf 4765048839) (lf 4765048839)) (lf 12550856883) (lf 51132995575837) (lf 1153061709118423230)) (node (node (lf 5704425477) (lf 139654083887216) (lf 5704425477) (lf 5704425477)) (lf 1441185969645944864) (lf 12986944728738600517712) (lf 3440961)) (node (lf 105014166282391) (lf 15906513101) (lf 1941613) (lf 3252619)) (node (lf 1044931881915957384) (lf 119311307415701) (lf 679987) (lf 16644292638))) (node (node (node (lf 73733) (lf 16107044931) (lf 73733) (lf 73733)) (lf 104465887019174) (lf 123709890863261) (lf 3162371)) (node (lf 5838659591) (lf 97926681115943859833552900) (lf 9445746397715736690848) (lf 3375445)) (node (lf 6509830173) (lf 14966989007) (lf 139104127590573) (lf 3506559)) (node (lf 7315267629) (lf 999917878962176198) (lf 140754200363224) (lf 15033720928)))) (node (node (node (node (lf 1335431) (lf 15033761888) (lf 1335431) (lf 1335431)) (lf 7449468943) (lf 123159866687700) (lf 14020088513050675347548)) (node (node (lf 113810124972175) (lf 15772336214) (lf 113810124972175) (lf 113810124972175)) (lf 103916399665309) (lf 52232909938719) (lf 3375385)) (node (lf 50029859676187) (lf 7047094341) (lf 1062977070777794724) (lf 3473761)) (node (lf 1351717) (lf 132505178595473) (lf 62129856716849) (lf 12080873500))) (node (node (node (lf 11074117765) (lf 1925300) (lf 11074117765) (lf 11074117765)) (lf 97318524493969) (lf 53332555817045) (lf 2089087)) (node (node (lf 1812111379) (lf 138553766936676) (lf 1812111379) (lf 1812111379)) (lf 140200551866527) (lf 140202833862815) (lf 3326247)) (node (lf 103914654638229) (lf 1053962173398220994) (lf 136904835899561) (lf 3342701)) (node (lf 96218610196615) (lf 14698569875) (lf 9445818463007429755056) (lf 11275583518))) (node (node (node (lf 11208302727) (lf 17047142526) (lf 11208302727) (lf 11208302727)) (lf 103915996995749) (lf 105181121531399715726917660) (lf 141304359002353)) (node (lf 117110136283283) (lf 1614019) (lf 12986944727638820388896) (lf 3178821)) (node (lf 122606218076311) (lf 13758931085) (lf 68727060930637) (lf 3375485)) (node (lf 1433773) (lf 990909030104334484) (lf 2056371) (lf 1376419))) (node (node (node (lf 79174032212100) (lf 16912449603) (lf 79174032212100) (lf 79174032212100)) (lf 1531963) (lf 139103053717661) (lf 3252619)) (node (lf 118209782145171) (lf 954875284410613892) (lf 1876069) (lf 3490133)) (node (lf 794657) (lf 13893165199) (lf 1957999) (lf 11275468816)) (node (lf 12685025453) (lf 999917328870719638) (lf 140754200363224) (lf 1335403)))) (node (node (node (node (lf 873787397950718084) (lf 16107503728) (lf 873787397950718084) (lf 873787397950718084)) (lf 12819226791) (lf 6241869851) (lf 114852565098911132447113276)) (node (node (lf 44531361898505) (lf 139652339056726) (lf 44531361898505) (lf 44531361898505)) (lf 139100905971885) (lf 69825364418591) (lf 3277083)) (node (lf 102815008792731) (lf 12101532535098593296392) (lf 13208400242012188327974) (lf 3375461)) (node (lf 125905692598437) (lf 1080978823360118928) (lf 13577312605488510992432) (lf 116558702215196))) (node (node (node (lf 13221798021) (lf 17047126142) (lf 13221798021) (lf 13221798021)) (lf 132503030833321) (lf 51133398294557) (lf 14093884496544365527102)) (node (node (lf 10403111059) (lf 2031723) (lf 10403111059) (lf 10403111059)) (lf 140200551768223) (lf 140202699579599) (lf 3326251)) (node (lf 8117288054694580748428) (lf 5436448781) (lf 893035) (lf 3408241)) (node (lf 819750800901554310) (lf 102762089264516544363790356) (lf 958547) (lf 13087522846))) (node (node (node (lf 13355835527) (lf 14362894422) (lf 13355835527) (lf 13355835527)) (lf 103366241173668) (lf 123709890977949) (lf 141304358904033)) (node (lf 117110136283269) (lf 1613893) (lf 141302345490641) (lf 3457353)) (node (lf 8191210140627843104910) (lf 6376005711) (lf 110016382146554406048989228) (lf 3473789)) (node (lf 1433763) (lf 103366625961301253300994070) (lf 137454121795762) (lf 1491107))) (node (node (node (lf 42333143932933) (lf 117661971955796) (lf 42333143932933) (lf 42333143932933)) (lf 12819341499) (lf 9298154428528259072156) (lf 3350935)) (node (lf 118209782145159) (lf 5839118407) (lf 107598382910851810972958756) (lf 3424599)) (node (lf 123705863954577) (lf 1712209) (lf 69826572574767) (lf 116557896908816)) (node (lf 15906218149) (lf 5973401685) (lf 8389615675) (lf 2031651))))) (node (node (node (node (node (lf 155653) (lf 17046986878) (lf 155653) (lf 155653)) (lf 3288719399) (lf 6510288981) (lf 16980598971)) (node (node (lf 95118293049477) (lf 131955623329876) (lf 95118293049477) (lf 95118293049477)) (lf 9224227824150620029082) (lf 53332690001999) (lf 3358983)) (node (lf 188437) (lf 5839118407) (lf 130307766132901) (lf 3178845)) (node (lf 319523) (lf 62128917192781) (lf 140203907735727) (lf 16644177936))) (node (node (node (lf 2483134469) (lf 1474627) (lf 2483134469) (lf 2483134469)) (lf 16040452239) (lf 16846135515) (lf 141304224522429)) (node (node (lf 6493974569610265067656) (lf 16644833376) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1564735) (lf 140202833862875) (lf 3178789)) (node (lf 981886983952621714) (lf 1794253) (lf 1908841) (lf 3359079)) (node (lf 125906229502117) (lf 6107619411) (lf 141303419347121) (lf 15771861020))) (node (node (node (lf 2617368583) (lf 15033876576) (lf 2617368583) (lf 2617368583)) (lf 12282405043) (lf 53332555702301) (lf 140204578693311)) (node (node (lf 5704425491) (lf 17047576702) (lf 5704425491) (lf 5704425491)) (lf 4228358177) (lf 8265145767599913156766) (lf 3350935)) (node (lf 52228882915351) (lf 7315496973) (lf 1958123) (lf 3359091)) (node (lf 792726454291169416) (lf 119311307530389) (lf 1007699) (lf 10604077086))) (node (node (node (lf 1122313) (lf 1925187) (lf 1122313) (lf 1122313)) (lf 105015642841239) (lf 139103322218709) (lf 1157564759124410592)) (node (lf 5838659603) (lf 6778560517) (lf 9445746397716005191888) (lf 3260747)) (node (lf 6509830175) (lf 7449862223) (lf 139104396091597) (lf 3408255)) (node (lf 1053944579064430754) (lf 122610110881943) (lf 8523800663) (lf 14362001443)))) (node (node (node (node (lf 1335429) (lf 1597608) (lf 1335429) (lf 1335429)) (lf 3154436111) (lf 136903762043093) (lf 9372081034554964132026)) (node (node (lf 9961593105863934074886) (lf 123159664394326) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 8389107757) (lf 53332689936415) (lf 3293455)) (node (lf 10330573015638220111880) (lf 117661100425350) (lf 1062977070778040484) (lf 3375457)) (node (lf 1368227) (lf 62128917192721) (lf 1144045712696787118) (lf 10469269532))) (node (node (node (lf 11074084997) (lf 15033860192) (lf 11074084997) (lf 11074084997)) (lf 7583703085) (lf 14967070875) (lf 1153060609606779068)) (node (node (lf 7674638256168252833928) (lf 15772450916) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 69823216705567) (lf 123710025162911) (lf 3211559)) (node (lf 103914386186389) (lf 1925327) (lf 7584161893) (lf 3506535)) (node (lf 1368103) (lf 14295916691) (lf 8892402629997261095088) (lf 139648446742556))) (node (node (node (lf 79187223900077411688054791) (lf 16107618416) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 12282388627) (lf 68725718556701) (lf 1153061708313116862)) (node (node (lf 46731190509573) (lf 16913465468) (lf 46731190509573) (lf 46731190509573)) (lf 565315) (lf 106389051217826615441096736) (lf 3506497)) (node (lf 122606352326807) (lf 14027432077) (lf 68727060930661) (lf 3449251)) (node (lf 1044931881915941000) (lf 990910679573217476) (lf 111830139851395718072385586) (lf 138549069316126))) (node (node (node (lf 139273) (lf 16107724912) (lf 139273) (lf 139273)) (lf 104465887019158) (lf 139103322218653) (lf 3187075)) (node (lf 10256777031044682629126) (lf 125908377247941) (lf 1859683) (lf 3391829)) (node (lf 6509830173) (lf 16040730831) (lf 130307497500845) (lf 3539327)) (node (lf 7315234853) (lf 999917878962176150) (lf 17181909224) (lf 15301640227)))) (node (node (node (node (lf 1597575) (lf 15302197348) (lf 1597575) (lf 1597575)) (lf 11879702695) (lf 136354476007638) (lf 14020088513050675347516)) (node (node (lf 113811198713999) (lf 131955757547606) (lf 113811198713999) (lf 113811198713999)) (lf 139100906021045) (lf 69825364451359) (lf 3408153)) (node (lf 10404224882845128286226) (lf 5436383241) (lf 7449894983) (lf 3490145)) (node (lf 1315075282931302404) (lf 123709085556881) (lf 62129722695729) (lf 12215091228))) (node (node (node (lf 13221601413) (lf 16107602032) (lf 13221601413) (lf 13221601413)) (lf 132503030849705) (lf 68725987057755) (lf 14093884496544902529118)) (node (node (lf 10134659219) (lf 139653278580836) (lf 10134659219) (lf 10134659219)) (lf 105015642808479) (lf 140202699612375) (lf 3244331)) (node (lf 103914386137229) (lf 1679437) (lf 136905372803241) (lf 3211631)) (node (lf 100616656707719) (lf 8043744303020015894674) (lf 974965) (lf 12080889886))) (node (node (node (lf 13355786375) (lf 14227767363) (lf 13355786375) (lf 13355786375)) (lf 103915996995733) (lf 105181121517887267174711324) (lf 141304359002337)) (node (lf 99516339626117) (lf 1630403) (lf 123710025212121) (lf 3375433)) (node (lf 105014031999119) (lf 15906611405) (lf 68727060930605) (lf 3391869)) (node (lf 1417379) (lf 990910679573102740) (lf 1859795) (lf 1474595))) (node (node (node (lf 92368171745412) (lf 16913031292) (lf 92368171745412) (lf 92368171745412)) (lf 4228358203) (lf 139103053652125) (lf 3260675)) (node (lf 100615985488007) (lf 1026932878448541828) (lf 59930162520101) (lf 3539285)) (node (lf 6509830161) (lf 16040845519) (lf 8523751535) (lf 12080775184)) (node (lf 15906250925) (lf 1777753) (lf 2056315) (lf 1925283)))) (node (node (node (node (lf 1089541) (lf 2031784) (lf 1089541) (lf 1089541)) (lf 11745419407) (lf 6376087579) (lf 14020088509751603462204)) (node (node (lf 26939175837705) (lf 125359358771296) (lf 26939175837705) (lf 26939175837705)) (lf 139100905971869) (lf 69825364353055) (lf 3293467)) (node (lf 120407194837147) (lf 12101532535098593280008) (lf 13208364209916231598118) (lf 3391845)) (node (lf 99517145063557) (lf 1728595) (lf 13577312605488242360368) (lf 117658213859356))) (node (node (node (lf 1105927) (lf 1491011) (lf 1105927) (lf 1105927)) (lf 132503030800529) (lf 53332555767885) (lf 14093884494345342271550)) (node (node (lf 14161207443) (lf 2031851) (lf 14161207443) (lf 14161207443)) (lf 860289795624386718) (lf 122609976598687) (lf 3309873)) (node (lf 8117414157133615939732) (lf 6241755205) (lf 909419) (lf 3441009)) (node (lf 97318121824421) (lf 102762974726248130400632852) (lf 1007735) (lf 116558836432926))) (node (node (node (lf 11208417415) (lf 15033172035) (lf 11208417415) (lf 11208417415)) (lf 103366241173652) (lf 139103053766869) (lf 141304224751857)) (node (lf 954848892909928580) (lf 5704884293) (lf 141302345490593) (lf 3490121)) (node (lf 8191210140627843072142) (lf 7449747535) (lf 110016824881924623630434348) (lf 3506557)) (node (lf 1532079) (lf 103367511432038939215151126) (lf 8389566565) (lf 1597475))) (node (node (node (lf 9887797121270329483268) (lf 123159530176596) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12685107379) (lf 1826911) (lf 3416479)) (node (lf 819742003734659206) (lf 647239) (lf 107598678058756990325784612) (lf 3473751)) (node (lf 123705863938193) (lf 6510223439) (lf 8523735119) (lf 117657408552976)) (node (lf 15906349229) (lf 6510288983) (lf 8523833435) (lf 2031779))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1474728) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4228259887) (lf 729173) (lf 17114816731)) (node (node (lf 112710479093893) (lf 16644735060) (lf 112710479093893) (lf 112710479093893)) (lf 1548349) (lf 69825498701911) (lf 3383707)) (node (lf 188425) (lf 5839052807) (lf 128108474179749) (lf 3277149)) (node (lf 417827) (lf 7584096337) (lf 132507191861423) (lf 138548129792016))) (node (node (node (lf 4630814725) (lf 1597620) (lf 4630814725) (lf 4630814725)) (lf 8781505959783715618958) (lf 14832853147) (lf 139104127525053)) (node (node (lf 7674566190327676371080) (lf 138553498501216) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8523341883) (lf 123710025195679) (lf 3227941)) (node (lf 1286173) (lf 1925325) (lf 7584161893) (lf 3408231)) (node (lf 125906229436549) (lf 5839151123) (lf 141303419314353) (lf 131951865233436))) (node (node (node (lf 2617434119) (lf 15302312036) (lf 2617434119) (lf 2617434119)) (lf 12550840499) (lf 68725987057693) (lf 1153061709118554334)) (node (node (lf 46731190509587) (lf 16644964464) (lf 46731190509587) (lf 46731190509587)) (lf 516145) (lf 9371954918371161129118) (lf 3375425)) (node (lf 86441664369572614550798358) (lf 14027432133) (lf 1925347) (lf 3391859)) (node (lf 1044931881915957412) (lf 121510330785941) (lf 1007667) (lf 15771877406))) (node (node (node (lf 1140924423) (lf 1597547) (lf 1140924423) (lf 1140924423)) (lf 100617327796375) (lf 123709890928797) (lf 1157564759124345056)) (node (lf 2080563207) (lf 55531042086981) (lf 8302034753247350751392) (lf 3293515)) (node (lf 6509830175) (lf 7449731087) (lf 139104396091565) (lf 3441023)) (node (lf 1417261) (lf 119311441649815) (lf 974935) (lf 14362632278)))) (node (node (node (node (lf 1597573) (lf 14228455508) (lf 1597573) (lf 1597573)) (lf 7449468967) (lf 136904298930391) (lf 2072701)) (node (node (lf 87420906365063) (lf 125358687682646) (lf 87420906365063) (lf 87420906365063)) (lf 8389107741) (lf 69825498701855) (lf 3326223)) (node (lf 17044376608787) (lf 5436399685) (lf 1044961022799544484) (lf 3408225)) (node (lf 1466531) (lf 132506252353743) (lf 1974385) (lf 10940022812))) (node (node (node (lf 13221568645) (lf 15302295652) (lf 13221568645) (lf 13221568645)) (lf 7583703057) (lf 9224371956933029675162) (lf 1139548160517701820)) (node (node (lf 1204243) (lf 131956697071716) (lf 1204243) (lf 1204243)) (lf 105015911309471) (lf 140202833862863) (lf 3227943)) (node (lf 103914386186381) (lf 1794243) (lf 136905372803301) (lf 3178861)) (node (lf 1324083581831888902) (lf 14698602707) (lf 9445818464107209818288) (lf 10603487262))) (node (node (node (lf 9597689991) (lf 2031798) (lf 9597689991) (lf 9597689991)) (lf 12550824083) (lf 68725718491165) (lf 1148555359906676926)) (node (node (lf 99516339626131) (lf 17047683198) (lf 99516339626131) (lf 99516339626131)) (lf 581699) (lf 12986944728738600517664) (lf 3522881)) (node (lf 87421577519247) (lf 14832738501) (lf 62129722662989) (lf 3187075)) (node (lf 876603) (lf 990910679573217428) (lf 2056419) (lf 139648580960286))) (node (node (node (lf 92918464454791) (lf 2031683) (lf 92918464454791) (lf 92918464454791)) (lf 100617260679318) (lf 139103053717709) (lf 3195139)) (node (lf 100615985488019) (lf 117111747289221) (lf 827491) (lf 3424597)) (node (lf 270353) (lf 14966972615) (lf 8855504637150434525356) (lf 86871082516496)) (node (lf 7315234829) (lf 972895731106496662) (lf 17181909208) (lf 15302156388)))) (node (node (node (node (lf 1335443) (lf 1376363) (lf 1335443) (lf 1335443)) (lf 12819243183) (lf 136354476007636) (lf 14020088513050675216444)) (node (node (lf 927837191354310790) (lf 16644751446) (lf 927837191354310790) (lf 927837191354310790)) (lf 139100906021021) (lf 69825364418639) (lf 3473689)) (node (lf 10404369013426501148690) (lf 12101532535098593296452) (lf 7449894951) (lf 3514795)) (node (lf 99517413531813) (lf 132505178579089) (lf 62129722499121) (lf 10469531676))) (node (node (node (lf 11074183301) (lf 2031796) (lf 11074183301) (lf 11074183301)) (lf 132503030849681) (lf 53332555816989) (lf 14093884496544902529086)) (node (node (lf 10403094675) (lf 16107044971) (lf 10403094675) (lf 10403094675)) (lf 140200551833775) (lf 122610245099679) (lf 3260715)) (node (lf 121508719730829) (lf 5436448837) (lf 131957033566376) (lf 3285391)) (node (lf 100617059360903) (lf 1744981) (lf 1007733) (lf 12215107614))) (node (node (node (lf 10134610055) (lf 14228676692) (lf 10134610055) (lf 10134610055)) (lf 99517816152213) (lf 123709890978005) (lf 141304358969585)) (node (lf 117108525670533) (lf 1728707) (lf 141302345490653) (lf 3408201)) (node (lf 7010483411371519295630) (lf 1695823) (lf 68726792429645) (lf 3416479)) (node (lf 1532077) (lf 1761367) (lf 1859763) (lf 1474723))) (node (node (node (lf 1155085) (lf 17046683715) (lf 1155085) (lf 1155085)) (lf 4228341811) (lf 8265136760400524181660) (lf 3293443)) (node (lf 118208171532423) (lf 1026937276495052932) (lf 107598678076773038304280644) (lf 3359063)) (node (lf 88521357631633) (lf 16040714383) (lf 7584211023) (lf 12214992912)) (node (lf 12684992677) (lf 53332287348821) (lf 8523849851) (lf 16107044899)))) (node (node (node (node (lf 872488965) (lf 16912810108) (lf 872488965) (lf 872488965)) (lf 16040452263) (lf 8255135771) (lf 141304224768221)) (node (node (lf 44533509398541) (lf 15033262176) (lf 44533509398541) (lf 44533509398541)) (lf 139100905906333) (lf 105785658228184424664121374) (lf 3391773)) (node (lf 102814874558611) (lf 12175328519692063703106) (lf 13208400238713250562086) (lf 3424613)) (node (lf 125906229469349) (lf 5839167571) (lf 13577312604388730732592) (lf 123155772080156))) (node (node (node (lf 1006706695) (lf 1597622) (lf 1006706695) (lf 1006706695)) (lf 1080961229026328744) (lf 68725987057749) (lf 141304358985951)) (node (node (lf 7748434236364146507923) (lf 16912449643) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1144019321196232862) (lf 140202699579551) (lf 3326257)) (node (lf 8117414157133615939724) (lf 7315497029) (lf 876643) (lf 3457393)) (node (lf 128104447402149) (lf 102762974708232082422267924) (lf 974947) (lf 117658348077086))) (node (node (node (lf 13355901063) (lf 15033983072) (lf 13355901063) (lf 13355901063)) (lf 99517749035156) (lf 121510733455517) (lf 141304224751841)) (node (lf 954862087049461892) (lf 6778626117) (lf 141302345474265) (lf 3162443)) (node (lf 8191210140077751713934) (lf 6375989319) (lf 110016824868412175078228012) (lf 3539325)) (node (lf 1925295) (lf 103367511405016791359471638) (lf 8389566549) (lf 1597603))) (node (node (node (lf 86321394720901) (lf 125358553464916) (lf 86321394720901) (lf 86321394720901)) (lf 12685107355) (lf 53332690034775) (lf 3449251)) (node (lf 963857191810515078) (lf 712775) (lf 107598678076773038304034852) (lf 3490135)) (node (lf 123156108132508) (lf 7583965263) (lf 8523735087) (lf 123154966773776)) (node (lf 15906218125) (lf 6510288983) (lf 8523833403) (lf 16912449571))))) (node (node (node (node (node (lf 1106053) (lf 1491112) (lf 1106053) (lf 1106053)) (lf 3288719375) (lf 794713) (lf 17114816699)) (node (node (lf 918828892453707908) (lf 138552693194836) (lf 918828892453707908) (lf 918828892453707908)) (lf 8389107771) (lf 53332690001951) (lf 3178765)) (node (lf 2214764553) (lf 118211393151111) (lf 130307497435301) (lf 3211615)) (node (lf 811043) (lf 6510223377) (lf 140203773255855) (lf 139647641436176))) (node (node (node (lf 9463472261) (lf 14228553812) (lf 9463472261) (lf 9463472261)) (lf 1450033) (lf 14967070931) (lf 1153060609606910172)) (node (node (lf 7674638256168252850316) (lf 139653010145376) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8523341871) (lf 123710025162959) (lf 3309861)) (node (lf 85837127663781805736280084) (lf 1695939) (lf 860261) (lf 3424615)) (node (lf 8412490009117514285188) (lf 14430150867) (lf 9445818464107210014928) (lf 16644276252))) (node (node (node (lf 4764917767) (lf 1491051) (lf 4764917767) (lf 4764917767)) (lf 12148170899) (lf 68725718556749) (lf 1153061709118554302)) (node (node (lf 5704491029) (lf 138554572243056) (lf 5704491029) (lf 5704491029)) (lf 499761) (lf 1843297) (lf 3408193)) (node (lf 86441664369572614550765582) (lf 14832771277) (lf 2056427) (lf 3506547)) (node (lf 1044928033423917192) (lf 121510599237781) (lf 811091) (lf 131951999451166))) (node (node (node (lf 73735) (lf 1925315) (lf 73735) (lf 73735)) (lf 105015642742935) (lf 139103322218701) (lf 1157563659344281824)) (node (lf 5838725143) (lf 55531042021381) (lf 9445746397716005126304) (lf 3342667)) (node (lf 270365) (lf 14027448519) (lf 139104127590605) (lf 3473791)) (node (lf 4094042157) (lf 122609976631447) (lf 141303956185305) (lf 15033172003)))) (node (node (node (node (lf 1204359) (lf 14362673238) (lf 1204359) (lf 1204359)) (lf 7449600047) (lf 136904298930389) (lf 68726792364093)) (node (node (lf 96217938927759) (lf 14362173526) (lf 96217938927759) (lf 96217938927759)) (lf 68723570745373) (lf 69825364451415) (lf 3326231)) (node (lf 32437673631771) (lf 5436399625) (lf 1062975421309026468) (lf 3440993)) (node (lf 1859747) (lf 123709085573265) (lf 62129856946257) (lf 11275567132))) (node (node (node (lf 10000375941) (lf 1474667) (lf 10000375941) (lf 10000375941)) (lf 11216124826914795126800) (lf 1810525) (lf 1153060608667254972)) (node (node (lf 1543675923) (lf 16644866148) (lf 1543675923) (lf 1543675923)) (lf 140200551866551) (lf 123710025097375) (lf 3309863)) (node (lf 121506572230797) (lf 1925339) (lf 132506789388457) (lf 3309933)) (node (lf 100617059377319) (lf 14430134419) (lf 9445818464106941382832) (lf 10940039198))) (node (node (node (lf 10134560903) (lf 16912924796) (lf 10134560903) (lf 10134560903)) (lf 6863008549520194945170) (lf 105180088500219139439820828) (lf 141304359002361)) (node (node (lf 117108525670547) (lf 139654889193596) (lf 117108525670547) (lf 117108525670547)) (lf 680003) (lf 12986944728738332016672) (lf 3547567)) (node (lf 105014032031895) (lf 15906480325) (lf 62129722662957) (lf 3219847)) (node (lf 10994736881380318609442) (lf 972894631594852500) (lf 2056403) (lf 1376291))) (node (node (node (lf 92918464454789) (lf 2031811) (lf 92918464454789) (lf 92918464454789)) (lf 104465886920854) (lf 121510330736797) (lf 3227907)) (node (lf 118208171532435) (lf 125908377182341) (lf 1053967672365564066) (lf 3473749)) (node (lf 6509830161) (lf 16040714439) (lf 9298240007368015970476) (lf 10939924496)) (node (lf 11879686309) (lf 999917878962077846) (lf 16712007896) (lf 1925155)))) (node (node (node (node (lf 1597587) (lf 1925288) (lf 1597587) (lf 1597587)) (lf 16040468655) (lf 6376104027) (lf 14020088513050138345532)) (node (node (lf 26939175854089) (lf 138552827412566) (lf 26939175854089) (lf 26939175854089)) (lf 103915996946589) (lf 52232641437727) (lf 3522841)) (node (lf 87421711769747) (lf 12101532535097922191368) (lf 13208400242012188328006) (lf 3539297)) (node (lf 95119098552453) (lf 132506252353681) (lf 13577312605488510992464) (lf 13087506460))) (node (node (node (lf 13221666949) (lf 16912908412) (lf 13221666949) (lf 13221666949)) (lf 97318390276241) (lf 68725718605909) (lf 14093884496544902398014)) (node (node (lf 14161191059) (lf 16108052592) (lf 14161191059) (lf 14161191059)) (lf 140200551833759) (lf 140202699612319) (lf 3309867)) (node (lf 6936696433977169445004) (lf 6241787981) (lf 1925227) (lf 3375473)) (node (lf 783718705347707014) (lf 102762974726248130400632900) (lf 958563) (lf 10603749406))) (node (node (node (lf 11208351879) (lf 14362001475) (lf 11208351879) (lf 11208351879)) (lf 103915996881045) (lf 139103322218715) (lf 141304358969569)) (node (lf 117110136348821) (lf 1859779) (lf 123710025179345) (lf 3424585)) (node (lf 8191075032088930599054) (lf 5436465223) (lf 68726792429613) (lf 3441021)) (node (lf 1925293) (lf 103367511432038939215151174) (lf 1728691) (lf 1490979))) (node (node (node (lf 24740957921293) (lf 17047249022) (lf 24740957921293) (lf 24740957921293)) (lf 8254873627) (lf 9298167940976811278492) (lf 3326211)) (node (lf 118209782210711) (lf 1630279) (lf 107598678076773038304280612) (lf 3408215)) (node (lf 123705863954589) (lf 8781650092566125265038) (lf 7584210991) (lf 13087408144)) (node (lf 11611185293) (lf 5973401685) (lf 8389615707) (lf 16107462768)))) (node (node (node (node (lf 2483101701) (lf 17047027838) (lf 2483101701) (lf 2483101701)) (lf 12819226767) (lf 104576584825608357357961242) (lf 141304224768189)) (node (node (lf 97316510998665) (lf 15772418144) (lf 97316510998665) (lf 97316510998665)) (lf 1135011022429913260) (lf 105785658223678075989245982) (lf 3522845)) (node (lf 120407060603027) (lf 1695949) (lf 13208400242012188098598) (lf 3457381)) (node (lf 125905424130181) (lf 6107603027) (lf 132507192107241) (lf 125354795368476))) (node (node (node (lf 1543577607) (lf 14228570196) (lf 1543577607) (lf 1543577607)) (lf 1466419) (lf 53332555767837) (lf 141304358985919)) (node (node (lf 1220629) (lf 16913358972) (lf 1220629) (lf 1220629)) (lf 516157) (lf 140202699514015) (lf 3227955)) (node (lf 8117414157133615890572) (lf 5167947789) (lf 1007723) (lf 3482023)) (node (lf 128104984289447) (lf 102762974726246480931749908) (lf 974931) (lf 123155906297886))) (node (node (node (lf 13356032135) (lf 15301640259) (lf 13356032135) (lf 13356032135)) (lf 846776247694688404) (lf 139103053766813) (lf 141304224686305)) (node (lf 1237015) (lf 6778691653) (lf 141302345441489) (lf 3195211)) (node (lf 1318945) (lf 7449731143) (lf 139104396091621) (lf 3359103)) (node (lf 1532067) (lf 103367511432038939215052822) (lf 7852564565) (lf 14227767331))) (node (node (node (lf 95118293082253) (lf 14227955796) (lf 95118293082253) (lf 95118293082253)) (lf 16845873339) (lf 69825498701915) (lf 3482023)) (node (lf 2214780949) (lf 5839052807) (lf 128108474425509) (lf 3539287)) (node (lf 1335331) (lf 6510223437) (lf 110621361578709332567638062) (lf 125353990062096)) (node (lf 8707709976289488437388) (lf 729175) (lf 17114833147) (lf 16912769148))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x234617e83fb07ad 0x234e181848307ad 0x34c0d0829704c1 0x2356121826a8343) (w 0x235e069819b04c1 0xf6a46cc5f50c6d 0x7dc09b48db873a 0x170c1db48dd83ea)) (q (w 0x1d5c37788df8c22 0x1c7438f867d0cfe 0x152c16f852b09fa 0x16fc2e186368cff) (w 0x238e3aa871a91c3 0x16fc1ec48e58e72 0x121c1fe83d987be 0x239e3b086f487bf))) (q (q (w 0x1d543a948e98da6 0x1844476c70d11d7 0x1104478c4cd11df 0x15cc31a48f38aaa) (w 0x157c01b82f291eb 0x180431383cb079a 0x9f409148f78752 0x189a13ec139027e)) (q (w 0xfdc1dd48f98bfe 0x1d7a47ec39d11f7 0x24063a888ff8ec2 0x178c24c86150c6e) (w 0x33409b49038bea 0x23ac39c4905822e 0x24262cb8611120f 0x48612582490241)))) (q (q (q (w 0x23e21efc0e707bd 0x13b428b490b8c9e 0x1a763aa869c921b 0x243e37a87610dd1) (w 0x18aa488c74f0dbd 0x1d8438549138bfe 0x133c48bc75f122b 0x1a143a185ca9233)) (q (w 0x1ca439f86fa8e87 0x247615b826e9237 0x9aa48fc5c709f5 0x1d543754921856e) (w 0x1bd2492c70d1247 0x249e1eb8915922a 0x1b2c389c7150e25 0x452365c2c9099e))) (q (q (w 0x1bb208ac41d04ee 0x12ac1f542778e96 0x1bb63ad8614883b 0x78a494c5ff0c51) (w 0x6240ca819d1156 0x24b63b086c49257 0x78a497c7610ea1 0x1d8439b4931832a)) (q (w 0x1b9249ac7231267 0x73c18e86b70e12 0x24e60d9826c926f 0x34449dc24704b5) (w 0x24fe0ca8260927b 0xee61dc85b90781 0x1ae60e786790d71 0x13424a0c3a70799))))) (q (q (q (q (w 0xa6c31549438e1a 0x251e2f188cc928b 0x1a3a4a4c24304b5 0x7bc0f1468f8cf2) (w 0x1fec43780189297 0x14862f0852090df 0x253638f873f0ddd 0x13424a7c4fb077a)) (q (w 0xa6c12d4951924a 0x9ba4aac0d712a7 0xabc0f14957835e 0x256e496875e92b3) (w 0x1bc21e0c9510781 0x193c2f546f18e2a 0x6240c581c692a3 0x257e2a4862e92bb))) (q (q (w 0x18da4b0c7610e45 0x157c2d349638bf6 0x25962eb826c8b4f 0x1d7a35bc6b7039d) (w 0x259e31a89339266 0x10b24b4c1f103c5 0xf6a08fc3b1023e 0x1ee400c43b191c2)) (q (w 0x111409447b98f5e 0x254e121895292d7 0x209a4b6c74b0ead 0x2404309496f8802) (w 0x25ce1a7856e92e3 0x13024bac3f30bdd 0x5541b684c18856 0x2cc00c497782b6)))) (q (q (q (w 0xf2c1e683eb006e 0x108e1d384230852 0x1d94214c74b0df1 0x1b5a4bdc3d712f3) (w 0x25fe387897d8e96 0x260e26789818632 0x19ba4c2c5ff0c89 0x1435989878e92)) (q (w 0x14340fc856e9313 0x7e40e545098a12 0x78a4c5c56f03e6 0x10bc1e8498d8532) (w 0x2636149898c931f 0xc7400289870dc1 0x5740ba8120930f 0x133a090c26b02b6))) (q (q (w 0x23bc264415d8e26 0x264e47686149323 0x1d44309499589a2 0x24c6498825c932f) (w 0x9724ccc5c109ed 0x12141eb499b8486 0x10442f7499d8bc6 0x268603781ca933f)) (q (w 0xa5614a829d03c5 0x133c4d1c9170c6d 0x19da4d2c2a9091a 0x1d3436e46778cf2) (w 0x25ca33cc31d0d0e 0x72c28681f30b46 0x13d2343c19d0a16 0x1c6c1db89738b8e)))))) (q (q (q (q (q (w 0x78a38dc67b0dd6 0x97412d82ad03ea 0x1d424d3c24311aa 0x1c5437e49a991ce) (w 0x24ee066893a8dfb 0x254a4d5c24903c5 0xb0c46c49ad81a6 0x1d443b284cd0c2a)) (q (w 0x1be4342867d0e16 0xe742f183d70dea 0xb0e21e85dd0bea 0x1762089c0b10225) (w 0xe1426746018c02 0x1a1647684d08cfb 0x212a37cc9270999 0x1342493c8450a96))) (q (q (w 0x264c26649af870a 0x26c648a84cc9327 0x184a4d9c60703c5 0x1c5436d49b58aa6) (w 0x1a063408696936f 0x1e4234bc2df076d 0x9dc3ab49b9818e 0xb6430883b91377)) (q (w 0x1774285850d0a92 0x18542e183ba937b 0x19c43378004937f 0x19c614286148cdf) (w 0x20b2161c4850585 0xb7c42249c185be 0x271619e86109387 0x9624e3c0bf0771)))) (q (q (q (w 0xa042ec49c98486 0x27362a588189397 0x18424c4c989039d 0x68c4e449cf8a92) (w 0x274e4bf84d093a3 0x73a4eac2d90a19 0x26ec1dd46b38d66 0x16ec2df861113af)) (q (w 0x170427a49d98bba 0x1b86370831c93b7 0x277614b829103c5 0x151c2e8827f1261) (w 0x277e2e186149263 0x19ec3758753076e 0x1cf639f873c8cf7 0x13442ce87538e22))) (q (q (w 0x13444bf831493c3 0xe1416f852b13c7 0x279e0c8826093cb 0xc524f4c5c709f6) (w 0x22ca4f5c2df0a56 0x231a4f6c8b10c9e 0x23224f7c64f0caa 0x27c64f788cf0cb6)) (q (w 0x181425b811b0859 0x27ce21f83c0896f 0x1b524fac3850781 0xd412d49f791c6) (w 0x27ee0fa825a93f3 0x1b624fec65b0bd5 0x1a5634a89ff8e7e 0xef2500c5690a15))))) (q (q (q (q (w 0x1a4a501c50d05b2 0x19a40024a059246 0x2ec2ec46698cd6 0x26ce2a389b28cd7) (w 0x2672503ca050775 0x191a4d8c4851362 0xe744ce4a098bfe 0x282e21f8792933b)) (q (w 0x1bd2506c0e70f69 0xbbc286492d925a 0x284620585ee941f 0x29a509c1170275) (w 0x24542674a1580fe 0x121440f4a1787b2 0x92c2ec4a19901e 0x45c05e4a1b8756))) (q (q (w 0x10fc3c74a1d819e 0x288608d813a943f 0x1842511c2a90c6d 0xe9c1f54a258a96) (w 0x28a638689ae944f 0x127c18e89110e0d 0x244611682c8893f 0xeca515c1f50541)) (q (w 0xd3c2854a2d8176 0x26ec1db4a2f8a1a 0x1c62518c2df0c36 0x12645114a338ec2) (w 0x28d610d80949447 0x17624b3c9670b31 0xcbc2a28867145a 0x4407e4a2d8a8e)))) (q (q (q (w 0x12641ec4a37802a 0x145a51cc3ff05fa 0x1e4a51dc3dd0b8e 0x10342f64a3d818e) (w 0xef408183dc947f 0x1b6439f86ef0df6 0xe2418c46d9862e 0x290e2b986329483)) (q (w 0x24da522c44b0775 0x1d7a523c10f0222 0x24cc2cd475f9466 0x2816502810a9493) (w 0x17b2525c74b0ec9 0x75411e4a4d881e 0xaf2527c215057a 0x3f2528c1d103aa))) (q (q (w 0x1c72529c009000e 0x27e44e4496d92da 0x12841f449f98486 0xebc1f64a55875a) (w 0x247c1de4a5781e2 0x21ba52cc5df05be 0x243c1dd4a5b81e2 0x1c543954a5d91b6)) (q (w 0x297e25886488e2b 0xef2503ca070215 0x24bc3914a618bbe 0x13b42a585190c26) (w 0x112c4eb86148e47 0x17744ebc5f5125f 0x299648d83dc94c7 0x1c5436d4a678a3e))))))) (q (q (q (q (q (q (w 0x1c562ed87228db7 0x962391c0c714c5 0x29a60ea8245034e 0x1a5618c86950215) (w 0x9b2535c7550e49 0xc5a536c05d00be 0x15f449b4a6f93ee 0x23a418b4a718af6)) (q (w 0x1cee3a5873a91d3 0x29ce28c87270b32 0x29d62fa85730e29 0xfdc47e890f07b9) (w 0x23f61ce85e505fa 0x13b42b9854b14e5 0x29de2e08516921f 0x29e61df89bb0c31))) (q (q (w 0x13da38ec74b0e39 0x253427a4a7b92da 0x29fe088812694fb 0x1c9a540c5490c51) (w 0x1cfc3944a4b9496 0x1bae53586ea8e53 0xe744e083f70779 0x2a0e2a5861294d7)) (q (w 0x225c46784990f95 0x1c7e39f871e950b 0x97412d82791455 0x1b5e39d86d68e7f) (w 0x96a112c08f0449 0x2fc315873b8ba2 0x28ae1db83bd085e 0x6442e88a8109f9)))) (q (q (q (w 0xa0a540c26104b6 0x10245134a878232 0xa40158260944f 0x279e05f89e69513) (w 0x224a545c55f0c51 0x28cc37a4a8d85fa 0xb7c1ee84fb0deb 0x252a519c4ed05fa)) (q (w 0xa144b8494b842a 0x2a462ea8258951f 0x12549c5d504b9 0x1c9428c46778cee) (w 0x2a5e17e851e952b 0xaf254cc5e31445 0x160c0db4a9b84f2 0x240a54ec64704d2))) (q (q (w 0xad44ac49038552 0x2a7e0ed82a092b3 0x972550c19104b9 0x8741344aa3834a) (w 0x17fc15a8647154b 0x235410c826c954f 0x256c31d4aa98486 0x78a4adc5730592)) (q (w 0xc62555c6031552 0xe242b9859b0dae 0x2abe2768518955b 0x2a6e46a8aa91535) (w 0xfaa4fdc9fb04b9 0xa8c1374ab18952 0x27ec4ac4ab38356 0x1b3636786cc956b))))) (q (q (q (q (w 0x56a55bc76b0592 0x2ae6159826f0436 0x235255dc3890b39 0x13b428e4abd92b2) (w 0x25e41ed4abf85fa 0x178c2fa84991446 0x2aa44d38a9a9583 0x2afa561c24304b6)) (q (w 0x17d430a4abf8bca 0x15cc17e8a66958b 0x2a9c4c64ac78bc6 0x28141dc4aa78486) (w 0x1c8e1ce8722940b 0x2b2602880570145 0x36a565c0b70bb1 0x2b3e0078acd800e))) (q (q (w 0x18ea568c05b04d1 0xbf42b9851f1496 0x1d2c3934ad38bc6 0x1d2e1ce8a5c8e4f) (w 0x288a52ec2fd07ad 0x178c15485f5156e 0x1a8636786a095ab 0x18d24b8c97111b1)) (q (w 0x17d45114ad78bea 0x19242c189b29447 0xb7c4584ad98c96 0x2b7624c88d895b7) (w 0x7de01881f7034d 0x7da51ac0571469 0x63412741f78312 0x182e2a3860a849f)))) (q (q (q (w 0x16222c5c5430b15 0xb4c18445898a86 0x13be16b84ee8613 0xbc21d9c2d50765) (w 0xb4417942f185a2 0xbd616882f485e7 0x6da0dcc18b0371 0xb4c18541b78316)) (q (w 0x15b62a0856c8617 0x69a2b7c5410add 0x6240d441a78312 0x252e0c4894a8353) (w 0x156a2aec5390ab9 0x14e42ac455b8a72 0x6b60c181ac8ab3 0xba20c2c1850481))) (q (q (w 0x6040c942418596 0xba629d857e8327 0x2afa2bfc3f51339 0x1794468499d8a4e) (w 0x2afe2f088f491a3 0x28e2469c5e511a5 0x17745224a3981ce 0x288e2f18a22948b)) (q (w 0x262a56ec5e315b9 0x77c534498b8a82 0x1c8e1fc872294d3 0x29d2487c525121d) (w 0xcb447b4a758a4a 0x23ce2ed88f291ef 0x279233fc5db0cfd 0xcb421149e58802)))))) (q (q (q (q (q (w 0xb0e1fa82c28847 0x256a533c5e514cd 0x14a4569495b8bc2 0x2b1e2948ac695a7) (w 0x269a538c53b14e1 0x149438a49a79552 0x2ab62948aac8e2b 0x12519c5e51465)) (q (w 0x19b400246758cea 0x1633980048cdb 0x73a025c6830095 0x1afc0c241cf8d6a) (w 0x61636081848ce7 0xc72341c6dd0639 0x1b8c18e46b58dbe 0x1b06372831c8d7f))) (q (q (w 0x107a18ec6e70639 0x1d142e5441f8e02 0x172e3a385ca8dbb 0x107a025c7610095) (w 0x1d5436e441f8eaa 0x1a7e367869e8dbb 0x19b2341c74d0d05 0x1d3c35a466d8e9e)) (q (w 0x1a963a486a48d6b 0x19ca356c7490d59 0x1cd400246738e92 0x73e39a81ce800b) (w 0x1a2a35fc7350d7d 0x1c2434d468b8e12 0x19d638486748d37 0x1a32360c7090d81)))) (q (q (q (w 0x1b0c354468d8d86 0x1ac636186b08d53 0x6235ec6c30d79 0xc9c00c46c390ce) (w 0xb5616a8018864f 0x62168c2d10031 0x219400c46cf8fb6 0xb4e16980188dbf)) (q (w 0x6216bc2d70031 0xcb400c43218642 0x1b8e4058018865b 0x62372c8610031) (w 0x21cc00c46e790aa 0x1c2643b80188e03 0x6239ac86b0031 0x20f400c474590b2))) (q (q (w 0x1d2642e80188e8f 0x623a6c8250031 0x1e5c00c474f8eee 0x5e00b83308033) (w 0xcc23aac7dd0661 0x4c198400d801a 0xcc63f987548027 0x13ba361c7f30d85)) (q (w 0x5fc36744ef831e 0x1b7e3f886de8d9f 0x1b8a16bc18f05ad 0x1fb437246e38fa2) (w 0x1b9e3f086e68dcb 0x1c22380c7ff0e01 0x1fdc39a47099006 0x1d163f287448e6b))))) (q (q (q (q (w 0x1d223a3c7d90e8d 0x1f543a647498fd2 0x1d3e3b7874e8e9b 0x243a00cc78d0031) (w 0x178453a47558bc2 0x1dbe19188f68ec3 0x1a1a3bbc1651349 0x149c51946878a62)) (q (w 0x27ec01581a68f2f 0x5c43747d984ba 0x1f6e45d800d0026 0x9a23eec5db1505) (w 0x7ec315480b8e7e 0x96a41ec56d104b 0x174430389fb0542 0x674123825c8c0f))) (q (q (w 0x21664ac826a90ab 0x2176116854b1575 0x14e40f4833d126d 0xaea430c4f709f6) (w 0x17fc4c286490442 0xe9417f866e90cb 0x1b0217fc3db07b2 0x20ca24bc4970922)) (q (w 0xb7c45948678ae6 0x21ce0cd825c90d7 0xa343c848778486 0x25940d982d491ef) (w 0x20f641e8626921f 0x5c44d2c407135d 0x28ce1bc80aa935f 0x91453ac03504b1)))) (q (q (q (w 0x17043084a6994d2 0x176c47188eb09ee 0xe841cf89869507 0x2b7e06383b89577) (w 0x2b8621f80c70781 0x27a24e9c9d30635 0x177c1dc83b7017e 0x17b24f4c92311c6)) (q (w 0x17fc3244ae38816 0xd40fc81a695cb 0x18ac2e8825904b6 0x29a412d4ae78c5e) (w 0x11fc4b14a69848a 0x2ba606686e692c7 0x165a575c5d10c59 0x9145434aed8a9a))) (q (q (w 0x15c423d864495df 0xebc07780bc95e3 0x2bce0668117048e 0x258c57ac9170999) (w 0x133257bc43108fe 0x2bee2188af988fe 0x15b257ec4bd15c9 0x23841dd4aff86a6)) (q (w 0x1c34385892311fe 0x180c3154b01899a 0x2be621a8af89607 0x21a0f7c1ef034d) (w 0x35c1e6435186a2 0xd4e1a9862a960b 0x2aa36bc6d70635 0x15242cb4b0780fa)))))))) (q (q (q (q (q (q (q (w 0x13b42b985169613 0x23403f80a29617 0xaae1558636961b 0x2c3e29c853b0b2d) (w 0x6040c384f70fd5 0x2c4e0c889c89623 0x2c563b586a10289 0x134258bc54b09e9)) (q (w 0x184c45e4b19887a 0x1f7258dc5390a7e 0x14fc3084b1d8bea 0x2c862fc8614963f) (w 0x18d252dc0f914b5 0x156a591c2050412 0x156e29c86830e5a 0x2b92112c2b30449))) (q (q (w 0x14f427b472d856e 0x9d433986b2964b 0x19ce29c8b1e84eb 0x147258fc2871641) (w 0xd8c28b4047808e 0x11e022804686c7 0x2c8646784bd0f95 0x114a593c4ed09e9)) (q (w 0x19bc38280c30182 0x18ca060c6e10d7e 0x51a594c53f0a76 0x11a103c205040e) (w 0xadc3e54b2b89da 0x2c9629c8b24965b 0x79e2ab81e70c25 0xb424edc9db0c25)))) (q (q (q (w 0xe9c5824b2f8072 0x2cc62768742960b 0x1b92599c3870635 0x2cd600680170026) (w 0xf4259bc0d90e01 0x2cba59cc3a701ae 0x14f427a4b2f8312 0x17f431a4b3b8a72)) (q (w 0xf3c1a68476967b 0xa642b2892888ef 0x2d0653481e2967f 0x2d0e360872f0ab1) (w 0x1d125a2c651167d 0x224400b800d0026 0x2d261428ac4968f 0x19225a5c5cd0c99))) (q (q (w 0x17fc3288b3f12b2 0x26064c084d0967f 0x2d025a6c39f076d 0x16ec31c4b41931a) (w 0x180c31646398c76 0x2d3e07b87c88c77 0xc5a5a8ca4b0c71 0x25b427a4b5385c6)) (q (w 0x155419a861116ab 0x27a43864b578bb6 0x2d6e392851c96b3 0xb4c305827f13f1) (w 0x176407c80f10846 0x196c32a83eb07d2 0x90c57183a70816 0xf3c1a682f28847))))) (q (q (q (q (w 0x240688b5d879a 0x2bd657a88d896bf 0x9a42c180f9036d 0x2d86121864b11aa) (w 0x2d8e3e5848d119d 0x2d964e489f9034d 0x17625b3c5f51325 0x29445b24b698c86)) (q (w 0xbca54dc8d51536 0xf3c1a68b6b801a 0x11fc3604b6d879a 0x11fc3704b6f8912) (w 0x31c5804b718912 0x102c1e64b73887e 0x238c59d4b75874e 0x2de607b892096ef))) (q (q (w 0x27225bdc64f1251 0x2cbc1e74b7d83f2 0x1524217871a96ff 0x2e062ff8b7b0c56) (w 0x54e0a981490149 0x2c025c1c43d0999 0x62412c4b85887a 0x174412e4b87831a)) (q (w 0x2e2e17b83f09713 0x1c6a5c6c43d109d 0x2e3e2ef843d0a96 0x2e4606b80d90031) (w 0x2e025c9c8e309e9 0x8d40534b818bbe 0x2e5e06882d2972b 0xee25c8c0d11721)))) (q (q (q (w 0x15142774b99924a 0xb5c31e85d89737 0xeea31eca5707d2 0x2e7e2668b9d924a) (w 0x266c4e4829b01b5 0x29d653a825a9743 0x26145d1c2210b11 0xd4c5bd4ba595ca)) (q (w 0x133448b863286a7 0x2e9e2fa8632922f 0x29a5d4c24316f1 0x2a9c5b24bab811e) (w 0x35c4ee825a975b 0x2eb45be8628975f 0x2df632785ff154e 0x2912599c06b1665))) (q (q (w 0x155427a4bad818e 0xbca5d8c5db05ba 0x1bc41db4bb3869e 0x2d5c27a85c30e42) (w 0x237a19ac3350aaa 0x248c2ed855505ca 0xd5c28b4b5791d6 0x1ccc174435b86b6)) (q (w 0x1cce15a826885d3 0x9e0548027014d 0x9a219ac5db0669 0x12cc1f44bb5835e) (w 0x2ee60f58192976f 0xb9e17380c90771 0x170432685710a31 0xb4a5ddc6150be6)))))) (q (q (q (q (q (w 0x118422a80b3001a 0x2ef602e83cb079e 0x2efe1fe84871325 0x18fc5e0c2810c15) (w 0x2f0e05d83b28c7f 0x5be0b78387099d 0x24225e2c0df04dd 0x17b25e3c5730bea)) (q (w 0x23ac3ee4bc98cba 0x2f3632b85ec9797 0x259e2a585f512cd 0x2f3e2af865f0c4d) (w 0x189a5e8c24304d9 0x23fc55f4bd38abe 0x2f5e17e83dc97ab 0x1b5e1c486d710b9))) (q (q (w 0x21762e085c714f1 0x170c39086f1077d 0x176c42e861909ea 0x186617e8aac877f) (w 0x285a42ec2fd1305 0x170c1ed4a7985fa 0x2f6617e83d8955b 0x2f6e266870b11ce)) (q (w 0x2f76266891507b5 0x17b219fc33f0251 0x15cc31c4bdf8cb6 0x27325f1c2a917c3) (w 0x23ac40f861b0caa 0x13344c9870d0bea 0xfac1b68308939b 0x121c1f5880e97cb)))) (q (q (q (w 0xebc4074be788f6 0xfb25f4c48717ce 0x145a5f2c3af17ca 0x20625f5c57505f6) (w 0xe143bb4bed8caa 0xaa42468be097df 0x166c3a984d097e3 0x2fd62b9881e97e7)) (q (w 0x203c16a8a6d07dd 0x11ec2438be717d2 0x14140d34be78fa2 0x14040d34be98072) (w 0x69e12e89fb0bb2 0xbf44688af10a2d 0x1a16342861a8a03 0x2f825fbc5b50c6d))) (q (q (w 0x2fe646886fd0ed2 0x2fee0b28487099d 0xf6a5fec5df0d2d 0xbf41614bff91ce) (w 0x300e29685ea9803 0xc4428e4c058caa 0x23c10980a28623 0x30262f188d8980f)) (q (w 0x2ebc55480df17b1 0x10f4222880d0f1e 0x1f4440b83fd099a 0x2014403824302e2) (w 0x2e0a605c70d0dee 0x302c4074b838806 0x11143c780d716ea 0x203420384cd085e))))) (q (q (q (q (w 0x20140b8870d1706 0x8845524c0b9036 0x3b407986e2954b 0x2b0440987b1034a) (w 0x303606f85b90bb6 0x29c40d285571025 0x18cc60486e3054a 0x1bf43d8876901da)) (q (w 0x20243e783db1582 0x17d42f18aa901be 0x1dc411a85aa981f 0x2fa42f5816f0cca) (w 0xff44cd84c707a2 0x1ec211acb75101e 0xe6c5608c0f01e6 0x30343098549046a))) (q (q (w 0x23ac306881f0bea 0x266c22084331816 0x37c12d828513f6 0x1f445d78aa51552) (w 0xde44038243102e 0x2dd440783fd099e 0x10bc222878f01ae 0x8d60b8881b100a)) (q (w 0x5440a580310271 0xeac32680fd0dc6 0xe145f640318b9e 0xc41e88be90bd6) (w 0x8d415a8269036a 0x27ec4cd8171099e 0x2dd440783fd1552 0x2ebc552842f01ae)))) (q (q (q (w 0x205c3e884450f1e 0x201c40d88050486 0x2dd417e880e8063 0xf6440d880501ae) (w 0xff4018870b11ce 0x2dd4554880f01be 0x11143c780d7175e 0x90c3e88817085e)) (q (w 0xc640d8805100e 0x52e40783f31819 0x5464cd8b75079a 0x13fc1e78a110295) (w 0x117430585d9034e 0xa8440f8aa902a2 0x18340ed824304b6 0x176c40981a503a2))) (q (q (w 0xff4606414b9336 0x52c1d3880f02a3 0x266c12d8285158a 0x206c4038aa90486) (w 0x2b120a5c81f100a 0xa344e4880f02a2 0x1b8c3c782a101f2 0x52c05980d901ae)) (q (w 0x76c0e8860d103e 0x52e40288071552 0x54605980d90dc5 0x2f742dc85c3177d) (w 0x203c3d883fd0bca 0x69e06f80f101da 0x17cc40c86550c8d 0x176c30d86150a96))))))) (q (q (q (q (q (q (w 0x69c37181a51026 0x5444cd825b050a 0x52c15a8269036a 0x90c0b88aa9154a) (w 0x23ac40d8805100e 0x2a720a5c0311816 0x207c2a588190caa 0x9fc2ed8ac50c36)) (q (w 0x1cfc55181e31026 0x1c4fc80d913f6 0x2ebc3c7828d0c1a 0x54640b82430fa2) (w 0xa340b881a70dc5 0x90c3e88baf0f1e 0xc40a58151102e 0x201440d8c0b11d6))) (q (q (w 0x28c3b841a7900e 0x42c113809b8136 0x1b3434080750592 0x133405f87170252) (w 0x5f41fe82a30e7e 0x3cc027880f04d2 0x69c07c805b00aa 0x18340b884c701be)) (q (w 0xa340188c0b0d3a 0x1f440a58baf0f1e 0x201440b88070486 0x42c04b8770834f) (w 0x5f407381471592 0x89c40f89210f62 0x1a8447f82c91812 0x1c5c38586cd0d02)))) (q (q (q (w 0x9b426383fd099a 0x54406886e30546 0x2fc094807511d6 0x18340d388d50e7e) (w 0x2ebc3c7828d02e2 0x201c12187d10296 0xc440d8805102e 0xfb204bcc0b0d3a)) (q (w 0x203c20581b5874e 0x3443718a6d012e 0x5440d388d50e7e 0x205c018814b175e) (w 0x201440382430fa2 0x302c475860d1036 0x3c06d873e8063 0x2e6c5b44097800e))) (q (q (w 0x256440781a307e2 0xeec40f839b073a 0x96c4e480bf1602 0x2aa4151809713ba) (w 0x5c43e8881711aa 0x100c60589230c1a 0xc4406843d0bba 0x201c402824314da)) (q (w 0x207c05f8ab4812f 0xe741518add0776 0x3cc40782690f62 0x205c04b80f900b6) (w 0x201440382430fa2 0x17742018c0b1246 0x2e0c38588ff087a 0x25e0b88031101a))))) (q (q (q (q (w 0x2a9440989cd0c8d 0x1e3c37189dd1546 0xeec40780c701e2 0x16ec2e1895911b6) (w 0x2b1430a881f0be6 0x205c12d89fb050a 0x201440382430fa2 0x302c47589231036)) (q (w 0x239c21e85dd0806 0xc44068b830e16 0x52e06f809702e2 0x1b8c2e1867113f1) (w 0x52c05f80b30776 0x23ac4918805100e 0x10f42ee84031816 0x52e04b8031101a))) (q (q (w 0x5463c780cd0dc5 0x1854142828d13f2 0x177405f83bb0b86 0x96c4ee873e834f) (w 0x52c46a8aa9034e 0x2034201843d012e 0x302c49188eb0062 0x90c3e888170c1a)) (q (w 0x26a018c805100e 0x87c10a82c902fa 0x1d403182a30566 0x26e2f288da812f) (w 0x5f4051806b0ee1 0x84c04d880f01ee 0x25e04b82690436 0x42c094806300ea)))) (q (q (q (w 0x1b34340869f11ce 0x31c26687170e16 0x1e3c0b884c70806 0x2aa406f828512a6) (w 0x205c121825b131a 0x201c3e88031103a 0x188c5ba414b900a 0x37c5ed423595c6)) (q (w 0x1f4440b898d1552 0x90c12d8235101e 0x203411a880f07fa 0xc440e81710296) (w 0x2014403824304b6 0x6ac4ce414b9036 0xacc409872904d2 0xf6c07e85030df6))) (q (q (w 0x173c1cd83ab0c4e 0x207c5f485e307a2 0x27ec4cd8aa70bd6 0x205c4c68aa901be) (w 0x96c11a880f0fa2 0x206c40288070486 0x20641c28a788ce3 0x203c1fe86710cb6)) (q (w 0x10bc21f880d046a 0x263455480df0296 0x205c4a9825b0f1e 0x201c12181710fa2) (w 0xc440e881b100a 0x36406886e28ce3 0x42c04b81288d3b 0x1b34340869f11ce)))))) (q (q (q (q (q (w 0x133406f87170e16 0xa144c6843f1552 0x27e4014802f0f1e 0x131c3e88817135a) (w 0x2074403824302e2 0x203420180bf0062 0xbe40286710d3a 0x2cc55481b704d9)) (q (w 0x90c338802f0dc6 0x2fda017c805100e 0xa8c40f8b010bc2 0x1f4440b88d5157a) (w 0x25e266870b11fe 0x37c07c809b101d 0x1c2c47381a3012e 0xa944c44097899a))) (q (q (w 0xeec58083a1054e 0xb9c2ef81e5103e 0x25c4098b6516fa 0x205c266870d1246) (w 0x1f4440a88090f9e 0x2fc201803b02e2 0x201c1da8ba104ae 0x1c40d8031103a)) (q (w 0x25e402802f001e 0x19c61218ad111a9 0x149455f8a4b0a31 0x6ac27685e10ae6) (w 0x17cc52880f304da 0x207c32d862d1032 0x2d945be8ae703f2 0x90c3e888171026)))) (q (q (q (w 0x19f24c4c6710546 0x27365f887690e26 0x18b43d8855f1032 0x2aa40f18281055a) (w 0x1f440d18959103e 0x14b42d34a79902e 0xde440c85710cb6 0x1da42678bf10c72)) (q (w 0x26c47386fd0e16 0x3e4079880f0f62 0x256440f8a7901be 0x25c21789890346) (w 0x5c43e8881704ae 0x2e8420186710546 0x20744038805076a 0x3c003881b0062))) (q (q (w 0x287c0a54097805e 0x2014403809712a6 0x1dc204bc031103a 0x169e1c3814b8152) (w 0xff417e8a1706f2 0x203c06f804f02fa 0x2aa4159821f042a 0x205c12d898d046a)) (q (w 0x19c40b884c70fa2 0x20344aa881b005e 0x90c018881d012e 0x300a11ac805100e) (w 0xe2c0a54a1f8cb6 0x2a9c315414b86f2 0x2ffa54ec5ff0c9e 0x133c3bb870b0b86))))) (q (q (q (q (w 0x293c0a54ab58bc6 0x8542d3414b8b1a 0x52c40c8a1f1682 0xff45288ab506f2) (w 0x13c40787b102fa 0x37c07c805501e6 0x5c426387d1102e 0x255440d802f0ce2)) (q (w 0xc440e8097101a 0x207c40288070486 0x17bc281862c8297 0x29e40f183f30502) (w 0x26344e489890346 0x205c54e814b1552 0xc440e81710fa2 0x201440d802f0ce2))) (q (q (w 0x13fc277402f900e 0x188c30e89c90bb2 0xf1c1e285ef0bda 0x25c4068235005e) (w 0x90c40b8031103a 0xbe40d8805100e 0x6da018c2df15bd 0x4144c1409780b6)) (q (w 0x16c371414b942e 0x8d613582690166 0x156a1e2c9a30999 0x3a433b41eb83d6) (w 0x1b8418e82ff01c6 0x13be48d851685ff 0x178452144ff87b2 0x13b42ed8b168ab7)))) (q (q (q (w 0xf6448d851c8b4f 0x9ac13480df0356 0x24ce49985968c3b 0x1d2a4aac5730ab6) (w 0x1a744fd49898bc6 0x2ea456c86710822 0x11ec26387d1056e 0x19542f68243005e)) (q (w 0x268e40d8807100a 0xa1414b896b0f1d 0x64c0c880231392 0x1a7c38f86a309f6) (w 0xcd437986ef0d06 0x27ec05f83c10772 0x256421e82df03ca 0x203c2118b61101a))) (q (q (w 0x1ec424384810916 0xfcc27685db1346 0x20745cd88130a46 0x2cfc60285eb0bda) (w 0x205440488170caa 0x5c4017847b0fa2 0x201c40d88050486 0x69c01d8aba866b)) (q (w 0xb8449188eb0776 0x26941e0870d05b6 0x20243e7843d0bba 0x2fc1c28171102a) (w 0x2a9c4e88b7c834f 0x205c4fd81a7103a 0xcd440c82430fa2 0x2b8c406848b07e6))))))))) (q (q (q (q (q (q (q (q (w 0x17b40178487101e 0x108e40d8807100a 0x192c3248aa51365 0x6dc134448192b2) (w 0x1ec415b86711013 0x205c24081d10846 0x90c017847b0fa2 0x2032211c807100a)) (q (w 0x27ec34e896b834e 0x193c40e83351032 0x203c24183fd0846 0x19c4121802f1752) (w 0x206c4038805056e 0x19c412188089347 0x201440382b71013 0x13b453d87dc9487))) (q (q (w 0x6442ed854b0a4a 0x29e6551825d1026 0xa8432680d30be6 0x268c52181db154a) (w 0x3b437189f9050a 0x11ec15b89210ce2 0x201c4028243005e 0x193c40e83351032)) (q (w 0x29e24d1c81b0846 0x27e414282a101a6 0x3c432686e30be6 0x76c15a8aa9154a) (w 0x290e40e824303a2 0x1a744068403034d 0x6dc134895913f6 0x11ec3e888171486)))) (q (q (q (w 0x206440388050486 0x108c327881d066a 0x121c407848b1036 0x69e01789a30f62) (w 0x27ec1f9840b12d5 0x19c407c895917ce 0x122c40781a7000e 0x20744d187b1090e)) (q (w 0xcd440c84230c9e 0x90c01787d1102e 0x69e403881b100a 0x149c19ac2df129d) (w 0x204c211c5df09da 0xa5c4e481910346 0x102c1cd880d01b6 0x29b41f783f107e6))) (q (q (w 0x2fc121800f000e 0x9b415681e3036e 0x3dc5618aa911aa 0x207c50c848d0f62) (w 0x201440d8243034e 0x11ec3e88817100e 0x2eb440e402f805e 0x4241e041a78f1e)) (q (w 0x1ac30c410993a6 0x186620489408917 0x2a8c1e683ab0dc5 0x258451d49418d3a) (w 0x84c0db494f91ce 0x268e3b48c0892d7 0xef250cc6d30631 0x4141ee4a3b94fa))))) (q (q (q (q (w 0x1bbc47389ff062e 0x4161ce83bd0dd2 0x174428f864917e9 0x11ec137826b0356) (w 0x25841ee83d701be 0xbf450c85e511ce 0xadc5fa851e9433 0x39c13687b10356)) (q (w 0x239c4b083dd01be 0xe2450c83190da6 0xfcc2f585230486 0x1ac526880d073a) (w 0x201c2f682fd0bca 0x206c4028a3f101e 0x1b621c4c02f1022 0x14b440985df05be))) (q (q (w 0x179417e83891032 0xfcc2f5852300d6 0x203451f880f073a 0xbc40885ed149a) (w 0x6443cb43899036 0x41405f81031336 0x17941ce85df05be 0x134c4c246d985fa)) (q (w 0x15c42b9881f153a 0x16dc2ee8517103a 0xbf42f287d1102e 0x1b64409852d1032) (w 0x17b41f98a4d101a 0xbc4088a3f101e 0x201440385eb0a46 0x2fc4fd4a199036)))) (q (q (q (w 0x10bc26988fd0902 0xa5c4e84a438486 0x84c03980a893a3 0x135c0db8a3514a6) (w 0x19c413484b1095a 0x27444ac8481157a 0x90c3e8881702f6 0x1b6440983890ee2)) (q (w 0x17b41f98a4d101a 0xbc4088a3f101e 0x201440d85eb0a46 0x2a740d34389900e) (w 0x1f4440b8a430712 0x1ca450c86f71246 0xbf41f983dd0df6 0x2934406839d0bda))) (q (q (w 0x28fc40785e5100e 0xbc408881b100a 0x9a41518abe834f 0x2b1c28b81ab0b82) (w 0x1da40d3881f0ae6 0xf7437d86fd0e52 0xbf42f2839d0486 0x1b64409852d1032)) (q (w 0x17b41f98a4d101a 0xbc4088a3f101e 0x201440385eb0a46 0x274406d41a79036) (w 0x269c007800703c6 0x9b43d881b7055a 0x37c07388d51552 0x205c36c8813034e)))))) (q (q (q (q (q (w 0x17ac29182430fa2 0x20341f98a3f101e 0x201440385ed149a 0x69e40d802f1022) (w 0x96a1c4c2851625 0x201412189f9046a 0x10140184235900e 0x201c40488048063)) (q (w 0x20261ce8ac689af 0x2b4a50cc0d31545 0x203c3d882a90932 0x286437180f101da) (w 0x76c15087611026 0x6ac14284d703a2 0x23543388269046a 0x207c40388050486))) (q (q (w 0x207433088190cae 0x204440d81a70cba 0x103c4a04235805e 0xe74481880d085e) (w 0x1ec41ff8ac1181a 0x37c07880ed101e 0x266c12d8ac3050a 0x205c50c86e3019a)) (q (w 0x195c40f82430fa2 0x201c0d3865d103a 0xbc408881b100a 0x25065ea875089af) (w 0x20342ee844b0c2a 0x1e3c39f828d0d3a 0x2014403824309ae 0x207c2fa86611032)))) (q (q (q (w 0x69c32e881d0cae 0xa8c01788111036 0x3e40da44d7846a 0x6ac079826c836b) (w 0xbf451c851f0f62 0x10a429485730bc2 0x90c55f87650e4e 0x206440384d7100a)) (q (w 0x197440e85f50cc2 0x195c40f82350546 0xbc408881b034e 0x1dc4116859a8d3b) (w 0x147c05483bd061a 0x2fc2ee8405149e 0x12ac0d5805100ae 0x20341cd84db09b2))) (q (q (w 0xfb41f7826d1586 0x203c20680f9036a 0x248c393873d0d3a 0x14a43b187650ece) (w 0x29b42f08573157e 0x90c3e8881709ae 0x198440c8807100a 0x207432b881f0bea)) (q (w 0x204440d81a70cba 0x15e11a82a3005e 0x3e41f784ab1535 0x135e1218a6d081a) (w 0x6ac3b082c70ea9 0x198440c8657103e 0x206c0d3865d103a 0x15c409802f1022))))) (q (q (q (q (w 0x288c5478b6489b3 0x9b407987b114a2 0x90c26b880f09b2 0x207c2fa8807100a) (w 0x152c2ed82350cae 0x198440c80571026 0x206c0d3865d103a 0x250226cc02f1022)) (q (w 0x207c11a82a30bea 0x206432e881d0cae 0xbc40881a70cc2 0x54412d42359036) (w 0x90c142828d13f2 0x197440e8805100e 0xbc408881b034e 0x25cc1de415189b2))) (q (q (w 0x54411a861289b3 0x15c40985db0a96 0x207c40c881d0bea 0x69c32b86610cba) (w 0xbe01788111036 0x15e20082df0771 0x546276852509ed 0x102c07883a716fd)) (q (w 0x8d61d18bdc834f 0x15444d288ed0c35 0xdc1e644db8882 0x5a4268469d8796) (w 0x1dc618483e88eab 0x98412d8247165d 0x10fc1dc478f87a2 0x5ac26647b1818e)))) (q (q (q (w 0x1f461fa8485087e 0x9f2403c39709cd 0x12b43254085810a 0x12c432548118b02) (w 0x206620583ea9027 0x10723afc75f09e9 0x193c572441d881a 0x250620187b091db)) (q (w 0xd341e749739246 0x11dc1e6434d879a 0x28d625c881888ef 0x1332521c30907e1) (w 0x148c2f74a4f82ca 0x29ee32b8a3e94f3 0xfaa547c6570bd5 0x102c568c3e900ba))) (q (q (w 0x19842f44add874e 0x157c2854adf881a 0x2c4e02d83ec95cf 0x239627a88e50b2d) (w 0x17aa58bc5330bd5 0x2e8c3244b3f8a62 0x148c2f54b418c8a 0x2d9618383f096c3)) (q (w 0x10b625186050859 0xd241e585cf0c4d 0xa2c4da4349868a 0x2da60fd856e936b) (w 0x17c25bfc3ad15a1 0x20f22f8c6610a66 0x25f43644ba188ae 0x2e8e48c86388d93))))))) (q (q (q (q (q (q (w 0xe561ca80810155 0x139a5c9cb930ded 0x2efe217847b06f2 0x17aa5eac64f0bd9) (w 0x17c1844bdb8caa 0x14021b6c36d17cf 0x12a432245018bca 0x2fb60ce899a97d3)) (q (w 0x22325fac3c90a19 0x5c3734bf78bca 0x2ffe4408013001a 0x4e2577c2b115dd) (w 0xc72605c4690102 0x17a220bc341082e 0x8340d64c0d881e 0x972607c5170a3a))) (q (q (w 0x245a608c24301ae 0x2faa48bc43d0bea 0xa5431d4beb8a52 0x10f433d463b83c6) (w 0x30564ac8a089827 0x189c0fd827903c5 0xa40e14c178c56 0xeb45db4c19806a)) (q (w 0x88c1ba8588976f 0x1e5e1ce87969837 0x6043308a4d0fbe 0x267448d83d8983b) (w 0x1f9c2428c1f85fa 0x60c3b087f5183a 0xbcc1a285aa983b 0x111414689929843)))) (q (q (q (w 0x30965d7878a9847 0x133414b84450f15 0x1da40ca87131392 0xa8c15688d903c6) (w 0x39c46a8aa90f5a 0xff43f7817f01be 0xbc0b884850bc6 0x1fac2ed8c1c984f)) (q (w 0x35c12d8bed050a 0x2e0c22287df0f16 0x12141fe8243099a 0x3076613802f02e2) (w 0x9a422281af1849 0x16e415182bf158a 0x236c1ed88d90fbe 0x1c2c47588e711fe))) (q (q (w 0x5fc6138c1d0e1a 0x178c1fe82430fde 0x1b3a60ec02f090a 0x26344fc825b0166) (w 0x23543388269035e 0x309612187ef02fe 0x307a613cc1910ed 0x14c424c87eb07fe)) (q (w 0x13c07c81c90fc6 0x307a614c0df0306 0x1f9a615c4990306 0x30ac1f983fd1792) (w 0x2cc42a87e30fd6 0x309c61486cf01e2 0x1eb440087cf01be 0xacc10c8215056a))))) (q (q (q (q (w 0x7044ba4c279552 0xaf45348c291856 0x99c06f87eb04b2 0x3e43f180f30f5a) (w 0x90c12d80b30d9e 0x1fbc613898d13f2 0x2df24bac63102fe 0x263412c8959032a)) (q (w 0x90c0bf87ef184e 0xa061408aca94d3 0x6cc0f186cf1736 0x90c3f7817f032a) (w 0x25d413687cf1597 0x27e412d8a691002 0x1fbc613898d04b2 0x1f3a4bac24302fe))) (q (q (w 0x309c4c68259033a 0x25d4121817f0fde 0x25d461287ce92eb 0x3cc06986ce92eb) (w 0x5840b387ad0f16 0x6543e74a698166 0x20044ac829704b2 0x1f8c1fc839d1582)) (q (w 0x3cc33880f90f5a 0x35c06987df0d9e 0x1ff412187ef02fe 0x2df605980df12ea) (w 0x7044ac8c291001 0x19c43f7817f032a 0x70607987ad00b6 0x70c13c821512d1)))) (q (q (q (w 0x17bc01781c11392 0x16c02787ef02fe 0x7c40e141c18ce2 0xbc4ac81951392) (w 0x103c3f38c1d1002 0x16c06d87e30382 0x1c338804f01f2 0x2df405987ef02fe)) (q (w 0x30620e0c9750ffa 0x101433f496983e2 0x14c429987eb0fea 0xe143fa41818302) (w 0x14442a485a30d0a 0x10342ec87e71736 0x37c47e87e307c2 0xa8413f83f30bba))) (q (q (w 0x17bc2f581cb03e2 0x29a405f82430302 0xd401b89f9051a 0x3643ef844b0052) (w 0x1ff405981c10d9e 0x1f3c5be878b12ea 0x69e07c81a68383 0x1f7c0d383ff0fc5)) (q (w 0x2fb43e741a7880a 0x1f744b68b108cff 0x1fac2ed852b0a96 0x20043fa85f50cfe) (w 0x25d43fe86570cc2 0x19fe121825b050a 0x179417e8a650a39 0x148c3f187df073a)))))) (q (q (q (q (q (w 0x19fc2f58a3f149a 0x1f3a33fc1870306 0x19fc3f3843d0302 0x25d43fe899b034e) (w 0x1fae2f580df0382 0x2564240847b0c39 0x30742f282fd1002 0x1fac3ef8ae30fc6)) (q (w 0x27ec0c387ef02fe 0x90c0d3867f0fce 0x7044ba87fd1336 0x18762f5852301be) (w 0x14cc13489590cc9 0x1f3c3f7817f037a 0x24c45cd866a8fd7 0x5fc02d81af0d9e))) (q (q (w 0x66c5f6824304b6 0x3c43674a659336 0x72460e804f0fc6 0x9e44ac894b1002) (w 0xbc0cd8a6504d2 0x27ec3f7817f0fd6 0x96c0d3867f0fce 0x25d43fe899b0486)) (q (w 0x69e30e80df0382 0x103440087230fc5 0x24843d641c18cae 0x3074503880101ce) (w 0x1cfc05f8167073a 0x10142ee88d50486 0x1e2c4ba87fd0896 0x1fbc0d38aa913ba)))) (q (q (q (w 0xbdc4c0461d82fe 0x1fd41f883850a52 0xc4233fc6550c82 0xfc43d884d105ee) (w 0x11ec4b082770e26 0x2c043a887570eb6 0x19fc40085e1158a 0x7043f3861d0fc6)) (q (w 0x17bc2f581cb00c6 0x1774202844b0302 0x60c06880b70fbe 0xa1415187fd030e) (w 0x9e40f181f503e2 0x1cfc05f878b02ce 0x2aa43f788d513ba 0x90c0d3897502fe))) (q (q (w 0x72c22581808307 0x1b3c06c80290fbe 0x9b43fe81b30306 0x90c4ee873f0f16) (w 0x78c0fa81f112ea 0x2aa40bf88d504f2 0x5fe3e787ef034e 0x9b43e7819d1595)) (q (w 0x5fc12d89f904b2 0x69c46a8aa90486 0x60617e851c82ff 0x24e20c1c0d910e5) (w 0xb7c27d418781f2 0x5fe0bf87f8834f 0x7060cd8029038d 0x1462188c5d704b9))))) (q (q (q (q (w 0x14cc5ed461d96a2 0x1b3e1a782f08cff 0x156a3c5c0bf1379 0x121431947ad88f6) (w 0x5fc3eb47b18bea 0x1f3e1c384d082ff 0x1f4a3ebc46b0c55 0xcdc229417f82fe)) (q (w 0x1f7e1248a868fa7 0x20623f1ca4b0ab5 0xe9c51a47e7874e 0xd261a383488fd7) (w 0x105a3f7c17b1815 0x116c3b744178a72 0x1fd62928b0a8edf 0x79a303c5ff0c0d))) (q (q (w 0x111c5ab41e78bb6 0x1ff62038b328ff3 0xd4a400c00f17c9 0x101c0b743538bfe) (w 0x1e5e1fb879682df 0x1c6a33dc5dd0cf5 0xfdc404471b8bbe 0x20662f2894e9013)) (q (w 0x276a439c16915c1 0x14ac36b49398bb6 0x253e0b48b728daf 0x2e024bac4851569) (w 0xffc08249db8c9e 0x1b6629386d8820b 0x2d7a3fac5e10fe9 0x193c1a94a358756)))) (q (q (q (w 0x1ec62f187b086a7 0x21ca3cbc5df0f2d 0x12145fc48738806 0x253e201894e94cb) (w 0x187236cc4050db1 0x10ec18e461d8bc2 0x1cec4a244318862 0x1cee23880d70536)) (q (w 0x29a637488e714b9 0x27f2403c659100d 0x2e6c2ec4ab58a66 0x2b86375899c9597) (w 0xffc1d280e307b9 0x1922585c5e505fa 0x14c40e24b11856e 0x18544dd8a449667))) (q (q (w 0x17162ee85c50b92 0x141601c850505e5 0x17261c2854b0d09 0x13b45a8c2fd0a2d) (w 0x2d7e24c87c096af 0x176259ac8ab1669 0xa643174b738bfe 0x1040d6462f8aca)) (q (w 0x2694541870c8083 0xc0c4c34b7d8a96 0x5fc04d83d701c6 0x1ad4383849c930f) (w 0x2f5e2f28bd69703 0xeda5cbc0d9172d 0x23ac4918447138a 0x12342438898938b)))))))) (q (q (q (q (q (q (q (w 0x1ef424287cc97cb 0x26643ee4be597ca 0x2fe632789849333 0x166a605c4a907e1) (w 0x156a60ec203041a 0xa2c30a4c259232 0x34442a8a34984f 0x16c02f83ee90ab)) (q (w 0x292652486389853 0x30ae2fd848f0c65 0x32616c17902ad 0x1cb2617c393071e) (w 0x174c1e84c318ca6 0x133c19b84cc9867 0x17a632d85e8986b 0x29c2523c17f148d))) (q (q (w 0x5fc4304a7182fe 0x19a60bf866890c3 0x19b2002c17f0009 0x5fc55d466d82fe) (w 0x19de0bf86769577 0x19d2337c17f0cdd 0x5fc35b467582fe 0x1ae60bf86b88d6f)) (q (w 0x73a359c17f0d65 0x5fc49b41cf82fe 0x9d60bf8274926f 0xbfa060c17f0181) (w 0x14c42f7417f82fe 0x221c32d888285ff 0x30e635f8704986f 0xbfc3cf47d38fa6)))) (q (q (q (w 0x19d435781ac9877 0x2c40a24c3d8086 0xe1c3c240af815e 0x162e2c585aa8163) (w 0x18ec2e881af04d9 0x6bc0f1463b8c5a 0x1e162e8860304da 0x13b42b985250c39)) (q (w 0x30fe58b88c68c3b 0x1acc620c6ad0359 0x2f262068bc89887 0x166a524c3851491) (w 0xfd45804c45870a 0x13b419a4b01890a 0x340098748866b 0xc72623c89f002e))) (q (q (w 0x3c41f54c498cee 0xac0e24c4b875e 0x10144424c4d8392 0x28c62ed8a30989f) (w 0x7f60fe81fb027d 0x236a537ca6f09e9 0x1c0c2274c5187f2 0x6bc4d5444f8d06)) (q (w 0x26ae137826b0e07 0x1c0e137870310b1 0x3122629c9590c99 0x10f45274c5585b6) (w 0x126407383da949f 0x151c3144c578bc6 0x2dc3614c598a82 0x151c53a825b0bb2))))) (q (q (q (q (w 0x29c431a4c5b8a8a 0x23d62fa88f498bb 0x29c24b3c57312cd 0x124e31a88d90926) (w 0x1dc656e83a70ee1 0x11d262fc553126d 0x25c1354c6195c6 0xbf418a409784d2)) (q (w 0x15042a3862698c7 0x193415b87c498cb 0x150c2a3847b090e 0x22ac495850a98cf) (w 0x15142a081e103ba 0x31a64b283ea9257 0x2fa62a1854717d1 0x6442eb898f16f9))) (q (q (w 0x96c278852505e6 0x24ac06b88d704c2 0xa1414688310f46 0x5c44a888bf064a) (w 0xf6c49682c8931f 0x22444c785e5090e 0x37c1f083b30f8a 0xe6c05d82a3056e)) (q (w 0x1764134826d116e 0x20c42f582430caa 0xcbc2a381711092 0x2a3c44f82270a8a) (w 0x22ec2f783f31176 0x28b40c186c2925b 0x2ec15e80f307c2 0x90c2ec826904da)))) (q (q (q (w 0x7742a388491062 0xf86496854503c2 0x24b61218a2d04d9 0x259a4c7c0f704dd) (w 0xf842f749678a4a 0x121442e43e19176 0xf861f0881690bb 0x17b2516c28b126d)) (q (w 0x152c45f4b7d87e6 0x1cf45bd859d18d7 0x133c3658711050a 0x11ec1c2817116fa) (w 0x191c32288b70546 0x22ec29885331156 0x15042a18547102e 0x1b2e1f08523044e))) (q (q (w 0x14c43278c6b1155 0x20c406b83d298d7 0x1e8c44084f505b2 0x10bc222843d11c6) (w 0x278427685db0e72 0x31ac45588bf0b3a 0x22ec298864f0bce 0x22dc2918227070a)) (q (w 0xf8436585a5047a 0x5c420381dd03ae 0x227c32b88ba8b4b 0xadc52f46cb8b4a) (w 0x2934496883098db 0x27ac2c78b56925b 0x12c449682ba8b1f 0x2fa445d86470c8a)))))) (q (q (q (q (q (w 0x151c2d2889f0d96 0x16960f081dd0a86 0xaa43e2898f1091 0xe7434b46cb8546) (w 0x118c44085df07ee 0x1974632842f0d2f 0x166444f854b117e 0x25844918737188a)) (q (w 0x148c1138b510e4a 0x14c445584ed0bc2 0x205c29988b70ae6 0x24b62d288c307c2) (w 0x212407b896507e1 0x25843e287f505ee 0x292439b847b091a 0x22fc5e4889f188a))) (q (q (w 0x24b444886cb12ce 0x14cc45588b70ae6 0x148c11388170a62 0x169446185e107c2) (w 0xa8c5e243e19176 0x17e02f8b128b4b 0x22da496c577126d 0x10fc55a82df13ea)) (q (w 0x1e8c150889f02e2 0xecc2ef80d3081a 0xf0c05b88810d86 0x266c1f985d9017e) (w 0x6e42f782431392 0x7840ee854703ae 0x22ec0dd8545065e 0x6ee1f081bf1256)))) (q (q (q (w 0xf840dd81b31091 0x19120ddc8171062 0x6fe2a185470962 0x1c2c2e0896116a1) (w 0xe1429484cf184a 0x75e24285730bc2 0x18b42178b591349 0xb7c2a085470536)) (q (w 0x28440eb889083bb 0x196c45b864f1186 0x17ac32e889f02e2 0x1e8a0f0c5ef07e6) (w 0xe1416f81dd10e6 0x14940f088810bbe 0x20c42f7892b07e6 0x5c432d88b7102e))) (q (q (w 0x7862f5865d113e 0xe1417e80df142d 0x286c448890f18ce 0x22dc3f98a110306) (w 0x5c42f783f30caa 0x17642f58657113e 0xf0e2a285470486 0xf864d78b8f0e19)) (q (w 0x1b0e06681870765 0x22dc2a583f31461 0x195c44f843d0caa 0x1fce0f088bf0bd6) (w 0x252462d86c30f45 0xe6c3f98285051a 0x24ac1e185d91102 0x212440b88310486))))) (q (q (q (q (w 0x151419785470bde 0x1aba1e1c1e1117e 0x1b0e60785458cea 0x19c034896101c6) (w 0x149c42e870b142e 0xde426784ed05fa 0x5c42d585e3090a 0x284444f86651122)) (q (w 0x218c2a08543081e 0x230c0f085eb0376 0x2bdc62e47f387e6 0x2b1461382bf0bc2) (w 0x23ac3fc88ff163e 0xde4268870d0e16 0x5c421e86650b56 0x218c2a08543098e))) (q (q (w 0x176c46185f50376 0x1b6444841bb917e 0x22040dd889f081a 0x205c418892b0fe6) (w 0x17ac2f783f31092 0x28e20ddc3c303c2 0x2d420f0c7650852 0x10a439388d10b8e)) (q (w 0x178424287b10eca 0x12340b18c248787 0xa6c63084c28f63 0x134c4248831056e) (w 0x150c5a0864717aa 0x14cc197832b064a 0x15043138c590376 0x121426444c38a8e)))) (q (q (q (w 0x227a269c38507f6 0x248c38984d30d2e 0x10bc5ab87250e56 0x20c2269c5730bc2) (w 0x2b8c51f84750536 0x130c46184d31122 0xc942a38c590c4e 0x22ac2918541065e)) (q (w 0x6ec29988b70a62 0x14041d1817e864b 0x220457188910bca 0x165c16f82e30aea) (w 0x258439e8bb109ea 0x1c2c38888e311ce 0x2df40b884cf0e1a 0x148c4318537070a))) (q (q (w 0x22fc2a585db09da 0x22dc29888ab064a 0x14cc2a38b4108f6 0x26a0bfc32b0376) (w 0xffc07382df1726 0x293444887c51102 0x5fc44f8be9037e 0x152c2ed84ed0a46)) (q (w 0x14c44558325117e 0x151c5a0847b116e 0x5fe19581bb0a66 0x1f742cc82c1157d) (w 0x1ca447587370ece 0x15cc2a5872512c2 0xb7c3af41bf8bea 0x2b8c365888111ea))))))) (q (q (q (q (q (q (w 0x2d5c55788910356 0x230c2f08573037e 0x22fc2ed854b02fe 0x14cc45b8523064a) (w 0x6ec29888ab09da 0x2124633814a82ff 0xbf41c2817107f6 0x13d44fb83148297)) (q (w 0x22dc291814a8583 0x2c7c2fb89368297 0x8ac1e5842f1322 0x167416c85750aee) (w 0x1cf45d884f50b2e 0x1c3438888e311d6 0xe9c3b8847b099e 0x148c43185370656))) (q (q (w 0x176c1c284ed0376 0x26ba192c40702e2 0x10f41f0432f8e1a 0x101c192888105be) (w 0x52c44881bb0a46 0x2f54635889f117e 0x22dc29888ab0cae 0x205c0bf85e70a66)) (q (w 0xfec0eb414b8376 0x18e40d586ca864b 0x1c2c4b088ff155e 0x20c21f0c5e1099e) (w 0xe1443987a303ba 0x1dc444085df05be 0x148c19583e108f6 0xe142b985311156)))) (q (q (q (w 0x179c0b883251122 0x52c461865d113e 0x205c29988b702fe 0x197444f84070376) (w 0x165a0bfc81702fe 0x238c39e84f5061a 0x1b2c47a87630ece 0x2d5c55788910356)) (q (w 0x176c2a581bf0fea 0x17842b9817f117e 0x22dc276814b1186 0x205c29885331156) (w 0x24da0a5c1bb0a46 0x2ff20bfc54f0a9a 0x77630881bb9376 0xcae2f0897b0ab5))) (q (q (w 0x2d421f0c1bf0fe9 0xcac3b285c70e4e 0xbf42b985e10ab6 0x134e38989a48987) (w 0x13d202cc0590611 0x18ca280c4fb1772 0x64a29bc4890af6 0x10dc5a645418d4e)) (q (w 0x3b450e454385be 0x2cf22a3c3ab0496 0xe94337459d854a 0x38c07486768bcf) (w 0x1b2e2fa855a8d2f 0x1ada3afc43b09a1 0x22ea3b8c2a7054a 0x29dc55f414b8296))))) (q (q (q (q (w 0x1f161ce89c48f47 0x156c3f9c5c10a31 0xb417848178ae6 0x212616f891e9063) (w 0x217606980cd0dc9 0x2b92431c4b11861 0x6143a148818ca6 0xd8a0c2c53f039a)) (q (w 0x61437089870606 0x239c1ce80050cde 0x1c14228400592c2 0x155c30941858d7e) (w 0xd8e2fc8612839b 0x20e2228c5971169 0x208435fc7b31242 0x17d43e2831c8e0b))) (q (q (w 0x7323a1c48f092a 0x62c55e41cd8516 0x1f160a5824304da 0x2aaa1b1c28706c5) (w 0xd7c2cb48918296 0x17f4155435f86ae 0x227e04680608557 0x9ce2fe82730c6d)) (q (w 0x22ae22384370dc1 0x22de3e5846b0f11 0x22ee0c6818b04d1 0x269a0f1c14b03c5) (w 0x52c34348bf8296 0xa560a582948d0f 0x1422461c14b13b9 0x52c4a545098296)))) (q (q (q (w 0x24ae0a58958923f 0x2b0a4a5c14b1319 0x52c55349598296 0x26360a58abc930f) (w 0x3242cc14b10b1 0x52c009400d8296 0x5e0a580168027 0x2daa4c7c14b16d9)) (q (w 0x52c5d749918296 0x27160a58bbc934f 0x12024eec14b1539 0x52c60b44818296) (w 0x28760a58c1493eb 0x26aa518c14b185d 0x52c31d49ab8296 0x28e60a58c528c77))) (q (q (w 0x1e12381c14b0e05 0x343a6414b8296 0x2926079826e8f0b 0x1c0254ecaa51471) (w 0x4c3c24aa7802e 0x15842854785802e 0x972555c52f0332 0x144255ec18d0312)) (q (w 0x2b0e29781990ac2 0x13da589c33d0b2d 0x261c4a44b4d89da 0x11e0238c0e96b3) (w 0x2a9e0068013154d 0x6bc38088c311ad 0x22ec13480f301da 0x2dae12182b71242)))))) (q (q (q (q (w 0x13ea2c1c5831295 0x17fc54e4b6d89da 0x1f2c5b587a8953b 0x27ec54e894a96d7) (w 0x2a761218949157a 0x13f25bec1b304d1 0x13b416044fd8a96 0x24ac5da4baf85fa)) (q (w 0x2ee64a482971186 0xad449588c3127d 0x2ef604780a2927f 0x78a5e2c2b513e9) (w 0x27225f4c2330472 0xab40f14c15833a 0x24ac3814c178566 0x30be0ca89c88e07))) (q (q (w 0x3400b80130031 0x314e4a5862a9863 0x70a20fc5f7083d 0xd5c18e4c59809e) (w 0x133c57d8c350d2e 0xb3424280ff0192 0xb360d98a4881ff 0x255a141c28303c5)) (q (w 0xa641abc94b182e 0x30d630181e295f7 0x1d2262ac2e118a9 0xd5c62dc0ed01e6) (w 0x1fa443b894913f6 0x32433b43578486 0x254c3cf4c5d8186 0x2bec60a4c619162)))) (q (q (w 0x319e2bc863498cb 0x1662635c2b312ad 0x23a41eb45798af2 0x6ac28c48e985fa) (w 0x31be136853d0a76 0x6440ce8b251151 0x202e121880a964b 0x31c60c4899b0fa9)) (q (w 0x27ec4618c171769 0x21ba5dac24304b6 0x2ff2639c0f301da 0x2ccc3ab882d04ee) (w 0x10bc14281f1158a 0x23740418139026e 0x1d341348c17029e 0x46ec0f301da))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,309054070091603518144983967905660328944072112474210308),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(19,7674638256168252850309),(23,168),(24,1531279404817883165),(32,161631296610313),(35,108209708072506589564157975),(37,124824173590529663033212935),(43,12544240887017348177940),(44,13826056335),(47,972895731106242695),(66,4462669916623847844076646281920645),(75,855784546461139112),(77,12617996333166656921622),(87,86441664369572614550757395),(88,1134986279256858705),(96,20605184100368234123130393486312914948),(127,58488607943028570196556441863820861461),(130,292188911957433196355370123284),(132,2353017034871610851202882033188896),(137,10404224882845128286229),(138,1270082716897075218),(143,9224371956933029240979),(144,549711270910464833507912982670),(165,76473819180403598646591638),(168,13134604260167631282212),(169,62871189992352237745176712),(174,15827743316089602965536),(183,193520556818449),(191,2292182188181463838263381710028846),(192,13208400238713250701350),(193,959366238378991749),(194,2515281263158786803703400460992540),(195,968374537145360519),(201,160531650748420),(208,99517413433477),(211,107598678058756990325923876),(212,1026919682631049348),(214,161631296610310),(218,7969961830873688367239),(219,95668787273862),(220,100067236438150),(221,14056873898312483905618),(223,13245334270803195002981),(224,8560104494653659848837),(230,14020088513050675290157),(231,1806001728584532012),(235,4685981954812339216416),(238,2535603292888878156238794932265042),(240,210565000257567),(241,102266259734690),(243,14020088513049668231213),(245,307042983687519092713074475045),(247,1026918033095172228),(251,125355601207437),(254,8744747577974843482260),(259,86441664311034065799340054),(274,71937838568131166416920721),(282,2393564522011669845528404686012438),(288,11953940565911115702276),(295,837769598330101906),(313,14093884494344268259387),(314,3910993498443583160338),(315,3449173),(318,544759509646406076895413289100),(320,8338788611661828890771),(321,619027450555899340452879679642),(330,1139514621251829917),(341,14093884494344268242975),(352,2353026940507877405001654595010628),(353,4686035998007800537158),(358,855784545857036423),(360,887298196832829572),(361,896305396087570564),(362,950348591616016516),(363,124804368744580),(371,12544240884268300673029),(372,14462814868921438027822),(376,116561924366468),(377,125358017388676),(378,125358554259588),(383,136904567357609),(388,13826056326),(389,14362927238),(392,116010624778388),(398,15053020595190753755202),(400,923326993851793540),(402,572019281593294880),(403,932334193106534532),(405,314473646385372383421888348230),(406,986377388634980484),(407,228706002673756),(408,119860593524899),(410,287233524912156870526424612884),(415,703177750449056501326776868884),(420,9445872495206566863053),(422,972894631594926228),(424,887303695062114436),(425,1148557009912176828),(427,626465366476624413762394423392),(429,13208400238713250652239),(431,13577312604388730724423),(433,1711436585663037499),(438,14966907047),(452,100617461145637),(458,72845344589573134576918664),(472,7748727257969557929808502066757654),(473,981902380739747986),(476,12544200349672429617172),(479,63140865368410444705342629295335899156),(480,2352999702199755993894608833871892),(481,4686036005155767066711),(482,2576168112700238546999185020272672),(492,12617996333166656798742),(495,1540284404713701407),(496,4686036006805034541126),(523,15053034108739421585474),(526,9187491976835109216406),(527,126035128804232467466305562),(529,3726638666391285432340),(532,3449175),(534,9408852908469007302810),(536,123314344747336099095494722),(551,2150173130585465956269840052797468),(552,111230030337156604477898832),(571,623989487689483388551901184148),(576,77380661294713593589498018),(581,4685981949864469463057),(585,519972560685230351203679064875734239903775),(587,122407650373614628820762655),(591,2555846082063747991168796903096350),(603,9408830389920510238877),(608,9371954918370892693659),(609,38387896287282400233979991),(617,1932106369059225632),(619,5152348602384162128301071193669767),(620,59157542118928731860879054290394054676),(621,37783212016542351700230176),(631,12654997919800901779526),(638,881451091183207301929778053156),(639,2393596711475227188891808397049878),(640,881501563836135678651706933252),(642,128106796458149),(644,76171182117838041390874820),(656,13208440774408431779878),(667,14093884496544902422607),(672,222104301903876),(673,102763306875734995457736789),(674,1328598175166021636),(675,959367336615452819),(684,13429734148748914294828),(685,1720444884832100446),(686,13429788191944442740780),(694,1080994217999302828),(695,1135039063399170220),(700,111225861386506744799559727),(703,12618144956902162473030),(705,77078356138432821441503394),(708,131957436039342),(709,628946386445513113324024627374),(711,487338850172215201857183062077589739446342),(718,1720444884563640379),(722,100616454529047),(723,13134644792564009181252),(738,309512818362206001125778497556),(740,2535588436701454094533093818335264),(741,129359564235807841105625138),(755,14647106653327127003140),(756,1139547611097530584),(760,1121528813467664553),(768,1139534965237235890),(771,1148555905836744852),(773,1144052860663316666),(780,1013430876867567764),(782,4685981957011764920358),(791,9445872508950931742893),(796,1720444884026638398),(797,42041622560114869826175201392704331926),(798,42706621913894438075605797736637579396),(799,1157563659545428159),(820,1751936540138848260),(821,1126024163603177619),(822,1769950938648330244),(823,1787965337157812228),(824,104465887043719),(825,1711436585663029340),(826,1823994134176776196),(827,1842008532686258180),(828,9924825742699498405954),(829,126035128795223068785541180),(830,12987016787982040104992),(831,140204444623017),(832,3547417),(833,14352044320389790793794),(834,2535588435190149223542019976560672),(835,636377351706831180215142916232),(837,3318031),(838,3350799),(839,3350807),(842,257518127491184940381968171016),(843,1842020080779714564),(845,3318043),(846,990910679573217413),(847,3547421),(848,3547423),(850,3252517),(852,3350821),(854,3252519),(856,3350823),(857,1783483730447679532),(858,14499618272979467206722),(859,1819512527466643500),(860,1842030525603495980),(862,3350833),(863,6752319076777224814622),(864,14942340130748496445506),(865,7261394823392256548625056775847940),(868,2695489),(869,1720444885033427038),(870,3547457),(871,130306356584580),(875,37783101282029765507817480),(876,824258244389822549),(877,2941257),(878,126035018231867610875183154),(879,80273342496875),(880,14610298737421724516418),(881,92368775725188),(882,1026900988382969956),(883,954843394345042004),(885,2941269),(886,15790975944126792171580),(888,3514709),(890,2924887),(892,2393564522011669832017055712854048),(894,3514711),(896,1134987379439861884),(897,9408663730893022838934),(898,810745799528923166),(900,1143994578694602878),(905,3514721),(906,309521886412783883547874656294),(909,1032474637598514425730978979908),(910,3449189),(911,3481957),(913,4686035992510107975709),(915,3449191),(916,3481959),(918,9445881522747390484639),(921,1148518522240229542),(922,1080944183911415920),(925,1153060607123431581),(926,3481969),(927,9298019300196190748820),(929,567658781228085927502770334724510811070530),(930,963850593599782998),(931,100065357119620),(932,1008886589873487968),(933,2393611563733162676467502080507924),(934,98965845491844),(935,657604719426961424),(937,3023201),(938,12986944727638820388893),(943,106389051190801168849281056),(944,4686036006804832878630),(951,9445872508950864920789),(952,1819524075560099884),(955,38387896309796549677416479),(962,119860593524916),(965,38552257109160265760026323714493317205),(967,66498779337639292866560134),(971,454911396824776726),(977,7748766872050815147557787527594046),(982,1720497661725851761),(984,38387896287278551540563999),(988,711649014467035166),(994,1148518522441531542),(999,12986944727638819995665),(1000,12987079838376353505309),(1001,20605184100368234344513846969725632540),(1003,9445872513899069669533),(1004,8412530547011919970441),(1005,136354073264332),(1006,14020088513050473963580),(1007,75564874335441879613825181),(1009,1616862093402579038),(1011,1121518367436087446),(1013,9408960992110882447510),(1015,8301958157414907936913),(1017,13208422764408774393894),(1018,1612358493171130438),(1020,15385147562958430838861),(1022,1477237858892283921),(1024,118761685434515),(1027,77077913344508114605703313),(1028,4685981949314579349526),(1029,9297983271398366478484),(1032,9445881516150522241214),(1033,9445881514501254660255),(1035,945894393560890520941710000166),(1036,124825649627329423986966550),(1042,9445872513899875238061),(1048,116561924366473),(1054,77380587633869427754893516),(1060,107598678058756989453492260),(1066,972894629648474259),(1068,9408663734191759048854),(1070,8412530535465772695652),(1072,3969690553638714945877731433676775144420655140),(1073,1148557008301383839),(1074,77380661434346623051677854),(1075,131953475969135),(1077,1144039658134085701),(1079,136349240836228),(1081,4280081520999084359709),(1083,824258248953725061),(1088,1148557008301703358),(1096,76473819180408546650243222),(1103,59847953106111429574983815),(1109,119688268305299409180672066),(1115,8302030215556687446044),(1117,12752183459),(1119,6752323571581363339412),(1121,851279847053607069),(1128,1540284405183602770),(1129,12618009843965539008591),(1130,104465887043734),(1131,846776247090651269),(1132,14093884498194169839678),(1133,103367511432038939215175702),(1134,839203630888678871043334808248119957510737691670356597745171261202514),(1135,7708157486397560813708492415868996),(1136,1720444882952806462),(1137,3416421),(1138,2353039321721917269672125079879748),(1139,3383639),(1140,292185284811043975693599277064),(1141,3416445),(1142,1148557009912316094),(1143,13023964333070359560284),(1144,2535603292888878138225496202870816),(1145,309521885785522518650746675232),(1146,14093884498194169995326),(1147,98966516506685),(1148,1153061709319864540),(1149,102762974726247580644818964),(1150,4280059004100794302484),(1151,3383679),(1152,3137917),(1153,38388006981251043833643039),(1154,56826191963905616159858828),(1155,3121521),(1156,2535603292889062664220725840937040),(1157,1148557009912430812),(1158,13208400242012188352582),(1159,63777589254200074196631684),(1160,11806425148020893155345),(1161,1153061709319733436),(1162,2892119),(1163,2576175540340953888138649257287712),(1164,14130642861308324216864),(1165,2941271),(1166,1148518521434792086),(1167,105015844151461),(1168,1148518522240098454),(1169,3416405),(1170,2892117),(1171,1080989267109322861),(1172,1153061709319864508),(1173,1148522920622260386),(1174,2292187139941215097370564656316460),(1175,2535603292888140214412753074626580),(1176,75867068865325044331724948),(1177,14130714927699797540944),(1178,3023207),(1179,262470492037476332793191841836),(1180,940942028867007175288410374204),(1181,103366241001619),(1182,117110606307475),(1183,631407152995754114171500994708),(1184,1531277205324726301),(1185,15348127969073642995744),(1186,9445872513898734067869),(1187,139654620700759),(1188,103366375415956),(1189,1139514621721690274),(1190,2924885),(1191,38387674854290423519100957),(1192,140204713124072),(1193,1139511323186667668),(1194,38387896287284599928373328),(1195,855784546259771542),(1196,9371770247692936200340),(1197,38387564160297588515799072),(1198,127554691555464),(1199,1153060607593250925),(1200,3383655),(1201,14093884494344469831742),(1202,116010759012502),(1203,38388006990269788900016176),(1204,6973648475517619445893),(1205,97318054715526),(1206,3121509),(1207,116560312934489),(1208,2576175541550174941234547688718396),(1209,1878054376632254493),(1210,314466089676631058704939343894),(1211,5152286701149998147341654684778638),(1212,3137879),(1213,115759001083088888255889478),(1214,3449161),(1215,2892105),(1216,257520848017082022251433558024),(1217,257520848090868998546271764488),(1218,1153061709319880926),(1219,77380661434328480908484770),(1220,2576153250166027710283027342082068),(1221,76171182140357687318487176),(1222,9408663735841026490518),(1223,68916815471344631917691028),(1224,1026940575633998021),(1225,2535603292888472296343975930331168),(1226,2535603292888472287334577115463712),(1227,15200680133768086650940),(1228,63145550647122476797166260155119534116),(1229,100617461989524),(1230,196819360079910),(1231,1121523865598214356),(1232,8560081976655388745861),(1233,15790984952973837918270),(1234,1585329197751697440),(1235,7859128224801036189853),(1236,3121495),(1237,7010587001310781128854),(1238,1139511323186667653),(1239,193521630584924),(1240,314466089824209518745889587232),(1241,1148555905367113890),(1242,14020088513050675388461),(1243,3514697),(1244,98966516178965),(1245,3121493),(1246,38552257109160264874569080884609851412),(1247,7708157486397560741648699153154068),(1248,125356405858373),(1249,125356540076101),(1250,4564077015301645584507787325751447),(1251,12544457057050414456900),(1252,103366375415972),(1253,1017928977325973682),(1254,38387564173825981462872095),(1255,14020592917858611003484),(1256,1031424932129906845),(1257,257520848017082022251299340296),(1258,1044961022799282245),(1259,2576175539735679267542296971943956),(1260,37783322674486047780020244),(1261,69291181921210593498186680938554630212),(1262,77078356174451172697350306),(1263,14020088509750529646652),(1264,2292179711696774792755625400336416),(1265,257520848017082022251433852960),(1266,34155881083315910609518624),(1267,103366240018453),(1268,8458230324885248585012813404741700),(1269,99136086627472197265522758),(1270,9482747975546707083364),(1271,1157565308677881968),(1272,1157562001888608368),(1273,2352999700990719471290939779293204),(1274,77380587633858430155210914),(1275,2924873),(1276,103366375415941),(1277,99517749108884),(1278,139104932995304),(1279,3481929),(1280,9335097462319832473764),(1281,56496895906931820138517070394107248660),(1282,227807566732794247322229964808),(1283,2352987321590326626475598162329608),(1284,1153061709319880894),(1285,819740900598718549),(1286,100066162040855),(1287,8560320698775009263749),(1288,136904768676053),(1289,66497856775239681491239059),(1290,62870636653085369849487502),(1291,240188780625143531241661005846),(1292,1031423832416821381),(1293,1126024165952250003),(1294,77380661434355418943291554),(1295,139104932995301),(1296,66499000599473590939918484),(1297,1720444885033213983),(1298,114852565098911132782731356),(1299,1013431976379195542),(1300,15348200029416728494112),(1301,56497382744171945496208457852261122116),(1302,2535563670948496279326199804018734),(1303,1044961022799618212),(1304,1013429776952729733),(1305,6493974569610130817105),(1306,1026939476591943827),(1307,117658684211351),(1308,77078245444448234050519202),(1309,19275996696640531701773557191911440404),(1310,100066027806741),(1311,140754200305879),(1312,99136086640982995140485128),(1313,8191322758109472145542),(1314,102763306749625409193877524),(1315,2150128559605231334346751075393563),(1316,855784545655709831),(1317,3137895),(1318,140754200305877),(1319,106390084249006641569767455),(1320,139650795937950),(1321,117658348609669),(1322,1013430327178879174),(1323,972895730301067411),(1324,881516070503235678486193799188),(1325,1117010917370028164),(1326,12618104422856315822162),(1327,9445881521098324426911),(1328,102762421305909871135719444),(1329,314474552157359355011298205716),(1330,4685981954812272066622),(1331,272378243961112456061486678038),(1332,12581210934708896718930),(1333,102767107193252801845829652),(1334,109413689344135),(1335,2353026940507877405001653923905544),(1336,38387490355314592152240172),(1337,292188005484524000307417841702),(1338,103366241173637),(1339,13208422764408774393926),(1340,16711876713),(1341,140204444491991),(1342,103065206253218178899132484),(1343,703177750965524787600768081940),(1344,59155838735741777242160202555335680068),(1345,126035128867289459990429732),(1346,9372081014208897974367),(1347,75564874335441879278280861),(1348,103366240837765),(1349,9445872513900143747260),(1350,131955757547591),(1351,140204444549345),(1352,124807187701924),(1353,124806717800596),(1354,15348222554562496315430),(1355,13208400242012188237862),(1356,1720444884831887391),(1357,76775202085084813036077206),(1358,9408979010355669147796),(1359,1135011021691650204),(1360,99517748903973),(1361,1031423832416747653),(1362,131403921899695),(1363,1135026966690889852),(1364,100617462079638),(1365,1085493419445690537),(1366,103367696007569365969592342),(1367,13208400242012188352550),(1368,9408852906269715611798),(1369,100615380787239),(1370,139104932995241),(1371,1724912746170286112),(1372,8191178623676855869590),(1373,262468981064678267941168398340),(1374,12148039828),(1375,1720444884832100414),(1376,38388006855147505152417814),(1377,1085493417432424617),(1378,14020097521899197399100),(1379,38387564133289736123236374),(1380,6494006103054195196039),(1381,137454256013490),(1382,954848892909928583),(1383,116558702747783),(1384,999917878962176135),(1385,4685981953163004461094),(1386,38388006850629059836379167),(1387,14093884498194169970750),(1388,77380661380303427791585442),(1389,1135032458745126981),(1390,1121518367436087431),(1391,1121528813937500375),(1392,187473511243814),(1393,140754200223957),(1394,1153061709319749822),(1395,9335137996365948010660),(1396,64079746868077093224218708),(1397,1139540462862303411),(1398,111225344864159682825683021),(1399,77078245219249011094184093),(1400,1153061709117513823),(1401,968373436358566035),(1402,2576175540340474259280834415018016),(1403,314472436869243447634991497248),(1404,106390158035981287140098077),(1405,626454788375702785757317161110),(1406,9445881522746920779935),(1407,1080994217999442092),(1408,2576153251072722070489298540691476),(1409,1153060607593251003),(1410,8117540288163510395037),(1411,62870636594536924620849285),(1412,13577871053491706593360),(1413,22951944211),(1414,435807185773826451725500874887),(1415,1657386792460812368),(1416,9445881521098123042975),(1417,111225344864159681416372293),(1418,115758115495227372037423126),(1419,140754200436905),(1420,106390084249003342833516576),(1421,1711506404651393084),(1422,14020097521898996146236),(1423,1711436585662906427),(1424,9298163434072474353694),(1425,14093884496544902029359),(1426,107601076428255733926944872),(1427,13134604257418583777348),(1428,1720444884563615838),(1429,13208400238713451503623),(1430,9408974489713611079710),(1431,108312969494662),(1432,124826092412252981901803570),(1433,9187509969790390550692),(1434,1026940575633997924),(1435,76170185763930494244798588),(1436,8117535783463230546077),(1437,13134604256868827963460),(1438,14093884494345342009403),(1439,140754200338601),(1440,9445881521099331322062),(1441,2271899778577775274351287710793772),(1442,1148557009375109293),(1443,981902380337037398),(1444,14020376746176210174044),(1445,1148548762098712766),(1446,13134604257418583777316),(1447,1117010917370028062),(1448,13208400242012188328023),(1449,99135754586078869486370821),(1450,115154464449364470646194244),(1451,13208400242012188352599),(1452,77380661434325182239228052),(1453,15348222551263558549542),(1454,8412688192243149996164),(1455,8412426936178380103767),(1456,17181909097),(1457,9372080983420290474079),(1458,8191322758109539254407),(1459,2576175539736011349473519827648544),(1460,1135039063399170237),(1461,631425589114503237263864086556),(1462,13134604255219358924836),(1463,122408425186410819356295234),(1464,119688342092277903713206338),(1465,1148557008368713906),(1466,1121517267924459668),(1467,15385107033861393260612),(1468,1148536114761842847),(1469,1148557009912430780),(1470,855784546461098119),(1471,999919528296767623),(1472,2555846082366163931527589801771038),(1473,12987070831177568526368),(1474,21104030021517404974869058380454166548),(1475,12617949347),(1476,138000857333908),(1477,999917328870326343),(1478,1135007168165814357),(1479,8458074323888559693652228924153924),(1480,959366236432547868),(1481,103669669163025493486485572),(1482,72845455265533976401526924),(1483,7859209291242790887558),(1484,13023815695588877959188),(1485,1868003),(1486,106691983639995675218427924),(1487,2352999702804366491168061698342932),(1488,633901773896658352168423350476),(1489,314470019017617729175188652064),(1490,9445881522748598763726),(1491,14093884498194169970782),(1492,1148536114761867423),(1493,62870636662092569238446220),(1494,12544348968460132958237),(1495,287234733948715498042615791684),(1496,13134644787616005505101),(1497,130307430326404),(1498,55315034729921375739551892),(1499,1148538315999994054),(1500,631404735070314397819431264404),(1501,4237628914443894711802668358145535070821646374),(1502,53199193144132843315757192),(1503,9445746363622755115089),(1504,1144052860663316671),(1505,981902380739747991),(1506,633902378470293655521213210786),(1507,314474553190503138225203937360),(1508,139104932864215),(1509,15385147574504980783164),(1510,140204444491992),(1511,9335178533710396661980),(1512,100617462005910),(1513,9445872513900143747292),(1514,140204713124056),(1515,1540279456911474710),(1516,1540282755513507862),(1517,140204444623080),(1518,2393564522011669832017055712542742),(1519,139104932995288),(1520,1720444884227964990),(1521,1720444884227964959),(1522,1144031963700273247),(1523,13826056359),(1524,1085469776657326242),(1525,1612353545368780879),(1526,1031424932129874068),(1527,38387896309805346374483999),(1528,1720444884227989535),(1529,2292184663456931934276724996833312),(1530,70126147164367078200475797),(1531,125358687838308),(1532,1148557009912447198),(1533,12986944725439730024479),(1534,12544240884268300673106),(1535,981901280825409620),(1536,572025878663061589),(1537,140754200436965),(1538,140204444623077),(1539,52896666541324006669254792),(1540,14093884498192559169598),(1541,9408852905719624155286),(1542,1153058409375604949),(1543,108209708072506589564157958),(1544,959367338091905181),(1545,1032479775975951629076266516540),(1546,1031427681043259561),(1547,860288145685758111),(1548,792726454291046533),(1549,16108085391),(1550,13577312602188096593959),(1551,3726665689638652657686),(1552,596759038729728526199278665860),(1553,309521886338924840862032855069),(1554,314473646385385897519372435488),(1555,14020088513050675216429),(1556,999917878961823879),(1557,14093884494345342246999),(1558,68010268423848631332905102),(1559,846777347407716521),(1560,981897982155915292),(1561,1022438075987951764),(1562,1139548706112372898),(1563,9482747966750479745108),(1564,12876304794493026664514),(1565,9187451419146071080988),(1566,2435177404754204680196),(1567,9445868009745927864432),(1568,218256145440774),(1569,3910970977696532979718),(1570,13577312605488242499632),(1571,1008926177124515936),(1572,262470492037476332790507159556),(1573,999917878961954963),(1574,1044931881915957381),(1575,16644735065),(1576,12618104422856248696854),(1577,77380587633858429484122274),(1578,262470492295739758674184388614),(1579,12618144951954360123423),(1580,6494015113553259978887),(1581,8264965591174996852832),(1582,1842018981268070406),(1583,20771479616327491572077834781940203566),(1584,68915524041597745390977052),(1585,12101532535099063140420),(1586,626466877633898932049064222870),(1587,115457101795695841719599151),(1588,8191327264456335212694),(1589,824254950418931862),(1590,9445881521098324369567),(1591,108205613165563493795848296),(1592,12282257556),(1593,1116993323573371012)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2715734,get4 s2715734 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2715734 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31d65eb891b1339 0x17ac533866110cd 0x20b263bc53105fa 0x31ee63b8c7998ea) (w 0xe7406f88dd0356 0x31f641a817718e2 0x315418b87430da9 0x31fe07481010d2e)) (q (w 0x123c1ce82fd18f6 0x30c4118835092a 0x9b4640c1ab0192 0x2fc6388bb518fa) (w 0x67c4ea83169907 0x19dc41680670a62 0x1b743a189ff09da 0xbf45eb86f70df6))) (q (q (w 0x20d42fa85e3073a 0x37c079874d1046 0x1da428a86348cef 0x2f5c37b86fd0dba) (w 0x31fc4eac5e318f6 0x19dc13782a305fa 0x17d424a848f073a 0x20d406480c31046)) (q (w 0x8fc2ea824b1902 0x2fc6388bb51906 0x1f0406f87968cef 0x266c5f689590322) (w 0x31fe3188c710f66 0x1b92640c0c70f4d 0x3cc07681ab18ea 0x22fc405819b01be)))) (q (q (q (w 0x19dc4dc8bed1336 0x12643068c7118fe 0x1e7233bc39d017e 0x1efc5da880b818e) (w 0x2fc63886771056 0x1fd233bc499090a 0x20b44e083150db6 0x139c298837905fa)) (q (w 0x197423588330bd6 0x2ed441a8837156a 0x1f2a273cc7102ee 0x229236dc7b312a6) (w 0x1b6c273882b06ae 0x3b4063801886af 0x305c0cd82cd11aa 0x2fc12189fb04ba))) (q (q (w 0x139c063878889cf 0xd5c05f8c711372 0x2fc24284990cee 0xbf4533435788f6) (w 0x1afc13480df0356 0x192432585d10ae2 0x20d441c8657056e 0x139e6388141176a)) (q (w 0x19de1218bb91199 0x37c15a87971165 0x230c0d78aa904d2 0x2fb44cd825b0322) (w 0x246c5eb4a678486 0x2ee617e85e5121a 0x152c2768b9317ad 0x14c4419882d1382))))) (q (q (q (q (w 0xe7406f8a8f162e 0x2a3a5c9c8350cae 0x6ac63a4c838a62 0x15c45dc4c8584da) (w 0x32142e88c878c8a 0x320c4168b9301ce 0x20d441c87b30cae 0xe742738c7114ce)) (q (w 0x233c32b848089cf 0x90c4a9867713f6 0x17fc2358bc4990b 0x20e441b88ed0ca6) (w 0x31c42738c85106a 0xad45f288a689cf 0x96c46181af04d2 0x20b25e2c243176a))) (q (q (w 0x31d42088c8585fe 0xca42c44c8987aa 0xece2ec864d0766 0x9a406f81ab1911) (w 0xadc1ce83b50d7e 0x139c41a88390f66 0x1c2c17e88188d7f 0x32262b880df135e)) (q (w 0x2fca2cdc7530b35 0x4843b9822d0716 0x255c2c48c1b0652 0x19542b888331912) (w 0x1afc2e886490c9a 0x23b40b88837087a 0x20ac24387b3056e 0x139c5e288351072)))) (q (q (q (w 0x48623d8c7107aa 0xeca1c5c0c70f55 0x19545528b9b0cd6 0x263449584811472) (w 0x32044fd838b0c0e 0xf541da824317da 0x4844dc847b017e 0xd5e05f8c7106ae)) (q (w 0xe741d9c0e71581 0x2fc4a988cb0cd7 0x31c45da8c7e8d7f 0x320405f86bf178b) (w 0x322656d84fa8d7f 0x302431b88b10b82 0x230c0d782690546 0x2fb42f18c7112a6))) (q (q (w 0x266c0c8824304b6 0x3b400c4c8b817e 0x1cfc63f844b0ce2 0xe743068ac1158a) (w 0x96c142899b0336 0x18c44ac80df0486 0x32244584c8d98e2 0x2f0c1918ba09913)) (q (w 0x2ad432e8b9b0bb2 0xed42f985c11912 0x3b43c44ba18486 0xa8c06386710032) (w 0x32345d08a990c6e 0x66c0c88bed07aa 0x1da464588eb1336 0x236c37b88e30dfa)))))) (q (q (q (q (q (w 0x31c4318895901be 0x1e725d0c5e3017e 0x3226562844b087a 0x32363d487d11149) (w 0x323e3c487d10f7d 0x2fec3d285910591 0x323c40587d102e2 0x9a415182b30c72)) (q (w 0x323455a894b035e 0x1da46458ba11912 0x1b3447188eb0e16 0x1bfc37b88e70dfa) (w 0x256414280df11b6 0x31c412186bf04b6 0x178c3188357017e 0x1b7428a8c7a8b23))) (q (q (w 0x1da463e8ba7047e 0x2b0437b86fd18fe 0x178c1ce80df11b6 0x19d228ac5f5106a) (w 0x6ac35b8c7b01d2 0xa944d5826f03ca 0x1afe41182a3054e 0x1b763b2842914b9)) (q (w 0x30c06486bf1812 0x2fc638839d0a2a 0x164441a85e306ae 0xf5c48d87f48a2b) (w 0x17ac29882fd105a 0x20dc55a865d1066 0x178c1ab839d0a2a 0x20aa28ac591106a)))) (q (q (q (w 0x3fc1eb41d783ae 0xe7437e871311b6 0x5c40eb40ff8bc6 0x300441b8ab51066) (w 0x164441a85151056 0x1c0a0ebc5911372 0x2ec16a451593f6 0x19c42c8cb9b0bb2)) (q (w 0xe2c303898d1256 0x299c4cd89fb0336 0x1afe05f824317da 0x83403385450081) (w 0x2ee42f28c7511d2 0x30c06480e71046 0x12c441687b31382 0x2fc1ce84e71906))) (q (q (w 0x20b2273c839106a 0x10f441982fd13ca 0x17bc41b85330a62 0xf541da841117aa) (w 0x139c41581711056 0x75c35f88351072 0x26e405f8c7106ae 0x2fc63881d70d7e)) (q (w 0x232c1d98bc483af 0x9b21abc39d12a6 0x90c24c87c918e6 0xcec0c244e78366) (w 0xef431c83650832 0x248c3b48147028a 0x2b0415481610d42 0x1f2437f86f70dfa))))) (q (q (q (q (w 0x37c639874b18a2 0x1afe2f1886d073a 0xacc60b88c3185d 0x139c35f826c9237) (w 0x6cc0928243098e 0x42c18983bc89cf 0x1bdc4ba86811246 0x31cc62887c90dfe)) (q (w 0x12142f1839d01be 0x238c5a6431382e2 0x152437b88af0322 0x18ec6288c151392) (w 0x232c21780e70536 0x2e1458087c914a2 0xc4c13782a31236 0x139c451848502e2))) (q (q (w 0x334069886f0366 0x18c43fd81d706ae 0x2a8419a43138bc6 0xe745f688af0486) (w 0x1f4421f8b9c86af 0x170443044e7873a 0xa34497463b86ca 0x122c3c146bf8bea)) (q (w 0x2fa43e8c231118a 0xa4c0d78c19044e 0x90c6398a751296 0xe7435f88cb0ff6) (w 0x22444ab828290c3 0x36c0ca80b5182e 0x218457d8a751392 0x232c3fd8243076a)))) (q (q (q (w 0x2d61ce87a70d7e 0x4341b2803d1891 0x51c1de86390042 0x248c3b4810b028a) (w 0x1bdc37e86810d42 0x314422484390dfe 0x126415480e70e96 0xd5c0b380b50f92)) (q (w 0xe742f183130f4e 0x1b5a05ac86d03ae 0x962141c2df00d6 0xad449588c3032a) (w 0x34c43781b304d2 0x1fec1218677019a 0x31ca189c0b5119a 0xc14002435790ee))) (q (q (w 0x186c0868343003a 0x1d6c093812907ba 0x1bc4248869f11ce 0x281c3a586f30dd2) (w 0x161ce844b148a 0x176454e84271785 0xd5c3e480051196 0xed42f28b9b09da)) (q (w 0x22bc436824307aa 0x145414280df17da 0x181c4a487fb0486 0x2eea00ec7a702ce) (w 0x1bc423d89610eb6 0x112c522874b0dd2 0xa144a588cb060b 0x179453a87fb073a))))))) (q (q (q (q (q (q (w 0xadc13481ab035e 0x37c05980db14a6 0x1e9c12183d5076a 0x1bc42e086ec86af) (w 0x232c2258a45000a 0x21b41ce82851296 0x1f2412c80e70ff6 0x248455481950bca)) (q (w 0x59c00e83570e06 0x2d446683130f4e 0x1612181d70ff6 0x760b8843d1601) (w 0x2d61ce8ac118fd 0xaac31c84190c75 0xb240a281471532 0x1b3435088e30ed2))) (q (q (w 0x58437f86f70dfa 0x2a1436d874b18a2 0xa8c05a88b110e2 0x230c10081af04d2) (w 0x96c5da8191050a 0x31c45f689531336 0x178c318824307aa 0x85462c80fc8557)) (q (w 0x230c0d782691236 0x143c37243138486 0x184c16c82df0a92 0x1bdc49188eb077a) (w 0x442fa839d17ae 0x95c18987ff031e 0x37c1ea82850536 0x1b921abc0d3019a)))) (q (q (q (w 0x6441ce80f3066a 0x124619a87c0884f 0x37c1ce8ac1084e 0x6bc61a44278322) (w 0x1c0416a82690bb2 0x14560798c1705ae 0x22a248c39d0921 0x61434689750132)) (q (w 0xd94165833b063a 0xef431c84190422 0x1da40858145028e 0x1bf434086a11246) (w 0x1d2c62886ff0dee 0x178c1ce849902c2 0x19c415184910133 0x109c28a80fd0076))) (q (q (w 0x30545c38191032a 0x33406983571392 0x75c1ea80df0556 0x272a0c2c1250486) (w 0x34c15e890f05ae 0x6cc4ac891b019a 0x2354554826d0316 0x6161218631030a)) (q (w 0xc4a108cc7114cd 0x26ca155c0cd04ae 0xb5413485d9035e 0x3cc60b870905ae) (w 0x24ac19a88b286af 0x3f4213c671066b 0x30540c8819506ae 0xe741ea82ab1392))))) (q (q (q (q (w 0xaae06980cd0486 0x200c51b82b71175 0x2632155c3d50556 0x1c241abc9c9032a) (w 0x9b40c581b31186 0x33406982ab1552 0x90c0eb81850422 0x2a644bc8c50830b)) (q (w 0x17642f984910932 0x90c5f685e31736 0x3f405d899b0322 0x3122108c0df07aa) (w 0x8408683650596 0x5140a383bd0c72 0x1a8449187690216 0x1bfc37b86fd0d02))) (q (q (w 0x1d2c62884490872 0x124424c81610132 0x305c05a82110076 0x37c2f1839d0546) (w 0x64412189fb17da 0x164205ac1d71336 0x9a4108c1af1262 0x96c0cd80b50ce2)) (q (w 0x2d61218bed1336 0x99c155c969182d 0x37c63a879e8873 0x1e942b98a728893) (w 0x152411385a309d6 0x14442f581cb0a1a 0xe7435f84490a62 0x198461f44498bc6)))) (q (q (q (w 0x139c4528809118e 0x6bc4a584490f52 0xdc21c82690356 0x27e4529819b0052) (w 0xed405a80b301b6 0x1412181d707aa 0x2af205ac0df030a 0x2d400a800b01b6)) (q (w 0x2c5a05ac185076a 0x292c28f44498cc2 0x1e94248c57311ea 0x743ce82fd0892) (w 0x14562f1839d0d7e 0x38c2c8cc550779 0x125428f87251246 0x15cc074c0e9091e))) (q (q (w 0x231c17e8ac715a6 0x21c427388a50892 0x14542f1839d0f52 0x2dc44885d88a2b) (w 0x305406d81951736 0x14544a589f91392 0xa8c0d5818b12b2 0x2d446a8aa904da)) (q (w 0x90c0eb83b50c62 0x9a205ac185000a 0x27ec5f6839d066a 0x8444cd81910486) (w 0x66c121825b17da 0x27ec0c884271336 0xe746388bed1336 0x10e407e42118486)))))) (q (q (q (q (q (w 0x24aa19ac0b301b6 0x27e44e48709032a 0x2cc1218269066a 0x109e22588fc866b) (w 0x233a28ac0190e02 0x1042213c7ab084e 0x31d43cf8c3b1906 0x1794182863b87aa)) (q (w 0xc16142839d076a 0x22c421f8c831149 0x2dac1ce8c7511fa 0x294c0a08427060a) (w 0x2cc06f894b0a2a 0xcd413381af0356 0x61405a81d70422 0xc161da83d5000a))) (q (q (w 0xb5c16a8b730a29 0x90c18289f90e12 0x2d410880b301be 0x2b32182c1d7030a) (w 0x2c06d43358166 0x8440598335060a 0x2d40c281d7076a 0x96c4a5873e8423)) (q (w 0x146410481ce860b 0x2c7c08a85c10d32 0x1d6c16481270c2a 0x1bc4366869f12c2) (w 0x5042f286f30dd2 0x29440b3844b148a 0xa8c1ce87ab119e 0x39c31d411583ca)))) (q (q (q (w 0x73e1ce83b50f12 0x8262988c83133d 0x14561ce892f039d 0x22c43e580e718e9) (w 0x17642f985150c77 0x45415b82091736 0xf541da80ad016e 0x2cc2056c243073a)) (q (w 0x17942e286e90be6 0x291428785d9166a 0xc9c16887010896 0x6416b832d0642) (w 0x6cc0c5839d121e 0x38c21340b784da 0x25840c04115822a 0x73c2e08a450dd2))) (q (q (w 0x18ec1ce85150bca 0x72c2988115056e 0x7ec05680b70052 0x9e44a581e303e2) (w 0x6ac1ce828504ae 0x2aa4136818b060a 0x1c22056c24311aa 0x2e6c38181e30502)) (q (w 0x27e44e48c15032a 0x62c0d98305015a 0x84446a8aa904da 0x75c0028185016a) (w 0x13b453740058486 0x20cc4e082fd0a96 0x31d2056c0630a66 0xf40a340b5873a))))) (q (q (q (q (w 0x1bfc34086a10216 0x58424c809911b6 0xa7c60b860d0f66 0x178c13c82a30faa) (w 0x2de0a488dc807b 0x1f5414e8a51106e 0xf4318826304ce 0x45606f8125073a)) (q (w 0x70c0e280ad1059 0x7d40f888371666 0x20e449580ad853a 0x1f5441a8267022a) (w 0x280a08ac1d7000a 0x20b43748531033e 0xe7417e8bb91032 0xaa404c4181906a))) (q (q (w 0x37c01d80f30f66 0x1d3443381808133 0x183404ccab50132 0x1441a81d7053e) (w 0x92c2ea80df024a 0x219c5dc41858492 0x7145998533105a 0x9a40c281f503e2)) (q (w 0x1406f8835073a 0x10f44c441cf822a 0x31f4104c82b090a 0x20dc108cac10f66) (w 0x73c0d78265052a 0x143ea81d7073a 0x2ee441641cf81be 0x17ac50e85310ae2)))) (q (q (q (w 0x2b43ea829f0c9e 0x20d41ce82690492 0x95e64189c0815b 0xa06491882b077a) (w 0x26c3a586f7087a 0x6bc14a88370bca 0x73c0908839015a 0x1f540eb839d022a)) (q (w 0x45606f8005106a 0x73e059843901b9 0xed40e78a510079 0xf631880df0faa) (w 0x73e0f88c1901b9 0xed401e8269030a 0x1408a80b3024a 0x168c332403d83ae))) (q (q (w 0x31dc28885eb0396 0xd405a882d0a62 0xa543a68029006e 0xf40d581af0366) (w 0x1f5441a839d0c62 0x1408a80b301be 0x2b40e7892a807b 0x2cc06f87d5076a)) (q (w 0x28e460d8158815b 0x20ac21e874b08f6 0x1f542f58a8f0caa 0x14c463c40b58bca) (w 0x7c44d980b4830b 0xd407e81850396 0xa543a688370052 0x6ac0d781b304ce)))))))) (q (q (q (q (q (q (q (w 0x4ac01e8839015a 0xf5408a80b30262 0x1f5441a81d7073a 0x1eca01ec0df000a) (w 0x1f541ce8ac1016e 0x18e2056c26301be 0x1bf43b480b590ce 0x2ad42f1849911b6)) (q (w 0x4da05bc835106e 0x53c0a4874d0106 0x1ecc07980ed182e 0x20d415180ad016e) (w 0xf406f80050faa 0x219c224882a815b 0x20d417e81810586 0x2b043d980f30e9a))) (q (q (w 0x92c2ea80df073a 0x45404c8836822b 0x2b413485d50496 0x494002883503ae) (w 0x193c489409981be 0x95c415843d106e 0x1bdc2178923077a 0xe742f2809b0e96)) (q (w 0x4860908839015b 0x1441a81d70132 0x84204cc03d01be 0x205a095c0df073a) (w 0x1bec37e87290ed2 0x20cc41584850136 0x20dc2f58ab50cba 0x37c0c285e50256)))) (q (q (q (w 0x994090839d106a 0x20d40eb80990356 0x26601e80df000a 0x20c09e842f11f9) (w 0x305c0a7814901ba 0x2b0408a87b304d2 0xe7405980df0faa 0x122c3b94115876a)) (q (w 0x37460c8227046e 0xa8c05b87b3182e 0x2cc06f87d5076a 0x20d441b8ab51066) (w 0x60406e4121800a 0x219c09082690baa 0x2ad41da80b301be 0xf404c8115106e))) (q (q (w 0x456002883503ae 0x2e4c415843d11f9 0x294c06e412181be 0x11ec41b864f0e5a) (w 0x45441c80ad0242 0x20d40eb83d5076a 0x2cc01e80df000a 0x31ec208403d8132)) (q (w 0x6141da85ef07aa 0x104204cc39d106a 0x26441c85ef151e 0x37c01e81ab030a) (w 0x20d41ce83d5076a 0x2754104403d800a 0x26641a839d0bea 0x26a06ec65d0fad))))) (q (q (q (q (w 0x12145f087690dfa 0xacc14a80dd1056 0x2dc55a87b31066 0x1f540eb8099106e) (w 0x20d413685d1047e 0xf413782a3000a 0x125449185908133 0x23d42618763091e)) (q (w 0x38c41584491066 0x75c1ce803b003a 0x178c13782a31046 0x1441a803d0132) (w 0x1d0c3b1401d8bea 0x20cc34b88f50986 0xbf4161882b0892 0x208c00e874d0036))) (q (q (w 0x9bc151826d0496 0x20d401e80990bc6 0x299200ec5f5000a 0xacc3d940b7873a) (w 0x197423589f501ce 0x2ad441980b71056 0x20da05bc2a30faa 0x174404c80b7003a)) (q (w 0x9bc002883504da 0x27041de401d807a 0x7c437b8b331246 0xe74056809b03ea) (w 0x195c643882c8133 0x11ec243882b1906 0x1ecc41a839d0132 0x2663d9883901ce)))) (q (q (q (w 0x7441c8703123a 0x1f540eb826d0ba2 0x29aa00ec03d000a 0x20aa04dc82d15c2) (w 0xe7417e8c7b0586 0x130a056c1ab106a 0x1124419886701d2 0xe7417e82c31056)) (q (w 0x6ac41a882303ae 0x1405685f50bca 0x19742bf882a815b 0x14c439585eb0dfa) (w 0x6ac17e809b0a3e 0x20d455a88670bca 0x740eb80ad106e 0x13ac4de40ad800a))) (q (q (w 0x1ba44b0851d0b82 0x193c41b843d0776 0x320c0cc85eb1056 0xe7417e809b0a62) (w 0x1c0c04dc5e5106a 0x740d580ad1072 0x143ea81d7007a 0xf637587f4803b)) (q (w 0x14c417e882d14d6 0x197422485eb1066 0x139c35f882b106e 0x174404c40ad873a) (w 0x1f541368703123a 0xa0437b40999072 0xe7447e8bd7087e 0x2640d5809a816f)))))) (q (q (q (q (q (w 0x1f5405b80df0e06 0x1e4441a80ad1072 0x160eb8005003a 0x1200ec9231451) (w 0x89c3e8400587ee 0x36c0e08c190a5e 0x2660d78bed0166 0xbf424c897b1531)) (q (w 0x26457d87c90137 0x1fec60a894b0536 0x26439988cc8133 0x22bc60a894b035e) (w 0x26612187fb1196 0x130a056cbed18c1 0x1b9445680f316be 0xc4c14d87fe816f))) (q (q (w 0x2da06ec19d182a 0x2fbc45640b78892 0x2dc55a87c11136 0x37445886e501e6) (w 0x2b406980cd07aa 0x305442e40b7824a 0x9b40c581b31186 0x49405680b71552)) (q (w 0x1ca45a840ad8486 0x22b45eb85730df6 0x7040d58808816f 0x2cc32e80db118e) (w 0x2dc2988bed0bd6 0x37c1ce83b50892 0x10fc0b58bdc816f 0xe743cf889b090a)))) (q (q (q (w 0x267a06ec5df0b66 0x2dc06e80e38a62 0x2642db83d501be 0x16cc2da85dd0bbe) (w 0x1f1a05bc3b5073a 0x37645688c718ca 0x14cc4fe84491919 0x1d9c54c8abf01ba)) (q (w 0x147439587290e26 0xa8c0d5818b05fa 0x2b405b88d504da 0x177c04c82430b6e) (w 0xe742d985b50bba 0xcd407e40ad876a 0x218c23580b78166 0x1fb445989dd16b2))) (q (q (w 0x233a06ec8b113da 0x14c464185eb0cba 0x3744c3835681d3 0x22c44f687ed1166) (w 0x10442f640dd81d2 0x38c06e89ed01d3 0xed404c80ad01ba 0x16d42d9839d07aa)) (q (w 0x2661fb85df0bba 0x156a056c1991401 0x20ac41c84850dba 0x17ac1f9865d0c9e) (w 0x2ad429888330bde 0x26441a8837105a 0x16cc2da85dd0bbe 0x1f72002c39d000a))))) (q (q (q (q (w 0x144264099920e 0xe3c1c987da81bb 0x78c4d98aee822b 0x4ae0b987ce8243) (w 0x16b2098c6f717ad 0x252c31282330b0a 0x7600e8bfc827b 0x2c320a4c0bf11f9)) (q (w 0x15cc53b414f80da 0x157c297850a82e7 0x6160dd86148303 0x2db20ddc5330bdd) (w 0x720e0c6ef0e3e 0xef200ec43f02d6 0x270c42582fd007a 0x28aa01ec5df073a))) (q (q (w 0x73e2ef8a81129a 0x75e1a9856d16f5 0x212a0fac92517f9 0x82617e884f07c2) (w 0x14cc10442118cc2 0x37400282110bd6 0xef2104c005108a 0x239c3788bd70202)) (q (w 0x13d453787190e42 0x19fc49384ed05fa 0xe7442789c310a2 0x177c51d41018bbe) (w 0x82408088448423 0x2eba080c0dd000a 0x210c493884b070a 0x8262ef884f1386)))) (q (q (q (w 0xe1411fc54b0581 0x14cc104884484af 0xed408084110bde 0x40606e800507aa) (w 0x73a104cb230af1 0x73e05f8a3d0536 0x1bbc4b089ff0b1d 0x73c10883bd0dd2)) (q (w 0x13b417e8ab51096 0x177c1ce865d0bca 0x14cc2f441cf85be 0x23a4083803c84c7) (w 0x1214131884b064a 0x210c5ea88510bc6 0xf541da81cf0822 0x37400282df073a))) (q (q (w 0xf600288450202 0x7ec1a784490add 0x2a4c130850d0a16 0x1b3a080c19d0a62) (w 0x41e286850b006e 0xec1de8b0b18a9 0x1cac3a389230dfa 0x123c50c80cd0e4a)) (q (w 0x130c3c98b51092a 0x17742fa8a630ae6 0xe7442788511096 0xa142f280bf1076) (w 0x17542758a910892 0x14c46418101020e 0x104432e83b5033a 0xf429885ef0bd6))))))) (q (q (q (q (q (q (w 0x37400283d5076a 0x9140ca81e2807b 0x376461825b04c2 0x2f72080c237029d) (w 0x154462f414f82c6 0xa061fb803c839f 0x1614080051041 0xa0622c8469002d)) (q (w 0x53a14fca7d076d 0x161c326414f890e 0x4f61c6813c860b 0x1fd214fc2df053d) (w 0x7f42b7431385fa 0x41c286850b069e 0xcd660b89aa83fb 0xb4a0a8c19102a1))) (q (q (w 0xed4208435794da 0x24da1f0c5ef07aa 0x13ba213c447086e 0xbf446884398b82) (w 0x139e2b984850986 0x78a00fc01f062d 0x1f6a11bc2370462 0x1f6a233c45708ce)) (q (w 0x29a41de436b86d6 0xef64a3839d05be 0x6065e785cd0301 0x2972277c22d12b5) (w 0xa1409f45158bca 0x139e2f184e68a3b 0xbf4195843907ad 0x133a21cc5e30ae6)))) (q (q (q (w 0x2b9228fc5970ea6 0x15e62ff864706e6 0x9ba165c2cb18a9 0xb7c108457f843a) (w 0x10843ed42119152 0x163e21f87a68b0b 0x1646457852b1189 0x17164b088ff102d)) (q (w 0x19222f4c7df03c5 0x287449585810b0a 0x24a431585650ac6 0x158e32885ff0ff6) (w 0x1e722c2c59f1439 0x15942c2459f82ce 0x18cc1528a708acb 0x162450445858c6e))) (q (q (w 0x15a460b85e88c4b 0x15e431245698c5a 0x18962ba892c8bd3 0xd42215c42b0245) (w 0x90c0c143518066 0x18ce2f18c2a8307 0x2d5a31cc2cf1575 0x17844b3463b8bca)) (q (w 0x6fe29281be8cef 0x14da34cc5e111e9 0x177c2a145378bc2 0x13f62ed84fc8a87) (w 0x2892090c8c30241 0x2af406e46bf8bb6 0x15962d0856481bb 0x25d22d0cabd117d))))) (q (q (q (q (w 0x177460946cf82ca 0xa0e20282828daf 0x5fa0e7c539039d 0x17842e2417f8a72) (w 0x189629d86248b8b 0x13fa36dcabd12b1 0x14a426144ff8bca 0x122e1ff848a8987)) (q (w 0x4f221cc5290871 0xff40a7413d8cbe 0x16162f08584829f 0x2eca36ec29b1275) (w 0xf44283878f000e 0x96c2e8862d0bae 0xa6c06b826108e2 0x1bae32e8a4c8a0f))) (q (q (w 0x40231dc5270c75 0x39c0a7410182ea 0x17262ed85c8829f 0x29822b4c2950ad1) (w 0xe745cf46ed85be 0x1d0e29180048e67 0x173430180ad03c5 0x19742f540ad8ad2)) (q (w 0x8423a9c3e10c07 0x84600285390a7a 0x2304464852b0009 0x1e3e29480048a7b) (w 0xe7429185310421 0x139c44e42118ea6 0x84401744e7916a 0x22cc55a853c8423)))) (q (q (q (w 0x1d4e24c8be28a7b 0x20d4108c3f70421 0x1f4629380048f9f 0xef23ebc2111172) (w 0x163c4d843bd8bbe 0x22bc60a82fd0536 0x2334242839d077a 0x206c3e7821102e2)) (q (w 0xef6108884d1146 0x119a2c7c7d7005d 0x67460a8181027a 0x163c457802f0ff6) (w 0xef4108884d0f9e 0x22e43c7802e827b 0x4f6108813d118a 0x1fec2b185831439))) (q (q (w 0x206a0c0cb450ca2 0x60442643bd8422 0xef40028529118a 0x84445c87cf027a) (w 0x6062fd8936827b 0x1e3209ec3f70279 0xae41824211818e 0x20bc3e84305897e)) (q (w 0x8da1dec82d005e 0x8de13481c90492 0xed41ea80e30779 0x2d8400240e3805e) (w 0x38c32e802f105e 0xef6293882c81c7 0x14c401e84e70a79 0x2f5413183e10a46)))))) (q (q (q (q (q (w 0xe741da83d50822 0x180c01ec02f01c6 0xb7c5bb872481c7 0x14ec454863b0bbe) (w 0x2cfc0718523000a 0xfdc017803d0cba 0x32044a9884c807b 0x38e01e813d017e)) (q (w 0x4f611582290d71 0xf601e80e31069 0x1c22071c5d504d5 0x2c0c0f1446781e6) (w 0x5c3dc44e79296 0x158e2cd84ce8a7b 0x1aba2c1c42f1349 0x209447c458f8d16))) (q (q (w 0x62c136459b8bfe 0x28c40524603831a 0x2a20a6c11b029a 0x1a2e048815b06d2) (w 0x159e2b382eb0a1d 0x71462681f90351 0x1f3e10a81e28353 0x5323e8c3810b2d)) (q (w 0x1f420a6c07d02ee 0x18ce319831d0a9a 0x2ab23e8c34505e5 0x1d323ebca990932) (w 0x33c50947df819e 0x4c00b82d09013 0xcc617782eb0662 0x1e121d8c5e30761)))) (q (q (q (w 0x29240bc45b08da 0x292019c033005a 0x13040ad481b811a 0x1306047868b02aa) (w 0xf7a345c06b0f05 0xadc1274825922a 0x37c60f424f8562 0xac6134826b0356)) (q (w 0x2c2c5f583a31891 0x238c0a8485d97ae 0x139e31784e682a3 0x1342317cbc30bb1) (w 0x2a2221c37f0886 0x170c21c4861844e 0x2e1c3ea44398986 0x114e61c84528987))) (q (q (w 0x22fe2ba83031219 0x145246dcb291181 0x237647388ff11c2 0x1142474c53b0c75) (w 0xba2228c5390a76 0x18ec4ce86b5041a 0x3b423342e991d2 0x239c47f83b088cf)) (q (w 0x23a62be86348763 0x2d4a25bc3a9096d 0x2c2c36148f580d2 0x8ac2cc46c385fa) (w 0x241e242843891f3 0x244e47389610d85 0x133c03380690e16 0xbf42f283fb1306))))) (q (q (q (q (w 0x246e31183d2922b 0x2e3a492c36f0b11 0x1142494c52b05be 0x2f32228c8b5070a) (w 0x101c44e88b907e6 0x364551492d9182 0x21fc58287a0925f 0x2694217843d088a)) (q (w 0xe1458787410e26 0x22f42918655116a 0x58c5ea85ef0bda 0x1d064478ba90f86) (w 0x10f429483851211 0x195445e88b50bba 0x14ec29f85390c9e 0x10f44ee88bc9213))) (q (q (w 0x22a2498c7f1085e 0x22d405f8c0500ae 0x1c4c24089a513f6 0x1d5c3ad847b04ee) (w 0x14e42ee867311e2 0x24c4121853f0fe2 0x7e42b2856c8ce7 0x27245bd83530a06)) (q (w 0x22f2281c5eb130e 0x21fc48485030ce6 0x1f0c0b187410816 0x29ec44e882f1752) (w 0x223c42387f11172 0xfa22b2c92d1182 0x1142204c3a70812 0x2a942d6456d8a46)))) (q (q (q (w 0x1d065e488b88ce7 0x103445c4909911e 0x24c616f8b3a925b 0xa14498896d1635) (w 0x60c53a88a910fe 0x61c2f786df0a62 0xbc41789478486 0x22e4294840d1896)) (q (w 0x5dc513847892a7 0x18d415487c301ee 0x10bc308875111fe 0xe3433084e909c6) (w 0x14fc29c8953116a 0x22f4194831f0a76 0xe362f088b9081a 0x90c5cb8aa30dbd))) (q (q (w 0x20bc454840915ba 0xe342ee85db10fe 0x22f445c840d1896 0x223c2b287f11212) (w 0x11544c8438d908e 0x1b7c34e82ed05de 0x289c2048add138a 0xbb620687f1074e)) (q (w 0x102614289f9105d 0x1d4447f85e10c69 0x14fc20482a91636 0x30a463444098a76) (w 0x115662586df01f2 0x10341f78be718d1 0x115420487c301ee 0x312c176887f0bba))))))))) (q (q (q (q (q (q (q (q (w 0x159445c88bd081a 0x1d041c68847111e 0x176c45442ed911e 0x148c2988a57128e) (w 0x90c0c385ef0612 0x1d0445e802f105e 0xbb4253892d1172 0x22a2176c847111e)) (q (w 0x10f402b8815182a 0x96c05f865b117a 0x14a445a438d8486 0x28442f5887f071a) (w 0x3e436f438d8a46 0x2c9440a43ef81e2 0x1d8c49188e3071a 0xfbc46a82a30c6a))) (q (q (w 0x14ec29f89f91392 0x10fc43f438d9172 0x15b43d089a51422 0x2c6c55a829b116a) (w 0x1da4475873d0e26 0x5c414287630ece 0x1f0c07b826a87df 0x236c31a848d0546)) (q (w 0x14fc1c6881507de 0x22e412186310a76 0x21fa1c6c5e1111e 0x14cc45e8a110bba) (w 0x3dc63743ef956a 0x1ec439b87c312c2 0x22d4294838508a2 0x16cc40a840707de)))) (q (q (q (w 0x223c29f88b9071a 0x2b21c6c89d0486 0x20ba056cc6b0a62 0x211c2b282ed071a) (w 0x229433088c685db 0x1ee1a1807a871b 0xc2219ec33d0ab1 0xd0e1f583ed0976)) (q (w 0x2cfa1f5c4450b91 0x136441643ef8d0e 0x63c2ec44099382 0x5843b64451831a) (w 0xf4414445582da 0x238c5934479904e 0x13a61da8c4e89c7 0x16b229dc2df164d))) (q (q (w 0xf43f0436f86de 0xf45ff453f8fca 0x1c07d4559968e 0x185c2da861a81f7) (w 0x12de22e84b68acb 0xc2a2b6c52918c5 0x3c4168430b87ca 0x10041e043e581f2)) (q (w 0x16ce25488808b5b 0xfdc29d86f50a29 0x11841e54617873a 0x2a4c50743318662) (w 0x10cc18e41a5834a 0x186606b861888c3 0x186e16982d507d1 0x11143738b390031))))) (q (q (q (q (w 0x20fa32dc42f087a 0x1572343c841007a 0x2bb22aec6b90e62 0x19842f643838706) (w 0xdfc3e986f88deb 0x1b3c4b188e106f6 0x1da40b282a91446 0x1cc624383d90dfa)) (q (w 0x241a3a0c3871305 0xa144e4476d87f6 0x15c40d581bd0e2a 0x297c32582690be6) (w 0x192e12182b70962 0x79424b80250a81 0x12045d884f709ea 0x13fc40c847b0e32))) (q (q (w 0x176c17e852709da 0x1a4033885c804b 0x258438e810b1762 0x1d443ab868111ce) (w 0x272414287dd0eba 0x27ec0ca85f3017e 0x13b41ff84810c8a 0x125e12185e50a4e)) (q (w 0x6ac321862f04d9 0x11ec2518c1f0562 0x5840128571092e 0x221c2a5864b0f76) (w 0x90c2f585030a6a 0x1f8443f8853104e 0x195c1ff83d510fa 0x962c68b9b0bca)))) (q (q (q (w 0x239c40c8af107b1 0x128e58b802e892f 0x9632b80251106 0xadc52f85d104d5) (w 0x9406f80e70f76 0x2cc07e40258cae 0x170c1428bca8a83 0x267463a89c90e4a)) (q (w 0x9a42f781ab037a 0xadc34b88270486 0x120c23e87bb063a 0x245417182dd090e) (w 0x152c1c282c1101a 0x221c44181710bb6 0x21fc429864f0caa 0xbf429384ed07fe))) (q (q (w 0x9443d84110bda 0x2032012c3d510fa 0xf5426384110376 0x9444489071106) (w 0x1d84443464387fe 0x1f840d581af1296 0xaac1344645850a 0x27e40cd899b0c8a)) (q (w 0x2722155c2430fc2 0xcd413681950c8a 0x1b9a322c2430fc2 0xaac32280f301da) (w 0x19161ff84388557 0xaac3dd864b8932 0x190c43d84491106 0x94444887d101a)))))) (q (q (q (q (q (w 0x26dc47a4025904e 0xffc34b80470e56 0x1ac417e852709da 0x190e20685f08557) (w 0xd1618f83450b15 0x162e25c84b30f09 0x14fe3758bc90a7d 0x2fc10880dd0fa9)) (q (w 0x193c2f440dd83b2 0xe141fd8a168423 0x1c5624385e985fa 0x1ec62ff83a708a1) (w 0xd6e1ad82fb0629 0x20362ff86511515 0x206240ac3670611 0x23fc2b986990b4a))) (q (q (w 0x217614284c28b4b 0x22060c78189145d 0x543fd85310dc5 0x15ba46dc0110016) (w 0x180a470c50b1102 0x2c00a874701ee 0x1cb43a349098022 0x121c40187af0c9e)) (q (w 0x440058015090a 0x3741e0472d88f6 0x20f42ef82df085e 0x254446d86e50a6a) (w 0x1ec45d287e1063e 0x163440185ff0c9e 0x1d1423d8171070a 0x2c00a87fb0e5a)))) (q (q (q (w 0x24243d740dd8022 0x1cb43a280dd091a 0x4400a800b0ff6 0x1b942178bfc81bb) (w 0x1524178850f0c4e 0x15c42c48597063e 0x7640c781890b1a 0x4400580150a52)) (q (w 0x180c15d472d8fc2 0x1cb45fc84bd07ce 0xe6c46887450f62 0x17fc327821108a2) (w 0x23fc39e8be11006 0x1c2c388892311ce 0x163406e84cf0e1a 0x764008800b002a))) (q (q (w 0x1fec0b8838503be 0x2ccc49486e481bb 0x35c01782270fc2 0x130c12e82c90542) (w 0x1c3436687d510ba 0x63400a81d30e2e 0x62c0c480110016 0x1ffc3fd817103be)) (q (w 0x2e4412e421181ba 0x1f540c48011031a 0x269421e86e7088a 0x3743ff81710422) (w 0x37600880150016 0x2c00a88bb0e8d 0x37606e82a30022 0x63c0c481d311c1))))) (q (q (q (q (w 0x8465cc84c8831f 0x237a15dc3290c15 0x3721f3c2db0aa2 0x35c15040dd880e) (w 0x6340e984c304ba 0x6363ea81df0312 0x15cc2fa80990b31 0x14d204cc54b0a4a)) (q (w 0x29ec54787e5000a 0x14ea0e9c7e90fe2 0x17d43ee87570e3a 0x1f8442e81d31006) (w 0x13c406e858d031a 0x1ffc2ed854b0a4a 0x77e298802e83a7 0x16340e987ed031e))) (q (q (w 0x21bc06e87e90a7e 0x37600580150022 0x13d20c7c4650c31 0x74e2e3842f12be) (w 0x21bc150c40d07d1 0x37416982d508a3 0x12ac0b087b8897b 0x5c462344bd897a)) (q (w 0xc84193832d097a 0x10dc30a44bd81ba 0xb4c25484508987 0x1d32228c0dd05aa) (w 0x21bc32787470a06 0x90c31e44c981ba 0xa1460a45358bda 0x23ac4948615166a)))) (q (q (q (w 0x26942ee86e30e1a 0xfcc20585f30dce 0xb5c12185350bb2 0xb4432d84bd05aa) (w 0x311c26487010e9a 0xc9c3ed82d308a2 0x1d1c06e8321065a 0x186c1f989cc88a3)) (q (w 0xcb4263848d098a 0x1ee425e80dd064e 0x13d2264c4510e12 0x13b44aa84f5861a) (w 0x1b942a585db0fea 0x17bc2fa85230a62 0x1d8c3b288e30e4e 0x2f2438086e317c6))) (q (q (w 0x311c20682a108f6 0xb4c19687b90992 0x37416a8321064e 0x1712264c4510e12) (w 0x23fc5f085291566 0x311c1c284cf0e16 0xfb420e847b07e6 0xcb426480f707e2)) (q (w 0xb54190832705a6 0x114438484bd01ba 0x111c1f3441d8e8e 0x107620e886e87cf) (w 0x114606180c90ce9 0x42225ec40b079d 0x2e441e84109880e 0x1592264c42f088a))))))) (q (q (q (q (q (q (w 0x23ac2a58a830712 0x14d62078bcc8713 0x2cd2284c5310a11 0x1c34031838907de) (w 0x5c41c289a51302 0x1c245b987010992 0xffc17e82d7120e 0x14a436f80050dce)) (q (w 0x10745a382d105aa 0x3741968321064e 0x1d821c4c7470486 0xa3413486e50356) (w 0x18fc3848b910a62 0x1c045e683cf0bde 0x311c375840f149a 0x1d1c12185d90712))) (q (q (w 0x1b7c16b80050dce 0x10745a382d505a2 0x3741968321064e 0xfbe37183898a52) (w 0x8fa0eec5dd03b9 0xfbc3a6423f89da 0x128456843ef90de 0x16ec2e183dc8a7f)) (q (w 0x17042da829e8c33 0x82435c429f8b86 0x1842104c289051e 0x14141e74289853e) (w 0x10f4467434d869a 0x238c42483b68a0b 0x17a230dc5df1246 0x23d4361463d97ca)))) (q (q (q (w 0x239c4b089b70d87 0x179427687190e42 0x233a36fc3ff05fa 0x13e42ed82d91236) (w 0xaac20b44f989ee 0xf7428a88d3135e 0x1b4c4ff88e70e22 0xf4c1c282d90ada)) (q (w 0x233c3758623114e 0xffc36f84f90a96 0x96c44c85e505fa 0x21d42eb839b074e) (w 0xec5ae85ed09da 0x14cc46488550e12 0xaae2f788b30a46 0x37c233863d1131))) (q (q (w 0x229c428826d030e 0x105e46786eb02ce 0x179417e83ff0d85 0x21d442881871132) (w 0x25844db803b09da 0x13dc38c872111ce 0x232420b85db0a96 0x6442f78533037a)) (q (w 0x1eac3848a7909da 0xaac06b80d104aa 0x674459819b0322 0x19c2f2891284ab) (w 0x119c19a42ab80d2 0x163c04544179006 0x119e033806b035a 0x23d40d680af0a89))))) (q (q (q (q (w 0x1a044ff80430216 0x1a840a3836508ce 0x1bfc37d82a3041a 0xf7c1588c1f09fe) (w 0x1f345f2816301ce 0xbf44288243082e 0x20e443a84ed0a4e 0x103c45383f31166)) (q (w 0x954444840b1132 0x22240ce819b032a 0x1342057c8cd1072 0x207a0b1c37f0882) (w 0xd425e40af815e 0x1c8201ac3a70072 0x2e409b403982ba 0x1094091415d8166))) (q (q (w 0xa3c2a9856484ab 0x1304109889e851f 0x22921b2c08d12ee 0x2d9a1efcbd5179a) (w 0x100c58c4417890a 0xe4c1c78784884b 0x12f60ef85ee88cf 0x21619184690109)) (q (w 0x77204ac2230129 0xdf42cb41dd853e 0xa7e0df87f48447 0xc8e41b864f15c5) (w 0x2082260cbd5106d 0x149c27f80df1356 0xfcc01782fd09da 0x15c440b859b0982)))) (q (q (q (w 0x23b4504857908f6 0x20a441b864f0faa 0x2082260c82d0646 0x13e63ea859b1256) (w 0x12fc26688250f65 0x134c395454588f6 0x15c42c0863b1066 0x1e440b4854517f2)) (q (w 0x13e42178471102e 0xfcc207882b05fa 0x20dc19188290c9e 0x20dc5ea84c1105a) (w 0x11c659f802e8647 0xc8e41b83230c9e 0x20dc3278b3f1009 0xc8c5e484788983))) (q (q (w 0x276c19744d3906e 0x17fc4fa8295085e 0x21cc3c8432f8c9e 0x20cc1c2852b065e) (w 0x270441685df0faa 0x20dc4b784c1104e 0xad4269882b0646 0xbc41b8821156a)) (q (w 0x8741378820865f 0x14ec0f581a6843b 0x132c088837b09da 0x1c7c3868127135e) (w 0x1bcc37789230d3e 0x1e444dc843f0062 0xf8c291821d052a 0x1f545ea895112de)))))) (q (q (q (q (q (w 0x130441685df1046 0xccc23d8a09104e 0x23b42c58353050a 0x193c57e87b302ca) (w 0x11e419785b31056 0x1c8210ec8370646 0xe429d43238e26 0x14942ef8401070a)) (q (w 0x2ad448388328073 0xfec10e8839005e 0x3dc410432f906e 0x11ec24687e70f66) (w 0x87441c81711746 0x101c1c2832f1052 0x20cc10e883910ce 0xcbc414840b04c6))) (q (q (w 0xb341a14263906e 0xaa441087b301ee 0x102c1d382630546 0xcbc414821d1072) (w 0x10fc1628bf284c7 0x5c41c285290f22 0x1cf458481fe8687 0x26945f98711044e)) (q (w 0x152401c41ff870a 0x15a43168b6f105a 0x20c0ff842f0876 0x65c0b88343052a) (w 0x17441258771083a 0x31ac135852903ca 0xb344198867066a 0x20843d98ab501ee)))) (q (q (q (w 0x208c3ea82a30552 0xcbc4148837105e 0x20e4131896f104e 0x30740204039843a) (w 0x26dc39c8aaf0636 0x1c6439088e312c2 0x2e2c34a40838a52 0x32431680eb0b9e)) (q (w 0x1524001800100d2 0x20c0d38b270326 0x79414e85df09da 0x2b419a882d1382) (w 0x178441488370faa 0x87441c85730a52 0x20a441080f70f66 0x12343d9847b065e))) (q (q (w 0x1a3c35886a9085e 0x1224411882f0862 0xe142b980391746 0x209c10e883912de) (w 0xb6c1db400184c6 0x2cf42da85c3126e 0x1c2c49188ff157e 0x134411582290e1a)) (q (w 0x178457b852917e6 0xe142b98ba30912 0x10fc00087908007 0x20e441788230006) (w 0x98c4b78827043a 0x2ad441940018072 0xbc41b81710002 0x20ac5e488368003))))) (q (q (q (q (w 0x1bac23c40398002 0x441588370072 0xe6116848a8003 0x289a041c9bb0061) (w 0x13d448640ad81ee 0x1d443ab89610e3a 0x23fc2ad40eb89da 0x64e00085f50e16)) (q (w 0x1bc428c85bf17f9 0x1c6c0d587210e4a 0x15c42a481a90a76 0x13b429385af0b62) (w 0x6a62df81f4832f 0x7d621e85dd0e65 0x7fe59f83bd0009 0x1afc10ec5c716a9))) (q (q (w 0x27042a5852b17fa 0x2362116c5dd105a 0x93405e4263956e 0xa761988784852b) (w 0xcbe5db8b7f0611 0x252198c0f707e1 0x19c337409586ea 0xe9c1f4434380d2)) (q (w 0x154419e43758816 0x1b4461386110482 0x16dc2e084ed0e5e 0x1a415586750cd2) (w 0x23ac4c0831500ce 0x2c2c387897d0e1a 0xff4268870b11ce 0x23fc3d1424182e2)))) (q (q (q (w 0xfc219ec57312c2 0x145a132c5d704ca 0xe6c2e383e905ee 0xfa60008834877b) (w 0x2c1a218c2a70d71 0x18e41db443b80de 0x3c413640c98192 0x179c37043b78496)) (q (w 0x11e6242857b11a2 0x2432245c4e30e71 0x32142f081bf0a4a 0xe9c150802f05ee) (w 0x183457186651066 0x130643386310002 0x20b416c88e30b4d 0xa741e587630a52))) (q (q (w 0x128425384d50d96 0x20cc33284c108f6 0x43068631074e 0x6ec017429d95c6) (w 0x1f7a14ec29d0983 0x2cc16940d581aa 0xdd61ba8add0fce 0x28b214ec29d1069)) (q (w 0x18dc5d3820f04e6 0x129c3c2420f8bea 0x102c41a42738942 0x18145a0429d853a) (w 0x17b4320826e8943 0xf2c06a83e500be 0x1f54205869d16ea 0x1e441d3842f1042)))))))) (q (q (q (q (q (q (w 0x20e4254882b088a 0x17e1f48835053a 0x19244fa82211309 0xdd45ba43e98bfe) (w 0x132e1d3840b0d3a 0x1f54217805f106a 0x238c475893880bf 0x1494245859889a7)) (q (w 0x152c204448b8ae6 0x10264718923105a 0x248c16f854b09b1 0x292c3fa44d991c6) (w 0x13c37344e397c6 0x1f3a059c0b30052 0x70c27ac27903e2 0x96012887889f3))) (q (q (w 0x11e228bc16b1845 0xf6417183a31656 0x1c9c5d884fb0a2a 0x1d8c3b288e30852) (w 0x13b42ed84850bc2 0x151629383c305fa 0xe8c23c82e3003d 0x18ec1ec8bb1008a)) (q (w 0x1514293899d0a2a 0x1d8c471848505fa 0x1d94393897d0852 0x171c023401f89da) (w 0x258447383d907ae 0x384072866e808b 0x3861468798808f 0x1fda1ebc3ef0e69)))) (q (q (q (w 0xeb430040dd81ba 0x46c2528c2c87df 0x15a61ff88948a8b 0x1b6a2bcc1610f11) (w 0x160612189fb10b2 0x162e06680d307ad 0x163e442803d1129 0x107e1cf8437083d)) (q (w 0x1bb22cdc17b100d 0x1a9c33484510742 0x16be03380690d46 0x1ea064c0c90771) (w 0x174185407b83da 0x2b625580ac80bb 0x69206ac0d701a9 0x177c49841a581b2))) (q (q (w 0xc2e1d6853e83db 0x14ea1d6c5e5117d 0x193c281453b8bbe 0x14fe20089288a07) (w 0x69a29cc5390ab9 0x2404241a78bbe 0x15762ef8616810b 0x7d21a2c34f0689)) (q (w 0xb7c30d41f587ea 0xcf62f0833c869f 0x8da2c0cabd0b01 0x178c04d423792ba) (w 0x16ce2f187d68137 0x3aa2dbc3370fa5 0x16fc1de40eb8a4e 0x3fe1fa80fe877b))))) (q (q (q (q (w 0x18ca144c5df0511 0xfec39845bf8a56 0x83e594820e8b9f 0xf5a2f3c92b15b1) (w 0x46c08b8601801a 0x186e0e88a9e8c2f 0x290a319c37f0ebd 0x4fa007c00f01e2)) (q (w 0x1afa31ec46b0536 0xe5c5ca46498bea 0xbbc619850c8d1f 0x2aac0f1469d833e) (w 0x38e07189570d7f 0x1afe2ea82490d7d 0x38e135824901c5 0xe34207878f110d))) (q (q (w 0x131c45e85eb0bde 0x12361c897103a 0x16fa368c81d117a 0x23d421c8697092a) (w 0x1ca44db87370ece 0xc4c2b9872b12c2 0x221c20783df119e 0x131c43888bd0da2)) (q (w 0x231c1ff82fd1162 0x1b0c29185310a66 0x1e3a361c897103a 0x221c40e86d1917a) (w 0x2cfc45846e3912e 0xe34390c0050a4e 0x131c45e88870dc6 0x18d2371c897103a)))) (q (q (q (w 0x18642df859d0862 0x1cac39486fd0ece 0x79429888b10c76 0x125442783350bde) (w 0x206439b8439150a 0x21c445e82fd0a52 0x15cc44b85e50ffe 0x17c446383df119e)) (q (w 0x207426386e3081e 0x10c644b83ff0d86 0x207445e8721110d 0x20da2dfca4d112e) (w 0x3b438086198306 0x10e4542884f01e6 0x131c1c68431103a 0xffc2df8657119e))) (q (q (w 0x1b444434431912e 0x131c1c6881d0862 0xfb21c6c8970b7e 0x138c1e582f707ca) (w 0x2d741ba847b09aa 0x213c05687cb0c32 0x29ec46787ff074e 0x22c451f8643118e)) (q (w 0xe3420685ef0a62 0x10640604375903a 0x248c3768bfd028a 0x1d8c19986390d42) (w 0x6c0b082a90ed6 0x10743e58be3154e 0x3e407b847b094e 0xfb41508a5701be)))))) (q (q (q (w 0xbdc17d830114aa 0x233c2068871117a 0x1402060c40514f6 0x26dc47a83170b5e) (w 0x1c94395892311c6 0x177c20284ed121a 0x2fc43b88368543 0xc3c0b0810a8667)) (q (w 0x37c07b8c1d0f96 0x6ac2a789651886 0x1cf4557859d0a76 0x1a044b088ff0e3e) (w 0x1bb437986e90dde 0xe6c0c3841d0666 0x213c0608a570bae 0xa8418082f7080a))) (q (w 0x15cc1ba888715b6 0x22c453d88cf0bc2 0x231c2f785230a62 0x103445e88710c86) (w 0x60c81d071a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16711581820),(1,21103786607843360295329389220886724640),(2,761166618121920597),(6,119860593524869),(7,8191322758109472415891),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(14,34155881083313711586361373),(15,7768477352751411286579304339267650),(18,9187505487084369928276),(19,7674638256168252850309),(23,168),(24,1531279404817883165),(25,7674732831760427630725),(26,1121514519010779269),(28,69826572378129),(30,16979255381),(32,161631296610313),(34,1022627332851365809750671024198),(35,1787965338030366724),(37,124824173590529663033212935),(43,12544240887017348177940),(44,13826056335),(46,14564253847),(47,118211795648605),(61,1207024624592855044),(65,1715926989540073501),(66,68009641239055924328562821),(74,131402243891334),(75,855784546461139112),(76,4686036006804832878640),(77,4686022482261116076063),(86,1013428127954034847),(87,139649050722388),(88,1134986279256858705),(89,954846144130785364),(90,14094393435189236449342),(91,7896161313540579451029),(96,138555177050236),(100,56494542842844045061542538519958290438),(106,117108525670534),(110,1966243),(112,954848891298807869),(113,72846230096351712607748246),(116,1153058408838643924),(117,115154538272372861508034641),(125,819742003734659205),(127,1062190941012775684812911058965),(128,6383334645262242160775),(130,292188911957433196355370123284),(131,8560320698774942154901),(132,287233524764600932335123726368),(137,10404224882845128286229),(138,1117016417277452433),(143,9224371956933029240979),(144,77075699505508196780597405),(149,1585320401323098129),(152,1873545829336891414),(158,1842034377115516977),(164,5497652202105595404310),(165,76473819180403598646591638),(166,557121078272726585324201902213),(167,4353868501142683140127),(168,15385327715191540777061),(169,62871189992352237745176712),(174,6936696433976968110220),(177,12987070831177165807648),(183,193520556818449),(185,108203546882511666299076678),(191,279807395833728110513388732462),(192,2576170584952838601561957374214188),(193,959367338091946117),(194,2535603292888619861287167127601212),(195,968374537145360519),(198,16913178787),(199,1013428127954018461),(201,13024522811310728945758),(203,191583959063845219131762161635848574841921831124508740),(208,99517413433477),(210,1044961021927006341),(211,13134550210374361849892),(212,13023937299926112469077),(214,161631296610310),(218,7969961830873688367239),(219,95668787273862),(220,100067236438150),(221,136905372663977),(223,1616862093603905637),(224,12581201933008072376356),(230,14020088513050675290157),(231,309519165997544756919495245870),(233,59155838735741774843885306342414114884),(235,77078356174462170833584300),(238,309517654655852345189890433106),(239,16712016101),(240,210565000257567),(241,102266259734690),(243,14020088513049668231213),(245,307042983687519092713074475045),(246,1603340298196131925),(247,1026918033095172228),(250,37782510954693660795731988),(251,125355601207437),(254,41875550220003123967880284606563614877),(255,77380439744625823311388757),(259,86441664311034065799340054),(260,37363895547520873333259524109595395623388837290013),(263,63473212974270073294717581424648011837),(264,240188780772721990180415242260),(270,115154464449364470646071364),(273,13577312605488510992463),(274,71937838568131166416920721),(278,6896583820305756195725442808479829),(282,2393564522011669845528404686012438),(283,70124708124648153445179528),(287,2535588436701564793009735025082436),(288,2535558721304475880514257911595074),(295,9408699764088759378066),(298,995397782834733202),(299,20771540473459218784380794668805832772),(305,314474553264204520835401515040),(306,8191322751510859112615),(313,1013432526134935732),(314,3910993498443583160338),(315,3449173),(318,544759509646406076895413289100),(320,1013431426018943123),(321,563012082606972945),(324,940872212773717115899065598037),(327,14020088508101261893661),(330,7748474768760792842387),(334,118211795648639),(335,572025879736918086),(341,15237479033127244939273),(344,57430728741722128812539991),(349,1144052860663226554),(352,2353026940507877405001654595010628),(353,4686035998007800537158),(357,32039855016569794759639046),(358,855784545857036423),(360,887298196832829572),(361,896305396087570564),(362,950348591616016516),(363,124804368744580),(371,12544240884268300673029),(372,7261414632850847524486697215164482),(374,876630),(376,116561924366468),(377,125358017388676),(378,125358554259588),(383,136904567357609),(386,1148555357825917087),(388,13826056326),(389,1013430327178879111),(392,116010624778388),(393,1612358493171130455),(398,15053020595190753755202),(400,923326993851793540),(401,2924897),(402,572019281593294880),(403,932334193106534532),(405,314473646385372383421888348230),(406,986377388634980484),(407,9408839397120168091854),(408,8191322758108935544991),(410,6752283043033209102486),(414,15237582624166152552510),(415,703177750449056501326776868884),(417,218257487446025),(418,76775681921120307311411374),(420,9445872495206566863053),(422,8597155632980245651604),(423,126034354072506568855429156),(424,108313439338637),(425,1148557009912176828),(427,7342628397935618048132),(429,886464204399440706058775552068),(431,13577312604388730724423),(433,1711436585663037499),(434,345764107516461581816024105375965100703879),(437,1117024113858846924),(438,14966907047),(439,77380144848943670346965168),(449,111225344864159682825822285),(452,75262310753553959351255153),(453,1144000075715485717),(458,72845344589573134576918664),(470,13208377720715315175503),(472,124826276771591933837950998),(473,4686035993059998187551),(475,118209782268051),(476,12544200349672429617172),(478,108207052182773762571960403),(479,63140865368410444705342629295335899156),(480,2352999702199755993894608833871892),(481,4686036005155767066711),(482,2576168112700238546999185020272672),(491,131951194325124),(492,12617996333166656798742),(495,1148554808673665120),(496,1121523865597173845),(499,940937193163764750515660562509),(500,9445881522747390787746),(501,309519165702428382434689286173),(503,1139534965237276850),(516,69290634115374569810721048154820222996),(523,2576175539736011340464121482543136),(526,968354193227153521),(527,15385147559110341468186),(529,3726638666391285432340),(530,12987070831176964505632),(531,2535563671855448907461402672087084),(532,3449175),(533,1004404982089474194),(534,9408852908469007302810),(541,62870636635070971340005509),(545,12986944725439058542621),(548,136905372737705),(551,2150173130585465956269840052797468),(552,1824004582758588422),(553,2515281262251981731506388558430236),(554,10604380193),(560,1010196854899879905402200621122),(563,1013429776953016465),(568,17181909221),(571,623989487689483388551901184148),(572,465527381693886842170814660023143029063684),(576,77380661294713593589498018),(581,38387674926355715212214320),(584,314474553264290112318736941094),(585,519972560685230351203679064875734239903775),(587,8377269068686498840683173393252374),(591,2555846082063747991168796903096350),(592,9445881515600565199054),(593,17181909233),(603,1148538315798208669),(606,16711983320),(608,16712081624),(609,114852565098911131306205244),(612,527425932573040667241065750621),(613,9187478468785342161058),(617,126035128867289459990233148),(619,5152348602384162128301071193669767),(620,8458074324795586113269525482479636),(621,37783212016542351700230176),(625,4685981957011764985887),(627,77380587593326032837787810),(628,16643727445),(631,38387564160297588515667985),(634,105016045478050),(636,57733181517058012800630920),(638,107599010140684363212816420),(639,272378244330078866032745299990),(640,881501563836135678651706933252),(641,9408979025199076122786),(642,9372080965826292457557),(643,139102516584605),(644,623997044287571273169042440361),(650,1540282755513507922),(651,37783433390982036238041117),(654,8117288054694178029629),(655,2292184664666116030829683314130976),(656,13208440774408431779878),(666,140204444491989),(667,1720444884831969359),(668,37480722248663321169739820),(669,1603340847951945813),(670,65894058146376852752597022),(671,15385147569556373119061),(672,963857191810539654),(673,12544348975607361241173),(674,68010157743385838343037070),(675,959367336615452819),(684,9335034403677772824780),(685,1720444884832100446),(686,3984965149814155829333),(689,2292184663456931943283924251574304),(690,1711436585126035516),(691,9335083949870810767524),(692,16644751449),(694,12101573067495709474884),(695,1135039063399170220),(700,86871887847452),(703,1076464776828543126),(704,100617461874836),(705,1585388572453380128),(706,945824577910232236332455313452),(708,131957436039342),(709,1080963426908545158),(711,139104865665236),(712,136355549839465),(717,77077913344508114605678737),(718,1720444884563640379),(719,123155772080161),(720,824258248282652820),(722,68625107374388231244060619942556000326),(723,13134644792564009181252),(726,287231408959917638049996210196),(729,115465033918149040544145430),(731,2515281262251981731508037960089628),(738,15237582624166152749094),(740,309519165702428384635591819296),(741,129359564235807841105625138),(743,172883050658950171600454005352044087705622),(755,77380661380303427321823394),(756,4169401061505098842134),(760,1121528813467664553),(768,8855419053362740609158),(769,12282257558),(771,1148555905836744852),(773,1144052860663316666),(779,72543150154257864512987270),(781,138551150108828),(782,4685981957011764920358),(786,34156249986663390040768556),(791,75566202636138020875944087),(793,12986944725439595782176),(796,32039670540121858879045636),(798,76472859940697968619978892),(799,1157563659545428159),(801,1121528813467656361),(802,69826572435543),(804,14020097521898996146268),(805,69826572378143),(813,4361203391989789400602839052197981),(820,1751936540138848260),(821,4686035993059998212127),(822,1769950938648330244),(823,1787965337157812228),(824,104465887043719),(825,633898146602546534286789836975),(826,1823994134176776196),(827,4686036006804832895024),(828,9924825742699498405954),(829,126035128795223068785541180),(830,12987016787982040104992),(831,140204444623017),(832,3547417),(833,14352044320389790793794),(834,2535588435190149223542019976560672),(835,139102583947446),(837,16644177929),(838,3350799),(839,72846082454832482526281868),(842,257518127491184940381968171016),(843,1842020080779714564),(844,1720444885033427006),(845,3318043),(846,70126147137343278460076165),(847,3547421),(848,3547423),(850,3252517),(852,3350821),(854,3252519),(856,3350823),(857,1783483730447679532),(858,14499618272979467206722),(859,1819512527466643500),(860,1842030525603495980),(862,3350833),(863,72846230064824316528500898),(864,14942340130748496445506),(868,2695489),(869,1720444885033427038),(870,3547457),(871,38386973837479377283309590),(875,126035128817741066922393660),(876,824258244389822549),(877,1144014922813980820),(878,139100368904339),(879,13171443698521042599942),(880,14610298737421724516418),(882,1026900988382969956),(883,954843394345042004),(885,139104932864213),(888,3514709),(890,136905372737752),(892,2393564522011669832017055712854048),(894,3514711),(896,1134987379439861884),(897,9408663730893022838934),(898,810745799528923166),(900,1143994578694602878),(905,3514721),(906,4169401057653117149206),(909,1032474637598514425730978979908),(910,3449189),(911,3481957),(913,4686035992510107975709),(915,3449191),(916,3481959),(925,1153060607123431581),(926,3481969),(927,9298019300196190748820),(928,257520848090868993046163365896),(929,1049431629024125013),(930,963850593599782998),(931,100065357119620),(932,1008886589873487968),(933,2393611563733162676467502080507924),(934,98965845491844),(935,657604719426961424),(937,1720444884227907615),(938,12986944727638820388893),(944,4686036006804832878630),(950,69826572460119),(951,9445872508950864920789),(952,1819524075560099884),(955,38387896309796549677416479),(962,119860593524916),(965,38552257109160265760026323714493317205),(967,761170466546835541),(971,454911396824776726),(982,1720497661725851761),(988,711649014467035166),(994,1148518522441531542),(1000,125358352932996),(1004,8412530547011919970441),(1005,136354073264332),(1006,14020088513050473963580),(1009,1616862093402579038),(1013,9408960992110882447510),(1015,8301958157414907936913),(1017,13208422764408774393894),(1018,1612358493171130438),(1020,15385147562958430838861),(1022,1477237858892283921),(1024,118761685434515),(1028,66498779238544706425299091),(1029,1008892084881104917),(1030,1148557009375502524),(1032,9445881516150522241214),(1033,9445881514501254660255),(1034,14027382918),(1037,62870046294216368882516103),(1048,116561924366473),(1072,7674566190327676338225),(1073,1148557008301383839),(1074,77380661434346623051677854),(1077,1144039658134085701),(1079,136349240836228),(1081,4280081520999084359709),(1083,824258248953725061),(1088,127558718431395),(1096,76473819180408546650243222),(1109,119688268305299409180672066),(1115,8302030215556687446044),(1117,12752183459),(1121,851279847053607069),(1128,1540284405183602770),(1130,104465887043734),(1131,846776247090651269),(1132,14093884498194169839678),(1134,15237582613719718486078),(1135,7708157486397560813708492415868996),(1137,3416421),(1138,2353039321721917269672125079879748),(1139,3383639),(1140,14093884496544902135855),(1141,3416445),(1142,1148557009912316094),(1143,13023964333070359560284),(1144,2535603292888878138225496202870816),(1145,309521885785522518650746675232),(1146,12101532542245955747845),(1147,98966516506685),(1148,13577312605488510992429),(1149,102762974726247580644818964),(1150,4280059004100794302484),(1151,3383679),(1152,3137917),(1153,38388006981251043833643039),(1154,56826191963905616159858828),(1157,1148557009912430812),(1159,63777589254200074196631684),(1160,11806425148020893155345),(1162,257521150433031392092549038112),(1163,2576175540340953888138649257287712),(1164,14130642861308324216864),(1166,1148518521434792086),(1167,105015844151461),(1168,1148518522240098454),(1169,3416405),(1170,131957435981998),(1171,1080989267109322861),(1173,1148522920622260386),(1175,1031441424804364421),(1177,14130714927699797540944),(1178,3023207),(1179,262470492037476332793191841836),(1181,103366241001619),(1182,117110606307475),(1183,631407152995754114171500994708),(1184,1531277205324726301),(1185,15348127969073642995744),(1186,9445872513898734067869),(1188,103366375415956),(1189,1139514621721690274),(1190,2924885),(1191,38387674854290423519100957),(1192,140204713124072),(1200,3383655),(1202,116010759012502),(1205,97318054715526),(1206,3121509),(1208,2576175541550174941234547688718396),(1209,1878054376632254493),(1212,3137879),(1214,3449161),(1215,2892105),(1216,257520848017082022251433558024),(1217,257520848090868998546271764488),(1219,77380661434328480908484770),(1221,76171182140357687318487176),(1222,9408663735841026490518),(1223,68916815471344631917691028),(1225,2535603292888472296343975930331168),(1226,2535603292888472287334577115463712),(1227,15200680133768086650940),(1228,63145550647122476797166260155119534116),(1229,100617461989524),(1232,8560081976655388745861),(1233,15790984952973837918270),(1234,1585329197751697440),(1235,7859128224801036189853),(1236,3121495),(1238,1139511323186667653),(1239,193521630584924),(1241,1148555905367113890),(1242,14020088513050675388461),(1243,3514697),(1244,98966516178965),(1245,3121493),(1247,7708157486397560741648699153154068),(1248,125356405858373),(1249,125356540076101),(1251,12544457057050414456900),(1252,103366375415972),(1255,14020592917858611003484),(1256,1031424932129906845),(1257,257520848017082022251299340296),(1259,2576175539735679267542296971943956),(1260,37783322674486047780020244),(1263,14020088509750529646652),(1264,2292179711696774792755625400336416),(1265,257520848017082022251433852960),(1266,34155881083315910609518624),(1267,103366240018453),(1268,8458230324885248585012813404741700),(1269,99136086627472197265522758),(1271,1157565308677881968),(1272,1157562001888608368),(1273,2352999700990719471290939779293204),(1275,2924873),(1276,103366375415941),(1277,99517749108884),(1279,3481929),(1282,227807566732794247322229964808),(1285,819740900598718549),(1286,100066162040855),(1288,136904768676053),(1290,62870636653085369849487502),(1291,240188780625143531241661005846),(1292,1031423832416821381),(1293,1126024165952250003),(1295,139104932995301),(1296,66499000599473590939918484),(1297,1720444885033213983),(1301,56497382744171945496208457852261122116),(1304,1013429776952729733),(1305,6493974569610130817105),(1306,1026939476591943827),(1308,77078245444448234050519202),(1311,140754200305879),(1312,99136086640982995140485128),(1314,102763306749625409193877524),(1315,2150128559605231334346751075393563),(1316,855784545655709831),(1318,140754200305877),(1319,106390084249006641569767455),(1321,117658348609669),(1322,1013430327178879174),(1323,972895730301067411),(1324,881516070503235678486193799188),(1325,1117010917370028164),(1329,314474552157359355011298205716),(1336,38387490355314592152240172),(1338,103366241173637),(1341,140204444491991),(1343,703177750965524787600768081940),(1347,75564874335441879278280861),(1348,103366240837765),(1350,131955757547591),(1351,140204444549345),(1352,124807187701924),(1353,124806717800596),(1354,15348222554562496315430),(1355,13208400242012188237862),(1356,1720444884831887391),(1357,76775202085084813036077206),(1361,1031423832416747653),(1362,131403921899695),(1363,1135026966690889852),(1364,100617462079638),(1367,13208400242012188352550),(1368,9408852906269715611798),(1370,139104932995241),(1372,8191178623676855869590),(1375,1720444884832100414),(1377,1085493417432424617),(1378,14020097521899197399100),(1379,38387564133289736123236374),(1380,6494006103054195196039),(1381,137454256013490),(1383,116558702747783),(1386,38388006850629059836379167),(1387,14093884498194169970750),(1389,1135032458745126981),(1390,1121518367436087431),(1391,1121528813937500375),(1393,140754200223957),(1395,9335137996365948010660),(1396,64079746868077093224218708),(1397,1139540462862303411),(1401,968373436358566035),(1402,2576175540340474259280834415018016),(1404,106390158035981287140098077),(1407,1080994217999442092),(1413,22951944211),(1416,9445881521098123042975),(1417,111225344864159681416372293),(1418,115758115495227372037423126),(1419,140754200436905),(1422,14020097521898996146236),(1423,1711436585662906427),(1424,9298163434072474353694),(1425,14093884496544902029359),(1427,13134604257418583777348),(1430,9408974489713611079710),(1431,108312969494662),(1433,9187509969790390550692),(1434,1026940575633997924),(1435,76170185763930494244798588),(1438,14093884494345342009403),(1439,140754200338601),(1441,2271899778577775274351287710793772),(1444,14020376746176210174044),(1445,1148548762098712766),(1447,1117010917370028062),(1453,15348222551263558549542),(1454,8412688192243149996164),(1457,9372080983420290474079),(1458,8191322758109539254407),(1460,1135039063399170237),(1462,13134604255219358924836),(1463,122408425186410819356295234),(1464,119688342092277903713206338),(1468,1148536114761842847),(1470,855784546461098119),(1472,2555846082366163931527589801771038),(1473,12987070831177568526368),(1476,138000857333908),(1478,1135007168165814357),(1480,959366236432547868),(1485,1868003),(1487,2352999702804366491168061698342932),(1489,314470019017617729175188652064),(1492,1148536114761867423),(1493,62870636662092569238446220),(1494,12544348968460132958237),(1496,13134644787616005505101),(1497,130307430326404),(1502,53199193144132843315757192),(1503,9445746363622755115089),(1504,1144052860663316671),(1507,314474553190503138225203937360),(1508,139104932864215),(1510,140204444491992),(1512,100617462005910),(1513,9445872513900143747292),(1514,140204713124056),(1515,1540279456911474710),(1516,1540282755513507862),(1517,140204444623080),(1518,2393564522011669832017055712542742),(1519,139104932995288),(1522,1144031963700273247),(1523,13826056359),(1525,1612353545368780879),(1528,1720444884227989535),(1529,2292184663456931934276724996833312),(1530,70126147164367078200475797),(1531,125358687838308),(1537,140754200436965),(1538,140204444623077),(1539,52896666541324006669254792),(1540,14093884498192559169598),(1541,9408852905719624155286),(1542,1153058409375604949),(1543,108209708072506589564157958),(1544,959367338091905181),(1546,1031427681043259561),(1547,860288145685758111),(1549,16108085391),(1550,13577312602188096593959),(1551,3726665689638652657686),(1552,596759038729728526199278665860),(1554,314473646385385897519372435488),(1555,14020088513050675216429),(1560,981897982155915292),(1563,9482747966750479745108),(1566,2435177404754204680196),(1568,218256145440774),(1569,3910970977696532979718),(1570,13577312605488242499632),(1573,999917878961954963),(1575,16644735065),(1577,77380587633858429484122274),(1579,12618144951954360123423),(1581,8264965591174996852832),(1582,1842018981268070406),(1587,115457101795695841719599151),(1589,824254950418931862),(1590,9445881521098324369567),(1592,12282257556),(1593,1116993323573371012),(1594,3726638667490797076502),(1600,136349911523349)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2715734 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa8649188e314b1 0xf82187c0c11195 0x207445e80050a46 0x25a187c30f1196) (w 0xe8416543338c36 0xdd61dc83bb073e 0x2c421c6cbe50999 0xc2452a43a18be6)) (q (w 0x5c421243e18f0a 0x10f402f882687cb 0xbf414f882c80bf 0xbc00085ef0a62) (w 0x2f3441c43ed881e 0x20121f6c40f07da 0x20bc1f688270f1e 0x1096552809687db))) (q (q (w 0x20cc29986611819 0x7fc413443187da 0x20cc330882f0862 0x275a0ffc02f07da) (w 0x43c888f71372 0x20a4321802e87db 0x26ec2b2443183fe 0x7fc51f88288873)) (q (w 0xe3c18583e0894f 0x12f2185c4670726 0x7fc41483e1881a 0x8b44dd864889ab) (w 0x1392116c82d0bea 0xc2e25581790616 0x319c46c849b084d 0x23ac47f89b506c6)))) (q (q (q (w 0xb0436a86d30b7a 0x119c52a82f713d6 0x17d4411882f06f2 0x14ac2a589c10bba) (w 0x10bc18587b30552 0x20b41418773045a 0xa74413840509aa 0x20a420684311066)) (q (w 0x195c41c800103fe 0x2fc28e42f7894e 0x177447584090fba 0x2d21b1c82d0a56) (w 0x9cc04083630ec6 0xaa417b84e508f6 0x1e44185817b0f66 0x1dcc116842f0896))) (q (q (w 0x101426a882d0506 0x17d42188833081a 0x20e414e88270002 0x7fc41484a70cae) (w 0x7fe0ba843a816b 0x5960b2848d0789 0x20aa116c1bb1065 0x2139c0b502e2)) (q (w 0x17e05a882b00be 0xbde4d2853f0e19 0x8b20b2c2a902c9 0x2d4415800105ee) (w 0x17c17f882d04e6 0x172416389e0845b 0x20cc1c2854b0617 0x209c50881bb0a46))))) (q (q (q (q (w 0x20ac17f882d045a 0x9cc02f8001016a 0x8b605a882b080e 0x9ce144896d0a75) (w 0x2e7a116c22d005d 0x1a6c1cf841f0226 0xa1c145877114e2 0x145c1e289170e1a)) (q (w 0x17742fa84cd1326 0xadc5be41138bc2 0x1e443d985d701aa 0x111424383cb07a6) (w 0xe141208915085e 0x148c41984ed104e 0xbf4332882d1382 0x17b417f85ef0376))) (q (q (w 0x208c16c88051042 0x8b441480010c1a 0xd8e05a882b02e2 0xbf429185db047d) (w 0x417f85ef105a 0xd8c116882907fa 0xbc05a882b070a 0x6ee40281bb1066)) (q (w 0x8b60b5828d07d5 0x19f211fc5db082d 0x5c40dd83f30326 0x64e05a882b090a) (w 0x209a1b1c70d0c65 0x4205805f05ee 0x2d441581710376 0xfb40ff890e873f)))) (q (q (q (w 0xfcc3ea839b075e 0xc220ffc0f70376 0x1764198860b0652 0x75411c877303fe) (w 0x61c19a8379070e 0x2084017810901ee 0x176c5cd860d0faa 0x10444e086310a4e)) (q (w 0x5c417b8833076a 0x10f40b287b3105a 0x17d40dd83f30bc2 0x42605a882b0002) (w 0x4220ffc7f906c5 0x5940ff811308f6 0xfcc411882f087a 0x2d441581710376))) (q (q (w 0x178400085f5105a 0x302415182b08213 0x20a4242801f1042 0x20bc0848827053a) (w 0x405a882b1046 0x42641681bb07e6 0xa761bd82fb13c5 0x258438889af05d1)) (q (w 0x1402184c6d313fe 0xc5c47a80670dbe 0x13b42ed88230612 0xfcc0b88527053a) (w 0x2d441580010376 0xdfc2aa82c08613 0xe8c37c43638bb6 0x1aa418443eb88fa)))))) (q (q (q (q (q (w 0x20bc14e8363063a 0xfac29384ed1046 0x6ec1f981710bca 0xc2605a882b0002) (w 0x26041f6c2ab0e15 0x13b4241837b099a 0x39c38244098a4e 0xe6c63a441f81be)) (q (w 0x9a406a81ab07a2 0x10bc16c82b7059a 0x90416087910f66 0xe142a5822d0e2a) (w 0x2084017867f1066 0xbf420883b5083e 0x6ec1f9882307aa 0x176c05a882b02e2))) (q (q (w 0x20e429384ed0002 0x19c49180c8883f 0x5c41f289d30e1a 0x14cc11d8196884f) (w 0xde41c38773005e 0x7fc32a829d084e 0xe7c41388331382 0x107c414840b00be)) (q (w 0xfcc41781091072 0x2d441581710376 0x20b429380010bb6 0xc5c4fb85008213) (w 0xc7403383010d52 0x20bc17385430192 0x7fc27685db1046 0xfcc0b88527053a)))) (q (q (q (w 0x2d441580010376 0x6ac2f08518832f 0x19542b881c51072 0x15240c885b10b56) (w 0x258438f8b2709f6 0x8ec0cb86e90dde 0xe1c3b988050a66 0x7fc14e842706f2)) (q (w 0xe7c41388331382 0xfcc417840b00be 0x2d441581710376 0x149c27680010bb6) (w 0x7c1074197905a 0xc24107c417090a 0x208c417840907d6 0xd8c2f285db02e2))) (q (q (w 0x6ec1f984ed0a4e 0xc2600080b51056 0x155c0e6896d164d 0x17d4242801f0b0a) (w 0x95a1cfc5270bb6 0x19fc01742578bb6 0x20e412b8833083f 0xd8c1848433073e)) (q (w 0xfcc0008823105e 0x13b405a882b0376 0x20a417e882d0a4e 0x107c41c4309832e) (w 0x11e44d481cc86c7 0x121400f83c30b0a 0x35401d83630bea 0x10cc22283d10f22))))) (q (q (q (q (w 0x20ac411882f085e 0x149c00085db07e6 0x104441481090bae 0xb640dd80b5032e) (w 0x20b418482e305ba 0x176c0b8820e803f 0x10241f583630bca 0x4411882f003e)) (q (w 0x20ac0b881bb07e6 0x20a42f282fd016a 0x20b418482dd032e 0x6ec1f9830a803f) (w 0x20ac1c2852702e2 0x83e000854b016a 0x121c3d9824f0599 0x5c44118821122a))) (q (q (w 0x33c40280b51056 0x83c21783d101aa 0x1db411688390f22 0xb6400f8833070a) (w 0x65c41484110612 0x13b429381090bae 0x6ec1f98001105a 0x1d3200fc0b51056)) (q (w 0x1e442a380d50d3a 0x14c4166842f088a 0x441188050482 0x2d44158385076a) (w 0x208415b88210a52 0x1ecc0738714819f 0x2d44158171019e 0x3566028832819f)))) (q (q (q (w 0x151c3c840cf819e 0xf140d984450e9a 0x2b0c151826d05de 0x31ac19a80e30d7e) (w 0xfcc05a882b0faa 0x38e00085f50376 0x67c3b9823b1341 0x3b450b874d070e)) (q (w 0xfcc07180df01e6 0x2d441584850376 0x11142e740e38a5a 0x38c3d980e702ca) (w 0x64c4108833005e 0xed406788390bea 0xf5417e85e50822 0xfcc0008823105e))) (q (q (w 0x2d441581710376 0x20c40e540cf803e 0x6645618239068a 0x3dc3328c6b066a) (w 0x1ecc41085310bd6 0x20e42fa85e102ca 0x20ac1f9860d0faa 0x102c02f801f016a)) (q (w 0x40dd80cf1052 0x1c0c078841c81c7 0x14440c38199033e 0x14c4284898b0baa) (w 0x26cc32641098cfe 0xf8c11b81af0b12 0x14420c9c7031256 0xc7c0c981990ad6))))))) (q (q (q (q (q (q (w 0x1dcc18a82d90212 0x1c3c031806b12fa 0xe1429489a51302 0x38c410867f1066) (w 0x430687d50a62 0x20ac0b881bb07e6 0x20a402f801f016a 0xa2c53840e3819e)) (q (w 0x38c0174109850e 0x18446138b4281c7 0x32423f86f10eb6 0x5c41bf830d0226) (w 0x59417d83010bba 0x1ada064c5e10bea 0xdd4228877111d2 0xa1c145892311fe))) (q (q (w 0xf944ca870d0e16 0x17842fa85dd02e2 0x44c1c280c88227 0x20e2064c2fb0602) (w 0x102c41380c901aa 0x6ec1f984f100be 0x208c00080b51056 0x15dc5f940c9905e)) (q (w 0x26544da82c70d6e 0x3174228831d0bee 0x23ac1ba83e7163e 0x14a44d2870d1246) (w 0xc0417d80c9070a 0x17c41385dd01c6 0x7c06788290816 0x20ac411882f02e2)))) (q (q (q (w 0x6ec1f98001016a 0x11143aa4001906a 0x17e1bd84ce803f 0x6e205ac0e707b1) (w 0x1a418d40c980a2 0x33e19484a080d3 0x1e9202cc37100b1 0xd2c04340d5818e)) (q (w 0x38e0688b36810f 0x44e5488bf504c1 0x2f20c9c43f110d 0x78c37283a904f6) (w 0x244047808d166a 0x1b9205ec7ed02aa 0x2cd20cbc54701e6 0x21120ccc4b7097e))) (q (q (w 0x4cc05e8197832e 0x4b40ba807f00fa 0x12bc59a40bd8102 0x3bc372412d894a) (w 0x12d459a40ef81ea 0x305c422419f8976 0x1fc3f680bd0373 0x2860508376817b)) (q (w 0xc1c10c822100c2 0x46c07a801302b6 0x5d4404813b0dca 0x67c04780bd00fa) (w 0x3bc0ab41bb8102 0x5d40cf81bb025e 0x3be047807d0102 0x4be097819702ad))))) (q (q (q (q (w 0x2820ddc07d032d 0xd9c054405380a6 0x88410a805300c2 0x4c0dd815b0432) (w 0x202409d86e50236 0x1f40408175025e 0xd92029c08f017a 0x1f40ba8215032e)) (q (w 0x28622e8a2080c3 0x27c02882251089 0x27c03080a8813f 0x4b40cc80ef011e) (w 0x28459a836906e6 0x14c0408175017a 0x1b942a3884480a7 0x6e2029c07d00a6))) (q (q (w 0x65c0aa40618fda 0x14c0f1811900c2 0x24403e807f0fda 0x5d405e80a1166a) (w 0x35c00040538102 0x2f72029c05300c3 0x5c40fa8bf70206 0x10f41ce83f508f6)) (q (w 0x67c446803d1162 0x21f4040812d1136 0x4d4543405380a6 0x1b94304811f049a) (w 0x23c0468b3503c6 0x20403f87ed0122 0x2112040c05300fa 0x56c08b86e501e6)))) (q (q (q (w 0x1f40ba808102b2 0x1fb403f81b900a6 0x206066800080a7 0x4dc04fc8c30001) (w 0x5d43f6808f0102 0x2cd2050c11700a6 0x1084053834706d2 0x1fb409b813909ea)) (q (w 0x5d405081570102 0x2112050c11700a6 0x28605080bd81da 0x45c0aa808f013d) (w 0x28405e87ed02ea 0x28448280008143 0x156a050c05302ea 0x181c00040bd82e6))) (q (q (w 0x225c1878886819b 0x3be21e83ba81af 0x7d208bc5f512e1 0x170c1e24119890a) (w 0xf5a08fc48517ba 0x179a096c0f901e2 0x13c137412f8952 0x3f436d413580a2)) (q (w 0x11143cc41558756 0x304452415b887a 0x65e01e888a82e7 0x2234459866b0f81) (w 0x67e4dd82888333 0x6e62a5852b03b9 0x6ee2fb847d11e1 0x67a0eec28b0d71)))))) (q (q (q (q (q (w 0x152c2258031080a 0x1e6401e879a833f 0x88621e82f6841f 0x176c47188eb1331) (w 0x95409b42258a96 0x11a422c800c846f 0x17742ed887c8483 0x1e640698ae8849b)) (q (w 0xe741fa80ee849f 0x95601e830f0bba 0x19220c2c5dd0309 0x65c43d427b92da) (w 0x152c16f84d2832f 0x96e12d80008513 0x1b5a166c5f502c9 0xb7621e89e9050a))) (q (q (w 0x27ca177c64f07d1 0xa3439142f782d6 0xc26146879a860f 0x1164185c0130c01) (w 0xc2a140c4690502 0x8740dc430b802e 0x8762a585df0c92 0x1b541be835f0629)) (q (w 0x1f41cc430d8e72 0xc5600386170272 0x136427e828513cd 0xb7c2ef88e30512) (w 0x14ac10e42898a56 0x10d411a421d85be 0x14ac0cf423588fa 0x117c239830a833f)))) (q (q (q (w 0x116c236830a8637 0xd2e4808b1c868f 0x9fc305435f8d96 0xd8e29285a684ff) (w 0xdd210bc217004d 0x21b2c5c717d6 0x29d400043698992 0x2a4013807286e3)) (q (w 0x63e0c7800086e7 0x21bac43307d5 0x1784166439991aa 0xca4259832e859b) (w 0x91e1238000865f 0x2a9a1cfc9f90001 0x26fa1d5cc31051a 0xeee2ee86f30eba))) (q (q (w 0x112c1dd869f0251 0xa5e14b8000878b 0x20cac1950001 0x974000425984b2) (w 0x6860d0800084bb 0x212fc25f0001 0x235c000426184c2 0x34e069800087cb)) (q (w 0x2068c0d10001 0x66c00040d981b2 0x90e12180008337 0x2128c2510001) (w 0x914000425384a6 0xa461488000848b 0x2149c2930001 0x68c000419d833a))))) (q (q (q (q (w 0xa6e14d80008347 0x214cc2990001 0x272400043e9928a 0xfd62d0800087d7) (w 0x2204c9ad0001 0x2a24000441d9336 0x109e51580008843 0x2218c9fb0001)) (q (w 0x252c00044358e7e 0x114636d80008877 0x222fc9870001 0x2aa40004467931a) (w 0x11e6551800088e7 0x224dca910001 0x2bcc00044a19526 0x129e43b8000894b))) (q (q (w 0x2255c9e90001 0x28d400044af8fb2 0x12de4d38000896b 0x225dcb910001) (w 0x2a6c00044bf8ce2 0x134e5d480008993 0x226ac4d70001 0x1b6400044d793a2)) (q (w 0x13ee50c800089b3 0x227ecc110001 0x1cec00045099292 0x60e0c180008a33) (w 0x228ec8910001 0x2f4400045318f8a 0x48609080008a7f 0x22a1c93b0001)))) (q (q (q (w 0x24fc0004547982a 0x141e28380008aaf 0x22b5c6dd0001 0x69400044e789ce) (w 0x140e2818000834b 0x22bbc65b0001 0xe24000458598a6 0x162649e80008713)) (q (w 0x22c0c5810001 0x24bc000458b8b16 0x169e31e80008b43 0x22d7cb890001) (w 0x44c00043118622 0x38e07180008227 0x2127c24f0001 0xb74000415582aa))) (q (q (w 0x6144800085bb 0xa2607980ed0e89 0x33e091842b019d 0x10bc29d894d0061) (w 0x48e314862b0a92 0x10ae009800d0a79 0x14f63dd803d0f79 0xf9405c805b07ad)) (q (w 0x155c121839904d2 0xe745d6405b81ba 0x43433445bd87f2 0x128428645bf8d46) (w 0x173e2dd87f28b8f 0xefa0eec28703b9 0xa1e2ed8b2712da 0xefe14685dd0c29)))))))) (q (q (q (q (q (q (q (w 0x16e62dc85c30a2d 0x37c63985b30f91 0x124a2d9c8ff11ce 0x9ec1b144938bea) (w 0x2144422884b109e 0xf601e830e84f7 0xdca11bc237027d 0x2cf40c0430f872e)) (q (w 0xdf41c088ff157e 0x239438c82290456 0xb7c2ef853b0916 0x15cc29385e109da) (w 0xd2e1a586988303 0x9ce294854b04e5 0xfaa1b9c43d0802 0x10fc00145e78876))) (q (q (w 0x15840d185108007 0x42c05f841c8c03 0x182632c88108c0f 0x2e8a305c0491885) (w 0xefa308c171070a 0x34c09f43bf8896 0x30742e7413f80fa 0x10602083188c2f)) (q (w 0x178459182030b9d 0xc664e3825e8407 0x15cc2e187ad0779 0x5ac1c285ac877b) (w 0x2407d45ad887e 0x3ee5ec88948013 0x109a0f6c1ed1151 0x248c16f84ab03a6)))) (q (q (q (w 0x1bac10741d391c6 0xc4618883d0841f 0x702213c7e30fe9 0x177c02b82df0a4e) (w 0x18a457f862a8383 0x13e627c82688c33 0x258447f85cf157d 0x151c01746298ae6)) (q (w 0x130e2fb84c28c67 0x20fa29dc5270a75 0x64c3d4463b971a 0x282c41f419382b6) (w 0x248c47588de8c7b 0x196e55a802e8c87 0xc7e18f832908e9 0x11ec48585490a3d))) (q (q (w 0x140c42043298ae2 0x67459944758fca 0x5fc0d5888d0cd7 0x2cf410185970b9e) (w 0x258447f873d0c6a 0x11fc3858711044e 0x14a45d189a517e6 0xd54203838502d2)) (q (w 0x141c1a3888b0f36 0x15cc2f088570dd6 0x196c44984751132 0x3a4101c42f101e) (w 0x90c31740e98546 0x48c420843b08e6 0x14a43cd888d1736 0x3a42358457167e))))) (q (q (q (q (w 0x224c3f2820310f2 0x3a6151880f0cb6 0x223c59f81811119 0x196c449887910ae) (w 0x48e40784751132 0x18445f28c171081 0x48c375888b080e 0x189c315854903f6)) (q (w 0x22642b987e501d2 0xa8c32d889308ea 0x307462086e081d3 0x1fd455783830602) (w 0x11fc24487270e7a 0x18d45d187650ece 0x222c3cd838502d2 0x215c44786eb0a0e))) (q (q (w 0x11d444c85730bc2 0x17cc151865b1126 0xfcc59f888d0a46 0x203c07485eb0bda) (w 0x52c05b841c8247 0xa6414d8191182e 0x1d8c47181d3034e 0x21e42ef8841157e)) (q (w 0x22341f984ed0246 0x17ac59f85ed0a46 0x1f9415180e90be6 0x11d444c865b1126) (w 0x6f42f340b7901e 0x17ac1218269035e 0x1f9440780b71082 0x3a64998634816f)))) (q (q (q (w 0x1ef41cc839f0511 0x48e15182a91082 0xe641eb80ed0a81 0x10644d7414b897e) (w 0xd840d686ab0d6a 0x37c0a281470416 0x1cf4389826d0706 0x1da40d580490d42)) (q (w 0x138c30e876b0ece 0x305c3de8be517e2 0x22340ca85250296 0x90c1f5839f0a12) (w 0x215c44788410a8e 0x5c444985730fca 0x197444588990246 0x2dc32d880f08ea))) (q (q (w 0x2a404380a28093 0x13bc07e877b009e 0x2ec15184f5043e 0x17641348be502fa) (w 0x21040d784730512 0x1f940ce82511736 0xa1444581711132 0x48e20e8840810f)) (q (w 0x1502043c19b010d 0x11cc27c8c17009e 0x69e12981af0296 0x6bc0d3802909f1) (w 0x21c09182531082 0x187c14c843b0536 0x1f9405b865d0092 0x11d4407865b1126)))))) (q (q (q (q (q (w 0x21e58a86368093 0xba091c1cb005d 0xe1c1e0419d833a 0x69e2ef840105be) (w 0x9ca0d6c5d104b5 0x71c01741bd8896 0x74e0ca83ea8397 0x5a44ca4203850a)) (q (w 0x6bc27c421f888a 0x129c1b880290876 0x27a128c19b0486 0x90c45d8269035e) (w 0xd1e212881284a7 0xcce121833306e1 0x8da0c1c183005d 0x75414b807f02ba))) (q (q (w 0x1e2415b839882bb 0x1ee211bc16702c2 0x155c0d981a10102 0x2484301826d08ce) (w 0x90c11b802f0732 0x12bc051423782c2 0x25ac0db84fb011e 0x1f406980f30486)) (q (w 0xadc121826918b6 0xd5412983e486ab 0x1df43df8c5b056e 0x74c09043558f3a) (w 0x94c45d8269035e 0xd1a0e9c2b70486 0xadc12183d70cb2 0x5343c1434783a6)))) (q (q (q (w 0x86c32b8159095e 0x109404b84fb1026 0x74c1a380d304d2 0x12c415b80f301da) (w 0x59c11b83550486 0x57c0b6817102c2 0x139402e837682b3 0x12b41c780930b0e)) (q (w 0x4ec216842b013e 0x150405c80bb0fde 0x17652987af0f72 0x247c1f540b9897e) (w 0xabc14b807f0146 0x2e402a804f1256 0x57202ec7af00ba 0x1f2432b84810292))) (q (q (w 0x10ac3dd84ad0bba 0x22dc22c846908ca 0x1ebc06f8243085e 0x85a02ec7bd00ba) (w 0xcbc32684df012a 0x27c14880cf0c0a 0x4fc2cd813904fa 0x28e03e80d30952)) (q (w 0x1014139850f0f81 0xcc0528b4b0056 0x1f1c25480930b0e 0xce3d7892b0c12) (w 0x16c04a823d004d 0x27c4d981370c9a 0x28c4304856f0066 0x28c21784590482))))) (q (q (q (q (w 0x2142d3892b0f96 0x1ee4069807d02ba 0x12a407880f90f76 0x11543d7805d031e) (w 0x59c11b835502b2 0x57c0b6817102c2 0x2a3c3a183328067 0x1e6c3d087990f4e)) (q (w 0x3cc07680190306 0x1e2415b886301ee 0x59c11b83550066 0x57c0b6817102c2) (w 0xce0b385788033 0x16e0b881610f7d 0x298a02ec1710b3d 0x24e1ce8085851a))) (q (q (w 0x4da04acc170731 0x28e03e8421029a 0x1df2052c0511035 0x247c56440b982e2) (w 0x27c03f874907d6 0x305c15680d30102 0xe64228826d08e6 0x57c0b882430fd2)) (q (w 0x5b405c805b0032 0xac603826880ff 0x97403e8c17013e 0x316c069843104b6) (w 0x2e403f81710fd2 0x57c121805b02da 0xe4c14083148057 0x1f4013868f071e)))) (q (q (q (w 0xf5a013c08f01a6 0x6bc1098027061e 0x9a404780ed01e6 0x28a013c2430566) (w 0x2f0404b405b81a6 0xb5c22485d90ab2 0xf5c16a8321064e 0x27c02d8c73065a)) (q (w 0x3cc07b8243096e 0x1cc0a9405b81da 0xfac0998b17012e 0x1fec63883970cc2) (w 0x16c005818901ba 0x9e12180f3004e 0x66202dc1610f5d 0xfe401785470f2e))) (q (q (w 0x1ee407c87bd007a 0x1eec1f585430322 0x12dc06f801902c2 0x1ce02d809f0486) (w 0x1f1a03ec1610f91 0x2a41cb802f0f1e 0x12fc3dd891f0f7a 0x76c07c8055009e)) (q (w 0x150c03987b900c2 0x90c1cf83eb04b6 0xac01381610f86 0x1f0202ac15f0032) (w 0x11243e3834b0cd6 0xa8c10c8215005e 0xba039c0190f9a 0xa6c060807304a6))))))) (q (q (q (q (q (q (w 0x58402a8285013e 0xac013807d00b6 0x92013c15f0032 0x1e043308a4d0f2e) (w 0x64413481ab0ec2 0x1dfc0608c17050a 0x10240d08371083a 0x1d3c00580d308f2)) (q (w 0x3dc07980ed0ef6 0x5b422a87830f0e 0x6412180df004e 0xfe421140278056) (w 0x64426a877b073a 0x1d3c1f5877f0366 0x20404f84d70ef2 0x305c05f80d300c2))) (q (q (w 0x1144301826d08e6 0x5b422a87830732 0x9c01580190486 0x16e0d9802e80ab) (w 0x1ce04080d307ae 0x6dc26481f70149 0xe5c33084491806 0x11cc04f83eb00e6)) (q (w 0x90c228860304da 0x9c015801902be 0x150c437407380aa 0xacc60b809f0342) (w 0x96203ec3990ff6 0x135c0808a1503de 0xe641598c17013e 0x1c0468545022a)))) (q (q (q (w 0x1cc3e487fb00fa 0xac013805502c2 0x1e9a013c15f0486 0x16c136402b82ce) (w 0xcc079824300ab 0x11cc0db4073804e 0x1e6203ec24304da 0x1e7c00282ff081e)) (q (w 0xbf43d2829f0a52 0x83c060802f0892 0x1e9203fc7a10f36 0x6ac101879f0ec2) (w 0xcd406082ff0be2 0x2f24206853f00fa 0x1e343d5807f01ee 0x174039802b02ce))) (q (q (w 0x6600c80270066 0x61c128856b0f71 0x1f22013c7af0486 0x1eea015c7cb1792) (w 0xfcc20582a30006 0x4b43c488010732 0x61c12880270712 0x1f2428187cd005e)) (q (w 0x1edc3e180190486 0xac3df858d0f5e 0xc943df40038f96 0x1f2428186eb0f9a) (w 0x6400187bd0a7a 0x1f22001c7af0f96 0x1f2c00187c70cb6 0x12cc25c830a8007))))) (q (q (q (q (w 0x1fec20786f4804f 0xbc2015c3d705a2 0x1fec1eb852d1102 0xac17a82d10056) (w 0x102c5ef818c8057 0xbd416883d70ff6 0x18c0e340338e8a 0xf5c299818b165e)) (q (w 0x1ce16887fb005e 0x27fc3a7871102dd 0xbf41a283170476 0xff40ec82d905e6) (w 0x1fec01783d70a66 0x1214318807305a2 0xae019802b0e92 0x1fec015867f1005))) (q (q (w 0xae16883d7005e 0xae01585270dc9 0xb5c5978ae70319 0xf5c168802b0a5a) (w 0xf5c296888105e2 0xae437802b05a2 0xce1eb865b0e01 0xa22039c4bb049d)) (q (w 0x16f401e407d81ee 0x23e161803c80ff 0xf204bc5250759 0x177426140a38232) (w 0x2e6391803c814b 0xf205dc5270ab9 0x176c0e640cf83ea 0x3e1d7800e8203)))) (q (q (q (w 0x4ba077c5dd01dd 0xc1c01e41158cb2 0x76200801c8233 0x7fa097c02b0aed) (w 0x177432141378802 0x3fe24280fe8273 0x95a09dc5dd07cd 0x10cc0dd413f8a56)) (q (w 0x47e2f1811e8293 0x11205ec5e10179 0xe9c0aa40458bca 0x7b4002802e829b) (w 0x2f5c37b88e309e2 0x16293839d07ee 0xe7401e85dd11f5 0x556299802e82a7))) (q (q (w 0xba0acc239005d 0x14bc017415d832a 0x58611d802e82bf 0xba0b3c233005d) (w 0x1bc017416d8462 0x1b6036802e80df 0xba0b7c19b005d 0x6c40174183835e)) (q (w 0x62e0e2802e830f 0xba0c7c1c3005d 0x1784249402f8392 0xce019886e832b) (w 0xf5a0ccc19d0a19 0x6be437819b8946 0xda437283ab047d 0xac0ce8243096e)))))) (q (q (q (q (q (w 0xc8416a80330c1a 0x60c0c48327065a 0x1c241fe81710e8e 0x6bc33086550e92) (w 0x21bc0aa8a110e8a 0x57c0cc418987ae 0x6c633084a2835f 0x13041eb41b387ae)) (q (w 0x6cc1da83d50822 0x9a40c483ea8367 0xcb42ec863f04fe 0x66c32a818d05aa) (w 0x6cc37387470486 0xcc30682d707ae 0x180c169418990de 0x5943dc80f70662))) (q (q (w 0x11ec2fa85e1025e 0xb7c16e870d1706 0xb5c0d786e50a4e 0x1b9c2f783f30056) (w 0xcc5ed87091422 0x55456f874902e2 0x6243a2886f07ae 0xac30182d48057)) (q (w 0x5943dc874701ee 0xfcc09785f50bc2 0x2f6c2f787490e12 0xf5c019815515be) (w 0xae43781890e8a 0x1e7c3e080a10efd 0x11617e80448067 0x6842d783050241)))) (q (q (q (w 0x320453f40a181a6 0x59c0f141218f4e 0x1cac05e412f82b2 0xb7c14340bd8ed2) (w 0xbf405a41898896 0x22a0c6c8950ad2 0x1a2c52040438086 0x15d4111408b8f06)) (q (w 0x6be0b68baa8337 0x29a0d9c05b04d1 0xa52026c0ab009a 0x77c50840ab823a) (w 0x6de0b08122823b 0x6d61ab81b50055 0xd606c80350839 0x90c29684b5036a))) (q (q (w 0x101443d88430bde 0xfcc45183ff1116 0x20040da41bb8fd2 0x210c1218035025a) (w 0x228c445887b0376 0xfcc3f483ff080a 0x6d607b87be806b 0x48a0ddc18303c5)) (q (w 0x16c01541c382b2 0x716490891d0496 0x10720e3c5290921 0xd741ed41c9833a) (w 0x24ac25f41cd87ba 0x74e0b7815d0056 0xbf447a8b0b0cdd 0xac226803b0dc2))))) (q (q (q (q (w 0x107427e80d90f3a 0x17cc2fb8a1b03a6 0x2c743ee8565114e 0x1c9438f80970eb2) (w 0x89427b86d50dee 0xd444e87e910b6 0x13c45cd84ed0bb6 0x63a0ecc54b0a4a)) (q (w 0x16c27a826d009e 0x34406c802b0296 0x7640c8841d07d6 0x163412183d50fd2) (w 0x76426c887a83b3 0x52c49588a683b3 0xfac12d867702ba 0xa1415f82c7073e))) (q (q (w 0xf543f4858d03b2 0x2a620ecc8430486 0x229c0edc5f503c2 0x786451815517b6) (w 0x5bc0ae8c5b0129 0x24c43d40958fd2 0x27c015879d01a2 0x316c136847300b6)) (q (w 0x229c12180350fd2 0x2fc1f5815517b6 0x7843df8095083a 0x1e720f6c8a31086) (w 0x364069887b0126 0x25420e80bf03da 0x2f6c45381e10f7e 0x228c421803502aa)))) (q (q (q (w 0x112c2a484388127 0x21ec3ce851100fe 0x7860d284fb006e 0x7ec28883c90821) (w 0x19940f0814b1256 0x18cc2f785eb050a 0x226c0ef81c9033a 0x183404988a103b2)) (q (w 0x90c45183d50fd2 0x11cc21d40939086 0x1fa404a8c5b07d6 0x76406c841c83b3) (w 0x191424c87bf012a 0x65c453865b1142 0x228c04988a50a06 0x24e1ea87e91086))) (q (q (w 0x25613484f50315 0x2b5a0cbc06f036d 0xdba0dbc2a70afa 0xd6c0f541d986ce) (w 0x786276853b16da 0x1440f1815d0245 0xdb46254051830e 0x5c015418794ae)) (q (w 0x16c2006c00d0026 0x4e0af856102b2 0x444011867900f5 0x144200bc1270252) (w 0x1c2011c15f033a 0x1440c541298052 0x7cc0fc812280a3 0x7b60ae83ea83d7))))))))) (q (q (q (q (q (q (q (q (w 0x7be02d806d031d 0x3e602d80f90a7d 0x18620f6c29903d9 0x17fc22f81ed0c66) (w 0x4f418e40dd81ba 0x7ce0d58a96827b 0xaa048c0910019 0x2e00a800b0022)) (q (w 0xc62008c15d0385 0x144428582d90baa 0x1b842a88564802b 0x3ba0e1c8ab014a) (w 0x10f449188eb13be 0x99c27a818e81df 0x7de122825883eb 0x4e62a482d90271))) (q (q (w 0x212c3c9819f1089 0x165c1138a3283f3 0x15fc51c41fb8b32 0x9920ffc1d1056a) (w 0x9bc135864d124a 0x41a0ffc5d103fe 0x2cb442742038936 0x84e07a8b64841f)) (q (w 0x1be036806f07ad 0x9aa10ac45b0019 0x63a0ffc00b03fe 0x3dc0ff406380c6) (w 0xe5404880a883ff 0xe44006409182ea 0x2460b083950122 0x9bc0f282490375)))) (q (q (q (w 0x7fc3e540a984d6 0x213c467820f1642 0x2460ba80908377 0x12241bd857b1745) (w 0xa8c054877083ff 0x92413540a98016 0x83e0058c1703c6 0x2ef210bcbc902e5)) (q (w 0x15cc074416d82da 0x10f444140e98bc2 0x182c05e421b918e 0x141444440bd8b8a) (w 0x153c10280bc8447 0x2e8c38587130bfa 0x133c612851f0ac6 0x14da05ec5250ae6))) (q (q (w 0x1d02102c37b1232 0x1a2113c7830d16 0x123405e406985c2 0x189430b89368463) (w 0x154c4b0873d17d6 0x16ec2e085f70bf2 0x2654342870b0e22 0x101c1c289a509b6)) (q (w 0x32119c86d1172 0x78a006c46f08ba 0x2c04f41e38016 0x8de005892a813f) (w 0x12da11cc00b0875 0x2c28e423b8016 0x8fe0058c16847b 0x140a120c00b09cd))))) (q (q (q (q (w 0x2c2c242498016 0x94600584f4849f 0x452129c00b0995 0x2c17741158016) (w 0x74e00581d284af 0x4ba0fac00b03e9 0x2c028412f8016 0x28600580a080a3)) (q (w 0x1ae2005c00b0129 0xc74557859d183a 0x11fc4b088ff0e7a 0x84437486ef0912) (w 0x17842b9838500ae 0x19c34a405785be 0xd8a04ac30101ca 0x84616f83b9129a))) (q (q (w 0x2f1a132c59d0c15 0x19242b985e101d6 0x1a7c00b40eb8a96 0x14441a2883084fb) (w 0x5642b081a30246 0x32409141a383a2 0x243f540c98316 0xcbc1d38b5d131e)) (q (w 0x7cc2d240098816 0x74617e857312c2 0x16dc1a0833b11c9 0x125419541f388a6) (w 0xcdc472427f8606 0x125421342818676 0x1b2a143c5f50606 0xe7424c8c5712f2)))) (q (q (q (w 0xd04140428987f2 0x1cdc589856c8503 0xe043958961136e 0x11140b48232852b) (w 0xd241b542338a52 0xa663b785a90b62 0x5ac22285b90df1 0xabe231858e855b)) (q (w 0x95a15bc0931115 0x125c23d870b0b06 0xbf42ff864f0bd2 0xfb400f42578a52) (w 0x5a422283fb1302 0xb4637580248587 0x19b2169c049112d 0x1aac2b683a50042))) (q (q (w 0x239c022897d11a2 0x133c01f870b0e1e 0xe1429482fd1306 0x12f4012402187f6) (w 0x842f4403f8822 0xb56079802a8043 0x14a404b89350335 0x714076802a812f)) (q (w 0x102076c1c501e6 0x71c16482290b2a 0x70c35686c10ee2 0x2efc16040418a52) (w 0x13b416f80bb0372 0xbf4294839d0a96 0xaac18b41b987ee 0x71624482048387)))))) (q (q (q (q (q (w 0xaae5e985cd15cd 0xba2160c3fd0069 0x9a216bc47d0906 0xde443042e18306) (w 0x4f2174c5970b32 0x165c2cc82ef86fa 0x2dbc02f86c085e3 0x17e0b5844315f2)) (q (w 0x118210ac46d0429 0x3c401542f38882 0xbfe226833e85eb 0x2ac13581830579) (w 0x2ae12583af076e 0x7242d080d10055 0x21ba125c24301f2 0xa4c068816700a2))) (q (q (w 0x7240af85a10472 0x213446282430c66 0xaaa15ec19d0eda 0xaae0ce865f02be) (w 0x168411c8c731571 0x1f24121863302f2 0x1e0c23d8499109a 0xaac46280390c8a)) (q (w 0xa4c097417988c6 0x57c328880d0532 0x25fc2b642938abe 0xf3c21782d9135e) (w 0x8e214cc385079a 0x97c2b387db060a 0xa642eb85d30752 0x16c071425f8bfe)))) (q (q (q (w 0x90c31981c90016 0x2a071c1df033a 0x7240a582390432 0x77c0ce82430c66) (w 0x6944a888510297 0x92c426421983be 0x225415e88ca8497 0x5e445142998496)) (q (w 0x232c12588950532 0x213406c80ec82f3 0x8424387c904be 0x21b40ce8293118a) (w 0x22540bc88cd0ad2 0x232c28387a702d2 0x5a612584c70826 0x194c15580dd1099))) (q (q (w 0x23340b488a308c6 0x213a06ec8cb02f2 0x82071c0dd01c6 0x24c02e884b090a) (w 0x6940a582191076 0x4740ef8a1f05a6 0x37407186eb0a0e 0x38e24d850a81bb)) (q (w 0x52e12380d104b9 0x4d20b4c4451349 0x16c0c581cb04a2 0x22c3648910826b) (w 0xa8c12881ef0f06 0x148c0af88c50366 0x52c142886f026a 0x168400c819d0c66))))) (q (q (q (q (w 0x225417e85690486 0x12f4045c84d0496 0xbac5b4850a82f3 0x37430685c70942) (w 0xa440b380508317 0x212c1568793013e 0x72e17e876d090a 0x1e4c0cc84eb0585)) (q (w 0x1841e48529070a 0xaa0c5c18b1096 0x674319814b026a 0x22c0ef82430b42) (w 0x22c08e88408333 0x214420f818a823b 0xfec01581cb05fa 0x5e40a58113034a))) (q (q (w 0x37441d819d03be 0x376045811d0bca 0x5e408e840f0125 0x22e0cc80dd0116) (w 0x48c0f881eb01c5 0x1aec11740dd833a 0x23ac4e7801481c7 0x1e2a00ac5dd1246)) (q (w 0x142a089c2610936 0x48a08ec50d0272 0xa440fb41398b46 0x34c01685c682f3) (w 0x4bc02881230056 0xb60ce84a502f2 0x213a028c20304c1 0x172a091c84d143e)))) (q (q (q (w 0xa2c28982a704ea 0x2bd448b80c301fe 0x12140518417011e 0x5c42ee84030bea) (w 0x5843ba408f873a 0x265430d83870192 0x44c3da8285005a 0x214420885f5059a)) (q (w 0x18ec0ce841f0bde 0x14b441f85dd0c1a 0x5c404584c7109a 0xb64258123080e) (w 0x1282028c08b00a1 0x1c3408e80ef017e 0x6740ef80508187 0x32601e82d280a3))) (q (q (w 0x269416c89730e19 0x18843c9863d0a22 0x20fc0b8802d0536 0x22c0ce85eb00a2) (w 0x269207fc84d03be 0x213c31d85dd0186 0x77c028828501fe 0xb40b8884d033a)) (q (w 0xb6045883f0806 0x52061c66108e1 0x17742fa88eb1692 0x3fe069802a802b) (w 0x210c42580c31099 0x104425e4113805a 0xd94522411d8116 0x232a091c44b0bba))))))) (q (q (q (q (q (q (w 0x3242c7417982e6 0x22c0fe418b81ae 0x6bc09984a08333 0x210c1f0884c8267) (w 0x99431441a5805a 0x6be47f8573067a 0x27c0cc81330ee9 0x192c3c987b50072)) (q (w 0x137442884df0172 0x2a3c2f5828509c2 0x6740ef80510bde 0x1a1c42181130b1a) (w 0x694426883f1082 0x2a016c02d0116 0x1460af82390306 0x90c0458883110e))) (q (q (w 0x2e60168633033a 0x90c46280511195 0x1460168633033a 0xaa40b285b5129d) (w 0xe6407b800316c6 0x64c2f081e304f2 0x231c45287a90346 0x27c40c18239013e)) (q (w 0x17ac1f9800b13de 0x1441f084bd03be 0x18cc0ce82430116 0x2e40c580b9005a) (w 0x3dc10740518116 0x56c16687bb0173 0x21ec1f981a31112 0x22141f084bd180a)))) (q (q (q (w 0x1cc092861b0116 0x7240ce815f026a 0x44e306802d0c66 0xa8c5ee80df0731) (w 0x56c2428af50b72 0x30141f9887b1112 0x179444284bd0186 0x1cc092811310f2)) (q (w 0x22c441815f026a 0x6431981c9033a 0x1014089c051005a 0x1f2400980b88267) (w 0x183431882cd0cc6 0x6740af800b0306 0x228c01682430c66 0x56e1a186068173))) (q (q (w 0x2e424f8143021a 0xd6419c841b0dc2 0x7c5c1812706f2 0xeec349870d0d3e) (w 0x1e9c21e80ef078a 0x2fc142886d1146 0x44c2ee80190392 0x4cc1ea82ed00a2)) (q (w 0x57c0058183013e 0xb43198243033a 0xa409c80228173 0xe6407880db006e) (w 0x30140d181e304f2 0x60c04f80b90bd6 0x90c045815f0016 0xb40e48633033a))))) (q (q (q (q (w 0x4340ad86e08173 0x49c3e3841b0286 0x2e0c5bc816306f6 0x1c34332869f003e) (w 0x17ac3d283bb0d26 0x162c10d80ef03be 0x2e44508869118a 0xa140ce82430116)) (q (w 0x640e480bf0c66 0x14408985dd0c1a 0xb41ea82ed01f2 0x1dc3c1401f8266) (w 0x1f240cb82a9032a 0x9e413580f714b6 0xbfc30081e304e2 0x1a7c13b83b905b2))) (q (q (w 0xf141dd87570ec6 0x2fc1428ac5002a 0x21b42ee80190392 0x60c04f87a70896) (w 0x90c0ce815f0016 0x4a200ac02d0c66 0x4540098011072e 0x57c00a88cd0cb2)) (q (w 0x4cc00f83e1118a 0x14401681c901f2 0x100c01a40118226 0xdc2a480228027) (w 0x1f243ad80ed0aca 0x9540a788cd0de2 0x228c1ce80a3087a 0x18cc14288950bca)))) (q (q (q (w 0xb400c81c9017e 0x1440898011023a 0x5408e88c4802b 0x12f444a40158022) (w 0xaa00fc3f307f2 0x72412184fb0102 0x31b43e44023805a 0x23f428a85cd0286)) (q (w 0x239c32c8127020e 0x1bcc37488cd0d3e 0x1e9c225807f010a 0xe740af81350046) (w 0x6740458895118a 0x72405f8633050a 0x1442ee802d0032 0x44c008801f002a))) (q (q (w 0xe7404287a480ef 0x4d444988c90b16 0x1dc0ef80c3151e 0x44c0088015003e) (w 0x2fc319819d00a2 0x4f2008c02d0392 0x1894622851b05f6 0x1594088810f0aa2)) (q (w 0x258439e8127051e 0x1c443dd869f11d6 0x2de438b870d0e16 0x221c0c9866502d2) (w 0x6ac0c184eb0472 0x17ac00581070a52 0x1cc43d888503be 0x674121808b10a6)))))) (q (q (q (q (q (w 0x72405f8633050a 0xbb400c80110b1a 0xb407c802307aa 0x7e01481f4802b) (w 0x60c239826914b6 0x67412188cb0472 0x14601681c90c66 0x177445182330f4d)) (q (w 0x44319828500a2 0x5401680f90046 0x14442a4819a80e7 0x44408682d90596) (w 0x248c39e81271282 0x1c5c38687110d3e 0xe1429489af012a 0x5cc3d481bb087e))) (q (q (w 0x640e480bf050a 0x3e401183d505da 0x18c425e83f3002a 0x2c0c182390cca) (w 0x17ac3198243033a 0x1634016807303be 0x1c344d240778022 0x2562ee843d01de)) (q (w 0x23ac52285c3077d 0x205405340b99246 0xfc4014807100b2 0x14c4128864101ba) (w 0x17ac07c86330732 0xb40e481070ba6 0x1660ce81df0116 0x306c3be854905d1)))) (q (q (q (w 0x193403585110ae2 0xf8c30380370052 0x16406f812d04ce 0x1d434080b90e72) (w 0x112c1e285290776 0x5f403b80950f3a 0x173411c866516f2 0xfcc00581070306)) (q (w 0x1cc25e81df0bd6 0x674121808b002a 0x72405f8633050a 0x8c00c80110b1a) (w 0x7d200ac02d01f2 0x60c23982690166 0x18cc0ce82430116 0x221201bc02d0392))) (q (q (w 0x541f080598116 0xaa45a7826a80e3 0x23fc34c80738546 0x1d61218ac50ea2) (w 0xbba03bc3e109d1 0x42c023806900f2 0xb2411486b30686 0x9ac29882a303ca)) (q (w 0x48a023c0190486 0x1ec4ec85651376 0x1ac03383430d12 0x37c52d86070036) (w 0x43c0868529008e 0x1c9434f81270242 0xeec36386930daa 0x1f2403b83c50172))))) (q (q (q (q (w 0x112c03a88cd16f2 0x1442ee886d0f4e 0x8c00a83e100e2 0x90c1ea80f905da) (w 0x2fc3198285033a 0xb400c80110392 0x18cc01b8238802b 0xfc4424037805a)) (q (w 0xfe045802d002a 0xa9414a81cf05e1 0x1cdc24a848f054e 0x13ac2b981c70a42) (w 0xbf40e886450356 0x2c08388890a52 0x12f40ef8a8f07e6 0xdc443803f00b2))) (q (q (w 0x21fc42988790bca 0x18cc0ce82430116 0x54008802d0392 0x54045818a806f) (w 0xe8430a403f806e 0x11ec243875b0f92 0x33c21e86f1119a 0x225445182550146)) (q (w 0x2fc31982850cce 0xb400c858d0392 0x1774008860d002a 0x6ca023c037007e) (w 0x1f2404f858b0566 0x90c08c82890f4e 0x442c686330392 0x2254016803f006e)))) (q (q (q (w 0x8dc0d94051802a 0x72412184d70b16 0x233401680110b1a 0x5045c0405980a2) (w 0x37c2a0874b039a 0x173a034c39d017e 0xa8c0d582c90b26 0x1894034826b04da)) (q (w 0x18542b2828f0aa2 0x1c943ad80a5163e 0x2e437886c70dee 0x1e9c567807f0896) (w 0x17941fc805100b2 0x131c43688951172 0xa14121808b008e 0x640e480bf0c66))) (q (q (w 0x17740088015005a 0x472023c037007e 0x2a52028c047002a 0x15cc2f080b90a52) (w 0xe6202cc8990f36 0x2b1c0e380df0546 0x1a62f2839d05fa 0x2e429482fd16b5)) (q (w 0x1642f280690f56 0x144547810709d6 0x4d400580230356 0x11c25e81df07e6) (w 0x22c00a8037007e 0x2fc319819d0486 0x2e008802d0392 0x11cc134801f0259)))))))) (q (q (q (q (q (q (w 0x1e9a008c2430306 0x24200acc81010a 0x23403681570236 0xaa00fc17501ea) (w 0xaa011c58906e2 0x972016c0d101b2 0xfe06c803782de 0x296c01580d10b01)) (q (w 0x90c44280f9007e 0x8e40114047909a 0x8fc137818300b6 0x2252011c24303da) (w 0x3c42c04047808e 0x3e401f802b01a2 0x1a9c28040518486 0x1a614284aa80b3))) (q (q (w 0x1c6c33a84f300b1 0x31403288e3069e 0x69c4e9870d0196 0x10fc2ef83870256) (w 0x16616f840102d6 0x9ac01581a1047d 0x3e412180f7094a 0x15ac204802a80cb)) (q (w 0x10f40d48af480d7 0x232c154848d149e 0x64032806b0f92 0x1ae00580f9115e) (w 0x38a038c24300e5 0xb240db8b6f013a 0x265436387630672 0x17d414680ef078a)))) (q (q (q (w 0x7b446585e106e6 0x3dc135823f03ca 0x1c44a7848d0f92 0x1ac3d38c81087e) (w 0x228c00c85df0026 0x90c176886d115e 0x22540058047109a 0x1ae0b78260808f)) (q (w 0x36403540738056 0x162c039406b8056 0x1ae2c4806a80e7 0x1d605f80df08a1) (w 0x1c6a03bc08101fd 0x58a03cc2e50a9a 0x58a03dcbb10646 0x2062ed855511de))) (q (q (w 0x65a045c52703c1 0x7e00f802b02de 0x149c26682dd0e19 0x17840b287c0811b) (w 0x22c403285f5087a 0x246005887d108a 0x1074228816f05e9 0x23204ac0f900ee)) (q (w 0x213c41f89c302e2 0xfcc50880910c76 0x11c04a81550bde 0x1dd2046c00b0c62) (w 0xb7436a87fd003e 0x270c3da8527094a 0x1234048884f107e 0xfcc04a808d08f6))))) (q (q (q (q (w 0x5543188a110bde 0x8ba00fc00b008e 0x45c1c386bd03d2 0xa8c3bb82f304c6) (w 0x9a43de8be51326 0x60c0e2807d050a 0x8ec228825b0402 0x215c3188061007e)) (q (w 0x176c2fa8171111e 0x90c2f0888d05a6 0xe62046c00b07e6 0x57403e8091847e) (w 0x9a204ec3eb073e 0x27404f81830566 0x21e421e82cd0f7a 0x90c2f783f3011a))) (q (q (w 0x163400f82d31082 0x22a00fc04702aa 0x27fc38f870d15f2 0x1bbc491837f12c2) (w 0x178417b808b8dd2 0x5c406389410bbe 0x2b6c45888710f52 0x236005858d186e)) (q (w 0x14fc13c82bb17cd 0x27419885d90732 0x11ec3e0839b01ee 0x90c28b82cd010a) (w 0x21f4422879f018e 0x17d40c98b9b0c62 0xb72042c00b049a 0x1e6438682df0a4e)))) (q (q (q (w 0x2c1268517099a 0x6dc0f2822e814f 0x1b3447f823f0592 0x1d441cc80a90d76) (w 0x3dc5b783870eba 0x1784040821f158a 0x214c3cc80e10f76 0x123412682ed107e)) (q (w 0x2c1f985f5014e 0x1c7417385008103 0x774562875704ee 0x11fc5b8831d0d4a) (w 0xa340c240a98912 0x6da059c2cf0f2a 0x149c16e80a90ec6 0x2a616f85e109da))) (q (q (w 0x2a2061c0831589 0x29c04081370166 0xfcc0c98171010a 0x2c12685f505da) (w 0x17bc1f9808d0103 0x5542c68a110bd6 0xb2046c01f008e 0xfd4053c26d00b6)) (q (w 0x1f6121803f00fa 0xe3403e803110f1 0x1c4c42085ef07e6 0x2b143ab875b04ee) (w 0x5c418485db088a 0x234169888d0f36 0x11c3188155003e 0x270c13d401f8016)))))) (q (q (q (q (w 0x254571863b107e 0x2f2046c00b0c62 0x1f41f98be5070a 0xdcc43c88410bda) (w 0x2234447889302e2 0x2c318808d05a6 0x177c06385ac80fb 0x2b6c45887a9118e)) (q (w 0x212046c00b110e 0x234126808101d6 0x148c00584070326 0x1f457185eb0bda) (w 0x176c22280ea8103 0x22343cd88930a4a 0x199403e808105a6 0x2c0238631003e))) (q (q (w 0x1a6034867a803f 0x1f631880951085 0x112c06140819116 0x2043ce8085851a) (w 0x176c0aa8a1110f6 0x2c023888b1136 0x111c09e848a8103 0xb7c17d82a5086e)) (q (w 0x2b8c43d8181043a 0x2284332854b053e 0x22740b985db0102 0x226c445803510b6) (w 0x2c0238631003e 0x2060058844803f 0x2b74129862300d5 0x101c05e40a995c6)))) (q (w 0x5c4176884b070a 0x124054847b0cb6 0x1240288081008e 0x2112040c047003e) (w 0x2a60058631012a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15385147569556373045333),(1,100615918157854),(2,55531176370198),(4,631424684080498639506322473108),(5,229),(6,121510330744989),(7,999917328602161299),(8,72543482128110392221925525),(9,15033114709),(10,74959156772283884270952530),(11,212523987742980980700956184073507477238047535863595024),(12,1499169),(14,4169419077552741957661),(15,138553498525782),(16,4169401061505099120672),(17,1139527815995318422),(18,9187505487084369928276),(19,1148549861341847756),(21,9798992004),(22,14295408774),(23,127555161342088),(24,1531279404817883165),(25,8412377381734373883920),(26,15033172057),(27,11946590341),(28,69826572378129),(30,8322211925),(31,14295646341),(32,10491759936581753020528125337269499826605984814071064364246189852990996512),(33,9961593105865477586959),(34,15238334720355450159191),(35,136354475270230),(36,139104932773974),(37,124824173590529663033212935),(38,7674638256168252833927),(40,14430150839),(41,8412431456273702166628),(42,100617260548231),(43,11601929382714764480635915687567421676998325796884),(44,31435797989179145400328209),(45,12282290311),(46,15033663521),(47,1002837821979234539650612215837),(48,14295474325),(49,96768164659209),(50,118209782210717),(52,1032479775533247787904971481156),(53,14295728262),(54,9731907719),(55,131951194415241),(56,1117010917369831487),(57,1080967275199217798),(58,139650257838101),(59,10537312390),(60,1032476148755788944017447362637),(61,309516445619338758068355309600),(62,1008924524568109152),(63,186922815889437),(64,1008923423042969686),(65,1715926989540073501),(66,4686036008454100525085),(67,2576168112700127722386565512773654),(69,2090418961751491798622979036299485136143200508195731931165),(70,9298239993618885476449),(71,314474553264258583274531250261),(72,100616857968790),(73,15033172055),(74,139652406632605),(75,508966138299473999),(76,4686036006804832878640),(77,4686022482261116076063),(78,103366375235670),(79,12685000861),(80,9408771812885362090117),(81,4685909891720541372436),(82,1711436583985127484),(83,959367337890463893),(84,118208037118052),(85,628938526471997452007446315155),(86,1013428127954034847),(87,139649050722388),(88,1134986279256858705),(90,12617996333166656798751),(91,1153060609539620950),(92,15385147555811403472916),(93,486444291402162261),(94,2576145826152901538774837382217760),(96,138555177050236),(100,136903559970901),(102,140204578144404),(105,10537312389),(106,1080949679992774677),(107,138552828133500),(112,954848891298807869),(116,38387896287284599928258622),(117,38388006981262589846921308),(118,140200014766212),(124,14429905031),(125,12618689956778974314518),(128,1711436586065633325),(130,292188911957433196355370123284),(132,38388006958731945447014461),(139,314474553264303625318252920892),(140,69824827531293),(143,314466089824209518744547098646),(144,5760818392848061524771769063571487),(149,1585320401323098129),(150,1080982120351064196),(151,16174760113),(152,1873545829336891414),(155,4612140935321771155488),(157,114860497212371975826743373),(159,309519165702432890983998341188),(164,309520072655047512089650978848),(165,14295531667),(166,76774648808864490156359814),(168,15385327715191540777061),(169,1531274456680013844),(170,16712081641),(172,16174686381),(174,1417381),(176,16174686353),(179,16174686383),(182,6457081089159628685448),(183,1351813),(185,138555176222816),(188,16912449632),(191,279807395833728110513388732462),(192,314470926117864860111369420862),(193,12282355879),(195,972895729294303379),(196,309517654655852341339720228884),(198,1540367426364620831),(199,96768164659336),(201,1135023664799686749),(207,563012082606972957),(208,11611119749),(214,16845865108),(215,8376949638745599491910997438218284),(216,16712081633),(218,8265109719557211947038),(220,5192853979914151042737481271926869),(222,4612194980716524249117),(223,1616862093603905637),(224,3726679202636423790612),(225,8377447286409598362733954883682370),(232,8377088290750525324540616962146391),(233,140200014815378),(235,77078356174462170833584300),(236,9445818463005751959728),(237,69827377684511),(238,1842040974185308206),(241,12483674284),(243,14020088513049668231213),(246,16980041901),(249,92798413097876859089878504637645676062386622315380764),(250,7047507517102942773384),(252,8855464076161653383253),(253,7464322918785112699623181562773608),(255,4685909892269894778912),(258,38387896215219308235186208),(259,86441664311034065799340054),(260,37363895547520873333259524109595395623388837290013),(264,37783101282031965873807380),(265,8191322758109539328135),(266,139103053717710),(267,1121520016702799968),(272,4612194980717128228896),(273,9372081013107238641757),(274,126035128889807458127020068),(275,614061784652414411178649370656),(278,4612194980717128253469),(280,2576145826152901538771538310070303),(282,292183169080179185646930468886),(283,140200551833772),(284,16980091054),(285,117109935161501),(286,1139548706716352662),(287,105015642783903),(288,1153060609002799278),(289,1499315),(290,1532083),(292,140204713124023),(294,125358553669749),(295,1153060609606779054),(296,12819341489),(299,5172640921850856032594520724209686),(300,12617924772),(301,12617924756),(302,11946721428),(304,12617810068),(305,314474553264204520835401515040),(313,4612194980716792709205),(318,324019024651680902524878892591767276241559317702148112),(319,38387896287273603671146575),(320,287236245327364463160044789837),(321,563012082606972945),(323,4686036006804833099855),(331,12684992669),(333,16980091037),(334,31435650392710207727239200),(336,126034354072504369630445588),(342,309520676712115437334411395101),(343,1139547060267884758),(344,57430728741722128812539991),(347,15034138720),(352,15033114711),(360,76473745596118427118264404),(361,136903559970902),(362,824246153117843588),(363,7261414632850847556016293257248834),(366,1032479775533247790653750550596),(368,104465887019183),(374,876630),(377,123315045764145496264917058),(386,1148555357825917087),(390,125732454690528032794992708),(392,990909029164548244),(393,1612358493171130455),(397,1139542661952815261),(398,15053020595190753755202),(399,1008927826794635420),(404,2843689419945047857159360919018700747169202208),(407,140202431152343),(421,4686036006804832895036),(422,8597155632980245651604),(424,108313439338637),(425,1148557009912176828),(431,4686036006804833157180),(433,1603350194404761668),(436,64383048409769164197863517),(440,12617924741),(441,563012082607071317),(442,309520676712101926535529283616),(453,1144000075715485717),(460,12752183446),(463,12617965701),(472,124826276771591933837950998),(473,4686035993059998187551),(477,130568600618777928190623764),(478,945894396844847822923050582099),(481,4686036005155767066711),(492,12617996333166656798742),(495,1148554808673665120),(500,1153060609606779037),(501,12617965732),(503,1139534965237276850),(523,2576175539736011340464121482543136),(526,12282265748),(527,17114800369),(532,3449175),(538,1135012121404473492),(551,2150173130585465956269840052797468),(552,139650258878612),(553,2515281262251981731506388558430236),(569,12282355862),(571,623989487689483388551901184148),(591,2555846082063747991168796903096350),(602,125358822826131),(607,12752183431),(617,140202162446495),(625,4685981957011764985887),(639,272378244330078866032745299990),(640,881501563836135678651706933252),(643,16980287645),(651,37783433390982036238041117),(652,140754468642973),(664,140200014872726),(666,140204444491989),(668,37480722248663321169739820),(671,12282282134),(673,12617752723),(685,1720444884832100446),(693,16979828883),(711,139104865665236),(712,136355549839465),(718,1720444884563640379),(726,35063018169880802087903252),(727,16845668500),(729,1022613432602728661173228208215),(731,2515281262251981731508037960089628),(735,88556251396616849887117316),(740,309519165702428384635591819296),(773,3911029531088892821543),(782,4685981957011764920358),(796,32039670540121858879045636),(797,1135023666544517213),(802,69826572435543),(805,69826572378143),(813,16980582641),(820,1751936540138848260),(825,633898146602546534286789836975),(827,4686036006804832895024),(833,14352044320389790793794),(835,139102583947446),(838,3350799),(843,1842020080779714564),(844,1720444885033427006),(847,3547421),(848,3547423),(850,3252517),(854,3252519),(856,3350823),(857,1783483730447679532),(858,14499618272979467206722),(862,3350833),(864,14942340130748496445506),(871,38386973837479377283309590),(885,139104932864213),(888,3514709),(894,3514711),(911,3481957),(915,3449191),(916,3481959),(926,3481969),(937,1720444884227907615),(950,69826572460119),(952,1819524075560099884),(1000,125358352932996),(1029,1008892084881104917),(1074,77380661434346623051677854),(1077,1144039658134085701),(1081,4280081520999084359709),(1109,119688268305299409180672066),(1134,15237582613719718486078),(1138,2353039321721917269672125079879748),(1141,3416445),(1142,1148557009912316094),(1145,309521885785522518650746675232),(1146,12101532542245955747845),(1148,13577312605488510992429),(1150,4280059004100794302484),(1151,3383679),(1153,38388006981251043833643039),(1162,257521150433031392092549038112),(1168,1148518522240098454),(1169,3416405),(1171,1080989267109322861),(1184,1531277205324726301),(1185,15348127969073642995744),(1200,3383655),(1202,116010759012502),(1223,68916815471344631917691028),(1227,15200680133768086650940),(1233,15790984952973837918270),(1242,14020088513050675388461),(1266,34155881083315910609518624),(1279,3481929),(1282,227807566732794247322229964808),(1286,100066162040855),(1288,136904768676053),(1293,1126024165952250003),(1297,1720444885033213983),(1315,2150128559605231334346751075393563),(1316,855784545655709831),(1325,1117010917370028164),(1329,314474552157359355011298205716),(1341,140204444491991),(1350,131955757547591),(1362,131403921899695),(1367,13208400242012188352550),(1368,9408852906269715611798),(1375,1720444884832100414),(1381,137454256013490),(1386,38388006850629059836379167),(1397,1139540462862303411),(1422,14020097521898996146236),(1454,8412688192243149996164),(1472,2555846082366163931527589801771038),(1485,1868003),(1497,130307430326404),(1508,139104932864215),(1510,140204444491992),(1514,140204713124056),(1518,2393564522011669832017055712542742),(1529,2292184663456931934276724996833312),(1540,14093884498192559169598),(1541,9408852905719624155286),(1543,108209708072506589564157958),(1551,3726665689638652657686),(1552,596759038729728526199278665860),(1566,2435177404754204680196),(1575,16644735065),(1582,1842018981268070406),(1593,1116993323573371012),(1600,136349911523349)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2715734 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x165c29c82db1281 0x248c47f873d0b3a 0x8ac386870b0e22 0x10fc5f984d10452) (w 0xe14054879f02d6 0x17842b984010a52 0x196c306887d115a 0xa843b140a98016)) (q (w 0x96455f80bf0322 0x18b457585f3035a 0x16d407440b38a56 0x13b422981f30a9a) (w 0x2ca061c5730a4a 0x10bc06181810a92 0x31743b880570c1a 0x15342a7831d0d82))) (q (q (w 0x2f4472847f0912 0x15cc1c285df05be 0xbb4425883f0a4a 0x49405484ed02e2) (w 0xec31880951076 0x15ac32d8073080e 0x11c00f80490536 0x22c43940578102)) (q (w 0x177c16f843f0062 0x21a444187a50bc2 0x3dc048408b880e 0x1eec41f809183da) (w 0x1e240488792817b 0x2f42ef82df10e6 0x101c1c282ed0462 0x196c05481710116)))) (q (q (q (w 0x7c04080490c1a 0x210a02bc057008e 0x5bc031408180a2 0x4b434882510216) (w 0x11cc0d7826901be 0x178411c82010306 0x131400740638486 0x274059802b063e)) (q (w 0x15242a78063073e 0xfbc07c852b0302 0x21ec40588430486 0x18c403e805d0102) (w 0x216c44e865b1142 0x12402b889b006a 0x2c0238b9b003e 0xaa40da839880bb))) (q (q (w 0x15c421805d0546 0x7e023801f0092 0x11e0c182b304dd 0x132024c05b1491) (w 0xac1a8822702c2 0x12d41e582fd0a4e 0x22bc16089650826 0xf542c7803f0a0e)) (q (w 0x13600581ed0486 0x60c02d823900d5 0xde4217804c80af 0xa8c07386cf023e) (w 0x8c13787c902fa 0x141c0b882c1090a 0x7c1ea858f00ae 0x1ca401d8c0e809b))))) (q (q (q (q (w 0x17c37d80fd0d5e 0x3ec25a82fd0a4e 0x16cc639870b0826 0x178c276804d01be) (w 0x22e443682c1090a 0x1e9c121803f115e 0x7c1ea858f0a0e 0x2314465800b109a)) (q (w 0x2ecc3e88672809b 0x105c217841307a6 0x8ec12d8167050a 0x7c1ea803f00c2) (w 0x23a02ec00b0486 0x1e9c02e8885087a 0x21342ed81710a2e 0x198c45c88af118a))) (q (q (w 0xb04026860d0bea 0x7c24285e30c62 0x196c441404d8016 0x26c001405d81ae) (w 0x16dc15983a30bf6 0xe12181250476 0xb402d806d005d 0x1c2c2668003086a)) (q (w 0x2c41bd88dd02c2 0x149c15889150546 0x21c40b8824309da 0x1214458884f117a) (w 0x2c0aa83d50192 0xe00f82c10cb6 0x1a843468043028d 0xdfc10686ff063a)))) (q (q (q (w 0x13fc1ec8235070e 0x24540ff87c7183e 0x149c151823f01be 0x1e94546826904da) (w 0x5c4121805703da 0x231c425850709da 0xc43488b5115a 0xf5416084850bc6)) (q (w 0x174005801f009a 0x13400f83d50192 0x1e4c2ed85168007 0xa8c4d14043908a) (w 0x60c1ec82690dfa 0x114417e823b01be 0x18431888450486 0x15244cb40578016))) (q (q (w 0x15c435885ab008a 0x24541e182f306f2 0x211c2768527040a 0x105c2fa84851076) (w 0x1524610405d8bb6 0x13c08b814d06d2 0x9a401782a30566 0x1742288183154a)) (q (w 0x96c0b38285082e 0x178c318803f0476 0x121402b85db00c2 0xdd4084402f8016) (w 0x149c17e805d0786 0x90c122883b025e 0x178c02b88f3005e 0x12142fa817102aa)))))) (q (q (q (q (q (w 0x10e0058042805f 0x2c3cf82fd0559 0xec3938c0e80af 0x302401686af0eca) (w 0xdd415184350d82 0xbf4158820509da 0x145c3ca87a10a4e 0x90c02b85db11e6)) (q (w 0x178c0b8802f0086 0xb042fa860d090a 0x404117402f803e 0x1af40ee875104c6) (w 0x15f41c3831d11ba 0x1ec10283750546 0xfec15883c3122a 0x642f58a8d0a46))) (q (q (w 0x212c33284ed0486 0xbc43488b5115a 0x12142f183d50c62 0x17d4306804d003e) (w 0x23a017c00b0006 0x178c423883f0c76 0x1d45ee403b8c1a 0x18c41ce843d0146)) (q (w 0xec01284850bc6 0x7c16083d502e2 0x134001802f0016 0xbe0ae82608007) (w 0xe00f876d0005 0x7a01dc4bf0059 0x1142001c0030126 0x22ba00fc243014e)))) (q (q (q (w 0x2c00188ad0362 0x3c411e8aca8087 0x7b41b8802b075e 0x136005824301f2) (w 0x1dc52d80ab0055 0x34c12e405781f2 0x2134121805702de 0xa40c740578c62)) (q (w 0x11cc52d816f04ba 0x13411c81670306 0x1852014c24302f2 0x177c146844b0106) (w 0x17d43d38051110a 0x213400184c70052 0x21202bc04300ae 0xa444287a70bb6))) (q (q (w 0x15c42680ad00ca 0x22540018043098e 0x2812014c0030362 0x313c640844b05be) (w 0x220a02bc7a7110a 0x25402887a5010a 0x2f2406085db1096 0x18c40148893118a)) (q (w 0x8a014c0430006 0x1843d3402398e6 0x176142828d04b6 0x9841cc816f18e5) (w 0x31ca02fc04900ee 0x1dc04f8047006e 0xde121804900be 0x984639805500ed))))) (q (q (q (q (w 0x8fc0ae82970342 0x12641d84037806e 0x1a1c06040478552 0xc0d8884c8093) (w 0x51c0868c3c80ab 0x23d437f86a1028a 0x149c17e818d183e 0x39c1ff886d07aa)) (q (w 0x39c15480470da6 0x1e9c3e482010932 0xabc28c80230482 0x641ea80430cbe) (w 0x1541ff8243007e 0x113a02fc0290006 0x2d42aa82f9148e 0x1a842148613040e))) (q (q (w 0x1d941d1875103ce 0x240c56a80870ed6 0xaa451183b3008e 0xc263849901ce) (w 0x176c2fa80290bc6 0x31cc00f40478086 0x232c02e80470f92 0x22e443683ff00be)) (q (w 0xa431883b5007e 0x11e02a80190486 0x541d980370f91 0x221401e839d07f2) (w 0x1541218029008e 0x231400ac0030362 0x11e00186eb006f 0xac07981db0f8d)))) (q (q (q (w 0x18c401f801f096a 0x11c060840f0052 0x5442582430006 0x41201bc00b006e) (w 0x149c16f80050206 0xa42f183d5151a 0x5401b88830bbe 0xb1c1a540158086)) (q (w 0x972014c0150cee 0x11cc52d816f0022 0x2134121804d0472 0x5e400a858d1792) (w 0x2252008c003098e 0x22ba008c01105a6 0x2c42680710052 0x10e1628098806f))) (q (q (w 0x544228029057e 0xef202ac00b008f 0x2e453187250ec6 0x1e7c202828d018e) (w 0x176005801510fa 0x5416382bf0ced 0x54021802880bf 0x25402e802980be)) (q (w 0x17bc291805500a2 0xc3188037081a 0xdc014888c806f 0x2132008c00b0022) (w 0x5e201bc0030dd6 0xc263803700aa 0xf540248002806f 0xdc42680470022))))))) (q (q (q (q (q (q (w 0x23e430540378016 0x444087820b02fe 0x1a8439e8145028e 0x18743b587670606) (w 0x14a42b9875309c6 0x22bc43688b9002a 0x126428387a70032 0x8c3e480e70552)) (q (w 0x221401b8243007e 0xc2638179007a 0xfaa011c00b0022 0x10e142876302a2) (w 0x17d401b835f0ab6 0x54011854b0bb6 0x2c72023c00b115e 0x1d9c18e844f0412))) (q (q (w 0xa0424788eb0e6e 0x11c39289610e52 0xa1c276831301d6 0x178c00184c70ae6) (w 0x17d443688b90022 0x22bc011854b0bb6 0x2c00a858d0b22 0x1c941894047876a)) (q (w 0x11c44283f70002 0x5401188af0022 0xb440bc40238016 0xf5400184c7007a) (w 0x2c01b80230022 0x5432587c0807b 0xf2023c00b0022 0xd2a014c0470052)))) (q (q (q (w 0x9a415186990086 0x14940df8aaf0356 0x90c00885e30ae6 0xf400a854b006e) (w 0x7c25a82d48087 0xc318840f007e 0xa401b80230486 0x2fc0a940478016)) (q (w 0x10404f860f04b6 0x4ec4da81fb02da 0x1ba439b805300de 0x1dfc36287510da6) (w 0x7440bb848f0066 0x14a4322803905fa 0x9fc42f88a90f3e 0x163400185730086))) (q (q (w 0x5042fa82430bc6 0xe7401e824d0052 0x9408c83f90032 0x8c02383d5006e) (w 0xe0058011002a 0xc0438680790c71 0x279414e84d10196 0x177c21f801d0b5a)) (q (w 0xe1420082df0a4a 0xac0668a1a8023 0x90c15a82e0802b 0x560168014803b) (w 0x8dc0ae81f507d5 0x16c1368269009e 0x90c01f823b002a 0x8e40264015803a))))) (q (q (q (q (w 0x5bc52d85308047 0xa600188cd02ba 0xb603b809f04c1 0x4e1f98ab10025) (w 0x19640ac81d9001d 0x152446284a91816 0x149c0c48211082a 0x14c41d78013030e)) (q (w 0x22bc52d802b0a7e 0x1e9c225828d1902 0x232c07c8029005a 0x221400e88950046) (w 0x2e6c42688cd002a 0x12a007c00b0006 0x22417d80e500ce 0x1a9435986830cd2))) (q (q (w 0x1404086810f0d46 0x1a7c38f8121024e 0x1bcc37486ef0aaa 0x149c16f80310312) (w 0x14fc29881ab03ca 0x13b443688b90032 0x134c3e488af0bbe 0x1e9c225828d1902)) (q (w 0x232c07c8029005a 0x221400e88950046 0x2e6c42688cd002a 0x2c001800f0036) (w 0x49c2df85008027 0x1bbc033869f0e3e 0xb7c01880570de6 0x6c00980df0a4e)))) (q (q (q (w 0x3204146844b001e 0x232c014802d0f4e 0x134c07c87c90046 0x13b44368019112a) (w 0x5444285df003a 0x22bc5cd884d119a 0x12007c00b0006 0x22bc07687c901ce)) (q (w 0x21344668015110a 0x2c001800f1736 0xbf416f81c28027 0x1ba437789ff0a4e) (w 0x5bc01687a700fe 0x3c1fc8013000e 0x13b400e8015110a 0x213443688af119a))) (q (q (w 0x1e00580031736 0x964015804f03e9 0x250a007c2430296 0xe14200843d0172) (w 0x2c456889b0f3e 0x107c01781d68027 0x854194401b8016 0xae418288ed0c8e)) (q (w 0x6a011c64f0bfe 0x8c11c824f078e 0x11dc050898e8037 0xcbc004834d16ba) (w 0x32004c3a71422 0x78c1e8800d860a 0x96c0ae85d7048a 0xc42011c1ad04c2)))))) (q (q (q (q (q (w 0x2142006c5af001a 0x102c00440298006 0x283412b40098016 0x2dc00d840702e2) (w 0x17fc5ea864f0816 0x5c42038385109e 0xa420f884b0a52 0x103c15b401b800e)) (q (w 0xa400d83df0816 0x4c200dc83f000e 0x6441e882250736 0x27c2e4800d085e) (w 0xb8c34b8023050a 0x4fc18e87b505b2 0xbf40a48097090e 0x18400488410042))) (q (q (w 0x13b4292879300f6 0x212c49385db045a 0x5c42038847108a 0xa420f883b098e) (w 0x2c00d860d000e 0x2429a88428013 0x2641f80070052 0x219412c85d70425)) (q (w 0xc6c0ea815d004e 0xfa40eb835300e6 0x17fc20f829b0ad6 0x1e4c00580070c9e) (w 0x2114425884f0022 0x324014841f108e 0x2c0b88009000e 0x2114110884a801b)))) (q (q (q (w 0x5c40068029083e 0x360058009000e 0x3240b98bc91085 0x6e0068009000e) (w 0x2c459841f1159 0x107c42540218006 0x6e2011c00310a2 0x195c3ba884102f6)) (q (w 0x210c0fc828314f6 0x8c2c6884510a2 0x24006801b0bba 0x26001800b000e) (w 0x27c1f5854303a5 0xea006c009003a 0x7c01f841d001e 0x241218889015e))) (q (q (w 0x101c2e4400f8006 0x220c43e80e10326 0x107c00a800d110e 0x1c5cd800f0492) (w 0x6e00580090032 0x1d6c00b80a5093d 0x6241dd86f10d3e 0xe2c14680310382)) (q (w 0xb5c44c80950f56 0x1c34392812b099a 0x88c09b82dd053a 0x64464865b119e) (w 0x230420083b50012 0x149c00d886b10ea 0x2c00188b3000e 0x1eac04a80c8802f))))) (q (q (q (q (w 0x22cc00b801106e6 0x2400c80071182 0x4600580030036 0x7040c4827d0775) (w 0x224c26987c7018e 0x1c3439284cd05ae 0xa3402c8069053a 0x1e9416f81370a4e)) (q (w 0x6401088b510d2 0x3404681930802 0x92420f801b076a 0xc00380090022) (w 0x4c063879e802f 0xe14268870d0002 0x340c9808d002e 0x10040088249083e))) (q (q (w 0x64263801b076a 0x4600580070012 0x5443d8a7b0049 0x240038b9b001e) (w 0x1a007c00b0022 0x85c06440138362 0x560078011000e 0x11400280e70939)) (q (w 0x1ad435688990e0e 0x10dc22388ab012a 0x9cc3d58719061a 0x67c2a583630002) (w 0x4c4648405002a 0x22cc453886b0a4e 0x4400488c110ea 0x4e0058003001e)))) (q (q (q (w 0x224c54685e50209 0xb7c53d852701aa 0x3420f80211142 0x4c12481790bba) (w 0x3c00880070012 0xd40de879c802b 0x1f0200bc00b1136 0x23f406f80e71242)) (q (w 0x1e7c446844b018e 0x2e00585dd0486 0x10dc22380e71701 0x1e6c13980050176) (w 0x418687950f42 0x2c2a582df033e 0x5c5e68a7b07e6 0x340bc80150a52))) (w 0x4400780130492 0x180070012 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h12 h28 h32 h36 h51 h64 h76 h100 h115 h122 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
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
  have u27 := (R u32 (R u28 (R u12 Z1400 12) 28) 32)
  have u26 := (R u32 (R u28 (R u12 Z1406 12) 28) 32)
  have u20 := (R u32 (R u28 (R u12 Z1411 12) 28) 32)
  have u60 := (R u32 (R u28 (R u12 Z1413 12) 28) 32)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2715734 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4015,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1129,(R u36 Z2234 36),(R u121 Z3137 121)⟩,⟨⟨Z288,Z4119,Z288,Z288⟩,(R u85 Z1488 85),Z2386,Z3339⟩,⟨(R u12 Z567 12),(R u51 (R u36 Z1775 36) 51),Z2577,Z3735⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z2023 36),Z2840,Z3914⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4034 u26 26) u27 27),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1170 85),(R u101 Z2304 101),Z3199⟩,⟨⟨Z392,Z4137,Z392,Z392⟩,(R Z1550 u96 96),Z2409,Z3467⟩,⟨(R Z669 u69 69),(R u101 Z1890 101),(R u51 Z2620 51),Z3782⟩,⟨Z926,(R u57 Z2074 57),Z2896,Z3955⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4055 u27 27),(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1256 u26 26) u27 27),Z2343,Z3247⟩,⟨⟨(R u12 Z460 12),Z4160,(R u12 Z460 12),(R u12 Z460 12)⟩,(R u32 Z1608 32),Z2429,Z3559⟩,⟨Z724,(R u37 Z1913 37),(R u101 (R u85 Z2736 85) 101),Z3831⟩,⟨Z1028,Z2143,(R u57 Z2923 57),Z3973⟩⟩,⟨⟨⟨Z139,Z4088,Z139,Z139⟩,(R (R Z1340 u92 92) u122 122),Z2366,Z3307⟩,⟨(R u12 Z513 12),(R u36 Z1727 36),Z2480,Z3665⟩,⟨(R u32 (R u12 Z783 12) 32),(R u37 Z1971 37),Z2792,Z3881⟩,⟨(R u85 Z1073 85),Z2200,(R u57 (R u51 Z3010 51) 57),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4020 u20 20),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1133 21),Z2250,(R u121 Z3150 121)⟩,⟨⟨Z320,Z4123,Z320,Z320⟩,Z1510,Z2390,Z3375⟩,⟨(R u28 (R u12 Z579 12) 28),(R (R Z1814 u100 100) u115 115),(R Z2588 u122 122),Z3756⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z2030 36),(R Z2855 u115 115),Z3940⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4040 u26 26),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u32 Z1191 32),(R u101 Z2316 101),(R Z3206 u122 122)⟩,⟨⟨Z404,Z4142,Z404,Z404⟩,(R u32 Z1563 32),Z2414,Z3496⟩,⟨Z697,(R u101 Z1895 101),(R u51 (R u36 Z2653 36) 51),Z3789⟩,⟨Z934,(R u121 Z2096 121),Z2907,Z3959⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4060 u27 27),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u121 Z1274 121),Z2347,(R Z3260 u123 123)⟩,⟨⟨(R u12 Z474 12),Z4164,(R u12 Z474 12),(R u12 Z474 12)⟩,(R (R u32 Z1630 32) u64 64),(R Z2456 u64 64),Z3616⟩,⟨Z756,(R u101 Z1934 101),Z2753,Z3854⟩,⟨(R Z1040 u92 92),Z2158,(R u57 Z2928 57),(R Z3978 u60 60)⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z4095,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,(R (R Z1389 u92 92) u123 123),Z2370,Z3317⟩,⟨(R u12 Z521 12),Z1737,Z2486,Z3707⟩,⟨(R u12 Z790 12),(R u101 Z1986 101),Z2797,Z3885⟩,⟨(R u21 Z1080 21),(R Z2217 u123 123),(R (R Z3099 u122 122) u123 123),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4025 u20 20),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1145 21),(R (R Z2271 u76 76) u100 100),(R Z3179 u64 64)⟩,⟨⟨Z335,Z4128,Z335,Z335⟩,Z1532,Z2395,Z3432⟩,⟨Z622,(R u36 Z1830 36),(R Z2593 u122 122),Z3761⟩,⟨Z883,Z2047,Z2869,(R Z3944 u26 26)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4045 u26 26),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1214,Z2330,Z3211⟩,⟨⟨(R u1 Z411 1),Z4146,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1595,Z2418,Z3506⟩,⟨Z709,(R u101 (R Z1904 u69 69) 101),Z2688,Z3817⟩,⟨Z968,(R u121 Z2109 121),Z2911,(R Z3963 u20 20)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4064 u27 27),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1319,Z2353,Z3292⟩,⟨Z495,(R u101 (R u65 Z1692 65) 101),(R Z2461 u64 64),Z3632⟩,⟨Z763,(R u101 Z1938 101),Z2767,Z3873⟩,⟨(R u85 Z1060 85),(R Z2168 u122 122),(R u121 Z2941 121),(R Z3982 u20 20)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4099,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,Z1447,Z2374,Z3322⟩,⟨Z554,(R Z1760 u100 100),Z2541,Z3713⟩,⟨(R u32 (R u12 Z796 12) 32),(R u101 Z1997 101),Z2806,(R Z3900 u20 20)⟩,⟨(R u85 Z1104 85),(R Z2222 u123 123),(R (R Z3104 u92 92) u122 122),Z4007⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4030 u20 20),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1166 85),(R u37 Z2285 37),Z3183⟩,⟨⟨Z360,Z4132,Z360,Z360⟩,Z1544,Z2401,Z3446⟩,⟨Z647,(R u36 Z1843 36),(R u51 Z2616 51),Z3775⟩,⟨Z922,(R Z2060 u100 100),(R Z2881 u64 64),Z3950⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4049 u26 26),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1221,Z2336,(R Z3235 u64 64)⟩,⟨⟨(R u65 Z443 65),(R Z4156 u60 60),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1599,Z2425,Z3525⟩,⟨Z719,(R u37 Z1909 37),(R u37 (R u21 Z2710 21) 37),Z3827⟩,⟨(R Z988 u115 115),Z2139,(R u57 Z2917 57),Z3968⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4084,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1336 u92 92) u122 122),Z2359,Z3298⟩,⟨Z505,Z1712,Z2469,Z3656⟩,⟨Z774,(R u37 Z1960 37),Z2776,Z3877⟩,⟨(R u85 Z1065 85),Z2192,(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z3986 u27 27)⟩⟩,⟨⟨⟨Z265,Z4114,Z265,Z265⟩,(R u85 Z1475 85),Z2380,Z3328⟩,⟨Z558,(R u36 Z1770 36),Z2564,Z3719⟩,⟨Z812,Z2011,Z2815,Z3907⟩,⟨(R u85 Z1109 85),(R u12 Z2227 12),(R u57 Z3112 57),(R Z4011 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4016,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1130 21),(R u12 Z2236 12),(R u121 Z3138 121)⟩,⟨⟨Z290,Z4120,Z290,Z290⟩,Z1496,Z2387,Z3340⟩,⟨(R u28 (R u12 Z568 12) 28),(R u51 Z1782 51),Z2580,Z3742⟩,⟨(R u21 (R u1 Z842 1) 21),Z2025,Z2841,(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4036 u26 26),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1171 85),(R u101 Z2310 101),Z3200⟩,⟨⟨Z400,(R Z4138 u60 60),Z400,Z400⟩,Z1553,Z2411,Z3488⟩,⟨(R Z670 u69 69),(R u101 Z1891 101),Z2647,Z3784⟩,⟨Z927,(R u57 Z2076 57),Z2900,Z3956⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4056 u27 27),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u121 Z1265 121),Z2344,Z3253⟩,⟨⟨(R u12 Z463 12),Z4161,(R u12 Z463 12),(R u12 Z463 12)⟩,(R u32 Z1609 32),Z2430,Z3613⟩,⟨Z737,(R u37 Z1915 37),(R u101 (R u85 Z2742 85) 101),Z3833⟩,⟨(R Z1036 u92 92),Z2147,(R u57 Z2924 57),Z3975⟩⟩,⟨⟨⟨Z141,Z4092,Z141,Z141⟩,Z1379,Z2367,(R Z3313 u96 96)⟩,⟨(R u12 Z516 12),(R u36 Z1728 36),Z2482,Z3666⟩,⟨(R u12 Z784 12),(R u37 Z1972 37),Z2793,Z3882⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2203,(R u57 Z3011 57),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4021 u20 20),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1141 21),Z2252,Z3155⟩,⟨⟨(R Z323 u5 5),Z4124,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u32 Z1515 32),Z2391,Z3388⟩,⟨(R u12 Z587 12),(R (R Z1815 u100 100) u115 115),(R Z2589 u122 122),Z3758⟩,⟨(R u85 (R u65 Z868 65) 85),Z2031,(R Z2858 u115 115),Z3941⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4041 u26 26),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u32 Z1197 32),(R u101 Z2317 101),(R Z3207 u122 122)⟩,⟨⟨Z405,Z4143,Z405,Z405⟩,Z1569,Z2415,Z3500⟩,⟨Z703,(R u101 Z1896 101),(R u36 Z2659 36),Z3791⟩,⟨Z936,(R u121 Z2100 121),Z2908,Z3960⟩⟩,⟨⟨⟨Z113,(R Z4061 u27 27),Z113,Z113⟩,(R u121 Z1277 121),Z2348,(R Z3262 u123 123)⟩,⟨⟨Z477,(R Z4165 u60 60),Z477,Z477⟩,(R u37 (R u1 Z1666 1) 37),Z2457,Z3618⟩,⟨Z757,(R u101 Z1935 101),Z2764,Z3861⟩,⟨(R Z1041 u92 92),(R Z2164 u122 122),(R u57 Z2929 57),Z3979⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4096,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,(R (R Z1390 u92 92) u123 123),Z2371,Z3318⟩,⟨(R Z538 u27 27),Z1755,Z2488,Z3708⟩,⟨(R u32 Z793 32),(R u101 Z1987 101),Z2798,Z3886⟩,⟨(R u21 Z1083 21),(R Z2219 u123 123),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4026 u20 20),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1156 85),(R (R Z2274 u76 76) u100 100),(R Z3180 u64 64)⟩,⟨⟨Z336,Z4129,Z336,Z336⟩,Z1533,Z2398,Z3433⟩,⟨(R Z639 u5 5),(R u36 Z1831 36),(R u51 Z2606 51),Z3762⟩,⟨(R (R Z904 u20 20) u26 26),Z2052,Z2872,(R Z3945 u27 27)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4046 u26 26),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1215,Z2332,(R Z3232 u64 64)⟩,⟨⟨(R u65 Z434 65),Z4147,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1596,Z2420,Z3521⟩,⟨Z714,Z1905,Z2691,Z3820⟩,⟨Z970,Z2112,(R u57 Z2914 57),(R Z3964 u26 26)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4081,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1320,Z2354,Z3293⟩,⟨Z502,(R u101 (R u65 Z1698 65) 101),Z2462,Z3652⟩,⟨Z767,(R u101 Z1939 101),Z2768,Z3874⟩,⟨(R u85 Z1061 85),(R Z2169 u122 122),(R u121 Z2942 121),(R Z3983 u26 26)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4100,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R u21 Z1449 21),Z2375,Z3323⟩,⟨Z555,(R Z1761 u100 100),Z2548,Z3715⟩,⟨(R u32 Z797 32),(R u101 Z1998 101),(R u51 Z2811 51),(R Z3901 u26 26)⟩,⟨(R u85 Z1106 85),Z2223,Z3105,Z4008⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4031 u20 20) u60 60),Z35,Z35⟩,(R u85 Z1167 85),(R u37 Z2291 37),(R Z3184 u64 64)⟩,⟨⟨Z365,Z4133,Z365,Z365⟩,Z1545,Z2402,Z3447⟩,⟨Z648,(R u36 Z1844 36),(R u51 Z2617 51),Z3776⟩,⟨Z923,Z2064,(R Z2884 u64 64),Z3951⟩⟩,⟨⟨⟨Z88,(R Z4051 u27 27),Z88,Z88⟩,Z1227,Z2340,(R Z3236 u64 64)⟩,⟨⟨(R u65 Z447 65),(R Z4157 u60 60),(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1600 u96 96),Z2426,Z3550⟩,⟨Z720,(R u37 Z1910 37),(R u37 (R u21 Z2716 21) 37),Z3828⟩,⟨Z1016,Z2140,(R u57 Z2919 57),Z3970⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4085,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1337 u92 92) u122 122),Z2361,Z3301⟩,⟨(R Z507 u76 76),(R u36 Z1723 36),Z2471,Z3658⟩,⟨Z775,(R u37 Z1961 37),Z2777,Z3878⟩,⟨(R u85 Z1066 85),Z2193,(R u57 Z2951 57),Z3990⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4115,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1478 85),Z2382,Z3331⟩,⟨(R Z559 u76 76),(R u51 (R u36 Z1771 36) 51),Z2565,Z3721⟩,⟨Z818,(R u36 Z2016 36),(R u51 Z2823 51),Z3908⟩,⟨(R u85 Z1111 85),(R u36 Z2228 36),(R u57 Z3117 57),(R Z4012 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z4017 u20 20) u26 26),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1131 21),(R u36 (R u12 Z2238 12) 36),(R u121 Z3143 121)⟩,⟨⟨Z291,(R Z4121 u60 60),Z291,Z291⟩,Z1500,Z2388,Z3341⟩,⟨(R u28 (R u12 Z573 12) 28),(R u51 Z1785 51),Z2583,Z3746⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z2028 36),Z2842,Z3916⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4037 u26 26),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1180,(R u101 Z2311 101),Z3204⟩,⟨⟨Z401,Z4139,Z401,Z401⟩,(R u32 Z1557 32),Z2412,Z3491⟩,⟨Z671,(R u101 Z1892 101),(R u51 Z2648 51),Z3786⟩,⟨Z929,(R u57 Z2080 57),Z2903,Z3957⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4057 u27 27),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u121 Z1268 121),Z2345,(R Z3258 u123 123)⟩,⟨⟨Z466,(R Z4162 u60 60),Z466,Z466⟩,(R u32 (R u28 Z1611 28) 32),Z2432,Z3614⟩,⟨Z747,(R u101 Z1932 101),(R u101 (R u85 Z2745 85) 101),Z3835⟩,⟨(R Z1037 u92 92),Z2150,(R u57 Z2925 57),Z3976⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4093,(R u36 Z148 36),(R u36 Z148 36)⟩,Z1381,Z2368,(R Z3314 u96 96)⟩,⟨(R u12 Z517 12),Z1729,Z2483,Z3668⟩,⟨(R u32 Z787 32),(R u37 Z1974 37),Z2794,Z3883⟩,⟨Z1076,Z2205,(R u57 (R u51 Z3013 51) 57),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4023 u20 20),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1142 21),Z2255,Z3158⟩,⟨⟨Z331,Z4125,Z331,Z331⟩,(R u32 Z1516 32),Z2392,Z3390⟩,⟨Z619,(R u36 Z1819 36),(R Z2591 u122 122),Z3759⟩,⟨(R u85 (R u65 Z873 65) 85),Z2045,Z2859,Z3942⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4042 u26 26),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u32 Z1202 32),Z2325,(R Z3209 u122 122)⟩,⟨⟨Z406,Z4144,Z406,Z406⟩,Z1591,Z2416,Z3501⟩,⟨Z705,(R u101 Z1898 101),Z2684,Z3810⟩,⟨(R (R Z957 u20 20) u27 27),(R u121 Z2102 121),Z2909,Z3961⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4062 u27 27) u60 60),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u121 Z1280 121),Z2349,(R Z3263 u123 123)⟩,⟨⟨Z491,(R Z4166 u60 60),Z491,Z491⟩,(R u37 (R u1 Z1672 1) 37),(R Z2458 u64 64),Z3619⟩,⟨Z761,(R u101 Z1936 101),Z2765,Z3866⟩,⟨(R u21 Z1057 21),(R Z2166 u122 122),(R u121 Z2939 121),Z3980⟩⟩,⟨⟨⟨Z173,(R Z4097 u60 60),Z173,Z173⟩,(R (R Z1391 u92 92) u123 123),Z2372,Z3319⟩,⟨Z550,Z1756,(R u57 (R u51 Z2490 51) 57),Z3710⟩,⟨(R u32 (R u12 Z794 12) 32),(R u101 Z1995 101),Z2802,Z3897⟩,⟨(R u21 Z1086 21),(R Z2220 u123 123),(R (R (R Z3101 u92 92) u122 122) u123 123),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4028 u20 20),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1157 85),(R (R Z2275 u76 76) u100 100),(R Z3181 u64 64)⟩,⟨⟨(R Z352 u69 69),(R Z4130 u60 60),(R Z352 u69 69),(R Z352 u69 69)⟩,Z1536,Z2399,Z3436⟩,⟨(R Z644 u5 5),(R u36 Z1839 36),(R u51 Z2607 51),Z3763⟩,⟨Z920,Z2053,Z2875,Z3947⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4047 u26 26) u60 60),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1218,Z2333,(R Z3233 u64 64)⟩,⟨⟨(R u65 Z437 65),Z4154,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1597,Z2421,Z3522⟩,⟨Z717,(R u37 Z1906 37),(R (R Z2696 u100 100) u115 115),Z3823⟩,⟨Z979,Z2117,(R u57 Z2915 57),(R Z3965 u27 27)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4082,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1322,Z2356,Z3295⟩,⟨Z503,(R u101 (R u65 Z1703 65) 101),Z2464,Z3653⟩,⟨Z771,Z1958,Z2770,Z3875⟩,⟨(R u85 Z1062 85),Z2170,(R u121 Z2943 121),(R Z3984 u26 26)⟩⟩,⟨⟨⟨Z247,Z4101,Z247,Z247⟩,(R u21 Z1458 21),Z2377,Z3325⟩,⟨Z556,(R Z1762 u100 100),Z2562,Z3716⟩,⟨Z805,(R u101 Z2000 101),(R u51 Z2812 51),(R Z3902 u27 27)⟩,⟨(R u85 Z1107 85),Z2224,(R u57 Z3106 57),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4032 u20 20),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1168 85),(R u37 Z2296 37),Z3187⟩,⟨⟨Z369,Z4135,Z369,Z369⟩,Z1546,Z2406,Z3452⟩,⟨Z650,(R u37 (R Z1888 u5 5) 37),(R u51 Z2618 51),Z3778⟩,⟨Z924,(R u57 Z2067 57),(R Z2885 u64 64),Z3952⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4052 u27 27),(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1230 u96 96),Z2341,Z3240⟩,⟨⟨Z455,Z4158,Z455,Z455⟩,(R Z1603 u96 96),Z2427,Z3551⟩,⟨Z721,(R u37 Z1911 37),(R u37 (R u21 Z2719 21) 37),Z3829⟩,⟨Z1019,Z2141,(R u57 Z2920 57),Z3971⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4086,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1338 u92 92) u122 122),Z2362,Z3302⟩,⟨(R Z509 u76 76),(R u36 Z1724 36),Z2473,Z3661⟩,⟨Z776,(R u37 Z1969 37),Z2778,Z3879⟩,⟨(R u85 Z1068 85),Z2194,(R u57 Z2952 57),Z3992⟩⟩,⟨⟨⟨Z284,Z4116,Z284,Z284⟩,(R u85 Z1481 85),Z2383,Z3333⟩,⟨(R Z560 u76 76),(R u51 (R u36 Z1773 36) 51),Z2567,Z3722⟩,⟨(R (R Z826 u76 76) u96 96),(R u36 Z2017 36),(R u51 Z2824 51),Z3909⟩,⟨(R u85 Z1112 85),(R u12 Z2230 12),(R u57 Z3118 57),Z4013⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4018 u20 20) u27 27),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1132 21),(R u36 (R u12 Z2241 12) 36),(R u121 Z3144 121)⟩,⟨⟨(R Z298 u69 69),Z4122,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u32 Z1504 32),Z2389,Z3372⟩,⟨(R u12 Z576 12),Z1809,Z2586,Z3752⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z2029 36),Z2852,Z3917⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4039 u26 26),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1182,(R u101 Z2313 101),(R Z3205 u122 122)⟩,⟨⟨Z403,Z4140,Z403,Z403⟩,(R u32 Z1562 32),Z2413,Z3495⟩,⟨Z694,(R u101 Z1894 101),(R u51 (R u36 Z2650 36) 51),Z3787⟩,⟨Z932,(R u121 Z2093 121),Z2906,(R Z3958 u60 60)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4059 u27 27),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u121 Z1271 121),Z2346,(R Z3259 u123 123)⟩,⟨⟨(R u12 Z472 12),Z4163,(R u12 Z472 12),(R u12 Z472 12)⟩,(R u32 (R u28 Z1617 28) 32),Z2435,Z3615⟩,⟨Z749,(R u101 Z1933 101),(R u101 (R u85 Z2746 85) 101),Z3840⟩,⟨(R Z1039 u92 92),Z2156,(R u57 Z2926 57),Z3977⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4094,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,Z1384,Z2369,(R Z3316 u96 96)⟩,⟨(R u12 Z519 12),Z1732,Z2485,Z3670⟩,⟨(R u32 (R u12 Z789 12) 32),(R u101 Z1985 101),Z2796,Z3884⟩,⟨(R u21 Z1078 21),Z2209,Z3095,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4024 u20 20),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1144 21),Z2261,Z3178⟩,⟨⟨Z334,Z4127,Z334,Z334⟩,Z1520,Z2394,Z3430⟩,⟨Z621,(R u36 Z1825 36),(R Z2592 u122 122),Z3760⟩,⟨(R u85 (R u65 Z875 65) 85),Z2046,Z2862,(R Z3943 u20 20)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4044 u26 26),(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1205 u20 20),Z2329,(R Z3210 u122 122)⟩,⟨⟨(R u1 Z408 1),(R Z4145 u60 60),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1592,Z2417,Z3505⟩,⟨Z706,(R u101 Z1901 101),Z2686,Z3816⟩,⟨Z967,(R u121 Z2106 121),Z2910,Z3962⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4063 u27 27),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1282,Z2351,Z3291⟩,⟨⟨Z492,Z4167,Z492,Z492⟩,(R u37 (R u1 Z1677 1) 37),(R Z2460 u64 64),Z3620⟩,⟨Z762,(R u101 Z1937 101),Z2766,Z3868⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2167 u122 122),(R u121 Z2940 121),(R Z3981 u20 20)⟩⟩,⟨⟨⟨Z179,(R Z4098 u60 60),Z179,Z179⟩,(R (R Z1392 u92 92) u123 123),Z2373,Z3321⟩,⟨Z551,Z1758,(R Z2537 u115 115),Z3712⟩,⟨(R u12 Z795 12),(R u101 Z1996 101),Z2803,Z3899⟩,⟨(R u85 Z1103 85),(R Z2221 u123 123),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4029 u20 20),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1159 85),(R u37 Z2278 37),(R Z3182 u64 64)⟩,⟨⟨Z359,Z4131,Z359,Z359⟩,Z1543,Z2400,Z3439⟩,⟨Z645,(R u36 Z1842 36),(R u51 Z2615 51),Z3764⟩,⟨Z921,Z2057,(R Z2880 u64 64),Z3948⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4048 u26 26),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1220,Z2335,(R Z3234 u64 64)⟩,⟨⟨(R u65 Z441 65),Z4155,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1598,Z2424,Z3524⟩,⟨Z718,(R u37 Z1907 37),Z2700,Z3826⟩,⟨(R Z985 u115 115),Z2138,(R u57 Z2916 57),Z3967⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4083,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1331,Z2358,Z3296⟩,⟨Z504,(R u101 (R u65 Z1704 65) 101),Z2466,Z3654⟩,⟨Z772,(R u37 Z1959 37),Z2771,Z3876⟩,⟨(R u85 Z1064 85),Z2191,(R u121 Z2944 121),(R Z3985 u27 27)⟩⟩,⟨⟨⟨Z261,Z4102,Z261,Z261⟩,(R u21 Z1467 21),Z2379,Z3327⟩,⟨Z557,Z1765,Z2563,Z3718⟩,⟨Z807,Z2009,(R u51 Z2813 51),Z3905⟩,⟨(R u85 Z1108 85),(R u36 Z2225 36),(R u57 Z3111 57),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4033 u20 20),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1169 85),Z2299,Z3188⟩,⟨⟨Z391,Z4136,Z391,Z391⟩,(R Z1548 u96 96),Z2408,Z3458⟩,⟨Z651,(R u101 Z1889 101),(R u51 Z2619 51),Z3780⟩,⟨Z925,(R u57 Z2070 57),Z2886,Z3953⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4054 u27 27),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1235,Z2342,Z3241⟩,⟨⟨Z459,Z4159,Z459,Z459⟩,(R u32 (R u28 Z1607 28) 32),Z2428,Z3557⟩,⟨Z723,(R u37 Z1912 37),(R u37 (R u21 Z2720 21) 37),Z3830⟩,⟨Z1022,Z2142,(R u57 Z2921 57),Z3972⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4087,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1339 u122 122),Z2365,Z3304⟩,⟨Z512,(R u36 Z1726 36),Z2478,Z3663⟩,⟨Z777,(R u37 Z1970 37),Z2790,Z3880⟩,⟨(R u85 Z1069 85),Z2195,(R u57 Z2954 57),Z3995⟩⟩,⟨⟨⟨Z287,Z4118,Z287,Z287⟩,(R u85 Z1482 85),Z2385,Z3335⟩,⟨(R u12 Z566 12),(R u36 Z1774 36),Z2571,Z3724⟩,⟨Z830,(R u36 Z2022 36),Z2830,Z3910⟩,⟨Z1128,(R u36 (R u12 Z2232 12) 36),(R u121 Z3132 121),Z4014⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
