import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s2665516 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109962437656616) (lf 57349) (lf 57349)) (lf 15906349229) (lf 114912724066449) (lf 17249018089)) (node (node (lf 9887797121270329483268) (lf 117661166649416) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16711688375) (lf 16980385949) (lf 3375389)) (node (lf 153933104447496) (lf 175926223011888) (lf 9076870068535266394278) (lf 3318163)) (node (lf 99517413531813) (lf 8560226109437932765320) (lf 139104127590573) (lf 13087506460))) (node (node (node (lf 2483200005) (lf 123157382692916) (lf 2483200005) (lf 2483200005)) (lf 8781505959783715618958) (lf 1777861) (lf 1153060609606910140)) (node (node (lf 114909770817679) (lf 138552827412566) (lf 114909770817679) (lf 114909770817679)) (lf 16845889723) (lf 105784551419033653416149022) (lf 3506473)) (node (lf 1286173) (lf 11953940561512599404548) (lf 66527500738633) (lf 3244399)) (node (lf 127005338443943) (lf 5436448837) (lf 1080995317913600174) (lf 105563719991326))) (node (node (node (lf 2617434119) (lf 1491051) (lf 2617434119) (lf 2617434119)) (lf 132503030833297) (lf 9076798002144061571222) (lf 1157563658807279808)) (node (node (lf 14161207443) (lf 131956831289446) (lf 14161207443) (lf 14161207443)) (lf 103916399665309) (lf 15101272273) (lf 3408193)) (node (lf 6936696433977169445004) (lf 56629748359175) (lf 128108608430249) (lf 3187075)) (node (lf 11342766245) (lf 7449862223) (lf 9445818464107210014928) (lf 12080930868))) (node (node (node (lf 4899020805) (lf 13423370312) (lf 4899020805) (lf 4899020805)) (lf 12685058227) (lf 190221820583962) (lf 3547567)) (node (lf 1237015) (lf 4228243487) (lf 1044961022799544484) (lf 3490121)) (node (lf 1008911880453062800) (lf 1646665) (lf 1958123) (lf 13087408144)) (node (lf 1925307) (lf 62128917192783) (lf 1126035161941164210) (lf 15435874339)))) (node (node (node (node (lf 1335429) (lf 126455112319016) (lf 1335429) (lf 1335429)) (lf 7449485359) (lf 132505178546321) (lf 16980599003)) (node (node (lf 918828892453707908) (lf 13422649416) (lf 918828892453707908) (lf 918828892453707908)) (lf 16711590057) (lf 1135030266031079580) (lf 3359007)) (node (lf 18790645768) (lf 9445602264933595480224) (lf 9076870067985174806694) (lf 3473761)) (node (lf 125905424130181) (lf 12175328519692063703106) (lf 1957999) (lf 125354795368476))) (node (node (node (lf 10000343173) (lf 15772057652) (lf 10000343173) (lf 10000343173)) (lf 35737416605737) (lf 1761367) (lf 25636356158)) (node (node (lf 7674638247921714299016) (lf 15772418144) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1548349) (lf 123710025162911) (lf 3244331)) (node (lf 1279038238836817932) (lf 13490495621) (lf 66528037642281) (lf 3441009)) (node (lf 127005875364007) (lf 1679557) (lf 13577312605488510992464) (lf 117658348077086))) (node (node (node (lf 11208302727) (lf 16912924796) (lf 11208302727) (lf 11208302727)) (lf 7084346957107568115856) (lf 15101272279) (lf 3195139)) (node (node (lf 3556941843) (lf 16108052592) (lf 3556941843) (lf 3556941843)) (lf 103915996946589) (lf 9445746397715736690848) (lf 3522881)) (node (lf 8191210140627843104918) (lf 127007486189767) (lf 136904835899593) (lf 3506557)) (node (lf 15637815465) (lf 16040730831) (lf 9445818464106941382832) (lf 12886237248))) (node (node (node (lf 40134926016521) (lf 15301640259) (lf 40134926016521) (lf 40134926016521)) (lf 12685058197) (lf 16846151899) (lf 3522833)) (node (lf 5838725143) (lf 106115691372703) (lf 61029942616135) (lf 3244363)) (node (lf 1351843) (lf 12101532530700077023300) (lf 68727060930661) (lf 125353990062096)) (node (lf 4094042157) (lf 53331750363153) (lf 1024101) (lf 1925283)))) (node (node (node (node (lf 1597575) (lf 136350717116456) (lf 1597575) (lf 1597575)) (lf 11879702695) (lf 8855446076609906933904) (lf 2072701)) (node (node (lf 96217938927759) (lf 138551887888456) (lf 96217938927759) (lf 96217938927759)) (lf 136352328237224) (lf 53332690001999) (lf 3326245)) (node (lf 50029725442067) (lf 1614019) (lf 66528037642343) (lf 3391845)) (node (lf 6641602578041397330052) (lf 1925325) (lf 7449927727) (lf 131951865233436))) (node (node (node (lf 11074117765) (lf 12886392896) (lf 11074117765) (lf 11074117765)) (lf 62125695639569) (lf 188022327394326) (lf 141304224751809)) (node (node (lf 1204243) (lf 126459138850916) (lf 1204243) (lf 1204243)) (lf 35738221977645) (lf 1008928926708908190) (lf 3178801)) (node (lf 10805813403) (lf 125907840311429) (lf 136904835916005) (lf 3539313)) (node (lf 8486322021408760414342) (lf 15906480269) (lf 13577312604388730732592) (lf 10604077086))) (node (node (node (lf 11208417415) (lf 123158187999296) (lf 11208417415) (lf 11208417415)) (lf 12148170899) (lf 136904298930391) (lf 3260675)) (node (node (lf 10182836931262867980292) (lf 16913358972) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 9298023808194401632412) (lf 59930162274341) (lf 3293509)) (node (lf 106113677910173) (lf 127007083520135) (lf 136905372803241) (lf 3473791)) (node (lf 1433773) (lf 13893165199) (lf 2023635) (lf 13422362659))) (node (node (node (lf 110512261111943) (lf 1925187) (lf 110512261111943) (lf 110512261111943)) (lf 12282388631) (lf 15101288605) (lf 3277079)) (node (lf 118208171532435) (lf 864796144299327662) (lf 1612345848116068390) (lf 3178833)) (node (lf 1351717) (lf 114912455614661) (lf 68727060930605) (lf 138548129792016)) (node (lf 11879686309) (lf 123709085573321) (lf 16712130775) (lf 16644333688)))) (node (node (node (node (lf 872488965) (lf 12080144436) (lf 872488965) (lf 872488965)) (lf 16040452263) (lf 1728659) (lf 139105067180221)) (node (node (lf 927837191354310790) (lf 14362173526) (lf 927837191354310790) (lf 927837191354310790)) (lf 4228341787) (lf 6510338079) (lf 3375401)) (node (lf 120407194837147) (lf 1613893) (lf 66527500754985) (lf 3506535)) (node (lf 56627600613383) (lf 1794243) (lf 132507191861423) (lf 10940039198))) (node (node (node (lf 1105927) (lf 14362787926) (lf 1105927) (lf 1105927)) (lf 132504104607919) (lf 135804250415255) (lf 141303956250849)) (node (node (lf 10403094675) (lf 136354743648356) (lf 10403094675) (lf 10403094675)) (lf 68723839311917) (lf 193520556818512) (lf 3522869)) (node (lf 10805813389) (lf 47834058006599) (lf 132506789404873) (lf 3449251)) (node (lf 10920940892388331929636) (lf 7449747535) (lf 141303419347153) (lf 138549069316126))) (node (node (node (lf 2751537159) (lf 131954281152576) (lf 2751537159) (lf 2751537159)) (lf 6863008549520194945170) (lf 16711885001) (lf 3416479)) (node (lf 10537312389) (lf 35738356146207) (lf 128108474179749) (lf 3342663)) (node (lf 106113677893777) (lf 127008023044231) (lf 1925227) (lf 10939924496)) (node (lf 1433763) (lf 8781650092566125265038) (lf 2056371) (lf 15033172003))) (node (node (node (lf 110512261177481) (lf 16643981379) (lf 110512261177481) (lf 110512261177481)) (lf 12953510069) (lf 2072801) (lf 3473689)) (node (lf 118209782210711) (lf 35738356260913) (lf 128108608413863) (lf 3490135)) (node (lf 55528894308389) (lf 128107132035209) (lf 132507057823917) (lf 98966515908636)) (node (lf 12684992677) (lf 123709085573265) (lf 16577650871) (lf 12215189544))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 117659019165736) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906218125) (lf 132506252353741) (lf 17249018073)) (node (node (lf 86321394720901) (lf 123158724870216) (lf 86321394720901) (lf 86321394720901)) (lf 16711606441) (lf 2072781) (lf 3391773)) (node (lf 18790662164) (lf 12953559217) (lf 8781695141208057757862) (lf 3375457)) (node (lf 95119098552453) (lf 8560262138234951729288) (lf 130307497500845) (lf 109961632350236))) (node (node (node (lf 4630683653) (lf 125356405981236) (lf 4630683653) (lf 4630683653)) (lf 1450033) (lf 1777813) (lf 7449862207)) (node (node (lf 97317584773257) (lf 125359358771296) (lf 97317584773257) (lf 97317584773257)) (lf 12550824091) (lf 123710025195735) (lf 3522857)) (node (lf 33537051025429) (lf 13758963909) (lf 66527500738601) (lf 3285391)) (node (lf 127005875314855) (lf 7315529805) (lf 1076488969238724782) (lf 10603749406))) (node (node (node (lf 4764917767) (lf 1925302) (lf 4764917767) (lf 4764917767)) (lf 132504104607913) (lf 9076770979996205891734) (lf 1157561459784024256)) (node (node (lf 7748434236364146507923) (lf 136354877866086) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 139100906021045) (lf 15101272225) (lf 3440961)) (node (lf 10551960982613777399830) (lf 56630687883271) (lf 136905372803301) (lf 3219847)) (node (lf 11879653543) (lf 100949364644900102929432590) (lf 9445818464107210014896) (lf 1490979))) (node (node (node (lf 40134925950981) (lf 14362894422) (lf 40134925950981) (lf 40134925950981)) (lf 12148170917) (lf 1827035) (lf 3383707)) (node (lf 2080563219) (lf 106115691405495) (lf 1062975421309026468) (lf 3539273)) (node (lf 1335331) (lf 57729796874311) (lf 1925347) (lf 109960827043856)) (node (lf 1053944579064430754) (lf 53331750395977) (lf 1024121) (lf 15436374118)))) (node (node (node (node (lf 1597573) (lf 11275165736) (lf 1597573) (lf 1597573)) (lf 7449468967) (lf 132506252353681) (lf 16980598971)) (node (node (lf 1171471) (lf 15772221512) (lf 1171471) (lf 1171471)) (lf 16711688361) (lf 1826911) (lf 3522847)) (node (lf 1269787) (lf 1597507) (lf 1908841) (lf 3490145)) (node (lf 125906229502117) (lf 1695949) (lf 7584211047) (lf 126454307012636))) (node (node (node (lf 11074084997) (lf 131953475846196) (lf 11074084997) (lf 11074084997)) (lf 62126769446957) (lf 52232641372183) (lf 210014103650366)) (node (node (lf 7674638256168252850316) (lf 131956428636256) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35738222026805) (lf 123710025097375) (lf 3260715)) (node (lf 1279055281468424212) (lf 125907571875973) (lf 62129453998121) (lf 3457393)) (node (lf 127005875298439) (lf 15906480325) (lf 13577312605488510992432) (lf 123155906297886))) (node (node (node (lf 13355786375) (lf 13087801408) (lf 13355786375) (lf 13355786375)) (lf 8855301943827497320616) (lf 14564384969) (lf 3219847)) (node (node (lf 1946329093) (lf 16643981419) (lf 1946329093) (lf 1946329093)) (lf 139100905971885) (lf 15504023779) (lf 3547567)) (node (lf 8191210140627843072142) (lf 113812943986823) (lf 136904835899561) (lf 3359103)) (node (lf 8560081976655523119240) (lf 14027448463) (lf 9445818463007429755056) (lf 1597475))) (node (node (node (lf 4899282953) (lf 15302418532) (lf 4899282953) (lf 4899282953)) (lf 12148056213) (lf 14967070875) (lf 3227925)) (node (lf 5838659591) (lf 106115691307167) (lf 61029942616103) (lf 3293515)) (node (lf 1368227) (lf 12101532526851584983048) (lf 62129722662989) (lf 15771762704)) (node (lf 4094009381) (lf 62127843385361) (lf 1024053) (lf 16107044899)))) (node (node (node (node (lf 1335443) (lf 138549740404776) (lf 1335443) (lf 1335443)) (lf 11879702671) (lf 8855446076609772716176) (lf 208915598770236)) (node (node (lf 113810124972175) (lf 123159664394326) (lf 113810124972175) (lf 113810124972175)) (lf 136352328220840) (lf 6510338135) (lf 3211559)) (node (lf 10404369013426501148690) (lf 1630403) (lf 62129454243913) (lf 3359079)) (node (lf 8412490009117514285188) (lf 1695939) (lf 110620845065368920025317422) (lf 136349911810076))) (node (node (node (lf 11074183301) (lf 1491011) (lf 11074183301) (lf 11074183301)) (lf 62126769446929) (lf 1540282755446259734) (lf 141304224686305)) (node (node (lf 1543675923) (lf 15301697636) (lf 1543675923) (lf 1543675923)) (lf 35738221977629) (lf 1843297) (lf 3391797)) (node (lf 10537361557) (lf 15369543813) (lf 128108608659657) (lf 3252619)) (node (lf 1384489) (lf 1695823) (lf 132507192107241) (lf 15771877406))) (node (node (node (lf 13355901063) (lf 125357211287616) (lf 13355901063) (lf 13355901063)) (lf 12550856883) (lf 136903762043081) (lf 3293443)) (node (node (lf 99516339626131) (lf 136355548954736) (lf 99516339626131) (lf 99516339626131)) (lf 1564735) (lf 13134568226422339960868) (lf 3342661)) (node (lf 123705863954589) (lf 127008023109831) (lf 136904835670185) (lf 3506559)) (node (lf 1417379) (lf 16040845519) (lf 2023603) (lf 13423108168))) (node (node (node (lf 92918464454789) (lf 1597547) (lf 92918464454789) (lf 92918464454789)) (lf 12819292327) (lf 2072795) (lf 3375385)) (node (lf 118209782145171) (lf 864796144299327646) (lf 13208364209916567142438) (lf 3359063)) (node (lf 29140078370853) (lf 114912455614601) (lf 110016824868412175078228012) (lf 86871887822876)) (node (lf 12685025453) (lf 132505178595529) (lf 16712130743) (lf 16912449571)))) (node (node (node (node (lf 1409359877) (lf 13087703092) (lf 1409359877) (lf 1409359877)) (lf 12819226767) (lf 14698602707) (lf 17249050861)) (node (node (lf 1187857) (lf 15772336214) (lf 1187857) (lf 1187857)) (lf 12819341499) (lf 6376087639) (lf 3408169)) (node (lf 120409073901723) (lf 42336097181701) (lf 57731273269289) (lf 3539303)) (node (lf 10846892702916925472774) (lf 1925339) (lf 131407143362735) (lf 92369580261406))) (node (node (node (lf 1543577607) (lf 15033876576) (lf 1543577607) (lf 1543577607)) (lf 132503030849681) (lf 122609976631495) (lf 141303956250817)) (node (node (lf 12013707411) (lf 138553766936676) (lf 12013707411) (lf 12013707411)) (lf 68723839311901) (lf 193520556818512) (lf 3277117)) (node (lf 12684894365) (lf 56630151028807) (lf 132506789404841) (lf 3473785)) (node (lf 10920940888539839889416) (lf 6375989319) (lf 132507057660081) (lf 11274616867))) (node (node (node (lf 4899020807) (lf 136352327729216) (lf 4899020807) (lf 4899020807)) (lf 1482805) (lf 136904298930377) (lf 3449251)) (node (lf 12147990677) (lf 4362592303) (lf 130307497435301) (lf 3375433)) (node (lf 123705863938193) (lf 7896134315035445444742) (lf 893035) (lf 92368640737296)) (node (lf 1532079) (lf 1712209) (lf 1859795) (lf 15033720928))) (node (node (node (lf 756683911430455428) (lf 16644595832) (lf 756683911430455428) (lf 756683911430455428)) (lf 12282405033) (lf 1843357) (lf 3490073)) (node (lf 118209782145159) (lf 1441187619047702576) (lf 127008828350631) (lf 3539287)) (node (lf 55528088969221) (lf 128107668906121) (lf 139104396091597) (lf 12215091228)) (node (lf 11611185293) (lf 132505178595473) (lf 2039929) (lf 105564391079976))))) (node (node (node (node (node (lf 1106053) (lf 123156577386536) (lf 1106053) (lf 1106053)) (lf 3288719399) (lf 123709085556881) (lf 16712016089)) (node (node (lf 95118293082253) (lf 125357748158536) (lf 95118293082253) (lf 95118293082253)) (lf 12953493673) (lf 1679517) (lf 3440925)) (node (lf 153933104447496) (lf 17248559281) (lf 9076843046387410583718) (lf 3408225)) (node (lf 125905692598437) (lf 8560262142083443769480) (lf 9298240007368015970476) (lf 117658213859356))) (node (node (node (lf 4630814725) (lf 126455917625396) (lf 4630814725) (lf 4630814725)) (lf 35737416622121) (lf 1613973) (lf 25636487262)) (node (node (lf 6493974569610265067656) (lf 126458870415456) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16845856923) (lf 123710025195679) (lf 3162411)) (node (lf 33537050976269) (lf 125907840344261) (lf 57731139051561) (lf 3342703)) (node (lf 127004935774343) (lf 1712333) (lf 1974385) (lf 13087522846))) (node (node (node (lf 9597689991) (lf 16107618416) (lf 9597689991) (lf 9597689991)) (lf 132503030800529) (lf 9076798002144061472918) (lf 3162371)) (node (node (lf 1220629) (lf 138553901154406) (lf 1220629) (lf 1220629)) (lf 139101174472885) (lf 17248821457) (lf 3473729)) (node (lf 10551960982613777399822) (lf 98531217785703672605851654) (lf 132506789388489) (lf 3391869)) (node (lf 97318121808009) (lf 14027448519) (lf 8892402629997261095088) (lf 1491107))) (node (node (node (lf 2751602697) (lf 15033172035) (lf 2751602697) (lf 2751602697)) (lf 12148170901) (lf 2056411) (lf 3178765)) (node (lf 5838659603) (lf 106115691405471) (lf 1062977070777794724) (lf 3162443)) (node (lf 303139) (lf 57729259986953) (lf 2056427) (lf 117657408552976)) (node (lf 1417261) (lf 62128917192781) (lf 991333) (lf 1925155)))) (node (node (node (node (lf 1204359) (lf 15771959336) (lf 1204359) (lf 1204359)) (lf 7449600047) (lf 8265082710607389065360) (lf 16846119099)) (node (node (lf 9961593105863934074886) (lf 131954818023496) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 105565331554472) (lf 53332690034775) (lf 3178789)) (node (lf 17044376608787) (lf 565315) (lf 62129454243941) (lf 3514795)) (node (lf 125905692565637) (lf 1679555) (lf 7584211023) (lf 10469859356))) (node (node (node (lf 13221568645) (lf 136351522422836) (lf 13221568645) (lf 13221568645)) (lf 35737416572945) (lf 188022797295686) (lf 141304224751857)) (node (node (lf 7674638256168252850312) (lf 136354475212896) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35738222026781) (lf 122610245099679) (lf 3309867)) (node (lf 1279055281468375052) (lf 15369609413) (lf 66527500509225) (lf 3482023)) (node (lf 6715398561535624495238) (lf 1941709) (lf 13577312605488510795824) (lf 125354929586206))) (node (node (node (lf 11208351879) (lf 109964048269376) (lf 11208351879) (lf 11208351879)) (lf 12282405043) (lf 16711885015) (lf 3227907)) (node (node (lf 3557007381) (lf 16644923512) (lf 3557007381) (lf 3557007381)) (lf 139100905971869) (lf 8634112179769926238370) (lf 3178821)) (node (lf 8191210140077751713934) (lf 127008023060679) (lf 128108474212521) (lf 3383707)) (node (lf 385069) (lf 14966972615) (lf 2056439) (lf 1335363))) (node (node (node (lf 92918464454791) (lf 15435874371) (lf 92918464454791) (lf 92918464454791)) (lf 846776247694688404) (lf 16846119067) (lf 3277077)) (node (lf 10256777031044682629126) (lf 105015911309471) (lf 1612349146718330950) (lf 3342667)) (node (lf 1466531) (lf 12101532530700077023240) (lf 62129722662957) (lf 131951059927056)) (node (lf 7315365933) (lf 62128917192721) (lf 827445) (lf 16107462768)))) (node (node (node (node (lf 1597587) (lf 12215287860) (lf 1597587) (lf 1597587)) (lf 16040468655) (lf 1761491) (lf 17249050875)) (node (node (lf 113810124955783) (lf 125358687682646) (lf 113810124955783) (lf 113810124955783)) (lf 4228358203) (lf 53332690001951) (lf 3227943)) (node (lf 87421711769747) (lf 1728707) (lf 62129454243881) (lf 3424615)) (node (lf 1368103) (lf 1794255) (lf 132507192058063) (lf 138548935098396))) (node (node (node (lf 13221798021) (lf 1597622) (lf 13221798021) (lf 13221798021)) (lf 91882494582086001678942224) (lf 135804250415303) (lf 141304224686273)) (node (node (lf 1812127763) (lf 15772450916) (lf 1812127763) (lf 1812127763)) (lf 68723839311925) (lf 193520556818512) (lf 3424565)) (node (lf 12684861595) (lf 8412634141899923931268) (lf 128108608659625) (lf 3375481)) (node (lf 57727112224777) (lf 5436465223) (lf 141303419363565) (lf 131951999451166))) (node (node (node (lf 13356032135) (lf 126456722931776) (lf 13356032135) (lf 13356032135)) (lf 12282388627) (lf 15101272265) (lf 3326211)) (node (node (lf 10537312403) (lf 138554572243056) (lf 10537312403) (lf 10537312403)) (lf 35738356244511) (lf 130307497681061) (lf 3227975)) (node (lf 106113677910161) (lf 118211393151111) (lf 8855486620552901755048) (lf 3539327)) (node (lf 1532077) (lf 14966972559) (lf 2056419) (lf 14362001443))) (node (node (node (lf 110510650499205) (lf 16107044931) (lf 110510650499205) (lf 110510650499205)) (lf 12282290327) (lf 1794205) (lf 3408153)) (node (lf 100615985488007) (lf 864796144299262110) (lf 131407277777095) (lf 3424599)) (node (lf 55528357437477) (lf 128106595147913) (lf 139104396091621) (lf 10940022812)) (node (lf 11879686285) (lf 114912858284177) (lf 16577781975) (lf 16912769148)))) (node (node (node (node (lf 2483101701) (lf 109963242962996) (lf 2483101701) (lf 2483101701)) (lf 16040583343) (lf 14430134419) (lf 17249050813)) (node (node (lf 10035389090457605750792) (lf 131955757547606) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 12685107355) (lf 6376054863) (lf 3424553)) (node (lf 981886983952629915) (lf 55530236715013) (lf 66528037642341) (lf 3309933)) (node (lf 10847144907794593103878) (lf 1053962173398220994) (lf 1080995317913796814) (lf 98966650126366))) (node (node (node (lf 2617319431) (lf 15302312036) (lf 2617319431) (lf 2617319431)) (lf 97318390276241) (lf 9076798002144061571270) (lf 141303956119745)) (node (node (lf 10403111059) (lf 15435915366) (lf 10403111059) (lf 10403111059)) (lf 95509714816837451367415836) (lf 23623114832) (lf 3350935)) (node (lf 10537312397) (lf 56630687899719) (lf 136904835915977) (lf 3506553)) (node (lf 10920940892388331929608) (lf 7449731143) (lf 141303419314385) (lf 11275624488))) (node (node (node (lf 40134925950983) (lf 138551351017536) (lf 40134925950983) (lf 40134925950983)) (lf 33538661720085) (lf 1117015867454570696) (lf 3482023)) (node (lf 12147925125) (lf 4362592287) (lf 1062977070778040516) (lf 3424585)) (node (lf 123708011454621) (lf 8486430125394151096454) (lf 909419) (lf 98965710602256)) (node (lf 1925295) (lf 53331750412361) (lf 1859763) (lf 15301640227))) (node (node (node (lf 900812293645844612) (lf 16912449603) (lf 900812293645844612) (lf 900812293645844612)) (lf 16711606453) (lf 16980385997) (lf 3522841)) (node (lf 819742003734659206) (lf 175926223028284) (lf 131407143297191) (lf 3359067)) (node (lf 55528894341157) (lf 8560262142083443769540) (lf 139104396091565) (lf 105563585773596)) (node (lf 15906218149) (lf 123709085556937) (lf 25233924200) (lf 11274838056))))) (node (node (node (node (node (lf 1204357) (lf 125355600674856) (lf 1204357) (lf 1204357)) (lf 4228259887) (lf 132506252353737) (lf 1153058410315186392)) (node (node (lf 918828892453732493) (lf 126457259802696) (lf 918828892453732493) (lf 918828892453732493)) (lf 16711688373) (lf 2072733) (lf 3522845)) (node (lf 18790662152) (lf 17248559265) (lf 9076870068535266164902) (lf 3440993)) (node (lf 125906229469349) (lf 8560262142083443753096) (lf 9298226494919463764140) (lf 123155772080156))) (node (node (node (lf 9463472261) (lf 12080472116) (lf 9463472261) (lf 9463472261)) (lf 62126769446959) (lf 118761350267028) (lf 25636487230)) (node (node (lf 7674566190327676371080) (lf 15033262176) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 9224227824150620029082) (lf 123710025162959) (lf 3195179)) (node (lf 10478020865789331144716) (lf 15369576645) (lf 66528037642313) (lf 3375473)) (node (lf 100617059360903) (lf 15906513101) (lf 62129856946257) (lf 109961766567966))) (node (node (node (lf 10134560903) (lf 16644489336) (lf 10134560903) (lf 10134560903)) (lf 132504104607889) (lf 9076798001593970114710) (lf 3187075)) (node (node (lf 1946329107) (lf 16107044971) (lf 1946329107) (lf 1946329107)) (lf 139101174472877) (lf 17248821409) (lf 3506497)) (node (lf 8191075032088930599054) (lf 118211393167559) (lf 132506789388457) (lf 3416479)) (node (lf 11342749833) (lf 14966989007) (lf 9445818464107209818288) (lf 12885426211))) (node (node (node (lf 4899086345) (lf 15033983072) (lf 4899086345) (lf 4899086345)) (lf 12685058213) (lf 1794203) (lf 3211535)) (node (lf 2080563207) (lf 106115691372719) (lf 1892455) (lf 3195211)) (node (lf 319523) (lf 57729796874249) (lf 1941613) (lf 123154966773776)) (node (lf 3288703013) (lf 62128917192777) (lf 991285) (lf 1335403)))) (node (node (node (node (lf 1335431) (lf 131952670539816) (lf 1335431) (lf 1335431)) (lf 7449468943) (lf 8855446076609906966672) (lf 1135045110511911098)) (node (node (lf 87420906365063) (lf 136352864600136) (lf 87420906365063) (lf 87420906365063)) (lf 136351657132200) (lf 6510338139) (lf 3309861)) (node (lf 32437673631771) (lf 581699) (lf 66527500755045) (lf 3539297)) (node (lf 125906229436549) (lf 1794253) (lf 7584210991) (lf 15771861020))) (node (node (node (lf 10000375941) (lf 138550545711156) (lf 10000375941) (lf 10000375941)) (lf 62126769446953) (lf 188022797295638) (lf 141304224751841)) (node (node (lf 7674638256168252833928) (lf 138553498501216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 68723839311931) (lf 122609976598687) (lf 3326251)) (node (lf 88521223397525) (lf 13758931077) (lf 132506789404901) (lf 3506545)) (node (lf 8486285992611741450374) (lf 1679501) (lf 13577312605488242360368) (lf 126454441230366))) (node (node (node (lf 13355835527) (lf 117660629778496) (lf 13355835527) (lf 13355835527)) (lf 12550840499) (lf 123709622509769) (lf 3252619)) (node (node (lf 3556941829) (lf 16912449643) (lf 3556941829) (lf 3556941829)) (lf 7084401006900703232156) (lf 1876069) (lf 3227973)) (node (lf 88521357631633) (lf 118210990497927) (lf 136905372803273) (lf 3441023)) (node (lf 10994736881380318609442) (lf 16040714439) (lf 2023651) (lf 1597603))) (node (node (node (lf 110510650499207) (lf 15436636262) (lf 110510650499207) (lf 110510650499207)) (lf 12282388647) (lf 1843419) (lf 3211543)) (node (lf 100615985488019) (lf 105015642808479) (lf 1612349146718330918) (lf 3359055)) (node (lf 1859747) (lf 12101532530700077006856) (lf 68727060930637) (lf 136349106503696)) (node (lf 7315234829) (lf 101553901350691461298487312) (lf 16712130791) (lf 16643981347)))) (node (node (node (node (lf 873787397950718084) (lf 105565196386356) (lf 873787397950718084) (lf 873787397950718084)) (lf 11745419407) (lf 1794259) (lf 16980599021)) (node (node (lf 927837190414786694) (lf 126458199326806) (lf 927837190414786694) (lf 927837190414786694)) (lf 4094124059) (lf 6510338127) (lf 3309863)) (node (lf 102815008792731) (lf 1859779) (lf 66527500755017) (lf 3457383)) (node (lf 56628003282983) (lf 1925327) (lf 132507192058031) (lf 10603487262))) (node (node (node (lf 7231862348606289805445) (lf 13423263816) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 132503030849705) (lf 119311441649815) (lf 141304224555201)) (node (node (lf 10134659219) (lf 131956697071716) (lf 10134659219) (lf 10134659219)) (lf 35738221912093) (lf 23623114846) (lf 3506485)) (node (lf 10805813397) (lf 1630279) (lf 136905372803303) (lf 3424633)) (node (lf 10920688686960707141640) (lf 6376005711) (lf 132507057856689) (lf 136350046027806))) (node (node (node (lf 1122313) (lf 15772155968) (lf 1122313) (lf 1122313)) (lf 12550824083) (lf 16711950553) (lf 3350935)) (node (node (lf 12147925139) (lf 138555109113976) (lf 12147925139) (lf 12147925139)) (lf 4362592315) (lf 130307766132901) (lf 3293511)) (node (lf 123705863954577) (lf 127007486173319) (lf 9150666052579047833768) (lf 9663963152)) (node (lf 1925293) (lf 16040714383) (lf 2056403) (lf 14362632278))) (node (node (node (lf 110512261111941) (lf 16107724912) (lf 110512261111941) (lf 110512261111941)) (lf 9076653868811560468630) (lf 1843405) (lf 3424537)) (node (lf 118208171532423) (lf 1581121) (lf 131407277777063) (lf 3473751)) (node (lf 29139809902597) (lf 119311039013001) (lf 132507057823949) (lf 92369446043676)) (node (lf 15906250925) (lf 132506252353743) (lf 16577781943) (lf 98967321215016)))) (node (node (node (node (lf 4630585349) (lf 117659824472116) (lf 4630585349) (lf 4630585349)) (lf 16040452239) (lf 1777875) (lf 16980484285)) (node (node (lf 10035389090457605734408) (lf 136353804124246) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 16845873339) (lf 6376054815) (lf 3457321)) (node (lf 981886983818403986) (lf 11953832472922519257092) (lf 62129454227497) (lf 3342701)) (node (lf 96218610196615) (lf 1679437) (lf 1080995317913796782) (lf 12215107614))) (node (node (node (lf 4764803079) (lf 15436529766) (lf 4764803079) (lf 4764803079)) (lf 132504104607917) (lf 8191327264458147414166) (lf 1157563659344150720)) (node (node (lf 12013723795) (lf 15772467302) (lf 12013723795) (lf 12013723795)) (lf 139101174472891) (lf 17248821471) (lf 3375425)) (node (lf 12684861581) (lf 47833655336967) (lf 136904835915945) (lf 3539321)) (node (lf 10920940892388331913224) (lf 5302181903) (lf 141303419314353) (lf 12080021539))) (node (node (node (lf 2751537157) (lf 13422362691) (lf 2751537157) (lf 2751537157)) (lf 1387141674136010772) (lf 1794139) (lf 3514795)) (node (lf 810733704834072708) (lf 4228341791) (lf 1062977070778040484) (lf 3457353)) (node (lf 1008911880453079196) (lf 8486466157489704943750) (lf 1941739) (lf 12214992912)) (node (lf 1532067) (lf 62127843434569) (lf 1728691) (lf 15302156388))) (node (node (node (lf 1155085) (lf 16913031292) (lf 1155085) (lf 1155085)) (lf 12953510057) (lf 15101173917) (lf 3326235)) (node (lf 1543675913) (lf 175926223028272) (lf 9076870068535266394310) (lf 3211615)) (node (lf 88255274414894044026257412) (lf 7969930299079227113608) (lf 139104127590605) (lf 10469531676)) (node (lf 12684992653) (lf 132505178579145) (lf 16712130793) (lf 13087604776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x211246cc33d0859 0x1c1a46dc83f0a22 0x237e33b88dd8e72 0x1d1c38848e1896e) (w 0x198c37984328e23 0x1254471c1070ce6 0x239e3a686f291cb 0x1d1c3a248e98db6)) (q (w 0x23b62c5862691d7 0x23be21788e70ce5 0x12941ce48f1820e 0x17d41ae48f38956) (w 0x1d2a47ac43f0882 0x71c13648f78e9a 0x10fc2e8844491f3 0x11162538347087f))) (q (q (w 0x23ee06e8329084d 0x23f6331874b0c55 0x20ac41785751045 0x18c4317885091ff) (w 0x22bc31e885c9203 0xbac0f1463d9202 0x116440e42e585ca 0x116442642eb905a)) (q (w 0x1d1c341490390b6 0x1cd2483c705120b 0x1b02484c74b0e9a 0x1d0c373490b8e8e) (w 0x24363a687028dcf 0x244625d890f8e96 0x244e331874b0c51 0x1ce435a49158d7e)))) (q (q (q (w 0x245e28885ae8d6b 0x1bde38b872d0ded 0xc9c38bc57509b9 0x243648686f29233) (w 0x23f4381491b885a 0x2476386870a91fb 0x248625d891f8d8e 0x110a491c90b0d65)) (q (w 0x197c3a94925869a 0x249e48886288ea7 0x78a494c9210601 0x5a40c08187116a) (w 0x24ae3a686be8303 0x1d2c33186bf05fd 0xbfa497c627125b 0x1d34393493185a6))) (q (q (w 0x188249ac7131267 0x246c25d49378bb2 0x1ab438086ea9273 0x5a49dc1cf0712) (w 0xefc216493d81ae 0x73c32b86ae927f 0x250624984ba8d5f 0xe724a1c58b0c55)) (q (w 0x1aca4a2c475090a 0x21ec00b49478e8e 0xd3c221487b8fe2 0x24ae495874a9293) (w 0x18a24a5c92d0c55 0x248c180494d925a 0x253e2ef84429247 0x1b0c39bc7390e6d))))) (q (q (q (q (w 0x254e3a6871292a3 0x1d2a356c6ad039d 0xea41ce49339266 0x1624315495588c6) (w 0x256649688ec92af 0x1c0c33186f3085d 0x1e643d2801692b7 0xd4c1a488808f4b)) (q (w 0x257e13a883692bb 0x23d24b0c5ed1109 0x24f24afc41512be 0x17a4442493d81ba) (w 0xeb41d4889109ba 0x222c231839d0906 0x8bc491825e92c7 0x258c4af492382f2))) (q (q (w 0x13e402a831306b6 0xeb41ce495f89f6 0x6440198427082e 0x137427081c103fa) (w 0x207c2f68895064e 0x9b24b1c89b02d6 0xe9416883870056 0xe7400b83230906)) (q (w 0x25962ef84170832 0xe7412884650bc1 0x109c1948323002e 0x76c4b2c93d12ca) (w 0xa2413e81ad03a2 0x5ac0908963050e 0x1e124b1c5ef1136 0x19024b1c963128a)))) (q (q (q (w 0x109a4b3c5870b8a 0x161c2e2495592aa 0xccc197896692d3 0x3c400b80dd084e) (w 0x1d12197c4150626 0x1d1c34d47459216 0x1ce4361490b8d66 0x18542f049678d3a)) (q (w 0x25b619384e092d7 0x25924b7c60d0bc1 0x6b40e881db128a 0x25c6249842c92cb) (w 0x25924b9c6630de6 0x5ac143828904fa 0xc4c4a2496588b2 0x1bd639c86f492eb))) (q (q (w 0x25e621689778e9e 0x10b24bdc2dd05fd 0x1b72379c6630de6 0x25fe383897d8e72) (w 0x260e25d898186da 0xc35487330c99 0x13840fe8584930b 0xb2c0f1498789ba)) (q (w 0x262e39c869c9313 0xb0c4c4498d8e52 0x263e19989869313 0x17824c8c57f09b9) (w 0x52a12bc2570c16 0x243c3144993829e 0xb7424c8926932b 0x195632b8654924f)))))) (q (q (q (q (q (w 0x178232bc2510185 0x18242f0499784a6 0x12dc48f82fc9333 0x246e48d84b69337) (w 0x17024cec3e70979 0x12da4cfc5c903ee 0x1134303490d921a 0x8440e181ac9343)) (q (w 0x269629589829347 0x269e19b83e700d6 0x1fe44d38459106d 0x21124d4c493134f) (w 0x11641ad83c50b92 0x8444d389ab8626 0x124c02a816b035a 0x26b61f38938934f))) (q (q (w 0x78a472c0e911c9 0x53c08b876d133e 0x26c638184b6935f 0x124c4d9c3371235) (w 0x26de38686e0936b 0x6f41b689b98d42 0x26ee117852b07ce 0x42433ec6610cf9)) (q (w 0x26fe1f684ba937b 0xa4e0c3db0979 0x422326c64f0c9a 0x1ac4dd464f91c2) (w 0x201c42988b71387 0x271e08b8148938b 0x25ba4e4c065020d 0x1abc392496f8836)))) (q (q (q (w 0x273607081029397 0x1a7625e88dd0d39 0x78a351c6610d45 0x14ac1b648dd8342) (w 0x274603589cf87ce 0x73a330c6610d71 0x25fc25e46b9930a 0x1a7634e81b6930b)) (q (w 0x26ec3b6822d07d2 0xfb434e49d380d6 0x22343b1822f00ca 0x1aa40e7469d93a6) (w 0x274e035836a8d53 0xe224eac525116d 0xb040f146e98dd2 0x1cb439549d78592))) (q (q (w 0x265a4ecc7090e57 0x70c0f181ad0c16 0x5ac2e4899f0422 0x95e20e8256933f) (w 0x1d1e35987470ce9 0x273c37186a30375 0x1fec42c806b0a56 0xac03e49db909a)) (q (w 0x1b7e39686de93bb 0x1c1c4ce49df8cf2 0x4224f0c6770cb6 0x278408449e393be) (w 0x1ac033875a93c3 0x1ac4f189ce93cb 0x278e46f84bc939f 0x160426f49e78212))))) (q (q (q (q (w 0x27ae13e883693d3 0x191632386450005 0x1a7a4f6c28110b9 0x27be33c872d8e5a) (w 0x1be637c87530c49 0x5c40bc84e11175 0x27c624584b68ea7 0x19da4f9c1190739)) (q (w 0x27de36189f58e72 0x124c48d49f98206 0x268a4fdc81f1237 0xa0441c49a382d6) (w 0x213a4ffc84f13fb 0xd6a500c44d134e 0x28161898a0388b2 0x172440189c31139))) (q (q (w 0xcdc1e2835312ba 0x281c4d08a04940f 0x181c27e8055032a 0x269a504c4f90bde) (w 0x280450489a78852 0x13f410881a10352 0x282627c85ef0c0e 0x272a505c41f0bc1)) (q (w 0x18a4106859305ae 0x26bc3c849cb8c4a 0x42425d80cd07d2 0x1d2c33186730e06) (w 0x182c0f181e51396 0x1ed40a5814d1416 0x203c249806b11ca 0x223446387eb1056)))) (q (q (q (w 0xf441e283cd0b92 0x11641ad83970766 0x13ec27383370626 0x9d413e84290c0e) (w 0x28240d6827304de 0x13f427c805502d6 0x264c3c141e58bde 0xc0416e82b30f4e)) (q (w 0x20043b1822f05fe 0x280c1e88349079a 0x12ec1f383ed05d6 0xc4c2fd86bf0e06) (w 0x9cc13a827d0c0e 0x17bc02a816b035a 0x184084466389f2 0x124c37986628e97))) (q (q (w 0x794331c429066e 0xf9c4d241e59412 0xd6c1e285c910b2 0x1fec22c806b0926) (w 0xc4c2fd81e51206 0x1542148607066e 0x7962f784fd09f2 0x214c22c817913b5)) (q (w 0x27a433187fb102e 0xcdc2d2824b03e2 0x9f430384fb032a 0x1540b58a09035a) (w 0x198e0f285ef09f2 0x7c44f485ed1389 0x2396125888d1056 0x239420fc41f133d))))))) (q (q (q (q (q (q (w 0xd6c1cb83c5032a 0x15421483370626 0x9f430384fb08b2 0x1540b58a09035a) (w 0x7942f784fd09f2 0xf141ad41e58cc6 0x198e18985c908b2 0x239630384291355)) (q (w 0xcdc24989ad106d 0x68c0e188e508b2 0x181c27e805503ca 0x20e20f2c4f90bde) (w 0x181c0f28993889a 0x267e27c85ef0346 0x2272331c6631139 0x22041e289c3083e))) (q (q (w 0x213c4018a051136 0x79422c899f089a 0x13f402a8195066e 0x13e42f7860709f6) (w 0x181c472866283cb 0x107c4d48838883f 0xa044d18607089a 0x1542f781e50516)) (q (w 0x20e20f2c4fd09f2 0x7841ce441f8926 0x2fc239825984b2 0x198e213896b0752) (w 0x120c23982590bc1 0x110433180b70c2a 0xc4c1a9844d082a 0x96627d816b0bde)))) (q (q (q (w 0x220220fc48b083e 0x200c4e1895d12c6 0xc4c427889b113a 0x13e402a8195066e) (w 0x105447a461589f6 0x9d430a834d06a6 0x198e0d180550626 0x227440189c31101)) (q (w 0x113422c88e5909e 0x124c20f81a30cc6 0x18c40ca83370916 0x180c0f2441f8c5a) (w 0x239421d896a92bb 0x65419b89b30cc6 0x107c316863109f6 0x257413781a303ca))) (q (q (w 0x26d430a443b8bde 0x68c4ae843b069a 0x10ee0f2862d0c62 0x205430ac5ed1079) (w 0x13ec27c896d0cc7 0x3b405a812692bb 0xe7c332866f0102 0x1a9c1ce86470c96)) (q (w 0x1e7c0e784ad0d4a 0xb7416b82db0456 0xc0400e803b00ce 0x97c081810905fa) (w 0x1a0c35986770d8e 0x1c2c32c865b0cbe 0xf9c25d87050e0e 0xd4c12c82b3019a))))) (q (q (q (q (w 0x210c40a8837108a 0xc4c41c87c31082 0x76316841f0ef6 0x20c2040c5ed10a5) (w 0x25742438631003a 0x26b4422401d8382 0x7044ae801d106e 0x107c3168337051a)) (q (w 0x760f286310876 0x259212cc7410d19 0x1542f783130692 0xe7220fc4fb09f2) (w 0x105421383a908e6 0x10ee189835b089a 0xcdc0d9891b11c9 0x107c21d8353032a))) (q (q (w 0x15449e862d0c62 0x79400e831302d6 0x192e13e81ac8c8f 0x5ac0d9864703ba) (w 0x24e2323c01d00aa 0xf9c1a988e50926 0x203c20f88010876 0x24f40ca8337101a)) (q (w 0xa24189816b00aa 0x18c4316801d0c8e 0x9f43fc401d83ca 0x183a21dc28903cb) (w 0xc4c1ad8395003a 0xccc270464780aa 0x23944d386068ccb 0x19942c385c50c82)))) (q (q (q (w 0x191c2f08419002e 0xcdc143826104ce 0x13f427c81950bde 0x74144816b09f6) (w 0x8440ed81d10966 0xd6c1e2838b0352 0x1540ee841f0626 0x251414382d08c8f)) (q (w 0x74189864706a6 0x191e0ee81db03a2 0x3f425e83db065d 0x178432d82510e0e) (w 0xe7408384650cee 0xa1c03583a901c2 0x25544af84270882 0xd4c4d0844d082a))) (q (q (w 0x13f427c84b30bde 0x15449e801d09f6 0x74421d831302d6 0x77420f81a90422) (w 0x28044d38a06865f 0x13f427c81950c06 0x180e02a831306b6 0x196e320818f12d1)) (q (w 0x5c320866512d1 0x2a2337c26304a2 0x276c34e80ad0272 0x106421384db0b8a) (w 0x277432d80170326 0x181c337826d02e2 0x17bc19b84890c06 0x13ec27e84f9032a)))))) (q (q (q (q (q (w 0x74144816b127a 0x85c0e8843b0966 0xe2c32381a90422 0xcbc1ad83c5072a) (w 0x1540ee841f0626 0x27dc0834139850e 0x107e0358106865f 0x5ac14481390c95)) (q (w 0x124c25b413980aa 0x136e32f870b0877 0x180e100829f05a1 0x6ea323c0cf0211) (w 0x2122325c1790a4a 0x197e00e865b8bd6 0x41a337c0850155 0x904055467793be))) (q (q (w 0x1a76174814a8d07 0x197c00e85eb13d9 0x744da88a08d4f 0x24f62f688ba91cb) (w 0x192c3a9832d1175 0x1974359869f04be 0x19d433c839d0cb2 0x3342f0810908ca)) (q (w 0x1ac3ca826f0566 0xd4c20a889112ea 0x234440988e5069a 0x13e40ca85ef0626) (w 0x197c0d1801d09f6 0x19662f584fb8d4e 0x4c60a681310295 0xb7432ec4990c51)))) (q (q (q (w 0x1a9e24988028d3f 0x1ace20c82550bc1 0x1d4e06a81150185 0x27ea472c41904aa) (w 0xd4c09c83370cb2 0x3144de870e928b 0x122c4aa895d896e 0x9d43fb88f500d6)) (q (w 0xd6c22684150506 0x205441480550626 0xd6c226895f0cb2 0x1544a281390626) (w 0x23d6381843a8cb3 0x197e09c865f1029 0x10242e285670c25 0x8b4117875d1056))) (q (q (w 0x1b1c3a483010446 0x124c25b870b0e1a 0x205c4ba87790576 0x13f440f88290fee) (w 0xa0c1a689450272 0x13e432c865f0502 0x13ec41746598bd6 0x7600e81390cb2)) (q (w 0x1a6209cc91f0979 0x2e40a344fb8e9a 0x197e20a84408cb3 0xa8e15282a30bc1) (w 0xa961c486e70dfd 0x10c2373c217012d 0x8b418046ff81c2 0x189449985aa8e17))))) (q (q (q (q (w 0x5241e889f2928b 0x23ce18988f30296 0x255627083ab09bd 0xc024afc9b906d5) (w 0x1054213496393f2 0x25a615d830092cb 0x25ae24f82dd0c51 0x14ac0de89ef0211)) (q (w 0x1ac0de497580d6 0x18924d1c52b133f 0x24cc2d749a58b16 0x1ce43a749a78c4a) (w 0x7440ea82f49353 0x14c4265850485eb 0x129c21e49ab8bde 0x5fc12c86a4935b))) (q (q (w 0x10742214259839e 0x26ce2fc80f3135f 0x1d8a4dcc0f310f5 0x1c623b1c06b00ca) (w 0x1682370c6e10e1a 0x24d42764719879e 0x132c28049358b56 0x270e39c8728937b)) (q (w 0x13b24e2c7270b5d 0x162c2d549db8b16 0x222c2a788c893bf 0x26a64d4871493e7) (w 0x1c4a4fcc3f70991 0x270c36e44fb89f6 0x1c4e19b84f08dbb 0x197a4e1c977085d)))) (q (q (q (w 0x1464443465f8892 0x15d431049fb8a5a 0x280e31088d09403 0x13ba502c5650abe) (w 0x12c2824a078b16 0x282e2fa85089413 0x141232ac6550005 0x2836265852f0bea)) (q (w 0x283e2948523116d 0xb42508c0910295 0x1b741b64a1383b6 0x28561f5858b0b5e) (w 0x25aa364c6cb0d91 0xf624e1c49f1386 0x1ce438a4a178126 0x15dc19284dc8e2b))) (q (q (w 0xb1c15f81e28e73 0x286626584fe857f 0x1dea345c6cb0d15 0x1e0a50dc8490576) (w 0x24b250ec8910576 0x2232496c96b05ba 0x18a250fc52d0a52 0x7ec0c94a21893e)) (q (w 0x1343734a238062 0x288e0b48a228dcf 0x183a0d8c16b0361 0x15842d1460f8aca) (w 0x16762b0859c8b47 0x167a1afc31306bd 0xc4c1ae459f8ac2 0x133618b84cc86bb)))))))) (q (q (q (q (q (q (q (w 0xcd21adc31306b5 0x113c22243358622 0x6b60b581ac888b 0x16820d7c16b035d) (w 0x157c2c245a18ac2 0x161e2af85868b0b 0x6420c9c1690325 0x17c44d0419182d2)) (q (w 0x180e30c86029343 0x15ca30cc5610e31 0x59c0cd45738ab6 0x6760b3819c8337) (w 0xd12190c30d0641 0xc3418f4345861e 0x164e2ae8592863f 0x23ca0bfc16502fd))) (q (q (w 0x127449f471982a6 0x24fe2898a1491e7 0xa329c6530005 0x194400146498c92) (w 0x194635281ce8007 0xe220e7c6ab039d 0x1bac1c446a58dca 0xe2637683888d57)) (q (w 0x11821e1c6ef0785 0x1d3434444618dfa 0xf0e3a683c28d13 0x19ea230c74d08c1) (w 0x1b2c343467b8e1a 0x19a636586688d0f 0x1a92328c7410ca1 0x1d0c32446a58e82)))) (q (q (q (w 0x19ae399866a8c93 0x1b3a34ac7330d29 0x1ccc36a46cb8e66 0xe39180028d9f) (w 0x1b420e7c723039d 0x1c0436b46d18e02 0x194e38086528dab 0x1a42355c7010d55)) (q (w 0x1af433f46918d7a 0xe4e1c980168cff 0x5a18ac315002d 0x1f2c00b43118622) (w 0x1b5e43980168d7b 0x5a185c30b002d 0xc5c00b43138626 0xe361c68016862f))) (q (q (w 0x5a1ccc399002d 0x21ac00b46e58ffe 0x1bb643080168dd7 0x5a377c84b002d) (w 0x21dc00b46fd90fe 0x1c3643180168e03 0x5a391c835002d 0x219c00b473390de)) (q (w 0x1d0e40d80168e83 0x5a3a6c761002d 0x541ce40178f02 0x1d863e7839c802b) (w 0xe72005c00b0739 0x1fa43b040118022 0x13360b784cc873b 0x1b5a0b1c1630d79))))) (q (q (q (q (w 0x1f3418546bd8fce 0xc5e0b783168617 0x1baa36bc7bd0dc9 0x1f4c37646e58fbe) (w 0x1bb63e486ee8dd7 0x1c02377c7f50df9 0x1f5c38646fd8fda 0x1c363e287228e03)) (q (w 0x1d02391c7e30e65 0x1f043a147338fb6 0x1d0e3ac874c8e83 0x1e5200bc775002d) (w 0x22123a6c2b3056a 0xe1a3acc52d0a46 0x1d862038545064e 0x2c008801510f5))) (q (q (w 0x17dc2824775919a 0xbf23e5c1a30f03 0xcf441247cf92a2 0x162c41247e9903a) (w 0x147441147ff9056 0x1474422481b9056 0xaec3bc4835907a 0x179445d484b856a)) (q (w 0x208a431c5e310c3 0x208a433c5e50bce 0x1402435c81d0a42 0x26342d8486f8346) (w 0x21de225842690e7 0xc0243fc0e10885 0xf9c1b7498d8552 0x26164c2836e942b)))) (q (q (q (w 0x28960cb81990d71 0x18a2513c2f70c85 0xf941c44a29891e 0x175c2214a2b87c2) (w 0x28be0658108945b 0x28c62d786230975 0x16aa519c22f0601 0x6e251ac55b0aba)) (q (w 0x1cc251bc16702ca 0x3c40614a398cfa 0x34c08a8251083a 0x1c3c3988a3081a7) (w 0x3b400186709463 0x15ca338c04101db 0x12da38ec6ab0e3a 0x9e44234a3b921e))) (q (q (w 0x28fe396873a947b 0x9b2520c48f096d 0x1aea521c0c502e2 0x1e220e7c2bd039e) (w 0x121c3c242bd890e 0xe001866c8d77 0x19c2336c499096d 0x41c0de80c70196)) (q (w 0x19c6351867d0212 0x2252522c5e51079 0xd2c1bf4a478bca 0x292e24387929493) (w 0x12f2526c3a90ee9 0x1cbe3978a4f923a 0x1dd2528c9f10879 0x1104529c4af095a)))))) (q (q (q (q (q (w 0x112c24185f901f2 0x1c3c25e4a55882a 0x2966063865294af 0x2c00880150dd9) (w 0x23c04280a494b7 0x297e13c883c94bb 0xf9425e4a6190a6 0xb7e16f862894c7)) (q (w 0x299602c80e7020d 0x41a533c0f90f41 0x3dc4a44a6990fe 0x29ae2f488b89293) (w 0x189a4dcc0fb1371 0x18aa536c2070412 0xa42537c2070412 0x6ea538c26d049a))) (q (q (w 0x19f402c81070082 0x1a943784a738d46 0x17d41a6843c8de3 0x1054225844094eb) (w 0x29e6011810894ef 0x29ee07d80f30ddd 0x29c2001c00301a1 0x10c2784a7d82e2)) (q (w 0xeec1e084ec94ff 0xf0602f8a788777 0x1cfa53cc04114fd 0xe8418f4a7f8cfa) (w 0x2a0603581ba863f 0x18a2541c55d0c49 0x29fc2fe4a8585ae 0x13fa543c10714ff)))) (q (q (q (w 0xa5c0a24a89869a 0x193435482d505fa 0xdb20a2c0ed14ca 0xee4312429780d6) (w 0xbf2532c4970976 0x2cc0014a8b85ae 0x2a3601a83108007 0x422547c3e906dd)) (q (w 0x19f402c8a731486 0xdac1e083209487 0x221419b806b07c6 0x2a4620a8a77088e) (w 0x1ac442844b11f5 0x3ec07981070dca 0x1952549c41501c2 0xf04059817f14e6))) (q (q (w 0xdac34881070212 0x221419b86d300d6 0x2a4c53b84471522 0x21a43ee825b0bf2) (w 0x8a441e84150cfa 0x17f439e89b70e7e 0x247425b84bd0916 0xf0653085fd0e7a)) (q (w 0x2c00a80110dc9 0xf062f283c094c3 0x29ce0bd805f037d 0x2a4620a844b1249) (w 0x41c08480410005 0x17f2549ca37037a 0x40a54ac72d0e76 0x27bc0df4a9794fe))))) (q (q (q (q (w 0x26dc39e4a998212 0x6fc0628a7c9537 0x5a45464a9d8212 0xc044a885fc951b) (w 0x2a8607c8276953f 0x6cc33e86a31539 0x296e42b8a5a953b 0x2a8e21383a90911)) (q (w 0x2a9604983fb0155 0xc4a553c19504ed 0x7ac12c4aa9802a 0x9dc02f81950372) (w 0x17e412680f9153a 0xb7416d883d0f5a 0x1a8c17f82d3052a 0x17f4154873f0d92))) (q (q (w 0xf0412d8853153e 0x297c2f287dd1166 0x237c08342598bca 0x122c07084b70783) (w 0x1054225843d0886 0xe1420487689557 0x112c555805700ca 0xd342fa8a0f0a16)) (q (w 0x1d6429185191162 0x29041c4425984b2 0x2a2a555c0b30caa 0x8a435642af855e) (w 0x6a42804a8b844a 0x443804aad8b2e 0x2abe44d80150016 0xdba12cc259148d)))) (q (q (q (w 0x6f24bfc4bb12fe 0x2a4a523c2ff12ce 0xc7433e86a30ce2 0x1ac25e89850e1e) (w 0x2a4e12c8a6a8ce3 0x2ac62fc89b90881 0x17e41a780fb0885 0x11ac1a38a4c9567)) (q (w 0x35c06189b3084e 0x2ac4559887b01e6 0x293620a88fb049a 0x2a72558c6c905f9) (w 0x12f24c6c6c9131a 0x66427849819302 0xd4c46180cb0caa 0x2cc24184730eea))) (q (q (w 0x254c4fa81070212 0xab417e86bf0d86 0x24ec16b84870f26 0xcdc4c083e30712) (w 0x232c3f78415088e 0x1ac45c852510f2 0x1ab254ec229044a 0xc0416b82db056e)) (q (w 0x1045554ab585fe 0x262c0838109037a 0x1e4c55a86c313ea 0x1aac1b58487063a) (w 0xcdc1f186e30e1e 0x2a742238671131a 0x12643db80f9082a 0x96c2458497091e))))))) (q (q (q (q (q (q (w 0x216c43c88cb0fde 0x22e42928a9311ae 0x211c2fc888f00d6 0xbf2338c259113e) (w 0x2a761568915922a 0x232555c1950375 0x19240a28667077e 0x26144c0831d0086)) (q (w 0x2cc34586c90a4a 0x1c3c33e81070212 0x24ea046c06b096e 0x13c44614145950a) (w 0x290c02189890352 0xb7413b80ed032a 0x23343f787f105a6 0x227c2fc852510f2))) (q (q (w 0x2cc0708847049a 0x1ac33e81070212 0xbf40918460877f 0x254c36480cb077e) (w 0x292c035867d0212 0x2341ee83e3028a 0x23dc11682250452 0x12dc3878703131a)) (q (w 0x21e446587ef0ce2 0x149454988d710b6 0x964447806b1172 0x27d436182fc811b) (w 0xefe4fb81088247 0x227c423844b1499 0x2aaa046c08d04b2 0x120c3ba466782e2)))) (q (q (q (w 0x96451e808c8ce3 0x96639681be811b 0x91e12381550611 0xc26225841514e9) (w 0xe12345c5950ee9 0x1dd24c2c539069a 0x109a4c6c3f307fe 0xea419a495d92ba)) (q (w 0x35c526c4271487 0x182c3104a75800e 0x28ee51d8628950b 0x2a4e03589eb0119) (w 0x78c4c4857d0c41 0x10f402980fc9557 0x10542268a750882 0x2ad6046827d0be2))) (q (q (w 0x109c55bc31906d5 0xc4c33c80dd0dbe 0x38407b8337020e 0x113453a8441087a) (w 0x2ad455cc5f1082a 0x9f441e87c50a4a 0x2ad60468a9313d6 0x2a3255dc27d1061)) (q (w 0x2c19a4abd8022 0x20f42f48848957f 0xf3433e8a689583 0x11a431484b10eaa) (w 0x6c41104a698916 0xcd455f800507aa 0x15ec2db85b308c6 0x9841328621084e))))) (q (q (q (q (w 0x178412782f31556 0x268429b84cd14d2 0x1e7c16e8ac10c5a 0x210c41885f10966) (w 0x6c622684150f8a 0x88621383a9157d 0x37438684830021 0x12b42578ac10442)) (q (w 0x10542268a750362 0x6cc55a827d1086 0x1aaa0d8ca93011a 0x1ba2130c497091e) (w 0x12da132c497091e 0x133636382f3923a 0x15ee20a844d12b9 0x27aa2d9c33710fd))) (q (q (w 0x2ae43da45b780d6 0x19e436f89d10fda 0x110419b80e1020e 0x17c420a844d087a) (w 0x257629589d490ff 0x2ada4eac9ef020d 0x126433c857b0dbe 0x110419b80e1020e)) (q (w 0x1054226887f087a 0x16dc2f889eb12ba 0x25fa43fc08d0362 0x15ee1f3857b0632) (w 0x25742bd827d1089 0x21fc24585b713d6 0x78a0d8c1b1011a 0x111a11fc23f0472)))) (q (q (q (w 0x12ea2bdc0e1066e 0x21fe08485b791be 0x6c604682870361 0x27be06d80dd002d) (w 0x29a61a3834f1551 0x171413681fd0b0d 0x1e7a051c13b0146 0x288c0a0413b84fa)) (q (w 0x8ec055414184da 0x28c0a089d7027e 0x1bc3868251017a 0xe1425883d307aa) (w 0x1214534843d0886 0x210c3e280db08ea 0x102420a88fb0ef6 0x114c2f881b30966))) (q (q (w 0x1da42f487708147 0x180413e862d0146 0xc42051c08d0362 0x121421380150022) (w 0x210c3e280db08ea 0x1dea09fc4150ef6 0x12cc3208141890e 0x23413e80a307ab)) (q (w 0x161e3168ac08147 0x1ae23b4c0d70625 0x43c086805902ea 0x6540a18a470372) (w 0x29cc221850701c2 0x20fc344898b069a 0x162c2c786bf0d86 0x8bc4a582ff0b12)))))) (q (q (q (q (q (w 0x1f0c16e84990a3e 0x20f442288331082 0x1054086c5871062 0x180413e84530be2) (w 0x2340d880a30276 0x43e20a88fa8147 0x4ee1a384af0879 0x110c235832314d1)) (q (w 0x3c4061842714ee 0x43c20a825101ae 0x30c4a4870c8187 0x1f144218415021e) (w 0x50e22985f10187 0x28c046827d0362 0x11ae06b89ee8147 0xc4c0b689990739))) (q (q (w 0x8640d64587862e 0x1ea0d6c50509fe 0xfcc2218385008e 0x6cc1ea813f068e) (w 0x114c08784150be2 0x114c2f88415021a 0x180413e81b10f3e 0x26e051809b011a)) (q (w 0xb61c2802d06f9 0x6c413e81430135 0x12644a5409b811a 0x35c21340a385ba) (w 0x28c061879e821b 0x211441f822f0b16 0x14f42a7827d1062 0x114c2f8809b0c0e)))) (q (q (q (w 0x183a04dc1b1011a 0x107418a40c388ca 0x50e4878624827f 0xf562c581b1896e) (w 0x26e04682870135 0x1a2611d80910155 0x26c046827d1071 0x26e16e894a811b)) (q (w 0x168235cc42504d9 0x19c54749498792 0x288e19b843c93df 0x13b21ddc3bb0975) (w 0xeec1dcc3b9076a 0x2b401380aa8777 0x13d41e7835c948f 0x29d648e873c89eb))) (q (q (w 0x222547c3e90975 0x9e05580ad004e 0x5240a3821b012d 0x86e2c58944812f) (w 0xbc1d7813d0111 0xbe05380ad03ea 0x1e6a056c72b0b5d 0xcf449f413d9442)) (q (w 0x24fe0248a0883eb 0x1dda4a2c33d1305 0x256c25b4a09890e 0x288653a84ba92b7) (w 0x1476403851d101d 0x260a549c3ed0b61 0xd72554c443066e 0x2aae2218441079a))))) (q (q (q (q (w 0x16ba55ac5f1083a 0x145c404472f8e5e 0x179c3fb4ab99002 0x15e40c584de957f) (w 0x2b0e293880e9583 0x7627f801d0a01 0x1372562c4cb09bd 0x2b262988ac78996)) (q (w 0x1b5a565c4150885 0x26aa566c0dd01ae 0x132c00e4acf8356 0x1952568c5ef0a62) (w 0xe2421780e501d6 0xce447983c295a7 0x13b21e1c8e70b1a 0xdf237bc4330dee))) (q (q (w 0x7d2479c453069a 0x239c21841f580ce 0x2b5e10881ae95ab 0x2b2a4bbc9771349) (w 0x132c2f04ad981f6 0x2b762f6886895b7 0x13fa56fc58915a1 0x17d45444ae18692)) (q (w 0x2b9654d836a95c7 0xc34187852d06d5 0x2ba62fa844295cf 0x2492575c1fd0321) (w 0x2a6c2fe49258bea 0x2a6e035852d15ce 0xe0a573c327084d 0xfe42644aed869a)))) (q (q (q (w 0x11041e6844295df 0x17c4226844095e3 0x2bd62f7860695e7 0x72a57bc3a9084d) (w 0xbfa57cc1710446 0x115c3034afb845a 0x17bc29b860695fb 0x2c062988af495ff)) (q (w 0x1322581c6c905fd 0x14c2204b0582ae 0xd5421f4b07887a 0x11345834b0981ee) (w 0x181a585c5f1082a 0x2c362f884510c72 0x642587c57509bd 0x19c0834b118b06))) (q (q (w 0x2c5619384dc9627 0x269258bc30f12e1 0x22c0a54b198926 0xc9c20a88769637) (w 0x2c761aa844690ef 0x172a58fc7350bf9 0x15d45424b218486 0x80e1018584950b)) (q (w 0x1382591c41915cd 0x14344ed4b258996 0x8cc1f585ae8a1b 0x2c9e2a18adc93b7) (w 0x1b0a594c2010b09 0x11643034b2b92fa 0x2cbe11785ae965b 0x2362598c9110c55))))))))) (q (q (q (q (q (q (q (q (w 0x2a6c42f4b338926 0x2b1e1938ac69537 0x151459ac32706f9 0xe1259bc34707e6) (w 0xf1c1bf4b398692 0x2cf624a84b69677 0x110259fc35d0879 0x176c26e4b418836)) (q (w 0x138457584dc9687 0x9da5a2c5db15d7 0x17e413b49319262 0x2d261c784b0968f) (w 0xdfa5a5c6950339 0xd6409f4b4d80ea 0x4fe2fa843f0882 0xe1c1e7804b06bd))) (q (q (w 0x17d45484b4f86fa 0x265e2fb89969523 0x7e45a8c0350321 0x2d5626f8b5389ba) (w 0x13b4278820b0335 0x82e26587ca8337 0x17f250bc3f5142d 0x35c32b4b578a4e)) (q (w 0x2dc32c4b598832 0x2d6e24387908cb3 0x8f40e54b5d819a 0x138a039c0730306) (w 0x14d410545838b06 0x2d7e1da83448417 0x28da5b0c493085d 0xcf411784f109f6)))) (q (q (q (w 0x14c42a187e10fd6 0x1efa27dc1670a16 0x23dc4b54b638bd6 0x2d9e2f587f296cb) (w 0x10b25b2cb650d7d 0x40a1b1c4bb06c6 0xf9c4c041238246 0x197647b865c96d3)) (q (w 0x2dae3f58a070fc1 0x142c0b385450a66 0x5940b38a8096db 0x14d42a38b6a9503) (w 0x2db43e88a810f76 0x1cfc351850b02ce 0x43a5b5c73512a6 0x17943ee410f8896))) (q (q (w 0x1fba5b5cb6b16db 0x2dac285827d0bfa 0x1fca5b5c27d0fde 0x3a44e14b6f8bc6) (w 0x26f60d489bc9387 0x2a02367c6cf0e41 0x15d45b74a95952a 0x1fca5b8c5e50fba)) (q (w 0x5248cc5e31232 0x2a34192841d1332 0x2dce2ba84df09ba 0x1f742658b6b1231) (w 0x1f4428c87e10a46 0x1eec29487eb0a5a 0x246613e87ef04f6 0x18925b7c63316dd))))) (q (q (q (q (w 0x1cd447b87d90926 0x1d5c20485c50b12 0x5940b381bb00ca 0x28dc11787eb0446) (w 0x17f43e3873f0d46 0x1fbc48c8a950fa2 0x9f45b5827b0f76 0x1fac20485cb16de)) (q (w 0x88c5b587c7045e 0x1d5c54a87d1146e 0x1cfc35181bb00ca 0x24640b281670bfa) (w 0x9f43f7827b0f76 0x2dc43f54b6f84f2 0x2dc613c87c7045e 0x1cfc3518a3716de))) (q (q (w 0x246413e87ef0bfa 0x28da5b7c27b0f76 0x17f439f86a316e2 0x1eec48c827d0fde) (w 0x2dcc31f4b7184f6 0x1654506844f0356 0x17e41a684cb130a 0x261427787e0930b)) (q (w 0x10242e585c50b12 0x59c3e3822f0fd6 0x93413c82230fca 0x9ec3dd8b6b04fa) (w 0x1f545b88b6d1232 0x1943e8875716de 0x28dc0dd8057152a 0x1cfc39a86a312a6)))) (q (q (q (w 0x1fbc0b281670bfa 0x246413d87bb04fa 0x1d5e032810882cb 0x2c008801502c5) (w 0x24660c589e882c7 0x2a220b2c1650f85 0x12bc0b149858996 0x1f820b1c7e5095a)) (q (w 0x1f9631289a515be 0x6ea503c167140d 0xfa425e4a3f947e 0x2a560b28b629513) (w 0x2b7e28083cf06b5 0x1fba487c90f0fc9 0xe9c26e47ef8bce 0x281e50387e0874f))) (q (q (w 0x1f4222dc45b0c0d 0x11e43f944fb89f6 0xa043e14b63952a 0x2db62f987c296d7) (w 0x2dbe2ba84211591 0x146c3ee87eb0fc2 0x59c540864b0a56 0x1eec03581650f7e)) (q (w 0x1f720b3c4590fa2 0xbcc350464b8bda 0x1f0c141849302ce 0x2a543f98b6d0c0e) (w 0x1efa0b3cb630fb2 0x1f92540c1650bda 0x243c3f547e591ee 0x1fcc0b384930c5a)))))) (q (q (q (q (q (w 0x12dc5b187d9152a 0x243e5b187d90926 0x2db63dd82830f85 0x1fac48787dd0a3e) (w 0x2a543f981670c5a 0x1f743f28698921f 0x1eec1178a81146e 0x1f1c48787c30506)) (q (w 0x124c31687eb16d6 0x1f6454a87f302ce 0x152c325416796c6 0x1f960b381650f7e) (w 0x59e0b3854909f5 0x59e0b38a810fb9 0x1eec0b382810f8d 0xbf20b3c7c30fca))) (q (q (w 0x59c3f744fb85ba 0x26f20b3c1650f7e 0x18b45b347bb8bee 0x192a3e1c1650f7e) (w 0x1efc3e189a10a86 0x192e0b387d502ca 0x1f641f38a3105fd 0x1f0e32587eb0c5e)) (q (w 0x17b43ee8531140d 0x254c0b387d51342 0x5943df8a370d32 0x1a6632587eb045e) (w 0x1e5c07c816314ed 0x1f4424182ff05ba 0x1a8c36286990f86 0x1f542f88a370e5a)))) (q (q (q (w 0x6cc0b2828d02ce 0x1fcc32587eb045e 0x58e5b587c7152a 0x1f84193861b1591) (w 0x14544d087dd0fa2 0x58c285851f0a56 0x192c3f58a950fe6 0x58e5b681670faa)) (q (w 0x170c2e583c90b45 0x1efc0b187ee82cf 0xec4101416382ca 0x80e20a8af282cb) (w 0x13c21d8c4550ec1 0x143c277464b8a1e 0x1d862878a788d33 0x2b6a00ec5ef0039))) (q (q (w 0x17e456c47978bde 0x1f0e2258b368f7f 0x1c723e3c00d1569 0x12741e1471d8ab6) (w 0x104c1c584108787 0x140c2e785068823 0xf0e1ef83c28827 0x140e408807110f5)) (q (w 0x2962283c0b7135d 0x2af23e8c1630196 0x27ec55c47d5802a 0x1f7653388308fb3) (w 0x1f860cc80590375 0x10c23f2c47910a1 0x40a3f5c33d01ca 0x136419a47ef91de))))) (q (q (q (q (w 0xcf42764335806a 0x1fce45a8a6089b3 0x10c2477c0e5085d 0x3743b44431867a) (w 0x243e0f3817e8ed3 0x108401b83af010d 0xebe43188d6810f 0x21ea4d7c5e31199)) (q (w 0x179446649bd8bca 0x10ba51bc8b5140f 0x17944514a59893e 0x22ba533c8ad14c3) (w 0x24444d24a818bc6 0x11c025843e952b 0x2ae61948b4c956b 0x296255ec49b0c49))) (q (q (w 0x1b641a24a5981d2 0x2bce074810695b3 0x2cde2f8862d0c0d 0x28924e5c1631395) (w 0x58c3224a2582c6 0x19260b186488c8b 0x193232ac1630ca9 0x58c329464d82c6)) (q (w 0x1ab60b186ac8ca7 0x1aa2357c1630d5d 0x58c32846a982c6 0x3b60b180ec8ca3) (w 0x24ea0a2c1630289 0x58c545493b82c6 0x73e0b181ce9517 0x2b4a001c1630005)))) (q (q (q (w 0x35436b416382c6 0x20f4287883e95a7 0x26162998984969b 0xcfc2c9864d0e41) (w 0x1c8646c8971077a 0x132c0d185350a01 0x22540bc880296c7 0x22441f4877096cf)) (q (w 0x1a7c558875496d7 0x7c42e2469f85ba 0xf9c2d74ab183fa 0x2c008873296db) (w 0xe225b8c8a9002a 0x3cc2204b738caa 0xdfa5bac41d0bf2 0xc8c57b8029074a))) (q (q (w 0x23760b588dc8647 0x2dde24e83390859 0x17d40d283590a09 0x124424686e8834b) (w 0x17542ee82a6891b 0x2de60d18508854f 0x18825bdc5e311a1 0x2d8a5bec55f0aca)) (q (w 0x17dc4374b638bee 0x2dfe2f3882890df 0x2c525c0c8f711d9 0x188258ac5630abe) (w 0x179c4688829058a 0x2e0e2af85650bc6 0x18d45bd4b85919a 0x2c2c20a8b3e970f))))))) (q (q (q (q (q (q (w 0x15c449d4b3f8be2 0x2e262f688288ae3 0x18c45be4b8b850e 0x10542fc85e0971b) (w 0x2e3e12685630aca 0x2e3441485eb11a1 0x2b625c6c303050e 0x2e345c24ad98caa)) (q (w 0x121c3c74b85860a 0x2c542f287f2971b 0xe461cd83970722 0xe6e26f8b5109b9) (w 0x2c562b1855f03ae 0x22a431c840b0b81 0x158c2af8561003a 0x17043198b7a9723))) (q (q (w 0x157c2b08b938816 0x9241258b91119a 0x2e565c281dd03ae 0x17f439f86a3133d) (w 0x2e5e1a6888b0a5a 0x158427f85f71085 0x88c5cb4b998ac6 0x92c5c888cd101a)) (q (w 0x2e140ee81d70492 0x17dc28081951732 0x2e462b085631086 0x22a45c889b51135) (w 0x28125c8cb99172a 0x88c18082a90576 0x22d2502cb8510ae 0x14bc51b4b958bca)))) (q (q (q (w 0x92c5c88a378a6e 0x2e465c281dd03ae 0x77445a818109bd 0x6062b1855f03c2) (w 0x21be2b1856110dd 0x179c2f281811051 0x2e525cccb91172f 0x2e665c88b990a6a)) (q (w 0x17bc29f81c30a01 0x158c2b08b99119a 0x17dc5bc41c39722 0x1aba5c8c5630ac2) (w 0x23625ccc2ab0562 0xa0c4214b9b91ce 0x2e5e5cb88cd173b 0x22d25cfc64d04c9))) (q (q (w 0x9f44148b150bda 0x124c4a24b159086 0x22d40468b88928b 0x2c565cb8b149743) (w 0x157c2b08b931151 0x7740eb824b0492 0x2e1458a88cd172e 0x2e4e2c886a88493)) (q (w 0x2e8e58a83911199 0x664059802101d9 0x6f40df81070212 0x10a45d2c51900d6) (w 0x19f435186c912f6 0x17f439f88710446 0x203428c8ba31116 0x215c58a88cd172e))))) (q (q (q (q (w 0x2e9e0e188bf170a 0x239c5d38b331135 0x2e8c44585fd0e6a 0x2c5446685190492) (w 0x2e5c40681c3117e 0x92607488e28387 0x22d45c4c27d1711 0x2e140eb824b0a86)) (q (w 0x72442181c303ba 0x15145ca4b978386 0x2e8e03581be972b 0x159415482b51405) (w 0x2e3c41445658abe 0x280e46688430bce 0x1b245024ba7972e 0x70c28585fd0e7e))) (q (q (w 0x1e3a502cb97119a 0x92c2df8a0508f6 0x7740eb8b850386 0x77421d88a883bb) (w 0x7242fe873d123a 0x2e5c46681c30a16 0xc020e1cba71136 0x11e445441c984ba)) (q (w 0x16fe2f5882883bb 0x124c502c3e71529 0x2e1613e8842952b 0xf525cbc4cd0601) (w 0x15ac49d4ba78926 0xefc180456b8ada 0x25e64bc89a49753 0x25e226cc71509b1)))) (q (q (q (w 0x122c5544715867a 0x1ecc07c8b3f082a 0x20a414685650d3e 0xe5c4a2889b011a) (w 0x153c2ff86050a16 0x18042b085c707b6 0x2e2c42b81c30abe 0x22fc2a188b500d6)) (q (w 0x23242a8880d0a6e 0x6fa1cbcb1513e6 0x15940bc830112ce 0x8b4421827d1052) (w 0xe5c454840b0ed6 0x22d40358b8b10ae 0x15442a185c7101a 0x157c2b088c913e6))) (q (q (w 0x2c54300850b0386 0x15961408842872f 0x2db22ffcb891085 0xb3a302c99d13b2) (w 0x18144548481170a 0x152445f888b0b16 0x8bc2ff88b50a62 0x75c5be8b9d101a)) (q (w 0x2c54300850b03c2 0x75e2b28857072e 0x786476892b05f5 0x2344421827d0b7d) (w 0x13c1ae41d783ae 0x23345c18856809f 0x75c4d742cf83ae 0x17e407c8a76872f)))))) (q (q (q (q (q (w 0x23245c388568acb 0xb3e16781d7119a 0x10b2001c0230005 0x2a2a2dfc33d0936) (w 0x8a40df45ff8ca6 0x1bc41f7460582ea 0x954077875287df 0xd0c32546f18832)) (q (w 0x2e542e247538332 0x222c0e1855f0ac2 0x27040eb88cd1192 0x22a42fe873d123a) (w 0x23241cb88d10c66 0xe42414c1d7119a 0x233444588290a16 0xab45c6439183ae))) (q (q (w 0x12f2414c2d705fa 0x2a2c5d2485787c6 0x21c42ac849904c2 0x20a425b81d7119a) (w 0x239c35186c91666 0x215c39f867d0e6a 0x14b42fe873d123a 0x75c4668391101a)) (q (w 0x234431988a9059e 0x22fa414c8c9072e 0x20a64648829146e 0x12ec0218023173d) (w 0x17141ed829706de 0x42405988571052 0x19f44db891d020e 0x14b42fe873f0e7a)))) (q (q (q (w 0x18cc454839100d6 0x21c42af85590ac2 0x75c46688c90386 0xe46406839711a2) (w 0xb6c12e8125039d 0x6fc04f829503d6 0x19a418082ff0212 0x1cfc364867d0d46)) (q (w 0x75c46685590bfa 0x102c3b58763045a 0x142c4068397080e 0x171c16783db0b86) (w 0x70c2af85610722 0x293c39e41cf9192 0x73c45482cf8bfa 0x170c2e3850b07b6))) (q (q (w 0x70c2af85610722 0x70e0eb88cd1192 0x2dfa0e7c1d7140d 0x233445a85470302) (w 0x70c46481cf03ae 0x70e16b86268303 0x75c46681dd16f5 0xedc2c685ae83bb)) (q (w 0x42402f86528723 0xdbe035836e872f 0x60425d85a70c49 0x60429482ce876f) (w 0x1e3a2acc1d7119a 0x7b40628487025a 0x1c742258ae703de 0x15641f383e51116))))) (q (q (q (q (w 0x1a1c43881cf116a 0x125c24788d10e7e 0xedc249889b082a 0x1cd447b873d123a) (w 0x75c46685290bfa 0x4b640681dd0302 0xc64284866709c5 0x1ac14b836f066e)) (q (w 0x22fc2fa89851116 0x157c2b085a90b16 0x26dc39f86a30ac6 0x17f439d872b0e7a) (w 0x75c46681810a52 0x17f4179873c839f 0x23340c0852903df 0x73c5d042f383ae))) (q (q (w 0x159442141cf9136 0x1ecc0e783e71116 0x122c24984991136 0x20340ee812d05e6) (w 0x75c46685e30302 0x3940758654825b 0x22fc19b8b90839f 0x4b40c089a5085a)) (q (w 0x17f439a88f711ce 0x77642181d7119a 0x142c288886f117d 0x75c466884303ba) (w 0x280a096c12d0302 0x4b6096889b03ae 0x26920c0ca2b0975 0xbce39a81dd91ee)))) (q (q (q (w 0xede454847911a1 0x4b61db84930259 0x4b444d8b8f1085 0x178c0eb88cd16fe) (w 0x1ab2096c1d7119a 0x17f20ebc2db05ae 0xf6c1bf43b78f9e 0x15664738b60892f)) (q (w 0x157e02c80eb0209 0x18922b0caa70371 0x18621dec42d077a 0x2d7c2164563843e) (w 0x6722d3c4bb0acb 0x199e0dd81bf040a 0x6723b5c065037d 0x16a4463478f839a))) (q (q (w 0x6ec48781bc8f67 0x2036159825e8f9f 0x5f6158817d04bd 0x20a629c840706f9) (w 0x1412421c22f1469 0x840df486f8356 0xac412f48718036 0xa54314488b82e6)) (q (w 0x228c24087889137 0x15d42a284e49153 0xb5416c86a8916b 0x22fe15682fc85ab) (w 0x2142464c61f09c5 0x2082466c6330c6a 0x20ec468c85104f2 0x24ae2ea84dc921f)))))))) (q (q (q (q (q (q (q (w 0x6424a2c52f09b9 0x132c4a249678b02 0x209447f882b128b 0x4b40f149799046) (w 0xb9609682e483c7 0x275a4c2c12d131d 0x4b44c3498f825a 0x1c660968718930f)) (q (w 0x262215fc12d057d 0x4b40054989825a 0x4609680108017 0x88200ac12d0029) (w 0x4b411f4221825a 0x26be0968a68847f 0x23723eac12d0fa9 0x2c3a0412d825a))) (q (q (w 0x16c611785b091bb 0x270600580150e19 0x1c8a4ebc0150ddd 0x27ce00580150022) (w 0x237600a801111b9 0x151c0c2857909c9 0x2c00a86d69407 0x28de29a8b24940f)) (q (w 0x275e005801113ad 0x29a615582b10d59 0x2a9e2a3857509c9 0x78a554c187146d) (w 0x125a176c2ef05da 0x44503449780ae 0x270600889c0940f 0x1f2a171c2e303c5)))) (q (q (q (w 0x20ea3e5c7230a82 0xb9c1714b1584f2 0x3bc07a873285c7 0xc5c3e586ea85cf) (w 0xbb44e381e28f97 0x24ae2ba892a938f 0x2c9607a80ef10f5 0x14fc56fcadf0a09)) (q (w 0x2d7e30c85009667 0x27a24ecc9d90b5d 0x165c2804185830a 0x2d86255877493d3) (w 0x29725bdc49312b5 0x151c26f4a5d80da 0x1b243984b7d8aea 0x8f611e8a5c96ff))) (q (q (w 0xbfa2b8c56f0ae1 0x1b7c1b64a5d96fe 0x15dc19284e496ff 0x2e162658b7c9707) (w 0xe0c1c383c506bd 0x62419584e4970f 0x176c4c34b898a9a 0x136626c874e9717)) (q (w 0xc025c6c5cf09c1 0x12f248fc4bd123e 0xbbc13b4b8f87da 0xefe1df82fc9723) (w 0x1422599c5ef1665 0x124c4564b958bba 0xc0231bc85b0c6e 0xf243ba4b9d8456))))) (q (q (q (q (w 0x2a4e1198a92973f 0x78a5d0c2dd1285 0x9dc2ee825313d2 0xdb25d2c5f705da) (w 0x27644df4bab87d2 0x2b425d6c3ed0466 0x2df43f64baf8c32 0x150c4584bb182d2)) (q (w 0x152441e4bb38a6e 0x18645674bb5906e 0x26fc46f8756959f 0xcdc0ca89aa976f) (w 0x116e29e845a9773 0x20525ddc2a904bd 0x205a5dec2870502 0x8442094bbf9576))) (q (q (w 0x13744b384e09783 0xcac0c784e092cf 0x14602885049787 0x172a5e2c5890b85) (w 0x8fc19287d507e6 0x1f5626f84dd0c12 0x1ef42918b0f0fbd 0x2f1e285816902de)) (q (w 0x200228eca0f0a39 0x17543ea4a0f943e 0x1f562ba8a01150a 0x2f2641585290fed) (w 0x23025c2c1871709 0x28da5e5c8090a52 0x141251bc32b0312 0x15143ea4bcd96be)))) (q (q (q (w 0x6cc5e387ec8fab 0x443754bc78a52 0x1fe25e7c0150016 0x1d1c12f4bd184f2) (w 0x2f4e542823e8e8f 0x170c304859514b5 0x7e40f883a91402 0x132c26f839b09ba)) (q (w 0x214c42c88550aea 0x6cc29185290a32 0xc944c841f98a16 0x165c1f985c08753) (w 0x2a1430481e314b6 0x26462ba87c91402 0x17042e183711781 0xc944c889890b2e))) (q (q (w 0x2154265891909ba 0x1f242968519109a 0x2b821b8c5750a16 0x16642e045978b2a) (w 0x173c5aa8a009233 0x150c31685750b9a 0xe6c0f884de9323 0x2d56176814a95c3)) (q (w 0x2032562c52f1589 0x17bc22d4bc18cc2 0x29c109824a88b7 0x19454c4213815e) (w 0x2f5e16e879e97ab 0x1c720c0c6af0301 0x2b4441f471d8746 0x41a5ecc5890b16)))))) (q (q (q (q (q (w 0x16240d84bdb80b2 0x2f7e035887e97bb 0x2f7a5f0c6611115 0x1c745974be387ce) (w 0x2e460d48b908e3b 0x16ba5d4c06b1751 0x24cc51a4be58c46 0x16344e249339506)) (q (w 0x29a21e1c3df0786 0x2d2c16a43df844e 0x17dc5c842d585b2 0x27162a28b8285b3) (w 0x2ec2421c5291085 0x17dc5564b4b82de 0x165e29c8596955b 0x2cfa5c1c51113bd))) (q (q (w 0x18444bc4b3f889a 0xc3e1878ad892f3 0x15aa2b8c55b0ae1 0x108c043456b8ab6) (w 0x7e61b881f8810f 0x8f21b8ca831395 0x18bc22d423d829e 0x272e13e883a88b7)) (q (w 0x230256cc49317c5 0x12ea5c8c52b0a36 0x1bd44b84bb18286 0xa0c40a4be78e9e) (w 0x6c4274891a97d3 0x2fb60c38b7c97d7 0x2d825f7c0670211 0x151438b44a5894a)))) (q (q (q (w 0x16342c5830e96c3 0x2fc60f685aa8b1b 0x271e1768a11138d 0x6da508c1951261) (w 0x9dc32981951516 0x2fce07080ff01d6 0x2fd608380570701 0x2bfa5fbc58f1295)) (q (w 0x1d644004bf98c5a 0x1e6c29187ac97f7 0x201428c88a497fb 0x144428c880e97ff) (w 0x201429488aa9803 0x2fec29088069807 0x2b0c50747598eb2 0x2f1c3de4a0f943e))) (q (q (w 0x148429688069587 0x132c5a98ac4978f 0x9dc169862a96a7 0x141420985dd0b12) (w 0x25c4217833701c2 0x124c2fb88e711ee 0x13a6274842c92e3 0x4400a800b062d)) (q (w 0x20ac288882497f7 0x301e2f688b8980b 0x302e3168c09905a 0x14e42fb8b2d1811) (w 0x258440e4c0b9816 0x1fdc2928822981b 0xd941b38938981f 0x1c3c1b143658926))))) (q (q (q (q (w 0x424339867d11ce 0xdc21b1c49306ca 0x19cc114836591ee 0xacc08483dd1752) (w 0x201c3c4806b17be 0x18141b843678bda 0x19cc33c88f70e5a 0x1ac5ef810907ba)) (q (w 0x121c1b387f71046 0xd8c24985a509ce 0x2bf44414363981a 0x17b44514367911e) (w 0x208249cc47906e3 0x17dc49c882d15fa 0x30462438786981b 0x18cc4564c1388f2))) (q (q (w 0xd8e1b18c0d0c5a 0x302c1b185371811 0x1ab21b1c2f7051a 0x1fba319c1d717ee) (w 0x124c4704bf781ca 0xaac15886329817 0x239c48e85a68557 0xaac18086bf0d8e)) (q (w 0x17c32986550db2 0x2fdc60581090abe 0x21a445988b7045e 0xd8427384930bda) (w 0x159636a85648b4f 0x10ba155c3df0555 0x15962b286d581d6 0x169c36cc5ed100d)))) (q (q (q (w 0x1afc2c686f28b4f 0x163624982ff1296 0x1c44518831f09a5 0x5d40dc869b0d46) (w 0xb6c0eb819d0ada 0x191434b86cd0b1a 0x139c02c805f0ca6 0x8bc28f8819104e)) (q (w 0x1594319431f9056 0x23dc387889b097a 0x19cc33e817511ce 0x139c18f81091532) (w 0x2fdc117851f104e 0x10b20bac82b0926 0xc3e25d83e1061e 0x239c4c5891d14e6))) (q (q (w 0x1afc36186c701d6 0x2fdc0ba830112c6 0x208c28f822f0926 0x139c2d3882b0fee) (w 0x22120bac36306c2 0x124c2f688b717c6 0xf862f688b6863f 0xaac269c1d705f9)) (q (w 0x5f407580610ca6 0x19f433081030212 0x2fdc25d870f0d92 0x202c3fe84290d4e) (w 0x2004407817d87ce 0x2b22b2c31f100e 0x65420986790b12 0xf9c4ba83370212))))))) (q (q (q (q (q (q (w 0x303c11789cf00d6 0x159441587f7103a 0x2bf2056c36302ea 0x234c45581758c5e) (w 0x220c31783668acb 0x22e40ba88a286cf 0x20122b6c5f70bda 0x20822d3c81102ea)) (q (w 0x2b42b6882d02ea 0x14f418f40ad8bee 0x5f4400431f980e 0x2044403880f0a7a) (w 0x2b6440e417d863e 0x20b441587f70a7a 0x11e4451417d82fa 0x15b60be8938863f))) (q (q (w 0x1a6e07a80ef0e81 0x15b4379c4791041 0x198c1b180ad02fa 0x2cb430d84dc815b) (w 0x2f843aa417d864e 0x252c329862503ae 0x164117849317ee 0x2af40c0436380be)) (q (w 0x251c47b870f1116 0xb6c33a86730cfa 0xd8c4a5810905ae 0x132c0be41818926) (w 0x2fe21b1c5310bde 0x302c084456d96de 0x1c46446806b0cc7 0x8bc4e78bb912e9)))) (q (q (q (w 0x22241178180916f 0x15b438888b710be 0x606568858906c6 0x1384388c337156d) (w 0x6540b886df1356 0x4244ba8a990cf2 0x14ac03585310996 0xd9c2b68565045e)) (q (w 0x14c42f7818106c6 0x105c3ba4181815a 0x78c1a4860b132e 0x17dc3f887bb09fe) (w 0x13744b681fd0752 0xd8e29984cb064e 0x60617b81810525 0x159621486a71761))) (q (q (w 0x25d62398483140d 0x162440783e70ac9 0x5f400e88010ada 0x20442f785310b4e) (w 0x60605684cb0302 0x15b441088b71055 0x14c40be8175103a 0x60441687f70bde)) (q (w 0x12ea056c0ad0996 0xa0430a418193b2 0x205a2d3c0810acb 0x265e40a88b78502) (w 0x1c3c4a049d98b4e 0x27624a0c1090cfa 0x14f459649d9815a 0xa044284ab78bde))))) (q (q (q (q (w 0x17bc57e8b6f9076 0x40a31ec6110c7a 0x3a425d8bb191be 0xa043fd4bb9892a) (w 0xf9c4a04be18ff2 0x14c431e8859109a 0x5f45f0884d00d6 0x302e29885ef0996)) (q (w 0xa044228ad9106d 0x18f40be856d1816 0x2f844ec84cb0a62 0x1a2a31ec5ef015a) (w 0x2b842e18473065a 0x132c297857509ba 0x1a2e41688d3180e 0xf6c1c08563014d))) (q (q (w 0xac01881430976 0xd8c4b689670b12 0xc62658533064e 0x50c2b1cb3d0f6d) (w 0xd8c018858902aa 0x2edc3b78be3111e 0x124c408882d180e 0xc20a1c68b0b4a)) (q (w 0x2f8c4478c07060e 0x18dc5db876f105a 0x50c31a88d31022 0x18f4056885b108e) (w 0x2b623c88ac8063 0x422018c63d0062 0x1ac296814394fe 0xd8e2f38814860f)))) (q (q (q (w 0x219c4bc83271039 0x139c31ec5e50bce 0x179c40b468b860e 0x29fe04882be93b3) (w 0x17c0728493061d 0x24742af81090206 0x1cd439e867d11ce 0x1a2c29485fd0e7e)) (q (w 0x2afc018830709ce 0x136c39e430f8062 0x17f4294863c8abf 0xf861f0882a8c7b) (w 0x18f62fe852d0c79 0xbfa345c1a903c5 0xf7e0eb82fd07be 0x52a31ec63d157d))) (q (q (w 0x25b255fc4ab0126 0x138a56cc4cb0a66 0x20825dbc57f065a 0xc41878be18bce) (w 0x1be4216403188f2 0x82c5b183370b12 0x82e24982831172 0x82a187c4730ce1)) (q (w 0x22b2105c0310bda 0x82e018820b0506 0xc410582831059 0x108455386148417) (w 0xf7c1558b9c885b 0x1c3c03086c90ca6 0x19c61f384bb10fe 0x124c338842d1089)))))) (q (q (q (q (q (w 0x20c442088151066 0x181c0e080eb01ca 0x17bc29f8b2d106e 0x5c45e0877a885b) (w 0x15c12281cb090e 0x19f45f781090ebe 0x2cb441b84b70e1e 0x19c442285ef0a7e)) (q (w 0x394075842d0926 0x20c442088151066 0x17bc29f8b2d106e 0x1be62ac8672885b) (w 0x10b62168b638206 0x2e760e08ad90c29 0x1e41c383270c29 0x12ec4df83db0ebe))) (q (q (w 0xacc0a049bf908a 0xc0457c825e9783 0x198408480571782 0x26fc38786c90cfa) (w 0x19c441b8459173a 0x14fc420883301d6 0x1fbc2498bf7108a 0x20c4216862d0926)) (q (w 0x82c42388151076 0x2d9427d420b8062 0x19c65bf8678885b 0x211a105c4790415) (w 0xc4105827f0516 0x121c21d87868417 0x2be64b88702937f 0x179c4108b658876)))) (q (q (q (w 0x8ac0eb4b7f8346 0x132c0c486648457 0xc45bf820a8313 0xadc3564b7f88f2) (w 0x8ac1804b9d855a 0x14d4433422b85fa 0xc6105803116fe 0xf7c11581cd14d1)) (q (w 0xc41b141cd8ca6 0x3543a040318416 0x5d62f781748417 0xc021efcb5f1355) (w 0x79e158825f03ce 0x16a25afc4870f05 0x179c4564b7f8a4e 0x302e11681be9783))) (q (q (w 0xe7400880150621 0x292a606c333065a 0x68c4b84c158bce 0xc40668c14982f) (w 0x30662f68788982b 0x73260dc53b182d 0x73606480cf01d6 0x307602d833f11c5)) (q (w 0x2af451482db0e41 0x58e24983dd02c6 0x27e04f86690e1d 0x2882390c195133d) (w 0x2d92510cb5707ce 0x18f25b2c1a30a82 0x288440e8b650abe 0x157e24984e71056))))) (q (q (q (q (w 0x157c1498c1b11e9 0x11e4410882d102a 0x3ac5ed455f982a 0x2f6e0758c1c96cb) (w 0x208260dc4870ef1 0x1cf448e84790876 0x20542af827f0c7a 0x157e2738c15105a)) (q (w 0x23d43bd8c170f0d 0x3340ba84870f0e 0x5d62af853f0062 0x1b1c0e4c1c9037d) (w 0x41c33c867b0e5a 0x11e40668c108c7b 0x8bc31e4c158062 0x223428f88848c7b))) (q (q (w 0xf9c490495d92ba 0x1fec4078801039a 0x732490c4930ffa 0x12ec186870f0d92) (w 0x3fc24983e712fe 0x2a0c0668b5f0a56 0x12ea4bfc49311ee 0x2a0c48e885702c6)) (q (w 0x5cc26941638926 0x1b1c350866704ba 0x194c2498a8302c6 0x33c06486490d26) (w 0x134e4bf8b5c84bb 0x134c4bfc4870ef9 0x23dc54180cd1242 0x2fca269c5590926)))) (q (q (q (w 0xb5c0eb898b02e6 0x8bc0e6858d0d86 0x32407580cf0ca6 0x282458b8b5d12fe) (w 0x14f44b8826f04e6 0x2a0c2ac84d306c2 0x3342f788e711ee 0xc414688f50926)) (q (w 0x5ce60a81750abe 0x10bc29280eb04b9 0x1ddc3c1878900d6 0x23dc58b84870efa) (w 0x124c06684e711ce 0x2fe422c856d1362 0x305424981730b4a 0x5ce0ba80310abe))) (q (q (w 0x5020bac2811075 0xa0441b41cd8502 0x9ce140884484bb 0x157c0b980cd0399) (w 0xab431941738062 0x22dc115822f056e 0x3ac14187d10fee 0x1c3c38186c90ab2)) (q (w 0x206441383e70976 0x11e44108c1b0926 0x10bc07587d0839b 0xadc15688e70c66) (w 0x8bc25b8b970e06 0xa0c31887f7102e 0x73440e853d165a 0x206441385ef1836)))))))))) (w 0x205423c88210926 0x39b 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,20856405592772658254225414),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(14,9187550532977523703905),(19,515044718053547161499015979150),(22,8560262142083443769477),(23,7674566192526900969608),(24,1139537711398051860),(39,1035941177416278159),(40,74357498236005667501695111),(57,8560068465856640852101),(64,125357210992693),(67,65590572132731099274084485),(70,1026920227353051177),(75,549707643026093256057979797638),(77,495447640419729439),(79,13023761630398553096200),(81,495449289687171103),(86,139104864895072),(97,16913490106),(105,968373436358566035),(118,25994340227052891329839108),(134,972892981387763859),(135,118210990350469),(145,292768064666255380),(150,1040433780048076967),(152,8191210140077953040526),(156,21542740048),(157,74356907868128919269482655),(158,14094069163918753251368),(159,69823657410009289765077124),(160,16980033564),(161,66527432966152),(162,63472786966907651102848931733105393708),(177,583988019209990545373414381234223973548036),(178,138554573168781),(179,77380144848956866029813934),(185,1139537711398051893),(186,136904231624800),(190,76473745677187069708615881),(191,10773348927599370608644),(192,34156213156237184156172336),(194,9335097462319832473769),(196,1044962122512277637),(200,810742502202318980),(201,1026915284316102788),(205,108209708009455643145863174),(206,1324114368627269638),(210,8560329705974398263431),(214,609136625549358428175966994566),(215,1035923583082487942),(216,7382769758),(225,210014103412795),(228,6491103965106261106212972758474760),(230,626472924033879901880067719189),(231,1842020080779714564),(235,1819512527936544812),(238,227056735281246),(240,4169428067158266970160),(241,102266259734690),(242,136901345738792),(243,11807303351597028188180),(247,66527433597022),(250,4169428079253632974865),(252,5192923329040936136274417992335401),(257,136904097587350),(261,6641535013599545688116),(265,4868293345967529398097962876371080),(269,4169450606599632306224),(272,68916815471342982381764756),(277,14906410425567597305916),(286,6383334645262242160775),(287,1085473625552068770),(291,77380144655278989489987729),(292,423386198426509320),(299,9335160511064610136211),(300,15680200863405396230152),(302,136902621012040),(304,14942340134597927993410),(306,14610298741271156064322),(313,136905305366640),(331,12101532530700077023273),(337,1108009767241474203),(338,12950091770787864870978),(339,1022421581635739802),(341,122105677222671446914342965),(343,175930249584699),(350,139103522553884),(351,1139516821281816738),(359,66527433597008),(362,262474118335261271873208705030),(364,8523220018653901873302),(367,210013029621791),(369,869299743725289634),(370,869299742987010207),(371,8264965591174996852832),(373,977380083239551028),(374,860288145685758111),(377,207265525981278),(378,105565935476894),(387,66525352763412),(388,127008492937417),(389,80273342496835),(391,139104865599608),(392,887298196832829572),(393,896305396087570564),(394,950348591616016516),(395,124804368744580),(399,139103522553952),(400,1459221259950268420),(401,7969939308477706453125),(407,21542125576),(410,1049450876786745509),(418,12027736546106405347334),(429,963883583378350214),(430,1035941177416278150),(431,1035945575865442438),(433,12215287929),(434,124825723405301817501294636),(435,626472924587516459102948294728),(439,12101532530700077006889),(440,125359358738485),(452,15053020595190753755202),(454,923326993851793540),(456,13577312602189103489072),(457,932334193106534532),(459,122414069709922598025052166),(460,986377388634980484),(461,71335183677961894102401192),(462,119860593524899),(467,8560320698774741164228),(468,9335097462319832735945),(471,138555109965948),(472,1085493419378811016),(475,544992733879058492),(476,1612345848116158543),(477,13209454081026391023695),(478,1720563080452825167),(479,292768064666238984),(480,23689609224),(481,4169432582853663203376),(490,62129319977054),(495,5050929130352703849243490825650342),(496,131956697628784),(503,2271892347914856037619194541916176),(520,1080987069898621072),(521,1071984270166769830),(527,153936527171606),(534,47833118375967),(536,1540287703248609302),(541,23623114839),(543,999917878962077846),(546,1013428127551529110),(557,1139547610426384585),(560,227055460114458),(565,99515802632220),(582,119687567288493311217205314),(587,7969898772232432918537),(594,9150598493085333971064),(614,21542740062),(620,14130701413602044862537),(621,28790497367),(628,12618072903707244871767),(634,1076488417469587590),(637,175926223011871),(641,74960817064825511073480744),(643,9076770979995400183955),(646,1612350795918647366),(654,1080989266169765993),(684,227055661408278),(687,1139547060670201943),(688,49186425787276915460773513363131277348),(689,12987624807468584673367),(690,136904500060213),(693,279807395833728110513388732462),(694,1139547611097522405),(696,309519165997544756919495245870),(697,13429788191944442740780),(701,9076798001593969074199),(705,8449626711987856973988),(706,1135039063399170220),(707,5132058759699407531524040141357188),(713,13503521126143398363182),(715,9076883578784056991945),(718,131957436235982),(719,131957436235950),(720,131957436039342),(721,131407076245678),(723,136904499003445),(728,111225344855152482161532969),(729,9076770979996204851223),(731,154487894032464),(735,1540287703517159497),(767,2150098845719447346883892655210500),(769,1130533811484336284),(770,89464348029149190027550728),(775,138555311210682),(778,15302311989),(780,131957435981998),(793,1000289707808124493122096201772),(795,77682819079699906169593920),(798,279805883348121365389701718024),(802,1751936540138848260),(803,153935184723973),(804,1769950938648330244),(805,13208413748962578186278),(806,1787965337157812228),(807,53332622344200),(808,1751958533056086060),(809,1823994134176776196),(810,1842008532686258180),(811,7748447747163028619411),(812,8191075032088595030158),(813,16912924725),(814,227055661203487),(815,1108009218291196054),(816,3547445),(817,53332152582152),(818,1044961022799282309),(819,732949363142068955020605325318),(820,3547409),(821,3252501),(822,23623114783),(823,62870636653085369849487502),(824,10367538587771379171336),(827,22078996488),(829,3514649),(830,3547417),(831,3350811),(833,72845455256526777146785932),(835,3547421),(836,72845455265533977341075596),(837,8523233532201361793186),(840,3350821),(842,3252519),(844,13208413752811003355174),(845,6752319066331931508788),(846,67102504256071074493677710),(847,53330676514847),(849,3547433),(850,14352044320389790793794),(851,963862685744357416),(852,1783483730447679532),(853,14942340130748496445506),(854,1819512527466643500),(855,1842030525603495980),(857,1126035161940942995),(858,3449141),(860,887312492833161380),(861,139102582915100),(862,80273342496875),(868,3547457),(869,3252549),(871,3006791),(872,3318085),(874,188022797295623),(875,756685010740740136),(876,125355600289832),(878,3023177),(879,3481929),(880,2941257),(882,1026900988382969956),(883,113260906021007),(884,14610298737421724516418),(885,900800198816596040),(886,864771401797632064),(887,1134987379439861884),(888,100615985537171),(889,139100301295668),(890,3449175),(891,33249297426092078395867158),(892,154487893975062),(894,1080944183911415920),(895,188026622500934),(896,963850593599782998),(901,1441187618913329169),(902,100065357119620),(904,12101960436988187844616),(905,1612398074985766950),(906,508963389050642505),(907,9335137996365948010692),(908,68009604521225754697244822),(910,33615920458638984961565922998374854480223581601833),(912,10921224649953329414185),(913,1035908187637710950),(917,3481969),(918,3481897),(919,4169459613798484279344),(921,1008886589873487968),(923,3449209),(924,8892375604550803497161),(928,810728206269186100),(929,657604719426961424),(930,3121473),(931,1265544484197007380),(933,153936526999557),(934,1134992872366907445),(937,108203325431501441642864647),(939,153934379515921),(940,1026930677478531177),(944,13208413748962577801223),(945,109960826789897),(948,896315842521899142),(949,10920940892388331913233),(954,1117012568181407864),(960,8560329705973257527462),(967,1324114368560160774),(971,9224493560170953719986),(978,711649014467035166),(985,111230030337156604477898832),(989,8781695141208258961583),(991,972895730301067399),(993,1085493418707771593),(995,75264118746180302954217619),(997,490279570148915054280358805576),(999,6004316231099598000573751083728900),(1000,1823994134915096582),(1002,633901773564567404400195633314),(1004,1035937876733272169),(1006,968379483134885918),(1008,10920940922624901677063),(1010,139101106602048),(1012,8486403092793753395252),(1013,1540287703248609299),(1015,51682885156884),(1017,1026940575633997924),(1023,1080990366486618164),(1030,11363487112520337170452),(1037,8855464075059792781364),(1044,72846304040972138493558980),(1050,1080989267109290089),(1057,13577348635934729969705),(1061,810733703222796349),(1067,193520556679241),(1072,138553766936697),(1073,16913301625),(1075,15302295673),(1077,8412616116501197168692),(1079,74357498236005667501957255),(1080,10920940892388331790341),(1081,10957874945921974403120),(1083,125908511432852),(1085,1116972980930379896),(1087,436900846270316552),(1093,11363487112520941248532),(1101,210013029638203),(1108,1139536056761974812),(1114,9335137994714801275044),(1119,1441187619047694365),(1124,9335083949869669785764),(1126,1157564208629153856),(1128,1008906928287907892),(1132,1540287703718486089),(1133,1080990366620917865),(1134,981897982156111924),(1135,2892057),(1136,18858385502),(1137,423386198426435592),(1138,824246153520529555),(1139,3383639),(1140,2810185),(1141,3416445),(1142,210014305050686),(1143,188022797295635),(1144,51682885156872),(1145,75264192600710592740270276),(1147,3383679),(1148,6936791021115222950025),(1149,972892981723308165),(1150,194071185047614),(1151,8744567407048492089396),(1152,1157564209166024768),(1153,977386680309317696),(1154,3416349),(1155,2892061),(1156,3137913),(1157,2531625),(1158,23019135070),(1159,123151745286196),(1160,210562987049040),(1161,27716730942),(1162,51681409089596),(1163,111225640025578959729721392),(1164,77380144848956864553672879),(1165,6510272582),(1166,3514721),(1167,436893148682616880),(1169,34155880939183128199897108),(1170,8523368657784919367830),(1171,53331683188767),(1172,3579091732649453518896),(1173,9335183037310225391812),(1174,47833118277663),(1175,60477502111792),(1176,792355980832859738610583740464),(1177,508965588745044016),(1178,34156213174255431560249392),(1179,1153060608666992819),(1180,139103522521141),(1181,262470492037476332793191841836),(1182,138553766936629),(1183,9076843046387410083975),(1184,436896997979619336),(1185,1720437186975481918),(1186,1085497268072390852),(1187,3416373),(1188,131957436063918),(1189,495447640419844144),(1190,51681409089584),(1191,9076770979995400429718),(1192,3088705),(1193,3383655),(1194,1044961022799618212),(1195,210022760693822),(1196,508963387104280624),(1197,53332622893078),(1198,1080989268317118505),(1199,10957834394281592782856),(1200,125357747929141),(1201,292766964349321236),(1202,118761685811348),(1203,626467786025566774630070681732),(1204,1441220604597764125),(1205,210012559908895),(1206,1044961022799585444),(1207,9076816018191838306482),(1208,124830151204892793897754711),(1209,227055661408326),(1210,139102046715944),(1211,188573828309086),(1212,76471790025011701868167220),(1213,175926222913567),(1214,3449161),(1216,3837359660480806305800),(1217,31435650401713008532832264),(1218,76171182117838041390874757),(1219,76171182117838041390874820),(1220,1139514621721690274),(1221,3449129),(1222,9150670547930928717944),(1223,851279847053607069),(1224,76473745681695617137934504),(1225,136903761772630),(1226,23690199102),(1227,136901277777972),(1228,9335160511064878760114),(1229,436900845264027708),(1230,193521630584905),(1231,10920940906132697063462),(1232,140754200363223),(1233,10920981438529343397926),(1234,210014305050718),(1235,4169459613798282952752),(1236,3137895),(1237,1121523316177813670),(1238,74357239914028594649227462),(1239,65894390187793823386845316),(1240,27649646686),(1241,972895730301067411),(1242,13355458647),(1243,3514697),(1244,9150553435095270719608),(1245,279803768023161519357078847496),(1246,1116972980930379877),(1247,1585406172088426524),(1248,119860593524918),(1249,5839003679),(1250,1085493418036633764),(1251,4503148070054836992469201363058833),(1252,153934379532305),(1253,136904231526496),(1254,18791718932),(1255,4169401049959085973524),(1256,12101573072442572193833),(1257,12101532526851584983081),(1258,19931512840),(1259,1135026966690889852),(1260,105565196853312),(1261,111225344864159680946511889),(1262,900812295524917382),(1263,13577312604388730921008),(1264,508960089105924104),(1265,18858385488),(1266,92368641007625),(1267,53331682820104),(1268,74357830281905344559308966),(1269,136902620913736),(1270,1135044007576961088),(1271,12101532540045925842961),(1272,23624147041),(1273,1035947774888738918),(1274,3449113),(1275,2629913),(1276,77380144799411771631329440),(1277,1035937873579024425),(1278,136903560536150),(1279,136903559659584),(1280,9445872513900143747260),(1281,1085493417432424617),(1282,508963389252026441),(1283,981897982156013608),(1284,139099495530524),(1285,8781690634858913120422),(1286,8892371100950437871782),(1287,1080973873006977129),(1288,792355980832859729808786325543),(1289,9298023808193663434908),(1290,99136086640987943144554504),(1291,71939277553794800009076881),(1292,9076870068535266418886),(1293,1135007172125007933),(1294,9298059818841827450941),(1295,1080973869852729385),(1296,544997683829129289),(1297,9076798002144061571143),(1298,2150190453584585897409895756611588),(1299,1157561459784024129),(1300,210013231210558),(1301,123314603042287727034376258),(1302,9261373529272213880982),(1303,153933574111237),(1304,130568157950968302156636208),(1305,1441214007528095785),(1306,1657386792460812336),(1307,1040457421494231173),(1308,3023129),(1309,6510329918),(1310,136352395337848),(1311,13909313428480787251208),(1312,23623114843),(1313,125357748953220),(1314,15302312057),(1315,7674638256168252850309),(1316,65289669037080275546341511),(1317,139104864895004),(1318,8412688190593211465860),(1319,28790497360),(1320,106394548897067363580035169),(1321,9150589481488032718968),(1322,76473708644070288323240056),(1323,28991823952),(1324,22951944223),(1325,981897982156210240),(1326,202864257908784),(1327,125357279060068),(1328,125359358943328),(1329,193521630584909),(1330,210030344020047),(1331,136354744500320),(1332,14905446628856040955950),(1333,136354743689336),(1334,25635987503),(1335,210013029539887),(1336,74960485212607560323203220),(1337,10920940921525859852293),(1338,3088737),(1339,1108007568553877654),(1340,1612345848115683335),(1341,9298127387684947132540),(1342,74960485212607560323072037),(1343,76471679385107147873460367),(1344,138553498476640),(1345,25636462686),(1346,9445872508951535780027),(1347,66527432982536),(1348,193520556646417),(1349,14905446628855839596585),(1350,108312969494662),(1351,1585320401457192977),(1352,127008023060630),(1353,111225344855152483302383633),(1354,508963389251969097),(1355,66527432982548),(1356,3837138962656104972296),(1357,109959283499049),(1358,423374103261962269),(1359,544992733879042096),(1360,74356870862035935812698271),(1361,76170591758970140002320532),(1362,72845418376549429549342860),(1363,9335137994714465509540),(1364,1040457421158785193),(1365,609136020532996765652469596294),(1366,8892375605650314944687),(1367,981902380337037398),(1368,8892402627796626940069),(1369,7969961829224622252167),(1370,999917878961578119),(1371,140754200355017),(1372,7969930299079226695813),(1373,136902084042816),(1374,210014103625815),(1375,68009715161141307633746065),(1376,8892375604550803300525),(1377,1139503075641204841),(1378,1085497268072390820),(1379,1062977070912282825),(1380,1121526065091354820),(1381,1108004270018969750),(1382,815243901531111464),(1383,616566683931880379303698219143),(1384,1121527164602982497),(1385,6198813155830516449320),(1386,227054990180374),(1387,1035925232349929606),(1388,127008962584740),(1389,9224480049372071608498),(1390,15301369909),(1391,609136625549358436973267959942),(1392,71335183677961894102442152),(1393,8781695141208057897161),(1394,13909313446075121041416),(1395,1031443076018151572),(1396,8523368657784919343254),(1397,70126147164355531113824388),(1398,70126220906306276448305288),(1399,77379554490087314904318097),(1400,9076770979996205965462),(1401,153937466613768),(1402,1153058409375654104),(1403,118761350340756),(1404,106696263910673356277162071),(1405,1441187619047546897),(1406,1153058410315186401),(1407,1153058409979633880),(1408,1153058409308528856),(1409,238048629997616),(1410,77379554490087314971418769),(1411,9076798002144061571207),(1412,8191327264457945768071),(1413,136904097587335),(1414,1121528813937500375),(1415,9335137996365948010660),(1416,71637304344289428509073540),(1417,153936527015953),(1418,123158255804512),(1419,188022998622275),(1420,1720437186975506519),(1421,8191210140627843072015),(1422,74357129229057803783684231),(1423,27649843304),(1424,77380144848956864553558185),(1425,1031443075413737619),(1426,9150409306713055330424),(1427,1121528814003314741),(1428,1135039063399170237),(1429,2695489),(1430,1153058410315186377),(1431,111225344864159681416273961),(1432,495449291633590334),(1433,616563963369094323334083297414),(1434,8560320693277115883718),(1435,9335174030110970544343),(1436,70126220906302428560302216),(1437,67405584369311056089612424),(1438,193520556761119),(1439,9187514498681872695496),(1440,9076798003793396162710),(1441,1062977070777917636),(1442,70126147096801536703266948),(1443,7932955736241568268438),(1444,1008928925903593630),(1445,1139536611148849264),(1446,1035953270835585129),(1447,591805464962424588981524570308),(1448,887308094182588581),(1449,596758434119240263244606505128),(1450,549700692145365843807275499662),(1451,206716307120201),(1452,99516138307731),(1453,139104327958556),(1454,1139542654636695573),(1455,139101643276316),(1456,9335137994716479037636),(1457,53332152598548),(1458,153937466695687),(1459,8412679160296561352741),(1460,4169432588350818664456),(1461,9298059812248247607377),(1462,111225344864159682557190192),(1463,136904230830144),(1464,1008926177124515936),(1465,262470492037476332790507159556),(1466,999917878961954963),(1467,188022327468105),(1468,74357719596934552016576681),(1469,6510272534),(1470,9335137994716478775460),(1471,111225640025578960065265737),(1472,227056735281214),(1473,13577348635934797389872),(1474,9335137995816191828137),(1475,574473699433001609407595872390),(1476,1062975419631083653),(1477,76171182117838040384241860),(1478,1112516666678870180),(1479,193521630584849),(1480,1080990361453142057),(1481,14610321264217631965228),(1482,9076870067983295602854),(1483,436900845264011312),(1484,15089914069593136472110),(1485,1860043277261791305),(1486,14905446628856040898589),(1487,9150661540731674001528),(1488,14093821435703147896863),(1489,10920940906132697063460),(1490,4888635188480499354405059534512278),(1491,62129319977047),(1492,2693517401725944012820),(1493,99135754568056224639754248),(1494,34156213156237184156049425),(1495,75264487748623468070289505),(1496,23689609236),(1497,1121528814003601508),(1498,1121524412534521928),(1499,1139536614974398628),(1500,436896997979709460),(1501,1387212592636002324),(1502,16711688244),(1503,136902083084340),(1504,136354475016245),(1505,8560320698774204096645),(1506,9445818463007429492847),(1507,1026913082138239049),(1508,8855247895680609230900),(1509,8855473075661977755750),(1510,74357793388417197140197542),(1511,981897982156275784),(1512,106115020161064),(1513,633901773564567400001813487778),(1514,3837138962656104972305),(1515,100066161860671),(1516,9187509973085166887009),(1517,51682885574663),(1518,16039813214),(1519,3579091732649990234132),(1520,123157382897760),(1521,4169401061504159391764),(1522,111225344837133135849709616),(1523,210562986991686),(1524,136901278638132),(1525,472934592233062487),(1526,9335137994716478873769),(1527,153936526999569),(1528,111225344864159680141066285),(1530,84633367599133480162197526),(1531,51682885140499),(1532,1139547611097522392),(1533,124809201172684),(1534,8412471989218493407262),(1535,8486511172590022500448),(1536,1080956277666685031),(1537,8855446054064213532768),(1538,8855473082259047522356),(1539,136354743648309),(1540,136354744139896),(1541,89464347867006408698503176),(1542,125908712800453),(1543,8412526037910505988148),(1544,139103254085660),(1545,16979329052),(1548,125354794983452)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2665516,get4 s2665516 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2665516 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x134e17e82d71515 0x65436386a1133e 0x239c47b897102c6 0x134e26983008b1b) (w 0x1c3a2c6c58d0d7e 0x12dc0eb8a8b1606 0x1f442c682b7055a 0x1ac60788f101d6)) (q (w 0xa0c40b87f70ada 0x20644138815177a 0x17ec17585370926 0x31c0e6882b17f2) (w 0x208424387790196 0x5cc018855f08f2 0x1ac295863c8063 0x1b2435181c882e7))) (q (q (w 0x274421584ba8393 0x5cc0e486e30e1e 0x14ac03583e7045e 0x7362db810682e7) (w 0x157e5ab8a751339 0x1636239848311b9 0x17421980411375 0x8bc494405d867e)) (q (w 0x179c469433f87ce 0x8bc119875a8c7b 0x22de2f3887a8dc7 0x97a478cbc11041) (w 0x2b9a47ac1bf1216 0x15d419385451686 0x248606687ee9217 0x223a35cc6b909c5)))) (q (q (q (w 0x2cb2494c76f00ce 0x17b4458497f8a9e 0x19c633881089377 0x172c2e183c90015) (w 0x280416383030322 0x108426e84e50baa 0x264423984830c0e 0xb1e2b285750a86)) (q (w 0x422181c9910c0d 0xacc06687478e8e 0x19de33b836c9323 0x171a55dc2871575) (w 0x1ac5794b0387a6 0x1d9a5e0c88f1687 0x88c11685c707f6 0x30562f2880697e7))) (q (q (w 0x305e239848316e1 0x37a60dc2791089 0x5e44c84c1d816e 0x30861ce8314983f) (w 0x2e444468515110d 0x92624f82489723 0x308e0e8823b004d 0x302a612c22505fd)) (q (w 0xb5c45f4c0b80d2 0x309e24981ee917f 0x17944518885178e 0x179c52f8822978f) (w 0xd12429c5e510a6 0x8342c980430d9e 0x6c4314891b12b6 0x23dc39b85fd0a32))))) (q (q (q (q (w 0x1fcc38187070766 0x124c2398483096e 0xd842d285e5100e 0x2fdc1cb4345978e) (w 0xb6c61243978fa2 0xd161a28a608d9f 0xb140d88bd31789 0x179c2fe87f70a16)) (q (w 0x15d425b87070e6e 0xd143fd84930f7a 0x2ac0ff802692b7 0xb145a9882494bf) (w 0x16542e14b538aea 0x1f545e987d9179e 0x11cc24185e716a6 0x146429681f91586))) (q (q (w 0x15d44ad8c270a16 0x2f1431241f9868a 0x23dc39b85fd0a16 0x2e5c38187070446) (w 0x1f561548493096e 0xcdc19384ff0fb1 0x17f4285891b09ba 0x6c438385890e6e)) (q (w 0x17544adc493096e 0x7e43ea8a010b9a 0x23c20fcc3450aea 0x1f560fc85fb162a) (w 0x220a478c23b03c5 0x142c29685c107e6 0x16645f98a9f16a7 0xaa460b8be11312)))) (q (q (q (w 0x20143ed83450aea 0x2f160fc87d510a2 0x20145ff859516a5 0x20ec173827696a7) (w 0x1eac0ca82ff05a6 0x23dc5f9896b0372 0x1cd42cc86c90d46 0x62c2fe81e30e7e)) (q (w 0x208435c8171031e 0x176460b8b530bce 0x280454285cd0baa 0x20143ea8851178a) (w 0xd142ba81f90fb6 0x124c28e81ee83f3 0x14a4613434583f2 0x179c5e887f68a3b))) (q (q (w 0x2d4e0d586fc8fab 0x2f161178529153d 0x2be25e3c7151011 0x185c21d86b316a6) (w 0x21142fb80311786 0x2f2c19384cb09ba 0x309c2858c01141e 0x13fa57cc34503f2)) (q (w 0x6c43fc85890bee 0x132c24989750692 0x142c6008a0f1796 0xd1457c851d184e) (w 0xb145f0434583f2 0x300c54f451d868a 0x1474428822f0552 0xd1440281f91156)))))) (q (q (q (q (q (w 0x2a7e1a583828a3b 0x243a57cc34514c1 0x2d4e1a2890f8bce 0x2e7431186d5072d) (w 0xbfc36783010b56 0x1b2433e88e70e56 0x17f439f87350e76 0x8bc45388650ace)) (q (w 0xb9c35185608dab 0x17f43d5873f05da 0x62c0c7883b1386 0x17542ec86b902e2) (w 0x208436a86210b9a 0x147460187db0bce 0x7e44558b53045e 0x304457c8345100a))) (q (q (w 0x6409341f9868a 0x1a1c33e80cb0212 0x18c18e8a148033 0x49e02f8a2e80c7) (w 0x2992173c05f0c8d 0x210c463431d91ee 0x2460488c22868b 0x10bc2c981cf0e49)) (q (w 0x23dc36781270c4a 0x1c0c364867d11ce 0x1464249843b0e1e 0xed45f3442f984e) (w 0xed624984bb14ca 0x1c0c47388f70779 0xed62178493076a 0x21a44298c15057a)))) (q (q (q (w 0xc021dec5e50b4a 0x190a217c2b70452 0x17ec42982f7077a 0xc21dec4b303f2) (w 0x1fe40ee880904f2 0x10a435385fd0e6a 0x7e43fd8635101e 0x2f44018451d8966)) (q (w 0x18d428e8c011796 0x147625981f90ff6 0x164a2b0c4931735 0x2152106c625041a) (w 0x18d42ba884d158e 0x2f2c60d80308b27 0x1464296859310b2 0x1474613850b0a52))) (q (q (w 0x14761de84b303f2 0x281a2c9c6450d99 0x138a2ecc40107ea 0x124c0ee46478bb6) (w 0x210e0b88ac48dab 0x132c3fc85f712b5 0x2022429c3610fb2 0xc9c26e84cb17d6)) (q (w 0x309c28588531002 0x1e0a429c3bd0aea 0x1e2a4adc85f076a 0x1374265886d076a) (w 0x1464285895b064e 0x309c28e88530a5a 0x121c1de85750b4a 0xef60088314876b))))) (q (q (q (q (w 0x7e42fd83b50c85 0x124c28e82f70966 0x14762c58abc876b 0x1eca429c6351641) (w 0xc823d9c55b0aba 0x7e1b68369003e 0x2ce24adca750bf9 0x32432a4a2f87ea)) (q (w 0xc9c1c04655819e 0x15344b64a658a9a 0x2af62f38c0494eb 0x2b1e4228527106d) (w 0x2a9a57cc3271169 0x2d3441b8187064e 0x309c1da84e70a2e 0x2e1441e4aa786c6))) (q (q (w 0xed4553883f0bca 0xc9c41b4aa786c6 0x211441a8aa90a4e 0xed41b18aa711b6) (w 0xc5c26e4363984e 0x54606800b0022 0x170c23983a50792 0x15d4121863510a6)) (q (w 0x9ec13f89d88487 0xc241ac363076a 0x9ec433485384f6 0x207246dc363076a) (w 0x179c4ecc8250a2e 0x70413b4aa7984e 0xbb434d85dd0b9e 0x13742f389c30f3a)))) (q (q (q (w 0xc9c5c48a03116a 0xd8c613850b154e 0x236c5a58575106a 0xed413d83b50b4a) (w 0xd8c13d803106c6 0x5bc53a469b876a 0x9ec55e483582d2 0x1a6c1b18c27076a)) (q (w 0x2b640c380308d37 0xd8c429869a91b7 0xed65308363876a 0xc1a34dc33d13a5) (w 0x49c5b94853818a 0x2364218849b01d6 0xdac1d089bf16ee 0x247403587eb052e))) (q (q (w 0x1cf433e88e7136e 0x17f419e873f0e6a 0x201445388651106 0x394081443186c6) (w 0x2a2c46cc7d10ca6 0x1b241db830105ae 0x274e2fe873f0cfa 0x1f84451817115f1)) (q (w 0x1cfc35183630ea6 0x1d4e2fe873512a6 0x1b3c4e988d91739 0x24743a989bf024e) (w 0x1cfc39e86c90cfa 0x2ffc46684310bfa 0x229c45281f9100a 0x10c623c836310ca))))))) (q (q (q (q (q (q (w 0x2e723a9c1cf0da5 0x11e440248cd8fa2 0x26fe58a882091b3 0x289c4e9c363121d) (w 0x10c621881f90bf6 0x280e1c3804b06f9 0x10c2513c0f504ed 0xa143e0443188f2)) (q (w 0x2a9e56a8b1e94c3 0x2aa61f983ff0015 0xd0e075834315a9 0x208455ec27b1075) (w 0x205256ac3630bce 0x71c1c34af984fe 0x19243e8874a962b 0x2b52324c6930d2e))) (q (q (w 0x1daa218c43108f2 0xc421846938462 0xed623c83b48ed7 0x2bc055804513b9) (w 0x2ae1178ba2808b 0x2be3e8874b0ca5 0x289a3a5c5e50dc9 0x9ac0e549dd8356)) (q (w 0x199c4c48a7c944f 0x384075864905b2 0x17ec1838107018e 0x1a8c33e82f709ce) (w 0x1ac29685fd0e7e 0x1eac41d8c11049a 0x2194218806b15e6 0x1cfc33e876b0fb6)))) (q (q (q (w 0x201429689d30bfa 0x201442983631106 0x1daa16cc3631106 0xb661b182d9157a) (w 0xd8e0c7833309c5 0x7e216cc47905b1 0xc9c26e88db0c36 0x10c416c84cb0a66)) (q (w 0x216a0fcc479076a 0x216216cc62d0c6a 0x7e460443b58e2a 0x234c31b87148863) (w 0x18de16c888f1186 0x124c42a83b51099 0x18dc4808631076b 0xb1c040463785b2))) (q (q (w 0x19260fc8c06858f 0x2162333ca951089 0xb1c3338281152a 0xdc40fc86370c92) (w 0x2154140883e858f 0xb1e0fc82c71186 0xb1c447825d1099 0x265c41642c783f2)) (q (w 0x273a163c1f9058e 0x1944358417382e6 0x1b6c1b54235846a 0x73c3698b9b0642) (w 0x1ac28d833d02ee 0x73c4c882bc839f 0x124c4c188e307c6 0x146c03585ed10d2))))) (q (q (q (q (w 0xdc436c89bb067a 0x246a0e7c961058e 0x11e40e788210fd2 0xaf648d88ac839f) (w 0x246a163c33d03f2 0xb1c4e58371867a 0xf740a242c7839e 0x73c13e883e828b)) (q (w 0xb1e16381f91186 0x73a31bc2d71275 0xb1c0fc888f13d6 0x7e451e41cf88f2) (w 0x192637c8106858f 0x18145ce81d71335 0x19f435186cf072e 0x3ac25b870f0d92))) (q (q (w 0x216c249806b0c92 0x14944658879058e 0x121c3c988111172 0x7e4447843103f2) (w 0x15ac0888460858f 0x17403185b10c9a 0x239c4be872b0d52 0x1c242c782b7055a)) (q (w 0x60419f87030e0e 0xf0c24983e70976 0x22b202ec525045e 0xd92031c1f9058e) (w 0x12ec4c187030672 0x1c0a088c4930a4a 0x2e7417e42c786ca 0x8940a243658d9e)))) (q (q (q (w 0x181442b84bb1482 0x23dc4c5891d037e 0x149435f86c30d8e 0x1aac0eb8364828b) (w 0xf741f182c71482 0x44621784930222 0x239c47b817b02c5 0x124c35f86c7028a)) (q (w 0x1922088c11100d6 0x4443bd414580d6 0x1ac072883d1082 0x139c088c1451066) (w 0x20dc018827d0b4a 0xc413e84870ff2 0xc413e883b039e 0x6fa0a2c063039e))) (q (q (w 0x8bc50a85b109a2 0x1cac36f872d07ce 0x210402e877a82c7 0x1764198837107a) (w 0x17602e81111119 0x18c0e789cb0061 0x9f402e87f88223 0x73c2738031090e)) (q (w 0x17603181450222 0x18c02e8abb0061 0x268a02ec479039e 0x19ec39686c71422) (w 0x1412031c22f0cf2 0x1eca088c34d0a82 0x10f20a2c8c707ce 0x233a0bdc4150892)))))) (q (q (q (q (q (w 0x179c41341cf8bc6 0x52c53f8246844b 0x165450c424785d2 0x17ac13e8826858f) (w 0x11e446781cf1196 0x3ec35e41cf9082 0x2e14463436581e6 0x145c293880b117a)) (q (w 0x26bc22144318a5a 0x120c225847306ca 0x10542fc87e7021e 0x6ec42188bc86cb) (w 0x9dc19b819509da 0x202c07c806b088e 0xb4c13d85750f62 0x189c0a2848b0932))) (q (q (w 0x254c47b872b1506 0x1cfc39a873b0d46 0xd9444484310bfa 0x179446788b3082a) (w 0x157413e88cb0bc6 0x229c12688990bf2 0x89642081cf044a 0x12643d880f90405)) (q (w 0x15740d843658916 0x11862f588ce8863 0xd9646583650861 0x10c611785151269) (w 0x73c453822506c9 0x13fa0e7c8411132 0x2dd41af42258a7a 0xa41ca84630732)))) (q (q (q (w 0xdf41c384890096 0x5bc2ed85b915ce 0x2b644b689c509ca 0x15dc24444d1864e) (w 0x2b9c2ed841709ba 0x168c5584541864e 0x15ae0e8838b07fe 0x2ac42048161012d)) (q (w 0x12241ca84630b46 0x6bc13b82f50ad6 0x2e40e885791592 0x6440068255016e) (w 0xa34268803301be 0x64204bc541064e 0x2e3426e80330af2 0x150419380970b9e))) (q (q (w 0x80c3cb835e812f 0x12241ca846308ca 0xc4c20c80b70176 0xdf41c380770096) (w 0x150419385b90aee 0x110205cc8350c72 0xffc00a835f08c6 0x2dc1c18387078a)) (q (w 0x61c06f81c7001a 0x137427285cf0bb6 0xc9c05c8b891592 0x25a05cc6390a82) (w 0xc9c31d84e504d6 0x25e05c86390a82 0x2e6457863911a9 0x78a17ac5eb1025))))) (q (q (q (q (w 0x147c2d544d18482 0x173c4c345418ad2 0x181613a85008b1f 0xdb2324c1f9109d) (w 0x19f44db81070af6 0xbc22bdc73f0e7a 0x5bc2f042f1843a 0x15413b465182da)) (q (w 0x1ac60fc87d68ccf 0x10f236dc5ed1129 0xf3c2e346f9868e 0x137c0fd839a8ed7) (w 0x129c22786f883f7 0x14240b5868a8df3 0x1d8c400468b8996 0x2424313476393ca))) (q (q (w 0x1ece2538aee8f63 0x28b23f3c5e70e81 0x153427248358b9a 0x3cc1884843864e) (w 0x6c081485381f6 0x2c9413b401b820e 0x14c427f4869849a 0xb4244ac5ef0996)) (q (w 0x13c209ac135053a 0x1d84083803d007e 0xc4c18a843c807b 0xa762f686e4807f) (w 0x1bbc3918b850dad 0x1d0428b852d0dfa 0x179c2fe8b570bc6 0x1d8631f85ca89e3)))) (q (q (q (w 0x15ca46dc5e30ddd 0x1a7a2b9c6af0e3e 0x14c4270471f8566 0x242611781e09203) (w 0x246e0b5816f0a09 0x265e3eb85f5069a 0x2baa4e5c1f9103d 0x1ac54349d38a86)) (q (w 0x282a4f5c6d71586 0x1b92505c16f02d6 0x2ebc4d54a118bd2 0x1b5a50ac1d902d6) (w 0x14c41ef4a2d845e 0x29f62ba8ac487bf 0x5bc0b5800f15bd 0x2a1e2f187f494ff))) (q (q (w 0xeda152c2a50941 0x1ec42fe44a18576 0x282e1a68a0a8f63 0x2aee0b7816909bd) (w 0xda61dc833b06d1 0xe7255ec57f09c5 0x15d42714ac38836 0x25b2562c16f02d2)) (q (w 0x2b560b781690a8a 0xd72511c48b1445 0x17a43fa4adf878a 0x2bbe28584ec95d7) (w 0x25560b7816912a9 0x161252eca5d16d9 0xbfa4aac4df12aa 0x2c7e11789d11656)))))))) (q (q (q (q (q (q (q (w 0x21ea590c26103ad 0x3c00980090abe 0xd4c56185869673 0x3c00480130a12) (w 0x29722c3c16f02d6 0x1c341418a2d945a 0x3c00480130a26 0x157c3f887230b16)) (q (w 0x297600780130012 0x14fc19b8b1f0dad 0x2400985010a12 0x2b0e0b7816b001e) (w 0x4c285853f1459 0x246a516c00f0012 0x2b0c2c48a2d0c32 0x124c38085f114ba))) (q (q (w 0x3c00480130b4a 0x28b62af87f103b2 0x255e2f789571585 0x23dc4ab89430e45) (w 0x4c51684bb0e06 0x1fc41f3800f0012 0x2e0435f455f8abe 0x1c34550879892af)) (q (w 0x240b6801305ba 0x1e66169816b001e 0x157c59c87e30bde 0x58c384899c945b) (w 0x14c436b86e500d6 0x28b453f8b330a16 0x2400987e30bde 0xd840b7816b001e)))) (q (q (q (w 0x1e623f1ca951672 0x243f187010be2 0x157c59c800f0026 0x1e6614587bc8abf) (w 0x5bc0b481d312a9 0x1f8e2f1887a83a7 0x157c3e482870f81 0x1c8a4aaca210fe2)) (q (w 0x274419b89ab03ba 0x5ac00780090026 0x1c0c383897d0f32 0x157c3e483e7096a) (w 0x4c14e8a210fe2 0x7764aa800f0012 0x10542f880c30ca1 0x2400984930e02))) (q (q (w 0x1f8c0ee81df001e 0x1fd400780090026 0x1f04235826c8f33 0x19441ca860e88d7) (w 0x10540ef85f1167e 0x14d407089ea92ab 0x161c30c891b088e 0x169450a85f510f6)) (q (w 0x5a45db848b03b2 0x1c0420a879902de 0x4c00481dd0926 0x179c53049eb801e) (w 0x2dfc2b38abb0aae 0x17ec2fe873b0e56 0x1f241f383610b4a 0x1c8c2c585130abe))))) (q (q (q (q (w 0x3c004801313d6 0x2bbc37089d08a27 0x10f42a583370dae 0x17c422686311342) (w 0x1c8c2c585130fe2 0x124c380841513d6 0x1f2400780090026 0x1e640ee848b0abe)) (q (w 0x268414585548a27 0x124c38089bd0c62 0x7743cc85130dca 0x16941b0855f0f92) (w 0x155600780090026 0x4c00485130e95 0x120c2c34513801e 0x1fc4226843d0c32))) (q (q (w 0x10542aa85f50a26 0x16943cc84930e02 0x76400780090026 0x28a0eec1dd0916) (w 0xf4c18445138b16 0x122c0d845559416 0x1f4c2aa87230b16 0x3c004801303ba)) (q (w 0x155e1f68a4e8363 0x285c2fe87430e7a 0x10f421f85f901fa 0x1c8c2cf85110362) (w 0x7642d283470aaa 0x10540ee87d30896 0x4c00481f90e02 0x11cc1ce41b1801e)))) (q (q (q (w 0x2443d84830362 0x21ec543800f0026 0x6c600780090026 0x25b21cec54903a5) (w 0x5bc0b487df0a92 0x17b40d881dd0fa6 0x155613e870c83bb 0x6c400780130012)) (q (w 0x2a620d8c1dd0f82 0x190457a41dd845e 0x2554251860e8abf 0x17c420a865103be) (w 0x1946140870c83bf 0x1b86009800f0012 0x2f321efc5ef07bd 0x7640b7816b0b4a))) (q (q (w 0x11f42c347438bde 0x17bc27a85e90fea 0xf7c37287430a7a 0x5bc0ec81b10fb6) (w 0x2400985a502d6 0x129c0bd447d801e 0x17bc28481d90b42 0x169423e816b02de)) (q (w 0x1f020bdc1b10fb6 0x2400985eb0aaa 0x2ccc02e447d801e 0xf7c23e87f508b6) (w 0x5bc0b5800f0b4a 0x1f5c0d887db03b2 0xaec235416b82f6 0x3c0b682a9056a)))))) (q (q (q (q (q (w 0x15c4218416f82d2 0xb6c1e1817b8936 0x78419e871505ae 0x5bc0ef87d70b16) (w 0x142c2a586d7045e 0x1f7c1ce81d30dd6 0x1f342d287f515d6 0x1b8437681b10fb6)) (q (w 0x24009816b0e46 0x6c43ed8479001e 0x6c423c87da82d7 0x3c0b587e282df) (w 0x5bc3fa80090026 0x5be119830082d7 0x10f20d8c0f9138d 0x1baa0e9c5f108a2))) (q (q (w 0x110c245844b1442 0x5ac18a8313088e 0x12c4226803e83b3 0x5ac1c983990966) (w 0x2574390439d8be2 0x89444a85090dd6 0x1b0c39185891316 0x8bc17f89591296)) (q (w 0x5ac18983170b4a 0x89414186d6844b 0xe745b881d30916 0xc4c1cc87a505ba) (w 0x5ac18a838d0726 0x113422141d38be2 0xc5418981d301f2 0x74e38685f102d6)))) (q (q (q (w 0x18ac391858916f1 0x5ac18983171286 0x17f428887ca844b 0x8943a7873716ae) (w 0xc4c4a6822f0dae 0x11245b8422582d6 0xfc07c87a50932 0xc4c1cc848b088e)) (q (w 0x5ac18a838d0726 0x2dc21cec70d0bf2 0x3e422384a903b2 0xe7411282dd0f4a) (w 0xe341c983130732 0x74c43d816b062a 0x1c320e9c70d0bf2 0x8642d041d98bf2))) (q (q (w 0x109a112c50509fe 0x9e4386439d889a 0xe641c981d314b6 0xf7e3f3816b071a) (w 0xf7c218c6510ee9 0xe641c981d314b6 0x21ea0e9c16b071a 0x15244c343df91b6)) (q (w 0x1fcc2a4896688d7 0xc5c2f586ef0bda 0xe4c0d9825b0622 0x22dc0b58399071a) (w 0xe341c98399179e 0x1e4207447d82d6 0xa7227ac37d0706 0xc442d284f50a9a))))) (q (q (q (q (w 0xe4c1cc8bcf0626 0x11f436b816b071a 0x15c62f586ee89eb 0x13d627a858788f2) (w 0x1fcc0fc854d130d 0x13d422c85ed10f6 0x2abc18883170b4a 0xe4c1cc8bcf03a6)) (q (w 0x11f436b816b071a 0x13d60fc88da88fb 0x178c3ba846b1421 0xe4c1cc8bcf0c22) (w 0xc5c0b58311071a 0x15543ba462b8b4a 0x2abc31586ef03f2 0xe341c9839903a6))) (q (q (w 0x11f623e874102d6 0x161e2aa85870e81 0x17bc11285310539 0xc5c2d28a950e46) (w 0x2abc2aa87410626 0xe4c2c38b7103a6 0x11f40b58399071a 0x74c27a8aae8aab)) (q (w 0x5ac1cc838d0726 0x522aac55510f6 0x132c1a985e108da 0x41c00181088b0f) (w 0x13842978b288007 0x63c1b1827914e2 0x18ae265827b0666 0x180e133860309c5)))) (q (q (q (w 0x19465ac84190545 0x78c345859b061d 0x1b862fb87f10c16 0x135c31084790c85) (w 0x21ec0d585050a5e 0x63c26586e10d66 0xa442fb82670316 0xbb443446e1830e)) (q (w 0x8bc12c47218fe2 0x2f04469806b0cf2 0x142c299852f111e 0x1cde4e187b684b3) (w 0x227a3a1c06b0491 0x24b23a7c85b1386 0x10041c047998446 0x1dbc1938533130e))) (q (q (w 0x15c0358065111e 0x1b0c4fa84cb020e 0x1e96469822f0602 0xdf41d3c3a7130d) (w 0x1a5c3c7817e8f97 0x39432286530d1a 0x42408380410042 0x14ac035899f037e)) (q (w 0x1d145194021845e 0x109a322c2bb0c26 0x6fa19acaf7066a 0xd4c163468d93aa) (w 0x7c40fe81668e8b 0xc9c5a2416783a2 0x1e3e2bb84dc83e3 0x2d020f8c1f115cd))))))) (q (q (q (q (q (q (w 0x4e438547cd895a 0x10541ce413987d2 0xd4019839c8faf 0xf346064035882a) (w 0x105409f844308c6 0xf4c21e413f8bea 0x10fa1cec5f509fe 0x19323edc3cf07a6)) (q (w 0x1f7e02d80610162 0x10602d8041020d 0x1f9e245806b0af5 0x2a028c0510359) (w 0x26b20d6c48508ea 0x4323f9c5f506a6 0x14b45d1410d8832 0x22de1d0832090d3))) (q (q (w 0x240246dc4a31681 0x176c27049018996 0x1164193854915ce 0x150c31683029287) (w 0x114c2a78b368607 0x26b62f6882e92ab 0x26f61c583950911 0x207a4eac5491669)) (q (w 0x2a4f5c34d0062 0x4b24d7c9af068e 0x614088874104ae 0x132c51b81a50bea) (w 0x142c40d8bc9180a 0xf1c1d288dc8223 0x8bc0c0412d88c6 0x12ec46f841e84af)))) (q (q (q (w 0x282e2f488229037 0x282a50ac46f11b9 0x28b640e8a178a92 0xfe620283f911b9) (w 0x2cb204cc21f0131 0x9d440a421f8aa6 0x28c2c484058826 0xcdc4a782768147)) (q (w 0x104e27784ed032a 0x253e11782dd125d 0xe5a51bc479105d 0x1c0c5ce867d0686) (w 0x12dc5cb83438e1e 0x16343bc84af103e 0x122c4a582db090e 0x20ac11788271032))) (q (q (w 0x2e5c1a18778872f 0x252c16d8487096e 0xe5c101881f0926 0x8bc41788271032) (w 0x2ae43ae43439056 0x95c5d6833707b6 0x207c23e84930dee 0x38407c80f501de)) (q (w 0x110a12bc515103a 0x120c53b84ad135e 0x95c1a14397882a 0x17ec1758a371042) (w 0x20ac40b87ff051a 0x25fa12bc8250fee 0x3e41cb43438c5a 0x95c018881f072f))))) (q (q (q (q (w 0xd0c2fd82eb0f82 0x20bc40e828d0be6 0x20840518a9084af 0x116c29e89eb103e) (w 0x28e40e882f0062 0x1e7405187ff129d 0xd0c415822f04ae 0x2074417828d0be6)) (q (w 0x2fa45de88170fee 0x209212bc3710147 0x95e41782570062 0x11f63ce80f91029) (w 0x2fba37bc4991475 0x19da4f5c3e913c6 0x80c21e80e1066e 0x28de20a844d0be2))) (q (q (w 0x122c40d85b31305 0x20ac29583e7146e 0x113420a80a300d6 0x207c2f88be90fee) (w 0x1406f4a3784ae 0x1f1c1ae8221149f 0x11342f8844315e2 0x57c01747c7882a)) (q (w 0x2ef460e802901f2 0xf443ae87d7102a 0xdac1ae83e90632 0xcdc0298adf052e) (w 0x2cdc285806b0966 0x38420f86790dbe 0x2fe418184730f8e 0x11340518361146e)))) (q (q (q (w 0x95c40f8be90fee 0x19f43878a51105e 0x11cc3e380e1083e 0x105451b8bf90606) (w 0x28c1b0882f089a 0x1fdc12b881f0be2 0xbe417848717d2 0x1cba051c0f90519)) (q (w 0xf9c0afc22f0b16 0xfdc20188dc84af 0x20bc01786f28607 0xfde16e8958805f) (w 0x11c43d9847f11b9 0x282c017440382b6 0x1bce2f4802e88e3 0x12a41ed8b050eb9))) (q (q (w 0x1cac3ce8b2f13b6 0x25a40f086c505ba 0x1ece11787791096 0x27405181531635) (w 0xb7424586690f3a 0x25644d3873105a6 0x100c3ae83eb13b6 0x1ac11787ff0f66)) (q (w 0x181c412854b0fee 0xbc2d284711602 0x208a1f5c8170be2 0xbc2f486070a86) (w 0xfae2f883eb1056 0x2372201cb011415 0x17c420a84770df2 0x63430084de8e63)))))) (q (q (q (q (q (w 0x176c1aa82ed007e 0x110421f871911ba 0x11fc26488db007f 0x25ec3ce815301f2) (w 0x2dd436489690ef2 0x208c2b3875507b6 0x86c4d289a7102a 0x17c401787c10bd2)) (q (w 0x14542d287ff08a2 0x6363fb822f104a 0x11fc264845f007d 0x208c1528b7501f2) (w 0x20542b3856f07b6 0x16ac2d785410722 0x20643e087510e56 0x10a401784b3104e))) (q (q (w 0x16943ff84510be2 0x1fdc11788250a2a 0xfe3ce8153031a 0x3e421f847f0e31) (w 0x23b20c6c2d3102a 0x2094228818d007e 0x3e4209403f8f3a 0x1afc40a82d312a6)) (q (w 0x1de4425896903c2 0x17c4017879d007e 0x14542d287ff08a2 0xfdc3fb822f104a) (w 0xfe3fb8825045e 0x197a0c6c54b1415 0x20ba10dc5f901f2 0x278c20f42a58bc6)))) (q (q (q (w 0xfde2a186068723 0x282a209cbbd1059 0xf9c1c8445f8a86 0x46608c88dc8723) (w 0x2f4a23fc9cb0549 0x285211cc239057e 0x11dc46e42bf88ee 0x15063f982be8993)) (q (w 0x2ec22084690bc1 0x2fc2f040bb816e 0x2ec2138465027e 0x2ee26585f5082a) (w 0x251205fc5f50e89 0x11a6606813f8aee 0x1d0405d80bf11ba 0x1fdc41581a50312))) (q (q (w 0x276429685270996 0x15be28587c1103a 0xc241a6812d06f9 0x1d165d884bc8c03) (w 0x1f0c3a8c58d0549 0x15bc1938601180a 0xa922b7c8670a16 0x145c290842112f2)) (q (w 0x15bc225881d0a4e 0x150620a85408adf 0x24ea3d9c4991441 0x11242a047c794de) (w 0x1fce42988148a83 0xdac19b843f0f82 0x15bc2fe873d136e 0x1712476c06b0632))))) (q (q (q (q (w 0x253447f82238446 0xf1c3ce82dd0bc6 0x169424584af07a6 0x3e42fc84469277) (w 0x26963ce881512f3 0x16241e786250932 0x1d7412283fb0b8a 0x1cf447b89b713de)) (q (w 0x11e441085fd0e6a 0x207449d8319082a 0x15bc2678547064e 0x2661eb80989277) (w 0x269e030805b0c99 0xfcc4108111059d 0x4464e583db07e2 0x276443585f51431))) (q (q (w 0xb3c410486b8a16 0xf14088886b08f2 0x16344e583db0792 0x100c4124111854a) (w 0x1d7440e823303ea 0xc0c1fc83f11056 0x130426283a511ba 0x20b40178413102e)) (q (w 0xfaa0fac46f0222 0xfc440e86070a16 0x207c2f8846f11ba 0x104c41683a503ea) (w 0x208426084c50222 0x444226882c83eb 0xc0e493847c8467 0xf6c2f882331682)))) (q (q (q (w 0x205c0fa882d025a 0x582119c1110826 0x5240a680a108ea 0x18a41698b7b01c2) (w 0x249c381879d11ee 0x8cc40f84930972 0x7d4259812d07b6 0x4442338413102e)) (q (w 0x113420a843c8467 0xc1b743f98be2 0x1fda1b7c06b16ca 0x20741b7818d831a) (w 0x1224090881907ea 0x1c1c4be870f0cfa 0xf141fc881f097a 0x142c1ed812d11ba))) (q (q (w 0x7d425982330c0e 0x20b40178611074a 0x15443fb44038222 0x206440e841106de) (w 0x1c3c33e84890242 0x207c25e870712fa 0x8cc46e83c507f2 0x4b430883a50966)) (q (w 0x20b401781f507b6 0x2a4a208c50b0222 0x152441588230ad2 0x100c3ae841107e6) (w 0x1c2439586070a16 0xe9411988dd097a 0x20b401781f507b6 0x100e0888413102e))))))))) (q (q (q (q (q (q (q (q (w 0x2092208c5f31029 0xdbc28d8c0f15a2 0x100c1758be90fee 0x1c1c33e897d0822) (w 0xfe440f84bd0e1e 0x12241e483c50242 0xf6c40c823311ba 0x12cc30883a5025a)) (q (w 0x444416802f03ea 0xbae2bc89448467 0x20ac41185690b61 0xf6c28585bd0a92) (w 0x104c40b882d005e 0x28921b7c2330222 0x23bc0de88710572 0x8b43ab870b00ca))) (q (q (w 0x10243ae8493055e 0x19f436488271032 0x1c0c473870f0d46 0xbc0fa83db097a) (w 0x4442098817105a 0x1fdc25986110c82 0x7d440a802f0506 0x8cc088882d0826)) (q (w 0x274045814c855f 0x119c3ce80e105a6 0x2dec57d822d00ca 0xfcc3ae88dd12d6) (w 0xabc28a882b0812 0x1c3c33486c9025a 0xa0c3fb870311ee 0xf6c25e83a5102a)))) (q (q (q (w 0x104c40b882d03ea 0x1b9c0a6408b8222 0x25c407082d30f3a 0x272457d846712d6) (w 0x10241f9875d11ba 0x19f436483a5025a 0xdbc38188f70e1e 0xf6c25e87090e56)) (q (w 0x444209881703ea 0x12cc2098640855f 0x20b4017861103ea 0x209415782330222) (w 0x205414187f70116 0x26f2045c111105a 0x522098c3cb0262 0x1034233814d0142))) (q (q (w 0x18a4169813111ba 0x2bcc070879d0926 0xe94096806b083e 0x1c3c33e84b30c22) (w 0xf6c25e870311ee 0x444416802f03ea 0xa0c3fb40a1903a 0x20b404580a10263)) (q (w 0x11aa045c8150222 0x116457383270bb6 0x205c18182028143 0x4b40fa83db0826) (w 0x22c40f8111105a 0x7e365801e8117 0x4461ca84a3167d 0x4b625684af11b9))))) (q (q (q (q (w 0x8e20fac0f10e81 0x26bc1be42338c6a 0x8e62258483064e 0xa440a89b301bd) (w 0x21dc193848706fe 0xbc41689cb068e 0x112c2c6808b0c22 0x1844017882d1396)) (q (w 0x14cc10c8504855f 0x16842fa834d0996 0xe2c5a443038b3a 0x20b4157886686df) (w 0x2fa157c611005e 0x83431440bf8a5e 0x6c60a781b0841b 0x2ba21e5c3dd0969))) (q (q (w 0x90c40b440386b2 0x20ac47f85471276 0x28a43e34243933a 0x1cd40f488f705be) (w 0xb744a685fd076e 0xd2c53242df8932 0x2acc40a440d80e2 0x104620a881d0896)) (q (w 0x260a233c4790549 0x110c22083370916 0x20ac251803e88d7 0x2adc4bf821f0e62) (w 0x205c2f883eb103a 0x268428585fb0826 0xfae50b802e843f 0xfac40e83910319)))) (q (q (q (w 0x3844d0802f1056 0xb7432e418d8406 0x28c20f879d0ce6 0x25fc2a8881d0fee) (w 0x17c410180e1031a 0x205c10f88211342 0xba0c6c5fb0826 0x28b21f5c9a108be)) (q (w 0x1c2225ac02f140a 0xf9c03584bb02c6 0x2c0440e87f71046 0x12d4412853d0a7e) (w 0x63424583eb1056 0x2684285821f1042 0x6362fd8413102e 0x17ec20985410c81))) (q (q (w 0x87e0178611031a 0x20ac40b8be9007d 0x6342fd84130c82 0xfe10f802f0c22) (w 0x128c10fc4a70991 0x17ec2098641007e 0xfe0c6802f0c22 0x2d02105c0d90415)) (q (w 0xa42448c1d08c6 0x22c04b8387075a 0x21dc19384110416 0xbc30885f106c2) (w 0xc4a04bc5430c72 0xfe45858203016e 0x1ac098881487d7 0x12dc387867d0212)))))) (q (q (q (q (q (w 0x2cfc10589bc8263 0x314098848b1616 0x18e4410802f0c22 0xfc2388097103a) (w 0x1fcc1014097831a 0xb7448944118f82 0x4b425b879d0e06 0x109c19984110916)) (q (w 0x205c20a809715ee 0x208423885fb0826 0x25e0c6803f0c72 0x109409886011039) (w 0x63431c88210916 0x31401f80970a6e 0x48c16e847c825b 0x80c10580e11096))) (q (q (w 0xbc062812d1616 0x48e2fd8413102e 0xbc20883331415 0xf342ca8404825b) (w 0x4b423188dd15e2 0x14dc0918af7084e 0x10542f8803f012e 0x20b42b781ee807f)) (q (w 0x208204bc48b007e 0x25e2318097043e 0x17f2091c0f703e9 0x90c3fb412d8ade) (w 0xccc2c6881d11da 0x1794433882f064e 0x247401f882d0bc6 0x25c410812d0e7a)))) (q (q (q (w 0x1054213803f105a 0x25e01f882d08ce 0xfc41684830549 0x4c623a88dc825b) (w 0x20520c6c00d149d 0x105422081ef8bf2 0x25c0628a9701c2 0x27c401f882d0ade)) (q (w 0x15bc2fe873d123a 0x23720fac03f105a 0x197a10fc4a3094e 0x15bc54b80e103de) (w 0x25c01f80c5105a 0x4b40fa8821043e 0x4b623d8778812f 0x1134416856f059d))) (q (q (w 0x7d604b84491042 0x82c3a08183006d 0x3e4472823d010a 0x2a920c1c7c10362) (w 0xbc411f82e5010a 0x51c0a583d9022e 0x53c2fc8439086a 0x15c053420b8126)) (q (w 0x38409181050106 0x1a2426840a7829e 0xd543a08083148e 0x51c2238115022e) (w 0x1f04049820b014e 0x17f439f867d082a 0x25c226882d0ade 0x20ac1ed8131029e))))) (q (q (q (q (w 0x7d41f4875d07ce 0x112c40e84491042 0x1cc5d24083812e 0xd74039c1a30a76) (w 0x1f0404780930e82 0x2a403f8128811f 0x2d440a8979011e 0x184122864d0162)) (q (w 0x1fdc070803b00ae 0xc1c54b81090dd2 0x206404187791482 0x1a1c33e8415104e) (w 0x17f439e891d0e7e 0xf6c226882d0ade 0xf9c41583dd07c6 0x20840fa83e90eba))) (q (q (w 0x25c225881d0892 0x205c57c87f680ff 0x1fc3ce82df060e 0x20640fa83e307ba) (w 0x15bc225881d104e 0x113441684491042 0x2474336407f812e 0x23e2fe80838e7a)) (q (w 0x2692053c1e905fd 0x208420a8437011e 0x1134416856f0892 0x24c08c4105812e) (w 0x60a08bc14b0292 0x107c3fb88150842 0x1d74083877900ae 0x19f4225881d1626)))) (q (q (q (w 0x20b42b785fd0e7e 0x1e7208cc097089a 0x1cf448e81190cda 0x15bc22488210bfa) (w 0x46604b844d105a 0x1934091c265096d 0x16c08c80c710ae 0x209c40c801b020e)) (q (w 0x1cfc33e844b103a 0x1fc2fe873d123a 0x20b42b784491042 0x1d4200dc097089a) (w 0x22dc325882506a6 0x20541b6836b12f2 0x1b2c32680410086 0x206424c82650f3a))) (q (q (w 0x1cfc33e8415104e 0x215c059873512a6 0x26dc48e801b01fe 0x208403f85fd0e7a) (w 0x1134416856f0892 0x46604b844b103a 0x25c22484b71041 0x247406581190253)) (q (w 0x15bc03f85fd0e7a 0x46604b844d105a 0x27bc1b680430005 0x28a4374413187d2) (w 0x53c08b83dd05a6 0x3443ce836d0cd6 0x206400080e70086 0x1de405980ff104e))))))) (q (q (q (q (q (q (w 0xcdc0f784468003 0x1d74000800306d6 0x3fc42b81190262 0x26dc48e81050036) (w 0x1cd439e867d11ee 0x206403f85fd0e7e 0x15bc225881d082a 0x113441684491042)) (q (w 0x12143bc4001812e 0x179419040038002 0x16c083804306d6 0x32c09186cb0c9a) (w 0x26dc48e8003018e 0x17f439f873d0cfa 0x112c40e88271032 0x20b422488210ade))) (q (q (w 0x41cf8097089a 0x20b42b781428007 0x269c00dc097089a 0x2074413881904ca) (w 0x25c22488210896 0x256a03fc001073e 0x25c226882d0ade 0x24744d3812281a3)) (q (w 0x17f454b873d01c6 0x207441388190f3a 0x1134416856f0896 0x208400d8001073e) (w 0x38e00180970892 0x208403f80d1096d 0x1fe00180970892 0x209c40c80d10245)))) (q (q (q (w 0x11244108001073e 0x66c4124001812e 0x25c226882d0ade 0x26744154105866e) (w 0x4141ac874100e6 0x254c48e881512f2 0x2a5c39a873d01c2 0x2c400086950bfa)) (q (w 0x6c02d80e300fe 0x10543e083070fee 0x20842b7844b103a 0x25c226882d0892) (w 0xfa416740018006 0x112c40e80010eba 0x20b422488210ade 0x4a2000c097089a))) (q (q (w 0x600080d10916 0x2a42001c21d0b41 0x143200dc32910a6 0x17f202dcba11352) (w 0x3343c240738a5a 0x21ba04bc81f00ff 0x275a068c5f706a2 0xeb42c284650b2e)) (q (w 0x2b6435984dd0316 0x2f0c37785f7064e 0x38e29984cb01a2 0x9da082c2750cad) (w 0x6a43dd8117843a 0x1ce41ad41198bee 0xf3c30c80f3002a 0x343c0850104ee))))) (q (q (q (q (w 0x10642f082a10c1a 0x76c2fb84cb049a 0x48c06b81048247 0x132c2fb84190546) (w 0x48e06b826c820b 0x78c0c584df0402 0x4c12684cb0352 0x15e40014129820a)) (q (w 0x9dc0f1826b09be 0x4c12680b70232 0x14043c083cf020a 0x4c62fb84cb0252) (w 0x62c26f820104d9 0xea430480148307 0x3041ad85e10186 0x60c0f1811901e6))) (q (q (w 0x1e0428083cf0262 0x3400981050252 0x30612684cb0bee 0x5a40b58a7d0fd9) (w 0x2b5453f41058fea 0x42094c16b0fda 0x178420b8c0d0f1e 0xd6c02982770542)) (q (w 0x2b040f1824d09fa 0x17dc09484cb155a 0x63c1ef41318b2a 0x199418841838356) (w 0x9f40c1419b89c2 0x14140d5819b0aea 0x4a426580c10262 0x66c54684dd0bee)))) (q (q (q (w 0x132c09885050356 0x4c62fb81290182 0x6ac189818f0335 0x304265850109fe) (w 0x1bf20c1c5f70252 0x7be0c781a38aaa 0x46430c41f58336 0x7d40d5878100a6)) (q (w 0x4a4060824d0996 0x1f8a08cc1830bee 0x13742ba80e304fa 0x4c40688bc3064e) (w 0x30426581830232 0x3e441484b081c7 0xc240fa83990726 0xc9c4cb8a910896))) (q (q (w 0x132c0688bc3069a 0x34607184290182 0x21ec2968a3f09e1 0x28340ca806b04fa) (w 0x63c36b83130dd6 0x66c0fa8171030e 0x34426580e30182 0x14b457280728233)) (q (w 0x9ec36b412980d6 0xc6413e87f10252 0x246c3e984e1066e 0x30408c800902d2) (w 0x30606885f70996 0x3462fb835910dd 0x30626580e30182 0x2352071c16b0fd9)))))) (q (q (q (q (q (w 0x15fc30741198bc6 0x2662098c38f0542 0xcc455e41698836 0x21720b5c18f0016) (w 0xeb427141838bc6 0x82e1178ba88337 0x27944008a331099 0x9643db421f820e)) (q (w 0x14c444f881110b6 0x4a4440423d8a6a 0x1eda11fc803113e 0x3bc18942438e9e) (w 0x62c176827700a6 0x462122c24d031e 0x14c4469825983f2 0x14bc44e80c10a5e))) (q (q (w 0x1d0c3db42a38182 0x4f2152c811111e 0x1b2447b82fb045e 0xa942fe873f0e6a) (w 0x90a09ec2d305de 0xcdc298850b154e 0x13e413b80e104f2 0xa9612685f70182)) (q (w 0xc4c19988c90c55 0xd6c1c582a501de 0x9dc134826700a6 0x142c12684cb027a) (w 0xcdc29a85310a66 0x14bc07184f90bee 0x4f615482a30182 0x18ac18980ef0549)))) (q (q (q (w 0x9a4029835b0716 0x14c4299824d04ee 0x4f44c484f90bee 0x9a6060852f01c6) (w 0xa962fe895105f5 0x1ac17d8b2b06d5 0xa961528811111e 0x204440984a10eed)) (q (w 0x138c18c82a5045e 0xa6c0f1818b0402 0x263c4c4826905a6 0x142c26582a9027a) (w 0xcdc29a85310a66 0xa8c060852f01c6 0x9a62f18812827b 0x8bc408829b83f2))) (q (q (w 0xa8c06085350a62 0xb7e0448212854b 0x1cd447383370dfd 0x24c4060850b0bfa) (w 0x9342fe873f0d92 0x17dc06084f90a16 0x91411e42a5854a 0x13e42fb827902e2)) (q (w 0xb96060852f01c6 0x37459280630211 0xb941368243018a 0xa94408888f00d6) (w 0x14c4299824d027a 0x3042fb82790a6a 0x7ac11540638546 0x1b4c368869102fe))))) (q (q (q (q (w 0x2e8c14b8025116e 0x1cf436486a3136e 0x8fc11785fd0e7e 0x200c44c889f1102) (w 0x142c12d84cf00c6 0xcdc29a85310a66 0x60a031c2a30182 0x8fe42d813d8c92)) (q (w 0x304298827900c6 0x11941d6800a80c7 0x91408e429786c6 0xcb409884e3090a) (w 0x19445a3858708da 0xa5c18980f316b2 0xd641a984150bc2 0x132c2fb84f900c6))) (q (q (w 0x30429780e3049a 0x11b4241860e80c7 0x183c243811c8263 0x11b40988015095e) (w 0x3cc5ac8651088e 0x93420a85e100c6 0x1bf208ec5f70996 0xeb4594413183a6)) (q (w 0x63c1b1826d0c2e 0x2d1c1e9800283a7 0x3ec0d584470a12 0x3740e940038bee) (w 0x74c08e813083a7 0x17dc20a85e10006 0x304297824d0996 0xb2c136400380c6)))) (q (q (q (w 0x6a408b411d8316 0x9342fb81e30d16 0x18c060852f01c6 0x2164385876c822f) (w 0x4743074131901e 0x2d64328846d022e 0x17dc35980d7049a 0x279408341a98996)) (q (w 0x19f410f813083a7 0x27dc5e041318d92 0x234c42d87b71466 0x1cfc2fe889f1022) (w 0x2edc00a41318262 0x78c2cd80c30c12 0x18c13a850901c6 0xa7c060852f0352))) (q (q (w 0x99c26585f70d66 0x7fc4a480a8843f 0x1f410f81d103e6 0x9d42848099000e) (w 0x3403184cb0bee 0x38407782790262 0x14c429a80030352 0x30428585330a5e)) (q (w 0x11ec26082de8133 0xcd422e84c308ee 0x4c404c826d0316 0x14c4297850b049a) (w 0x3bc07084190006 0x3429a81a900fa 0x9e400380c10a66 0x1d8c083409981ae)))))))) (q (q (q (q (q (w 0x1cfc044867d0426 0x130c23b847b0982 0xcd411e845d0bfa 0xaa413681710316) (w 0x14bc285824d0132 0x38420c80030a62 0x14d40d4807d01de 0x1c0608533001a)) (q (w 0x168204cc0d704f2 0x14240d4c60f072a 0x180c1b183110356 0x62c13682c90402) (w 0x132c2fb81d103aa 0x30429780e3049a 0x17820f9c09900c6 0x17dc265824d0186))) (q (q (w 0x19f40e98a1c8187 0x17f4013873f0262 0x1174261847b01ea 0x63c19a80e10726) (w 0x9b413b838b07ae 0xa8412585a11292 0x142406181db053e 0x14d429885330a16)) (q (w 0x18c060852f01c6 0x9342f080990006 0x9e0c185f70996 0x1a2c14f81ef04d9) (w 0x7cc01384f70356 0x26403180c10a5e 0x17dc265824d0bc2 0x166c2418aae804f)))) (q (q (q (w 0x4740fc868b03c6 0x38c01386090c16 0xc03180c10a5e 0x17dc265824d0bc2) (w 0x2edc2cd8774804f 0x474370868b03c6 0x132c2fb86090c16 0x18c29780e3049a)) (q (w 0x1c82061c0c10a62 0x24b41c787b70c56 0x17dc34584f70c1e 0x8bc001889f00c6) (w 0x14d4408852f11a6 0x1c82098c0c10a62 0x63c11e887b0356 0x4c414f826d02e2))) (q (q (w 0x9c42d80c303e6 0x26400180c10a62 0x17dc265824d0bc2 0xb442428b28804f) (w 0x5ac5db83bc8187 0x38c13384e30186 0x2282061c417181a 0x213a098c5e31386)) (q (w 0x1cd4473813114b2 0x2ac3d341318bfa 0x4c43cd87a10f6a 0x120c2fe873f0d46) (w 0xc5407a8011047a 0x30c1368171031e 0x1a2c08b81e30b36 0x142c12684cb0bee))))) (q (q (q (q (w 0x14bc07185350a66 0x26400180630182 0x1ee2055c027082e 0x30e3d481f90bc6) (w 0x22744078b431119 0xcb40b8819a82d7 0xb5415c88908307 0x6e4440805903f2)) (q (w 0x28cc43482ff037e 0x200a02cc345045e 0x1cac0b580591386 0x1cec364867d0d46) (w 0x139c0c185fd0e7e 0x14d4299850b0996 0x4f400180c10a5e 0x1e9202cc0030186))) (q (q (w 0x5c41368bb70552 0x216c11e87b701d2 0x132c02c889f1022 0x14d4298852f049a) (w 0x16600180630182 0x4f619684cb0335 0x4f20b5c5f713b9 0x9340b58315031e)) (q (w 0x14bc07180270132 0x76c2d040278182 0x60e0c58582827b 0x9e402c82ed004d) (w 0x60c060852f01c6 0x90a013c4cb065a 0x38407a8279152e 0x6ac284813d022e)))) (q (q (q (w 0x9c06280dd071a 0x38c298850b0bee 0xc03180c10a5e 0xcb40c1838b0132) (w 0x8bc49740278996 0x8fc3d8881111a6 0x14d428582d304f2 0x6ac28485890a5e)) (q (w 0xc03184cb0bee 0x252a02cc0c10a62 0x1edc11782dd093e 0x45e44f881111a6) (w 0x45c3d882dd0185 0x14d4297850b0b12 0xc03184cb0a12 0x1640b580c10a62))) (q (q (w 0x18e12685f70356 0x216c32481310f41 0x14c4001850b00c6 0x16413c816b0182) (w 0xb0c0554003849a 0x18ac13c826d0b02 0x68c06e818f06c6 0x93426580270006)) (q (w 0x26406085310a5e 0x9e197897a8007 0x228202ccc0d09b9 0x17ac44840638bd6) (w 0x2ae2f588d68133 0x105c21384750319 0x183 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14429880372),(1,127008962437301),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(12,1950091625946628101),(13,8523364146487838040226),(14,9187550532977523703905),(15,983023526947173509142120308806),(16,402940847706408468003195696562058064986153),(19,292760366138703880),(22,8560262142083443769477),(23,136901278269492),(24,139103724535895),(26,136903627415685),(30,108209191577183324914622471),(31,1121515068900933684),(32,153936527155207),(34,515043509127709535220379295884),(39,1035941177416278159),(40,609136625549358428175966994583),(44,8707908163813708087502),(45,34155954888307702462160927),(46,1139536063473451095),(49,138552827101237),(57,206716306792489),(63,963856087936049173),(64,125357210992693),(65,25300836383),(67,65590572132731099274084485),(69,14027227188),(70,1026920227353051177),(71,66527433596959),(72,596749970605233053198351302801),(75,963869286773473301),(76,138551887462453),(77,495447640419729439),(79,13023761630398553096200),(80,76171514195260163705348244),(81,7932964741790884421783),(83,1441187619047710765),(85,138555109081141),(86,139104864895072),(87,122414069741461539915972614),(92,9482761497890326970464),(93,571997517233665424536315781252),(95,1085494519158989007),(96,986407078804750471),(104,8560329705974398378119),(105,968373436358566035),(113,1966243),(118,25994340227052891329839108),(130,127008962273404),(134,118760410620051),(135,118210990350469),(136,9187514500331408646344),(140,138554572218480),(142,9335083925129450070164),(145,846776247694688403),(147,153934379589637),(148,544975691784421417),(150,123707138146332),(154,1135012671898615963),(156,3578997148810605830161),(157,74356907868128919269482655),(159,1085494519158907076),(160,16980033564),(161,66527432966152),(162,13577884560991651110985),(175,34155991790804699074535465),(177,8620303887436636415292257262182408),(178,138554573168781),(179,9445818460808271995045),(180,9335160511064878801074),(181,8523251546600273862791),(183,1441214007528095761),(185,279803768539683866970218209321),(186,136904231624800),(189,11419241683492753211376776729807499881089174192169),(190,76473745677187069708615881),(191,10773348927599370608644),(192,34156213156237184156172336),(194,9335097462319832473769),(196,1044962122512277637),(198,98966516703367),(200,810742502202318980),(201,1026915284316102788),(206,1324114368627269638),(209,131951194325124),(210,8560329705974398263431),(212,9298289548613519884462),(214,13825712261),(215,1035923583082487942),(216,549710363957796167558068674705),(225,210014103412795),(228,1072087508490764745174706987016),(230,436900846270332936),(231,876630),(235,1819512527936544812),(236,1112507315259490436),(238,34155991619637123955720200),(239,76171514150221969146577059),(240,4169428067158266970160),(241,102266259734690),(242,136901345738792),(243,11807303351597028188180),(248,574473397201488147408395337860),(250,594281345004146879235148103814),(252,16979533911),(253,71335183677961894102368397),(257,136904097587350),(261,4169292959169311481876),(262,14094960851357212065870),(269,1013431976378949791),(272,68916815471342982381764756),(273,8892402629997261094961),(274,74357793388417197140459718),(277,14906410425567597305916),(281,9335137994714264248482),(282,277330607474187983474303238160),(284,626467786025530756280291500194),(291,348491185451018102745894496329701396758673),(292,47833453682696),(299,34155991790804698604773417),(300,131949516423255),(302,136902621012040),(304,14942340134597927993410),(306,14610298741271156064322),(308,138549740380200),(313,136905305366640),(333,92367097618472),(334,1026900988382969909),(339,1022421581635739802),(341,122105677222671446914342965),(343,139101711269940),(350,1117015860943970374),(351,123708884025396),(355,74357830281905344760897734),(359,66527433597008),(364,1157564208629350464),(369,869299743725289634),(371,153935184994309),(373,1085494519158833325),(374,860288145685758111),(377,207265525981278),(378,138549739823144),(385,8855513641600037798089),(387,66525352763412),(388,127008492937417),(389,80273342496835),(391,139104865599608),(392,887298196832829572),(393,896305396087570564),(394,950348591616016516),(395,124804368744580),(398,227072774250575),(399,139103522553952),(401,7969939308477706453125),(410,8597155631330307121300),(415,34155733495842075348271145),(417,1139547611433148617),(429,963883583378350214),(431,1035945575865442438),(434,968374533252538465),(435,626472924587516459102948294728),(436,108210962388052655999623236),(439,123160269267102),(440,56631359103049),(452,15053020595190753755202),(454,923326993851793540),(456,508960089106096150),(457,932334193106534532),(459,626472016786270543068813082783),(460,986377388634980484),(461,71335183677961894102401192),(462,574474002033400409435856822470),(467,76171182117838041390915780),(468,9335097462319832735945),(471,138555109965948),(472,1085493419378811016),(474,72544035579977141976752192),(475,544992733879058492),(476,1612345848116158543),(477,13209454081026391023695),(479,292768064666238984),(480,23689609224),(481,4169432582853663203376),(485,1585320401457242185),(490,62129319977054),(496,131956697628784),(501,9187478466033005797508),(503,2271892347914856037619194541916176),(507,9445854497302611009752),(508,136904097587398),(513,8523368657784918950023),(518,8449545648294411444359),(521,106114952658996),(527,153936527171606),(534,47833118375967),(535,1441187617906696221),(536,539804124335276810333437591672),(541,23623114839),(543,999917878962077846),(546,1013428127551529110),(557,1139547610426384585),(559,9187564044322738249780),(560,16912310325),(564,8892371100950639263949),(565,40878142403238242885338575753989136392),(575,117659824758836),(582,119687567288493311217205314),(587,7969898772232432918537),(594,9150598493085333971064),(614,21542740062),(617,14906410421716555104297),(620,14130701413602044862537),(621,28790497367),(628,12618072903707244871767),(634,657599221734514775),(637,175926223011871),(641,74960817064825511073480744),(643,9076770979995400183955),(649,4169428084750654242847),(654,1720437186975457367),(682,80273342496881),(683,235852828254225),(684,227055661408278),(687,623997044287584786718045962432),(688,1860043277463117897),(689,12987624807468584673367),(690,136904500060213),(693,72846340956972236735357093),(694,1139547611097522405),(696,1134987379439861813),(697,307042076882518952194490089516),(701,7647077554179324191300080129089544),(706,1135039063399170220),(711,76171440408285519812329668),(713,1463706163987136516),(715,9076883578784056991945),(719,131957436235950),(720,131957436039342),(721,131407076245678),(723,136904499003445),(729,9076770979996204851223),(731,154487894032464),(735,1540287703517159497),(748,8043721778971679006760),(767,2150098845719447346883892655210500),(770,74357719601440902302064791),(778,15302311989),(780,131957435981998),(793,1000289707808124493122096201772),(795,2150158270771006118245676999884844),(798,136355548889141),(802,4612194984563271082013),(803,1062975420302393508),(804,1139528366354800704),(805,13208413748962578186278),(806,1787965337157812228),(807,53332622344200),(809,1823994134176776196),(810,1842008535035191302),(812,8191075032088595030158),(813,16912924725),(815,1108009218291196054),(816,3547445),(817,53332152582152),(818,1044961022799282309),(819,74356280566225577106915463),(820,3547409),(822,23623114783),(823,62870636653085369849487502),(824,3837283095438648573960),(827,3837283095438648590344),(829,3514649),(830,3547417),(831,3350811),(833,72845455256526777146785932),(835,3547421),(838,3837138962656104988680),(841,10920981455571303825425),(844,13208413752811003355174),(845,99135754595085519187116073),(846,67102504256071074493677710),(847,53330676514847),(849,3547433),(850,14352044320389790793794),(851,963862685744357416),(852,1783483730447679532),(853,14942340130748496445506),(854,1819512527466643500),(855,1842030525603495980),(856,139102583545977),(857,1126035161940942995),(858,3449141),(860,71335072983965762309210276),(861,139102582915100),(862,80273342496875),(868,3547457),(871,175926222905385),(872,3318085),(874,1860048775423991895),(875,756685010740740136),(876,125355600289832),(877,125358687567925),(878,3023177),(879,3481929),(881,756683909819277361),(882,1026900988382969956),(884,14610298737421724516418),(885,900800198816596040),(886,864771401797632064),(887,1134987379439861884),(888,100615985537171),(889,136901278081076),(890,3449175),(891,6510067743),(892,9076811512392852299977),(896,963850593599782998),(901,1441187618913329169),(902,100065357119620),(904,12101960436988187844616),(905,1612398074985766950),(906,508963389050642505),(907,9335137996365948010692),(908,68009604521225754697244822),(910,33615920458638984961565922998374854480223581601833),(911,436884901539864605),(913,1035908187637710950),(917,3481969),(918,3481897),(919,4169459613798484279344),(921,1008886589873487968),(923,1116979577060253761),(930,53331682836500),(931,270245117116448776),(933,1026900988382969977),(934,1134992872366907445),(937,1463717712080592900),(939,153934379515921),(940,1026930677478531177),(944,5111781311226195035393528786583728),(948,896315842521899142),(949,77380144848943670346965168),(954,1117012568181407864),(971,9224493560170953719986),(972,97312618061855),(985,544997683828957215),(991,972895730301067399),(993,1085493418707771593),(997,5111761501465225093733186543337668),(998,9076784491345179041942),(999,6004316231099598000573751083728900),(1000,1823994134915096582),(1002,106114147360808),(1003,136903627669652),(1004,1035937876733272169),(1005,1076479072627450006),(1006,968379483134885918),(1007,1788009871070216201),(1008,10920940922624901677063),(1009,1116972980930379901),(1010,139101106602048),(1011,7647077552063519062147233674240041),(1012,8486403092793753395252),(1013,1540287703248609299),(1015,51682885156884),(1023,1080990366486618164),(1030,11363487112520337170452),(1037,3579091732649990234134),(1050,1130522268155822230),(1057,1062975419631083684),(1067,193520556679241),(1072,138553766936697),(1073,16913301625),(1081,10957874945921974403120),(1083,125908511432852),(1085,1116972980930379896),(1087,436900846270316552),(1093,11363487112520941248532),(1098,1121527164602982598),(1101,210013029638203),(1108,1139536056761974812),(1114,9335137994714801275044),(1115,1459221260285812740),(1119,175926223003677),(1126,262463238002875734110222065670),(1128,1008906928287907892),(1132,139099495989288),(1133,9076811514592278274198),(1135,2892057),(1136,18858385502),(1137,423386198426435592),(1139,3383639),(1140,2810185),(1141,3416445),(1143,188022797295635),(1144,8892168410377017901201),(1145,75264192600710592740270276),(1146,257509664014224383754369138696),(1147,3383679),(1148,6936791021115222950025),(1149,972892981723308165),(1150,194071185047614),(1152,1121523316177797284),(1153,977386680309317696),(1154,3416349),(1155,2892061),(1156,4169428067158266970153),(1157,9335137994715807948948),(1158,23019135070),(1159,123153423269952),(1160,210562987049040),(1162,51681409089596),(1163,111225640025578959729721392),(1164,77380144848956864553672879),(1166,3514721),(1167,436893148682616880),(1168,423386197285642262),(1169,34155880939183128199897108),(1170,8523368657784919367830),(1172,1117002668415320073),(1173,9335183037310225391812),(1174,47833118277663),(1177,508965588745044016),(1178,34156213174255431560249392),(1179,1153060608666992819),(1180,139103522521141),(1182,138553766936629),(1183,9076843046387410083975),(1184,436896997979619336),(1185,1121522214786859156),(1186,1085497268072390852),(1187,3416373),(1188,131957436063918),(1189,495447640419844144),(1191,508967235394805791),(1193,3383655),(1194,1139547611097391305),(1195,176479200403518),(1196,508963387104280624),(1198,1080989268317118505),(1199,10957834394281592782856),(1200,125357747929141),(1201,292766964349321236),(1202,118761685811348),(1203,626467786025566774630070681732),(1204,1441220604597764125),(1206,1044961022799585444),(1207,9076816018191838306482),(1209,227055661408326),(1210,139102046715944),(1211,188573828309086),(1212,8191322758108935544991),(1213,175926222913567),(1214,3449161),(1215,1153058410315260105),(1216,3837359660480806305800),(1217,31435650401713008532832264),(1218,76171182117838041390874757),(1219,76171182117838041390874820),(1220,1139514621721690274),(1221,3449129),(1222,9150670547930928717944),(1224,292763115253374984),(1225,136903761772630),(1226,23690199102),(1229,436900845264027708),(1230,193521630584905),(1231,10920940906132697063462),(1232,140754200363223),(1233,10920981438529343397926),(1235,1787969188669833225),(1237,1121523316177813670),(1238,138550545711205),(1239,8043748802220925706402),(1240,27649646686),(1241,972895730301067411),(1242,13355458647),(1243,3514697),(1244,9150553435095270719608),(1245,126459138850869),(1246,138553499181212),(1247,123158255108148),(1248,119860593524918),(1250,1085493418036633764),(1251,4503148070054836992469201363058833),(1254,18791718932),(1255,4169401049959085973524),(1256,12101573072442572193833),(1257,616566985794377865346520776836),(1258,9187509991783240638662),(1259,1135026966690889852),(1261,111225344864159680946511889),(1263,13577312604388730921008),(1264,508960089105924104),(1266,92368641007625),(1267,53331682820104),(1268,74357830281905344559308966),(1269,53331213058065),(1270,1135044007576961088),(1272,23624147041),(1273,1035947774888738918),(1274,3449113),(1275,2629913),(1276,77380144799411771631329440),(1277,1035937873579024425),(1278,136903560536150),(1279,136903559659584),(1280,9445872513900143747260),(1281,8560262142083443753095),(1283,981897982156013608),(1284,139099495530524),(1286,8892371100950437871782),(1287,1080973873006977129),(1288,1026900988382969981),(1289,9298023808193663434908),(1293,1135007172125007933),(1295,1080973869852729385),(1296,544997683829129289),(1297,9076770979996205047879),(1299,70124376051729629281689736),(1301,123314603042287727034376258),(1303,70126220906301878401376392),(1304,130568157950968302156636208),(1305,1441214007528095785),(1306,1657386792460812336),(1308,3023129),(1309,6510329918),(1310,136352395337848),(1312,23623114843),(1313,125357748953220),(1314,15302312057),(1315,7674638256168252850309),(1316,65289669037080275546341511),(1317,139104864895004),(1318,8412688190593211465860),(1321,9150589481488032718968),(1322,76473708644070288323240056),(1323,28991823952),(1325,981897982156210240),(1327,515044718533180521813973803150),(1329,193521630584909),(1331,136354744500320),(1332,14905446628856040955950),(1333,136354743689336),(1334,25635987503),(1336,74960485212607560323203220),(1337,10920940921525859852293),(1338,1031448572972048548),(1340,1612345848115683335),(1341,9298127387684947132540),(1342,1139543212379906212),(1344,138553498476640),(1345,25636462686),(1346,9445872508951535780027),(1348,193520556646417),(1349,14905446628855839596585),(1350,108312969494662),(1351,1585320401457192977),(1352,127008023060630),(1354,508963389251969097),(1355,66527432982548),(1357,109959283499049),(1358,423374103261962269),(1359,70125667463443971597992071),(1360,74356870862035935812698271),(1361,76170591758970140002320532),(1364,1085487370991116421),(1365,609136020532996765652469596294),(1366,8892375605650314944687),(1367,981902380337037398),(1368,8892402627796626940069),(1369,7969961829224622252167),(1370,999917878961578119),(1371,140754200355017),(1372,7969930299079226695813),(1375,68009715161141307633746065),(1376,8892375604550803300525),(1378,1139543212245418147),(1379,1080973873946501225),(1380,1121526065091354820),(1381,1108004270018969750),(1382,815243901531111464),(1383,616566683931880379303698219143),(1384,1121527164602982497),(1385,6198813155830516449320),(1386,132506520723619),(1387,1035925232349929606),(1388,127008962584740),(1389,9224480049372071608498),(1390,15301369909),(1391,1035942826683719814),(1392,71335183677961894102442152),(1393,8781695141208057897161),(1395,1031443076018151572),(1398,70126220906306276448305288),(1400,9076770979996205965462),(1402,1153058409375654104),(1403,118761350340756),(1406,1153058410315186401),(1407,1153058409979633880),(1408,1153058409308528856),(1409,77380144848951916751347888),(1411,9076798002144061571207),(1412,8191327264457945768071),(1413,136904097587335),(1414,1121528813937500375),(1415,9335137996365948010660),(1416,71637304344289428509073540),(1418,70125667467947571225632933),(1419,188022998622275),(1420,1720437186975506519),(1422,74357129229057803783684231),(1424,262472608284849956900842233900),(1425,1031443075413737619),(1426,9150409306713055330424),(1427,1121528814003314741),(1428,1135039063399170237),(1431,111225344864159681416273961),(1432,495449291633590334),(1435,9335174030110970544343),(1437,67405584369311056089612424),(1438,193520556761119),(1440,9076798003793396162710),(1442,70126147096801536703266948),(1443,7932955736241568268438),(1447,591805464962424588981524570308),(1448,887308094182588581),(1450,549700692145365843807275499662),(1451,206716307120201),(1452,99516138307731),(1453,139104327958556),(1454,1139542654636695573),(1455,139101643276316),(1456,9335137994716479037636),(1457,53332152598548),(1458,153937466695687),(1459,8412679160296561352741),(1460,4169432588350818664456),(1461,9298059812248247607377),(1463,136904230830144),(1464,1008926177124515936),(1470,9335137994716478775460),(1472,227056735281214),(1473,13577348635934797389872),(1475,574473699433001609407595872390),(1477,76171182117838040384241860),(1478,1112516666678870180),(1479,193521630584849),(1480,1080990367828746281),(1481,14610321264217631965228),(1482,9076870067983295602854),(1483,436900845264011312),(1484,15089914069593136472110),(1486,14905446628856040898589),(1487,9150661540731674001528),(1488,14093821435703147896863),(1489,10920940906132697063460),(1491,62129319977047),(1492,2693517401725944012820),(1493,99135754568056224639754248),(1497,1121528814003601508),(1498,1121524412534521928),(1500,436896997979709460),(1501,1387212592636002324),(1502,16711688244),(1503,136902083084340),(1505,8560320698774204096645),(1506,544997681681367081),(1507,69519433242808384733388840),(1509,8855473075661977755750),(1511,981897982156275784),(1514,3837138962656104972305),(1515,100066161860671),(1516,9187509973085166887009),(1517,51682885574663),(1518,16039813214),(1519,3579091732649990234132),(1521,4169401061504159391764),(1522,111225344837133135849709616),(1524,136901278638132),(1526,9335137994716478873769),(1528,111225344864159680141066285),(1530,84633367599133480162197526),(1531,51682885140499),(1532,1139547611097522392),(1533,124809201172684),(1534,8412471989218493407262),(1535,8486511172590022500448),(1536,1080956277666685031),(1539,136354743648309),(1541,89464347903048400192700433),(1542,125908712800453),(1545,16979329052),(1546,125355600846888),(1548,125354794983452),(1551,3726535066004918345736),(1552,65894242622850078675615876),(1555,66527433597015)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2665516 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x303402c8b111201 0xa4a061c5310996 0x25a208bc277049a 0xc9c1754131845a) (w 0x68c29c8382827b 0x19320c1c3130622 0x1dd20cdc12716ca 0x38a0e9c46f08ee)) (q (w 0x2b5407141ef958a 0x7fe6008bca83e7 0x86a0c4c5350311 0x55c55f42018952) (w 0x86e29782c68427 0x2a8210fc45913a9 0x156c2b9423d8bf2 0x90e1a9839c847f))) (q (q (w 0x271a122c51b0d35 0x17ec1b3424b829e 0xa5e1168bd48527 0xf20b1c52502c5) (w 0x145c462403d8a1e 0x143c45d429f9122 0x145c41f42a1918a 0x14a446a42a3906e)) (q (w 0x144446242a59026 0x178c42442c791aa 0x4fe192813e8593 0x204a165c4e90c49) (w 0x2352168c8bb0a46 0x68a16ac8910a4e 0x14b440942df8016 0xc40e42e59122)))) (q (q (q (w 0x126c10642eb906e 0x284a106c7250712 0x25241be42ef83a2 0x14f400e83490b36) (w 0xbee2f588c485e3 0x444c383570435 0x4341d68417062a 0x2c3210dc4cb084e)) (q (w 0x17a441e43218a86 0xcbe4d386a88653 0xdaa10ec21d0b3d 0x2c321a2c36d116e) (w 0x11ec3ca43498a9e 0x204c141884886af 0xd8e49e882e86bb 0xd9e2f68287005d))) (q (q (w 0x21241b6c27d005d 0xe7613e8848871f 0xdb21cfc8bb135a 0x2ea21dec8bb0bda) (w 0x11ec3ca874d019a 0x20bc1ae89ed045e 0xe764248891073a 0x8921ebc5930689)) (q (w 0x2e41fb43df86b6 0x115c1cf839d11aa 0xe7642485f30966 0x12cc46a80b912fd) (w 0x2e61ce88490be6 0x159c1cfc51513bd 0x5c456c84e5118a 0x1b144a3872b04be))))) (q (q (q (q (w 0x8bc3a68a330d82 0x2e41ae847b064e 0xe742a4884913da 0x21241b685ed1176) (w 0x20bc06683568173 0x2e605c884904fa 0x19cc33e870f0639 0xd5e1408848863b)) (q (w 0xd764628a951121 0x94c306841715b5 0x2ab42cb81e313ae 0x4f426587f50bee) (w 0x2314424813d827e 0xb4417288130a32 0x12da09fc50b054a 0x193a129c64d091a))) (q (q (w 0x196406f42a580d6 0x87c05083d10066 0x15a4411832709ca 0x12fc26386450ace) (w 0x48404582bf08ee 0x207c496879d025a 0x18e4415803f045e 0x17cc157882f15fa)) (q (w 0xa0c3fb8413102e 0x20b201fc455105a 0x23ca050c02f0bca 0x17a4050412d8a7a) (w 0x104c0d9828c8143 0xfc40e42af8bf6 0x262c4fa85310042 0x256441186c3104a)))) (q (q (q (w 0x1fdc050822f05fe 0x104c40b88190506 0x2402010c8150bf6 0x6540b889ab0e22) (w 0x25f44c581bd1746 0xfc40a42bf80d6 0x56c022403f8bf6 0xf6c26f8ae103f6)) (q (w 0x276c2d785670eba 0x284411822f0b56 0x1c52022c7f70a56 0x206419e83c302f6) (w 0x2fa43fb8515045e 0x205c16b82db005e 0x56e01085fb0826 0x56c40e8549007d))) (q (q (w 0x28441185a50ffe 0xe2c38c415b904a 0x14040d5827506b6 0x1de40228589112a) (w 0xafc361872912d2 0x8bc01783610a56 0x17cc2fd8413102e 0x28441185310996)) (q (w 0xfc40e40458fee 0x205c16e879d008a 0xb4c15785fb0826 0x208c0ad85310852) (w 0x845f487f70142 0xfe12088f08043 0x84415863915f9 0x84415845f0be6)))))) (q (q (q (q (q (w 0x2fa43fb82af005e 0x84000881e8043 0xbe16e86f68043 0x176c5a2802b12d9) (w 0x44b9881e808b 0x87a050c0211042 0x28419b87e90116 0x23dc312858915a2)) (q (w 0x208437988230926 0x26c4000881f0042 0x207c01088210926 0xaec48f40218002) (w 0x2863208b008117 0x162459782bf0e51 0x14ac11783e715a2 0xf7419c898282b7))) (q (q (w 0x7ee042868282f7 0x11fa0bfc17f0fc1 0x6010882d0002 0x86102820909e5) (w 0x2aba027c3d1009d 0xa140004205878a 0x87e16280008413 0x2157c0550705)) (q (w 0x162c0c042c58bda 0xb9613c884885a3 0xce6265852f1581 0xd6e21488770119) (w 0x2e21b6c5eb11a9 0x1524303439d88f2 0x25b401989d28787 0x11642a7832715ce)))) (q (q (q (w 0x25fc2e785d1107a 0xa042f6825b0c76 0xfde5de82730516 0x2f3a202c5eb1779) (w 0x120c2e185cb0792 0x150c119857508e6 0x10463e9863b00ba 0x1044440863b1341)) (q (w 0x9cc20288910516 0x150c4b0441187ee 0x2ef41fb84110827 0x17ac05c427384e6) (w 0x10462f5893c87ef 0x18f221ac0650285 0x96444e443784e6 0x10e61a5837c84b3))) (q (q (w 0x9cc46984790231 0x9cc12c88d28233 0x50c24b82ce84b3 0x68c56c834f03fe) (w 0xc9c06280d704d6 0x203c046810f06b6 0x10dc0008429050a 0x4644558259111a)) (q (w 0x2234225827311a6 0x9e4000411984b2 0x9662f3800083ff 0x25e2142c44b072d) (w 0x9e412c435b895e 0x154024837e84f3 0x3ec07981a2886f 0x11962f5800088bf))))) (q (q (q (q (w 0x962233c5e313ad 0xa41c9425985ca 0x11c60fc889688db 0xa1223ec1f91125) (w 0x61432d42858bf2 0xa2400085310996 0x137c1968584830b 0xcb629884cb1202)) (q (w 0x212423fc28908c9 0x125e32d8000891b 0x2ec4e083ad00b1 0xc441c81a50aaa) (w 0x26ac28083cf091a 0x14c426585ef0382 0x62442282890f8a 0x137c30d832c8313))) (q (q (w 0x2c0429884cb0312 0x18b432d4185830a 0x2c041448001030a 0x6260c8832c830b) (w 0x2f0c135821b1591 0x132c2f78ad9064e 0x11ec3bd41a58a62 0xafc36189690383)) (q (w 0x20c4117815b1076 0x6143fc852b050e 0x1f1442281a5106e 0x720d2c4971092) (w 0x20ec10dc49317ba 0x132c41c81a50c72 0x100a0d2cb010a62 0x30a028c35900a2)))) (q (q (q (w 0x2ec4e08c0d021a 0x14412187c50e1a 0x132c2988185082a 0xd433240518bde) (w 0x69429884cb00a2 0x2ee0ad883680a3 0xbc4061c4731381 0x18b426583270752)) (q (w 0x144317883b0a62 0x20c441d80bb1602 0x18b4318862f108a 0x2c040c287f900a2) (w 0x14422b883a80a3 0x14622680508177 0x14c4265821b0175 0x1aba028c0511072))) (q (q (w 0x83444581c30d9e 0xf8c4a388f70d8e 0x19d4339867b063a 0x124c035810917be) (w 0x1b3c53484d28177 0x32432984cd030b 0x124c5ed80bb019e 0x233c43e844d1142)) (q (w 0x2ec09e88908177 0x139c1418b011026 0x742c480030002 0x2ee26585a50a62) (w 0x16209ec5310279 0x1ac4c8879508ea 0x4f444881710b2a 0x7405d85b509be))))))) (q (q (q (q (q (q (w 0xc00085310996 0x119205dc2831026 0x2ee05d813d8006 0x2820adc15b1005) (w 0x28605d82f70966 0x132c2f781a90d65 0xc0c481d503a2 0x69456781a2834b)) (q (w 0xc141818903a2 0x2ec29884cb003a 0x6962c2839a8313 0xe2c1ef844d0141) (w 0x2ec29884cb0bde 0x132c4c28189000a 0x11640c480bb0a62 0x114c57640a18142))) (q (q (w 0xa0c0ad88808177 0x74430d839a82b7 0x268420a82430b42 0x14c40018283089a) (w 0x56c44e41898996 0x62400180a10062 0x132c00e85ef02fa 0x15b402880a10a62)) (q (w 0x1e5a050c0510142 0x3445468255083a 0x2172068c5310996 0x42b6815b8bd6) (w 0x14414080a10006 0x6263208ab682fb 0x40d4c03102b5 0x1b744e8420d8006)))) (q (q (q (w 0xcdc1f3852b0b52 0xc0c1128567109a 0x132c0e8859b0736 0x16843fd88590b12) (w 0x113420a82830486 0xc2f7820d109e 0x14c4265801d00a2 0x14200ec17d0142)) (q (w 0x64200ec01d0502 0x2b2448081fd006a 0x7440d240358006 0xd4c00581690c32) (w 0x17bc13882751356 0x117c00185310996 0x17bc22f83310c0a 0x28601a85310996))) (q (q (w 0x30340b488db0c81 0xd41408b0104de 0x13fc1a985010142 0x5a626585310bde) (w 0x1ac295895f1345 0x22ac4288883045e 0xcdc0b48451100a 0x2b8c28084ff032a)) (q (w 0xa0429884cb0bde 0x20d20b4c0350632 0xe6c06881d10c32 0xc29884cb09be) (w 0x122c04d87aa81a3 0x8bc5b88b410f9a 0x26e40288ab10a2 0x69411281d10c31))))) (q (q (q (q (w 0x3441d5809b0c5e 0x16242268b010fb6 0x17bc01a80a102d2 0xa0400185310996) (w 0x2e201ac051003a 0x2c04001862f08ca 0x224c01886408137 0xc1408b010136)) (q (w 0x28605c88ae8137 0x2e6028801d027a 0x2e401884571125 0x7400180350136) (w 0x17ac050403580a2 0x401a856d0137 0xa0c00e80510006 0x23f425b401d80a2))) (q (q (w 0x14631783f6806b 0xca205cc90d0865 0xa0c42480d1803a 0x5a61448030827b) (w 0x4f6141813d1326 0x14fc09e828b0abd 0x33433e89cc82fb 0x27043bd870f15e2)) (q (w 0x120c2438473133a 0x5f40b48839082a 0x441d85ef108a 0x5f609e82830512) (w 0x1d7a0d2c0cd0281 0xf6c1f6838500f2 0xc2424585b680f3 0x30a03cc34d00f2)))) (q (q (q (w 0x40402b8385078e 0xc2407081a500f2 0x20e4548834d0906 0x20ec29f88450062) (w 0x20dc09e82890002 0x2bd4320828302fa 0x1e6145813d0a7e 0x2bd4144862f092d)) (q (w 0x1e4141813d0a7e 0x8c4439869280f3 0x4f62498b968187 0x23bc5398b650ca5) (w 0x1b0c473898b13ea 0x23bc0cd417d8d7e 0x1c3c381867d11ce 0x5f436786a9096e))) (q (q (w 0x4f415682b70c66 0x121c046877b0926 0x18c4418828d045e 0x20cc22d8ab71076) (w 0x1e43fc851f1082 0x212400e883d108a 0x11e441d413d81a2 0x174162808d02fb)) (q (w 0x20f403c87f9027a 0x4f60688849003a 0x6961ce846504fa 0xb12106c27d07c1) (w 0x74106421b84fa 0x1c2425d420d827a 0x5cc0b1868d0856 0x22440bc83e700d6)))))) (q (q (q (q (q (w 0x17ac11788bb1142 0x89601886da82e7 0x27fa0b9c00102e6 0x8340b981a98352) (w 0x4f413e80010502 0x7436c801d12ba 0x4f413e800100f2 0x626018818882e7)) (q (w 0xa040d280791006 0x90e0b9813d04fa 0x6244508487012d 0x9f400082810bd6) (w 0x121451789d6812f 0x1d343b8805708ea 0x248c22c829703ba 0x14f445d81790a3e))) (q (q (w 0x17ac13e80010062 0x25c36d827d0002 0x410681a5003a 0x90c0b9813d04fa) (w 0x9f40d48000812f 0x25e04b813d0502 0x1d41e3836f081d 0x26cc21e831701f2)) (q (w 0x2acc49280bb025a 0x17bc29e8453069a 0x1b1417f40bb8bb6 0x1ac0e481631462) (w 0x4b628f822f07ce 0x110c4428337139d 0x1c7c3d680a3072e 0x105400082b31246)))) (q (q (q (w 0x38c00e85ef1832 0x9f4000820d00f2 0x4f41408097089a 0x6c09687828147) (w 0x31406687d70f12 0x834071801d0146 0x25c09e827d0002 0x403c801d0db2)) (q (w 0x28e09e848704fa 0x2a442458be31099 0x2ec178412d8406 0x2f8c52d884d0036) (w 0x1f7424c84730906 0x1fec3be80cd025a 0x69403c80e30146 0x113413e8001041a))) (q (q (w 0x4f41408097090e 0xe442d98b688037 0x2ee04c80a380d6 0x38440d8a230ced) (w 0x2ea096c06b08d6 0x10544d08ab70a16 0x410685ef089a 0x694320809704fa)) (q (w 0x1b6409e82810036 0x1e400e827d0002 0x234000401b827a 0x23604682c480f3) (w 0x248a04bc71f0f05 0x228a05dc2b3019a 0x4f40d2801b0436 0x9f4000401b803a))))) (q (q (q (q (w 0x58e14382c4827b 0x116400e816900b9 0x344424801b17f2 0x3444248bf91326) (w 0x113457f40d18036 0x7411241698036 0x5ce068827d0002 0x9f40b9801d06c5)) (q (w 0x42f580d102d2 0xef20b4c0d104fa 0x5a431680d1003a 0x34200dc5eb0036) (w 0x6e00d800104fa 0xe0a00ec2510245 0x3082068c351127e 0x8bc4b441238016))) (q (q (w 0x5400882de82d3 0x5e6144800082e7 0x9920c4c44d1005 0x4409141a5934e) (w 0x116422688808247 0x11cc24181728353 0x8961fe8172841b 0x90e3ab88df171d)) (q (w 0x282028c0510c0d 0x110212ac47f08f2 0x181a078c41d01e2 0x12cc12a42658c5e) (w 0xc9458a89c484ab 0x23dc165426f87fe 0x3e43fc427191ce 0x9f601f8a4684eb)))) (q (q (q (w 0xa263ad89e51755 0x172c2e183c912e9 0x201c2a185750466 0x18ec3de881306ce) (w 0x11e417a4297880a 0x1be215fc2870002 0x2002162c5f1082a 0x2a540c442cb88b2)) (q (w 0x201400d88090596 0x62614b880f057e 0x1d120b1c163100d 0x3842438777019a) (w 0xf9c20a820d15e2 0x17c41e18801101e 0xa5c15f880502c6 0x62431882870002))) (q (q (w 0x203a0b1c4051026 0xafc4028297174e 0x58c401801b1012 0x58c3ea881082c7) (w 0xa1e4ba82688313 0xd440b581ab1729 0x2acc3fc416b8bee 0xa5e43b8c148357)) (q (w 0xafe3ec80bf0eb1 0x6c436b81d504f9 0x7563de86f1029e 0xbf417f80211739) (w 0xd143ef811e8043 0x42c00c864b03b6 0x5345ce8195035e 0x8416982db022e)))))))) (q (q (q (q (q (q (q (w 0x1a9435586e90d9a 0x1ff43fd88571482 0xecc1ca85fb1016 0x1cd44a9873f0d92) (w 0x17f439e891d136e 0x1a7208fc7771012 0xa240ea811f02aa 0xd4c1aa83c507a2)) (q (w 0x17e407c8979066e 0x12bc2fe873d136e 0x12c56f411f882a 0x13c042866f014a) (w 0x29606c8ad2810b 0x179440380030ff1 0x6c40885e70002 0x76e14d880283ab))) (q (q (w 0x215c35586230041 0x1ff427683bb1412 0x1cfc36483371016 0x1cf448e873512a6) (w 0x123c40987fb0bfa 0x12dc0c481d51012 0x178c2fe873d123a 0xc8c28386d68043)) (q (w 0x17620eac41515ee 0x9f622c8ab908c6 0x7540148b3b140d 0x259428381ab0dae) (w 0x6ae2258415087a 0x118c0d58425052d 0x6ae2258415087a 0x6ae0d585f90ff1)))) (q (q (q (w 0x9f416e86e31295 0x1fec07c845f0f36 0x122c22585f11596 0x162c2d2818907f2) (w 0x6ac408801b1012 0x6aa0eac3370ff2 0x6ae0ed8287068e 0x20edc47904d1)) (q (w 0x30344a240db81b6 0x79400042698aea 0x79213ec2f503cb 0x247454441e58bd6) (w 0x534097814a850f 0x9461288000825f 0x1cfc3648be505fd 0x233a144c73b0e56))) (q (q (w 0x3340f3429783f2 0x9b6136800083cf 0x206fc25b01bd 0x37400040d781ae) (w 0x9ae135800081bb 0x2165c8f90001 0x934000427b84f6 0x98e1318000849b)) (q (w 0x2127c24f0001 0xb0c00042c18582 0x61e0c380008587 0x20c5c18b0001) (w 0x96c147418f831e 0xa3612d828c851f 0x20c8c25b0321 0xb34000426784ce))))) (q (q (q (q (w 0xb7e4c48000859b 0x2178ca3d0001 0x29c400040d381a6 0xc0e47d800085eb) (w 0x218ecacd0001 0x96c5a2432396b2 0x43e0878000865b 0x2198c25b16a1)) (q (w 0x96c4b343538ed2 0xd665e1800086ab 0xc21b1cbed0001 0x1ae4000403184b6) (w 0xdbe12d89d286cf 0x2086c10d0001 0x47400041f583ea 0x30612d80c0823b))) (q (q (w 0x20c6c25b0319 0x96c02240038006 0x7600e8000808b 0x20f8c25b03e1) (w 0xce4000425b85ca 0x6513800085cb 0x3be07a80ef0e01 0x3d623a848502e5)) (q (w 0x224a19cc06b13c1 0x24ac500438588f2 0x121c03f43918a86 0x1bc55c887a80ff) (w 0x8961f88224872f 0xb0612782c104d9 0x14cc1be835103e9 0x2b9a1a8c10d0996)))) (q (q (q (w 0x12c1a981f50bb6 0xd4e086837d070e 0x1e4c27185670c89 0x109c42d80db04d6) (w 0x9dc2e785d103fe 0xd4c2a68811049a 0x169422a846f044a 0xe6e3f885eb064e)) (q (w 0xb4c0ff895910b5 0xd4446188470736 0xd4c2a688110462 0x169422a846f044a) (w 0xd463f885eb064e 0xdfc1cb80470ede 0xc9c21b85eb021a 0x115423785a5044a))) (q (q (w 0x109c0b286468737 0x21ec0c780dd006e 0x31c5fb4037821a 0x21e4470819a82cb) (w 0x179c05543a982ca 0x2dc43b8a6a8757 0xb14222847911ae 0x218c23b846f002a)) (q (w 0x111405b887708f2 0xece23b846f002a 0x2ad4014839700f5 0x2b9c3e5837f0a9a) (w 0x235c2f488b9064e 0x2ad423643bd882a 0x10541938ae706fe 0x46608c88588793)))))) (q (q (q (q (q (w 0x38c1e488630779 0xb1425386f90b9e 0x38c0b98225135e 0x11bc23c8415089e) (w 0x211a071c3b308ee 0x1f0c1a4847910c6 0x105437c85f901c6 0xb1423381d2858b)) (q (w 0x11bc23b80e30692 0x145c2fe40e388f2 0x22841008848858b 0x243a100c8af0f72) (w 0x21721a4c20108f2 0xb841a481f904b2 0xc03c425985b6 0x15dc2a284dc85c3))) (q (q (w 0x1aec4504325864a 0x6421a4c2b50566 0x1374213803303fa 0xece2e785d1171a) (w 0x1d942048b4f1561 0x1b04519870b113a 0x5c40c8825f128e 0x186c03143bd9006)) (q (w 0xc9c2a484e50793 0xf4401983bc87a3 0xecc303801b018a 0xc9c1a483610352) (w 0xac5c343498a92 0xd240f88943000a 0x15241b081a90036 0x4f441c4349864e)))) (q (q (q (w 0x2e341e48606877b 0xc9c27283610352 0xe9410243c98a92 0x2e1c1c383830182) (w 0x213c1a4801b038e 0xef41e4832713fa 0x15340c384e4840b 0x151455483868793)) (q (w 0xf7e118818087a3 0xbf4367842f0c6d 0xfc61d2848887c3 0xfde2c584930301) (w 0x1621fec3f51491 0x1662448bfb0aea 0x100e2a281c712d9 0x10162dc897f0155))) (q (q (w 0x101620281c71085 0x1012102c205113d 0x1ec20185cf0bce 0x105c2398ae70052) (w 0x101c20483f300b2 0xc9c1c1837d074a 0x11cc02c44038a8a 0x1f0c2a28483080b)) (q (w 0x107623c847c881f 0x1dc014804515cd 0x7140c84045864e 0x16e44d080aa838b) (w 0xa4019838709ca 0x10ae43b8545064e 0x7cc21583eb0155 0x9bc0c843eb90ee))))) (q (q (q (q (w 0xac4e285450ad6 0x12241f889c5070e 0xd3420783eb08c6 0x100c2a2832701c6) (w 0x7142e2426f8bce 0xcc1e78b871562 0x15d41878031131a 0xc9c1d584731216)) (q (w 0x179c44f84030a8a 0x22d4055403384de 0xce2f383270066 0x95431c83b312fd) (w 0x17020e2c545064e 0x7144de85750c5a 0x2e1c1af8373079e 0x100c13780330036))) (q (q (w 0x1222019c545064e 0x176c03883250762 0x304573890b03e2 0xc9c0198005031a) (w 0xfcc20640338a8a 0x1064091832d062a 0x3062a2832703e6 0x63600883f30871)) (q (w 0x25b420481c700f5 0xc4c18b838306fa 0x7cc0608ae701aa 0xcc2428475031a) (w 0xf4203dc3270a8a 0xcc23a807b008a 0xe4a019c545064e 0x176c091818d06b2)))) (q (q (q (w 0x36c2428ae708ea 0xcc086854503e6 0x101c02c4045864e 0xc4c1c6839306fa) (w 0xcc086854503e6 0x280a022c045064e 0xc0a02cc18d07fe 0x11203dc3590bb6)) (q (w 0xcc03d832700b2 0x178c09f40458a8a 0x2ffc21a40c1859e 0xf6c0608767100a) (w 0x48c15e82048247 0x2b9c062847308de 0x2c1c2658a030812 0x151403d83990b9e))) (q (q (w 0xcc231810d03e6 0xcdc0228417064e 0x16e413584e48247 0x16ec000418d8c0e) (w 0x12c02a81230792 0xe6450185cf031a 0x2b9c08681f300f6 0x15140198045082e)) (q (w 0x2504456404b864e 0x295c5ff4055840a 0x15408481430cfa 0x132c1ed80c508de) (w 0x173c0c68463160e 0x15c20b8ae71406 0xe64025838300e2 0x7cc2a2807b008a))))))) (q (q (q (q (q (q (w 0x12e1938033021a 0x1561a78ab50705 0x2b9c025826b12d9 0x15140198045082e) (w 0x1161ed80c08067 0x1140fc8473155d 0xfcc1ff80330896 0x12e2438404808b)) (q (w 0x61c13d88b51091 0x178c02283270bce 0x112c23e8a80808b 0xcc22a804500f7) (w 0xcc22a807a808b 0x124023827680f7 0x14c33340c18702 0x15e40c584e480a7))) (q (q (w 0x1704182863e8247 0x7e416441438b8a 0x636019844b1072 0x178c450813f184d) (w 0x6e42c48222827f 0xbb408b819509de 0x1a8c4a987a901de 0x17f439f87350106)) (q (w 0x63c40185cf0a32 0x7e423884dd02e2 0x9ec09f8575116a 0x7cc0c6800304f2) (w 0x1ec02284590896 0x15142f381230066 0x14c0604045864e 0xbb439b890280a7)))) (q (q (q (w 0xd840f9805305c6 0x227c1938b8d0246 0xcc22c844b008a 0x211c2a2896d0bba) (w 0x1ee0198459008a 0xc8c48e8b250ac5 0xaa430981350e92 0x306308887b003a)) (q (w 0xaa430984db0e91 0x211c06080dd04da 0x1774091844b113e 0x22b403d84e50ace) (w 0xcc22a8459008a 0xbc42a2896d064e 0x1ee0198459008a 0x211a043c1ad010d))) (q (q (w 0x3be0198459008a 0x4c406282c10f25 0x69c481875703c6 0x41c070827703fe) (w 0x19f447b862905a6 0x12ec38787030d92 0x9ec40880650926 0x4d40ff80c0826b)) (q (w 0xddc3b7808701de 0x1ec1ed840907e6 0x25b427285dd0ace 0x22b40f98361171a) (w 0x1164022889f08aa 0x151409180330896 0x13ac0db407b864e 0x7fc481822d037e))))) (q (q (q (q (w 0x1c0c35188f70c4a 0x5c424984bb0e1e 0x112c44f80031186 0x19422a88ad07b6) (w 0x61c40884090ede 0xcc022845900f6 0x7fc42d408786c2 0x17c13881be8183)) (q (w 0x75c47782f90ca6 0x239c35184931476 0x1c3c33e8b650e06 0x1c1447586130572) (w 0x5c444f88cb10f2 0xd840ff89030876 0x116444f8455115a 0x230c26e85670896))) (q (q (w 0x11640c388110006 0x1514019804500f6 0x15140a140ef864e 0x4d6019845908aa) (w 0x78c08b80bd054d 0x1d842e7821515ae 0x14c43d8267026a 0xcc22a8459008a)) (q (w 0x63c30883270246 0x13540ff824d0006 0x61c04380ef0b9e 0x2f60f9854500f6) (w 0x18fc3db87990b95 0x7fc48180bd05da 0x7cc04380ef09aa 0x112c44f845506c2)))) (q (q (q (w 0x184419385450246 0x114019845900f6 0xcdc33e8bf480f7 0x21e25b80b90e1e) (w 0x11422c807b108d 0x246416f407b8066 0x226c17e40b98c3a 0xea436786a905ae)) (q (w 0x2e450082d9085e 0x1c3c38186c911ee 0xfcc3c98493096e 0x1754408830f090e) (w 0x235c2ba84dd0792 0x151419381f300f6 0x227c22a88ad1196 0xcc2258459008a))) (q (q (w 0x280440682d880f7 0x1c3c3308bbb019a 0x17540668493096e 0x121c26e81710f26) (w 0x15141938575116a 0x11444f8455115a 0x1ec019844b08b2 0xcc22c80450156)) (q (w 0x11ec456403380f6 0x2f606a8b2280f7 0x211a077c06f07f9 0x3a404341178de2) (w 0x45c3db8087892a 0xdec1bb889f115a 0x35405e887708f6 0xc9c03a806f0346)))))) (q (q (q (q (q (w 0x21c44f41238066 0x35405e887706f6 0x21e23d88ad064e 0x227c07483c11679) (w 0x4d623d88ad10ee 0x31406c82430a05 0x11ec4568087026a 0x1dbc02b803311a6)) (q (w 0x4fe1f68bb8810f 0x21e3db8123010d 0x21ec02a813f113d 0x2f409a80c501b2) (w 0xddc1e38379115a 0xc9c3db8087044a 0x1dbc02b803311a6 0x51a02ac3950246))) (q (q (w 0x4ba043c3c70266 0x21fa097c3d9043a 0x122c25588ad07da 0xc9c1be8533025e) (w 0x254062803311a6 0x35406c887b0696 0x22b41f68940825f 0x4bc2258455113e)) (q (w 0x21ec04a8047010e 0x234c06280d501b2 0x48c3b780570066 0x124c598408780aa) (w 0x22b42c482d307da 0x234c23d83d90296 0x230c28a82d081ab 0x211c174816b01b3)))) (q (q (q (w 0x12ac1e988ad07da 0x140c11880d50916 0x1404a834b008e 0x36204ac8d3001a) (w 0xac4088ad90462 0xcc46983ed00ee 0x1dc08b887a80ef 0x21dc44f876f0926)) (q (w 0xcc04a847b115a 0x227c02a81230ede 0x2e2a02ac08710ee 0xddc1bc8ae7090e) (w 0xc9c1c5808700aa 0x15601980f50066 0xb2a03bc4870155 0xcc19383c91652))) (q (q (w 0x135459482f4810f 0xc8c08a87b6812b 0x5c434680e101d2 0x8bc28a809509ca) (w 0x132c46180871022 0x9442428487130e 0x15c01988d3064e 0x36c43b889f10b6)) (q (w 0x14a06ac37b00ee 0x3a442387b705da 0x62c015868d10f6 0x8bc28a84e502e2) (w 0x21c4618811012a 0x261c2c785dd0996 0xc9c0f98485090e 0x216c02b803311a6))))) (q (q (q (q (w 0x1dc06d8877113e 0x25606a837706f6 0x8bc3b783ed07ed 0xdd440888c3072e) (w 0x21c285853306f2 0x177c2ed88ad130e 0x2b9c242847b090e 0x21dc44f8095017a)) (q (w 0xc9c42d807701b6 0x732043c03311a6 0x21dc44f80e9092a 0x234c1f687b700ae) (w 0x22b40ac876f0066 0x21c02a815102ba 0x1560438055026e 0x1e4c06680570cc5))) (q (q (w 0x9ec423408780aa 0x155c36340959022 0x49404f8b8e817b 0x2f40b7824307da) (w 0x298c129409f845e 0x1a84075891d017b 0x7740df868d0196 0x5c400188c30a2a)) (q (w 0x232c43c801d0522 0x2c442d822f0366 0x49c5b280bc8197 0x1b0c36389f5123a) (w 0x2c406582a91466 0x1dbc03a806f10f6 0x21e442d8095013e 0x1543c980571196)))) (q (q (q (w 0x156043803311a6 0x15602a808705e1 0x2aa03ac2090311 0x211c2fc8af1061e) (w 0x1054193810d016e 0x15444f88770896 0x27e5598846810f 0x112c01480870346)) (q (w 0x15444f8877082a 0xd4446b40558066 0x22b401988d308f2 0x11c024876f00aa) (w 0xcc01481a300de 0x2ca42f5826c8053 0xe6c0d1404989c6 0x261c1ba80490056))) (q (q (w 0x2b9c46b85df0bb6 0xc9c014847708f2 0x22b4019845511a6 0x11e4055402980aa) (w 0xc9c014810d0093 0xa602a88ad08aa 0x21dc08780d70345 0xd2c01b40558066)) (q (w 0x8941bf847903a6 0xa4193803308de 0xabc43d403788aa 0x7400080dd0846) (w 0x161459481f704da 0x2a7c43d4001875a 0x9b400e80dd0846 0x400ec61f061e))))))))) (q (q (q (q (q (q (q (q (w 0x61c1e48a750bba 0xa401983270a9a 0x1914178885a8003 0x2ca413680db0f26) (w 0x234c193801d11ae 0x440880290066 0x67200ec3ad0ace 0x6dc2d6820f0d2e)) (q (w 0x1cac04e85150fa2 0x30c12186a30cd2 0x1c3c38480650462 0xf6c1fa84bd0ede) (w 0x21e401c834b0702 0x19417880ca80df 0x440883f50ede 0xcc4698037115a))) (q (q (w 0x21c4da8380810f 0x227c3c9806f03ea 0x161443b830f090e 0x62c135826709aa) (w 0xc9c0f9801d02e2 0x22b4014803311a6 0x159c0008811006e 0x98c4b6401d875a)) (q (w 0x7fc321406f8bba 0x1c0a043c621108e 0xf6c25e809d8daa 0x2de46988ad1186) (w 0x14c4b482d312ad 0x234c07a835f0f26 0x144c3db40539186 0x26f41a581a30de2)))) (q (q (q (w 0x7fc42d822f00a6 0x235c05b8381108e 0x230c43b889f010e 0x132c0c7826b04ce) (w 0x137427285cf0baa 0x234c193806f003a 0xdc45680290066 0x22b2000c0011022)) (q (w 0x14cc46188d3174e 0x601980370002 0x1054225809f00a9 0x22b2000c001113e) (w 0x200ec0010092 0x4aa01bc8d70bd6 0x402024c4b7120e 0x8c407085af1472))) (q (q (w 0x1dbc21f858b00ca 0xfd41e388c31022 0x142c299854d07b6 0xc3c1a3838306fe) (w 0xc9c43b844b018a 0xdc014803311a6 0xa421d889e8053 0x72029c703003a)) (q (w 0x230c01988d31632 0x227c01b80010062 0x7602988f70052 0x1d6415f8469140d) (w 0xa6c4018a0f0fb2 0x122c4bc87f88053 0x149c510879b0042 0x11cc01440218f66))))) (q (q (q (q (w 0x25d2014c5e31026 0x20c3fc879b023e 0x8440780290bfa 0x204c14d8803082a) (w 0x76c40288010bc6 0x11cc0b940218356 0x25d2014c4830276 0x9d42204037895e)) (q (w 0x17c42268415006e 0x3f201bc0211022 0x2bc4003871f027a 0x121c1108a4d0eee) (w 0x17c420a81630ff6 0x2cdc2a180370f36 0x84408844d08e6 0xc7438f8776800f))) (q (q (w 0x20440b187fb014a 0x24445d040538042 0x14c003880f07ce 0x1fec00d88090932) (w 0x1e6c010881102c6 0x11e44028801006e 0x16c5738806800f 0x20140ea849900a6)) (q (w 0x1c1a180e3101e 0x58c3fd801b1012 0x20442f8844d082a 0x1e01b879b0042) (w 0x2c1c24589950cd9 0xb7420a85f1000e 0x58c3fd80370f36 0x23640108811089a)))) (q (q (q (w 0x8413e8810800f 0x7944084007800e 0x84408839d0042 0xb4c049814c806f) (w 0x266c070810b0eb6 0x25d43cd804913d6 0x1c7c06682b30fde 0x116440087f9027a)) (q (w 0x58c3fd827d1006 0x1c35380211022 0x172024c037100a 0x18b41a186070a86) (w 0x14c1ea880e80a7 0x6c40487f90be6 0x204413e80071006 0x1a9c02480538042))) (q (q (w 0x282401b8805000e 0xde010881104fa 0x17cc13280531009 0x11642a480370916) (w 0x1b643fc80211022 0x8440887f9027a 0x204400d8bc68093 0x200401b848b0042)) (q (w 0x12600388030092 0x25d41e383d30b81 0x18b401b85430aea 0x844088049101e) (w 0xd0c2f987f8806f 0x124407803700ba 0x8440880071006 0x1e010881104fa)))))) (q (q (q (q (q (w 0x442010c0a7076d 0x31413640378036 0xb9c32981848093 0x1ba41f7801e80a7) (w 0x16e13d8006803f 0x18b426f85d50c41 0x3b2032c5750a86 0x1b6c03c40438086)) (q (w 0x1be23c88930a86 0x21e30385f30519 0x1941c881670661 0xaa436d862d0036) (w 0x1d1a032c1b300de 0x14a04fc0cf00be 0x1b2433e86a30fc2 0x1d1c03581a8814b))) (q (q (w 0xbdc0d9806f010e 0x19603f80650c5a 0x2d9c2ba842109c9 0x18b4043806502e2) (w 0xef403781b305ee 0x1be0bc800680cb 0x1c03fc2831071 0x1b6a032c9ff00ca)) (q (w 0x1cbc1f388810692 0x213c003822f0a2a 0x19444e858b13fa 0xe1409e801b112e) (w 0x1a032c07f1072 0x15e42e3407f830e 0x11cc2128058814f 0xb5c11486ae80b3)))) (q (q (q (w 0x1b3c5cc82fd0602 0x245c1d1823e816f 0x1a6416d82f91706 0x2f62c589531702) (w 0x14645fe80030f5d 0x11e43dc40c3800e 0x6e40f580bc8197 0x1cec39587350d46)) (q (w 0x1cfc36482ff052a 0x2f611785290bfa 0x117c081818f0091 0x2f40ca8b4701c2) (w 0x1b2433e82ff05a6 0x2f142fe82a90e7e 0x1e429482e10f5e 0x4f400387b7045e))) (q (q (w 0x10a406587ab04f6 0x1eda024c5a5049a 0x1243d481f9027a 0x1143d340498f72) (w 0x29e40764045860e 0x31c01987a7083e 0x254c2438773024e 0x1ebc39f87350cfa)) (q (w 0x1eac03c82e10bfa 0x1c0fc87a308f2 0x2f609e87b70186 0x1160fc804500f1) (w 0x2f402284790f55 0x1ed409e87b7000e 0x11613d87b90092 0x20e2024c3630e95))))) (q (q (q (q (w 0x151c38b40bd83f2 0x1f8c00d81de8187 0x32e308831101c6 0x32c067c4790fe9) (w 0x284406740cb8622 0x17cc38640cf8622 0x18e42a18afd01ab 0x13d43f880cf0346)) (q (w 0x32e18880cb0e02 0x1d2c3f8821b0f89 0x1c32067c6e50622 0x2c3c2b840d98506) (w 0x2a3418b81a30a86 0x4f438640e9819e 0xf82074c0e901eb 0x87c00b87c91482))) (q (q (w 0x9b442b82a9059a 0xcec06286c9123a 0x4a4183873f0e7a 0x2df4391800700e6) (w 0x178c2f387f5020a 0x3a443d81f30dd6 0x5b40658733019e 0x68c18c8a8d0622)) (q (w 0x32e18583170d7a 0x10a423c808d0e65 0x23606581ef0dca 0x1743f880d50685) (w 0x7bc0d187010d62 0x1bbc003808d0196 0x32c0f7874a811b 0x15444d040cf8dde)))) (q (q (q (w 0x68c06787f10c5a 0x1fc2067c08d0dde 0x23406786b101b2 0x7fc386408d8dde) (w 0x35603c8006819f 0xe6421885e7019d 0x33e046838d0726 0x1bbc0fc80f50ee9)) (q (w 0x2341c98399071a 0x153c22c808681d3 0x176316836f00ba 0x109c043c48701bd) (w 0x3a406c805c81bf 0xc5c0d181f90eea 0xe341cc83930196 0x17606786ef011a))) (q (q (w 0x150c2a880df01a9 0x35631689a1089a 0x1e41838b61179d 0x24744f8843e81b3) (w 0x17f454b873d01c2 0x122c1ed887e81d3 0x60c184837d00ae 0x143c29089f3179e)) (q (w 0xd8c37280e90a16 0x259406280d9000e 0xe641c98313062e 0xc5406a887b071a) (w 0x11e439981a3011a 0x17438086ef0196 0xc4c0ec844680af 0x12400340e9862a))))))) (q (q (q (q (q (q (w 0xe641c9831701b2 0xc5406a887b071a 0x11e439981a3011a 0x17438086ef0196) (w 0x3840d281068093 0x247425b848b01d2 0x1cfc39e83e30cfa 0xc2c35e85fd059e)) (q (w 0x1ccc0d180d510f6 0x15c22586eb08f2 0x1c042438017018e 0xc54377804900ba) (w 0x1b9200bc0cb011a 0x5c28585210096 0xe4c02b844b0dd6 0x1ccc06a887b071a))) (q (q (w 0xc5402e870108f2 0x68c06586ef011a 0x324052873e802f 0x142c18380730e46) (w 0xd54003894502e2 0x68c061857509c6 0x32c18583170d7a 0x68c06a887b053a)) (q (w 0x17438084790e66 0xc5400b80cf0dda 0x12606586ef011a 0x2f3c225808712c9) (w 0x17438080170092 0xe641c986ef0196 0x1a00bc08d071a 0x101c11240498516)))) (q (q (q (w 0x15e2578b088097 0x5ea02ec1f30471 0x187c05c40878922 0x2962c5894e811b) (w 0x1a05cc551000d 0x154c00340c38a96 0x33e2a380068197 0x1a06ac54d000d)) (q (w 0xa0c00340d98a76 0x3f613f800681d3 0x1a080c237000d 0x1c4003406d80da) (w 0x4160cf800680e3 0x1a085c1a1000d 0x6cc0d740078396 0x43e0d98192821b))) (q (q (w 0xa42088c1b30321 0x6cc03e41158366 0x45e0d9828e80fb 0x138208fc1b30519) (w 0x17ac00b412380fe 0x13840fe8110824b 0x33c091411189ba 0x49407a887a8247)) (q (w 0x8d200bc0170bc6 0xcc49e40f594da 0x3f607e8846824b 0x6fc0cc802507ad) (w 0x1bd44c587eb133e 0x25f4122806b067a 0x227c01880aa804b 0xd3c0238aca8063))))) (q (q (q (q (w 0x4be1998964808f 0x2e2088c5db0221 0x37a099cb37023e 0x105400680051486) (w 0x2aaa002cb370a86 0x5dc47a400d882a 0x75c0f040df80be 0x1b040294135845e)) (q (w 0x222c35b89470cf6 0x145406f8653026a 0xf143b540df845e 0x4de5818446826b) (w 0x4ee1508033053d 0x27a209bc135026d 0x188206cc0d90216 0x5400b410b843e))) (q (q (w 0x1392005c00b0022 0x2a008c0cf00fe 0x12ac005401588ee 0x514444413f88de) (w 0x2400780168287 0x85c08640098026 0x4e127896e801f 0x2c72007c04d001d)) (q (w 0x11cc005404d81ee 0x1fc067800681ef 0x2160428978800f 0x24c0fd84af16a9) (w 0x240a780f907f6 0xf8c05b8388828b 0x1c6c1dd40b7891e 0x7460341478e1e)))) (q (q (q (w 0x2e605c8b36803b 0x14e364867d00a5 0x22920a6c543166d 0xf343df41518902) (w 0x566226811f041a 0x106c25680850361 0x2422042c009029e 0x159c49a414f97ae)) (q (w 0xe1c19b802b09ca 0x202015c32b005a 0x11d4005402d8a86 0xfa44f3415d890a) (w 0x58e447876f1252 0x81c14c80b5065d 0x4ac18087450212 0xacc06682fd03ce))) (q (q (w 0x5ae03b879282cf 0x19f4330868702ce 0xf9c4ce870f0d92 0x22b442d888f11a6) (w 0x2aa0b3c8cb10f2 0x1c7c3db416d94aa 0x211c0b3816b02da 0x59e45680fd10b6)) (q (w 0xbf425b88571641 0x251c363870f03ce 0xacc33a867b0cfa 0xc0416b80f482d7) (w 0x1ad436081e705fa 0x1a04342890511ee 0x18407680b50256 0x5ac08181090076)))))) (q (q (q (q (q (w 0x3344f582b30e3e 0x21e446584290077 0x3f442d87930b4a 0x1dc4478167115a) (w 0x1840198c0680c3 0xce4447406182ce 0x22b43c980cd003a 0x2d603b88d300c2)) (q (w 0x55408b80f9048d 0x5ac16c87b710b6 0x17ac38788d70cda 0xa94084848b0cfa) (w 0x232c447816300d6 0x22b405a806110f2 0x1e4c00e8009019a 0xf7405b406180ee))) (q (q (w 0x19f4363870f097a 0x1de15281090cf6 0x2a05ac3c10cd9 0x39c02940f5890a) (w 0x3f633680b50e1e 0x17e40a287cd0015 0x177c0078b468207 0x78a007c04f12f2)) (q (w 0x2416f404f8012 0x4ae0048392822f 0xbb20aac009135d 0x2412541638012) (w 0x5b6004823282cf 0xa1201fc009007d 0x241a9416f8012 0x26004808c82e7)))) (q (q (q (w 0x186055847900c1 0x1054046caf10419 0x52e007814a8157 0x1820bcc5ed047d) (w 0x3e40a5417b889a 0x65c53681bc8297 0x2de4fb80b68307 0x61e152810907ba)) (q (w 0x1e2a0c4c04900c1 0x384046418d890e 0x17c420a83e70e8a 0x3a40a0408d80c2) (w 0x1840bd808d019a 0x121c01d8790811b 0x216446388750852 0x196a01dc189011a))) (q (q (w 0x18401d808d81d2 0x4ae02b812a8077 0x10541f385f10259 0x4b20a0c01b1722) (w 0x21141408859030e 0x231c43a806b0be2 0x6c5c88b5d082a 0x5041b641878282)) (q (w 0x5ec030803b030e 0x25e04b87a68077 0xec03080e9106d 0x12602486408283) (w 0x144c3d380f90155 0x20dc140884d045e 0x6c443817b0be2 0x18401d8141111a))))) (q (q (q (q (w 0x20ea01dc03b0132 0x17c406180e904ca 0x1840bd803b1272 0xec04d80608157) (w 0x9c3d540ab8156 0x32013c0e101f2 0x20ec013820302b2 0x22ac0ba8851045e)) (q (w 0x9e23c85f10036 0x26a00ac4a70029 0x18401d817b004e 0x262013c0ab00d6) (w 0xec013888308f2 0x1e4438f87b4804f 0x17c420a80288077 0x1244d0402988a6))) (q (q (w 0xf1c1fc40498196 0x11cc106805d02aa 0x32c30a805d8906 0x124013806101d2) (w 0x17c40288061004e 0x9c03080cb08a6 0x1461ab885c8093 0x17ac2d3854900ba)) (q (w 0x47a055c02700c2 0x17432040c385ee 0x114c2f883c30a92 0x231202ec2f70966) (w 0x22c42f580bb031a 0xa445d40bb8036 0x144c2f585ed0f5a 0x17602e80bb045e)))) (q (q (q (w 0x9c0b784870075 0x124061805d06da 0xee0558061004e 0xa445280a50f55) (w 0x2ac01d801b01c6 0x26c03080270092 0x22aa014c03b00c2 0xec013802901c6)) (q (w 0x1842a18564804f 0x9c31d89a1004e 0xee040802980c2 0xec2a18b3702b5) (w 0xa40138061089a 0x113405c808c8053 0xa9405b81088077 0x1ee2024c3dd00d6))) (q (q (w 0x1e5407e8a7b0206 0x334064812f15ee 0x21f45b58049018a 0x1ac21481cf082a) (w 0xbec28d812d0bd6 0x2cdc20a85f10036 0x2cdc04c8543089a 0xec2a1811f089a)) (q (w 0x113459b809b05ee 0x1ac03b403b8a86 0x21412081668093 0x2e4208405d895a) (w 0x5aa03bc03b089a 0x107c05a87730f46 0x38407c809700d6 0x141b28487001a)))))))) (q (q (q (q (q (q (w 0xbdc2f8801b0266 0x184226802700ee 0x9c01d84110052 0x1e2a002c02900c2) (w 0x364588151183e 0x26c18f8c1f1825 0xec4b0806100d6 0xa4030802700ee)) (q (w 0x255449e4005800a 0x9c00285eb0066 0x9e018800580c2 0x170c2e583a5173d) (w 0xdc4447402988e6 0x230c4568005113e 0x19541524027804e 0x1bea018c3e30712))) (q (q (w 0x39401885bf00a6 0x124c5ed88e31306 0x1ac28d8087067a 0x235c23c80268063) (w 0xb5c2ff40278bd6 0x7600e80268077 0x9e19e851b1305 0x2112029c06907d2)) (q (w 0x2a543c1406197b2 0x3a2034c7910f16 0xacc00d88c1067e 0x223203bc49306e2) (w 0x6c03b8887174e 0x3a2042c01b076a 0x21e42882b30416 0x6c2f5835d11a9)))) (q (q (q (w 0x2360028063003a 0x20fc03b828110a9 0x14032801b152a 0xdc44604077803a) (w 0x14032801b00ee 0x140328069003a 0x21203bc01d0036 0x1a403b883704ba)) (q (w 0x7400d800500ca 0x21c140801c80d3 0x220c45580cd1076 0x1a60348787003a) (w 0x74034809b011a 0x14032806280d3 0x5dc04f4063803a 0x20fc04e84b680ef))) (q (q (w 0x18c249801d0036 0x2e9c42a4085908a 0xd8400d81190502 0x3a400e4087803a) (w 0x3ac0728252811b 0x6d451a8b1714c6 0x1cac48e825f0212 0x1b1c473894713ea)) (q (w 0x1afc36086c30d8a 0x3341178a3312c6 0xea04bc2b300ee 0x2764cd8b9701d6) (w 0x231c249892102ca 0x23403b809710ea 0x1a404280870566 0xa043bd408580c6))))) (q (q (q (q (w 0x5dc0ee40878efa 0x37c155865300be 0x14545b18bf701d6 0xac088405f8926) (w 0x1e242a4832715ce 0xf6c02f80c50bda 0x1dfc249858b0302 0x21c11784590f1a)) (q (w 0x1e2c3bd80e90a2a 0x1a400e87910036 0xae04280050f0a 0x258c07280eb01bd) (w 0x229c43280e9045e 0xacc41d801b114a 0x1444980cd16de 0xac4558787003a))) (q (q (w 0xae2f5801d073a 0x162c28e871d073d 0xe7400e4069845e 0x19445040858bd6) (w 0x11cc077800a80cb 0x236243802a810f 0x2a028c01d00a2 0x121c424409787ea)) (q (w 0x27e00e802b01d2 0x28cc1cf82b102f1 0x1c9c1f282db05ae 0x15640c0894b0d7e) (w 0x1454117858b0926 0x28ac3aa851c814b 0x17c07f86550392 0x124c2c5818101d6)))) (q (q (q (w 0x2c5a02fc22f0a2a 0x124c499805f12ee 0x231202fc515045e 0x14032801b014a) (w 0x234462805f003a 0x1400e80650036 0x282002c051013e 0x740158005090e)) (q (w 0xac24388d4800b 0x1b0a002c5eb000a 0xcc040402b804a 0x20fa028c273109a) (w 0x20ec00e801b06e2 0xcc30a405f80c6 0x214002805f106e 0x20600e80e900bf))) (q (q (w 0x11bc09f89f90015 0x17a005c45708ee 0x2154042c01d0502 0x122046c01d0036) (w 0x22f4046818d019a 0x7400d808110da 0x12600e801b05f6 0x1ebc04fc1530015)) (q (w 0x23143c582b5085a 0x150c5d9800d183e 0x124452863915fa 0x1400d806b011a) (w 0x17c2f9808100c6 0xcc4dd400d803a 0x1400d800d110e 0x334152400d803a)))))) (q (q (q (q (w 0x21404084870efa 0x56a024c0630926 0x2bf2024c049010a 0x18b40428851005a) (w 0x7402f85f3000a 0x74024809b0092 0x2c5c4748244805b 0x13645414049861a)) (q (w 0x124c02480310aba 0xe8435540318a36 0x1b7c3638245030a 0x19dc08386790cf6) (w 0x126c19e851b00d6 0xec1df4049893a 0x3341598ba900ee 0x2bf43c3403b80d6))) (q (q (w 0x17c2f98543090e 0x216002801d0c5a 0x394075803b1152 0x3401680310092) (w 0x1e22024c0630102 0x21445187ad013e 0x2f6c47180e50076 0x1ac19e82490092)) (q (w 0x204006802d0062 0x1400e862d00c6 0xc400e809b0bda 0x18c040800d005a) (w 0x18e45938afc8077 0x17c2f9800510ca 0x150c57e4049803a 0x229c2f688b30c72)))) (q (q (q (w 0xb401880490076 0x17c2f98081000a 0x360068063003a 0x7400285a500a2) (w 0x59403b809c805b 0xc624982b31242 0x17cc002834316bd 0xc4006801d00be)) (q (w 0xb60318081005a 0x17ac01681250131 0x2b72016c00d000a 0x1182018c85f0066) (w 0xc401688890686 0x14006805f0be6 0x104c149402d803a 0x17c2f980050686))) (w 0x26c016800d003a 0x2c01d005a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1117018615159128116),(1,127008962437172),(2,983093),(3,72846230033291969760231464),(4,76473450466218299956371508),(5,9445854494552757633183),(7,38219808106123012211099813100884451369),(8,8892393618947298459688),(9,9076816018191838306356),(10,123710025187543),(11,9798992004),(12,1950091625946628101),(13,2040039),(15,29962032551311633104973249542144464379913752297488),(16,11806461199907992092717),(18,8539151965799054203323719153483817),(19,255044968012293734397047545864),(20,633901773822875883871728435320),(21,6510911005433887160928994024882217),(23,6510092319),(25,16175112393),(26,60479649857598),(27,1121520016971981000),(30,13209129831199069216775),(31,132503634845841),(32,153936527155207),(33,25994524856627063637032964),(34,6752219967892903854110),(35,9076770979995601412231),(37,123709689569481),(38,74357129229057803783757959),(39,12483674284),(41,31133418946813199529615377),(42,1031442525657808948),(43,972895730904850567),(44,76473450466222697599901831),(45,12281348136),(46,40047658869512154904747417920039207057),(48,9187559538524221726817),(50,136903559970902),(52,34897455097190668254622602422024083532443346632745),(54,79723788034088),(55,16710533160),(56,110510113611816),(57,206716306792489),(58,12952436776),(60,1026874047126208553),(61,136349978919008),(62,900795251014271017),(63,125905154768936),(65,25300836383),(67,76472528002909975883161735),(69,4612122911576070422557),(71,66527433596959),(72,596749970605233053198351302801),(74,136347495333928),(75,981899631423725713),(79,9445854494552757624989),(80,138555176222816),(81,4990007617582793154330995397828649),(83,77380144857962414540718253),(86,139104864895072),(87,122414069741461539915972614),(90,53328394502152),(94,139102583701625),(95,1085494519158989007),(96,1116993320955412532),(103,132506789388328),(104,609136625549358438072846942343),(105,968361341596360756),(106,128108474212392),(107,10000425012),(108,9076883578784056729640),(109,10537312308),(110,10000310324),(113,15101255881),(118,25994340227052891329839108),(120,9076798002144061153427),(122,14631420061),(123,16980230348),(128,132503030849576),(130,96218475716648),(133,9445872513899807907892),(134,1035923583015108649),(135,1026915284114505769),(138,136352328237097),(139,139100905914420),(142,9335083923479846879284),(145,8892362092100639424552),(147,153934379589637),(148,544975691784421417),(149,7969961827572535935108),(151,1031443076353261701),(152,11806479192864413949969),(154,9445818463005751959728),(155,42540285934638239735802494555430191254),(156,3578997148810605830161),(157,9298244507111969988713),(158,16711606324),(161,13577884612119143186529),(162,72845713664078841734471825),(163,1945612220541706319),(165,4665503919204469264050270221099049),(166,9335174030110769217751),(167,55011954472556306771705897),(174,1687709),(175,34155991790804699074535465),(177,105015642783903),(178,51682885214227),(180,11806479219254303727645),(182,1139543212245393585),(185,594281345004101858084899029044),(190,16980033632),(191,49187358565168815286001853822555709444),(193,115463336714119711488811016),(197,125905692565556),(198,139103656787996),(199,125905155432500),(205,119996218165282677155143698),(224,15100985372),(225,210014103412795),(231,876630),(233,136354543026296),(235,1819512527936544812),(252,16979533911),(255,12953509940),(256,1134975282261442590),(265,8301967182756440096913),(271,139101174472756),(277,14906410425567597305916),(286,7932955736241568268447),(287,37480722248663321169739820),(289,508960086958440465),(290,12101528030948740333609),(292,47833453682696),(294,12282388532),(299,34155991790804698604773417),(300,558512880690389039),(301,138551418126388),(304,14942340134597927993410),(308,9335137995816192131278),(310,846774597487591476),(316,12953510009),(323,235851754315793),(324,113945427931266051492814896),(331,68177841971287),(335,9298194951023394496617),(337,1035937877672796265),(338,436900845800726548),(353,139100906020916),(354,206716307038281),(355,9298240003512342618217),(362,9298239987019668201577),(364,1157564208629350464),(370,1085494519158644788),(373,1040457421426327604),(375,1135012671898640540),(376,136352394838068),(377,207265525981278),(385,972892981722914868),(387,66525352763412),(400,1121528813736173783),(404,15302312061),(410,8597155631330307121300),(417,1139547611433148617),(418,812186592599971412728172576772),(429,7933045821429597528223),(435,71335072983965762107768884),(436,108210962388052655999623236),(440,56631359103049),(452,15053020595190753755202),(455,138555176222772),(463,13577312604388663361577),(467,76171182117838041390915780),(468,982999349021063523815769055261),(471,138555109965948),(475,544992733879058492),(476,1612345848116158543),(479,292768064666238984),(485,1585320401457242185),(495,279807698175895012607363719185),(496,53171269989667405922270528088012300317),(503,2271892347914856037619194541916176),(526,139102583201888),(527,153936527171606),(535,1441187617906696221),(538,544992732268101649),(568,1139537163924217958),(594,9150598493085333971064),(614,21542740062),(637,175926223011871),(688,1860043277463117897),(701,7647077554179324191300080129089544),(721,131407076245678),(735,1540287703517159497),(804,1139528366354800704),(809,1823994134176776196),(815,1108009218291196054),(824,3837283095438648573960),(827,3837283095438648590344),(829,3514649),(830,3547417),(831,3350811),(847,53330676514847),(849,3547433),(852,1783483730447679532),(853,14942340130748496445506),(854,1819512527466643500),(861,139102582915100),(868,3547457),(871,175926222905385),(872,3318085),(879,3481929),(884,14610298737421724516418),(905,1612398074985766950),(906,508963389050642505),(917,3481969),(918,3481897),(937,1463717712080592900),(954,1117012568181407864),(985,544997683828957215),(998,9076784491345179041942),(999,6004316231099598000573751083728900),(1010,139101106602048),(1011,7647077552063519062147233674240041),(1067,193520556679241),(1072,138553766936697),(1083,125908511432852),(1119,175926223003677),(1126,262463238002875734110222065670),(1128,1008906928287907892),(1133,9076811514592278274198),(1137,423386198426435592),(1139,3383639),(1141,3416445),(1147,3383679),(1162,51681409089596),(1166,3514721),(1179,1153060608666992819),(1186,1085497268072390852),(1193,3383655),(1213,175926222913567),(1216,3837359660480806305800),(1229,436900845264027708),(1235,1787969188669833225),(1243,3514697),(1244,9150553435095270719608),(1247,123158255108148),(1277,1035937873579024425),(1280,9445872513900143747260),(1286,8892371100950437871782),(1293,1135007172125007933),(1295,1080973869852729385),(1296,544997683829129289),(1305,1441214007528095785),(1312,23623114843),(1314,15302312057),(1317,139104864895004),(1321,9150589481488032718968),(1327,515044718533180521813973803150),(1331,136354744500320),(1333,136354743689336),(1334,25635987503),(1342,1139543212379906212),(1346,9445872508951535780027),(1349,14905446628855839596585),(1351,1585320401457192977),(1354,508963389251969097),(1357,109959283499049),(1358,423374103261962269),(1361,76170591758970140002320532),(1369,7969961829224622252167),(1379,1080973873946501225),(1391,1035942826683719814),(1395,1031443076018151572),(1400,9076770979996205965462),(1413,136904097587335),(1415,9335137996365948010660),(1431,111225344864159681416273961),(1451,206716307120201),(1453,139104327958556),(1460,4169432588350818664456),(1480,1080990367828746281),(1481,14610321264217631965228),(1483,436900845264011312),(1486,14905446628856040898589),(1491,62129319977047),(1492,2693517401725944012820),(1498,1121524412534521928),(1502,16711688244),(1503,136902083084340),(1506,544997681681367081),(1517,51682885574663),(1528,111225344864159680141066285),(1541,89464347903048400192700433),(1542,125908712800453),(1545,16979329052)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2665516 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x12006c639013d 0x7a45f840058bce 0x2a3c245857a803b 0x14b43f38a20805b) (w 0x2312018c3e700e6 0x11e4467403b88e2 0x3fc3a983448093 0xb61f4802c80a3)) (q (w 0x10e083804306d5 0x4a40ca83371419 0x25140b883190376 0x1ac296857514fa) (w 0x17e039873f0d46 0x1cf448e80670059 0xd0401e8344805b 0x1aa43688653134e))) (q (q (w 0x1cfc33e85170d5a 0x1cf44db873512a6 0x7e4457403d858a 0x19e05e884880c7) (w 0x290413083cb0d55 0x2fc134407390ae 0x20624180f680ef 0x25a042c1630479)) (q (w 0x2bc4040408d8802 0x213413c8836812f 0x26e14b81ce8133 0x229a04ec2971131) (w 0x96431340498092 0x7e4440409f8b22 0x2ae09d82c6814b 0x2de0398b9d07c1)))) (q (q (q (w 0x1542258ab31091 0x2e600288a1082a 0x303402780050025 0xb9405f80d90246) (w 0x4e00285f50996 0xc0a2805d01e9 0x5fa02ec00501f2 0x10bc03980ed0d1e)) (q (w 0x2cc02e8795024e 0x24740228771020e 0xb4364867d0d46 0xc1c39f873d0106) (w 0x231402d85fd00d6 0x212400185f9053e 0x1054467887d099e 0x1405c88911142))) (q (q (w 0x8bc02d88488177 0x17f41f38a210512 0x224405d82d511aa 0x1cd205cc0050172) (w 0xec44882c50ac2 0xbcc46a40bb8852 0x2ec05580330bfa 0x124c03380030076)) (q (w 0x2e600280b90852 0xb54055852d0025 0x31c01e40bb9122 0x29b41568127060e) (w 0x13ec01088c500b6 0x23dc00182dd12f6 0x212410086c90cfa 0x2ec2fe873f0e6a))))) (q (q (q (q (w 0x11ec07187951122 0x22bc467887d1142 0x19a010c0050172 0x8421480b980b6) (w 0x8c02840bb800a 0x914183833d020e 0x26dc39f867d00d6 0x1a2011c5fd0e7a)) (q (w 0x162c0f685af0772 0x2354519822f073e 0x2ec01188910066 0x1b244a988f70e56) (w 0x17f439f87350e76 0x19c001803b0156 0x21f426780210852 0x1403a4021800a))) (q (q (w 0x8412d885c8047 0x1c41c14021800a 0x15422580d5069e 0x9b2028c005064e) (w 0x16a034c005084a 0x1b4003405b800a 0x1e0028101020a 0x269c08980190085)) (q (w 0x29041c486e90cfe 0x20c1db82d710ae 0x24744db873f0cfa 0x5c05888310e7a) (w 0x254c4db8369000e 0xb439a873d0ebe 0x1dec41d82a3058a 0x16c4198837107e)))) (q (q (q (w 0x1a4154821f022e 0x177418c8333090e 0x4c58780110b9e 0x7e423c8575019e) (w 0x14028841500fe 0x1cc5ce822a800f 0x121c144877b044e 0x211441983e70976)) (q (w 0x1cf448e873f0d92 0x464228b5702fa 0x2b1c00880751061 0x26c003805b106e) (w 0x2e4002802100a2 0x11cc03b4007800a 0x17d426580d08027 0x230419380550896))) (q (q (w 0x142c2948519143e 0x10d43b34019800a 0x15422580c5010e 0x38c43b8483064e) (w 0x90c3af4043800a 0x2acc0438043108a 0x1542258019018a 0xcc43b8483064e)) (q (w 0xd6a00cc005082a 0x2140ca80810e26 0x254c1268415023a 0x144fd85fd0e6a) (w 0x20421180568087 0x1406b80dd002e 0x26404180450086 0x17f441b88871106)))))) (q (q (q (q (q (w 0x6417589fb08f2 0x660028021000e 0xe7c1f2801d047d 0x70c59786cf178a) (w 0x23dc39f86c9045e 0x17f439d872b0e6a 0x10c022401d8b16 0x314010805f06c2)) (q (w 0x140038019060e 0x2e740eb83b6808b 0xd8454d8073085e 0x1b24367873d123a) (w 0x14629685fd0e7e 0x14408a80450319 0x17f42fd82f70106 0x6402f809b0a5a))) (q (q (w 0x23a022c021000e 0x31402140578a5a 0x215402b87a1060e 0x10e02f83611062) (w 0x7fc2e383fb0ebd 0xd9c0c5804f0b32 0x17342ea8081005a 0x87c5428a01126e)) (q (w 0x15d420a863502da 0x114021402d800a 0x1c29685fd005a 0x2d6a016c0210032) (w 0x4402885f90062 0x1cac1b08143082a 0x10e29685fd0e76 0x216441885f90061)))) (q (q (q (w 0x7fc3bd4031882a 0x1ecc0764045800a 0x1f3c0ff8041108a 0xc1c20f868f0166) (w 0x121c022812700e6 0x7e426780430062 0x1a8c33e8a9b00d6 0x50c39e891d0e7e)) (q (w 0x17f439d872b06c2 0x8401680050a5a 0xf2016c0070032 0x1e1c093842f117e) (w 0xc1c08380b3090e 0x1b241b08a9b00d6 0x14b42fe873f0cfa 0x234423c805f114a))) (q (q (w 0x17c452809f1076 0x23dc016804908f2 0x6429685fd0e6a 0xc60028021000e) (w 0x2cc01e82ad1465 0x1b3c09388a51156 0xc23c8307020e 0x2a6c0358011085e)) (q (w 0x1cfc33e86c906c2 0x1f94002852d0bfa 0x144df40119826 0xb4024801108f2) (w 0xc401080070032 0x7e402886ba8023 0xb60ff86488033 0x27400380670032))))) (q (q (q (q (w 0x440198021014a 0x740164019800a 0x14a426780030076 0x440038019113a) (w 0x19c002802103f2 0x84008841d0022 0x46002806e800f 0xd3c2a480470705)) (q (w 0x17c4226832700aa 0xe3c46b4019800a 0x211a00ec005000e 0x4ba010c05b0022) (w 0x16c423402d81ba 0x8600380208063 0x233201dc4870039 0x2d4152859101ce))) (q (q (w 0x126416e80351336 0x1ac43c88cb0f6e 0x4447885b0042 0xec3c980131186) (w 0xf6002801d000e 0x4340b0823b0151 0x52c0078adf00fa 0x294c044835b009a)) (q (w 0x2140b184830102 0x4740c789b9007a 0x4010841504da 0x17e400e80130966) (w 0xec0038847049a 0x215c05b400f800a 0x1c3c0a381831482 0x19f447b872d0d8e)))) (q (q (q (w 0x146c33986790cf6 0x187409a835a807b 0x1edc04282110102 0x3c15481170d3e) (w 0xf408480c5023a 0x211c126803b0f26 0x10542ba80131186 0x1ac43c88cb003a)) (q (w 0x4447885b0042 0x57a007c005000e 0x211a009c3e70a56 0x4c01dc8c30006) (w 0x444788d310b6 0x84003800f000a 0x3e00e8007015a 0x1400c813d106d))) (q (q (w 0x107c07080968027 0x231c4608859007a 0x1ac05188750f22 0x105424385f10026) (w 0x64226814d1722 0x4f441d40138036 0x3c00984790083 0x3e0028021003a)) (q (w 0x7fa009c00505e1 0x4c0074043800a 0x140078bbd000e 0x4e0038030801f) (w 0x2bc46681d71229 0x19f421786cf0212 0x59425b870f0d92 0x21e4465849317b6))))))) (q (q (q (q (q (q (w 0x223c243879300d6 0x3c44f80050002 0x4c003885b11ae 0x4e00388d7015a) (w 0xd9c15280c50669 0xa42ea85d70926 0xb640b6810b126e 0xbdc000888f0aea)) (q (w 0x1423c88ad043e 0x1454a803a8053 0x1174011802911a6 0x227c0098479115a) (w 0x1c46b8001111e 0x2a12003c005001e 0x172a009c0050586 0x9c3af83db007e))) (q (q (w 0x124c41f806b00a6 0x4f441b80131076 0x15d4019862d0a86 0x4e00284790036) (w 0xf6c04683df0ebd 0xc9c0b9851508e6 0x20dc030884508b2 0x14249813d000a)) (q (w 0x8c09e8bb48047 0x20fa011c005099e 0x6c0118027827a 0x1423c8041000a) (w 0x1c5409e88448047 0x6c01380050926 0x4c0118041000a 0x11e400780650042)))) (q (q (q (w 0x1e002801d000e 0x14016400f8bc6 0x197c46d80148027 0x3ec00b401d8892) (w 0x112400e801301e6 0x3c04a401d8bf2 0x4e43b74021800a 0xaa434f87b700ba)) (q (w 0x4010888f04da 0x211c126801d115a 0x8e00280db001e 0x1dbc60582870d41) (w 0x5c401787b700ba 0x8428d87930046 0x22b444780031186 0x3c0008847003a))) (q (q (w 0x4dc2d14023800a 0x2142bc8241014e 0x17e41268003021a 0x135c2e34027800a) (w 0x21413682190b92 0x9c0e882ef0476 0xe41a0898107b6 0x31406380ed01c2)) (q (w 0x49c20f87b70ede 0xf434f81390212 0x18fc01181210576 0x93443c88cb0c22) (w 0x223c010851b00d6 0x420a80031186 0x227c00e88ad05ee 0x14003800f108e))))) (q (q (q (q (w 0x146c12b800f11a6 0xc461888f0042 0x211c44f801d115a 0x304002800f0002) (w 0x76002800f108e 0x230c000888f06e2 0x1400788470006 0x9e007807b0047)) (q (w 0x4c2014c11b0ee9 0xae28d822d0056 0x55c0a482130051 0xe8c3094029894a) (w 0x127424d83ef11d6 0x41c47186770cea 0x58c014804e805b 0x297c04981d28053))) (q (q (w 0xa40c5824104da 0x211c12684770122 0x140ab840b001e 0x7c18d82448053) (w 0x1b7c32985bf0772 0xb5c54588e712a6 0x2ea433886730cf2 0xa40628109077e)) (q (w 0xb407080e501d6 0x1e4c15d802b0ede 0x133c12487b7004e 0x1ac43c88cb000e) (w 0x7419e80210a36 0xc4618001111e 0x3c01188ad108e 0x1e4a00fc0050b4a)))) (q (q (q (w 0x943618169004e 0x133c00f88d3045e 0x8428d8879000e 0x211c00188c3111e) (w 0x140078001003a 0x1400788470182 0x34c095815c8003 0xbc3cf4003800a)) (q (w 0x1f3455140038006 0x107c08480e1018a 0x1dec34f803d0f3e 0x20ec03580031436) (w 0x1844420883f106e 0x17c420a88330036 0x113400980110032 0x53a001c0070002))) (q (q (w 0x3c441f88451436 0x11ec00a8b0b002e 0x18440018321006e 0x642f8801b000e) (w 0x422680130022 0x1403780008007 0xe0018838801f 0x4009cbbd1061)) (q (w 0x12a001c0050006 0xc9c2a4817308de 0x1d7a00ac0050002 0x2c3bd81570056) (w 0xdc441d8639001a 0x1ac41982490f3e 0x20dc00d883f067a 0xc00384cf0066)))))) (q (q (q (q (q (w 0x2b9a005c001001e 0x22c2ed877b01b6 0xc9c0b983db074e 0x18442678837176a) (w 0x21141178001000e 0x36002800f0016 0x1454035833d16d1 0x20dc22c800c8033)) (q (w 0x20fc00780030032 0x2c42280010036 0x1b0c0b481c0801b 0x115c00a8837004a) (w 0x8bc28a800d1076 0x3c41f800b108a 0x400d8007099e 0x400980031066))) (q (q (w 0x4f40004003800a 0x4f2000c003000a 0x145de4003800a 0x2e002826c800f) (w 0x372006c00501ad 0x14181400f800a 0x5600280788027 0x2200cc005177d)) (q (w 0x28446b4005800a 0x762f18a6a8013 0x4522401f8002 0x5402d4021908e) (w 0x3400780168047 0x40118020801b 0x44007c00114ce 0x5c0008014802f)))) (q (q (q (w 0x5e001883a802b 0x2182007c00f002a 0x3c01881f90002 0x5453585e3002b) (w 0xca2008c0110002 0x15f408740158002 0x8e00083ae8043 0x124c11482b7172d)) (q (w 0xd41568b92804b 0xb5c35440279336 0x124c013402985b6 0x13343674027804a) (w 0x942498a9d0d52 0x124c1d480250052 0x8c0fc8a4b1196 0x7e442e4023801e))) (q (q (w 0x44007802310b6 0x84005401f803e 0x2041f980050c42 0x32002c0010026) (w 0x17442e9800500b2 0x212431683430b9a 0x1622c854f0006 0x1600280031089)) (q (w 0x9a005c0031091 0xf4057819b03ae 0x1ac5ed8165004a 0x20dc420883f0ef6) (w 0x121c00184931066 0x3c002800b0036 0x7c00c801f0022 0x7c0018014800b))))) (q (q (q (w 0x19c4234005800a 0x14005c4290086 0x1c000801d001e 0xc41f4005800a) (w 0x14007801b174e 0x2c0074005803e 0x740028007000a 0x1600280070002)) (q (w 0x3c03180171159 0x1445185e9000a 0x22ec23c80058002 0xc45c40078002) (w 0xc2f180068007 0x1794000c001107a 0x12cc23c80088007 0x42f480050006))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h16 h27 h28 h44 h58 h59 h63 h64 h92 h106 h110
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2665516 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4022,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1111 85),Z2050,(R u92 Z3096 92)⟩,⟨⟨(R Z270 u5 5),Z4104,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u92 Z1427 92),(R u110 Z2371 110),Z3451⟩,⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R Z1632 u16 16) u28 28) u64 64),Z2642,Z3756⟩,⟨Z920,Z1867,Z2797,Z3948⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4041,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1180,(R u110 (R u106 Z2154 106) 110),(R Z3206 u122 122)⟩,⟨⟨Z388,Z4131,Z388,Z388⟩,(R u85 Z1488 85),Z2404,Z3514⟩,⟨Z671,(R Z1737 u42 42),Z2661,Z3821⟩,⟨Z969,(R u37 Z1906 37),(R Z2856 u127 127),Z3966⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4059 u27 27),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1224,Z2219,(R Z3314 u127 127)⟩,⟨⟨(R u65 Z447 65),Z4150,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1532,(R u110 Z2472 110),Z3615⟩,⟨Z718,Z1775,Z2683,Z3866⟩,⟨(R u92 Z1017 92),(R u37 Z1972 37),Z2906,Z3984⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4080,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u92 Z1315 92),(R (R (R Z2299 u41 41) u46 46) u61 61),Z3339⟩,⟨Z512,(R u63 Z1573 63),(R Z2591 u122 122),Z3658⟩,⟨(R Z829 u76 76),Z1818,(R u101 (R u85 Z2742 85) 101),Z3905⟩,⟨(R u85 Z1073 85),Z2019,(R (R u121 Z2945 121) u122 122),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4027,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1133 21),Z2056,(R u121 Z3137 121)⟩,⟨⟨(R Z298 u69 69),Z4108,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u92 Z1435 92),(R u110 Z2379 110),Z3460⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z1656,Z2646,Z3761⟩,⟨Z925,(R u37 (R Z1888 u5 5) 37),Z2806,Z3953⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4045,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1193,Z2170,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z402,Z4136,Z402,Z402⟩,Z1500,Z2415,Z3521⟩,⟨(R (R Z693 u16 16) u46 46),(R u106 Z1753 106),Z2665,Z3828⟩,⟨Z980,(R u110 (R u101 Z1936 101) 110),(R Z2880 u64 64),Z3971⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4063 u27 27),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1229,(R u106 Z2250 106),Z3319⟩,⟨⟨(R u12 Z462 12),Z4155,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1543,Z2486,Z3619⟩,⟨Z773,Z1797,Z2687,Z3878⟩,⟨(R u92 Z1033 92),(R u101 Z1987 101),Z2910,Z3988⟩⟩,⟨⟨⟨Z160,Z4087,Z160,Z160⟩,(R u92 Z1326 92),(R u101 Z2316 101),Z3399⟩,⟨(R u12 Z519 12),Z1585,Z2600,Z3665⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1839 u44 44),Z2764,Z3910⟩,⟨(R u21 Z1078 21),Z2029,(R u58 (R u57 Z2951 57) 58),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4031,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1156 85),Z2062,Z3158⟩,⟨⟨Z334,Z4112,Z334,Z334⟩,(R u92 (R Z1445 u76 76) 92),Z2387,Z3496⟩,⟨Z625,(R u101 (R u65 Z1692 65) 101),Z2652,Z3776⟩,⟨Z930,(R u101 Z1892 101),(R u63 Z2824 63),Z3957⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4050 u27 27),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1201,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3303⟩,⟨⟨Z406,Z4141,Z406,Z406⟩,Z1511,(R Z2432 u127 127),Z3545⟩,⟨(R u110 Z701 110),Z1757,Z2675,Z3832⟩,⟨Z986,(R u101 Z1941 101),(R Z2885 u64 64),Z3975⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4070,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u121 Z1271 121),Z2255,Z3323⟩,⟨⟨(R Z484 u42 42),Z4159,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1550,Z2560,Z3639⟩,⟨Z806,Z1801,Z2691,Z3884⟩,⟨(R u85 Z1060 85),(R u101 Z1997 101),(R u121 Z2937 121),Z3993⟩⟩,⟨⟨⟨Z177,Z4092,Z177,Z177⟩,(R u92 Z1370 92),(R u110 Z2359 110),Z3427⟩,⟨Z551,(R Z1601 u127 127),(R (R Z2618 u49 49) u59 59),Z3689⟩,⟨Z883,Z1845,Z2768,Z3916⟩,⟨(R u85 Z1103 85),Z2042,(R u121 Z3028 121),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4036,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1168 85),(R u121 (R u106 Z2100 106) 121),Z3193⟩,⟨⟨(R Z352 u69 69),Z4127,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1461 21),(R u63 Z2392 63),Z3508⟩,⟨Z648,Z1712,Z2656,Z3791⟩,⟨Z946,(R u101 Z1898 101),Z2842,Z3962⟩⟩,⟨⟨⟨Z88,(R Z4055 u27 27),Z88,Z88⟩,Z1217,Z2206,Z3307⟩,⟨⟨(R u65 Z437 65),Z4145,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1515,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3570⟩,⟨(R u110 Z712 110),Z1770,Z2679,Z3861⟩,⟨(R Z1011 u28 28),(R u37 Z1961 37),Z2899,Z3979⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4075,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1282,(R u106 Z2263 106),Z3331⟩,⟨(R u106 Z503 106),Z1561,Z2583,Z3651⟩,⟨Z817,Z1811,Z2700,Z3899⟩,⟨(R u85 Z1065 85),Z2009,(R u121 Z2941 121),Z3999⟩⟩,⟨⟨⟨Z186,Z4097,Z186,Z186⟩,(R u92 Z1421 92),(R u110 (R u106 Z2367 106) 110),Z3436⟩,⟨Z557,Z1608,Z2630,Z3722⟩,⟨Z898,Z1863,Z2792,Z3944⟩,⟨(R u85 Z1107 85),Z2046,(R u121 Z3041 121),(R Z4018 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4024,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1112 85),Z2051,(R u92 Z3097 92)⟩,⟨⟨Z284,Z4105,Z284,Z284⟩,(R u92 Z1429 92),(R u110 (R u106 Z2372 106) 110),Z3452⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R u92 Z1643 92),Z2643,Z3758⟩,⟨Z921,Z1868,Z2798,Z3949⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4042,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1182,(R u110 (R u106 Z2156 106) 110),(R u63 Z3231 63)⟩,⟨⟨Z396,Z4133,Z396,Z396⟩,(R u85 Z1490 85),Z2409,Z3515⟩,⟨Z677,(R u106 Z1749 106),Z2662,Z3823⟩,⟨Z971,(R u37 Z1908 37),(R Z2858 u127 127),Z3967⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4060 u27 27),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1226,Z2220,(R Z3315 u127 127)⟩,⟨⟨Z455,Z4151,Z455,Z455⟩,Z1533,(R u110 Z2474 110),Z3616⟩,⟨(R Z747 u16 16),Z1785,Z2684,Z3868⟩,⟨(R u92 Z1020 92),Z1983,Z2907,(R Z3985 u27 27)⟩⟩,⟨⟨⟨Z157,Z4084,Z157,Z157⟩,(R u92 Z1316 92),(R u110 (R u101 Z2304 101) 110),Z3341⟩,⟨(R u12 Z513 12),Z1580,(R Z2592 u122 122),Z3660⟩,⟨Z830,Z1824,(R u101 (R u85 Z2745 85) 101),Z3906⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2022,(R u58 (R u57 Z2947 57) 58),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4028,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1142 21),Z2057,(R u121 Z3138 121)⟩,⟨⟨Z300,Z4109,Z300,Z300⟩,(R u92 Z1438 92),Z2382,Z3467⟩,⟨Z618,Z1659,Z2647,Z3762⟩,⟨Z927,(R u101 Z1889 101),(R u63 Z2811 63),Z3954⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4046,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1197,Z2188,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z403,Z4137,Z403,Z403⟩,Z1501,Z2417,Z3522⟩,⟨(R (R Z694 u16 16) u46 46),Z1754,Z2666,Z3829⟩,⟨Z982,(R u101 Z1937 101),(R Z2881 u64 64),Z3972⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4066,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1230,(R u106 Z2251 106),Z3320⟩,⟨⟨(R u12 Z470 12),Z4156,(R u12 Z470 12),(R u12 Z470 12)⟩,Z1544,(R u121 Z2516 121),Z3620⟩,⟨Z775,Z1798,Z2688,Z3880⟩,⟨Z1038,(R u101 Z1988 101),Z2911,Z3990⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4088,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u92 Z1328 92),(R u101 Z2317 101),Z3415⟩,⟨(R u12 Z521 12),Z1587,Z2601,Z3668⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1842 u44 44),Z2765,Z3913⟩,⟨(R u21 Z1081 21),Z2030,(R u58 (R u57 Z2953 57) 58),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4032,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1158 85),Z2063,(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨Z335,Z4124,Z335,Z335⟩,(R u92 (R Z1446 u76 76) 92),(R u63 Z2388 63),Z3500⟩,⟨(R Z644 u5 5),(R u101 (R u65 Z1698 65) 101),Z2653,Z3784⟩,⟨Z932,(R u101 Z1894 101),Z2829,Z3958⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4051 u27 27),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1202,(R (R Z2195 u44 44) u59 59),Z3304⟩,⟨⟨(R u1 Z408 1),Z4142,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1512,Z2435,Z3564⟩,⟨(R u110 Z704 110),(R u106 Z1758 106),Z2676,Z3854⟩,⟨Z989,Z1958,Z2886,Z3976⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4071,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u121 Z1274 121),Z2257,Z3325⟩,⟨⟨Z491,Z4162,Z491,Z491⟩,Z1553,(R Z2564 u49 49),Z3641⟩,⟨Z807,Z1808,Z2693,Z3885⟩,⟨(R u85 Z1061 85),(R u101 Z1998 101),(R u121 Z2938 121),Z3994⟩⟩,⟨⟨⟨Z179,Z4093,Z179,Z179⟩,(R u92 Z1372 92),(R u110 (R u106 Z2361 106) 110),Z3432⟩,⟨Z554,(R Z1602 u127 127),(R Z2619 u59 59),Z3716⟩,⟨Z894,Z1851,Z2778,Z3940⟩,⟨(R u85 Z1104 85),Z2043,(R u121 Z3029 121),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4037,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1169 85),(R u121 Z2102 121),(R u110 Z3198 110)⟩,⟨⟨Z353,Z4128,Z353,Z353⟩,(R u85 Z1475 85),(R u63 Z2394 63),Z3509⟩,⟨Z660,Z1725,Z2657,Z3792⟩,⟨(R Z957 u27 27),(R u101 Z1901 101),Z2851,Z3963⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4056 u27 27),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1218,Z2207,Z3308⟩,⟨⟨(R u65 Z440 65),Z4146,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1516,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3602⟩,⟨(R u110 Z713 110),Z1771,Z2680,Z3862⟩,⟨(R Z1013 u28 28),(R u37 Z1969 37),Z2901,Z3981⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4076,(R u12 Z150 12),(R u12 Z150 12)⟩,Z1288,Z2266,Z3333⟩,⟨(R u106 Z504 106),(R u63 Z1562 63),Z2586,Z3652⟩,⟨Z818,Z1813,(R u37 (R u21 Z2710 21) 37),Z3900⟩,⟨(R u85 Z1066 85),Z2011,(R u121 Z2942 121),Z4000⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4098,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u92 Z1422 92),(R u110 (R u106 Z2368 106) 110),Z3437⟩,⟨Z558,(R (R Z1628 u28 28) u64 64),Z2636,Z3724⟩,⟨Z899,Z1864,Z2793,(R Z3945 u27 27)⟩,⟨(R u85 Z1108 85),Z2047,Z3052,Z4019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4025,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1130 21),Z2052,(R u92 Z3098 92)⟩,⟨⟨Z287,Z4106,Z287,Z287⟩,(R u92 Z1431 92),(R u110 (R u106 Z2373 106) 110),Z3454⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u92 Z1650 92),Z2644,Z3759⟩,⟨Z922,Z1869,Z2803,Z3951⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4043,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1187,(R u110 (R u106 Z2161 106) 110),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z400,Z4134,Z400,Z400⟩,(R u85 Z1493 85),Z2412,Z3517⟩,⟨Z688,Z1750,Z2663,Z3825⟩,⟨Z972,(R u110 (R u101 Z1933 101) 110),Z2859,Z3968⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4061 u27 27),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1227,Z2221,Z3317⟩,⟨⟨Z459,Z4152,Z459,Z459⟩,Z1539,(R u110 Z2475 110),Z3617⟩,⟨(R Z748 u16 16),Z1788,Z2685,Z3874⟩,⟨Z1027,(R u101 Z1985 101),Z2908,(R Z3986 u27 27)⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4085,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u92 Z1317 92),(R u110 (R u101 Z2310 101) 110),Z3372⟩,⟨(R u12 Z516 12),Z1582,(R Z2593 u122 122),Z3661⟩,⟨(R u21 (R u1 Z836 1) 21),Z1828,(R u101 (R u85 Z2746 85) 101),Z3908⟩,⟨Z1076,Z2025,(R u58 (R u57 Z2948 57) 58),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4029,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1144 21),Z2059,(R u121 Z3150 121)⟩,⟨⟨(R Z323 u5 5),Z4110,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u92 (R Z1441 u76 76) 92),Z2383,Z3488⟩,⟨Z619,(R u37 (R u1 Z1666 1) 37),Z2648,Z3763⟩,⟨Z928,(R u101 Z1890 101),(R u63 Z2814 63),Z3955⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4047,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1199,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3301⟩,⟨⟨Z404,Z4138,Z404,Z404⟩,Z1503,Z2421,Z3524⟩,⟨(R (R Z697 u16 16) u46 46),(R u106 Z1755 106),Z2667,Z3830⟩,⟨Z983,(R u110 (R u101 Z1939 101) 110),(R Z2883 u64 64),Z3973⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4067,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u121 Z1265 121),(R u106 Z2252 106),Z3321⟩,⟨⟨(R u12 Z471 12),Z4157,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1545,Z2537,Z3632⟩,⟨Z776,Z1799,Z2689,Z3881⟩,⟨(R u21 Z1044 21),(R u101 Z1995 101),(R u121 Z2935 121),Z3991⟩⟩,⟨⟨⟨Z173,Z4089,Z173,Z173⟩,(R Z1339 u122 122),(R u101 Z2322 101),Z3417⟩,⟨(R Z538 u27 27),Z1591,(R (R Z2615 u49 49) u59 59),Z3670⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1843 u44 44),Z2766,Z3914⟩,⟨(R u21 Z1085 21),Z2031,(R u58 (R u57 Z2955 57) 58),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4034 u27 27),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1159 85),(R u121 (R u106 Z2093 106) 121),(R u110 Z3187 110)⟩,⟨⟨Z344,Z4125,Z344,Z344⟩,(R u21 Z1449 21),Z2389,Z3501⟩,⟨Z645,(R u101 (R u65 Z1703 65) 101),Z2654,Z3787⟩,⟨Z936,(R u101 Z1895 101),Z2838,Z3959⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4052 u27 27),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1205,Z2204,Z3305⟩,⟨⟨(R u1 Z417 1),Z4143,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1513,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3566⟩,⟨(R u110 Z707 110),Z1761,Z2677,Z3858⟩,⟨Z1005,(R u37 Z1959 37),Z2887,Z3977⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4072,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u121 Z1277 121),(R u106 Z2260 106),Z3327⟩,⟨⟨(R u106 Z492 106),Z4163,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1556,Z2574,Z3645⟩,⟨Z811,Z1809,Z2696,Z3886⟩,⟨(R u85 Z1062 85),(R u101 Z1999 101),(R u121 Z2939 121),Z3997⟩⟩,⟨⟨⟨Z180,Z4095,Z180,Z180⟩,(R u92 Z1375 92),(R u110 (R u106 Z2362 106) 110),Z3433⟩,⟨Z555,(R Z1603 u127 127),Z2626,Z3719⟩,⟨Z896,Z1854,Z2790,Z3942⟩,⟨(R u85 Z1105 85),Z2044,(R u121 Z3039 121),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4038,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1170 85),(R u121 Z2106 121),(R u110 Z3200 110)⟩,⟨⟨(R Z378 u16 16),Z4129,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u85 Z1481 85),(R u63 Z2399 63),Z3510⟩,⟨(R Z668 u69 69),Z1728,Z2658,Z3816⟩,⟨(R Z962 u27 27),(R u101 (R Z1904 u69 69) 101),(R Z2853 u127 127),Z3964⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4057 u27 27),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1220,Z2217,Z3309⟩,⟨⟨(R u65 Z443 65),Z4148,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1525,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3613⟩,⟨(R u110 Z715 110),Z1773,Z2681,Z3863⟩,⟨(R Z1014 u28 28),(R u37 Z1970 37),Z2902,Z3982⟩⟩,⟨⟨⟨Z151,Z4077,Z151,Z151⟩,Z1305,(R Z2274 u76 76),Z3335⟩,⟨(R u106 Z505 106),(R u63 Z1563 63),(R Z2588 u122 122),Z3654⟩,⟨Z819,Z1814,(R u37 (R u21 Z2716 21) 37),Z3901⟩,⟨(R u85 Z1068 85),Z2016,(R u121 Z2943 121),Z4001⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4099,(R Z191 u76 76),(R Z191 u76 76)⟩,(R u92 Z1424 92),(R u110 Z2369 110),Z3439⟩,⟨(R Z559 u76 76),(R (R (R Z1629 u16 16) u28 28) u64 64),Z2639,Z3733⟩,⟨Z901,Z1865,Z2794,Z3946⟩,⟨(R u85 Z1109 85),Z2048,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4026,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1131 21),Z2054,(R Z3099 u122 122)⟩,⟨⟨(R Z297 u69 69),Z4107,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u92 Z1433 92),(R u110 (R u106 Z2374 106) 110),Z3458⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R u92 Z1651 92),Z2645,Z3760⟩,⟨Z924,Z1870,Z2804,Z3952⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4044,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1191,(R (R u106 Z2167 106) u122 122),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z401,Z4135,Z401,Z401⟩,Z1496,Z2413,Z3519⟩,⟨(R Z692 u16 16),(R u106 Z1752 106),Z2664,Z3826⟩,⟨Z979,(R u101 Z1934 101),Z2862,Z3969⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4062 u27 27),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1228,Z2222,Z3318⟩,⟨⟨(R u12 Z460 12),Z4154,(R u12 Z460 12),(R u12 Z460 12)⟩,Z1541,(R u110 Z2477 110),Z3618⟩,⟨Z772,Z1796,Z2686,Z3875⟩,⟨(R u92 Z1029 92),(R u101 Z1986 101),Z2909,Z3987⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4086,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u92 Z1325 92),(R u110 (R u101 Z2311 101) 110),Z3384⟩,⟨(R u12 Z517 12),Z1584,Z2594,Z3663⟩,⟨(R u21 (R u1 Z842 1) 21),Z1837,Z2753,Z3909⟩,⟨(R u21 Z1077 21),Z2028,(R u58 (R u57 Z2950 57) 58),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4030,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1145 21),Z2061,(R Z3155 u127 127)⟩,⟨⟨Z331,Z4111,Z331,Z331⟩,(R u92 (R Z1444 u76 76) 92),(R u63 Z2385 63),Z3495⟩,⟨Z621,(R u37 (R u1 Z1672 1) 37),Z2649,Z3764⟩,⟨Z929,(R u101 Z1891 101),(R u63 Z2815 63),Z3956⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4048,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1200,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3302⟩,⟨⟨Z405,Z4139,Z405,Z405⟩,Z1504,Z2426,Z3525⟩,⟨Z698,(R u106 Z1756 106),Z2674,Z3831⟩,⟨Z985,(R u110 (R u101 Z1940 101) 110),(R Z2884 u64 64),Z3974⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4069,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u121 Z1268 121),Z2254,Z3322⟩,⟨⟨(R u12 Z473 12),Z4158,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1547,Z2541,Z3635⟩,⟨Z805,Z1800,Z2690,Z3883⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1996 101),(R u121 Z2936 121),Z3992⟩⟩,⟨⟨⟨Z174,Z4090,Z174,Z174⟩,(R u92 Z1369 92),(R u110 (R u106 Z2356 106) 110),Z3424⟩,⟨Z550,Z1596,(R (R Z2616 u49 49) u59 59),Z3680⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1844 u44 44),Z2767,Z3915⟩,⟨(R u21 Z1086 21),Z2035,(R u121 Z3027 121),Z4011⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4035,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1167 85),(R u121 (R u106 Z2096 106) 121),(R u110 Z3192 110)⟩,⟨⟨(R Z349 u69 69),Z4126,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1455 21),(R u63 Z2390 63),Z3505⟩,⟨Z647,(R u101 (R u65 Z1704 65) 101),Z2655,Z3789⟩,⟨Z943,(R u101 Z1896 101),Z2839,Z3961⟩⟩,⟨⟨⟨Z87,(R Z4053 u27 27),Z87,Z87⟩,Z1215,Z2205,Z3306⟩,⟨⟨(R u65 Z434 65),Z4144,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1514,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3569⟩,⟨(R u110 Z710 110),Z1765,Z2678,Z3860⟩,⟨(R Z1010 u28 28),(R u37 Z1960 37),Z2898,Z3978⟩⟩,⟨⟨⟨Z141,Z4074,Z141,Z141⟩,(R u121 Z1280 121),(R u106 Z2261 106),Z3328⟩,⟨⟨(R u106 Z495 106),Z4165,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u63 Z1557 63),Z2580,Z3649⟩,⟨Z812,Z1810,Z2698,Z3898⟩,⟨(R u85 Z1064 85),(R u101 Z2000 101),(R u121 Z2940 121),Z3998⟩⟩,⟨⟨⟨Z183,Z4096,Z183,Z183⟩,Z1393,(R u110 (R u106 Z2366 106) 110),Z3434⟩,⟨Z556,Z1606,Z2627,Z3721⟩,⟨Z897,Z1862,Z2791,Z3943⟩,⟨(R u85 Z1106 85),Z2045,(R u121 Z3040 121),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4040,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1171 85),(R u110 (R u106 Z2144 106) 110),(R u110 Z3204 110)⟩,⟨⟨(R Z379 u16 16),Z4130,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u85 Z1482 85),(R u63 Z2401 63),Z3512⟩,⟨(R Z669 u69 69),(R Z1734 u42 42),Z2660,Z3817⟩,⟨Z968,Z1905,(R Z2854 u127 127),(R Z3965 u27 27)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4058 u27 27),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1223,Z2218,(R Z3313 u127 127)⟩,⟨⟨(R u65 Z446 65),Z4149,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1530,(R u110 Z2464 110),Z3614⟩,⟨(R u110 Z717 110),Z1774,Z2682,Z3864⟩,⟨(R Z1015 u28 28),(R u37 Z1971 37),Z2903,Z3983⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4079,(R u12 Z155 12),(R u12 Z155 12)⟩,(R (R Z1309 u25 25) u28 28),Z2276,Z3337⟩,⟨(R Z506 u76 76),(R u63 Z1569 63),(R Z2589 u122 122),Z3656⟩,⟨(R Z826 u76 76),Z1817,(R u101 (R u85 Z2736 85) 101),(R Z3902 u27 27)⟩,⟨(R u85 Z1069 85),Z2017,(R u121 Z2944 121),Z4002⟩⟩,⟨⟨⟨Z247,Z4100,Z247,Z247⟩,(R u92 Z1425 92),(R u110 Z2370 110),Z3449⟩,⟨(R u12 Z567 12),(R (R (R Z1631 u16 16) u28 28) u64 64),Z2641,Z3752⟩,⟨Z908,Z1866,Z2796,Z3947⟩,⟨(R u85 Z1110 85),Z2049,(R u92 Z3087 92),Z4021⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
