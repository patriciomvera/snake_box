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
private def s2665516 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109961632350236) (lf 57349) (lf 57349)) (lf 1925293) (lf 1695823) (lf 7449927759)) (node (node (lf 92918464454789) (lf 126455112319016) (lf 92918464454789) (lf 92918464454789)) (lf 132504104607913) (lf 188022797295638) (lf 1135045110511911098)) (node (node (lf 5838725143) (lf 131955757547606) (lf 5838725143) (lf 5838725143)) (lf 139101174472877) (lf 123710025195679) (lf 3309863)) (node (lf 1008911880453079196) (lf 98531217821735768159698950) (lf 66527500754985) (lf 3490145))) (node (node (node (lf 4630585349) (lf 13087522846) (lf 4630585349) (lf 4630585349)) (lf 11879686285) (lf 16040845519) (lf 13577312605488510992464)) (node (node (lf 96217938927759) (lf 131953475846196) (lf 96217938927759) (lf 96217938927759)) (lf 846776247694688404) (lf 15101272279) (lf 141304224751857)) (node (node (lf 1269787) (lf 15435915366) (lf 1269787) (lf 1269787)) (lf 516127) (lf 15101321377) (lf 3211569)) (node (lf 88255274414894044026257412) (lf 40136939708425) (lf 136905372803303) (lf 3441009))) (node (node (node (lf 1105927) (lf 12886237248) (lf 1105927) (lf 1105927)) (lf 7449600047) (lf 123709085573321) (lf 9445818463007429755056)) (node (node (lf 7674638256168252833928) (lf 13423370312) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1531963) (lf 14967070875) (lf 3195139)) (node (lf 1279055281468375052) (lf 9445602264933595480224) (lf 1062975421309026468) (lf 3408193)) (node (lf 3154436103) (lf 128107132035209) (lf 8855486620552901755048) (lf 3359103))) (node (node (node (lf 13356032135) (lf 1335403) (lf 13356032135) (lf 13356032135)) (lf 35737416605713) (lf 8265082710607389065360) (lf 1024053)) (node (node (lf 1946329093) (lf 16912449603) (lf 1946329093) (lf 1946329093)) (lf 68723839311925) (lf 2072733) (lf 3227925)) (node (lf 105014032031895) (lf 13490495621) (lf 131407143297191) (lf 3539273)) (node (lf 10920940892388331929636) (lf 1794243) (lf 62129722466349) (lf 117657408552976)))) (node (node (node (node (lf 1106053) (lf 126454307012636) (lf 1106053) (lf 1106053)) (lf 1532067) (lf 6375989319) (lf 132507192058031)) (node (node (lf 756683911430455428) (lf 136350717116456) (lf 756683911430455428) (lf 756683911430455428)) (lf 8855301943827497320616) (lf 122610110881991) (lf 16980599021)) (node (node (lf 5838659603) (lf 126458870415456) (lf 5838659603) (lf 5838659603)) (lf 139100905971869) (lf 122610245099679) (lf 3424553)) (node (lf 319523) (lf 127008023060679) (lf 62129454227497) (lf 3359079))) (node (node (node (lf 4630814725) (lf 125354929586206) (lf 4630814725) (lf 4630814725)) (lf 15906218149) (lf 1712209) (lf 13577312604388730732592)) (node (node (lf 113810124955783) (lf 13087801408) (lf 113810124955783) (lf 113810124955783)) (lf 20804255766) (lf 136904298930391) (lf 141304224686273)) (node (node (lf 120407194837147) (lf 138553901154406) (lf 120407194837147) (lf 120407194837147)) (lf 105565935583406) (lf 9445746397715736690848) (lf 3473717)) (node (lf 125906229469349) (lf 12101424440460528091144) (lf 136904835915945) (lf 3539313))) (node (node (node (lf 2617434119) (lf 1597603) (lf 2617434119) (lf 2617434119)) (lf 11745419407) (lf 123709085573265) (lf 2023603)) (node (node (lf 1812127763) (lf 15033983072) (lf 1812127763) (lf 1812127763)) (lf 12819325083) (lf 15101288605) (lf 3293443)) (node (lf 10537361549) (lf 1614019) (lf 61029942616103) (lf 3522881)) (node (lf 96218610196615) (lf 8560226109437932765320) (lf 893035) (lf 3506559))) (node (node (node (lf 4899020807) (lf 16643981347) (lf 4899020807) (lf 4899020807)) (lf 62125695639569) (lf 1728659) (lf 16577781975)) (node (node (lf 99516339626131) (lf 125357748158536) (lf 99516339626131) (lf 99516339626131)) (lf 33538661785629) (lf 53332690034775) (lf 3408153)) (node (lf 8191210140627843104918) (lf 125907840311429) (lf 9076843046387410583718) (lf 3293515)) (node (lf 11342766245) (lf 5436448837) (lf 132507057823949) (lf 15771762704)))) (node (node (node (node (lf 1204359) (lf 136349911810076) (lf 1204359) (lf 1204359)) (lf 3288703013) (lf 100949364644900102929432590) (lf 1080995317913796782)) (node (node (lf 95118293082253) (lf 13087703092) (lf 95118293082253) (lf 95118293082253)) (lf 837768498751226002) (lf 118211661586583) (lf 16980484285)) (node (node (lf 86871553228934) (lf 136354475212896) (lf 86871553228934) (lf 86871553228934)) (lf 4362592315) (lf 1843297) (lf 3162411)) (node (lf 1859747) (lf 118211393151111) (lf 66528037642313) (lf 3539303))) (node (node (node (lf 13221568645) (lf 131951999451166) (lf 13221568645) (lf 13221568645)) (lf 1433647) (lf 53331750395977) (lf 132507057856689)) (node (node (lf 10035389073414974177288) (lf 125357211287616) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 12953493673) (lf 16711885001) (lf 141303956119745)) (node (node (lf 981886983952629915) (lf 16644923512) (lf 981886983952629915) (lf 981886983952629915)) (lf 1441187619047702576) (lf 59930162274341) (lf 3408183)) (node (lf 6641602578041397330052) (lf 12101532530700077006856) (lf 132506789388457) (lf 3449251))) (node (node (node (lf 10134560903) (lf 14362632278) (lf 10134560903) (lf 10134560903)) (lf 8781505959783715618958) (lf 114912724066449) (lf 1859795)) (node (node (lf 10403111059) (lf 15436636262) (lf 10403111059) (lf 10403111059)) (lf 9224227824150620029082) (lf 1843405) (lf 3482023)) (node (lf 10537312397) (lf 1613893) (lf 1612345848116068390) (lf 3342661)) (node (lf 783718705347707014) (lf 12175328519692063703106) (lf 1925347) (lf 9663963152))) (node (node (node (lf 2751602697) (lf 98967321215016) (lf 2751602697) (lf 2751602697)) (lf 91882494649641645491191824) (lf 1728709) (lf 16712130793)) (node (node (lf 12147990677) (lf 131954818023496) (lf 12147990677) (lf 12147990677)) (lf 106115557187741) (lf 6510338135) (lf 3522841)) (node (lf 88521357631633) (lf 47834058006599) (lf 62129454243941) (lf 3424599)) (node (lf 97318121808009) (lf 1712333) (lf 139104127590573) (lf 86871887822876)))) (node (node (node (node (lf 1597587) (lf 92369580261406) (lf 1597587) (lf 1597587)) (lf 7315365933) (lf 14027448463) (lf 62129856946257)) (node (node (lf 17043571204103) (lf 125356405981236) (lf 17043571204103) (lf 17043571204103)) (lf 12685058227) (lf 9076798002144061571222) (lf 25636487230)) (node (node (lf 18790662164) (lf 15772450916) (lf 18790662164) (lf 18790662164)) (lf 4362592303) (lf 193520556818512) (lf 3309867)) (node (lf 29139809902597) (lf 8486430125394151096454) (lf 132506789404901) (lf 3285391))) (node (node (node (lf 11074183301) (lf 11275624488) (lf 11074183301) (lf 11074183301)) (lf 7449485359) (lf 62128917192777) (lf 9445818464107210014896)) (node (node (lf 7674566190327676371080) (lf 131954281152576) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12886376616) (lf 1794259) (lf 1157563658807279808)) (node (node (lf 33537051025429) (lf 138554572243056) (lf 33537051025429) (lf 33537051025429)) (lf 12953559217) (lf 130307497435301) (lf 3522871)) (node (lf 56628003282983) (lf 114912455614601) (lf 136905372803273) (lf 3187075))) (node (node (node (lf 11208351879) (lf 15302156388) (lf 11208351879) (lf 11208351879)) (lf 35737416622097) (lf 132506252353737) (lf 1024121)) (node (node (lf 7748434236364146507923) (lf 16107044931) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 68723839311931) (lf 15101173917) (lf 3490055)) (node (lf 10551960982613777399830) (lf 11953940561512599404548) (lf 131407277777095) (lf 3375433)) (node (lf 57727112241161) (lf 1925325) (lf 62129722662989) (lf 105562780467216))) (node (node (node (lf 79791760605864921497911300) (lf 109962437656616) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 132503030849681) (lf 1613973) (lf 1153058410315186392)) (node (node (lf 188435) (lf 125358687682646) (lf 188435) (lf 188435)) (lf 106115557138605) (lf 6376087639) (lf 3522847)) (node (lf 123705863954577) (lf 56629748359175) (lf 66528037642343) (lf 3318163)) (node (lf 10994736881380318609442) (lf 13758931085) (lf 7584211047) (lf 98966515908636))))) (node (node (node (node (node (lf 548869) (lf 117658213859356) (lf 548869) (lf 548869)) (lf 1433763) (lf 5436465223) (lf 7449927727)) (node (node (lf 110510650499205) (lf 11275165736) (lf 110510650499205) (lf 110510650499205)) (lf 132503030800529) (lf 188022327394326) (lf 2072701)) (node (node (lf 188423) (lf 136353804124246) (lf 188423) (lf 188423)) (lf 139101174472861) (lf 123710025162959) (lf 3326247)) (node (lf 1008911880453062800) (lf 118211393167559) (lf 57731273269289) (lf 3514795))) (node (node (node (lf 1409392645) (lf 109961766567966) (lf 1409392645) (lf 1409392645)) (lf 15906250925) (lf 14966972559) (lf 13577312605488510992432)) (node (node (lf 113810124972175) (lf 136351522422836) (lf 113810124972175) (lf 113810124972175)) (lf 4228177943) (lf 14564384969) (lf 141304224751841)) (node (node (lf 50029859676187) (lf 15772467302) (lf 50029859676187) (lf 50029859676187)) (lf 4228243487) (lf 15101272273) (lf 3309873)) (node (lf 99517413531813) (lf 57729259986953) (lf 132506789404873) (lf 3457393))) (node (node (node (lf 1543577607) (lf 548899) (lf 1543577607) (lf 1543577607)) (lf 91277957943850287122137102) (lf 132505178595529) (lf 2056439)) (node (node (lf 1204243) (lf 14362001475) (lf 1204243) (lf 1204243)) (lf 4228358203) (lf 16846119067) (lf 3227907)) (node (lf 88521223397525) (lf 1597507) (lf 1062977070777794724) (lf 3440961)) (node (lf 6912598055) (lf 128107668906121) (lf 9150634525732254580904) (lf 3383707))) (node (node (node (lf 7305658333200028598407) (lf 1925283) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 62126769446957) (lf 8855446076609906966672) (lf 827445)) (node (node (lf 3557007381) (lf 16913031292) (lf 3557007381) (lf 3557007381)) (lf 35738221912093) (lf 16980222109) (lf 3277077)) (node (lf 122606218076311) (lf 125907571875973) (lf 9076870068535266394310) (lf 3162443)) (node (lf 10920940888539839889416) (lf 1925339) (lf 110016824881924623630434348) (lf 123154966773776)))) (node (node (node (node (lf 1204357) (lf 10469859356) (lf 1204357) (lf 1204357)) (lf 1925307) (lf 7449731143) (lf 132507191861423)) (node (node (lf 900812293645844612) (lf 138549740404776) (lf 900812293645844612) (lf 900812293645844612)) (lf 12550840499) (lf 135804250415303) (lf 139105067180221)) (node (node (lf 5838725143) (lf 15033262176) (lf 5838725143) (lf 5838725143)) (lf 9298023808194401632412) (lf 122609976598687) (lf 3457321)) (node (lf 1351843) (lf 118210990497927) (lf 66527500738633) (lf 3424615))) (node (node (node (lf 9463472261) (lf 126454441230366) (lf 9463472261) (lf 9463472261)) (lf 12684992653) (lf 53331750412361) (lf 141303419363565)) (node (node (lf 113811198828687) (lf 109964048269376) (lf 113811198828687) (lf 113811198828687)) (lf 20804059158) (lf 136903762043081) (lf 141304224555201)) (node (node (lf 102815008776339) (lf 16107044971) (lf 102815008776339) (lf 102815008776339)) (lf 105565935583390) (lf 15504023779) (lf 3506485)) (node (lf 125905424130181) (lf 99135754491495030974873608) (lf 128108608430249) (lf 3252619))) (node (node (node (lf 4764917767) (lf 13422362659) (lf 4764917767) (lf 4764917767)) (lf 16040452263) (lf 132505178595473) (lf 2056419)) (node (node (lf 10134659219) (lf 15301640259) (lf 10134659219) (lf 10134659219)) (lf 16845889723) (lf 2072795) (lf 3326211)) (node (lf 10805813397) (lf 1630403) (lf 61029808136231) (lf 3547567)) (node (lf 127005338443943) (lf 8560262138234951729288) (lf 909419) (lf 3539327))) (node (node (node (lf 1140924421) (lf 16644333688) (lf 1140924421) (lf 1140924421)) (lf 62126769446929) (lf 14698602707) (lf 2039929)) (node (node (lf 10537312403) (lf 126457259802696) (lf 10537312403) (lf 10537312403)) (lf 68723570810909) (lf 6510338139) (lf 3424537)) (node (lf 8191210140627843104910) (lf 15369543813) (lf 9076870068535266164902) (lf 3342667)) (node (lf 92919941079177) (lf 5436448781) (lf 132507057823917) (lf 131951059927056)))) (node (node (node (node (lf 1335431) (lf 138548935098396) (lf 1335431) (lf 1335431)) (lf 4094042157) (lf 14027448519) (lf 1080995317913600174)) (node (node (lf 112710479126669) (lf 109963242962996) (lf 112710479126669) (lf 112710479126669)) (lf 1482805) (lf 122609976533143) (lf 1153060609606910140)) (node (node (lf 117657878806662) (lf 138553498501216) (lf 117657878806662) (lf 117657878806662)) (lf 4362592303) (lf 193520556818512) (lf 3195179)) (node (lf 1351717) (lf 127007486173319) (lf 66528037642281) (lf 3309933))) (node (node (node (lf 10000375941) (lf 136350046027806) (lf 10000375941) (lf 10000375941)) (lf 3288719399) (lf 62127843418185) (lf 141303419347153)) (node (node (lf 10035389090457605734408) (lf 126456722931776) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 16711688373) (lf 136904298930377) (lf 141303419248833)) (node (node (lf 981886983818403986) (lf 16912449643) (lf 981886983818403986) (lf 981886983818403986)) (lf 175926223028284) (lf 13134568226422339960868) (lf 3424567)) (node (lf 8412490009117514285188) (lf 114912455614661) (lf 136904835899593) (lf 3473785))) (node (node (node (lf 11208302727) (lf 15033172003) (lf 11208302727) (lf 11208302727)) (lf 1450033) (lf 132506252353741) (lf 1859763)) (node (node (lf 12013723795) (lf 876611) (lf 12013723795) (lf 12013723795)) (lf 1548349) (lf 2072801) (lf 3514795)) (node (lf 12684861581) (lf 55530505183301) (lf 13208364209916567142438) (lf 3211591)) (node (lf 1035920284480454790) (lf 1695949) (lf 2056427) (lf 10939924496))) (node (node (node (lf 4899086345) (lf 105564391079976) (lf 4899086345) (lf 4899086345)) (lf 132503030849705) (lf 1728661) (lf 17249018089)) (node (node (lf 12147925125) (lf 136352864600136) (lf 12147925125) (lf 12147925125)) (lf 139101174472891) (lf 53332690001951) (lf 3391773)) (node (lf 106113677910173) (lf 56630151028807) (lf 66527500755045) (lf 3473751)) (node (lf 11342749833) (lf 15906513101) (lf 9298240007368015970476) (lf 10469269532)))) (node (node (node (node (lf 873787397950718084) (lf 98966650126366) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315234829) (lf 14966972615) (lf 62129856913489)) (node (node (lf 9961593105864873598982) (lf 126455917625396) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 12148170917) (lf 9076770979996205891734) (lf 25636356158)) (node (node (lf 153933104447496) (lf 131956697071716) (lf 153933104447496) (lf 153933104447496)) (lf 4362592287) (lf 193520556818512) (lf 3326251)) (node (lf 55528894308389) (lf 8486466157489704943750) (lf 136904835916005) (lf 3309935))) (node (node (node (lf 13221666949) (lf 12080021539) (lf 13221666949) (lf 13221666949)) (lf 3154436111) (lf 53331750363153) (lf 8892402629997261095088)) (node (node (lf 7674638247921714299016) (lf 136352327729216) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16644571316) (lf 2056411) (lf 1157561459784024256)) (node (node (lf 33537050976269) (lf 138555109113976) (lf 33537050976269) (lf 33537050976269)) (lf 12953559201) (lf 1062977070778040516) (lf 3277117)) (node (lf 2751782919) (lf 128106595147913) (lf 136905372803241) (lf 3219847))) (node (node (node (lf 13355835527) (lf 15435874339) (lf 13355835527) (lf 13355835527)) (lf 62126769446959) (lf 132505178546321) (lf 991333)) (node (node (lf 1220629) (lf 16107724912) (lf 1220629) (lf 1220629)) (lf 33539064504349) (lf 16980385949) (lf 3178761)) (node (lf 10551960982613777367054) (lf 13758963909) (lf 131407277777063) (lf 3424585)) (node (lf 26940786647049) (lf 1695939) (lf 62129722662957) (lf 9664225296))) (node (node (node (lf 92918464454791) (lf 117659019165736) (lf 92918464454791) (lf 92918464454791)) (lf 132504104607917) (lf 118761350267028) (lf 16980599003)) (node (node (lf 5838659603) (lf 126458199326806) (lf 5838659603) (lf 5838659603)) (lf 106115557138589) (lf 6376054863) (lf 3178789)) (node (lf 123708011454623) (lf 56630687883271) (lf 62129454243913) (lf 3375457)) (node (lf 1433773) (lf 1941709) (lf 62129856897071) (lf 105563585773596))))) (node (node (node (node (node (lf 548883) (lf 123155772080156) (lf 548883) (lf 548883)) (lf 1532079) (lf 6376005711) (lf 110620845065368920025317422)) (node (node (lf 110512261111941) (lf 15771959336) (lf 110512261111941) (lf 110512261111941)) (lf 132504104607889) (lf 1540282755446259734) (lf 208915598770236)) (node (node (lf 5838659591) (lf 138552827412566) (lf 5838659591) (lf 5838659591)) (lf 103915996946589) (lf 123710025162911) (lf 3375401)) (node (lf 1335331) (lf 127007486189767) (lf 66528037642341) (lf 3539297))) (node (node (node (lf 2483200005) (lf 117658348077086) (lf 2483200005) (lf 2483200005)) (lf 12684992677) (lf 16040714383) (lf 13577312605488510795824)) (node (node (lf 113811198713999) (lf 138550545711156) (lf 113811198713999) (lf 113811198713999)) (lf 170428463366166) (lf 16711885015) (lf 141304224751809)) (node (node (lf 87421711769747) (lf 131956831289446) (lf 87421711769747) (lf 87421711769747)) (lf 106115691405471) (lf 17248821457) (lf 3375413)) (node (lf 125905692598437) (lf 57729796874249) (lf 132506789404841) (lf 3482023))) (node (node (node (lf 2617319431) (lf 1597475) (lf 2617319431) (lf 2617319431)) (lf 11879702695) (lf 114912858284177) (lf 2023651)) (node (node (lf 1543675923) (lf 14362894422) (lf 1543675923) (lf 1543675923)) (lf 4228341787) (lf 1843419) (lf 3252619)) (node (lf 10805813403) (lf 565315) (lf 1892455) (lf 3473729)) (node (lf 6912532487) (lf 8560262142083443769540) (lf 9150666052579047833768) (lf 3441023))) (node (node (node (lf 1122313) (lf 16107044899) (lf 1122313) (lf 1122313)) (lf 35737416572945) (lf 1761491) (lf 16712130791)) (node (node (lf 3556941829) (lf 117661166649416) (lf 3556941829) (lf 3556941829)) (lf 68723839311917) (lf 1135030266031079580) (lf 3293461)) (node (lf 7010483411371519295630) (lf 15369609413) (lf 9076870068535266394278) (lf 3195211)) (node (lf 10920940892388331929608) (lf 1053962173398220994) (lf 110016824868412175078228012) (lf 125353990062096)))) (node (node (node (node (lf 1335429) (lf 15771861020) (lf 1335429) (lf 1335429)) (lf 1053944579064430754) (lf 5302181903) (lf 131407143362735)) (node (node (lf 1155085) (lf 105565196386356) (lf 1155085) (lf 1155085)) (lf 12148170899) (lf 119311441649815) (lf 17249050861)) (node (node (lf 118208171532435) (lf 15772418144) (lf 118208171532435) (lf 118208171532435)) (lf 1564735) (lf 1008928926708973774) (lf 3506473)) (node (lf 1368227) (lf 127007083520135) (lf 66527500738601) (lf 3457383))) (node (node (node (lf 10000343173) (lf 10604077086) (lf 10000343173) (lf 10000343173)) (lf 15906349229) (lf 62127843434569) (lf 141303419363561)) (node (node (lf 927837190414786694) (lf 117660629778496) (lf 927837190414786694) (lf 927837190414786694)) (lf 170428463366166) (lf 15101272265) (lf 141303956250849)) (node (node (lf 120407194820755) (lf 16108052592) (lf 120407194820755) (lf 120407194820755)) (lf 105565935485086) (lf 8634112179769926238370) (lf 3522869)) (node (lf 125906229502117) (lf 12101532526851584983048) (lf 136905372803301) (lf 3375481))) (node (node (node (lf 4765048839) (lf 13423108168) (lf 4765048839) (lf 4765048839)) (lf 16040583343) (lf 123709085556937) (lf 2056403)) (node (node (lf 10403094675) (lf 15302418532) (lf 10403094675) (lf 10403094675)) (lf 12550824091) (lf 1794205) (lf 3350935)) (node (lf 10805813389) (lf 1728707) (lf 1612349146718330950) (lf 3178821)) (node (lf 127004935774343) (lf 8560262142083443769480) (lf 1941739) (lf 85771570872336))) (node (node (node (lf 2751537157) (lf 16912449571) (lf 2751537157) (lf 2751537157)) (lf 91880723694654925561987088) (lf 14430134419) (lf 25233924200)) (node (node (lf 12147925139) (lf 13422649416) (lf 12147925139) (lf 12147925139)) (lf 95509714816837451367415836) (lf 53332690034719) (lf 3473689)) (node (lf 8191210140627843072142) (lf 8412634141899923931268) (lf 9076870067985174806694) (lf 3359055)) (node (lf 11879653543) (lf 7315497029) (lf 139104396091565) (lf 136349106503696)))) (node (node (node (node (lf 1597575) (lf 10603487262) (lf 1597575) (lf 1597575)) (lf 7315267629) (lf 14966989007) (lf 1076488969238724782)) (node (node (lf 112711552868493) (lf 117659824472116) (lf 112711552868493) (lf 112711552868493)) (lf 33538661720085) (lf 9076798002144061571270) (lf 7449862207)) (node (node (lf 1543675913) (lf 126459138850916) (lf 1543675913) (lf 1543675913)) (lf 4362592287) (lf 193520556818512) (lf 3244331)) (node (lf 29140078370853) (lf 127008023044231) (lf 62129453998121) (lf 3342701))) (node (node (node (lf 11074117765) (lf 138549069316126) (lf 11074117765) (lf 11074117765)) (lf 4228259887) (lf 62128917192781) (lf 132507057660081)) (node (node (lf 97317584773257) (lf 12885778496) (lf 97317584773257) (lf 97317584773257)) (lf 16711590057) (lf 1117015867454570696) (lf 1157563659344281824)) (node (node (lf 981886983952621714) (lf 16913358972) (lf 981886983952621714) (lf 981886983952621714)) (lf 175926223028272) (lf 130307766132901) (lf 3473719)) (node (lf 1368103) (lf 128106595147973) (lf 136904835899561) (lf 3506553))) (node (node (node (lf 13355786375) (lf 15033720928) (lf 13355786375) (lf 13355786375)) (lf 35737416622121) (lf 123709085556881) (lf 1728691)) (node (node (lf 12013756563) (lf 1925187) (lf 12013756563) (lf 12013756563)) (lf 35738222026805) (lf 1843357) (lf 3547567)) (node (lf 6936696433977169445004) (lf 42336097181701) (lf 1612349146650951718) (lf 3227975)) (node (lf 1384489) (lf 1679555) (lf 1941613) (lf 92368640737296))) (node (node (node (lf 40134926016521) (lf 11274838056) (lf 40134926016521) (lf 40134926016521)) (lf 106114751783057) (lf 1777861) (lf 17249018073)) (node (node (lf 810733704834072708) (lf 138551887888456) (lf 810733704834072708) (lf 810733704834072708)) (lf 103916399665309) (lf 6510338127) (lf 3522845)) (node (lf 123705863954589) (lf 56630687899719) (lf 57731273498697) (lf 3490135)) (node (lf 15637815465) (lf 1679557) (lf 9298226494919463764140) (lf 10940022812)))) (node (node (node (node (lf 1089541) (lf 105563719991326) (lf 1089541) (lf 1089541)) (lf 11879686309) (lf 16040714439) (lf 62129856716849)) (node (node (lf 87420906365063) (lf 12080472116) (lf 87420906365063) (lf 87420906365063)) (lf 12685058213) (lf 9076798002144061472918) (lf 210014103650366)) (node (node (lf 18790662152) (lf 136354743648356) (lf 18790662152) (lf 18790662152)) (lf 516155) (lf 23623114832) (lf 3457327)) (node (lf 55528088969221) (lf 1646665) (lf 128108608659657) (lf 3342703))) (node (node (node (lf 13221798021) (lf 12080930868) (lf 13221798021) (lf 13221798021)) (lf 7449468967) (lf 62127843385361) (lf 9445818464107209818288)) (node (node (lf 7674638256168252850316) (lf 138551351017536) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16644473000) (lf 1794203) (lf 3162371)) (node (lf 1279055281468424212) (lf 17248559293) (lf 1062977070778040484) (lf 3350935)) (node (lf 6912548903) (lf 119311039013061) (lf 132506789159081) (lf 3391869))) (node (node (node (lf 11208417415) (lf 15436374118) (lf 11208417415) (lf 11208417415)) (lf 35737416605737) (lf 132506252353681) (lf 991285)) (node (node (lf 1946329107) (lf 16643981379) (lf 1946329107) (lf 1946329107)) (lf 35738221977645) (lf 2072781) (lf 3211535)) (node (lf 105014166282391) (lf 125907840344261) (lf 128108608413863) (lf 3457353)) (node (lf 57727649128457) (lf 1794255) (lf 68727060930637) (lf 13087408144))) (node (node (node (lf 110510650499207) (lf 123156577386536) (lf 110510650499207) (lf 110510650499207)) (lf 132503030833297) (lf 1761367) (lf 16980598971)) (node (node (lf 2080563207) (lf 14362173526) (lf 2080563207) (lf 2080563207)) (lf 139101174472885) (lf 6376054815) (lf 3309861)) (node (lf 106113677893777) (lf 98530627489893313900199942) (lf 62129454243881) (lf 3440993)) (node (lf 1417379) (lf 1679501) (lf 7584211023) (lf 10469531676))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 125354795368476) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1925295) (lf 7449747535) (lf 132507192058063)) (node (node (lf 110512261177481) (lf 131952670539816) (lf 110512261177481) (lf 110512261177481)) (lf 7084346957107568115856) (lf 1540282755446259734) (lf 17249050875)) (node (node (lf 712727) (lf 125359358771296) (lf 712727) (lf 712727)) (lf 139100905971885) (lf 123710025097375) (lf 3408169)) (node (lf 303139) (lf 113812943986823) (lf 62129454227529) (lf 3539301))) (node (node (node (lf 4630683653) (lf 123155906297886) (lf 4630683653) (lf 4630683653)) (lf 11611185293) (lf 8781650092566125265038) (lf 13577312605488242360368)) (node (node (lf 96217938911367) (lf 12885450816) (lf 96217938911367) (lf 96217938911367)) (lf 20804255782) (lf 123709622509769) (lf 141304224686305)) (node (node (lf 102815008792731) (lf 136354877866086) (lf 102815008792731) (lf 102815008792731)) (lf 106115691307167) (lf 17248821409) (lf 3391797)) (node (lf 99517145063557) (lf 12101532530700077023300) (lf 136904835915977) (lf 3506545))) (node (node (node (lf 4764803079) (lf 1335363) (lf 4764803079) (lf 4764803079)) (lf 12819226791) (lf 132506252353743) (lf 2023635)) (node (node (lf 1812111379) (lf 15033172035) (lf 1812111379) (lf 1812111379)) (lf 12685107355) (lf 16980386011) (lf 3260675)) (node (lf 10537361557) (lf 581699) (lf 61029942616135) (lf 3506497)) (node (lf 88859811084653856798556166) (lf 7969930299079227113608) (lf 1925227) (lf 3473791))) (node (node (node (lf 2751537159) (lf 16107462768) (lf 2751537159) (lf 2751537159)) (lf 62126769446953) (lf 1794259) (lf 16712130775)) (node (node (lf 10182836931262867980292) (lf 123158724870216) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 68723839311901) (lf 1826911) (lf 3375385)) (node (lf 8191075032088930599054) (lf 13758931077) (lf 8781695141208057757862) (lf 3244363)) (node (lf 10920940892388331913224) (lf 1679437) (lf 139104396091621) (lf 126453501706256)))) (node (node (node (node (lf 1597573) (lf 131951865233436) (lf 1597573) (lf 1597573)) (lf 1417261) (lf 7449862223) (lf 1080995317913796814)) (node (node (lf 86321394720901) (lf 12080144436) (lf 86321394720901) (lf 86321394720901)) (lf 12550824083) (lf 135804250415255) (lf 17249050813)) (node (node (lf 118208171532423) (lf 131956428636256) (lf 118208171532423) (lf 118208171532423)) (lf 4362592315) (lf 1008928926708908190) (lf 3522857)) (node (lf 1466531) (lf 127008023109831) (lf 57731139051561) (lf 3506535))) (node (node (node (lf 11074084997) (lf 15771877406) (lf 11074084997) (lf 11074084997)) (lf 15906218125) (lf 62128917192783) (lf 141303419363537)) (node (node (lf 1187857) (lf 123158187999296) (lf 1187857) (lf 1187857)) (lf 170428463366166) (lf 16711950553) (lf 141303956250817)) (node (node (lf 981871590655615122) (lf 16643981419) (lf 981871590655615122) (lf 981871590655615122)) (lf 1581121) (lf 1876069) (lf 3359031)) (node (lf 125906229436549) (lf 12101532530700077023240) (lf 132506789388489) (lf 3424633))) (node (node (node (lf 79187223900077411688054791) (lf 14362001443) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 16040452239) (lf 132505178579145) (lf 2056371)) (node (node (lf 12013707411) (lf 15435874371) (lf 12013707411) (lf 12013707411)) (lf 16845856923) (lf 16980336797) (lf 3449251)) (node (lf 12684894365) (lf 1859779) (lf 1612349146718330918) (lf 3227973)) (node (lf 127005338427527) (lf 8560262142083443753096) (lf 1958123) (lf 86871082516496))) (node (node (node (lf 4899020805) (lf 16912769148) (lf 4899020805) (lf 4899020805)) (lf 91882494582086001678942224) (lf 14698569875) (lf 17249018103)) (node (node (lf 10537312389) (lf 15772221512) (lf 10537312389) (lf 10537312389)) (lf 106115557187765) (lf 53332690001999) (lf 3490073)) (node (lf 8191210140077751713934) (lf 1630279) (lf 1908841) (lf 3359063)) (node (lf 11342766217) (lf 14027432133) (lf 139104127590605) (lf 138548129792016)))) (node (node (node (node (lf 1335443) (lf 10940039198) (lf 1335443) (lf 1335443)) (lf 4094009381) (lf 16040730831) (lf 1974385)) (node (node (lf 918828892453707908) (lf 123157382692916) (lf 918828892453707908) (lf 918828892453707908)) (lf 1387141674136010772) (lf 8191327264458147414166) (lf 25636487262)) (node (node (lf 153933104447496) (lf 15301697636) (lf 153933104447496) (lf 153933104447496)) (lf 532543) (lf 23623114846) (lf 3260715)) (node (lf 55528357437477) (lf 7896134315035445444742) (lf 66527500509225) (lf 3244399))) (node (node (node (lf 13221601413) (lf 11274616867) (lf 13221601413) (lf 13221601413)) (lf 3288719375) (lf 53331750395921) (lf 9445818464107210014928)) (node (node (lf 6493974569610265067656) (lf 15772155968) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16711688361) (lf 1827035) (lf 1157563659344150720)) (node (node (lf 1286173) (lf 136355548954736) (lf 1286173) (lf 1286173)) (lf 175926223011888) (lf 128108474179749) (lf 3506487)) (node (lf 3154452519) (lf 110514274869385) (lf 128108474212521) (lf 3539321))) (node (node (node (lf 10134610055) (lf 15301640227) (lf 10134610055) (lf 10134610055)) (lf 62125695688745) (lf 132505178579089) (lf 1126035161941164210)) (node (node (lf 14161240211) (lf 1597547) (lf 14161240211) (lf 14161240211)) (lf 35738222026781) (lf 16980385997) (lf 3383707)) (node (lf 1302559) (lf 55530236715013) (lf 128108608643271) (lf 3342663)) (node (lf 26940786663433) (lf 1794253) (lf 68727060930661) (lf 98965710602256))) (node (node (node (lf 4899282953) (lf 13087604776) (lf 4899282953) (lf 4899282953)) (lf 132504104607919) (lf 1777813) (lf 16712016089)) (node (node (lf 1237015) (lf 123159664394326) (lf 1237015) (lf 1237015)) (lf 139100906021045) (lf 6510338079) (lf 3490079)) (node (lf 106113677910161) (lf 47833655336967) (lf 57731273498665) (lf 3539287)) (node (lf 8560081976655523119240) (lf 15906480325) (lf 1957999) (lf 92369446043676)))) (node (node (node (node (lf 1409359877) (lf 10603749406) (lf 1409359877) (lf 1409359877)) (lf 12685025453) (lf 13893165199) (lf 62129454063665)) (node (node (lf 113809185431687) (lf 15772057652) (lf 113809185431687) (lf 113809185431687)) (lf 12148056213) (lf 9076798001593970114710) (lf 210014103650366)) (node (node (lf 18790645768) (lf 138553766936676) (lf 18790645768) (lf 18790645768)) (lf 516143) (lf 17248821471) (lf 3178801)) (node (lf 88255274378863047984037892) (lf 44535120453701) (lf 128108608659625) (lf 3375473))) (node (node (node (lf 7231862348606289805445) (lf 12885426211) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4228243471) (lf 62128917192721) (lf 9445818464106941382832)) (node (node (lf 7674638256168252850312) (lf 13422362691) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16644571304) (lf 16846151899) (lf 3187075)) (node (lf 1279055281468424204) (lf 17248559281) (lf 1044961022799544484) (lf 3375425)) (node (lf 56627600613383) (lf 119311039013001) (lf 136904835670185) (lf 3416479))) (node (node (node (lf 13355901063) (lf 1925155) (lf 13355901063) (lf 13355901063)) (lf 62125695672361) (lf 8855446076609906966728) (lf 1024101)) (node (node (lf 3556941843) (lf 16644595832) (lf 3556941843) (lf 3556941843)) (lf 35738221977629) (lf 1679517) (lf 3522833)) (node (lf 122606352326799) (lf 15369576645) (lf 127008828350631) (lf 3490121)) (node (lf 10920688686960707141640) (lf 1925327) (lf 68727060930605) (lf 109960827043856))) (node (node (node (lf 110512261111943) (lf 125355600674856) (lf 110512261111943) (lf 110512261111943)) (lf 106114751733905) (lf 188022797295686) (lf 16846119099)) (node (node (lf 253975) (lf 15772336214) (lf 253975) (lf 253975)) (lf 106115557073053) (lf 123710025195735) (lf 3211559)) (node (lf 123708011454609) (lf 98531217785703672605851654) (lf 66527500755017) (lf 3473761)) (node (lf 1532077) (lf 15906480269) (lf 7584210991) (lf 13087506460))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11fa49ec3150665 0x1ec43be493f86ea 0x145c4a1c6eb1283 0x251e190869a928b) (w 0x1b9c36b876f0909 0x1f0c3b74949823a 0x15424a6c7591297 0x1b463b986d10f1a)) (q (w 0xdd42c181bd090a 0x25463e1872e929f 0x255615489538dce 0x13dc4a349578232) (w 0x256e3df87bc92b3 0x2576033806d000d 0x257e18f81b7054d 0x1bec38a819f03f2))) (q (q (w 0x1af436186bf0d8a 0x93c056419f800e 0x19243298564815b 0x258e083811892c3) (w 0x2ea4b2c5f90d31 0x27e1f28097013e 0x12044b3c94b0dcd 0x1cc4b5c11d12d3)) (q (w 0x1b3c3e2869a92db 0x14041f2496f8ee2 0x42c15449718a0e 0x1264334839892e7) (w 0x1f0c3e04975892e 0x25e60f982a092ef 0x13f44bdc96f0901 0x191c24e497d8216)))) (q (q (q (w 0x140c1c18497892e 0x25fe1b0847a893b 0x179c44c498181e6 0x22ba4c1c8a1114a) (w 0x22f24c2c6a50d46 0x261e4c289130d62 0x244c45e817b1069 0xc94193820c9313)) (q (w 0x228c2588892864b 0x22ec25888aa9317 0xd7c0d48542931b 0x1bce3df86f2931f) (w 0x2444419817b1175 0x264e3df87409323 0x1f044cac7c30ef5 0x1a6a4ccc51b132f))) (q (q (w 0x1cfc4cdc6d70f82 0x267e3bd851a933b 0x1e2c36787c50d3d 0x26861af83ca8d3f) (w 0xd7c4d1c5e70a75 0x26564ca876e934b 0xe242b449a788fe 0x26ae3c187809353)) (q (w 0xe2424d49ad8e8e 0x26c62828498935f 0x1a6a4d9c6d30f91 0x246410649b59332) (w 0x68e0c581a30352 0x1a6a4dbc38b092d 0x1f0c39f49b9862e 0x26f62b989069377))))) (q (q (q (q (w 0xcd24dfc4590799 0x27063e086d70e7e 0xa9c4e1c9510e7d 0x8ec15349c5866a) (w 0xc5c19a423b847e 0x271e39782a6847f 0x1e244e4c7c30f3d 0x273632786929397)) (q (w 0x1da24e7c9a70a35 0x7e41e887190ef2 0x274e076801a93a3 0x1c6a4eac40d08fd) (w 0x146a38dc1f90d9a 0x17e434e49d789e2 0x133426f83e493b3 0x27763a1823e93b7))) (q (q (w 0x277e1e583ef0799 0x6a4f0c7bf0e4d 0x126a46fc86b11be 0x26ec3e049e38716) (w 0x27964e0869c9377 0x1eba4f3c9c10d35 0x27a63a187af8f62 0x7e24f5c7c30f11)) (q (w 0x27243e047198e32 0x12dc1fa83e48f83 0x27b62fb869c9393 0x17e436b87890a99) (w 0x27064e0896493df 0x27c636b876f0901 0x208400d49f38ef6 0xe144724821902e)))) (q (q (q (w 0x81414849f5871e 0x63415b82b303a2 0x27e64e1833293ef 0xb9c18b89fb8556) (w 0x195c06989f71156 0x132c25d880111ea 0x11ec1fa83e5099a 0x27f607b88ef036a)) (q (w 0x14fc4ffc66311d1 0xec07980391126 0x25d44fe80cb0036 0x274a01dc465031a) (w 0x197c47449d381e6 0xfec1fa88f50a76 0x23bc25b83e509ba 0x19941a583970076))) (q (q (w 0xee2af855d00c2 0x22b24fec3170665 0xbac16f89050d4a 0x119c1fd83e485d7) (w 0x8a40d8803908f6 0xd7c29d853f03d2 0x63444a866311f2 0xbc1504a0191fe)) (q (w 0x13741f8830b079e 0x11a41f2801b06b6 0x195a501c65508ce 0x6c1f2828d0976) (w 0x280c23d836106b6 0x7ec1028a0393a6 0x280415982b503a2 0x199447f818d026e)))))) (q (q (q (q (q (w 0x28044ed88029403 0x17d431d86b8940b 0x27264e4847a940f 0x281a504c5f50c75) (w 0x3cc23d836b06ce 0x11941a5810d0036 0xa964e182a4940f 0x271a4e1c4e71371)) (q (w 0xc5c4e249c78dae 0x283618b82a69417 0x284636b8a0f8e5e 0xa9a4bac9c912e9) (w 0x1ef2509c31713f2 0x1efc38347bd9326 0x1ec43a147078e4e 0x1a1c32b49938e12))) (q (q (w 0x121c36a8776942b 0xd7c29f4a178e72 0x286e33f86569433 0x7ec10289db1405) (w 0x13c423f4a0383a2 0xacc15a8a02943b 0x25d2501c4b1031a 0xae44fb80d3019e)) (q (w 0x814340497588ca 0x276a4fbc18d03a2 0x1dd423f4a1f8696 0x13c415387370da6) (w 0x1ec43b84a21862e 0x11fc511c7c50ee3 0x289e3d8875a944b 0x28ae1d78a298efa)))) (q (q (q (w 0x1ec43994a2d8a36 0xa9c517c7c50e67 0x8a42f94a318d36 0x832519c53b0a7e) (w 0x1ec43844307860e 0xc1a51bc7a1146b 0xdac51942f785ee 0x271e4e38758860f)) (q (w 0x195a51cc5ef0a75 0x83451dc28f0cfa 0x14f41b481a50036 0x1a6a1b4c5ef0a76) (w 0x13dc4da4a3d932e 0x59c1648328947f 0x1b343654a4182da 0x1b3614680d88d97))) (q (q (w 0x1dd2521c32f0d71 0x291e39b8a458f06 0x195a524c3171461 0xc845184a4b8cf6) (w 0x10e428d4a4d89ee 0x29464d68332949f 0x269c28b4a538a2e 0x295621c851c934f)) (q (w 0x295e31f82230c6d 0x19e252cc9950a2d 0x5c405f4a5b894a 0x297e133833494bb) (w 0x295e31b8a570be9 0x298612281ed03a1 0x22b4531c2e11425 0x74415a82b7112a))))) (q (q (q (q (w 0x2252532c1b5031a 0x14f415988f90336 0x78c1338193115a 0x1d7c369870d03ca) (w 0x1dc2ca8439075e 0x18fc43d89010be6 0x29940fd82450396 0xe5c47283d30826)) (q (w 0xdbc1a588ff0962 0x157c2b08061036a 0x157433286790d06 0x1dc2ca8a2c94cb) (w 0xaaa533c36f0872 0x41c2428a47948e 0xdbc535c4f114d3 0x18fc51088b894db))) (q (q (w 0xd2c25883970826 0x299c4394a6f86de 0x9145378a21131a 0x6341b7866b03a2) (w 0x299e2788061036a 0x269a537c77b0a2d 0x2994538c4f106de 0x29ce3c1875e94cb)) (q (w 0x10e40f283af0e1a 0x284a53ac2670b2a 0x1b543784a7785ce 0x299253cc11f0de3) (w 0x29962ae866514b6 0x146a53dc0f70239 0x10a428e4a7d887e 0x1b14361800694ff)))) (q (q (q (w 0x2a0e4a2811e9503 0x18e431f83f30be9 0x2a1e03b8a74950b 0x297a544c58f0759) (w 0x22ac4788a8b862e 0x1c408e4a8d90f2 0x13c427b8824951f 0x2a4e2358a1a9523)) (q (w 0x200254ac0771511 0x1c2254bc7f700ee 0x1c3a384c51d1282 0x1b5439c470f8daa) (w 0x147451483a88e73 0x2a660e5820c9283 0x2a6e21c8595075d 0x1b543964a9d80ee))) (q (q (w 0x1cb6514851c8dab 0x10ec384c70903bd 0x1dc53a87eb04ca 0x1c421f8708953f) (w 0x2a7c47887df04ce 0x250621d89408e13 0x7e254fc439074d 0x163c48d47158e2a)) (q (w 0x1d9e3b383d09543 0x832177c2ef0419 0x221a551c30505ea 0x1e8a552c43900ee) (w 0x2a9e3bf87a38f4a 0xe9a554c51d0c52 0x298431f4aab9452 0x11b451d4aad831a))))))) (q (q (q (q (q (q (w 0x1c9c3df86e89477 0x1d8438781e28e4f 0x22e403b85951536 0x22a3dfc8ab10e6) (w 0x1e943ae4aaf805e 0x2952558c6ed0ebb 0x2ace37586cf0efa 0x1dea55acab1023d)) (q (w 0x284a55bc51b1422 0x1d0c19a4ab985a6 0x2ace559811e9577 0x2af603b80730fa9) (w 0x47c55fc9430a39 0x1b14361895c9583 0x2b162f8853c9587 0x67a563c0ff0559))) (q (q (w 0x1b5c5374ac98332 0x254c08e4acb941e 0x1a567c2ad159b 0x2b1a35ec6bf0d7a) (w 0x66c56446bf8642 0x2b4652384829593 0x1e943854ad3820e 0x120a56ac6ed0e17)) (q (w 0x41c56bc96312ce 0x1dd44d9869695b3 0x2b6e27385168eeb 0x1c56ec1030239) (w 0x1b0e36286c312ba 0x6d4362c1070555 0x2b7e3d886ea92bb 0x13c44d34ae18e86)))) (q (q (q (w 0x29ea571c895134f 0xc541564a7b80ca 0x29860c68a6095cb 0x22b2573ca6b1159) (w 0xe5a574c4a514ce 0x2bb61a58aeb8962 0x18fc43d8a871201 0xdbc209838f13ea)) (q (w 0x299e23e8a6693eb 0x184577c18d03a1 0x2bce037811e95e3 0xe5a57ac6631051) (w 0xd2c31f84b10826 0x2be60da8a6c95ef 0x1f844018a5d1049 0x2adc13582df09ee))) (q (q (w 0x104c21c8a0b1426 0x2bb444a88e5083e 0x1840da84a5115a 0xad433c8af90962) (w 0x157433281ef03da 0x2bde57b890094bb 0x1840f68a5d14b6 0x157433286790ac2)) (q (w 0x2ab44804a5d95f2 0x2bb44728413150e 0x297425288ad10f6 0x6d41b78af90962) (w 0x199433c856100c2 0x29b457b4a5d8aba 0x97c5644aad8cf2 0x78c07c8103063a))))) (q (q (q (q (w 0x1c3415582a703ca 0x1d7c36b86d30e5e 0x1dc2ca8a9b0eb2 0x21ec44a88e51537) (w 0x2b26461884f11fa 0x12942588aad14da 0xacc530867906de 0x6d43328a5d056e)) (q (w 0x29762b0855d00c2 0x5c45208a7b017d 0x1b5c40187e10dce 0x1cbc175825304d6) (w 0xa9c5098a0b0396 0x107c20983171592 0xe5c44a8901104a 0x6d41b7834b115a))) (q (q (w 0x13dc27884e700c2 0xa4410583e485d7 0xfd406984cb14db 0x195a53dc47b142a) (w 0x1a1c26e84cb14da 0x119424c8a7b0196 0x19941a5838f094a 0x200a536c55f031a)) (q (w 0x12c45024a019402 0x29b447f82eb070a 0x157c2ae80610696 0x13c427386a10d4a) (w 0x21ec54388e485d7 0x23fa502c8ad1202 0x146a53dc8b71442 0xdbc5344a878c3a)))) (q (q (q (w 0xe1453d89db1402 0x6d41b7834b0712 0xbac2af855d00c2 0x10e455b4a018d4a) (w 0x29ee3fd8801101e 0xb7c45084391125 0x2adc36b873f0666 0xbac53d8317141e)) (q (w 0x283e0da86a50d42 0xda453dc6631161 0x3fc40e850907ca 0x1dec36b872f0556) (w 0xe3c2328a6d0a36 0x22e445688ab0872 0xd2c50788b7111a 0x1840da818d0cca))) (q (q (w 0xbac350855f0aba 0x280427081cb0d4a 0x6d41b782b914d2 0xda652e86a505d6) (w 0x2adc47284391201 0x12c4573836f1442 0xdbc1758369094a 0x297435086a5036a)) (q (w 0xd2c1c28a0285d7 0x157c2ae80610cca 0xfd426583e486d3 0xe5c252846508f6) (w 0x269c5024a018696 0xe3c0da836f03aa 0x1a8435283691402 0xd2c0c6806113a6)))))) (q (q (q (q (q (w 0x742501ca5d05d6 0x6340ea8a03040e 0x13c44e74a0380c2 0x10e41c78a05141f) (w 0x221c1b488791402 0x274c0da836f110a 0xad41a5818d00c2 0x1a9435082eb1406)) (q (w 0x197c43f42eb94ba 0xdbc510887a9407 0x276c53b87f69443 0x22140da834b071e) (w 0x222c15988731442 0x288617582b5036a 0xe5c1ee82eb0d01 0x14fa52ec0610696))) (q (q (w 0x299c33c4a6986d6 0x17d431d86b9140a 0x195c234801b14d2 0xacc14c829d14ba) (w 0x15740da866506de 0xad40c6855f0ac2 0x8140fd851105d6 0xe5c20983d3048a)) (q (w 0x18410383690696 0x1dbe3b78482853b 0xe3c4ed82b30615 0x7ec175834b053a) (w 0x281a14ec207040a 0x1df4088851d0852 0x1bac32b86cf051a 0x3dc1f2811d0976)))) (q (q (q (w 0x1264159807707ea 0x11944e4803b08f6 0x19941c78a5b094a 0x157c2b0855d0a22) (w 0x63403089d305d6 0x9140fd8a210696 0x27d2367c20706d2 0x6d433a8ae914ce)) (q (w 0xd2c1cb85610aba 0x6bc50446eb80c2 0x29a450449c98d72 0xa6c146801b0d72) (w 0x2fc0a680ba93eb 0x14e431d87bf0e12 0x6c0d9846908f6 0xa840c98aaf1392))) (q (q (w 0x1394375867913ea 0x15740da866506de 0x6344e9855f0ac2 0x288428882eb056a) (w 0xa74122824903f6 0xe5c20983dd07a6 0x81c1b4834b0d9e 0x4720a6c2b300c2)) (q (w 0xda619b829d95c2 0x74229cc0770239 0x1840c682b5029a 0x7462788516829b) (w 0x47a2b0c6d30f02 0x1cbc15546cf81ca 0x276c3fd46d38dae 0x2a6c49c46d7916e))))) (q (q (q (q (w 0x22f415b86af1116 0x1984499886d11c2 0x27da375c1b506de 0xadc4ba86570976) (w 0xb7c4ed88128e13 0x1bac5318a13126a 0x129401d81b50696 0xee1758389071e)) (q (w 0x1984375ca6b1209 0xbac0da836f0076 0x12144ca851a8077 0x1efe558811c8f03) (w 0x247a4bac27d0179 0x1dc40c49958cc6 0x13dc34d49c99046 0x13c443d49d38636))) (q (q (w 0xdbc01d8ae293b7 0x27de1c789f5829a 0x27dc53281b50dd5 0x1bae175836f071e) (w 0xd2c33c8a5b15d5 0x36c53c878493ef 0x6d453b4a058a2e 0x2232504c8a5140f)) (q (w 0x287c3fc8a090e12 0x1194252803b113e 0xbac2af834b072e 0x157437589f7029a) (w 0x74201dc66500c2 0x5363b787c30ef6 0x18437589f513ed 0x1574332803b0712)))) (q (q (q (w 0xbae2ea86848077 0x1d622aec267101d 0x1f0c382455f8f86 0x18fa384c72f0dd7) (w 0xc844be472f8d42 0x25f623284988edf 0x27d616782cd0cad 0xbba4fbc265066d)) (q (w 0x185c35c42ef85f2 0x282603887e285f3 0x14f2152c2a50669 0x288629f8a1f87ee) (w 0xf3a51bca3703c9 0x119423d4a5d805e 0x13f418d869a94c7 0x18fc1f9863894cb))) (q (q (w 0x3fc5668ac694cf 0x2b5408f4a6b862e 0x29e603b81e494db 0x17e434b4a9b8b2a) (w 0x2ac63d887c4955b 0x26ce37789b30d35 0x19942cd852b0ad1 0x2b3628184949593)) (q (w 0x1902570c46d0935 0x1f7a2adc63d0ab6 0xbba571c07700e2 0x1e3a573c2fd126a) (w 0xbfc1064ae98f06 0x2ba43af42f185e2 0x1d7e20e861285ff 0x2ba6300860313a1)))))))) (q (q (q (q (q (q (q (w 0x272e31189cb0a99 0x188c575c7b10f41 0x1e7c3134aed8f16 0x175c576854e95ef) (w 0x13f44a34aed8bf2 0xabe39a82ae928f 0x188a57cc5f90a99 0x42c1574afb8bf2)) (q (w 0x1a7c2a742af8642 0x23bc2dc892c95fb 0x2ac6558878a95ff 0x206a34fc69f0a99) (w 0x25c6448889f12e2 0x14a23c6c7a50f19 0x14142944b01888e 0x111c28185289607))) (q (q (w 0x1bae3758788960b 0x1d6a583c36f0ad9 0xec4314875b95d6 0x1542575c075087a) (w 0x12844be4b0986de 0x165c2c088ea92fb 0x2c362f386929617 0x15a2587c5f90a9d)) (q (w 0x19a42b64b1180aa 0x2c561ff80969627 0x15a2365c6cb000d 0x2c5e29585990cd2) (w 0x246a58cc0750761 0xc2a58dc5930b1a 0x190c349430b840a 0x189c3ad83ae963b)))) (q (q (q (w 0xf323adc43d0bf2 0x29142434b1f871a 0x9943f54b218f92 0x1d2c3a447eb84ce) (w 0x2c8e1ba85508e93 0x24e2592c0a3084d 0xeb2593c7ef04d2 0x1e2a2afc7890abe)) (q (w 0xbcc10647898f62 0x14ac2b142f38602 0x1f6413488b88f17 0x1be63a586f88f63) (w 0x2ca649482e71011 0x2cae47a82e71001 0x2cb62cb859311e1 0x6ca597c64b0a81))) (q (q (w 0x2b201ac035044e 0x62c01a40ad884a 0x74e0c681d2806b 0x1a02113c18f0521) (w 0x173c30a42918ba6 0x183e2e7860e8c2b 0x18421cdc34b0735 0xd2c1cc46118b9e)) (q (w 0x14b61a7852c8733 0xdb21cbc34b072d 0x129c24e436d8692 0x184e2e78612893b) (w 0x17d22f9c5cd0be5 0x62c0d945f58b9a 0x6c60c581b08367 0x1d7a340c66714b5))))) (q (q (q (q (w 0x17242f2475f8b9e 0x178e2e485e28bcb 0xd620e3c189038d 0xd1c1be4359868a) (w 0xe061a3838086fb 0x18121bfc34706fd 0x61c0d046058b96 0x296e2b88aec8343)) (q (w 0x2baa4eac4fb13a9 0x172c5744aeb84d2 0x1b5e45486d695d3 0x27a3adc57b0eb5) (w 0x61c0cf409f802a 0x1b263648006833f 0x1a360c6c1000d 0x1b6402740078d8e))) (q (q (w 0x1b1e38881f8809f 0x7e236cc71303f1 0x1c7412141f98e2e 0x1c463b183d08487) (w 0xf42389c76507a1 0x1dac1e847178ed2 0x1f0c3b6841087a3 0x90e3d282428823)) (q (w 0x1bda377c7830ddd 0x1e0c02746f78f06 0x1bd63a586f4809f 0x1b1a36fc74b0dbd) (w 0x1ee438846c78f72 0x1b063dd86c08e23 0x1c4a36cc7bb0db1 0x1eac37047138f76)))) (q (q (q (w 0x1c763d5874e8dc3 0x1a3a5c7ab0ea9 0x1e640fc40078f32 0x1b963bc86e483f3) (w 0x1c5a364c7790d91 0x1cf438147178ef2 0xf6e1ed801a8e07 0x6a1a6c34d0035)) (q (w 0x211400d43498692 0x1d3e46b801a8e7b 0x6a1a1c3430035 0xd3c00d434b8696) (w 0xf561ea801a869f 0x6a1f0c3e10035 0x233400d475590ee 0x1d96460801a8ec7))) (q (q (w 0x6a3b4c8a90035 0x236c00d476b91c6 0x1de6462801a8edb 0x6a3c1c8d10035) (w 0x224400d47999192 0x1eae3ee801a8f4b 0xf9200dc7ff0035 0x21241f240198032)) (q (w 0x3e00783e48f73 0x1ee200ac01507c9 0x64429643e590c6 0x1cf60c2873c8a5b) (w 0xd0a3a7c8610e9d 0x6441a74343908e 0x1d5641c8754869f 0x1d923b1c8590ec5)))))) (q (q (q (q (q (w 0x21043b44765909a 0x1dae437876a8ed3 0x1de23b6c8670ed9 0x21743c1477990a2) (w 0x1e6642a87988f07 0x1eaa3d2c83d0f49 0x1fd400d47ab8fa6 0x1ee62ca8aea8037)) (q (w 0x204a04fc009013d 0x23a23ddc2df05c2 0xf3a3e1c5970b1a 0x1f4e22c85af06be) (w 0x3c00a801911bd 0x1ce415447dd9262 0x25ca422c7cb0fff 0x27a419948498642))) (q (q (w 0x11642de83cc90c7 0x224c1ba889a90ef 0x22842fc889a9123 0x22842c288989153) (w 0xb8417387f89183 0x196432d891e918b 0x196c32e88989193 0x224c2c58898919b)) (q (w 0x235e2fb869891a3 0x126a46dc4a308f5 0x2a7447948e381ee 0xec24b9c36f0712) (w 0x1cb41d84aeb8872 0x176421a8aa88e5b 0x79c03280c09553 0x2bb60ea8193006a)))) (q (q (q (w 0x153a598c0f91501 0x2cd62fc8b33837a 0xc740f081970e31 0x1a6a0cbc31f0546) (w 0x10d41e84b3789d6 0x17641e84b39885e 0x2ce428d862909ea 0x1b2c3648197166e)) (q (w 0x464036806701f2 0x1b2c59c4197823e 0x17643104b3b966e 0x2ce42758696967b) (w 0x187434c4b3f8c3a 0x2d0e070811e9683 0x792276c4ed0a2d 0x146a5a2c11d0546))) (q (q (w 0xcda5a3c6270d2a 0x172c3114b4984ce 0x61c0f04b4b8b92 0x1bc43d44b4d8312) (w 0x2d4608680d8969f 0x4941468b5388da 0x1bc45a240e981d2 0x5dc3f24b458e1e)) (q (w 0x1e4c2f24b559052 0x40c3654b578e2e 0x1b403386ca96b3 0x2d7659c851c96b7) (w 0xf425afc9970a2d 0x18a431385d90bfa 0x2d8e07c82a896c3 0x7940ce81bb0d96))))) (q (q (q (q (w 0x2d965b18b5b03ce 0x2d9e2c985891239 0x188a5b4c4eb0a2d 0x7e439d4b6b8bb6) (w 0x138440341f985da 0x2cdc59c8b6085db 0x1384401473b96ca 0x1e00386e296c3)) (q (w 0xc7434a8b6b0e35 0x13ac1e88b65063e 0x14745548517085e 0x1c3c39c84e1100e) (w 0x1b2c5b48b388dc7 0x19c036819701ba 0x126408783489553 0x6ca5b5c649051a))) (q (q (w 0x2dac1508aed043a 0x11ec1b0851709ce 0x1edc387846503aa 0x2bb625187b51356) (w 0xf1c10783f9012d 0xe2c0f0819f0172 0x1d8c07c82a3013a 0x36c07680f30232)) (q (w 0x1f944748aed0946 0xc7455488591052 0x1bc439c84290642 0x26ac3d689770e1e) (w 0x4dc3d987a30f6a 0x19c036807700ca 0x2d1c3db8b4500e2 0x26ac3d987a30dc6)))) (q (q (q (w 0x23a2107c7b70f6a 0x2d9442c87e515da 0x1c3c39c8b371672 0x10a43d689770f6e) (w 0x145a1fcc43f0872 0x2d944148b4789ee 0x4725b5cb371672 0x1ce45b54b6d81fe)) (q (w 0x1eb44bb87b70e1e 0x2cea5b7c7b51356 0x46408f810300da 0x1bc45b783f901b6) (w 0x1ce45b187ad12ee 0x26ac107851d0f6e 0x2aa45aa420f8f6a 0x1bc45a2843f0642))) (q (q (w 0x1eb44bb87b70e1e 0x1ecc3d187b51356 0x2d945aa43f98cda 0x2cdc5b58b3902ae) (w 0x1c3c39c83f9087e 0x26ac3d689770f6e 0x83c28e866d0f6a 0x1ecc4d587a30dc6)) (q (w 0x2d3433687b70f6a 0x1c3c3d987a31696 0x83e5b3866d0f6e 0x22c21fcc23f0ff5) (w 0x1bc418b8b451552 0x1b8e5a5870f169a 0x1b8c19a8b651161 0x1ce43a48b691672))))))) (q (q (q (q (q (q (w 0x1b8e5a5870f169a 0x1d2437184e107f1 0x1ed44d587ad12ee 0x19b43d987a30f6e) (w 0x1b8e32d88b087f3 0x147259dc4e70d35 0x19b43da89ab07f2 0x1da2107c20f16ce)) (q (w 0x37408c43f981e6 0x2b0c38a4b6b81f2 0xc3c1898ac3968a 0x1d2419b82e3066a) (w 0x1bc45b5870f169a 0x2dc60de855096df 0x2dce19084f70d39 0x2dd607680f30685))) (q (q (w 0x83c5bbc65b1195 0x2de632d88f8841f 0xe1c1e3420f841e 0x2df6270881096f7) (w 0x176c31186950a2d 0x21a418f831d0e36 0x1c3c5b24b7f925e 0x40c5404b818e72)) (q (w 0x65c55480e1023a 0x2d9439b86ef16d6 0x1f2c21a842f0ece 0x10be5b48b391702) (w 0xe24554cb3b0929 0x1f2c59a89270cd2 0x23cc4348b810f22 0x24bc5b48b390872)))) (q (q (q (w 0x2da459c8b7f11ba 0x128c23288dd125e 0x1f7259dc43911e6 0x142c28483c707ea) (w 0xc845a2883300ca 0x19a41c484951552 0x27ac4bb8b35124e 0x128c23287850ef6)) (q (w 0x2d145b58b5a96cb 0x2ce43d48b810de2 0x23cc5b28b691676 0x24bc43484290872) (w 0xc745614b3b91ba 0x2cdc5c083d09587 0x1bc44bb8b6b1586 0x17f428e87850ef6))) (q (q (w 0x189c2ed85d90bfe 0x24bc4348b670c52 0x1472561c91d11ba 0x2d963d38b5b9356) (w 0x24745b38b3b1586 0x2b6c24a4ac396fa 0x142c28487dc96ff 0x2e163c2851c9707)) (q (w 0x83e1078ac31205 0x1f72561c0dd0d91 0x2e0c24a83830996 0x1da25c3c46509ba) (w 0x2e2600780150032 0xec40f385310c51 0x1b8a298c0770872 0x19b43db8749066e))))) (q (q (q (q (w 0x83c17e82d316ce 0x2d9c59d851c8dc7 0xcdc3a389ab123a 0x1b8c48188bb1022) (w 0x83c16982fd0612 0x1b8e04780c0841f 0x2cee04780830181 0x2cc25c5c4350a39)) (q (w 0xe244044b318206 0xc7438d4b8d9002 0x147459fcb3f1682 0x196c4658857122e) (w 0x1eb44bb825f04ae 0x2d9c33687b51356 0x5cc3e74b41841e 0x3fc1544b8f82fa))) (q (q (w 0x3fc19082a89723 0x26de08789b69727 0x2dac08e80e116b1 0xa9c0eb8b59823e) (w 0x1c6c39c86f1063a 0x95c59f8b390f96 0x21a45b4851d04be 0x2e1a59fc8dd125e)) (q (w 0x13745c14b6b8946 0x47407b849f170f 0x11945b588f300ee 0x1afc0eb811c972b) (w 0x25cc5ca883301fe 0x289c59a89270cd2 0x1df439c86f113d6 0x240c59f87850ef6)))) (q (q (q (w 0x83c270881116ce 0xc341a0420f9682 0x278e08789e292e7 0x247259fc20f1191) (w 0x2cfc49d8b418cbe 0x19a424a420f841e 0x43408788de967f 0x8d411c869896cf)) (q (w 0x2e6606d811e972f 0x9c45cdc6c70e3d 0x235e46b863c973b 0x12525cfc31d054d) (w 0x12625d0c6690712 0xaaa5d1c4650946 0x1bc439c811d03ae 0x2e9e013811e974b))) (q (q (w 0x2ea61a383451529 0x2eae11a82330559 0x2eb60c4818703c5 0x1532003c00701cd) (w 0x2e9a5d7c409081e 0x3143654ba780da 0x76c0ce811f023a 0xbf417d881283b7)) (q (w 0x2ece37887b69763 0x1dc0f14bb5823a 0x236435488a6976f 0x172c34b4bb991c2) (w 0x8d411b815a9777 0x2ece5d9866c846f 0xe242b14bbd823a 0x2f0603b83ae977f)))))) (q (q (q (q (q (w 0x13d428d84070d2d 0x2f1618883329787 0xd225e3c0c5000d 0x10ec1d84bc9807a) (w 0x2f362f681b29797 0xd6256ec06715b9 0x1dc21883ad174e 0x2e8c24f88e906de)) (q (w 0x940f14ba788ca 0xe54334849e979f 0x3a40de8763122a 0x2d64012880703c6) (w 0x1b2c00e806d023e 0x3dc56e88cb10ae 0x2d6607f882901f2 0xf44218837d0aa1))) (q (q (w 0x19a448a84eb037a 0x2d643a88757174e 0x1194465891701ee 0x101620284e715ba) (w 0x26ac28b851d174a 0x1bc438789eb14e6 0x19b43db87ad0f6a 0x6400a876296b3)) (q (w 0x196c5ac4ba5801e 0x67403681e696b3 0x119425189ae974f 0x2f4e3da866c97a3) (w 0x2f5638587b30cd9 0x4625ebc0f30ed5 0x2b540f34bd99766 0x1ed25eec11f17b7)))) (q (q (q (w 0x21bc5734bdf94e6 0x62c5e44ae785fa 0xcdc4f4866c9793 0x2f86273849693d3) (w 0x2f825c4c8b71711 0x1a6a5f0c0f706de 0xfd42724be389ea 0x52405e4be588f6)) (q (w 0x54285844b02ce 0x2f20a4c10f013a 0xd2a5f3c0a30896 0x1d2411f4be98032) (w 0x2fb633687b717d7 0x2fbe32d8b591162 0x2bb25f8c79d0c09 0x1c447487e516aa))) (q (q (w 0x46408e80db00ee 0x1eb44f58859080a 0x1c3c37887b514e6 0x13dc41484290f6e) (w 0x247c17e851d0a2e 0x19b43da89ab0cb2 0x2bb63a58766880b 0x2d6432d840517dd)) (q (w 0x2d564a1811c880b 0x126c27380f70a2e 0x2d6623284a3092a 0x1c41e6845b0fc9) (w 0x15bc2518b5900ca 0x24541c486691636 0x10143e1858d0b02 0x2d6616c8bc4880b))))) (q (q (q (q (w 0x2f1612a825d0e31 0x6400780150ef1 0x10145bc4bef91fe 0x146c51483b0880b) (w 0x2fd63a48b5897e7 0x264e19a899303c9 0x26e25fbc1b70626 0xb9c4084bf996be)) (q (w 0x2ff62028b4097f7 0x14725ffc7490665 0x26741994a2b9456 0x300e0da81e29803) (w 0x1bc43b38b630d85 0x1e141ab83530e72 0x1dc2c7851d0e5a 0x30163648bc48d87))) (q (q (w 0x125a603c1d5057d 0xaa2604cb671706 0x303639f8c0b92a2 0x1bac0f24c0f866a) (w 0x1bb43ae83b09823 0x305608e843b1827 0x14743618b450f09 0x300a60bc0770b1e)) (q (w 0x2b741c04c038326 0x1bc44f58b330e96 0x1e143bd86950ece 0x1cb428e86c306a6) (w 0x13d403b858f1456 0x1bac0f146c389d6 0x24bc43486c29833 0x101448e88f311ba)))) (q (q (q (w 0x307626e87dc9837 0x18f433d85c30c0e 0xc942f686930c82 0x1fb42e1c1770682) (w 0x94c60d84290876 0x23cc498886b03aa 0x2ff449d86a905fa 0x20cc1078937180e)) (q (w 0x305a60dc40509ee 0x247446e892f10d2 0x305e27584f511e6 0x2e042f687cb11ad) (w 0x5dc1a0830d064a 0x10c43f683d1050a 0x306c60b84290876 0x13d427584f71066))) (q (q (w 0x24c4497886910d6 0x2474479858f11ba 0x2ff449d86a905fa 0x83c2028937180e) (w 0x305e0de81e291af 0x19a415089270326 0xdbc4198b950c92 0x4741d780db01fe)) (q (w 0x1bc43878a27023e 0x163c28a87850efa 0x255408e4b9580ee 0x20ca60dc32101fe) (w 0x1fb41428c1b0b86 0x235c5ca84290876 0x2ff449d82fd0d52 0x21ac0ea88f300ee))))))))) (q (q (q (q (q (q (q (q (w 0x24dc481891d1262 0x170e603820f080a 0x254349867b0fb9 0x1aa41a083250bda) (w 0xa14498886b1276 0x28c177865f02ee 0x5dc06080bf0142 0x1c43f6828508b6)) (q (w 0x2474498886b00ca 0x30642a84095926e 0x40c365837d033a 0x20ca46bc1bd01f2) (w 0x2cca5cac4f716d6 0x25444f582ad0d2a 0x2ff60de811d0dce 0x1d9c1e8874b11ad))) (q (q (w 0x2ccc34a82a691af 0x1e143bd873913d6 0xd0260cc1bd0a3a 0x30861428c1f82ee) (w 0x235c60c84370fda 0x249c2f6832517fa 0x2e5432186690d26 0x197c49d82fd0d52)) (q (w 0x24c4497886910d6 0x13ac27a839d11ba 0x13dc4198903126e 0x197c5b5893a886f) (w 0x10dc2bb89270cd2 0x247427b8833012a 0x301c10784051206 0x197c49d40958b86)))) (q (q (q (w 0x247446bc6a9086f 0x11945d04b6b926e 0x2f341504b958946 0x190c32484790d26) (w 0x1f741c18495078e 0x24ec17e84dd0996 0x128c4c08b6b0cbe 0x19448e81d508ca)) (q (w 0x24dc03887ed08b6 0x83c2028c071206 0x2e544934b6b8b86 0xdbc24b4ba18aee) (w 0x27ac08e855101ee 0x2f363c2877b0de2 0x2ff608e89530d7d 0x249c0de8bcd0a2d))) (q (q (w 0x2ff25e6c4a3172a 0x2f344814bfd81fe 0x240c48e8b6b1742 0x2dae04a85c3080a) (w 0x18f405d85ed012d 0x132c28784210846 0x24ec26e84e11706 0x128c4c088d70cbe)) (q (w 0xa14481851108ca 0x1945b5891d08b6 0x24dc03887ed180e 0x83e2e1820f080a) (w 0x235e37383211815 0x3dc5b3811d1066 0x119425189810936 0x1f725d0c3890cd2))))) (q (q (q (q (w 0x11ea5e6c443089e 0x128c1ad8a05940a 0x2ff44198b8308ca 0x83c5d08927037a) (w 0x240c2e1809516d6 0x12dc2874095880a 0x6d42b58607041f 0xdb2202c511149a)) (q (w 0x2dae23d85c387ea 0x2e25d0c00b01da 0x28c22584e502e2 0x19f43494c1987ba) (w 0x18c410682f71847 0x112c05d827d04f2 0x1a8450086810146 0x11ec01b865f11ea))) (q (q (w 0x2e84088876501e6 0x129424c849500be 0x2134474866708ca 0x75c35f4c2591de) (w 0x75e3a48739066a 0x2d8a613cb5f0d35 0x309404a495392a6 0x309603b8ae300ca)) (q (w 0x2d6419a8b631809 0x1a6c3e587490e72 0x2c245544c05862e 0x145c3bd89eb12ee) (w 0x15bc2d088eb037a 0x199c23284a50d02 0x301447a86a1062e 0x19c42588ed117e)))) (q (q (q (w 0x3094273807700da 0x2c2603b88ab012a 0x83417b85ed0d25 0x125402f8110980b) (w 0x11942528ba10932 0xd441d64c258cce 0x3cc3ae847b1853 0xdbc08e834b0dda)) (q (w 0x126424a80f7021e 0x199c23284a51742 0x30b600a8bc89857 0xfd4617c00f06d9) (w 0x137400a4c3188f6 0x30d618b82a89867 0x30e63738c3792a2 0x129424c80f7023a))) (q (q (w 0x1e4261dc4650cce 0x13ac38b4c3d8e72 0x76c0f14c3f89ea 0x1bc43878b8115ba) (w 0x2e0612a8bf683b7 0x2fde27a84eb0ecd 0xd5c1a98b311462 0xec2620c317159e)) (q (w 0xc5c2c78431138e 0x86450949c79882 0x6743c385330bc6 0xf443c98b3103b6) (w 0x13ac4e38c3f17ee 0xc5c567858f09ea 0x67618b8a311882 0x2cc454089530239)))))) (q (q (q (q (q (w 0x14ce4d5851683b7 0x1d9c205842b1459 0x2fdc5af8b370d3a 0x163c1ab835303b6) (w 0x25dc34c41db862e 0x18141c08a950eb2 0x30fc5fb879b0e96 0x1b0a1abc4f5062e)) (q (w 0x163c5c083570862 0x6740dd81db037a 0x26ac5b489d086af 0x1a7410687c90582) (w 0x18fc2f685f70c12 0xcd410982530c82 0x14cc3a342c18666 0x10ac21882c10bc7))) (q (q (w 0x252160cbf30852 0x30ac61246c39876 0x22c442088ab0b1e 0x1b0e58480950d86) (w 0x28123c3ca110e09 0x2a223c9c465094a 0x1bb424d875d06de 0x6723cdc11f021e)) (q (w 0x139c56549538cbe 0x28161b788e2938f 0x1a84544c65f11e9 0x2d7e47585a10d02) (w 0x1a7261dc99b0eb1 0x1bc43028c418f96 0x1d2c07b8797023a 0x310e1b783810936)))) (q (q (q (w 0x10ac6218c3b1529 0xd4454ac58f17e6 0x1194252879316be 0x139c30b80950cce) (w 0x6f418b81b70376 0x26cc08f49c7938e 0x11942528c3101b6 0x20a448c85090a16)) (q (w 0xc5c2738c1b138e 0x1e6c1fc49b3812a 0x14242858c3101b6 0x1e4c1a88c1b103a) (w 0x22c445b84e70cce 0x11942528ba11156 0x1b0c58480951366 0x14242858b8887f3))) (q (q (w 0x6f460885508d87 0x1bbc08b479b8aee 0x30ac41849b38e6e 0x1bb43ae8a9d10ce) (w 0x12641b780f7023a 0x199c23284a5092a 0x2a862ca8aa0938f 0x79456acad50239)) (q (w 0x1e4c1a88bf29613 0x6f43c8855096bf 0xe3c54b88eb16de 0x3cc5448a0109c2) (w 0x12641b7805f0eca 0x23b433381d5092a 0x162413388bf11de 0x11945d0807711d2))))) (q (q (q (q (w 0x26ac0cb4a97894a 0x25dc56f8a350f46 0x1d0c3a2874701b6 0x142c5468c310e7e) (w 0x212c0ea89c90a12 0x99c45f88ef11da 0x23a447885891156 0xcd20cbc46500ee)) (q (w 0x139c0cb83150bc6 0x23c413384a5152e 0x2f1a0cbc0771156 0x23b4425851d085e) (w 0x47c2c48ba7117e 0x28d43d189ab023a 0x1d143a381bb15be 0xc5c54689930e86))) (q (q (w 0x22ac47882670b12 0x65c0ea829311d2 0x30940ab89c6885f 0x1e8c29849c79542) (w 0x1d0c3a28a35144e 0x27265a283348a63 0x2542178197138d 0x6f450849c787f2)) (q (w 0x47c02086e7152a 0x30c41b380db0eda 0x20c4284850b185e 0x1e4c1a883171836) (w 0x139c55086671702 0x12945d0892d1236 0x65c45c809508ca 0x271c1fc8095085e)))) (q (q (q (w 0x1e143a489c886cf 0x2d7a3c9c2670a36 0x271c1b3843909ce 0x2540cb842f1542) (w 0x9dc106419787f2 0x1d4c1c0427b84f6 0xfe61b7849e86cf 0x2a24474442f81ee)) (q (w 0x271e4a1851a8ea7 0xacc0cb49c9823e 0x3cc00d4197812a 0x43c3f84a8981e2) (w 0x2fa2546c0f11512 0x17d254ac3830716 0x2d431d82a10452 0x197c41a414f829e))) (q (q (w 0x2aa22fac8290d42 0x2cd4415838908ca 0xcd439f89eb12ee 0x20c42c48267062e) (w 0x20a425586670bea 0xd40aa45f5903a 0x9e405e4a978542 0x53c54b8aa302a6)) (q (w 0x1f43b5828d01a2 0xf3428784210846 0x24d454a84950936 0xd6c266865f10de) (w 0x75428880f108f6 0x119425589810cce 0x10145ca414f88b6 0x29340de8809171a))))))) (q (q (q (q (q (q (w 0x101448a4153873a 0x293454a81bd092a 0x216448c835b099a 0x54c078814f08f6) (w 0x119425589810cce 0x1f9432f87ee829f 0x17d433986a1029e 0x2aa20a7c095032e)) (q (w 0x1cfc2fc8977171a 0xc54133833513ca 0x1ae427087fb101e 0x199c288846509ee) (w 0x2e4a0a9c4ab073a 0x53c0a944058e72 0x53e04a81970bea 0x75c0ac8139022d))) (q (q (w 0x4e619080ff0df2 0x24f409c87cb1371 0xc8460586e70e7e 0x22f209cc4f701fe) (w 0x4e40a9c8b10cbe 0x3b41a541d78d42 0x2aa618a8c0a952f 0xd40d9821d0179)) (q (w 0x1f43b4828d0542 0xf141e6842308f2 0x2e2454a8429092a 0x28f4265868f0a32) (w 0x22dc3ec84f70642 0x1ae426e81391082 0x754232898103ae 0x17d433984ab0cce)))) (q (q (q (w 0x53c28881370302 0x26020a7c095032e 0x142c24a41d788ca 0xd6c54a45f58706) (w 0x11ec5d1849b0982 0xa34076810d01b2 0xf325a2c1d708ca 0xf941a44b5f80fa)) (q (w 0x434546847b06b6 0x55c24a849b0a12 0x55e23285f503ae 0xf92544c0ed1511) (w 0x2e3600d834b099a 0x5c074880d1689 0x11ec1ad8b8c974f 0x17d40eb81571512))) (q (q (w 0x199c2558ba708ca 0x1db4350876a82af 0xcd4199826705ce 0x1da418b8c0b0e7e) (w 0x199c24d80f7021a 0x2fa632f876a974f 0xf642724bf38ec6 0x3645a28ba30982)) (q (w 0x5c14680ed021a 0x4dc0eb851117e6 0x12ac23289e302ae 0x292c1f24c118cce) (w 0x292e1a7834b031e 0xa345a285d11429 0x304426e8a4b002e 0x17d44f18157174e))))) (q (q (q (q (w 0x12ac333846503ae 0x158c1258aee82af 0x197c49a4ba78ad2 0x2aee56f8aba9837) (w 0x26d624a84e71369 0x1f4612c45b0799 0x65c0ab814e9857 0x277c231414f812a)) (q (w 0x110c2874c2f879a 0x30ee24a83cd096e 0x202449184cd0031 0x1e6c52688289887) (w 0x1b5c1328c43037a 0xdbc1c48383171a 0x22423d835b1876 0x199c0ea85111512))) (q (q (w 0x75c2328071015e 0x14461d46d78956 0x1b5c5c6c38b0936 0x119425586670a22) (w 0x12ec29686568daf 0x30ec272838907c6 0xa34076847b06b6 0x199c288808917e6)) (q (w 0x4dc25581d708ca 0x144435086d7171a 0x2bc255866703aa 0xf3236bc67308ca) (w 0x2e3624a8c2f082a 0x28545f9c5d10a59 0xe241c18a4b051a 0x13740eb8089171a)))) (q (q (q (w 0x1445c64a1588ca 0x1ae450a838b0936 0x75428884650dae 0x2bc33984ab0cce) (w 0xf3401883c48daf 0x2e360de8a4c942b 0x65a617c81d1166 0x53e0a780950dae)) (q (w 0x279a36bc317181d 0x55c0a749e7862e 0xa920a7c095032e 0x4e44184157837a) (w 0x303e13386d68273 0x264a61dc0ed08f5 0x1ce45064c43837a 0x31160de8b350f22))) (q (q (w 0xe2c1da8c3b0695 0x20c21dac1d708ca 0x4425c6c925171a 0x125402f83b5002e) (w 0x279a623c4651746 0x139c6178b8d04ce 0x12ac3338c11188e 0x53c33c85b90b4e)) (q (w 0x2540cb84ab0cce 0x2d144f1876c93cf 0x24b4433880f0272 0x20aa09cc1d708ca) (w 0x1b5c4f280ff0bf2 0x99c62384e7062e 0x4345254b458272 0x17d426e8ba3092a)))))) (q (q (q (q (q (w 0x238a5c6c46513c6 0x14241f286d7076a 0x99c5a285f5171a 0x137427081d70272) (w 0x1afc40e413988ca 0x12543c886c30e72 0x22cc1da81bd166a 0x137409c88411172)) (q (w 0xab209cc56f08ca 0x4e44f343b5987a 0x53c33c85b90b4e 0x2540cb84ab0cce) (w 0x53e25d82908273 0x1a5a0cbc46d0699 0x17e4361c517132e 0x254159813891c7))) (q (q (w 0x265e32f88f88273 0x76c16049e78272 0x6740de81bb11f6 0x213c42888ff06ae) (w 0x241430b88fd1186 0x23e42c780771702 0x279c48286a1062e 0x4e445688e5012a)) (q (w 0x23ec0de8952833b 0x25430b819d0b42 0x1dc47e88c3109e 0x4e445688f911ca) (w 0x99c298823e833b 0x23942c7819d1202 0x67609c88ad11f2 0x4e447c865f1209)))) (q (q (q (w 0xb0623c82a083b7 0x1a4420e81b3078a 0x1924320872f0bda 0x1a8433c86471302) (w 0xf321abc4430962 0x1e44032855106de 0xd5c1298b6f1326 0x23ec2218577037a)) (q (w 0x19945f78803062e 0x19e426e84cb09c2 0x23f446181d50962 0x22b404a86a111f2) (w 0xd5e0ed819d0272 0x25dc51a87a30e75 0x1cfc3a1874512a2 0x16241338317066a))) (q (q (w 0x230c42783571202 0x4e445688f911fa 0x240462288fa86af 0xd5c2b785b90b4e) (w 0x4e404a88ad033a 0xd5e07f8824833b 0x25604a82b30339 0x2f2a298c4170c25)) (q (w 0xc54154472f80e6 0xdbc24a473b81fe 0xe9c034838092a7 0x2ebc28d49e78762) (w 0xdf6026837c968b 0xa9a5b7cb9b04dd 0xaaa5c0c3130386 0x1c543648b31038a))))) (q (q (q (q (w 0x100c2a64b8d8e32 0x2d165a28407880e 0xd1c1a283a7117d 0x2fc01580bc9737) (w 0x9861308336975f 0xe62572c0ff15c9 0x1ed22acc559083a 0xd7c0d94bcb9356)) (q (w 0x30be21d851a9823 0x2f405f802b012d 0x311e04b80c08057 0x312628384410a51) (w 0xcae19582050659 0xcc1fe8151012d 0xce05c80bf0442 0x18820a8c41b0735))) (q (q (w 0xdd43ad432d8f46 0x2c460298b108eb7 0x28b2625c5e90c81 0x27cc28b4c4d86ea) (w 0x313e5e5851a93e7 0x314643f8585110d 0x126c24c841b0731 0x189a629c66708da)) (q (w 0xcb43bf4b6596ca 0x21e42bf8880865b 0x30461b08c1098ab 0x14f262bc65d10e1) (w 0x221a62cc5eb035a 0xec2b24c5b8b22 0x14ac29e403b8ac6 0x317e295853a98bb)))) (q (q (q (w 0x318e2ea8c618b36 0x1d52632c4650935 0x153a633c0f301da 0x14ac01d4c699562) (w 0x1202635c6650b36 0x4143654c6d820e 0x31be1e8848101f6 0x17f41b889d50821)) (q (w 0x1f0431044119296 0x1d6e039875a93ab 0x2ab2638c759075d 0x2ac434c4c739446) (w 0x31de27489f298eb 0xa9a63cc4590a51 0x41c2414c7b8312 0x47403987da98fb))) (q (q (w 0x3206295865698ff 0x2382641c6631195 0x321e3518c858cc2 0x1f2c37c832102b1) (w 0x21d24acc95909ee 0xad44474c89856a 0x323607181189917 0xad408e807710e9)) (q (w 0x324632f88ca991f 0x25bc2434c9386d6 0x13c418b896e992b 0x233c5b88874992f) (w 0x10e446c85a10b76 0xd141a3856f074e 0x223a64cc78d0eba 0x17dc6354c9b8cc2)))))))) (q (q (q (q (q (q (q (w 0x299427e8b20993b 0x31f2532c3470216 0x1ffc3bb4b21868e 0xc5c0838c7d0fff) (w 0x19644704c9f868e 0x328e63e88c29943 0x2a7a652c65d111d 0x329e1a283470b22)) (q (w 0x32a61a384a31945 0x27f2655c5e716ed 0xe142b14cad8e92 0x32c63e4869a995f) (w 0x32ce50e84f112dd 0x32de18b8cb5868e 0x2f7c1d64cb9914e 0x6400783429977))) (q (q (w 0x23541f88447197b 0x330626988e0997f 0x6a44654cc38cb2 0xd1c2cb83ac998b) (w 0x19a424d4cc7868a 0xe242958ba69993 0x233c4658ccb8cd2 0x165c2c0858d117e)) (q (w 0x6c2666c8750ade 0x19a44d74ccf8452 0x33461a38b70935f 0x331c5efcbdf0cd9) (w 0x19b2663c0770b2e 0xaac08e8cd383b2 0x41c39c86f10f5a 0x32a446187771296)))) (q (q (q (w 0x22fc1af847b0946 0x35c32d88cb198e 0xac443a81af0686 0x335632d88cb16ea) (w 0xa3466bc4e10265 0x2dd466a82a10516 0x335632c88e105fa 0x335266cc35f08f5)) (q (w 0xe241e54cd5897a 0x1eb44a58c7c99b7 0x334077834299bb 0x335666a8ca499bf) (w 0xa8415f81a916ed 0x17e463a854c99c3 0xccc1698ce099c7 0x2862670c8a70cd6))) (q (q (w 0xd7c2a14ce58a56 0x329c3488ce7917e 0x22fc2bf88ce99d3 0x150c29e835f0a56) (w 0xa8467488d90bce 0x230c2b78ccd0352 0x1ebc5138c7d0cda 0x338439f87431296)) (q (w 0x231c32d88cb062e 0x335445383471986 0x329406a80cd1942 0xa840d382be819b) (w 0x338627087fc81ab 0x329406acb7501a9 0x4dc09982cd058e 0x3341a1866b097a))))) (q (q (q (q (w 0x3366508ce119aa 0xdac23d80db12ad 0x125407b838f0a5a 0x3c4fa850b0932) (w 0x138426e8133025e 0x230c33384a508ca 0xc5c1a188d5196a 0x3a166c4d3118e)) (q (w 0xf3c1e5841307e2 0x12f41664cd58b66 0xb3645380cd11ba 0xd141a380731281) (w 0x33a622485289283 0xb433c864708f5 0x33561b58cd50b66 0x22fc54e8a2914a9))) (q (q (w 0xd1c2f388d919aa 0x21d4641869311aa 0x462514c6a5056e 0x2b644614cd592ce) (w 0xd1c0718a29094a 0xacc44784d3118e 0x1ff409982c7059e 0x12f41a182cd09c2)) (q (w 0x126a166c0cd11ba 0x1262167c4990836 0x2b5a514c667094a 0x134c4634ad7868e) (w 0x41c0718ad695b3 0xb3a675cce115af 0x33ac4618667094a 0xfec00c82b3111e)))) (q (q (q (w 0x35c46a86a50d26 0xc546134ceb81a2 0x140c28588c7103e 0x35c4538a2909ce) (w 0x137446a801901a2 0x2b641a389a699db 0x33ae6758ced1186 0x1f2c37c80ff02b1)) (q (w 0x231c40f84f70d36 0x16b422b864099db 0x1f6c46c85ef0d42 0x21d413282670272) (w 0xb7c129888f056a 0x1f2c3a48333066a 0x139c285869b0032 0x230c51488c311aa))) (q (q (w 0x4943fe8cb3062e 0xc5c26988c719da 0x34406b8121068e 0x335666a84869967) (w 0xacc447810701c6 0x2b642788ced868e 0x26c625489b099df 0x142c678c4dd0031)) (q (w 0x190c46a849919e7 0x4c467788c3094a 0x229c06880d70ffa 0x33ac270867d1966) (w 0x33ae33286789967 0x166c6414cef8b4e 0x126c20d8cf099eb 0x34406b88d50932)))))) (q (q (q (q (q (w 0x32b2678c4a50cce 0xd1c63e877705a6 0x28a2656ccf11186 0x223c56b88c319e6) (w 0xc0c17e87fd0262 0x32cc1638cad114e 0x235416680d701a2 0x34606688dd097a)) (q (w 0x2f92098c3f508f5 0x3242166c465094a 0xd341b0803f035e 0x22fc2588be501ae) (w 0x4740328847191e 0x4fc04681070de2 0xd1c63e87770dea 0x223c5ba82cd1186))) (q (q (w 0x1ff447081210cc2 0x35e15988a6811b 0x1984447808d05ce 0x2382046c7fd11c2) (w 0x23466f847b1926 0x33446e84bd01a2 0x323c64d413f8686 0xb3663e87770de2)) (q (w 0x21d256bc107068e 0x16fc5f2c8cf19a2 0xf1c1e783850ade 0x137c28e800f0852) (w 0x19456b88bf06c2 0x1bc43c6877b023a 0x31f43bb87731296 0x4fc23288c3020e)))) (q (q (q (w 0xd0c47088d5068e 0x33446e80d1011a 0x326a09fc8c7097a 0x324e4538ad78566) (w 0x230c45f81070599 0xd1c09f84a50962 0x33446e80d111c2 0x207c07f8958827f)) (q (w 0x484046813f024a 0x34406688dd097a 0x160c668408d918e 0xb366068332827f) (w 0x324a4acc34719c5 0x32b63c687c71372 0x21d4659c2b51935 0x139c6568cd119bf))) (q (q (w 0x338e2578678995b 0x32b446786650b42 0x1dc2af4cad8d5a 0x168433c4cf199a2) (w 0x233c67bc66519e7 0x229c1738a13037a 0x223c15a82b310ea 0x14a40a287fd0cc2)) (q (w 0x32b425781458d5a 0x166c6754cad997e 0x2b5e56b88e099f3 0x19e467dc59b1921) (w 0x238267ec66511c2 0xe244614cff9922 0xab454d8107117e 0x1cfc3a18951146a))))) (q (q (q (q (w 0x17dc2b281b5066a 0x2e9c5f587cb0d32 0x33f43398cff0a56 0xad4332887504ce) (w 0x19844ac888f119e 0x12bc56b88a7062e 0x12f40468cad11b2 0x33446e80d111c2)) (q (w 0x121e0838486995b 0xad43a48a5f10e9 0x19844dc888f0f96 0x2b5c4538a5f862e) (w 0x328a67ec4e711c2 0x2c844614ca38952 0x2fae1338bea9a03 0x33aa52fc4e714bd))) (q (q (w 0x15f445f88cf0966 0xadc35888750b2a 0x297e2b78a5f114e 0x121a651c3471945) (w 0x199c4614487868e 0x121e65184870cf2 0x29143e489b901ad 0x1ab4330888f090e)) (q (w 0x15bc2738a5f11b2 0x121e65f814481af 0x229c43a8beb11b1 0x12bc15982b5090e) (w 0x35c3bb8661111e 0x2e9c1c48d0094bf 0x232c45f86650a56 0x15f42c48595119e)))) (q (q (q (w 0xad4243887511b2 0x297c65180d70ade 0x12f406888e1195a 0x326c06688dd011a) (w 0x14a2046c0d111c2 0x2b9422e881f02f2 0x1e4413287390fb6 0x33440de879b0b82)) (q (w 0x7542b783470a8a 0x17c24c40cd9196 0x27d409a40d1892a 0x16cc2d389e30a5a) (w 0x199c06884c10022 0x334467d88ce81af 0xeb43ac848793d6 0x119406b88bf00ee))) (q (q (w 0xd1446a8347094a 0x1e6e470856f011a 0x1e6c43a85b51921 0x27d466b479b91c2) (w 0x34426080110a5a 0x1e6c25284650cce 0x207a296c8d5011a 0x2a7446385050d7e)) (q (w 0x1e443c7873914e6 0x236443a8cd1037a 0x233c29685ad0b6a 0x199c068856f068e) (w 0x129423280d7117e 0x4ba06bc8d5011a 0xe5424d816309c2 0x129406884c101ae))))))) (q (q (q (q (q (w 0x199c046801108ca 0xd1c54f40d78f36 0xe4424b4163868a 0x15ec46c452d821e) (w 0x119425280d08f37 0x15f44ac4a5f8cce 0x56437b8736953f 0x2b9607f8ae5062a)) (q (w 0x207c2828acb118d 0x337c0de84e715ca 0x2b2e6498a5f0242 0x229c2fc83170d3d) (w 0x1a7e35086a511b2 0xe2c1af807f0795 0x15ec2b888bf1196 0x1a8435288d90572))) (q (q (w 0x2562572c6670cf2 0x23644538959862e 0x129435086a515ca 0x160c6444ae58d02) (w 0x23642be887497d7 0x12ac33c86a1056a 0x2fae3338beb117e 0x22fa34fc3470d3d)) (q (w 0xad4255887519e2 0x2b945f5869f0cf2 0x139c3338345068e 0x23452f8acb11c2) (w 0x10843094acb81ae 0x15a42b181cf15cb 0x138e271801497d7 0x52651c4ab0cf1)))) (q (q (q (w 0x126c24b841508d6 0x199c25583cd13be 0x127a4efc05300ba 0x1ab433c4cad821e) (w 0x3242668c6670952 0x10842874c919592 0x43c02e84c10ad6 0x199c252849b01a2)) (q (w 0x33f266bc651072a 0x19e406888d90d46 0x194466b84a919a2 0x33445f54cd78cce) (w 0x15a402e84a9092e 0x31925f5c667072a 0x179c29e4cdf8cce 0x1742528cde99e3))) (q (q (w 0x233c1ca8cd70ad2 0x199c04680d71596 0x2b2e02e849a81af 0x229a56bc6a515ad) (w 0x29143e48ad71372 0x335e1a38a1d09e2 0x158c0e785310799 0x33fc2958ac91622)) (q (w 0x337e33285a7071a 0x1dc1d6894d18f9 0xd1c15a88750b2a 0x337c45f894d868a) (w 0x238446c8661111e 0x335c46386a30d5a 0x199467a867899bf 0x236267dc94d111e))))) (q (q (q (q (w 0x33bc45f8cfb19e6 0x35c461808d19be 0x33b46704cdf8cca 0xaa44708317114e) (w 0x1bc4647888f0cc2 0x287408387770e72 0x22fc25788c709e2 0x12c4647c8c3068e)) (q (w 0x256266fccdf01ae 0x1ac446c88a70af6 0x12bc46349598d5a 0x33ce039811c99db) (w 0xe9a63fc17918fd 0x14a421484470f36 0x1dcc378875d18fe 0xd141a38c7d0eee))) (q (q (w 0x5409781070a0e 0x235425e84d109aa 0x231c4ac8ced0022 0x324a3cdc8c3119e) (w 0x4bc26d88e114ca 0x207c4638011097a 0x2a7c64449599186 0x198418b888f18ff)) (q (w 0x1ac447088d9114e 0x3252644c6a30d5a 0x1164083814509ce 0xad443a8a9f11b2) (w 0x324c64d8317068e 0x2a7e18b8a9e828b 0x325606b8c9f1185 0x312426b84bd0029)))) (q (q (w 0x32544534c9b82f6 0x23540a288e11936 0x1e6c45f8c8912b2 0x337c46788c719da) (w 0x51604680d71186 0x1e6e65a83171925 0xadc43a81bd15a5 0xd7c29d4959868e)) (q (w 0x25664ac8cb895a7 0x230a644c3471439 0x337c46780d712b2 0xa0c31f40d7828a) (w 0x10e42fb87db11b2 0xe9c2a684290876 0xa2c345068e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,163423802475829895813851561988),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(21,515044718053547161499015979150),(25,7674566192526900969608),(26,125355601207437),(29,75264709141079201391853665),(39,129659876868988179732037639),(70,10402971715),(74,1026920227353051177),(79,38884340957047103400135936313234882695),(86,131401304367238),(102,2854812566465452048506110623766575144354783240),(104,9076798002144061571207),(106,614076294861681139663225528387),(107,16711376963),(116,968373436358566035),(152,118761350340756),(156,8412683671043752771625),(159,1612345296346964009),(162,59489606075620407107464697792885760067),(164,328071086052759057042643198782840922841223),(166,53332152991766),(167,16913490106),(168,1035950524204638342),(169,138553767493696),(171,3800322047248028737558),(177,12101573076292473528387),(203,968389929234120836),(206,8412580088252323250217),(207,51509735019691434425207649631792578564),(208,10773348927599370608644),(209,6863004042621361627236),(216,810742502202318980),(217,1026915284316102788),(227,10847144907794660253702),(232,23623114839),(233,126455112851590),(235,972895730502377605),(237,9298185933376967065641),(252,2515281252579394438835855339831324),(263,123160269275294),(275,102266662445202),(283,10551960975468025602070),(285,20804132879),(287,21475369008),(289,128452426897000134244352014),(304,1441187618913361937),(317,8892384591956164354210),(328,138555311210682),(334,21542125576),(338,292768063861080086),(343,233102303871007),(352,887312492833161380),(358,35738289143830),(359,9076770979996205965462),(373,208923115102268),(374,139103522553884),(375,8633945525140149616802),(376,8633945525139679756445),(377,9335106449725394895010),(379,9335106447525834768546),(380,1157563657733275761),(383,2941257),(387,623994323983129723818510745733),(389,9298023808193663434908),(402,8633945526239057166495),(405,12886466718),(406,13023910283277224443984),(417,80273342496835),(420,887298196832829572),(421,896305396087570564),(422,950348591616016516),(423,124804368744580),(427,117658348077079),(428,1459221259950268420),(435,14462706768234515324934),(436,292766964349321224),(438,1026932878649892996),(446,12027664488512367419431),(447,12027736546106405347334),(448,12027736550504854511622),(459,963883583378350214),(460,1035941177416278150),(461,1035945575865442438),(474,197366498246678),(488,15053020595190753755202),(490,923326993851793540),(493,932334193106534532),(496,986377388634980484),(498,119860593524899),(508,9076798001593969721415),(514,3547167),(515,1612345848116158543),(520,124825760262757319745069129),(535,9076798001593969074199),(539,138555109081189),(579,124830778403166609279049769),(587,999917878962077846),(590,1013428127551529110),(625,9335106463470430953607),(630,193520556793887),(662,8191327264457945768071),(664,131957436063918),(665,28790497374),(668,153936527171606),(684,1076488417469587590),(685,77380144848956314797605031),(686,8855139752659871146012),(687,13245230659421577183240),(688,28790497367),(737,125357748953220),(753,21542740062),(754,13429788191944442740780),(761,1135039063399170220),(762,74356907868128919269482655),(770,13503521126143398363182),(775,131957436235982),(776,131957436235950),(777,131957436039342),(778,131407076245678),(832,140754200363223),(847,77682819084194710240870467),(862,14351864145614343290884),(863,20804059167),(864,14499438098204019703812),(865,7382769758),(866,20804460582),(867,14352044302795457003554),(868,14942159955973048942596),(869,15089733908562725355524),(870,7748447747163028619411),(871,153935184723973),(872,1544791853705510950),(873,27716272150),(874,3547445),(875,4362469398),(876,14499618255385133416482),(879,3547409),(880,3252501),(881,62870636594536924620849285),(882,3318037),(885,2941225),(887,3514649),(888,3547417),(889,3416349),(890,3547421),(891,3514655),(892,3547423),(897,3350823),(899,2531625),(900,2548009),(901,3481897),(903,3547433),(904,14352044320389790793794),(905,14499618272979467206722),(906,14610298719827390726178),(907,14942340130748496445506),(908,14905446625006743552034),(909,15089914065743839068194),(910,3252549),(915,2531609),(918,3837359660480806289416),(919,12101532540045925842961),(921,3449143),(924,3547447),(925,20804280351),(926,80273342496803),(932,3547457),(933,3252551),(935,80273342496875),(937,138553767559240),(938,756685010740740136),(941,4169428079253632974865),(942,3481929),(943,131957435981998),(945,1026900988382969956),(946,900800198816596040),(947,14610298737421724516418),(948,864771401797632064),(949,1134987379439861884),(950,1080944183911415920),(951,712735),(952,3449175),(954,23019241566),(956,963850593599782998),(960,3579091736498750930966),(961,1035908187637710950),(963,19931865126),(964,3449191),(965,9076870068535266418886),(966,3481959),(969,279805884528897655135197798408),(972,1008886589873487968),(973,1121465033202262083),(977,3481969),(978,810728206269186100),(981,657604719426961424),(983,3449209),(984,8855301925678172479529),(988,4169450589554852831249),(989,1134992872366907445),(990,3121473),(991,22078996488),(992,3137905),(993,1026930674324283433),(1001,8892362091552227008648),(1006,1117012568181407864),(1013,1080943079768596521),(1023,23018848278),(1040,711649014467035166),(1058,25703202838),(1060,20804460575),(1073,207262304419900),(1083,72846082639502610793832584),(1096,8486403092793753395252),(1108,1080990366486618164),(1120,8855464075059792781364),(1122,810733703222796349),(1124,16913301625),(1126,15302295673),(1128,8412616116501197168692),(1131,18857844758),(1133,968389382096060564),(1135,1116972980930379896),(1137,62129319977054),(1182,175926223011871),(1183,1540287703718486089),(1184,53331213443089),(1185,2892057),(1186,18858385502),(1187,25636298783),(1188,423386198426435592),(1189,3383639),(1190,9187293762368156803139),(1191,3800452665382795550742),(1192,3383607),(1193,9076798002144061571143),(1194,18858098710),(1195,4160929812),(1196,1121452938574356547),(1197,3416445),(1198,20805115991),(1199,20804132905),(1200,1071984270166614182),(1201,18791194644),(1202,210014305050686),(1203,2810137),(1204,154487692648470),(1205,51682885156872),(1206,423386198627762193),(1207,23019110462),(1208,8302039248048467902494),(1209,9445602263833278414911),(1210,72845455256526777146785932),(1211,3383679),(1212,6936791021115222950025),(1213,51682885484566),(1214,1108009218291196054),(1215,972892981723037829),(1216,972892981723308165),(1217,8744567407048492089396),(1218,1157564209166024768),(1219,1157562001754161216),(1220,9297884160865784561694),(1221,977380083239551028),(1222,977386680309317696),(1223,8707908163812030062761),(1224,9150310206077084893214),(1225,31434469665959508711882760),(1226,138553766936629),(1227,125358687887446),(1228,210562987049040),(1229,27716730942),(1230,21542715454),(1231,226505905651792),(1232,8560320693276646097032),(1233,9335137996365948010692),(1234,9335137996365948010697),(1235,6510272582),(1236,74357498236005668642955430),(1237,3514721),(1238,2892097),(1239,8523368657784919367830),(1240,75264709082523058977366166),(1241,170975534678024),(1242,609131789255712101700819615806),(1243,8191327264457543114887),(1244,25636356161),(1245,3137857),(1246,8412724170455587283040),(1247,72846340934460285912662152),(1248,508963387104280624),(1249,25637412929),(1250,35738289045542),(1251,154487894032464),(1252,436900846270316552),(1253,34156213174255431560249392),(1254,1153060608666992819),(1255,436900846740570182),(1256,2150158270771006118241827568320546),(1257,210013230997535),(1258,14130714927699797540944),(1259,193520556761168),(1260,1720437186975481918),(1261,963862685744357416),(1262,28186255408),(1263,616564870284824467341808296071),(1264,3416373),(1265,74356907868128918866485383),(1266,495447640419844144),(1267,6653437518339196800118881595760708),(1268,544992733879042096),(1269,3383655),(1270,210022760693822),(1271,1860048775491149894),(1272,227055460081686),(1273,53332622893078),(1274,1108009767241474203),(1275,1441187618913329169),(1276,170978420703292),(1277,292768064666386454),(1278,21475369020),(1279,125357747929141),(1280,626472924144677507748909449350),(1281,125355600879656),(1282,9076770979996204851223),(1283,91817610059805),(1284,1008885487810977801),(1285,4362469414),(1286,20804280358),(1287,53332153073734),(1288,27716493350),(1289,4362567718),(1290,8560262142083443769477),(1291,1400671166997774358),(1292,1044961022799585444),(1293,9076816018191502762162),(1294,188022998622278),(1295,8560320698774472663204),(1296,1044961022799618212),(1297,3137879),(1298,210562785665094),(1299,3449161),(1300,1121518367436062870),(1301,3837359660480806305800),(1302,31435650401713008532832264),(1303,3137847),(1304,6308741158),(1305,623994323983129723818510745796),(1306,3449129),(1307,13614165527149926465544),(1308,9335097462319832735940),(1309,9335160511064610136211),(1310,23690199102),(1311,53331683164191),(1312,67102467322050530428240014),(1313,1157563658807279681),(1314,3514711),(1315,23018651670),(1316,6308765734),(1317,5132058759699407531524040141357188),(1318,6509871135),(1319,1585329197751713865),(1320,194068164886588),(1321,436900845264027708),(1322,193521630584905),(1323,5192920853161189796119410466488524),(1324,23019135070),(1325,4612194981816907989030),(1326,70125667467947571225600133),(1327,136904097587335),(1328,11879637126),(1329,118761685811348),(1330,47833252634655),(1331,9445818464106941358256),(1332,1044961022799282309),(1333,35736678293512),(1334,19931496456),(1335,27649646686),(1336,13355458647),(1337,3514697),(1338,279803768023161519357078847496),(1339,68723839123485),(1340,10920940906132697063462),(1341,125357210992693),(1342,1585329197751713809),(1343,23624032353),(1344,14647012050793696116740),(1345,53332622344200),(1346,5192920853161189796119410466226348),(1347,12987016795678822875185),(1348,99515802632220),(1349,175929444278313),(1350,64986441205766468145496092),(1351,153934379532305),(1352,117658348167263),(1353,9076816018191838306482),(1354,579421832775745762476176982148),(1355,7342619381939397771396),(1356,70730683680981960566825122),(1357,10920981438529343397926),(1358,12101573072442572193833),(1359,508963387238522921),(1360,1080989261941514281),(1361,8633927506343123763357),(1362,8855193813449733382153),(1363,3023201),(1364,227053513465878),(1365,13023869734385554604100),(1366,210014305050718),(1367,900812295524917382),(1368,3137895),(1369,508960089105924104),(1370,22078980104),(1371,436900846270685222),(1372,12684107814),(1373,154485746286640),(1374,92368641007625),(1375,18858385488),(1376,53331682820104),(1377,122406174359337265258348548),(1378,9335097462319832473764),(1379,170428463366175),(1380,1121523316177813670),(1381,74356907868128918665224327),(1382,74357239914028594649227462),(1383,34087410778120),(1384,47833453740054),(1385,1062977070778040521),(1386,19931512840),(1387,141303955857475),(1388,16979329091),(1389,23624147041),(1390,18790817799),(1391,3449113),(1392,9076770979995400192147),(1393,109960826789897),(1394,131957436178606),(1395,869298644079460476),(1396,274853821881965740856030101538),(1397,99136086640987943144554504),(1398,12064648055249806393410),(1399,95668787273862),(1400,109413085282471),(1401,153936526999557),(1402,125354929201182),(1403,15200626083974682902576),(1404,1612350795985772614),(1405,13577312604388730921008),(1406,4058752127208505458726),(1407,1121525515468800072),(1408,77380144799411771631329440),(1409,77379554463065167451390111),(1410,77380144799408473029337248),(1411,9076870067985174544455),(1412,3837138962656239206408),(1413,1035937873579024425),(1414,9445872513900143747260),(1415,1612350795985772582),(1416,9076843046387410083975),(1417,8781690634858913120422),(1418,1067447680156934276),(1419,8892371100950437871782),(1420,99135754491495030840434705),(1421,1080989263015518249),(1422,1153060609405583548),(1423,70126220906302428157116551),(1424,22951944259),(1425,13208337187767973388326),(1426,71939277558301698171330705),(1427,9298239956233342033961),(1428,9298194926832661831741),(1429,9298059818841827450941),(1430,1080973869852729385),(1431,1130533264211607716),(1432,1787965338231693316),(1433,1612349146718330921),(1434,1612350795985772585),(1435,210013231210558),(1436,123314603042287727034376258),(1437,62871559003799854209179781),(1438,111225344864159682825683021),(1439,8523395679932775022790),(1440,136354743689336),(1441,153933574111237),(1442,13209454081026391023695),(1443,23623114783),(1444,1441214007528095785),(1445,1657386792460812336),(1446,1333122667527872547),(1447,3023129),(1448,64987511238525431334469779),(1449,7932901679850289528979),(1450,23689609224),(1451,2515288693821595319438654726225964),(1452,175930249584699),(1453,28790497360),(1454,123323420617485105863802946),(1455,70125667467947571359654023),(1456,139102582915100),(1457,20804255763),(1458,4169459613798484279344),(1459,9150553421901131186296),(1460,23623114843),(1461,8412688190593211465860),(1462,18790735880),(1463,2271892336428547960621492127154192),(1464,1612345848116068393),(1465,210014103674911),(1466,99515802632259),(1467,15301812291),(1468,125358687854678),(1469,65289669037080275546341511),(1470,139104864895004),(1471,106394548897067363580035169),(1472,170431215050799),(1473,9150589481488032718968),(1474,28991823952),(1475,9335169516614597206136),(1476,981897982156210240),(1477,193521630584909),(1478,51509735027119074660928942329806602244),(1479,869283249304879120),(1480,20804255775),(1481,2539551),(1482,127008492937417),(1483,25635987503),(1484,18791702536),(1485,1477290635920277571),(1486,2271892338242268744948661323317264),(1487,20804231206),(1488,8412688190593211736211),(1489,1108007568553877654),(1490,8634103167071704154212),(1491,74357498236005667501834374),(1492,1477236208014221353),(1493,170427591024662),(1494,1333122667058061320),(1495,7674638256168252850309),(1496,869298644079050780),(1497,18858582120),(1498,25300221960),(1499,10920940906132227276836),(1500,1157493281471881280),(1501,25636462686),(1502,66527432982536),(1503,74357719601440902302326985),(1504,12101532530700077023273),(1505,210030344020047),(1506,122105418783587037975224354),(1507,163423802475829896913564516356),(1508,108312969494662),(1509,3088737),(1510,9150670547930928717944),(1511,89464347758918367367462917),(1512,1108012516356202646),(1513,28723585128),(1514,19932323944),(1515,9297974246605583335548),(1516,66527432982548),(1517,10367538570177045364744),(1518,3837138962656104972296),(1519,22079807592),(1520,972895723387936791),(1521,210013231112254),(1522,1612415121710972995),(1523,72845418376549429549342860),(1524,1134987379439861861),(1525,75264192600716641195188359),(1526,66527433334832),(1527,981902380337037398),(1528,15053047628335000698926),(1529,15436906723),(1530,238052656554043),(1531,14610298741271156064322),(1532,6510329921),(1533,9150287690829337731133),(1534,2550390792),(1535,238048629997628),(1536,51681409089596),(1537,10921224683490514378760),(1538,5192923331761462141452026243301538),(1539,16644571177),(1540,614083549412826601206813065336),(1541,27716468758),(1542,21542453270),(1543,62126769381398),(1544,905331838540906661),(1545,10367538587771379154952),(1546,31435650307130815865298952),(1547,10920940922624901677064),(1548,5111763974926640269414703129788552),(1549,16913358949),(1550,1139547059797999736),(1551,77378373754336014173986961),(1552,77380144655278989489987729),(1553,1153060608666992827),(1554,72846340893919642727358600),(1555,6510329918),(1556,12101951378659562012680),(1557,72846340893919642727358599),(1558,70730204155725630730969234),(1559,1585320401457192977),(1560,579424855201029311635171901588),(1561,1139539363216605319),(1562,20804280342),(1563,27716493334),(1564,18858123286),(1565,972892981387763859),(1566,2941239),(1567,14942340134597927993410),(1568,237501894344766),(1569,31435871632027606571098120),(1570,508963939410255913),(1571,4219246330294658346999938901147780),(1572,77379554463060768935116959),(1573,77380144830940816776732848),(1574,257522661590305910379017478152),(1575,207264452165712),(1576,8855464068462723014696),(1577,616563660768709041800950734982),(1578,8486403086198965608488),(1579,98967321780264),(1580,8892375604550803300525),(1581,8855193826645483528232),(1582,1062977070912282788),(1583,1062977070912282820),(1584,1121526065091354820),(1585,1121523316177797229),(1586,1108004270018969750),(1587,815243901531111464),(1588,1724939137402593318),(1589,1121527164602982497),(1590,22952001623),(1591,56826646987983072070380302455355490308),(1592,15200585535083281694728),(1593,188573828309086),(1594,24092983358),(1595,53332421566486),(1596,77380144799411771631280288),(1597,20804255779),(1598,22951944262),(1599,9187293762369230495806),(1600,9224480049372071608498),(1601,15301369909),(1602,16911982645),(1603,1157562008531918901),(1604,188022998622275),(1605,136900539605044),(1606,153935184896022),(1607,1121515618589802563),(1608,9187518989084071534659),(1611,188572754436161),(1612,15680853987059948920899),(1614,1121523316177100897),(1616,16912425027),(1617,9445854497302006915273),(1618,12080586819),(1619,12101609110037294817347),(1620,188031052619843),(1621,1139543212781674563),(1622,74357129229057803179778183),(1623,74357719601440902302261449),(1624,28723363902),(1625,136900540080195),(1627,53332152967233),(1629,13909313446075121041416),(1630,8634058124478225891395),(1631,8892344073304956518467),(1632,15100510275),(1633,15100485699),(1634,815244452360388675),(1635,66525352976425),(1636,8523368657784919343254),(1637,70126220964853071603892358),(1638,7932856630107905531971),(1639,1067452079008948356),(1640,1121528813937500375),(1641,1693419983096569865),(1642,423386198426435604),(1643,1157561999942148163),(1644,1031443076018151572),(1645,70126220906306276448305288),(1646,25300754502),(1648,16979091484),(1649,1153058410315186401),(1650,1044962122512539812),(1651,8707908163809546141763),(1652,77379554490087314904318097),(1653,1153058409375654104),(1655,1153058409308422345),(1656,9335137996365948010660),(1657,153936527015953),(1658,1121524415822585909),(1659,1153058409979633880),(1660,1153058409308528856),(1663,16913301571)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2665516,get4 s2665516 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2665516 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2382649c1070239 0x13c44dc4c959966 0x287451186af114e 0x13c45564a23868e) (w 0x327e32c8bb89937 0x164c659c2b110e9 0x196432e8bb9111e 0x28744a587ad0cda)) (q (w 0x237465b88a7068e 0x119446d4cb581ae 0x196c46588db86be 0x337e39c8c349973) (w 0x15fc0fb81cd119d 0x32e443a88bf0352 0x19406d825303ba 0x1cfc08e8119066a))) (q (q (w 0xaa439b89510dde 0xc5c32d88cb0ade 0x1edc32e866d111e 0x32d4461808d19be) (w 0x2f7a0eec0d711ba 0x525efcca70b22 0x125c26e84bd0a16 0x2f7c45f838b0946)) (q (w 0x2ee4190881f021e 0x329e46a865911c2 0x2f7c64f4ced91ba 0x56437b8cb0993f) (w 0x128c4db46f789ee 0x2114658c69b09ce 0x327c45f86f7103e 0x23409081dd19da)))) (q (q (q (w 0x35c46e8cb51186 0x128c4d788ce83bb 0x19645dc857908ca 0x329c65846f78cda) (w 0x3fc40f8c9f117e 0x22fc37b87ad12ee 0x127a37bc0f7193e 0x130c0994c9f8722)) (q (w 0x18b42134ca78cfa 0x11d4322844b0a76 0x290424b849f0306 0x5410283910152) (w 0x179c25e84dd0266 0x4dc23280f711aa 0x3fc40f86bb19c2 0x1bdc19785110d6e))) (q (q (w 0x237465a88c303ba 0x2ddc046801101ae 0x1ada316c0d711ba 0x1304285801509ba) (w 0x207c37b832f0c5a 0x23446a81dd01fe 0x230c28880d711ba 0x1eb433641dd996a)) (q (w 0x1bde6638cb28c5b 0x15bc1c589a11195 0x32a433688c30cb6 0x1df44a587af1642) (w 0x334c5684cb18ef6 0x2c844a4894b0f5a 0x3362568c347020e 0x128c37880651732))))) (q (q (q (q (w 0x230c3c28cb108ca 0x21d45bb8ad10a2e 0x1bde37b88bf0562 0x3292568c50b136d) (w 0x25043ed46f78dee 0x5b42518177117e 0xb241c880a9092e 0x12f426e8133002a)) (q (w 0x1384087801111aa 0x328427384f7103e 0x2e6427888c29733 0x328446e46f78dee) (w 0xe442714b9981ae 0x193432188d5093e 0x19f409a810f194e 0x138a659c4c30022))) (q (q (w 0x329c09a8cb30a16 0x4446a867d0986 0x4bc2858c32826b 0x4446a84c109c2) (w 0xa0c225809e8983 0x2f7c43a88d900f6 0x60c25188bf198e 0xe44054816d092e)) (q (w 0x5408781ff0592 0x12f41fd812f0266 0x144400888d50d26 0xb1c25e8132825f) (w 0x4d42608011025e 0x23740ee86f71732 0x2e64270808d01ae 0x4d665b88c2825f)))) (q (q (q (w 0x23437b88a7025e 0x23656c80d711ba 0x26da097c2e70665 0x73458b41dd8a0a) (w 0x15fc46c88cf072a 0x23465041ff8b22 0x1902046c0d711ba 0x5465f40d78502)) (q (w 0x130600a8cbc858f 0xb1a261c5e71845 0x1302163c44711aa 0x8bc2f944c191aa) (w 0x1bde2348cd889c7 0x130256cc52b0a7d 0xcc25ccc4ff0a06 0xe141e24c23862e))) (q (q (w 0x11942818b3e9867 0x285c4244b3f871e 0x4fc46748498216 0x285e2dc85a1117e) (w 0x2374660856f090d 0x2be446744879986 0xd1c24388750b52 0x15bc4f58cc311ba)) (q (w 0x32860838c34890f 0x21d4653c2b7114e 0x233c2fc8555037a 0xd1c33386651186) (w 0x2be62b88af88aab 0x27ac24385550cf1 0x121e66188dd12a2 0x32ce6618ceb11b9)))))) (q (q (q (q (q (w 0x155439b8a451641 0x237433c86671186 0x6f436245559986 0x1e4439c8ca710ea) (w 0x19e433388c30aaa 0x32cc4678cc311ba 0x21d454f88a68aab 0x32ce44782b50566)) (q (w 0x2374641c5b51905 0x230a65ac5551986 0x207c083817b1606 0x229c15382ab0642) (w 0x32d443a8a9f037a 0x17e42a687910e72 0x32cc1a385550ade 0x21d254fccc311ba))) (q (q (w 0x16a445f88cb1752 0x2a7c46785a70b36 0x237424387590aaa 0x212440f44879986) (w 0x139c1a385010aab 0x130428385549093 0x230c27383471092 0x1dc45f45559732)) (q (w 0x3362dc85ad019a 0x207c17381750ff9 0x134c4708a651426 0x6f40668cd11186) (w 0xad41598875114e 0x223c2698c84819b 0x233c2aa8529019a 0x134424388d919ee)))) (q (q (q (w 0x17ca066ccc311ba 0x31fc46c4487845a 0x21262cd8cfe8aab 0x28cc4a6835f117d) (w 0x212467f88d50a56 0xc5c2aa88cf11b2 0x1ac44538c87111e 0x33435184d10d5a)) (q (w 0x13024a6ccc311ba 0x2fac5d3838f098a 0x33fc295894d1186 0x233c3328849056a) (w 0x229c44783170aaa 0x1a8c35686b1190e 0x330c46e84d1019a 0x6d464888ce819b))) (q (q (w 0x1c3c4f581e5027e 0x1d41d587610eb2 0x22fc3ed859504d2 0x1104224841311b2) (w 0xd141a384c1058e 0x330c46e84c50852 0x19e21d5ccc1019a 0x237415a888f1906)) (q (w 0x15561d588751986 0x23742aa8c871915 0x15561d588751986 0x2e6a3edc9ef0eb1) (w 0x1534424c78f14e6 0xd1c1ce894d8af6 0x27be33288cf0bf2 0x130433084c711c1))))) (q (q (q (q (w 0x22fc15a8441111e 0x21d4066842913de 0x330c46e85550756 0x236426282c68757) (w 0x1d0a163c0cd0756 0xfc416343ab944e 0x330c46e84af019a 0x3340b188c6819b)) (q (w 0x2f920b1c75d0ade 0x58c45f85bf0b4e 0x2520b1c56f0f1a 0xb1e06688c71642) (w 0x232c2aac663111e 0x1dcc2df85b310ea 0x1dcc16349ef82c6 0x212409f416382c6))) (q (q (w 0x58c2cd88cf058f 0x27bc45f84390ade 0xb1a0b1c0cd118e 0x27bc45f84390ade) (w 0x233a163c0cd118e 0x58c44782c719ea 0xd1c3ed8b9a82c7 0x27bc45f84390ade)) (q (w 0x16a446780cd118e 0x283a0b1c16310ea 0x231c1a388bf0872 0x12c433c42c7819a) (w 0x13c43ba8b208fb7 0x233c2fc80cd118e 0x58c16387db0cca 0x21261338626858f)))) (q (q (q (w 0xb1c4f7c6811185 0x1e8c312416382c6 0x33466b88c6858f 0x1a0c521462582c6) (w 0x283e06681630c2e 0x58c5078ad7114d 0x2b244ef8ba6941f 0xad443a81390a56)) (q (w 0x199c06688c711aa 0x290e2d388c30712 0x1874532c7391881 0x28f436b82a90a36) (w 0x2e544d784e701ee 0xc5c06688c708ca 0x12ac0b186a5114e 0x283c47086251186))) (q (q (w 0x2e9c4ef8568953f 0x277e2d383890cce 0x1a7c51e861f0a35 0xc5c24a84e713ca) (w 0x119406688c70bf2 0x2a7c46786670956 0x23840b186a5114e 0x1a7e31288c3141e)) (q (w 0x1a7c1c184cb0981 0x238431288c309ba 0x17e44a6469f941e 0x1a624a6c8bf068e) (w 0x139c28d4a9f862e 0x1944252849915af 0x230c33385a90076 0x2a7c2fb875d0efe))))))) (q (q (q (q (q (q (w 0x229c5cd875912ee 0x253446786250d4a 0x238434f88bf0872 0x3344638163141e) (w 0x2e642aa88749733 0x17dc63588cb1296 0x2e6c3ac8977153e 0x22fc21c894d119e)) (q (w 0x229c34f80cd118e 0x58c50788e10d4a 0x155407b82a88aab 0xc5c5cd87610e72) (w 0x22fc21c86a5114e 0x238434f80cd118e 0x28022aac163141e 0x125406880db071e))) (q (q (w 0x1f2c34e84e70232 0xaa439b87390dde 0x119425283170cce 0x2e664cc869c9403) (w 0x280407b849909ce 0x31ac2fb84a508ca 0x233c2aa85871196 0x1a7c45f8439129a)) (q (w 0x238435288a7062e 0x33446388d5141e 0x1894461866702c6 0x155629589de82c7) (w 0x119466c89e316e9 0x2540de8a4d103e 0xad45218875119e 0x199c23e80cd118e)))) (q (q (q (w 0x1a8464246258956 0x16e4312888f0d02 0x233a312c16311b2 0x231c33c89590cca) (w 0x189446185b9019a 0x12c40b188d90d42 0x3343cd88c68d3f 0x2382312c6251186)) (q (w 0x302312c6250d3e 0x329a049c4570126 0x115e59087770e72 0x233c3328c8f0cf1) (w 0x326422b8875027e 0x288c59087730f1a 0x22fc0b188d908fa 0x115e06688c70c4a))) (q (q (w 0x1abc15c469f93de 0x39a3b9c16311b2 0x47c1738bc50dca 0x1bc45ac8333066a) (w 0xc46988430e92 0x32744674003800a 0x1e443e5813f0d32 0x229c18b8625117e)) (q (w 0x1a7c3b980950d5e 0x115c06688c703aa 0xa4c001816311b2 0x229c47083170ee6) (w 0x236434f86af0d42 0x22fc03b81d502c6 0x157c50b40038c4a 0xd1c03b80030ade))))) (q (q (q (q (w 0x22fc0b188d9068a 0x1a8464a40038c4a 0x16ec22b88c30d02 0x58c46c800310ea) (w 0x1666388be8007 0x4fe2d885af10ea 0x4fc32084170c71 0x19ec26e827b0982)) (q (w 0x232c2f38b0d0986 0x237446a88470cb6 0xbf465241638006 0x23744708bb902c6) (w 0x58e45386170006 0x58a1a2cca903ad 0x58e00188dd0cb2 0x237222bc36b0a85))) (q (q (w 0x232a2afc0030cb2 0x19b432d856f08ae 0xccc3a187af1956 0xb4c2af88e1062e) (w 0x21d40d3832f01aa 0xd1445f8163198e 0x35600188dd1296 0x232a312c56f0cd9)) (q (w 0x19b432d856f14d2 0x2dba34fc00311ba 0xb5c5cb88d31086 0xcd410984e10ffa) (w 0x58c30b83170666 0x3344638cc71282 0x2382372c00311ba 0x1edc3a486e50abe)))) (q (q (q (w 0x25dc06a86530d3e 0x22fc6638875034e 0xc46e894b068a 0x69c655845681ab) (w 0x15bc66688e11196 0x1eb433686590cb6 0x35600188dd01aa 0x196c6668cc50541)) (q (w 0x1eb449e866d05a6 0x2aa400188dd0e7e 0x3645a880f7103e 0x2dd406a8343051a) (w 0x2362328163011a 0x22fc4678ca9135d 0x1fc53f83cc81ab 0x231c654838b0b7a))) (q (q (w 0x2b6c4db40d9819a 0x237466388bf1952 0x69e06688c70006 0x11e40a2868f0541) (w 0x194c29581ff119e 0x36429e8543117e 0x4fc0d388750352 0x2384465881f0bce)) (q (w 0x26ac32c865b0e76 0xc46e87b514e6 0x23406688c702c6 0x3664f5894b12a2) (w 0x15bc0d481ff19cd 0x331c2c080d4827f 0x179c087813f10ea 0x1cec47088cb103e)))))) (q (q (q (q (q (w 0x36433686590cb6 0x23740b189511296 0x35604684650006 0x22fc467835f18bd) (w 0x4fc43a8cc70b02 0x15bc47088cb0bce 0x1eb433686590cb6 0xc46e808d01aa)) (q (w 0x3344638163026a 0x23600188dd194a 0xd7c6588a7f078d 0x223c5ba838708ee) (w 0x137426584c10cba 0x2f7c45f855f11c2 0x334463808d11b2 0x2f4a06ac00311ba))) (q (q (w 0x47c43a86ef0b26 0x2dd406a806500fe 0x23645ef88bf01b6 0x237432e888f011a) (w 0x35606688c70006 0x15e41e48385119d 0x19b403284290ade 0x1dec3d6811d0a3a)) (q (w 0x41c3bb894b0de2 0x35465c88c31642 0x238426584dd0982 0x2f7c45f835f0abe) (w 0x334463808d11b2 0x23745bb800311ba 0xd7c1e240038006 0xe0c22185af011b)))) (q (q (q (w 0x3563058638819b 0xf1a06cc3850799 0x13cc28b4135882a 0x5161cc8494827f) (w 0x12620b1caef0ac9 0x194429d41a788d6 0x14fc667853a83ff 0x143a22bc651068b)) (q (w 0x20c1e343d787ae 0x12641ca81968983 0xe6a0cbc669092e 0xf141e7841d00aa) (w 0x157e3348bd08a1f 0x1a7e18e831f13a1 0x894372c03d0361 0x1dce29e873b8a76))) (q (q (w 0x2c923cdc3090ff5 0x164433647fd888a 0x11a407686cc903f 0x110422680148d9b) (w 0x15fc2c889249087 0x234e08382a8914f 0x1384407494192a2 0x1c245a6495981c6)) (q (w 0x21941338589141a 0x12024f7c1890d5a 0x1cdc5228a0189e2 0x41c50bc2ab141f) (w 0x27bc42980951447 0xacc41f852f0312 0x12024f7c2b5106e 0x20ea521c737148a))))) (q (q (q (q (w 0x1f2c4b24aa98cc2 0x21b2592c7391643 0x197c42b4b518cc2 0x1bae375854e96df) (w 0x2eb25b7c59b16dd 0x16cc425807715aa 0x10e45154b758ade 0x2c8e0c48b229457)) (q (w 0x2194587cb0f10b5 0x15bc0c485af0b3a 0x61c0c48bb696ef 0x2ea632c88689737) (w 0x21b20ebc4a303ad 0x3b439e4bb78cb2 0x2f463a587969773 0x2eda5cdcbd51735))) (q (q (w 0x2ede32d88570bce 0x269632c89a510d9 0x47a5e9c4f10d2d 0x6244e24bd580e2) (w 0x2f7e1338b4c938b 0x212c42d8ccb10ad 0x20dc2cb85810b1a 0x179c62e4be58ade)) (q (w 0x15fc42b885b0352 0x153a5f5c56f0b16 0x2192620c7350f1a 0x17e462fc84b0b72) (w 0x15bc0c4854f1646 0x16445f5886498ff 0x18b64a8862c97d7 0x165c41b4c83941a)))) (q (q (q (w 0xac441b4beb97d6 0x2194643c593190b 0x1ce41554c8b8bce 0x291e5238480991f) (w 0x2b12648c6671945 0x1a044274c95835a 0x134c42981891446 0x169c63f885a9933)) (q (w 0x1e340f180771096 0x41c15587350e16 0xad441b81870312 0x1e4a63fcc990ade) (w 0x10e453a8b7517c2 0x16b4425886500ee 0x20fc0ce8a758b66 0x31fc42786770566))) (q (q (w 0xad441b8c990ade 0x67626988530312 0x2dd60ce8b9b10d1 0xac45f0cc83107d) (w 0x21a40c48b75106e 0xaaa5bac56f033a 0x31fe2b781890c5a 0x283404a8c85107d)) (q (w 0x1eb439c89eb16ee 0x31fc083866d0f6e 0x6242b78b751096 0x67443484d310a6) (w 0x94c60f87d096eb 0x1c3c0f18b4d00e2 0x61c0c4866d0f6e 0x14ec1de89e296ef)))))))) (q (q (q (q (q (q (q (w 0x14ac326827b0ab6 0x1a4c2618b170cd2 0x212c1c5886510b6 0x2f942c985811916) (w 0x20dc09c8b7717d6 0xc5c41f82fd0562 0x2dd442f8185061a 0x21a42698853109e)) (q (w 0x26dc5dc4139833a 0x119425181d719b2 0x212c34d885709ce 0x1f2c3368beb0cb6) (w 0x31ec4a887390f5a 0x674434884f0272 0x4e452688148273 0x288c26988530312))) (q (q (w 0x4e626988530312 0x61642b852b1349 0x16042c6884b10b6 0x676336856f17d6) (w 0x19b40ce859310c9 0x212c4c78856833b 0x2fac2b98bb7106e 0x676336819d0ade)) (q (w 0x2fac32d81851095 0x20da0c2c66d0ade 0xad441f886517be 0x19b443486a50d42) (w 0x1cd44a8870b0f5a 0x14ac5df43bd8272 0x25942fc8c688ab7 0x2c3a4d2c189131f)))) (q (q (q (w 0x1eb442589eb0abe 0x41c3368b9b109e 0xacc1588869106e 0x3dc0c48317107e) (w 0x6241de8c7b0556 0x1aa45f08868877b 0x6241de88650d42 0x61442d43bd8272)) (q (w 0x134c43486bb033a 0x99c4e241858272 0x1a8443282b5106e 0x28344a887ad030a) (w 0xc5c19781390312 0x21946438868830b 0x4e609c86a90d4a 0xef409c8185107d))) (q (q (w 0x212c3858a9a8273 0x99c50685550e6a 0x33444f7886510ae 0x217c0c48b6f0cf2) (w 0x20dc333813910da 0x12a4159883f056a 0xc5c2be89a4830b 0xad441b86ad10ca)) (q (w 0x28420cec2b3107e 0x99c62f43bd8312 0x78c42fcb4d00ee 0x19e42b783bd0e0a) (w 0x12a40c2885b033a 0x20dc33381870312 0x616159883f056a 0x6760c4867714e9))))) (q (q (q (q (w 0x212a17cc13905f1 0x19403b836f184a 0x1e343e881e30aa2 0x282c39a82650e16) (w 0x19e417c8865141a 0x67433381870312 0x214c23e813903b6 0x20dc159883f030a)) (q (w 0x1e1c5d64187856a 0x61c255884b00ee 0x20fc15a88370312 0x2cec39e41878566) (w 0x26dc0b8845b01d2 0xb9c27387d10fe6 0x2054518825304ca 0x293418b8a0b1426))) (q (q (w 0x160c432884b0956 0x20dc0c481870afa 0x214c09c886d056a 0x61e159883f030a) (w 0x67618b8a2f0d31 0x31ac2fb8189141a 0x214c0ed818710b6 0xacc41b883f030a)) (q (w 0x61623e8139056a 0x1dc2fc86eb1759 0x16d42cd883710b6 0x282a0c3c56f0312) (w 0x20dc356886504ce 0x624159883f056a 0x286414f8cd883b7 0x160c2bb884b10ae)))) (q (q (q (w 0x1944df884a85f3 0x15445d68b2306de 0x216c4b2886505f2 0x338c32286470cca) (w 0xad441b8317095e 0x1e3438582b3107e 0xaac39c87cb0e6a 0x6240c2884f020e)) (q (w 0x217c5d641db83b6 0x1cd438581db0ade 0x20dc41f81070556 0x213c0c482b50566) (w 0x62436241db830a 0xef664787ca85f3 0x6241598a49107d 0x214c0c2884f09e2))) (q (q (w 0x283c17c418583b6 0x10ec28e41db820e 0x21b40c28ba885f3 0x61655481398272) (w 0x1594362c41d072d 0x1f4632e88688e7b 0x19e240ac3f30a75 0x134c436485b8966)) (q (w 0x76c429485f830a 0x11d463041db90be 0x198c42b48538bce 0x20ec3508b5090bf) (w 0x16b442f48698272 0x4e441d88690d02 0x212a42fc1db109e 0x198c42b85b3030e)))))) (q (q (q (q (q (w 0x21940ed884f0d02 0x61e09c883b10be 0x20ec0c386a516a1 0x4e415c41878272) (w 0x2b920c3c18703aa 0x1fca0edc5630396 0x21b450982df09c2 0x4e441d8189030a)) (q (w 0x61c41b82b7107e 0x190420b8614830b 0x6143e841878c72 0x138a09cc1391076) (w 0x1194514418587fe 0x77625381dc8313 0x15421ffc4ad0fa5 0x199401d44e38ae6))) (q (q (w 0x1f4633389b08077 0x3323e9c6651901 0x15f459a40cd8946 0x20de0088c528fe7) (w 0x2d5a41dc0cb1519 0xf4c60c483f8b92 0x104627d84109097 0x15aa0a4c1710291)) (q (w 0x2cca2b3c5670c8a 0x11a45d0456b8aee 0x10462168410909f 0x215e44480870fd9) (w 0x217e444807f11bd 0x2b0a432c0cb15c1 0x30b2434c13901c2 0x2c2c62a486d8032)))) (q (q (q (w 0x6fc03381e2934b 0x17b413e86409363 0x27160de82aa937f 0x2544f7c4d3115d) (w 0x13c40838948941f 0x283c1ba84d3115e 0x1dc2d088b30b5a 0x16ec43985b91156)) (q (w 0x13742658b88941f 0xaac0da85670c0e 0x22cc1b786e712a2 0x1dc4a78949023a) (w 0x41c26988af09e2 0x1a845078681115a 0x6cc34882a0929f 0x10744df863719b2))) (q (q (w 0x1c406d83cd0fb2 0x1b9c08e811900ca 0x22cc22181bd0da6 0x19243328b891302) (w 0x19e426e84cb0c8e 0x21cc4a788ab131a 0x1a0445681070cd6 0x253e15a86a1141e)) (q (w 0x120a4b3c96718f9 0x4624dfc37501f6 0xb0c153496992d2 0x28a611c854e941f) (w 0x14de01e853706d9 0x2e92524c1070235 0xdd42414a759232 0x2a5e0798a96951b))))) (q (q (q (q (w 0x24620d0c2110341 0x13c44814aa98cbe 0x2b8632c89309587 0x1d8c572c65b11bd) (w 0x2c3e32d89309617 0x13f42404b239232 0x196c4834b358216 0x244a5a6c9111677)) (q (w 0x26645564b518cb2 0xc5c606833096af 0x14402a849696df 0x13061b084c096eb) (w 0xdfa5bbc4f90d2d 0x13ec4e84b9b8eae 0x4725d0c13909f2 0x1a8433c4ba58202))) (q (q (w 0x4e45744ba98cce 0x1af609c86bc95d3 0x1b2a360c1390d81 0x4e454046cb8272) (w 0x1b2609c86c89503 0x1c6a38cc1390e31 0x4e438a471b8272 0x1b1e09c86c68e2b)) (q (w 0x274236cc1390db1 0x4e45e249d18272 0x2e7609c8b9c975b 0x1a0fcc13903f1) (w 0x4e45e340078272 0x2cc609c8b30976f 0x31ba5c6c1391719 0x4e434f4bb98272)))) (q (q (q (w 0x1a7e07587548273 0x2efe3648701038d 0x239447c8ce511f5 0x156e2ce855a978b) (w 0x31e06280c702b1 0x2f1e47a843b0fdd 0x274c5efcbff0f95 0x87431d49d38636)) (q (w 0x1af436d4be18452 0x10e4313407980f2 0x3c00a87988db7 0xf425f2c90d0032) (w 0xc3c5d64beb8d96 0xf1a5ffc333066e 0xd6c098802d07e2 0x2a660c68a98981b))) (q (q (w 0x8b611682230681 0x13ee27d837108fd 0x73460cc3950ad1 0x13a43b34c1f8cd2) (w 0x8e43024c2589de 0x314e51a87c4985b 0x15f40de869903c2 0x6d45834c558bf2)) (q (w 0x317e577856c960f 0x1a4a634c6591269 0x158a637c5cd0ba6 0x173c63dc56500c2) (w 0xe546564c7f8ba2 0x321632e889e9907 0x2b1a643c1bd054d 0x25dc4b24ac7837a))))))) (q (q (q (q (q (q (w 0x17442e68ad29917 0x227c17e869295a7 0x174c32c865d126a 0x32664988c8f8b9a) (w 0x512651c6a918d1 0x5163338a5f08ca 0x792652c5df13a1 0x198c44f4ca7837a)) (q (w 0x31ba655c2b31953 0x2b9c6374cad8d4a 0x24d2573c207126a 0xacc656889f0cc2) (w 0x41c3694cad8672 0x2e6e3658b9a9963 0xcfe19f8cad1931 0x24d464cc4e11019))) (q (q (w 0x2b4c32d8a74995b 0x32ce1f183df07b2 0x14ea65ac03b17c9 0x804372c53d0dca) (w 0x5a265bc5d10b9a 0x42424041218242 0x1ab422e86369973 0x17342e7803b121a)) (q (w 0x1a9c6344cbd8ba2 0x17342e7845d0c6e 0xa1c1448cbd1262 0x32f619f82070402) (w 0x4ca085c10b0dad 0x20bc0b6816f02e2 0x4402e80590216 0xca457788ff0a1a)))) (q (q (q (w 0x173c2b185670cd2 0x17441f183df0416 0x8041438cbd04a6 0x42e19f88b7040e) (w 0x12121f1c1070dad 0xf8a65ec4f1192e 0x32fe19f88b704a6 0x23fc334839502c5)) (q (w 0x174410385cf197e 0x196c48c410b8216 0x16842cc8b2282c7 0x804144810b1647) (w 0x14f2085c33f040e 0x82c10389190346 0x227c0d1c5d10b9a 0x42c65fc65d0cb6))) (q (q (w 0x33042cf81629983 0x7b42b24cc18216 0x330449886650b52 0x42e08585d10b9e) (w 0x7b616f82e11959 0x32b616a82dd0e35 0x2432660c94b127d 0x6243e884e70a2e)) (q (w 0x26ac47f882f08ca 0x1d1c07b810701fe 0x227c0f6833116de 0xcfc45b831704a6) (w 0x7b665f8931056a 0x1ab448683e30129 0xa2412982b90cf2 0xcfc45b82070402))))) (q (q (q (q (w 0x13c455b4cc3910a 0x18dc214845d121a 0x2ade333866f11fe 0xa1c2e685cf1986) (w 0x6f410382010512 0xcfc45b810b1246 0x173c55b4cc3910a 0x119447f4ab78b9a)) (q (w 0x2adc32b83e3198b 0x330c29e8cb70536 0x17442e685d3037a 0x42c49188b704a6) (w 0x8041448287110a 0x2ade0f68207067e 0x2462661ca8117ed 0x1dc4c94cc78cc6))) (q (q (w 0x33360de83171997 0x18dc22d88ef0b06 0x94c2e685cf0cea 0x22140858923116e) (w 0xcfc1008289050e 0x13c46264287840e 0x246404a8ca8989b 0x7b41438ab69953)) (q (w 0x1ce40de8a0c850f 0xb944e84ab78f6e 0x32cc4984ccf85b2 0x1dc6534cd3850e) (w 0x94c3878cd78b02 0x334c477866d0f6e 0x24c40f688850b02 0x7b60858923050e)))) (q (q (q (w 0x42c49182531999 0x185c57f88850ade 0x7b410382010512 0x7b40fa833f116e) (w 0x58e2d78162850f 0x7b414386251261 0x7b40fa8885156e 0xcfc45b810b1246)) (q (w 0x7b603b81e68217 0x8fa0fac0611595 0xa5419b428784a6 0x17442e6853c867f) (w 0x159463f8aee956f 0x1fcc4918acb8cca 0x66c14b872513d6 0x2214406891901c6))) (q (q (w 0xadc181889f196e 0x24b42e8820715ce 0x17342e7810b0c72 0x2b9e49a8c6f05a6) (w 0x1a742788c9111fd 0x295449188ef0bf2 0x18e449685d10076 0x31fe2e685cf0216)) (q (w 0x31fc65bc4d31219 0x1cfc3a389771356 0xc5c63782d30666 0x2b9e49a8ae7116e) (w 0x174410385cf1595 0x2b2e330889e840f 0x27e44694c7f8566 0x2b9c15a8aca91a7)))))) (q (q (q (q (q (w 0x24640c98ab693f3 0x248c0de8a5b18aa 0x27e4442820704ce 0x2b9c63f88b7062e) (w 0x173c0858639125a 0x31fc49a49f98b9a 0x227a52dc9f90d4a 0x10e45ab489f998e)) (q (w 0x211434e4ae789e2 0x31fe2788107062e 0x31fa569cad3113d 0x173c01d89230bf2) (w 0x22dc350892d0ba2 0x27e4351890d14b6 0x221455b8094998f 0x1a8c48682b50536))) (q (q (w 0x331c47f84650cae 0x27e433785d10ba6 0x2d5c4914ad395a6 0x1a8449688ef0872) (w 0x23fc569814509ce 0x243401d8675198e 0x17442e789f90d46 0x2b4e60d867587be)) (q (w 0x28c2663c94b1519 0x31fc2788cbd0a96 0x267a518c107062e 0x28c46624ccd8872) (w 0x22dc2e9829b0cae 0x248c4fc866f14b6 0x2adc2e885cf0076 0x24d45658ad31232)))) (q (q (q (w 0x99c62a466f8cea 0x81c44283171246 0x24b452d88b7056a 0x27e4337890d0d5a) (w 0x2b4c48c8ab70326 0x81e33a89351596 0x2f4c3e28771127d 0x10e44eb466f89e2)) (q (w 0x178e2f183368ceb 0x2742471c4f111c5 0x26e22ecc5db0bb2 0x176e18b8107108a) (w 0x27e61ba8a251559 0x15bc62680950571 0x19cc2e7863d0852 0x1dc655810b0b9a))) (q (q (w 0x168449185ad1232 0x2bfc49685bb110a 0xc5c6214a25840e 0x11743f4826514b7) (w 0x32ac45b8a25121a 0x2214491891900ee 0x16ec2d085ad0c7a 0x17342e7892d15fe)) (q (w 0x81c339856f0216 0x2ade5928c86944b 0x2b2e11380d3106d 0x23fc56584650cad) (w 0x174410585d30cde 0x23bc15986710cee 0x248c51285f90b66 0x81c65589190b36))))) (q (q (q (q (w 0xaac61e85528417 0x5122e9c10706ea 0x20bc2e988ff0a0a 0x82c4868ab70642) (w 0x248c47785f9037a 0x32ac48c859b0b66 0x15bc1ef82b7110a 0x82e51282070cee)) (q (w 0x81c15a85b5113d 0x169c3f9892287bf 0x27ac4d58a5511de 0xb4c19b873f0e8e) (w 0x99c103867318de 0x82c45b83df110a 0x2aa22e9ccb7144a 0x174c49a82070b36))) (q (q (w 0x174e2e98c1a8cdf 0x6f44b28c531535 0xcc2338c267062e 0x23ba44fc9651376) (w 0x174c48c85b30ce2 0x22143378923040e 0x82c45b8a2507be 0x82e02d8398840f)) (q (w 0x22da1efcb310e29 0x174e1038931191e 0x22da337c20715c1 0x81c498892d1946) (w 0x13d430086969377 0x174e4dd85d2944b 0x138a4ddc027176d 0x18ea0dfc1bf06f6)))) (q (q (q (w 0x42c2e685cf02c6 0x81c498892d11de 0x19b43da89ab14fe 0x19bc49a86a7121a) (w 0x58e1038931125a 0x23bc0b1856f1965 0x32620b1c2071262 0x138e188833305ae)) (q (w 0x335a53fc4310a39 0x23542e38c3f175a 0x138c28b82071262 0x29fc3db870f0e92) (w 0x165c33687b51356 0x81c4988163110a 0x24d4353890d0ba6 0x248a271c92d0cde))) (q (q (w 0x138e49684e31646 0x146c02580271985 0x18ec2148bc10762 0x47c0628a7f09c6) (w 0x1bc453989ab023a 0x165c33687b70f6a 0x1a9c486816300ee 0x23542e685c70b9e)) (q (w 0x81c498892d0216 0x58e442866f126a 0xc6414a813b03f1 0x79c05982c3042e) (w 0x1b7c19b8335023e 0x1edc3a486f10e1e 0x81c49885c70cda 0x11743f48ae304ca))))))))) (q (q (q (q (q (q (q (q (w 0x15bc442866f08b2 0x18f42e984290c72 0x42c2e685cf02c6 0x2d6c3da40b3925a) (w 0x2cc486813b8cda 0x18e431e856f0852 0x42c2e685cf02c6 0x2ce1038931125a)) (q (w 0x32120b1c207161d 0x24642d881a38346 0x1c8210bc2071262 0x9bc03780690d82) (w 0x24b40b18216852b 0xc4434c40b38166 0x24c465b8c68842f 0x1aac64744e3840e))) (q (q (w 0x19be03b83b08ba7 0x2cc28d86190d2d 0x2cc2c9813a8c33 0x2032496c2071262) (w 0x86406d84e10282 0x20fc2518cd90436 0x24b421c843511de 0x1bd446a81631232)) (q (w 0x13d427589350f6e 0x186427888ff08ca 0x1eb44bb87b51356 0x81c49885930cda) (w 0x58e44284e30166 0xd442b68c030a81 0x1dc5e0866f06de 0x248c334855b11de)))) (q (q (q (w 0x17342e786210bf2 0x29cc3db870f0ba2 0x19b43d987a30f6a 0x81c49880b30b26) (w 0x19b429987b48433 0x24c405985930437 0x2e544774533840e 0x2bec31489230872)) (q (w 0x23fc10c8ca88b9b 0x173e18e86988433 0x86421a861d13a2 0x23fc2e6825704be) (w 0x139c27584f509e2 0x23542e381630a66 0x1ecc3d187ad12ee 0x22142c984e30cda))) (q (q (w 0x196410389310166 0xcc20b1c2071262 0x414365421984ce 0x174c45b44e381f6) (w 0x171e2ff87148a67 0x1eb22e6c625197d 0x24c40b185cd1336 0x24c42998317040e)) (q (w 0x196449a890d040e 0xcc2299c2071262 0x1882198c2e504c6 0x68a2e6c627042a) (w 0x68e0b1856f0b0a 0x174610389310166 0x86a2e9c9771559 0x81c49885330ba2))))) (q (q (q (q (w 0x17464a58c6c8a67 0x24d230cc66d0f5a 0x14ca312c90d09a6 0x114155480d89e2) (w 0x2034312483f820e 0xb4c35d8c6e901b 0x185c19783170666 0x221610380b30a22)) (q (w 0x21c4c08177188d 0x10fc47787e90946 0x20bc28e8a550852 0x221445b84e109ee) (w 0x80440688ff08ca 0x14cc0b1810b07b2 0x1ed44d587b70e92 0x2cc10389310cda))) (q (q (w 0x24c46428625126a 0x81c49881a3040e 0x81c49886590166 0x71c36c86fe8167) (w 0xc6418887188217 0x68e0da82ac82c7 0xf1a100c8630cd9 0x252c50042078852)) (q (w 0x11fc205869687b3 0x11fe17e879a8817 0x78a299c07103cd 0x18844954625809a) (w 0x78c0d081e48f37 0x1a642a582ac8343 0x203616f82968fd3 0x79a417c01f179d)))) (q (q (q (w 0xa5a012c01f004a 0x1a6a431c19505ba 0x6540cf4885863a 0x23562f88540916f) (w 0x18a45bc19b116d 0x95c38a4063813a 0x16bc2a148ef84be 0x11c31248ff8bce)) (q (w 0x12402181e28c4b 0x22ba021c6250906 0xa5a241c6a70d52 0x154a0cac19505d2) (w 0x192c29d4625837a 0x24662cc853a921b 0x6c2084c1090551 0x14ac48c49238be2))) (q (q (w 0x226c4c188a11233 0x2cc106492d9132 0x27e059809e841b 0xc1a192c0b30649) (w 0x2cc54243078166 0x24d60598aa29263 0xbba519c0b31465 0x2cc17842ef8166)) (q (w 0x295e0598a5685e3 0xbda179c0b305e5 0x2cc00742f78166 0x560598014801f) (w 0x301200cc0b30031 0x2cc0a44a858166 0x2a8e0598c308293 0x2a5213dc0b304f5)))))) (q (q (q (q (q (w 0x2cc4ef4a958166 0x1556059855493bf 0x21b2421c0b31085 0x2cc54c486d8166) (w 0x2a6600787a48167 0x3c554c0190ed5 0x2ade22684411086 0x3c00c80150f05)) (q (w 0x6400a8a989597 0x6942f5853c9533 0x643aa4ad38b62 0x23c01f4ae1801e) (w 0x2b662cf8ad895ff 0x2aa600780151551 0x2c3e16a82dd0e31 0x150a591c2e70fed))) (q (q (w 0x2b62592c5b10bce 0x1941034bcf8352 0x2b8600a8ae0840f 0x18e2601c5fb0c4d) (w 0x228444c89830b62 0x1acc35388bc980b 0x24362f3890c8d4f 0x1cf62d4873d0ad1)) (q (w 0x189a60dc75f0ac9 0x17e457e4aa7954e 0x1a5c64e889a95fb 0x6945624c31955a) (w 0x311e3048564958b 0x313622484550fb9 0x1f72368c6d118f9 0x182c31e4c538a0e)))) (q (q (q (w 0x13c464b848098ab 0x31c2636c10718d3 0x14f2637c41106e2 0x1ea2638c5e70b62) (w 0x70c2a74c858e92 0x177465245fb8bf6 0x32166428334991f 0xc0e3fc83031119)) (q (w 0x47264bc567124d 0x96c19a4c999576 0x304e609811c9947 0x150a652c75d075d) (w 0x31c2654c5e906ba 0x2cc6234cab8a56 0x1ffc5464cb3841a 0x131c26b8a988fff))) (q (q (w 0x32de034811a898f 0xf2c1e784130735 0x6ac1b18542997f 0x191429f4cc38b6e) (w 0x14744d68336998b 0x334e63a854e935b 0x318a66bc1b50555 0x1472631c62106a2)) (q (w 0x12cc63c4ce1887e 0x1941b783c898f3 0x1cf6332873c99cb 0x22ec35584f11221) (w 0x339e20b87dc8d57 0xeba676c31b13b1 0x1d7c6354cf58876 0x22de0cc88b699f7))))) (q (q (q (q (w 0x183421084251481 0x33fe21d8b1899fb 0x34062d085ad1229 0x2b22362c6c5174d) (w 0x216a681c36f036a 0xb4c14b4d058b4e 0x2f6e5ed811a9a0f 0x12cc3528c49098d)) (q (w 0x16cc42d44c782f6 0x285e0de8a1690b7 0x2062624c6070acd 0x253c4464d0982f6) (w 0x29e053820c9a17 0x14fa122c2450acd 0x14fa491c53b1246 0x1a5a686c363035e))) (q (q (w 0x1dec3e485130c36 0x15a2687c94b148a 0x17dc31c4d1180ba 0x21b422186409a27) (w 0x14ec33d827b06ba 0x33c442c4d158a7a 0x62c0c888390b1a 0x2c6c6284d178ade)) (q (w 0x314659688789637 0x2c34261864b1a29 0x164c4384d158bce 0x6a46554d199142) (w 0x22042c989249957 0xd8c0d58ad89a37 0x34763e58aac86c7 0x25ea68fcc1b0ad1)))) (q (q (q (w 0x34524bdc10709e2 0x31041554d158b5e 0x239c68a89069883 0x345c4334d21921e) (w 0x1d9268bc59303aa 0x348e00c800f002a 0x9ea393c727052d 0x181c5c44d258986)) (q (w 0xfd458686390cf6 0x1b9429d8225043a 0x22cc2f3852b0a7a 0x164c2c088b11172) (w 0x8962b781d50b1a 0x28e2624c3851891 0x110c31b4a3986ba 0x19ec1068b890c12))) (q (q (w 0x179c4208b0d0986 0x18e41d982449a4f 0x349c17b86090c6e 0x14ac64a853b06ba) (w 0x165c2c088ab1166 0x9162f3856f1082 0x18da657c607195d 0x1dcc5864d278c16)) (q (w 0x1a842f386430c8a 0x240d847738b5a 0x31762cc8c5c9a53 0x3412695c4450171) (w 0x28bc4ec4d058cca 0x19c08e4a2f990e 0x10e403b89c880cf 0x34b634a8626990f))))))) (q (q (q (q (q (q (w 0x1f065dd87c11695 0x10b420885fd15ed 0x2bde1a889228823 0x1b9a5a5c25b161d) (w 0x19a42ad4bbb9282 0x32a62d78ca88ab7 0x31e2624c5a31891 0x168c6574c798d5a)) (q (w 0x329e2c08ca6995f 0x24b20a2c4a50289 0xd1c5cd492d8d06 0x2e6e2e48c8e868f) (w 0x28a22ecc5c90bb1 0x10b46374a298386 0x8961228224885b 0x2922122c6a31a09))) (q (q (w 0x25544b14c6f80ee 0x16542c18924991f 0x110c305863e9a5f 0x1f143b88a1c9a63) (w 0x1b0c2a389a69a67 0x34de0d48c709a6b 0x314a69cc073023d 0x16bc4d145018a02)) (q (w 0x17f42fc834698a7 0x34ee2be8c40868f 0x34fe0de8d3d8bf2 0x41c647c317191d) (w 0x350e36986e69a83 0x1fca6a2c1bd1425 0x32621dac1bd076a 0x1941e447f380e2)))) (q (q (q (w 0x28c6954d47823a 0x35262ff89e49a57 0x254456f883f0239 0x180c5328b809a97) (w 0x1a8467b4a65862e 0x98c12d871a9703 0x353e3e188789a9b 0x354643e85811211)) (q (w 0x354e2bc8581110d 0x355643e8593121d 0x1f0c6a7858b10fd 0x2cb462d8c508f87) (w 0x316e68b883898a3 0x345e2c5859710fd 0x1cee295873b18b9 0x353e44c85731135))) (q (q (w 0x2efa4dec9bd1211 0x15cc475423d847a 0x15fc48a4d578b16 0xd3a6abcd5711d2) (w 0x356600a8019001e 0x356e45085791135 0x3576478857911d5 0x224a6afc6631239)) (q (w 0xe944e74d6193fe 0x241a4e7c4f10746 0x35962698d638cc6 0x134c6b3c4e11009) (w 0x58c6a487189ad3 0x25a607d89689a93 0x35224a2c4f11289 0x15a216ac2d505ba))))) (q (q (q (q (w 0x2d2c16a4d498ebe 0x35ae331887e85ab 0x338a6b6c6631235 0x24dc4878ce38d46) (w 0x35c626989069adf 0x2e026b9c4d3112d 0x251408f4d7590a6 0x35e61b78c289aef)) (q (w 0x35ee26584dd15c1 0x275a553caa70a35 0x275e08f86f10f0a 0x35f633285a70fb5) (w 0x146c6bfc9430231 0x24426c0c4f30202 0x2ecc08f4d8389a6 0x361603b85971767))) (q (q (w 0x2334496835f1125 0x22326c3c65b0cba 0x2841794d898cba 0x15843da4d8b82da) (w 0x19b42c98d868ac3 0xcd26c6c66d0b2e 0x315a5a5c3331696 0x28c0b64c579b1a)) (q (w 0x14ac2ce8a189b1b 0x17bc1b285409b1f 0x364e32e88969b23 0x1b9a60ec4cb1839) (w 0x365e08c8d9587b2 0x1cc21e8ca50dd9 0x16a46714ca59a72 0x7444024d998cca)))) (q (q (q (w 0x6ac5344d9b89c2 0xb8c38c4d9d8a56 0xba438c4d9f85ae 0x1ec03142db85b6) (w 0x1974647888c80c7 0x280444b42e9820e 0x41c3d6894b09a6 0x21b26d0c65d191f)) (q (w 0xa0460286070996 0x14ac63883650d52 0x207c466892d1142 0x21b62a286830cb6) (w 0xba6174865d1b42 0x41c3db86f10231 0x368607587a4980b 0x13c4687cd0f0901))) (q (q (w 0x19b46c384d3112e 0x151432e8107180a 0x41c61b42e985d2 0xba46028c569b47) (w 0x366445d42e98a8a 0x306e60d8ac8980b 0xb7414b8211066d 0x174627885d098af)) (q (w 0x35046028d97115d 0x258a602c2e9020e 0x134c4888d99928a 0x30161748c05056e) (w 0x301415e4da58572 0x36a61b78c7c9b4f 0x2bda6d5cd9910f9 0xe5c2ca83ad0012)))))) (q (q (q (q (q (w 0x35bc2b2836f083a 0x14ac2cd8d751592 0x28041ce8665120e 0x1d7433182ab036a) (w 0x1b9c37689511296 0x11f46d58c6f00ee 0x369c60282e9020e 0x35f44734af789a6)) (q (w 0x35f427088009adf 0x36646b74dab8d4a 0x36946d386a515ee 0x174444b4af789a6) (w 0x224c63786e709a6 0x21c46d286a51afa 0xba46028af71146 0x2bde2c8862085d3))) (q (q (w 0xd22602c65d1221 0xd941f280150032 0x19745be4da586d6 0x201a6d3c2e901c6) (w 0xddc4a44dad8cc6 0x1d341ac4daf80d2 0x207c21c8c4e9b63 0x19e0828066989f)) (q (w 0x28026d7c1051b5d 0x30dc3d64a01820e 0x343e687866c9b67 0x134c44b84f10ac2) (w 0x361a6dac1071142 0x185c647854510da 0x369c45182bd1b6a 0xcfc0f342bb8576)))) (q (q (q (w 0x21b60718d66867f 0x23a2647c2e909a6 0x2a8655088f10b12 0xadc6b3c4e10ff5) (w 0x361e0838c6901c6 0xc7445b88ef03cd 0x2a043bb896f0e72 0x1d6454e83770902)) (q (w 0x13c400181070e0a 0x41c4f880770b2a 0xdde3fb880b09e2 0xdda3bbc5d10ef5) (w 0x37c07280e309c2 0x359a1bbc9591b0e 0x323c63483771b56 0x41c17480e30576))) (q (q (w 0x35d42708dac86ef 0xba407182bb06ee 0xba6373811c8577 0xdde27885d114dd) (w 0xaee15d84d3112e 0x1e6001883f00f1 0xcfe3a4870f067d 0x20fe40f8bcb14a9)) (q (w 0x25be26584dd1531 0x27c601b80310171 0x13e4240436d86da 0x189c2f085c694df) (w 0x1d9c47784330c52 0x178632e89368b8f 0x323e133826b0fa9 0x361e64787eb110d))))) (q (q (q (q (w 0x2e26d3c4fd1039 0x105c00a4dab813a 0x301444b43ef87de 0x2fc638d8bf0980b) (w 0x1c1e0f38707052d 0xd7c2d781ff19b1 0x41c54741ff8bce 0xb0616085409b5b)) (q (w 0x36d63f6807311e5 0x1f6a6dbc94105d1 0x198c48a47db8b72 0x201c0718d969b73) (w 0x36ee27081070cc6 0x190431c8417001d 0x2c3418083390362 0x11d429d85430c96))) (q (q (w 0x1dcc26584dd0cf2 0xc066dd85e70b5a 0x47a6ddc7730cf1 0x1c9e16f80e30e4e) (w 0x31ba3dfc7bf075d 0x15aa6dec1071b2a 0xacc4a74c3d987a 0x24241ba87be929f)) (q (w 0x18f408385990852 0x2154106860b0c72 0x2f9403b82c1035a 0x192c327867b09ba) (w 0x2c3469284c30b2e 0x215430b82fd1a42 0x1f8a690c5e70a5e 0x94c132863d0896)))) (q (q (q (w 0x370632d887e9b7f 0x370e055850702dd 0x371626584dd17c9 0x35614080d505e5) (w 0x1b426e3c1bd0da1 0x15b26e4c1bd06ea 0x73e30681cf0726 0x3d26aec8a71ab9)) (q (w 0x4e41544dcb8196 0x373e1f2834c9b9b 0x34bc478857d11d5 0x21e42bd88809ba3) (w 0xed26e9cdd1110e 0x141c29443b58642 0x252c6d44dd5888e 0x4740da86e70ace))) (q (q (w 0x37226d4c107159e 0x2a42134dd78b06 0x376e03b8c929bb3 0xcd26eecd9f17fd) (w 0x377412ac31304aa 0x377e278821a9bbb 0x196c48388e91a2e 0x17440ec82e89a2f)) (q (w 0x158433681d9948e 0x196c278887f020e 0x12c5e8837e85d3 0x269c4f982410c0a) (w 0x19b42c086c30d36 0x1df420089770f5e 0x137428b8a750ef6 0x196c43f84f10996)))))))) (q (q (q (q (q (q (q (w 0x2cec68b839d0c2e 0x1b0c6928d128483 0x19b4438856f05fa 0x145c3be87af0cba) (w 0x21cc27888390bce 0x8ac015437f8482 0x1cec44d422b817a 0x18e239dc5e705fa)) (q (w 0x34944d28d230c0e 0x137432e873b1a2a 0x165c1128c5b0996 0xdfc6ef856f0b02) (w 0x1a5a112c2410bce 0x1ebc336856f1a26 0x1dec3be825312ee 0xb4c27885170bc6))) (q (q (w 0xd7c2b189a486ff 0x15bc4d3853b06de 0x1df42fb87af0cda 0x192c27885170d86) (w 0x8941bf8b0d0c86 0x3012112c2410bce 0x21f4120866b1a42 0x9e4106437f844a)) (q (w 0x18dc22188e684f3 0x27a42f1c56f0b2e 0x364c17b860b1b7e 0x9042f382d31b8a) (w 0xdfc457887d10aa 0x181c2f1473b844a 0x8fa2f1c87d1aa2 0x1edc30587491b7e)))) (q (q (q (w 0xb040d6866d041a 0x37142f1865d112e 0x2c34261864b0c9e 0x21f41bf88af0e76) (w 0x9042f3822510aa 0x90623f8302844b 0x1e210fc21f0511 0x258c65c8a7d003e)) (q (w 0x1bc44a589ab023a 0x1edc3d687b50e72 0x41c687810709e2 0x1e62788887189e) (w 0x19b4278810703b1 0x89403c81d98ac2 0xdfe0de8c408607 0x11fe18182fd1b25))) (q (q (w 0x99c1698d5513d1 0x894487847f115e 0xf2a23fc30310fa 0x282408e4561870e) (w 0xc0c59d45e382ee 0xdfe2fc837e8e77 0x239c15080db18dd 0x159c324859d0a6a)) (q (w 0x12140da836f0ada 0x14d629581070556 0x17dc29a86951281 0x1bc439c85d50c46) (w 0x1e8c3d6894b0f6e 0xdfc484866d0f66 0x9d43f14535820e 0xc9410680710682))))) (q (q (q (q (w 0xb040c981ad03ce 0x14d4349864f0cfa 0x178c1bf89090a56 0x21540838b35104e) (w 0x252c3db870f0de2 0x22bc44b866d0f5a 0x1ebe18682a88a6b 0x2cd441385e30682)) (q (w 0x1edc3788739020e 0x94c33687ad1296 0x21f439d865d0a6a 0x11fc112890f1aaa) (w 0x2fb21a0c303115e 0x243c1a082671aaa 0x896181887d044a 0xcdc199826302c5))) (q (q (w 0xd060368b428607 0x1e7223fc06d0d9d 0x1a5c240860509c6 0x252c4bb82550682) (w 0x1e143bd87490de2 0x377c2c084f103a2 0x2f0c2018d328a6b 0x102a2f1c4f10a36)) (q (w 0x178c3bd894b12ee 0xcda205c53509e2 0x1e229ac2e304ba 0x144411288730d52) (w 0x14ac2e2407983b2 0x17540c985410a86 0x2c6431481e706a2 0x7661ce826900ea)))) (q (q (q (w 0x181643986a9110d 0x1502367c65d1135 0x13c42e9473b8ca2 0x25ae083896a9283) (w 0x34d444049cf939e 0x21e41af853b0a56 0x179c6ef856f139e 0x102c40049cf85d2)) (q (w 0x102c40448bf917e 0xd7c29d852b119e 0x165c2c0856f117e 0x185c6ef8079139e) (w 0x1aec27082e90bce 0xcbc28882250cd6 0x2dda03cc4f100f2 0xc8c34e42e98bf2))) (q (q (w 0xc4e1898ca28647 0x1c5c205c3031b3e 0x273e32d88e8917f 0x1e6a06bc6a901ad) (w 0xc0a3cdc5c90b96 0x841ac43039b3e 0x19b2010c3af074e 0x111406c49e99796)) (q (w 0x27ce5c588be81b3 0x1b2a504c1071919 0xf22523c0e501be 0x1dea58cc5b706be) (w 0x16dc50c4b358ba6 0x113c2658a989687 0x224c68a80d701aa 0x1a0c41e8d4f1306)))))) (q (q (q (q (q (w 0x15fc2b985790ade 0xaec03c865d0d52 0x19746ad40d59bbe 0x1b3c15d8ddf01aa) (w 0x1b3c5188d890576 0xd7c47f40d58576 0x2dde15888b08d9f 0xd7c5e1c2b11155)) (q (w 0x1e45bb81a9164a 0x2f4615888b29797 0x146c32d83a51795 0x1744373877b023a) (w 0x3540838ddf09e2 0xac445c4bcb98da 0x2f465e8857917db 0x246c240861b0ee9))) (q (q (w 0x17443bd851b0cb6 0x186e6ef810709e2 0x363c5f685911785 0x1e430d8bd10352) (w 0x31b45e580d51bbe 0x3562c5880680f3 0x186e459857f1155 0x3c00a834f0a75)) (q (w 0xfc420b80191b4a 0x1aa406b86390996 0xd3206bc5e70502 0x15fc4494775801e) (w 0x6445a14bc39136 0x6a415d4bcb8316 0x1e459d4bd19b1e 0x4141a08bea97db)))) (q (q (q (w 0x13ec49f8a8d09f2 0x2f041d683e91b36 0x29cc4d58077137e 0x1eb43da86f11296) (w 0x239c33683750f6e 0x1e443e890b118e 0x1b2407d811889f7 0xc445d680fb90d2)) (q (w 0x1bc43a48201066e 0x1b3a49fc66d0f6e 0x6fc4d889070326 0x27ac3db870f00f2) (w 0x367a0dfc66d0f5a 0xd0412a893f01f6 0x1bc44d581bf1b36 0x19b43db87b50e92))) (q (q (w 0x21f46a8848309f6 0x231c4858909044a 0x342443940fb80f2 0x13ee32d8828837f) (w 0xdfa07dc4d301f5 0x21a46cf46cf820e 0x26fe269887c927f 0x1b3c4874a8d80f2)) (q (w 0x2a3407d8d5300f2 0xf3c02a83c481f7 0x2a3627385d28d9f 0x242207dc4d301f5) (w 0x1e407d8bad89a6 0x2f06158883c81f7 0x197432d8b771131 0x1fa466e4b7781f6))))) (q (q (q (q (w 0x1edc39c8107062e 0x3a3f4c7ad12ee 0x19b25f5c443089e 0x2dde5bb87e98fd2) (w 0x1e45bb84d31379 0x464434830296ef 0x19741588896980b 0x1fa4646c079115e)) (q (w 0x2c940d48d928fd3 0x15fc48788e706be 0x1fa603c87e90af2 0x1fa2651c1f3079d) (w 0x2eb407d8b7709a6 0x194c5d340fb80f2 0x9a429947e98c92 0x1094210816a8a67))) (q (q (w 0x4cc0da830d0ada 0xa3414582ab0552 0x3ea5bbc6490ca6 0x134c5f64cb98576) (w 0xafe33582be97db 0x2bce4348af30d91 0x1d8a684c65b100d 0xa7c0fb4d0f8cb6)) (q (w 0x1bc46ed88e69a27 0x239c43e881f0f6e 0x1e41128483121e 0x345419782be9a2b) (w 0x19b46d187ac857f 0x32e4655890f0b22 0x1e447382bf191a 0x150203cc0fb17da)))) (q (q (q (w 0x1e215fc1af06d6 0x1a34112407989a6 0x16741af853b17a2 0x2fb407d80790a56) (w 0x1aa445d407989a6 0x27e445c40fb8d42 0x24dc35589f8844b 0x1aae07d88f3124e)) (q (w 0x13c445982251155 0x1aac4c286a5044b 0x27e444346ab81f6 0x11f443e888113b6) (w 0x21e4439830117a3 0x1e4355887d1112 0x35846eb8db88603 0x375c43843018602))) (q (q (w 0xc06180889b1126 0xeb2355c6c70e3d 0x1d4466083590eb2 0x160c1ba819909c6) (w 0x1c9c17644e380ee 0x28b44a4843109c6 0x1dc33188cb09e2 0x35ac6dc83750b06)) (q (w 0xc064ff83011ac6 0xc0444b8891134d 0x269c488430189a6 0x1c9e1ba807909c7) (w 0x21f43a8c1071979 0x269a448c94f06ea 0x375c44848cb86ea 0x2f42393c3010e4e))))))) (q (q (q (q (q (w 0xdd43938dd31b8e 0x2424636894e8e4f 0x22fa448c079124e 0x13a437783530e8e) (w 0x1e4c08e8c1309de 0xacc21c88b3020e 0x202403b8891124a 0x1e4493830109c2)) (q (w 0x163c4848921119e 0xd4e3938881122a 0x22aa2c7c31113a1 0x23cc18082b31462) (w 0xd4c47588e700f2 0x1dc4b5430189a6 0x2224393c4f106a7 0x365408e489180f2))) (q (q (w 0x1e444888f29293 0x3712448c0791222 0x1dc18b8da90c0e 0x16846368d6f10fa) (w 0x253e44886a10602 0x23c21f1c26707c5 0x32624b5c3e30e4e 0x243c1338317020e)) (q (w 0x253c473887d00ee 0x25260838948934f 0x2a944ed85d1133d 0x267e23e894900ee) (w 0x269c4cf896b10f1 0x1c9c455494f929e 0x253c15d82b310e6 0xaea4b5c3011122)))) (q (q (q (w 0x253c4b588af0566 0xc0626983011122 0x22461c485ab0ad1 0x1e6e49584390f35) (w 0x253e23284a10929 0x24aa4b5c6070f15 0x164444189211956 0x272a4cfc5970afe)) (q (w 0x13924d3c2670afa 0x1944233853b0bd2 0x2f824e5c35f19b2 0x7ec1e9844f0c2a) (w 0x6243e9839a954b 0x13941ee84b70976 0xd2c23480cb019e 0xf141e7808500aa))) (q (q (w 0x272c1af86330bd2 0x12625e5cbcb0d5a 0x113c00c839b096e 0x32c1e583cf0826) (w 0x6a407a81f30022 0x14ec2a186450ca2 0xd7c5e58cc318c2 0xae25e5c6ad1396)) (q (w 0xd7c3578543053e 0x272e5e586ad1396 0x2f2e48986ad1271 0x1b6a5e8c6611115) (w 0xffc47a4bed8b2a 0xe62646c913123e 0x326624c849b0a16 0x188e2eb85890c45))))) (w 0x2bc62b28af10ac5 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,67),(2,109959283499049),(3,19949194611137382822494212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(16,812186592599971416576866459718),(18,10920940892388331790341),(21,515044718053547161499015979150),(25,7674566192526900969608),(26,125355601207437),(29,9187550532977523703905),(33,103374078517964623246032903),(39,129659876868988179732037639),(49,59848063818106017361830023),(51,153937466695687),(60,16979533911),(70,8560320693277115883718),(73,72845344589573134576918664),(74,1026920227353051177),(79,4422080338314117699579800034803847),(83,6862963503626974257287),(86,131401304367238),(89,1040433780048076967),(99,10551960982613777358867),(102,1085493418707771593),(104,9076798002144061571207),(106,8412417925680925843484),(107,9335137996365947740329),(108,70126220906301878401376392),(116,968373436358566035),(125,1157564208629350464),(132,170430141284371),(133,262474118076930293647676858374),(144,8191210140627843072027),(151,1441220604597878813),(152,118761350340756),(154,67405584369311056089612424),(156,32039854985043497655459884),(157,66527433597008),(159,193520556761119),(162,9187514498681872695496),(164,4888600521324470866560491344502919),(166,53332152991766),(167,16913490106),(168,1035950524204638342),(169,138553767493696),(171,3800322047248028737558),(177,1819512527936544812),(194,138554573168781),(195,77380144848956866029813934),(196,136904097587350),(202,11363433064927097757716),(203,69823657410009289765077124),(206,20871757889),(207,51509735019691434425207649631792578564),(208,6004316231099598000573751083728900),(209,170435509993494),(211,9076798003793396162710),(216,810742502202318980),(217,1026915284316102788),(223,8301791526421677801502),(227,10847144907794660253702),(231,9076838540037728886919),(232,23623114839),(233,126455112851590),(235,118210990350469),(236,33618195383758859511485768336414239308130097111057),(237,4990067043843388858169645962961063),(238,1013428127148531847),(246,10920940906132697063460),(250,9076770979996205637767),(252,307041168527758110209454997532),(255,9335137994715807948948),(256,544992733879058492),(259,7969898772232432918537),(261,1035941177416278159),(262,102266259734690),(263,123160269275294),(267,210014103412795),(268,11806425149670295044137),(269,66527433597022),(271,8855301950424768430248),(274,72544035579977141976752192),(275,102266662445202),(277,515044718533180521813973803150),(278,9445800424966601416864),(283,10551960975468025602070),(285,20804132879),(286,274853518764904977228000968708),(287,21475369008),(288,1139514613868953628),(289,128452426897000134244352014),(290,1139547610426384585),(298,175926222905385),(304,1441187618913361937),(316,8892168410377017901201),(317,1085473625552068770),(323,21476286529),(328,138555311210682),(330,18610672720312785016853357643666948105),(334,21542125576),(338,292768063861080086),(343,233102303871007),(349,139103724535895),(351,1062975421308903557),(352,71335072983965762309210276),(355,15680241429891399680048),(358,35738289143830),(359,9076770979996205965462),(362,122105677222671446914342965),(365,14905446626656480772125),(372,1720437186975457367),(373,208923115102268),(374,139103522553884),(375,869298644079460514),(376,869298643609600157),(377,1139516821281816738),(379,1139514621721690274),(380,193520556646417),(383,2941257),(384,1139536063473451095),(385,122113314206249757129949213),(387,76171182117838041390874757),(389,9298023808193663434908),(393,175929444278319),(401,1720435537103675423),(402,869299742987010207),(405,12886466718),(406,13023910283277224443984),(408,11806479219254303899693),(415,1072087508490764745174706987016),(416,153934379589637),(417,80273342496835),(418,70126147164355531113824388),(419,34156249905595844747378692),(420,887298196832829572),(421,896305396087570564),(422,950348591616016516),(423,124804368744580),(425,51682885574697),(427,117658348077079),(428,1459221259950268420),(433,1040457421494231173),(435,14462706768234515324934),(436,292766964349321224),(438,564563529583925776382690467982),(443,794711),(446,12027664488512367419431),(447,508963939410059286),(448,12027736550504854511622),(459,963883583378350214),(460,1035941177416278150),(461,1035945575865442438),(469,2695489),(474,508963385493413910),(478,25703006230),(488,15053020595190753755202),(490,923326993851793540),(491,1008928925903593630),(492,227055661408278),(493,932334193106534532),(495,32038969451239472898433028),(496,986377388634980484),(497,62128245973033),(498,119860593524899),(503,1076480171736342663),(508,9076798001593969721415),(511,1085493419378811016),(514,3547167),(515,1612345848116158543),(517,14906410425567597305885),(520,4169432582853663203376),(534,4169432582853663203336),(535,9076798001593969074199),(539,138555109081189),(555,70126147096801536703266948),(575,153935184994309),(577,1157564208629153856),(579,1135039063399170237),(587,999917878962077846),(590,1013428127551529110),(608,7969930299079226695813),(609,9445872508951535780027),(611,626472923812613592574434992180),(625,1117015860943970374),(630,193520556793887),(637,125354929758238),(640,9150598493085333971064),(647,591805464962424588981524570308),(662,8191327264457945768071),(664,131957436063918),(665,10920981455571303825425),(666,1441187617906696221),(667,1049450876786745509),(668,153936527171606),(682,9187519006129790722216),(684,1076488417469587590),(685,1071983720276877513),(686,8855139752659871146012),(687,127008023060630),(688,70125667463443971597992071),(691,1071984270166769830),(693,1612349146651205673),(711,2150158270771006118245676999884844),(737,125357748953220),(739,539068415982747392192498287055545553076265),(742,13577312605488242360365),(743,25636487227),(744,27716755543),(745,227056735281246),(748,279807395833728110513388732462),(749,6308945985),(752,136355548889141),(753,193520556761167),(754,13429788191944442740780),(761,1135039063399170220),(762,74356907868128919269482655),(765,1612350795985772591),(770,9482765956958927716392),(775,131957436235982),(776,131957436235950),(777,131957436039342),(778,131407076245678),(780,66527433572439),(781,8486403099393105141824),(785,111225787599531549271654441),(786,13208364209916567142441),(790,20871848040),(823,12101532530700077006889),(824,508963387641176105),(826,1585329197751656521),(832,140754200363223),(847,6198813155830516449320),(851,1157557610485874752),(853,1373656164356964396),(862,1751936540138848260),(863,20804059167),(864,1769950938648330244),(865,7382769758),(866,4990064567963310287404148496597126),(867,1751958533056086060),(868,1823994134176776196),(869,1842008532686258180),(870,99516138307731),(871,8560262142083443753095),(872,468430991934406694),(873,27716272150),(874,3547445),(875,4362469398),(876,1769972931565568044),(877,111225344864159682557190192),(879,3547409),(880,3252501),(881,62870636594536924620849285),(882,71335183677961894102401192),(885,1337629569448730662),(887,3514649),(888,3547417),(889,3416349),(890,3547421),(891,1031443075413737619),(892,3547423),(897,3350823),(899,257509664014224383754369138696),(900,2548009),(901,3481897),(903,3547433),(904,14352044320389790793794),(905,14499618272979467206722),(906,1783483730447679532),(907,14942340130748496445506),(908,1819512527466643500),(909,1842030525603495980),(910,3252549),(915,53332153016361),(918,3837359660480806289416),(919,12101532540045925842961),(921,3449143),(924,3547447),(925,1062975420302393508),(926,616563963369094323334083297414),(932,3547457),(933,3252551),(935,80273342496875),(936,53332152991809),(937,138553767559240),(938,756685010740740136),(941,4169428079253632974865),(942,3481929),(943,131957435981998),(945,1026900988382969956),(946,900800198816596040),(947,14610298737421724516418),(948,864771401797632064),(949,1134987379439861884),(950,1080944183911415920),(951,712735),(952,3449175),(953,76473745681695617137934504),(954,65894242622850079749456006),(955,23690223703),(956,963850593599782998),(960,3579091736498750930966),(961,1035908187637710950),(963,19931865126),(964,3449191),(965,9076870068535266418886),(966,3481959),(969,279805884528897655135197798408),(972,1008886589873487968),(973,13577884560991651110985),(977,3481969),(978,810728206269186100),(981,657604719426961424),(983,20805312534),(984,8855301925678172479529),(988,4169450589554852831249),(989,1134992872366907445),(990,3121473),(991,3837283095438648590344),(992,508965588745044016),(993,1026930677478531177),(1000,9187491976835109216406),(1001,9224493560170953719986),(1005,1153058410315260105),(1006,1117012568181407864),(1012,8560329690578819547270),(1013,1080943079768596521),(1017,2398355979150169391121),(1022,71939277553794800009076881),(1023,463918595274424342),(1030,11363487112520337170452),(1034,8560320698774741164228),(1039,206716307120201),(1040,711649014467035166),(1047,10920940888539839766533),(1051,75264118746180302954217619),(1053,7932915186250788618268),(1055,66528037576777),(1057,1013429776953188487),(1058,25703202838),(1060,111225344864159681416273961),(1061,623994625845537117522585813128),(1063,1026939475719528595),(1065,9335174030110903541977),(1067,9150490359409638965264),(1069,9445854497301805670601),(1071,74960817064825511073480744),(1073,11363487112520941248532),(1074,9076770979995400183955),(1076,1823994134915096582),(1078,1139533857469931541),(1083,72846082639502610793832584),(1090,25636356155),(1096,74357461319993474833260710),(1103,4169428067158266970160),(1107,1080990362527146057),(1108,1080990366486618164),(1115,6287809440369762416709180925820934),(1119,6490650879657268016648745269075997),(1120,8855464075059792781364),(1122,810733703222796349),(1124,16913301625),(1125,56631359103049),(1126,15302295673),(1128,8412616116501197168692),(1129,47833118392380),(1130,9335083949869669654692),(1131,18857844758),(1133,125908511432852),(1135,1116972980930379896),(1137,62129319977047),(1143,14610330271413866733609),(1151,9335137994714801275044),(1158,9335183037310225391812),(1164,1085497268072390852),(1169,626467786025566774630070681732),(1174,76471790025011701868167220),(1176,633901471333153050184327233708),(1178,851279847053607069),(1182,175926223011871),(1183,262463238002875734110222065670),(1184,1860048775423991895),(1185,2892057),(1186,18858385495),(1187,25636298783),(1188,6510272520),(1189,3383639),(1190,900782054793936963),(1191,1108009218291196102),(1192,3383607),(1193,9076798002144061571143),(1194,18858098710),(1195,4160929812),(1196,1139542654636695573),(1197,3416445),(1198,20805115991),(1199,20804132905),(1200,1071984270166614182),(1201,18791194644),(1202,210014305050686),(1203,18858303558),(1204,51682885140499),(1205,74357830281905344760897734),(1206,423386198627762193),(1207,139102046814260),(1208,8302039248048467902494),(1209,9445602263833278414911),(1210,72845455256526777146785932),(1211,3383679),(1212,6936791021115222950025),(1213,6510272574),(1214,1108009218291196054),(1215,972892981723037829),(1216,972892981723308165),(1217,8744567407048492089396),(1218,1157564209166024768),(1219,1157562001754161216),(1220,9297884160865784561694),(1221,977380083239551028),(1222,977386680309317696),(1223,508963939410231334),(1224,9150310206077084893214),(1225,31434469665959508711882760),(1226,138553766936629),(1227,125358687887446),(1228,210562987049040),(1229,27716730942),(1230,21542715454),(1231,76473007514629114463854665),(1232,8560320693276646097032),(1233,9335137996365948010692),(1234,1035937876733272169),(1235,34156213174254879589802025),(1236,74357498236005668642955430),(1237,3514721),(1238,436893148682616880),(1239,8523368657784919367830),(1240,10920940922624901677063),(1241,170975534678024),(1242,609131789255712101700819615806),(1243,8191327264457543114887),(1244,25636356161),(1245,20856405592772658254225414),(1246,8486529217774857560160),(1247,139099495989288),(1248,508963387104280624),(1249,25637412929),(1250,170431214854166),(1251,154487894032464),(1252,436900846270316552),(1253,42706561148377528690640958639406915740),(1254,1153060608666992819),(1255,125357748330568),(1256,262470492037476332793191841836),(1257,53330676514847),(1258,14130714927699797540944),(1259,436896997979619336),(1260,1720437186975481918),(1261,963862685744357416),(1262,28186255408),(1263,9187519004480523280552),(1264,3416373),(1265,74356907868128918866485383),(1266,495447640419844144),(1267,6653437518339196800118881595760708),(1268,23690420328),(1269,3383655),(1270,210022760693822),(1271,139101106602048),(1272,7674732831760427630725),(1273,58492522465415955934092620724578033693),(1274,1108009767241474203),(1275,1441187618913329169),(1276,508963389050642505),(1277,292768064666386454),(1278,21475369020),(1279,125357747929141),(1280,22952026199),(1281,125355600879656),(1282,9076770979996204851223),(1283,91817610059805),(1284,153937466794013),(1285,4362469414),(1286,20804280358),(1287,170428396429350),(1288,27716493350),(1289,4362567718),(1290,8560262142083443769477),(1291,463924093771915286),(1292,1044961022799585444),(1293,9076816018191502762162),(1294,188022998622278),(1295,8560320698774472663204),(1296,1044961022799618212),(1297,6510272550),(1298,210013633912911),(1299,3449161),(1300,1612345848115896367),(1301,4169432588350818664456),(1302,31435650401713008532832264),(1303,508963389050437673),(1304,56631359103041),(1305,76171182117838041390874820),(1306,3449129),(1307,13614165527149926465544),(1308,9335097462319832735945),(1309,9335160511064610136211),(1310,23690199102),(1311,53331683164191),(1312,67102467322050530428240014),(1313,170980367065110),(1314,3514711),(1315,1842008535035191302),(1316,153937466523656),(1317,5132058759699407531524040141357188),(1318,6509871135),(1319,1585329197751713865),(1320,194068164886588),(1321,436900845264027708),(1322,193521630584905),(1323,633901471333153050184327495884),(1324,23019135070),(1325,3837386673830555361288),(1326,70125667467947571225600133),(1327,136904097587335),(1328,11879637126),(1329,118761685811348),(1330,56631157596207),(1331,9445818464106941358256),(1332,1044961022799282309),(1333,35736678293512),(1334,19931496456),(1335,188022595969046),(1336,13355458647),(1337,3514697),(1338,1026940575633997924),(1339,68723839123485),(1340,10920940906132697063462),(1341,125357210992693),(1342,1585329197751713809),(1343,193520556679241),(1344,1787965337157812228),(1345,53332622344200),(1346,633901773896662832675353378978),(1347,12987016795678822875185),(1348,99515802632220),(1349,175929444278313),(1350,227064117338215),(1351,153934379532305),(1352,117658348167263),(1353,9076816018191838306482),(1354,65894390187793823386845316),(1355,896315842521899142),(1356,981897982156111924),(1357,10920981438529343397926),(1358,12101573072442572193833),(1359,25636487233),(1360,1080989268317118505),(1361,68916815471342982381764756),(1362,72846340956972236735357093),(1363,34156213156237184156172336),(1364,1135026966690889852),(1365,13023869734385554604100),(1366,210014305050718),(1367,900812295524917382),(1368,3137895),(1369,508960089105924104),(1370,22078980104),(1371,9298172442926567202940),(1372,12684107814),(1373,154485746286640),(1374,92368641007625),(1375,18858385488),(1376,53331682820104),(1377,1117010363385913439),(1378,9335097462319832473769),(1379,1396172513494769695),(1380,1121523316177813670),(1381,1035947774888738918),(1382,74357239914028594649227462),(1383,34087410778120),(1384,7969961827575354613895),(1385,1085493419445690537),(1386,19931512840),(1387,193529012559952),(1388,1040457421158686884),(1389,23624147041),(1390,18790817799),(1391,3449113),(1392,981897982156013608),(1393,109960826789897),(1394,1116972980930379877),(1395,508963389251969097),(1396,33551491928950896100589612),(1397,99136086640987943144554504),(1398,12064648055249806393410),(1399,95668787273862),(1400,74357719601440902301991080),(1401,122414069741461539915972614),(1402,125354929201182),(1403,111225640025578960065265737),(1404,1612350795918647366),(1405,13577312604388730921008),(1406,4169432591650762768422),(1407,59243416400319521383055493),(1408,77380144799411771631329440),(1409,77379554463065167451390111),(1410,77380144799408473029337248),(1411,9076870067985173766183),(1412,3837138962656239206408),(1413,1117018061712441476),(1414,9445872513900143747260),(1415,14905446628856040955950),(1416,9076843046387410083975),(1417,8781690634858913120422),(1418,1067447680156934276),(1419,8892371100950437871782),(1420,8449545644995675234440),(1421,1080989266169765993),(1422,1153060609405583548),(1423,70126220906302428157116551),(1424,237502095745086),(1425,6198808639032118452264),(1426,9335137994714465509540),(1427,9298239956233342033961),(1428,9298194926832661831741),(1429,9298059818841827450941),(1430,1080973869852729385),(1431,1130533264211607716),(1432,218257487486980),(1433,1612349146718330921),(1434,194071386447966),(1435,210013231210558),(1436,123314603042287727034376258),(1437,125359358943328),(1438,111225344864159682825683021),(1439,1040455223477985487),(1440,136354743689336),(1441,1031448572972048548),(1442,13209454081026391023695),(1443,23623114783),(1444,1441214007528095785),(1445,122113314206249757130080309),(1446,136354744500320),(1447,3023129),(1448,138553498476640),(1449,7932901679850289528979),(1450,23689609224),(1451,508963389252026448),(1452,175930249584699),(1453,28790497360),(1454,123323420617485105863802946),(1455,70125667467947571359654023),(1456,139102582915100),(1457,20804255763),(1458,4169459613798484279344),(1459,9150553421901131186296),(1460,23623114843),(1461,8412688190593211465860),(1462,18790735880),(1463,35738154827798),(1464,1612345848116068393),(1465,210014103674911),(1466,999917878961578119),(1467,421988520862419844761249509009699101704214),(1468,125358687854678),(1469,65289669037080275546341511),(1470,139104864895004),(1471,106394548897067363580035169),(1472,1139547611097522392),(1473,9150589481488032718968),(1474,28991823952),(1475,9335169516614597206136),(1476,981897982156210240),(1477,193521630584909),(1478,6287809451552621418570427530362884),(1479,869283249304879120),(1480,20804255775),(1481,2539551),(1482,127008492937417),(1483,25635987503),(1484,495449291633590334),(1485,309519165997544756919495245870),(1486,277330607695589446404865884176),(1487,20804231206),(1488,262472003526792244406432153644),(1489,1108007568553877654),(1490,153937466613768),(1491,74357498236005667501834374),(1492,9335174030110970544343),(1493,170427591024662),(1494,139103656788064),(1495,7674638256168252850309),(1496,869298644079050780),(1497,66527432966152),(1498,25300221960),(1499,19949194611138482535448580),(1500,6936846556150277352341345514569732),(1501,18858303550),(1502,66527432982536),(1503,252559716987521837668862312452),(1504,106114214813748),(1505,8486403092796035375156),(1506,70125593482758460514418760),(1507,9298059812248247607377),(1508,108312969494662),(1509,9482761497890326970464),(1510,9150670547930928717944),(1511,1040457421158785193),(1512,138549739823144),(1513,210014103674967),(1514,153934379515921),(1515,9297974246605583335548),(1516,66527432982548),(1517,31433842382078812067364872),(1518,3837138962656104972296),(1519,210560839303228),(1520,8892402627796626940069),(1521,210013231112254),(1522,1008926177124515936),(1523,72845418376549429549342860),(1524,1134987379439861861),(1525,1085487370991116421),(1526,111225344864155832655675433),(1527,981902380337037398),(1528,277332120402588641210264829996),(1529,15436906723),(1530,238052656554043),(1531,14610298741271156064322),(1532,6510329921),(1533,9150287690829337731133),(1534,2550390792),(1535,14906410421716555104297),(1536,51681409089596),(1537,111225344837137533896097839),(1538,53174799185892145231849694438059327494),(1539,16644571177),(1540,614083549412826601206813065336),(1541,27716468758),(1542,7969939308477706453125),(1543,62126769381398),(1544,905331838540906661),(1545,3837283095438514372616),(1546,31435650307130815865298952),(1547,10920940922624901677064),(1548,74357498236005668642668679),(1549,5050929130352703849243490825650342),(1550,139104865599608),(1551,8560329705974398263431),(1552,77380144655278989489987729),(1553,175926223011888),(1554,119687567288493311217205314),(1555,6510329918),(1556,12101951378659562012680),(1557,72846340893919642727358599),(1558,13503521126143398363185),(1559,1585320401457192977),(1560,945861454095721036509874995252),(1561,70126220906302428560302276),(1562,20804280342),(1563,27716493334),(1564,18858123286),(1565,972892981387763859),(1566,1400679964164792361),(1567,14942340134597927993410),(1568,495453140527923222),(1569,31435871632027606571098120),(1570,508963939410255913),(1571,74357830281905344559308966),(1572,1085494517682479270),(1573,77380144830940816776732848),(1574,9150598490336890331256),(1575,544997683829129289),(1576,1080973873006977129),(1577,9335137994716479037636),(1578,77380144848943670346776751),(1579,11807303351597028188180),(1580,8892375604550803300525),(1581,1139503075641204841),(1582,1085497268072390820),(1583,609138438938087850119192182918),(1584,1121526065091354820),(1585,7464543298107294035887320063410245),(1586,1108004270018969750),(1587,815243901531111464),(1588,53332152950806),(1589,1121527164602982497),(1590,6510272577),(1591,1261055729318830100),(1592,9335137994716478775460),(1593,188573828309086),(1594,24092983358),(1595,53332421566486),(1596,9187564039927510933664),(1597,9076870068535266394247),(1598,22951944262),(1599,60479649800257),(1600,9224480049372071608498),(1601,74357461301979076927676551),(1602,202864257908784),(1603,4169401061504159391764),(1604,188022998622275),(1605,227056735281214),(1606,76171218578922891765350472),(1607,756683909819277361),(1608,1153058409375523017),(1609,18791194632),(1610,9335097462319832539309),(1611,74962182511230070920511590),(1612,4990042280206309504225031536951430),(1613,1720437186975506519),(1614,1121523316177100897),(1615,74357129229057803783684231),(1616,20804460609),(1617,70125667467947571225632933),(1618,4169432575156477394961),(1619,10921017483819036778504),(1620,1085493418036633764),(1621,9335137995816191828137),(1622,15089914069593136472110),(1623,9076883578784056991945),(1624,27716673574),(1625,4990069519723467428909853051265186),(1626,5050909320894186727920939218616524),(1627,1261048029314711559),(1629,13909313446075121041416),(1630,436896997308899350),(1631,574473699433001609407595872390),(1634,1112516666678870180),(1635,1860043276791914518),(1636,8523368657784919343254),(1637,31434764827383183998001190),(1638,1855545175393943625),(1639,2535563670948496279326200072478766),(1640,1121528813937500375),(1641,495453140528119846),(1642,423386198426435604),(1643,20805115926),(1644,1031443076018151572),(1645,70126220906306276448305288),(1646,25300754502),(1647,29058670614),(1648,193521630584849),(1649,1139547611433074913),(1650,8560226109437797523465),(1651,9150661540731674001528),(1652,77379554490087314904318097),(1653,1153058409375654104),(1654,14093821435703147896863),(1655,1153058409308422345),(1656,9335137996365948010660),(1657,153936527015953),(1658,99135754568056224639754248),(1659,1153058409979633880),(1660,1153058409308528856),(1661,75264487748623468070289505),(1662,72241841050086833722220694),(1663,99135754568056224505733137),(1664,1121528814003601508),(1665,1121523316176773159),(1666,1153058409308496073),(1667,1387212592636002324),(1668,125354795540508),(1669,9335174030108284944436),(1670,8560320698774204096645),(1671,1026900988382969977),(1672,74357498236005667501695111),(1673,70124376051729629281689736),(1676,8855247895680609230900),(1677,8855473075661977755750),(1678,237502095745118),(1679,74357793388417197140197542),(1681,981897982156275784),(1682,633901773564567400001813487778),(1683,77380144848956864553672879),(1684,810742502202318983),(1685,62569327476838052316414088),(1686,111225344837133135849709616),(1687,1080990361453142057),(1688,77380144830928721678827695),(1691,9335137994716478873769),(1692,153936526999569),(1693,4169459613244970024982),(1694,508963385493471254),(1695,62129319518230),(1696,5839003668),(1697,18857902102),(1698,56629211398185),(1699,84633367599133480162197526),(1700,609139043696172602356328153254),(1701,1896242498112765959),(1702,15089945617330784911409),(1704,8486511172590022500448),(1705,1080956277666685031),(1707,1035953272043544681),(1708,124809201172684),(1709,8855473082259047522356),(1710,1080990367828877417),(1711,136354743648309),(1713,125359358738485),(1714,139103522521141),(1715,139101106339868),(1716,16979329052),(1717,125355600289832),(1718,131956697071669),(1720,139103522553952),(1721,139100301295668),(1722,1139547611097522405),(1723,53332152582152),(1724,12101960436988187844616),(1725,139102046715944),(1726,140754200355017),(1727,23689609236),(1728,436896997979709460),(1729,139104864895072),(1730,66525352763412),(1731,1080956279209861169),(1733,42041338539532261265604426541458178193),(1734,67103020796430335752716433),(1735,127008962584740),(1736,1139536614974398628),(1739,53332152598548),(1740,6510272532),(1742,1044962122512277637),(1743,14905446628856040898589),(1744,6641535013599545688116),(1745,27716673601),(1746,125908712800453),(1747,864777996249784384),(1748,8781695141198728511496),(1749,62870046294216368882516103),(1750,153937466695697),(1751,51682885574663),(1752,1747451636101980164),(1753,25300574230),(1754,1117002668415320073),(1755,47832916738056),(1756,126459138850869),(1757,5192923331459230677564811543740584),(1758,436896997510029332),(1760,125355600846888),(1761,68009715161149553970987158),(1762,139103254986848),(1763,468430991934406697),(1764,468430991934431273),(1765,810733704968315012),(1766,767554864211920813935112323094),(1767,65894242622850078675615876),(1768,1080990367828746281),(1769,1080990367829262441),(1770,77380144799408472492081311),(1771,56630687899689),(1772,71939277558301698171330695),(1774,14906410421716554948637)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2665516 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeba65cc0791159 0x1bc4539811d085e 0x234a217c7b70f6a 0x93419448d3862e) (w 0x63c0c886568653 0x330e03c88509983 0x125268ac66311f1 0x155c5f94d178706)) (q (w 0x18f22abc4950cae 0x129c68b4bf3883a 0x19442b64d178a06 0x104c00a83989a43) (w 0x33a62818ce89a67 0x44269ac65d0f49 0x17f434e4d4f8012 0x16dc2a14d5589ea))) (q (q (w 0x7c08c4d6186be 0xdec3684d6f823a 0xc5c166437b838a 0xb9416c8ba09b13) (w 0x2d8c6b786ca9743 0x1cfc3a1895115be 0x14ac2cd85629b27 0x8cc1534d958cca)) (q (w 0xd2c1a684949b37 0x376e3568cf69b7f 0x1d526efc6630ec5 0x1db43b587831956) (w 0x19643d2857f0b2e 0x32ae32e866d103e 0x7626f0c6590ed5 0x1e542f241d9887a)))) (q (q (q (w 0x10d459e45e58e36 0x2cf616f89d28f2b 0x1b9a6f1c59b0a7d 0x331e0718119198e) (w 0x22546f2c09510f5 0x6340c885689bcf 0x37ae03c88949bd3 0x2ef21a2c5ad0689)) (q (w 0x1d5462d8bbd80ee 0x132626483e498b7 0x2c4e0c8818d1625 0x1e926f6c65f0ec5) (w 0x33ec5644def8cc6 0x1d5267dc203031a 0x166c60d4df184ce 0x37ce2f38c5c9837))) (q (q (w 0x21ba264c4d90991 0xe2458944d98cb2 0x6440c5853c9627 0x101c1b983a69beb) (w 0x11ae23583e4880f 0x6440c585e70a81 0x62c2d78a189bef 0x139c4a94df98322)) (q (w 0x37ee209839892a7 0xa441ee84bf0289 0x37fe32f886e9bfb 0x2882700c56f0a99) (w 0x2952510c1910316 0xc5c4b287c91356 0x321664286da9c07 0x288629e8a210be5))))) (q (q (q (q (w 0x99c54e83ab0669 0xe3c2358a4a8757 0x4c00680170ada 0x3212235c191031a) (w 0x380c3c14a4b9be2 0x37c60098017001a 0x16a41b783ab0ea9 0x3400b85650ada)) (q (w 0xeae0c8818d0026 0x5c2b785a91495 0x37a2525c013001a 0xeac2fb8a4b0ebe) (w 0x13c43bc86671be2 0x4c00680170c2e 0x292e41f886b0406 0xeae33289ed0755))) (q (q (w 0x25dc1d589d90f05 0x5c525851b0ef6 0x21ac21c8013001a 0x1e0a1d5c317107e) (w 0xdc424249ed95ce 0x37c615b88389497 0x6440c581fd1441 0x288632c88de83fb)) (q (w 0x20f2355c6ab04d9 0x21ac1d588410566 0x174c3c14e03989e 0x2a741b78ac91c0b) (w 0x634009800d002e 0x1dec3be8a271be2 0xeac42084390a26 0x5c6ef8c4f10d6)))) (q (q (q (w 0x37c67018013001a 0x1194333814f1981 0x3400b84f10ef2 0x28846f882090026) (w 0x21bc009800d002e 0x20f454482a09c07 0x33041ee82909c0f 0x11941048667028a)) (q (w 0x167c07b8c5a9c13 0x11ac3af8de9093e 0x185c67d866911be 0x62c6c884e70406) (w 0x1de42328e030322 0x5c0068df109e2 0x19745e04c5b8026 0x17546fa85c51783))) (q (q (w 0x19b43d987a315ee 0x10e41ce86170cd6 0x17e42bd83ab1082 0x3400b8c5b0f06) (w 0xbfc54e4cfb8026 0x16d41b787551c02 0x12943528681092a 0x17e467d886b0cce)) (q (w 0x1de42328c5b0f06 0x4c006801709e2 0x37c427383ab1082 0xadc2e04c5b9c06) (w 0x1de457286a50d02 0x380c62d876309e2 0xe741d588411be2 0x4c00680170c2e)))))) (q (q (q (q (q (w 0xc7418f85d88757 0x343a2e0c69915ee 0x4c00b800d18b6 0x1d7c26e846a98b7) (w 0x316c43584a5092a 0x1de423283ab0cd2 0x5c30b8e0309e2 0x139c1018013001a)) (q (w 0x10845ca43ab9be2 0x139c3614b139626 0x213458987830bf2 0x4c00680170756) (w 0x1ed421f8b5a98b7 0x4443fe866d0f56 0x18442bc8c5b092e 0x185c1c18b130f06))) (q (q (w 0xeac42684a30406 0x5c00680790ef2 0x132c1f247fd8026 0x3446f84dd0ffa) (w 0x15321f2c013002e 0x13621bec54f06fa 0x3400b88df07ca 0x16cc0fe43e58026)) (q (w 0x1ff615a88388a9b 0x2164589c5b31431 0xeac42681910316 0x2c4a5adc66307ca) (w 0x2134589c1910316 0x1ff21d5c3e50756 0xf8c3aa47fd812a 0x4c00b800d056a)))) (q (q (q (w 0x20f41d587fd07ca 0x21021d5c3e516b6 0x2d6c41e83ab0566 0x99c5ee43ab87ca) (w 0xf9635c8cea87c7 0x343b182b31bdd 0xa423fec013002e 0x33041048e0909fe)) (q (w 0x134c148c66708ca 0xadc3aa8dc90ef2 0x12bc67c87830af6 0x1d941d588550d62) (w 0x4c00687fd1626 0x5ec58147fd802e 0x28be1908a2e9627 0x347a5adc6651835))) (q (q (w 0x80c0c8818d0c2e 0x135c2354bdd8cca 0x19942ac865f10de 0x2d6c3b18bdd0b4e) (w 0x64410183ab10aa 0x3400b8617031a 0x140c4a7446b8026 0x19942b682030c26)) (q (w 0x1fd226bc18d0322 0xc54173881702ea 0x135a4a7c335066e 0xeac42a861708d6) (w 0x21543518dfe88d7 0x13243fa44d78756 0x253c40b8c0519fa 0x29e408381b70376))))) (q (q (q (q (w 0x1c3c03b8113174a 0x1ea43b287490de2 0x162413386231a0a 0x214443088470eaa) (w 0x1d8c26b85f708d6 0x80c1d5885516b6 0x1da430b818d0322 0x4c00680170ffa)) (q (w 0x13242d48d488993 0x6340c882030cca 0x1cf418044c98c2e 0x2d6c264886f048a) (w 0x6440c680130c2e 0x21441d588550406 0xc046ff420388d6 0x166c2d385a90ec6))) (q (q (w 0x11ac42882030aca 0x5c0c8818d0cca 0x381a0c6c013001a 0x63c16982e105ce) (w 0x269a0c8c18b0026 0xc6420884f91736 0x227c1ba89f90622 0x64414888510bf2)) (q (w 0x15bc2da875504ce 0x21642a681fd0eca 0x211c30b886f1bfe 0x1ff43b483ab10aa) (w 0x3400b818d0f06 0xeac42a84d30026 0xeac2698854831b 0x4c0c68a208323)))) (q (q (q (w 0x644437800d002e 0x64603b8764831b 0x1e0a022c0450235 0x17e40fec1b50ada) (w 0x3dc34c82ad0bee 0xd341a5834f093e 0x19a43c14203831a 0x1f2a208c9650757)) (q (w 0x21c1e5446b99be 0x22440f583ca8993 0x1e0c53a84a31432 0x15e42c28d230eaa) (w 0x19b440f856f0b26 0xd2c1a483e1069e 0x7ae0c683d507b6 0x36fa26bc2e10599))) (q (q (w 0x129424d44f9894a 0x27642fb81fc8a9b 0xd2c1a789e51422 0xcd439f8977031a) (w 0x64408e41fd862e 0x127c6df80f70956 0x1d0c56f81fd09ce 0xd341a58267066a)) (q (w 0x64618b8667031a 0x13e22c4c7330551 0x199c0c6862389ce 0x1e0c2d485628e67) (w 0xd3c34e89d90bee 0x162239ec18d0696 0x293c5f247f581ee 0x199c3fa849b0952))))))) (q (q (q (q (q (q (w 0x12ac2df84c88feb 0x1f244d587f51a46 0x9ac3d5873d0f8a 0x6443aa873303fa) (w 0xd241f08667062e 0xd341ea83db0696 0x7ac46f4191831a 0x15e433641eb8322)) (q (w 0x237c0f586690f06 0x2a1c5f241918322 0x7ae27385050d3a 0x20840f58411093d) (w 0xcd415480f701fe 0x1d2439c89771356 0x6443db87ad0f6a 0xf6c1a583e1062e))) (q (q (w 0x6460c6834d07aa 0x37820f5c4a117c9 0x21144ec41fd89a6 0x754670826c8823) (w 0x14ec36c85c50e42 0x188453a85d5042a 0x1d9421c86db0b82 0xd0c3a7834f0c2e)) (q (w 0xf541ed834907c2 0x1eb44bb85f9031a 0x1ecc3d187b51356 0x237c3c185790cda) (w 0x128c136c4f509d6 0x644334831d063e 0xf841ed81eb0cce 0x2f920f5c18d07aa)))) (q (q (q (w 0xe7413681fd83fa 0xf541f083db0322 0x199c46f831f063a 0x1762136c18d0cd2) (w 0x1d8c3108af90812 0xf2c1e385b70852 0x6341a583490686 0x11ea204c5f90af2)) (q (w 0x1024032811b01b6 0x1d5437889eb0f46 0xdfc3db87ad0f66 0x6341a683490cda) (w 0xd2c24b80f70af2 0x7f2204c4e7031a 0x9b4691840909d6 0xf541f083db03d6))) (q (q (w 0x237c18f831d031a 0x7ae33487830cce 0x1eb40f586691c09 0x19a43c185790cda) (w 0x32aa0f5c66711be 0x7f646f8765176a 0x78c12f8029033d 0xa8c08180f91536)) (q (w 0xd0c3a7831d03fa 0x1edc38787390a5e 0x1ed4539807715d6 0x67e46f87651956) (w 0x361406d84a108f5 0x237c3aa819f17ca 0x16742cd859f0eca 0xf6c1a683490ade))))) (q (q (q (q (w 0x67e0c683d507c2 0x15a42b1824b0c25 0x9b6252847a83fb 0xd2c0fe819f1bbd) (w 0x6341ed834f03d6 0xacc58542a38c2e 0x7f40cf82a30f4a 0x7ac30b834f0696)) (q (w 0xf6c1ea81911712 0x2e220cfc18d07c2 0xf541ed81910562 0x2e22151c18d07c2) (w 0xf541ed81910566 0x127a204c18d07c2 0x19b407b87ad151a 0xd2c20488df06fe))) (q (q (w 0x15f40c681eb069a 0x67c3c182a30eaa 0xdfe3a5837c8547 0x2e22151c2a31a69) (w 0xa8c3ee8191056e 0x6341ea83e107b6 0x102639c8d1c8323 0x132615580f70a99)) (q (w 0x132427c84e70811 0xd2c0c88755037a 0x67c3c181eb069a 0xf841ed82a30fba) (w 0x1a6a0c8c18d07aa 0x126c07b819f908a 0x199c0c8834d0696 0x199c31184a5031a)))) (q (q (q (w 0x15bc31641eb831a 0x1e0c33485630406 0x1a6427385f70bf2 0x6441a5834f0d36) (w 0x6460c681eb11be 0x15bc2bc81fd0f05 0xf6c1a5834f0c2e 0x237c2bc83ab031a)) (q (w 0x25dc0c8420383d6 0x7ac46f866d0f5a 0x169c5d341918406 0x80e2d98a3283d7) (w 0x134c151c6610ed5 0x132603c8de08757 0x37b20f5c66503d5 0x1a0c32c87dd0406))) (q (q (w 0xf541ed83e11a46 0x185c1a7818d0692 0x36c6cc8be489f3 0x1f74258847b09a6) (w 0xd2427c876b00f2 0x348c0c88bef069a 0x6341ea83db07c2 0x29d45e7875489f3)) (q (w 0x15ec2c385950f06 0xf541ed834907c2 0x1d522a6c4f9031a 0x166c6f645c19b92) (w 0x17043c18665174e 0xd2c1a784d30ed6 0x2fbc27c82b50a9a 0xf841ea83db0322)))))) (q (q (q (q (q (w 0xc045f4454d831a 0xd3c5d3859b0ec6 0x13e415a839d0696 0xf541ed819117de) (w 0x27b4332818d07c2 0x6445f7854d17ca 0x6341f083d507b6 0xeac3d2454d89f2)) (q (w 0x166c6ef43ab8a9a 0x2b9c3c1866503fa 0x1e941a5834f0c2e 0x2f940c88bef0a9a) (w 0xf841ea83db0756 0x2fba1d5c4f9031a 0xf541ed81910992 0xeac46f818d07c2))) (q (q (w 0x4744dd811e8323 0x1d243788c048757 0x153640a8a3289f3 0x256c34245c1878a) (w 0x1ef45a445d98e82 0x11ea311c2e70d0a 0xc0a29bc1310a6e 0x79a181c0f915e6)) (q (w 0xe3c4b5462d95aa 0x87411481868d37 0xd7c22b418783f6 0x30420c80b6843b) (w 0x17a429d441982fa 0x87466c46db8b5a 0x1c8628481a6843b 0x1cce13385951909)))) (q (q (q (w 0x13be277842b0f01 0x1a40e28d430239 0x1cf6232826c838b 0x119401e803904d9) (w 0x12dc20d8da484db 0x19a423281970936 0x158c21084948f03 0x1dc60b47ab8cd2)) (q (w 0x1a4024811c8f7b 0x139c03b842e8feb 0x20566888ba68ffb 0x205e26f84cd001d) (w 0x2086334838f1599 0x30605d815f0181 0xe841cf8ad7085d 0x30ea0afc7b51356))) (q (q (w 0x1f41e4439f88d2 0xd621d0c45b071a 0x13fc0d343e987d2 0x21562958de2908f) (w 0xf3a430c5091b49 0x194429f49a78c66 0x12c41af85b319b2 0x16b43508dba9377)) (q (w 0x12ac2dc8ba893db 0x284632c88a293f3 0x293e1e983dd09c9 0x19b2046c5b30119) (w 0x43440d4a758b0a 0xe2415d889494f3 0x13dc53c8188950f 0x1e9418b8b9909ce))))) (q (q (q (q (w 0x17dc4468895183e 0x14ac6ce82b70576 0x21c4451889b18d6 0x16542c8857b1132) (w 0x161e2b784390b0e 0x29e654a8383001d 0x22443d28a3b0165 0xd8c60f8669158a)) (q (w 0x230468c8d5b0a56 0xfc454c48918ade 0x2792460c4b7082a 0x159c13585f7062e) (w 0x223404381ef0fae 0x14e2043c389056e 0x226251dc51b1286 0x131454c4a8d8cbe))) (q (q (w 0x11542248a98952b 0x2b3663a856a88ab 0x2b5e0f281bd1135 0x2b362fc83171599) (w 0x21c407f83b51135 0x1a9433c82b70b4e 0x27e445084ab0cce 0xc5c63a43b5914a)) (q (w 0xdfe1bf87149617 0x1f6a5d2c4d31149 0x17d44b74bb58d42 0x11941da881b17bb) (w 0x262c44988a50cce 0x102415543b58cd6 0x288c44b4409837a 0x35f444d81bd098e)))) (q (q (q (w 0x229443888930d4a 0x131e15c83b5112a 0x2254263876f1035 0x2e42263c2b9076a) (w 0xc5c5b987cb0e72 0x199c5ee4a238bf2 0x23041e64b9188ca 0x226c5438b95010e)) (q (w 0x13dc4fc88a11446 0x19ac4c58b911036 0x22943338ce3112e 0x223444984c70b7e) (w 0x28c44464087876a 0x225415d889b056e 0x225c26388a5010e 0xed64658087974a))) (q (q (w 0x22941da82bb1135 0x131e2dd8ba8876b 0x96c03484f90f09 0x1b5c3df8a550ff2) (w 0x125407b836f09c2 0x223c5cc84e70312 0x129433388a5113a 0x10e41da889508ca)) (q (w 0x151445484f9810e 0x21c26388a10af6 0x225425282b7111a 0x223418b88a5076a) (w 0x13dc61344c7856e 0x18565f386148daf 0x219402e850b0221 0xe3c16784950ace)))))))) (q (q (q (q (q (q (q (w 0x199c452873d12de 0x27ca511c465094a 0x1d244bb877f166e 0xe9c3b087590eba) (w 0x288c1a889b506de 0xc5c27c85f70bfa 0x223c25284650b0e 0x22342d48667113a)) (q (w 0x2294263889b056e 0x21c21c83b5112a 0x229427088a10ff2 0x43c0868dbe89f3) (w 0x1a843404197832e 0x131c44d85a909f2 0x131e1da8895114a 0x125407b836f0f7d))) (q (q (w 0x119425286670312 0x28ec5028a2c89f3 0x165421c84f909ce 0x119404380771142) (w 0x199c2638871094a 0x3d227cc3b5112a 0xe6455185878012 0x199c24d82cf106e)) (q (w 0x2dc21ccc465094a 0x226c5d4856f06de 0x3dc29c86e713d6 0x2e044f684cb0732) (w 0x1294043839d09f2 0xed444a84c710e2 0x1bc43c28b7f114a 0x132c1cc80f70a72)))) (q (q (q (w 0x119427c8b8113da 0x21c1ce88a5094a 0x21c41da88950cce 0x21e45284e1098e) (w 0xe6622384531531 0x21e45280871ae5 0x197c04343b5951a 0x19e42da82b888a7)) (q (w 0x2262263c667076a 0x21c32f86790b5a 0x33e456b44f98cce 0x197c3d488990e1e) (w 0x11523acc0870c4e 0x1f5c0bf8529098a 0x1dc358875904d2 0x5fc3eb47598b2a))) (q (q (w 0x1ea6214843d0a52 0x22a441bccf91519 0xadc43880870eb2 0x1d6645086b10f52) (w 0x141457e83211035 0x224c0de875909ce 0x1ac4229889910b6 0x15f430b84a90cce)) (q (w 0x2b1a3acc8711136 0x13e445047a9987a 0x12a435882b70eb2 0x13f452186be89f3) (w 0xd7436d4759820e 0x206c0bd8c7912e2 0x1ac442d86450eb2 0x22844548d3a8eb3))))) (q (q (q (q (w 0x224c0de81070eb2 0x225444d88711bae 0x21c54682b709f2 0x1d6632c88a489f3) (w 0x25c632f8c311131 0x19d44dac77b12ee 0xbfc2a94675810e 0x21a17fc583153a)) (q (w 0x10fc4e34553936a 0x2afc29c49b5951e 0x17dc1de8bd2938f 0x1f5c142845b0c7e) (w 0x228437385b9151e 0x226c0de84091962 0x13c415b887119de 0x25c21dec8a3020e))) (q (q (w 0x13c40438a450f92 0xef435788a10902 0xef6451810709e2 0x13c435786751141) (w 0x375c44d88371146 0x21c404383bd1126 0x19e21dec8a3056e 0x228a33ac6af0b5a)) (q (w 0x15f42a7497188a6 0x155444d88a9037a 0x1f1421c87891126 0x22842a98c310a26) (w 0x21c44b888990cea 0xef444a8667056e 0xdbc31245539146 0x22641b5885493db)))) (q (q (q (w 0x139c0cb826d08a6 0x20f433384f71036 0x228c1de88950aa6 0x310407b8188832f) (w 0x19d445088a90afa 0x226c0de89711132 0x199c2a984e7032e 0xadc43883bd112a)) (q (w 0x10e44e341979146 0xef615b88a284db 0x65c25287271129 0xef61de88711146) (w 0x262a094c1291531 0x18a20cbc197077a 0x29821dec59504be 0x114e2b1856500c2))) (q (q (w 0x1ac404384af106d 0x228c0cb889709f2 0x13e66f58758832f 0x154e13b82f31a49) (w 0x2a62314c4d11529 0x208431446b189a2 0x126425f86568c53 0x195a067c0cb019e)) (q (w 0x11ec25d878101a6 0x14ac3348465019e 0x34e334869a819f 0x369425dc5e91231) (w 0x33c0698a990d37 0x228460f8d9d0f4a 0x165c2c8852b10e2 0x15bc41e88931786)))))) (q (q (q (q (q (w 0xe2446083c48e4f 0x35fc28e4781972a 0x25c64b787589133 0xd7c3c08d5b019a) (w 0x1c9e466856f0e4e 0x11d43c0c92d0eb1 0x16442bf858b125b 0x1c9e39384a31126)) (q (w 0x33a314c4650c51 0x814113498b8016 0x12fc2b686570c26 0x11940fa80d1072a) (w 0x361443844bf8cd2 0x2e5456c86579126 0x11ec25b80db0072 0x262c25f87a506d6))) (q (q (w 0x12fe2958465107a 0x14ec2cf859d0cad 0x369409880db07f6 0x14ac23284bf1532) (w 0x10e451d8870897f 0x139c2cf859d1126 0xe3c07b84950f56 0x18a444b84bf059e)) (q (w 0x2284295866908ca 0x1dc0af8aea897f 0x1ed45398a9d0cd2 0x224c40f846510e2) (w 0x225c45087270946 0x15a20afc4bf0942 0x14ac334848903b6 0x13dc62741db8b3e)))) (q (q (q (w 0x2a4c54c44899142 0x2cc010828f07ce 0x17dc35e85650e9a 0xebc57b806f00d2) (w 0x1ed43d98a730f46 0x10e42978727111e 0x6941b780c31142 0x11d429d85d515b2)) (q (w 0x1194334849f071e 0x76c244881b021a 0x128c44984a1112e 0x12fc60f8d9d0f4a) (w 0x19b40af859f0a56 0x14bc49640218e4e 0x2ce01086170a8a 0x2cc0678da50f01))) (q (q (w 0x34c30b85450a5e 0x166460f8d9d0f4a 0x2ce41e852b0042 0x14bc37286591305) (w 0x842cc86170a56 0x11d44c540c38166 0x30c2f5853b1b4a 0x1664069852b107a)) (q (w 0x14bc3c040c38042 0x1c520afc6170a8a 0x173c3a58211172e 0x17dc1c081e503c6) (w 0x2c5c2b18403036a 0xe5403b83ad0cde 0xd7c3d288930082 0x29cc0af835106d6))))) (q (q (q (q (w 0x1eb43da870f12ee 0x11f444e866d0f6e 0x166429586690a8a 0x8405988710186) (w 0x128431440218e4e 0x125c07b89c48167 0x1ce453983ad06de 0x1c9c33687b70f6a)) (q (w 0x125a061c07706a2 0x17dc54f415f9a66 0x1f5c141844b0c76 0x1ed44bb8a730e5e) (w 0x134c44b866d0f5a 0x16c41af889306a2 0x1a454041a58e4e 0x10bc1c0c06f03b7))) (q (q (w 0x225c448813a8807 0x37ac21484410886 0x2344334878a8913 0x225a25fc56f1786) (w 0x122425f84d30276 0x37ac21484170826 0x226a244c75912de 0x224c135875b106e)) (q (w 0x115422088a10fae 0x14941f88a990732 0x21c0cb888d0a46 0xe6626284891146) (w 0x228c1cc84c71129 0x148c2928489032e 0x8c08f4399912e 0x1252011c06b0162)))) (q (q (q (w 0x2c633384a508ca 0x115621487770a39 0xe6225fc5eb1231 0x1944101439988aa) (w 0x80e2588cd906be 0x362222ac4130161 0x624291c8c501ee 0x65c4468087099a)) (q (w 0xfc446084551532 0xe6444a84891146 0xf7427f81448733 0x13dc18d869c88ab) (w 0x14242858a988913 0x18a608687a48ac7 0x21c45187271bd5 0x1aa42a946578d06))) (q (q (w 0x37ac066896e8aa7 0x19be34180871146 0x1d2e2fb855b1151 0x9d40bb80a10455) (w 0xd7c53c83c48457 0x37ac3adc4a309ba 0x1a0c04388a3107a 0x125a3bbc3990996)) (q (w 0x2cca3c0c4e71b96 0x1e0434b87c50f12 0xd7c27083c7005a 0x21c432b874b11b6) (w 0x1ddc2ce889b0b6e 0x228c6f583830cde 0x25bc1cc8683010e 0x19be27b851a8caf))))))) (q (q (q (q (q (q (w 0x228c6f584a30cad 0x15a232bc683010e 0xe24295859d0496 0x183e30786130cd2) (w 0x23321ebc3d307ad 0x1a0c04388a30cae 0x34e2cc80d28caf 0x13d4289c42b0a25)) (q (w 0x1b8e04086e28e97 0x1dde295859f183d 0x2e623c0c3990a51 0xe54664478b8642) (w 0x69406b888c8f4b 0x295445089830b62 0x1fc1c38b1881af 0x20de3338a10834b))) (q (q (w 0xe2c32b88a50936 0x2292448c4650946 0x1b2241bc657106e 0xb9411b87191ade) (w 0xccc19a8b5916c6 0x1cfc37387390df2 0x22344dc8c370f96 0x223c1908659032e)) (q (w 0x10432b88a5113a 0x2244087881b01ee 0x128c41b80d109ce 0x1d6211bc4651126) (w 0xc84613465789a6 0x139c516483789ee 0x224624d849906de 0x131e3358197098d)))) (q (q (q (w 0x19ac0cb80b30d71 0x2ce0438683098e 0x3dc18b8845153d 0x65c4468189108b) (w 0x2ce05988a90cd6 0x13fc358c5030d61 0x19ac0cb86b90166 0x2ce26380870d06)) (q (w 0x69a454c0ef1b41 0xb42728dcb096e 0xe644e583cf07f6 0x236c1af82371152) (w 0x21c3418667073a 0xd2a0d3c5ad0d5a 0x2c452f81890196 0x65c5fc888c846f))) (q (q (w 0x22a452743998cd6 0xe642738a5f028a 0x1ab444b80870d06 0x131c05983b5034e) (w 0x1b5e18b86d6834f 0x6241a5810d1036 0x223441e80b114be 0x266a460c66b032e)) (q (w 0x145c40d877b0636 0xdac46084e70ac6 0x11940d3813108f6 0xed43358197111a) (w 0x131c05986ad112e 0x225c2738398834f 0xed605984c70d5a 0x148a468c8c51b11))))) (q (q (q (q (w 0xed452f81891152 0x19ac0cb888d010e 0x23041b58a8c876b 0x6d45264523810e) (w 0x2a6420d86070ace 0x148c2b184b71036 0x16841da813108f6 0x2cc3568897034e)) (q (w 0x86a059c465098e 0x139c05988a30e4e 0x69c3588896834f 0x43c31441a7896e) (w 0xed6393866c8437 0x224c06180d710e1 0x841af896f1136 0x196432d88cd114a))) (q (q (w 0x1ed44d580b31146 0x228c0d38897076a 0x195c232847b0166 0x1d62010c0b31146) (w 0x30e05988a309ba 0x161a06bc4cd1531 0x2cc43b341a78022 0x224c53f83b580de)) (q (w 0x223c54c8a790802 0x25c220dc83d113a 0x3dc24b841b07ba 0x2f643db86f1023e) (w 0x26ac5b4802101b6 0x228c393866d0f6a 0x26ac56d80c30166 0x228c393866d0f6a)))) (q (q (q (w 0x140c54c441b8166 0x3fc5ec44c789fe 0x148e06d88a30e4e 0x158e39380db17b1) (w 0x1cc3eb81790065 0x47c20f841300ca 0x3dc24b849d1126 0x19b43db86f10ac6)) (q (w 0x228c39385231036 0x840598a9901b6 0x30c20d8897098e 0x8620d8897098a) (w 0x4ea059c3170401 0x225c25288a30e4e 0x2f9a061c0210942 0xca413d83250122))) (q (q (w 0x59c0b68427024e 0x28c0b8848f0916 0x2f641da811e8837 0x1bc444e888f16d2) (w 0x19b43da89ab0f6e 0x10c425288a30e4e 0x128444b80c30856 0x30e01084a31126)) (q (w 0x19b43da89ab168d 0x4740ed8766876b 0x1b8c3fc80dd16d2 0x223c21484310856) (w 0x2fda0edc01d113a 0x37453f851b0806 0x2a62201c7b51356 0x1fe404784cd0832)))))) (q (q (q (q (q (w 0x9fc0bb81db0806 0x1bc4232889d111e 0x19b43da89ab0f6e 0x86c040848f01ee) (w 0x1c9c06183b51036 0x128c44984a1112e 0x23e01084a51146 0x19b20edc2130669)) (q (w 0x23c15e421b9b66 0x86c4468cf30fae 0x1bc4251889301ee 0x228c393866d0f6e) (w 0x4a2047c021094a 0x4a60b681690146 0x1ce4094830d16c5 0x1a444780070ff2))) (q (q (w 0x33cc3eb8d6f023a 0x1bc404784a31126 0x228c393866d0f6e 0x9fe0618021094a) (w 0x26ac13f8b471035 0x128444b866d0f6a 0x8425288a30e4e 0x13dc18d80c684ff)) (q (w 0x5c40be881b111a 0x223c3fc800704fe 0x4740348d6f0df2 0x1edc3788cf30fae) (w 0x128444b80c30cda 0x224c25288a30e4e 0x145a003c0210946 0x29fc54080c797ee)))) (q (q (q (w 0x474034800701ba 0x224c44e888f1ade 0x26ac3db86f10946 0x225c061866d0f6a) (w 0x129445187270942 0x4b45a940078042 0x9fe5988bf6825b 0x1c53f889d111e)) (q (w 0x225c33687b51356 0x129445187270942 0xed601084a31126 0x842508517112d) (w 0x26ac07083b50807 0x1c9c061866d0f6a 0xed601084a51146 0x1cbc1d7804b0755))) (q (q (w 0x2cdc3b344198876 0x5c4094842b061a 0x39c40d83af0dc2 0x223c00080fd0096) (w 0x1fe40628115113a 0x206c20d80d6818b 0xdbc450849f01fe 0xec41d68aeb0852)) (q (w 0x10643eb80c50756 0x45453f83b50ff2 0x29cc4d5808f000e 0x1eb43da86f112ee) (w 0x223c061866d0f6e 0x128c4498465107a 0x228c25088970e4e 0x1fe2003c021094a))))) (q (q (q (q (w 0xd62047c00709be 0x47402583ad0cb6 0x31c38e8a8100d2 0x26ac04780dd01c2) (w 0x1edc3da86f114e6 0x224c44e888f0cda 0x128444b87270946 0xf9c01084a51146)) (q (w 0x1c9c5d9404b800e 0xe0401084a51146 0x224c44e888f17ee 0x8425088970946) (w 0x27a2003c00707ce 0x8425288a30e4e 0x225c0038517011f 0x1e02580210942))) (q (q (w 0x1c061c0f917b1 0x8425288a30e4e 0x139c20140078096 0x184a003c007011e) (w 0x167c5624021849a 0x2ac457c404b8a56 0xedc42a408f99da 0x16cc0f781f30ad2)) (q (w 0x19b2062c6650a56 0x38c40140d78b2e 0x4a6646893881fb 0x191c1c38a9719b1) (w 0x286a0f7c85b011a 0x3b4150435988de 0x6346f988668757 0x1964482418b8316)))) (q (q (q (w 0xede27886c2876b 0xd220c5c18b10dd 0x1db2201c53f14d2 0x100c0d784198322) (w 0x165c65d80d68807 0x634433441b80ee 0x11be32c8938831b 0xa7603b829d1691)) (q (w 0x222a245c07908dd 0x131e03c848f8cb2 0x13f44f245239112 0x6b446a44fd8636) (w 0x7943f587b08ac7 0x369429d458795c6 0x195e33089048c53 0x24ea358c66111e9))) (q (q (w 0x13340d346e38cc2 0x2b8238ec46708f6 0x12fa393c4c509a2 0x168c1e544bf86be) (w 0x1d661a583490832 0x47a0bfc17f19d1 0x114156476d81c6 0x1b845988a8101ce)) (q (w 0x131426887dc808b 0x1641248aee81cf 0x632124c567084e 0x37e40c646e19bee) (w 0x1f5e6a98d1a8f63 0x36723fcc4d31b89 0x16644b5483d8b3e 0xe862d183a090cf))))))))) (q (q (q (q (q (q (q (q (w 0x1792046c4b10119 0xe3c3d545a38b92 0x1eae2e58bf08bcb 0x13ba438c52b16b5) (w 0x160c3de437186e2 0x1ef613287f289df 0x7123f9c31f1b35 0x16542e341c58206)) (q (w 0x224e1ee8b768b8f 0x24a20ecc1d503b1 0x247a454c8f50afe 0x24e2460c9290ae6) (w 0x24a2466c88b0b26 0x12ea46ac9390af2 0xb9413044bb86ba 0x247c2c6888a84c3))) (q (q (w 0x25ae2238426925b 0x25be47a85911271 0x222a4b8c00f0831 0xc2a4c1c8f50b2e) (w 0x13dc3c5430b83f6 0x262e33089288f17 0x26a2161c2c30551 0x266e334852b0b3a)) (q (w 0x1aa42f38b2f1619 0x24246eb88e69353 0x1cf442a89bb11ee 0x271e0d7836b01e6) (w 0x28cc433c39310cd 0xfec233834d002a 0x272e295847b073e 0x14ac36d88670029)))) (q (q (q (w 0x2f7c54f48678cca 0x16b466849e9862e 0x286e1f88b029423 0x1842511c3810e29) (w 0x1e44454611849a 0xebc1f483ac945b 0x290e2688aa887d3 0x3342530c4ff0a06)) (q (w 0x6f454d4a878b72 0x33e449c8b271252 0x12a40cd891f1422 0x1f463e888348337) (w 0xb323ffc3170ffd 0x3dc546c4d50f76 0xad44528a610312 0x222c15b88bd062e))) (q (q (w 0x2a56135823e94c3 0x229415b8a8d1179 0x29844828107056a 0xadc45e83171116) (w 0x41c6db4a619116 0x2984546c31700ee 0x2afe2be8c449533 0x2b160838c0f14c1)) (q (w 0x1f4607b80ff0fa1 0x119419a873f186e 0x29841338ac5120a 0x11545544ac5862e) (w 0x33dc2688b05150e 0x14445e584af1272 0x7bc2108a56958f 0x116463c84c51552))))) (q (q (q (q (w 0x241454c88f50b72 0x24e45e584d1158e 0x12bc288886f158a 0x29840ea832f0572) (w 0xdbc29080b0958f 0xab439a878d0aa2 0x24e467b8929037a 0x149c3408ac50ade)) (q (w 0x2a6448284650fa2 0x298456384af062e 0x15ac2fb8a568a43 0x1314554456b8a5e) (w 0x1e342b5891f03de 0x6f426882ad0e6a 0x16e422c8929062e 0x2b1449c8bcb19ee))) (q (q (w 0x12bc288886f020e 0xcbc29088f50572 0x24e20f7ca6103aa 0x7bc4828a87158a) (w 0xab20f7c52111ea 0x57a290ca9b0e12 0x26242828b131436 0x3dc07f8847106a)) (q (w 0x290a0afc8bd0a22 0x13bc0cd817f08aa 0x57c15587350e16 0x199c25482b3114a) (w 0x22f41ce8dd7120a 0x151428881ef130e 0x21a0afca61037a 0x247c0cdc6630566)))) (q (q (q (w 0x261c45e885b08ab 0x57c47a851103de 0x15ae69f8a608953 0x33641af802d0689) (w 0x24e448f88f50252 0xacc45286630ad6 0x144425486450c8e 0x7bc45e8a6103aa)) (q (w 0x4a60af88f50966 0x199c4238ab71625 0x41c07f8905106a 0x23d4259812901ee) (w 0x7bc4c388bd02be 0x33e422a41298a22 0x14440f78987117a 0x4a625781291252))) (q (q (w 0x10220afc57d15f5 0x264a0f7c10709e2 0x2b9c47a440984ca 0xff405e44559252) (w 0x24144a48912817b 0x3b437b88db095a 0x194041876b0362 0xd7c1d084bf1b1e)) (q (w 0x24a44668983125a 0x33521d0c88b0b02 0x29c448244a9820e 0xf3c64683c90946) (w 0x24b42b7835f0742 0x260c22d858d0b2e 0x36b21d0c88b119a 0x116448984bf928a)))))) (q (q (q (q (q (w 0x260c44583a10fde 0x12fc3f7456b919a 0x2aa21d0c88b0742 0x244c26284ad1866) (w 0xd7c25d856b0742 0x260c49688cd0ade 0xe8644585811252 0xe2429588150abd)) (q (w 0x24142b784bf8cd2 0x1604494892d0742 0x145a1d0c9831116 0x30a2b5ca81184a) (w 0x1d246ee86c910d2 0x19b43db86f10682 0x9bc6aa89f28187 0x21a438f8bb300d6))) (q (q (w 0x1fcc6cf86c70d92 0x25dc4d5823f166e 0x40c07c87490e72 0x1eb43da82d705c6) (w 0x19b4059821b0f6e 0x99c616406b862e 0xc5988bbf0f2e 0x348424f426f8206)) (q (w 0x9bc00e876b072a 0x2f8c0da84e70bee 0x3a45078885042e 0xc5c5b1881303f2) (w 0x24a433489330426 0x229407f883501ee 0x1ae061806a84df 0x86c081865d04de)))) (q (q (q (w 0x2cc0018933120a 0x1d2411f87390fe6 0x252c4bb8a010f6e 0x1aa061c66d0f5a) (w 0x1ae001821b0206 0x1e746168b390275 0x85c5f181c70e06 0x25dc59b81f9141e)) (q (w 0x40c32e82130f5a 0x8fc3f980030436 0x1edc18b87390e92 0x151403580b30cda) (w 0x18c3f3426f8cb2 0x30b4565826b0722 0x1e0c389879d07ce 0x71c00e86ff0e06))) (q (q (w 0x85c5f181b5177e 0x30c0fc84cf141e 0x202444080e90cb2 0x280447d882b1136) (w 0x1eb44bb8b371296 0x197407f80f70426 0x1fcc001821b0206 0x1ce45b18749047e)) (q (w 0x2cc33687b7062e 0x2a0a031c26f00d6 0x13a45ae40b380ee 0xb9c46940c38a2e) (w 0x86e1c68b5e842f 0xb32137c1bd19a5 0x364c06142d985b2 0x1d1c0e082e39356))))) (q (q (q (q (w 0x41c12d8335054a 0x41c17187468383 0x4246b7804485c7 0x30c3c287390de2) (w 0xccc38a871b05ce 0x70408382d90662 0x21c3358197111a 0xb8a022c89d111e)) (q (w 0x11439f87431a96 0x116083888f113a 0x11444b84d51189 0x19ac0cb888d010e) (w 0x19ac0cb888d059a 0x35e442a4045820e 0x7b40da81931592 0x1dc5138a3503ca))) (q (q (w 0x65c18b888c8187 0x2342022c0450cd6 0x139c40d878102ea 0x12bc08385db0ede) (w 0x19ac0cb888d010e 0x11602288a10d5a 0x2252043c27d04f1 0x2862022c045000e)) (q (w 0x4263288457005e 0x11444b84f10731 0x26b2022c007112a 0x1ae467c419785ce) (w 0x212406187a08383 0x99c21c8c6b0bee 0x2444ba42798b2a 0x228c00384f885c7)))) (q (q (q (w 0x177c1de4007808a 0xcc61178b14808b 0x1aaa1c8c103196d 0xe563108627042a) (w 0x82a1ccccb10f59 0x19fc168420b883e 0x133e2098bee877b 0x1a177c2ef000d)) (q (w 0xbf400344f98562 0x163618b826e85fb 0x1a2efc0610795 0x3b45eb46ab8cc6) (w 0x26ac53f80c68d8f 0x1c0e33687b50dff 0x2e722e3ca810b8d 0x166462c4713973e))) (q (q (w 0x236c04a471b8a56 0x235c29c471f88fa 0x2cc429c478191ea 0x36143db80e10de2) (w 0x2952381c70301ae 0x2aec08c479794a2 0x1e8633089388f3b 0xacc00347d18d4a)) (q (w 0x212626981289037 0x223640d885b8cc2 0x2492447c5b30cf1 0x223c6b6489599de) (w 0x285c44348978cce 0x225c4808895020e 0x225648784b1056e 0x225e07780eb0831))))))) (q (q (q (q (q (q (w 0x23c444687d11129 0xe41a247d19036 0x16e41af8cd91432 0x41c50b43458962) (w 0x191c1a28d7d122a 0xa4c35787db0c8a 0x206c3e882b70cc6 0x191432383451ad6)) (q (w 0x1f4415b86af0fb6 0xd1468a881b0526 0xa4c3ed86450c8e 0x206c3e882b70d5e) (w 0x1f4435785b91922 0x1b4c3738dac911b 0x198440d46d3820e 0x190420b8d22912b))) (q (q (w 0x179c26584dd0c72 0x1abc18085ad0aa6 0x1abc340484d909a 0x23d415b884d11ca) (w 0x226e44687d1112a 0x226c44ec5ad13fd 0x22363e8881b111a 0x4a244dc68110f5)) (q (w 0x191c1a248a18cc2 0x198c48386750c8a 0xadc42d84b10526 0xd1640d87d1111a) (w 0xd1415b884d0d61 0x2392426c81b0fa2 0x1f4444e884d19a2 0x22341a288e71036)))) (q (q (q (w 0x1b9c4a88b92868b 0x213633089948fa3 0x90a42dc0711765 0x8ec30181c31452) (w 0x2e5c121488d863e 0xc7c11d86030386 0x90e1a285e08477 0xf12245c48b1201)) (q (w 0x134c23745e1870e 0x24da237c345126e 0x4ea245c3450916 0xe2c3eb8bb3040e) (w 0x3b414f84191b1e 0x75c38f835f01b6 0x11f41588887012a 0x122c4788243000e))) (q (q (w 0xd1449b846f121e 0x81e24588f10946 0x1a121c65d000d 0x196455442b18cc2) (w 0x122e01683da88df 0x23da38fc07911f5 0xd942f9489d80f2 0x166c29588550a7a)) (q (w 0xac615a82b09147 0x3182452c1b11145 0xd7c686829f1396 0x166c29586651b1e) (w 0xede2fb83b6918b 0x10e42ca8c6315d5 0x166c295803b0bee 0x9545878bfe919b))))) (q (q (q (q (w 0xd661ac801891a3 0xc1c1b583fb18c1 0x1b92183c59b0a56 0x12ac66d48d78be6) (w 0x251633088bc925b 0x23da466c7a31199 0x244a4a4c2bb0d46 0x12e43e949758252)) (q (w 0x19844ba44b98cfe 0x260e35188a08cff 0x1aaa242ca590909 0x43c3d24993856a) (w 0x272e32f88b0935b 0x34524f9c65f100d 0x142c24f49ff8576 0x28aa50bc38f141f))) (q (q (w 0x281603b826d140a 0x3dc51d89530f7d 0x222a448c0771122 0x1a4a9c87f0cbe) (w 0x2543554a27812a 0x99c21c8196946b 0x197c45888e9100e 0x290e32f8906832f)) (q (w 0x25d24d7c651135d 0xacc3554a518cbe 0x181c1c785668d57 0xf34317853094af) (w 0x7ac12580530a63 0xeaa125c52b1592 0x13a424043ab851a 0x1824635893089d3)))) (q (q (q (w 0x33da498c5a103f6 0x20845514a598d5e 0xb9c14e4a61898a 0x292e5258bb8853b) (w 0x1d1c3428215066d 0xb9437486ef12b6 0xb6618782d8842b 0xf32342c2e70f2d)) (q (w 0x270c0c443ef87de 0xd9a4e1c0f712ee 0x11ac34e43678d82 0x125424d84e701ee) (w 0x25dc54f446b862e 0x19f414787d28d3b 0x2bc43af824a8d83 0x33e42cd852b0cca))) (q (q (w 0x1f642eb87b89503 0x142c05847b99172 0x3dc1674a83871e 0x2ade0fd88a49533) (w 0x2152462c4b11189 0x2c4458f4a1f943e 0x159c07b81a29577 0x26bc4ef41a38936)) (q (w 0x92c6ca49af8956 0x41c1ab424b8b4e 0xc5c6c382a486af 0x1344262801493bf) (w 0x10642628018958b 0x26042688ddb158a 0xb9c10c4ac5800e 0x1d2432f887f100e)))))) (q (q (q (q (q (w 0x29457742198f96 0x27a2563c567084e 0x8644078ad785ce 0x272c10cc317153e) (w 0x135456385f715b3 0x33bc15a80890a3e 0x91446281290566 0x11041e68ddb031a)) (q (w 0x2b6257cc3850b4e 0x159c56cc5f709aa 0xe141e68af900a6 0xacc4c08ac50882) (w 0x63412288c50252 0x1c15a85a71bb6 0x11044218774848b 0xe140074775889a))) (q (q (w 0x2aec1a681eb09a2 0x194423384690eea 0x19946ed818d048a 0x9162d38007056a) (w 0xe1400784dd0d71 0x33bc15a834d03d6 0x11a423386510566 0x2c441e54775831a)) (q (w 0x18bc65a4ac5871a 0x373a57cc5a7089e 0x2a443614afb801e 0x20c0c180ad1482) (w 0x31b43bc40ad8bee 0xec30480ad0ed2 0x201201dc1130b4e 0x25d447b88af042e)))) (q (q (q (w 0xf3c57d84df0076 0xe145c0850d15f2 0x11c456281eb0eea 0x1944233846508d2) (w 0x169c1598cef056a 0x1d443bc403b8cca 0xe7c056c7690f32 0xdbc05641eb86de)) (q (w 0x379407b8cbc815b 0x5344564217856a 0x53607b82b3042e 0x25d210bc5d70c45) (w 0x1b340a6850d9486 0x2b400c84cb097a 0xe340f5835b06be 0xacc1b783850712))) (q (q (w 0x29420a6c03b1302 0x303c48741eb8996 0x7ac00c8a4f176a 0xad443e835f120e) (w 0xd6c33282b3115e 0x2f846084385873e 0xb4c22186070756 0x22bc6778d890d72)) (q (w 0xe7c15a85a70566 0x7ac00c838509c2 0xe7c1ad835f120e 0x41c4d788f6870b) (w 0xe1615a838501ee 0x2214109861d0f55 0xa9450982310912 0x6d457787cb0a32))))) (q (q (q (q (w 0x68c2b38739147a 0x6418a84010842 0x43427384b71032 0x21ec4d78b9501ee) (w 0xad42a2809510e6 0x4433285a70566 0x68e1cf835f06b6 0x202a152cb231115)) (q (w 0x1724499892b0c46 0xe141bb81a2862b 0x118a0d1c14d0076 0xf141e583f100fa) (w 0x159c1f7892c870b 0x2e540fa8051096e 0x25443d8755135e 0x260467782b50496))) (q (q (w 0xec1bb85a70cca 0x1c12281a3029a 0x6d408389de83eb 0x105c5ca856711ee) (w 0x5420a84450886 0x33f2125c5a707e2 0x13f427088270306 0x312447b85f70d72)) (q (w 0x5413289af0ace 0xd6c3f1805100a6 0x92c1e2821b079a 0x60e43e88af0b4e) (w 0x132c0f588c5120d 0x68c0fa87990306 0xec4c0814d1bd2 0x169c1598cef056a)))) (q (q (q (w 0xee12280070cca 0x23dc483830114a1 0x65c45e414d8b36 0x21ca0c1c8731172) (w 0x1c2c2c3419798da 0x181c6d288668347 0x200c56b88ac83d7 0x1654134862c83eb)) (q (w 0x22ac45c87d915c6 0x7d408389df10e6 0x25b43ec409f813e 0x86e08385db1156) (w 0x1f2c3a4812f13e5 0x9164dc812f862e 0x68a125c1070f79 0xab421387350892))) (q (q (w 0x17dc2b681b500b2 0x4bc2ed869909ce 0x1660838393062e 0x202c2ff83e71741) (w 0xb9c34c8015101e 0xc5c09785db00b2 0x21ca02cc0031396 0xb9c40141a3854a)) (q (w 0x16602c8265915a 0x1f32152cdd90fe1 0x107c05c880f194a 0x2abc1738b2b06de) (w 0x1644e58afb174e 0x119423982a1006a 0x131426986550ca2 0xb4c55084d509a2)))))))) (q (q (q (q (q (q (w 0x251c2fb82a480b3 0x272c09782e70432 0x106413280150726 0x8660c680f3046e) (w 0xa9615587090b0d 0x114c20f81b5016e 0x2b6432987e912c2 0xc401b81070542)) (q (w 0x2a8c1328009007a 0x8645308b6b08f6 0x1314332867300b2 0x147c293852509a2) (w 0x25d45018aa1109e 0xad426984d50a22 0xa9201ec2d31bb6 0x19cc1508961036a))) (q (q (w 0x1665508bc906da 0x1c2c15789df1039 0x91c09985871b86 0x159405d8205036a) (w 0xd45578af108a6 0x195432882a10ce6 0x199420f805908f6 0x10640078aa1056a)) (q (w 0xd60838ddb109e 0xd402cc6730491 0x1494132811315b2 0x25d4501851f0a4e) (w 0xad426984d50a22 0x3c01e80db05a6 0x13446ed884f0832 0x119453040b7898a)))) (q (q (q (w 0x194456c8c7a8433 0x2dc0048b6b0ce6 0x199401e80db0432 0x134c4ba8ddb056a) (w 0x36244e5403d8a22 0x147c52f8997020e 0xf4269851112ea 0x22c43dc88aa816f)) (q (w 0x91c3f58b6e848f 0x19cc5634247820e 0x91c4f882b5083e 0x1064079847b06a2) (w 0xc2c10f4247909e 0x280c2138baf006a 0x3cc15a851112ea 0x376c4278419001e))) (q (q (w 0x107c0528c5e843f 0x3c15a8665043e 0x2966ed884f0832 0x29046c48da70435) (w 0x16420f80350616 0x2b641238651014a 0x8644cb8113020e 0x2dc20c80f3001e)) (q (w 0xad44278a03007a 0x135426884c51bb6 0x25d428f85270a4a 0x53a01ac51109a6) (w 0xa3457887d3040a 0x14ac33284190d8a 0x64c04f403d8b36 0x17dc58882891146))))) (q (q (q (q (w 0x19942cd852b18f6 0x1f2c4a3881c80b3 0xd5c155873913be 0x14f411780b903ea) (w 0x6d467e8059035a 0x21c42fb8425102a 0x73c63d8b110726 0x11c46d28821007a)) (q (w 0x14ac2cd83071466 0x19942928527006a 0x13442628ddb056a 0x1444269897509aa) (w 0x23e412587e4806b 0xf64e583170cbe 0x88404b40598892 0x272a04fc0bf0172))) (q (q (w 0x251c3f840a5848a 0x4bc6c4826505ce 0xf40bc89cb06ae 0xad450180590a52) (w 0xf667c851112ea 0x135401e84e70149 0x33e428884d312ea 0x544b8403d806a)) (q (w 0x16459f803c80b3 0x376c01a8cf9109e 0xd615984d1098a 0x1c5a01ecde511ed) (w 0x203c53f8ddd18ee 0x9b418a87470f0a 0x60c1b886ef0de2 0xc04a8107023a)))) (q (q (q (w 0x85c4ba40a580ee 0x243c4838805115e 0x2964a98753014a 0x221c18b8c8f0f39) (w 0x30e408b40b790e6 0x2dc04a8ae3115e 0x1445b5803301b6 0x142c0c081110012)) (q (w 0x2c407b84150846 0x164232838f059e 0xc0426584dd007a 0xd4332884f014a) (w 0x3202019c2b50566 0x318429e84710536 0x14ac33286870d1a 0xcc67c86b90b36))) (q (q (w 0x12e2019c2b3006a 0x3174314820d0536 0x1684304862b1bea 0x25d2052c71b0a56) (w 0x159440288af140e 0x199429580a518d6 0x254a05bca4f0b42 0x2dc2868377012a)) (q (w 0xd40198b8119ee 0x1c15a803b0566 0x309c27380b08067 0xf404a8ae1071e) (w 0x25205bc31706ee 0xad405b887306ee 0x2de15980350a1a 0xa34234814f0fa5)))))) (q (q (q (q (w 0x31ec5788799040a 0x21f44e38be50c0e 0x2e629585a10cca 0x2e463586070149) (w 0xd415a8cf7016e 0x5346368152814b 0x142c6a740b7807a 0xe3c16780b116d6)) (q (w 0x1641f280b708ca 0x137c05281c1109e 0xcc27080f1099a 0xad433280350566) (w 0x21fa019c03b000e 0x16201ac907012a 0x1b7404d403b8032 0x240413c88ac80b3))) (q (q (w 0x17f45cc403d807a 0xab46818c7c812b 0x1f2c3e287390ee2 0x26e0838317153e) (w 0x2962cd852b143d 0x36a204dc09b1485 0x1dc18b809b0bee 0x22bc25888e710fa)) (q (w 0x243c2d084a511ee 0x1a05bc033095e 0x2de05b80b9856a 0x25d415a88530601) (w 0x12c4003890f016e 0xcc25784a511ee 0x99c06189dc816f 0xad443e83010b2a)))) (q (q (q (w 0x22bc25888e7000e 0xcc25784a511ee 0x41c31640c3816e 0x44e133859500ee) (w 0x6d42b285f70135 0xa843298ad51536 0x199416981130326 0x3c413380770cee)) (q (w 0xad443e829d100a 0x2dc25888e7115e 0x25d425288f7020e 0x1c01984af0186) (w 0x107426f8be48137 0x194c4b08569099a 0x228c52141138cca 0x6d408982a1060a))) (w 0x185c0f68a9b0326 0x99c473859512ea 0x44e07882b510fa 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,67),(2,109959283499049),(3,1474612),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(16,131957436039359),(17,10331401704357599756293),(18,10920940892388331790341),(21,515044718053547161499015979150),(25,136904701575220),(26,8412724203445163950166),(29,131956026753228),(30,2776769486675308849983157500802521164413476905),(33,103374078517964623246032903),(34,111225787599515054718165033),(37,1139537714687090857),(39,129659876868988179732037639),(44,14462598659850004193286),(49,36573917221516601809444904),(51,153937466695687),(53,4464589504579327500317),(60,16979533911),(67,1085469776657268881),(70,1121522215256924358),(71,34155954888307702462160927),(73,72845344589573134576918664),(74,4169401061504629465150),(77,9187518985780838506548),(79,515044717463179285298995593348),(82,1121523316177871012),(83,6862963503626974257287),(86,67707742001204670233624708),(88,136904097587398),(89,436900845800726548),(91,9187518985781912535092),(92,16711491636),(94,7674768869354546274446),(96,67405289081771194986889352),(97,9335174024610727067700),(98,9187519006128850935945),(99,14611406631727425749058),(102,1085493418707771593),(103,571997517233665424536315781252),(104,9076798002144061571207),(105,1085494519158989007),(106,8412417925680925843484),(107,206716306792489),(108,70126220906301878401376392),(115,136354543026296),(116,968373436358566035),(125,1157564208629350464),(126,963856087936049173),(132,574473397017020715468198314121),(133,262474118076930293647676858374),(137,3300853335385315990748016492882572811566841921),(144,8191210140627843072027),(148,138555177050236),(150,8080642276071874658451),(152,118761350340756),(154,67405584369311056089612424),(156,32039854985043497655459884),(157,66527433597008),(159,193520556761119),(162,9187514498681872695496),(164,4888600521324470866560491344502919),(168,1035950524204638342),(169,138553767493696),(171,3800322047248028737558),(175,13577312604388663361577),(177,1819512527936544812),(191,77379554463065167384551569),(194,138554573168781),(195,9445818460808271995045),(196,136904097587350),(197,127008962273404),(198,1966243),(200,80273342496881),(202,11363433064927097757716),(203,864783493942140968),(205,136902150684773),(206,20871757889),(207,6308741142),(208,6004316231099598000573751083728900),(209,9298023796647515365416),(210,8449545648294411444359),(211,98966516703367),(216,810742502202318980),(217,1026915284316102788),(223,8301791526421677801502),(226,6912811015),(227,10847144907794660253702),(232,23623114839),(233,126455112851590),(235,118210990350469),(236,500950148459655933253254766961217501470737),(237,1441187619047710765),(238,1013428127148531847),(245,75264524678141514033610887),(247,508963389251969065),(250,7896071240446439702614),(252,307041168527758110209454997532),(254,74357793388417197140459718),(255,9335137994715807948948),(256,544992733879058492),(257,76171514195260163705348244),(259,131954348261448),(261,126457260597391),(262,102266259734690),(263,123160269275294),(266,154489772843053),(270,574473397201488147408395337860),(274,72544035579977141976752192),(275,102266662445202),(277,515044718680813029445344657553),(278,9445800424966601416864),(283,9187478466033005797508),(285,1914239869157957679),(286,274853518764904977228000968708),(287,21475369008),(288,1139514613868953628),(289,1474681),(298,175926222905385),(304,1441220604597739537),(306,7896071240446439505981),(311,495453140528119849),(316,616563963479319867582684078121),(317,1085473625552068770),(319,32040113316021723254153220),(323,21476286529),(328,76171514150221969146577059),(330,18610672720312785016853357643666948105),(334,37783101155916329745883158),(337,1134987379439861813),(344,16711491709),(349,139103724535895),(351,1062975421308903557),(352,71335072983965762309210276),(353,170428396429334),(355,15680241429891399680048),(358,35738289143830),(359,9076770979996205965462),(362,122105677222671446914342965),(364,68723839295510),(365,14905446626656480772125),(369,72845455256526777952116878),(372,1720437186975457367),(373,208923115102268),(374,139103522553884),(375,869298643609600052),(376,869298643609600157),(377,1139516821281816738),(379,1139514621721690274),(380,193520556646417),(382,139101174472756),(383,279807698139001512914401435686),(384,1139536063473451095),(385,435607954930828455854969860228069724446726),(393,175929444278319),(401,1720435537103675423),(402,869299742987010207),(404,131404525985978),(405,12886466718),(406,13023910283277224443984),(408,130302598029444),(415,1072087508490764745174706987016),(416,153934379589637),(417,80273342496835),(418,136902150586440),(419,34156249905595844747378692),(420,887298196832829572),(421,896305396087570564),(422,950348591616016516),(423,124804368744580),(425,51682885574697),(428,74357276762474696936931475),(433,1040457421494231173),(435,252565762797351157964002607108),(436,292766964349321224),(443,794711),(445,57181517570055),(446,886463599641382996313480216648),(447,487302628465918862921066335602695125450796),(448,1787969188669833225),(450,4868352776762445137906007258202247),(456,153936526999559),(458,500914421684389411279827512961182669799440),(459,963883583378350214),(460,25300754470),(461,1035945575865442438),(463,118760410620051),(464,1134999473396588649),(469,103366241058963),(474,138552827387990),(475,16039813207),(478,8080529691580627828890),(488,15053020595190753755202),(490,923326993851793540),(491,123160269267102),(492,227055661408278),(493,932334193106534532),(495,32038969451239472898433028),(496,986377388634980484),(497,34155991619637123955720200),(500,812186592599971412728172576772),(508,9076798001593969721415),(511,1085493419378811016),(513,594281345004146879235148103814),(514,3547167),(515,108210962388052655999623236),(516,31434469665955660219686920),(517,14906410425567597305885),(520,508963389050437654),(524,131951194325124),(525,544975691784421417),(534,4169432582853663203336),(535,7647077554179324191300080129089544),(539,138555109081189),(554,76170813038783647179350103),(555,70126147096801536703266948),(565,74356907868128918664757313),(567,1135026966690889849),(575,153935184994309),(577,1157564208629153856),(578,436900846740488214),(579,1135039063399170237),(581,7637681711578803675270),(583,138549740380200),(587,999917878962077846),(590,1013428127551529110),(596,51682885550100),(605,1085494519158907081),(607,8560329707623665967272),(608,7969930299079226695813),(609,9445872508951535780027),(611,92367097618472),(612,657599221734514775),(615,8043744301370278731862),(619,562985691710398486),(620,16912769145),(625,1117015860943970374),(628,1540284404982276118),(630,193520556793887),(631,1333122119449780260),(636,12953395252),(637,125354929758238),(640,9150598493085333971064),(647,591805464962424588981524570308),(649,1585320401457242185),(656,34154847907997603707797526),(657,136350716846120),(662,8191327264457945768071),(664,636373422070669573626290094216),(665,10920981455571303825425),(666,1441187617906696221),(667,8597155631330307121300),(668,153936527171606),(678,76171182117838041390915780),(681,9335137994714264248482),(682,9187519006129790722216),(683,5071211537840587720849703134970034),(684,1076488417469587590),(685,1071983720276877513),(686,8855139752659871146012),(687,127008023060630),(688,70125667463443971597992071),(689,9335083949869669720237),(691,1071984270166769830),(693,7139670653093377691281150787502084),(708,28253339670),(710,495453140528144425),(711,2150158270771006118245676999884844),(721,37480722248663321169739820),(736,5111761501465225093733186543337668),(737,125357748953220),(739,4103490941773579476383233033762195393608728580),(742,13577312605488242360365),(743,25636487227),(744,27716755543),(745,227056735281246),(748,176480005750844),(751,70125667436419623108542599),(752,70125667467950870096281735),(753,193520556761167),(754,70126220951342823417462991),(761,1135039063399170220),(762,74356907868128919269482655),(765,1612350795985772591),(770,9482765956958927716392),(775,8855513641600037798089),(776,131957436235967),(777,131957436039342),(778,4888652519338559649412119413268620),(780,66527433572439),(781,8486403099393105141824),(786,13208364209916567142441),(788,8707908163813708087502),(790,3837138962656104988680),(811,138552827101237),(823,193520556703775),(824,508963387641176105),(826,9187586566722210693313),(831,138555175993397),(832,140754200363223),(834,37783101264007120460169245),(845,8892371100950639263949),(846,27716862017),(847,6198813155830516449320),(851,1157557610485874752),(853,16711688293),(856,138551887462453),(862,1751936540138848260),(863,20804059167),(864,76473745609631424755228819),(866,4990064567963310287404148496597126),(867,1135006621899997308),(868,1823994134176776196),(869,1842008532686258180),(871,8560262142083443753095),(872,468430991934406694),(873,47831507582993),(874,3547445),(875,6510092319),(876,1769972931565568044),(877,9187564042126802657476),(879,3547409),(880,139103590449315),(881,138555109081141),(882,71335183677961894102401192),(885,1337629569448730662),(887,3514649),(888,3547417),(889,3416349),(890,3547421),(891,1031443075413737619),(892,3547423),(895,15829089898975860432962),(897,299613529878641470830763384861),(899,257509664014224383754369138696),(901,3481897),(903,3547433),(904,14352044320389790793794),(905,6287824307739713380336006716506128),(906,1783483730447679532),(907,14942340130748496445506),(908,1819512527466643500),(909,1085494519158710445),(910,986407078804750471),(911,1139537163924217958),(912,9076784491345179041942),(915,123708883927080),(918,3837359660480806289416),(919,12101532540045925842961),(921,34156213124698790678741033),(924,3547447),(925,1062975420302393508),(926,136903627669652),(932,3547457),(933,193520556695625),(935,80273342496875),(938,756685010740740136),(940,571993587560425658023180025988),(941,626467786025530756280291500194),(942,3481929),(943,131957435981998),(945,1026900988382969956),(946,900800198816596040),(947,14610298737421724516418),(948,864771401797632064),(949,1134987379439861884),(950,153935184896008),(951,712735),(953,76473745681695617137934504),(955,1040457422433755271),(956,963850593599782998),(960,9298059801247560753174),(961,1035908187637710950),(963,19931865126),(964,3449191),(965,60479649742879),(966,3481959),(969,279805884528897655135197798408),(970,111225344864159682825822285),(971,4169401049958750601276),(972,1008886589873487968),(973,13577884560991651110985),(976,138554572144693),(977,3481969),(978,8523368657784918950023),(980,4058747622507218804767),(981,33854018585804027250196524),(983,20805312534),(984,15369576611),(989,1134992872366907445),(991,3837283095438648590344),(992,508965588745044016),(993,1026930677478531177),(1000,2301983),(1001,9224493560170953719986),(1003,1080990365681393769),(1005,1153058410315260105),(1006,1117012568181407864),(1017,20804149295),(1018,153936527155207),(1020,16980230240),(1022,7647077552063519062147233674240041),(1023,463918595274448918),(1030,11363487112520337170452),(1034,74357498236005667501834391),(1035,13825712261),(1037,16711688244),(1039,206716307120201),(1040,8523409190731657134287),(1047,10920940888539839766533),(1051,794655),(1053,7932915186250788618268),(1054,127008962322565),(1055,66528037576777),(1057,1013429776953188487),(1058,10134339649),(1059,9076811514592278274198),(1060,16711950460),(1061,623994625845537117522585813128),(1062,16913301557),(1066,1121523316177797284),(1067,9150490359409638965264),(1069,544992732268101649),(1071,74960817064825511073480744),(1072,8449613206687204286623),(1073,11363487112520941248532),(1074,9076770979995400183955),(1076,1823994134915096582),(1078,1139533857469931541),(1083,72846082639502610793832584),(1090,25636356155),(1094,15681344921750999982127),(1095,9445854497301805596873),(1096,4990007617582793113794749319946281),(1097,51512270585850958381636400341054619670),(1098,16711688317),(1099,131951932645510),(1100,53331682836500),(1101,9445854489601129496616),(1102,1139533865389334624),(1103,4169428067158266970160),(1104,138555177050165),(1106,5111783786803857670274693641601156),(1107,1080990362527146057),(1108,9298194951023394496617),(1115,6287809440369762416709180925820934),(1119,6490650879657268016648745269075997),(1120,9298194966416557285481),(1124,16913301625),(1125,56631359103049),(1126,70621890522987616975233672358499000328),(1128,14906410421716555046953),(1129,5839003708),(1130,9298240003512342618217),(1131,5111761501465225093726588064071848),(1133,125908511432852),(1135,1116972980930379896),(1137,62129319977047),(1143,14610330271413866733609),(1151,9335137994714801275044),(1158,9335183037310225391812),(1164,1085497268072390852),(1169,626467786025566774630070681732),(1174,75264192600710592270467208),(1176,633901471628314465609316687969),(1178,851279847053607069),(1182,175926223011871),(1183,262463238002875734110222065670),(1184,1860048775423991895),(1185,2892057),(1186,138551350526005),(1188,77682819084264536679022688),(1189,3383639),(1190,900782054793936963),(1191,96722367338178761611288624),(1192,3383607),(1194,18858098710),(1195,4160929812),(1196,1139542654636695573),(1197,3416445),(1198,20805115991),(1199,20804132905),(1201,18791194644),(1202,210014305050686),(1203,18858303558),(1204,51682885140499),(1205,72846562295392469364818062),(1207,9298239987019668201577),(1209,9445602263833278414911),(1210,138555176222816),(1211,3383679),(1212,6936791021115222950025),(1213,6510272574),(1214,1108009218291196054),(1215,972892981723037829),(1216,972892981723308165),(1217,141303956119605),(1218,1157564209166024768),(1219,1157562001754161216),(1220,9297884160865784561694),(1221,138553900974133),(1222,977386680309317696),(1223,508963939410231334),(1224,9150310206077084893214),(1225,16711491685),(1226,138553766936629),(1228,210562987049040),(1229,1040457422434017446),(1230,21542715454),(1231,76473007514629114463854665),(1232,8560320693276646097032),(1233,9335137996365948010692),(1234,1035937876733272169),(1235,636374026718118887518549606536),(1236,76473450452700903064961188),(1237,3514721),(1238,8523368657784919023751),(1240,10920940922624901677063),(1241,170975534678024),(1242,4169401061502011752465),(1243,8191327264457543114887),(1244,25636356161),(1245,1121522214786859156),(1246,8486529217774857560160),(1247,139099495989288),(1248,508963387104280624),(1249,1860123549730611223),(1250,170431214854166),(1252,436900846270316552),(1254,1153060608666992819),(1255,125357748330568),(1256,262470492037476332793191841836),(1257,53330676514847),(1258,14130714927699797540944),(1259,436896997979619336),(1260,1720437186975481918),(1261,963862685744357416),(1264,3416373),(1265,74356907868128918866485383),(1266,495447640419844144),(1267,6653437518339196800118881595760708),(1268,7382507580),(1269,3383655),(1270,13208765033582005379113),(1271,139101106602048),(1274,1108009767241474203),(1275,1441187618913329169),(1276,1139547611097391305),(1277,292768064666386454),(1278,21475369020),(1279,9335092958169644040245),(1280,22952026199),(1281,125355600879656),(1282,4990007617582793154330995397828649),(1284,153937466794013),(1285,4362469414),(1286,20804280358),(1287,74356870952121123841761430),(1288,1121528813736173783),(1290,8560262142083443769477),(1291,74357461270451130555687062),(1292,1044961022799585444),(1293,77379554463065167250063519),(1294,188022998622278),(1296,1116972980930379901),(1297,262465353659940037060821401609),(1298,210013633912911),(1299,1026874047126208553),(1300,1612345848115896367),(1301,4169432588350818664456),(1302,756672915240050728),(1303,508963389050265631),(1304,56631359103041),(1305,76171182117838041390874820),(1306,1026876246887940137),(1307,13614165527149926465544),(1308,9335097462319832735945),(1309,3579091732649990234134),(1310,23690199102),(1311,53331683164191),(1314,3514711),(1315,1842008535035191302),(1316,153937466523656),(1317,56826646987983072070371293606833209348),(1318,6509871135),(1319,138553499181212),(1321,436900845264027708),(1322,193521630584905),(1323,8892375605649576943782),(1324,1121528813870317761),(1325,3837386673830555361288),(1326,70125667467947571225600133),(1327,136904097587335),(1329,118761685811348),(1330,56631157596207),(1331,9445818464106941358256),(1332,1044961022799282309),(1333,35736678293512),(1334,19931496456),(1335,188022595969046),(1336,13355458647),(1337,3514697),(1338,206716307120229),(1339,68723839123485),(1340,8043748802220925706402),(1341,125357210992693),(1342,1585329197751713809),(1343,193520556679241),(1344,616566683636723459779473031336),(1345,1121523315238363295),(1346,633901773896662832675353378978),(1347,1121528813467656393),(1348,99515802632220),(1349,175929444278313),(1350,47833655287849),(1351,153934379532305),(1353,9076816018191838306482),(1354,175929444278289),(1355,896315842521899142),(1356,9076770979996205965335),(1358,12101573072442572193833),(1359,25636487233),(1361,68916815471342982381764756),(1362,72846340956972236735357093),(1363,34156213156237184156172336),(1364,1135026966690889852),(1365,13023869734385554604100),(1366,210014305050718),(1368,3137895),(1369,508960089105924104),(1370,22078980104),(1371,5111783786803857670274693842927748),(1372,12684107814),(1373,609136625549358438073316745351),(1374,92368641007625),(1375,62129319714857),(1376,53331682820104),(1377,1117010363385913439),(1378,609136625549358438072846942343),(1380,1121523316177813670),(1381,1035947774888738918),(1382,508963389520224297),(1383,34087410778120),(1384,7969961827575354613895),(1385,1085493419445690537),(1389,23624147041),(1390,18790817799),(1391,3449113),(1392,981897982156013608),(1394,1116972980930379877),(1395,508963389251969097),(1396,33551491928950896100589612),(1397,99136086640987943144554504),(1398,12064648055249806393410),(1399,95668787273862),(1401,122414069741461539915972614),(1402,125354929201182),(1403,111225640025578960065265737),(1405,8043730788922128744582),(1406,4169432591650762768422),(1407,59243416400319521383055493),(1408,77380144799411771631329440),(1410,77380144799408473029337248),(1411,9076870067985173766183),(1412,3837138962656239206408),(1413,24092983361),(1414,9445872513900143747260),(1415,14905446628856040955950),(1419,8892371100950437871782),(1421,1080989266169765993),(1422,1153060609405583548),(1424,237502095745086),(1426,9335137994714465509540),(1428,9298194926832661831741),(1429,9298059818841827450941),(1430,1080973869852729385),(1432,218257487486980),(1433,1612349146718330921),(1434,194071386447966),(1435,210013231210558),(1436,123314603042287727034376258),(1437,125359358943328),(1438,436884901539864605),(1440,136354743689336),(1441,1031448572972048548),(1442,13209454081026391023695),(1443,23623114783),(1444,1441214007528095785),(1445,122113314206249757130080309),(1446,136354744500320),(1447,3023129),(1448,138553498476640),(1450,23689609224),(1451,508963389252026448),(1452,175930249584699),(1456,139102582915100),(1457,20804255763),(1458,4169459613798484279344),(1459,9150553421901131186296),(1460,23623114843),(1461,8412688190593211465860),(1462,18790735880),(1465,210014103674911),(1466,999917878961578119),(1468,125358687854678),(1469,65289669037080275546341511),(1470,139104864895004),(1472,1139547611097522392),(1473,9150589481488032718968),(1474,28991823952),(1475,9335169516614597206136),(1476,981897982156210240),(1477,193521630584909),(1478,6287809451552621418570427530362884),(1479,869283249304879120),(1481,2539551),(1482,127008492937417),(1483,25635987503),(1484,495449291633590334),(1485,309519165997544756919495245870),(1486,277330607695589446404865884176),(1489,1108007568553877654),(1492,9335174030110970544343),(1493,170427591024662),(1494,139103656788064),(1495,7674638256168252850309),(1496,869298644079050780),(1497,66527432966152),(1498,1139547611433148617),(1499,19949194611138482535448580),(1501,18858303550),(1502,544992734415757334),(1504,106114214813817),(1506,70125593482758460514418760),(1507,9298059812248247607377),(1508,108312969494662),(1510,9150670547930928717944),(1511,1040457421158785193),(1512,138549739823144),(1514,153934379515921),(1516,66527432982548),(1517,31433842382078812067364872),(1520,8892402627796626940069),(1521,210013231112254),(1523,72845418376549429549342860),(1525,1085487370991116421),(1526,111225344864155832655675433),(1527,981902380337037398),(1529,77380144848943670346965168),(1530,238052656554043),(1531,14610298741271156064322),(1532,6510329921),(1533,9150287690829337731133),(1534,2550390792),(1536,51681409089596),(1537,111225344837137533896097839),(1538,53174799185892145231849694438059327494),(1539,16644571177),(1540,614083549412826601206813065336),(1541,27716468758),(1542,7969939308477706453125),(1545,3837283095438514372616),(1546,31435650307130815865298952),(1548,74357498236005668642668679),(1550,139104865599608),(1552,77380144655278989489987729),(1553,175926223011888),(1556,12101951378659562012680),(1557,72846340893919642727358599),(1559,1585320401457192977),(1562,20804280342),(1563,27716493334),(1567,14942340134597927993410),(1569,31435871632027606571098120),(1571,74357830281905344559308966),(1573,77380144830940816776732848),(1574,9150598490336890331256),(1575,544997683829129289),(1576,1080973873006977129),(1577,9335137994716479037636),(1578,77380144848943670346776751),(1579,11807303351597028188180),(1584,1121526065091354820),(1586,1108004270018969750),(1587,815243901531111464),(1588,53332152950806),(1589,1121527164602982497),(1590,6510272577),(1591,1261055729318830100),(1592,9335137994716478775460),(1593,188573828309086),(1595,53332421566486),(1596,9187564039927510933664),(1598,22951944262),(1599,60479649800257),(1600,9224480049372071608498),(1601,74357461301979076927676551),(1602,279807698175895001061485166640),(1603,4169401061504159391764),(1604,188022998622275),(1605,227056735281214),(1609,18791194632),(1610,9335097462319832539309),(1611,74962182511230070920511590),(1612,4990042280206309504225031536951430),(1613,1720437186975506519),(1614,1121523316177100897),(1615,74357129229057803783684231),(1616,20804460609),(1617,70125667467947571225632933),(1619,10921017483819036778504),(1620,1085493418036633764),(1622,15089914069593136472110),(1623,9076883578784056991945),(1624,27716673574),(1625,4990069519723467428909853051265186),(1628,1139528366354800704),(1631,574473699433001609407595872390),(1632,137455463973027),(1633,139102583545977),(1634,1112516666678870180),(1635,3800421132487480287254),(1637,31434764827383183998001190),(1638,1855545175393943625),(1639,2535563670948496279326200072478766),(1641,495453140528119846),(1643,20805115926),(1644,1031443076018151572),(1646,25300754502),(1648,193521630584849),(1650,8560226109437797523465),(1651,9150661540731674001528),(1653,1153058409375654104),(1654,14093821435703147896863),(1655,1153058409308422345),(1656,9335137996365948010660),(1657,153936527015953),(1658,99135754568056224639754248),(1659,1153058409979633880),(1660,1153058409308528856),(1663,99135754568056224505733137),(1664,1121528814003601508),(1667,1387212592636002324),(1668,125354795540508),(1669,9335174030108284944436),(1670,8560320698774204096645),(1671,1026900988382969977),(1673,70124376051729629281689736),(1675,9076811512392852299977),(1679,74357793388417197140197542),(1681,981897982156275784),(1683,77380144848956864553672879),(1684,810742502202318983),(1685,62569327476838052316414088),(1686,111225344837133135849709616),(1687,1080990361453142057),(1688,77380144830928721678827695),(1691,9335137994716478873769),(1692,153936526999569),(1694,508963385493471254),(1695,62129319518230),(1696,5839003668),(1697,18857902102),(1698,56629211398185),(1699,84633367599133480162197526),(1702,15089945617330784911409),(1704,8486511172590022500448),(1707,1035953272043544681),(1708,124809201172684),(1710,1080990367828877417),(1711,136354743648309),(1712,1062975419631083684),(1713,125359358738485),(1714,139103522521141),(1715,139101106339868),(1716,16979329052),(1718,131956697071669),(1720,139103522553952),(1722,1139547611097522405),(1723,53332152582152),(1725,139102046715944),(1728,436896997979709460),(1729,139104864895072),(1730,66525352763412),(1732,4362567702),(1733,42041338539532261265604426541458178193),(1734,67103020796430335752716433),(1735,127008962584740),(1736,1139536614974398628),(1738,1121527164602982598),(1739,53332152598548),(1743,14905446628856040898589),(1745,27716673601),(1746,125908712800453),(1748,8781695141198728511496),(1749,62870046294216368882516103),(1750,153937466695697),(1751,51682885574663),(1752,1747451636101980164),(1754,1117002668415320073),(1756,126459138850869),(1758,436896997510029332),(1760,125355600846888),(1763,468430991934406697),(1766,767554864211920813935112323094),(1768,1080990367828746281),(1769,1080990367829262441),(1770,77380144799408472492081311),(1771,56630687899689),(1774,14906410421716554948637),(1775,1026900988382969909),(1776,1134987379439861881),(1778,8412679167448890220630),(1779,8412679160297299820596),(1782,1026900988382969981),(1785,1139543212379906212),(1789,1035942826683719814),(1790,76171588022769405683892410),(1791,16912769125)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2665516 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x44c38587451845 0x99c14e88050136 0x25d415a867710fa 0x23dc08380b70186) (w 0x12c425288af11ce 0xacc0198007095e 0x14e40cb409b800e 0x41c40d809b0dce)) (q (w 0x2e405bc09b0ba2 0xa2c4fa83bc8187 0x7ac49a820d08ce 0x1c6c63586c50c12) (w 0x12944288de50a56 0x26c01980070cca 0x44e1ce80c30b42 0xcc00384a50079))) (q (q (w 0xf604d881b0a22 0xf4097c4a510f5 0x2e406180330226 0x12944bd8de48187) (w 0xcc0038c6b0227 0x2e4061830d0136 0x379463f8152829b 0x26c01984a509c2)) (q (w 0x1c2fb881b0172 0xf435c889a829f 0x2af4567810709c2 0x20540da816702e2) (w 0x347c16484250842 0xcac19480210ebe 0x534126814f0a56 0xc3404d85110cca)))) (q (q (q (w 0x8640d80b90186 0x1c010859b0225 0x30c186809b0066 0xfd436d40218172) (w 0x44e00a8afa807b 0x1f4c233803d06b2 0xa2c01086650a56 0xf606182cb000e)) (q (w 0xf401ac65f0069 0x144400386070652 0x206c06180b90042 0x31ac01a40218136) (w 0x2e428880070042 0x129448240218136 0x25ec27080210066 0x8604d80c3061a))) (q (q (w 0x24046ba81f51209 0x21ec63582790bee 0x1c05b8de5115a 0x1294010881b0136) (w 0x22fa010c0b90066 0x2e2c28d8b6909ea 0xd6001873f0ef6 0xf66cf810315e5)) (q (w 0x2de00382b31155 0xcc63684b10042 0x1294472409b8136 0xcc04d80c38962) (w 0x1a7439f40218042 0x26e25888f48067 0x536010829313fd 0x2bba0a7c6630041))))) (q (q (q (q (w 0x183456481e91a52 0x2fbc2f88153883a 0x132c26e8c6110aa 0x12bc47b8c6b08ea) (w 0x53401082930576 0x841498152829b 0x119c33d8c8082a7 0x18a42f78bee82f3)) (q (w 0x1b020bcc22702f2 0x12940a6418188d2 0x33ac2d482b8829b 0x60e0a680210526) (w 0x65e26584dd0075 0x13dc1908a3d0cdd 0x73e20287ca8383 0x166c0f4c5e5032d))) (q (q (w 0x252448384650a56 0x8414981830d46 0x35c20c1c14d1702 0x5340c186a519f2) (w 0x15bc2328a048307 0x23e4474891b10fe 0x1a9467c8cef19d6 0xa4c15d8665056e)) (q (w 0x60c0a68b810042 0xd44e1895683d7 0x10e418b802101c6 0x246c48b82ed006b) (w 0xaec47c814d1702 0x22c40c180210526 0xb7c40341ed83d6 0x157c07b82cd09c2)))) (q (q (q (w 0x22c418b81ed11d2 0x8414982bb11f2 0x24b45f741ed83d6 0x28e406281530996) (w 0xa4c15d8d8f06be 0x12c2cd852b0042 0x814008817882a7 0x14ac0fe8613072e)) (q (w 0x7340c087788023 0x443068d1f041a 0x8414982bb0cca 0x14ac0a68b81031a) (w 0x54c41e804b0b36 0x4423281e88023 0x14ac2cd8c6b0572 0xa4c0c181eb03da))) (q (q (w 0x53c0a68b810042 0x12e5fb88848023 0x266c06281cb0a61 0x169c1c485550ab6) (w 0x29740d8414d99f2 0x1b941ae80a507e6 0xadc54081fb11ae 0x4401082930d72)) (q (w 0x29667c852b0b4e 0x33e42d389a718c1 0xa4c52c82b9018a 0x18bc6ca41538042) (w 0xa3c1ac41798766 0xf3405680171966 0x2b4c0a981791576 0x32bc15c80c506c6)))))) (q (q (q (q (q (w 0x5340528a590976 0xa4c332852b19f2 0x82052c5a70042 0x82056c0110cfe) (w 0x53c48f40c58cc2 0x22840528011018a 0xea052c0210022 0x198404d414d889a)) (q (w 0x44010839d014a 0x53e1a288aa814b 0x54e00880c51209 0xadc44585951121) (w 0x199421c8035117a 0x29447a8465094a 0xd600880c51266 0x198c4f48c9d123d))) (q (q (w 0x24e452c88bd0f76 0x54c25280c5006a 0x440108137015a 0x18ac0678628806b) (w 0x31ac06987770ed6 0x44437852b107a 0xa4c52c82b919ee 0x33e25285a10042)) (q (w 0x205c1678a830221 0x1294332800b0012 0x1f4408c413788ca 0x1e9441a80f702a7) (w 0x36c075876b135a 0x129400880a516d6 0x2ada0bcc13708ca 0x179435c8613056e)))) (q (q (q (w 0x166c6358cf9019e 0x119409b81790a56 0x440108293094a 0x198400888130a22) (w 0x338201ac021006a 0x2b2067cbd51286 0x840088657006a 0x22940fd8d1e806b)) (q (w 0x8414980110012 0x11f4052859b0d8a 0x2b6332852b006a 0x233209bc7111b61) (w 0x6d415587350eba 0x41c0ea8077015a 0xd405288f50c2e 0x44062897518d6))) (q (q (w 0x31a415b88bc815b 0xd408380ad1116 0x265400880c512ea 0x2b60108011018a) (w 0x2aa20bcc7811069 0xf9c2b384cd0c0e 0x28740da8a4b06de 0xc4a58cb109d2)) (q (w 0x6062788933020e 0x137c0488be71551 0xbc461084cd064a 0x2a3c3f782851262) (w 0x5e40b981810dce 0x36f407280e31026 0x22f435782b71116 0x23d449c85a118d2))))) (q (q (q (q (w 0x44010897510de 0x2b401a8107014a 0x260c33c4011818a 0x25d201ac6670043) (w 0x1262052c2b109a6 0x135a056c46d021a 0x1a8c33c40c5862e 0x6062ee813882f3)) (q (w 0x1da2052c5110149 0x32a20c1c10d021e 0x7a6227835d1946 0x17e4352884510e5) (w 0x4444086a1110e 0x5745d741eb9116 0x18c417c82510faa 0xa2c14c8a850d26))) (q (q (w 0x21e42d688390aae 0x57633386790b72 0x7b63ea8abd19e9 0x7b404386890c79) (w 0x82c2ac815d0cfa 0x20e42dc88791bf6 0x15bc248801106de 0x7ac333848d0cf2)) (q (w 0x1e143b084930d06 0x17e02f810d0eaa 0x21e3ea8abd1829 0x35ea0aec2fb000d) (w 0x154c3208639082e 0x66c43f85ad0bce 0x225435788391116 0x17602e81d28337)))) (q (q (q (w 0x13142688dd515c1 0x6fe1978819037e 0xacc00384d317a1 0x199c2328d1683a7) (w 0x7d6258887883db 0x22040fa8ae7025d 0x221c0e9887d0022 0x1aac43f412f8336)) (q (w 0x73e0e78b7283eb 0x22620fec5f90f15 0x3dc27087f701c6 0x10e42328197059e) (w 0x199c4478879110e 0x66c0e9887d03ea 0x4bc35282b3000e 0x29f2097c8951116))) (q (q (w 0x81619081f5947a 0x21f40cd88e3110d 0x21ec008888103a6 0x36c4b1412f825e) (w 0x4bc32c88888337 0x12b43b781be83a7 0x23220dfc6b310f6 0x4bc44480cd09a6)) (q (w 0x148a0dfc1bf0e4e 0x4343aa4217825e 0x75c4db8219892e 0x21ec28583830946) (w 0x22241218819042e 0x6fc43e8837025e 0x85e6bd848e837f 0x6fe0df812f1112))))))) (q (q (q (q (q (q (w 0x86e0e984d31115 0x128c41b8ad11031 0x22240e98a2d10f6 0x87e10d887d025e) (w 0x862110c10d092d 0x145c260881909ce 0x10fc4d587d5168e 0x19b409d87b50852)) (q (w 0x21f425181bf110e 0x21ec6bd83830436 0x222c0978889145a 0x236c6e0421983a6) (w 0x35ec10f82188437 0x1f5a10cc1d31116 0x8642b78b1b097e 0x22240e98a2d10f6))) (q (q (w 0x4ea0dfc1bf025e 0x21e421c861718a2 0x74e0978889037e 0x8664d280d30f85) (w 0x87e4d589db0a2d 0x21ea113c0ef0d3d 0x21943aa422f898e 0x90e2328131181a)) (q (w 0xf1c41b884310f9 0x9164f180511032 0x90c016813515c1 0x298c43282450eaa) (w 0x128c6328465092a 0x4d423c821a826b 0x128c2328495096e 0x21f403587f6826b)))) (q (q (q (w 0x196444584d309c2 0x220c09a86690fae 0x4d60df88730c2e 0x139c07b83170821) (w 0x199c058888118ca 0xdbc09a88890022 0x86e25181bf10e6 0x221a121c69d0f59)) (q (w 0x85c1c180cd026a 0x123a09ac22f1b82 0x3c4003421789a6 0x1a0c0d182e1045f) (w 0x369448c424590e6 0x139c5fc42478bce 0x21cc00883d3028a 0xe7c3aa4249825e))) (q (q (w 0x11941ad81d713c6 0x92600386670492 0x4bc43986d71031 0x92c25282488497) (w 0x87c3a3424997a2 0x27443c285e2843f 0x66c63b86f1042a 0xcdc11a8107061e)) (q (w 0x21d4122821f0666 0x21ec09788731106 0x4451888808337 0x85643d812f10e6) (w 0xc6c4ce421f8492 0x2b842848819127a 0x21cc0c482cf09ce 0x9262328667025e))))) (q (q (q (q (w 0x43c63380c5000d 0x92407b89d31032 0x222c097824510e6 0x50c0b640c5843e) (w 0xfac0cd414382de 0x36c12281410a3a 0x1e1437486f3025e 0x1c07887f70de2)) (q (w 0x36c43d89630cc2 0x3c425280c481e3 0x10e455540c59116 0x444438dd314aa) (w 0x142c57040f190f2 0x15d40434141896e 0xc401b884b10fe 0xdbc3aa80f106d6))) (q (q (w 0x2c40a280f7021a 0x20640a0818914be 0x4444088790dae 0x87c288812f10e6) (w 0x3c6062873d06a2 0x222c07888db1405 0xa3400340c5818a 0x506518887281e3)) (q (w 0x5162ff8b970c4d 0x1edc3a48d2d0669 0x24ca0b7c7b30f46 0xe64336419b80f2) (w 0x38c62b421f837a 0x9261508006848b 0x1a07ac29301e9 0x3cc00340ed81da)))) (q (q (q (w 0x92e14f800681e7 0x1a126c979000d 0xa2c003426d8536 0xa2617a800684f3) (w 0x1a0d4c1a9000d 0x6bc00341ad835a 0xa2e14982bc835f 0x6c2146c2930571)) (q (w 0xc2400341b18526 0xa6617b8006851f 0x1a074c0e9000d 0x2ec4003429b9302) (w 0xa866338006853f 0x1a152ca89000d 0xa4c22b42af9076 0x75e0eb80068567))) (q (q (w 0x1a15aca97000d 0xa4c49142b9979e 0xb2664a8006857b 0x1a165c2930ee5) (w 0x34dc00342ed9a1a 0xaee14982ba85e3 0x1a160c2c1000d 0xafc00342f59126)) (q (w 0xbde4cf8006857f 0x1a17cc39f000d 0xa4c38e42fb8806 0x69e14981a6860b) (w 0x422183c563000d 0xeac00341098526 0xc2e36380068613 0x1a10ec2930439)))))) (q (q (q (q (q (w 0x17c00342938e36 0x1e689800680bf 0xeba187c5f906f9 0x1db218ac1e5160e) (w 0x137c01d432980e6 0x1dc559432b899a 0x16b42d9890111ca 0x1a4433188f90a86)) (q (w 0x134c47b82970326 0xb145ce435785a6 0xa9c0f28aeb0e5e 0x2544385875d027a) (w 0x1ba437386ed0de6 0x23942c18077023e 0x23dc1ab835106be 0xb4c179823109a6))) (q (q (w 0x23ec0de885111fa 0x23e440181950022 0x206c19780fd0cc6 0x19e21abc2b710f6) (w 0x16b4165835988ea 0xd8e55a8aea8597 0x24041b184d311ed 0x23ec2c180770596)) (q (w 0xadc43d881b0022 0xf7a165c6a506a2 0x23921b6c2ab12be 0x198c47c82cb06be) (w 0x78a165c81b01fa 0xdc62be85f90dd6 0x26a42d681870361 0x66403683711202)))) (q (q (q (w 0x4447d81bd003a 0x206c33188f90d4a 0x2c320c3c2b710f6 0xdb21bec5ad121a) (w 0x1e3439c87c70b9e 0x15f42fc854f0f22 0xb2c0c3837d1202 0x65433188f906ae)) (q (w 0x230c47e880301fa 0xadc43d81bd1036 0x61e352801111f6 0x78c12f806d06d9) (w 0x1b41b841e183c2 0x61e27081868597 0x7821abc73113c2 0x1c2c27783450afa))) (q (q (w 0x40c45b81870e52 0xa9c155831d01f2 0x206c46188fd06ae 0x23ec15b887b037a) (w 0x61e40d86570022 0x282a0f0c9b30555 0xd8a1abc1c304b6 0x2744072806f06aa)) (q (w 0x25dc5b185cf171a 0x13ac27a857b12a2 0xd562fc84391732 0x98c1aa877b14a9) (w 0x17e42bd8357190a 0x130446f4355862e 0x11040a6435780fa 0x9e41448248829b))))) (q (q (q (q (w 0xd8e1e980e68513 0x16741e2838d05f5 0x33621b6c2f90a56 0x15415a82fb0ca2) (w 0xdc617c83c5079e 0x240c08381bd1611 0x9a42b7836d124e 0x5341b885b71112)) (q (w 0xd7c30b84ad098a 0x1f721b6c86b0cc2 0x1fb41b68363093a 0xf1c032835700a2) (w 0x5341af866105f2 0xd8e25684c50c2e 0xfc23d81850e75 0xbe446f81af01e6))) (q (q (w 0xdf611582ee807f 0xa6434782731a61 0xf3442f80f1049a 0x936444886b0b7a) (w 0x2bb20fac1f510ad 0x56418787950246 0x1f1c37c87890f46 0x27642fc87cb0f8a)) (q (w 0xf342b785ab124e 0x2224126893703ea 0x23cc46e892f144e 0x100407f8321123a) (w 0x105423d83610cc6 0xf5c10784e514f2 0x1194251886b1066 0x204428884b709ce)))) (q (q (q (w 0x240c47988db123a 0x48c0988b828247 0x240c23288f30946 0x24dc59a8a7c8247) (w 0x1fb42af85af124e 0x217c1ab8051144e 0x237c1c583c7078a 0x24ec33080ed03ae)) (q (w 0x23cc25184dd07e2 0x4c623c84e71206 0x3fc03289b31725 0x29e44198415078e) (w 0x11e40988b830fba 0x23cc251886b01b6 0x48c098c4b71206 0x12dc1f887dc8247))) (q (q (w 0x1a41898c0482b3 0x1e143a486f1023a 0x3744b4406994aa 0x83e32e86e283eb) (w 0x24ec06588db1681 0x640f6849d09a6 0x134c46484d1098a 0x6424e80cb11b6)) (q (w 0x222126c4d1098a 0x16dc5ba802d06ae 0xd7c66c85c1078e 0x119449d865f123a) (w 0xf1c5ba848a861f 0x11941af8cd90627 0xc4e23c831286af 0xc3a103c2071171)))))))) (q (q (q (q (q (q (q (w 0x19140c683571192 0x29e40f685031a2e 0x129c0c6803b029a 0x134426284d308ca) (w 0x196449341ed849a 0x7b454384d31252 0xc3e23284a71042 0x20cc44483210f51)) (q (w 0x14443b88c9123a 0x2a1c12684d30222 0xe0c24e81ed019a 0xf6a187c30f094e) (w 0xe0c232831312fe 0xc4c26984d88627 0x1164281830f03ba 0x21ac0f684a7049a))) (q (q (w 0x129c18781dd0626 0x7b45438459049a 0x37fc42c41dd8a06 0x17dc4b580570626) (w 0x116412684d303ba 0xe0c2538503093a 0x39a02bc1ed019a 0x7b4543805708de)) (q (w 0x15e26984c509a2 0x2e220eec57f0cd9 0x128441084d1098a 0x183c2ad41ed88ca) (w 0x17a42d7853a849b 0x2d84482430f86ba 0x22b4170c2e105be 0x259447d4313856e)))) (q (q (q (w 0xccc39f89770022 0x8a40d84357862e 0x331429d847b0072 0x2f82114c6450c8e) (w 0x24043f0845b0a1e 0x27843a08b4913ee 0x21ec0c981b1052e 0xe36346865686bb)) (q (w 0xe5e1af85b30a86 0x36c1cb803906b9 0x30c11486790022 0x16cc1af82e1073a) (w 0x240178cbe86bb 0x441ae821d1376 0xd7c2d9839d0186 0x110c1c3808c86bb))) (q (q (w 0x1a341fd80150406 0x6bc33c853b0ef2 0x26ec323865108ce 0xd7c17c85b319b2) (w 0x27f2046c39d0186 0x1a3448282650bb2 0x33142a186790baa 0x30c046822f0496)) (q (w 0xd7c2d9832f073a 0x33141c68678811b 0xd7c2a1839d0186 0xfc426740c38b66) (w 0x32fc1e783cb060a 0x22b41ae801103e6 0x234061835f030e 0x150a046c187115a))))) (q (q (q (q (w 0xf3a061c5b70352 0x22b2132c5af17d6 0x14d42c7435d830e 0x240a1c6c33304aa) (w 0x165c381439796f2 0xe7e1f884e48733 0x2dea1d5c2571805 0x179c31443af888a)) (q (w 0x28621d9c4e51ab2 0x1b8a1dec5af03e6 0x35821ebc6330fb6 0x240a1ebc3d703e6) (w 0x19741eb408d811a 0xb404483bd0c8a 0xecc23384cb19b2 0xfc422c845b0886))) (q (q (w 0x16bc1af83cb078a 0xf5e26583b2877b 0x33606685af09ba 0x18fa1efc4d31139) (w 0x336205ac529016a 0xd7c042802d0212 0x7c60f881b08213 0x150c31986810dc5)) (q (w 0xd7c0168039079e 0x1b8a1f2c8db0b5e 0x236c3d883e5046e 0x2a940f481b0846f) (w 0xf3c0178ca90b5e 0x12dc272839f1952 0x15c1c480cd046e 0x19741de85af06be)))) (q (q (q (w 0x2f840f8863a819b 0x2f3401c841d197e 0x7fc2f38c1d0576 0x16bc1af820f0996) (w 0x33432e8903077a 0xe447f86e28073 0x1f6a01cc65d06be 0xd7c05286ad0452)) (q (w 0x1a8431b41b18b5e 0x10740d88a4f0bce 0x4465f839b0772 0xd7c1de80cd0072) (w 0xffc27240398b5e 0x874328807f061e 0x69c1828cd903fe 0x16bc1af80390012))) (q (q (w 0xd3422181a48073 0x1ec423481130566 0x1782066c5af06be 0x2220d2c0150886) (w 0xf1450c845b03e6 0x3ac1a5834f0796 0x6943d880cd19b2 0x16bc01c84df099a)) (q (w 0x42413240cd86be 0xd7c01c84cd019a 0xbb41ed40398b5e 0x13343288113034a) (w 0x1ec411784df19b2 0xd7c01c82f90b5e 0xf1422c83b2819b 0x1ec41a583d507b6)))))) (q (q (q (q (q (w 0xd7c01c82f90b5e 0x113c36740cd819a 0x194414d4109834a 0x424066411385da) (w 0x16bc01c811306be 0x4ec32c83a0819b 0x21f46a8885a8213 0x69621481090fc6)) (q (w 0x13140d284e30119 0x116c66c80db0996 0x1914068852b0d9e 0x1ec42d7811307c2) (w 0xd7c01c84b705f2 0x6961b780cd08ce 0x244428e894312c5 0x92c2a141a7811a))) (q (q (w 0x1a0d8c6790c66 0x1840d280c30c6a 0x1b3c32281b100aa 0xbe43d8811307c2) (w 0xe4066846719b2 0x2442030c35f0b5e 0x3542046c08d13ae 0x47c5d986f1170a)) (q (w 0x10a406d84c5011a 0x6c425b80d10a56 0x119c66c86cf0c8a 0x1841e5807f00ca) (w 0x16bc08980cd07c2 0xd7c01c82f90f62 0xe2c5ba83ca80c3 0x1841258a18811b)))) (q (q (q (w 0xe4066846719b2 0x10a408440398b5e 0x1e42658bee80c3 0x113c01c84a300c2) (w 0x13841eb40618886 0x42632e80c2819b 0x2412089c35f0bce 0x10a428d811309e2)) (q (w 0xe4251865900c2 0x24144ae81f68227 0x6a406188ff0c6a 0x44c3c287390cba) (w 0x1841df85af06be 0x18632c80390946 0x44e251889d16a1 0x18601c84ad00c2))) (q (q (w 0x44e01c84ad0225 0x179c32c83a10c31 0xed20d2c11309e2 0x6c601c84a30bce) (w 0xe425181a50769 0x13e445e41a58bce 0x197415c89291462 0x179c0d281b10cb2)) (q (w 0x4240d2c11306be 0x33942a8410986be 0x1eb438789eb03c6 0x16040de866d0f6e) (w 0x87a0d8c87b11f6 0x196449441e98b02 0x50444041f183d2 0x6c403c81f1037e))))) (q (q (q (q (w 0x24642a181930212 0x128c2d7835f034a 0x18608980610072 0x2ec05f817d0661) (w 0xa1403e83c900b6 0x22240de86d30fda 0x150c251890309f2 0x363c49385af06be)) (q (w 0x18401c84b10012 0x24636898c8013 0x240c2568911073a 0xe425184b100c2) (w 0x263463689028013 0x18448884a3073a 0x16e01c84ad0962 0x9dc19e83b70c7d))) (q (q (w 0x426488830905de 0x1b4c1278baf0fd9 0xcec19c81bd0c7e 0x92444482ef067a) (w 0x42446f80f309f2 0x12b43d8800900b6 0x1844818d8f124e 0x194c01c84b10946)) (q (w 0x2222004c5af1432 0x1e1427c86f11b5a 0x13c4636851b1176 0x1fb421484a31206) (w 0x12b425880611222 0x2601c800908b6 0x12b448884a31585 0x16e01c84b100c2)))) (q (q (q (w 0x1e141b786f11a8d 0x41c084c517090a 0x240c1af85af00b6 0x18425689110946) (w 0x325a089c0390962 0x14520a0c1b5037a 0x1bc43c2842900b6 0x44c22d87ed151e)) (q (w 0x41c00481a91112 0x12c448884a31206 0x2601c8061095a 0x16e3478d270531) (w 0x38c586880d01f5 0x145c3c286d51a0e 0x204432580e309e2 0x23fc270853b0326))) (q (q (w 0x24442d7835f0bce 0x12c40308903095a 0x1b8c00480390946 0x2401c84b100c2) (w 0xe626a89108013 0xeba089c0eb0ded 0x404084417d80fa 0x7bc493410989e6)) (q (w 0x240c4888a330a56 0x135426f84e10786 0x1064075811311b6 0x2bc041807d10ae) (w 0x2be004893706be 0x236c1e181091205 0x24441af80eb0226 0x2d5409f410989aa))))))) (q (q (q (q (q (q (w 0x244446d89030202 0x33c42f410189aa 0x42408080db01de 0x2449b84d51222) (w 0x3602067c7ed00ca 0x2bc0674109887e 0x42448140cf9066 0x36c07788df011a)) (q (w 0xf0448881130202 0x33c0a683bf082a 0x2449b835f1066 0xf7405787ed00ca) (w 0x10540a38166811b 0x109c3088142819f 0x244421f89c88203 0x167408084e70a0e))) (q (q (w 0x2449b835f078a 0x237c1c380a901b6 0x275a080c0eb01de 0x12b44818911087e) (w 0x14406781010946 0x3ac07788df0152 0x194004893701b6 0x23604680af0fda)) (q (w 0x2a63c286f11b59 0x33e3c286f11925 0x24dc278843f0a36 0x240c3f680650012) (w 0x2bc26a891111b6 0x24195808d015f 0x3ae27086e2811b 0x236046814b015d)))) (q (q (q (w 0x204407180651aed 0x41c1b440af811a 0x9ac42f830905a6 0x222442b80850352) (w 0x301c0328009126e 0x2f2042c0af1176 0xbbc1be82750142 0x187c0ef40bd82ee)) (q (w 0xc240c981bb0086 0x147409f8833017a 0x2c17c8089077e 0x234032835f0f62) (w 0x2140578009126e 0x1b9c4a5804103aa 0x10e03386ed0e16 0x10640418ce10fd9))) (q (q (w 0x2e2c2b580410086 0x2449b892f11ba 0x23440880e101ba 0x1946bb8065019e) (w 0x10427c81be8083 0x1b8a020c0af010a 0x4c424b8383183a 0x32c48184a3073a)) (q (w 0x236c251835f05f2 0x2dd2021c0411206 0xb402184190246 0x10448188db0946) (w 0x1060468009073a 0x24dc269836d1275 0x244402b800900ca 0x106403e87ed0082))))) (q (q (q (q (w 0x922016c009005a 0x10e2a084870cc2 0x10c01783630831 0x19543288a330776) (w 0x13442698cd91276 0x12b449b835f005a 0xb602089110012 0xbe4017c4d30dc5)) (q (w 0x2444256835f005a 0x13dc57e402d8082 0x3b420c40418642 0x10e00488db03ae) (w 0x134c0738387007d 0x24262814d078e 0xfe256802d06be 0x3cc23b85df11bd))) (q (q (w 0x88c1248309000e 0x1e1fd85f3090e 0x3cc23b856111bd 0x1a4460e82490612) (w 0x2d0c329800700cf 0xd7c2db81a90186 0x69a003c02d0012 0xf2c1b8838b0852)) (q (w 0x36c079847711be 0x19c24382490612 0xb4004835f0f62 0x1fb2033c3fb007e) (w 0x10a4222851d0152 0xfc48880071112 0x1f453883c880fb 0x17cc46d8c1d1206)))) (q (q (q (w 0xd7c03381ad0496 0xfc488802d0012 0x9b450c406787f6 0xdbc6e3407d8ca6) (w 0x14744a0877a8107 0x24dc48889270852 0x21404183c8810b 0x249c46d857d1206)) (q (w 0x14ec2a1852b0496 0x24dc1af807d00ce 0x222401f802d0012 0x238c4884067800e) (w 0x19c2ce8927126e 0x20ca03ec009007e 0x48c0de89b70082 0x236c2518043045e))) (q (q (w 0x1674493807d1206 0x1c44480670ade 0x24dc1ce803f1222 0xbc48840078012) (w 0x1984003402f800e 0x2d3c08b403f9276 0x1c413480f70c4e 0x22243f684970bf2)) (q (w 0x10a42228415124e 0xf1c2b7859d0b6e 0x36c60e83830796 0x24dc1af88db0946) (w 0xb601f802d0012 0xbc01681d11205 0x326c01740418ef6 0xaec4938009126e)))))) (q (q (q (q (q (w 0xb4481803f000e 0x2b82016c04112ee 0x26943e182190d36 0xfe2818726805f) (w 0x3142020c0470d95 0xbe263887b005e 0x11e32c84e11115 0x6b42148c550419)) (q (w 0xb046bd802f0276 0x130c325864f0cf6 0x18142f38553161a 0x85c43e8839110e) (w 0x196444582fd065e 0x85c0e9887c80cf 0x1f432e806680fb 0x132c01740679b82))) (q (q (w 0x21cc03586591116 0x85c43e888300ce 0xbe09a80470fee 0x13742fa84cb0075) (w 0x12942328bb50077 0x11e01788890cce 0x2c4033c50b1af5 0x2ea03ec02f1112)) (q (w 0x17c0438749050e 0x221c1a880370062 0x15bc07980690e7a 0x1d54146887d0fee) (w 0x17426984e10cf2 0x37ec07b81eb021a 0x82c03380d10932 0x220c023887900fa)))) (q (q (q (w 0x4bc439801110ea 0x222433384a508ca 0x442018c683005e 0x2a8c5b582cf0016) (w 0x16b4018866708ca 0x222425284cb1752 0x2cf43fb400b805e 0x4bc43982270542)) (q (w 0x33b201bc02f1112 0x2c44384391332 0x4444084f7006e 0xbc444812f10e6) (w 0x21f443c80311032 0x336443f400b89a6 0x86c27b8037011e 0x2ed402b888710fa))) (q (q (w 0x21cc00888810016 0x199c2528465025e 0xc440c802f1112 0x139c51e8b468017) (w 0x1194333800b01a2 0x21cc01888190636 0xbc44484a5025e 0x3624439400b937e)) (q (w 0x199c232849901ee 0x21f426a81a3094a 0xbc444812f018a 0x31443e803f0016) (w 0x2e01788890016 0x21ca018c74113f9 0x2c43d812f11a6 0x68a01bc02f1112))))) (q (q (q (q (w 0x2224097803709aa 0x22244248683005e 0x8544444037805e 0xdc43e800b005e) (w 0xbe21c8af68017 0x1e8c3d689770289 0x76c10040378f66 0xa9c02482a8807f)) (q (w 0x1f740088aca808f 0x17e27f87dc80bb 0x1ffa033c4f90015 0x3fc0a94069820e) (w 0x11fc36488d080fb 0xe9c00f80408107 0x40c35e401f8762 0x192c349404181f2))) (q (q (w 0x179c2d686a10a7a 0x2402042cde71572 0x21e00888fb157e 0x1bc438789b10105) (w 0x754146408d8e92 0x23da057c32f0153 0x6f40ea84d3010a 0x21600888fb015e)) (q (w 0x2ee03b8a6d09dd 0x134c47b8009144d 0x21a46ee40c3815e 0x1d1456e84e11006) (w 0x2ec386870b0dde 0x64c06188e509de 0x23ec46188fd010a 0x2cc406340858022)))) (q (q (q (w 0x47c08c8a7f00de 0x2a061c6ef1356 0x32e04280c58172 0x278401840cf85c2) (w 0x33c27080fd052e 0xd62018c1930196 0x1a846388b250c8a 0x264c47c40cb8b76)) (q (w 0x21400580310196 0x21c456403186ba 0x216018800b030e 0x212065c9d50d31) (w 0x17e401940cf8172 0x22b418983568067 0x240404280cf030e 0x6a400540318062))) (q (q (w 0x33e06a8800810b 0x239a068c8371065 0xb448e406180c2 0x2ab4558862481ab) (w 0x1592077c5f90afa 0x29e207ec10719ae 0x249a080c4dd0996 0x1eb2084c57b0b22)) (q (w 0x16c44d141119916 0x288400882908227 0x48e341834900ae 0x375c42e80111441) (w 0x4be1a4800b0eca 0x31e431f8253129d 0x26e434c84e70bee 0x254439c873f0f96))))))))) (q (q (q (q (q (q (q (q (w 0x21040de8317055a 0x1ab41a285b90f06 0x116432c886b0022 0x1de4083812f073a) (w 0xd2400581910832 0x4c6269886e825f 0x2b92091c3490246 0x37b40984135868a)) (q (w 0xac409741318692 0x10642d68cf10ed6 0x4c40918bc9069e 0x48c3bc84c910d6) (w 0x27e42e141238692 0x21ac20c8ded10de 0x4be3bc83491a1e 0xe743b181910269))) (q (q (w 0x4451887828263 0x4c44208d0f10d6 0x4bc09187990692 0x446eb87828263) (w 0xc043b58a21025e 0x4bc0ea81310eca 0xadc51888408263 0x2c09781230f32)) (q (w 0x21ac00887830262 0x3782097c3491a1e 0x10641a78bc919e2 0x2a098c56f025e) (w 0x443c185830562 0x1ec43b2813110d6 0x15bc678876b0692 0x10641a78bc9025e)))) (q (q (q (w 0x16b467882a28263 0x4bc5e4834f0832 0x199c6fe8cc0826b 0x4fe008820908ca) (w 0x2e436881bd0015 0x4fc3bc83750262 0x16b41a78bc919e2 0x1d9400887830832)) (q (w 0x4d409783490f62 0x21045b4838c8173 0xb4c14782fd0036 0x1d244d5824914fe) (w 0x1edc3da837301b6 0x2c06b841b1b0a 0x21bc0c58c710f06 0x1ec43b286590cba))) (q (q (w 0x1e6409780b911be 0x2f241a4818f0246 0xd3c3a7841906a2 0x28d43cc40b98686) (w 0x1b843b1847d09a6 0x31b43cc41238172 0x48c420877909a6 0x343a091c76b0016)) (q (w 0x4be3b580b90dc2 0x21ac35085bb0d01 0x48c3b58419025e 0x28c40528798825f) (w 0x330c43580110f06 0x2104091812f0ef2 0x2f0446f40a58ed6 0x28d2091c0a5056e))))) (q (q (q (q (w 0x1b843b1839d0602 0x134c3cc800b0172 0x1e432e8a26825f 0x644097834511be) (w 0x134c3cc80b90dc2 0x2943b581230016 0x314c1cc8764814b 0x1d3c27c800b144e)) (q (w 0x106405c8343069e 0x48e3b584d30f32 0x48a097ca270015 0x1dac03c801b0cba) (w 0x1daa091c76b09c2 0x232c3bc413189c2 0xd1402e80b90e7a 0xf6c1f081230fba))) (q (q (w 0x1e640c880a507aa 0x206a02ec76b09a6 0x1f74098805d01ea 0xf541f083db0246) (w 0x31b43fc405d814a 0xf6c3b5805d0ed2 0x138407a4123814a 0x16ec097847b01eb)) (q (w 0x1a8434084a50b5a 0x36146298d22825f 0x2b6c24b4131944e 0x2f643da80f71356) (w 0x10a44e441358cda 0x2e541e2806509ce 0x162c5658d230eb2 0x1d8c09a856f0ae6)))) (q (q (q (w 0x36c098800b05e2 0xf6c1a5834f14c6 0x4bc46f83d507c2 0x1e6420c80a5069a) (w 0x1de43b580b909a6 0x1d3c03541318246 0x1e6420c812f11be 0x6c02e876909a6)) (q (w 0x1dac091877909c2 0x6e05c80a5069a 0x15bc2c580cd0ec5 0x4c425187650036) (w 0x4bc46f83d507b6 0x48c3bc84d30f32 0x2e43b580a5069a 0x2343db401b8832))) (q (q (w 0x361406b878301be 0x2c48c81930ade 0x44c2f38541057a 0xd0c1a7874f0832) (w 0x4bc46f8ddf0172 0x1de426987990832 0x6c02e87690246 0x2e43b580a5069a)) (q (w 0x128c07a8a6280bb 0x1de400d805d1a46 0xf6c3b580b90246 0x6e05283d507c2) (w 0x2c3a02ec5bd0015 0xadc005408d94ca 0x33622c814c814b 0x56206fc50b0a59)))))) (q (q (q (q (q (w 0xf4c34d40f5882a 0x48e00482028227 0xbea097c57d0755 0x1ec43ad4131831a) (w 0x2f60ae80bc826b 0x2d209fc15d06f9 0x1a4402d40b588ba 0x50e2dd800a80b7)) (q (w 0x2a0a2c2810015 0x16fc00541478b6a 0x5362d8800a8297 0x2a0a9c59f0015) (w 0x169400541598b6e 0x61e2d5800a82cf 0x2a0c5c2830015 0x204005418d84e6))) (q (q (w 0x1ee03d800a8103 0x2a03fc07f0015 0x72c005418f8392 0x6960e6800a8347) (w 0x2a0d3c1ab0015 0x7540d9400b83ee 0x6ae0ea85c48353 0x22a044c1d50111)) (q (w 0x754145408b83aa 0x6ce30b81d88363 0x6a0ddc0850a7d 0x5340dd41bf8cc2) (w 0x2240a880b48393 0x3141e7850f078a 0x2e42dc84590966 0x10643568011037e)))) (q (q (q (w 0x2d60df80c48113 0x375c1a28c6d0ed1 0x443c18191016a 0x1d946eb80c482a3) (w 0x6fc0a887990112 0x237c23e80110f06 0x2d605a88de8113 0x6c39e8a770549)) (q (w 0x443c181bd0172 0x1de405a881b0ed2 0x2260df88df0112 0x248200dc01b0cb2) (w 0x17a05ac92f0022 0xd942a1405f8a06 0xaec37140b98bd2 0x7b445941519206))) (q (q (w 0x2aec50a801a8323 0x1674295860f082e 0x6fe1c486690ab6 0x15ec03b82671885) (w 0x14ac0d38a688397 0x14463241a782a6 0xdbc07741cd8716 0x297c08784e70936)) (q (w 0x298a077c4650cce 0x82c0b641d186d6 0x99c0ab41d3892e 0x2ea4054814282af) (w 0x326402a8c6483ab 0x766333801108ca 0x49409380a70111 0x1a62044c16902da))))) (q (q (q (q (w 0x1c1a053c3190c06 0x227a092c06d0332 0x20a093c26702c6 0x1cac4f086ef0e82) (w 0x494364812710c6 0x239a041c2670afa 0x15e42bf890f0012 0x2fca092c909137a)) (q (w 0x2445441278826 0x68c62341699182 0xbf434941db82ce 0x1eb44f58b3283bf) (w 0x5400c801a83d7 0x2142a1400f801e 0x375c4944015829a 0x7b6268800e8033))) (q (q (w 0x286c2628b05001d 0x7b20bdc4a102f6 0x128458281f1898a 0x1314283800e83e7) (w 0x7fe3648b4a83ef 0xf42101c79b11d9 0x32b41e842099a9a 0xc5b181fe8417)) (q (w 0x83e051800e83ff 0x5c00680130035 0x4e1fb8486801b 0x5e295859d1471) (w 0x68210ac2791525 0x20bc02081150df6 0x1b40128a488083 0x85e0878c9e804b)))) (q (q (q (w 0x106210cc0730529 0x367a10dc07b0102 0x132c007421d9452 0x2140a6800a843f) (w 0x8a6086801a844f 0x306211bc3031809 0xfc41e2424b834a 0x93e1ad84a30712)) (q (w 0x2fa132c14d1895 0x2fe0b88093041e 0x24c05f844b001d 0x172c54f40938316) (w 0x2ba419189d08317 0x25627a8094841f 0x9b63a486d518ad 0x2e62049c1710125))) (q (q (w 0x9ce27a842b0c02 0x9d63c287911689 0x357a11cc2390f55 0x25dc512402d805a) (w 0x10ac27a851b0ef6 0x27f4061874684ef 0xce01989fc8503 0x4242b880d511e5)) (q (w 0x50c5d440d5924e 0xa0e0a9853c8287 0x44e06981130fb9 0x2182143c509001d) (w 0x198c680428b8a16 0xa3e2d68ba8851b 0x32a148c4ab111d 0x199c14840cb8bf2))))))) (q (q (q (q (q (q (w 0xa5641b882a8523 0x20ca14bc1c11065 0x69c00d42a180fa 0x69e23286691906) (w 0xa8e1c08b310239 0xc52158c6691905 0x28ba159c70b0eba 0xca41ca42b789ee)) (q (w 0x1e3c51486f10b9e 0x2d943c287a70f92 0x38c2fc8a550186 0x237449788f30872) (w 0xaee2fd837e8573 0x249c197802d0571 0x2444408893701aa 0x20cc07b8a0e8573))) (q (q (w 0x23cc21c807d1132 0x81442b42bd81c6 0x139c07a83cd1066 0x128c5ca81870bea) (w 0xe3c2328669057a 0x244415c8937032e 0x81627086e31022 0x2e540c3824f1705)) (q (w 0x81610286e2849f 0xbcc11582651239 0x10ec3f68c210cc6 0x3ec0a288990852) (w 0x38c03e8833065e 0x8ae00688f31022 0xb6c0bb81210279 0x8ec1948af30fda)))) (q (q (q (w 0x1e143bf86f10dea 0x71407188dd125e 0x30840bb8d8a8243 0x48428e843b0fda) (w 0x1f4419832f01f6 0x24bc06187c90e6e 0x3e400680e311ba 0x23cc408822b01ee)) (q (w 0x127c1798b1c8243 0x17b407b8c1d024e 0xc34193832512ae 0x3ec0a28b870242) (w 0x38c03e8833065e 0x48600684651022 0x2e0c0938643093d 0x3dc26e8c1d0d26))) (q (q (w 0xc944ab82f30bda 0xcbc07d830d064e 0x3022115c00d08ca 0x132c0808bcd142a) (w 0x48425184dd00ba 0x2044071807d1066 0x244449386e3001a 0x284230405d840a)) (q (w 0x295c533863f04a2 0x1f60b381a30c12 0x127c0da80f703c1 0x36d45c1838f14ae) (w 0xbcc61084dd183a 0x19a4232822b00fa 0x51419780fb02ce 0x204412780e3001a))))) (q (q (q (q (w 0x38c150820500ba 0x17627086e31022 0x1f626f84cd001d 0x2d2a02ec05d0dc5) (w 0x3e403786c902c6 0x2264136811f0722 0x1e1437887490872 0x40c0ff40a194aa)) (q (w 0x1ce40728317186a 0x28452a87850e92 0x244445d893711e6 0x174016892f11ba) (w 0xb140648a228143 0xcdc44c811f046a 0x38c1998245027a 0x24bc14040c985be))) (q (q (w 0x38c45d82df11ba 0x23cc488805d1022 0x8cc218820a80bb 0xccc11f851d0e96) (w 0x1d1c3c28a0d166e 0x1bbc378895112ee 0x29fa072c3170dce 0x2cc43a38bf71356)) (q (w 0xc5c166833314a6 0x4f6270893a8243 0x357a02ec0eb00b9 0x6c4050805d0012) (w 0x12840bf80e680bb 0x3ae006820c8143 0xa620a2c00d0649 0x341ed4167801a)))) (q (q (q (w 0x68e006827a82ff 0xad20d8c00d14f1 0x342a941ff801a 0x82e0068370840b) (w 0x16a05ec00d0179 0x3409f405b801a 0x4060068100827f 0x172006c00d0111)) (q (w 0x2fb202ec6e309a6 0x16542fc81bd146e 0x83616781968113 0xb7c019422b88ca) (w 0x1d413480888067 0x8d633185a28467 0x1dfc11dc5f70565 0x173c38c424596ca))) (q (q (w 0x946252805c849f 0x4bc12b81b9146d 0x6e45cb81e4825f 0x996008898a8373) (w 0x2022136c0a500b9 0x1d24064827b89c2 0x1bd421c86f1119e 0x249452a87850daa)) (q (w 0x19e2064c0111242 0x3241324299828e 0x832064c0111166 0x119421c889901ee) (w 0x1fea106c05d0cce 0x996270800306aa 0x172445a83170195 0x83407182648543)))))) (q (q (q (q (q (w 0x32421c857b0542 0x836136805d04a2 0x138440782df0501 0x22e44ac892b11b2) (w 0x2512106c26d041a 0x15ec150894d06aa 0x1ae414c8d6d0872 0x17433380c9041a)) (q (w 0x326136851104a2 0x2b40bfc0df02fd 0x199c44840ad8516 0x446e884650872) (w 0x99607b822a841b 0x9b633381bd03c2 0x2564008892500ee 0x8343d042a1841a))) (q (q (w 0x94402e80c90542 0x200401988aa8193 0x4447584e1014a 0xce06488f100ba) (w 0xa64106c0a50d71 0xcc47a865f11d2 0x17428882510cce 0x27b405840338192)) (q (w 0x65c39a850b0f1a 0x208c11580f7138a 0x37441288667039e 0x4447585f90066) (w 0x1ac406488f100ba 0x99461a40338192 0x242418b8b210e72 0x51c14c8179130a)))) (q (q (q (w 0x243c6b286670022 0x174128803309a6 0xcc33f805c8193 0x9b448440c98192) (w 0x51e269886d0022 0x19fa0bcc50303d9 0x1740198251028e 0x1ac2064c0c900ee)) (q (w 0xcc06488e709a6 0x199c232803a8067 0x73c40e803b8956 0x29445988af0bf2) (w 0x29445e40c98022 0x52c1068680828f 0x3243308146839f 0x52c25580348193))) (q (q (w 0x105405840358192 0x132c0cb81350362 0x446dc80b189ba 0x32602e80330296) (w 0x199c232810108d5 0xcc02e85f90956 0x17401980350192 0x8402e8033039e)) (q (w 0x1740a584ab0cce 0x2c46b640218066 0x198449c805d0296 0xa52010c0210066) (w 0xadc57a40358022 0x1a9405440b18b66 0x2c401a40c98cf2 0x3241ce82070076))))) (q (q (q (q (w 0xb2a01ac6670956 0x1c5469f8b310332 0xc740de8003032a 0x15f42fc826f063e) (w 0x139c07b8ba28077 0x2c64a885d3138a 0x236c01d88971025 0x278c4998663123e)) (q (w 0x12ac15b883508ca 0x4449480b10e4a 0xcac409403b8cce 0x11942fa803b01c6) (w 0xadc41a84ab0cce 0x81c01a80111252 0x84019805d073a 0x261c4478d64806b))) (q (q (w 0x12ac333803512ea 0xce330803300ba 0x8601980af0041 0x51c019c4a50285) (w 0xd602e80210cc2 0x78201dc8371039 0x1374071800f1532 0x1dc27084cb100e)) (q (w 0x185c1a28667123e 0x129423280350042 0xd40de866300ba 0x1742d6828d0cc2) (w 0x8435786810042 0x2c653d803580ba 0x2c42d68ba91289 0xd4010805d094a)))) (q (q (q (w 0x1b24273808c806b 0x3e403781890242 0x3944ab811f01ee 0x19840e28933062e) (w 0x20d40568da4811b 0x74440986d7099a 0x36c071873d0cc2 0xc2528667011a)) (q (w 0x1ac433f80111316 0xcbc05484a50286 0x8419781d4811b 0x213401a805d094a) (w 0xd402e8021011a 0x244fc8994806b 0x17401080350cc2 0xc7c0db85208043))) (q (q (w 0xa0a01ac257020e 0x250c617405d8a56 0x840a8408d99e6 0x19041f88ce6815b) (w 0x23ca058c4cb0c72 0x32601089031196 0x24e03280931b69 0x2b449380c91221)) (q (w 0xb4330893b09a6 0x9a41228ce0805b 0x1d62ca843900ea 0x2002006c1450019) (w 0x2b6407880915ce 0x4433084551271 0x3260108657005a 0x3962e886e71411)))))))) (q (q (q (q (q (q (w 0x440108031015a 0x259c50440ad805a 0x4448488e706ea 0x3e601680210062) (w 0x2012080cdd70149 0x324056c0ad01f2 0x2b601680ad0cfe 0xb401080310cad)) (q (w 0x2022072c0e50193 0x1fec052801103de 0x44518880881f3 0x6641f140f981f2) (w 0x20c16a86c900da 0x15f46cb8969020a 0x3e4407406d89e2 0x3940108803005a))) (q (q (w 0x25444e280a48107 0x22bc00889090dce 0x16cc4d040e5820e 0x371c331836f120e) (w 0x242405284b10afa 0x46c03288af0022 0x3504071810701ca 0xb401088f701c6)) (q (w 0x2b4041890f100a 0x20e330802d1092 0x2b633088490059 0x24a2018c0311209) (w 0x3a072c01109c2 0x22f207cc4cb02fa 0xb404180a509c2 0xb40728082826b)))) (q (q (q (w 0x50e270808281cb 0x3940a181ef12e9 0x840168031026a 0x81c08088b881cb) (w 0xc400880e5124a 0x2422072c021005a 0x239a09ac01118da 0x39409a8a3100d2)) (q (w 0x4d6010802d0062 0x1b3a0a3c445001d 0x36c44b88990852 0x2654258835f0246) (w 0x13844ba810709be 0x8401881350296 0x8d2091c02d0106 0xc445a4815f05ba))) (q (q (w 0x1cfc3cf84350632 0x13c41ec8aa713ca 0x4d62be82670bf2 0xcfc59c87cb05d1) (w 0x4140368115148e 0x15f427885f9154e 0x31cc644406d84ce 0x99c27887c100da)) (q (w 0x4d4494406d8afa 0xb401080310022 0x440a1892900da 0x48c010802d0062) (w 0x13844ba402181ca 0xb4041802100db 0x20c27089388043 0x136c04140218042))))) (q (q (q (q (w 0x1984010802d0252 0x2946b388bc8043 0xb2041c0e3005a 0x20c25440a5814a) (w 0x22bc45984f106ea 0xb40648011014a 0x22ac0048a7a8107 0x185c04180a5868a)) (q (w 0xb4424802d0042 0x1b440240838cc2 0x24240838cc70cc2 0x1cdc5228a010022) (w 0xb404180c91942 0x239c0048d6280db 0x1cdc5228a0100da 0x32404180211942))) (q (q (w 0x13c41a9806d815a 0x198400c40838192 0xb404180a4815b 0x2eb2041c0210c2e) (w 0x3246eb802d0022 0x2c0400740a580da 0x12bc26884c503ee 0x1b405280ac81c7)) (q (w 0x20c01680110192 0x20c1a280a88107 0x1b40108617005a 0x38a010c06d015e) (w 0x185431c402d82ea 0x7ec13e85eb0122 0x1304615801a80db 0x1ab4016408388b6)))) (q (q (q (w 0x20e1b78082805b 0x30a048c76f1069 0x197401040a58006 0x11e023810a8043) (w 0x2a62fe84f50d2d 0x1be037802915d5 0x2b661784e7085d 0x35c2cb87fd189d)) (q (w 0x139c15840af8872 0x279c00f87568187 0x32638f8928803f 0x2b2071c2b10035) (w 0xdbc58b40ad8876 0xd440f1841b036a 0x179c6f989190326 0x1edc38780770b2e))) (q (q (w 0x1cc05640e581ae 0x83a039c7b51356 0x289427b84ed14fe 0x41603c8912815b) (w 0x2da461f85130e2d 0x34c123410b94fe 0x48e26e821e822b 0x51a09ac50b1b19)) (q (w 0xb3c091414388a2 0x52e0cd88fc828f 0x23520a8c07911c9 0x142c143415f82d2) (w 0x37c110801a82d3 0x48c1b081b10a16 0x1194251847b0996 0x5f62a48a9e82eb)))))) (q (q (q (q (w 0xe320bac4dd02e9 0x19b20cac10b1b3e 0x1aa0cbc5f903d6 0x3b440981bf11aa) (w 0x2446d84a3045e 0x66601089051266 0x8642e7854b1851 0x2e5c0fc8a0d0392)) (q (w 0x8fc01f8b630ca6 0x1ce44bb8a730492 0x1eb43da82d30e92 0x77403582010f6e) (w 0x23d449988e10afe 0x21418b86170332 0x8410a403f8042 0x76c0e48da501d6))) (q (q (w 0x19a4295829301a6 0x8bc409419b8042 0x22a4494806b007e 0x66448289330336) (w 0xcbc3358c070042 0xc5c4b28062807f 0x5bc4bb82670363 0x19b421c8c4f0f5a)) (q (w 0x23d401f896f1272 0xfe63689330332 0x1fcc1548b630079 0x1d2439c86f1047e) (w 0xc5c33682010f6e 0x57c2cb819a807b 0xf40afc8f512de 0x135402b881311ea)))) (q (q (q (w 0x244c49988e1120a 0xe8c08e403f807e 0x19b439b8a4518fa 0x23d46d187ad0552) (w 0x41c18b89550012 0x90c336416f807e 0x207a0ccc5790bf2 0x363c6d188f50f5a)) (q (w 0x5bc49c81990192 0x84042803f08fa 0x1342e383468333 0x2d8c15685fd0586) (w 0x90c6118a6f19ba 0x1ce43a48107062e 0x1ecc3d187ad1296 0x1bc4133870f004a))) (w 0x962c9866d0f6e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,67),(2,109959283499049),(3,1117018615159128116),(4,16175112393),(5,8560081975006121230376),(6,4503172828855548908593704898429048),(7,14631420108),(8,2040039),(9,1135039063399112893),(10,8892393618947298459688),(11,1139537714687353033),(12,9298194909239469219881),(13,9798992004),(15,446467747433235197410917116260408625373202),(16,53),(17,10331401704357599756293),(18,36574175484932584580325417),(21,515044718053547161499015979150),(22,1121528813467197597),(23,111225640025578960065405001),(24,136903559970902),(25,1139547611097391144),(26,508954591548006441),(27,1697919188905623599),(28,136349978919008),(29,105563720261696),(30,36573917221500656810467357),(31,9298190405642123657281),(32,6003850764434646499378747588927509),(33,1031442525657808948),(34,111225787599515054718165033),(35,6287809451250242389714180560453671),(37,119697749931755494309380155),(39,129659876868988179732037639),(43,15101255881),(44,14462598659850004193286),(45,76473450466218299956371508),(46,1062976521021718568),(47,9150598493086072537208),(48,8892362090996094992456),(49,36573917221516601809444904),(51,12952436776),(52,56630687899713),(53,4464589504579327500317),(54,42540184500305487897926282413381755025),(55,99136086640987943144300549),(57,933481146492128791766153895953),(58,609136323132927121491031826449),(60,16979533911),(61,79723788034088),(62,1687709),(63,110510113611816),(64,79723788017704),(65,72846340893919639237697607),(66,125905154768936),(67,9187559530271441690665),(68,34155954870281757603995656),(69,900795251014271017),(70,436900845800570897),(71,34155954888307702462160927),(72,138549069316183),(73,5030634334698386401216854007021577),(74,508960089576169534),(77,1135044009858662472),(79,515044717463179285298995593348),(80,77380403053824953730343032),(82,1932102520768372756),(83,210013633650735),(84,210014305001551),(86,63477776469384640066498860900929601567),(87,609131486839388890210350211113),(88,633901773822875883871728435320),(89,436900845800726548),(90,8053940326),(91,1121506263210393652),(92,1085495068914720932),(93,463910896545333268),(94,7674714833305776300084),(95,596752993067360545410701729928),(96,67405289081771194986889352),(97,8523364151433089835103),(98,16710533160),(99,14611406631727425749058),(100,1035945570361876582),(101,4169450606599632191550),(102,123709689569481),(103,8412616103307057635356),(104,136350046027873),(105,1085494519158989007),(106,1117019159479066729),(107,206716306792489),(108,70126220906301878401376392),(111,972895730904850567),(113,69823657405502941157277828),(114,626470506182461405080834351145),(115,136354543026296),(116,968361341596360756),(117,12483674284),(118,10000425012),(119,616559429491194665135676121129),(120,12013690932),(121,10000310324),(122,136354408833144),(124,76472528002909975883161735),(125,1157564208629350464),(126,93700827890202296306122839),(128,1121502417000259657),(130,1008874494372872279),(132,1117019159009239113),(133,14943448025054197653570),(136,207265525981246),(137,74962293187207959471120504),(138,9335137995816192131287),(144,32040113216937033827057668),(145,2072782),(146,1035951067718557792),(147,9445818463005751959728),(148,138555177050236),(150,8080642276071874658451),(151,34155991790795351010910216),(152,72544109497576520995094580),(154,64987400612104734696980625),(155,262473514794756239832709087236),(156,32039854985043497655459884),(157,66527433597008),(158,136349978951800),(159,62871669760841433184608308),(160,74962182511230067832856615),(161,119860794826897),(162,106115691282591),(163,9335160505567052185750),(164,4888600521324470866560491344502919),(165,117656066662507),(166,132506789388328),(167,1121506265894813760),(168,1139528366891671624),(169,128108608659496),(171,4169428067158266814486),(172,128108474212392),(174,106115556941876),(175,76170776212891276351053929),(177,1819512527936544812),(179,139100905914420),(180,122609976574111),(183,9298244506562214174785),(186,1139528916714905748),(188,123710025187543),(189,9445818456958974828703),(190,1720432788928733223),(191,7969961827572535935108),(192,2535581007852476998544656895041580),(193,7932964730244871258176),(194,138554573168781),(195,128108608430120),(196,136904097587350),(197,25636462657),(198,132503030849576),(199,96218475716648),(200,1013428126544085056),(202,32156604284807471389720518595174594446112508420125),(203,544997684298965033),(204,9298190405642123485224),(205,1085494519158988840),(206,20871757889),(207,6308741142),(208,6004316231099598000573751083728900),(209,132504104681649),(210,127004801294376),(211,69823915691447919261663272),(212,1026915284114505769),(213,9150666052579047833641),(214,125905692565556),(215,125905155432500),(216,945822764189515471955440443432),(217,61151141169391593008353158916802420753),(220,115463336714119711488811016),(221,8560320698773867495464),(224,6510215199),(226,6912811015),(227,10847144907794660253702),(229,4169428071556514824233),(230,9076770979995601412231),(232,1031443076353261701),(233,4665503919507254166315983365726358),(235,118210989957172),(236,75263602232834390370730121),(238,206716307038281),(239,9445872513899807907892),(244,66527366406185),(247,508963389251969065),(248,1843406),(249,1153054010859249824),(250,51682885214227),(254,508963389251911711),(255,109411407282228),(256,544992733879058492),(257,13577884612119143186529),(258,1139543212245393585),(259,131948912115776),(260,2292174755704676234238833057022001),(261,594281345004101858084899029044),(267,74357129229057803783757959),(268,2271810634803806764752607134236681),(269,1080944184649654312),(270,8194979876983774790013021850050589),(274,72544035579977141976752192),(275,72846230033291969760231464),(276,968361341193601156),(277,9335160518761258868886),(278,9445800424966601416864),(279,10537312308),(281,4169428084751191056401),(283,53174799185892145490108625516121792518),(284,33854018585804027250221100),(285,578520902212261974943650261918575801737224),(286,274853518764904977228000968708),(287,21475369008),(288,1139514613868953628),(292,846774597487591476),(293,74357498236005668642414632),(294,8855477612803018834121),(295,14906689647095226679340),(298,175926222905385),(304,1441220604597739537),(313,463924093235306558),(314,1945612220541706319),(315,56631359037513),(316,12550823988),(317,139103656787996),(319,32040113316021723254153220),(320,32040113216937033827057684),(324,842263300809064500),(325,1031446924644360351),(327,9335174030110769217751),(328,1153058409174196425),(329,1085494519158644788),(331,1116979577060335696),(333,972892981722914868),(334,37783101155916329745883158),(335,869298640253255708),(337,14647975842557651468292),(338,81922609283100),(343,7932780077155946315804),(344,8523395679382683246727),(349,487303127007551872742141177981491244122156),(351,1062975421308510260),(352,71335072983965762107768884),(353,170428396429334),(355,15680241429891399680048),(356,9335097462319832473652),(358,35738289143830),(359,9076770979996205965462),(364,68723839295510),(369,72845455256526777952116878),(373,208923115102268),(378,51512270585850958307763855103338381334),(379,76473007244405440105750580),(382,139101174472756),(383,279807698139001512914401435686),(387,9335083949869669654580),(388,103365100068916),(389,1134989028707237940),(406,13023910283277224443984),(408,130302598029444),(416,153934379589637),(418,136902150586440),(435,252565762797351157964002607108),(436,292766964349321224),(443,794711),(445,57181517570055),(448,1787969188669833225),(450,4868352776762445137906007258202247),(459,136354744418390),(460,36573917189975459418677277),(495,139102583201888),(500,812186592599971412728172576772),(508,9076798001593969721415),(515,108210962388052655999623236),(516,31434469665955660219686920),(517,14906410425567597305885),(525,544975691784421417),(534,4169432582853663203336),(539,138555109081189),(577,1157564208629153856),(609,9445872508951535780027),(631,1333122119449780260),(637,125354929758238),(640,9150598493085333971064),(665,10920981455571303825425),(666,1441187617906696221),(667,8597155631330307121300),(668,153936527171606),(678,76171182117838041390915780),(686,8855139752659871146012),(691,1071984270166769830),(708,28253339670),(710,495453140528144425),(742,13577312605488242360365),(743,25636487227),(744,27716755543),(745,227056735281246),(761,1135039063399170220),(781,8486403099393105141824),(790,3837138962656104988680),(824,508963387641176105),(826,9187586566722210693313),(834,37783101264007120460169245),(846,27716862017),(851,1157557610485874752),(862,1751936540138848260),(863,20804059167),(872,468430991934406694),(875,6510092319),(876,1769972931565568044),(879,3547409),(887,3514649),(888,3547417),(892,3547423),(895,15829089898975860432962),(901,3481897),(903,3547433),(904,14352044320389790793794),(905,6287824307739713380336006716506128),(906,1783483730447679532),(908,1819512527466643500),(912,9076784491345179041942),(918,3837359660480806289416),(921,34156213124698790678741033),(924,3547447),(932,3547457),(942,3481929),(947,14610298737421724516418),(951,712735),(963,19931865126),(969,279805884528897655135197798408),(971,4169401049958750601276),(977,3481969),(983,20805312534),(991,3837283095438648590344),(1005,1153058410315260105),(1017,20804149295),(1018,153936527155207),(1037,16711688244),(1039,206716307120201),(1040,8523409190731657134287),(1051,794655),(1055,66528037576777),(1059,9076811514592278274198),(1067,9150490359409638965264),(1069,544992732268101649),(1076,1823994134915096582),(1094,15681344921750999982127),(1096,4990007617582793113794749319946281),(1107,1080990362527146057),(1124,16913301625),(1133,125908511432852),(1135,1116972980930379896),(1143,14610330271413866733609),(1182,175926223011871),(1183,262463238002875734110222065670),(1185,2892057),(1189,3383639),(1192,3383607),(1197,3416445),(1201,18791194644),(1202,210014305050686),(1209,9445602263833278414911),(1210,138555176222816),(1211,3383679),(1213,6510272574),(1214,1108009218291196054),(1220,9297884160865784561694),(1223,508963939410231334),(1224,9150310206077084893214),(1237,3514721),(1242,4169401061502011752465),(1243,8191327264457543114887),(1248,508963387104280624),(1254,1153060608666992819),(1255,125357748330568),(1260,1720437186975481918),(1268,7382507580),(1269,3383655),(1271,139101106602048),(1274,1108009767241474203),(1276,1139547611097391305),(1277,292768064666386454),(1278,21475369020),(1282,4990007617582793154330995397828649),(1288,1121528813736173783),(1291,74357461270451130555687062),(1299,1026874047126208553),(1301,4169432588350818664456),(1304,56631359103041),(1309,3579091732649990234134),(1311,53331683164191),(1318,6509871135),(1319,138553499181212),(1322,193521630584905),(1325,3837386673830555361288),(1332,1044961022799282309),(1333,35736678293512),(1335,188022595969046),(1337,3514697),(1338,206716307120229),(1343,193520556679241),(1349,175929444278313),(1350,47833655287849),(1354,175929444278289),(1358,12101573072442572193833),(1359,25636487233),(1369,508960089105924104),(1376,53331682820104),(1378,609136625549358438072846942343),(1382,508963389520224297),(1383,34087410778120),(1390,18790817799),(1391,3449113),(1395,508963389251969097),(1397,99136086640987943144554504),(1401,122414069741461539915972614),(1407,59243416400319521383055493),(1412,3837138962656239206408),(1413,24092983361),(1414,9445872513900143747260),(1428,9298194926832661831741),(1429,9298059818841827450941),(1430,1080973869852729385),(1432,218257487486980),(1435,210013231210558),(1437,125359358943328),(1440,136354743689336),(1446,136354744500320),(1451,508963389252026448),(1452,175930249584699),(1456,139102582915100),(1457,20804255763),(1459,9150553421901131186296),(1460,23623114843),(1462,18790735880),(1470,139104864895004),(1473,9150589481488032718968),(1477,193521630584909),(1479,869283249304879120),(1483,25635987503),(1485,309519165997544756919495245870),(1493,170427591024662),(1495,7674638256168252850309),(1497,66527432966152),(1499,19949194611138482535448580),(1501,18858303550),(1502,544992734415757334),(1506,70125593482758460514418760),(1507,9298059812248247607377),(1514,153934379515921),(1517,31433842382078812067364872),(1521,210013231112254),(1530,238052656554043),(1533,9150287690829337731133),(1534,2550390792),(1536,51681409089596),(1539,16644571177),(1541,27716468758),(1545,3837283095438514372616),(1550,139104865599608),(1552,77380144655278989489987729),(1562,20804280342),(1563,27716493334),(1574,9150598490336890331256),(1575,544997683829129289),(1590,6510272577),(1591,1261055729318830100),(1600,9224480049372071608498),(1601,74357461301979076927676551),(1603,4169401061504159391764),(1612,4990042280206309504225031536951430),(1619,10921017483819036778504),(1628,1139528366354800704),(1637,31434764827383183998001190),(1638,1855545175393943625),(1639,2535563670948496279326200072478766),(1641,495453140528119846),(1656,9335137996365948010660),(1657,153936527015953),(1663,99135754568056224505733137),(1668,125354795540508),(1669,9335174030108284944436),(1685,62569327476838052316414088),(1687,1080990361453142057),(1692,153936526999569),(1694,508963385493471254),(1695,62129319518230),(1697,18857902102),(1698,56629211398185),(1707,1035953272043544681),(1710,1080990367828877417),(1716,16979329052),(1729,139104864895072),(1732,4362567702),(1735,127008962584740),(1736,1139536614974398628),(1743,14905446628856040898589),(1748,8781695141198728511496),(1749,62870046294216368882516103),(1751,51682885574663),(1754,1117002668415320073),(1763,468430991934406697),(1766,767554864211920813935112323094),(1768,1080990367828746281),(1771,56630687899689),(1785,1139543212379906212)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2665516 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x12b42ce854d0415 0x136010852b06be 0x6640b780251271 0x9601f893311c2) (w 0x22f201fc02100cd 0x5be010802500ce 0x92432480730e25 0xe64409829f045e)) (q (w 0x119445e893311c2 0x25dc0dc81bd0e72 0x13bc10881930f5a 0x1edc3878077194e) (w 0x5ea0ccc02101ae 0x20d40cc89130d4e 0x185c45e81bd0d7e 0x66606b87b70e72))) (q (q (w 0x23841cc807d1025 0x2db44c441b59266 0x6d448986a703e6 0x1bc40cc892901a6) (w 0x57c03b80d70f6e 0x2414012800911ea 0x164c0cb415f82de 0x8bc52741999272)) (q (w 0x8402b88db049a 0x24e423280ae836b 0x20840f840af8cd2 0x23d405789130942) (w 0x57c0cc8929036a 0x2be0b7890508ca 0x1fbc22e80bd1841 0x51448986a719e6)))) (q (q (q (w 0x1eb437880910ba2 0x6406b82930f6e 0x41c033800911ea 0x840578025117a) (w 0x1342e881048123 0x19b43d681e90192 0x19c04889390b26 0x2bc01288bd08fa)) (q (w 0x164c5de404d8042 0x23d4010810700ce 0x2bc0488939009a 0xf2a012c025117a) (w 0x128c0ac838b00fe 0x136010835f0086 0x42c4fe821d0669 0x42c38c407f862e))) (q (q (w 0x17e401b85cf0b9a 0x1ed44d587ad12ee 0xde21c87b30f46 0x24601084790491) (w 0x25444bb817d054d 0x24416989fd0e7e 0x22aa057c31700d6 0x200405780bd80ce)) (q (w 0x54475865309c2 0x5340cd8cf100c2 0x9404284d30bce 0x2be010804d11da) (w 0x3c4184868b1901 0x14fc14581a701af 0x19a4295815f80ba 0x2004035856f1aba))))) (q (q (q (q (w 0x239c41b84e11046 0x1344768465010a 0x2bc05e84d30042 0x2be010804d004a) (w 0xa9c38087f5038d 0x254456f89ab0216 0x1d1c092857f05ee 0xccc100873f0e86)) (q (w 0x2f60108003062e 0xdbc3a6838107d1 0x37424f87110ece 0x101c5b48a7f01c2) (w 0x26ac052828b0306 0x1ed440e89eb14e6 0x22bc33688370f5a 0x90445a861b1166))) (q (q (w 0x134232852f017a 0x19140cd84d30006 0x8c4169836b06a2 0x194c04882fd02ce) (w 0x179c00a814d19e2 0x203a05ec021010a 0x25dc0c584e10362 0x35a4092c66d0f5a)) (q (w 0x1eb44bb818b007a 0x35a01ec0030cda 0x92c09840d78042 0x19a4295805d01ae) (w 0x1194042856f114e 0x2f401e80d78042 0x7a01ec0af004a 0x38406e84f5026e)))) (q (q (q (w 0x29401b8b69189e 0x10e427087fb1716 0x29cc00180791172 0x19c33687b51356) (w 0x1e8c026852f0406 0x8406b866d0f66 0x8403388ae803f 0x9405e801f09a6)) (q (w 0x89a00fc03d015e 0x840c6818f00f6 0x52c0358124806f 0xf603c89010af2) (w 0x23dc01e80671971 0x240ac8bc509a6 0x7c042852f02a2 0xf6010802500f2))) (q (q (w 0x27ac4d5807f1971 0x1eb43da82fd0e92 0x77404888030f6e 0x32432984e10afe) (w 0x37cc67888f7002a 0x21426985e7029a 0x1e400f88c30296 0x1ee010803d004a)) (q (w 0x1e4480883f07bd 0x7c012803d00f6 0xf62658114803f 0x19ac03dc32f180d) (w 0x85c114849e80ff 0x48c15f81270a16 0x8140ef86430c96 0x208c03f88ab0d52)))))) (q (q (q (q (q (w 0x179c0048061106e 0x186010846509a6 0x3e406f8bd50f9d 0x10c25180db0246) (w 0x8446d84dd06be 0x19a42958ac4815f 0x24941af80430946 0x15bc2c98581165a)) (q (w 0x3fc08c40bd8042 0x2be46d80af01b6 0xc69f827f0ba5 0xdac14580e281af) (w 0x10a421340e388ca 0xe3c28580ab0c1a 0x9e409180eb0276 0x117a08ac0210492))) (q (q (w 0xac40bb8dab0a16 0x6c19887df00ca 0x36c0798bd51766 0x38c2a08307022a) (w 0x35c475852b1b22 0x13844008b8b0682 0x1eb428884650612 0xbf447687b51356)) (q (w 0x1bc405788371046 0x8405e866d0f6e 0x4d41588228822b 0x23ac09181198a16) (w 0x20045c5834101ae 0x5143ef817709c2 0x64c0d681af0a66 0x22ac41b8823022a)))) (q (q (q (w 0x1c3c4d580af11da 0x1eb43da82070de2 0x1194336807f0f6e 0x2be0108061017a) (w 0x36c07c885b0fc5 0x13741af80430946 0x15e010805711b6 0x2bc02b84d311cd)) (q (w 0x7c0128061017a 0x48c23b80de80af 0x8407680f30036 0x14244fa813280c3) (w 0x19ac60340af82ca 0x24841cc8808817b 0x192c160819309de 0xbf42708b0d139a))) (q (q (w 0xe7400280bd0d52 0x165c33687b70e1e 0x7c07280210bce 0x157206fc02500ae) (w 0x35a07cc23f09c2 0x2bac037802f07da 0x13bc270880f0bf2 0x29cc38787ad00ee)) (q (w 0x80c1cc87b70f6a 0x165c33687b30f46 0x922017c39d000a 0x4d40d780f705ea) (w 0x8423281230232 0x2be04e80ae80df 0x3b415782a5093e 0xd44183814500de))))) (q (q (q (q (w 0x2a74575817706de 0x138440787f10f9a 0x9ec334852b00e6 0x3e405e8241005e) (w 0x1dc23288370732 0x1edc39c8749000a 0xe7410187b514e6 0x165c33687b30f46)) (q (w 0x15c01280df0042 0x192c1604005803e 0x120c17e8b0d139a 0x13bc0c9807f115e) (w 0x165c33687b70e1e 0x39448480210bce 0x7c02b800509a6 0x165c0cb402f804a))) (q (q (w 0x106c08683f880e7 0x11941a8828b01c6 0x2bc15840bd8cd2 0x3cc08d801b01ee) (w 0x19a423280db01da 0xe3c09140af8042 0xc1c0a280af00de 0x1cc484852b017a)) (q (w 0x2db43f1882702ee 0x134c17e890f0366 0x19ac03f84e113de 0x1bc439c8077004a) (w 0x1ed453987b70e1e 0x165c33687b30f46 0xbc002801f00ae 0xe645b040058042)))) (q (q (q (w 0x7c03c88c3005f 0x2401281510296 0x2a2c65c4057800a 0x23ba037c0791202) (w 0x4740f38b310096 0x19469581228097 0x25c3f081770096 0xb240c981af0a66)) (q (w 0x14ac6c7859d002e 0x2e2c1a080d70192 0x209403784e11006 0x1d24461814b106e) (w 0x25dc3db870f0de2 0x19b43da89ab0f5a 0x7c02b89010b26 0x840128079000a))) (q (q (w 0x5c0178150802f 0x1400f88c30296 0x141ef802500f2 0x840624005804a) (w 0x3041fe800e802f 0x1c840c481d9059e 0x2f1c129883501ee 0x332c5358acf0852)) (q (w 0x23d403b85831122 0x199c00b81bd08ca 0x25d40088929094a 0x7e18b80051276) (w 0x7c00486b90521 0x22f4002893b0252 0x16cc0e683ca803f 0x12941af80430716))))))) (q (q (q (q (q (q (w 0x24ea012c0210cce 0x7c01080051036 0x23cc01988f0803f 0x29fc1518766805f) (w 0x25dc56f89ab166e 0x1d0c3a380dd01c2 0xb4c19982810e7e 0x9cc27080911022)) (q (w 0x5467889270ca6 0xc5c2f3814d0336 0x21449788bb126e 0x84026802f0006) (w 0x1841244015802e 0x1e5a017c0210c92 0x20cc017803385a6 0xbe21c8317147e))) (q (q (w 0x2952021c0f303a1 0x9244e685d5065a 0xcc03080210872 0x20cc49381090bf2) (w 0x1aec21c8317147e 0x22ec00a86170a22 0x21400b804d11e6 0xce0108005003e)) (q (w 0xcc295815302bd 0xc5c51f8833005e 0x10e445d808508ca 0x5c479801f002a) (w 0x19c0108005009a 0x1400b8d830042 0xbe6038015803e 0x6e45b48a7f0329)))) (q (q (q (w 0x1c2c3a3878504ea 0x1bb437786f112ee 0x1d12019c5830dce 0xc5c11f87330476) (w 0x3dc18b81568097 0x22ac47888eb0456 0xa3c01286670022 0x3dc0a3404d894a)) (q (w 0x249445c80330a72 0x281446c880f1256 0x1384333804d00ee 0x12941478dd108ca) (w 0x296a019c011004a 0x2424487807704ce 0xcc26988e7115e 0x1294012828f1ba2))) (q (q (w 0x5400f802f0022 0x127c5b38832805f 0x18f40de80f517fa 0xb040d680eb0c16) (w 0x190c3258127057e 0x77c4e689270246 0x3ec01e82050986 0xbf419784650bce)) (q (w 0x8400388f300ee 0x21a44bb824e8067 0xf627780bb0e0a 0x36440878b83093d) (w 0x119432486530262 0x36c559404d8042 0x64c184804d0492 0x20cc1b78379007a))))) (q (q (q (q (w 0x6f40fe825f05fe 0x237449782fd0112 0x10e409785f90356 0x138440880770b2a) (w 0x24440198937124e 0xbc00388f309a6 0x84002801f002a 0x1fb40bb816a807b)) (q (w 0x3ac03a81330156 0xc1c2658123028a 0x9240718b8304f2 0x23cc17e83091b22) (w 0x19a42698911000e 0x285a026c0210a56 0x2d9c60e80578cd2 0x84232804d035e))) (q (q (w 0x321c06188de809b 0x13406d80ed01e6 0x704419846509c2 0x23cc01989370872) (w 0x842698911000e 0x7c0178015007a 0x84017881b000a 0x24dc2e88ccc802b)) (q (w 0x13c451889271be6 0x84042800711e6 0x24ec00a89031b06 0x7e00288bb000a) (w 0x2bcc49f81631801 0x1bc429a8255023e 0x7d428b87850e92 0x237449784f11b5e)))) (q (q (q (w 0x23cc270881100ee 0x544818021000e 0x7c00288bb1276 0x7e002893b1b06) (w 0xb0405980db0a6d 0x2c4325864d09e2 0x3ec10281df139a 0xcbc00388f30bce)) (q (w 0x84269891105fa 0x13c40838a3a805f 0xbc49b80338872 0x134c48884b5007e) (w 0x1c4798903003e 0x8400a80051276 0x7e01080c5000b 0x25d400a8a310061))) (q (q (w 0x22f400280111252 0xc2c5278384805f 0x371c23d836f045e 0x16cc105854d0ca2) (w 0x4a447a809b06be 0x24e42be80150062 0x7c00280111252 0x641a2403d8042)) (q (w 0xf200cc0110c2e 0xbc00c893915ce 0x444ba8929003e 0x6600a80050062) (w 0xbe4758a3111cd 0xba01ecdd71211 0x2440d8d0b151a 0x13601084d30022)))))) (q (q (q (q (q (w 0x18651881ef040d 0x50c08389b50fcd 0xd7c2d9820b0996 0x18447589250962) (w 0x186010801109e2 0x1f8c13480711611 0x132c0a18107037a 0x12c41af85b30416)) (q (w 0x243c47389090afa 0x84269801100c2 0x1e4c40d822480c3 0x1dc0088d2f073a) (w 0x375c49280210872 0x18401e801109e2 0xc4008801f009a 0x6400284d3002a))) (q (q (w 0x561738d44800b 0x4b200cc6590009 0x4c29f401f81e2 0x14341815300ba) (w 0x29a2009c021010a 0x2bfa018c021035e 0xdc00d836b0102 0xa240b8806d01d6)) (q (w 0x534042822f01d2 0x8402140378042 0x2edc013872c8087 0x1fb46da843b1a72) (w 0xc07f8833006e 0x249c47981c51022 0x8400c80070336 0x1f2c0568832809b)))) (q (q (q (w 0x1ce417280371356 0x30d41668db50e6e 0xc026811d05b2 0x249c00388f3125e) (w 0x204418b80050336 0x333a026c0210032 0x18659b833314fe 0x25dc3a38785111a)) (q (w 0x1bbc378895113d6 0xc02686e70dda 0x249c13b8317125e 0x1c00288f30336) (w 0x162026c0210032 0x98401182590db2 0x1d2436f823f16b2 0xea42a38a9e8047))) (q (q (w 0x9c01187610f96 0x36d421d8d39176e 0x40c41980370fda 0x9dc497800301fe) (w 0x14479819b124e 0x13400c8811000e 0xdc14b40238042 0x1c4798db5074a)) (q (w 0xde010819b0032 0x13401b80230239 0x182011c0191022 0x25dc3a38785014e) (w 0x9dc37386ef0de2 0xa040708120806f 0xdc01182e7009b 0x1a0c19783170d6e))))) (q (q (q (q (w 0x1c479892f0006 0x2444002819b124e 0x22ea011c0210032 0x64011805980ce) (w 0x8e00c89370042 0x13ac3e58bf50411 0x27045ab89650bba 0x24bc08489270196)) (q (w 0x6ea030c439012a 0x184295815301c6 0x20cc342881101d2 0x1400181c1062e) (w 0x1c47980230872 0x8e01080191222 0x8c030c03f1175 0xbac29e40238032))) (q (q (w 0x1407b897d0c8a 0xccc3a0895b1b12 0x53405c805f062e 0xfc45d82e7010a) (w 0x8c26a8811000a 0x8400c8903126e 0x249c41080e680bf 0x11944f485f900cf)) (q (w 0x204400282e70942 0x64481802309aa 0x2d9c0e9402380be 0xc8441989910a0a) (w 0x18202fc511061a 0x24a011c0190046 0x302c373811d099a 0x41c3b783171066)))) (q (q (q (w 0x1845fd82cc80c3 0x8c0028317020e 0x1860108019000e 0x1c47980690045) (w 0x1a60108019124e 0x10f413585f7058d 0x4743f685670dda 0x2c032821b00aa)) (q (w 0xc241118131034a 0x6ec2ea83f70be6 0x14ac0a9805d0026 0x214002868300d2) (w 0x8c003810711e6 0x8400c8061126e 0x2e010801900b2 0x5e2009c0d300f9))) (q (q (w 0x8e250897d108e 0x2b3c08f87870081 0xc0de8583006e 0xde010831700ee) (w 0x52202ac07b0015 0x33fc3f6828509be 0x740138a730036 0xc0208bb70e1a)) (q (w 0x160c0de84d51222 0x40c40884cd01d2 0x2da409c401d8042 0x79453f82a70422) (w 0x1bc44a8870b0f0a 0x2ec08f86e70dda 0x6f403b800304ee 0x20cc497801d0b06)))))))) (q (q (q (q (q (q (q (w 0x135448881bd149a 0x6f46a1401d9022 0x2ebc5b3800c80b3 0x2e0c051844b05c6) (w 0x1fb414284df00fa 0x5cc00e805919e6 0x13544888a4d1066 0x249a006c1bd1022)) (q (w 0x15445d800d0026 0x2044479800b0a5e 0x360108019000e 0x10e42ca80770095) (w 0x249c295866904ce 0x3449b800b0ce2 0x1354488800711e6 0x4e01080191022))) (q (q (w 0x94c5c7897319a5 0x70411985f90d6a 0x165403b86830112 0x840de815d0872) (w 0x2444479800b000a 0x3449b800709aa 0x6440880131176 0x584116401d8042)) (q (w 0xafc0c285f302aa 0x1f426f805716ce 0x70435a883302e6 0x1411784650d06) (w 0x23cc00689370872 0x57426a8911000e 0x14ac40880131176 0x8400c801d124e)))) (q (q (q (w 0x2cc437f870c801b 0xc08f83410082 0x842c181bd00ee 0x10ec39182708027) (w 0x79428e810b0422 0x1c2c3c281b909de 0x1b9c37686f112ee 0x160c0de80770006)) (q (w 0x74009811c803b 0x14bc00a801380ee 0x23cc006892f000a 0x840058019000e) (w 0x1c3c37e81a0803b 0x1e141bc802710d2 0x29545158ac10e5a 0x6f42c1801d0872))) (q (q (w 0x23cc03b80030a5e 0x3400c80070016 0x7c00d401d8042 0x2d9c641849f03fe) (w 0x166408980310a12 0x84334852b08ca 0x2b740548366803f 0x37407086f112ee)) (q (w 0x28ac55987850ef6 0x7c49b859514aa 0x23cc03b800301a2 0x249c00680070016) (w 0x8400c8903003a 0x2641bc804e803b 0x3840d086fb0d7a 0x1c2c377811701ba))))) (q (q (q (q (w 0x3fc35f87350e6e 0x5ec05088330fda 0x6f403b80030d66 0x24da00fc0210b06) (w 0x22ec02f801f131e 0x6f42a284a1002a 0x1429788f30b06 0x10c00680070016)) (q (w 0x240c00e89110942 0x128403380210032 0x240c232801d1222 0xe4c2b3400d8032) (w 0x2fa00ec08b00a6 0x2343f682850896 0x1dbc27888bb1066 0xc400e810718da))) (q (q (w 0x249c29585990c0e 0x3c479800b1bae 0x1c00684df099a 0x23ca00ec0210032) (w 0x7449b80070066 0x8400c800b001a 0x1b9c2fb869c803b 0xc5c083811d1b52)) (q (w 0x6400e8038803f 0x237c1c98140803b 0x68c168812b0556 0x111c303863f0672) (w 0x41c321864901ce 0x2444359852b0062 0x1dbc419814506ee 0x166400f88bb0526)))) (q (q (q (w 0x1dc0068dd7124e 0x64005800711e6 0x9e01086e712a2 0x9c07e860701cd) (w 0x244429586e712a2 0x375c493859906ee 0x3400388f30016 0x3082013c0210032)) (q (w 0x33cc3f6845d027e 0x24443598107004e 0x1dbc419814506ee 0x166400f88bb0526) (w 0x1dc0068dd7124e 0x64005800711e6 0xddc48884d10042 0x2db200fc019001a))) (q (q (w 0x3732013c3211776 0x94c01540318006 0x9240c981ad0c5a 0x131400780a305ea) (w 0xeb4214836f027e 0x22ec6eb89271826 0xa7401389911066 0x2044019891109a2)) (q (w 0x1fb43738951003a 0x165400287a30366 0x1c2c3ae801f126e 0x2c03b811d0dda) (w 0x1c479800d020e 0x1882015c0210032 0x109c2fb86990302 0xc3df804506de)))))) (q (q (q (q (q (w 0x1e8c37389770b2a 0xe603b811d0dda 0xa4018825f17b5 0xe4219813701c2) (w 0x1314626800f0146 0x29bc0d987ed0056 0x252c385875d0f46 0x47437386ed12a2)) (q (w 0x41c49780030a5e 0x13442808595085a 0x244403b80271066 0x7c49b80050066) (w 0x23cc006801d1022 0x8400c800b000e 0x188434a8480801f 0xc154831d1736))) (q (q (w 0x165403b842d006a 0x5b2014c10714de 0x10a404f80510f5e 0x27426885010052) (w 0x1d743d181b30fda 0x1bb44a8894b0e16 0x3cc63788df0dce 0x264400780db01da)) (q (w 0x9c41980331222 0x24dc14e859500ee 0x20440058005003e 0x344798107003a) (w 0x1e0108019000e 0x2e07782291931 0x84074817f00f9 0x345958d44801b)))) (q (q (q (w 0x239c0de8a4d1046 0x1632007c68311d6 0x662c180370b96 0x7600686d71055) (w 0x744048b290099 0x763418019016a 0x29ac402800d104d 0x7448481bd002a)) (q (w 0x44297800f00ee 0x5c01280030cd6 0x1400384a50086 0x2ca40e5880e801f) (w 0xc5c6c482e71656 0x135401180f70d06 0x44002800f1422 0x1c00b80250cce))) (q (q (w 0x840628006801f 0x6426a88f6803b 0x2447280151006 0x4447d80050a5e) (w 0x3c00e8087000e 0x3440e400f800e 0x6f40098a4d0ff6 0x22bc45588b51166)) (q (w 0x199c50880430cea 0x185c008852f094a 0x3c00e80070012 0x7e40d88ac8033) (w 0x8400780070032 0x9e01080b68033 0x1294006881b1039 0x2814418400d8042))))) (q (q (q (q (w 0x24ac009880e8053 0x293400680290016 0x374433384650a5e 0x129402180270022) (w 0x360de8007004a 0x334c190800b104d 0x6f4006890f0bf2 0x1294021866708ca)) (q (w 0x1c00880251ba2 0x249450289088017 0x374433384650016 0x9425280270022) (w 0xc84669400b800e 0x60c0de85f9103a 0x206c01181911172 0x129402186670016))) (q (q (w 0x1c00880251ba2 0x3c00e80190042 0x84003800f003e 0x4426a802e8017) (w 0x20aa006c009000e 0x375c484876f005a 0x744bd8011001a 0x3618b800b000e)) (q (w 0x375c0de8b2b13f5 0x97411c400f820e 0xda40cf82d9081e 0x23ac594807713d2) (w 0x1a0c083800d001e 0x1400e80110016 0x1c0048617062e 0x3e01e802e801b)))) (q (q (q (w 0x16cc10584c50199 0x4e010800706be 0x1f2c4b288f1121e 0x375c0de82ad0e72) (w 0x202200cc97b020e 0x4c475829d09aa 0x4400c89251212 0x144bd8107000e)) (q (w 0x12c40074005862e 0x344bd8005095e 0x2c0038011062e 0x206c4594005803a) (w 0x53c00e8dd7001b 0x1c00886170012 0x34f410340098042 0x41c0048dd7037a))) (q (q (w 0x34002801d0016 0x8400280070022 0x1e010881a800b 0x3b2004c0210491) (w 0x8414d400b8042 0x3e0108a26801b 0x16a009c02103ad 0x25d449d40198042)) (q (w 0x22c432d88ba803b 0x20d2010c005003f 0x20dc27d4023906e 0x1b5c4194025800a) (w 0x145a6803b004a 0x128c4db801a804b 0x1446440138026 0x2c0b480128037))))))) (q (q (q (q (q (w 0x6c009c17509ba 0x62c0358d08804f 0x1433687ad12ee 0x1fcc02382a68053) (w 0x2f8c11c402b862e 0xac39c819d0f96 0x8fc199821305ae 0x1432d8917062e)) (q (w 0x384024823c8057 0x2d8c15382a9153e 0x1d1c4a88977014a 0x245c474802b0e7e) (w 0x355c06785450cb6 0x9c00d84e10052 0xc002800f062e 0x247400984368037))) (q (q (w 0x145a04013800a 0x4740008b308053 0x367c10c871515e6 0x1ce43788b63172e) (w 0xccc16b823f0426 0x2e5c6cf4001862e 0x8fc00087850216 0x2eaa000c3170666)) (q (w 0x3846cf851704fe 0x26ac052810b14fe 0x43e587c90e72 0x23cc497813d1022) (w 0xccc11f80290026 0xa8c0634001862e 0x26ac0528a7f01c2 0x2b7c5b18b7d0057)))) (q (q (q (w 0x1cfc3a1874712a2 0x23cc014893b0002 0x6c49783170026 0x14012800f0006) (w 0x1400f8005072e 0x18a000c005169a 0x161453a83170222 0x6e0028829105a)) (q (w 0x6c0028027139d 0x6e0028837001e 0x1eb44bb818b0361 0x3c00d881f0b22) (w 0xaea00dc0050002 0x1be4161815b081a 0x23c58587cb0e72 0x249c06a85f913b2))) (q (q (w 0x1418b891d125e 0x307432f8022803f 0x215c00f818701b2 0x3c48e88f30946) (w 0x8fc1318a950fda 0x13dc61b873f127a 0x7e002883301fe 0x20cc00f8439147d)) (q (w 0x250c085401f862e 0xaa011c40b046e 0x1d1c4a88adf16c6 0x1622012c73f0e86) (w 0x42c011877d0206 0x9411f840b04b6 0x138421b4023862e 0x4c47980231022))))) (q (q (q (q (w 0x6c497891d003e 0xe5c00280010006 0x840028b4d000a 0x14000c00f007e) (w 0x2442001c0051676 0x600280030002 0x140074003802e 0x3c00140138006)) (q (w 0x1f8c0388408801f 0x119425281468037 0x1dc56780f70cce 0x197c48989f911ce) (w 0x243c4838317037a 0x22bc00080111212 0x1c00280030026 0x2b34001401f8002))) (q (q (w 0x4c4848907003e 0xe00280010022 0xc00fc007115d 0x23da000c0010026) (w 0x60028001001e 0x1a4c00485ed0351 0x3409184430032 0xddc0004003800a)) (q (w 0x70c49f89628013 0x1b44166837b0dce 0x41c1ba85751816 0x6c0058082801b) (w 0x15dc0de80031b8e 0x5c32186470c92 0x239c25887db0b72 0x231c4838317001a)))) (q (q (q (w 0x201400889091216 0x41448886a109c2 0x1400489130002 0x22bc08083448007) (w 0x44484890f0006 0x2400081051222 0x241c56680168007 0x244400180111212)) (q (w 0x140048001020a 0x40828911003e 0x24483865f0012 0x247c2698001800a) (w 0x2632c8003800a 0x22c400a84d5100d 0x440038915002e 0xc0008009123a))) (q (w 0x1632d8003800a 0x1428884d30039 0x1865f0002 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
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
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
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
  have u91 := (R u27 Z1341 27)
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
  have good : Claims4 f s2665516 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3949,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1064 85),Z1958,(R u63 Z2823 63)⟩,⟨⟨Z179,Z4027,Z179,Z179⟩,Z1226,(R (R (R Z2193 u41 41) u44 44) u59 59),(R Z3155 u127 127)⟩,⟨⟨(R u12 Z519 12),Z4129,(R u12 Z519 12),(R u12 Z519 12)⟩,Z1541,Z2412,Z3505⟩,⟨(R Z826 u76 76),Z1791,Z2656,Z3762⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3968,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1105 85),(R u101 Z1998 101),(R Z2880 u64 64)⟩,⟨⟨Z334,Z4046,Z334,Z334⟩,(R Z1339 u122 122),(R u106 Z2250 106),Z3301⟩,⟨⟨Z618,Z4148,Z618,Z618⟩,(R u63 (R u27 Z1572 27) 63),(R u110 Z2465 110),Z3546⟩,⟨Z908,Z1822,Z2678,Z3828⟩⟩,⟨⟨⟨Z88,Z3988,Z88,Z88⟩,(R u21 Z1144 21),Z2042,Z2911⟩,⟨⟨Z405,Z4080,Z405,Z405⟩,Z1447,(R u101 Z2317 101),Z3319⟩,⟨(R (R Z697 u16 16) u46 46),Z1656,(R Z2592 u122 122),Z3615⟩,⟨(R u27 Z953 27),Z1863,Z2696,Z3880⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4007,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1196,Z2059,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨(R u12 Z470 12),Z4099,(R u12 Z470 12),(R u12 Z470 12)⟩,Z1513,(R u110 (R u106 Z2374 106) 110),Z3415⟩,⟨Z762,(R u106 Z1753 106),Z2639,Z3660⟩,⟨(R Z1011 u28 28),(R u101 Z1898 101),Z2769,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3954,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1069 85),(R u37 Z1969 37),Z2839⟩,⟨⟨(R Z188 u76 76),Z4031,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1230,Z2201,(R u110 Z3192 110)⟩,⟨⟨(R u27 Z528 27),Z4134,(R u27 Z528 27),(R u27 Z528 27)⟩,Z1545,Z2421,Z3510⟩,⟨(R u21 (R u1 Z842 1) 21),Z1799,Z2660,Z3784⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3973,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1109 85),Z2011,(R Z2885 u64 64)⟩,⟨⟨Z344,Z4066,Z344,Z344⟩,(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59),Z2255,Z3305⟩,⟨⟨Z648,Z4152,Z648,Z648⟩,(R (R Z1601 u91 91) u127 127),Z2486,Z3568⟩,⟨Z924,(R Z1840 u44 44),Z2682,Z3832⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3992,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1167 85),Z2046,(R u121 Z2938 121)⟩,⟨⟨(R u1 Z417 1),Z4086,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1487 85),(R u110 Z2359 110),Z3325⟩,⟨(R u110 Z706 110),(R u101 (R u65 Z1692 65) 101),Z2601,Z3619⟩,⟨Z968,Z1867,(R u37 (R u21 Z2710 21) 37),Z3885⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4011,(R u12 Z150 12),(R u12 Z150 12)⟩,Z1201,(R u121 (R u106 Z2100 106) 121),(R u121 Z3039 121)⟩,⟨⟨Z491,Z4106,Z491,Z491⟩,Z1517,Z2383,Z3433⟩,⟨Z773,Z1757,Z2644,Z3668⟩,⟨(R u92 Z1017 92),(R u37 Z1906 37),Z2791,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3958,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1077 21),Z1983,(R Z2854 u127 127)⟩,⟨⟨Z287,Z4037,Z287,Z287⟩,(R Z1282 u91 91),Z2211,(R u110 Z3204 110)⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z4138,(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,(R u63 Z1557 63),Z2435,Z3517⟩,⟨(R u85 (R u65 Z875 65) 85),Z1809,Z2664,Z3792⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3977,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1129,Z2022,Z2898⟩,⟨⟨(R Z375 u16 16),Z4071,(R Z375 u16 16),(R Z375 u16 16)⟩,(R u92 Z1431 92),(R u106 Z2263 106),Z3309⟩,⟨⟨(R Z668 u69 69),Z4157,(R Z668 u69 69),(R Z668 u69 69)⟩,(R (R Z1628 u28 28) u64 64),Z2560,Z3574⟩,⟨Z930,(R Z1844 u44 44),Z2686,Z3861⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3998,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1180,Z2050,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z443 65),Z4090,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1496,(R u110 (R u106 Z2366 106) 110),Z3335⟩,⟨(R u110 Z715 110),Z1712,(R (R Z2618 u49 49) u59 59),Z3641⟩,⟨(R Z983 u91 91),(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2745 85) 101),Z3898⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4017,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1206,(R u110 (R u106 Z2148 106) 110),(R u92 Z3087 92)⟩,⟨⟨(R u106 Z504 106),Z4110,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1529,(R u63 Z2388 63),Z3439⟩,⟨Z805,Z1770,Z2648,Z3719⟩,⟨Z1027,(R u110 (R u101 Z1933 101) 110),Z2797,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3963,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1085 21),(R u101 Z1988 101),Z2862⟩,⟨⟨Z305,Z4042,Z305,Z305⟩,(R u92 Z1315 92),Z2219,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z4143,(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,(R u63 Z1562 63),(R (R (R Z2459 u16 16) u46 46) u64 64),Z3524⟩,⟨Z897,Z1814,Z2674,Z3823⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3982,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1133 21),Z2028,Z2907⟩,⟨⟨Z401,Z4075,Z401,Z401⟩,(R u92 (R (R Z1441 u76 76) u91 91) 92),(R u110 (R u101 Z2307 101) 110),(R Z3314 u127 127)⟩,⟨⟨Z677,Z4163,Z677,Z677⟩,(R u92 Z1643 92),Z2586,Z3579⟩,⟨Z943,Z1851,Z2690,Z3866⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4002,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1190,Z2054,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z455,Z4095,Z455,Z455⟩,Z1504,(R u110 Z2370 110),Z3347⟩,⟨(R Z747 u16 16),(R Z1737 u42 42),Z2626,Z3652⟩,⟨Z999,(R u101 Z1892 101),Z2765,Z3903⟩⟩,⟨⟨⟨Z164,Z4022,Z164,Z164⟩,Z1218,(R u110 (R u106 Z2161 106) 110),(R Z3099 u122 122)⟩,⟨⟨(R u27 (R u12 Z515 12) 27),Z4125,(R u27 (R u12 Z515 12) 27),(R u27 (R u12 Z515 12) 27)⟩,Z1537,(R u63 Z2394 63),Z3467⟩,⟨Z812,Z1775,Z2652,Z3756⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1938 101),(R u63 Z2811 63),Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3951,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1065 85),(R u37 Z1959 37),(R u63 Z2824 63)⟩,⟨⟨Z180,Z4028,Z180,Z180⟩,Z1227,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3158⟩,⟨⟨(R u27 (R u12 Z520 12) 27),Z4130,(R u27 (R u12 Z520 12) 27),(R u27 (R u12 Z520 12) 27)⟩,Z1542,Z2413,Z3506⟩,⟨(R Z829 u76 76),Z1796,Z2657,Z3763⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3969,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1106 85),(R u101 Z1999 101),(R Z2881 u64 64)⟩,⟨⟨Z335,Z4047,Z335,Z335⟩,(R u27 Z1358 27),(R u106 Z2251 106),Z3302⟩,⟨⟨Z622,Z4149,Z622,Z622⟩,(R u63 Z1573 63),(R u110 Z2472 110),Z3550⟩,⟨Z920,Z1828,Z2679,Z3829⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3989,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1154,Z2043,(R u121 Z2935 121)⟩,⟨⟨Z406,Z4083,Z406,Z406⟩,(R u21 Z1449 21),(R u101 Z2322 101),Z3321⟩,⟨Z698,Z1659,(R Z2593 u122 122),Z3616⟩,⟨(R u27 Z954 27),Z1864,Z2697,Z3881⟩⟩,⟨⟨⟨Z139,Z4008,Z139,Z139⟩,Z1197,Z2061,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨(R u12 Z471 12),Z4100,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1514,(R u110 Z2375 110),Z3417⟩,⟨Z763,Z1754,Z2641,Z3661⟩,⟨(R Z1013 u28 28),(R u101 Z1901 101),Z2777,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3955,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1073 85),(R u37 Z1970 37),Z2842⟩,⟨⟨(R Z191 u76 76),Z4032,(R Z191 u76 76),(R Z191 u76 76)⟩,(R u121 Z1268 121),Z2204,Z3193⟩,⟨⟨(R u27 Z531 27),Z4135,(R u27 Z531 27),(R u27 Z531 27)⟩,Z1550,Z2426,Z3512⟩,⟨(R u85 (R u65 Z862 65) 85),Z1800,Z2661,Z3787⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3974,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1110 85),Z2016,Z2887⟩,⟨⟨Z346,Z4067,Z346,Z346⟩,(R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59),Z2257,Z3306⟩,⟨⟨Z656,Z4154,Z656,Z656⟩,(R (R Z1602 u91 91) u127 127),(R u121 Z2516 121),Z3569⟩,⟨Z925,Z1841,Z2683,Z3854⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3993,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1168 85),Z2047,(R u121 Z2939 121)⟩,⟨⟨(R u65 Z434 65),Z4087,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1488 85),(R u110 (R u106 Z2361 106) 110),Z3327⟩,⟨(R u110 Z710 110),(R u101 (R u65 Z1698 65) 101),Z2613,Z3620⟩,⟨Z969,Z1868,(R u37 (R u21 Z2716 21) 37),Z3886⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4012,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1202,(R u121 Z2102 121),Z3052⟩,⟨⟨(R u106 Z492 106),Z4107,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1519,(R u63 Z2385 63),Z3434⟩,⟨Z774,(R u106 Z1758 106),Z2645,Z3670⟩,⟨Z1018,(R u37 Z1909 37),Z2792,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3959,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1078 21),(R u101 Z1985 101),(R Z2856 u127 127)⟩,⟨⟨Z288,Z4038,Z288,Z288⟩,Z1288,Z2214,(R Z3206 u122 122)⟩,⟨⟨(R (R Z562 u76 76) u91 91),Z4139,(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,(R u27 Z1558 27),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3519⟩,⟨Z883,Z1810,Z2665,Z3816⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3978,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1130 21),Z2023,Z2899⟩,⟨⟨(R Z379 u16 16),Z4072,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u92 Z1433 92),Z2266,Z3310⟩,⟨⟨(R Z669 u69 69),Z4158,(R Z669 u69 69),(R Z669 u69 69)⟩,(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z2564 u49 49),Z3575⟩,⟨Z932,Z1845,Z2687,Z3862⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3999,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1182,Z2051,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z446 65),Z4091,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1500,(R u110 (R u106 Z2367 106) 110),Z3337⟩,⟨(R u110 Z717 110),Z1724,(R Z2619 u59 59),Z3644⟩,⟨(R Z986 u91 91),(R u101 Z1889 101),(R u101 (R u85 Z2746 85) 101),Z3899⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4019,(R u12 Z159 12),(R u12 Z159 12)⟩,Z1215,(R u110 (R u106 Z2150 106) 110),(R u92 Z3096 92)⟩,⟨⟨(R u106 Z505 106),Z4111,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1530,Z2389,Z3452⟩,⟨Z806,Z1771,Z2649,Z3721⟩,⟨(R u92 Z1029 92),(R u101 Z1934 101),Z2803,Z3941⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3964,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1086 21),(R u101 Z1995 101),Z2865⟩,⟨⟨(R Z326 u5 5),Z4043,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u92 Z1316 92),Z2220,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z4144,(R (R (R u12 Z589 12) u28 28) u44 44),(R (R (R u12 Z589 12) u28 28) u44 44)⟩,(R u63 Z1563 63),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3525⟩,⟨Z898,Z1817,Z2675,Z3824⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3983,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1141 21),Z2029,Z2908⟩,⟨⟨Z402,Z4076,Z402,Z402⟩,(R u92 (R (R Z1443 u76 76) u91 91) 92),(R u110 (R u101 Z2310 101) 110),(R Z3315 u127 127)⟩,⟨⟨Z688,Z4165,Z688,Z688⟩,(R u92 Z1644 92),(R Z2588 u122 122),Z3602⟩,⟨(R u27 Z944 27),Z1854,Z2691,Z3868⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4003,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1191,Z2056,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z459,Z4096,Z459,Z459⟩,Z1506,(R u110 Z2371 110),Z3351⟩,⟨(R Z749 u16 16),(R u106 Z1749 106),Z2627,Z3654⟩,⟨Z1001,(R u101 Z1894 101),Z2766,Z3904⟩⟩,⟨⟨⟨Z173,Z4024,Z173,Z173⟩,Z1223,(R (R u106 Z2167 106) u122 122),(R u121 Z3137 121)⟩,⟨⟨(R u12 Z516 12),Z4126,(R u12 Z516 12),(R u12 Z516 12)⟩,Z1538,(R u63 Z2399 63),Z3488⟩,⟨Z813,Z1785,Z2653,Z3758⟩,⟨(R u85 Z1060 85),(R u110 (R u101 Z1939 101) 110),Z2813,Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3952,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1066 85),(R u37 Z1960 37),Z2829⟩,⟨⟨Z183,Z4029,Z183,Z183⟩,Z1228,(R (R Z2195 u44 44) u59 59),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨(R u12 Z521 12),Z4131,(R u12 Z521 12),(R u12 Z521 12)⟩,Z1543,Z2415,Z3508⟩,⟨Z830,Z1797,Z2658,Z3764⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3971,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1107 85),(R u101 Z2000 101),(R Z2883 u64 64)⟩,⟨⟨Z336,Z4048,Z336,Z336⟩,(R (R u27 (R Z1362 u25 25) 27) u28 28),(R u106 Z2252 106),Z3303⟩,⟨⟨Z645,Z4150,Z645,Z645⟩,Z1582,(R u110 Z2475 110),Z3563⟩,⟨Z922,Z1837,Z2680,Z3830⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3990,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1156 85),Z2044,(R u121 Z2936 121)⟩,⟨⟨(R u1 Z408 1),Z4084,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1461 21),(R u110 (R u106 Z2356 106) 110),Z3322⟩,⟨(R u110 Z701 110),(R u37 (R u1 Z1666 1) 37),Z2594,Z3617⟩,⟨(R u27 Z956 27),Z1865,Z2698,Z3883⟩⟩,⟨⟨⟨Z141,Z4009,Z141,Z141⟩,Z1199,(R u121 (R u106 Z2093 106) 121),(R u121 Z3027 121)⟩,⟨⟨(R u12 Z473 12),Z4104,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1515,(R u110 Z2379 110),Z3418⟩,⟨Z771,(R u106 Z1755 106),Z2642,Z3663⟩,⟨(R Z1014 u28 28),(R u101 (R Z1904 u69 69) 101),Z2778,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3956,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1971 37),Z2851⟩,⟨⟨Z247,Z4035,Z247,Z247⟩,(R u121 Z1271 121),Z2205,(R u110 Z3198 110)⟩,⟨⟨Z551,Z4136,Z551,Z551⟩,Z1553,(R Z2429 u127 127),Z3514⟩,⟨(R u85 (R u65 Z868 65) 85),Z1801,Z2662,Z3789⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3975,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1111 85),Z2017,Z2890⟩,⟨⟨(R Z349 u69 69),Z4069,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),(R u106 Z2260 106),Z3307⟩,⟨⟨Z657,Z4155,Z657,Z657⟩,(R (R Z1604 u91 91) u127 127),Z2537,Z3570⟩,⟨Z927,(R Z1842 u44 44),Z2684,Z3858⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3994,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1170 85),Z2048,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z437 65),Z4088,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1490 85),(R u110 (R u106 Z2362 106) 110),Z3328⟩,⟨(R u110 Z712 110),(R u101 (R u65 Z1703 65) 101),(R (R Z2615 u49 49) u59 59),Z3632⟩,⟨Z972,Z1869,(R u101 (R u85 Z2736 85) 101),Z3896⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4013,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1203,(R u121 Z2106 121),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨(R u106 Z495 106),Z4108,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1525,Z2386,Z3436⟩,⟨Z775,Z1761,Z2646,Z3680⟩,⟨(R u92 Z1020 92),(R u37 Z1911 37),Z2794,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3961,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1080 21),(R u101 Z1986 101),(R Z2858 u127 127)⟩,⟨⟨Z289,Z4040,Z289,Z289⟩,Z1305,Z2217,(R u63 Z3231 63)⟩,⟨⟨(R u12 Z567 12),Z4141,(R u12 Z567 12),(R u12 Z567 12)⟩,(R u27 Z1559 27),(R (R (R Z2457 u16 16) u44 44) u46 46),Z3521⟩,⟨Z894,Z1811,Z2666,Z3817⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3979,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1131 21),Z2025,Z2901⟩,⟨⟨Z396,Z4073,Z396,Z396⟩,(R u92 Z1435 92),(R Z2274 u76 76),(R Z3311 u127 127)⟩,⟨⟨(R Z670 u69 69),Z4159,(R Z670 u69 69),(R Z670 u69 69)⟩,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2580,Z3577⟩,⟨Z936,Z1847,Z2688,Z3863⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4000,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1187,Z2052,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z449 65),Z4092,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1501,(R u110 (R u106 Z2368 106) 110),Z3339⟩,⟨Z718,Z1725,(R (R Z2620 u49 49) u59 59),Z3645⟩,⟨Z989,(R u101 Z1890 101),Z2753,Z3900⟩⟩,⟨⟨⟨Z160,Z4020,Z160,Z160⟩,Z1216,(R u110 (R u106 Z2154 106) 110),(R u92 Z3097 92)⟩,⟨⟨(R Z506 u76 76),Z4112,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1532,(R u63 Z2390 63),Z3458⟩,⟨Z807,Z1773,Z2650,Z3722⟩,⟨(R u92 Z1033 92),(R u110 (R u101 Z1936 101) 110),Z2804,Z3942⟩⟩⟩,⟨⟨⟨⟨Z35,Z3966,Z35,Z35⟩,(R u85 Z1103 85),(R u101 Z1996 101),Z2869⟩,⟨⟨Z331,Z4044,Z331,Z331⟩,(R u92 Z1325 92),Z2221,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z4145,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,(R u63 (R u27 Z1566 27) 63),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3540⟩,⟨Z899,Z1818,Z2676,Z3825⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3984,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1142 21),Z2030,Z2909⟩,⟨⟨Z403,Z4077,Z403,Z403⟩,(R u92 (R (R Z1444 u76 76) u91 91) 92),(R u110 (R u101 Z2311 101) 110),Z3317⟩,⟨(R (R Z694 u16 16) u46 46),(R u92 Z1645 92),(R Z2589 u122 122),Z3613⟩,⟨(R u27 Z945 27),Z1855,Z2692,Z3874⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4004,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1193,Z2057,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨(R u12 Z460 12),Z4097,(R u12 Z460 12),(R u12 Z460 12)⟩,Z1511,(R u110 (R u106 Z2372 106) 110),Z3384⟩,⟨Z756,Z1750,Z2630,Z3656⟩,⟨Z1008,(R u101 Z1895 101),Z2767,Z3905⟩⟩,⟨⟨⟨Z174,Z4025,Z174,Z174⟩,Z1224,Z2170,(R u121 Z3138 121)⟩,⟨⟨(R u12 Z517 12),Z4127,(R u12 Z517 12),(R u12 Z517 12)⟩,Z1539,(R u63 Z2401 63),Z3495⟩,⟨Z817,Z1787,Z2654,Z3760⟩,⟨(R u85 Z1061 85),(R u110 (R u101 Z1940 101) 110),(R u63 Z2814 63),Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3953,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1068 85),(R u37 Z1961 37),Z2838⟩,⟨⟨Z186,Z4030,Z186,Z186⟩,Z1229,(R (R Z2196 u41 41) u59 59),(R u110 Z3187 110)⟩,⟨⟨(R u27 (R u12 Z522 12) 27),Z4133,(R u27 (R u12 Z522 12) 27),(R u27 (R u12 Z522 12) 27)⟩,Z1544,Z2417,Z3509⟩,⟨(R u21 (R u1 Z836 1) 21),Z1798,Z2659,Z3783⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3972,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1108 85),Z2009,(R Z2884 u64 64)⟩,⟨⟨Z343,Z4065,Z343,Z343⟩,(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),Z2254,Z3304⟩,⟨⟨Z647,Z4151,Z647,Z647⟩,Z1587,(R u110 Z2477 110),Z3564⟩,⟨Z923,(R Z1839 u44 44),Z2681,Z3831⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3991,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1166 85),Z2045,(R u121 Z2937 121)⟩,⟨⟨(R u1 Z411 1),Z4085,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1481 85),(R u110 Z2358 110),Z3323⟩,⟨(R u110 Z704 110),(R u37 (R u1 Z1672 1) 37),Z2600,Z3618⟩,⟨Z959,Z1866,Z2700,Z3884⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4010,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1200,(R u121 (R u106 Z2096 106) 121),(R u121 Z3028 121)⟩,⟨⟨(R Z484 u42 42),Z4105,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1516,Z2382,Z3432⟩,⟨Z772,(R u106 Z1756 106),Z2643,Z3665⟩,⟨(R Z1015 u28 28),Z1905,Z2790,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3957,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1076,(R u37 Z1972 37),(R Z2853 u127 127)⟩,⟨⟨Z284,Z4036,Z284,Z284⟩,(R u121 Z1280 121),Z2206,(R u110 Z3200 110)⟩,⟨⟨Z556,Z4137,Z556,Z556⟩,(R u27 Z1554 27),(R Z2432 u127 127),Z3515⟩,⟨(R u85 (R u65 Z873 65) 85),Z1808,Z2663,Z3791⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3976,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1112 85),Z2019,Z2893⟩,⟨⟨Z353,Z4070,Z353,Z353⟩,(R (R u27 (R Z1367 u25 25) 27) u59 59),(R u106 Z2261 106),Z3308⟩,⟨⟨(R Z666 u69 69),Z4156,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1606,Z2541,Z3572⟩,⟨Z929,(R Z1843 u44 44),Z2685,Z3860⟩⟩,⟨⟨⟨Z113,Z3997,Z113,Z113⟩,(R u85 Z1171 85),Z2049,(R u121 Z2941 121)⟩,⟨⟨(R u65 Z440 65),Z4089,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1493 85),(R u110 Z2365 110),Z3333⟩,⟨(R u110 Z713 110),(R u101 (R u65 Z1704 65) 101),(R (R Z2616 u49 49) u59 59),Z3635⟩,⟨Z981,Z1870,(R u101 (R u85 Z2742 85) 101),Z3897⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4014,(R u12 Z156 12),(R u12 Z156 12)⟩,Z1205,(R u121 Z2109 121),(R u92 Z3085 92)⟩,⟨⟨(R u106 Z503 106),Z4109,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1527,Z2387,Z3437⟩,⟨Z776,Z1765,Z2647,Z3716⟩,⟨(R u92 Z1023 92),(R u101 Z1932 101),Z2796,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3962,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1081 21),(R u101 Z1987 101),Z2859⟩,⟨⟨(R Z298 u69 69),Z4041,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R Z1309 u25 25) u28 28),Z2218,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4142,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,(R u63 (R u27 Z1560 27) 63),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3522⟩,⟨Z896,Z1813,Z2667,Z3821⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3981,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1132 21),Z2026,Z2906⟩,⟨⟨Z400,Z4074,Z400,Z400⟩,(R u92 Z1438 92),(R u110 (R u101 Z2304 101) 110),(R Z3313 u127 127)⟩,⟨⟨Z671,Z4162,Z671,Z671⟩,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2583,Z3578⟩,⟨(R u27 Z941 27),Z1848,Z2689,Z3864⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4001,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1189,Z2053,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u65 Z450 65),Z4093,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1503,(R u110 Z2369 110),Z3341⟩,⟨Z724,Z1728,Z2623,Z3651⟩,⟨Z995,(R u101 Z1891 101),Z2764,Z3901⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4021,(R u12 Z161 12),(R u12 Z161 12)⟩,Z1217,(R u110 (R u106 Z2156 106) 110),(R u92 Z3098 92)⟩,⟨⟨Z512,Z4124,Z512,Z512⟩,Z1533,(R u63 Z2392 63),Z3465⟩,⟨Z811,Z1774,Z2651,Z3724⟩,⟨Z1038,(R u101 Z1937 101),Z2806,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3967,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1104 85),(R u101 Z1997 101),Z2878⟩,⟨⟨Z333,Z4045,Z333,Z333⟩,(R u92 Z1328 92),Z2222,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z4146,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,(R u63 (R u27 Z1571 27) 63),(R u110 Z2464 110),Z3545⟩,⟨Z906,Z1819,Z2677,Z3826⟩⟩,⟨⟨⟨Z87,Z3987,Z87,Z87⟩,(R u21 Z1143 21),Z2031,Z2910⟩,⟨⟨Z404,Z4079,Z404,Z404⟩,(R u92 (R (R Z1445 u76 76) u91 91) 92),(R u101 Z2316 101),Z3318⟩,⟨(R (R Z695 u16 16) u46 46),(R u92 Z1650 92),(R Z2591 u122 122),Z3614⟩,⟨Z946,Z1862,Z2693,Z3875⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4006,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1195,Z2058,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨(R u12 Z462 12),Z4098,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1512,(R u110 (R u106 Z2373 106) 110),Z3399⟩,⟨Z759,(R u106 Z1752 106),Z2636,Z3658⟩,⟨(R Z1010 u28 28),(R u101 Z1896 101),Z2768,Z3906⟩⟩,⟨⟨⟨Z177,Z4026,Z177,Z177⟩,Z1225,(R (R (R Z2191 u41 41) u44 44) u59 59),(R u121 Z3150 121)⟩,⟨⟨(R u27 (R u12 Z518 12) 27),Z4128,(R u27 (R u12 Z518 12) 27),(R u27 (R u12 Z518 12) 27)⟩,Z1540,Z2409,Z3500⟩,⟨Z823,Z1788,Z2655,Z3761⟩,⟨(R u85 Z1062 85),(R u101 Z1941 101),(R u63 Z2815 63),Z3948⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
