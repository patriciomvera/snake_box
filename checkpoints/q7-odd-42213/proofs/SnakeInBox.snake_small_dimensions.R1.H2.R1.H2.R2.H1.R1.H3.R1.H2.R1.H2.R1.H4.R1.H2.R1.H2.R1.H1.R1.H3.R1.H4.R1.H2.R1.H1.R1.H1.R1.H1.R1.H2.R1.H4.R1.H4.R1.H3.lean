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
private def s2665516 : Store4 := (node (node (node (node (node (lf 155655) (lf 846776247694688404) (lf 1008928926708973774) (lf 3359079)) (node (lf 936845489248239752) (lf 105015911309471) (lf 132506789388489) (lf 98966650126366)) (node (lf 4362330141) (lf 12175328519692063703106) (lf 2023603) (lf 123157382692916)) (node (lf 1925293) (lf 1761367) (lf 3326211) (lf 138552827412566))) (node (node (lf 13221568645) (lf 16711606441) (lf 1062975421309026468) (lf 3473785)) (node (lf 10537312403) (lf 1614019) (lf 2056427) (lf 12080021539)) (node (lf 6510092305) (lf 15906480325) (lf 16712130743) (lf 131953610063926)) (node (lf 15906218149) (lf 136904298930391) (lf 3457321) (lf 138553901154406))) (node (node (lf 13355901063) (lf 9224227824150620029082) (lf 8781695141208057757862) (lf 9663963152)) (node (lf 100615985488019) (lf 47834058006599) (lf 1957999) (lf 15302156388)) (node (lf 125906229502117) (lf 1712209) (lf 2072701) (lf 14362001475)) (node (lf 8781505959783715618958) (lf 16980386011) (lf 3350935) (lf 8781505959783715618958))) (node (node (lf 95118293082253) (lf 103915996946589) (lf 66527500738633) (lf 105563585773596)) (node (lf 981886983818403986) (lf 1646665) (lf 13577312605488510992432) (lf 13087604776)) (node (lf 6715398561535624495238) (lf 123709085524113) (lf 141304224751809) (lf 117661166649416)) (node (lf 132503030800529) (lf 1826911) (lf 3293515) (lf 132503030800529)))) (node (node (node (lf 1335429) (lf 170427993604118) (lf 17248821471) (lf 3539303)) (node (lf 10403111059) (lf 864796144030826654) (lf 128108474212521) (lf 13087522846)) (node (lf 794655) (lf 1695939) (lf 1859795) (lf 131953475846196)) (node (lf 1532067) (lf 1540282755446259734) (lf 3514795) (lf 15772418144))) (node (node (lf 11074183301) (lf 16711688361) (lf 1612349146718330950) (lf 3219847)) (node (lf 12147925125) (lf 1613893) (lf 62129722662957) (lf 12885426211)) (node (lf 1351843) (lf 6375989319) (lf 2039929) (lf 13087801408)) (node (lf 8707709976289488437388) (lf 16711885001) (lf 3195179) (lf 16644923512))) (node (node (lf 4899020805) (lf 33538661785629) (lf 1908841) (lf 105562780467216)) (node (lf 118208171532423) (lf 127007486189767) (lf 132507192058063) (lf 1335403)) (node (lf 1368103) (lf 62127843385361) (lf 139105067180221) (lf 15301640259)) (node (lf 62126769446953) (lf 16980336797) (lf 3522881) (lf 62126769446953))) (node (node (lf 96217938927759) (lf 1564735) (lf 62129453998121) (lf 117658213859356)) (node (lf 4093878293) (lf 12101532530700077023240) (lf 141303419363537) (lf 125355600674856)) (node (lf 10920940888539839889416) (lf 8855446076609906966672) (lf 141303956250849) (lf 13422649416)) (node (lf 12550840499) (lf 6510338127) (lf 3359063) (lf 12550840499)))) (node (node (node (lf 1597575) (lf 12819292327) (lf 15504023779) (lf 3457393)) (node (lf 1220629) (lf 1441187619047702576) (lf 136904835670185) (lf 125354929586206)) (node (lf 532509) (lf 1053962173398220994) (lf 1024121) (lf 12214362166)) (node (lf 3288703013) (lf 9076798002144061571222) (lf 3375385) (lf 126459138850916))) (node (node (lf 2617434119) (lf 136352328220840) (lf 1612349146650951718) (lf 3506557)) (node (lf 5838659603) (lf 15369576645) (lf 139104396091621) (lf 1597603)) (node (lf 1351717) (lf 14966989007) (lf 17249018089) (lf 125357211287616)) (node (lf 11879702695) (lf 1827035) (lf 3211569) (lf 138554572243056))) (node (node (lf 110510650499207) (lf 103916399665309) (lf 66528037642343) (lf 15771762704)) (node (lf 963870385950048390) (lf 127007083520135) (lf 1080995317913796814) (lf 16643981347)) (node (lf 56628540153895) (lf 132506252353743) (lf 7449862207) (lf 1925187)) (node (lf 106114751783057) (lf 16980385997) (lf 3375433) (lf 106114751783057))) (node (node (lf 113811198828687) (lf 4362592287) (lf 128108608659657) (lf 10469859356)) (node (lf 4228112407) (lf 114912455614601) (lf 9445818464107210014896) (lf 136350717116456)) (node (lf 11879653543) (lf 14698602707) (lf 1157563659344281824) (lf 138551887888456)) (node (lf 6863008549520194945170) (lf 6376054815) (lf 3539287) (lf 6863008549520194945170)))) (node (node (node (lf 4630814725) (lf 12282405033) (lf 130307497435301) (lf 3375481)) (node (lf 3557007381) (lf 1153027620231151792) (lf 909419) (lf 136350046027806)) (node (lf 6510092317) (lf 14027432133) (lf 1024053) (lf 123157516910646)) (node (lf 11879686285) (lf 15101272279) (lf 3178789) (lf 138553766936676))) (node (node (lf 13355786375) (lf 12819325083) (lf 127008828350631) (lf 3506559)) (node (lf 5838659591) (lf 125907840311429) (lf 139104127590573) (lf 14362632278)) (node (lf 88255274378863047984037892) (lf 13893165199) (lf 16980599003) (lf 136352327729216)) (node (lf 11745419407) (lf 16846151899) (lf 3473719) (lf 11745419407))) (node (node (lf 110512261177481) (lf 139101174472885) (lf 66527500754985) (lf 10940022812)) (node (lf 87421711769747) (lf 127008023044231) (lf 1974385) (lf 98967321215016)) (node (lf 127004935774343) (lf 132505178579145) (lf 210014103650366) (lf 16643981379)) (node (lf 132504104607917) (lf 1679517) (lf 3490121) (lf 132504104607917))) (node (node (lf 936828446616682632) (lf 106115691405495) (lf 132506789404841) (lf 138548935098396)) (node (lf 999903581552459926) (lf 8560226109437932765320) (lf 9445818463007429755056) (lf 12080144436)) (node (lf 10994736881380318609442) (lf 1777861) (lf 3162371) (lf 14362173526)) (node (lf 12148170917) (lf 123710025162911) (lf 3440993) (lf 12148170917))))) (node (node (node (node (lf 9518817198302440767492) (lf 1499191) (lf 1008928926708908190) (lf 3424615)) (node (lf 10134659219) (lf 105015642808479) (lf 132506789388457) (lf 100066161770526)) (node (lf 6509813789) (lf 1695949) (lf 2056419) (lf 125356405981236)) (node (lf 1433763) (lf 188022797295686) (lf 3350935) (lf 125359358771296))) (node (node (lf 10000375941) (lf 12953493673) (lf 1062977070777794724) (lf 3506553)) (node (lf 12147925139) (lf 1630403) (lf 1941613) (lf 12080930868)) (node (lf 1335331) (lf 1941709) (lf 16577781975) (lf 136351656640566)) (node (lf 12684992653) (lf 136903762043081) (lf 3506473) (lf 16107044971))) (node (node (lf 13356032135) (lf 1548349) (lf 9076843046387410583718) (lf 10939924496)) (node (lf 118208171532435) (lf 56630687899719) (lf 7584211047) (lf 15435874339)) (node (lf 125906229436549) (lf 62127843434569) (lf 208915598770236) (lf 14362894422)) (node (lf 1450033) (lf 15101288605) (lf 3375425) (lf 1450033))) (node (node (lf 112710479126669) (lf 139100905971885) (lf 66527500738601) (lf 10469531676)) (node (lf 1286173) (lf 12101532530700077023300) (lf 13577312605488242360368) (lf 109962437656616)) (node (lf 1384489) (lf 132505178546321) (lf 141304224686305) (lf 123158724870216)) (node (lf 132504104607889) (lf 6510338139) (lf 3342667) (lf 132504104607889)))) (node (node (node (lf 1597573) (lf 1396149973036613654) (lf 15101272273) (lf 3375473)) (node (lf 12013723795) (lf 1581121) (lf 136905372803273) (lf 109961766567966)) (node (lf 6509813777) (lf 1794255) (lf 1859763) (lf 136351522422836)) (node (lf 1925307) (lf 1540282755446259734) (lf 3547567) (lf 131956428636256))) (node (node (lf 13221666949) (lf 105565331554472) (lf 1612349146718330918) (lf 3375485)) (node (lf 810733704834072708) (lf 11953940561512599404548) (lf 68727060930637) (lf 12886237248)) (node (lf 1368227) (lf 5302181903) (lf 25233924200) (lf 109964048269376)) (node (lf 4228259887) (lf 136904298930377) (lf 3244331) (lf 16912449643))) (node (node (lf 2751602697) (lf 106115557187765) (lf 62129454243941) (lf 9664225296)) (node (lf 118209782210711) (lf 113812943986823) (lf 132507192058031) (lf 1925283)) (node (lf 30239724216359) (lf 123709085573321) (lf 17249050861) (lf 15302418532)) (node (lf 62125695639569) (lf 1843405) (lf 3547567) (lf 62125695639569))) (node (node (lf 113810124972175) (lf 4362592315) (lf 66527500509225) (lf 123155772080156)) (node (lf 10537312397) (lf 12101532530700077006856) (lf 141303419363505) (lf 126455112319016)) (node (lf 10920940892388331929608) (lf 1761491) (lf 141303956250817) (lf 15772221512)) (node (lf 12148170899) (lf 6510338079) (lf 3424599) (lf 12148170899)))) (node (node (node (lf 1335443) (lf 12282290327) (lf 1876069) (lf 3482023)) (node (lf 1946329107) (lf 12953559217) (lf 8855486620552901755048) (lf 126454441230366)) (node (lf 794653) (lf 5436448837) (lf 991333) (lf 13087719478)) (node (lf 7315267629) (lf 9076770979996205891734) (lf 3473689) (lf 15772450916))) (node (node (lf 9597689991) (lf 1414164371881811994) (lf 131407277777095) (lf 3359103)) (node (lf 3691241495) (lf 13490495621) (lf 132507057823949) (lf 13422362659)) (node (lf 29140078370853) (lf 16040730831) (lf 17249018073) (lf 126456722931776)) (node (lf 11879702671) (lf 1794259) (lf 3375413) (lf 138555109113976))) (node (node (lf 110512261111943) (lf 139100906021045) (lf 62129454243913) (lf 136349106503696)) (node (lf 188437) (lf 127008023109831) (lf 1080995317913796782) (lf 16644333688)) (node (lf 88859811120685952352403462) (lf 123709085573265) (lf 25636487262) (lf 1597547)) (node (lf 132504104607919) (lf 15101173917) (lf 3408201) (lf 132504104607919))) (node (node (lf 927837191354310790) (lf 4228341815) (lf 128108608659625) (lf 15771861020)) (node (lf 105014032031895) (lf 119311039013061) (lf 8892402629997261095088) (lf 138549740404776)) (node (lf 11342766217) (lf 14430134419) (lf 1157563659344150720) (lf 123159664394326)) (node (lf 1482805) (lf 123710025195735) (lf 3440987) (lf 1482805)))) (node (node (node (lf 9463472261) (lf 16711606453) (lf 1062977070778040516) (lf 3408249)) (node (lf 3556941829) (lf 1597507) (lf 1941739) (lf 138549069316126)) (node (lf 532497) (lf 1712333) (lf 827445) (lf 125356540198966)) (node (lf 15906250925) (lf 14564384969) (lf 3162407) (lf 15772467302))) (node (node (lf 10134610055) (lf 16845889723) (lf 131407143297191) (lf 3539327)) (node (lf 5838921751) (lf 15369543813) (lf 130307497500845) (lf 15033172003)) (node (lf 125905692598437) (lf 16040845519) (lf 16980598971) (lf 138551351017536)) (node (lf 16040452263) (lf 14967070875) (lf 3506487) (lf 16040452263))) (node (node (lf 756683911430455428) (lf 106115557073053) (lf 57731273269289) (lf 92369446043676)) (node (lf 102815008792731) (lf 7896134315035445444742) (lf 62129856913489) (lf 100066832859176)) (node (lf 127005875364007) (lf 123709085556881) (lf 210014103650366) (lf 16644595832)) (node (lf 132503030833297) (lf 2072733) (lf 3539273) (lf 132503030833297))) (node (node (lf 7674638247921714299016) (lf 106115691405471) (lf 136904835915977) (lf 10603487262)) (node (lf 999903581552459918) (lf 8560262138234951729288) (lf 2056439) (lf 13087703092)) (node (lf 1433773) (lf 1777813) (lf 3187075) (lf 15772336214)) (node (lf 12685058213) (lf 123710025097375) (lf 3490145) (lf 12685058213))))) (node (node (node (node (lf 1106053) (lf 170428463505446) (lf 1843297) (lf 3457383)) (node (lf 10403094675) (lf 864796144299327662) (lf 136904835899593) (lf 105563719991326)) (node (lf 253969) (lf 1679555) (lf 2056403) (lf 126455917625396)) (node (lf 1532079) (lf 188022797295638) (lf 3449251) (lf 126458870415456))) (node (node (lf 11074117765) (lf 16711688373) (lf 1892455) (lf 3539321)) (node (lf 10537312389) (lf 1728707) (lf 68727060930661) (lf 12214255651)) (node (lf 303139) (lf 1679501) (lf 16577781943) (lf 138550679928886)) (node (lf 15906349229) (lf 15101272265) (lf 3522857) (lf 16108052592))) (node (node (lf 1122313) (lf 68723839311925) (lf 9076870068535266164902) (lf 98965710602256)) (node (lf 118209782145171) (lf 47833655336967) (lf 7584211023) (lf 15436374118)) (node (lf 6641602578041397330052) (lf 62127843418185) (lf 17249050875) (lf 15033172035)) (node (lf 62125695688745) (lf 2072795) (lf 3440961) (lf 62125695688745))) (node (node (lf 918828892453707908) (lf 139100905971869) (lf 66528037642313) (lf 13087506460)) (node (lf 1946378261) (lf 99135754491495030974873608) (lf 13577312604388730732592) (lf 117659019165736)) (node (lf 10920688686960707141640) (lf 132506252353681) (lf 141304224686273) (lf 125357748158536)) (node (lf 8855301943827497320616) (lf 6510338135) (lf 3490125) (lf 8855301943827497320616)))) (node (node (node (lf 1204359) (lf 12282388647) (lf 17248821457) (lf 3408241)) (node (lf 14161207443) (lf 4362592317) (lf 136905372803241) (lf 117658348077086)) (node (lf 6510092319) (lf 1925327) (lf 1728691) (lf 138550545711156)) (node (lf 1053944579064430754) (lf 9076798002144061571270) (lf 3383707) (lf 136354475212896))) (node (node (lf 13221798021) (lf 136351657132200) (lf 1612345848116068390) (lf 3391869)) (node (lf 1237015) (lf 13758963909) (lf 68727060930605) (lf 1597475)) (node (lf 1466531) (lf 100949364644900102929432590) (lf 17249018103) (lf 117660629778496)) (node (lf 7449485359) (lf 1117015867454570696) (lf 3309867) (lf 16913358972))) (node (node (lf 40134926016521) (lf 106115557187741) (lf 66527500755045) (lf 13087408144)) (node (lf 118209782145159) (lf 127008023060679) (lf 132507191861423) (lf 16107044899)) (node (lf 56628003282983) (lf 132505178595529) (lf 16980484285) (lf 15435874371)) (node (lf 91880723694654925561987088) (lf 2072801) (lf 3178821) (lf 91880723694654925561987088))) (node (node (lf 113811198713999) (lf 4362592311) (lf 132506789404901) (lf 125354795368476)) (node (lf 12684861581) (lf 114912455614661) (lf 141303419347153) (lf 15771959336)) (node (lf 10920940892388331913224) (lf 1794259) (lf 141303956119745) (lf 131954818023496)) (node (lf 12282388627) (lf 6376087639) (lf 3473751) (lf 12282388627)))) (node (node (node (lf 1597587) (lf 9076653868811560468630) (lf 130307766132901) (lf 3506545)) (node (lf 3556941843) (lf 17248559293) (lf 9150666052579047833768) (lf 15771877406)) (node (lf 4362313745) (lf 7315497029) (lf 991285) (lf 109963377180726)) (node (lf 11879686309) (lf 9076798002144061472918) (lf 3490073) (lf 131956697071716))) (node (node (lf 10134560903) (lf 12819341499) (lf 131407277777063) (lf 3383707)) (node (lf 5838725143) (lf 125907571875973) (lf 132507057823917) (lf 13423108168)) (node (lf 29139809902597) (lf 14966972615) (lf 16712016089) (lf 15772155968)) (node (lf 16040468655) (lf 2056411) (lf 3359031) (lf 16040468655))) (node (node (lf 110510650499205) (lf 106115557138605) (lf 62129454243881) (lf 138548129792016)) (node (lf 188425) (lf 118211393151111) (lf 1080995317913600174) (lf 16912449571)) (node (lf 127005338443943) (lf 132505178595473) (lf 25636487230) (lf 16107044931)) (node (lf 132503030849681) (lf 16980385949) (lf 3424585) (lf 132503030849681))) (node (node (lf 97316510998665) (lf 4228309039) (lf 136905372803303) (lf 131951865233436)) (node (lf 855771350710796430) (lf 8560262142083443769540) (lf 9445818464107209818288) (lf 100067638165556)) (node (lf 97318121808009) (lf 14698569875) (lf 1157563658807279808) (lf 125358687682646)) (node (lf 1387141674136010772) (lf 123710025195679) (lf 3318163) (lf 1387141674136010772)))) (node (node (node (lf 10000343173) (lf 12953510057) (lf 1062977070778040484) (lf 3424633)) (node (lf 10182836931262867980292) (lf 565315) (lf 1958123) (lf 11274616867)) (node (lf 794641) (lf 15906513101) (lf 16712130791) (lf 126456051843126)) (node (lf 12684992677) (lf 16711885015) (lf 3375401) (lf 131956831289446))) (node (node (lf 13355835527) (lf 12550824091) (lf 9076870068535266394310) (lf 85771570872336)) (node (lf 47832447049751) (lf 8412634141899923931268) (lf 9298240007368015970476) (lf 15033720928)) (node (lf 125906229469349) (lf 16040714383) (lf 16846119099) (lf 13422362691)) (node (lf 16040583343) (lf 16846119067) (lf 3522871) (lf 16040583343))) (node (node (lf 900812293645844612) (lf 139101174472877) (lf 62129454227529) (lf 98966515908636)) (node (lf 102814874558611) (lf 8486430125394151096454) (lf 62129722499121) (lf 105564391079976)) (node (lf 127005338427527) (lf 132505178579089) (lf 141304224751857) (lf 16912449603)) (node (lf 106114751733905) (lf 16980222109) (lf 3162443) (lf 106114751733905))) (node (node (lf 936845489248256140) (lf 106115691372719) (lf 136904835915945) (lf 10940039198)) (node (lf 999903581552427150) (lf 8560262142083443769480) (lf 2023651) (lf 109963242962996)) (node (lf 1417379) (lf 1613973) (lf 3227907) (lf 131955757547606)) (node (lf 12685058197) (lf 122610245099679) (lf 3514795) (lf 12685058197))))) (node (node (node (node (lf 1204357) (lf 170428463505430) (lf 193520556818512) (lf 3506535)) (node (lf 12013707411) (lf 864796144299327646) (lf 136904835899561) (lf 10603749406)) (node (lf 532511) (lf 1794253) (lf 2056371) (lf 15772057652)) (node (lf 1925295) (lf 188022327394326) (lf 3482023) (lf 15033262176))) (node (node (lf 13221601413) (lf 16711590057) (lf 61029808136231) (lf 3187075)) (node (lf 12147990677) (lf 1859779) (lf 62129722662989) (lf 12215148598)) (node (lf 319523) (lf 15906480269) (lf 16577650871) (lf 12885450816)) (node (lf 15906218125) (lf 16711950553) (lf 3162411) (lf 16643981419))) (node (node (lf 2751537157) (lf 68723839311901) (lf 9076870067985174806694) (lf 100065222246416)) (node (lf 100615985488007) (lf 118211393167559) (lf 7584210991) (lf 1925155)) (node (lf 8412490009117514285188) (lf 62128917192777) (lf 16980599021) (lf 15033983072)) (node (lf 62125695672361) (lf 1794205) (lf 3473729) (lf 62125695672361))) (node (node (lf 87420906365063) (lf 9298023808194401632412) (lf 66528037642281) (lf 109961632350236)) (node (lf 1946329101) (lf 12101532526851584983048) (lf 141303419363565) (lf 123156577386536)) (node (lf 10920940892388331929636) (lf 8855446076609906966728) (lf 141304224555201) (lf 126457259802696)) (node (lf 12282405043) (lf 53332690001951) (lf 3359055) (lf 12282405043)))) (node (node (node (lf 1335431) (lf 12282388631) (lf 1153045214564909264) (lf 3441009)) (node (lf 7748434236364146507923) (lf 4362592305) (lf 132506789159081) (lf 123155906297886)) (node (lf 237585) (lf 1794243) (lf 1126035161941164210) (lf 105565330604086)) (node (lf 1417261) (lf 8191327264458147414166) (lf 3326229) (lf 138553498501216))) (node (node (lf 7231862348606289805445) (lf 136352328237224) (lf 13208364209916567142438) (lf 3416479)) (node (lf 3691175955) (lf 125907840344261) (lf 62129722466349) (lf 1335363)) (node (lf 1859747) (lf 14027448519) (lf 16712130793) (lf 123158187999296)) (node (lf 7449468967) (lf 190221820583962) (lf 3178801) (lf 136355548954736))) (node (node (lf 4899282953) (lf 139101174472891) (lf 57731273498665) (lf 123154966773776)) (node (lf 819742003734659206) (lf 118210990497927) (lf 131407143362735) (lf 16107462768)) (node (lf 30239321546759) (lf 114912858284177) (lf 1153060609606910140) (lf 15436636262)) (node (lf 91882494649641645491191824) (lf 1843357) (lf 3342661) (lf 91882494649641645491191824))) (node (node (lf 96217938911367) (lf 4362592303) (lf 136904835916005) (lf 126454307012636)) (node (lf 846763051944411276) (lf 110514274869385) (lf 9445818464107210014928) (lf 131952670539816)) (node (lf 11342766245) (lf 1728659) (lf 141303419248833) (lf 136352864600136)) (node (lf 12550824083) (lf 6376054863) (lf 3490135) (lf 12550824083)))) (node (node (node (lf 873787397950718084) (lf 12953510069) (lf 128108474179749) (lf 3539313)) (node (lf 1946329093) (lf 17248559281) (lf 893035) (lf 131951999451166)) (node (lf 6509797393) (lf 12249124497688531337228) (lf 1024101) (lf 117659958689846)) (node (lf 12685025453) (lf 9076798001593970114710) (lf 3522841) (lf 136354743648356))) (node (node (lf 11208302727) (lf 16845873339) (lf 128108608413863) (lf 3441023)) (node (lf 3691175943) (lf 15369609413) (lf 139104127590605) (lf 14362001443)) (node (lf 55528894308389) (lf 16040714439) (lf 1153058410315186392) (lf 131954281152576)) (node (lf 12819226791) (lf 1794203) (lf 3424567) (lf 12819226791))) (node (node (lf 110512261111941) (lf 106115557138589) (lf 66527500755017) (lf 86871887822876)) (node (lf 153933104447496) (lf 127007486173319) (lf 1076488969238724782) (lf 16912769148)) (node (lf 127005875314855) (lf 123709085556937) (lf 25636356158) (lf 16107724912)) (node (lf 106114751766673) (lf 2072781) (lf 3457353) (lf 106114751766673))) (node (node (lf 792713258540826760) (lf 4228309023) (lf 132506789404873) (lf 136349911810076)) (node (lf 999886538786652302) (lf 7969930299079227113608) (lf 9445818464106941382832) (lf 105565196386356)) (node (lf 11342749833) (lf 1728709) (lf 1157561459784024256) (lf 126458199326806)) (node (lf 12685058227) (lf 123710025162959) (lf 3375457) (lf 12685058227)))) (node (node (node (lf 11074084997) (lf 16711688375) (lf 1044961022799544484) (lf 3449251)) (node (lf 99516339626131) (lf 581699) (lf 1925347) (lf 11275624488)) (node (lf 794689) (lf 1679557) (lf 16712130775) (lf 15772074038)) (node (lf 11611185293) (lf 123709622509769) (lf 3424553) (lf 136354877866086))) (node (node (lf 11208417415) (lf 16845856923) (lf 9076870068535266394278) (lf 86871082516496)) (node (lf 47832446984199) (lf 1630279) (lf 9298226494919463764140) (lf 15301640227)) (node (lf 125905424130181) (lf 8781650092566125265038) (lf 1135045110511911098) (lf 13423370312)) (node (lf 16040452239) (lf 1843419) (lf 3391803) (lf 16040452239))) (node (node (lf 86321394720901) (lf 139101174472861) (lf 62129454227497) (lf 100066027552796)) (node (lf 981886983952629915) (lf 8486466157489704943750) (lf 13577312605488510992464) (lf 11274838056)) (node (lf 127005875298439) (lf 132506252353737) (lf 141304224751841) (lf 16913031292)) (node (lf 132504104607913) (lf 1135030266031079580) (lf 3244363) (lf 132504104607913))) (node (node (lf 936845489248256136) (lf 106115691307167) (lf 136905372803301) (lf 92369580261406)) (node (lf 253981) (lf 8560262142083443753096) (lf 2023635) (lf 117659824472116)) (node (lf 1532077) (lf 118761350267028) (lf 3252619) (lf 136353804124246)) (node (lf 12148056213) (lf 122609976598687) (lf 3539297) (lf 12148056213))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x155a3dac2c30705 0xf9c1c447b784ee 0x1ee631a85e887cf 0x181421647bb8ba2) (w 0x16d22c3c5ed0b0e 0xfac3db47bd8c6a 0x18b6317862c8f7f 0x5e413a814b0409)) (q (w 0x15fc2cc85ab0272 0xc2bc857d0af6 0x1404285843e8273 0x1f0626185548b33) (w 0x17ac2c286370aad 0xfec1fa83108f87 0x1f1e05e82068f8b 0xe3c1c8852305b9))) (q (q (w 0x1f2e31a86328f93 0xfc43e6c7c30709 0x13fc1ca47cf817a 0xfdc163838f871e) (w 0x1f46159837e872b 0x18b430647d38152 0xf9e05a83e68c1b 0x1c2438684b10e05)) (q (w 0x15842af872e8c5b 0x1e3c2b6873a8fab 0x9fc0c647d78faa 0xea437e47d984f6) (w 0xea439547db8e16 0x18d430c47dd8e72 0x18cc2ab47df8c66 0x18dc2ad47e18b1a)))) (q (q (q (w 0xbea2adc6030b0a 0x12c420d45858562 0xb3422147e38562 0x17ee2fe85fa8fcb) (w 0x18e23f3c2cd0725 0xb3c1c747e98b12 0x1fb613685568fd7 0x1e0a2e1c6350b85)) (q (w 0xd7c17e47ef889a 0x180431a860a8fe3 0x1fd6283854e8fe7 0xc042d685f50bc1) (w 0x28c00b45ad82f2 0xcae19583828bc3 0xc422fac4c30ab1 0xbf23fbc3c707b2))) (q (q (w 0x5a18cc2fb0632 0xe4a3adc6d30eb6 0x170c31947f9859e 0x187630f861c8b87) (w 0x18d430046338b8a 0xec418f83108ff7 0x163430084288ffb 0x17a41c247ff8986)) (q (w 0x1a2400b48018b1a 0xb243b046898cfa 0x6140f8480385a6 0x4ac114822502c2) (w 0x201e0898666900b 0xdfc18f8311078e 0x146c3b248098ed6 0xa437e841f1017))))) (q (q (q (q (w 0x20c00b802b0152 0xdac09587c91012 0x178605485e08057 0x1dc420d85170ec9) (w 0xc441eb8323063e 0xb6c015876b0762 0x10e421b80430546 0xbfc00f82008057)) (q (w 0xab41eb831b04ce 0xdb41b78311002e 0xed4287450d8a1a 0xab400b831103d6) (w 0x1784286837f0566 0x1ff63fe837e8a1b 0x812404c4bf09e5 0x16342da880d84da))) (q (q (w 0x1f263fe87c8901f 0x3d419a83bb0801 0x162c2f843bb81fa 0x107a1c5c5bd0716) (w 0x14f428747fd8562 0x6143fb850c9023 0xe0a286c16102f6 0x86c286481387ca)) (q (w 0xea40958225044e 0x22c04387c88a1b 0xdac106822b100a 0x5840c2853e8f93) (w 0xa8c3fb48058256 0x16242f78382902b 0x9b41f282050b76 0x17ae30f85ea902f)))) (q (q (q (w 0x206e1c188198c6e 0x17e440ec61f0ba9 0x18dc30f85b6903f 0x20862ab82050b6f) (w 0x106c20f81a10979 0x2096131818c9047 0x183c2cfc61f0b3d 0x20961298824904f)) (q (w 0x106a414c2bb1045 0x8e4142482b896e 0x1602416c0fd01ee 0x7ac04745818b06) (w 0x20be14585748b07 0x17ba418c5fb080d 0x20d62dd88338bfa 0x34241bc05505fd))) (q (q (w 0x14e428748398112 0xfac13b88209077 0x20fe1ce8536907b 0x5c60d8817102c1) (w 0x8a4420c11f0e59 0x2102421c12b02c2 0x1bfa421c843043e 0x10741128775026e)) (q (w 0x5a40e481310e5a 0x17642c485a302d6 0x13c234834705d2 0x13dc372877d097a) (w 0x210c0bd81b102aa 0xb6c3b08303065e 0xafc151877b0752 0x10e421d80430292)))))) (q (q (q (q (q (w 0x10dc28e85370a82 0x2ec1dd86829087 0x17a41f38389015a 0x11a417485d10b1a) (w 0x101415f8347009e 0x20d641a82088bd3 0x1c52422c0bb0712 0x211e36d85e90752)) (q (w 0x212615f83e5108a 0x1c84425c3e51089 0xb6c19784f7109b 0x6dc0d888490752) (w 0xa8c10f81610372 0x10c0a4812b057e 0x1c8440b8736909f 0xea416d832f09ee))) (q (q (w 0x1b72428c2bf0546 0x211a2f4c7dd0bd2 0x6c442885e9102e 0x14a40b081b9036e) (w 0x10c0a4812b057e 0xeec34245e987ca 0xb6c19c84050212 0x47c29b82a30752)) (q (w 0x17a410882130777 0x14dc421884f0086 0x211e21b843b0a3a 0x168c427c5fd0bb1) (w 0xd1c0b582e910a3 0x1bd2429c1c908d2 0x1c3a40bc8170a32 0xf9440b8845908a)))) (q (q (q (w 0x211c0ab82270452 0x205e0a482bf1086 0x205a2cbc58b0b2d 0x205e21b851d107e) (w 0x15f62bf857d0005 0x13c427b831d097d 0x210e02788528aff 0x2042423c0db01f1)) (q (w 0x162c2d2485386e2 0x162e2c585bc8b4b 0xba22dec1550319 0x13c42ac34708d2) (w 0x16ae2d5817890af 0x6322efc5df0601 0x9440c6424b8496 0x184c308485984c2))) (q (q (w 0x176c2d281688c23 0x1cdc027846910aa 0x175a42dc72b0dba 0x12e420e485d8c26) (w 0x2186059820a90bf 0x1982431c1350271 0x219e08f88658226 0x15e62bd85790005)) (q (w 0x21822bdc21f0e75 0x4dc431486984ee 0x21ae41a838690c7 0x184c2d0486d8176) (w 0x1c92437c5930b43 0x1fa42a9484b9096 0x2ec10445ef8bde 0x5c609581708fd3))))) (q (q (q (q (w 0x21c61ce85e90e59 0xa8c439c3a905b5 0x1b94421877c90eb 0xcbc169880309ee) (w 0x20fc43a4803857e 0x10ec02181491006 0x21d621b851d0a6e 0x21d42f4c3810bd1)) (q (w 0x6c40aa815b10e2 0x10dc28e85370876 0x84c1c083ba90eb 0x4ac43a81610422) (w 0x84628e84370086 0xb6a1ddc51b0d21 0xa8c27b83a9065e 0x21d415f884c90eb))) (q (q (w 0x2112426c5370702 0x55c15f83e5023e 0x2102108c1490422 0x147429b8211073a) (w 0x21d43be4211886e 0x218a420c537109a 0x2bc05b8273038e 0x824102816b02d2)) (q (w 0x16342c485b50b46 0x11a442a85d10bb2 0x1bfc3b08589809e 0x1adc3bc86e50e2e) (w 0xea442088490e82 0x6dc29b82bf073a 0x87c0b881610372 0x14741088229044a)))) (q (q (q (w 0x10dc02181490256 0x210c3b041b78876 0x6e6396877d0dca 0x1b72108c11f0e6d) (w 0x146c38d45a3823e 0x1de628d87308bb3 0x21061ed856110cd 0xb2428641b7836e)) (q (w 0x10dc021851d0546 0xf6c433450d8872 0x211610d81609087 0xb6c18581b70a7d) (w 0x107a424c0430546 0x17a429b484d8576 0x12fc27985750372 0x143c1b78017109a))) (q (q (w 0x8940fb81fb1092 0x10dc0a4851d057e 0x89c09584390876 0x6140bd8405036e) (w 0xcbc181815b0362 0x61c28682a305b6 0x89413341b98086 0xa8c0dc82d30fee)) (q (w 0x61c0c2817b036e 0x7de11288668373 0x61c15182d30fee 0x21c42f48802897f) (w 0x10ec21b81490a66 0x14ce02182a305b6 0x17a62ba81431011 0x5c2ba884d1011))))))) (q (q (q (q (q (q (w 0x216a3fbc1f903d6 0xdfc20c84f3023e 0x17a400b814706de 0x14dc3fb82010262) (w 0x52428e82bf0a66 0x178421c843b086e 0x10140db82270256 0x6e40ad81b102f6)) (q (w 0x12fc16d832f0606 0x10c0c3850d0546 0x4ac1138845044a 0x8dc13341b98086) (w 0x16d41044419834a 0x16243d844bf8b1a 0x1cec114856b0de6 0x14643d586d50eba))) (q (q (w 0x2012286c149057e 0x8a43e4850f076a 0xa8c286871f0e1e 0x14361b5839d0086) (w 0x1432299c5190e49 0xb4c1ce802b023e 0x6dc21c851d059a 0x212c3c0402b8372)) (q (w 0xafc01585190873 0x1f2015c1b70292 0x76c03e450d80c2 0x6dc28c857a8b13) (w 0x146c3cc458d8056 0x17a608f858c8bc3 0x143a3e4c3e50dc9 0x23a3fbc36f03da)))) (q (q (q (w 0x1a02401c0a101b2 0xf9c13480ad01fa 0x18dc2f685570712 0x17542eb861f0c26) (w 0x15ac38483e510ae 0x1bfc37b86fd0db2 0x6e415f811f0b1a 0xb241698339066a)) (q (w 0x3ec41c80fc87cf 0x1f0c08482690d02 0x1bd405d83e50712 0xf9c0ab802b0dfe) (w 0xcd40dc8043057e 0x10e2015c2d30672 0x47c39d43e78292 0x205c1f3821f0873))) (q (q (w 0x6dc15f82d30056 0x14dc41f88728057 0x44c32e41b78546 0x6e42f48707102a) (w 0x10c21b802b036e 0x47c37b402b8a3a 0x6e631a85d0836f 0x175c30985ed1025)) (q (w 0x163631a859c87cf 0x9dc3e745b58b6a 0x21604280f68baf 0x143a2f4c36b0721) (w 0xe1a11ec23f047a 0x954125423f815a 0x956190841c8497 0x214417347cf883e))))) (q (q (q (q (w 0x2026413816a900b 0xdfa40ac01f05fd 0x9c42ab481786d6 0x13c0b5482787e2) (w 0x1fa422c4691073 0x130c2a9484980d2 0x214630f86369097 0x147423784110885)) (q (w 0x216e1fb838c90ab 0x218e27a843509f1 0x21c612c87ad0495 0x21ce126825b0319) (w 0x10a243ac33709a9 0x10fa3f9c4e10fe6 0x187c30748778822 0x21ee30184e110f3))) (q (q (w 0x10aa305c60b09c5 0x129626184a510f6 0x10a23dbc3f10f6d 0x156c215487b8986) (w 0x214642886028ab7 0x1bec38387c50d01 0x181630986048f8b 0x103a309c351081d)) (q (w 0xfdc207487d87f2 0x1634300487f86a2 0x175643c85d48b1b 0x9020e0c0690381) (w 0x20641c2487981b6 0x17a61cc85e89103 0x220e23584590ecd 0x10aa442c4b10a9d)))) (q (q (q (w 0xe422148878986 0x222e29184469113 0x110a001c5810005 0x1606208846d0a46) (w 0x1fa446c04d05d5 0x1a407e436186c2 0x2246033807e911f 0x1722449c2d105f9)) (q (w 0xb0c21645c98b96 0xfc444088268b97 0x2256035833e9103 0x225e32a81cb0f61) (w 0x6e630081b905cd 0x106a300c61f0c05 0x632301c4b3055e 0x10f230fc25d049e))) (q (q (w 0x91c33348998822 0x119c3b6489b8ee2 0xfc42ab489d88d6 0x940cf8146913f) (w 0x4b40f841478252 0x14fe250853e83e3 0x134226bc49d09ad 0xa8c16f44d1893a)) (q (w 0x134e24e84d285bf 0xb6a16ec2a305b9 0xa8415e42db8546 0xe561cf8394857b) (w 0x13520b0c12b02c1 0x126c25e44d5893a 0x5160948144897b 0x106241fc51f107d)))))) (q (q (q (q (q (w 0x127443a44198a92 0x54e09381528a93 0x1292155c29d0555 0xfbc19544a58896) (w 0x4e609281388657 0x5e22d3c5a702f1 0x16fc11941798b52 0x16a62ee83008467)) (q (w 0xc5a180c5e30601 0x179c19643178bca 0xebe2f983ae865b 0x8ca196c6350659) (w 0x17f42ca42338c5e 0xc5e2fe83168b2b 0x169a2cdc6270b35 0x189c2d445a78c4e))) (q (q (w 0x5e631481788b53 0x5a2c7c5c10b1d 0xa9400b43098612 0xa861508016854b) (w 0x5a2dfc6ad002d 0xa6c00b45c18ea6 0xa8e15180168537 0x5a153c2a7002d)) (q (w 0xc3c00b4305860a 0x17763708016861f 0x5a2f1c74b002d 0x1ca400b45e58e7e) (w 0x17ce3af80168bcf 0x5a2fec757002d 0x1c4c00b46278e86 0x18be3a780168c53)))) (q (q (q (w 0x5a31ac747002d 0x193400b46ad8df6 0x5e33280168c9b 0xc4200ac0150621) (w 0x2c18846658d62 0x4600883108017 0x16fa188c6cb0cc9 0x1b242e045bf8246)) (q (w 0xa6e357829a8b83 0x1772153c12f054d 0x1b042f145dd8d3e 0x179635a85e48bc7) (w 0x17ca2f3c6ab0bcd 0x1b3c2fe45f38dae 0x189e35c86268bfb 0x18ba314c6a70c51))) (q (q (w 0x1af431a462f8d8a 0x199635186ac8c6b 0x5a321c6430c99 0xac417f40178cb2) (w 0x1d6a326c35f0902 0x1ea40058011002a 0x1ac629284428d5b 0x162c10346c982ae)) (q (w 0x9dc3e346cb8c76 0xd7c24782fc8dc3 0x1c242618704891f 0x144428987988df7) (w 0x1ca628a87028e27 0xe6c1bf473f8a26 0x1d1e1a382ea8e87 0x6323a5c28b0aed))))) (q (q (q (q (w 0x15f23a7c1d703a2 0x54421540af815e 0xe4a3abc4c30ea7 0x4940b3475f8a0a) (w 0x30c04747c7824e 0x27c06c81eb06e6 0x1ea43a78652811f 0x34c103409f8da6)) (q (w 0x21d610b872281a7 0x19b2450c5a10c41 0xf6c33448a387b6 0x44c28988a2914b) (w 0x229e0a8842c9147 0x22a613b83eb0ab1 0x22ae05180a90535 0x19da456c2cb05ed))) (q (q (w 0x22c608988af87b6 0x22ce1ff83fd0d59 0x179a45ac8a31161 0x22de0058011002a) (w 0x20245cc14f0411 0x224202fc05f00aa 0x2dc057489180a2 0x27604e80d6815f)) (q (w 0x2de0598277040d 0xa623f5c0c90fd5 0x3243fc48bb84d2 0x22f645a87128ff3) (w 0x17e02f88910eb5 0x1ecc448c5170f2d 0x1d6a45ac8b5117a 0x155245ec0c30192)))) (q (q (q (w 0x8ba0d5c1ab035a 0x16ba0d6c20103ce 0x8120e7c1cf0b4e 0xb341c645a784e6) (w 0xe6c1c845af8a46 0xa0c0e048bf86d6 0x49c09281688383 0x96412b86789183)) (q (w 0x231602781689187 0xba2463c2cd0879 0xb415048c9809e 0x5400885e29197) (w 0xe6c3f348cd8016 0x188429547e786d6 0x21bc0b648cf8b42 0x2346427862290df))) (q (q (w 0x21c612c86d710e1 0x22da465c1291195 0xd5403e48b78e6a 0xf6c32a48d380d6) (w 0x5415148d58c7a 0x236608f873091af 0x236e265815b087d 0x5400580110c4d)) (q (w 0x207c17548dd8ef6 0x23861eb86ac91bf 0xa62471c15102d1 0xdac2d748e583c6) (w 0x13042a945af8736 0x11dc16682fc91cf 0xd341ac86ac91d3 0x1efe2db87be91d7)))))))) (q (q (q (q (q (q (q (w 0xdfc476c31f0579 0x23c600380a311df 0xb9a479c53b0a9d 0x4446548f58552) (w 0x23e6136820691ef 0x162c30448fb8f7a 0xfa41f185de91fb 0xd9e197836691ff)) (q (w 0x7660ec81d30319 0x101a480c2bf072d 0x2a400b48df91be 0x32432b4903814e) (w 0x235a482c0a71206 0x3ba46bc2c7059e 0x2da0a3c201028e 0x18ec3f649078b16))) (q (q (w 0x1cc428b873a9213 0x243605182a29217 0xe32487c36b0fa5 0xbf2488c2c707fe) (w 0x28c481491380a2 0x245628b85f29207 0xa8c096883b0621 0x6ec0b04917854e)) (q (w 0x1eb248cc443087a 0x28c1bf491b8a2e 0x18242c5880c923b 0x14fa304c1510eae) (w 0xdcc152491f876a 0x248e421873a9243 0x89408f87310a2e 0xdf410048b5916a)))) (q (q (q (w 0x249e19984d4924b 0x1cf2494c0a70401 0x24ae14f829d05c6 0x24b603f801b00f9) (w 0x10ce219833705b9 0x1f403f801b00c9 0xfec1a5840e8037 0xa1c0c28288925f)) (q (w 0xc940758064850f 0x1e403f81990046 0x3ae19a82de8047 0x2222144c89f0cfd) (w 0xf6c32d4889806e 0xe4419a82dc913f 0x147c1b989318726 0x1b8c22b86ea9267))) (q (q (w 0x24de28a86d8926b 0x24e625a81410839 0x10fa49dc4650ddd 0x1072015c43d0056) (w 0x104420d493d8822 0x128c4a0c46f127f 0x25161b583929287 0xaa4a3c8510855)) (q (w 0x252628e846f0822 0xcb24a5c0bb0709 0x1ee426282c10656 0xcb63dc83868657) (w 0x1552174c5d105d1 0x3344a2494d90a2 0x25461af840e929f 0xe1a4a9c1270409))))) (q (q (q (q (w 0x104428749558176 0x256628d874892af 0x157c4adc5190eb9 0x257e11386de92bb) (w 0x1d224b0c2270df1 0x9b43e149638a2e 0x229c36f496587ca 0x1d5423a848d0e9a)) (q (w 0xa7c22482e3068e 0xb8e302885d053a 0x25224b3c5190df1 0xa7c4aa49698982) (w 0x25b6164843c92d7 0xa7c40983e50f85 0x25c6393826d12df 0xb9a4b9c523118d))) (q (q (w 0x2c14d497591a2 0xc6c1a88977802a 0xf343ae49798ea2 0xb9a4bec51112f7) (w 0x25fe14e829f08d6 0x24624c0c5230725 0x260e29182cd0822 0x229a4c2c1a10289)) (q (w 0x23442954987853e 0x2346027846b12fe 0xbea4bfc2b106fd 0x1ee44aa4989859a) (w 0x2534214498b8c32 0xf6c331498d8986 0x264608f8744931f 0x1d124c9c353081d)))) (q (q (q (w 0xf6c33183cd0226 0xe4419a83928cc7 0x147c1ce8390932b 0x266628e8536932f) (w 0x11bc4ac499b88f6 0x267e18f837e933b 0x1c9c4d0c22512cd 0x198c3ae89911347)) (q (w 0x269608f87268cc7 0x26324c3c45b130d 0x89c4b3498d853e 0x269e1d3853692cf) (w 0x26a628e84750a6d 0x1d724d5c46f1331 0x258c3ae49a19342 0xe340208390935b))) (q (q (w 0x32416a838e935f 0xdac1ce89ae85ab 0x11544c649b18a3e 0x57419d84d4931b) (w 0x14da0aec443087a 0xdc400849b38746 0xc641c9838f0662 0xfc28f83a305fa)) (q (w 0x3241cb4319806e 0xe842b48536936b 0x21544b149b78a3e 0xe3c4db815c92c7) (w 0xb64221803f0742 0x12c420e415d8a3e 0x26862b089a09373 0x13c17387bb12a9)))))) (q (q (q (q (q (w 0xa7c11386df08d2 0x44c4c747bb853a 0xe9c331498f8eba 0x257e4c6895e8cc7) (w 0x25be4b7826d1345 0x8a436f815110d9 0x1d72436c971053e 0xf943f6496792ce)) (q (w 0x204c40c856b0e4e 0xdac3a14813853e 0x162c47c47438562 0x25c630c852a9033) (w 0x13e24c6c3f90fd5 0x444bc49a383be 0x25de008897692f3 0x25e2479c4b111e5))) (q (q (w 0x25da4bcc3510ea2 0x69c25e49778ea2 0x26f61b7897e9377 0x25da4dfc411083d) (w 0xa424e0c3f307ee 0xb2417a49c384da 0x2f41c586e0938b 0x1cf44c3874c8717)) (q (w 0x23e2370c48b08ea 0x8a439389c78176 0x10c40a886df1393 0x14743a0874d0986) (w 0x21ea218c29f0a3e 0x121c4ac444b8896 0xe2e1c5868690f7 0x25661f0829f07ea)))) (q (q (q (w 0x25644bb83fb0715 0x27043a083e1053e 0xe2e38883cb081e 0x1d524acc1a50979) (w 0x11bc4d6495f92be 0x1eec158873c9383 0x26b43a884111046 0x257c3a687551382)) (q (w 0x1c9c4ae86f904da 0x1c441e585690ada 0x25f43ac838b0abe 0xb4c1df89768f77) (w 0x1eec3a0815d1232 0x270411389ad0822 0x9b44af874d0a3a 0x15b44ae87270df2))) (q (q (w 0xf2c1c5855f0ad2 0x5764be87590e22 0x261c0a489630e99 0x17442d287fb02d6) (w 0x72c02682e50bb6 0x1d5439e864b08d2 0x25e41a58353065e 0xd0414e829f12ee)) (q (w 0x25f43ac8711077e 0x14da172c97b02ba 0x1d6411386f910f6 0xe2e17286df12fa) (w 0x1d641c5895d12c1 0xe2e17286df12fa 0x24aa325c7ff0ba1 0x10a4303c607109e))))) (q (q (q (q (w 0x130c14f82e108a6 0x1d72214c51d0e9a 0x1be44bb85190782 0x10a439e82270696) (w 0xb9436f815d0682 0xb964be87590716 0xb943aa83bf12f1 0x20742e242e582ba)) (q (w 0x57418d82e48717 0x5764be8759074e 0xb960ae88b50e89 0x12143a4851b0df2) (w 0x171630389868853 0x1c44172846f0e9a 0x10a439e83470892 0x1712172c15d0e8a))) (q (q (w 0x10a439e83470892 0x1716388815d0e8a 0x1be42e2899d0e99 0x192c49542e585ca) (w 0x1cf41a38449053e 0x1d340ae87450852 0xb9617286df08fa 0x5743a282291349)) (q (w 0x17161d485368853 0x181438882e50862 0x25ac2f885ed0b16 0xf9c49544318e22) (w 0x10c439e834708d2 0x1d1414f84290dbe 0x72427143e782ba 0x10c641f87408853)))) (q (q (q (w 0x20ba172c2e507ce 0x57417284d90a82 0xf9c4d0872687cf 0xc6448c43e785ca) (w 0x89c45a841110aa 0x147c0ae87450ea2 0x181e23d8741059a 0x1584393815d1321)) (q (w 0xb961f3875d05ca 0x147c48c83190885 0x155218cc47b059a 0x104418c43e784da) (w 0x25fc3fc88aa8633 0x54441e868706d6 0x181c36f874d116a 0x5743a28711044e))) (q (q (w 0x181e1d1851f0702 0x1be441f855d12b5 0xb943aa848b0c0e 0x21b428e874c8c0f) (w 0x5743a287110a6e 0x157430387410916 0x192e1d482e50eaa 0x5743a2896f0e21)) (q (w 0x1d72303c6070e82 0x202303c6070c96 0x2722031c35d00c6 0x1c444b585f10b16) (w 0x1474331853686bb 0xd7436f89870e9a 0x25ac2f6860505c6 0xb943aa87111026))))))) (q (q (q (q (q (q (w 0x5743a286070e7a 0x26921aec43105c7 0xb943aa835d0ad6 0x1b821aec15d0e8a) (w 0x13c1ae84490372 0x1d54388829d053e 0x6e6303873d05ca 0x1d0441f855d12cd)) (q (w 0x6e436f848d05c6 0x1d620dcc2e50eaa 0x24fa0dcc1b90a22 0x6e44c7429d8562) (w 0xbd20aec15d0e8a 0xb1c1a684810562 0xa7e16e838c8373 0x106a171c3710721))) (q (q (w 0x261420d42e58a12 0x10c6284835d883e 0x5122f6c5270429 0x15417b419f833e) (w 0xe4416c89208c0f 0x1352325c523071e 0x148c3f34663836a 0x9cc13a85ac8d0f)) (q (w 0x1b8601681448dbf 0x107437cc41b033a 0x99613286608e23 0x2252364c4110d91) (w 0x11942954727869e 0xdbc05185828e7b 0x21604180848e83 0x1d261a583570021)))) (q (q (q (w 0x1d363de80bb040d 0x2643a8c3db0ce9 0x12ee25d84208eab 0x1f1a364c4730d91) (w 0x72422f880d0b6a 0x1d6609385690d9a 0x20cc3aec3e50709 0x1f9e10487bb8b76)) (q (w 0x22d435d47ff8176 0x89435484130eb2 0x89c34e821b0d4a 0x16ec41983848eb3) (w 0x20be28c86a09027 0x162c436c63b0f81 0x225628c86d490f7 0x10aa455c5170d7d))) (q (q (w 0x11bc455458d8b1a 0x172e09385ca9157 0x1b34490c8870d85 0x49c24084711257) (w 0x49c462495b8892 0x120c49548c5824a 0x1acc462869d08e6 0x1694224812712b6)) (q (w 0x24ae30c87fb0c4a 0x243a4aec5110da1 0x144c35f490f8736 0x1b42495c92b12bf) (w 0x24ac224821b0a56 0x1b52495c21b0da2 0x2d444049618a22 0x21de0ad88769103))))) (q (q (q (q (w 0x23122dfc0a30b7d 0x12c44b048c5919e 0x1b52467c5130d7e 0x523f1c5110fc6) (w 0x232c15783731076 0x258e258841d0836 0x1afc208892b0fc5 0x1acc22c86c308c6)) (q (w 0x1a7423386cd08d6 0x1f8e10d86d10432 0x154a4b0c56312c1 0x1f2c35d896787ca) (w 0xd8c27984c10c32 0x49c0b4804b0c82 0x72436681c3024a 0x1aa431285a50f8e))) (q (q (w 0x1f8c46286b30a56 0x24ac10c869d0da2 0xd8c27c89610436 0x24ac35481c90d9a) (w 0x231435987c70386 0x16940b4804b0c82 0x494093852b0c4a 0x1b4410c869d0fc6)) (q (w 0x1b324b0c2170436 0x85c35481c9119e 0x16943e38961119f 0x86c368852b0c4a) (w 0x258610c869d0fc6 0x18942d288cf0f8d 0x1f8c10d86d10a56 0x15ca467c2190d3a)))) (q (q (q (w 0x16041cf815f12c6 0xb3420888e90992 0x10ac36145738a4e 0x13e427984c10ae6) (w 0x1aa40e486cd06c6 0x85c0e186c7024e 0x1a74495821b03ce 0x233c4af87e30432)) (q (w 0x1acc32089610d6e 0x5a402288c50096 0x18642d287fb0f8e 0x494093852b0c4a) (w 0x86434e821b0da2 0x7243e345738fc6 0x1b0c4c186be8fc7 0x11ac22c84630d66))) (q (q (w 0x24f2467c4490d3a 0x1afc361813d0962 0x1186224846108ae 0x23a62dc86050855) (w 0x24ae359848b0d99 0x118623284610d99 0x20344afc7bd12e1 0x1184235869c92c3)) (q (w 0x119c111869c88c3 0x25ae25886cd12c7 0xe124b7c58b0411 0x147c4d94835906a) (w 0x25e60a0885e92ef 0x1aec112811f0d51 0x1b424bec3cd12f7 0x1aa24c1c97d118a)))))) (q (q (q (q (q (w 0x1a74111896192c2 0x15cc35281271306 0x260e224897d0da2 0x18643fd895b1169) (w 0x11244c186b30a56 0x25f436883cd0d76 0x1f1c0e1829892b7 0x260e29586250b4a)) (q (w 0x218c20d82f30ff1 0x148c208850503b2 0x1b0c2a788f30b02 0x25ac35982cf0d9a) (w 0x1184467846708b2 0x88c34e88b51306 0x9a413686a904b2 0x15cc35286c70246))) (q (q (w 0xf3435d86b712b6 0x16fa091c97d0da2 0xe6c487897f0fd6 0x155c35f83e106d6) (w 0x14ac23085130d66 0x1ef42c586190c76 0x15cc352812312a6 0x48e4be86d10d6e)) (q (w 0x49c091883d0cf5 0xf3435d85730d4a 0xf3435d81270ffe 0x1a72091c5730d4a) (w 0x89c35486cd0fc6 0x14ac36885610aba 0x16e43de85a10c32 0x104446342f38246)))) (q (q (q (w 0x1f04261894688c3 0x24823f1c1270b7f 0x186435987fb0d0e 0x2ec29588c50d6e) (w 0x89411186d10d3a 0x1a94093826d0d52 0x254c10480ad0ae6 0x15cc352812705e6)) (q (w 0x15944b086d085e7 0x49c17986cd0aba 0xbce09185730d4a 0xf343ffc11f0d75) (w 0x1b344b186d090c7 0x48e09185650ac2 0xbcc09188630d51 0x1acc2d088448247))) (q (q (w 0x72440683190b72 0x26dc3ac86cd0d7e 0x1b1c09388ab0a6e 0x48c36a85730d4a) (w 0x1aa4113869d0a3e 0x1f8a179c3a1044a 0x15a4366826d08aa 0x89c34e85730d4a)) (q (w 0x203a363c2250d52 0x72449547e3824e 0x5a4407c7c7009e 0x14dc22487e30b3a) (w 0xe8417986c30d8e 0x15cc3528125024e 0x1aa4113869d0a3e 0x89435487ff044a))))) (q (q (q (q (w 0x9b42db855485e7 0x15cc3528127101a 0x130c2c688c08fc7 0x11bc34e86c3009e) (w 0x20362248127090e 0x5840b8806906c1 0x12c35980430c82 0x211421f843d008a)) (q (w 0x72433d84c102ca 0x1b3420887b70fc6 0x15a429686bf0d86 0x1a7409287590d8e) (w 0x168411286a9044e 0x8242c5863b0b72 0x1a9417986b70176 0x25fa092c1270ae6))) (q (q (w 0x1acc35f87fd03fe 0x1aca1b0c45b089e 0x172c15f80450fe2 0x1b341b0842d1182) (w 0x13fc28e86c30f82 0x9b41d389a709fa 0x89435482270d3a 0x18ec2dc86050b42)) (q (w 0x1adc05d82090b16 0x49c2b986a505e6 0x203c4604125824a 0x16e42d081250892) (w 0x1a7435480bb0412 0x1a940938227044a 0x49617986b70ae6 0x221a179c1270fd1)))) (q (q (q (w 0x25bc31d4127824e 0x496092897a86c3 0xbce05d87bb05e5 0x2572296c8a102d1) (w 0x48e09186d5024a 0xcdc16d4125905e 0x1b422e5c43f0ae7 0xc7420d46418a2a)) (q (w 0x49e09386c28cf7 0x101a363c3ab0a6d 0xf3436a46d187ca 0xbcc3524759824a) (w 0xbce3ac86bb043e 0x1a9625883791281 0x1ffa35dc51b0d7d 0xbce17986a90eb2))) (q (q (w 0x19023acc4870d75 0xbce09186a105e6 0x22523dbc52510ed 0x1eee09186a10aba) (w 0x1eec41f847f0d75 0xbcc35b81230d42 0x121440686b28d77 0x1adc41f851b0d7e)) (q (w 0x1a8435d86cd05e6 0x158444a47bb8246 0x1eee09186a10f76 0x49a3f1c55f0ffd) (w 0x20fc28d86bf08de 0x16743fd82f30d6e 0x72409186a10f8e 0x1b543f186bb0d9a))))))))) (q (q (q (q (q (q (q (q (w 0x49e3dd86a9024a 0x1b0c158854b1281 0x115441f86bf0d66 0x49c224845f08d2) (w 0x1aec36681250daa 0x1b52093c2f30d6e 0x1aa441f81250fc6 0x1a7417986b70452)) (q (w 0x49c34e8759024e 0x1a8432081230d42 0xc9c4dd41238246 0x49e1b58996824b) (w 0x1932179c39f1319 0x1474015445f874a 0x190628e89568057 0x6e2326c527129d))) (q (q (w 0x11543ab41b98736 0x1a8600689328d3b 0xcaa354c0831209 0x13f4222432b87de) (w 0x113c3a943ef8882 0x11161b788f08883 0x23da195c3430655 0x220c49a46b3802a)) (q (w 0x1aee0a882088d6f 0x1cba35fc3cd0e5d 0x1b0e1ed83cd10ce 0xaf2366c8430e5d) (w 0x35a15ec02d082e 0x1e4c46646d58176 0x1d66054890c8eaf 0x1dfa3ddc5170f25)))) (q (q (q (w 0x1c4c3d947c787ca 0x1fa6289875a8fc7 0xfc41c247f18bc6 0x1e0a05ec0bd0fff) (w 0x14443c7480d8a26 0x18fc08b8656901f 0x40c085863c905f 0xe41c7410b905e)) (q (w 0xacc303482f806a 0x2d605a87fe8c0f 0x1ffe28f855d0a6d 0xa2bcc1230af1) (w 0x48c2be40038246 0x16ae09185aa8afb 0x16b20bcc12302f1 0x48c0e745ad8246))) (q (q (w 0x2be09180ae839f 0x1182091c1230dbd 0x11cc21f446188e2 0x13ca0abc41102ae) (w 0x138a36fc1a1032a 0x4431a4863868e 0x21de3c480150016 0x195a180c0030601)) (q (w 0x16f2441c105021e 0x66c14c45bd8256 0xb642214887834a 0x90244ac52302b2) (w 0x18da450c5030a16 0x15540b388ab8b3e 0x2306261845502a2 0x153a462c5110f59))))) (q (q (q (q (w 0x55a463c49b0942 0x10c21e41578a4a 0x127c24e88cd887e 0x23c616c89b4919f) (w 0x2182102c1510409 0x9642a7486182a2 0x144428a87ad0e0e 0x23de3d4849b0942)) (q (w 0x147c4d8836b053d 0x12b625685ac853f 0x1c1a482c15102d5 0x2486112890d8a36) (w 0x231a495c561118d 0x21c60c387ad10e2 0x24ac38385190f59 0x12fa495c293044a))) (q (q (w 0x24ac47b44bf8176 0xf6c3394297852e 0x1074370841a91ef 0x127c24d81810dc3) (w 0xf944b283888303 0x24ce08f87889257 0x1cd249ac1810f25 0x146c3c94947823e)) (q (w 0x243610d890c929f 0x1cd24a9c04f02d9 0x19ca4adc2970222 0x1cd4499895b079e) (w 0x126c20e4297852e 0x243449a4933893e 0x582486c21b0442 0x233e28e843f119e)))) (q (q (q (w 0x16cc3fd869d0f36 0x1e4c04c813703ea 0x1c1c0c086ed0ce6 0x61c438822904be) (w 0xa5c27887a5093e 0x243438f849b093a 0x6063d688c70486 0x19ca34ec3cd0f11)) (q (w 0x47c088878907aa 0x6063d681810e6a 0x127c0c3849d119d 0xf5628c8706830f) (w 0x89c1ea4673844a 0x4c449948718302 0x54425288c10f26 0x1bb40c381c90f36))) (q (q (w 0x19cc39a826d10e2 0xa5c27887a50302 0x243438f849b093a 0x158433987ac8303) (w 0x253c38344a58302 0x9b436585588ce7 0x251a383c3e50176 0x157c3c48871894a)) (q (w 0x233e48d88c78302 0xf9449584271041 0x1c1e05d826d0e0e 0x9b43cd81c91181) (w 0x89c38f81870dda 0x1e9425287350436 0x60443887890ad2 0x233c3c989330262)))))) (q (q (q (q (q (w 0x60646387ad07aa 0x259c31b85eb0f69 0xd1c368418787ca 0x12a425385ac894b) (w 0xb0c40d884a894f 0x1e4c49089468953 0x16b60c087a508fe 0x1e241b2811b0ca1)) (q (w 0x1e4c49087350b5a 0x12743d2847f09ea 0x60429882970936 0x126e43d8204852f) (w 0x12760f8808b0d41 0x1dec24e836b0a1d 0x127c0c584a1030e 0x1dac112852f0a6a))) (q (q (w 0x1e6c14b84c3090a 0x604490879308de 0x23f4217418b843e 0x127605d82c30412) (w 0x12743bd83f9053d 0x1e2424d82770d2a 0x1dac26181510316 0x1e4c23784850f36)) (q (w 0x87c376871f1242 0x14d4224830d0452 0x19ca0c5c2970302 0xc360c08227090e) (w 0x126e34e818b128d 0x1eb40c0846f0f75 0x126c48d449d8936 0x1f044558844893f)))) (q (q (q (w 0x12860e4826d02a2 0x14be3e085c30521 0x128438f821b07a9 0x127c3c984850ed6) (w 0x1bb424e879b0302 0xa5c24d87ad061a 0xb720c0c18b0e6a 0x304401418b807a)) (q (w 0x231214bc36f03da 0xc360c087a90d3a 0x23da175c04f05d5 0x144418687ad0226) (w 0xa420c0c1810f52 0x2e4001430d8392 0x131c2d540038162 0x2e63f086188163))) (q (q (w 0x14aa1eac7cb1095 0x1ee44a540b98172 0x127629586190937 0x3da24fc2c50af9) (w 0x1ee43ae44a1807a 0xb7a298c619098f 0xbe403f833900ce 0x99612c82648b5b)) (q (w 0x82a2e1c4df0f45 0xbd2213c555084e 0x110a328c47706be 0x4cc09c467382be) (w 0x1a5625c84208273 0x16aa09cc1370271 0x108a34ec1c7038a 0x1082350c4b10902))))) (q (q (q (q (w 0x1594397454d8a9a 0x940cf46d18ac6 0x4cc12481f4804b 0x67e0a8842e8267) (w 0x7d639782170e01 0x11b420d42498e32 0x1bb625c8144885f 0x1c24217c411085d)) (q (w 0x1c7e38187050c5a 0x1f620c6c1810319 0x60441447358302 0x15fe0c0857e8ed7) (w 0x208a3bdc18110b1 0x60412547898302 0x1e4e0c088728497 0x209230fc1810c3d))) (q (q (w 0x604005479b8302 0x1d3e0c0874e8017 0x52008c1810021 0x6040ec40158302) (w 0x1e960c088d683b3 0x1d2218cc1810631 0x60435947498302 0x6060c085bc8d67)) (q (w 0x18a22dec00b0cc9 0x17ca3d4c00b002a 0x1d2400587ad802a 0x16f23ddc3570696) (w 0x10722dec0150022 0x1f66241813b096a 0x1eb23f0c473137d 0x108a3d6c00b0022)))) (q (q (q (w 0x1f82401c4830962 0xa040c6481b827a 0x4400b42818506 0x1ea2410c00b002a) (w 0x9e40c647a98022 0x208e10b871884f3 0x9e2412c26901f9 0x120c278427984fa)) (q (w 0x9f638487030c5a 0x18b614088470319 0x158e2b785630e75 0x20a606380c10eb5) (w 0x11f42e5c5cb0885 0x21662a4843e908f 0x1c122adc4c30ab5 0x21c6425855312d2))) (q (q (w 0x10fa09dc13b10bd 0xd6c356485f8996 0x161c4aa487386a6 0x21ee1fd86ac8b0f) (w 0xe12455c4cd09e9 0x2ec460c3e512ca 0xcac16082e8918b 0x12c4241841c85d3)) (q (w 0x61e2618186918f 0x1bda256c4ab0959 0x128212fc65d04be 0xfbc3cf44a18082) (w 0x12cc1578422919f 0x23de20888c691af 0x6060c6818110bd 0xf061e083d10b79))))))) (q (q (q (q (q (q (w 0xbec17f832f05bd 0x246e27e841e921b 0x250a490c94d0855 0x2542499c4df0552) (w 0xafc17c49358756 0x14744234943808a 0x159c1f2878c908f 0x1642d649478e72)) (q (w 0x4e609a81388b5b 0x10f40a482bf10d5 0xcf4416486b887e 0x1e42416c4cf0676) (w 0x24624a6c47508fe 0x52442a45738ae6 0x11ec363494f857e 0x21be43780d692a3))) (q (q (w 0x1bd21e0c92f0781 0x1b1a497c225043e 0x5443f346c7890a 0x256e26483ee8fcf) (w 0x81a037c06f0319 0x6c41f7495d8b6a 0x106c376841e8363 0xad40a1841e8ddb)) (q (w 0x101c26d855292c3 0x1ee441985f70c72 0x258e01f844289b7 0xabc359834d09f1) (w 0x107420d853903b2 0x1b9c231878292cb 0x118c4dc86c092d3 0x1124094812f0d3e)))) (q (q (q (w 0x25be44e86e292d7 0x2214479850312c9 0x4f447b49658962 0x1bac233879c91ef) (w 0xad409f87e092f7 0x1f8631d884a856b 0x1f324bec8590885 0x25923e6c0bb07ca)) (q (w 0x23a410449658902 0x58c4b586ce91d3 0x442f2496b88ce 0x7624c1c0150016) (w 0x132445b498591e6 0xc7c44284f10a72 0x1b8420d819d032a 0x1ccc2588411083a))) (q (q (w 0x119c22c87310e6e 0x656224816308c6 0x20aa0cec2c912b5 0xd34277482b855e) (w 0x14e40c688b70996 0x12c4355888511e6 0x13c417681b092b7 0x256c3cd84cb09de)) (q (w 0x10444bc841b055e 0x11ac22c872b0e66 0x6c625884490d56 0x25b2424c1d51091) (w 0x1c44442495b8992 0x157425884fb09fa 0x444335471188fe 0x25e6002814492db))))) (q (q (q (q (w 0x24f24c3c28101f9 0x14744a8493d88da 0x1e40d981e492a3 0x16dc2fa41b38102) (w 0x13143054205840a 0x1bb2262c3430656 0x148c23045b78552 0x17d624088d688c3)) (q (w 0x24d20cec4770339 0x149446d460b8ad2 0x236e23b895a91af 0xa7a482c4591209) (w 0x150438f429f873a 0x12b624b84ac8e3f 0xba2253c497094d 0x6c40ca42e98686))) (q (q (w 0x6c62af8950832b 0x1c6236ac04f0da9 0xcbc21e49358436 0x11a422d879c92a3) (w 0x263610d86da92b7 0x18b21fac3f510f5 0x23a2316c281111e 0x223e261887b88aa)) (q (w 0x15744d4498f82a2 0x265e46287229323 0x267637384590f09 0x268622884590ddd) (w 0x269637384670f15 0x227644e893b12dd 0x24f249dc96b0d3d 0x1c1237cc4110df2)))) (q (q (q (w 0x25ae28a8703089a 0xa9a3f7c7ef0f09 0x25be00880150016 0x26b638484510e09) (w 0x1bf24d9c51b0f2d 0x146c3c149b59016 0x19aa4dfc3cd1377 0x27261e689c187b6)) (q (w 0x1e524e5c51b0dd1 0x157c4d347958a36 0x273e3d7878b139b 0x27463cb89cd0f05) (w 0x26fa4e9c3cd0f05 0xf3438049d5823e 0x275608f89d513af 0x26424ecc54b0835))) (q (q (w 0xafc47a49db8d4a 0x277608889c091eb 0x11bc28e811f139a 0x2756145823113aa) (w 0x17624efc11f0e01 0x278e3bc89e1843e 0x279637a821f0ded 0x17124f3c9d513c6)) (q (w 0x1cba4f4c51d08f6 0x14744d38719043e 0x210c4f5c5410fae 0xf6c32f49ed88de) (w 0x27b410f811313df 0x27544f3846f13d6 0x1e324f3c8b113ab 0x239c0e049eb879a)))))) (q (q (q (q (q (w 0x27544f389ea8383 0x275628a86f491cf 0x1cfc38f82b10df9 0x1bda4f3c5130a2a) (w 0xf6c32c49ed8a2a 0x27ce28a865c93e3 0x11ac295846713cd 0x44c4f949f58a56)) (q (w 0x6324f9c8e707b6 0x27d449b49f782b6 0x27d603580fc926f 0x27e620884710ff9) (w 0x27ee25b82b70841 0x27cc4fec5150e01 0xe941e048e791ce 0x239e1e688e68783))) (q (q (w 0xafc26085ef0705 0x8843cb86c902ae 0xf14470415787ca 0x239c28d81568707) (w 0x55c110878c82af 0x884385415791ce 0x16420abc8e702ae 0x47c38744c7898e)) (q (w 0x55e0ab87190bdf 0x1b26493832f088d 0x2732470c1110ced 0x55a4f9c51d08fa) (w 0x8a43914157879a 0x55e4738157043a 0x27fe1e283d71041 0x28061ed811f0cd5)))) (q (q (q (w 0x27b64f6851513bd 0x4fe208813f1099 0x27b61e689ed02ad 0x27b21d7c3ed075d) (w 0x55c4ea88e7043a 0x1bdc08f89d682af 0x1d7438048e78a2a 0x18643dc83cd13ab)) (q (w 0x27b60ab85150176 0x9f426483c50d65 0x231c15b856503be 0x1cfc38f87090822) (w 0x10942a085130e7a 0x77e473851513da 0x1a044ea85670781 0x2ec30c87b9017a))) (q (q (w 0xf9426d838484fb 0x14ac4f383cd0e02 0x1bf447380bb04fa 0x77c21281570a2a) (w 0xf0605d88fa83bf 0x145437b827d0df9 0x145436c86d50782 0x24dc31286190b2e)) (q (w 0x77e0ab842503be 0x215213ec9f30e71 0x104443544db90b2 0x146c2aa89d10982) (w 0x1e3431d851d08fa 0x23e408f826d0b16 0x55c0ef83cd0176 0x126e1f2849a8acf))))) (q (q (q (q (w 0x77c2b3827d0d99 0x159e458878c84fb 0x9f411486b3879a 0x277c37b427d83be) (w 0x147423e8229139a 0x9f60ef827d0e16 0x9f40ab82030455 0x9f4101822c8d9b)) (q (w 0x44c44f422d82ae 0x16da39fc6e70e3f 0xb6c23482e7000a 0x273c21f82bf066e) (w 0x104423789db10aa 0x1d74170851d0f06 0x217428d82090292 0x16442c987bd0f72))) (q (q (w 0xe0439f86d5009e 0x55c13e81df0176 0x1d8a2dbc3cd045a 0xf6c333485993d2) (w 0x227e2b089e910d7 0x15842db88590226 0x8b61e686cd045a 0x16441e6849b0e01)) (q (w 0x15844f486fd0daa 0x8b438586d90d9a 0x55e0ab81df04fa 0x1e320efc46509bd) (w 0x54150422d8a2a 0xaec15b83110022 0x26428a88ae84fb 0x146c33645b782ae)))) (q (q (q (w 0x21662e682aa8d9b 0x22be08983db0cb9 0x16dc463c3cd0e02 0x1d7605d875c8b6f) (w 0xf34473c0991381 0xf6c33048fb82ae 0x27362fb84a4926f 0x55c04c811f126d)) (q (w 0x87c38c49cf91f6 0x275610f89ee93a3 0x1c824f3c21f0e29 0x2644ea49ed843e) (w 0x273e0ab85b7139e 0x24da4e6c49b1399 0x2ec46080990452 0x4e434e816c93ab))) (q (q (w 0x17c43e1858b04e6 0x215c16283850afa 0x57405d859d0ba2 0x13c23483e50406) (w 0x19c41f280bb1002 0x26c04c83db0cb6 0x2563aa89d5012a 0x230404a889f126d)) (q (w 0x55c04c85b711f6 0x1b3204ac9cf0176 0x16dc04a89db07b6 0xbaa04ac1570132) (w 0x254463409b88d2 0x4e61f68384812b 0x139427184af0161 0x2c62ef869d068a)))))))) (q (q (q (q (q (q (q (w 0x14543d7415784e6 0x16de28a875a895f 0x1c0205fc0bf1171 0xb944bf422d845a) (w 0xb9625882b10902 0x5042f8c9250841 0x1a7610f871a8ce3 0x1e422e2c48b0b89)) (q (w 0x44c33646cd8a36 0x20061ed851b0f87 0x13e427883330015 0x221412e8293028a) (w 0xde420d84230a06 0x1c441e283d70a6e 0x97640084b108fe 0x131e05d84c70da9))) (q (q (w 0x1b0a220c8fd0881 0x7644554711844a 0x23920ecc24f0c3e 0x43c347864f0e6a) (w 0x17c40a086bd01fe 0x96444285030a0e 0x93e25883db0cd6 0x20061e283d710ed)) (q (w 0x161a44fc1510b0d 0x81a455c1510586 0xc4415248b98246 0x1db422a876691f7) (w 0x116c455492592b6 0x273e0ea801a92b7 0x44c33749d582f6 0x280e089865e93e7)))) (q (q (q (w 0x1e0c3e1c3db0f85 0x44c32c4a058a26 0x1f40d1801a940f 0x1a8c0ec85bc9413) (w 0x17c435141d984b2 0x130427a89850252 0x221428185070aa6 0xf5c1e284b103b2)) (q (w 0x141c338818c83b3 0x1e6c44288f30a06 0x1924342806b13aa 0x198445b81170206) (w 0x14540ec86ab0dee 0xf141eb84070682 0x188c3e585fb07b6 0xf94258852b0c32))) (q (q (w 0x96437c87048207 0x132427841178962 0x25944c286b71306 0xf141eb8515022e) (w 0x116423581951276 0x12c438f81030892 0x7545044103940a 0x23543cd807106aa)) (q (w 0x19744f889ff0cae 0x150408681190242 0x63208bc3d707b6 0xd54035814113aa) (w 0x27fc32b88d50be2 0x464090865d13e2 0x23cc2818507021a 0xf5c28a8117110a))))) (q (q (q (q (w 0x12c42a0810307b6 0x93c1164103940a 0x45e0818a050a52 0x1d8a090c1d50319) (w 0x112423584ef069a 0x193c1aa89d4832b 0x4043478071022a 0x200433589fd0f36)) (q (w 0x1cbc35e83db07ae 0x652080c103022e 0x656373899d0992 0x4543278355139d) (w 0x1f2c413868f00e2 0x504295818d0c32 0x65428a87010be2 0xf6c1eb88010cd6))) (q (q (w 0x221447985030a0e 0x1af408b872f0202 0x1c650284b10206 0x792080c26504bd) (w 0x44c3a84103832e 0xf6c1ea89f2822b 0x280a08bc3e5012a 0x45c1ed82170936)) (q (w 0x1c7c233852b0c32 0x4564218071022a 0x6a08bc15111d1 0x9644fe41958682) (w 0x44439741d5822a 0x4544e0811503aa 0x76608a880c83ab 0x1b5208bc4c3022d)))) (q (q (q (w 0x10543b182010122 0x111c1f7850108e2 0x8241c48149057e 0x1d32116c4110176) (w 0x1384260822d0aa2 0x18942cb858b0946 0x188430886190f72 0x2ec08b87850a56)) (q (w 0xa640e8864e845b 0x5b439a818d0096 0x14ec2f881310282 0x1044116854f0a0e) (w 0x2f434781170f0a 0x18942d286bd0176 0x92429586190f72 0x81a025c72f0e02))) (q (q (w 0x2ec14c822d84d2 0x92429586250b16 0x76428a804b0386 0x1c43c589a50dce) (w 0x44408a872f03aa 0x1c52025c1151382 0x1d9c04a80bb042e 0x1cac14e873280e3)) (q (w 0x125208ac5650962 0x4c421084230822 0x13940b682a90946 0xb840e5804d111a) (w 0x85c4a58720809b 0xf943da879d012a 0x159429586190f72 0x188a0eac4050096)))))) (q (q (q (q (q (w 0x7541f283471062 0x10820eac8430a56 0xf941ea41d98a12 0x93c0388384849f) (w 0x15943dc876d07ca 0x1d42038c4050096 0x97e202804b0aca 0x27cc20884710835)) (q (w 0xac41ed854b049e 0x754089807104be 0x14ac30c84050096 0x2762038c8431146) (w 0x22744bd82b10822 0x101402585651342 0x45439b41d58892 0x1b74233845908d6))) (q (q (w 0x12c038844903aa 0x1c608f88a3080a 0x268a08ac0110549 0x12642e141d58aca) (w 0x14c4295424f892e 0xac417c425f8176 0x97c4f742658912 0x87449b425f8226)) (q (w 0x97c089811f00e2 0x97e28a89ac843b 0x1caa14ec2230e61 0x200c15883898446) (w 0x1134038829d027a 0x1cca24bc21d08ae 0x88c39b44998446 0x141e24c845109cb)))) (q (q (q (w 0x27e427284650711 0x8721c4c507027a 0xf6c4f944e592d6 0xf6c1b1863c8a63) (w 0xd8c2d641d583aa 0x754342864903c2 0x14c422b886b0562 0x12c40898109023a)) (q (w 0x1124038838109ca 0x125c24c41d5843a 0xa720eac07103aa 0x25447b81e18a26) (w 0x75608f807103aa 0x874038850704bd 0x78404a425f83aa 0x2520f0c25f00e2))) (q (q (w 0x1c412f81e10712 0x1c608f81d5043a 0x2520eac00b0549 0x20320f0c9f9027a) (w 0x444500421d80e2 0x1c402586d104bf 0x2ec08b4389879a 0x1c41e686e6892f)) (q (w 0x85c24b87188933 0x1c439785150e02 0x1e2c02585290e96 0x12641c489a100e2) (w 0xbfc01c82f48713 0x12661f083d4892f 0xe22272c0c70429 0xf343c24389879a))))) (q (q (q (q (w 0xe2603883890a0f 0x1454289829d0e05 0xcb44b8429d8712 0x9b4213898a865b) (w 0x1f2c312858b0176 0xd6400544278c32 0x8643944553869a 0x14ac21385130e36)) (q (w 0x1fba14ec29d0712 0xa76038829d079a 0x1cbc28a82230e01 0x86438c45ad80e2) (w 0x145438084270b87 0x109e03885ad0a56 0xac4401813d13f9 0x114422b878b0ec6))) (q (q (w 0xbfa213c071084e 0xf34213467182ee 0x1c42838389053a 0x9260f98248853b) (w 0x111c19e833b01f5 0x81c070814904d2 0x142c0f581e90412 0x10c16d43898a02)) (q (w 0xa72213c43d087e 0xf3410e46b7812a 0x1be60e48952843b 0x139238fc5130bc5) (w 0x55c06944e582be 0x34e422814f0afa 0xaa40a0819505d5 0x13fc280837f0402)))) (q (q (q (w 0x22401f80d0829f 0xccc07d80fd088e 0x1cd400d833106ce 0xb5c150403f80d6) (w 0x108401381eb0712 0xfc0a081a90be2 0xfe0358411029e 0x3940e183af01a5)) (q (w 0x193c01f80970126 0x1d141c080e3021e 0x2ec3c586bd0f0e 0xeb44e087630daa) (w 0xf141eb88010a96 0x213c30880bd0d1e 0x165c2d287b90656 0x188c310861d0b16))) (q (q (w 0x85c39e86250c32 0xa7429483811046 0x964373846b043a 0x1e2c3b186b70e5e) (w 0xfe038804b0da2 0x18942cb86d50491 0x1e2c01f80910e7a 0x1adc373804b0da2)) (q (w 0x1c44ee80710ec6 0x18641e085c2807f 0x23dc3c584650a56 0x1d8c01f85ad0d6e) (w 0xfe14e821d00e2 0x1c60a182bb0841 0x12a01fc3cd007d 0xac420d81e10a96))))))) (q (q (q (q (q (q (w 0xa7401f841108e2 0x1ce201fc3cd043a 0x1cda025c55d0aca 0x251c25440898952) (w 0x12c3b7879f0f5e 0x1ccc044872a817b 0x2f43ea856107ca 0x12a4377404b8096)) (q (w 0xe0437386eb0f92 0x2f612e87788113 0x1b8c36e825d0111 0xfc02586e70de2) (w 0x26d44ad86cc8113 0x256c36c40898112 0x22604487050dfa 0x1c82069c03f1365))) (q (q (w 0x61c39b40e3830e 0x34c05e80e3043e 0x26ec044803f0096 0x1ccc10f871c8097) (w 0x22401f804b0f3e 0x1dbc4f3872a8097 0x12e044803f0096 0x22402589e50e15)) (q (w 0x47c4dd404b807e 0xf3402589df0096 0x22608986768097 0xf6c01f80bd8f1a) (w 0x38e05d892a81a7 0x1c4416186e7131a 0x227c08f8934829f 0x1c440a782c308b6)))) (q (q (q (w 0x1c620a7c04b01a6 0x14c43c24157823e 0x1c1c38a414f829e 0x89410d872b032b) (w 0x1d8c01f876f0096 0x12e1e6814f0ece 0x25b20a7c03f1161 0x89443241a9823e)) (q (w 0x34c1ed825f012a 0x89404a41e18096 0x34c12f81e10e5e 0x93a025c3cd0096) (w 0xe32069c7a3068e 0x35a0f0c36b0732 0x132444c421d815a 0x72422a87f28493))) (q (q (w 0xd6426b86de849f 0x1bca12ec17b0606 0x11a4431429d8a32 0x1e6422f87708657) (w 0xffc16e43678f1e 0x5821e0c3910726 0x135e21f843d0086 0x1cb22d6c213087d)) (q (w 0x6f414245c3807e 0x4b4097850e850b 0x46c083863e8d6f 0x1a1408286488dc7) (w 0x10c10a41058dc6 0x1b8e28d87748087 0xfdc1cf82c70719 0x111c09589f68e23))))) (q (q (q (q (w 0x4416e471d8822 0x1f7c2aa4729865e 0x1d2e1fb89928e8b 0x1d7a3a6c5150cc9) (w 0x1406744fb89f6 0xac424484228ea3 0x79c41482148ebf 0x1044237843c8eeb)) (q (w 0xa941c647878a3a 0x15a44d447a38546 0x1f2628d85e28f6b 0x17cc31788f70bb9) (w 0x199422b846b0bfa 0x1454295873d0a22 0x1fbe28885f28fbf 0x107a026c3490099))) (q (q (w 0x4bc221434988de 0x148c16687f38256 0x11fc1ae48018d72 0xf0e1e1831086bb) (w 0x200e097812b1115 0x1992413c5170bc5 0x11bc26d48298a36 0x20c6258893c89b7)) (q (w 0x172a1e1c3d30785 0xf4e097812b001e 0x14aa2e5c5110dad 0xb3440147458e8a) (w 0x4bc094841c9007 0x21ae25b842090cb 0xc42445c3710621 0x1ff2446c3fd07fe)))) (q (q (q (w 0x226609781290902 0xb7244ec4ad09bd 0xee414f42dd865e 0x1b5a451c53f0616) (w 0x4a43e748b18a2e 0x1f3e20e84bd025e 0x111c169888b122d 0x4ac00780090026)) (q (w 0x61c317488b825e 0x1a7e114869e91ef 0x4bc094817d0f9d 0x1f3e288875a82fb) (w 0x145435182571251 0x1aac094812d140e 0x8943514917823e 0x245c369811f0d56))) (q (q (w 0x24ae1ea862e9253 0x4c42b82bf10aa 0x1a7c095800f0012 0x101c2fb85f9103a) (w 0x1b4c08f86ab068e 0x2400987c9122e 0x1ada2fcc929001e 0x189c1b5851f123e)) (q (w 0x3c004801307ca 0x4c3e785f90312 0x17e636b800f0012 0x1a7e35189030401) (w 0xa7c35b830b0a7d 0x245e1b581890a3e 0x17e4494c11313e1 0x24d613985548bf3)))))) (q (q (q (q (q (w 0x77c1398275094d 0xcec2d749378aaa 0x42434448039006 0x3c0048013111a) (w 0x1c9c08e8642911b 0xe341c78527019e 0xb1c40184d3111a 0xe6c1eb818309b2)) (q (w 0x189c1b585f90d6a 0x3c0098009007e 0x134c1e2831089a7 0x4c004875b07ae) (w 0x4c3ad85cb001e 0x5f2188c00f0012 0x12143fe44d3890a 0x4bc09486c10c87))) (q (q (w 0x146c18885f90d6a 0x4bc09486428e4f 0xc442fc86b50c87 0x17e638386288623) (w 0x1c9c35183111169 0x1c9e2ba89988623 0x242f182251051 0x14fa401c00f0026)) (q (w 0x1adc0c4891707e6 0xf34414c51f06d6 0x8a42ee88ab0c4e 0x87c317862908a6) (w 0x1af42b683a71356 0x200c32185e50622 0x190e009800f0012 0x136a102c2770409)))) (q (q (q (w 0x13644be44db8a3a 0x14740c1812f0256 0x1b5c1e8888a9007 0x11ec28e84330a2e) (w 0x1af426d85e31006 0x4ac09781830622 0x3c004801309b2 0x13541fb81e087a3)) (q (w 0x4bc28e84470306 0x1af426c83d10256 0xf0c32c41e18622 0x41c33e8111105a) (w 0x1464351821b01a2 0x179c18886bd03c2 0x3c00480130c86 0x6c4423804a81a3))) (q (q (w 0x136426d80d10dae 0x60c097812b001e 0x78435c83110d7a 0x178c02588b081a3) (w 0x10fc237847b08fa 0x14740f086b901a2 0x24009812f0256 0x91c34f40d1801e)) (q (w 0x3c0968243048a 0x12b4127412b8252 0x9ac13784c507da 0x130c29782c30952) (w 0x72409588290d72 0x179422484870bba 0x22c436084d302fa 0x1af435784d90dae))))) (q (q (q (q (w 0x18bc32185e70622 0x3c004801301a2 0x34618886bd079a 0x4ae18883cd0d79) (w 0x4c00780d10f9d 0x34609586d70012 0xe32095c0cb0c59 0x18ba096c51f0742)) (q (w 0x13042618149088e 0x32c31485550416 0xa8c1538397015a 0x18ba097c0d1054a) (w 0x4b43e7417d8a46 0x17cc06882a50546 0x206431d412d879a 0xfe408386888307))) (q (q (w 0x47c43b412d825a 0xc14184830f025a 0xe743d1412d81a2 0x9161ce839283c3) (w 0x21da127c3e103c1 0xf343f7426b8732 0x58c08e81cc84df 0x106c0bc84950b62)) (q (w 0x137c3ab84a30326 0x17941a38863126e 0xa6c2e082a709b2 0xc1418482a1061e) (w 0x18643e584c301a2 0x114429586210c22 0xfa41f1875b0c5e 0x9cc13a839b02f3)))) (q (q (q (w 0x4b429185270c52 0xc3c184826b0a3e 0x21da0c9c0d1060a 0xb840bc81cd84de) (w 0xc141878309025a 0x147c3ad827504e6 0x34429386290a46 0x112c19484a682f3)) (q (w 0x12241a085e309be 0xa8414d82fb05ee 0x130c22880d10546 0x35c048837e84d7) (w 0x1fec308826b008a 0x186431085dd0b2e 0xa8429581170c4a 0x2b422880d1054a))) (q (q (w 0xf8406882a3071e 0x9ac1f181cc84d7 0xc240c981791306 0x9cc0688305061e) (w 0x1d6c293862904ea 0x5e6291862f0a3e 0x18640bc85231255 0x148c31784510a56)) (w 0x1fba0bcc51f0eb6 0xc3c089882107b6 0x1d6c06883050612 0x327)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1842020080779714564),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(13,62871669684270893469147278),(17,936830645841281160),(18,98967322140813),(21,9187550532977523703905),(31,16979533911),(33,74356280566225577106915463),(37,1139536063473451095),(38,4103783616181501405210665080128691321323200529),(47,5030552625516973389041000359534712),(49,8892253978219175354504),(55,6862963503626974257287),(56,1062975421308903557),(66,999886538451083406),(68,136349911810145),(71,968373436358566035),(74,139103724535895),(77,12101573063096723341353),(78,693329839799953859907759964164),(79,9150454357554480742416),(87,1787965339640979460),(88,539068415982747392192498287055545553076265),(90,22951944223),(91,20804198431),(92,66527433572414),(94,136354475507832),(95,1396163716931985415),(104,1335409),(105,13577884560991651110985),(113,436896997308899383),(117,1035950524204638342),(128,1139514613868953628),(129,8855301950424768430248),(130,12886196368),(133,86871888756833),(138,65894242622850079749456004),(139,4169432591648145350678),(144,8892168410377017901201),(145,262470492037476332793527459884),(146,138554573168781),(147,136904097587350),(149,549710363957796167558068674705),(150,7932757550916841644097),(151,520002969230053110523494582313386230292542),(153,11363433064927097757716),(156,188022595969046),(157,9335097462319832473769),(159,1044962122512277637),(162,810742502202318980),(163,564557484106178380711255556244),(167,139104864706647),(169,10847144912193109417990),(171,123157516656694),(174,1491011),(176,819750800968704134),(184,100067437764742),(188,74659102118754268379750463),(190,9113659926605745651814),(192,4990069519723467428909853051265186),(193,210560839245846),(195,508963389251969097),(197,1035941177416278159),(198,102266259734690),(201,9150242659781672050785),(202,60453006059498382784266305),(206,1085494517682479270),(207,108202919607636518030991401),(212,15033663553),(213,25635987503),(214,74960485212607560323203220),(216,1139547610426384585),(217,594274090083926928477748560008),(219,105565196656692),(220,1085493418707771593),(224,945841504864320034458362323038),(231,277330607695589446404865884176),(234,65894242622850079749456006),(236,1062975420302393508),(239,111225640025578960065265737),(240,616568496693348408311174709380),(248,837769598330101906),(250,1008906928287907892),(251,136901345640545),(258,4169428083100715655199),(264,131954281152609),(270,153941761490952),(278,170437120548886),(281,1878035133500973082),(286,1108009767241474203),(287,188026622500934),(290,9187586552427284316310),(292,74357830281905344760897734),(293,869298644079460514),(295,616568496434855291702092005471),(298,8560320698774472663204),(302,72846340956972236735357093),(303,16980377665),(306,8449545644995675234440),(316,869299743725289634),(318,125908712800453),(320,860288145685758111),(322,1076465876877131958),(323,105565935550622),(324,14094069163918753251368),(331,100615985537171),(334,138549739823144),(335,9187514498681872695496),(336,887298196832829572),(337,896305396087570564),(338,950348591616016516),(339,124804368744580),(341,1459221259950268420),(346,1040457421494231173),(350,1049450876786745509),(362,8191327264457945768071),(365,963883583378350214),(366,1035942826683719814),(367,1035945575865442438),(369,9076798003793396162710),(370,9335137994715807948948),(372,4169432582853663203336),(373,12101532530700077006889),(377,1013428127148531847),(384,262470492037476332790507159556),(386,923326993851793540),(388,932334193106534532),(390,11806425149670295044137),(391,986377388634980484),(395,15827792847988184350732),(396,75264155698215245596508328),(405,111225344864155832655675433),(406,544992735355518998),(420,9187519006130528878756),(430,616566985794377865346520776836),(432,210560168017942),(435,76171218578922891765350472),(449,139104865599608),(452,421988520862419844761249509009149143736342),(453,2695489),(455,999917878962077846),(458,1013428127551529110),(471,230903549452314),(477,125354929201182),(480,4990042280206309504225031536951430),(489,9076843046386605293731),(490,227056735281246),(499,210014103412791),(503,1071984270166769830),(506,9150598493085333971064),(524,1130533811484336284),(531,609138438975003871660595593416),(532,111225344864159681416273961),(535,1085497268072390852),(536,70126147096801536703266948),(540,138551351017569),(544,11474370266437979136041),(546,1026939475719528595),(559,1085493419378811016),(560,1071983720276877513),(583,72846082639502610793832584),(587,8560262142083443753095),(588,227064117338215),(589,227055661408311),(590,544992735825420343),(591,119989097659022580941733892),(592,999908529354784903),(594,1585329197751656521),(598,309519165997544756919495245870),(599,136355548889141),(605,8449626711987856973988),(606,1135039063399170220),(607,227054990057510),(611,3579060203603099983892),(616,131957436235982),(618,131957436039342),(619,609138438975003871658447847592),(626,74357461157846294518292615),(637,1130522268155822230),(643,139103656788064),(646,7674638263315883761806),(662,13909313428480787251208),(664,139103656788065),(665,138550679355445),(671,138555311210682),(676,131957435981998),(678,9335083949869669785764),(681,1085487370991116421),(685,4169432591650762768422),(689,1157557610485874752),(691,139104865747064),(697,40878608940755437874414784485063458950),(700,1751936540138848260),(701,1135044007576961088),(702,1787965337157812228),(703,633901471333153050184327233708),(704,8892371100950437871782),(705,7748447747163028619411),(706,8560320693276646097032),(707,3837386685926659776550),(708,8892267487367984693388),(709,3547447),(710,1337629569448730662),(711,3350805),(714,3514649),(715,3547417),(716,1071984270166614182),(717,3186983),(719,3449129),(720,3481897),(721,105564391350312),(722,3547433),(723,170428262178854),(724,14352044320389790793794),(725,1783483730447679532),(726,74357719601440902302064791),(727,127008492937417),(730,2548009),(731,1116972980930379829),(734,981897982156111924),(735,508963939410231334),(737,1139528366354800704),(738,1153058410315260105),(740,3547457),(741,16912769145),(746,3023177),(747,5838921759),(748,125356539822133),(750,756685010740740136),(751,14610298737421724516418),(752,138553766936629),(753,1026900988382969956),(754,900800198816596040),(755,864771401797632064),(756,1108009218291196054),(757,3449175),(758,7932955736241568268438),(759,105565330874422),(760,71335072983965762309210276),(761,1134987379439861884),(762,1085493418036633764),(764,450654305036616297564489834561),(765,3514721),(766,1080944183911415920),(768,3449191),(769,8892375604550803497161),(770,3481959),(771,7969930299079226695813),(772,4169432591648816554025),(773,1121528813467713737),(774,3121521),(776,3481969),(777,9445818456959444779215),(782,3449209),(783,1139516821281816738),(787,963850593599782998),(788,819735405523927094),(790,549700692145365843257385468049),(791,1035908187637710950),(793,3088705),(794,1008886589873487968),(800,9224493560170953719986),(805,69823657410009289765077124),(806,972895730301067399),(808,72846304040972138493558980),(817,131957436039345),(818,810728206269186100),(824,70125667467947571225632933),(825,74357498236005667501957255),(829,8560320698774741164228),(835,127008023060630),(836,711649014467035166),(842,9335083949869669654692),(846,1121521664493649974),(848,9335137994714801275044),(850,9335174030110903541977),(852,7932915186250788618268),(854,1117012568181407864),(856,8560329705973257527462),(857,16980574328),(859,137455463973027),(861,1396172513025007638),(863,139101106602048),(865,16980115520),(867,9445854497301805670601),(868,609139043400997663483308130470),(869,210560637919254),(870,126459138850869),(872,1157564208629153856),(874,10330568534580795875348),(879,8892402627796626940069),(880,71335183677961894102401192),(881,125358687567925),(886,626467786025566774630070681732),(892,89464680084057715070279716),(893,1080990366486618164),(899,463924093772111927),(904,9076811512392852299977),(905,16913301625),(910,609138438938101360918879723692),(911,1026900988382969977),(915,623997044287584786718045962432),(916,8486484173537817460935),(922,869299742987010207),(926,206716307120201),(927,139103254675496),(928,99516138307731),(929,125908511432852),(930,66527836307518),(931,99136086640987943144554504),(932,1013429776953188487),(933,9445746394417134690449),(934,810728206269186169),(935,869296994543485073),(936,819742003734659205),(937,13208364209916567019561),(938,1139542654636695573),(939,1026940575633997924),(940,896315842521899142),(941,1116972980930379896),(942,188022998622263),(943,1062975419631083684),(949,76171182117838041390874757),(954,5030646705635671427502834873041016),(956,125357210992693),(957,851279847053607069),(963,1121527164602982598),(964,76171182117838041390874820),(969,869298643609600157),(970,131956697071669),(973,1139514621721690274),(977,609133602681357510002217107588),(978,65894390187793823386845316),(980,981897982156128310),(982,1135026966690889852),(986,1121528813870391512),(987,8781695141208258961583),(988,3383639),(989,9298172442926567202940),(990,3383607),(991,170980568129567),(992,210014305050686),(993,139103522553953),(994,8302039248048467902494),(995,1117010363385913439),(996,1026900988382969909),(997,3383679),(998,53332152926263),(999,1116972980930379901),(1000,972892981723037829),(1001,972892981723308165),(1002,1157564209166024768),(1003,1157562001754161216),(1004,1085493419445690537),(1005,977380083239551028),(1006,977386680309317696),(1007,113647476310160123131535433),(1008,237502095745118),(1009,138555109965948),(1010,74357498236005668642955430),(1011,3800466176180469702678),(1012,1116972980930379877),(1013,8191327264457543114887),(1014,210013029670967),(1015,1134987379439861881),(1016,1117018061712441476),(1017,1108013067185733795),(1018,1153060608666992819),(1019,1126035161940942995),(1020,74356907868128918866485383),(1021,3383655),(1022,1044961022799585444),(1023,9335174030110970544343),(1024,1044962120633180246),(1026,10957834394281592782856),(1027,109961632555080),(1028,13614165527149926465544),(1029,125357747929141),(1030,125359358943328),(1031,138553498476640),(1032,9076816018191502762162),(1033,170980367065110),(1034,70125667467947571225600133),(1035,118761685811348),(1037,1040457421158785193),(1038,3449161),(1039,2892105),(1041,1008912431550562358),(1042,999886538518151231),(1043,1026900988382969981),(1044,76171514150221969146577059),(1045,9335097462319832735945),(1046,72241841050086835198615702),(1047,999917878961578119),(1048,1139543212379906212),(1049,3514711),(1050,423386197419933718),(1051,70125667467947571225436293),(1052,10920940906132697063462),(1053,9335160511064878760114),(1054,53330005245983),(1055,140754200363223),(1056,141304224751713),(1057,16980115553),(1058,10920981438529343397926),(1060,8892267488468435869832),(1061,210014305050718),(1062,1044961022799282309),(1063,3514697),(1064,3137895),(1065,9076816018191838306482),(1066,1121523316177813670),(1067,12101573072442572193833),(1068,1747451636101980164),(1069,74357239914028594649227462),(1070,3481929),(1071,74357830281905344559308966),(1072,11437445230550092947487),(1074,129757943210147),(1075,12886179937),(1076,170427993604127),(1077,9335083949870273822884),(1078,237502095745086),(1079,31433842382078812067364872),(1080,945861454095721036509874995252),(1081,9150598490336890331256),(1082,1116998822607650870),(1083,1008926177124515936),(1084,75564874335441879278280861),(1085,34156213151710491227504662),(1086,9445746394417134698655),(1087,9445818456959042117839),(1088,5839003679),(1089,10604478481),(1090,9445872513900143747260),(1091,1153051809688305837),(1092,9076843046387410083975),(1095,4169428061659299364886),(1096,136354743689336),(1097,70126220906302428157116551),(1098,8560329705974398263431),(1099,9298239956233342033961),(1100,132506520723619),(1101,9298059818841827450941),(1102,500916415587240220985275169935878724730926),(1103,3837386685926659776553),(1104,1022421581635739802),(1105,76171588022769405683892410),(1106,139102582915100),(1107,13208337187766832390185),(1108,1720435537305067551),(1109,3837386685926861103145),(1110,65289669037080275546341511),(1111,139100301303860),(1112,16912769125),(1113,9150589481488032718968),(1114,15302303841),(1115,981897982156210240),(1116,6287809447624055307756440889163798),(1117,1153027620096835647),(1118,9150553421901131186296),(1119,1108007568553877654),(1120,436896996973273110),(1121,869298644079050780),(1122,53332152950839),(1123,16980017204),(1124,12101532530700077023273),(1125,108312969494662),(1126,9076870068535266394247),(1127,74962182511230070920511590),(1128,66525352976425),(1129,8892262985418564313228),(1130,79173158928400),(1131,8892375605650314944687),(1132,125357211287649),(1133,9076883578784056991945),(1134,981902380337037398),(1135,31435650401713008532815880),(1136,136349911810113),(1137,89464348038150891455676424),(1138,9445818439365111021713),(1139,1139533857469931541),(1140,4058752127205888016406),(1141,9150670547930928717944),(1142,125357748953220),(1143,8412688190593211465860),(1144,74357461301979076927676551),(1145,9445872508951535780027),(1146,12101960436988187844616),(1147,569496548808012809452363898953),(1148,170428664832022),(1149,65894242622850078675615876),(1150,2941239),(1151,14610298741271156064322),(1152,9076798001593969721415),(1153,99515802632220),(1154,89464975227449398050234376),(1155,29058588703),(1156,237500820365367),(1157,138553767493696),(1158,574473699433001609407595872390),(1159,118210990350469),(1160,74356907868128919269482655),(1161,70125667467947571359654023),(1162,1134987379439861861),(1164,609136625549358428175966994566),(1165,1112516666678870180),(1166,972892981387763859),(1167,16913490106),(1168,495453140528119846),(1169,105561438560320),(1170,1080990367828746281),(1171,131957436063918),(1172,16979877985),(1174,936845489248256133),(1175,136902150111284),(1176,609136020532996765652469596294),(1177,7464543298107294035887320063410245),(1178,210014103363639),(1180,8892375604550803300525),(1182,1085497268072390820),(1183,1062977070912282820),(1184,1121526065091354820),(1185,8560226109437797523465),(1186,1108004270018969750),(1188,1121527164602982497),(1190,1121528814003601508),(1191,1121523316176773159),(1192,74357719601440902302277839),(1193,10920940906132697063460),(1194,188022327394359),(1195,9224480049372071608498),(1196,1135039063399170237),(1197,463918595274367017),(1198,163281637924886),(1199,20871848040),(1200,8560320698774204096645),(1201,74357498236005667501695111),(1203,210014103674967),(1204,8412724196295184293984),(1206,123155772080193),(1207,124809201172684),(1209,8781695141208057897161),(1210,13909313446075121041416),(1211,1153058409375523017),(1212,810742502202318983),(1214,74357793388417197140197542),(1215,1031443076018151572),(1216,8523368657784919343254),(1217,981897982156275784),(1218,633901773564567400001813487778),(1219,67102135271651103913197710),(1220,70126220906306276448305288),(1223,508963386433019926),(1224,1139547611097522392),(1226,9076770979996205965462),(1227,9150404781669326970945),(1228,1153058409375654104),(1229,1153058409308422345),(1230,8486511172590022500448),(1231,118761350340756),(1235,1153058410315186401),(1236,1153058409979633880),(1237,1153058409308528856),(1239,9076798002144061571207),(1240,136904097587335),(1243,1121528813937500375),(1244,9335137996365948010660),(1246,1031443075413737619),(1247,139103522521141),(1249,1441187618913443888),(1250,70126220906302428560302276),(1251,170430141308983),(1252,16979329052),(1253,125355600289832),(1254,508960090045882423),(1256,1121519465470361654),(1257,139103522553952),(1259,139100301295668),(1261,1139547611097522405),(1262,139103254085697),(1264,1121521664493273141),(1265,1121521655836229685),(1268,140754200355017),(1269,139104864895072),(1270,1121528261563514934),(1271,139100435169308),(1273,126454307012705),(1274,8191286718314182787217),(1276,127008962584740),(1277,1139536614974398628),(1284,62871669742819887648219278)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2665516,get4 s2665516 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2665516 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x736048839906fd 0x3c41cb83f90d11 0x21dc0e680d7015a 0x1f7c31285970326) (w 0x17943ad85dd009e 0xa84238846f08e6 0xc3c18482a50546 0x3c60bc80d1060a)) (q (w 0x110c21e81bb09a9 0x7361ce837e8327 0xa8c0c980f10f91 0x34418482a702f2) (w 0x8943f8426b89b2 0x64c078826b0cca 0x5e426c82a70546 0xc24182812d116e))) (q (q (w 0x18a2078c0d1061e 0x88c45b426b842e 0xc3c1828309025a 0x89445b426f81a2) (w 0xc3c1828309025a 0x12641cb429b81a2 0x45c29580ad0c32 0xa94151829b0eb6)) (q (w 0x177422a80d102f2 0x9ac078862f04de 0xc3c184812d116e 0x45e3a680d1060a) (w 0x1ab40968229116d 0xc141878309022e 0x162c3f0426b81a2 0x824056824484df)))) (q (q (q (w 0x7841f0826e848b 0x9ac2ee8151048a 0x5e415282a30c52 0x45c35680f10c5e) (w 0x344182830f0612 0x22dc08b86ad043e 0xc141878309025a 0x87c45b40f181a2)) (q (w 0xc141878309025a 0x1b2c2ab411781a2 0xa8c1c980ad025b 0x18a428f80f1054a) (w 0x93c1ce80d1022e 0x1f3c08bc0d10a3e 0x1fbc3ad41798be6 0x5e61e6817883c3))) (q (q (w 0x10f4097844912bd 0x130c344862f0a46 0x15541f083eb0982 0x3c415182a70aae) (w 0x45c3ad817910ee 0x3441878309060a 0x11440c9862e81e3 0xa8c15384d90892)) (q (w 0x11440be80d10612 0x3c2097c1170eb6 0x1d6c29586190f96 0x2462078c12f022e) (w 0x12143c4411788f6 0x1d5c24286ec825f 0xa9c28c85f30a36 0xc240b181f30542))))) (q (q (q (q (w 0x16dc068830f060a 0xc14184830f1306 0x15c414c417981a2 0x1641b4417d8e6a) (w 0x1f2202cc2f505f6 0xa8426c80590912 0xc2418789830546 0x5e42ee80d1060a)) (q (w 0x91628c85f280b3 0x16602c824f879a 0x1d5c01f84890f11 0x1641d4851b0eb6) (w 0x237415082a709b2 0xc24187898301e2 0x5e42ee80d1060a 0x5e601f87ee80b3))) (q (q (w 0x209a08bc51d022d 0x150428886ad025e 0xc14184830f1306 0x136415380d10542) (w 0x240c0898876825f 0x1ab41d4837f079a 0xa8409785f3007e 0x260c07888dd054a)) (q (w 0x3441828309061e 0x177202cc0590cca 0x11a431787571036 0xa84187845308ba) (w 0x16406883050612 0x22ac10d8628825f 0x11bc413426b8bba 0x18bc28e821b1232)))) (q (q (q (w 0xa9c1e685f304d6 0x164113812f0546 0xc1418480f111ba 0x2452097c0d1061e) (w 0x246423785e30096 0x89c17082a3054e 0xc2407888dd00b2 0x1474068830f060a)) (q (w 0x4bc43b88f70436 0xc1418480f111ba 0x4be02c80d1061e 0x93e097824f0cc9) (w 0x14740c9846f0f91 0xa9c26c81870c5e 0x237409786650546 0xc24127887701e2))) (q (q (w 0x164068830f060a 0x3c40bc88dc80b3 0x34418783050612 0x5202cc0590eb6) (w 0x1044169850f077a 0x107c2368958825f 0x50c0388217035a 0x6b620882190576)) (q (w 0x93e0fd84190841 0x9ae3a0836f0479 0x63438e84cf0705 0xa6e29286d30a76) (w 0x10542a783cd0aed 0x1d6c0af844308da 0x50c208829b0fee 0x8bc29281fb0282)))))) (q (q (q (q (q (w 0xa043ba429b827a 0x220434c43118da6 0x1ce4440877e8653 0xf0e33d878886d3) (w 0xaf41bf43d185ea 0xb4c12442bd933e 0xfa6158843087c7 0x11fc1f6c4b30835)) (q (w 0xfa61f4897e8833 0x732219c3fd05c5 0xa40e6444b86d6 0x9f2016c36b005a) (w 0x192c1c983b1066a 0xe320e6c52306d6 0x114e291843d0676 0x117619b833b071d))) (q (q (w 0x246224ac04f11c5 0xf1c005449992c6 0xb4c42d44a787b2 0xdbc48e44a98a46) (w 0xb4402882f8898b 0x11ac4a944d386c6 0xc4e18982aa89b7 0xd22171c3f305c5)) (q (w 0xff413e43498822 0x153e27682fe8a5f 0x12144bf8509083d 0x1ffa2abc3a90562) (w 0xf7a2bbc3a30916 0x2a2d8c3030616 0x1c0a2dbc7a5058e 0xd4c2de45c18a2e)))) (q (q (q (w 0x6fc039435386b6 0x5ac0a8870480e7 0x544137820886b7 0x16f6457870c84df) (w 0x192c06480c30f45 0x2ae00280aa8c87 0x16f638685bd13ad 0xd04207464b8a2e)) (q (w 0x1996088865c8cb3 0x145c29b847f0e05 0xd6a33dc51f0b7a 0x185c38185a51356) (w 0xd6e2de84e30a2e 0x191420783bf06a5 0x13c2b6835b0396 0x26ac2e041cb88d2))) (q (q (w 0x16f40e586fb06a7 0x196411486d9125e 0x1a020e5c7090ada 0xf841fc855b04ee) (w 0x1bf437a81510396 0x192c38186c7043e 0x13641d0851f0ada 0x72e36c870508aa)) (q (w 0x1c221adc44110c1 0x15b411481cb0cf6 0x204c43441cb8742 0x10621f8c0bb07e2) (w 0xfc430587c5055e 0x15b436384fd125e 0x1c2437d887a87e3 0x1bf40a880bb07e2))))) (q (q (q (q (w 0x1c1436c892f12b6 0x170411481cb0dfe 0x32c2f441cb8b7a 0x144438643f18a4e) (w 0x145c43887028883 0x156e2fb87cb09c7 0x16f22e0c5bd094a 0xd844b3455b8ab6)) (q (w 0x78c1b184f70982 0x1c24245811d0c8a 0x266c382815104de 0x2ec1f282290db2) (w 0x138a1b0c70b125e 0xf942de88330c72 0xd842b58709070a 0x1c2c49780bb07ca))) (q (q (w 0x15ac2e0870886c3 0x1c141a9870b07ca 0x16f41b086fd12b6 0x1c2c11486d9125e) (w 0x15ac23f853686c3 0x54422a842a89c7 0x1bf418c87050df6 0x101c31b83470c02)) (q (w 0x138c384855b10e2 0x1b6410f864b0e06 0x1bfc28f892f0452 0x67a2adc70b06c2) (w 0xaec1a445f7857e 0x190c016864b0e06 0x147c1f5868107c2 0xd8437f855b0d46)))) (q (q (q (w 0x2b409346018e16 0x1c2437d845511d2 0x544325870309c6 0x156c1f086010e0a) (w 0x1b641b086ff0a3e 0xd863858229125e 0x15fa2adc2290e15 0x96e3c9825b0996)) (q (w 0x1e4c12d84cb1291 0x78c09682690532 0x47408986450cba 0x14d405d895b0e0a) (w 0xe7437f83e5125e 0xd842de85410d46 0x156c36c870b0ad6 0x1702096c3610fb6))) (q (q (w 0x1f6c1ce86ff07ca 0x4b438483610e16 0x16f41d38352825b 0x4b438081cb0ada) (w 0x187c4c2412d8e16 0xee428741cb83a6 0x21e04180870722 0xed40e6808b0a1d)) (q (w 0x148c1b5808706fe 0x148c1f140878822 0x736259842e8117 0x13ca0e9c729071d) (w 0x149c1cb425b8386 0xcf403943538196 0xd86463844080e7 0x147c1ce836b0719))))))) (q (q (q (q (q (q (w 0xf8e25a842e8773 0xa7e18583f3053d 0x28220e5c5650395 0xbd21f9c1d100d2) (w 0xe6c1eb82b10b6e 0x11c40dd84428883 0x135429182cd0822 0x11b404544d189a2)) (q (w 0x104423988948117 0x15b616c89808ab7 0x170602982cb04c9 0x26c409380830545) (w 0x4b40db46018772 0x2aa0dbc7010a52 0x6f426a40ab801a 0x1044239813a8c2f))) (q (q (w 0x110c17783488c3f 0x1044242817302ee 0x11ac29541738a3a 0x18e61b387b085df) (w 0x190e29282d10ce5 0x12f41da88db0f59 0x1fdc20d81410646 0x17cc29282b113f2)) (q (w 0x11c4208864312c2 0xdd61ba88108c8b 0x8522c1c2130b05 0x56c3db864b837a) (w 0x180c16d46598a4a 0xcdc2a480c5002a 0x34358843f042a 0xdbc287823b0a7a)))) (q (q (q (w 0x614292841103ce 0x180c05185828c07 0x1044292836f047a 0x180e05182008b07) (w 0x6340a0841d034a 0x4c0f3841102b6 0x12d430b465d8b06 0x8540c681ff083a)) (q (w 0x4c0f380830cb2 0x10fc35883370b06 0x19ee29284110cba 0x50420e81a50401) (w 0x20ac29c80148cfb 0x23416d850f123e 0x19f40c68659018a 0x1ac421f83370cf6))) (q (q (w 0x3400985830cba 0x2360f384110a4a 0xf4a2c1c5110f01 0xf4e06886cf1132) (w 0xdb413e83ed0021 0x10410a823b0a1e 0x6340f3843b05b6 0xf4c20888d71272)) (q (w 0x7821f6c4c90a4a 0xa820f0c15f0286 0x78221dc41f109a 0x57c21d84b10436) (w 0x104404683ed0886 0x232c20d852507a6 0xfb4221815f0876 0x14941e9808d0822))))) (q (q (q (q (w 0xa8c0a1843a83c3 0x104421f843d02be 0xfb629283d3011a 0x50c32ec0590bf9) (w 0x152233ec43b0cf7 0x57c35880410cb2 0x2340f384110cfa 0xf4e1f6852507a6)) (q (w 0x12c4322821b0f9d 0x190c4b082b10836 0x10441f683d303c2 0x194420141e1811a) (w 0x19f418783090196 0x2004343839b0b5e 0x190c4b082cd0562 0x7841c0808d0822))) (q (q (w 0x11ac29687de87a7 0x524027821b0eb6 0x177415185e50b02 0x19f4098813d0286) (w 0x10440f0808d0876 0x25d417743ed87a6 0x1772201c04f08d6 0x86c36984030432)) (q (w 0x1ad420f82bf0552 0xfb400481290fe6 0xf4c2928411011a 0x149416c8672811b) (w 0x10440f0808d0253 0x34606886ce811b 0x14fa0f0c5110f61 0xf4e183823b096e)))) (q (q (q (w 0x21aa1f6c3711075 0x10ee0a1800b0572 0x1082296c5110e75 0xc1c345af8646) (w 0x232400c83130b9e 0x16943dc884f09b6 0x14ac31286190c46 0x1a62001c1c90806)) (q (w 0x11bc39c85dd820e 0x1dfc20187608c87 0xda434c46458dca 0x10406082a286d3) (w 0x50c0a08281042a 0xfc0f0465183ce 0x11b423787af0cb3 0x234236877d011a))) (q (q (w 0xa440e482888ce7 0x189430c85c90f96 0x9a414185dd0a56 0x112419683688507) (w 0x2b410b82bf08de 0x14940468437042a 0x15340d6428983ce 0xa2406082a30576)) (q (w 0x7ec02082db0606 0x1044141821503fa 0x11bc238844903ce 0x34421b852508e6) (w 0x90c339808d08da 0xa8c06082888507 0x10416d8303035a 0x11c40f3821503fa)))))) (q (q (q (q (q (w 0x1e6c21b852508de 0x23423680d10506 0x14ac319829083fb 0xa441c582e68513) (w 0xa24378876f009e 0x724088865a8523 0x69421082a90522 0x9a411a818d0282)) (q (w 0x90c141877b03fa 0x11bc23884490822 0x11b406882bf08e6 0x1bca0fec673011a) (w 0x1bc411ac03f0a22 0x234239846f0392 0x1940d942838ce6 0x1ee415f823e8523))) (q (q (w 0x234224852b0c32 0x226c4688002847f 0x4c406a816c8007 0xe1c00180a70402) (w 0x8fc10a82690512 0x18642d287b9046a 0x104c01f852b0c4a 0x11cc238844903ce)) (q (w 0x14940468437057e 0xe14181fd0ce6 0x149410b86510c85 0x23423680d1086e) (w 0x80405388e081ab 0x79c0fe800301aa 0x272001c08d08de 0x54c00080310222)))) (q (q (q (w 0x166c2c784e1035e 0x10842e685cf0946 0x232409880190626 0x213c308884512a6) (w 0x188c31085970b4a 0x13c154852b0c4a 0x1dfc3b086450392 0x104c10180030dca)) (q (w 0x11240f98411084a 0xafc239846f08e2 0x14b2000c673011a 0xc639c80038b86) (w 0x23423782170002 0xed4191800a8003 0x194406f409d80e2 0xadc1e9842107b2))) (q (q (w 0x9ac2f6812f077a 0x27415180c50e82 0xb64169836b0a1e 0x104429284370002) (w 0x23423680d103ce 0xef41eb853e8003 0x14fc1ed80de813b 0xef404e801507fe)) (q (w 0x3143a0826b072e 0x79c1b5850f0002 0x17f204ec5250822 0xc8c4ac40d581e2) (w 0x50c03882010a8e 0x17b419d861681bf 0x3340af8397088e 0x2a406f40f18a4a))))) (q (q (q (q (w 0x37c04e80d481bf 0x14941b5850f01e2 0x23423681e70822 0x98c100409d8002) (w 0x56c32540d58282 0x79c292818d0e3a 0x4046846d01a2 0x37c06a853e81bf)) (q (w 0x79c3a0826b077a 0x104429287f70146 0x14e44fd801481e3 0x3440c684cf123e) (w 0x3c40008213088e 0x1fdc11b808d08da 0x4be0fd84110a4a 0x65c0d1892700f5))) (q (q (w 0x1c02e812f02f6 0x1494109844700e6 0x41400680010822 0x11cc07880c1042e) (w 0x1ce046847108da 0xf2c1e7840b0521 0x8040a082bd075a 0x11b40f3810500e6)) (q (w 0x3041b7809d08de 0x3423980f100ba 0x85c003808d08e2 0x6cc08240738146) (w 0xc2c26a40f180ca 0xa840af84470a7e 0x9840d2824f00e2 0x5ec0bf81410402)))) (q (q (q (w 0x3440f384110a4a 0x1cc000808d08da 0x79c48f850e825f 0x4120a9c5250822) (w 0xeb41e780c70036 0xcf40a182bd0612 0x249c10082150606 0x8dc11d81e509aa)) (q (w 0x11c42238153030a 0x11b4068847308de 0x1cc04e8001011a 0x149420881e70a1e) (w 0x8dc33d820082a7 0x54c21a815f0e3a 0x4046846d025e 0x10440f3850f00e6))) (q (q (w 0xf5c46e41538a4a 0xfc38e818d099e 0x54c29c853b01aa 0x4046846d01a2) (w 0x10440f3850f013a 0x133c35641538a4a 0xa6c38e818d13f6 0x149429c853b01aa)) (q (w 0x11b406881e70822 0x356046846f0002 0xc1c34c81ad0621 0x1c7421a853f020e) (w 0x23423780010a4a 0x1d6c0af831082b7 0x8dc10081430c86 0x1ce406a812f02b6)))))))) (q (q (q (q (q (q (q (w 0x1cc046846f02a6 0x149420881e70a1e 0x99c1ec895881ab 0x10ec4fd8114825f) (w 0x3440fd8421025e 0x1e0208ac36d04fa 0x1cb2097c5111102 0x18643dc812f016a)) (q (w 0x1be434540b58a56 0x2d433f86850d2e 0xf5c29586250b4a 0xa9406380110c86) (w 0x45410081310286 0x1c7406f818d099e 0x11240f384110a4a 0x11b4068847308e2))) (q (q (w 0x1cc04e8001011a 0x1a6a08ac0d506da 0x4be346803f0a22 0x27409781070005) (w 0x16ba001c08d0c86 0x13920a9c2b70822 0x50c0a9415b8a4a 0x1cc0f3815b054a)) (q (w 0x23423680d101aa 0x54e0c284d481ab 0x3520bfc1410975 0x34410b80030502) (w 0xadc0bf808d08da 0x1ec08240038822 0x7fc210831d064e 0x31c01a803b042e)))) (q (q (q (w 0x111c0a980df0cc6 0xc054830502be 0x23423680d10a4a 0x5fc18180730002) (w 0x19da001c411056e 0x47c088878d079e 0x85c018874500f7 0x111c260844904d2)) (q (w 0x4208852502be 0xc6046846f013a 0x17743a28271025d 0x41c32b40d58982) (w 0x111c22480d481bf 0x11bc04e80010822 0x57c018815b011a 0x1a12000c1e70a4a))) (q (q (w 0x439c85c3016a 0x234237809d0892 0x79c018821702b6 0x12e412981148003) (w 0x1c40d682170402 0x432e80a90286 0x11b40f384110006 0x6039808d08de)) (q (w 0x106a001c1410d29 0x14643c0403184fa 0x23628c877080e7 0x2aa04ec5190f65) (w 0x2d61b6837f078e 0x35610a81e70461 0x1ab208ac2b107c5 0x3ea097c3bf0796))))) (q (q (q (q (w 0x2264068415381b6 0x4fe239813e82b7 0x9220afc3f907e1 0x11dc269417f88da) (w 0x68e1698452832f 0x2c20d2c45b0929 0xc2c1c440b188d2 0x1360b1804c835b)) (q (w 0x6be3b884570f41 0x6ce3d0844d0f31 0x79637984670f61 0x7ee3d884510f41) (w 0x7320fec5110e49 0x118c37941cd855e 0xd4419f42318f32 0x1dc423287b0846b))) (q (q (w 0x8fe005865c846f 0x9263b8846b0de5 0xbd2127c0bb0d39 0xac16484cf124e) (w 0x11c43f2425388f6 0x1d8a131c5230822 0x155c3b9878512b6 0xaec054844b0692)) (q (w 0xb5c0bf42678286 0xa94008878902ff 0xdfc262832306da 0x5fc008426b8822) (w 0x5fe28e84110832 0x21f2138c47f136d 0x145c38d42838636 0xa461e587ac8513)))) (q (q (q (w 0x211214dc48b136d 0x1ec444b87a102a2 0x4dc3cc82711356 0xf3c33c41378742) (w 0x8a439d82bd8222 0x115430442d98de6 0x21142da820a8607 0x21f414181d2860f)) (q (w 0x2cc171869b07f2 0xa7c14841d3815a 0x16840d281370e96 0x1c340e982090b72) (w 0x1e0428f83a1044a 0x1f5c39d82e112b6 0x5442128405057a 0x8942de413785b2))) (q (q (w 0x1b1c0e9c7990a36 0x101415e87d70e76 0xb62148c1370ee2 0x741ae4311931e) (w 0x1dc431c897f0562 0x146c18887b10f32 0x13f427f82250e1a 0xb640b184050522)) (q (w 0x1dc41d582bd0e76 0x1eec43e4291826e 0x1e0434d851f05c6 0xa4405680bb0166) (w 0x1f5c09b87710756 0x74a059c405057a 0xaf43eb873b1356 0xe9c05987a1080a)))))) (q (q (q (q (q (w 0x1c9415e857a8167 0x47432a40b38166 0x74e084869a826f 0x9ba148c2db1231) (w 0x1c92137c0bb07ca 0x61c3b842d9843e 0xc9403e43118f42 0x1d3c06e80ee8627)) (q (w 0x6743d640dd80ea 0x19e441a83c70292 0x1e3c05d83e50226 0x1d0c1d287250f02) (w 0x51405189bd0002 0x4544fc80550be6 0x8c41588197039a 0x11643d081e50492))) (q (q (w 0x44c33c41158de6 0xbe416487ad078e 0xac40e6811506ce 0x118c23582310892) (w 0x9241b184590f42 0x1e3a08ac6f303ca 0x45432a835f023a 0x4da0cbc1e50492)) (q (w 0x27143d64115822a 0x4543c783bf074a 0x112415881cd032e 0x1e84124823103ca) (w 0x244a08ac6f308b2 0x544490413785a2 0x4b433286f6832f 0xd22096c3cf0a52)))) (q (q (q (w 0x524098885511ea 0x20742cf816b12a6 0x76c090419d809e 0x10c400f87fc8243) (w 0x4b40db41e58a12 0x6de2ba89aa825b 0x1304214819d0c1d 0x11a40e483471292)) (q (w 0x8c623588c8833b 0x1c2a124c0610b11 0x1862096c12d06c2 0xce40c54325897e) (w 0x90629e82408317 0x4b2125c24b0259 0x96409642238446 0xc9e28d812c84b3))) (q (q (w 0x24e20e7c5a7039d 0x22d2196c41108da 0x9cc11943398e86 0x75c39a81528467) (w 0x14643d841538e9e 0x4b21b0c56106a3 0xf340594367844a 0xd9c1c3c51906d3)) (q (w 0xe2e24285368713 0x1e521dac99b0f39 0x1bba1dec51f0716 0x1c841da80bb0fce) (w 0x8a41de877d043e 0x19721dac78b0752 0xed2052c0a50142 0xd9c3b6838906c2))))) (q (q (q (q (w 0x1ff4014835c86c3 0xea424582b112fe 0x1e4412787e686bb 0x13fc1ae89e90e36) (w 0x7cc2b585c509fa 0xd84114821f0a36 0x13fc1ae89cb06ce 0x8a42b585c509fa)) (q (w 0x1b8c1b381f306c2 0x171427e84ff06ba 0xd84114856b03e6 0x15ac245897706ce) (w 0x14641b3424f86c2 0x13e419989828713 0x12c41e283d709e2 0x15ac025847f0396))) (q (q (w 0x15ac41f43b58d6a 0x23fa1dec3b50ec2 0x8a41de43d3815e 0x93c1b083890ee2) (w 0xf8e23f880a877b 0xd841b3824f077a 0xef628c80b2849f 0x138c27e84ff06b9)) (q (w 0xea40f9851b0f06 0xd841278229070e 0xed4046435d86ce 0xd9c1b0835d0452) (w 0xe1c4db8760870f 0x1d8c1b3836107c6 0x2da127c24f06ba 0x93c25740b78f7e)))) (q (q (q (w 0xd8632c877c86bb 0x782165c2cb05e9 0x78612787af079a 0xd8612783610f5d) (w 0x29c1c3c1130ce9 0x1db41ae812d0672 0x7860f0878b06c2 0x4b219cc2170259)) (q (w 0x197210bc2170a2a 0x4b2062c0cd018a 0x14443d640cd8a32 0xd8600e830886bb) (w 0x1dca1dac03f0eed 0x4ec29943e3807e 0x89c096846f0822 0x107415b84bc8277))) (q (q (w 0xade23784110692 0x1c941f8c2270199 0x10a6299812c8817 0x21c3d483230061) (w 0x25438b889500b2 0x215421f83370816 0x11bc208851d02de 0x4fc39082270d4e)) (q (w 0x10742a582b68817 0x26ac23784110816 0x1574299413b8276 0x26ac113812d0276) (w 0x102e0a282b68277 0x25840ff826b1281 0x104428e89f90562 0xf3c32f426b88de))))))) (q (q (q (q (q (q (w 0x67421ac7190222 0x4ec36d82250e1e 0x1a9c390826b0e2a 0x15a40ab44378852) (w 0x10a4112870f086e 0x67438a41579356 0x94c1e287a8886f 0x157420882b11056)) (q (w 0x55c2af871908de 0x1c3c38c84371356 0x15742b0855f0e42 0x26ac09d86db02ae) (w 0x47c112870e8277 0x4ec1ce8717012a 0x94e1d3871882af 0x4ea0abc13b02ae))) (q (q (w 0x10407e413b84a6 0x55e0ab842884a7 0x55c11285ef0275 0x11a449987468277) (w 0x104401584c1068e 0x4066415788de 0xdd61ba80148853 0x1dac15d83231281)) (q (w 0x1b82191c46f0822 0xe8c4c44437897a 0x7b41b986408877 0x11bc20881291196) (w 0x7b628c873a8253 0x47c000812d13b6 0x55a223c13b043e 0x2540f641578c22)))) (q (q (q (w 0x215a226c001025a 0xd1c23484df0baa 0x64c251872b057e 0x5ec26786e109a2) (w 0x1b7439b84c10822 0xdac11081a309aa 0x1474226872d073a 0x1044015813b0002)) (q (w 0xae223811f08de 0xae015821f0275 0xd240d0802d0289 0x10da016c0011282) (w 0x2c1f6854902f6 0x83c109885505a6 0x423784110a3a 0x31415c85ad018a))) (q (q (w 0xb423784110a3a 0xfb41718574841f 0x87c4d5820d04fa 0xb4c21f820f005a) (w 0x1044237851d087a 0x11a44028844841b 0x1cbc3b181c9009e 0x8341d086e70f16)) (q (w 0x10fc21e8149057e 0x11bc208851d12e6 0x83601682a9043e 0x4a40bd854909f5) (w 0x11bc208841d0dc2 0x41c34741298002 0x1cbc43b84330427 0x64c0bd85488573))))) (q (q (q (q (w 0xc8415c855f086e 0xe744d5845d0252 0x1474016820f041a 0x87c000846f0822) (w 0x2ca016c13b0056 0x26ac000855f019a 0x1dcc04a85748253 0x410f89ab0252)) (q (w 0x2542af87728253 0x83e059878e841b 0xae609d802b0852 0xae404a83a70ee5) (w 0xac000802d0252 0xecc320402d8276 0x146410741298a7a 0x4b401689db0573))) (q (q (w 0x884015813b0002 0x157c1de402b8276 0x4ee0158288805b 0x22d4190c3cd0e31) (w 0x1c94015871b064e 0x3242b6413b8276 0xece28b87308743 0x4ea1f6c5170cd9)) (q (w 0x3361b480cd0436 0x1b8a193c21b064d 0xffc1cb4429812a 0x87c421443385a6) (w 0x47c0f6443d8276 0x10f410d812d088f 0x4b221ec13b043e 0x145c3c1444d916a)))) (q (q (q (w 0x10f4193878288a3 0xae015813b019a 0x4dc31a82b3106d 0x4de28b820e819b) (w 0x249a09dc21b0259 0xdc10dc2fd09d2 0x80c42a81170376 0x10020ddc4110056)) (q (w 0x40a159c33b0812 0x5c41f784eb036a 0x7ac3014103852a 0x132c4a4857e82e3) (w 0x26a20dac47502f6 0x60c2ac44018ad6 0xe341c983e1015a 0x7bc320418384da))) (q (q (w 0x15240dd443d8a76 0xac101851d09ae 0x114e4d5846f0822 0x115e16983ff0771) (w 0x102a22ec0ad1329 0xea4135446382f6 0x95612a834884d7 0x1e1a232c8891125)) (q (w 0x420ddc47b0376 0x52239c3cb077e 0x1ed4239865d077e 0x11ce09687d30796) (w 0x1ba433682470619 0x91e31d85c90a2e 0xfbc19f806d02c1 0x91c088867480db)))))) (q (q (q (q (q (w 0x91e1d9826d07ce 0x10241e7806d0982 0x89c015820300b6 0x9ac05982251336) (w 0xbf43da80d10362 0x1b6164847b0696 0xfbc26083cf048d 0xb2417e806d006e)) (q (w 0x8943e984730696 0x3440d8826b0166 0x89c015847b0f6a 0x1d240ea406d825a) (w 0x2a059c3570696 0xa9408b83cb0592 0xdb41b780b308ca 0x1ed4068806d0a12))) (q (q (w 0x89c01582030a3a 0xbea036c47b025a 0x23ea059c2d11112 0x25b439741b18016) (w 0x6c41ec886703ab 0xddc05981170592 0x80c284836d06de 0x11ec11282270056)) (q (w 0x38c31340b38a3a 0x1314071c5e70c6a 0xafc0714117857e 0x91e228820e81c7) (w 0x541e283c703ee 0x45c15682b101c6 0xac16482cd05a2 0x2ce05987d3044a)))) (q (q (q (w 0x75208bc3c5026d 0x3b446941f7844a 0x3640a385750206 0x41c08d868f0c9e) (w 0xac10181f707b6 0x7ac00680b31336 0x1e0c08b80150146 0x89439782270562)) (q (w 0x40e26282ad08f6 0x40c26282b11169 0x89c0dd88b48207 0x4b403680b31336) (w 0x3341a788768167 0x19ac32783c707b2 0x2cc39781110236 0x4b423d82250206))) (q (q (w 0x12c09b406d80da 0x2ce23787730f06 0x336264827d02fd 0x83c1d9811107d9) (w 0x40e1e683cf080a 0x135c3208185123d 0x147432e857303d6 0x11bc208802b0406)) (q (w 0x104444480f0822f 0x412078c51d08de 0x50420e81a700f2 0xcf424c882d01e2) (w 0x45c466888905ae 0x1e241bb827d0952 0x40c208846f0646 0xac101851d081a))))) (q (q (q (q (w 0xf2c1df87b5044e 0x192078c3cd079e 0x19603f80790332 0x3c607889ab0205) (w 0x3c2081c011047d 0x22d43b940f1844a 0x3c445a81d4820b 0x7e44ab4117844a)) (q (w 0x152c4a0841d06ee 0x11bc208851d0a8a 0x3c408b89ab0aea 0x7e40944117844a) (w 0x219449e8031031a 0x104423a84cb09ce 0x25240ea4129865a 0x91a09bc5b10252))) (q (q (w 0x26444d4813710ce 0x1b411280f1022e 0xf841dc4117825a 0x3c445a8246826f) (w 0xdbc48f8640828f 0x135c31a818503d6 0x99c43b84c9119a 0xac101851d0dce)) (q (w 0x4a20bfc41108ea 0x51c0bf89490992 0x4a607882271352 0x41405988c51215) (w 0xffc3a840b38056 0xb4c4ca83b911de 0x40c39380b306d6 0xf6409481b7088a)))) (q (q (q (w 0x45c1ed80a7078e 0x80c28e80f1044a 0x1b409682270056 0x2ce45a878280db) (w 0x1cb2078c0150205 0x40e082877d033a 0x17ac105894f12a9 0xf9c31d86370b16)) (q (w 0x41601580bb04da 0x45e237841104a9 0x2122082c10508a1 0x135c148805d065e) (w 0x10441338787119a 0x41426085170f06 0x175c347811b0c9e 0x4b4101851d0dce))) (q (q (w 0xe743b9872f0752 0xe9c3c584750056 0x89c096412980da 0x12a094c129028f) (w 0x4a410782270d4a 0x1dcc1d4812d0f16 0x4a603683a7073a 0x1b41d389dd0e5d)) (q (w 0x666146895c82ff 0x11a401580bb12a6 0x1304082419d8392 0x6644228149087e) (w 0x67409882010a16 0x72429a851d0486 0x1b9c088866b014e 0xea43b1872f044e))))))))) (q (q (q (q (q (q (q (q (w 0xe743b980bb0252 0xe9c0bf820f0056 0x21da082c12d00da 0x110c1e3833707b2) (w 0x66628e850b0b32 0x80413082b708a1 0x211409881490332 0x11a410784d912a6)) (q (w 0x89c37381c90ec6 0x171c4e14199814e 0x19ac08281990b42 0x14d437381c90222) (w 0x1cbc094817f044e 0x4b401583a70752 0x416096822500da 0x1cdc08289cd0055))) (q (q (w 0x4a60828367023e 0x25242b983c70199 0x11d428b87310822 0xac101851d0252) (w 0xb841c083db0e76 0x51c1b38105023e 0x7a411e82408253 0x3343bd818d06da)) (q (w 0xcb44a485730996 0xe7435c88b50822 0x4b401582030a3a 0x4a423a810500da) (w 0xe7408140cd85c2 0xd9c202806d025a 0xe743724103820a 0x4a403680cd0206)))) (q (q (q (w 0x252445a40cd828e 0x412081c105025a 0x3da094c12d116a 0x8e419e833b0932) (w 0xa1c14286170a92 0x40c0de81290822 0xd9c0a380cd0a3a 0x22d2081c02b0406)) (q (w 0x414096810308de 0x4a618f84188207 0xdd40bfc0110361 0x1044320836d0252) (w 0x4b40f481030a3a 0x2ca094c0cd0476 0xa1409480b38a2e 0x80c202812d0992))) (q (q (w 0xd9c06681030056 0x25240594103820a 0x414202812d0206 0x1b41ce87808167) (w 0x9a43e683db0166 0x219c082802b019a 0x1caa059c10506ce 0xea4059812d044a)) (q (w 0xac082806d118a 0xea41ce8760819b 0x1b6059806d019a 0x10a2059c3a90ee1) (w 0x1b2066c06d03e6 0x25e40b041038a36 0xcdc267885502de 0xd2446e84b9020b))))) (q (q (q (q (w 0xde41e283d71282 0x1dcc4a4802b0406 0x1b40f98095074e 0x80c08240cd819a) (w 0x41603681f30056 0x4a61b6853912ad 0x4a401884b711b9 0xdbc21e412983e2)) (q (w 0xf241ee80f082df 0x3361ce80cc8333 0x6762dd859501ad 0x80c4cc847d0455) (w 0x33403681f30056 0xf141eb80f0834f 0x6de483863a8363 0x11bc0ddc1a30361))) (q (q (w 0x8343c1836b0822 0x1b40f981a70abe 0x274a0d3c0cd1322 0x3340d385611356) (w 0x15844d587c2834f 0x69a0dec1a7019a 0x23720e4c1bd11b2 0x5cc08283c50876)) (q (w 0x2544fc82b11056 0x11bc208806d03e6 0x3409441058c3e 0x64c26a82db030a) (w 0x5bc313400d8822 0x133c4be818d02b2 0xac101851d001a 0x34403681f3012a)))) (q (q (q (w 0x11bc20880cd1322 0x36082813f0c3e 0x8ac006836b0375 0x724208846f1292) (w 0xac10181a7037a 0x3344c8806d03e6 0x55410d400d8206 0xc64230826302e6)) (q (w 0x11ec0158203059a 0x20540a240cd9356 0x1b841578117063a 0x8a4229817b086e) (w 0x3403681f30aea 0x4164d5841108f6 0x26ac23d854f1281 0x80c200822b02e6))) (q (q (w 0x45e03681f30056 0x4a617684e90f0d 0x4c0c081ef06e9 0x4a423282fd01c6) (w 0x5cc15a87d9022e 0x10040e688db0456 0x10444d580cd020a 0x1b40f982030a3a)) (q (w 0x1b2066c47b0056 0x1b2071c00d0572 0x40c3cc41058a32 0xef4066800d020a) (w 0x3c2066c06d001a 0x1464059410386ae 0x3403682e1019a 0x336127872a8167)))))) (q (q (q (q (q (w 0xc208bc11301c5 0x156c2f984e7010e 0x104409f89490116 0x8ac4d4800d0dae) (w 0x7cc01582030802 0x21e1ce847500da 0x129c4ca8457019d 0x80c28e8007000a)) (q (w 0x1e1b5839d0056 0x2842f983a103a5 0xe7400680b311de 0x118a094c00706d6) (w 0x68c2ba84d50452 0x11bc4a489ab010e 0xdac00381290822 0x3403681f3073a))) (q (q (w 0x14640068679080a 0x1cc071806d022e 0x25f2003c06d001a 0x34002840b02f6) (w 0x11bc2b9806d03e6 0x104400383810166 0x21e01582030a3a 0x55a071c5a910b1)) (q (w 0x52410485b910ba 0x2ec0b1804f010e 0x2cc3b884d90056 0x4141078949000e) (w 0x8a439d4087801a 0x2ec04386f31182 0x41410780070056 0x3408285e1001a)))) (q (q (q (w 0x234c3d6408780da 0xf1c39a83d900c2 0x78c0da879311ca 0x19e40e9811d0caa) (w 0x8a437984c70132 0x1ec4460873b0ad6 0x1b410786d70ee2 0x1c05d80b3001a)) (q (w 0x1e08280870056 0x147c006c02d0a6d 0xfc41e6820e8057 0xdcc0618390805b) (w 0x21e2af853680db 0x179a016c4050059 0x17d2059c0c30192 0x4161ac82af0ce2))) (q (q (w 0xa7208bc2570259 0x4a6112812d079a 0x1c4209fc4a105bd 0x21e20abc51f06d6) (w 0x56612b81e904f6 0x1cfa0b7c1b71151 0x4a61c486f30252 0x5ce09485110de1)) (q (w 0x5ee0b983cd0de5 0x196c0bd81130dcd 0x5ce0b986f307b6 0x143403b803905b9) (w 0x1b9a03bc18b00c2 0x144437983cd023e 0x4b20bdc1730dba 0x4a42d140a7814e))))) (q (q (q (q (w 0x61638386dc8303 0x68e0a883250a55 0x4b20d3c2010259 0x2a409640a38146) (w 0x6d60ff812c8153 0x4b20dbc2190259 0x7a409641bb83ce 0x726128812c837b)) (q (w 0x4b209ec13d0259 0x50c09641418282 0x7360f9822a8287 0x4b20a2c1f30289) (w 0x21d409641d38ef6 0x23e047812c83cf 0x4b20f4c7d30259 0x240c09641eb9186))) (q (q (w 0x7c6354812c83df 0x4b20fbc1f30861 0x1d6409641f9921e 0x806411812c83ff) (w 0x4b2106c81b0259 0x7cc04a421992c2 0x86e2f8812c812b 0x4b20d6c1ad0259)) (q (w 0x1314096407180e2 0x960f98024844b 0x2d2113c67d0259 0x7cc05540b583e6) (w 0xe001812c8157 0x792000c0010259 0x5c409641e583e6 0x7ce0f983e882e3)))) (q (q (q (w 0x4b2115c32d0259 0x1e4c06e412d82b2 0x3760f180d103a2 0x30606380c10c4d) (w 0x31e1e383d901e1 0x19a41e681130ee5 0x130c2c6816882b3 0x562023c04708aa)) (q (w 0x5661b3807307b6 0x1d6a0cec19d0411 0x40a104c0510c0e 0x7240d341038696) (w 0x14244bf41c9837a 0xbfc01c81ff044e 0x76201cc22505ea 0xbc1bf81d9824a))) (q (q (w 0x8943ad81430152 0x7fe1f9824a805f 0x2242113c5150139 0xf343d980830e86) (w 0xefc00a8157072a 0x1d0c1e687130796 0xefc00a83950106 0x82402d40838796)) (q (w 0xbdc244882f003a 0x1e5c158897f07a2 0x8e61b587b30a2e 0x8ee17b882f06c1) (w 0x8fe1b582b112fe 0x1cda11dc37d0475 0x1c4c11c41e183c2 0x1c4427e80d1047e))))))) (q (q (q (q (q (q (w 0x40c2db815707ee 0xdac1cf80d101e2 0x20c1e583bf079a 0x1e84288879e81a3) (w 0x12a4068829b079a 0xd6a0abc36b073e 0x1e5c34c86f104ee 0xd424787130e46)) (q (w 0xa6c04183cd019e 0xb1c1ca80d10372 0xdac3888527073e 0x1f4418440cf82ae) (w 0x55e163836b0476 0xbcc0ab83cd0b95 0x20c1af83f7019e 0x55c36980d1073e))) (q (q (w 0x20c1cf80cf05e6 0xfdc068829b06be 0x55c45886c0819f 0x33c26082350076) (w 0xe541af8083079a 0x6e4163839f07ee 0xd74097403b81a2 0xf2c068829b0076)) (q (w 0x22da01dc3cd077e 0xe6425483cb077e 0x1344230408386d6 0x12cc240841a819f) (w 0x6840a240d1855e 0x246c20d837f0052 0x19a20abc4fd09fe 0x47c0888773079e)))) (q (q (q (w 0x122409e84228343 0x12042a982fe846b 0x5660ac872c8473 0x22b211dc31b07bd) (w 0x4fc085423f869e 0x25bc2588030827f 0x5dc3fe403187be 0x171404e42418902)) (q (w 0x5dc3af424389da 0x90427e85150486 0xf144bf801d00b6 0xd8c1a6803106da) (w 0xbec17a831b06be 0xc2120c4810562 0x6e424083d7078a 0x90e1e683e28373))) (q (q (w 0x15c00e81e512fd 0x5d40a240578562 0x13b441f809c82eb 0x7401482ff0846) (w 0x763a184810562 0x56c00e86010139 0x4140a2401d8e86 0x7c2fa848104ba)) (q (w 0xf7c11d85f505fe 0xb340dc801d0762 0x90424082b10076 0x5d4279401d8a2a) (w 0xa419b890d0dbe 0x12c41c1809511d6 0xac411383c505ca 0x14543bf82410902))))) (q (q (q (q (w 0x1a8404e401f803a 0x7e28a82b1003e 0xb42b481570b89 0x13ba014c4810562) (w 0xa42d884b10aba 0x243416f82f1066e 0x90400e801f000e 0xf7a00ec4810562)) (q (w 0x142402980d108be 0x2d44bf82e503e6 0xac400e80050156 0xd342e0401d8902) (w 0xdbc0bf81f7054a 0x7e24082b102b6 0xa6008834d0595 0x1ff41b1817700b5))) (q (q (w 0xa8c15382fb05ea 0x56c00f897f0142 0x741ec83c70052 0x8e200fc2b10902) (w 0x741e3801f00ae 0xc2200ec4810562 0x14240bf80290432 0x29c1ec897f078e)) (q (w 0x74112848102b6 0xd7c018401f8562 0xa8c182830905ea 0x74112848102b6) (w 0x125a016c01f0562 0x7a2014c02906b2 0xb2018c2190a12 0x7401882b10052)))) (q (q (q (w 0x43c32740298902 0xc2c00f813f0cd6 0x125c1b183b7077e 0xc3c27e89af0822) (w 0x8940ad84810062 0xdb4158801d0762 0x42c327402d8052 0x7c07b80539106)) (q (w 0xec41b183b7077e 0xbec0198035092e 0xc4014830f005a 0x74112815b0902) (w 0x6d43fe401f8562 0xa41b6897f003e 0x195200ec481003a 0x7e1b1811d0a22))) (q (q (w 0x7c01f83c511b9 0xd341ac801d0736 0xa628a8234803f 0xb61cd83e3101d) (w 0x7e00e83a5003e 0xb600e83a50059 0xbe401b80350429 0x10602080428063)) (q (w 0x10e25a81410845 0x12c428881150939 0x160a02bc02d07ca 0x25600e839b0962) (w 0x741cd80570b05 0x88c39d40578962 0x145410687a10e0e 0x12c402b80950a22)))))) (q (q (q (q (q (w 0xa402bc02d0562 0x250c21640298562 0x18642d287fb02d2 0x11640a8852b0c4a) (w 0x68a04ac6e50eee 0x14443d040ab88b2 0x61437540b58156 0x25401f80b502e6)) (q (w 0x10bc21181310052 0xe6c24082b100ae 0xa6016801f003a 0xe6c38b803f03f9) (w 0x10e2014c01d0052 0x130412d40578a22 0x3540a4842b02ce 0x1fec34680c10502))) (q (q (w 0x189430c810d0b4a 0x1b9427e84590a56 0xed420d81310286 0x12c4350803f0b86) (w 0x410b81b700ae 0xea41cd815b0052 0x10c00e802d003e 0x7e15884810a2a)) (q (w 0x1f72014c0410061 0xa413c82810652 0x246c02182e102b6 0xe6c00f877f0562) (w 0x1ff4285801d0752 0xf403f40298902 0x194c0f1805105f2 0xac41d2878d023a)))) (q (q (q (w 0x7c00e83a90902 0xc446287dc8063 0x1e3417080290e46 0xea400f877f074a) (w 0x1f72014c01d0736 0x1e341708031823e 0x741d283a9003e 0x5c408b8088807b)) (q (w 0x24b432940418f1a 0xa4c27b811d037e 0x2a40d3824b052a 0xa401e80410eb6) (w 0x7c1d2878d02b6 0x1ff4285801d0752 0x47432940298902 0xea400f878d007b))) (q (q (w 0x740148363074a 0x10619c87388053 0x1e3417083390061 0x7400f83a9074a) (w 0x10e13487cc8063 0xe6c3bf8031132d 0xea400f83a50f1a 0xe6c3e34057803a)) (q (w 0xea400f83a50f1a 0x5444674089803a 0xacc19a88350292 0xf64356806b01f6) (w 0x23941e3805f01b2 0x424329869903c6 0x44c33b8117023a 0x2ec02b87390112))))) (q (q (q (q (w 0xa409e86f10086 0x1dfc24080310e46 0x7c1d2878d0736 0xf2014c01d0752) (w 0xea43c6802906c6 0xa600e801f074a 0xea400f83a50acd 0xea400f809d003a)) (q (w 0x1ce200ec029003a 0xf3c3c6401f80f6 0x25fc01281d88053 0xbc011807903ba) (w 0xac40028055125a 0x40c1d2801f13d6 0x4bc035801d077e 0x1a6408786530f1a))) (q (q (w 0x8e014867701fe 0x14432e80851379 0xfd4035802300ca 0x1a6432983cb025e) (w 0xa433b80ff021e 0x1e341d283bf0206 0x2844de4023803a 0xc6028823e805f)) (q (w 0x54c19a820905ed 0x31c1a7806b00be 0x74158815b005e 0x1a6408e8653003e) (w 0x8c08986770212 0x1bc4137879e805f 0xac417c826508e2 0x1dfc011801d0f5e)))) (q (q (q (w 0x79c01ec02f0736 0x1084077802500ea 0x93406d88a1066a 0x7740a98735097a) (w 0x1ac02f81d70e9e 0xdec1ec83db069e 0x74158815b018e 0x1a6408e8653003e)) (q (w 0x8c08986770212 0xcd401e4025805e 0x7c0ad807f02a6 0x1ac1a782970e46) (w 0x44c33b8025018e 0x1a6408e8653003a 0x5f2017c0230212 0x37403e850d01da))) (q (q (w 0xf6c1a7806b005e 0x19dc01280a1018e 0x42408986530d32 0x7c0118405023a) (w 0x27200fc01d02b6 0x1a4189402387b6 0x9612581ff03a2 0x1972017c22302e5)) (q (w 0x743a181f90146 0x24441e280f0807b 0x44436e404387ae 0x60437383cf0cb6) (w 0x1460bd86f10252 0xa7a02ac34703bd 0xccc4a84057800e 0xf3408f877280bf)))))))) (q (q (q (q (q (q (w 0x1d60a3805080d3 0x142034c06902b1 0x23f4453407b827a 0x112449f879e810b) (w 0x2260b2816d02a2 0x67a04ac6310a85 0x130c22a884b10a2 0xffc1fe88768143)) (q (w 0xe6c01e87eb016b 0x1454289878307ae 0xf142db40c187c6 0x44406f40d187ae) (w 0x37608f821281ab 0x19a206fc11f0c9d 0x144447040ed807e 0x57c07640f18276))) (q (q (w 0x4440d480f10cf2 0xf3c078c13b11c2 0x1e14000880c81ef 0x4ec3c6878b0986) (w 0x1d8c060878e81f7 0x2092060c73d0a22 0x6642aa80b500d6 0x1e341f180cb07ba)) (q (w 0x37c07880fb101e 0x30430c87cb0236 0x3dc09d878d0f16 0x144c3c640b5823e) (w 0x30608f813b01ee 0x7240e981210381 0x20e40988149034e 0x18642d287cb09b6)))) (q (q (q (w 0xb43b182ef0c4a 0x6dc02881bb014e 0x1e0c09d878d0d7a 0x46c06f80f10182) (w 0xb605a811f01ee 0x1e34016828f0171 0xb608f813b01ee 0x76c46983dd10ed)) (q (w 0xf8c1e4812b00c2 0x203c35e813b0f1a 0x37c078802d07c2 0x4ec07b878d0236) (w 0x2672016c0b5023e 0x1e3401689690002 0x4ec0db811f01ee 0x3741e780d4805b))) (q (q (w 0x1c414402d805a 0x1504150803b0f9e 0x1b1400387ce80c3 0xa8402885e512b6) (w 0x1fb41f0860a816b 0x9b4105858b0c76 0x93c31786ab02a2 0xb8428886d3000e)) (q (w 0x197431380bb016a 0x2d6150805100b2 0x18405cc3cd0dad 0x93c3f440618542) (w 0xa8441380b88183 0x18a41f880b48173 0x269c4dc85210be6 0xa9c32e856908fe))))) (q (q (q (q (w 0x1b4c05c80611196 0xa84030862702f2 0x1b5c2bb88ec80c3 0x1c7c369865d104e) (w 0x30205ac6270542 0x2e617085e300b2 0x1c1c060c3270d4d 0x1c7c36980070c5e)) (q (w 0x178c15080b90d56 0x2e605a80610c6a 0x1c317895b0181 0x1f3c05a85e30542) (w 0x2e42f2804b0be6 0x1aaa025c0b502c6 0x18d411482210bf2 0x12c02880b500c2))) (q (q (w 0x1c7c36980070c5e 0x26e43f7404b8542 0x12c32e82a71196 0xfc402840b58892) (w 0x1b4c003862f08b6 0xa840ad85e5016a 0x12c22489b90be6 0x2d632e82a71196)) (q (w 0x197423f89b90489 0x2e602588cb054e 0xdac28f88a30d6d 0x142060c0070312) (w 0x51c314858702a2 0x189c16180b50276 0xa9c46589b90182 0x1c317865d08fe)))) (q (q (q (w 0x12c150815b0bca 0x24a431a404b8172 0x144415086d700c2 0x18d2025c04b0eb6) (w 0x5c2f983cd0226 0x14200bc5f307b6 0xd7c08140618452 0x2e61ff82d4816b)) (q (w 0x92060c15b0881 0x45c0ff4025822e 0x37e1b2840e81bb 0x142078c48d00a1) (w 0x124402840f7890e 0x40e241805081f7 0x142082c47900a1 0x554028410b8442))) (q (q (w 0x4560b1816080a3 0x124a08dc163045d 0x58c02d412182c6 0x1760b1805c80b7) (w 0x132094c1630399 0x1ec20f404d89b2 0x4f628c801680f7 0x37a03dc10300f5)) (q (w 0xbfc17a805b01d6 0x122c1af83ab00ea 0x15a4003813d0096 0x4f403a405b8cba) (w 0x93c46285e681bf 0x18bc02c80df12b6 0x256c03a4059800e 0x16431a805b0bca)))))) (q (q (q (q (q (w 0xe04003862f027a 0x16409d862880b3 0x7ba02cc13d0eb6 0x179c025844b0222) (w 0x1d6c02c862706ce 0x5c288804b827a 0x8cc1d780b0802f 0x3a407280930afa)) (q (w 0x166101815d012e 0xce040803300f9 0x251202dc0830e65 0x282040c2cf006a) (w 0x3241f08393057e 0x20e1b5851f1362 0x4da050c2bb102d 0x62c07e40b1857e))) (q (q (w 0xdac49840c9871e 0x36c037804a81bf 0x12e07c80fd01b2 0x1be0d9801d035d) (w 0x146082805110bd 0x36630c87fb0ea5 0x2c0088015002d 0x1e844ad87248017)) (q (w 0x561e5800a8023 0xa0c1df887f0015 0xefc00a40db8732 0x3e61cc887f01d7) (w 0x40e1df83fb0015 0x2a069c0d30ed1 0x3c00b410580d6 0x214a004c0130012)))) (q (q (q (w 0xf14005400f837a 0x4de06180168027 0x1fa03bc07706a5 0x261a031c063020a) (w 0xd54035824907fe 0x1ffa03fc0090196 0xffc29740f181e2 0x4fe28d894c820b)) (q (w 0x4a40d883350c99 0x1dc0954145873a 0x1de004837107fa 0x1e60c582dd00f1) (w 0xa62095c0b70d25 0x148c478414784fe 0x55e1f5820482ab 0x2a0acc47f0ef1))) (q (q (w 0x2f20adc3d9078e 0xf6400540238046 0x57e004818c817b 0x1d3a0b0c0090e69) (w 0x2418441638012 0x59e00485b682cb 0x72a0b6c0090c59 0x240a941738012)) (q (w 0xe6004803882a7 0x372012c0090049 0x2406840dd8012 0x26004804a81a3) (w 0x8e04e83cd0045 0x130c0a888090655 0x26540d8404b88d2 0x8a0bac36b013b))))) (q (w 0x6ac0b54177873a 0x184011414d829a 0x5e61ed866e82d7 0x2720bdc0f70a6d) (w 0x5ac421409d815a 0x101a0bec16b088e 0x21742ff88570162 0x2c61a385930b2e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,127008962437172),(1,9335083949869669654580),(3,2040039),(4,549702807765536656959577555064),(5,14631420108),(6,9187586561774139932725),(7,9076816018191838306356),(8,76170812957718852141654057),(9,16980230348),(10,15101280462),(11,9798992004),(13,62871669684270893469147278),(14,16175112393),(15,136354811420792),(17,16643981365),(18,7674714833305776300084),(20,136349978919008),(21,9187523507530462060597),(22,12281454644),(23,12952436776),(24,7969925795479465107591),(25,936845489248239751),(28,594281345004101858084899029044),(29,15101255881),(30,1031442525657808948),(31,16979533911),(32,1116993320955412532),(33,626472017671718769904892584095),(35,4169428053962516627461),(37,279805582297348162140693143560),(38,61151141169391593008353158916802420753),(40,9076883578784056729640),(41,123155906789520),(42,111225640025578960065405001),(43,1121520016971981000),(44,38369068186224516840984460341514140810424518615046),(45,1013428126544085056),(46,900795251014271017),(47,9076843046387410673871),(48,16711688232),(49,596752993067360545410701729928),(50,62871669594184056575164548),(52,139104932773974),(54,9076798002144061153427),(55,9298244507111969988713),(56,1062975421308510260),(57,138552827101237),(58,16710533160),(59,4665496491564233520239575076937873),(60,69520614221766711202349190),(61,8892362092100639424552),(63,72845713664078841734471825),(64,9076770979995601412231),(65,5050854846391866696791458784403497),(66,11474343244838134538281),(67,9335174032859749687512),(68,402935533289476175374275104854427744632840),(69,1085494519158989007),(70,138551887462453),(71,968361341596360756),(74,235303877836860),(77,12101573063096723341353),(78,76473634969692232654405655),(79,9150454357554480742416),(80,1031443076353261701),(81,10000425012),(82,131951932645510),(83,10537312308),(84,10000310324),(85,544992185599582249),(87,1787965339640979460),(88,84936226274812455681597481),(89,7932964730244871258176),(90,123709689569481),(91,6510010399),(92,972895730904850567),(94,14631420061),(95,1396163716931985415),(96,76473118411319672397496521),(98,1080982120351064196),(99,16107815069),(100,569519521424225362099119054998),(102,1121506265894813760),(103,8855477612803018834121),(104,139102650966215),(105,13577884612119143186529),(106,10604478529),(108,13909340484717529980969),(109,1153054010859249823),(110,62871669760841433184608308),(111,74357424381469331073187974),(113,262473514794756239832709087236),(117,1843406),(118,1139528363938881564),(120,9335174030109896794152),(123,136904835899432),(124,140753663434967),(125,136904835670056),(128,1139514613868953628),(129,123710025072799),(130,1031446924644360351),(133,16711606312),(138,819750800901324841),(139,106115556941876),(141,136352328237097),(144,8855486620552901754921),(145,262470492037476332793527459884),(146,138554573168781),(147,136904097587350),(148,105565330513961),(149,1035914782559707191),(150,9224241334397867106356),(151,136354543026296),(153,11363433064927097757716),(155,968361341193601156),(156,188022595969046),(157,16711606324),(158,80273342496821),(159,1121528814003601461),(160,125905692565556),(161,125905155432500),(162,5132066196407214129749661342670889),(163,9445602263833278537887),(166,115463336714119711488811016),(167,139104864706647),(169,67102504229048926839382158),(170,8523395679382683246727),(171,4169428084749983096863),(172,9187564044323543056437),(173,1687709),(174,1491011),(175,12483674284),(176,106115691282591),(177,106115355779217),(178,113809252466820),(179,981902929958609095),(181,106110925578280),(182,67102135271649454511538321),(183,60479649538079),(184,103365100068916),(185,1139543212245393585),(186,9335160518761258868886),(187,119311441002549),(188,139103656787996),(189,9445854497301805596712),(190,65977207660584),(193,609131789255712101701691908151),(195,508963389251969097),(201,74357793388417197140459718),(202,60453006059498382784266305),(203,4058752127206357917737),(206,247718871702863880),(208,14362001473),(210,10920936402533539455012),(211,846774597487591476),(212,15033663553),(214,51512270585850958307759349847665573910),(216,16980508878),(222,12550823988),(231,51509856729003732233087007804929392656),(234,123158188490848),(240,131948912115776),(245,869298640253255708),(246,138551350526005),(247,81922609283100),(248,7932780077155946315804),(250,1008906928287907892),(253,9298240003512342618217),(256,1008912425845964852),(263,138555176222816),(264,131954281152609),(265,123155906297921),(269,71335072983965762107768884),(270,153941761490952),(277,1085494519158644788),(278,170437120548886),(280,12101609091893742321705),(283,9298239987019668201577),(286,1108009767241474203),(289,139102583201888),(292,8892267487368790024334),(295,136902150586440),(297,8191250689517163757703),(300,139101174472756),(303,16980377665),(311,4169428084752130695209),(312,1121528813736173783),(318,125908712800453),(324,125356540403766),(341,1459221259950268420),(348,138555175993397),(350,138553565610049),(364,1135044008248049718),(365,963883583378350214),(369,9076811514592278274198),(372,4169432582853663203336),(373,12101532530700077006889),(375,206716306792489),(384,262470492037476332790507159556),(385,508963387104223273),(387,279796514062347898620161081366),(392,76170813038783647179350103),(395,15827792847988184350732),(400,139100435513398),(412,12953509940),(424,138554572144693),(435,16711688244),(436,16711950460),(451,131951865233505),(453,9445854497301805596873),(471,230903549452314),(473,125357211492416),(474,1139537163924217958),(476,136904097587398),(477,125354929201182),(480,4990042280206309504225031536951430),(481,76171182117838041390915780),(489,262472608284849956900170817540),(490,227056735281246),(503,1071984270166769830),(506,9150598493085333971064),(513,544975691784421417),(531,609138438975003871660595593416),(535,1085497268072390852),(537,74357461270451130555687062),(538,100062001111094),(550,15301615668),(558,9076770979996205965335),(589,227055661408311),(591,119989097659022580941733892),(594,1585329197751656521),(596,8523409190731657134287),(598,309519165997544756919495245870),(606,1135039063399170220),(618,131957436039342),(625,9187586566722210693313),(643,139103656788064),(664,139103656788065),(689,1157557610485874752),(700,1751936540138848260),(704,8892371100950437871782),(706,8560320693276646097032),(709,3547447),(715,3547417),(720,3481897),(722,3547433),(725,1783483730447679532),(728,138553499181212),(735,508963939410231334),(747,5838921759),(748,125356539822133),(751,14610298737421724516418),(756,1108009218291196054),(757,3449175),(763,108206203155103788065808425),(765,3514721),(770,3481959),(774,3121521),(776,3481969),(777,9445818456959444779215),(779,131957436039359),(782,3449209),(857,16980574328),(861,1396172513025007638),(863,139101106602048),(865,16980115520),(868,609139043400997663483308130470),(870,126459138850869),(872,1157564208629153856),(874,10330568534580795875348),(929,125908511432852),(931,99136086640987943144554504),(938,1139542654636695573),(941,1116972980930379896),(942,188022998622263),(956,125357210992693),(964,76171182117838041390874820),(970,131956697071669),(988,3383639),(990,3383607),(992,210014305050686),(997,3383679),(998,53332152926263),(1002,1157564209166024768),(1003,1157562001754161216),(1009,138555109965948),(1018,1153060608666992819),(1020,74356907868128918866485383),(1023,9335174030110970544343),(1027,109961632555080),(1030,125359358943328),(1038,3449161),(1039,2892105),(1048,1139543212379906212),(1049,3514711),(1054,53330005245983),(1055,140754200363223),(1056,141304224751713),(1057,16980115553),(1062,1044961022799282309),(1063,3514697),(1067,12101573072442572193833),(1070,3481929),(1075,12886179937),(1076,170427993604127),(1078,237502095745086),(1079,31433842382078812067364872),(1081,9150598490336890331256),(1090,9445872513900143747260),(1091,1153051809688305837),(1095,4169428061659299364886),(1096,136354743689336),(1102,500916415587240220985275169935878724730926),(1103,3837386685926659776553),(1106,139102582915100),(1113,9150589481488032718968),(1116,6287809447624055307756440889163798),(1117,1153027620096835647),(1118,9150553421901131186296),(1119,1108007568553877654),(1122,53332152950839),(1124,12101532530700077023273),(1130,79173158928400),(1135,31435650401713008532815880),(1136,136349911810113),(1138,9445818439365111021713),(1139,1139533857469931541),(1143,8412688190593211465860),(1145,9445872508951535780027),(1148,170428664832022),(1152,9076798001593969721415),(1154,89464975227449398050234376),(1156,237500820365367),(1160,74356907868128919269482655),(1168,495453140528119846),(1169,105561438560320),(1170,1080990367828746281),(1174,936845489248256133),(1178,210014103363639),(1186,1108004270018969750),(1193,10920940906132697063460),(1196,1135039063399170237),(1197,463918595274367017),(1223,508963386433019926),(1226,9076770979996205965462),(1235,1153058410315186401),(1240,136904097587335),(1247,139103522521141),(1251,170430141308983),(1252,16979329052),(1256,1121519465470361654),(1264,1121521664493273141),(1265,1121521655836229685),(1270,1121528261563514934),(1271,139100435169308),(1273,126454307012705),(1274,8191286718314182787217)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2665516 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x5920bfc51f02e9 0x41403681658172 0xdfc1ed86570362 0x2b406b80910142) (w 0x42408980b102fe 0x5fe1b5804f0a3e 0x5fc09088410a6d 0x5d2090c0070a3e)) (q (w 0x5440ce817f815a 0x1c8410f82108303 0x1e74027851f0302 0x4860908755000e) (w 0xf8442b881f080d 0x147c4a28127057e 0x1aec3414181868e 0x26c409e80c30d26))) (q (q (w 0x237c2ed83e10b16 0xdfc06282a905d6 0x2b406b80910142 0x1c05881090302) (w 0x3161b58347009e 0x13c058821d0301 0x1c49280c48163 0x1e428c88d4818b)) (q (w 0x1446f83e10772 0x23bc1548021004e 0x24404c811d06fe 0xd1c1b580c50162) (w 0xd440278007124a 0x5dc011817d0242 0x199c08c872a800b 0x1401183db00c2)))) (q (q (q (w 0x9e03085748043 0x1dc428b876502f6 0x10140bb851f0042 0xee2010c0050046) (w 0x16e41ff86050bee 0x5d405686bb0362 0x5dc28f816f0d16 0x1d9c2618021124a)) (q (w 0x143b68023000e 0x1a2c06581748043 0x1c5410f872b021a 0x140bb851f0042) (w 0x16002808d0046 0x21b42c5817f11f1 0x1f5438c878504da 0x3dc0bd810b010e))) (q (q (w 0x1e2c4df851f000e 0x8c0bb8005079a 0x1415c80228043 0x2740ce40218042) (w 0x147c10f871902a2 0x239c003878506d6 0x21e065821280f3 0x21c093814501bd)) (q (w 0x1e439783030e32 0x147c00387850f16 0xfdc00a4079879a 0x5dc03c82b8802b) (w 0x840278023000a 0x1d8c1e6808c8043 0x10a002c0050042 0x861d1851f06d6))))) (q (q (q (q (w 0x1cbc261816f0d0a 0x10e00380610e66 0x20fa03cc0610e75 0x1e2013c0fb004e) (w 0x1c3a021c0430a32 0x10e02180610216 0x10c07d83a30055 0x59c19883b88057)) (q (w 0xf5c1e281b10182 0x3ec00386cd0087 0x60a043c023000a 0xe8c28f836b01a2) (w 0x21c00280230986 0x9c01180050056 0x1762015c023000a 0x8c08580fb0086))) (q (q (w 0x140158027000a 0xe8c28f800d0046 0x36002802301f6 0x8c07d80430f29) (w 0x3400285190f62 0x9e003812a801b 0xae24281570775 0x21e29b85610251)) (q (w 0x784010802b004d 0xe8c101808705c2 0x4d402340278a3e 0x4cc2d5898f015e) (w 0x9cc0a8820302ba 0x1154261819704ea 0xf8405688be8057 0x11e3de83d50d76)))) (q (q (q (w 0x1d0c01580a50cf1 0x1fe43d5851b0f32 0xe8c0ab869b06d6 0x1c3d080470b66) (w 0x31c33c402b8a3e 0xdac488802b0132 0x55c34d83a30a3e 0x78401380070f42)) (q (w 0x34002802305c2 0x1f5c1c589be801b 0xe8c28f800d041e 0x3628c80050046) (w 0x10c013c2d90e75 0x3428c89e3090a 0x4a2006c0050046 0x10c2ba402b8516))) (q (q (w 0xe8c28f838b090a 0x1e62021c28b080a 0x146428d86910042 0x8c0028043021a) (w 0x841094043801a 0x1400680430076 0x10c01182b90046 0x1e41ce80f0800b)) (q (w 0x3601180050a32 0x264005845d0339 0xf6c1e2866d07ae 0x93c28f8799009e) (w 0xdac006800509b2 0x54428d8023073a 0x11fc09f8519001a 0x2782006c0050046)))))) (q (q (q (q (q (w 0x34002802308fe 0x8c002856b107e 0x7b2010c779001b 0xe74010847f0ffe) (w 0x1600680050046 0xff403b81db02d9 0x8608f8004801b 0x2722021c1110cdd)) (q (w 0x1401182b90222 0x94c16d40058042 0x64c30b84d5037e 0xc1a010c05f084e) (w 0x71405d82750296 0xdfc15488de808f 0x260b0800880bf 0x19d433781870ccd))) (q (q (w 0x146418887b080ef 0x140398023000e 0x1a4089807680f3 0x1de0118007000a) (w 0x1cbc030895b13a1 0x1d8c3c2866b0222 0x1c002806900ee 0xae403c80778046)) (q (w 0x1ca03bc02300ee 0x1ce011800500d2 0x184003826f0cdd 0x1e410f865e80f3) (w 0x44c334867510ce 0x18203cc023000a 0x1e142c887bd0d76 0x21e05d872f000e)))) (q (q (q (w 0xafc3c184850b09 0xea422a889f0a36 0x1cbc003878500c2 0x2ec04380d7008a) (w 0x6a439789d10132 0x1e43c587730cd6 0xda4011800500ee 0x8a022c5190046)) (q (w 0x1e0203bc51906d2 0xf6c3d0406980d2 0xc40054079800e 0xf6c39d4031878a) (w 0x21e011804500c2 0x1e601180790089 0x9a046c3db0089 0x1e4046820f04de))) (q (q (w 0x140118069010e 0x1844ad89ec804f 0x9c3ce81e10e6e 0x140118069000e) (w 0x9e08f820e800b 0x8c022800507b6 0x1161ed820e800b 0x1cba002c5190009)) (q (w 0x1de2030c16b1246 0x1a6127872b003a 0x1464011836900c1 0x1464022866a80c3) (w 0x16ec419875d0222 0x8c0308073138e 0x1140be8718808b 0x116011810b00ee))))) (q (q (q (q (w 0x44c298895b13dd 0x1de28c801080c3 0x114011800700c2 0x1364011806900e6) (w 0x1c2834061800a 0x256c19040698046 0x1a6022807300d2 0xefc08186130015)) (q (w 0x1da03cc3a70796 0x1c039804500d2 0x4a2030c0610046 0x13640118061049e) (w 0x1140158045000a 0x116011821f0057 0x1140f640619086 0x5644d3406180c2))) (q (q (w 0x142ae80450e5e 0x184011802b0a42 0x11601180610572 0x11fc1ed89a70cd5) (w 0x8c2ae802b0a42 0x1e4348402b800a 0x444015851b0f06 0x41c01180050aba)) (q (w 0x8c15c8045023e 0x1e2002c045023e 0x175c39240238ad2 0x1454002402b8d36) (w 0x12400c8746800b 0x1161da87a08033 0x8c2024c0ed0cf1 0xb9a030c2c10686)))) (q (q (q (w 0x1a607185df093e 0x1602039c155002d 0x5a42018149057e 0x20c421781310552) (w 0x1694027846b0962 0x1e3a03bc2ef0c4a 0xf5c0094079807e 0x21e1ff89f48027)) (q (w 0x14aa037c06f03f5 0x3a046c4c301b2 0x1ec13e815f000a 0x1044115808b00a2) (w 0x2f2007c0050a46 0x32c000807f001a 0x11ac0074001800a 0x363b8823700de))) (q (q (w 0x3e08f82bd0f1d 0xe9423883c30071 0x14600284110562 0x1cea037c005005d) (w 0x1ee002800f005e 0x162c3d5811d039d 0x18643e5814d02a2 0x13c48281a50322)) (q (w 0x1fe17786250b4a 0x1fc3c7856301b5 0x13640a888690d36 0x1fe17786250b16) (w 0x266089815b0cf1 0x2643c7856301f1 0x3403f87a10116 0x1e04007801d0ee2))))))) (q (q (q (q (q (q (w 0x119c046400d80f6 0x29c2d8407f8f62 0x1401d8743019e 0x24b408a86c8813b) (w 0x5540a98017028e 0x7ac1ff806b011e 0x2642b8869b0cf2 0x14a420280b70226)) (q (w 0x14291820306d6 0xe6425480ea8133 0x13432a80990f1e 0x1e84208809d0ee2) (w 0x1694427861100fe 0x14ac31286230c42 0x14a400687b108ce 0x1e041b5800f0e76))) (q (q (w 0xce4392400d80f6 0x14007873b001a 0xd9401288e4801b 0xf3c024810f0caa) (w 0x126c0b0878f0ac6 0xbbc11586190056 0xbc00e87710022 0x1cec1c083390e4a)) (q (w 0x46002800d001e 0x114028849b00f1 0x186419c87250156 0x443d884670a56) (w 0x3c39d8381005e 0x122012c005001a 0x12943c783cf00b2 0x17ec30e861b0f56)))) (q (q (q (w 0x162c05f86210c22 0x1b54311884f00c2 0x119c29586250b2e 0xe0419c8725005e) (w 0x1ec40128771000a 0x3c39d800d0022 0x44408f89c8801b 0xbc421400f801a)) (q (w 0xbc3974011800a 0x3400883cd000a 0x47c190400f801e 0x96145811a8023) (w 0x18fa015c2030a52 0x4c01880b9023a 0xf5c158803d0736 0xf52017c109000a))) (q (q (w 0x80c0ae898f07a6 0xaec0828072808b 0xf6c403404986d6 0x55409b402f805e) (w 0x14a028c3ff010e 0x29c00980310172 0xf5c158803d0736 0xc6002803b0e86)) (q (w 0xbc01883cd0ec5 0x14016402f801a 0xff411e80e08063 0x14a408d403b81ea) (w 0x6944f940538406 0x1fd4281821b0262 0x159412c83db110a 0x14ac31285a500a6))))) (q (q (q (q (w 0x18600284b108d6 0x424342800110cd 0xb84387811d0c92 0x191a000c07700c2) (w 0x133419c84f506aa 0x47410d814102be 0x22143fa85030026 0x15940b9825911e6)) (q (w 0x2039c0050962 0x1dc0308073023e 0x6006802f001e 0x6402a83150089) (w 0xf6c33a84c30e8e 0x169430c804f034a 0x44c3128623109e 0x14ac310861101a6))) (q (q (w 0x69a00cc2e108d6 0x21c0a180ad035a 0x141b5801300a2 0xee033803a808b) (w 0x28c0f881ef072e 0xaa40018161008a 0x18f442b8747057e 0x4741ed86750cae)) (q (w 0x640bc85230822 0x44c08f80530202 0x162c027836b016e 0x14ac311884f0c4a) (w 0x197a00cc00508d6 0xf6c08980050672 0x3400080191086 0x86a000c00f005e)))) (q (q (q (w 0x96444287f50a06 0x4c4015872f0da2 0x14ac31285a5034a 0x6600284b108d6) (w 0x6438c803103e9 0x41e680770f0a 0x14006800f005e 0xc6235808c8033)) (q (w 0x12420180c31201 0x148c1b582a9020a 0x2b401d81548093 0x28c05480d7002e) (w 0x14291836b0122 0x11416980128077 0x12400181610076 0x1a3c01887850822))) (q (q (w 0x19ac02680ff0c9e 0x1afc1e682590f16 0x34294802b07b6 0x16942cb858b009e) (w 0x1844311884f0c4a 0xbc235852b0c42 0x1400c8001001e 0x1401680108007)) (q (w 0x14100400f8d7e 0x4001800f079a 0x44c4524001801a 0x90c000800d007e) (w 0x1d2000c00d0002 0x9c3d94003800a 0xbea006c73b0002 0xf416784850102)))))) (q (q (q (q (q (w 0x1428f839d0562 0x41b387b2801f 0x282006c00d000a 0xf340ea40118152) (w 0x4e00683db1086 0x600086b30019 0x2006c5230865 0x6002801306ce)) (q (w 0x4e3b381950ec5 0x213200cc5110001 0x42013c0050286 0x47c3c64011800a) (w 0x1ce2017c0190057 0xbe00c802f00de 0xf3c03788e10e71 0x4ba017c019005e))) (q (q (w 0x322018c79f0952 0x9dc34c83f9117a 0x22c0ad403b84d2 0x17a41718014807b) (w 0x80c01240458732 0x22f40044025805e 0x1ac1aa8249125a 0x78c1ec815b1166)) (q (w 0x20f434c811d0ca6 0x54433b83cf0f1a 0x2401e879e8013 0x19dc01780250e72) (w 0xf3c01540098032 0x2482012c0190cee 0x130c2b881c31176 0x11a402785410096)))) (q (q (q (w 0x40028151022e 0xf3c3c6876f005e 0x1ce400487af003e 0xae00c8677004a) (w 0x12f407780f3110d 0x3445e8071024a 0x15c434c815b07b2 0x29c1b585410212)) (q (w 0xf3c3c680090002 0x19dc0128739022e 0x64015879f0822 0x1dfc0898009800a) (w 0x15bc07c400d8032 0x942df87ae804b 0xe6408887390076 0x1dbc22d8151084a))) (q (q (w 0x44004801f005e 0x1dfc006878d0732 0x1e341cc80310032 0x643bf836b001a) (w 0xdc16b83ee8013 0xd54031400d80ba 0x1a6408e865303c6 0x3446285d70e72)) (q (w 0x104423684c9004e 0x1dbc017895b0f3e 0x241ec83c70016 0x27a006c019003e) (w 0x45c2828299025a 0x1ce408e805f04d2 0x23141f287cd0ae2 0xeb4053804f0a82))))) (q (q (q (q (w 0x1a642348381080a 0x7c3b783470212 0x24000800d0f5e 0xa40028019005e) (w 0x374472400d8032 0x15bc087865306ca 0x1a640b081130f1a 0x44439c822b0bae)) (q (w 0x256c3cf800d0cee 0xbc00f876f0012 0x1e341e580050032 0x6400686770226) (w 0x80c0ae88b8804b 0xd1418b80948053 0x4e4180402b8956 0x5743de87b9017e))) (q (q (w 0x137417540318406 0x16742e8854312a6 0x3a401580310c56 0x2ec049809701ce) (w 0xae234804f05d2 0x4e417583450051 0x71c3de87b910ba 0x1b5443785910b26)) (q (w 0x13c17480bb0056 0x84019402988d2 0x5c40cd85010eb6 0x4944ac84bd034e) (w 0x194c0148131083a 0x9c3c482a9021e 0x10441c087a70a82 0xf2c1fa895b0f3e)))) (q (q (q (w 0x44c3c680ff0d32 0x19dc01287af0002 0x7c3b78009001a 0x860028019005e) (w 0x19c091818f0035 0x6f43ad820702c6 0xaec20b81a702e2 0xba43d3820302ba)) (q (w 0x1ee409c87bd0042 0xd0406e83450b22 0x1ce402780ff0d32 0x13432980bb0222) (w 0x168442e84690c22 0x44c3c683cb0b26 0x3433b80250f5e 0xbc00f876f0012))) (q (q (w 0x6a013c0050032 0x16406b401b8386 0x162c2cb8615017e 0x176c2e9884f103a) (w 0x11a402782e90176 0x150c30684de8053 0x15e42e682ab0956 0xae049809701d2)) (q (w 0x184409c89351139 0x16442c987b90f96 0xcfc260802b0daa 0xefc439800b00d6) (w 0x26c46482bf058a 0x11c05d820302ba 0xfd4234804f05d2 0xeba015c10f0ca6)))))))) (q (q (q (q (q (q (w 0x39403481390bd6 0x222018c093012e 0x4c40a084150036 0x66c03e401b800a) (w 0x6c2108125097a 0x16841df800b00d6 0xc436a8593004e 0xa40158341068a)) (q (w 0xf2c010810f0ca6 0x80c0ae85410826 0x256c3cf84110f4e 0x1e3434c846905d2) (w 0x1ebc02780ff0226 0x19dc0178001004a 0x243b780bb001a 0xe12005c019003e))) (q (q (w 0x9cc25684df0aa2 0x11c101815d040e 0x4e4234804f05d2 0x8b407e401b8176) (w 0x6c1a08065006a 0x194c03383cb07ea 0x168442e8611009a 0x16442c987bd0f72)) (q (w 0x28c05486d50eb6 0x44c3c6800b0122 0x1ebc23480ff0d32 0x19dc0178001004a) (w 0x243b780bb001a 0x60028019003e 0x64000802d0e45 0x643918041000a)))) (q (q (q (w 0xf02000c0050002 0x56a004c083026e 0x2e002808f02ca 0x444083866b0d1e) (w 0x41ce8011023e 0x5c03680d4801b 0x15c1e780151362 0x44007851f001a)) (q (w 0x2006c001073a 0x68200ac00500ea 0x2c342400d801a 0x544089883d0cc2) (w 0x138c397870f0e66 0xe7428f82710022 0x3400a8001000e 0x661b3872c802f))) (q (q (w 0x140068001002e 0x2c1b38684802f 0x195a005c005073a 0x241c3401b8226) (w 0xdac41e800b0036 0xe7400880070a3e 0x6e0a88001001e 0x248413b80090d1d)) (q (w 0x54400d878b0986 0xe74008851f06d6 0x4003800f124a 0x42400589f28013) (w 0x4400380090f0a 0x2482004c001073a 0x544261868504ee 0x11402d87370166))))) (q (q (q (q (w 0x4428f800906ce 0x1c0078925073a 0x5400b80050002 0xd9c3874009801a) (w 0x3400080090017 0x40068019000a 0xf3c0094009800a 0x3600e8001000e)) (q (w 0x1e142eb80230d25 0x1f34003800d12b6 0x9b40048001002a 0x256c0888666801b) (w 0x1c004800d0086 0x36000801d002a 0x3e009895b0f09 0x121401c83bf0169))) (q (q (w 0x1e2c00280010562 0x162c31d87c10eda 0x2ec4ad81510416 0xf3c33740118f9a) (w 0x1c00887850222 0x4613687cd0002 0x441d383a9001d 0x1c136800d0f9a)) (q (w 0x3600a80090002 0x36006811f0869 0x256c007c3670e65 0x136400e80cd002a) (w 0x460028001000e 0x256c0a8888f03c1 0x5400480bb0022 0x4003800f001a)))) (q (q (q (w 0x340058005001a 0x2004c0050002 0x600480050276 0xd9a004c0050275) (w 0x14226400b800a 0x3610787b2800b 0x4007c5111121 0x4e00080048023)) (q (w 0x203200ac0010765 0x1e3200bc0010026 0x5e0008017000a 0x21410540038006) (w 0xe441c680ad057e 0xf84484401982a2 0x54410580190b16 0x2438c401984da))) (q (q (w 0x56c4ca80ad0032 0x113c28f836b073a 0x1c00987850f06 0x1cbc0008003002e) (w 0x4c39781a90026 0x1cba001c0170016 0x143b940078016 0xa22001c0010006)) (q (w 0x43f140058002 0x1ce401f873a8027 0x460088003023e 0x5e08f86c30e75) (w 0xc00488c50009 0x5c00a80170022 0xc0a78012800b 0x140058001001e)))))) (q (q (w 0x1412f878e800b 0xc03c878d000e 0x143c18517000a 0x1e641e680038002) (w 0x19b2002c5110002 0x2c3988111079e 0x400180050f2e 0x32002c5130003)) (q (w 0xc0028405079a 0x10a2e 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H3 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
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
  intro h12 h16 h28 h44 h58 h59 h63 h64 h92 h106 h110
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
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
  have u80 := (R u16 Z777 16)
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
  have good : Claims4 f s2665516 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z1339 u122 122),(R Z2429 u127 127),Z3784⟩,⟨(R Z405 u80 80),Z1591,Z2685,Z3964⟩,⟨(R u16 Z780 16),(R u37 (R Z1888 u5 5) 37),(R u121 Z2938 121),Z4041⟩,⟨(R u85 Z1064 85),Z2170,Z3327,Z4131⟩⟩,⟨⟨(R u65 Z65 65),(R u92 Z1429 92),(R Z2592 u122 122),Z3862⟩,⟨(R u106 Z492 106),(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2746 85) 101),Z3983⟩,⟨(R u16 Z797 16),(R u101 Z1937 101),(R u121 Z3029 121),Z4061⟩,⟨(R u85 Z1109 85),Z2255,Z3512,Z4152⟩⟩,⟨⟨(R u65 Z129 65),Z1496,Z2643,Z3898⟩,⟨Z550,Z1770,Z2806,Z4002⟩,⟨Z927,Z2011,Z3158,Z4083⟩,⟨Z1180,(R u110 Z2358 110),Z3613,Z1180⟩⟩,⟨⟨Z287,Z1543,Z2661,Z3946⟩,⟨(R Z669 u69 69),Z1818,(R Z2881 u64 64),Z4021⟩,⟨Z983,Z2055,Z3303,Z4104⟩,⟨Z1227,Z2382,Z3668,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R (R Z1365 u25 25) u28 28) u59 59),(R u110 Z2464 110),Z3792⟩,⟨(R u65 Z443 65),(R Z1604 u127 127),Z2689,Z3968⟩,⟨(R u16 (R u12 Z784 12) 16),(R u101 Z1894 101),(R u121 Z2942 121),Z4046⟩,⟨(R u85 Z1069 85),(R (R Z2195 u44 44) u59 59),Z3337,Z4136⟩⟩,⟨⟨(R u65 Z69 65),(R u92 Z1438 92),(R (R Z2615 u49 49) u59 59),Z3868⟩,⟨(R u106 Z505 106),Z1712,Z2766,Z3987⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1969 37),Z3052,Z4066⟩,⟨Z1128,(R u106 Z2263 106),Z3519,Z4157⟩⟩,⟨⟨(R u12 Z156 12),Z1517,Z2647,Z3903⟩,⟨Z556,Z1797,Z2838,Z4007⟩,⟨Z936,Z2030,Z3193,Z4087⟩,⟨Z1200,(R u110 Z2365 110),Z3619,Z1200⟩⟩,⟨⟨Z334,Z1553,Z2666,Z3951⟩,⟨(R u16 Z683 16),(R Z1843 u44 44),Z2893,Z4026⟩,⟨(R Z1013 u28 28),Z2061,Z3307,Z4108⟩,⟨(R u121 Z1268 121),(R u63 Z2390 63),Z3716,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u92 Z1372 92),(R u121 Z2516 121),Z3829⟩,⟨Z459,(R (R Z1628 u28 28) u64 64),Z2693,Z3973⟩,⟨(R u16 (R u12 Z789 12) 16),(R u101 (R Z1904 u69 69) 101),(R u58 (R u57 Z2947 57) 58),Z4051⟩,⟨(R u21 Z1077 21),Z2219,Z3432,Z4141⟩⟩,⟨⟨(R u1 Z102 1),(R u92 (R Z1446 u76 76) 92),(R (R Z2620 u49 49) u59 59),Z3878⟩,⟨(R u12 Z516 12),(R u106 Z1752 106),Z2790,Z3992⟩,⟨Z883,(R u101 Z1986 101),(R u92 Z3096 92),Z4071⟩,⟨(R u85 Z1156 85),(R u110 (R u101 Z2304 101) 110),Z3546,Z4163⟩⟩,⟨⟨Z174,Z1532,Z2652,Z3913⟩,⟨(R Z562 u76 76),Z1801,(R Z2853 u127 127),Z4011⟩,⟨Z945,Z2045,(R u63 Z3231 63),Z4092⟩,⟨Z1216,(R u110 Z2369 110),Z3652,Z1216⟩⟩,⟨⟨Z346,(R u63 Z1563 63),Z2676,Z3955⟩,⟨(R u16 Z730 16),Z1851,Z2907,Z4031⟩,⟨(R u92 Z1020 92),(R u121 Z2102 121),(R Z3311 u127 127),Z4112⟩,⟨Z1282,(R u63 Z2401 63),Z3724,Z1282⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u92 Z1422 92),Z2586,Z3858⟩,⟨(R u12 Z471 12),(R Z1656 u80 80),(R u37 (R u21 Z2716 21) 37),Z3978⟩,⟨(R u16 Z793 16),(R u101 Z1932 101),(R u58 (R u57 Z2953 57) 58),Z4056⟩,⟨(R u85 Z1105 85),(R u106 Z2250 106),Z3488,Z4146⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1487 85),Z2636,Z3885⟩,⟨(R u12 Z521 12),Z1757,Z2797,Z3998⟩,⟨Z906,(R u101 Z1997 101),(R u121 Z3137 121),Z4076⟩,⟨(R u85 Z1167 85),(R u101 Z2316 101),Z3577,(R u85 Z1167 85)⟩⟩,⟨⟨Z186,Z1539,Z2656,Z3942⟩,⟨Z645,Z1811,Z2859,Z4017⟩,⟨Z972,Z2049,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4097⟩,⟨Z1223,(R u110 (R u106 Z2373 106) 110),Z3658,Z1223⟩⟩,⟨⟨(R Z401 u80 80),Z1580,Z2680,Z3959⟩,⟨(R Z773 u80 80),Z1867,Z2911,Z4036⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u110 (R u106 Z2154 106) 110),Z3317,Z4127⟩,⟨(R u92 Z1316 92),Z2415,Z3760,(R u92 Z1316 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1341,(R Z2432 u127 127),Z3787⟩,⟨(R u65 Z434 65),Z1596,Z2686,Z3965⟩,⟨(R u16 Z781 16),(R u101 Z1889 101),(R u121 Z2939 121),Z4042⟩,⟨(R u85 Z1065 85),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3328,Z4133⟩⟩,⟨⟨(R u65 Z66 65),(R u92 Z1431 92),(R Z2593 u122 122),Z3863⟩,⟨(R u106 Z495 106),(R u101 (R u65 Z1698 65) 101),Z2753,Z3984⟩,⟨Z830,(R u110 (R u101 Z1939 101) 110),(R u121 Z3039 121),Z4062⟩,⟨(R u85 Z1110 85),Z2257,Z3514,Z4154⟩⟩,⟨⟨(R u65 Z130 65),Z1500,Z2644,Z3899⟩,⟨Z551,Z1773,(R u63 Z2811 63),Z4003⟩,⟨Z929,Z2017,(R (R (R Z3182 u46 46) u61 61) u64 64),Z4084⟩,⟨Z1182,(R u110 Z2359 110),Z3614,Z1182⟩⟩,⟨⟨Z288,Z1544,Z2662,Z3947⟩,⟨Z671,(R Z1839 u44 44),(R Z2884 u64 64),Z4022⟩,⟨Z989,Z2056,Z3304,Z4105⟩,⟨Z1228,(R u63 Z2385 63),Z3670,Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1366 u28 28) u59 59),(R u110 Z2472 110),Z3826⟩,⟨(R u65 Z446 65),Z1606,Z2690,Z3969⟩,⟨(R u16 Z786 16),(R u101 Z1895 101),(R u121 Z2943 121),Z4047⟩,⟨(R u85 Z1073 85),(R (R Z2196 u41 41) u59 59),Z3339,Z4137⟩⟩,⟨⟨(R u65 Z70 65),(R u92 (R Z1441 u76 76) 92),(R (R Z2616 u49 49) u59 59),Z3873⟩,⟨(R Z506 u76 76),(R Z1737 u42 42),Z2767,Z3988⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1971 37),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z4067⟩,⟨(R u21 Z1131 21),Z2266,Z3521,Z4158⟩⟩,⟨⟨(R u12 Z158 12),Z1527,Z2648,Z3904⟩,⟨Z557,Z1798,Z2839,Z4008⟩,⟨Z941,Z2042,(R u110 Z3198 110),Z4088⟩,⟨Z1201,(R u110 (R u106 Z2366 106) 110),Z3620,Z1201⟩⟩,⟨⟨Z335,(R u63 Z1557 63),Z2667,Z3952⟩,⟨(R u110 Z715 110),(R Z1844 u44 44),Z2894,Z4027⟩,⟨(R Z1014 u28 28),(R u121 (R u106 Z2093 106) 121),Z3308,Z4109⟩,⟨(R u121 Z1271 121),(R u63 Z2392 63),Z3719,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u92 Z1375 92),Z2541,Z3830⟩,⟨(R u12 Z460 12),(R u92 Z1643 92),Z2696,Z3974⟩,⟨(R u16 (R u12 Z790 12) 16),(R u37 Z1906 37),(R u58 (R u57 Z2948 57) 58),Z4052⟩,⟨(R u21 Z1080 21),Z2220,Z3436,Z4143⟩⟩,⟨⟨(R u65 Z115 65),(R (R Z1470 u25 25) u61 61),Z2626,Z3880⟩,⟨(R u12 Z518 12),(R u106 Z1753 106),Z2791,Z3993⟩,⟨Z894,(R u101 Z1987 101),(R u92 Z3097 92),Z4072⟩,⟨(R u85 Z1158 85),(R u110 (R u101 Z2307 101) 110),Z3563,Z4165⟩⟩,⟨⟨Z177,Z1533,Z2653,Z3915⟩,⟨(R u16 (R u12 Z566 12) 16),Z1808,(R Z2854 u127 127),Z4012⟩,⟨Z962,Z2046,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z4093⟩,⟨Z1217,(R u110 Z2370 110),Z3653,Z1217⟩⟩,⟨⟨(R Z352 u69 69),(R u63 Z1566 63),Z2677,Z3956⟩,⟨Z762,Z1855,Z2908,Z4032⟩,⟨(R u92 Z1023 92),(R u121 Z2106 121),(R Z3313 u127 127),Z4124⟩,⟨Z1288,Z2409,Z3737,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u92 Z1424 92),(R Z2588 u122 122),Z3859⟩,⟨(R u12 Z473 12),Z1659,(R u101 (R u85 Z2736 85) 101),Z3979⟩,⟨(R u16 (R u12 Z794 12) 16),(R u110 (R u101 Z1933 101) 110),(R u58 (R u57 Z2955 57) 58),Z4057⟩,⟨(R u85 Z1106 85),(R u106 Z2251 106),Z3498,Z4149⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1488 85),Z2639,Z3886⟩,⟨(R u12 Z522 12),(R u106 Z1758 106),Z2798,Z3999⟩,⟨Z922,(R u101 Z1998 101),(R u121 Z3138 121),Z4077⟩,⟨(R u85 Z1168 85),(R u101 Z2317 101),Z3578,(R u85 Z1168 85)⟩⟩,⟨⟨(R Z188 u76 76),Z1540,Z2657,Z3943⟩,⟨Z647,Z1813,Z2865,Z4018⟩,⟨Z980,Z2052,(R u63 (R (R Z3237 u59 59) u61 61) 63),Z4098⟩,⟨Z1224,(R u110 (R u106 Z2374 106) 110),Z3660,Z1224⟩⟩,⟨⟨Z402,Z1582,Z2681,Z3961⟩,⟨(R Z774 u80 80),Z1868,(R u121 Z2935 121),Z4037⟩,⟨(R u85 Z1060 85),(R u110 (R u106 Z2156 106) 110),Z3318,Z4128⟩,⟨(R u92 Z1325 92),Z2417,Z3762,(R u92 Z1325 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z1363 u25 25) u28 28) u59 59),Z2435,Z3789⟩,⟨(R u65 Z437 65),(R Z1601 u127 127),Z2687,Z3966⟩,⟨(R u16 (R u12 Z782 12) 16),(R u101 Z1890 101),(R u121 Z2940 121),Z4043⟩,⟨(R u85 Z1066 85),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3333,Z4134⟩⟩,⟨⟨(R u65 Z67 65),(R u92 Z1433 92),Z2594,Z3864⟩,⟨(R u106 Z503 106),(R u101 (R u65 Z1703 65) 101),Z2764,Z3985⟩,⟨(R u21 (R u1 Z836 1) 21),(R u110 (R u101 Z1940 101) 110),(R u121 Z3040 121),Z4063⟩,⟨(R u85 Z1111 85),(R u106 Z2260 106),Z3515,Z4155⟩⟩,⟨⟨Z141,Z1513,Z2645,Z3901⟩,⟨Z554,Z1774,(R u63 Z2814 63),Z4004⟩,⟨Z930,Z2023,(R u110 Z3187 110),Z4085⟩,⟨Z1189,(R u110 (R u106 Z2361 106) 110),Z3616,Z1189⟩⟩,⟨⟨(R Z298 u69 69),Z1545,Z2664,Z3948⟩,⟨(R u16 Z672 16),Z1841,(R Z2885 u64 64),Z4024⟩,⟨(R Z1010 u28 28),Z2057,Z3305,Z4106⟩,⟨Z1230,(R u63 Z2388 63),Z3677,Z1230⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u92 Z1369 92),(R u110 Z2475 110),Z3827⟩,⟨(R u65 Z447 65),(R u16 Z1609 16),Z2691,Z3971⟩,⟨(R u16 Z787 16),(R u101 Z1896 101),(R u121 Z2944 121),Z4048⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2217,Z3341,Z4138⟩⟩,⟨⟨(R u65 Z71 65),(R u92 (R Z1444 u76 76) 92),(R (R Z2618 u49 49) u59 59),Z3874⟩,⟨Z512,(R u106 Z1749 106),Z2768,Z3990⟩,⟨(R u85 (R u65 Z873 65) 85),Z1983,(R u92 Z3085 92),Z4069⟩,⟨(R u21 Z1133 21),(R Z2274 u76 76),Z3524,Z4159⟩⟩,⟨⟨Z160,Z1529,Z2649,Z3905⟩,⟨Z558,Z1799,Z2842,Z4009⟩,⟨Z943,Z2043,(R u110 Z3204 110),Z4089⟩,⟨Z1203,(R u110 (R u106 Z2367 106) 110),Z3632,Z1203⟩⟩,⟨⟨Z336,(R u63 Z1560 63),Z2674,Z3953⟩,⟨(R u110 Z717 110),Z1845,Z2899,Z4029⟩,⟨(R Z1015 u28 28),(R u121 (R u106 Z2096 106) 121),Z3309,Z4110⟩,⟨(R u121 Z1277 121),(R u63 Z2394 63),Z3721,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1393,Z2580,Z3831⟩,⟨(R u12 Z462 12),(R u92 Z1645 92),Z2698,Z3976⟩,⟨(R u16 Z791 16),(R u37 Z1911 37),(R u58 (R u57 Z2950 57) 58),Z4053⟩,⟨(R u85 Z1103 85),Z2221,Z3437,Z4144⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1475 85),Z2627,Z3881⟩,⟨(R u12 Z519 12),Z1754,Z2792,Z3994⟩,⟨Z897,(R u101 Z1995 101),(R u92 Z3098 92),Z4074⟩,⟨(R u85 Z1159 85),(R u110 (R u101 Z2310 101) 110),Z3572,(R u85 Z1159 85)⟩⟩,⟨⟨Z180,Z1537,Z2654,Z3916⟩,⟨(R u16 (R u12 Z570 12) 16),Z1809,(R Z2856 u127 127),Z4013⟩,⟨Z969,Z2047,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z4095⟩,⟨Z1218,(R u110 Z2371 110),Z3654,Z1218⟩⟩,⟨⟨Z391,(R u63 Z1571 63),Z2678,Z3957⟩,⟨(R Z771 u80 80),Z1865,Z2909,Z4034⟩,⟨Z1027,(R u121 Z2109 121),(R Z3314 u127 127),Z4125⟩,⟨(R (R Z1309 u25 25) u28 28),Z2412,Z3756,(R (R Z1309 u25 25) u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u92 Z1425 92),(R Z2589 u122 122),Z3860⟩,⟨(R Z484 u42 42),(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2742 85) 101),Z3981⟩,⟨(R u16 (R u12 Z795 12) 16),(R u101 Z1934 101),(R u121 Z3027 121),Z4058⟩,⟨(R u85 Z1107 85),(R u106 Z2252 106),Z3508,Z4150⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1490 85),Z2641,Z3896⟩,⟨Z531,Z1761,Z2803,Z4000⟩,⟨Z924,(R u101 Z2000 101),(R u121 Z3150 121),Z4079⟩,⟨(R u85 Z1170 85),(R u101 Z2322 101),Z3579,(R u85 Z1170 85)⟩⟩,⟨⟨(R Z191 u76 76),Z1541,Z2659,Z3944⟩,⟨Z650,Z1814,Z2875,Z4019⟩,⟨Z981,Z2053,Z3301,Z4099⟩,⟨Z1225,(R u110 Z2375 110),Z3661,Z1225⟩⟩,⟨⟨(R Z403 u80 80),Z1584,Z2682,Z3962⟩,⟨(R Z775 u80 80),Z1869,(R u121 Z2936 121),Z4038⟩,⟨(R u85 Z1061 85),(R u110 (R u106 Z2161 106) 110),Z3321,Z4129⟩,⟨(R u92 Z1326 92),Z2421,Z3763,(R u92 Z1326 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3791⟩,⟨(R u65 Z440 65),(R Z1602 u127 127),Z2688,Z3967⟩,⟨(R u16 (R u12 Z783 12) 16),(R u101 Z1891 101),(R u121 Z2941 121),Z4045⟩,⟨(R u85 Z1068 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3335,Z4135⟩⟩,⟨⟨(R u65 Z68 65),(R u92 Z1435 92),Z2613,Z3866⟩,⟨(R u106 Z504 106),(R u101 (R u65 Z1704 65) 101),Z2765,Z3986⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1941 101),(R u121 Z3041 121),Z4065⟩,⟨(R u85 Z1112 85),(R u106 Z2261 106),Z3517,Z4156⟩⟩,⟨⟨(R u12 Z155 12),Z1516,Z2646,Z3902⟩,⟨Z555,Z1796,(R u63 Z2815 63),Z4006⟩,⟨Z932,Z2028,(R u110 Z3192 110),Z4086⟩,⟨Z1195,(R u110 (R u106 Z2362 106) 110),Z3617,Z1195⟩⟩,⟨⟨Z331,Z1550,Z2665,Z3949⟩,⟨(R u16 Z682 16),(R Z1842 u44 44),Z2887,Z4025⟩,⟨(R Z1011 u28 28),Z2058,Z3306,Z4107⟩,⟨(R u121 Z1265 121),Z2389,Z3680,(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u92 Z1370 92),(R Z2486 u80 80),Z3828⟩,⟨Z455,(R u16 Z1614 16),Z2692,Z3972⟩,⟨(R u16 (R u12 Z788 12) 16),(R u101 Z1898 101),(R (R u121 Z2945 121) u122 122),Z4050⟩,⟨Z1076,Z2218,Z3420,Z4139⟩⟩,⟨⟨Z87,(R u92 (R Z1445 u76 76) 92),(R Z2619 u59 59),Z3875⟩,⟨(R u12 Z515 12),Z1750,Z2769,Z3991⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1985 101),(R u92 Z3087 92),Z4070⟩,⟨(R u21 Z1142 21),(R (R (R Z2299 u41 41) u46 46) u61 61),Z3545,Z4162⟩⟩,⟨⟨(R u12 Z161 12),Z1530,Z2651,Z3909⟩,⟨(R Z559 u76 76),Z1800,Z2851,Z4010⟩,⟨Z944,Z2044,(R Z3206 u122 122),Z4090⟩,⟨Z1206,(R u110 (R u106 Z2368 106) 110),Z3641,Z1206⟩⟩,⟨⟨Z343,(R u63 Z1562 63),Z2675,Z3954⟩,⟨(R Z718 u80 80),Z1848,Z2906,Z4030⟩,⟨(R u92 Z1017 92),(R u121 (R u106 Z2100 106) 121),Z3310,Z4111⟩,⟨(R u121 Z1280 121),(R u63 Z2399 63),Z3722,(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u92 Z1421 92),Z2583,Z3832⟩,⟨(R u12 Z470 12),(R u92 Z1650 92),(R u37 (R u21 Z2710 21) 37),Z3977⟩,⟨(R u16 Z792 16),(R Z1931 u46 46),(R u58 (R u57 Z2951 57) 58),Z4055⟩,⟨(R u85 Z1104 85),Z2222,Z3439,Z4145⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1482 85),Z2630,Z3883⟩,⟨(R u12 Z520 12),(R u106 Z1755 106),Z2796,Z3997⟩,⟨Z898,(R u101 Z1996 101),(R Z3099 u122 122),Z4075⟩,⟨(R u85 Z1166 85),(R u110 (R u101 Z2311 101) 110),Z3575,(R u85 Z1166 85)⟩⟩,⟨⟨Z183,Z1538,Z2655,Z3940⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z1810,(R Z2858 u127 127),Z4014⟩,⟨Z971,Z2048,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z4096⟩,⟨Z1222,(R u110 (R u106 Z2372 106) 110),Z3656,Z1222⟩⟩,⟨⟨(R Z400 u80 80),(R u63 Z1572 63),Z2679,Z3958⟩,⟨(R Z772 u80 80),Z1866,Z2910,Z4035⟩,⟨(R u92 Z1029 92),(R u110 (R u106 Z2148 106) 110),(R Z3315 u127 127),Z4126⟩,⟨(R u92 Z1315 92),Z2413,Z3758,(R u92 Z1315 92)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u92 Z1427 92),(R Z2591 u122 122),Z3861⟩,⟨Z491,(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2745 85) 101),Z3982⟩,⟨(R u16 (R u12 Z796 12) 16),(R u110 (R u101 Z1936 101) 110),(R u121 Z3028 121),Z4060⟩,⟨(R u85 Z1108 85),Z2254,Z3510,Z4151⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1493 85),Z2642,Z3897⟩,⟨Z532,Z1765,Z2804,Z4001⟩,⟨Z925,Z2009,(R Z3155 u127 127),Z4080⟩,⟨(R u85 Z1171 85),(R u110 (R u106 Z2356 106) 110),Z3591,(R u85 Z1171 85)⟩⟩,⟨⟨Z284,Z1542,Z2660,Z3945⟩,⟨(R Z668 u69 69),Z1817,(R Z2880 u64 64),Z4020⟩,⟨Z982,Z2054,Z3302,Z4100⟩,⟨Z1226,(R u110 Z2379 110),Z3665,Z1226⟩⟩,⟨⟨(R Z404 u80 80),Z1587,Z2684,Z3963⟩,⟨(R u16 (R u12 Z778 12) 16),Z1870,(R u121 Z2937 121),Z4040⟩,⟨(R u85 Z1062 85),(R (R u106 Z2167 106) u122 122),Z3322,Z4130⟩,⟨(R u92 Z1328 92),Z2426,Z3764,(R u92 Z1328 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
