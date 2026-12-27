import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2720568 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 1884388) (lf 548869) (lf 548869)) (lf 12819226767) (lf 6107603027) (lf 8389615675)) (node (lf 13892706439) (lf 135802102669479) (lf 68725987057749) (lf 3178765)) (node (lf 1476558856) (lf 106115691372719) (lf 9445746397716005191888) (lf 1376291)) (node (lf 127005338443943) (lf 663621) (lf 132507191877809) (lf 117659958689846))) (node (node (node (lf 2483101701) (lf 17047576702) (lf 2483101701) (lf 2483101701)) (lf 132503030833297) (lf 117112149942421) (lf 4612235521360850026556)) (node (lf 10403111059) (lf 4228358203) (lf 1135030266232520916) (lf 3260715)) (node (lf 414364153214615564) (lf 35738289143856) (lf 9003074083391570215076) (lf 15033172003)) (node (lf 828759099802173576) (lf 1794243) (lf 811059) (lf 12885778496))) (node (node (lf 2617319431) (lf 12282388627) (lf 531476438915268630) (lf 572024230268092478)) (node (lf 3556941829) (lf 4362575925) (lf 15101321435) (lf 3211615)) (node (lf 6509830161) (lf 1597507) (lf 1958123) (lf 12215189558)) (node (lf 1053944579064430754) (lf 15906611405) (lf 1859763) (lf 1925187))) (node (node (lf 73733) (lf 6936804533563976614036) (lf 14967087323) (lf 141304224686305)) (node (lf 47832446984211) (lf 864795044787683500) (lf 53332690051105) (lf 3277179)) (node (lf 1351717) (lf 1026932878448541828) (lf 9298226494919463764140) (lf 12080144436)) (node (lf 15906349229) (lf 8781650092566125265038) (lf 2023543) (lf 139652204838996)))) (node (node (node (node (lf 1204357) (lf 16913301628) (lf 1204357) (lf 1204357)) (lf 35737416605713) (lf 14430150867) (lf 17114833147)) (node (lf 44533509398541) (lf 9076653869361651925142) (lf 8389402717) (lf 3277083)) (node (lf 1270064576834265106) (lf 140200686117039) (lf 9445746397715736690848) (lf 12214255651)) (node (lf 100617059360903) (lf 630851) (lf 1085498367919390896) (lf 12214689846))) (node (node (lf 4630814725) (lf 132504104607889) (lf 121510330671253) (lf 141304224522429)) (node (lf 14161240211) (lf 12685107355) (lf 53332690034775) (lf 3211569)) (node (lf 12819112091) (lf 106115691421881) (lf 1108016365720846534) (lf 1884195)) (node (lf 876591) (lf 6241787981) (lf 2056437) (lf 139650862661696))) (node (node (lf 4765048839) (lf 33538661834773) (lf 8191327264458147414166) (lf 9445881521099734106334)) (node (lf 5704687637) (lf 8389140541) (lf 140202833862863) (lf 3228003)) (node (lf 15101075617) (lf 811075) (lf 1639370194860736556) (lf 14228455508)) (node (lf 3288702989) (lf 6376005711) (lf 1024117) (lf 16912449603))) (node (node (lf 79174032212100) (lf 9002857884217955877012) (lf 14967070931) (lf 1157564759124213952)) (node (lf 14429642899) (lf 69823350956091) (lf 53332488618016) (lf 100065222246416)) (node (lf 99517145063557) (lf 5839052807) (lf 132507192058063) (lf 123157382692916)) (node (lf 3288719399) (lf 6510223377) (lf 8523800663) (lf 14362173526)))) (node (node (node (node (lf 1335431) (lf 1966310) (lf 1335431) (lf 1335431)) (lf 132503030849705) (lf 14430134419) (lf 17114816699)) (node (lf 7674638256168252850312) (lf 106115288719541) (lf 8389369933) (lf 3162407)) (node (lf 119859250946194) (lf 17114325179) (lf 8634112179769926238370) (lf 548899)) (node (lf 6715398561535624495238) (lf 876635) (lf 1007733) (lf 139650191573046))) (node (node (lf 13221568645) (lf 3959857203) (lf 9002984002601856041108) (lf 9445872513900345000124)) (node (lf 3556941843) (lf 12550824091) (lf 69825498701903) (lf 3277119)) (node (lf 999903581619536014) (lf 106115557171361) (lf 1108016365720617126) (lf 1925283)) (node (lf 1417379) (lf 7315628109) (lf 2056439) (lf 14362894422))) (node (node (lf 11208351879) (lf 522446697188851732) (lf 9076798001593970114710) (lf 9445881518900173848766)) (node (lf 98966046916740) (lf 95509714830349899919687724) (lf 14967070935) (lf 3309933)) (node (lf 303139) (lf 1859779) (lf 139104396091597) (lf 1884328)) (node (lf 4094009357) (lf 7449862223) (lf 8389566517) (lf 117661971955796))) (node (node (lf 95117487743109) (lf 279253416822489110) (lf 16846119067) (lf 3187075)) (node (lf 14429905047) (lf 69823216705591) (lf 123709890961617) (lf 117657408552976)) (node (lf 125906229436549) (lf 127008023044231) (lf 132507191861423) (lf 15772057652)) (node (lf 7449468967) (lf 132506252353741) (lf 17114783959) (lf 139652339056726)))) (node (node (node (node (lf 873787397950718084) (lf 1966315) (lf 873787397950718084) (lf 873787397950718084)) (lf 97318390276241) (lf 522468140014780484) (lf 563017031416119388)) (node (lf 10134659219) (lf 105565532897460) (lf 123709890928845) (lf 3326247)) (node (lf 6241624097) (lf 17114325167) (lf 1099008066820260036) (lf 14227767331)) (node (lf 6789194545579406164104) (lf 1925325) (lf 974931) (lf 117660629778496))) (node (node (lf 13221798021) (lf 12282405043) (lf 531476438915366982) (lf 2089087)) (node (lf 46732801122323) (lf 4362575931) (lf 12913288357932669026382) (lf 3244363)) (node (lf 532513) (lf 9445602264933595545760) (lf 909419) (lf 16912769148)) (node (lf 1532079) (lf 15906513101) (lf 2056419) (lf 1867971))) (node (node (lf 13356032135) (lf 103916265447573) (lf 15034163412) (lf 141304359002305)) (node (lf 5838659603) (lf 106115557138605) (lf 17114587351) (lf 3342703)) (node (lf 1351843) (lf 125908377247941) (lf 139104127590573) (lf 16912810108)) (node (lf 15906250925) (lf 14966972615) (lf 16980549813) (lf 14227955796))) (node (node (lf 113809185431687) (lf 531458844581478422) (lf 68725987057755) (lf 3260675)) (node (lf 1543675913) (lf 11732696719070832541742) (lf 141302345474209) (lf 15771762704)) (node (lf 1368103) (lf 581701) (lf 9372026984762365821102) (lf 105565330604086)) (node (lf 16040468655) (lf 1080987069898670284) (lf 16577650871) (lf 15772418144))))) (node (node (node (node (node (lf 155655) (lf 1867883) (lf 155655) (lf 155655)) (lf 16040583343) (lf 5704933395) (lf 8523833435)) (node (lf 927837190414786694) (lf 105015642742935) (lf 6510321749) (lf 3244301)) (node (lf 2147663880) (lf 12953575607) (lf 8302034753247350751392) (lf 1376419)) (node (lf 100616656707719) (lf 5436383241) (lf 132507057660081) (lf 123157516910646))) (node (node (node (lf 4630585349) (lf 16913399932) (lf 4630585349) (lf 4630585349)) (lf 106114751733905) (lf 121510599237829) (lf 563013732344234044)) (node (lf 12013723795) (lf 4094124083) (lf 1135030266232520908) (lf 3309867)) (node (lf 414364153214566412) (lf 35738289143840) (lf 1099008066820014244) (lf 15033720928)) (node (lf 828759099802157192) (lf 1053962173398220994) (lf 679987) (lf 15772155968))) (node (node (lf 4764803079) (lf 12550824083) (lf 119311441649815) (lf 572022031244836926)) (node (lf 5704425477) (lf 68723839311925) (lf 123710025162959) (lf 3318163)) (node (lf 6510092321) (lf 565315) (lf 1925347) (lf 12886278208)) (node (lf 1417261) (lf 15906480269) (lf 1728691) (lf 1597547))) (node (node (lf 139273) (lf 9002857885867424759972) (lf 14832853203) (lf 141304224686273)) (node (lf 47832446984199) (lf 1135012671898730668) (lf 53332622934096) (lf 10939924496)) (node (lf 1315075282931302404) (lf 1026937276495052932) (lf 1957999) (lf 13087703092)) (node (lf 15906218125) (lf 1712209) (lf 1040503) (lf 123159664394326)))) (node (node (node (node (lf 1335429) (lf 17047519358) (lf 1335429) (lf 1335429)) (lf 1369121227842879504) (lf 14698586323) (lf 16980599003)) (node (lf 6493974569610265067656) (lf 9076626847213796245654) (lf 68725718556749) (lf 3178789)) (node (lf 12550627475) (lf 17114341567) (lf 9445746396616225063072) (lf 12215148598)) (node (lf 127005875364007) (lf 647235) (lf 9445818464107209818288) (lf 15772074038))) (node (node (lf 9463472261) (lf 8855234388183685070992) (lf 9003002018649834406084) (lf 139104127525053)) (node (lf 7748434236364146507923) (lf 16845873339) (lf 69825498701915) (lf 3277117)) (node (lf 12819112087) (lf 106115691421857) (lf 1108016365720846502) (lf 1884323)) (node (lf 876603) (lf 7315529805) (lf 2007267) (lf 14227767363))) (node (node (lf 10134560903) (lf 270245118056103956) (lf 9076798002144061571222) (lf 9445881521099734106302)) (node (lf 46732801122309) (lf 4094074925) (lf 15101321423) (lf 3309923)) (node (lf 123708011454609) (lf 1614019) (lf 139104396091621) (lf 14362673238)) (node (lf 7315267629) (lf 7449747535) (lf 958549) (lf 16913031292))) (node (node (lf 92368641532038) (lf 9002857885867424645268) (lf 16846151899) (lf 1157564758318907584)) (node (lf 118209782145171) (lf 35738356211759) (lf 123710025212121) (lf 9664225296)) (node (lf 125906229469349) (lf 127008023109831) (lf 132507192058031) (lf 15302295604)) (node (lf 4228259887) (lf 132506252353743) (lf 8523800631) (lf 15772336214)))) (node (node (node (node (lf 1597575) (lf 16913318012) (lf 1597575) (lf 1597575)) (lf 106114751783057) (lf 8043744303020015894674) (lf 16846119099)) (node (lf 7674638256168252833928) (lf 101717107974313) (lf 123709890978005) (lf 3211559)) (node (lf 4093911067) (lf 12819292335) (lf 130307497681093) (lf 1597475)) (node (lf 8486322024707295297670) (lf 12175328519692063703106) (lf 958547) (lf 12885450816))) (node (node (lf 13221601413) (lf 3557187603) (lf 9003002017000365523092) (lf 9445872513899808129212)) (node (lf 5704425491) (lf 16845856923) (lf 69825364451415) (lf 3326271)) (node (lf 999903581216882830) (lf 141300197695665) (lf 9076870067985174806694) (lf 1966115)) (node (lf 1532077) (lf 7315496973) (lf 2023651) (lf 15033172035))) (node (node (lf 13355835527) (lf 522450545680875540) (lf 123709622509781) (lf 9408965512754617893054)) (node (lf 116558232961156) (lf 106115557187765) (lf 17114587355) (lf 3342701)) (node (lf 319523) (lf 1613893) (lf 139104396091565) (lf 1376363)) (node (lf 7315365933) (lf 14027448519) (lf 7852433461) (lf 123159530176596))) (node (node (lf 112161729937549) (lf 531458844581576742) (lf 9224371956933029675162) (lf 3195139)) (node (lf 118209782145159) (lf 69823216672815) (lf 141302345474265) (lf 123154966773776)) (node (lf 6641602578041397330052) (lf 963883583311200390) (lf 140203773452495) (lf 16107601972)) (node (lf 7449600047) (lf 123709085556881) (lf 17114783927) (lf 15302656096)))) (node (node (node (node (lf 1089541) (lf 16912449643) (lf 1089541) (lf 1089541)) (lf 132503030833321) (lf 522468140014780436) (lf 563017031416119356)) (node (lf 10403094675) (lf 101717040857256) (lf 139103322218709) (lf 3162411)) (node (lf 270233571573268492) (lf 9371810785588751548590) (lf 1099008066820260004) (lf 14228414548)) (node (lf 828759099802173604) (lf 1695939) (lf 974899) (lf 123158187999296))) (node (node (lf 7231862348606289805445) (lf 12550840499) (lf 423386199232135190) (lf 572024230805094494)) (node (lf 172037) (lf 68723839311931) (lf 12913288357382577635406) (lf 3260747)) (node (lf 794657) (lf 9445602264933595480224) (lf 876643) (lf 17046683683)) (node (lf 1925295) (lf 14832738501) (lf 2056403) (lf 1884227))) (node (node (lf 1122313) (lf 101716973625493) (lf 6376104027) (lf 141304358904033)) (node (lf 3691175943) (lf 139101174472885) (lf 17114587343) (lf 3252619)) (node (lf 1368227) (lf 125907840311429) (lf 130307497500845) (lf 17047027838)) (node (lf 12684992677) (lf 16040714439) (lf 16443547861) (lf 15772319828))) (node (node (lf 11745239183) (lf 101717107957927) (lf 6510321755) (lf 3293443)) (node (lf 2214764553) (lf 106115691405495) (lf 141302345441489) (lf 16107307024)) (node (lf 1324083581831888902) (lf 4765294601) (lf 141303419363565) (lf 12214362166)) (node (lf 12819226791) (lf 1080978823360118928) (lf 2056315) (lf 16107962464))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1925348) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8781505959783715618958) (lf 6107619411) (lf 8523833403)) (node (lf 26939175837705) (lf 7010591510958326464662) (lf 68725987057741) (lf 3293453)) (node (lf 2147647496) (lf 140200686117047) (lf 9445746397716005191840) (lf 12080021539)) (node (lf 127005875314855) (lf 565257) (lf 1153054011731837136) (lf 15302311990))) (node (node (node (lf 2483200005) (lf 17047617662) (lf 2483200005) (lf 2483200005)) (lf 132504104607913) (lf 121510599237781) (lf 139105067180221)) (node (lf 14161207443) (lf 4228341787) (lf 1135030266232471756) (lf 3326251)) (node (lf 10805797015) (lf 35738289045536) (lf 131407143526599) (lf 1867811)) (node (lf 483373) (lf 1679437) (lf 4501537042519412064306) (lf 16107700288))) (node (node (lf 2617434119) (lf 6863008549520194945170) (lf 122609976533143) (lf 141304358756543)) (node (lf 5704687637) (lf 4362575917) (lf 140202833862871) (lf 3342687)) (node (lf 12953329809) (lf 581699) (lf 2056427) (lf 1376323)) (node (lf 3288703013) (lf 1695823) (lf 9224480056518695862450) (lf 1966147))) (node (node (lf 92918464454791) (lf 9002857885867424759956) (lf 16846135515) (lf 141304224555201)) (node (lf 10256777044238822162438) (lf 1564735) (lf 53332622934048) (lf 11275468816)) (node (lf 99517413531813) (lf 1630279) (lf 1648378493627121710) (lf 116560312827956)) (node (lf 8707709976289488437388) (lf 6510223439) (lf 974935) (lf 15302574166)))) (node (node (node (node (lf 1597573) (lf 1884267) (lf 1597573) (lf 1597573)) (lf 106114751783081) (lf 14295916691) (lf 16980598971)) (node (lf 7674638247921714299016) (lf 9076653869361651826838) (lf 6241820749) (lf 3227941)) (node (lf 14698111123) (lf 12819325111) (lf 1594332548849745954) (lf 12885426211)) (node (lf 127005338427527) (lf 876623) (lf 1153054011731607728) (lf 16107618358))) (node (node (lf 10000343173) (lf 1466419) (lf 8117540287063797563540) (lf 9445872513900345131228)) (node (lf 1220629) (lf 12819325083) (lf 53332690001999) (lf 3211583)) (node (lf 999887088542466190) (lf 106115691323553) (lf 1071983720075411622) (lf 1925155)) (node (lf 10994736881380318609442) (lf 6241755205) (lf 2007251) (lf 14228676692))) (node (node (lf 11208302727) (lf 522450545680990244) (lf 9076770979996205891734) (lf 9445881521099733975230)) (node (lf 117110136283283) (lf 68723570810925) (lf 17114603743) (lf 3342691)) (node (lf 123158188531856) (lf 1630403) (lf 132507057823949) (lf 15033761888)) (node (lf 4094009381) (lf 6375989319) (lf 958517) (lf 17046683715))) (node (node (lf 92368641532036) (lf 1499191) (lf 14967070875) (lf 1157563658807279808)) (node (lf 12282159239) (lf 69823350956087) (lf 123710025212065) (lf 13087408144)) (node (lf 125905424130181) (lf 118211393151111) (lf 140203907735759) (lf 15436513332)) (node (lf 7449485359) (lf 123709085573265) (lf 7986667575) (lf 16107880534)))) (node (node (node (node (lf 1335443) (lf 17047535742) (lf 1335443) (lf 1335443)) (lf 132504104607919) (lf 1744981) (lf 2072701)) (node (lf 3422740499) (lf 106115288719529) (lf 139103322218715) (lf 3227943)) (node (lf 4093911061) (lf 140200551833775) (lf 125909316706469) (lf 1335363)) (node (lf 101716705222823) (lf 1695949) (lf 958515) (lf 13087801408))) (node (node (lf 11074183301) (lf 3959873587) (lf 9003002018649834291348) (lf 9335178535360133824700)) (node (lf 3556941843) (lf 9224227824150620029082) (lf 69825364418639) (lf 3350935)) (node (lf 1318945) (lf 7121298999747529801888) (lf 1925227) (lf 1966243)) (node (lf 1925293) (lf 14027432133) (lf 2023635) (lf 15033983072))) (node (node (lf 11208417415) (lf 103915996995749) (lf 14564376788) (lf 141304359002353)) (node (lf 1237015) (lf 139101174472891) (lf 140202699579599) (lf 3211631)) (node (lf 417827) (lf 5704884293) (lf 132507057627309) (lf 1925288)) (node (lf 11879686309) (lf 14966989007) (lf 16980549861) (lf 15302557780))) (node (node (lf 112161729912964) (lf 531458844581576726) (lf 1810525) (lf 3227907)) (node (lf 963870385950048390) (lf 11732417495893935570990) (lf 123709890961569) (lf 15302000656)) (node (lf 8412490009117514285188) (lf 1035941177349128326) (lf 140203773452463) (lf 138550545711156)) (node (lf 11879702695) (lf 132505178579089) (lf 16577781975) (lf 15436873824)))) (node (node (node (node (lf 872488965) (lf 16913358972) (lf 872488965) (lf 872488965)) (lf 106114751766673) (lf 522464291522641940) (lf 563017031415988284)) (node (lf 12013707411) (lf 105565532897448) (lf 139103322218701) (lf 3195179)) (node (lf 414348759649124364) (lf 1581121) (lf 1062975421309026468) (lf 14362001443)) (node (lf 792726454291169416) (lf 1794255) (lf 1007699) (lf 15302393920))) (node (node (lf 1105927) (lf 12148170899) (lf 531476438915366934) (lf 572024230805094462)) (node (lf 434197) (lf 68723570860085) (lf 123710025195735) (lf 3293515)) (node (lf 6510092321) (lf 9445602264933327044768) (lf 1007723) (lf 17046986878)) (node (lf 1532067) (lf 15906480325) (lf 2056371) (lf 1884355))) (node (node (lf 73735) (lf 103915996881045) (lf 6376087635) (lf 141304358904001)) (node (lf 5838659591) (lf 139101174472877) (lf 1843297) (lf 3187075)) (node (lf 1466531) (lf 125908377182341) (lf 8855504637150434525356) (lf 100067638165556)) (node (lf 15906218149) (lf 13893165199) (lf 16443547829) (lf 16107864148))) (node (node (lf 13892722831) (lf 105015777091751) (lf 68725718605909) (lf 3326211)) (node (lf 17593662603272) (lf 12953575611) (lf 141302345441441) (lf 138548129792016)) (node (lf 100617059377319) (lf 5436399625) (lf 132507192107217) (lf 13087719478)) (node (lf 11745419407) (lf 1728595) (lf 8523849851) (lf 138553498501216))))) (node (node (node (node (node (lf 1106053) (lf 1966308) (lf 1106053) (lf 1106053)) (lf 1450033) (lf 5839151123) (lf 114248139091603012690067514)) (node (lf 44531361882121) (lf 9076653869361651925158) (lf 6510321741) (lf 3277079)) (node (lf 1269787) (lf 12953575599) (lf 9445746397716005126304) (lf 12080930868)) (node (lf 127004935774343) (lf 43985163288584) (lf 1153054011731837104) (lf 15436529718))) (node (node (node (lf 4630683653) (lf 139654889193596) (lf 4630683653) (lf 4630683653)) (lf 132503030800529) (lf 119311307415701) (lf 141304224653501)) (node (lf 12013756563) (lf 12819341499) (lf 1826911) (lf 3178801)) (node (lf 10805797007) (lf 35738154827808) (lf 131407143297191) (lf 1867939)) (node (lf 483375) (lf 5436448837) (lf 2023669) (lf 138551351017536))) (node (node (lf 4764917767) (lf 1482805) (lf 9076798002144061571270) (lf 140204578824383)) (node (lf 5704425477) (lf 68723839311917) (lf 15101321431) (lf 3195235)) (node (lf 15100813457) (lf 680003) (lf 1941613) (lf 1597608)) (node (lf 4094042157) (lf 5436465223) (lf 2007157) (lf 1966275))) (node (node (lf 92918464454789) (lf 9002839869819446395028) (lf 14832853147) (lf 141303419248833)) (node (lf 12282159251) (lf 35738356244535) (lf 53332622835744) (lf 98965710602256)) (node (lf 125905692598437) (lf 5839118407) (lf 140203907735783) (lf 117659824472116)) (node (lf 1433647) (lf 6510223437) (lf 974903) (lf 15436791894)))) (node (node (node (node (lf 1204359) (lf 1925350) (lf 1204359) (lf 1204359)) (lf 97318524493969) (lf 14698602707) (lf 17114816731)) (node (lf 7674638256168252850316) (lf 9076653868811560468630) (lf 8389369941) (lf 3309861)) (node (lf 14698373275) (lf 140200551866551) (lf 15504023779) (lf 12886237248)) (node (lf 127005875298439) (lf 745539) (lf 1153054011597390000) (lf 138550679928886))) (node (node (lf 11074084997) (lf 3691421747) (lf 9003002018649834406036) (lf 9445872513900345131196)) (node (lf 172051) (lf 16845889723) (lf 69825498701911) (lf 3244351)) (node (lf 999903581619568790) (lf 141300197744817) (lf 1108012517094375590) (lf 1335403)) (node (lf 1433773) (lf 7315497029) (lf 2007219) (lf 14362001475))) (node (node (lf 13355786375) (lf 522450545680990228) (lf 9076798002144061472918) (lf 9445881521099197104318)) (node (lf 117110136283269) (lf 8389107765) (lf 140202699612375) (lf 3178861)) (node (lf 1335331) (lf 1728707) (lf 132507057823917) (lf 1867944)) (node (lf 7315234853) (lf 7449731143) (lf 8389566549) (lf 17047249022))) (node (node (lf 9887797121270329483268) (lf 34638307680279) (lf 14698569883) (lf 3162371)) (node (lf 14429642887) (lf 69823350956079) (lf 141302345490641) (lf 116557896908816)) (node (lf 125906229502117) (lf 127007486173319) (lf 140203907735727) (lf 12080472116)) (node (lf 4228243495) (lf 132505178595473) (lf 17114783975) (lf 138552827412566)))) (node (node (node (node (lf 1597587) (lf 1966187) (lf 1597587) (lf 1597587)) (lf 106114751766697) (lf 51132995510293) (lf 68726792364093)) (node (lf 3025491222364862709779) (lf 106115288703145) (lf 139103053766869) (lf 3309863)) (node (lf 6241394709) (lf 17114325175) (lf 130307497435301) (lf 1597603)) (node (lf 101716168319113) (lf 1794253) (lf 1007735) (lf 116561118134336))) (node (node (lf 13221666949) (lf 3691405331) (lf 1761367) (lf 9445872510601273245884)) (node (lf 5704425491) (lf 1548349) (lf 12913153249393756520526) (lf 3195211)) (node (lf 270353) (lf 9445602264933595545776) (lf 893035) (lf 16912449571)) (node (lf 1433763) (lf 14832771277) (lf 2023603) (lf 1867843))) (node (node (lf 13355901063) (lf 103916265447589) (lf 15034163414) (lf 141304359002337)) (node (lf 3691175955) (lf 139100906021045) (lf 14967038159) (lf 3285391)) (node (lf 811043) (lf 5704818693) (lf 139104127590605) (lf 1966248)) (node (lf 12685025453) (lf 16040730831) (lf 16980549845) (lf 15436775508))) (node (node (lf 9731956871) (lf 531454995955236886) (lf 53332555817045) (lf 3252619)) (node (lf 2214780949) (lf 11732696719620923932718) (lf 123709890896033) (lf 15436218384)) (node (lf 8412526040113556504708) (lf 1035945575395639430) (lf 131407143362735) (lf 139650057355316)) (node (lf 12819243183) (lf 132506252353681) (lf 16577781943) (lf 15033262176)))) (node (node (node (node (lf 1409359877) (lf 17046683755) (lf 1409359877) (lf 1409359877)) (lf 132504104607917) (lf 522468140014665748) (lf 563017030879117372)) (node (lf 14161191059) (lf 105565532881064) (lf 139103053717709) (lf 3244331)) (node (lf 414364153214615572) (lf 35738356260897) (lf 1099004218327990436) (lf 14362632278)) (node (lf 828755251310133384) (lf 1925327) (lf 1007667) (lf 15436611648))) (node (node (lf 1543577607) (lf 12550856883) (lf 531472590289027094) (lf 572024230804963390)) (node (lf 696341) (lf 35738221977645) (lf 140202833862875) (lf 3342667)) (node (lf 4362346513) (lf 9445602263833815416992) (lf 1941739) (lf 12080971828)) (node (lf 1925307) (lf 13758931085) (lf 1859795) (lf 876611))) (node (node (lf 1140924421) (lf 134702322458773) (lf 4501428942933745877018) (lf 141304358772929)) (node (lf 5838921751) (lf 139100905971885) (lf 53332690051153) (lf 3219847)) (node (lf 1859747) (lf 954875284410613892) (lf 9298240007368015970476) (lf 105565196386356)) (node (lf 12684992653) (lf 16040845519) (lf 16443416757) (lf 138552693194836))) (node (node (lf 11745222791) (lf 101717107859607) (lf 53332555767885) (lf 3350935)) (node (lf 2147663892) (lf 140200686117051) (lf 141302345375905) (lf 139647641436176)) (node (lf 96218610196615) (lf 581641) (lf 132507192107185) (lf 116560447045686)) (node (lf 16040452263) (lf 5839167571) (lf 8389615707) (lf 139653010145376))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa32303c53d0c0d 0x3fa142c2850b6e 0x16bc135428d818a 0x8e4144426184c2) (w 0x20ae2fe863e9053 0x1062416c3ff0879 0x702417c6190b3a 0x18fa17fc2ff0612)) (q (w 0x10ea418c5990b3a 0x18ca21dc4410b32 0x93a220c6370b52 0x8bc2e98599818a) (w 0x17c426a84468c67 0x14742d585228c6f 0x16dc2e0852a8a3b 0x20ce06f80fe8a47))) (q (q (w 0x9a40b581650ab9 0x20d62e18421077a 0xe8c03a80790119 0x16d42dd864880f3) (w 0x152c01b8360811b 0x182c316842b085e 0x9d241bc40b0bae 0x13041d148398b3e)) (q (w 0x168c21e483b8996 0x16b4216483d8b36 0x1824316442d886a 0xffc20d44358bae) (w 0x21062f8844a907f 0x113a421c5fd0c39 0x93a224c4490b6a 0x2116160844f817a)))) (q (q (q (w 0x64a423c5a30b26 0x1daa424c1fb04fa 0x212e3b987750a96 0x1f743ef854b0fa9) (w 0x1ff40a487a6909b 0xbf418381c0909f 0x182432c863085fb 0x1d3c2a5843490a3)) (q (w 0x1d243ab875b0eb2 0x215636f86b690a7 0x214242bc6090c61 0x70242cc2db0bb2) (w 0x1b7c34e485b8632 0x102426c884090bb 0x217e3b387650eee 0x1462430c30b0c99))) (q (q (w 0x17f431d48638a96 0x219e117825090cb 0x107a434c59d0c75 0x21ae241841f8b96) (w 0x18ba436c5fd0c79 0x20140e0486f8c12 0x564438c16502d6 0x21d6176863e90e7)) (q (w 0x18f243bc65710ad 0x85c0e048798bc6 0x21f62e6886690f7 0xcfa43fc021003e) (w 0x18ec17c4881844a 0x92a441c59f0462 0x1102125c2530b2a 0x16f431742538a96))))) (q (q (q (q (w 0x175c3b248858b5e 0x7408d48878bb2 0x22262f1863e803b 0xe4c35186c30d79) (w 0x15bc0e0488b835a 0x223616a82dd0a82 0x992447c1830515 0xcda448c0cd047a)) (q (w 0xb941444893844a 0x225e16d8630912b 0xadc31848998bb2 0x46e08e811b08ea) (w 0x1a960d6867f0d49 0x10e244dc5f30511 0xffc20e489d9062 0x228630681c0913f))) (q (q (w 0x702451c4a709cd 0x154422048a583aa 0x22a61768324914f 0x22ae0c285f70a61) (w 0x702456c17d0509 0xc0c14448af861e 0x5ac11281a29163 0x22d62e5889e9167)) (q (w 0x161245bc6030c7d 0x182c23948b98a96 0x22f624e85009177 0x6b245fc5a30839) (w 0x16bc31646a38d46 0x154c10d858e9183 0x2316418843c9187 0xa2a091c4890245)))) (q (q (q (w 0x57438588c78bf2 0xb3c30e48c982b6 0xbb413948cb8912 0x1b7434d48cd8bd6) (w 0x1a0603781ad0d02 0x93a467c6130b89 0x215436a48d18b46 0xbbc469c5650726)) (q (w 0x235e304864891ab 0x1a7c46cc6db0ce9 0x7742af48db800a 0x70246ec5190a3e) (w 0x1ae246fc2d705be 0x23661c9800511b2 0x10e2470c22f0499 0x146a471c5e9095e))) (q (q (w 0x8bc13948e58aae 0x4b4156831a91cf 0x19fc33e412d8262 0x19f611e80aa8637) (w 0x99418681db0381 0x19fe11c882904ce 0x184c474c23f0b89 0x10641a9851891d7)) (q (w 0x23be11f81c091db 0x23c61ff85e90871 0x1712479c5fd0c31 0x32420d48f58c16) (w 0xe8a47bc5d30906 0x16342c383d30aaa 0x7642c248f9869a 0x16142b088fb8b1a)))))) (q (q (q (q (q (w 0x23fe30881c091fb 0x13a2480c0df0875 0x151c30c490387c6 0x241e2e7851b120b) (w 0x19d633b86750009 0xcda33bc5cf0c39 0x106a484c1fb03ea 0x1582485c2510b46)) (q (w 0x15862c3858d0772 0x233a486c2b70c39 0xb0c33b48cf881e 0x243e06a80fe8cef) (w 0xa22488c3af0c31 0x244e0ad818b11de 0x98a48ac0ad083d 0xabc2e249178472))) (q (q (w 0x246e0c081c09233 0x219a48ec2e50c79 0x236c0d64867818a 0x247e1f484e891b7) (w 0x19dc161859f049d 0x248606286778b9e 0x248e30882430b89 0x186234fc69f0359)) (q (w 0xe4a492c41b0b3a 0xb4c0e046b98d72 0x24a62ce861c924f 0x16c082492b8832) (w 0x156e2ad851a925b 0x992497c8bf04a1 0x314128493183b6 0x29c12249338ba6)))) (q (q (q (w 0x24d603186e4848b 0x107249bc5590a35 0x167c31f493986a6 0x24f623f84189277) (w 0x19be338866f0009 0x1392338c4830835 0x4ec272493f8906 0x23c625788f09283)) (q (w 0x23fa4a1c0d50875 0xd4c20c48ff8a8a 0x251e06d8102928b 0x192a4a4c1450669) (w 0x166c138494b8c12 0x184082427184f2 0x2536117827684f3 0x253e21f85a304ed))) (q (q (w 0x194a4a8c35d0a3d 0x3040824953862e 0x6b442e86c092ab 0x93c2cf861c90bb) (w 0x2566116828892af 0x256e3a584af0eb5 0x257620682410b89 0x1d0a4afc3110ca5)) (q (w 0x20fa4b0c779030a 0x258e06485d30906 0x166243ac5eb10e9 0x112a4b2c5d1059e) (w 0xac42e249678812 0x215436042b38566 0x25a625d88558726 0x20a4afc61112bd))))) (q (q (q (q (w 0xb64493496b83fa 0x147c1de851a924f 0x25be204843092db 0x25c61648139064d) (w 0x1744064848f107d 0x16341dc858692e7 0xce4109892692eb 0x2640694977867a)) (q (w 0xcfc10e82fe92f3 0x754131497b8672 0x7560ec862f0b7a 0x106a4bec07b0121) (w 0x15d40e0497f891e 0x260e26184469303 0x17e418284c50c99 0x261e266864c930b))) (q (q (w 0x6cc11d817504c5 0x15c02c828a9313 0x26361ed85789317 0x4424c7c50f0a55) (w 0x85419e499188ce 0x1d8c3b8883a9327 0xcfc10f82fc9077 0x131c28449958672)) (q (w 0xfac2618508932f 0x158c1b285329333 0x267606a828a9337 0x249c17e81f50679) (w 0x87417e499f85b2 0x8124d0c339067e 0xbf410989a380f6 0x268416c8927133e)))) (q (q (q (w 0xc0410f81c0933f 0x269619c833f05f6 0x210a4d3c18b050d 0x126c06949a98b92) (w 0x1c00786650c62 0x26b617d81c09357 0x26be2f98305050d 0x26124b3c45312cd)) (q (w 0x172420d49858cbe 0x1f7a4d8c48f07fe 0x6424d9c5c90b96 0x26d60fd828300aa) (w 0x22924dbc54b0c5d 0x13c29748a583ee 0x9ac11d88a49373 0x25fa135c33f04ca))) (q (q (w 0x179441649bb8b96 0x16ac2e08262937b 0x16ac2e08266937f 0x270e1dc850a9383) (w 0x121e1c3c300e9 0x17bc295431b8636 0x143c2fa852e938b 0x272610a8926938f)) (q (w 0x249a4e5c18f0515 0x273619f833d0602 0x22ba4e7c0770121 0x5c413348af862a) (w 0x7ec14549d18bba 0x16324e9c2391052 0x17dc41449d587d6 0x24c6498826693af))))))) (q (q (q (q (q (q (w 0x17124ecc4c51081 0xb2442149db8556 0xa124efc48f13bb 0x274c33f49e183ea) (w 0xc142f988288cff 0x279647f864a93c7 0x279e0a482fd0679 0x23fa4f4c49b085d)) (q (w 0xb540e049eb83f2 0x3244bf49ed85ba 0x16f4325497f8ba6 0x27c6287852893df) (w 0x278618089e10679 0x1e3a4f9c3030509 0x15bc47f49f58592 0x216c4fbc6510c9a))) (q (q (w 0x216e2f7856712be 0x26964e689c91349 0x272616c821f067d 0x19324e6c5b90a41) (w 0x27e647f81c10622 0x9ac2de853f0c5d 0x9ae16d833904ca 0x193e32785b10ca1)) (q (w 0x26d2028c05112d5 0xd341ba465182b6 0x14461a8851086eb 0x104a1b9c34d06e5) (w 0xd2c1af4413869e 0xd861a5836086bf 0x6421b1c34b06c5 0x56c0c9419182b6)))) (q (q (q (w 0xdde1a683768327 0x15722bcc5410af1 0x14fc2af455d8a7e 0x5d60ac81748abf) (w 0x5da0b9c15902e5 0x56c424417782b2 0x91615882449093 0x22924b5c29113c5)) (q (w 0x15044c648a582b2 0x152629b8548931b 0x15920bdc15302f5 0x14ec28645658a72) (w 0x58e0a881628a1b 0x2392433c5d310cd 0x175449b48e58baa 0x25462ed8950926f))) (q (q (w 0x244a0eac2df03a9 0x6d447c49138bee 0x23e60de8988836b 0x20da4c4c1451341) (w 0x14fc41a48378742 0x267e0a2899e906b 0x220a03cc01300f1 0x19ec0024883845e)) (q (w 0x19ce33980048cf7 0x6b2002c6790009 0x1a740d646798d36 0x6b635081ac8d37) (w 0xe4a34ec6b70725 0x1af41c946a18d76 0xe4e35f83928d6f 0x143235dc6c90a19))))) (q (q (q (q (w 0x1b1c28646bd8d9a 0x1436365850c8d7f 0x1a42303c6e10c0d 0x1b7433c46918dba) (w 0x19ce36f86728cf3 0x1a7234dc6df0d35 0x1b7c35f469d8dbe 0x1a3636d868c8d7f)) (q (w 0x1aea34ac6db0d29 0x1b5c00246bb8db6 0x6b636b81ac800b 0x1a12350c6d70d41) (w 0x1b0c33d46858d86 0x1ade36186b68cf7 0x1a62359c6b50d65 0xe6c00c46998d6a))) (q (q (w 0xd3e1a780188737 0x621a5c34b0031 0x1f0c00c46b58e26 0xd061a080188d87) (w 0x621a6c34d0031 0xe8400c435186a2 0x1b1e3a380188743 0x62364c7b90031)) (q (w 0x1e5400c46cb8f5a 0x1b5e3e580188d9b 0x6236dc7cf0031 0x1ec400c46dd8f8e) (w 0x1b863be80188dbf 0x62389c7bd0031 0x1d8c00c47478f6a 0x6637680188ec7)))) (q (q (q (w 0xe8a00bc0170745 0x341d146ed8e2e 0x4e00983a2801b 0x14421d1c7310dd9) (w 0x574122451182be 0x1ad60a786b4848b 0xd02361c72f0d85 0x57c1a843418e2a)) (q (w 0x1af60ab86bc86a3 0x1afa286c1570a19 0x55c35d46bf82ae 0x1aee38186c682af) (w 0x1b2a363c7270d91 0x1c3c36646c98e36 0x1b3639c86d68d97 0x1b7236bc73d0db5))) (q (q (w 0x1c7c36f46db8e6a 0x1b7e38586e08dbb 0x1d1a370c72b0e25 0x1c1c3b146ed8e46) (w 0x6637180188e27 0xa120eac5d903a9 0xe5c41b46e39226 0x1cc62d688348e2f)) (q (w 0x220a03cc00700f1 0x8c446d47478b36 0x17dc29747638466 0xb823cac1850efb) (w 0x18b42c7860d0436 0x1eb62ea854b0882 0x1ec62a683f10b09 0x15743dac1e10c61)))))) (q (q (q (q (q (w 0x24c417182648f73 0x93a3dec5bd0c22 0x22bc44d47c3845e 0x1f2e2e587d48f8f) (w 0x19d23e7c5670b0d 0x10f421d840706d2 0x20de0b48266906b 0x1ef2441c5d90472)) (q (w 0x1ee431647bd8b52 0x226e2e488088f73 0x148a46dc3eb0a01 0x61429549138ace) (w 0x143c4d0c5671263 0x75c4f549b58be6 0xcf419c864d0c9e 0x278e2f884d90616))) (q (q (w 0xce4109821d1359 0xc0419e49ad867e 0x26b44f6821313d7 0x27ee01a8262935b) (w 0x70447cc8f90476 0xcfc19c81d503ee 0x100446c426b84d6 0x22fc12748d98806)) (q (w 0x18c40ec88a0917f 0x182432648a18882 0xb6c2ec826a93fb 0xd40ee817484d7) (w 0x18c42de826304ca 0x23e413241758882 0x84c0e048f98476 0x35c33a421d843a)))) (q (q (q (w 0x2806172833493ff 0x41245bc4ab116d 0x1a1c0724a038176 0x3a40554005800a) (w 0x1a1e05f841c81cb 0x35c502c23704e9 0xa4407888b0940f 0x243a458c5f90472)) (q (w 0x12ac2724a09826a 0x27f2506c4771417 0x27f2507c5f109b2 0xc2c3c84a118be2) (w 0xa4448b4a138606 0x285e2d18274942b 0x18c250cc4d90ca5 0xc2c5084a1b8c1a))) (q (q (w 0x282a50ec65909b2 0xefc03a4a0b88f6 0x3340678340943f 0x129c185864e9443) (w 0x28961e086309447 0x19ea513c0cf085d 0x5c3654a29815e 0x9ca515c00d0026)) (q (w 0x4c36b4a2d8b3e 0x27f2517c821001a 0x11d420d4a318cb2 0x28d6185833a9467) (w 0x13a24ffc0db13fd 0x186c40d4a378902 0xcf251cc5370a7a 0x6b43584a3b8606))))) (q (q (q (q (w 0x186251ec2a105ee 0x180430e4a3f8a7a 0x290e2f886529483 0x29160f581ed0c79) (w 0x291e1a383430831 0x29260f581ed0c85 0x412525c65910dd 0x8e414e4a4d815a)) (q (w 0x2912527c26104d2 0x28b60f581e9145a 0x1a9a51ac65d1469 0xa441324a518cf2) (w 0x195446b4a538472 0x295e18b89fc94ab 0x27da52cc6551421 0xa44182833705b2))) (q (q (w 0x7a41384a5b8cba 0x14dc51f4a5d83d6 0x297e0e38622947f 0x28d2530c2bb1481) (w 0x13643d44a63828a 0x176416d8a5294cb 0x299e2b3858c94a7 0x245a534c3e50d71)) (q (w 0x29ae14885d905b6 0x1e3c3bc86630f19 0x1ae4057867494db 0x1f14331879294df) (w 0x3c41474a718f92 0x18c253ac5f914e7 0x18ea53bc2690b7a 0x222253cc53d0a72)))) (q (q (q (w 0x1e9253dc2e90c0a 0x209253ec6550cb2 0x29f653e87a90cc6 0x208c3d3865d104d) (w 0x176453b4a7f94fa 0x2a062b3864e94ef 0x18ea541c5df0fbd 0x2a1625884e70796)) (q (w 0x1e42543c2e90645 0xe41a54a8989b2 0x2a361f383929517 0x3400b80130d8d) (w 0x297e0e58a5e951f 0x193432985670cd9 0x2a4e2b386529523 0x1b32541c5d91505))) (q (q (w 0x5144e74a95819e 0x2a5e0c7828e939f 0x2a2a54cc2e50c7d 0x1e8c5154a8b82b2) (w 0x2a6e32e864c9457 0x2a6a54ec5fb0ca5 0x235a54dc5f10616 0x154c4374a9f8ada)) (q (w 0x2472550c5d905be 0xdac1f0491d8ac6 0x135c03e83ef0ad2 0x176432a885687c3) (w 0xe9c1d5882e90af 0x1adc3688548905f 0x2a9636c85649547 0x1946329865108a1)))))))) (q (q (q (q (q (q (q (w 0x222a553c48109c9 0xaec5434aa98756 0x15ac0c5852a950f 0x2ab632a8aa09557) (w 0xc1452d821f13ed 0x1b7252dc65d0be6 0x1fac00b800d0026 0xbe635882f8955f)) (q (w 0x1932558c5b90ca5 0x182432a8aa1115e 0x190c2cb86409567 0x9d42cf88748c83) (w 0x197417f89f68c87 0x85417f89e4956b 0xcea4f2c65d043e 0x18ba55bc229028a))) (q (q (w 0xf242724ab98c1a 0x235c10189f89577 0x18ba4fccaa11422 0x28460e088df0aa6) (w 0x139255ec0131515 0x341b04abf8912 0x10bc21883bb1583 0x19242dc85289587)) (q (w 0x12c425586b6958b 0x12c425586b8958f 0x208400b8a2e9593 0x2b2e2f5863c945f) (w 0x194a566c4d90f99 0x80c4934acf87b6 0x5144c4899f12ee 0x87c10a81c0933f)))) (q (q (q (w 0x5740ac826295a3 0x2a8655082fe95a7 0x1e3a56acad1066d 0x267c37a4ad78902) (w 0x4c36d4ad9900a 0x190a56dc819002e 0x3341a646438bd6 0x57447a83a295bb)) (q (w 0x190a56fc351069a 0x150c288464385da 0x27ee4fd82648a23 0x23f2570c411069d) (w 0x127c21a48fd8ada 0xc643254ae38aa2 0xc4c4d34ae58ade 0x1de03b808a934f))) (q (q (w 0x2b52573c42904d1 0xf5c2bc48f991f2 0x1d3c149878495ab 0x2bae02e810295d3) (w 0x9da576ca5d0649 0x40a577c15302aa 0x291c3d54af186fa 0x86c10881c095e7)) (q (w 0xd8257ac58912be 0x159c57a4af7877a 0x2aee55d84e895eb 0x672528ca510415) (w 0xe0c0824af98326 0x244015808e8707 0x826104832695f7 0x297c0f585ff1551))))) (q (q (q (q (w 0x298430e862309d2 0xb2455d83270646 0x226c40187250f6e 0x133c2234aa98912) (w 0x4ec554879c9577 0x2bf6161861a9553 0xdca57fc3db06e9 0x111602b83d9088a)) (q (w 0x128625283970941 0x1d2252c6cf0a91 0xae04780910056 0xc8a580c13d127d) (w 0x17cc4a54b0385da 0x2c1e330862c960b 0x272a584c54b0c59 0x159c4f249cb8bee))) (q (q (w 0xaa408849e58bde 0x26e602689b89617 0x27b419b857f1495 0x252a525c94b0ade) (w 0xbfc19c4b0d8cb2 0x181431f4b0f9392 0x153c0b7851a8c0b 0x2c4e287851a9623)) (q (w 0x1aea58ac5e91055 0x113258bc0e701da 0x33435d4b198812 0x2a845254b1b819e) (w 0x15d44f789ae9497 0x37418d49ef8316 0x1ae41c9883501b2 0x2c760ec8336906b)))) (q (q (q (w 0x256a58fc68d0d71 0x126c2204b219162 0x26b60a589ac9647 0x11e4592c4a909c9) (w 0xb1c52f8326964f 0x21e62fe887894bf 0x117622d845d0835 0x2ca60a9815504e5)) (q (w 0x1baa595c0df087d 0xf8c1fb838700c6 0x2caa596c343068a 0x1794597c347068a) (w 0x158c172886c9663 0x172c247841890db 0x2cd61a183471667 0xd1c2e580c50839))) (q (q (w 0xa5c4404b378686 0x2ce62e586869103 0x1f2259dc343068e 0x197c33287cd0bfa) (w 0x9d259fc505167b 0x17125a0c22f0bce 0xbb43e64b438a1e 0x10ac01b842e968b)) (q (w 0x2d2609d84e8968f 0x291e24085cf148d 0x3fa5a5c0bd01fd 0xf8c1c34b4d8286) (w 0x21ae05f886a969f 0xd1c5a8c22f0b49 0x4f42724b538692 0x2d5e2578b0096ab)))))) (q (q (q (q (q (w 0x10725acc56f0c9d 0x1d840648343068e 0x171c2eb85d90f56 0xd1c59f85a496b7) (w 0x32445a4b3f8692 0x1edc45987c496bb 0xd141c3805b0e8a 0x2cd43d548b38686)) (q (w 0x2d8659887ae96bf 0x177c2178b6388a6 0x11bc59d87ab1442 0xdc0684b6588ce) (w 0x11bc217842b0136 0x2cac3d74b6788ce 0x8bc0a48b3e96d3 0x179c59b87ab16c6))) (q (q (w 0x11b45b287610b9a 0x1eda59fc77b08ce 0xadc2274b658bb6 0x29c45b6c63116d7) (w 0x21825b7c31d0f92 0x2a6c3e648618be2 0x1f145b78a9b8bfa 0x1eac3d785a516ca)) (q (w 0x8bc2e68b371662 0x11b42388349068e 0x2dc63bd85e708ce 0x21862fe88610f99) (w 0x2a2c244890d04d1 0xd1c2d2822d021a 0x10cc3e28a9b0692 0x1eac3d78a210bbe)))) (q (q (q (w 0x11c42e48a471662 0x179c233846d08de 0x17645388630921b 0x1d8448687c905b6) (w 0xc74233847116e2 0x243659f87b30ef6 0x17643d588f70ec1 0x2a6e3e483470bae)) (q (w 0x181a59fc2c1049d 0xbb417381c5035a 0xc8c126832705d6 0x1efc38882c1027a) (w 0xc8a303c22f071e 0xadc32a8b45968a 0x1eda5b8c6350c5a 0x4f45b88b738a96))) (q (q (w 0x119c2388a9b0f8a 0x2dcc3164a9b8f92 0x1f1423384710cc2 0x1f2454d87b316eb) (w 0x2dde2298b689537 0x19845bcc3f70a0d 0x1f245ad8a9a96f7 0x2a6e48687930ef6)) (q (w 0x1edc2ed89650f55 0x2df654d877b045e 0x2df43b085df16bd 0x289c5b34b7d9536) (w 0x11bc59a87ab16c6 0x2df454d877b08ce 0x21725b3c10d0682 0x297c19184bb05d6))))) (q (q (q (q (w 0xb24272884314c2 0x1c441c58b310912 0x4f42e4838f0f7e 0x226044868096fb) (w 0x297c191832705d6 0xb24274812114c2 0x2d9c3d9813d0912 0x24343c98a9b0b92)) (q (w 0xe2400087bf0e22 0xc9a340c1070ef6 0x13a40908a5f0112 0x1c44244813d0592) (w 0x2261c480010f7e 0x1f143dd85ef1525 0x2d64508490d8f9a 0x18243e087150caa))) (q (q (w 0x17bc2b386489527 0xd1c1a288e29537 0x2dfe09e832296cf 0xb241914b818586) (w 0x2bd62f78af49707 0x2e162b684c90c9d 0x2e1e00b800d0681 0x17244ee4b8987d6)) (q (w 0x2cfe0648b3e9717 0x1eaa5c6c5cb045e 0x17242e587c90936 0x2e261f88b88971f) (w 0x9825c8c5a710a1 0x10ca5c9c16b052e 0x2e4c3a245178a2e 0xb6c2e587ab1442)))) (q (q (q (w 0x2e563db85c90f92 0x1edc5cbc16b0e89 0x9a411d81109733 0x2e643db85dd1616) (w 0xa5c3a24b0b8d02 0x2c2c05382671737 0x2c2e5cc87b70bba 0x2b4510841d0f55)) (q (w 0xd0c1a38b951616 0x15b426d864e9617 0x47609d811c972b 0x175430482dd0c5d) (w 0x152c3e24b998ab2 0x2cdc3d585db0c5a 0xd1c2fd85a4973b 0x1a340b14b9f8692))) (q (q (w 0xb2c043806f0d06 0x414127811b09d2 0x126c3d9813b10fa 0xe240008b9d08ea) (w 0x176c5cf80bd020e 0x8bc2e68b370f56 0x185418e8a710bce 0x21e56688608003)) (q (w 0xb2e05e82cf049d 0x1edc00083898f92 0x2c2c3b0822f0b9a 0x8bc22740018ef6) (w 0x1a3616485c90d07 0x2b451089bb0f55 0xd741a04b0b868e 0x2d8c4ec84310142))))))) (q (q (q (q (q (q (w 0x1f3404484090f66 0xbac17682e70f56 0x17745858323166a 0x4e4164868d0ec2) (w 0x172459887af020e 0x1dec00087b70f26 0x5ac3db40898f92 0x1a3659c87aa8143)) (q (w 0x27661a1834708a6 0x99413480a10539 0x2863c98323056e 0x1f345668a930f89) (w 0x1ebc05082e505da 0x4e42ec877b1662 0x224000810b0f26 0x211204dc0a70136))) (q (q (w 0x175c4f440a1845e 0x2862e680a0814f 0x1dec04d8a938ec2 0x2d1a04dc0010f26) (w 0x179c1a3834516ee 0x2c2c2048b689617 0xd1c1a285d70936 0xa72585c3410bce)) (q (w 0x2cd6132826902d2 0x2ce623a85510c59 0x1eba5b1cb3b0f55 0x2d8a5b4cb3113b2) (w 0x26c044877b1616 0x2d8e1a1886a9617 0x2a4c59aca211669 0x1a0408882b10552)))) (q (q (q (w 0x2d8c3d585d70f26 0x26c1a08b0b0f66 0x6044877b0002 0x1eca044c60915c9) (w 0x26e23a849d16aa 0x25d2158c91f0dd5 0x1f045c446818436 0x21d62fe88749527)) (q (w 0x15c2254b0b8f9a 0xdb42244b77888e 0x2e2624e801301de 0x2e7625388751599) (w 0x146a5cfc0ef08a1 0xd7c28f4ba18a96 0x2e9603181029747 0x21d25d3c0df0205))) (q (q (w 0x17441274ba9895e 0x2cc43bd4bab845e 0x2ebe5ce87c8975b 0x48425d81c910b9) (w 0x1224164832709ca 0x1f343e286550f92 0xe2c17382ed05d6 0x50c1c787bf0e22)) (q (w 0x71c11a8a508243 0xc94191827514ba 0x1c4408180630242 0x2eb42f381070f7e) (w 0x29c2090c1430ef6 0x1944e7438b8b92 0x22cc1f183e90dd6 0x16941178761052e))))) (q (q (q (q (w 0x89432e87cd0bfa 0xe2c3a287c514e2 0x1e4c2f38349068e 0xe3e2f388388717) (w 0xe2a25dc17904e1 0x4863bd80010242 0x11c630684710221 0x114421185b30a31)) (q (w 0x127c009836d0892 0x1f042a58b7108ce 0x11c42eb840901aa 0x50c5b187ab0cd6) (w 0xc7426e86390cd2 0x2eb43d781210716 0x1edc000800f0ef6 0x11441b887ba86db))) (q (q (w 0x10241b687cd0be2 0x48406a8b630f56 0x4860008bad0f5e 0x127c2eb847116e1) (w 0x1eaa1b6c551001e 0x19a4335836d127e 0x11b426b84d90026 0xc740a18121094e)) (q (w 0x1dec00087c10716 0x4865d687af09ba 0x26421b6c5e716a5 0x22ca335c62f0552) (w 0xa5c4cf86eb07d2 0x20e63a287c10e2a 0x21a42ec4751281 0x1ebc42e8b6f0bfa)))) (q (q (q (w 0x8bc1b68b310bf6 0x21e41c87610b9a 0x1f145b78b730cd5 0xdb42fd88610f92) (w 0x3c5b2822f0b9a 0x514158466b894e 0x4c15680810262 0x11d4233849f0222)) (q (w 0x1f04238813b112e 0x20e625380ef001e 0x1d143758297133d 0x4ec3e08715123e) (w 0x1d8441c87c90912 0x21c5b08b650cd6 0x2d8c3d5408796ca 0x20e659b87608cd7))) (q (q (w 0x1eaa043c0870cd5 0x2d943d5466b9072 0x20e65ad87c9148e 0x21c3c98b7d0f91) (w 0x22ce3bd81210002 0x18c24c8c00f08e1 0x135c15480130136 0x1f04253846d0222)) (q (w 0xfbc03c409b801e 0x1d143e28065044e 0xab40408131029a 0x44400980ef0366) (w 0x18c431784670782 0x1e626e800f0f82 0x119c3168b730f89 0x3c03c82a90222)))))) (q (q (q (q (q (w 0x20e445989910136 0x1dec09080870f26 0x1e63bd8b610002 0x1eaa043c5d51611) (w 0x204098409b966e 0x44400980ef055a 0x119c5c484f5093a 0x1f12040c00f098e)) (q (w 0xaa45ad86310cc2 0x20400784710222 0x169c5ba40818f82 0x20423784c716ee) (w 0x16ec5bb408193b2 0x2043d741218b62 0x403c87b3175a 0x5364e184408103))) (q (q (w 0xb24154c1390645 0x1eea238c2ed08db 0x10242298b770bea 0x2cb43e244d7898e) (w 0xdc40c389c69073 0x2d7a4c8c7bb1167 0x1ecc59887af09ae 0x404087c900f2)) (q (w 0x160419d40018ef6 0x2065b4877a80f3 0x10ba26bc2250b1d 0x2cc43d78409149a) (w 0x4d40a386eb00c6 0x2c2c3e446eb8f56 0x199c330865b0f26 0x140e281850b094e)))) (q (q (q (w 0x140a4cfc0131525 0x2cec3754503965a 0x1774040877b0a06 0x1bae26285008a07) (w 0x261a281c5030f6d 0xb943e685fb0be2 0xb2419189a90c3a 0x2cbc3d784f9026a)) (q (w 0x179c579849b0f92 0x1dec2818b8f08ea 0x270e3068ad089f3 0x13e627c81490f25) (w 0x2ae24e7c013170d 0x1f044cf49d98a96 0x124c579499f87d6 0x267a526cb8f08ea))) (q (q (w 0x27743e6499f876e 0x11d4330865b0f92 0x2ebc3d749dd971e 0xd1457984390936) (w 0x2e3c23a85e7068e 0x267c4ee8509094e 0x26644e749dd949a 0x142425384390f5e)) (q (w 0x2bcc2498499133e 0x13e44ee87930cce 0x179c1a387c1068a 0x2e3c23a80810ef6) (w 0x1f044e744f98a06 0x267e0fb858a8a07 0x22ea4e7c50f0a3d 0x199444b49dd897a))))) (q (q (q (q (w 0x13e627c87c4912f 0x19aa4dbc5d5136d 0x131c3d7466b89f2 0xf541eb864e949b) (w 0x140c20589e894bb 0xbfc1278a5d015a 0x21dc0f083b9056e 0x1f0438a85d7086a)) (q (w 0x27a62e6822f0712 0x17f43e485d716d9 0x173411789e90f9a 0x21143c949e98bf6) (w 0xdb411789e91527 0x2cbc52649e98b9a 0x27a62f389e90a02 0x2044f48b3d1525))) (q (q (w 0x17341b6866b045e 0x2063bd84f90ec2 0x19ac040849b0711 0x1d842e6877b045e) (w 0x2ddc1a6408189f2 0x13e62dd862c8713 0x175c1da83b90856 0x27a60f0855e8cd7)) (q (w 0x932526c40f16ed 0xf841584a938586 0x125c281813b0f76 0x2cc43d78475093e) (w 0x2043d98b3b0f56 0x2dcc22043e18ef6 0x173422743e187c2 0xb6c3b0844f845e)))) (q (q (q (w 0x1f2453883e1056e 0x2ad21f0c7930ef6 0x1f0438a81af159a 0x1d82538c7cd0be2) (w 0xadc53889270d06 0x1ebc3c987c10e2a 0x1dec1f085c91662 0x17ec25388608d07)) (q (w 0x122409d861d09ca 0x2043d98b310f5e 0xac2430c77b0b92 0x2ad410f868314c6) (w 0x4ec24484e5094e 0x1ebc3e685f10f82 0xf8404087b31662 0xac63c987150ef6))) (q (q (w 0x1a0e040813b0f65 0x218415b8b9b04c9 0xd1c2d2822d0f26 0x1d842ef85e70692) (w 0x172415885fd06da 0x2cec3d5877b07c2 0xf8c2a3858490c3 0x21e427486190ac6)) (q (w 0x2b407f826f0912 0x17f42d2868310c2 0x1ecc1a483470562 0x179c1f085c90102) (w 0xe2c3bd42b18ef6 0x20da1c5c0810f66 0x3941a08745052e 0x8b42ef838b1442))))))))) (q (q (q (q (q (q (q (q (w 0x17f41b685a50ec2 0x1024158865d0f9a 0xf842e48b310f5e 0x41a483470f26) (w 0x2cec3d5877b0bce 0x186c0e58a508563 0x2b340318a590f92 0x9bc17681030f9a)) (q (w 0xc8c19382e505d6 0x167c11a8b35056e 0x1efc388822d0b2a 0x1eac2ef8143063a) (w 0x2043d982b11676 0xd7428e438b8ef6 0x19343298aa90af6 0x1f3419185f105ca))) (q (q (w 0x2e742d285fb0bfa 0xd241a386150b92 0x5a40a1831d0bce 0xac459d87ab0e8a) (w 0xf863bd80810f66 0x17c4044c6550111 0xf843e488df168a 0x1f0438a8b35056e)) (q (w 0xac42ef8143063a 0x2cec3d5838b0ef6 0x29422cac0810f66 0xae451687bf0e22) (w 0xbb41918325038e 0xac40a1877b0bce 0x27e2341c0810f66 0x129c34187cd0caa)))) (q (q (q (w 0x2dc423a84e5123e 0x50c3e0871516e6 0xac459d87ab0bbe 0x16dc3bd80810f66) (w 0xb241f046838b7a 0xe2c2ca86830f92 0x8f4072438b8562 0x4510838b0682)) (q (w 0x659d87ab0812 0x1d1400089910f6d 0x181a000c77b16c2 0x2043d9877b0c2a) (w 0xb9448640e58b9a 0xb0c2fe8b9d0646 0x17ec0a180e50f92 0x173459887af06da))) (q (q (w 0x1d8415880810f66 0x63e2877b0002 0x161a040c1610a39 0x15b42c640e58ae2) (w 0xdb61ba84468563 0x10621c5c1910a55 0x35413b43e18902 0x181e207844a8b2b)) (q (w 0xa3a341c2c10c45 0x17cc2e18711862e 0x1efe2ea88628ef7 0xa3a430c66104a5) (w 0x195431648638bf2 0x24362ea86090a96 0x10aa48fc5f312a5 0xa2a4a9c49b0bae))))) (q (q (q (q (w 0x2c744374991830a 0x8e42ee826693f3 0x29462648a9e9443 0x296600081850f75) (w 0x4147822d1089 0x1eea422ca590b9a 0x2632538c0010bee 0x14ac297851b0a9e)) (q (w 0x7040b387bb0a1e 0x211418b8313061a 0x176c3a28a5914e2 0x1eac00087c10e2a) (w 0xd1c21f80d5166e 0x21163db87af068a 0x1d12388c5f30e21 0x1d8411c828b0526))) (q (q (w 0x43dd85f7108a 0x6143a2484581aa 0x10fc3dd8001108a 0x21163d78347068a) (w 0x2572538c29304c9 0x2a2c0e085030c26 0x146c28c816706b2 0x176c00087c10e2a)) (q (w 0x70447585028c27 0x15ac309854f0a9a 0x271c295836b06e2 0x1f0438a850f0bb6) (w 0x40c284090bf2 0x1eec3a287b70a07 0x1c5642286138f8a 0x2116149816b1441)))) (q (q (q (w 0xd0c1a387150d19 0x45cb8a6a8d1b 0x141a38ac68d0f26 0x199441c84a70292) (w 0xd143d784570872 0x184c3d54839868e 0x184e38a8761166e 0x184c22b849b1071)) (q (w 0x1c543b08b370f56 0x27ca309c68d0f26 0xd1421f8a5901aa 0x1c560008295068e) (w 0x1eea41cc4270a3d 0x1c543d787c50a06 0x140e34687930e8a 0x172428186870f55))) (q (q (w 0xd0c1a386130f92 0x110c38845038f6e 0x1d140c289130a62 0x17943d785e10002) (w 0x178c3e687c50ace 0x23f2281c5030f76 0x184e32d839507d6 0x1b22343c83d04ed)) (q (w 0x1f6c009800d002e 0x112c1b88ae08d1b 0x15e238ac5f50892 0x8ec13148eb83f2) (w 0x83443d48fd82d6 0x60410881a090f7 0x271e2fb82869227 0x14a24f9c3ff087d)))))) (q (q (q (q (q (w 0x17d41b94a598bde 0xe4a54fc52b0a5a 0x23a255cc3b108b6 0x17bc29848e98bee) (w 0xbcc4454acd8ace 0xe40b94ae185e2 0x2bce287879482e7 0x278a51ac1491469)) (q (w 0xc6a584c65f0292 0x24aa05cc0b90196 0x33433e40cb8902 0x103c4ee4b0b881a) (w 0x22bc58249dd892a 0x17b441e8274960b 0x702596c0df163b 0x18c431681e1054e))) (q (q (w 0x20640068ada965f 0x1d8e3b1824e95b7 0x2aee2f8840f1575 0x188a465c5fd1195) (w 0x2cd6166824d039e 0x38c13b8049087d 0xbb425788c49677 0x177c0678836918b)) (q (w 0x223e079888e906f 0x269a55fc13d157d 0x144448c49a78bee 0x97c0b2816b0382) (w 0x1cda12fc72d029e 0x1c3413185d913be 0xc3c17d82a70e76 0x24662e582930472)))) (q (q (q (w 0x1cdc23683030e19 0x24b24efc2e50bb2 0x75c38681a30272 0x7044ef8263124e) (w 0x27c38c825f1232 0x2b4396814f019a 0xa2c0c2882913a6 0x27ea12fc2930472)) (q (w 0x24640e081d713be 0x5a401687190346 0x60c12f86b5106e 0x53c14589d31052) (w 0x97e14982390e5a 0x1c660b4802d033d 0xa0c38c80ed0d69 0x3fa35ac0990526))) (q (q (w 0x61439447198272 0x8e412f86b5050e 0x17dc394425f8526 0x2114392425f84be) (w 0x2fc4d8425f84be 0x24660c5898e8d6b 0x20fa12fc25f0e01 0x21a421e483f8b96)) (q (w 0x24b6164861a90d3 0x263e0aa81531199 0x18ba4d8c25f0e12 0x9da4efc49d0aba) (w 0x5bc49b4b3d81be 0x2bbe06f8aee968b 0xbb438682970e01 0x179c594825f0e12))))) (q (q (q (q (w 0x283a5a9c25f0e12 0x2d4c39d8b2905ca 0x97c38485e70e3a 0x179c0aa8153167a) (w 0x252a0a9c25f0e12 0x23e2507c5670bde 0xb6c19b89b7044a 0x54c2ec872d029e)) (q (w 0x2cf61728b2891f3 0x179c39d8729141e 0xcda5a9c25f0e12 0x1cb40a788f91386) (w 0x179c59e82db02a6 0x1c320a9c25f0e12 0x1c245a98153131e 0x11420a9c73304be))) (q (q (w 0x1cea292c5c50a4a 0x198c39948f99362 0x195439949b182a6 0x54c4d8870d11f2) (w 0x23e61de835e82a7 0x26c62fe84af0c75 0x19324e1c48909d1 0x179c5774b3d8bde)) (q (w 0x2a02577c25f0e12 0x136439487330cb6 0x23fa5a9caef0e3a 0x5ac0c0851b0a9e) (w 0x14ac38085b90b52 0x159c32985b91552 0x54c39b831d029e 0x2bbc38e84d90be2)))) (q (q (q (w 0x2ca41728b530e42 0x1c244c7873b0bce 0x54e394873304be 0x153c49388fd0381) (w 0x5ac0cd851b0302 0x8942ee850f052e 0x53c39987250e02 0x53e0a9870d0e5a)) (q (w 0x2a7a0a9c13b154d 0x23f212fc52d07a6 0x1c0614b85dd05a6 0x1ca2384c1370209) (w 0xbfc4c9414f829e 0x1c3658789c9124e 0xdca38ec4010b49 0x1c96295872187b6))) (q (q (w 0x8fc14347298f2a 0x1cce23a89448e5b 0x1c140a8815504a1 0x15bc4f64151829e) (w 0x83e107897c82ab 0x169239bc3d50a15 0x12bc5aa473b8c06 0x173405e815091fb)) (q (w 0x238a0a7c14f0e0a 0x54654283c70b3a 0xd7a382c5f71231 0xfc42c749198072) (w 0x12740a6497d8aa2 0x14361a4850c829b 0x1af20abc34902ad 0xd2435f46bd8692))))))) (q (q (q (q (q (q (w 0x263e32c8b988d7f 0x220a4c9c655141d 0x8a453148838526 0x26862f789a0941f) (w 0x2762335c3b70cd5 0x176444b49d98baa 0x289e2ef8a26912f 0x2ae2447c5f9111d)) (q (w 0x125c38b4a638a6e 0x1ef630487bc8e2f 0x184a554c5ed1655 0x17444654613873e) (w 0x269614889a49197 0x24aa45fc5d3117d 0x17cc559492b8b9e 0x28b62f58a2c9567))) (q (q (w 0x2b622c9c5931251 0x17640ba49298e4e 0x1c3632e870c82eb 0x27ba550c65d1541) (w 0x19944d649ef8bee 0x27ce2f289f2935b 0x284255cc5ed1675 0x173c4174a118bb2)) (q (w 0x19462f88650905f 0x21a2343c5ed0d0d 0x17d429248698bd2 0x2a462f78a908a4b) (w 0x2312525c65d1495 0x1c03648c58bd6 0x16cc298406b80d6 0x17a44d8406d8a5a)))) (q (q (q (w 0x14c62e687c28a5b 0x20ba18ac31513dd 0x1764525482f8916 0x27be0b28a6a9363) (w 0x292e23b847f0725 0x28a60a780bb1451 0x110453b85bb0a2d 0x5c55e4a778c62)) (q (w 0x2b660788778957b 0x1692577c5cd049d 0x384137831b0d7a 0x10e421e8b1506d2) (w 0x53c2f5826d0002 0x10641ff85cf06ae 0x235a137c3ff0b9e 0x196c5bc4b0f8cae))) (q (q (w 0x154c110858e9653 0x2cae1de84408443 0x10fa59dc3bb1231 0x14125a9c40701b2) (w 0x17cc52b4b5588aa 0xa84151827294af 0x2d6e06f81008547 0x2cf630486591679)) (q (w 0x2a3a56ac1f915a9 0x17cc2e24a8f900a 0xb7c2204b5f8c12 0x36421e4b618aa6) (w 0x1a7436084b896c7 0x1b063e6881f0973 0x9da56ec0cf15b9 0x10625b2c0e1046e))))) (q (q (q (q (w 0x1a1a5b4c48b1222 0x179c3c84b6d81be 0x179c3c04b6f8bc6 0x15d43294b718bca) (w 0x14cc2a0898096e7 0x1cdc28249818bde 0xc0c14a82848e6f 0x2de6229895296eb)) (q (w 0x29c25bec30b130d 0x4fc1044a718472 0x15402c84488413 0x12c0278448970f) (w 0x131c07487149713 0x18ea5c7c0150012 0x18f25cbc6030966 0x195c52b438f871e))) (q (q (w 0x1ee42ac862c9733 0x16ac2df84329737 0x139c1d484e4973b 0x19be0a7866e8753) (w 0x2362339c14f0ce5 0x53c18d48d9829e 0x19d60a786748637 0x1a8a33dc14f0cf5)) (q (w 0x53c35246a3829e 0x1a7e0a7869e8d4b 0x1a6a33cc14f0cf1 0x53c0d6469b829e) (w 0x160a78004835b 0x29ba445c14f1115 0x53c51e4a6f829e 0x27fe0a789fe947b)))) (q (q (q (w 0x2b8241ac14f1069 0x53c3b14ae1829e 0x2e60a780b88ec7 0x5ea0a7c59b1275) (w 0x1a8a2cdc67b0d2e 0x143c498493b8cf6 0x58c33d868e975b 0x3400986ec8d1f)) (q (w 0xe4a5d7c7f9002e 0x3ac2254bb18636 0x2caa5d9c4110bf2 0x5545864b2b8776) (w 0x684017819a82ab 0x23062de88c0976b 0x1b448dc15b1235 0x93c012868e976f))) (q (q (w 0x76419d4025849a 0xd9c21c468f83c2 0xb825dcc5e3096a 0xbe2170c1af0372) (w 0xa4c48b42f9835a 0x2ef61b8852e9777 0x1ae25dfc5f5030e 0x15925e0c4ad0952)) (q (w 0x5f44774bc383da 0x255a477c2850f8e 0x2cfa4abc48f0192 0xd545d84b3f8ba6) (w 0x26462fb8990978b 0x9d241bc293106d 0x2f1e11785ed01be 0x1d525e4c1850a65)))))) (q (q (q (q (q (w 0x20fa5e5c819044a 0x246428d483f818a 0x150c29f83990a32 0x2f362fb8bac8733) (w 0xdca5e7c4af1629 0x17dc4984bd1809e 0x2f4e1b2806c9263 0x150429580590a51)) (q (w 0x55c35c4bd58a86 0x2e7e1b88b9e82af 0x26f25ebc0c50201 0xadc22749bd81be) (w 0x10242fc85c497b3 0x192a5edc5430a8a 0x12bc5b64bdd8bde 0x14a40bc85f50fd6))) (q (q (w 0x2f7e2a1854100da 0x40a5f0c1490261 0x250a5f1c063026e 0xd7a4a1c28f06ca) (w 0x5cc28c4be5806e 0x38421e4be78a36 0x2c362f78b0c97d3 0x190e25780df0c85)) (q (w 0x2ec21c5c3710715 0x21cc28d4bb18792 0x14fc0df81bb100a 0x150449841bf8a86) (w 0x4f419248738a86 0x53e0a782729263 0x285e06f8a171551 0xbb441085ef0ca5)))) (q (q (q (w 0x2fae2a0854505ca 0x2fac10381390649 0x2de25f5cbcb0f46 0x10245a34b798812) (w 0x1e2a5f6c49b0bae 0x1d545f58bef90e6 0x2084176889c97d7 0x14ac3c585e10bde)) (q (w 0x1641b887eb10e6 0x2f2c3d185430a82 0xd945f584a70eaa 0x2fc626c8bea913b) (w 0x2fce41082ed029d 0x2f2c3d185e717e2 0x14ac0bc8beb094e 0x2fbc2fa85410a86))) (q (q (w 0x1d541cf889d06e6 0x15042fb8bc8913b 0x15040364bc98a86 0x29642f08bf297df) (w 0x1e2c5f781790a52 0x1e8c2a185411792 0x2fac25387551796 0x23f22f0c80f113a)) (q (w 0x1ccc31a489d88ea 0xbb450c88208e67 0x20142ee81be9433 0x15141728a18837f) (w 0x17c44104a198a82 0xa1a50cca1905da 0x176c28d4bc98b5e 0xb9406a828e9797))))) (q (q (q (q (w 0x17fc23e861897d7 0x169c2db826297df 0x2fce35286d897e3 0x22fa5fac05906e9) (w 0x12044904bf7818a 0x2fe62fe861a9243 0x138a5fdc1610495 0xc2c5ee4bfd895e)) (q (w 0x15162a0865d0a8a 0x203a4e1c13b1385 0x27fc34f45458a8a 0x14fc2a0858697ff) (w 0x2402600c8190bc2 0x219c3ed4901895e 0x146428e85db02c2 0x1a7a3edc5430a7e))) (q (q (w 0x27fc43e824f039a 0x1f0429a806101f2 0x1f6c40240f9845e 0xbc407c838706a6) (w 0x5e4473827705e6 0x1dc41178bbf153e 0x150c1cf8541037e 0xe2c1b285e307c6)) (q (w 0xd9448087eb0bea 0x16242a181bb17be 0x9b429f85410bc2 0x172440785451042) (w 0x203c439875481f3 0x199c3fc80f90f16 0x20643d18663103a 0xe2e2ed8bda81f3)))) (q (q (q (w 0x2e0a07cc0f91801 0x2f543c583731432 0xe7c2a0887314b2 0x1d542f781430a86) (w 0xc7426e8669101e 0x4b229ac0f90c2a 0x37c3f58bbf0106 0x35440788730f16)) (q (w 0x1be4031813f0206 0x162427784ff07ee 0x14fc1cf81bb0a82 0x196c18e85e10a86) (w 0x1b3a096c8190ff2 0x8cc00241bb8cf2 0x14d40968754873f 0x1e2a096cc0101f2))) (q (q (w 0x1fac176822d0716 0xb042578323049a 0x1dc40b084e70b9a 0x6fc1cc851b07c6) (w 0x150440285d50b12 0x6fe2f085430a7e 0x18402e86730d51 0x50c0df438b8416)) (q (w 0x195433088210ff2 0x1d542c3881d1032 0x150440c80f9025a 0x20b207cc5e10a7e) (w 0x37418d412d81be 0xaf430d40d981b2 0xa4c41441bf8c02 0x13be02b83728733)))))))) (q (q (q (q (q (q (q (w 0x29ba27fc3531169 0x12244a045358186 0x150606e8aea8a7f 0x28ea2a1c2ed0551) (w 0x1044a74545852a 0x13a2021c0df0086 0x1a6c3494487890e 0x19a617283228bc3)) (q (w 0x5ea354c0f112cd 0x8b457746f98bc2 0x17e43544755856e 0xbbc17486a28d53) (w 0x14602881308ee3 0x1e2e2e483ff16d1 0x255a3d1c3f70b15 0x45c29847c18b9a))) (q (q (w 0x1f6e1a9889e822f 0x23da3f5c13d09d1 0x2e623fccb3f0b46 0x195c4fe4805899a) (w 0x10e41e78864901f 0x35438c4819896a 0x20862668b28903b 0x20a618b865b0c9d)) (q (w 0x1e6c3bc88050f51 0x29ac01a80d290e7 0x19940ba40d394a6 0xc2c59e489f85b6) (w 0x28662f28b9692af 0x13a2300c6010c35 0x292e5258419074e 0x107421f837b0201)))) (q (q (q (w 0x292c1c94a9f87fe 0x17dc2f988149497 0x172c3384aeb8516 0x15d418c894a8ce3) (w 0xaec300494b8bde 0xb6c332833e8577 0x2ca60c7852e8c03 0x16c42fd8a990511)) (q (w 0xc040ad81c09533 0x3e4144828b05f6 0x14f429d85a4967b 0x14dc479881a96d3) (w 0x2e5e30183929707 0x2962302c2f10c09 0xa3a5ccc5670a1e 0x1c3c4574bd58be6))) (q (q (w 0x1e6a5edc0f9060a 0x28c25efc6610cc6 0x1e74600c5f3060a 0x56c1434c038f0a) (w 0x5245aa4c0582ba 0x25e0708096980f 0x2f72604c5d50a3d 0x159c2954c0b8ace)) (q (w 0x1932606c5ef0a1e 0x1dca607c5f3060a 0x1462608c7690cc2 0x120c20c4c138b72) (w 0x28160708a04982b 0x175460bc50f0a31 0x30663b5876d1096 0x70217fc0f905fd))))) (q (q (q (q (w 0x3e417e41c181f2 0x1b8e07c86e285fb 0x158233fc0f90cfd 0x3e446e456181f2) (w 0x249e07c892691bb 0x216a4cac0f91329 0x3e44d2485b81f2 0x229607c88a4934b)) (q (w 0x2622457c0f9115d 0x3e44f3498981f2 0x27b607c89ec93cf 0x25da46fc0f911bd) (w 0x3e43e3497781f2 0x3607c800c8f8f 0x25ea135c0f904d5 0x3e4450497b81f2))) (q (q (w 0x87607c821c9143 0x5a009c0f90025 0x3e4559401781f2 0x284607c8a109567) (w 0x2ad2561c0f91585 0x3e45604ab581f2 0x26c607c89b09583 0x2b4257ac0f915e9)) (q (w 0x3e43864ad181f2 0x2a8607c8aa08e1b 0x26b24f2c0f913c9 0x3e459749ad81f2) (w 0x2c1607c8b04965f 0x2af243dc0f910f5 0x3e45db4abd81f2 0x246e07c891a976f)))) (q (q (q (w 0x23ba0aac0f902a9 0x255c3b640f981f2 0x206a477c75f0eee 0x30343954957947e) (w 0x56c393873d0e6a 0x38c1b4843e9837 0x307e33389a4983b 0xa12610c00d0e25)) (q (w 0xbac3514c2381da 0x12e657084b8984b 0x188a613c59f0c35 0x1b7a614c5cb091e) (w 0x1e32615c00d002e 0x1b32616c6e916f6 0x4c3704c2f802e 0x271a618c00d002e))) (q (q (w 0x8942a24c33862e 0x197c32e87fa8a8b 0x30de1178ab8986b 0x27244f34c398172) (w 0xbfa61dc667044a 0x4c6104c3d85b2 0x153c28d4c21802e 0x153c28e4c3f82ce)) (q (w 0xc1c19e4c4182ce 0x1c045c9892710f6 0x224e55088929887 0x2a8600680170d75) (w 0xb6c56986591125 0x18344ef48938bb2 0x75443d88a10e02 0xb6c3008881041a)))))) (q (q (q (q (q (w 0xbec43d41d58bb2 0x27aa300c33f0672 0x180416a89ed10f6 0x277e18c8b588c03) (w 0xc640e049eb91be 0x8fc09282b496b3 0x30e207cc0f90382 0x167c1264c3987fe)) (q (w 0x340098c2e988b 0x311e0648774985f 0x1872624c0c50ed1 0x152c28e4c45988a) (w 0x5740ac82669897 0x17bc18c8b72989b 0x313e15f888a96e7 0x215e32a89eb10ad))) (q (q (w 0x27ae2ee816b139d 0xcf2628c0bf1065 0x86c0e04c5385fe 0x37c54f4c558422) (w 0x2eea54fc5e50b96 0x70262bc5dd02d6 0x3e262cc313061a 0xc1419b820d042e)) (q (w 0x134c26d8a2a81f3 0x31542b7858a98b7 0x18bc1db82d711be 0x176430485510c5a) (w 0x176446f863098bb 0x117e2ff845e98bf 0x31862b3821b0b0d 0x30aa550c0131541)))) (q (q (q (w 0xbec0e04c2b8026 0x318e11c899085f7 0x31964c885c10f29 0x2814633c1ef02f5) (w 0xf1c1c94c6996ca 0x139c50683a901b2 0xd1425780f70186 0x28360c289c6868b)) (q (w 0x752635c1490f05 0x29ac39c41d58cca 0x60c6114c6d82b2 0x31be15a81c09847) (w 0x31c633281490c01 0x75217dc30105f5 0x2f120eac5d915a6 0x3b4376430186ae))) (q (q (w 0x30c18d4bc581ce 0x71419340b38166 0x31d61a1830098e7 0x59462c4c77883a) (w 0x7dc0cc4bbb9776 0x237c5dd4c7991be 0x1cee35e873a9777 0x17dc579898d1759)) (q (w 0x31ee2be806c975b 0x141a63ec1cf0499 0x1e9a63fc66107d6 0xc82640c6670cc2) (w 0x312c39c4c83948a 0x17546094c8582b2 0x1cd2643c0870a96 0x1ab417a4c85990a))))) (q (q (q (q (w 0x5dc0cd469b8d36 0x7340b146ad976a 0xc0418d873a976b 0x354388430186ae) (w 0x1c96392852e8e77 0x10e2644c98d0a55 0x17a41ff882d068a 0x97612e8c78868b)) (q (w 0x24da63ccbd10341 0x15ac295493782ce 0x2aa457884e89917 0x142a578c0df0286) (w 0x31fa646c66107ee 0x15c42c54c8f8996 0x237c31582111923 0x3256257882c9927))) (q (q (w 0xd7a64bc661010d 0x23e428d4c998776 0xd7a64ec51f1937 0xdc47c4c9f91ca) (w 0x99c47cc51f0a36 0x21c2650c5b30b6e 0x21c613282610476 0x5244f381db067d)) (q (w 0x5de00381769947 0xd7a652c5cf0831 0x4fc5d24ca782da 0x324e1f58c92974b) (w 0x2c3a654cc6d0e1d 0x2e82655c5730bde 0x26fc47c4cad8a1e 0x18c3734b939726)))) (q (q (q (w 0x246c6454caf8206 0x16e43068cb18382 0x125424e8c209967 0xf6c62a8c78996b) (w 0x2644632823f0a46 0xbbc6414c65830a 0x32de02e81009907 0xdca65cc56300d9)) (q (w 0x16cc28f4cbb8ae6 0x262c1a64cbd8b4e 0x6ee0dd85489317 0xcbe43d832f0e59) (w 0x142a396c313051d 0xadc3194cbf87e2 0x28f61668a3c9983 0x309265cc3651971))) (q (q (w 0x16e45d04c2585ce 0x2282661c5d5192e 0x322c0e04cc5841a 0x316414785c1047e) (w 0xfc455e4cc78bee 0x1eb4643860b07d6 0x92a55ecc971986 0x182407c4cc98042)) (q (w 0x30aa07cc2950c02 0x1cd2665c4d309b6 0xdca666c1591742 0x263c17f4ccf80a6) (w 0x27f2668c64d131f 0x27f6304864b07be 0xb6c13584f502e9 0x334e2308c2a82eb))))))) (q (q (q (q (q (q (w 0xbfa5a8c5d316a1 0x154c17e4cd58aa6 0x3366317833719af 0x5cc1af82dd1655) (w 0x152c28c851b0072 0x161a0b9c50f0baa 0x27942b3899319aa 0x336e595835e99ab)) (q (w 0x17545d04cdd82e2 0x2fee5fd851e99bf 0x2c32670c8b506a6 0x15d42954b0d8aea) (w 0x32b60b58cac99c7 0x246c0cd4ce58bba 0x1c040b5893710f6 0xb6c66e4ce78a1e))) (q (q (w 0x152c0b9851b0a32 0x1d5c3a785d50a1e 0x336c28c4cdd8ea2 0x143c5d0854b02da) (w 0x33544058cdb8baa 0x24e6056893899d3 0x23b22ccc22f0b31 0x94c4db84750b72)) (q (w 0x1c12476c5d50a96 0x32242974ceb83f2 0x27bc17d89c69913 0x33b614b8239030a) (w 0x27b416e82ff1619 0x31c614a8c70961b 0x22b2677c9ef05f5 0xcea504c6011412)))) (q (q (q (w 0x37c6354cc5998a 0x219c5da863298d7 0x27f41e08cd2976b 0x263c428886f0c9a) (w 0x1e1430485ef0baa 0x1dba1e0c7910f0e 0xc0c602498f96a2 0x334e0628a9e980b)) (q (w 0x17540b087db139d 0x1ddc405881510ce 0x2e4432647db8b96 0x2f1c41f82e508ea) (w 0x1f6c3b9883f8c12 0x5f435647db894e 0x28cc64346ad852a 0x172c1ff88b506a6))) (q (q (w 0xa5417d8a089467 0x26f42578c489413 0x15ac4f64b91953e 0x336e66d8c498b0e) (w 0x1dcc3b6884b044a 0x33c630a87070ed6 0x1e143c3854b19b5 0x28cc4004cdb844a)) (q (w 0x4d407f80d518ca 0x105466d82950c02 0x327c6424a33886e 0x2c0ac815f0e4e) (w 0x24dc5044c858c2a 0x201c3c6850f175a 0x321431c8a331022 0x314669841519ba))))) (q (q (q (q (w 0x28ce20a8cdd19e2 0x614675857718f1 0x1e5414a8bad179a 0x2e443ab850f14da) (w 0x198c3328811100e 0x18e430a84371466 0x2e464ec8ad09467 0x2e4e14b816b1725)) (q (w 0x33b409a8c510f09 0x2e4c40388011102 0x176420a8cdd190a 0x2e4c3ab488185b6) (w 0xb6c4408663100e 0x220620a8a330bb2 0x1f6c674883f1029 0x306c2f2812d094e))) (q (q (w 0x29fc66e8cf1018a 0x4b620a86151102 0x33a466d80f91029 0xf0407c88248fb7) (w 0x337460d812d0fb6 0x105430a888114fe 0x282466d878c825b 0xadc16e89ed0c66)) (q (w 0x306c67880c5025a 0x18544408a7f19ba 0x224c403412d882a 0xb6c14b8b931016) (w 0x29fc66e812d0bb2 0x4b630a84151102 0xd7c1da83bb0f59 0x143c5d0851902da)))) (q (q (q (w 0x1e743cf854b0baa 0x31821e0c7430f4a 0x246c67147ad8aa6 0xf023edc5ef0382) (w 0x163a1e0c12d082a 0x143c3cf483f8aa2 0x152c3a1816b0a36 0xf042ec812d0f3a)) (q (w 0x1d7a1e0c12d0f4a 0x4b41e08bdf12c6 0x1e7a1e0c12d0f4a 0xf042ec879d195a) (w 0x4b43d2812d0e86 0xf062a981c0825b 0x16e43068aab0882 0x75c2c348818c62))) (q (q (w 0x7d42c348938aa6 0x15c62b885849413 0x32e2504c1ff1411 0xc445ac4a3382f2) (w 0x183455581c096b3 0x31643714ba18b72 0x295e2538a5697bf 0x314631685b917cd)) (q (w 0x30c2126c7470499 0xee43dc474789a6 0x62c3964c618c5a 0x31e62ba87048e5b) (w 0x104a396c5f70e59 0xad4054c0a908de 0x22fa15ac23f11d2 0xcc50f4c8586a6)))))) (q (q (q (q (q (w 0x20de11c8836943f 0x318a5f6c45317d9 0x195c5284c638526 0x2df632f8b7c94a3) (w 0x2d924bec66112f9 0x178c4324b658bda 0x23ce2e488f2993f 0x2812410c1471041)) (q (w 0x57c6664a058bda 0x2aae2fb8aaa995b 0x306246cc34711b1 0x8dc04b4c198c2a) (w 0x75614b81d4812f 0x1a0a57ec5d115f9 0x17b460e46838ba2 0x317632a8c5c983b))) (q (q (w 0x1802651c1591945 0x197466a4601852a 0x21c65698870999b 0x32a33fcc4d0cfd) (w 0x174459a40cb8b9e 0x242e2e9890a966b 0x53a50bc5ed142d 0xa5c61d414f8bd6)) (q (w 0xcbe199832e9877 0x2e4a199c5a71941 0x17f41374b938bba 0x31362e4861c84df) (w 0x10a54cc5bd1531 0x96412e40438bda 0x310e14b8c4284bb 0x5d2001c00318d1)))) (q (q (q (w 0x196407c41758cca 0x31a63308c9281f3 0xc021c7c5e3071d 0x175465643018686) (w 0x25e20380969927 0x1f020eac2db03a9 0x52461d47c1859e 0x328614b8ce69877)) (q (w 0xa64ac5e91929 0xc4450840038bda 0x110430683c0995b 0x18c08243c18c62) (w 0xa3a66ac13f19a7 0x13ba66dc5b10b7a 0x2f345798c6507b6 0xd4c609863498cb))) (q (q (w 0x15ac46f4c1388ea 0xd7c1f88b2b0b0a 0x143c589851902e2 0x33762a586610bb2) (w 0x18244a58cad1325 0x2894437494b8caa 0x32b606f8c94944b 0x141a671c1fb1819)) (q (w 0x237c4384ce787da 0x22d4609841a99d3 0x1cca609c5cb07fe 0x2d1428c82571742) (w 0x17642fb850f1626 0x1c0c3a787570a96 0xa7c2e583ff0ea2 0x1cce096831d053a))))) (q (q (q (q (w 0x238c0a78a330c81 0xed41af414f895e 0x3241608ce099d7 0x53e176814e99c3) (w 0x21c676c5b11915 0x106446f84751412 0x143c28c835311da 0x1d32678c54b0baa)) (q (w 0x143c28c8353182a 0x152c2ea85cb07fe 0x2f9a60ac7510e9e 0x76e2878b1303b6) (w 0x2f9e2a585d50ea2 0x23b45f38cf10ea1 0xffc3a78c150cc2 0x4b2476c7030b96))) (q (q (w 0x2f9e28785d519c2 0x22ba476c8ed0ead 0x1eb632a89930f5a 0x305662a81b50fb5) (w 0x2a6c1888a5909a6 0x182432a89930ace 0x33c40ad852a99e3 0x23b440585670bde)) (q (w 0x7042a987ce99e7 0x264c044831118aa 0x16cc476880b0caa 0x27ca044ccf302be) (w 0x331c3ca80d506ca 0x57c4d047cf830a 0x22440047ad8f5a 0xa3c172864099e7)))) (q (q (q (w 0x14bc03685c10ac6 0x238c21e836501aa 0x1fcc67ac4af0bee 0x33de2f283ff030a) (w 0x33e63ae814f0ed1 0xffc3f9814f0f09 0x4b467988ed19ee 0x11d40a38c8c829f)) (q (w 0x115466a841b0dea 0xffc21b8415018a 0x4b43b5814f0b96 0x1f3c67c414f9002) (w 0xffc6788be70eee 0x143c49b8c93025a 0xd7a3e7c14f11da 0x1f3c3308abd093a))) (q (q (w 0x143c589851902da 0x23b4096831d082a 0x1f3e0a7854b0baa 0xc9c10389030b1d) (w 0x92c0b08c4a97cf 0x304c20e82b706a6 0x152c2ea85cb07fe 0x1b5a0a7c14f0192)) (q (w 0x53c3b6441d81da 0x1eb4405414f8f9e 0xf7c2348c308f9f 0x1cac5598c5d160a) (w 0x202c5af8aad0caa 0x176411c87cf0a22 0x1f3e2ec8ce887bf 0x120c556c3ff15e1)))))))))) (q (q (q (q (q (q (w 0xf7c04487f50f0a 0x2260a788ed025a 0x4b40448b570fe5 0x4141bd88e28113) (w 0xdee1ff8143116a 0x312c1a980bf1169 0x23b4044814f02d6 0x237c50d81c08113)) (q (w 0x80401543df8bb2 0x35437a828507ee 0x4140808135027e 0x8444be81a100b6) (w 0x2d8414983df02fa 0x172c20d84750cc2 0x2241ff80bf0e4e 0x80609688ed029e))) (q (q (w 0x57c39e85671389 0x4e441946f582b6 0x8043c2812d138b 0x2f445db4201817e) (w 0x244e0dc856b1226 0x4c00b800d06a1 0x16e44db8c691437 0x330c66f8495093a)) (q (w 0x1984100816b1926 0x226476814f0112 0x53e2dc85ab0c61 0x2eb2100c089100d) (w 0x2243b94ab38406 0x8042ea850f19c2 0x258c3fa4af1825a 0x2245788773160b)))) (q (q (q (w 0x21dc559828e96af 0x92c12882b7045a 0xd4c23a89cf02c2 0x2241ff88b50836) (w 0x6142fb8bcd0baa 0x2bcc1b289f301aa 0x2fc2e5820111da 0x2044044877316ae)) (q (w 0x2e343c348778112 0x21dc0448af10ee6 0x13fc4f5412d825a 0x2fc4768201025a) (w 0x2352044c0891022 0x4b6418863b150a 0x80624b849f1541 0x13fe25384af11dd))) (q (q (w 0x21de2538c0112b5 0x2142342c6850d45 0x15ac2c648d5961a 0xcec10988a091db) (w 0x2a662578a9891df 0x23f42728a570eb5 0x18243da843494af 0x78431644358bae)) (q (w 0x10d43ad8a990c62 0x3545ef8a5708ea 0x1d243a085d701fe 0x22418e829f0e06) (w 0x101447144358bca 0x1841f2837d106a 0x23543ad87b58bca 0x13941d484e708ea))))) (q (q (q (q (w 0x1d0c2eb8877020a 0x1d143a987030e92 0x1d0421a8089086e 0x21de10a833a886b) (w 0xa2a21ac13b0869 0x2562471c15d02b6 0xb04191824f05ca 0x1d0c2e680ff01aa)) (q (w 0x25662fb829f0e7e 0x256452bc6630ead 0xa3a21ac741086a 0x4ec21a4959845a) (w 0xbec0c58958886b 0xadc16e89ed049e 0x154c3ab4a998bee 0x230444a4ab39646))) (q (q (w 0x2acc15b81e10646 0x1d0c3a68bdf0936 0x35447180890e92 0x1d5a460c5f7053e) (w 0x10d4460874d0cc2 0x1d0a460c0ff0e82 0x1d22460c8c10272 0xd642904ab38112)) (q (w 0x336a578c5d70aae 0xcec31888a10316 0x10d621a874c9143 0x18c4450815b19b5) (w 0x5740ad828e9143 0xc0c2fb88a11532 0x23bc49a48a181aa 0x1c0c332849b0bae)))) (q (q (q (w 0x1b945bd875696af 0x93c41e8137094e 0x22841818b57056e 0x4042eb849b0cca) (w 0x1cfc2e688a101fe 0x524332849b0bae 0x1d044608ab3086a 0x2286475819c886b)) (q (w 0x21a20fbc1f70381 0x17dc39448c18ac6 0x7740cd4729830a 0x16f419682fb0c5e) (w 0x61414a8991050a 0x1ab44f6432d8c02 0x22041128c6505ba 0x199424d85f7052a))) (q (q (w 0x2a141778c4e8d5b 0x16742028831049e 0x33d453d83a90b46 0x29ee2f285cd095e) (w 0x1da43bb889d1101 0xc8a44ec5f70e0e 0x8b409c871917d6 0x2d5e1608ab3849e)) (q (w 0x6142fb889d0b9a 0x12bc42e489d8f5a 0x1c3c3cd87a91102 0x22763d685f7113a) (w 0x6142fb85cd1565 0x230c4878cc69567 0x50c25784e707c6 0x2acc38387690eee)))))) (q (q (q (w 0x33d2487c7ad030a 0x1e6c3d485cd11a2 0xadc48785e50ebe 0x22760c287ad113a) (w 0x17340c285f716ad 0x2274559c773121f 0x29ea44ec89d0f4a 0x12bc53c8cf5068e)) (q (w 0x101409643478bca 0x12bc1d48cf50b3a 0x1d843b487770286 0x179432a890f0ede) (w 0x5b44a8412d830a 0x4b45594a7b8a1e 0x250a096c435113a 0xb942b1806d0a46))) (q (w 0x33d42ce88310c76 0x29f44a1c5f7095e 0x4b43cd85e5030a 0x1f82096c435113a) (w 0x50c1a380ff0e76 0x175c44387d30f2e 0x614044812d0b5e 0x12d886a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1491011),(1,161634048204819),(2,25994340335139282386731012),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(14,2213753418328215461893),(18,287222038604079872274119933958),(21,62871669684270893737582734),(33,47832446869511),(40,67102983902946036691419280),(53,11275468937),(54,130857387475110),(59,6493974569610130817159),(60,633898146713231507827038060704),(64,129757741613093),(67,9445872513900143747292),(68,16979255381),(70,1153061708313116883),(75,391843405895991315),(77,14227628085),(80,4362526773),(83,9335065929974743187604),(84,117661972979867),(89,1842018981268070406),(92,15089819494550180372486),(101,563003285440069692),(105,9335007370533190148242),(108,1842020080779714564),(114,9445818463005751771311),(124,77078355922232001378459810),(139,418867754385711137),(141,633901773896676258801437016076),(142,436899743134810124),(144,1130525566757953671),(145,4612122900578739322892),(150,5132021625728952735346889916334100),(166,77380587521266241387331744),(167,1153060608063275196),(168,38387748641262869798314016),(169,68725987065941),(170,631425893670518123384773517474),(171,3911155649472792985666),(177,160531650748420),(185,5192923329041010089933932728844456),(186,5132014198391870860210784898973858),(187,1026919682631049351),(189,161631296610310),(200,819750800968704134),(201,1035927981531652230),(214,1806001728584532012),(218,77380144857956366622785709),(221,4021867631414518071340),(223,563013732343963701),(224,102266259734690),(234,9335065917328211648672),(237,73753182900152591254454440),(251,860289795288826018),(256,1139532216055480488),(260,35738154803217),(263,7674633757517434462344),(270,869296994543485073),(272,9445872508950126370961),(290,100067639189659),(293,32988905898004),(294,6450093489299273714086927636217892),(297,9445872508951536042172),(302,5131922579947303091869184766943368),(303,8781690634858510205062),(304,846777897163456660),(309,5192923325110599020957758645354656),(311,38388006882171852031696951),(312,34088551759894),(316,2147647493),(322,855785096552431766),(326,46732801212438),(337,531458295094239270),(340,4362584124),(344,9445881516149381390512),(345,9076897086833086128283),(346,41543324348218522390642658449754120375),(349,563013732344012859),(357,68727261798450),(368,105565801316527),(380,38085074311363111413989420),(381,869299743725289634),(382,106115691282594),(383,1148524020670759074),(384,172883050861796549953141185683302920634374),(394,77380661335251488196714671),(397,1842008532686258180),(406,42540427918931593564177393367647535254),(407,636375536251859229494211821730),(409,9113723013287768400036),(416,80273342496835),(418,38387305919408949462474773),(421,887298196832829572),(422,896305396087570564),(423,950348591616016516),(424,124804368744580),(431,116561924366468),(432,125358017388676),(433,125358554259588),(438,609136020754362200886062203014),(441,117661570228358),(442,126457663250566),(443,126458200121478),(445,4685909891720541642772),(449,44534851698708),(452,4990022473165680938140083596443780),(453,19949084011750378241654793),(455,572017629976780822),(457,15053020595190753755202),(460,9076653868811761819798),(461,932334193106534532),(463,212945636025596127444004290564),(464,986377388634980484),(465,119860593524899),(468,53332622811168),(480,633901773675301922483006193826),(481,130303671771268),(495,77380587498728999716487330),(496,4612208489316181753924),(521,981902380739747986),(526,9371770231199187894398),(527,50583239688212),(534,990910679573102740),(538,76473081297127646855348244),(541,51682885550102),(544,1153060608667254972),(546,14966907031),(548,999917878962077846),(551,4026982453),(558,522469789684899860),(559,4612109407376003186714),(566,8389140542),(568,69827377504311),(579,53331683287072),(592,138553499295956),(594,213312571277356),(604,17614218290707897049534109230584750124),(605,91813382119446),(619,9445818463005819019433),(631,117661570228375),(636,9445872510601273245907),(639,76471199355393227235000372),(641,1777731),(646,3309667),(648,15436906723),(651,604186376475677435718452682900),(654,129757741613220),(657,130857387319462),(658,5071206587893929989214439466221718),(662,572025879535558743),(664,32989040254996),(666,262470492295739762522475110406),(671,8389402718),(672,5838733319),(673,69823350931511),(674,9445818439364641104032),(676,200118431744044),(685,9003042556543501705380),(686,1080994217999302828),(687,1135039063399170220),(688,77380550699847784177467564),(690,201218077605934),(696,9445818463005819134127),(700,1144046262788145326),(713,68725651431484),(714,680108418610380838),(716,522464290046140469),(717,2435177404754204606468),(752,1328620168083259436),(768,77380587377132908953485472),(770,572022030170808375),(771,9076798003793396162710),(777,9408974517204422500559),(793,46733271162933),(795,9408812373322977894598),(800,69826371108926),(801,572010484829003831),(807,1153061708313116862),(808,5172633490890096238072543470485671),(820,105007723020320),(821,9445872495206566863053),(823,1751936540138848260),(824,53332018872340),(825,1769950938648330244),(826,1787965337157812228),(827,4612100396326712680468),(828,1751958533056086060),(829,1823994134176776196),(830,7748447747163028619411),(831,74357940746170613403664532),(832,9445818464105129156777),(833,563009333223759925),(834,1211526577771626540),(835,423386197419933718),(838,981901280825409620),(839,9445800424966601416864),(840,3186983),(842,3252519),(844,3350823),(845,32038895686787773938122796),(846,14499618272979467206722),(847,1783483730447679532),(848,14794766178158820032578),(849,1819512527466643500),(850,1842030525603495980),(852,1013431976379195575),(854,2821376423251917830121345891154767753472450722),(857,3350847),(858,8389320789),(859,14942340130748496445506),(860,14610298737421724516418),(861,92368775725188),(862,3342435),(863,3219555),(864,76771438557433324471173196),(865,80273342496875),(867,125354124558468),(868,954843394345042004),(869,864771401797632064),(870,1134987379439861884),(875,1143994578694602878),(877,131951194325124),(878,963850593599782998),(879,819735405523927094),(880,126453636186244),(881,8523251547150365327510),(885,77380661308244735987212496),(886,1008886589873487968),(890,132506654630014),(892,3910970977696532979718),(896,1031430430090764457),(898,1071983720276615343),(900,1342316552),(902,77077913200372033191690400),(904,1148518522240155798),(905,810728206269186100),(906,69823657410009289765077124),(907,9445872508950864920789),(908,4362256404),(910,36876591452319024235061298),(912,131406002446470),(914,9076838540038198575238),(916,8523413693229625057414),(918,1040432131183337622),(920,594282855571058041966338416809),(921,1139512421825306709),(923,9445746396616225054880),(925,1148518522240155671),(931,1148544363783635148),(938,103915861745684),(945,19275956037725488262696618093675855876),(952,14905541226988472623148),(957,1148533915738488982),(958,1040455772025577638),(965,563017029469773901),(970,1040455772025577641),(977,77380144857966263972266129),(982,9408979020804250853545),(984,9445818464106740195533),(986,2576128492272010149857897312960521),(988,633901773896676373164203933900),(990,9408969986663807099028),(991,1139543212245663940),(992,8389304373),(993,522450545815232532),(995,77075810226508334890238102),(997,15302557813),(999,76471347307691621823561876),(1005,77077544414110445611589794),(1013,53332488618049),(1020,53332018733109),(1026,140204712927415),(1031,9408979023552627589310),(1036,4686036009552672604239),(1038,10133970964),(1040,1148550411231920273),(1044,9408924975959052632247),(1045,572025880072405054),(1046,531476438915391510),(1047,68725181653069),(1048,69825297276990),(1049,47832447057940),(1050,2393586804932303177377161226502148),(1051,959367338091946117),(1052,73752924623210965724594325),(1053,1013432525396541492),(1054,51682885394454),(1055,9445872508950126633136),(1056,9408839395470833500310),(1057,572025879938170940),(1058,1031424932129874068),(1059,5570568245),(1060,1035932930072174726),(1061,130304208502836),(1062,130306355986516),(1063,1134995625105686592),(1064,9408979022452780179644),(1065,9445723850024745402452),(1066,12950091770787864870978),(1067,77078356138423477673042082),(1068,1148557007965921461),(1069,77380661380308377741394082),(1070,14831853662),(1071,65288635762665729982890036),(1072,9335137994716412084412),(1073,7932955736241568268438),(1074,572025880072536158),(1075,46732935602212),(1076,572017632124526614),(1077,6510256196),(1078,1076465322825850998),(1079,9445881522748867313852),(1080,73751411801025943365296276),(1081,9334917261701163778102),(1082,572025878461554743),(1083,77380144655278989490118816),(1084,69827377872958),(1085,869296994543542434),(1086,30240126828564),(1087,30240126607365),(1088,42540427923887284501313768214396068002),(1089,9334876759545986842757),(1090,1153060608666992819),(1091,139104663273524),(1092,69827176415294),(1093,262470492037476332793191841836),(1094,77078356138432821710004386),(1095,7932928714643804070023),(1096,9002970478057333629075),(1097,9445872508952139767981),(1098,9076626847213796114495),(1099,9335178524913699397813),(1100,9445872513898734166197),(1101,16913301621),(1103,626466576952146184164456439976),(1104,628946084324621559075515433096),(1105,122602056712224),(1106,105015844151461),(1107,9445872508950931939516),(1108,571992890495336480),(1109,1071983718196240553),(1110,7010591510958125162646),(1111,1148522920622260386),(1112,118210453495989),(1113,1040457422433755271),(1114,47834460618772),(1115,572022030372397118),(1116,9445872508952140095696),(1117,9335052421375286984858),(1118,77380587521269540660576461),(1119,382843355748802580),(1120,1076430136238858262),(1121,9445872508950126370985),(1122,4685909891719199383574),(1123,7932928714643804045462),(1124,968375085894385718),(1125,69827377766453),(1126,571992890495352870),(1127,74357940935341591244529842),(1128,522463190534496276),(1129,33551602609416438540681262),(1130,77078356151939224357576866),(1131,9445881522749001547998),(1132,32039670540121858879045636),(1133,77380144799411771899838671),(1134,76171329727819428086251716),(1135,1139514621721690274),(1136,522450545815232548),(1137,1107986675685154966),(1138,1139536614974398628),(1139,531458844581601318),(1140,75566866777478066511241399),(1141,1144046262788145329),(1142,9445818460257039810735),(1143,42540427918928269018182463084981125265),(1144,572010484829167686),(1145,69827377856604),(1146,76473634987712128990462130),(1147,53332018872373),(1148,9003042556543971393685),(1149,1153054011731607725),(1150,572010485164728385),(1151,1148555905367113890),(1152,572010484829044791),(1153,114905475416096),(1154,1067421839351775324),(1155,604183958513105492054295412821),(1156,9445602263833815408807),(1157,414377898519330836),(1158,1148557009375502556),(1159,8523220013698716704788),(1160,4612235521359776161861),(1161,596756922297770343573958787241),(1162,81919790981188),(1163,9002857885867559002276),(1164,116561924366501),(1165,1040433780048076967),(1166,1076465322825826422),(1167,1148555359906676919),(1168,563003285440045109),(1169,77078097897519442973646995),(1170,4612208495363965493268),(1171,869298644079460514),(1172,9445759892569552494608),(1173,563000536661000252),(1174,563017031416119361),(1175,4280027468455894876180),(1176,53330676531248),(1177,46732801359908),(1178,11275468809),(1179,1139536614974136489),(1180,887291047993581650),(1181,262463237744553761983627837444),(1182,4280081520999218651204),(1183,53332622876704),(1184,6510329948),(1185,69822218338743177586679895),(1186,887272904441110610),(1187,30238717313031),(1188,7121298999747529801873),(1189,9408979020804250837154),(1190,531454996156563478),(1191,4353823453049633685526),(1192,1031448573777313925),(1193,9335065929974743187652),(1194,29139205685253),(1195,138546250604636),(1196,9076653868810755031091),(1197,1144031964371361887),(1198,75566940623001156706558099),(1199,1148553160883421371),(1200,1040437078246555702),(1201,53332153114677),(1202,68725181423666),(1203,9076811516241478590614),(1204,311992929939422362203222278210),(1205,1148524020133961878),(1206,1099004218328064164),(1207,9002984003701568995476),(1208,8389140528),(1209,68725315903541),(1210,1153054011731583152),(1211,633883637795502616463772221585),(1212,116558367203460),(1213,633902376256405123706014400657),(1214,1139543211977056432),(1215,68725181661237),(1216,631419243840446821342454792354),(1217,74357239914028594649227462),(1218,9408965501208202059959),(1219,9445881521099733999806),(1220,9445602263833815302289),(1221,609126650177158998776142250116),(1222,1144046262788087982),(1223,445695290734148685590870769719),(1224,8523224525002509721750),(1225,1148557009375518910),(1226,77380144655277889709949088),(1227,9445746394417134698656),(1228,77380144799408473029337248),(1229,9076838540034976899143),(1230,9076626847213796245527),(1231,77380144857966262831538351),(1232,9408924972110828724393),(1233,8781505959783715618961),(1234,77380144655275140729553056),(1235,1040432681274720431),(1236,69827377725500),(1237,626473226745152857424285311111),(1238,76472859994754360032903313),(1239,9408708773487305965734),(1240,631425893670518123384370798754),(1241,16913170549),(1242,9408924972111030050985),(1243,9445872513900143747260),(1244,1108012517093875847),(1245,68725181661204),(1246,51682885673015),(1247,1022420481855627428),(1248,1022418282630906004),(1249,8389402704),(1250,47833118334996),(1251,8523251547150365376678),(1252,77380144655275690485457056),(1253,8523224525002509566087),(1254,9261364533069014925476),(1255,1099005318040944804),(1256,8449437547608159715461),(1257,9076626847213997645974),(1258,9445818464106471612592),(1259,8523251547150365401238),(1260,9445872508951535780027),(1261,74357940935336641697374386),(1262,1139534415481462938),(1263,1153061708514443439),(1264,77378373727311667563593878),(1265,77380661263193894158614688),(1266,9408924972108614082722),(1267,77379554359465331444252834),(1268,1135039063399170237),(1269,1040457421158785193),(1270,1139516821281816738),(1271,9334921796642577686697),(1272,1108016365720871110),(1273,47834460635158),(1274,1135007166018068534),(1275,633902378211998707192077582498),(1276,5192928284428424143503154749046957),(1277,9002857885867424759941),(1278,9445881522749001294014),(1279,1787965339640979460),(1280,7121289990348714803263),(1281,2147549189),(1282,47832917008403),(1283,64875347238931),(1284,1153054011597119655),(1285,69825498669088),(1286,8523251547150365376681),(1287,1148550409084174481),(1288,633901773896662832675353378978),(1289,106115690905654),(1290,9002880406064719110308),(1291,47833453936695),(1292,69826371084375),(1293,124809201172684),(1294,140204712845505),(1295,13221855373),(1296,8449437548707872800916),(1297,1153061708312879199),(1298,77380661434362020106969276),(1299,8117540287063797440645),(1300,222655533981702),(1301,981897982156210240),(1302,69822679752751),(1303,1144034165945630846),(1304,9408979023552426025150),(1305,127001042673703),(1306,9408924968810079289520),(1307,563003285440167968),(1308,138546250604604),(1309,9445602261634725052576),(1310,311998672742776795077575876654),(1311,68727262240860),(1312,563013731270230075),(1313,9408965508355497582782),(1314,572024230804594735),(1315,68725986992195),(1316,572022030170726447),(1317,67792980807017341212286395312805265440),(1318,9076798003793396162695),(1319,73751559392992931148497044),(1320,9408979023553701355727),(1321,1139516820879220884),(1322,9408979023553701462238),(1323,141304224293032),(1324,1148548762367180998),(1325,77077913330981370322133154),(1326,1153061706366836926),(1327,4612208486566060204064),(1328,563013731270271035),(1329,15053034108739421585474),(1330,1004420927289540672),(1331,9445881516150924902576),(1332,119687567288490562035482690),(1333,1139516820879220900),(1334,1157525168114368566),(1335,262470492037476332790708486148),(1336,9002857885317668872340),(1337,9076766462650871070886),(1338,968378385771675814),(1339,5192923329947630627136762545610900),(1340,69826908086366),(1341,1040457422299537541),(1343,141295700901952),(1344,9445881516150925017278),(1345,134702322122836),(1346,4686022498754461556768),(1347,572025876515348512),(1348,1004420926618452022),(1349,108312969494662),(1350,123314344747334449559617602),(1351,125358956986572),(1352,631425591586592153365460287678),(1353,4612208471721847963684),(1354,76170185763930494244798588),(1355,74357461157846294518218887),(1356,42041521081218391677822404024466841620),(1357,9445881521099398504670),(1358,9408947493956987895931),(1359,47834460512276),(1360,119860593524904),(1361,32947139699609123953328172),(1362,224307821789230),(1363,563003286044188704),(1364,47834259308599),(1365,1085494518957400239),(1366,3579082729299831693367),(1367,981902380337037398),(1368,9408947493957323702462),(1370,77078097884006443927306402),(1371,9445818439365111021713),(1372,391858251249369095),(1373,1148538315999994054),(1374,5192923329040936284947637360558249),(1375,68725987065921),(1376,1026940575633998021),(1377,604183655986736918782690312340),(1378,77380661402830224773333190),(1379,122408425186410819356295234),(1380,119688342092277903713206338),(1381,572024230267830327),(1382,1148550411634393254),(1383,77078245480477032680317118),(1384,1085473625552068770),(1385,1098981675520925859),(1386,1144046262788169905),(1387,9297978721614351212598),(1388,968379483134885942),(1389,131956026753228),(1390,7859209291242790887558),(1391,42041825443638678169279933591151755396),(1392,2576128490155799620174094440783916),(1393,9445881522748665798861),(1394,9445881521099734130863),(1395,604181540181999570305777287332),(1396,125356742189110),(1397,6789226075724599967870),(1398,2398355982998862823446),(1399,32988906012692),(1400,9335083949870810767524),(1401,1040457421293019305),(1402,631422266524079377970911060130),(1403,130307430326404),(1404,569507430690105025281710424198),(1405,7674638256168252850309),(1406,563017030878896181),(1407,131407076188294),(1408,53332622876737),(1409,571992890830938144),(1410,1035951065436692533),(1411,76473782561672966145056988),(1412,9408852905718483189922),(1413,959366236768223379),(1414,9408979015304142626978),(1415,9408979023553500029150),(1416,9003096601389706944685),(1417,1099008066954502308),(1418,572025878461734974),(1419,100616589467780),(1420,9076770979996407218326),(1421,959366237707739270),(1422,423386197889835030),(1423,10810269458237556883522),(1424,76773910812999653366964319),(1425,9445872506202488479932),(1426,436899747497435168),(1427,563003285842878496),(1428,9076838540037124972679),(1429,1153060606586691772),(1430,51682885484599),(1431,633901773896676362166604251298),(1432,5839020087),(1433,68725181661252),(1434,563000534513369133),(1435,5704802357),(1436,77380587633871627650441309),(1437,121510263562405),(1438,74356059178275094828253334),(1439,46733606690866),(1440,34088551882774),(1441,75566940623003906559590578),(1442,1139536614974202029),(1443,9003002018649834406021),(1444,6510313552),(1445,3557031958),(1446,53330676203540),(1447,114903663280136),(1448,36876591371247083512586293),(1449,64877025083411),(1450,77379554490089514397761696),(1451,74355690162291986120744980),(1452,140200551743650),(1453,47832446959624),(1454,47834460618805),(1455,77078356151936474907336882),(1456,9445872508950931742893),(1457,531476438915366931),(1458,47832447107091),(1459,69825498636355),(1460,531488534885449778),(1461,103911633887282),(1462,51682885427238),(1463,17047142519),(1464,14362787959),(1465,1148555359436914863),(1466,869295344739205270),(1467,9076798002144061571207),(1468,1139534415213011140),(1469,76473450434700800018350225),(1470,1148555360443572417),(1471,53330676531260),(1472,563003284097843253),(1473,1134976932871233628),(1474,9445881516150522241214),(1475,999917878961823879),(1476,999917878961578119),(1477,69827377725505),(1478,46733606707253),(1479,1040455223477985427),(1480,633901773564567400001813487778),(1481,8449563654995467215017),(1482,1153061708514320574),(1483,123315119627687931564097602),(1484,1148550411634647238),(1485,633901773896676373163666931885),(1486,1022438075987951764),(1487,9076838537839242788999),(1488,626473529050466815860840693922),(1489,73752924623208216341545092),(1490,4362256401),(1491,47832447057928),(1492,4686035998007800373303),(1493,562982942461566996),(1495,1008926177124515936),(1496,2150170653798360943369593620054020),(1497,999917878961954963),(1498,1315097824127787012),(1500,69824827506767),(1501,626471411400879405884952092834),(1502,9076838540038265684103),(1503,1040455773166313607),(1504,119687567288493311217205314),(1505,201218077605937),(1506,1008906931979452512),(1507,47832917008437),(1508,9076901570639759335590),(1509,1062975421309165732),(1510,1071983720276615337),(1511,572025878663061566),(1512,117661570228361),(1513,130857387212871),(1514,9408695262138332397718),(1515,46732801130504),(1516,12684025909),(1517,1148522920622260288),(1518,9445881521099197178046),(1520,8302034738402198470798),(1521,180241),(1522,116561924366485),(1523,633898146602046584692788396064),(1524,4353854987594686193683),(1525,9076622340864583655447),(1526,1139534415213011077),(1527,563013732344225877),(1528,1112492474403037348),(1529,1652879341253935148),(1530,126457663250599),(1531,46733808074805),(1532,572025879938302012),(1533,73752924623199410583937044),(1534,572010485164728400),(1535,262463237744594295481530769412),(1537,9408979013656820318262),(1538,1107991623554752675),(1539,77379554490089514397761729),(1540,1139536614974324900),(1541,9445881521099398504638),(1542,1148550411634647206),(1543,9445881521098123124919),(1544,1157564204535513140),(1546,348491517758056674542501813002600841552034),(1547,1099008066954502340),(1548,139101375725620),(1549,1335422),(1550,47834259185671),(1551,72846082535909922618753184),(1552,981897982156111924),(1553,855785096552456327),(1554,14905446628856175190060),(1555,563013732343971891),(1556,68726725189692),(1557,981897982156128310),(1558,626465670147101002701392494608),(1559,1135026966690889852),(1560,126458468614348),(1561,9408879910273146044582),(1562,141304358510688),(1563,391858251249393671),(1564,123615875171906914477318165),(1565,8892344059559182409890),(1566,9408708777335999340706),(1567,9003096601389706879145),(1568,1085493417432424617),(1569,633894518238546095172650008724),(1570,4612208486565724725284),(1571,1135006070466060309),(1572,5192923329041194566371423450169506),(1574,68727664771132),(1576,5192923329947888922090038879420584),(1577,633902376256387104910129512608),(1578,1085469776657326242),(1579,1031427681043259561),(1580,105015642783906),(1581,1148540514217754688),(1583,77380587633858429484122274),(1584,633901773896676373164203933905),(1585,1040432131384615062),(1586,596756922851208694582801146018),(1587,161632437460998),(1588,5132046384833039917103665514881186),(1589,7121262956101197553687),(1590,869295345544487036),(1591,619027450555899340452879679642),(1592,9335065917328345866402),(1593,292766964148117536),(1594,32039855016569794759639046),(1595,2353021984515889526955898558365702),(1596,1148544913941913775),(1597,8892398123647311069350),(1598,4280135550448905371693),(1599,76473450434700800018735264),(1600,1157557610485874752),(1601,4686022498752313917487),(1602,887255859863134228),(1603,9445872508951536042180),(1604,76775866424604137023193254),(1605,9076883578784056729766),(1607,9335137992517053178016),(1608,77380144848943670346776751),(1609,16980418723),(1610,572010484829167638),(1611,9335178533710396661980),(1612,121510263562372),(1613,73752924623208215871783044),(1614,9003042556543971393668),(1615,69827377872990),(1616,76473081517817778801025186),(1617,9445746381770670342309),(1618,563000536661114948),(1619,8449563661043385049253),(1620,824258248550875200),(1621,9408979015306290381007),(1622,572010484829167671),(1623,810727101253812246),(1624,609139345632452554493869236386),(1625,626473529050466815860102471842),(1626,9335065932723052249140),(1627,1476558855),(1628,127004733988935),(1629,9408915964910768808070),(1630,135805055565988),(1631,77380144799410672119685280),(1632,103909553528885),(1633,9335137994716412084388),(1634,42540427918928269018182463085450903712),(1635,72846303851796762539081878),(1636,270245116042616837),(1637,1148540514217672758),(1638,9408979020804250935458),(1639,117661570228367),(1640,5192928284428645743144262272819362),(1641,2147647505),(1642,4362240017),(1643,9335137999112310874274),(1644,42540427933790804815425656035294445730),(1645,1130507972356915350),(1646,626470506182461410584500281506),(1647,1139543212245663908),(1649,9408924972111030116527),(1650,9335137995816191828137),(1651,77379554490089513927573649),(1653,116562259910788),(1654,9261351019521152245926),(1655,76471679394125893476884642),(1656,77078356138428425877921954)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720568,get4 s2720568 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720568 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e540b083db1141 0x8b42e0852304a2 0x57c5974347830a 0x160456a489d8b72) (w 0xd940ce850700da 0x20f421f805b094e 0x1ca22c0c5a30202 0x17dc2e083471372)) (q (w 0xd441a68794868f 0x33541fb86e68f2b 0x1c1c0c28cc71186 0x243c3b9881d0cc2) (w 0xa3c48e8892903b 0x1602449c5f7198e 0x224c06a80ff026a 0x92c116859f02c2))) (q (q (w 0x198444082b7049e 0x1e9440281850bee 0x126c38784dd10e6 0x17942e680890f2e) (w 0x4b421a881d0ebe 0x221c5ab8796825b 0x22409685c70bae 0x4b621a81850bee)) (q (w 0x1a8a2c0c233049d 0xd822e3c2b9058a 0x16bc19646a3876a 0x3fc06a89911532) (w 0x180409a82950b9a 0xd1c4ce8100865b 0x196419781a100b6 0x17dc2e6832d0cc6)))) (q (q (q (w 0x3e2196c295030a 0x17dc14a8c05161a 0x1da44a1877681f3 0x6142f28437065a) (w 0xa5460280f918e2 0x3e621a85f7025a 0x28c4096c49f1995 0x1e4450985ef11aa)) (q (w 0x1e343308abc865b 0x2243bf849b0f0a 0x139c1d487b4865f 0x1e2400084af068f) (w 0x227240ec143020a 0x264c5728a9b025a 0x17bc3c6865519e2 0x1e0c40e87910c12))) (q (q (w 0x175c3858779065e 0x10d407c80890efe 0x129c460858c825b 0x1ba41128b7b07ee) (w 0x40409a80630f1a 0x23543c8866501fe 0x2243bf85d70936 0x4dc669432f8e16)) (q (w 0x25f461584c1185a 0x31ac3c68225191e 0x1dfc26e849b065e 0x1c2c196432f8112) (w 0x4ec3c1432d8bae 0xd1c082481d865e 0x1e0c19684af103a 0x1e243bf812d065e))))) (q (q (q (q (w 0x10d404480f90002 0x22bc11f828e81f3 0xcb6118824e825b 0xb9429985c1138d) (w 0x21a441883650ac6 0xcbe2fb843d0876 0xe3c2b18bd3142d 0xd1e06f84bb01be)) (q (w 0xc7c0bd87a10bc1 0xa840f7805d039a 0x9dc5ad80ff0a62 0x17b4117887d04ea) (w 0x27143af431f81be 0x25a18fc0f9063e 0x174030859b0226 0x2d6c07f853103de))) (q (q (w 0x17b41178bc704ee 0xe3e06f826d0002 0x4c4004800701e9 0x22c1f9883b00ea) (w 0xb744f6807b041e 0x1994111870711de 0x101c2cd40758936 0x13fc343843d0117)) (q (w 0xb9417980750ed2 0x18c09a86e7068e 0x3fc02d805d00c2 0x42f6843716b6) (w 0xc7c18e80df04da 0x3e41c788870eca 0x4ec3b440758112 0x3fc46a849b01eb)))) (q (q (q (w 0x1c1c44380750eee 0x37c044838f0eca 0x21a203ac31f01f2 0x2404343820f9466) (w 0x1d41c7873e863f 0xbcc045407581f2 0x17b45968687087a 0x22e06f826d0002)) (q (w 0x3e615f8c730495 0xafe25780df063d 0x1b218fc0490875 0x160c2be819d17a2) (w 0x25f21f9c50718fe 0xdcc560801118aa 0x14ac29784330ad2 0x16e42dd860d0c16))) (q (q (w 0x10d624d85d70b62 0x31fc1f9817706e5 0xd2a0bbc50718f6 0xd641d18013002e) (w 0xd3c21943f386ba 0x4c0068ac1002e 0x6144a144bb8746 0x2f403a44ff8bd2)) (q (w 0x67240ec7730bc3 0x1c4c02d8b9d0072 0x3b407381030e52 0xc9c663820701aa) (w 0x220458382b703c2 0x1c1c0c28abd086a 0x1d7c09c849b0bee 0x2b421b881d0e7e)))))) (q (q (q (q (q (w 0x1d943ae888700ea 0x1cfa21ac0890bc2 0x1da4434c75d09fe 0x304221ac5e1086a) (w 0x10d62f0843510d2 0x10dc35684ff0ed1 0x22444387070eca 0x1d7421a881d0e7e)) (q (w 0xbb41a344358bc2 0x1d405e875f0d5b 0xc7c0454869886a 0x5da045c0df0d0e) (w 0x182c48d8b07192e 0x331461082dd05aa 0x129c1728149191e 0x1c1c21b808b068e))) (q (q (w 0x1d9424d8663110e 0x2ec112897d0112 0x1cfc3b982bf0ed2 0x1d421a88690bc2) (w 0x136c24f8c2080eb 0x2a6c5728b2f09a6 0x182438386551326 0x221c3b2881d0bde)) (q (w 0x178403a87770112 0x5de202843c80eb 0x29a218fc40717d1 0x10d61d484e71416) (w 0x20c4320899b0871 0x20763528aa48c83 0x2c4a418c36112a5 0x223432748698baa)))) (q (q (q (w 0x2a8410084d310a2 0xc2c5ca8ae30bae 0x26dc24b8a8e90e7 0x2b8c30485d710a2) (w 0x22061ec837290a3 0xa1a0edc54b03b5 0x20ca443c5b50b86 0xa5c19b488d8276)) (q (w 0xb9458e4893844a 0x70426989de913b 0xb7416a87071842 0x21441858b9505b6) (w 0x21461858ae3172a 0x2b6c4fe85ef1021 0x1dcc42c8497093e 0x98a450c30b10a2))) (q (q (w 0x1482460c29702ca 0x16f446048c395ce 0xa5c4498cd905fa 0x1d6c477c2db044a) (w 0x175c45087770e7a 0xc461888b949143 0x552487ca111456 0x17120aac2dd05fe)) (q (w 0x5740af83a30816 0xd3c068843285ff 0xe8c00b800d0026 0x10ce2eb855707e6) (w 0x41248ec5b9136d 0x182c1f94991817a 0x3424cdc087190e 0x4d44c8499d802e))))) (q (q (q (q (w 0x12ec006899c9323 0x142c39b871707e2 0x12ee24d85d70662 0x32424cec5bb0855) (w 0x27f616a89ed15a2 0x2cb2509c4bf1535 0xf02518c2e5094e 0xc2c5ca43c193da)) (q (w 0x315407281c09467 0x152c2dc860d126e 0x175c5a3883081cb 0x3944cd48318936) (w 0x6341b7853294d3 0x16f41314a7d8aee 0xb6c14b889902d6 0x23042ae8b229133))) (q (q (w 0x126c3dc85bd05b6 0x16ec41847b98bae 0x2c8c31885511533 0x12ee24d85d70976) (w 0x3184198c3310a15 0xcc4595450b8c62 0x16ec418842b0cd6 0x126c2eb84bb0a16)) (q (w 0x10cc27c89528663 0x10ce24d85d707e6 0x142225dc3a3069d 0x32aa27cc3eb0996) (w 0x2d841ef450b8992 0x5ce66e81729063 0x1d1a4a9c21513d9 0xc44618474789b6)))) (q (q (q (w 0x215c4ef84971422 0x1824395876d0e8e 0x2ec07f431195c6 0x121e1f384868e8f) (w 0x1d0c38188730eb5 0x1c3c62d885690e7 0x243a42bcae310b2 0x215c24b8c5b13be)) (q (w 0x21443878ae30c12 0x17940a84851848e 0xb7416d8c5082a3 0x152c2eb885784a6) (w 0x1d0c43984af10ba 0x77c01548598e9e 0x152c42b402b811e 0xf8c103858a83bf))) (q (q (w 0x158c0a184e7064e 0x185442948578c76 0x152c2f2885690a7 0x94c15b80870bf6) (w 0x214e0448853095e 0x80409e86691729 0x19a642982b70eb6 0x175c334886f0eb5)) (q (w 0x214c23a88fd0a96 0x19a63a6874f10b2 0x1572429c0bb14dd 0x19a43ab455d8d1e) (w 0x1a3e0c789c68cd3 0x215e2eb899d0c61 0x29da42ccad30e0d 0x29f4550485d8bae))))))) (q (q (q (q (q (q (w 0xf7c2d8860b1636 0x1c0c2eb863110ba 0x280c41a485d8a1e 0x139c0a885e50f6a) (w 0x1d6c4ad8a0b0752 0x1d4c3a284370caa 0x7408247b5827a 0x544273401d8176)) (q (w 0x20d653c881e82a3 0x1d0a0a8c4af02a1 0x1374334886f94ae 0x18ec0f9856490e7) (w 0x12a423d84e48acb 0x19a43da887288f7 0xf02334c75709ba 0xf8c23a858d0ad6))) (q (q (w 0x1ed633184e709ca 0x45a439c6631141 0x198c26b41178232 0x11d415b8be689af) (w 0x18244868655136e 0xdf421d48a18a96 0x23f62438bc109ce 0x7e00f80af0cea)) (q (w 0x7a477c66311dd 0x198c449401f8086 0x1072449c2db19de 0x3164611441d81ce) (w 0x256e0b58a6a921f 0x1db44cec0bd071d 0x14624efc0750f0e 0x21421dcc3b9076a)))) (q (q (q (w 0x12bc3da48518caa 0x1cac47747b5844a 0x21cc3d4472b8f3e 0x19a42eb872b057e) (w 0x1ed43c3472b848e 0x1cac38587790f22 0x277c33485d710a2 0x91c32a83108e57)) (q (w 0xc4446288148623 0x28c454d431181be 0x1ed630486551326 0x37c07f801f0205) (w 0xc443da82bf103e 0x1e1c6728784803f 0x4334872b003e 0x1cc42e2401f93be))) (q (q (w 0x17bc3ed82d70476 0x1cd441283118c12 0x2d1428d82bf0bae 0x5ac40889eb0a1e) (w 0x1e3433485d7100e 0x7e09d89df003e 0x3400983510a31 0x19ac1eb801707e6)) (q (w 0x198c26b85870e2e 0x1e7c2a585d7044a 0x137421b880108ae 0x84447642bf8cd2) (w 0x13fc3d4466b9062 0x185403a8ca91126 0x19a400f82bf0f5a 0x1cae6728074857f))))) (q (q (q (q (w 0x2282398c0bd16ad 0x158c12647b5827a 0x1dc43598589038a 0x1adc1f182071492) (w 0xea419383230726 0xb0423d815109ce 0x29e45b385cd027a 0x1ed440a85e5095e)) (q (w 0x20042a582bf0eda 0x31540be819a82a3 0x5ac62b82d711be 0x200464981510526) (w 0x202a0a8c01f0cd2 0x7c0a887ad09fe 0x19a40a8872b0cd2 0x71606a8b4a82a3))) (q (q (w 0x2042126ccc90209 0x54440342bf82a2 0x15c631807482a3 0x2f3457983db06e6) (w 0x19a400f82bf02a2 0x5243a1401f886e 0xafe0a3850682a3 0xa3a23dca290b8d)) (q (w 0x3343e744ff81da 0x308c5e286ed115a 0x19a63918293106e 0x175c33483131775) (w 0x101c5b146698e46 0x1cae48786d6880f 0x324c24d8a69192d 0x199444c47ad8cc2)))) (q (q (q (w 0x19a633487828f6b 0x1a5c3398a2904f1 0x1eb440846978d26 0x7c3a887f51002) (w 0x20de11189488f9f 0x1fca428c0750f9d 0x2c5c3964873803e 0x28a413c867a9133)) (q (w 0x23161de863484f3 0x20c227fc18f09fd 0x6720dcc1bd0372 0x1b44898bd104ae) (w 0x19ac62a856b07d6 0x2d840dc891b1062 0x1ca438541bd8cc2 0x14aa335c01102be))) (q (q (w 0x15ac318814f0b62 0x246c3938831037a 0x1d3c03a8b610372 0x175c21b88070cc2) (w 0x53e439849b0f9e 0x16f42e185170c69 0x6f600f874c8373 0x1f3c3cd8ca100e9)) (q (w 0x145e00f8723029e 0x19a2188c5d70621 0x146c18887ff0d5a 0x2144672816b13d6) (w 0x1c8c0de89370a2e 0x53c287801f0bae 0x6e4132401f8f9e 0x156442e41b9949e)))))) (q (q (q (q (q (w 0x199416d84410aae 0x7c428849b0e86 0x14820dec7cf029e 0x2824676451786ba) (w 0x19a62878c970a96 0x1f3c46f87570cc2 0x7c428849b029e 0x175c136829d0372)) (q (w 0x6f418e88510936 0x1d5a0dcc14f003e 0x1f3c0a7849b0cd2 0xa7600f885111be) (w 0x226228bc1710a2d 0x145c334c7410472 0x175c46f829d0c4e 0x1f3c0a788510a1e))) (q (q (w 0x2a5c1a741b98372 0xc344748b1712ba 0x17dc11c81c10c1a 0x143c2eb87410cd2) (w 0x1d5a14ec7cf029e 0x126c0dc830d90c2 0x27120dcc14f003e 0x6f40dc8517815a)) (q (w 0x33c16f829c837b 0x6e40de830d10a2 0x1c0c0a7801f0936 0x148c0fc819c8373) (w 0x6f648d81c11372 0x126c3da87ad0f49 0x7c0dc88510bae 0x1ab4412429d829e)))) (q (q (q (w 0x6f41a5430d8f1a 0x6f62db823d0476 0xc4414e88450619 0x7c3d685d70a36) (w 0x24dc428816b13d6 0x1f3c0a7850f0372 0xc342fb85c48c4f 0x27ac0de851b0c4a)) (q (w 0x6f6287893702d6 0x6f462b85170f19 0x1eb418886270842 0x146c4f5893714f6) (w 0x21442eb850f02d6 0x1f3c0a7801f0372 0x142c17f41bd853a 0x1ab439e86090bde))) (q (q (w 0x10dc14e81bd0cd6 0x143c0b58af10bae 0x53c00f81b910a2 0x19e4353401f8f9e) (w 0xbb43a0414f8416 0x6d40e041b98eb6 0x183c3088aab0a52 0x159c4f28bdd0b72)) (q (w 0x1d4a0dec3050cba 0x66a14ec817136a 0xa74401430d8526 0xa763c4881f101a) (w 0x3132188c0cf13a1 0x114c223450b8902 0x2bf43d045178812 0x129c53c46278ede))))) (q (q (q (q (w 0x15a429946698bc6 0x200c0c2850f06d6 0x14ce2fc8753101a 0x205a335c56913e1) (w 0x14ce3c487e90a66 0x1c2e17283990ea5 0x12dc17a86b30d89 0xe440d481ab071a)) (q (w 0x14f429b8afd0353 0x1dbc078870a8357 0x14e443c8c9f0356 0xa743c487e90bf2) (w 0x11420d5c4dd1036 0x1044631838d86ea 0x8e444785f901d6 0x97414343918526))) (q (q (w 0x220c46f802d02fa 0x223c1c886c313f6 0x8e42fc872f0526 0x2cfa016c7530bb2) (w 0x14f431e81a9045a 0x259c3ec88350a72 0xb43b785f901e2 0x178c31c85330356)) (q (w 0x13743c487e9053a 0x6a60c2880c805b 0xb943a9802d051e 0x14f42f180f10c7a) (w 0x1fa414e85f90a72 0xb614e86690f12 0x1d4c4068ce5102d 0x1c2c43c41ab9006)))) (q (q (q (w 0x14e40d5881b01e2 0x16920d5c7e90bf2 0x2dd411687a1108e 0x173429d81a910c6) (w 0x14e429e863d05ca 0x1dbc3a985e301e2 0x1e2414e87e90356 0x6ae468841a8353)) (q (w 0x151212ec54715f9 0x1640c8429d8cce 0x2b420c8c52b0a52 0x27244ca89e705a6) (w 0xe7438b83fa85a7 0x325c3ea4391872e 0x22400f83fb0a67 0x12543058397073a))) (q (q (w 0xfec1c885328a8b 0x51c3058397073a 0xe4624a85010a0a 0x702299c0bf19a5) (w 0x2fd41ba82050022 0xe7430384490bea 0x14ce29986f08cd3 0xfec2c1857d0cd2)) (q (w 0x43c0928129024e 0x4d42a28397073a 0x140428281470722 0x1254316863103c2) (w 0x277429941278c16 0xe4409a8545024e 0x12542808505028e 0x4942258532824f)))))))) (q (q (q (q (q (q (q (w 0x49c2d385ad08e6 0x182c0a385450722 0x125428281350a02 0x1e5c00f8798824f) (w 0x1f5404387dc8253 0x184117839e8723 0x3fc0828aef007e 0x1fb464b87e4873f)) (q (w 0x49c00f84548a67 0x182c24a85328a8b 0x2f41cf45338a8a 0x19a63968bf48a8b) (w 0xe42362c5f116f9 0x1254305853308a6 0xc0c2ae4391824e 0x15762a9879d0292))) (q (q (w 0x157422082dd0f39 0x1dac09c85448abb 0x201a281c5030112 0x140c15b84410aa6) (w 0x49c24a83970aba 0x17545cd45038722 0x317c0e08503010e 0x43c24a860b072e)) (q (w 0x1c9a281c53313ba 0x4456f85458baa 0x43422885030016 0x103c4ee85f901e2) (w 0x140e1cb839d0a66 0x3c42288669051d 0x16bc2d685a70626 0x7f45f0829e8a67)))) (q (q (q (w 0xc4c147828902fa 0xa7c0928b54853f 0x16bc2ec84730a66 0x182c1ce85a70b5a) (w 0x140c1c88415092a 0x10540788454824b 0x144c035803a8a67 0x17141d080730a22)) (q (w 0x4c4237810d028e 0x95c0c481fd0266 0xe64147872d04b2 0x6dc0d7823913a6) (w 0x14cc318862d0626 0x49c1c88503024a 0xee1cb860b092a 0xdd2035caef0ecd))) (q (q (w 0x1ac22883fb1916 0x4c413d807b00fe 0xb840a489e10a0e 0x8b42e085c3017e) (w 0x2241ce803b053e 0x14cc31882b70626 0x49c1c88503024a 0xee1cb860b092a)) (q (w 0x1ba035cc0705c1 0x123404281c90d0a 0x41408f811b05d2 0x4e4193801d0646) (w 0x2fc03588970f32 0x17e423987f1020e 0x18c415b803b0b6a 0xb428181e7024a))))) (q (q (q (q (w 0x1254305826d100a 0x761c88089082a 0xb60ae815f0b89 0x41201dc059051d) (w 0xb74220406b926a 0x12f400e406f8aa6 0x2243b3401d8cca 0x169c5e440738eca)) (q (w 0x21603186ee80ff 0x41e00f80890d91 0x199420a84c116a9 0x13041c8411b892a) (w 0x74332811b024b 0xa44135401d8292 0x18043a4411b8c02 0x1d22099c01f0cca))) (q (q (w 0x7c38d4189803e 0x96643d8336836f 0x4ce0db81490265 0x17e404c89ab0db9) (w 0x242414382850b62 0xbec19b8b910456 0x8e416d866502de 0x26b45298a6b006a)) (q (w 0xd630a8c6d0522 0x13b43e88bb301a5 0x46c44f81750936 0x2a0c6368291006a) (w 0xd609986650c2a 0x1d245bc8af71645 0x17e40758b3d05ba 0x1d2c12080090cca)))) (q (q (q (w 0x344053411b8266 0x29e204845317da 0x4cc08d87490e96 0x29c38d411b806a) (w 0xcc20bac0150e3e 0x1d243a5866508a6 0x46e09980350236 0x130c28b8bb30711)) (q (w 0x10242298bed0866 0x743a581b78bf2 0x5d408d87490cca 0x22b201ac133006a) (w 0xa5419589ed038a 0x1d9c3328601026a 0xbec12c411b92b6 0x2c8c31885590c1a))) (q (q (w 0x256c0ba81b70236 0xa54099801d0cca 0x46e2eb849b006a 0xd40dbc71f18e1) (w 0x2cac3dc41c58266 0x185463682db1126 0x2cac00b422b8cca 0x2ecc14484c30656)) (q (w 0x1804053824101d6 0x114c5bc822b02ea 0x199408d81c50bf2 0xd414a8133003a) (w 0x18040428990803b 0x1d9438d89ad0cca 0x3ac59e4085852a 0x21411c89ef01a6)))))) (q (q (q (q (q (w 0xa5400e87d10bf2 0x232200ec133006a 0xa541368c7101e2 0x7404481b6806b) (w 0x2163a78035806a 0x1c0c3ab81730ea1 0x52c03540a78cca 0x29c042406b826a)) (q (w 0x7600e8035082a 0xd655780890d19 0x49a042c5f1161d 0x17343b240a7897a) (w 0x164431140d38b96 0xdac52c411b8c3e 0x3ac1a541338ae6 0xb3c227417381e6))) (q (q (w 0x219465c843882eb 0x17c4262880e836f 0x2460a58090838b 0x3032115c2dd05f9) (w 0x10aa02ccb9900b2 0x254212cc3f30932 0x46a135c1711382 0x42c171411b8a8e)) (q (w 0x8c46c410b9616 0x41420f841b007e 0x10449d427b81fe 0x9c43a38103046a) (w 0x179c5038aed04ea 0xd341a78446846b 0xbb40e286d6853f 0x2243bf42e185ca)))) (q (q (q (w 0x52414e42e38f02 0x167c12e851c853b 0xb0c125824f02c2 0xc4e2e48a9284bb) (w 0xcae14b892710e1 0xcc60ad815f0a5d 0x1ce3b3801f00e5 0xb21a7c54b10d1)) (q (w 0x1c921c4c4090bae 0xe460af815b0022 0x12da1c4c6090711 0x1314042439990aa) (w 0xbfe30782fe810b 0xe860af81591795 0xe221fdc5310dbd 0x4f458143898be2))) (q (q (w 0x182432a89b6889f 0x17542a5852088df 0xdd2246c15f02b2 0x164c20d44b787a6) (w 0xb6c2ec885889db 0x5644b645038e0e 0x29cc36f451382be 0x2c0ae801505da)) (q (w 0x1486172815b0022 0xbfa299c48911e5 0x249217fc39d072e 0x1646240855d8b92) (w 0x265a2dac4c512cd 0x12de22384b70292 0x13b2300c3b70a09 0xadc276c5c9017e))))) (q (q (q (q (w 0x124c282461f891e 0x123c2c989ba8cd3 0x1a1607887108b27 0x12da377c1750dbd) (w 0x12de32f84c50be2 0xb8429085f90dbd 0xb86008800b002a 0x15e2290c0bf04f5)) (q (w 0x7fe297852903fe 0x20da385c4530855 0x167c62647178616 0x2f4396caef0e4b) (w 0x2dda397c475059e 0x305452c47b5897a 0x159c2dc860f0c22 0x10fa3dcc65b1536))) (q (q (w 0x49a2cbc5970b3a 0xeec46241278cae 0x26ba3e7c5ab0b72 0x8e4148896b00aa) (w 0x20d60588672901f 0x2241ff897f104d 0x21462408826908f 0x21561f3848509d1)) (q (w 0x1462335c36b0cd5 0x8bc18948598a9a 0x2cf411f81c090bb 0x21c605e887c90d3) (w 0x20542878bbf0eb5 0x1d6c0b686d690e7 0xabc431487390e6 0x9044ae81850382)))) (q (q (q (w 0x218e2fa80eb1556 0x113423083d907e5 0x11362fa84090e2a 0x1e42055c5bd0155) (w 0x218e3bb886310e2 0x21cc3ad816b02ce 0x1cf428a8815104a 0x14563f085db02c2)) (q (w 0x1d6c0ee816b10c5 0x2094439850f182e 0x176c0b0873d102a 0x174022810283bb) (w 0x1f8428a81dc90c7 0x17d41b5898283bb 0x7760ee880a8a2b 0x32fa439c2cf0495))) (q (q (w 0x72c193487b8932 0x1744a3488383a6 0x22440c186d6911f 0x202c0b8841c9127) (w 0x227e287877c9133 0x584439c0bd10e5 0x1ddc3f8801f104e 0x7743f08899118b)) (q (w 0xa1449388929133 0x5940b482fb115a 0x23142ef82910eb6 0x7743f0873d1132) (w 0x22660b5880a9127 0x9dc47081ef1479 0x22643bb822f178e 0x17242f28161103e))))))) (q (q (q (q (q (q (w 0xc743f0801f104e 0x1e440ee87f101be 0x298a449c75b1126 0x22643bb48ad8d4a) (w 0x209c44987a910ba 0x7743f887e1003e 0x1caa42ec75b02c2 0x1cae149873d019a)) (q (w 0x10fc1e6845b0d81 0x168c0a180f7107a 0xc8c0f582f8887f 0xec421f8883064e) (w 0xb0c118824b188a 0x202c3ad816b0eee 0x209c2e48161103e 0x1fc42f287e1003e))) (q (q (w 0x217444987a903ba 0x209c2e4859f125a 0x7743f887e1003e 0x29c217cc8930f52) (w 0x1cac20e86d70216 0xa4c0b281691846 0xb2419182e50eb6 0xc4c3bb85df0272)) (q (w 0x1ea442e879105f2 0x7c41381611126 0x42e3f081dd0fe2 0x17541a78ca7182d) (w 0xbe625e860683bb 0x22d41a9825d1015 0x66a189c0c50ba6 0x10ba20ec297044a)))) (q (q (q (w 0x10fe2ef840d019a 0x299a360c2db13d1 0x20bc274472b8cb6 0x15342c7473d8902) (w 0xf541db8c20905f 0x80c0e043d588c2 0xfd61fa883e88c3 0x1c5407780e9053d)) (q (w 0xfac1f88c2081df 0x16340f084608e2b 0x217a230c2a70b1e 0xf24290483d81aa) (w 0x27b45c84521946e 0x9646104215842a 0x26421742598bb6 0x1c4c12c849305f2))) (q (q (w 0x176c39f8bbf14f6 0x1dac2fa850f0a2a 0x96620484530eda 0x274225846b0b89) (w 0x28c2e2409d8132 0x10bc2188465089a 0x17d42ed8409013a 0x17d4335409d8a1e)) (q (w 0xfcc2a68c168147 0x2740518c21089b 0x1dcc5df8a7b0e26 0x1c1c3b6850f0e7e) (w 0x11ca232c76b0bb6 0xfcc268810d0156 0x2ae20484270846 0x1dd4086c5470a65))))) (q (q (q (q (w 0x2ac2ed8c190a32 0x29ec38980e90146 0x143c3b9873f177e 0x2ae232876b0eda) (w 0x1dda213c9230fb5 0x1c4c61f84270156 0x1cfc3b98bbf14f6 0x1dac2fa850f0bb6)) (q (w 0x2ae20487070eda 0x2ae05582590ed1 0xdd204ec0090139 0x114212ccabb149a) (w 0x19d2213c0f10bf2 0x1dca232c06100ba 0x137407a446b87ee 0x11ce23a83e309d2))) (q (q (w 0x1b9c06a813701fd 0xfb42248765017e 0x11cc3b484f10936 0x11ce03983d307aa) (w 0x1dac2a581dd0e7d 0x11d448144d18eda 0x11cc65a87690276 0x14ce2b3891e88e7)) (q (w 0x19ae5cc805906e5 0xfe61fc876d0ed6 0x1dda250c4730941 0x1cfc3b987b91716) (w 0x1dd41ea84750e0e 0x20fe250876d08e6 0x37c3ae8303025d 0x4dc03180fd01aa)))) (q (q (q (w 0x1dcc38a8467017e 0x11ac37384f707aa 0x1d7c3b287670942 0x3545f140fd907e) (w 0x17d43b987150c0e 0x1db423586e701fa 0x3f61ea84a109e2 0x3f424987150ee5)) (q (w 0x11cc1db84a287ab 0x2ff43bb446787aa 0xf8c233839d07f2 0xf543b483b708ea) (w 0x3f607e80ab0ece 0x9d41eac69318cd 0x197454d43f984ee 0x11ae1f18b4888cf))) (q (q (w 0xf5c1e9808d0c6d 0xf4e1768aca811b 0x11ce24782c909d9 0x128631a857b0c61) (w 0xaa10ac6630429 0x27b4109814500f6 0x19642f88cd08057 0x84e50e877680f7)) (q (w 0x1354251c5f114a9 0xd5449e44ed8ada 0x13de2b2863e89e3 0x159625883e509c5) (w 0x15b628480fd0a09 0xa2a303c5f11569 0x18de2fc824101d6 0x8a611486670f45)))))) (q (q (q (q (q (w 0x15b6262865f0ad9 0x2a1231fc4991841 0x199c43d47a38276 0x113c0e38324907f) (w 0x21760a182ed046a 0x2fe221acac90869 0x1974540485f8b92 0x226632a8ae29127)) (q (w 0x1934597820311ad 0x175c32a88c58c12 0x18fe249863e9193 0x24da468c2030af1) (w 0xefc1af48d98a1e 0x30441a40338066 0xa9c0eb81f6877f 0x7de43f895483af))) (q (q (w 0x148c0368445051d 0x1d9a222c5f7030a 0x2f8c3734835817a 0x2b3a476c0bd10ff) (w 0x1eaa477c37307b2 0x19f2481c7c9003e 0x9fe11c826504fe 0x1774287816f1939)) (q (w 0x1c14101828e8cfb 0x1df2101c5f70316 0x1044007850f0e42 0xa9c13e82648e43) (w 0x95c64e42658472 0x177428782b513ae 0x104420685bb0012 0x1c8429540a5814a)))) (q (q (q (w 0x17dc04f80a504ca 0xdca052c5dd0a1e 0x14ac14783db01d6 0x1714157800f0efa) (w 0x17dc2878239014a 0x96c47c42578bba 0x9fc066809913ae 0xacc15582af04ae)) (q (w 0x143c2fb80a50b8a 0x1e5a052c5dd0472 0x33433e42578592 0x5bc28d81e104d2) (w 0x8e4287818b0382 0x29400a80090bba 0x146c2a788d08013 0x17140e0825b0c8e))) (q (q (w 0x27c101828f0516 0x542ee82390132 0x14ac3be83db014a 0x262fb850f0012) (w 0x5bc28d81e104d1 0x39c101409f8bba 0x294004809f0382 0x2611c850f002a)) (q (w 0x17740b888f913a1 0x7fc0c7839a814b 0x17dc052898b0a5e 0x39e00482390a1e) (w 0x1b7436b88f10dd9 0x104c4ed41e18d92 0x153c1ce82690382 0x5c428d837311f2))))) (q (q (q (q (w 0x7820ffc5dd000e 0x272a12dc00b0022 0x262c0f0852f00aa 0x8e428785f7014a) (w 0x146202ac00904b6 0x152c5d084a11932 0xdbc101857911be 0x63c3be852b00ae)) (q (w 0x2d142ee82390bee 0x1ccc36e41e18a1e 0xa4c00481e10d92 0x5641a7873483c3) (w 0x1bb406a8c9484b7 0x29436486dd0dae 0xc0c148868f13ae 0x99600482390a1e))) (q (q (w 0x1b7436b852d0dd9 0x2944c5852f031e 0x2411c850f0bee 0xa4c296874c814b) (w 0xb1c39e888a84fb 0xbbc62684ab0962 0x21e42408aa705d2 0x1e643d787e30286)) (q (w 0x17f413e87e90fa2 0x9f6149875b04ca 0x15405283650661 0x1ce202ac5f704fa) (w 0x2e8415a40a584b6 0x269c07388df0382 0x31642ee82390bee 0x1df2073c50f168a)))) (q (q (q (w 0x62c382857706e6 0x5c447c826911be 0x143c07381e1000e 0xdea073c5dd0472) (w 0x1ff4257881b068a 0x209c3ef87ef0f4e 0x99402a80a501ce 0x157c16b81c080ab)) (q (w 0x23e41ad809f04d2 0x5c40ff851f0a36 0x1c140ad818f069a 0x143c2fb852b0a52) (w 0x78600485dd0472 0x22bc05488df18dd 0x39c5af86090aea 0x177411c850f168a))) (q (q (w 0x5c41af40a983c2 0xe5c2af88dd0a36 0x17dc47f85c50826 0x242ee82390a1e) (w 0x39e0f085670152 0x143c0b788f9013d 0x14020ffc5dd0472 0x146412dc57b0afa)) (q (w 0x11a4231839706be 0x15415785c50826 0x15c4c6828f08aa 0x143c2fb818f0efa) (w 0x158c00485dd0472 0x1e5435d426583c2 0x39c0e0800904ca 0x118c280426583fe))))))))) (q (q (q (q (q (q (q (q (w 0x15f42e2800d08d2 0x157c15585690af6 0xd6c134805508aa 0x5c428f851b11f2) (w 0x17dc0e080e704ca 0x158c2ee82390a1e 0x1560ff80a903c2 0x15dc10184ef0ef9)) (q (w 0x8e428780550316 0x2fac4f9405583c2 0xcc4052836510f2 0x56c60d871f0e36) (w 0x17dc0f0856300aa 0x177458840558472 0xfcc42c8012814b 0xa3c15785c50816))) (q (q (w 0x8e4293837300ae 0x2aac05281c10bba 0x17dc02a83910a1e 0x5c435d40a98ad2) (w 0xd2a0f0c18f01cf 0x782132c51f12a2 0x14bc0c7826515e6 0x143c2ee80090152)) (q (w 0x2a62fb80550722 0x63c1a6817104c9 0x1774287852b0a52 0x17dc02a83910012) (w 0x9940b886da83c3 0x108428f427d8bba 0x22bc2e2816f013e 0x80c147898d0c8e)))) (q (q (q (w 0x9f40c7877d00ae 0x242ee82390a1e 0x7842fb80550722 0x39a02ac1e10152) (w 0x143c004826502d6 0xc3435d40a98bba 0x1cd41d0852b0afe 0x2a4005815902b6)) (q (w 0x2a62fb850f0012 0x7862fb83711651 0x3416b85690abd 0x2a2c1ad82690a36) (w 0x1774287834b006e 0xdc073851e806f 0x62c0ff81c1119e 0x14bc57985290662))) (q (q (w 0x242ee82390bee 0x143c02a81e10152 0x322c312855e806f 0x103c0e085c50316) (w 0xd6c134800d119e 0x5c428f851b11f2 0x8e42fb81ff069a 0x78405480090bba)) (q (w 0x15401b836b0a1e 0x5642898ba28013 0x78405480090016 0x262ee850f00aa) (w 0x23d201bc48f11e5 0xc0c4e34055881e 0x39e30889808153 0x272a0acc5f709fd))))) (q (q (q (q (w 0x2fc2c9418b81e6 0x80e2f1886c83ff 0x9963a480890e95 0x9fe2e28647051d) (w 0x702153c3f30a31 0x273c63c8167025a 0x25943f7412d8bee 0x1fb2159c7d10ece)) (q (w 0xa9a15ac82312e6 0xfcc09642a78bb6 0x59c3ed430d8bb6 0x9fc1de823f0a36) (w 0x2f3428785f7025a 0x4b42d78710825b 0x15c3ab830d0826 0x4c0c7873506e2))) (q (q (w 0x11f422f412d8db6 0x116c469418f8802 0x222431e81ed07a2 0x185451c85e30642) (w 0x210c2fe8afd0762 0x2a820f6c5c90586 0x229213fc4930932 0xeac445430d847e)) (q (w 0xc9c191862303d6 0x25a198ca5f14c2 0x3ec35782f7054a 0x319c27486950286) (w 0x2d9450281ef06fa 0x25e2f6831f095e 0xd3a07dc0bd0e11 0xd6e2a58c171676)))) (q (q (q (w 0xdbe2dc86110fb5 0xff41d18b390835 0x57c0ae802d00aa 0x4404486dd0e6a) (w 0x172c2a280150016 0xe24276871b017e 0x41c32a86dd0be2 0x4400580150c12)) (q (w 0x11b439c402d8e6a 0x576172870f005a 0x16d20afc5db1685 0x319c13b437d8be2) (w 0x28b45f9438984ea 0x72c30d43919786 0x2192190c2c70642 0x1cd21cbcb1503e6))) (q (q (w 0x123439a439b8dea 0x104e32e8a3287fb 0x1aa2210c5df1121 0x12fc093445f898e) (w 0x118e16c88c0824f 0x9aa18fc5ed063d 0x17440df426b819e 0x11a62f58604837f)) (q (w 0x232236c40f0f69 0x173c5f7408d89aa 0x39664980e4891b 0xf020edc5d503b5) (w 0x17cc0de43c18cc6 0x12862d88cb2837b 0x1182077c5f501dd 0x16e4073446183ae)))))) (q (q (q (q (q (w 0x13be29c881c81cf 0x27f227fc5b11741 0x198c0ef45278cc6 0xb4e33382d283bf) (w 0x31120eec54b03b9 0x177446145458ba2 0x15ee1758aec8af3 0xcba2bec5e91285)) (q (w 0x12dc1bb432f8bd2 0xcc651f833086ef 0x14f429d898f0f11 0x22454f878e896f) (w 0x15142a380808b27 0xb0c1a984170d06 0x1c0448d841c882f 0x151628780a502d6))) (q (q (w 0x16c617d82951419 0x16d611282950335 0x16922f6c7c10f1d 0x27cc17280d512b2) (w 0x172c2f285fd10f2 0x3104663460587fe 0x22d44f9835301aa 0x1ce45798365030a)) (q (w 0xd240ab46238112 0x17f4302878b0a76 0x179421c84b51432 0x14dc313434987fe) (w 0x189e1ff8b328a77 0x4c006834d1731 0x64233eca2f002e 0x1a0e2c4852b03ea)))) (q (q (q (w 0x1a3e32d860f1425 0x1e9c640884f1885 0x1472354c0ad188e 0x1abe0b588451272) (w 0xadc35dc54710bd 0x1abe62b86af0deb 0x311a388c8af13ed 0x822390c0ad108a)) (q (w 0x17cc3884209858e 0xc2c0ae88ae858f 0x1cce26687b88e23 0x16e447f81f50a55) (w 0x19f454741f58bde 0x1a3c47d83eb07e2 0x6c432d86390ace 0x2124140864c8363))) (q (q (w 0x12fc0ce81a30326 0x1c00680310c1e 0x163c1f583f106be 0x86c2a78c4102ce) (w 0x6bc0d887511002 0x133416341b18cb6 0x6c432d86391836 0x338c47f4281882a)) (q (w 0x1ee454d864f0e9e 0x196c31c8c1b0ace 0x306c5ac864e858f 0x6c4266865b0c72) (w 0x306c5ac467d882a 0x1df620a81b10c72 0x5840b588670ed9 0x1e1c40087510f2b))))) (q (q (q (q (w 0x10540d882c70502 0x1c57c47b5899a 0x146c1af80310afe 0x169c2d987b5197a) (w 0x18e460d877d13ee 0x20043a882810cb6 0x10540d884cd058e 0x14022bfc67d0ade)) (q (w 0x196c1f8843708aa 0x140620a84cd0afe 0x14041dd87950a39 0x20043c3857f0a9a) (w 0xa0426682c70ea2 0x1dca140c4150362 0x204404489eb056a 0xa0421b8757100e))) (q (q (w 0x2243138822856b 0xa0615a83530502 0x1f043b9894513d5 0x123c40888070eae) (w 0x2da40ab85a4856b 0x208c2e582b482af 0x326a15ac3ff0112 0x143c2ee89eb02d6)) (q (w 0xd942b18604858f 0x14065798bcd0bee 0xe4c63a80b91169 0x20642598501096e) (w 0x167c1ff81b70f16 0x179459b82330b42 0x168639086228aff 0xf4044857f0f1e)))) (q (q (q (w 0x105400382c7030e 0xa5418987a88aff 0x10dc413879118ca 0xd242d043138112) (w 0x2f342fb83650ac6 0x1ada1a4c08915e6 0x14345dc81b70966 0x17f43c585a18b4a)) (q (w 0xd24000878f0f12 0x2242f283130afe 0x4415a83ff0b96 0x12dc2d04313830e) (w 0x172c2f285fd0f16 0x22d21a4c00107fe 0x1a6461c80030602 0x2ee41368001045e))) (q (q (w 0xc061ff85e50b96 0x180c1c9835516b9 0x2ee418086bd16a2 0x401e83ff0bca) (w 0xd24044881b04da 0x105400382c7030e 0xa04189826d045e 0x22d2180c281108e)) (q (w 0xc6c63a8313818e 0x1434280875d046e 0x12cc35b81570726 0x17f43c581b71772) (w 0x1dbc3bb87750ec2 0x17940c382c70602 0xffc2e58089082a 0xb1e01e80070502))))))) (q (q (q (q (q (q (w 0x9ba180c7530a69 0xf4180847d0966 0xffc40c85fd0f16 0x2243ac8b310bca) (w 0x1d4c63a426f858e 0x11f40ab82370603 0x2cc413788b50836 0x17f43c5803d0b96)) (q (w 0x22416387591032 0x1cfa137c5e507fe 0xc021a4c7410012 0xd0c23e81570466) (w 0xf42e588b50836 0x1d6440c85fd0f16 0xd242f283ff0112 0x92451c83928467))) (q (q (w 0x1af427b85a50966 0x8cc59b80b90db2 0x1e2c40c826f0692 0xffc2e585e50bfa) (w 0x2241638759007a 0x2e614082c70eb6 0x318c17281ed0ed5 0xa7407681590f3a)) (q (w 0x19d2076c7b70e9e 0x1e1411b8c750626 0x1ae40ab822d01da 0xad42e588030f6e) (w 0x20642fe878b007a 0x20241ff81b70966 0x1d3c0c385e50112 0xf605c82811016)))) (q (q (q (w 0x313433781d30949 0x123c06380b711e6 0x17f43c580b78bfa 0x22440482811016) (w 0x25463a40b98f6e 0xde423e89f302ae 0x172c2f288b50836 0x13da04ac78b07fe)) (q (w 0x31e36c83930966 0x200c3db80b90129 0x20242fe83ff1032 0x1794140880b0112) (w 0xda406e89f28173 0xd0c04a40b98172 0xffc40c85fd116a 0x31a04ac0b70bca))) (q (q (w 0x1ab435440b7972e 0x1ce415a84dd0b26 0x1ca43c78281104e 0x2e428784370eb2) (w 0xf604486b5007a 0x1e2c3dd8c1d0129 0x204c1ff880d0bfa 0xa0401e88150112)) (q (w 0x1abc3e0876c812b 0x20043a880950f0e 0x22440985cb07fe 0xf601e8281102a) (w 0xb3442f81cf11c1 0x8943a740958b92 0x116c30e40b9900e 0x2243ea40c78bfe))))) (q (q (q (q (w 0x40c06d80b281bb 0x29bc5a640b3820a 0x2cc030805d13fe 0x11dc0a186b90726) (w 0x3ac1c640b388fe 0xa1a076c5f9001e 0x1e620abc29105f6 0xb2a0dbc797007a)) (q (w 0x27344db42338ba2 0x8de2ea86630a96 0x9262f884c516ed 0x5c40b58ceb0d05) (w 0x305c589850f0bea 0x18044cb41718bba 0x7c3eb426f898e 0x327a140c7e70112))) (q (q (w 0x70214ec3cd079e 0xad62e0823f187e 0x266c24f84971861 0x135c331858707ae) (w 0x1d4411288010a96 0xa5c41b42c79022 0x6260c487588597 0x412180c4c10cd1)) (q (w 0x29ba189c8b5070a 0x139402383c708ee 0x10e41d484e7105a 0x1ff41ff87c91036) (w 0x27ca023c0c3007a 0x292c06c810306fe 0x30c02384ad0952 0xffc3e4881b0626)))) (q (q (q (w 0x17942e5803d0ffa 0x11e01e87fd0276 0x30e30784d30c99 0x63403680530409) (w 0x36632e8a6680a7 0x106c200840318e9 0x8e4463418d883e 0xd0e24187de8627)) (q (w 0x17e082805f0415 0x19e433d8a290d4e 0x35c4548a2d0b8e 0x217415c82c501b6) (w 0x9b40008143089e 0xd2616e89f8858b 0x19221bcc4af072d 0x50c51b438589b2))) (q (q (w 0xea60a18aa6871b 0x12321e3c3e509cd 0xe4e36983930a92 0x2c4a1e6c88310bd) (w 0xad43b543d78bb6 0x1c1c2d785c11916 0x1ca220dc1850bee 0x158c31e82e502b2)) (q (w 0x10dc2f185f70a56 0x17f43b5850f030a 0x1dcc20d80750eea 0x1dd203ac7770e7e) (w 0xabc43c85c50baa 0x3ac120828f05ca 0x59c38981c10822 0xad20acc70702da)))))) (q (q (q (q (q (w 0x21e41728a750b5e 0x158c0ac834f0eea 0x143c5e688b31916 0x1c1c0c287730ed6) (w 0x1ddc03a87670bee 0x30343b540758e7e 0x1d603a81850ee6 0x5660e088ff11d1)) (q (w 0x19b203ac0750e7d 0xcc0f2428f8c12 0x1d603a876c855f 0x13a459283e50661) (w 0xb2419884e8856b 0xeac30c43318912 0x1d92208c48509c6 0x45420f441b8156))) (q (q (w 0x10e639e8355022b 0x1d84551445b8902 0x1dbc4a084b10956 0x19e223bc7650902) (w 0x12245fe447f85d6 0x222c089818e894b 0x20ac27183cb05e6 0x13942088469193e)) (q (w 0x23cc0e987610ede 0x17f428584810b92 0x44e03a875d0bce 0x2b8439e83af0229) (w 0x23cc0e987610ede 0x1d742fe850b0902 0x44c25884ab00ea 0x23cc0e984768227)))) (q (q (q (w 0x116c2fe8c4d0156 0x2ac2fe8c4d0eca 0xd4c60c41158ed2 0x1dd406987650832) (w 0x13441d288d2831f 0x18f40f887610ede 0x63c2d1859d04e6 0x1da405588b70aca)) (q (w 0x1dd403a875d0bce 0x135a08ac773022a 0x1dcc3b4884b08d6 0x44c3af873f0eea) (w 0x1d43ae811505da 0x120c05587650ed2 0x44e3b480ab0eca 0x234c2c484791209))) (q (q (w 0x1724179852d0ac6 0xf9c1f28b150bfa 0x12bc3b0876f07c6 0x2ea43af8773044a) (w 0x44c3b380730eea 0x1cfc3b480750eba 0x1d9c0398775094a 0x10ea089c7690226)) (q (w 0x1d7425680df06ce 0x2d4a08ac76900ea 0x10c3a3831b012e 0x2a342f380df0206) (w 0x2c9c08a87610ede 0x1dd403a875d0ed2 0x1da409d843700e6 0x1dd424487691692))))) (q (q (q (q (w 0x25e3b4843700e6 0x84a08ac13d0661 0x63e04b87670226 0x1d940c781530ee9) (w 0x25c3b387690156 0x139c1f280b282a7 0x1d743b0876f09ca 0x1d7c20d814300ea)) (q (w 0x25c3b3876902a6 0x25c05587668167 0x2bd43b641538eca 0x25a424685470ee6) (w 0x1cf41c683e30792 0x1cfc3b0876f0e0e 0x129c04b81130eee 0x1d7c0a981430166))) (q (q (w 0x22843b541538ed2 0x1dcc3b481130eee 0x1d7c0a181530eea 0x1cf429041138ed2) (w 0x34c3ba848101ea 0x44c055818f0eca 0x25c3b387690ede 0x78c1e140978166)) (q (w 0x13a41e483308167 0x89406c40c7818e 0x44e0ed825281eb 0x129c2628b2d0ecd) (w 0x54e04b80750eba 0x68c0c7c04d0325 0x64e10d81670336 0x89c454813f0dcd)))) (q (q (q (w 0x1cfc03a875d040e 0x25f4268413f8ebe 0x25c03980ab027e 0x36c22e8c7680e7) (w 0x233413880f70b46 0x13bc1c881f11152 0xf442f382ed140e 0x122c23e88d281ef)) (q (w 0xf4407b81a714c2 0x1d9443c83211056 0x17f41a387670156 0xbb403987750b92) (w 0x1d742f387610ede 0x1ce3b680750ebe 0x1db403987330eed 0x1ce04b87070e7e))) (q (q (w 0x4d40a588ed01fd 0x10dc229856d107a 0x3de20a8777012e 0x25c03984130c7d) (w 0x4d40a58cae827f 0x199c1f584c90a0e 0x1cfa0f1c09700e6 0x25c383876d0f72)) (q (w 0x1a1c33983d48427 0x84c2538153063e 0x1d8408187470086 0x1cc07b876701be) (w 0x54e03a875d0eee 0x3d42aa829b18a5 0x159c38a8c210b16 0x4d43b689e50d1e)))))))) (q (q (q (q (q (q (q (w 0x25c333870702a6 0x1d9c06f813f03c6 0x1d43ae807301ee 0x6c430340f58eee) (w 0xf43b384c500e6 0x3d404b87070eca 0xfc441740f58eee 0x1dac39f82251076)) (q (w 0x3de04b80730cce 0x52428383f710fd 0x1d43ae876701be 0x25c039866701ee) (w 0x18c05f8708827f 0x52428383f70dce 0x199c055876501ee 0x3de09f809700e6))) (q (q (w 0x2fc0c680db196d 0x1dbc65a83c5027f 0x11d403a875d012e 0x34e069876501ee) (w 0x8942c582030675 0x2654479829b0a8e 0x1dd42fe8c4d056e 0x199c383814901a6)) (q (w 0x3d403a809700e6 0x34e07b80fd08ea 0x151c14d82270b1d 0x2f8c47989950dce) (w 0x17f462682b70292 0x126c3b3877501be 0x11d407e80d30156 0x1d7438380f501ee)))) (q (q (q (w 0x25c039866700ea 0x198445c40738ee6 0x25e293862e80eb 0x2e6402c88811125) (w 0x159c28781908157 0x249c03940d38bde 0x12543058c9681eb 0x14c4123883481ef)) (q (w 0x3f600e8781056e 0xcec38f8cd70881 0x54e3a580fd044a 0xd43f280e5136d) (w 0x3f40a98495093a 0xc1c1e041538e96 0xcec0a985d70936 0x1c7c07e874b044a))) (q (q (w 0x6c6380807282a7 0x78e24a849d155d 0x3f4101c2db00e5 0x84e1d6891081fb) (w 0x249c03988351755 0x2aba113c2b70e3e 0x2a5216dc4bf0992 0x177c493832b0842)) (q (w 0x204a198c2970e72 0x18c5ad4367803e 0x208a1c8c6fd015a 0x209c25787fd1876) (w 0xe421d2c01f0e72 0x177c493832b0e2e 0xe4600f8739052e 0xcc60c381810661))))) (q (q (q (q (w 0xeb611c84630b61 0xe4416583a51139 0x2b407f81370dfa 0x1e3c06f89270656) (w 0x7c39c85df075a 0x2ec0308b5a826f 0x2db418f80490b36 0xb2e06f87c90876)) (q (w 0x81407383dd199d 0x17bc18485750ca6 0x83416584a7074a 0x1e3c09b81af03ce) (w 0x1ce421b8331075a 0x39e1b3801f0bbe 0x29209bc0cd1529 0x15ac4d140a58a1e))) (q (q (w 0x17bc307864c840b 0x26fc41c82608597 0x159c41443098bbe 0xcae33088bc863f) (w 0x210206ec01f01b9 0x4be266812f09ea 0xcc62ed844d1455 0x1b2a1b3c7bd00e5)) (q (w 0xe462ef843f168e 0xe963f780470fbd 0xeb600f80890fb9 0x8c1d380db1761) (w 0x13a408284030802 0x19c4435893f01fe 0x8e09d8483017e 0x8cc16784890e49)))) (q (q (q (w 0xa3606a828c875f 0x1ca1e1c4af0a7d 0x3ac36d42918522 0x17943f343cb81e6) (w 0x1fc401e87e087ab 0x2061a9808087bb 0xa121f3c9a500e5 0x1f5a20cc04d0096)) (q (w 0x8a220dc7e7007a 0x1ca114cab70dea 0x2844039445b9162 0x217c0e7824a88bb) (w 0x39c3ac4463859a 0x1f92073c7ef074a 0xd6c04340dd81ba 0x2bf2235c8d90942))) (q (q (w 0xd2223bc24f0b3e 0xdac0364349860a 0x33413444a18ad2 0x12a40bb44a5847a) (w 0x38c1b4843a82ef 0x12a626c80ee81c7 0x12de4bd8c3d12ed 0x102c0af82550c69)) (q (w 0x12ea12ac60b092e 0x24041cd44bb801a 0xd941a686ed0dba 0x13461648758897f) (w 0xb243cc44d78e86 0xd6305803489cf 0x13d63cb80890f31 0x14062b984d511ad)))))) (q (q (q (q (q (w 0x57a25dc0130975 0x2b6a286c40b0c16 0x235424fc497093e 0x149e0a4826e8a43) (w 0x17441668c7d0c35 0x9761a9825c8a6b 0x11fa1f0c3ff07c1 0x13e4550447f85ce)) (q (w 0xc740a88301107e 0x10ae1f9842a89f3 0x167405a8ab90049 0xb3c59a8c4d0a62) (w 0x8a012c5c9045e 0x1d6205ac7530e8a 0x288c29f456d943a 0x62432e87510ace))) (q (q (w 0x2d63ab874b016a 0x181c37282d9141d 0x1cc253875707d2 0x12241d7853f09d2) (w 0x2d42b6813b0e06 0x6f43a840b58eb6 0x7c132456d8eae 0x164e50e857f8e96)) (q (w 0x16862c984890eb1 0x1ca2d2c7c10e91 0x296c3ab45b193f6 0x129c3ac83af00e6) (w 0x1c0c09d84e50b26 0x10c22c9c5a10e82 0x164a218c5a90b76 0x40205ac75b016a)))) (q (q (q (w 0x2aa080c0610182 0x15b460680d303f6 0x1c0c22987510e9e 0x1d5c3ad80b50e9a) (w 0x2d43a6865f09f2 0x4ba055c7570eb6 0x3c407685070222 0xb64550829b07e2)) (q (w 0x28d444980c30b76 0xc2c4f186c50826 0x17c432f831d02a2 0x1c0c303821f0366) (w 0x1d2401e874b098a 0x1d6c05a874d0156 0x254c19c40ab8eae 0x8b411940b5867a))) (q (q (w 0x34e05d89fe8187 0x3b63a880a30e9d 0x137c34e86d509ed 0xf343b8411187ca) (w 0x21ac1c184e8825f 0xcaa0d9c483017e 0x267c325421f87e2 0x12b41e3432b8ade)) (q (w 0xe7426782588673 0x8f611e807284b3 0x11321c1c5a91399 0x198c037439d8bb6) (w 0x86010810480df 0x3e609c80bd01f1 0x1ca0b2c16500e5 0x99c039426384c6))))) (q (q (q (q (w 0xb6616c807284cf 0x1ca134c26900e5 0x91c068426184c2 0x336066807281a3) (w 0x1ca067c0cf00e5 0x177c03943c78bb2 0xf962ee8072879b 0x1ca14bc29700e5)) (q (w 0xa4c039416982d2 0x8e611c80728527 0x1ca11dc23b00e5 0x5ac03942d785ae) (w 0x5be0b7807282d7 0xa6214dc2470535 0xb7c0394299848e 0x104e48b807285bf))) (q (q (w 0x912226c67f00e5 0x27240394245848e 0x137e46f8072895b 0x1ca27bc9d300e5) (w 0x2a0c03944f9937e 0x164e52980728adb 0x1ca2d0ca6b00e5 0x26c403945d9942a)) (q (w 0x177e49480728bbb 0x1ca300cae900e5 0x2c8403946038e1a 0x186e44b80728c0b) (w 0x1ca311ca2700e5 0x2b7403946279442 0x18fe5f880728c5f 0x1ca334cc5700e5)))) (q (q (q (w 0x307c03941d583aa 0x19ee61d80728ce7 0x1ca199c33300e5 0x2d14039467d98d2) (w 0x1a665c980728cff 0x1782354c94b00e5 0x15e403945e1848e 0x76e12381da8af3)) (q (w 0x10ca1efc3df00e5 0x20c40394433848e 0x9ae13580728d5f 0x1ca169c2d300e5) (w 0x1b04039443f887e 0x107620e80728d73 0x1ca210c42100e5 0x91c29d46bd901e))) (q (q (w 0x15162a280728a77 0x1ca13ec27d00e5 0x91c159409f813e 0xc4618880728567) (w 0x1ca004c00900e5 0x91c089415782ae 0x5c60b880728227 0x1ca123c31300e5)) (q (w 0x39c03943138722 0xc26184807281cf 0x1ca1c8c4a500e5 0x2940394137826e) (w 0x129625b8072814b 0xaa2039c25500e5 0xbb44548a2d0b8e 0xd431842558272))))))) (q (q (w 0x172c09f40358e6e 0xb8c3e887e9027f 0x78c1e28475003a 0x11540a68034896f) (w 0xd633283c70406 0x1cdc28284c1155d 0x53622a84b70cca 0x11040a6855701b9)) (q (w 0x16620a6c4b70cca 0x12dc01a814d056e 0x7417187d10b96 0x8bc15940358292) (w 0xa6c781006a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491011),(1,161634048204819),(2,25994340335139282386731012),(4,127008962437172),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(14,139103321989303),(15,16980287575),(16,20343112761349),(17,477434892520013879),(18,4612100397426291433525),(21,76472232855000398014202001),(22,17114833059),(25,14228693133),(26,9335065928875164311638),(27,69827377856597),(29,74356280566225577106915463),(30,15100207189),(33,47832446869511),(35,138546787311701),(40,67102983902946036691419280),(41,8781690615065086386311),(42,76473634987712128990503090),(44,1148550411634647175),(47,91880170278820815076229125),(53,1013416030306050068),(54,130857387475110),(55,1139543211641413805),(57,42041825443646537109557233356562014260),(58,9335137999664482885840),(59,6493974569610130817159),(60,633898146713231507827038060704),(61,631425893818038048723517841570),(63,1103486374659940518),(64,129757740572709),(66,1148557009174143191),(67,9445872513900143747292),(68,16979255381),(69,572008835561480196),(70,9445881502405955821775),(72,68009752068149049088393352),(74,572025875844210733),(75,42540427933790804815619321815931297954),(77,14227628085),(78,571997517233665424539738456211),(79,8449626697142906290228),(80,4362526773),(81,1085494519158989007),(82,1085494519158644788),(83,9445872500154771898583),(84,8523265057949247488166),(85,12953387134),(89,15905955972),(90,633901773564405268765692149920),(91,1010197459805552099583928664130),(92,15302402225),(97,12013510709),(99,2535588431865529432613399273373728),(101,563003285440069692),(102,117107988783156),(103,117107988668468),(104,81923415244853),(105,1787965339640979477),(108,9408924972109620846768),(110,16980410582),(113,51682885427207),(114,77380587638373577205080233),(115,1135024766794563636),(118,132505581248680),(119,8523395679932774629508),(122,869298643609600052),(123,1139543212245655771),(124,4362510381),(125,3556909064),(126,9335065928873889210454),(128,3556950021),(131,1139490979067232343),(133,139649050722388),(134,130300651741281),(136,21103969179243074370796425744388554818),(137,633901773564576426994424938549),(138,37783211944480909438763073),(139,51130982113313),(141,130300517253180),(142,436899743134810124),(144,1130525566757953671),(145,4612122900578739322892),(146,1153060607929049172),(147,1148557008301678808),(148,1139528366354497600),(150,42374010715946587046437488984683856004),(151,1000293939749523462321034723360),(153,1148544913740849359),(155,9298118361792853803060),(159,477432143741042743),(166,68009973514655674854457397),(167,3910970979345934680080),(168,123706333732928),(169,5192923329040788661440606227841077),(170,77078356160951919358484642),(171,609124836751513567388557918260),(172,5172618633494152180603390147264674),(174,140200619008163),(175,75566940564456010818404530),(177,160531650748420),(178,95119098552372),(180,92919806599220),(181,125905424130100),(183,125905692565556),(184,4888650045273899197649841059971124),(185,7932987261437885997188),(186,8389058613),(187,531478088451285014),(189,161631296610310),(196,92367298945108),(197,8523364137141049639047),(198,35062759892945772688343046),(199,1035927981531652233),(200,74357719596934550942761128),(201,596756620619618681836570779817),(212,7181353014),(213,4280059002999605207060),(214,1806001728584532012),(216,1031430430090666036),(217,6510256160),(218,77380144857956366622785709),(219,1013427578131185728),(220,1144014372185055295),(221,4021867631414518071340),(222,9408924972108614131874),(223,68726724976693),(224,102266259734690),(226,1148557008301646014),(234,9335065917327406268468),(235,105016045478050),(237,76473450461726243992961077),(238,76473450461726245536759977),(239,76473561187226684604555432),(240,1040455773166428295),(241,9335065932723589333078),(246,4686035980963893723189),(250,77078282337941328869294242),(251,30240126795781),(255,8389304380),(256,1139532216055480488),(257,139101174472756),(258,72846303883324159557943441),(260,68723839180817),(263,69820151979125755559075862),(265,563017031415865413),(266,9335137994714264248482),(270,869296994543485073),(271,9335137992517187469517),(272,9445872508950126370961),(275,64684652643871108207657015),(276,5192893617573151353025794319310973),(277,1139516821416157346),(281,8389042226),(282,262463238002880242658658484246),(283,76473450452700903064961188),(284,12282388532),(285,12550823988),(286,12013690932),(290,100067571884085),(291,7932928714642998607924),(292,9408852906269715611783),(293,32988905898004),(294,270245116848013317),(297,9445872508951536042172),(298,1819524075560116279),(299,954868682508107837),(300,9408947489558740271319),(301,72846599242925462586622168),(302,69215615381411441928478740),(303,8781690634858510205062),(304,846777896022474804),(305,9002857885867223318580),(306,139102583947432),(307,9002839868169239298100),(308,9002857882567748780084),(309,1031441425005322292),(311,9445746394417134674080),(312,34088551759894),(316,1823994135116398598),(317,287234129043011769866664542228),(318,594280438199043146579419643956),(319,1013431426489106600),(320,16980426966),(322,855785096552431766),(326,83018832584736),(327,9482775009796506255552),(328,106115288719412),(329,101717107875892),(331,106115288604724),(332,105565532897333),(333,101717040758837),(334,69827377619015),(335,609133602681357510002217107588),(337,531458295094239270),(339,8707894651365021622478),(340,4362584124),(343,71334445664062866655125668),(344,9445881516149381390512),(345,9298122900023875641394),(346,2535588431865418729630958879211552),(349,563013732344012859),(351,9445746397716005126289),(354,572015433302417463),(355,139103657697473),(357,9445881510652762874046),(361,72846082535910471099482164),(363,139100906020916),(364,106115557072948),(365,9408852910117939150934),(367,139100905906228),(368,76472860093822003204071487),(369,1139528367697477686),(380,9076811514592278274198),(381,869299743725289634),(382,106115691282594),(383,9408947497255321641123),(384,9445746396066469290144),(388,69219010019235597269631028),(390,860288146155643045),(392,8449568153646620778548),(393,544758907139085347815174963252),(394,77380661335251488196714671),(397,1842008532686258180),(399,9408924972110761935031),(400,4612235521357964099629),(405,633902378359595188228338614447),(406,522450546083667988),(407,571983915489803958286568579094),(408,596756922851226724925772922944),(409,9113723013287768260660),(412,53332153065504),(416,80273342496835),(417,1135023662652203101),(418,38387305919408949462474773),(419,1040401338749927479),(420,633902378470266619079572250797),(421,887298196832829572),(422,896305396087570564),(423,1139543212379906212),(424,124804368744580),(429,76473561187227784720392404),(431,116561924366468),(432,125358017388676),(433,125358554259588),(435,9408969986663806828596),(438,609136020754362200886062203014),(439,9408970008103478436002),(441,117661570228358),(442,126457663250566),(443,631418941572179507526986375302),(444,4686036009553343733807),(445,4685909891720541642772),(446,1148541614467752086),(449,1130533264211607716),(450,9445881521099734106327),(452,10847216970337171456006),(453,19949084011750378241654793),(454,563003285440168001),(455,47832447229972),(456,9002970478055991173172),(457,1010196854899825853960200667180),(459,4686036009553142407215),(460,262472306053458114634320543810),(461,15503483006),(462,72846304058987637320040653),(463,3173137251242355195924),(464,129757741752483),(465,119860593524899),(466,138552828133500),(468,563003286044188737),(470,16980508759),(471,8389402677),(476,1099004218328096973),(479,1769950940997263366),(480,76473561187221734990135458),(481,69827377766487),(483,16980549684),(485,1080982120351064196),(486,16443416628),(489,572024230267854903),(490,15436791927),(491,1062976521022120100),(494,1144038014773264510),(495,77380587498725151291490356),(496,4612208489316315996228),(498,16443547700),(499,77380144655275139454468148),(505,1031444175731146949),(506,9445872508949925068945),(508,14462778808784243572742),(509,55011511845290072500248596),(510,139103590449315),(515,64877494984723),(520,4612235521360111845453),(521,9002857885867558862900),(523,69215615241799853479993365),(524,855785096552194183),(525,126458938441940),(526,8892199931175960346676),(527,50583239688212),(528,959370087072161844),(531,999917328870719671),(533,604183958291987807583545737422),(534,990910679573102740),(536,1130522268021588116),(537,5192923325414011220623765154676789),(538,119688342092277902438055968),(540,4612122918174482604093),(541,51682885550102),(543,990910679572701236),(544,1153060608667254972),(546,8781690633207967834281),(548,999917878962077846),(550,74357940746170611323273268),(551,572010483352567863),(557,118210453495860),(558,633901773896662832674883518516),(559,123709488275639),(560,9445818447611515347106),(561,572025875709927444),(562,218257487446025),(563,9408965510005369061569),(564,69825297080375),(565,5192923329948073398542925179461794),(566,9076811514592278274183),(567,1148557009375502524),(568,69827377504311),(569,8389304385),(571,37783211994006760236425236),(573,32038969482772916761436166),(575,14352044306644888641580),(579,6510190624),(582,68726725238869),(591,1139542661952872654),(592,1085494518219399334),(593,9408979020804720935127),(594,633902376256387097212742672436),(596,9408879927867479441540),(598,77380144655275689948479540),(604,17614218290707897049534109230584750124),(605,981900731069595794),(607,571996005891846866384056254519),(616,138549739921469),(619,138551351377981),(623,1139514621251829812),(627,963875881762865213),(630,1148557009375387855),(631,499942443484299308),(632,522470888793849933),(634,1139528367697559616),(635,9076626847213594787892),(636,1022420481855488052),(639,76473819441644813566705826),(640,77380661434359820211380431),(641,1139516820946182196),(645,563017030140862524),(646,76473634929166983102111922),(648,15436906723),(649,134155788198051),(650,8523409190731657134287),(651,9076811516241478590662),(654,129757741613220),(656,5172640920344384834622034013593762),(657,130857387319462),(658,5071206587893929989214439466221718),(659,9445746394417134674113),(662,572025879535558743),(664,32989040254996),(665,9408965510005369061559),(666,563017027187785773),(669,864759856120029237),(671,8389402718),(672,5838733319),(673,69823350931511),(674,8892371100948961239092),(676,200118431744044),(685,9003042556543501705380),(686,563009333223923732),(687,1135039063399170220),(688,77380550699847784177467564),(690,69825498677327),(694,134698496589876),(696,9445818463005819134127),(700,4787215711312250152694669764755508),(701,292764215503224854),(702,8523220012053610373207),(703,16980295848),(704,522450545680744467),(712,563009333559468052),(713,1139516820878950452),(714,680108418610380838),(715,67625804152854),(717,2435177404754204606468),(720,1139516820879081524),(722,116559507857461),(728,9002857885867223064628),(730,8892199938872743084196),(739,1819512527936528430),(748,9002880406064718970932),(750,631425893670518123384370642996),(751,9445759892569551437840),(752,139103723774005),(758,1135007167360188469),(768,125356741148724),(769,77077913200372031916605492),(770,76773910812992501776638004),(771,77077913330993465621053602),(777,9408974517204422500559),(781,9335178524913699397684),(783,12684599381),(785,8117540287063797047348),(787,8449437548706731819060),(791,7859209280796557885492),(793,46733271162933),(795,968375087236694163),(799,1112492474402897972),(800,4990044759106894469259077324824638),(801,572010484829003831),(807,1153061708313116862),(808,5172633490890096238072543470485671),(820,1031427681043161140),(821,9408924972111030304974),(823,1751936540138848260),(824,53332018872340),(825,72846082535909921343668276),(826,1787965337157812228),(827,4612100396326712680468),(828,1751958533056086060),(829,8892344059558377046068),(830,5132046384833039917103664709517364),(831,1139536614974136372),(832,9445818464105129156777),(833,4990069521537040648312524694274216),(834,1148536114761842854),(835,423386197419933718),(838,981901280825409620),(839,1148550411634614491),(840,3186983),(842,3252519),(843,1328598176105644038),(844,8449563654995467116596),(845,32038895686787773938122796),(846,14499618272979467206722),(847,1783483730447679532),(848,14794766178158820032578),(849,125358352932996),(850,1842030525603495980),(852,9408979020804250681396),(854,1040401338749952055),(855,77380587593326032367927348),(857,3350847),(858,8389320789),(859,14942340130748496445506),(860,8855504620655411175476),(861,130300651741244),(862,1148524020133584948),(863,3219555),(865,80273342496875),(867,125354124558468),(868,954843394345042004),(869,864771401797632064),(870,1134987379439861884),(875,1143994578694602878),(877,131951194325124),(878,963850593599782998),(879,819735405523927094),(880,126453636186244),(881,8523251547150365327510),(885,77380661308244735987212496),(886,1008886589873487968),(887,6715272442052011335733),(892,3910970977696532979718),(898,1071983720276615343),(901,73752777022235678772707524),(904,140200551833772),(908,4362256404),(910,36876591452319024235061298),(917,9408924972110761820336),(918,563000534983155732),(919,14832082997),(920,9076622334264158462005),(923,9445746396616225054880),(925,1148518522240155671),(926,563003285440143392),(931,2147663877),(938,103915861745684),(945,19275956037725488262696618093675855876),(952,14905541226988472623148),(957,1148533915738488982),(977,572024230804987983),(982,9335137994716412027049),(984,9445818464106740195533),(991,1139543212245663940),(992,8389304373),(993,522450545815232532),(995,77075810226508334890238102),(997,15302557813),(999,1139535514053419196),(1013,53332488618049),(1020,53332018733109),(1026,140204712927415),(1040,1148550411231920273),(1045,572025880072405054),(1049,47832447057940),(1057,572025879938170940),(1062,130306355986516),(1064,9372080965826292457557),(1065,32039854985043497655115782),(1066,68725986926624),(1067,77380587498748243787415740),(1069,77380661380308377741394082),(1071,69827377856572),(1072,9335137994716412084412),(1073,2617507847),(1074,572025880072536158),(1075,46732935602212),(1076,609124836788429574634028155030),(1079,141304224088128),(1080,3691421732),(1081,8389042212),(1082,572025878461554743),(1083,77380144655278989490118816),(1084,69827377872958),(1085,77380144799408472895103136),(1086,30240126828564),(1089,59927746158624),(1090,1153060608666992819),(1091,950363987329343654),(1093,262470492037476332793191841836),(1094,53332152868884),(1095,3691249671),(1098,9076626847213796114495),(1100,1148557009375371469),(1101,16913301621),(1103,1040457421293019302),(1105,122602056712224),(1107,9445872508950931939516),(1108,571992890495336480),(1109,1071983718196240553),(1110,2211045118801780238390740591689772),(1111,1148522920622260386),(1115,572022030372397118),(1117,9335052421375286984858),(1119,382843355748802580),(1122,633902378470275654318923940002),(1124,631425893670518139329705582754),(1125,69827377766453),(1127,74357940935341591244529842),(1129,33551602609416438540681262),(1131,9445881522749001547998),(1133,77380144799411771899838671),(1136,522450545815232548),(1137,1107986675685154966),(1138,1139536614974398628),(1139,531458844581601318),(1140,75566866777478066511241399),(1141,1144046262788145329),(1143,77078245480472634096861318),(1145,69827377856604),(1147,53332018872373),(1148,9003042556543971393685),(1149,1153054011731607725),(1150,980480551227301165146501726217),(1151,1148555905367113890),(1152,572010484829044791),(1153,68175560081475),(1155,604183958513105492054295412821),(1157,414377898519330836),(1158,1148557009375502556),(1162,81919790981188),(1164,116561924366501),(1166,9445872508951536099516),(1167,1148555359906676919),(1168,563003285440045109),(1173,563000536661000252),(1175,4280027468455894876180),(1176,53330676531248),(1177,46732801359908),(1188,7121298999747529801873),(1190,531454996156563478),(1191,4353823453049633685526),(1192,1031448573777313925),(1195,138546250604636),(1198,75566940623001156706558099),(1199,1148553160883421371),(1200,1040437078246555702),(1201,53332153114677),(1203,9076811516241478590614),(1204,311992929939422362203222278210),(1207,9002984003701568995476),(1208,8389140528),(1210,1153054011731583152),(1212,116558367203460),(1214,1139543211977056432),(1218,9408965501208202059959),(1219,9445881521099733999806),(1220,9445602263833815302289),(1225,1148557009375518910),(1226,77380144655277889709949088),(1228,77380144799408473029337248),(1230,5838921781),(1232,9408924972110828724393),(1236,69827377725500),(1239,9408708773487305965734),(1241,16913170549),(1243,9445872513900143747260),(1244,1108012517093875847),(1246,51682885673015),(1249,8389402704),(1250,47833118334996),(1251,8523251547150365376678),(1258,9445818464106471612592),(1260,9445872508951535780027),(1262,1139534415481462938),(1266,9408924972108614082722),(1268,1135039063399170237),(1270,1139516821281816738),(1273,47834460635158),(1274,1135007166018068534),(1275,633902378211998707192077582498),(1279,1787965339640979460),(1280,7121289990348714803263),(1281,2147549189),(1283,64875347238931),(1285,69825498669088),(1291,47833453936695),(1293,124809201172684),(1294,140204712845505),(1295,13221855373),(1298,77380661434362020106969276),(1301,981897982156210240),(1302,69822679752751),(1306,9408924968810079289520),(1307,563003285440167968),(1308,138546250604604),(1309,9445602261634725052576),(1311,68727262240860),(1312,563013731270230075),(1313,9408965508355497582782),(1314,572024230804594735),(1315,68725986992195),(1320,9408979023553701355727),(1326,1153061706366836926),(1327,4612208486566060204064),(1328,563013731270271035),(1330,1004420927289540672),(1334,1157525168114368566),(1335,262470492037476332790708486148),(1343,141295700901952),(1346,4686022498754461556768),(1347,572025876515348512),(1348,1004420926618452022),(1349,108312969494662),(1351,125358956986572),(1352,631425591586592153365460287678),(1356,76473819383094722090934476),(1357,9445881521099398504670),(1358,9408947493956987895931),(1360,119860593524904),(1361,32947139699609123953328172),(1364,47834259308599),(1365,1085494518957400239),(1366,3579082729299831693367),(1367,981902380337037398),(1368,9408947493957323702462),(1370,77078097884006443927306402),(1371,9445818439365111021713),(1375,68725987065921),(1376,1026940575633998021),(1377,604183655986736918782690312340),(1378,77380661402830224773333190),(1379,122408425186410819356295234),(1380,119688342092277903713206338),(1382,1148550411634393254),(1387,9297978721614351212598),(1388,968379483134885942),(1389,131956026753228),(1392,2576128490155799620174094440783916),(1397,6789226075724599967870),(1403,130307430326404),(1405,7674638256168252850309),(1406,563017030878896181),(1407,131407076188294),(1408,53332622876737),(1410,1035951065436692533),(1411,76473782561672966145056988),(1412,9408852905718483189922),(1417,1099008066954502308),(1418,572025878461734974),(1420,9076770979996407218326),(1423,10810269458237556883522),(1429,1153060606586691772),(1434,563000534513369133),(1438,74356059178275094828253334),(1440,34088551882774),(1443,9003002018649834406021),(1447,114903663280136),(1452,140200551743650),(1453,47832446959624),(1461,103911633887282),(1462,51682885427238),(1463,17047142519),(1464,14362787959),(1465,1148555359436914863),(1467,9076798002144061571207),(1468,1139534415213011140),(1469,76473450434700800018350225),(1471,53330676531260),(1472,563003284097843253),(1473,1134976932871233628),(1474,9445881516150522241214),(1475,999917878961823879),(1476,999917878961578119),(1478,46733606707253),(1479,1040455223477985427),(1484,1148550411634647238),(1487,9076838537839242788999),(1490,4362256401),(1491,47832447057928),(1492,4686035998007800373303),(1495,1008926177124515936),(1498,1315097824127787012),(1502,9076838540038265684103),(1507,47832917008437),(1511,572025878663061566),(1514,9408695262138332397718),(1515,46732801130504),(1516,12684025909),(1517,1148522920622260288),(1521,180241),(1522,116561924366485),(1526,1139534415213011077),(1531,46733808074805),(1533,73752924623199410583937044),(1535,262463237744594295481530769412),(1537,9408979013656820318262),(1540,1139536614974324900),(1541,9445881521099398504638),(1542,1148550411634647206),(1543,9445881521098123124919),(1547,1099008066954502340),(1549,1335422),(1554,14905446628856175190060),(1555,563013732343971891),(1556,68726725189692),(1559,1135026966690889852),(1560,126458468614348),(1561,9408879910273146044582),(1562,141304358510688),(1563,391858251249393671),(1567,9003096601389706879145),(1572,5192923329041194566371423450169506),(1574,68727664771132),(1578,1085469776657326242),(1580,105015642783906),(1586,596756922851208694582801146018),(1601,4686022498752313917487),(1602,887255859863134228),(1604,76775866424604137023193254),(1605,9076883578784056729766),(1608,77380144848943670346776751),(1611,9335178533710396661980),(1615,69827377872990),(1617,9445746381770670342309),(1618,563000536661114948),(1622,572010484829167671),(1624,609139345632452554493869236386),(1629,9408915964910768808070),(1632,103909553528885),(1633,9335137994716412084388),(1635,72846303851796762539081878),(1638,9408979020804250935458),(1641,2147647505),(1642,4362240017),(1645,1130507972356915350),(1647,1139543212245663908),(1651,77379554490089513927573649),(1653,116562259910788)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720568 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18f441583d10731 0xb4c3f643998bfa 0x52438f814d052e 0x1f04339414d8e96) (w 0xe940a4814d0fda 0xd638f87d1006a 0x319207dc06301f5 0x1f9c3a587e5052a)) (q (w 0x89a0a6c7ed0e3e 0xcfc07e87ef060e 0x1e043338149067a 0x3f63f68225029a) (w 0x54c113c2330fdd 0xa5c11787ed0cce 0x1d2c0a6878101fa 0xed428e40fd8292))) (q (q (w 0x193a0a9c54d0b1e 0xa3e2f78653051e 0x16e42df865100d9 0x135409985731156) (w 0x25d450d44b786d6 0x122401244c18a56 0x1712012c26d0002 0x10aa2ccc6110476)) (q (w 0x10ae22984090bb6 0x1e5a23bc5d108ed 0x194638d82ed0cf6 0xbb418e82570551) (w 0x1eac3ec88fc8ce7 0x1a5400184648cf7 0x37c3d581030cf6 0x10ea001c13b0fa2)))) (q (q (q (w 0x2d3a107c687041e 0x1424232821306d2 0x9dc34f84b90df2 0x25405886670292) (w 0x12cc3cb822f071e 0xbcc17884a7096a 0xd1c10786ad0ca2 0x1f4c3a484550fae)) (q (w 0x1f6406f87dd0006 0x17243e885e90f56 0x11ac3a440038bfa 0x1c6c3ea85d50fba) (w 0x192204ac6650fae 0x83e2f8860f099e 0xeec2de8be504d1 0x198c12989b7046e))) (q (q (w 0x1e3a109c3e50406 0x1f7c3fe87ef08be 0x11e044804685e3 0x1e9a1b4c7c10011) (w 0x1c3c07744b982ea 0x2fb425c450988a6 0x259c07887790a12 0xcc43d244b98bea)) (q (w 0x124c51543318f3a 0x12e418944938932 0x14542638b770926 0xc4e2fa840908a6) (w 0x124e2d385b704cd 0x6aa1a4c6590691 0x2a1444541ab8ba6 0x2d411589948973))))) (q (q (q (q (w 0x8b413340b58cc6 0xb0c20b80ca8457 0x239a20bc4810cee 0x7c62f381f103e6) (w 0x6b60d686b105ed 0x89a17bc22f16d5 0x17343f682f708de 0x702113c781045e)) (q (w 0x89c14b81b10326 0x1c7c2b3856f0fca 0x2aba0c9c7ed0f32 0x16344ba8a5d09a6) (w 0x8940c9830b0c9e 0x1d2c3f687990cba 0xb4a0a6c799029a 0x135c15a41938292))) (q (q (w 0x6c62e4874b0e9a 0x12ea113c87d0f1d 0xea15ac40d0816 0x12bc045403b80ae) (w 0x16cc558408b8182 0xbde0b0887085a7 0x186208dc11b0a39 0x22bc325440b8b92)) (q (w 0x18a42b884de8977 0x1d140d887588a13 0x6c63a68743027a 0x15c626e87590912) (w 0x1d34266831f0ea1 0x18e4055857f0ae2 0x15fe0048750863f 0xc7e22f831f0ead)))) (q (q (q (w 0x1c0c14881930ead 0x62602381888523 0x313442f88831159 0x1d143a984d10272) (w 0xba417785fd0c2a 0x185425a84d10552 0x4bc19144d18312 0x82441086e4825f)) (q (w 0x309418f87408b1b 0x196c5c2827f0b1a 0xb9413c812f0eb6 0x4e416483230a82) (w 0x1d3420387450ea6 0x4be2f281890a7e 0x37c0a883e70e81 0x1c0c37280fb17c6))) (q (q (w 0x8a418fc7430cce 0x219458a856305ca 0x4bc3a180ab0cce 0x17940c4853f0e9a) (w 0x3b41ce8aa0825f 0xa7a114c7510e9e 0x12f45a3842f0132 0x176c13f82f908da)) (q (w 0x1d3c07682290bea 0x102438187510eae 0xc7c3ab409988a6 0x196c5c240ed863a) (w 0x193c2b3875084ff 0x129c268875b0cb6 0xc8c1728757025e 0x1d2c00f84d70272)))))) (q (q (q (q (q (w 0xc7a14fc7430132 0xd1c33382e5156e 0x1d043a8831d0eae 0xa7c05580990e96) (w 0xb3c14842f9856e 0x2643a5818905f2 0x37c17a4291853e 0x2dc20286b3087a)) (q (w 0xfdc07640b791a6 0x199c23a84a70a0e 0x187418e8151025e 0xa7c05585fd0522) (w 0x2643a581890b92 0xc742b840998eae 0x12bc097875681db 0x1d0c04c874d0156))) (q (q (w 0x1d3400f843701da 0xebc3a640ed8132 0x8a43ab412f8132 0x72c54384b88313) (w 0x320c193848508f2 0xb0c4218afd0286 0x72e2e485e30bfa 0x2b1c45b81f3193d)) (q (w 0x1b3c3688aa30cf2 0x178c30b85490aca 0x7c60f8863c83e7 0x223c2328a030ce9) (w 0x74c3a08ae1140e 0x31342b286051592 0x14fc505848711e6 0x1d143a984890276)))) (q (q (q (w 0x2ac2fe85e30c72 0x4be09780990e9a 0x62607681890e95 0x13a408a83c9157d) (w 0x122408ac61d0bfe 0x1d0c0a184d70453 0x2643a68745025e 0xa6a097c5c90c2a)) (q (w 0x21bc55b80b50606 0x51418e87030eae 0x2f4372839f056e 0x702148c74501f6) (w 0x13a40b783e31922 0x16f423a85790402 0x26dc4ec82530b72 0x1d5c437854b042a))) (q (q (w 0xc7404c874d0e06 0x5be09787590406 0x4bc3ac80ed0521 0x1d3409d874f02de) (w 0x1604002416f8132 0x41407f806100ba 0x2f42e6813b0f86 0x1d3407687450582)) (q (w 0x160b787430132 0x152c2fa8073069d 0x175c3a787510312 0x1d5c002812f0eb2) (w 0x1d02002c0ed0e96 0x7430d86311982 0x17600287490cca 0x1aa039c3f7057d))))) (q (q (q (q (w 0x74c0f9406b817e 0x120447984110542 0x172c2fe882b0a16 0x3b62ab8aa08133) (w 0x195c2f884c51189 0x1438182650baa 0x1d2426b81fe825f 0x2ac0978759000a)) (q (w 0x142d2416f8eb6 0x31412e8bf68313 0x1aba0f9c2c30b9e 0x25f403a811303f2) (w 0x175428783b90cc2 0x1d340a181b280eb 0x1d0c01c835f00ea 0x152c1a781df182e))) (q (q (w 0x143a487030baa 0x1d2203ac7510eae 0x262089c0050752 0x44c3a180ab0bc6) (w 0x143a487450ea6 0xf4263874a8133 0x142089c0050e92 0x158c294852b0886)) (q (w 0xfdc415886505ca 0x199c2f185050a0e 0x44c2fa850f0156 0x1d3401e874b0146) (w 0x1d5c03a87590132 0x1463a880050e92 0x7cc41580090371 0x143a486390bc6)))) (q (q (q (w 0x196c3d88aa08227 0x1d2c05185670d1e 0x6ce0028749007a 0x44c3a1806b00a1) (w 0x2643a681b30eb6 0x1d443ab80750eb2 0x1d22028c0050e92 0x21e2035c00506d2)) (q (w 0x1d5a03ac75b0372 0x158c3ac80750ace 0x44e20b80088133 0x1d6400287490132) (w 0x1d2408987588133 0x1d6a089c743000a 0x172c4798619153a 0x1d5a0dcc0050e92))) (q (q (w 0x105c0dc854702e2 0x14ac089819103f6 0x14425387430132 0x1d6424085f50a1e) (w 0x4c204cc0050e92 0x13c409a85a30b2a 0x1d04151888b0e7a 0x79c382830703fa)) (q (w 0x142c0e987450ea6 0x120447985e30bfa 0x143a485cb0156 0x143c295819102f2) (w 0x10e4570411380d6 0x1d04089856310f2 0x23cc28581d300d6 0x2ac2fe84ab0962))))))) (q (q (q (q (q (q (w 0x1d4c3ac84810132 0x17d402884a70e8a 0x3ba035c0050e92 0xd3c01c84dd08b2) (w 0x143ab854b0a32 0x129c03585d50a1e 0x1d6a035c70300a2 0x152c0d98759006e)) (q (w 0x143a485470eae 0x1d5a01bc06b0e9a 0x31449740998d06 0xe467580990012) (w 0x146428d835302c2 0x143a485cb006e 0x1d6201bc5f50a1e 0x2661f285d50f82))) (q (q (w 0xde0028749006e 0x26600280990e91 0x24ba089c1db10c1 0x146428d835302c2) (w 0x44c3ab4191818a 0x1ac3a681890eb2 0x17ec64b87568227 0x1d04097875b07a6)) (q (w 0x182c2bb80ec825f 0x199402e83df0882 0x19fc09787430406 0x1ac3a6850f0e06) (w 0x2404c80370ac6 0x1e4283405d8226 0x1d5c2b5866701ea 0x1d4172874302a2)))) (q (q (q (w 0x129c381863910f2 0x158c035874d00a2 0x1d640898009006e 0x1ac3a6816f00ba) (w 0x4e413c8254806f 0x1afc38e869c80bb 0x9d4022817b0d26 0xdc3a8404584e6)) (q (w 0x120405581b0806f 0x14401e874d095e 0xdc3a5804704ca 0x1d4201bc0050e92) (w 0x107c1a98547182e 0xf9401b84750aba 0x2fc00287490f82 0x632028c0050e92))) (q (q (w 0x1ae07f8105007e 0x1d4c00e813f0e81 0x1aa03ac0050e92 0x1d4c05f81390b96) (w 0x1d43a180050e92 0x127424a8aa1078a 0xdc23a80510eb2 0x10041aa8b1e80d7)) (q (w 0x1d0203ac02902c6 0x137a03cc5e70afe 0x19544db854b0656 0x4f427483e30eae) (w 0x1d3401b84750e06 0x17c43ac860900d6 0x1d2402880470e96 0x18e40558743000a))))) (q (q (q (q (w 0x32416081aa8133 0x2ac3a180050e92 0xdc23a80990c72 0x107c2b280748133) (w 0x242c0d581cd11ee 0x11d43a287530192 0x1d24035874d006e 0x1d604c875b000a)) (q (w 0x1d040d382a10089 0x1d4c18e845b05a2 0x1d24023874b0e8a 0x29141924045800a) (w 0x1d0c09e87710b8e 0x1d242e58753008a 0x42408e4045800a 0x14402281a503a2))) (q (q (w 0x16742d1807500f2 0x1aac34486b70806 0x100420f83550d42 0x11d42b287530ce2) (w 0x1d24035874d006e 0x1d1404c875b000a 0x42409d811e808b 0x1dc45bf4079834a)) (q (w 0x8c3a0845b0e86 0x1adc344804500f2 0x100c20083550d42 0x1d143a98671083e) (w 0x1d402880470e96 0x1d3401b84750aca 0x1d2404c875b00d6 0x143a480bf000a)))) (q (q (q (w 0x107c1d3827a800b 0x11648a8268806f 0x229a002c0050e9d 0x22401a4051893a) (w 0x52439b406b882a 0x339a03ac6650936 0x7c07d86f10996 0x1d4229849b0cca)) (q (w 0x2cc28e40758292 0x24457d8033032e 0xfb403e8223011e 0x1f6072809680f3) (w 0x19944c480790535 0x3ec37d40798292 0x152c03e829a811f 0x175433283eb016a))) (q (q (w 0xfb4015807880fb 0xe54136807d011e 0xd7c1fe402b80ea 0xe5403a802b0016) (w 0x15a44ea402b8292 0xac40088070172 0xadc298402b8cca 0x201c05c897c80eb)) (q (w 0x2774122805480f3 0x2b6c17b88e480ab 0x175428785f500aa 0xac13688071022) (w 0x199403a863080ab 0x25f4547860b092a 0x1d60158005044a 0x1d42d5810f1961)))))) (q (q (q (q (q (w 0x2a3c24a89dd00de 0xac2fa81dd0e4e 0x14112897d018a 0x3dc618407580aa) (w 0x8944be80751002 0x1d6002802b00aa 0x1f543eb897d03b9 0x1402a8075044a)) (q (w 0x154035809480ab 0x3743d687ec80ab 0x1e45604075803e 0x2de422980a70866) (w 0x1402a807500f3 0x110202ac02b0cca 0x199424e855117b2 0x1f6092868c80eb))) (q (q (w 0x4c1a982370d8d 0x125420f800d002e 0x1a40ce408f88ea 0xbf4005801102b6) (w 0x160c19f833b0536 0x1bc220850716f6 0x5840a484c7011e 0x18cc0628867056e)) (q (w 0x1ac015866504da 0xac332807500fa 0x7c03c80fc80d7 0xae015866500d6) (w 0x1ae00286990fa9 0x1540a481d50009 0x223c503805c80ab 0x18c45958a9880bb)))) (q (q (q (w 0x1d62eb849b10ae 0xa041d6866108d5 0x22400f871b0baa 0x7c203cc0dd000a) (w 0x1203ec2f30bd6 0xbac5ff408f8cd2 0x27c116827304ee 0x19ba048c5e70386)) (q (w 0xe2204bc0d701b6 0x25c4a68bd70082 0x179c5da868b0d22 0x25e56b877e8083) (w 0x1dfa04cc4890685 0x2243f8409f8906 0x32ec29740ab8fc2 0x1f043bf40b38a56))) (q (q (w 0x32942ce840a816b 0x10611780408173 0x121c03089ff0869 0xcf2030c10501fe) (w 0x19f206bc21d028a 0x1c7c05f874b0356 0x1f440f18475056e 0x25f455740ed8936)) (q (w 0x18343a580e518aa 0x1c7c07680870c16 0x3943a540ed8cc2 0x19844db886103c6) (w 0x68c00240e581da 0x142a286c681db 0x1207bc6db0dc2 0x8f4133410982d6))))) (q (q (q (q (w 0x44e1f08046821f 0x119a08ec19f0009 0x49626a81330b72 0x25d406c8a5d175d) (w 0x192c307872313ca 0x19742b385ef0616 0x5e41b28acc825f 0x37c5b6843b027f)) (q (w 0x54625384d90fc6 0x16a41b78c3f0fe5 0x128c1728a9105a6 0x1c8c2b38151025e) (w 0xb24097879b0552 0x1e6c2b384a30ffa 0x58e3c18151025e 0x14ac1b28179129d))) (q (q (w 0x9c20b5c0df0a52 0xb4c1728a17027e 0x17bc2b380df02d6 0x5440b187e3027f) (w 0x1c420a8c7830bce 0x11145d786450d02 0x54425b8567099e 0x26842dc8567123e)) (q (w 0x16e4299416382a2 0x10ea0b7c1511342 0x1f8c0b784a70e76 0x22ac291836502c6) (w 0x1d342b38151030a 0x18242f8838482a3 0x5be1e884ee82c7 0x1fb40bdc0e50fc9)))) (q (q (q (w 0x3e40f587628313 0x3fc193803f0646 0x2f416085cd020a 0x3e61368b70807f) (w 0x63623e848b0731 0x2892028c66100a1 0x7c171419f8c12 0x130c1d141a38f02)) (q (w 0x4d414641a5897a 0x1b242d683e508a2 0xd6428983750a0e 0xd2c1ca83bb076a) (w 0x131436d865b0be2 0xddc0ae827e834f 0x176c17f851707e6 0x69c1af840908a6))) (q (q (w 0x1b6c1a585f1098a 0x14ac23a825a82bb 0x1b5c37088f30bea 0x1b6c66f86cd02b6) (w 0x2a2c1a8851b0a8e 0x144c1af8453034a 0x30340ae41a58696 0x5761a5815b0db6)) (q (w 0x1b2406282cf117d 0x5740d285db07ca 0x2a2c66f86cd06a6 0x1b7a0aec6db06a2) (w 0x149a0d2c01d00aa 0x69e22986db0cce 0x1b7a0d5c65b0dd5 0x1c3c164845f0a86)))))))) (q (q (q (q (q (q (q (w 0x6ac36b834b034e 0xd8c22983610932 0x69e36d815d0d46 0x1c3c09a82e10645) (w 0x1d40d2887b056e 0x1b5c0d387390cc2 0x1a8c22984990356 0x1b6c0ae836306c2)) (q (w 0xd6436340758696 0x16d4377841c82bb 0xd2c0ad8a8b000a 0x6960d286cd0db6) (w 0xe820aec15d06c1 0x41c36682c90d76 0x1d436e834b0e1e 0xd2c60d815d034a))) (q (q (w 0x41c01e86c8820f 0x222a03ac0750dba 0x16c03e8387053a 0x6fc166819d0dbe) (w 0x1b2c07b82250b6a 0x11e442f81110592 0x178c00288f3090a 0x56c1a983410d86)) (q (w 0x1b342fe80750dda 0x1b6c1a88a8b19be 0x1b1c1a583a10a8e 0x107c06283e480fb) (w 0x120447985470a36 0x1bb41a9807d0d92 0x1b1c66f86cd00ea 0x306c36d83511516)))) (q (q (q (w 0xadc02240758696 0x1b1a03ec4810196 0x32e366807507fa 0x1d41a887bf0db5) (w 0x240a083c6cd0d8e 0x540654111808e 0x56e1e683908197 0x11a0aec4c505b5)) (q (w 0x14f429d41a58d6a 0x6ae2f78500834f 0x17720d8c5f104b1 0x17541ad41b38a06) (w 0x1ee304807a8373 0x55a0dfc5e9072d 0x17a41bc41578472 0x14e2b58052839b))) (q (q (w 0x12ea0e8c8e310d1 0x14dc0dd41d58be6 0x76e39a827c8377 0x2a8a0eec53911a5) (w 0xb0c23b41df8a6e 0x2ce2f780b283c7 0x320a0f8c4af0689 0x18ac28441f98bfa)) (q (w 0x7f610b800483f7 0x12100c2190009 0x59400242178436 0x836106800482cb) (w 0x1210cc2250009 0xa5c002421b852a 0x84610880048447 0x120cac1950009))))) (q (q (q (q (w 0x194002406780ce 0x5a60b4800480cb 0x12112c2930009 0x5fc002417d82fa) (w 0x6060c0800482ff 0x120c3c1870009 0x59c0024185830a 0x5b60b6800482cf)) (q (w 0x120cbc1970009 0x66c00241838306 0x6660cc80048337 0x120d0c1a10009) (w 0x42428f4005833a 0x1f04083419d87ca 0x95610c81a0846f 0x9662fb81850a5d))) (q (q (w 0x159c1cd834d0a51 0x96e36b83510db6 0x10b212ec3af020d 0x114c03a80d10e5e) (w 0x8dc364825d0dda 0x133436b4265820e 0x11d408382cf1352 0x9c603a80d1085a)) (q (w 0x26a436b8c0f07f5 0x10c405e82cf08ea 0x199c13880d1085a 0x9c603a86db020e) (w 0x11d413cc2c30e59 0x41c068842d017a 0x34613886cb00ea 0x208436b81f90375)))) (q (q (q (w 0x73c1d880190462 0x78c66a824f0496 0x174436d82c304f2 0x99436e85e5020e) (w 0xc0c5e386de8033 0x73e13286dd05ca 0x86419d82b717f5 0x1d40e786c70bb6)) (q (w 0x52436d866706a2 0x6605e80190d96 0x188436385470705 0x1b7c2cf8161181e) (w 0x1b5c0ba823310e6 0xb3c13c89a90d96 0x11d427984eb017a 0x174403a80d10032))) (q (q (w 0x9743764019820e 0x17bc12d40198032 0x6411b86c8820f 0x53e522814e8033) (w 0xd4400c819d0d8d 0x41c36b401980ea 0x11a41e780b680eb 0x73429689010822)) (q (w 0x17f42578ba9179e 0xe00187de816f 0x12602481010b35 0x406404889f1025) (w 0x331c10b81670009 0x40402b804f020f 0x208c0c188091026 0x1ce408341cf8e72)))))) (q (q (q (q (q (w 0x18dc00c41e381e2 0x792017c02f032e 0xd4c0198bf7056e 0x153c1eb851d0fbe) (w 0x3c40178cc7042e 0x14ac1ed837303c6 0x4042fb80090a1e 0x1ce441188091026)) (q (w 0x40610d82548067 0x24a0cbc5f70e61 0x19e038820100ce 0xfa038c3cd04d1) (w 0xfe05e82c1049a 0x614019c1cf0065 0x73e09c803e8127 0x20a0f1c7c91036))) (q (q (w 0xdc41a6813100ce 0x109c27e83db09f6 0x261c32981590896 0x170c1208b731522) (w 0x2f5466d85af0b82 0x61418b85f70e72 0xc642ba828e80cf 0x4c611183368107)) (q (w 0x79610b82110381 0x8060c2821b135d 0x1fb2118c4090e15 0x8c41ca87e70cd6) (w 0x8ce24c83590bb6 0x86c1b980570dc5 0x280202bc25905f6 0x8b411d8275043a)))) (q (q (q (w 0x8de01e8002843b 0x92e21b85e10501 0xa2c17285c10c81 0x61419780d5050a) (w 0x5b40cd424d8bee 0x976189879e84ab 0x2542132c2e51521 0x25ba0b6c50f02da)) (q (w 0x13c58c427186ba 0xc340d042758096 0x189a13cc2850516 0x9c43e427b8212) (w 0xaf419640278052 0x9f60c2852a8053 0x472032c06500ed 0x75c0cd407784f2))) (q (q (w 0x17c40aa4279850e 0x9fe185813082ab 0xb6407a817d02ad 0x137c1db832a82af) (w 0x18242a8819f0c5a 0x44065419f878e 0x116404640cb8016 0x3641078975185e)) (q (w 0x2361d282190ace 0x94a142c1650335 0x8542a58c490372 0x109413a8198842b) (w 0x64318845d02fe 0x98c06785bd0476 0x88c0ad863f04c2 0x9d610c85d70406))))) (q (q (q (q (w 0x1482146c1811915 0x620d5c5d70356 0x360068013002e 0x2462009c49d092a) (w 0x79428c8cdf12fa 0x94c04382ab0b72 0x17542a586150196 0x21e26188da802f)) (q (w 0x94e3cf801d0f0d 0x337a04ac0950f2d 0x85c2c7428f923a 0x42428e42918a9e) (w 0x1314124836c8527 0x23ec0fa42958be2 0x12920fac5670e56 0x59c2ad42978296))) (q (q (w 0x184456d85750382 0x1934165864f0b52 0xa5214dc50f0e6a 0x114c28b864f07b6) (w 0x66a14ac4c50812 0x5d4409429d830e 0x25d41f5800c853f 0x159c347821901b2)) (q (w 0xfc42aa858a8543 0xc044cc800c8547 0x114c0a4826f84de 0xafe0a58a3a8557) (w 0x86410d80fb0dfa 0x9be229826e8597 0x4c42ec816505f5 0xf5a166c21902ae)))) (q (q (q (w 0x1582168c1670a9e 0x3d42b5828d0a1e 0x88c10c84ad067e 0x1b402781a085b7) (w 0x16cc2b5818104be 0xcfc16d80f508c2 0x13e1118219067a 0x66c018818700d1)) (q (w 0x143c084819d01da 0x15640b3851a80d3 0x594209406d8baa 0x97e0b482668343) (w 0x91a16dc8950645 0x3ce112818301e6 0xf1c11282df0341 0x48457f84468343))) (q (q (w 0x17c4326864f0b76 0xb7e0cf800c8243 0x19542f884ed0362 0x27da170c6150196) (w 0xa442308b01094e 0x11bc276800d076e 0x306c4008655121a 0x1f9c0d885f10c72)) (q (w 0x200420b8813008e 0x7ac15281ba8363 0xc9c08f81c90766 0x2b42c881230646) (w 0x4e4047827b056e 0x47e2408801044a 0x170c2df88f904d1 0x1a942bd80d50896))))))) (q (q (q (q (q (q (w 0xf240638393056e 0x1cf452f84e9094e 0x28fc53083e509ca 0x1e1c09c84810b96) (w 0xb84409811f0002 0x11640d881090be2 0xe0403e40c79002 0xc940f48273045a)) (q (w 0xf241c986a505d6 0x139439e8a5f09d2 0x120451f8a61148e 0x47c3c381430b96) (w 0x31c1ea82811026 0x20040d8810907ca 0x45203ec81108b2 0x4f43d5848904ae))) (q (q (w 0x1e7c03e87d6818f 0x2944009407d8fea 0x196c4008813002e 0x4562f8807d1022) (w 0x13b42a980130881 0xab44ee411f8cb6 0x47c2b7800d0382 0x71404284ed00a2)) (q (w 0x341f582b080a3 0x21632d810902a6 0x45416481ff0229 0x2c0088018822b) (w 0x45420d400b802a 0x4c462401180fa 0x1e7c00887d6802b 0x1f6013841e8023)))) (q (q (q (w 0x45618584d90241 0x44408865d08b2 0x9c08b841e823f 0x2c584402783ee) (w 0x486165878e822f 0x146005815500a1 0x14432f87c10241 0x146008811f1022)) (q (w 0x14431982b71469 0x4408f88110432 0x197c16c827e80a3 0x181c02880110432) (w 0x47c262800b1022 0x1dfa028c7d70022 0x2c140a6411f82ea 0x1f5c0288011063a))) (q (q (w 0x1e1a090c0510836 0xb3409a805b174e 0xf9430180ed0666 0x5344008c1b0212) (w 0x18e440882190cba 0x4841118051063a 0x1e8401140118022 0x486160879680a3)) (q (w 0x48e3ef80c70f2d 0xa1c2d8817d09bd 0x6843e387110796 0xf1c2f88239044a) (w 0x32e06588230f1a 0x146c1a985c10089 0x1162a383e50a3a 0x1e3a0a9c4e71851))))) (q (q (q (q (w 0x43fe881b0046 0x24ac1a9811a82ab 0x48e4d981228237 0x31e3cb80c70fa5) (w 0x6c614181d70331 0x1120e2c03d0069 0x28fc0114045856e 0x7a600d84a88393)) (q (w 0x7de3d28b8d0f19 0x17bc0c285cb0e61 0x1dec22541ff8022 0x11640ff8a6515b2) (w 0x61413685ef0c72 0x1fb20ffc01103ee 0x1fec4908257808e 0x19a0ffc1ff0f4a))) (q (q (w 0x8b4342406781e2 0x201403382c3049e 0x61426280c50b96 0x1e940ff81f70022) (w 0x49c0f983a480cf 0x3c003812d08aa 0x227c29580b30ae6 0x440c285ef0a1e)) (q (w 0x7dc03381b70fca 0x82003c1ff007a 0x1ff411380410286 0x3e06280010f1e) (w 0x58a010c1b91219 0x18cc3c140678caa 0x61400782c31242 0x3e0088c0d0042)))) (q (q (q (w 0x1e3c32a8a8911ad 0x148c34240b38c72 0x159c2f780b3030a 0x7a400080408167) (w 0x542059c0b304da 0x2c22c80b31242 0x2c4a059c011000e 0x16a447f81670a9e)) (q (w 0x9cc1728a651486 0x5e44b085e7045e 0x18e42878c0d051a 0x1c2b385ef0016) (w 0x2ce059879d0022 0x11c1d280210fc9 0x1fca093c0110043 0x1c0938921001e))) (q (q (w 0xc6c1c9400f8166 0xd5c1aa80e1166a 0x8bc61b8ca513e6 0x19ac1b28961078a) (w 0x1e4c3ce8b99181a 0x12043cc83ff0f42 0x3c3cd84f50f4e 0x3e00380110166)) (q (w 0x7d409983f10019 0x196c2628a9b0b72 0x85c15140b38d1e 0x16e432481d502ba) (w 0x159c2f781850a56 0x5ec15940e18cb6 0x8bc00580b3007a 0x2cc01e80e10f02)))))) (q (q (q (q (q (w 0x2c0088007001e 0x1c50e8822800f 0xd240ac400f8f82 0xc5403f88870b82) (w 0xc1410d81850402 0x8c3c0407f8cb2 0x1f8c3d787e900fe 0x440058047074a)) (q (w 0x3e3e0800f000e 0x197410781250019 0x129c233407f8ace 0x120430c84e30bf6) (w 0xf8c2a3807f074a 0x3642c38975199a 0x86432e8567025e 0x172c008800b001e))) (q (q (w 0x16f44c2400f800e 0x1ec60140e18402 0x2c2f684c5063a 0x1c00781c501c2) (w 0x1f04411407b8022 0x197c150807b00aa 0x1e0088007001e 0x11cc3cd400f8196)) (q (w 0x32e23987a480f7 0xd4c05c400f801e 0xf9428d851f0a8e 0x3205cc50f0212) (w 0x13b432a819f041e 0x24e049878e81c3 0x23e40e0823b04cd 0x29408483e5051a)))) (q (q (q (w 0x1e12092c00b0a1e 0x49e3c180970172 0x16ac0b482790825 0x18dc079852b00ea) (w 0x49c11c8225030a 0x3c2b380e10126 0x442f7800b0c72 0x20c0e0400f800e)) (q (w 0x2b6c267840f0b32 0x424036813311ca 0xf1c2f7800b0a1e 0x208c0088007100e) (w 0x20e05c880680eb 0x1d424080070022 0x17bc56240758ff6 0x3841368154824f))) (q (q (w 0x2dca096c5ef0ace 0x5662f7828d0b72 0x84449888ff04c9 0x151c2c48207042e) (w 0x129c1e48969091a 0xe34272873d07c6 0x9b400086390286 0x172c24089570ace)) (q (w 0x159c070843702bb 0x1e720b1c12d0bde 0x58c240817b8172 0x3c003800b025a) (w 0x1ff2007c01100ea 0x1d42b380e100f6 0x2c00885ef000e 0x1d612b800f801e))))) (q (q (q (q (w 0x30ca03dc4810105 0x20e11c8225030a 0x1c008807b00e9 0x3c01040758ff6) (w 0x1e12010c01100ea 0x4400380b90106 0x1faa03dc0210902 0x172c24081130702)) (q (w 0x2c03d861502ba 0x5ec010801100ea 0x1c00880210902 0x26f4253813e8043) (w 0x1f8c2f280830f06 0x4400780750042 0x1ae4130400f800e 0x146c28f88f9077a))) (q (q (w 0x88c287810907ca 0x1c00788070043 0x25d403f40758022 0x1ee10c865d0ace) (w 0x4d404683e3146d 0x4bc30181b301b2 0x88c03a82190cba 0x442f7800b001e)) (q (w 0x195c00a400f800e 0xb9c0484015898a 0x764002817904e6 0x206c3c7855f0bce) (w 0x171411680150f4e 0x6c018860f081e 0x41de835f15b6 0x146c28f88f90266)))) (q (q (q (w 0x143c004810907ca 0x4400780070bde 0x1fb406588070016 0xb7a002c00f007a) (w 0x49200ac65b14a2 0x17bc6068085032a 0xf40a9401b8d1e 0x196c1f885850a8e)) (q (w 0xe9400d8613001a 0x159c34780b3002a 0x442f7800b000a 0x712002c00f000e) (w 0x3c0028223022e 0x1e3ee8005800e 0x442f781850e61 0x19c091400f8b9a))) (q (q (w 0x1ec00287d30ace 0x1f5200ac011000e 0x440038185181a 0x5e4260401b800a) (w 0x136c26988e7042e 0x264c46b82e516b2 0xc62b385ef0caa 0x2c01880250fbd)) (q (w 0x179400387d30022 0x6c3bf80150fa2 0x6e4028015800a 0x1e5c10d80c3135d) (w 0x61400d87df001e 0x252007c0050022 0x3c3bf80150142 0x3c08f4015800a))))))))) (q (q (q (q (q (q (q (q (w 0x3e00280150fbe 0x216c09381e50369 0x159c2f784cd12be 0x31a00ac65b0d1e) (w 0x3843ef89b30166 0x3c003856700f6 0x1400580110bde 0x22bc0f282848037)) (q (w 0x8940c289c7061e 0x1aa400340258472 0x48c0058011001e 0x5400287d3063a) (w 0xc60058011000e 0xf8c3e988a3027d 0x180c06c82a1026a 0x1e5c11182190cba))) (q (q (w 0x6c3e885e50062 0x3c00380250efe 0x16002800b0022 0x1e1288081083d) (w 0x702007cb8d0f3d 0x13e447c40118b32 0x9611d88ce8037 0x1862018c3170f1d)) (q (w 0x2902033cc4d03a6 0x1ec40064075857a 0x1fe2b3865b0d1e 0x32040c0630715) (w 0x226427688c9092e 0xb2411440838be2 0x20a046c5c9010b 0x20444098005005a)))) (q (q (q (w 0x1fd40008143011a 0x2361d78782805b 0x1de2048c14119a5 0x21204ac001007e) (w 0x155c1534085827a 0x57c12288bb15b6 0x2862878609093e 0x59c28d81d90335)) (q (w 0x640af82430382 0xdc42ba86470532 0x3540bc84510a56 0x10242f88b4111ce) (w 0x142ed816d0bce 0xa6c00582e50a1e 0x143c09980a10cda 0x10242f8878d100e))) (q (q (w 0x6aa050c0051022 0x208a063c00b0cb2 0x1e3405080c702ea 0x252050c0051022) (w 0x27406840958272 0x201c119816d15b6 0x28422982490a2a 0x144088409086e)) (q (w 0x90400c409d8016 0xf2c2288bd506e2 0x1492050c1850be2 0x14ac00c86470482) (w 0x143c1e580a103c2 0x614403816d0bb6 0x204420485f1013a 0x61c5de409d800a))))) (q (q (q (q (w 0x57c11e825b0143 0x4cc28f83f30c1e 0x201c0b681090a1e 0x18e4408809d079a) (w 0x27600284090be2 0x1fd404183af1025 0x31e005809d000a 0xc22016c02d0f3d)) (q (w 0x2ad4111811505b2 0x2004084802d0cba 0x2742f88005018e 0xebc404402d8016) (w 0x257c0e082d10106 0x2740ac85670be2 0x1fcc0058005005a 0x5644af81c105a2))) (q (q (w 0xb404e85670be2 0x42065c00b000a 0x303428780a50302 0x2143f940118016) (w 0x44404889b0f3a 0xb403d80cb079a 0x20c20485f10002 0xb60058005013a)) (q (w 0xb4c1728b8102a1 0x303429580330f3a 0x31c2b3807b030a 0xb404e80830be2) (w 0x114203dc00b000a 0xf34204844d0c5e 0x33c12f40838016 0x3cc04180eb0032)))) (q (q (q (w 0x1ec1e68239044a 0xb62f88005005a 0x2ca03dc12b0529 0xdf4137807b0016) (w 0x17c404e802d0cb6 0x176c138402d800a 0x20e0f187a680f7 0x2b32016c4d90059)) (q (w 0xfbc006409d830a 0x14e41e981a88167 0x59c07640c78a7a 0x346017819a8197) (w 0x1e7c0c281070f49 0x32a06cc00b0f3a 0x200440881d10432 0x86c03b818502fa))) (q (q (w 0x41406a805b01b2 0x85203bc0c501fe 0x2c3bc878f14da 0x1e143c68787011a) (w 0x17e409d80768197 0x1de26e87f90196 0x208c1a981611811 0x3243e0841f10fa)) (q (w 0x2044403850f0906 0x1c2a588128197 0x200424180c90f82 0x200c01140078b9a) (w 0x1f2064c26d0002 0x3241a780410132 0x1c05e893302c2 0x9b411780010196)))))) (q (q (q (q (q (w 0x1b4663400780ee 0x1f640e587df01e2 0x1f840c2850f0f56 0x402036c00b005a) (w 0x1e5c10d821901a2 0x143c0c281e100da 0xf0409088e080db 0xd3c0dc85d502c2)) (q (w 0x1b43bf88cb0fbe 0x1f5c2fa850f051a 0x1c3f087d50fba 0x1e00585cd005a) (w 0x153c0b382af0a39 0x8fc144406d842e 0x1de0058c590382 0x143c2e9854b0321))) (q (q (w 0x29c043800c80fb 0x1f82043c661043e 0x5b400c40a790a2 0x32620485f5173e) (w 0x32e23289ff0205 0x34625e84c30855 0xdac00c88eb04a9 0x9640f086370a56)) (q (w 0x3662fc850f030a 0xbf2070c00b0381 0x2c07a40eb8016 0x416005898881eb) (w 0x137a083c00b13d9 0x2c30141138016 0x45e005862e822b 0x331a08fc00b18b1)))) (q (q (q (w 0x2c27f41218016 0x49600583c08247 0x5ca093c00b0379 0x2c077412b8016) (w 0x4b600581d681df 0x64a097c00b0949 0x2c0fd41338016 0x35e00580d6826b)) (q (w 0x13a02bc00b00ad 0x2c0d8404f8016 0x506005821c827b 0x7d20a8c00b03c9) (w 0x2c13a41538016 0x576005829682b3 0x9e20abc00b02ad 0x2c00a41618016))) (q (q (w 0x5633382be8017 0x114c24d80d1010d 0x1d603a81ac810f 0x3460cd818f01d9) (w 0x14ac0d7857700ad 0x143c2fb81851912 0x2c540df869a80af 0x151c1eb41638966)) (q (w 0x5ee287827c82e7 0x61e10d81850335 0x148c01d85b911dd 0x61418b8acd0a56) (w 0x4860c28120831f 0x21da0c8c1fd01c1 0x1be037812501d6 0x3b428d81fd0abd))))) (q (q (q (q (w 0x65609d80608327 0x2f41368001102e 0x22e045838e833f 0x67e3fd819f1049) (w 0x65613680010329 0x86c06c41ab817a 0x201c3c687a500ae 0xfa02bc19f1022)) (q (w 0x15c0a187c5102e 0x6140cb403f8ff6 0xb7407580d680af 0x1d206bc10505aa) (w 0x165c27081430a6a 0x166c02480e310c6 0x9dc06080b103de 0x8bc1c780df178e))) (q (q (w 0x204a024c5e50b9a 0x7c41140758502 0xfc01680050fda 0xefc1fc403f875e) (w 0x8bc1c780df111e 0xfc3fd40b18bca 0xf4c02a87a0807f 0x14e40d4881f1036)) (q (w 0x8340c840c18a7a 0xc0c1438335047e 0x3ec37440d98436 0x41607d86f681c7) (w 0x6463c383d70f09 0x1e3204ac0950ef1 0x1e920cbc055003a 0x117c3c6419f839e)))) (q (q (q (w 0x208c3e081750fba 0x1f1401f819f032e 0x1d544e34197902e 0x6140a4830301b2) (w 0xe3c3c685f70436 0x1f140cf80bd1022 0x65c3f6803f102e 0x3660d586f2807f)) (q (w 0x3ac24b80b30441 0x175c0a28ab700de 0x198c1fa806f8cc6 0x1ff2059c2b70432) (w 0x3ec06c80b30356 0x60410240b38a62 0x1bc06b81070652 0x1be10c866307ea))) (q (q (w 0x35e3fa80070fcd 0x3663e980070fa1 0x244374806f0129 0xac007406f800e) (w 0x1f9a007c8130fae 0x1fc2048c815005a 0xb43c84107829a 0x73c3cf414d8f02)) (q (w 0x7842e0818a8303 0x86c080819b005e 0x602017c1850432 0x35e3dd80d7058e) (w 0x21c00781cf04a5 0x204c3dd87e701ae 0x1bc3c1400f9002 0x1be00780bd0166))))))) (q (q (q (q (q (q (w 0x1bc3bc81ab0f35 0x1be000803f039e 0x1bc3fe81ab0f1d 0x7845458c1680df) (w 0x143c2a5834f0482 0x17d4198879d0a1a 0xcc25087310bae 0x17d40378185005e)) (q (w 0xce01f800f0b9a 0x15a407082b511d1 0x17dc0bd8aab0246 0x305c1ac81ab0f02) (w 0x175c287854b05a2 0xcc3f187ef0fca 0x1f2019c03f001e 0x1ff43f9806f8baa))) (q (q (w 0x1fbc03787e480fb 0xcc06c807d000e 0x542019c03f001e 0x1a8c583858f0c1a) (w 0x126c5f6808715ee 0x6242eb866116f2 0x131c5c780c880fb 0x1f43f7880908a6)) (q (w 0x19840dc8016810f 0x18cc160879c802f 0x1cc43ce402b8056 0xac3c28185005e) (w 0x6242fa80170faa 0x9c020402b8b9a 0x1f7c04980c50136 0x3c01980870056)))) (q (q (q (w 0x42c1a7400f807e 0xf645cc40279016 0x19543f28a9b0cd6 0x9e013802d0c12) (w 0xae413802d0fdd 0x1405580070ffd 0x1e0158027082a 0x1f401680171015)) (q (w 0x244003802b0312 0x49421180ee800f 0xa3460b803901b2 0x1bc06087a1094e) (w 0x143c2ea854b069e 0x200c1e9863b0bea 0x20340d487e91036 0x178c007853d0a72))) (q (q (w 0x1e01f80070c72 0x22c3c781850af9 0x1e3a007c43700ea 0x3ec37e4017933a) (w 0x20c10c821b002a 0x92c00787fd002e 0x302a007c007007e 0x50c17285b914fe)) (q (w 0x4440588bc702d6 0x1d42b385ef0bca 0xec4774017886e 0x14ac29185b90062) (w 0x5c3c78185013a 0x1d441385ef0ace 0x2c3fe4017886e 0x1d40078827002e))))) (q (q (q (q (w 0xfc00384370496 0x234007c175000f 0x70c0dd4017800e 0x26a41d880f10242) (w 0x7b417782e915fa 0x1f8c017879b0586 0x5c46587b30fea 0x9e00385fd007e)) (q (w 0x2d2018c0fd0f31 0x1c3bc86670556 0xc7404a4033807e 0x3c0d487810066) (w 0x54082400f804e 0xce10c821b005e 0x153c15b8c850a39 0x4843ce806d02ce))) (q (q (w 0x1e5c062826d15b2 0xc4019879f04ba 0xce0078027007e 0x6a422f809b039d) (w 0x1ebc0e7403984da 0x9b40d480330072 0x20aa007c027001e 0xa434d887902de)) (q (w 0x9e2e685e308c6 0x38c4d4847500e5 0x9c0df84a7059e 0x1e243bc8667017a) (w 0x1c01f801702ea 0x25842be4017801e 0xce136879f0f36 0x1fd40c280c3138d)))) (q (q (q (w 0xe6181821b039a 0xee29c852d0fed 0x9b401c80bd004d 0x3c003803b0066) (w 0x328c0cd4033802e 0x86c00a8105030a 0x77a00ac6670432 0xb3c4d4885f0922)) (q (w 0x69c01481630f26 0x12d42e6846304da 0x69c1368027037e 0x5c01980bd002a) (w 0x3e01f800f000e 0x5e18e81a7039d 0x5c00080570f75 0x1c00780178b9a))) (q (q (w 0x1ea40168798801f 0x49c01787f0804f 0xa40ba814c8053 0x244003803f004e) (w 0xb43ff4029801e 0x73a017c3af0fc6 0xbc005881f0f9a 0x1c014803f0122)) (q (w 0x42c0c34029801e 0x205402489630f22 0x1e42017c81f0f9a 0xbc3ff801502ea) (w 0x1fd2017c7a90432 0x143c5614033875e 0x136c26985ab0b7e 0xe3c09f816b015a)))))) (q (q (q (q (q (w 0x159c2f780050bca 0xe40c7808c8073 0x115c01985ef0ace 0xa421b8007007e) (w 0x5414f87868067 0xbc019800b0f3e 0x3c0038615007e 0x1e00380170052)) (q (w 0x1e9a005c1a30f1d 0x74404400f8252 0xb43f240158fe6 0xb441240179016) (w 0x143f0401d8fda 0xbe01887e28053 0x2a6a018c0350f31 0x1fc1f584c902a6))) (q (q (w 0xf5c40a40338cb6 0x1c01240359016 0x6741f980e1004b 0x143c05280a3051a) (w 0xe600383e50bea 0xfe015881b0589 0xfc3c780091025 0x10dc03a403f800e)) (q (w 0x10dc321800b0012 0x12fa020c007007e 0xf940b68011081a 0x1c02c8b990bde) (w 0x2e641ec813e8023 0x179421b80750cd6 0x1060208827007e 0x126005800900e9)))) (q (q (q (w 0x1c01f84370082 0x178c02e403f9046 0xbc4020c2ed0272 0x206c3e484150056) (w 0x1ab403a4057807e 0x1d202cc057086e 0x10dc01f87fd0066 0x208c02c882700ae)) (q (w 0x1c02b84370092 0x4dc0878018807f 0x9ac0cd80ed009a 0x88c08483e50432) (w 0x26e400c4049800e 0xef44f481930842 0x143c1eb816d033a 0x88c08483e50bea))) (q (q (w 0x124409804d800e 0x1263f7803f0f4e 0x1e9c024843701cd 0x56201fc007007e) (w 0x10a403840498cc6 0x56c312815e80af 0x15c31a4059847a 0x150c3cf4057800e)) (q (w 0x15c10182b70072 0xa4c66f85b90b82 0x1c1f281090a96 0xb4084854b006a) (w 0x1c02c4035800e 0x16405081da80b3 0x20442fa850f07ae 0xd400384090212))))) (q (q (q (q (w 0x4ac27b4035807e 0x44c3c38007044a 0x16e42e0835d00ae 0xe466f82930b66) (w 0x1c08483e50a96 0xc44066801880af 0x8e411280f304f6 0xd402b878d000e)) (q (w 0xd3c03a4035807e 0x1c01f80350212 0xd401f801f0fda 0xfe0038048806b) (w 0x330a024c0cf00f5 0x146a02bc0070212 0x16615b854709f2 0x3d2036c0070265))) (q (q (w 0x2e1c31f8199041a 0x1be0038b771712 0x172413680010109 0x223c429806080e7) (w 0x409d8a0b10aa 0x1e82030c03504da 0x99a030c061018e 0x6403dc23d019a)) (q (w 0x9ac0cd80d102fe 0xf9403082230432 0x1e8c003810904da 0xd42fe85e70072) (w 0xb1402687a480c3 0x185403088171022 0xe43fd404d806a 0xf5a026c04d0fea)))) (q (q (q (w 0x1343f187e7021a 0x13600380350212 0x24401c80110fe1 0x2da01cc04d003a) (w 0x179c2e4826d0002 0xadc4a48068809b 0x3ac42f82230432 0x1ab416885470f36)) (q (w 0x1343fd87f507ae 0x1c01a81090076 0x1e94008879e80c3 0x18403984370f52) (w 0x2b41154069806a 0x16c0bc8b5b04ee 0xf9410c80ed0336 0x88c06f85e70212))) (q (q (w 0x223c537405b800e 0x223405d88550672 0x1a402d88170276 0x179c136800102ee) (w 0x1a601c80df006a 0x1ffc3fd80110fe9 0xe421b806100d2 0x51c03280188023)) (q (w 0x1bfc21f8623143e 0x102401684530462 0x20843784039800e 0x297c23a80390fe2) (w 0xe62e481c30412 0x82c5f180d319a9 0xe423f869f0d4e 0x81c0f582ed05ce)))))))) (q (q (q (q (q (q (w 0x4e44b88a390552 0x430a83e50592 0x1c01a85c904da 0x7440b80408073) (w 0xe613680010072 0x137401c825d005d 0x45c249402f8022 0x1c22989670892)) (q (w 0x6400380488073 0x131c037803901d2 0x88c07e840908a6 0x1c0088109005e) (w 0x220c6138388805f 0x15ec44780810d2e 0x4e44b880af0206 0x9b400089c50592))) (q (q (w 0xd42e480df0bce 0x54402980e08073 0x2b408c88328093 0x64024823b00e2) (w 0x23cc42f82b702b6 0xb441a3854705ca 0xd43cf83d702da 0x1e7a024c0070212)) (q (w 0xe402487a90066 0x504131404980b6 0x5cc4084053800e 0x1c084803510be) (w 0x209461a812e80b7 0x52c02982b700b6 0x1e941118be30df6 0xbc06f80490072)))) (q (q (q (w 0x13742f3810907ca 0x1ea008c0070022 0xeac0ef402f800e 0x282c47980670073) (w 0x172454284891386 0xec02640498bfa 0x197c0ae403b89ba 0x11e40ee404d800e)) (q (w 0x10442728339039a 0x17f42e484af0a5a 0x178c09d804880a7 0x1e0c0008035029a) (w 0x51408a40498022 0x88c3c686e90f22 0x4ec3bc83e900a6 0x172402480851386))) (q (q (w 0x443c18001006a 0x220c0dd4049800e 0x14e4d4885f0922 0x3dc11182190539) (w 0xadc4fa815b0ef2 0xcc2a3879110be 0x1e343c3819102da 0xd400886150212)) (q (w 0x1062008c0070092 0x8940cd811d025a 0xc4400c80070306 0x424112808f005e) (w 0x44003823907ca 0x46c02288f28023 0xadc2274033800e 0x2f9201ac0050fc2))))) (q (q (q (q (w 0x170401a82690f9e 0x1f7c4268cdf0526 0x141f287e10ce6 0xd600381090022) (w 0xd4022c0c70045 0x16e40f80228093 0x4400280350092 0x126008809e806b)) (q (w 0x13a425880bf006d 0x5342e5804909ca 0x401a877f0f12 0x1f8201ac1430022) (w 0x29a024c0050c86 0x1240448aad195a 0x7c41bd4049800a 0x1243bf87890f22))) (q (q (w 0x1f641624049800a 0x18600880050fc2 0xd600880490069 0x184002804500b5) (w 0x12401a878d0022 0x23ca01ac0110002 0x1f7c24489a900b2 0xf9408482230426)) (q (w 0x1c00880050fc2 0x13a42558038808b 0x74c09d8a8509ca 0xe62fe89a911e6) (w 0x11600880450f2d 0x8a024c0350906 0x1662e5800112ae 0x12402c821300a1)))) (q (q (q (w 0x401a80450212 0xe2022c0070022 0x2dbc000878f012e 0x4402280050f22) (w 0xe408482128073 0xd400880450ef2 0x443ee4039800e 0x12240e440458072)) (q (w 0x172c26e800102aa 0xd4c0ce4049808a 0x98427c80ad083e 0x120c02882030446) (w 0x11402480070212 0xe43c68001006a 0xf9427c8906806b 0x6c1304039800e))) (q (q (w 0xe615b80388037 0x1c00883e50035 0x11600382628037 0x982024c00704cd) (w 0x1c0664051800e 0x16e00380ce80b3 0xf32030c007078d 0x1c1f24065800e)) (q (w 0x1a6003823880cf 0x80a037c00705ad 0x1c2094071800e 0x1ee003844c80e7) (w 0x13da03ec0070225 0x1c1b3407f800e 0x20e003856c8103 0x1682043c0070b25)))))) (q (q (q (q (q (w 0x1c2ef4089800e 0x23600386008117 0x1082049c0070b61 0x1c35e4095800e) (w 0x260038008812f 0x91a04dc00702e1 0x1c073409d800e 0x28600380a4813f)) (q (w 0x4d2052c00708b5 0x1c08440a7800e 0x2c600382228157 0x5a2035c00700d5) (w 0x1c11240b3800e 0x2de0038164816b 0x9ea047c007011d 0x1c09840bd800e))) (q (q (w 0x30e00381a08183 0x3ca027c007009d 0x1c0ab40c5800e 0x2e600380b88193) (w 0x382003c0070041 0x382010c02503ce 0x44050809b0ad6 0x122c010888a819b)) (q (w 0x23cc24682bb001a 0x21d42a3854d07a2 0x21e42b1809b0642 0x4008806705da) (w 0x17f4050850f0b9e 0x1872010c5f50146 0x2ac058848f0072 0x3201cc0110fa6)))) (q (q (q (w 0x183401286350776 0x17d460b80cd00de 0x1ff43f1854b0146 0xd43e98067008e) (w 0x1e6a006c50f0022 0x172c3fb80210072 0x1fd400685fd0fa6 0x4400287ff0ff6)) (q (w 0x6943f1400d806a 0xd400887d3001a 0x4c1f580a6801b 0x2ac3308057051e) (w 0x8600080408027 0x4c21b802b1036 0x6340194025801a 0x4433988790a72))) (q (q (w 0xae17680350002 0x1f84048848f0171 0x940028b6f0056 0x9621b80110156) (w 0xaa01cc07901c9 0xe94001803d0156 0x4400283dd0072 0xe01280f9001a)) (q (w 0x1e5c012c0b100d9 0x943d3402b8022 0xce24780328083 0x4c020802b0156) (w 0x6a02bc00d0006 0x15c01380b10c3e 0x10dc001802b0082 0x6e00680130156))))) (q (q (w 0xf7401c82370061 0xc00d8011000a 0x205c0104003801a 0x1c408401b8006) (w 0xc00d87a50022 0x1e0018437003a 0x1f74003803d0fd9 0xe008800d0006)) (w 0x2ac00980330f1d 0x1e0c3c680110efe 0x3c003006a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1491011),(1,15369420855),(2,2089172),(3,15369420927),(4,15504023735),(5,117659959001142),(7,963875881695739968),(8,1876181),(10,1026926830194491488),(11,15301853270),(12,9798992004),(15,16980287575),(17,477434892520013879),(18,16175079617),(20,14228111444),(22,2089175),(23,1098995419416133779),(27,287234129043011771516066201620),(29,572025878663061559),(31,9335137987019025162404),(33,47832446869511),(34,1098981675520901284),(35,8322211925),(36,1098979476094877844),(38,1148541612991119505),(39,9445868005352042668192),(40,103366442385556),(41,38388006751549868705431584),(42,139103321989175),(44,14295408787),(45,14295408773),(46,314472437201172238325151883296),(47,91880170278820815076229125),(48,2072821),(50,2007253),(52,1499315),(53,116561186095188),(56,16980123837),(57,1098981675520942244),(58,15436791932),(59,9076626847213527859350),(61,9076897063741529702548),(62,16980091054),(63,1107986675685253270),(64,1148555906575171732),(65,16442687572),(66,563013731605823553),(67,139101174423700),(68,139101174423716),(69,1153046861885931536),(70,15302336566),(71,15369470135),(73,1098981675520901253),(74,117110606332051),(75,140200686051463),(76,138552692973661),(78,968375087236694166),(79,138552827977852),(82,14429986999),(84,8523265057949247488166),(85,1876133),(88,1581241),(89,1351813),(90,1515703),(91,1417381),(94,125906430910612),(96,1153027620231151792),(97,16980041901),(98,14429905031),(99,69826169716801),(100,135252883775671),(101,14647012062339507830788),(110,16980410582),(117,12953575596),(131,117656200593472),(143,12819292332),(158,57733181584621353059934344),(167,314473646569893850859287445520),(176,74355911604322505151791268),(190,12282355879),(193,12282290311),(194,15503646887),(202,572015433302335508),(212,7181353014),(252,4686036009551196028975),(268,16174817457),(269,12953526455),(282,262463238002880242658658484246),(294,69822255308792518671056983),(354,572015433302417463),(365,609122116668419422371508092960),(400,4612235521357964099629),(466,138552828133500),(481,69827377766487),(538,119688342092277902438055968),(559,123709488275639),(568,69827377504311),(569,8389304385),(573,32038969482772916761436166),(579,6510190624),(648,15436906723),(701,292764215503224854),(717,2435177404754204606468),(783,12684599381),(801,572010484829003831),(828,1751958533056086060),(847,1783483730447679532),(904,140200551833772),(908,4362256404),(931,2147663877),(997,15302557813),(1090,1153060608666992819),(1108,571992890495336480),(1145,69827377856604),(1198,75566940623001156706558099),(1212,116558367203460),(1251,8523251547150365376678),(1279,1787965339640979460),(1302,69822679752751),(1347,572025876515348512),(1364,47834259308599),(1397,6789226075724599967870),(1438,74356059178275094828253334),(1464,14362787959),(1473,1134976932871233628),(1490,4362256401),(1517,1148522920622260288),(1521,180241),(1647,1139543212245663908)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720568 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0xc00380050f21 0x5f40b040038022 0x337c03e85b3000f 0x1a400887dd0fbe) (w 0xc04780b50156 0x1e003807c801b 0x1a407f80d505b5 0x2f4056808f056e)) (q (w 0x4e0018139016a 0x4a00dc0030bf2 0x1fb41d28cdf0b66 0x4400680470036) (w 0x443eb400d8156 0x11cc004c0030012 0x1c3d3400d801a 0x2d405580690192))) (q (q (w 0x1e0068003011e 0x17e41d280890f31 0xc0088047000e 0x1e004800d0156) (w 0x24001861f011d 0x31c1624003800e 0x1a9c23d805e800f 0x1a7c33c80db13fe)) (q (w 0x31c0e382b9046a 0xbb44548323145a 0xc00387848013 0x36176805c800f) (w 0x121c05d80cb0869 0x460ca80af032a 0x1c3bc813b0f42 0x1fdc00640078002)))) (q (q (q (w 0x1c3c1879b0272 0x62003c0010bc6 0x3603280950126 0x4e02c805b0031) (w 0x19405a80c500f6 0x1f7a00dc0f10bf2 0x1fc03b80c3010a 0x6c3d587cb016a)) (q (w 0x7600185f901e2 0x19402d80b30091 0x1f9400e80068043 0x7600187f30006) (w 0x743cb801b0f31 0x4e4004401b800e 0x13a425880368013 0x14404c80ad09ca))) (q (q (w 0xc8c05b80c3056e 0x3c414482e5023e 0x17e40348415016a 0x6c2e5826d0352) (w 0x1fca003c0070272 0x1e74003801b8006 0x1e00187e50006 0x1c410c86630181)) (q (w 0x7405b80ea803b 0x2cc0284027807e 0x314064800c8057 0x3605880690bf2) (w 0xc609d881b0021 0xae00c805b0055 0x40188027100d 0x1e140018007001a))))) (q (q (q (q (w 0x9e0018007001a 0x30c04989791679 0x2c403485f9010e 0x4ec008403180e2) (w 0x1f7c01880338efe 0x20c01387d90f56 0x14dc0084027800e 0x4ec006800111e6)) (q (w 0xc00687850912 0x1eac0528032801b 0x1c013800d0fb2 0x4604a802a801b) (w 0x36001800d0fe5 0x172c04c8b830045 0x8e20a826d0002 0x2dc2a988850089))) (q (q (w 0x2c4331801d01d6 0x8c403807100c2 0x360018007001a 0x3400180a50f09) (w 0x1e00187f3000e 0x1e00380030fc9 0x11c21b8643001d 0x1d2006c0070076)) (q (w 0x10dc00580b5049a 0x1c00684af0bd2 0x2c1e180068017 0x10dc00f809e8017) (w 0x1c1e180070016 0x1c4023806a801b 0x1c0058437074a 0x614054400d801a)))) (q (q (q (w 0xc10d80691002 0x3401d80030f0a 0x2022003c00b000e 0x1fca005c00301ba) (w 0x22003c003000e 0x1c02a879d0f6e 0x117c3c240098006 0x47c144400d8006)) (q (w 0x30c05f80ff01aa 0x1f5403485f9011a 0x1e7409c87e5001a 0x13740048785002a) (w 0x260018809000e 0x2600484370015 0x524027400b88e2 0x2004005879d0cce))) (q (q (w 0x2430a8807000e 0x2943ce400b8006 0xc94190814e801b 0x271c06a82e5174a) (w 0x200c0468185013a 0x20042f180690bfa 0x242e487e5150e 0xc00587850272)) (q (w 0x1f940058785001a 0xb24029400b8006 0x7e40048139150e 0x2400585e90592) (w 0x24012879c8013 0x1e0018807000e 0x2572004c0c90021 0x19400980190102)))))) (q (q (q (q (w 0x4f4039400b8be6 0xa1c0258711016e 0x8400581830516 0x17cc05a806900ca) (w 0xc003880a8017 0xc0038016801b 0x168c1bf8aa8801f 0x2bc021859b04ee)) (q (w 0x1c64081857b0e8e 0x2dc400080df0272 0x1e14006800f005a 0x2c00240018006) (w 0xc0038511102a 0x4f40258012801f 0x19405b80450092 0x271c00680050e22))) (q (q (w 0xc74007818515d6 0x1c00080b500d2 0x64025813c8003 0x1a4032802f008a) (w 0x43ce400f816a 0x18c04540118006 0x37c09d865d0206 0xb40838785100e)) (q (w 0x4405880070006 0x6a009c00d0002 0x2f8c37d4015804a 0x1e343fd80df009a) (w 0x41c00880b1002a 0x4c0068001005a 0x2dc0074011800e 0x6144e3828b17b6)))) (q (q (w 0x1a401085f30002 0x25c0044001816a 0x17cc00085110016 0x340148011016a) (w 0x12000c0070006 0x68001082a 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h15 h28 h36 h44 h52 h60 h64 h79 h100 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u51 := (R u60 (R u52 (R u36 Z2655 36) 52) 60)
  have u50 := (R u60 (R u52 (R u36 Z2661 36) 52) 60)
  have u56 := (R u60 (R u52 (R u36 Z2664 36) 52) 60)
  have u20 := (R u60 (R u52 (R u36 Z2667 36) 52) 60)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2720568 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4141 u50 50) u51 51),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1169 85),(R u57 Z2070 57),(R u57 Z3112 57)⟩,⟨(R u79 Z344 79),Z1376,Z2341,Z3372⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1584,Z2482,(R Z3981 u20 20)⟩,⟨Z969,(R u52 (R u36 Z1830 36) 52),Z2895,Z4055⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4161,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1224,Z2152,(R Z3183 u190 190)⟩,⟨(R u65 Z443 65),(R u21 Z1449 21),(R Z2378 u78 78),Z3522⟩,⟨(R (R u14 Z695 14) u142 142),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2592,Z3999⟩,⟨(R Z1040 u116 116),(R u101 Z1898 101),(R u57 Z2927 57),Z4073⟩⟩,⟨⟨(R u1 Z91 1),(R u121 Z1277 121),(R (R Z2195 u44 44) u171 171),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u12 Z473 12),(R u14 Z1512 14),(R u79 Z2412 79),Z3752⟩,⟨(R u12 Z795 12),Z1659,(R u101 (R u85 Z2742 85) 101),(R Z4018 u20 20)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1939 101),(R u121 Z2943 121),Z4092⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1335,(R u101 Z2304 101),Z3304⟩,⟨Z528,(R Z1547 u78 78),Z2439,Z3870⟩,⟨Z883,(R Z1761 u100 100),Z2804,Z4036⟩,⟨(R u85 Z1111 85),Z2009,Z2999,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4146 u50 50),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1196,(R u121 Z2093 121),(R u121 Z3132 121)⟩,⟨Z369,Z1390,(R u14 Z2345 14),Z3446⟩,⟨(R (R Z644 u5 5) u15 15),Z1588,Z2486,Z3985⟩,⟨Z979,(R u37 Z1874 37),(R Z2908 u116 116),Z4059⟩⟩,⟨⟨(R u1 Z45 1),Z1228,Z2161,Z3200⟩,⟨(R u65 Z450 65),(R u85 Z1481 85),Z2383,Z3546⟩,⟨(R u79 Z753 79),Z1633,(R Z2641 u116 116),(R Z4003 u51 51)⟩,⟨(R u21 Z1052 21),(R u37 Z1907 37),(R u121 Z2931 121),Z4078⟩⟩,⟨⟨(R u1 Z104 1),Z1294,Z2218,Z3258⟩,⟨(R u14 Z478 14),(R u14 Z1516 14),Z2416,Z3769⟩,⟨(R u79 Z813 79),(R u37 (R u1 Z1678 1) 37),(R (R Z2776 u50 50) u56 56),(R Z4023 u20 20)⟩,⟨(R u21 Z1079 21),(R u37 Z1960 37),(R u60 (R u57 Z2947 57) 60),Z4099⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z1339,(R u101 Z2313 101),(R Z3313 u124 124)⟩,⟨(R u79 Z551 79),Z1557,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3902⟩,⟨Z923,(R u36 Z1774 36),Z2838,Z4041⟩,⟨(R u21 Z1130 21),(R u36 Z2029 36),(R u57 Z3011 57),Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4150 u51 51) u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1215,(R u121 Z2106 121),(R u121 Z3144 121)⟩,⟨Z404,Z1421,(R u14 Z2349 14),Z3498⟩,⟨(R (R Z669 u69 69) u78 78),(R u79 Z1595 79),Z2537,Z3989⟩,⟨Z983,(R u37 Z1885 37),(R u57 Z2915 57),Z4064⟩⟩,⟨⟨(R u65 Z65 65),(R u57 Z1242 57),Z2167,Z3207⟩,⟨(R u12 Z462 12),(R u85 Z1490 85),Z2390,Z3610⟩,⟨(R u79 Z775 79),Z1644,(R Z2645 u116 116),Z4008⟩,⟨(R u85 Z1061 85),(R u37 Z1913 37),(R u121 Z2935 121),Z4084⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1312 u28 28) u154 154),Z2222,Z3262⟩,⟨(R (R Z506 u76 76) u78 78),Z1522,(R u79 Z2421 79),Z3816⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1704 65) 101),Z2793,(R (R Z4027 u20 20) u51 51)⟩,⟨(R u21 Z1084 21),(R u37 Z1972 37),(R u57 Z2953 57),Z4114⟩⟩,⟨⟨Z285,(R (R Z1362 u28 28) u155 155),(R u101 Z2322 101),Z3318⟩,⟨(R u79 Z557 79),Z1566,Z2472,Z3908⟩,⟨Z929,Z1811,Z2842,Z4045⟩,⟨(R u21 Z1142 21),Z2051,(R u121 Z3037 121),Z4132⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4155 u56 56),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1220,(R (R Z2138 u44 44) u170 170),(R (R Z3179 u64 64) u190 190)⟩,⟨(R u65 Z434 65),(R (R Z1443 u76 76) u124 124),Z2366,Z3506⟩,⟨(R u14 Z687 14),(R u79 Z1599 79),(R Z2588 u116 116),Z3995⟩,⟨Z1036,(R u101 Z1892 101),(R u57 Z2921 57),Z4069⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1265 121),(R (R Z2191 u44 44) u171 171),Z3211⟩,⟨Z469,(R u14 Z1503 14),(R Z2406 u15 15),Z3665⟩,⟨(R u14 (R u12 Z789 12) 14),Z1655,(R u37 (R u21 Z2716 21) 37),Z4014⟩,⟨(R u85 Z1066 85),(R u101 Z1934 101),(R u121 Z2939 121),(R Z4088 u50 50)⟩⟩,⟨⟨(R u65 Z130 65),Z1326,(R (R (R Z2275 u76 76) u100 100) u124 124),Z3294⟩,⟨(R u12 Z516 12),Z1537,(R u79 Z2427 79),Z3825⟩,⟨(R u85 (R u65 Z862 65) 85),Z1755,Z2797,(R Z4032 u20 20)⟩,⟨(R u85 Z1106 85),(R u101 Z1995 101),(R u121 Z2979 121),Z4118⟩⟩,⟨⟨Z333,(R (R Z1366 u28 28) u155 155),Z2332,Z3323⟩,⟨(R u12 Z567 12),(R Z1579 u15 15),Z2477,Z3913⟩,⟨Z936,(R u52 (R u36 Z1821 36) 52),Z2856,Z4050⟩,⟨(R u85 Z1159 85),(R Z2058 u100 100),(R u121 Z3041 121),Z4136⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4142 u50 50),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1170 85),(R u57 Z2074 57),(R u57 Z3117 57)⟩,⟨(R Z349 u69 69),Z1384,(R u14 Z2342 14),Z3375⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u79 Z1585 79),Z2483,(R Z3982 u20 20)⟩,⟨Z970,(R u36 Z1831 36),Z2901,Z4056⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4163 u56 56),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1225,Z2154,(R (R Z3184 u64 64) u190 190)⟩,⟨(R u65 Z446 65),(R u21 Z1452 21),(R Z2379 u78 78),Z3524⟩,⟨(R (R u14 Z697 14) u142 142),(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2593 u116 116),Z4000⟩,⟨(R Z1041 u116 116),(R u101 (R Z1904 u69 69) 101),(R u57 Z2928 57),Z4074⟩⟩,⟨⟨(R u1 Z92 1),(R u121 Z1280 121),Z2205,(R (R Z3236 u64 64) u191 191)⟩,⟨(R u12 Z474 12),Z1513,Z2413,Z3756⟩,⟨(R u12 Z796 12),(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2745 85) 101),(R Z4019 u20 20)⟩,⟨Z1076,(R u101 Z1941 101),(R u121 Z2944 121),Z4093⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1336,(R u101 Z2307 101),Z3305⟩,⟨Z532,(R Z1550 u78 78),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3899⟩,⟨(R (R Z906 u20 20) u50 50),(R Z1762 u100 100),Z2806,Z4037⟩,⟨(R u85 Z1112 85),Z2011,(R u60 (R u57 Z3000 57) 60),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4147 u50 50),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1205 u20 20) u56 56),(R u121 Z2096 121),(R u121 Z3137 121)⟩,⟨Z400,Z1391,Z2346,Z3488⟩,⟨(R u79 Z656 79),(R u79 Z1589 79),Z2487,Z3986⟩,⟨Z980,(R u37 Z1878 37),Z2909,Z4060⟩⟩,⟨⟨(R u65 Z62 65),Z1231,Z2164,Z3204⟩,⟨Z455,(R u85 Z1482 85),Z2385,Z3602⟩,⟨(R u79 Z756 79),Z1635,(R Z2642 u116 116),(R Z4004 u51 51)⟩,⟨(R u21 Z1057 21),(R u37 Z1908 37),(R u121 Z2932 121),Z4081⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1309 u28 28) u154 154),Z2219,Z3259⟩,⟨Z479,(R u14 Z1517 14),(R u79 Z2417 79),Z3773⟩,⟨Z823,(R u101 (R u65 Z1692 65) 101),Z2790,(R Z4024 u20 20)⟩,⟨(R u21 Z1080 21),(R u37 Z1961 37),(R u60 (R u57 Z2949 57) 60),Z4100⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z1340,(R u101 Z2316 101),(R Z3315 u124 124)⟩,⟨Z554,Z1558,Z2462,Z3904⟩,⟨Z924,Z1808,Z2839,(R Z4042 u50 50)⟩,⟨(R u21 Z1131 21),Z2045,(R u57 Z3012 57),Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4152 u51 51),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1216,Z2112,(R u121 Z3150 121)⟩,⟨Z405,Z1422,Z2356,Z3500⟩,⟨(R u14 Z674 14),(R u79 Z1596 79),Z2573,Z3990⟩,⟨Z988,(R u37 (R Z1888 u5 5) 37),(R u57 Z2917 57),Z4065⟩⟩,⟨⟨(R u65 Z68 65),(R u57 Z1245 57),Z2168,Z3208⟩,⟨(R u12 Z463 12),(R u85 Z1493 85),Z2394,Z3612⟩,⟨(R u79 Z776 79),Z1650,Z2646,(R Z4009 u56 56)⟩,⟨(R u85 Z1062 85),(R u37 Z1915 37),(R u121 Z2936 121),Z4085⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1314 u28 28) u154 154),Z2250,Z3263⟩,⟨(R (R Z507 u76 76) u78 78),Z1527,(R u79 Z2424 79),Z3817⟩,⟨(R u21 (R u1 Z842 1) 21),Z1712,Z2794,(R Z4028 u20 20)⟩,⟨(R u21 Z1085 21),(R u101 Z1985 101),(R u57 Z2956 57),Z4115⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),(R (R Z1363 u28 28) u155 155),Z2325,Z3319⟩,⟨Z558,Z1571,Z2473,Z3909⟩,⟨Z930,(R Z1813 u100 100),Z2849,(R Z4046 u56 56)⟩,⟨(R u21 Z1144 21),Z2052,(R u121 Z3038 121),(R Z4133 u50 50)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4158,Z35,Z35⟩,Z1221,(R (R Z2140 u44 44) u170 170),(R (R Z3180 u64 64) u190 190)⟩,⟨(R u65 Z437 65),(R (R Z1444 u76 76) u124 124),Z2367,Z3517⟩,⟨(R (R u14 Z692 14) u142 142),Z1601,(R Z2589 u116 116),Z3996⟩,⟨(R Z1037 u116 116),(R u101 Z1894 101),(R u57 Z2922 57),Z4070⟩⟩,⟨⟨Z87,(R u121 Z1268 121),(R (R Z2192 u44 44) u171 171),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u14 (R u12 Z470 12) 14),Z1504,(R Z2408 u15 15),Z3666⟩,⟨(R u14 (R u12 Z790 12) 14),Z1656,(R u37 (R u21 Z2719 21) 37),Z4015⟩,⟨(R u85 Z1068 85),(R u101 Z1936 101),(R u121 Z2940 121),(R Z4089 u51 51)⟩⟩,⟨⟨Z141,Z1328,(R u37 Z2278 37),Z3298⟩,⟨(R u12 Z520 12),Z1539,(R u79 Z2428 79),Z3854⟩,⟨(R u85 (R u65 Z868 65) 85),Z1757,Z2798,(R Z4033 u20 20)⟩,⟨(R u85 Z1107 85),(R u101 Z1996 101),(R u121 Z2980 121),Z4119⟩⟩,⟨⟨(R u79 Z334 79),Z1369,(R u14 Z2333 14),Z3325⟩,⟨(R u12 Z576 12),Z1580,Z2478,(R Z3914 u56 56)⟩,⟨(R (R Z959 u20 20) u51 51),(R u36 Z1822 36),Z2887,Z4051⟩,⟨(R u85 Z1166 85),(R Z2060 u100 100),Z3105,(R Z4137 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4143 u50 50),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1180,(R u57 Z2076 57),(R u57 Z3118 57)⟩,⟨Z365,Z1388,Z2343,Z3378⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1586,Z2484,Z3983⟩,⟨Z971,(R u52 (R u36 Z1834 36) 52),(R Z2906 u116 116),(R Z4057 u50 50)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4164 u56 56),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1226,Z2156,Z3193⟩,⟨(R u65 Z447 65),(R u21 Z1461 21),(R Z2381 u78 78),Z3525⟩,⟨(R u79 Z751 79),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2632,(R Z4001 u50 50)⟩,⟨(R u21 Z1046 21),Z1905,(R (R u57 Z2929 57) u185 185),(R Z4075 u56 56)⟩⟩,⟨⟨(R u1 Z102 1),Z1282,Z2214,Z3247⟩,⟨(R u12 Z475 12),(R u14 Z1514 14),Z2414,Z3757⟩,⟨(R u79 Z811 79),(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2746 85) 101),(R Z4020 u20 20)⟩,⟨(R u21 Z1077 21),Z1958,(R u121 Z2945 121),(R Z4095 u56 56)⟩⟩,⟨⟨Z173,Z1337,(R u101 Z2310 101),Z3306⟩,⟨(R Z538 u15 15),Z1553,(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z3900 u20 20)⟩,⟨Z920,Z1765,(R (R Z2829 u51 51) u56 56),Z4039⟩,⟨Z1128,(R u36 Z2016 36),(R u60 (R u57 Z3002 57) 60),(R Z4125 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4148 u51 51),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1213,(R u121 Z2100 121),(R u121 Z3138 121)⟩,⟨Z402,Z1392,(R u14 Z2347 14),Z3491⟩,⟨(R u79 Z657 79),(R u79 Z1591 79),(R (R Z2511 u50 50) u51 51),Z3987⟩,⟨Z981,(R u37 Z1880 37),(R Z2910 u116 116),(R Z4061 u56 56)⟩⟩,⟨⟨(R u65 Z63 65),Z1235,Z2165,Z3205⟩,⟨Z459,(R u85 Z1487 85),Z2387,Z3608⟩,⟨(R u79 Z772 79),Z1640,(R Z2643 u116 116),Z4006⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1910 37),(R u121 Z2933 121),Z4082⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1310 u28 28) u154 154),Z2220,Z3260⟩,⟨Z495,Z1518,(R u79 Z2418 79),Z3774⟩,⟨(R (R Z829 u76 76) u78 78),(R u101 (R u65 Z1698 65) 101),Z2791,(R Z4025 u20 20)⟩,⟨(R u21 Z1081 21),(R u37 Z1969 37),(R u60 (R u57 Z2950 57) 60),Z4101⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z1341,(R u101 Z2317 101),(R Z3316 u124 124)⟩,⟨(R u79 Z555 79),Z1560,Z2465,Z3905⟩,⟨Z925,Z1809,Z2840,(R Z4043 u51 51)⟩,⟨(R u21 Z1133 21),Z2046,(R u57 Z3015 57),(R Z4129 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4153 u51 51),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1217,Z2117,Z3158⟩,⟨(R u1 Z420 1),Z1425,Z2358,Z3501⟩,⟨(R u14 Z683 14),Z1597,Z2577,Z3991⟩,⟨Z1020,(R u101 Z1889 101),(R u57 Z2918 57),Z4066⟩⟩,⟨⟨(R u65 Z69 65),(R u57 Z1248 57),Z2169,Z3209⟩,⟨(R u14 Z465 14),Z1496,Z2399,Z3613⟩,⟨Z777,Z1653,Z2700,(R Z4010 u56 56)⟩,⟨(R u85 Z1064 85),(R u101 Z1932 101),(R u121 Z2937 121),Z4086⟩⟩,⟨⟨(R u65 Z128 65),Z1319,(R (R (R Z2273 u76 76) u100 100) u124 124),Z3292⟩,⟨Z512,Z1530,Z2425,Z3820⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1723 36),Z2795,(R Z4029 u20 20)⟩,⟨(R u85 Z1103 85),(R u101 Z1986 101),(R u121 Z2977 121),(R Z4116 u50 50)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R (R Z1364 u28 28) u155 155),Z2329,Z3321⟩,⟨(R Z562 u76 76),(R Z1574 u15 15),Z2474,(R Z3910 u50 50)⟩,⟨Z932,(R Z1814 u100 100),Z2850,Z4048⟩,⟨(R u85 Z1156 85),Z2053,(R u121 Z3039 121),(R Z4134 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4159,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1222,(R (R Z2141 u44 44) u170 170),(R (R Z3181 u64 64) u190 190)⟩,⟨(R u65 Z440 65),(R (R Z1445 u76 76) u124 124),Z2369,Z3519⟩,⟨(R (R u14 Z693 14) u142 142),Z1606,(R Z2590 u116 116),Z3997⟩,⟨(R Z1038 u116 116),(R u101 Z1895 101),(R u57 Z2924 57),(R Z4071 u50 50)⟩⟩,⟨⟨Z88,(R u121 Z1271 121),(R (R Z2193 u44 44) u171 171),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u14 (R u12 Z471 12) 14),Z1507,Z2409,Z3668⟩,⟨(R u14 Z793 14),Z1657,(R u37 (R u21 Z2720 21) 37),Z4016⟩,⟨(R u85 Z1069 85),(R u101 Z1937 101),(R u121 Z2941 121),(R Z4090 u51 51)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),Z1331,(R u37 Z2287 37),Z3299⟩,⟨(R u12 Z521 12),Z1541,Z2435,Z3866⟩,⟨(R u85 (R u65 Z873 65) 85),Z1758,Z2802,Z4034⟩,⟨(R u85 Z1109 85),(R u101 Z1997 101),(R u121 Z2981 121),(R Z4120 u56 56)⟩⟩,⟨⟨(R u79 Z335 79),Z1372,Z2335,Z3327⟩,⟨(R (R (R u12 Z587 12) u44 44) u140 140),(R u79 Z1582 79),Z2480,Z3916⟩,⟨Z967,(R u36 Z1825 36),Z2888,Z4052⟩,⟨(R u85 Z1167 85),Z2064,(R u57 Z3106 57),Z4139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4144 u50 50) u56 56),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1182,(R u57 Z2080 57),Z3129⟩,⟨Z366,Z1389,(R u14 Z2344 14),Z3427⟩,⟨Z618,(R u79 Z1587 79),Z2485,Z3984⟩,⟨Z972,(R (R (R u36 Z1840 36) u44 44) u164 164),(R Z2907 u116 116),(R Z4058 u51 51)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4167,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1227,Z2158,Z3199⟩,⟨(R u65 Z449 65),(R u85 Z1475 85),Z2382,Z3545⟩,⟨(R u79 Z752 79),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2639,(R Z4002 u50 50)⟩,⟨(R u21 Z1050 21),(R u37 Z1906 37),(R u121 Z2930 121),Z4077⟩⟩,⟨⟨(R u1 Z103 1),Z1288,Z2217,Z3252⟩,⟨(R u14 Z477 14),Z1515,(R u79 Z2415 79),Z3767⟩,⟨(R u79 Z812 79),(R u37 (R u1 Z1677 1) 37),Z2753,(R Z4021 u20 20)⟩,⟨(R u21 Z1078 21),(R u37 Z1959 37),Z2946,(R Z4096 u56 56)⟩⟩,⟨⟨Z179,Z1338,(R u101 Z2311 101),Z3310⟩,⟨(R u79 Z550 79),Z1554,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3901⟩,⟨Z922,(R u36 Z1770 36),Z2837,Z4040⟩,⟨Z1129,(R u36 Z2022 36),(R u60 (R u57 Z3003 57) 60),(R Z4126 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4149 u51 51),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1214,(R u121 Z2102 121),(R u121 Z3143 121)⟩,⟨Z403,Z1393,(R u14 Z2348 14),Z3495⟩,⟨(R u79 Z660 79),Z1592,(R u121 Z2516 121),Z3988⟩,⟨Z982,(R u37 Z1882 37),(R Z2911 u116 116),Z4063⟩⟩,⟨⟨(R u65 Z64 65),(R u57 Z1239 57),Z2166,Z3206⟩,⟨(R u14 (R u12 Z460 12) 14),(R u85 Z1488 85),Z2388,Z3609⟩,⟨(R u79 Z773 79),Z1641,(R Z2644 u116 116),Z4007⟩,⟨(R u85 Z1060 85),(R u37 Z1911 37),(R u121 Z2934 121),Z4083⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1311 u28 28) u154 154),Z2221,Z3261⟩,⟨Z505,(R u14 Z1519 14),Z2420,Z3810⟩,⟨Z830,(R u101 (R u65 Z1703 65) 101),Z2792,(R (R Z4026 u20 20) u50 50)⟩,⟨(R u21 Z1083 21),(R u37 Z1970 37),(R u57 Z2952 57),Z4102⟩⟩,⟨⟨(R Z270 u5 5),Z1353,(R u101 Z2320 101),Z3317⟩,⟨(R u79 Z556 79),Z1562,Z2469,Z3907⟩,⟨Z927,Z1810,Z2841,Z4044⟩,⟨(R u21 Z1140 21),Z2047,(R u121 Z3036 121),Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4154 u56 56),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1219,Z2135,Z3178⟩,⟨(R Z429 u137 137),Z1431,Z2361,Z3505⟩,⟨(R u14 Z684 14),(R u79 Z1598 79),Z2586,Z3992⟩,⟨Z1029,(R u101 Z1891 101),(R u57 Z2919 57),Z4068⟩⟩,⟨⟨(R u65 Z70 65),(R u57 Z1251 57),Z2170,Z3210⟩,⟨(R u14 Z466 14),Z1500,(R Z2404 u15 15),Z3663⟩,⟨(R u14 (R u12 Z788 12) 14),Z1654,(R u37 (R u21 Z2710 21) 37),Z4013⟩,⟨(R u85 Z1065 85),(R u101 Z1933 101),(R u121 Z2938 121),(R Z4087 u50 50)⟩⟩,⟨⟨(R u65 Z129 65),Z1325,(R (R (R Z2274 u76 76) u100 100) u124 124),Z3293⟩,⟨(R u12 Z515 12),Z1533,(R u79 Z2426 79),Z3823⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1727 36),Z2796,(R (R Z4030 u20 20) u56 56)⟩,⟨(R u85 Z1104 85),(R u101 Z1987 101),(R u121 Z2978 121),(R Z4117 u51 51)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z1365 u28 28) u155 155),Z2330,Z3322⟩,⟨(R u12 Z566 12),(R Z1577 u15 15),Z2476,(R Z3911 u51 51)⟩,⟨Z934,(R Z1815 u100 100),Z2851,Z4049⟩,⟨(R u85 Z1157 85),Z2057,(R u121 Z3040 121),Z4135⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4160,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1223,(R (R Z2143 u44 44) u170 170),(R (R Z3182 u64 64) u190 190)⟩,⟨(R u65 Z441 65),(R (R Z1446 u76 76) u124 124),Z2372,Z3521⟩,⟨(R (R u14 Z694 14) u142 142),Z1609,(R Z2591 u116 116),Z3998⟩,⟨(R Z1039 u116 116),(R u101 Z1896 101),(R u57 Z2925 57),(R Z4072 u51 51)⟩⟩,⟨⟨(R u1 Z90 1),(R u121 Z1274 121),(R (R Z2194 u44 44) u171 171),(R (R Z3234 u64 64) u191 191)⟩,⟨(R u14 (R u12 Z472 12) 14),Z1511,Z2411,Z3670⟩,⟨(R u12 Z794 12),Z1658,(R u101 (R u85 Z2736 85) 101),(R Z4017 u20 20)⟩,⟨(R u85 Z1073 85),(R u101 Z1938 101),(R u121 Z2942 121),Z4091⟩⟩,⟨⟨(R u12 Z152 12),Z1334,(R Z2299 u173 173),Z3300⟩,⟨(R u12 Z522 12),Z1544,Z2437,Z3868⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1760 u100 100),Z2803,Z4035⟩,⟨(R u85 Z1110 85),(R u101 Z1998 101),(R u121 Z2982 121),Z4122⟩⟩,⟨⟨(R u79 Z343 79),Z1375,Z2340,Z3328⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1583,Z2481,Z3917⟩,⟨Z968,(R u52 (R u36 Z1828 36) 52),Z2889,Z4054⟩,⟨(R u85 Z1168 85),(R u57 Z2067 57),(R u57 Z3111 57),Z4140⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
