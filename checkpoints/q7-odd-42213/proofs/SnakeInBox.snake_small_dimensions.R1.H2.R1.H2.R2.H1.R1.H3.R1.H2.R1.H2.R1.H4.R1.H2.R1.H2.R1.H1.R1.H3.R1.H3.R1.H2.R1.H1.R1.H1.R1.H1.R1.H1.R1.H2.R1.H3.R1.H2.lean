import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2295830 : Store4 := (node (node (node (node (node (lf 155655) (lf 7449485359) (lf 104576584825608357357961242) (lf 3424597)) (node (lf 13892968591) (lf 104465954168998) (lf 13208364209916567142438) (lf 3539327)) (node (lf 119309428007049) (lf 106115691389105) (lf 1007715) (lf 119309428007049)) (node (lf 11611185285) (lf 7449862223) (lf 3244321) (lf 11611185285))) (node (node (lf 11074183301) (lf 26941189333009) (lf 53332690001999) (lf 3375457)) (node (lf 172051) (lf 12685107355) (lf 131957033582760) (lf 172051)) (node (lf 14832607387) (lf 13691822212) (lf 208914457788476) (lf 14832607387)) (node (lf 127005875364007) (lf 62128917192783) (lf 3195179) (lf 127005875364007))) (node (node (lf 7305658333200028598407) (lf 132504104607919) (lf 140202699612375) (lf 3178861)) (node (lf 10256632912558071889926) (lf 69823350956091) (lf 69826438291535) (lf 10256632912558071889926)) (node (lf 999903581216882830) (lf 1477237857080344584) (lf 141304358904001) (lf 999903581216882830)) (node (lf 128104447385737) (lf 132506252353681) (lf 3473719) (lf 128104447385737))) (node (node (lf 92919001391241) (lf 3691405331) (lf 123709890961617) (lf 3449251)) (node (lf 14429905047) (lf 140200686117039) (lf 1974385) (lf 14429905047)) (node (lf 12953329809) (lf 14027432133) (lf 3416479) (lf 12953329809)) (node (lf 4094042157) (lf 1540282755446358038) (lf 3375433) (lf 4094042157)))) (node (node (node (lf 1204359) (lf 11879702695) (lf 6510321755) (lf 3359063)) (node (lf 26940249612297) (lf 106115288719529) (lf 127558852591782) (lf 1490998)) (node (lf 7969822190145161576584) (lf 141300197728433) (lf 811059) (lf 7969822190145161576584)) (node (lf 56628003282983) (lf 14966989007) (lf 3178789) (lf 56628003282983))) (node (node (lf 1543577607) (lf 62125695672361) (lf 69825364418639) (lf 3490145)) (node (lf 172037) (lf 4362575931) (lf 1639371844329504812) (lf 172037)) (node (lf 990895282853200012) (lf 6912925767) (lf 1720444884832075838) (lf 990895282853200012)) (node (lf 1035927981531652230) (lf 62128917192781) (lf 3326251) (lf 1035927981531652230))) (node (node (lf 22541666164741) (lf 132503030833321) (lf 17114587351) (lf 3342703)) (node (lf 118207768879251) (lf 69823216705591) (lf 140203907735783) (lf 118207768879251)) (node (lf 53330676293657) (lf 181425459019852) (lf 141304291786944) (lf 53330676293657)) (node (lf 8560081976655523119240) (lf 745555) (lf 3211583) (lf 8560081976655523119240))) (node (node (lf 11611021453) (lf 169328817618980) (lf 8302034753247350751392) (lf 3391869)) (node (lf 1261021641035644936) (lf 12819292335) (lf 13577312605488510992432) (lf 1261021641035644936)) (node (lf 12953329817) (lf 14832738501) (lf 3383707) (lf 12953329817)) (node (lf 7315365933) (lf 122060287959238) (lf 3490121) (lf 7315365933)))) (node (node (node (lf 2483101701) (lf 12819226791) (lf 6510321741) (lf 3490135)) (node (lf 7674638256168252850316) (lf 105565532897448) (lf 62129454243881) (lf 1884262)) (node (lf 1269907) (lf 9445602264933595545760) (lf 1007707) (lf 1269907)) (node (lf 56628540203047) (lf 13893165199) (lf 3309863) (lf 56628540203047))) (node (node (lf 10134560903) (lf 62125695639569) (lf 123710025195735) (lf 3342691)) (node (lf 1237015) (lf 532541) (lf 15906480301) (lf 1237015)) (node (lf 14966546575) (lf 12027736550504854511622) (lf 141304358887615) (lf 14966546575)) (node (lf 57727649128457) (lf 62128917192721) (lf 3391797) (lf 57727649128457))) (node (node (lf 2751602697) (lf 106114751733905) (lf 53332689952801) (lf 3457393)) (node (lf 100615582834823) (lf 11732696719070832541742) (lf 140203907735727) (lf 100615582834823)) (node (lf 1297089473536073744) (lf 14631420108) (lf 3187075) (lf 1297089473536073744)) (node (lf 385069) (lf 6241689621) (lf 3375425) (lf 385069))) (node (node (lf 13758734477) (lf 1499191) (lf 9445746396616225063072) (lf 3506557)) (node (lf 101715094462613) (lf 1581121) (lf 141303419347153) (lf 101715094462613)) (node (lf 15101075617) (lf 15906480269) (lf 3408153) (lf 15101075617)) (node (lf 12684992677) (lf 122060220711062) (lf 3260747) (lf 12684992677)))) (node (node (node (lf 11074084997) (lf 16040452239) (lf 123160135155916) (lf 3440987)) (node (lf 84672462880915) (lf 4228358203) (lf 16175145191) (lf 84672462880915)) (node (lf 10403094669) (lf 1613893) (lf 7315628093) (lf 10403094669)) (node (lf 127005338443943) (lf 8781650092566125265038) (lf 3457321) (lf 127005338443943))) (node (node (lf 11208351879) (lf 106114751783081) (lf 15101321431) (lf 3457383)) (node (lf 47830433718279) (lf 12953559213) (lf 62129856897103) (lf 47830433718279)) (node (lf 999887088542466190) (lf 126457663250566) (lf 140754602934462) (lf 999887088542466190)) (node (lf 10920940892388331929608) (lf 132505178595473) (lf 3522869) (lf 10920940892388331929608))) (node (node (lf 92919001325703) (lf 450611) (lf 1585320401323032608) (lf 3359091)) (node (lf 14429642899) (lf 106115691372719) (lf 140203773255855) (lf 14429642899)) (node (lf 1843361) (lf 7315529805) (lf 3260675) (lf 1843361)) (node (lf 1532077) (lf 186923151294484) (lf 3506497) (lf 1532077))) (node (node (lf 11745239183) (lf 1396149973036711958) (lf 1892455) (lf 3408255)) (node (lf 119309428007063) (lf 1441187619047702560) (lf 8892402629997261095088) (lf 119309428007063)) (node (lf 2751766533) (lf 7449747535) (lf 3522841) (lf 2751766533)) (node (lf 15906349229) (lf 15034163352) (lf 3457359) (lf 15906349229))))) (node (node (node (node (lf 141838207991812) (lf 4228243495) (lf 14832853147) (lf 3473749)) (node (lf 927837190414786694) (lf 104465954168982) (lf 128108608413863) (lf 1179664)) (node (lf 6789122479188201341064) (lf 141300197744825) (lf 1007699) (lf 6789122479188201341064)) (node (lf 1368103) (lf 7449731087) (lf 3277089) (lf 1368103))) (node (node (lf 13221666949) (lf 62125695688745) (lf 69825498701911) (lf 3408225)) (node (lf 1677893637) (lf 12819325083) (lf 1941613) (lf 1677893637)) (node (lf 846764701211852940) (lf 1630279) (lf 2089087) (lf 846764701211852940)) (node (lf 127005875298439) (lf 6510223437) (lf 3244331) (lf 127005875298439))) (node (node (lf 1122313) (lf 132503030849681) (lf 14967070935) (lf 3244397)) (node (lf 10256777027746147745798) (lf 35738356211759) (lf 69826438291503) (lf 10256777027746147745798)) (node (lf 1318945) (lf 1477237857751449608) (lf 141304358772929) (lf 1318945)) (node (lf 128105521160329) (lf 1080987069898670284) (lf 3506487) (lf 128105521160329))) (node (node (lf 756688309476966532) (lf 4094058533) (lf 141302345474265) (lf 3187075)) (node (lf 1253401) (lf 17114341567) (lf 62129856946257) (lf 1253401)) (node (lf 15100813457) (lf 14832771277) (lf 3449251) (lf 15100813457)) (node (lf 7315267629) (lf 1540278906820018198) (lf 3408201) (lf 7315267629)))) (node (node (node (lf 9798992004) (lf 12819243183) (lf 761947) (lf 3408215)) (node (lf 97316511015053) (lf 106115288719513) (lf 130857387475110) (lf 1572928)) (node (lf 7969822190145161560200) (lf 141300197695665) (lf 679987) (lf 7969822190145161560200)) (node (lf 30239321546759) (lf 16040730831) (lf 3227941) (lf 30239321546759))) (node (node (lf 4764803079) (lf 62126769446957) (lf 12913153249393756520526) (lf 3514795)) (node (lf 10268876947) (lf 4362575931) (lf 16175177933) (lf 10268876947)) (node (lf 990895282853150860) (lf 5839052807) (lf 1720444884831944766) (lf 990895282853150860)) (node (lf 1384489) (lf 7584096337) (lf 3178801) (lf 1384489))) (node (node (lf 1677795333) (lf 106114751766673) (lf 17114587343) (lf 3375473)) (node (lf 10268893319) (lf 69823216672815) (lf 132507192058063) (lf 10268893319)) (node (lf 53330676293649) (lf 1695949) (lf 141304291655872) (lf 53330676293649)) (node (lf 8560118005452542083208) (lf 679955) (lf 3277119) (lf 8560118005452542083208))) (node (node (lf 13758505101) (lf 169328817618964) (lf 9445746397716005191840) (lf 3416479)) (node (lf 1261025489527685128) (lf 17114325175) (lf 13577312605488510795824) (lf 1261025489527685128)) (node (lf 15100813465) (lf 13758931085) (lf 3211543) (lf 15100813465)) (node (lf 12685025453) (lf 999917878962077846) (lf 3162443) (lf 12685025453)))) (node (node (node (lf 4630585349) (lf 11745419407) (lf 761933) (lf 3539287)) (node (lf 7674638256168252850312) (lf 105565532897432) (lf 7047274537) (lf 1966192)) (node (lf 1532059) (lf 9445602264933595480224) (lf 1007675) (lf 1532059)) (node (lf 56628540137479) (lf 16040845519) (lf 3375401) (lf 56628540137479))) (node (node (lf 11208302727) (lf 62126769446929) (lf 140202833862875) (lf 3359079)) (node (lf 30238247673875) (lf 4362575917) (lf 131957301805228) (lf 30238247673875)) (node (lf 12819030159) (lf 127008023109831) (lf 141304358756543) (lf 12819030159)) (node (lf 10920688686960707141640) (lf 101553901350691461298487312) (lf 3424565) (lf 10920688686960707141640))) (node (node (lf 2751668233) (lf 132504104607913) (lf 1585320401457348688) (lf 3482023)) (node (lf 118207768879239) (lf 106115691405495) (lf 140203773452495) (lf 118207768879239)) (node (lf 1319065) (lf 1679437) (lf 3195139) (lf 1319065)) (node (lf 483373) (lf 186923151409220) (lf 3408193) (lf 483373))) (node (node (lf 918828891648401540) (lf 34638307680279) (lf 23757373539) (lf 3539325)) (node (lf 119307280507029) (lf 35738356260897) (lf 141303419314385) (lf 119307280507029)) (node (lf 123708011454617) (lf 8707854109071898083468) (lf 3424537) (lf 123708011454617)) (node (lf 11611185293) (lf 123709622509721) (lf 3293515) (lf 11611185293)))) (node (node (node (lf 13221568645) (lf 8781505959783715618958) (lf 1826911) (lf 3211615)) (node (lf 1220629) (lf 4228341787) (lf 15638257833) (lf 1220629)) (node (lf 12684845205) (lf 630853) (lf 208915397443676) (lf 12684845205)) (node (lf 100616656707719) (lf 1712209) (lf 3506473) (lf 100616656707719))) (node (node (lf 13355835527) (lf 97318524493969) (lf 140202833862863) (lf 3506535)) (node (lf 47832447000599) (lf 105565801365676) (lf 62129856897071) (lf 47832447000599)) (node (lf 999903581619568790) (lf 4765294601) (lf 1153061708313116862) (lf 999903581619568790)) (node (lf 10920940892388331913224) (lf 132506252353741) (lf 3359031) (lf 10920940892388331913224))) (node (node (lf 84122371432581) (lf 483379) (lf 123710025212121) (lf 3391859)) (node (lf 118209782145171) (lf 12953575607) (lf 1080995317645164718) (lf 118209782145171)) (node (lf 10805780625) (lf 6241755205) (lf 3293443) (lf 10805780625)) (node (lf 12483674284) (lf 1761367) (lf 3522881) (lf 12483674284))) (node (node (lf 13892722831) (lf 1396146124410372118) (lf 13208364209916567371846) (lf 3441023)) (node (lf 101715094446217) (lf 1441187619047604256) (lf 9445818464107209818288) (lf 101715094446217)) (node (lf 1315075283132653572) (lf 6375989319) (lf 3195163) (lf 1315075283132653572)) (node (lf 15906218125) (lf 1794139) (lf 3178833) (lf 15906218125))))) (node (node (node (node (lf 1106053) (lf 7449468967) (lf 122060556427418) (lf 3490133)) (node (lf 1187857) (lf 101167352037526) (lf 130857454854342) (lf 1245208)) (node (lf 7969714099905612644488) (lf 141300197744817) (lf 1007667) (lf 7969714099905612644488)) (node (lf 30239724216359) (lf 100949364644900102929432590) (lf 3293473) (lf 30239724216359))) (node (node (lf 7231862348606289805445) (lf 35737416605737) (lf 69825498701903) (lf 3440993)) (node (lf 1677893637) (lf 104466222637210) (lf 7584194637) (lf 1677893637)) (node (lf 990879889287708812) (lf 5839118407) (lf 69826438225983) (lf 990879889287708812)) (node (lf 819750800968704134) (lf 7583965261) (lf 3260715) (lf 819750800968704134))) (node (node (lf 1677795335) (lf 106114751766697) (lf 17114587355) (lf 3211631)) (node (lf 10268893331) (lf 69823350956087) (lf 13503521126143398363182) (lf 10268893331)) (node (lf 35736342700049) (lf 1477237857751433224) (lf 141303419248833) (lf 35736342700049)) (node (lf 6789194545579406164104) (lf 1080978823360118928) (lf 3522871) (lf 6789194545579406164104))) (node (node (lf 9731940485) (lf 4094058517) (lf 141302345441489) (lf 3219847)) (node (lf 18143619768329) (lf 12819325111) (lf 62129856946225) (lf 18143619768329)) (node (lf 15101075617) (lf 15906513101) (lf 3514795) (lf 15101075617)) (node (lf 4094009381) (lf 1540282755446259734) (lf 3424585) (lf 4094009381)))) (node (node (node (lf 1089541) (lf 11879702671) (lf 6510321741) (lf 3424599)) (node (lf 6493974569610265067656) (lf 101717107875993) (lf 1908841) (lf 1753174)) (node (lf 155035032051730) (lf 7121298999747529801888) (lf 1666398938913718322) (lf 155035032051730)) (node (lf 56628540153895) (lf 14027448463) (lf 3309861) (lf 56628540153895))) (node (node (lf 2617434119) (lf 35737416572945) (lf 12913288357932669026382) (lf 3539297)) (node (lf 10268876933) (lf 499771) (lf 16175177901) (lf 10268876933)) (node (lf 10403111055) (lf 6912794631) (lf 1720444884026638398) (lf 10403111055)) (node (lf 26940786663461) (lf 6510223377) (lf 3211569) (lf 26940786663461))) (node (node (lf 22541666230281) (lf 132504104607917) (lf 1843297) (lf 3408241)) (node (lf 12282175639) (lf 11732417495893935570990) (lf 132507192058031) (lf 12282175639)) (node (lf 1297071879269580816) (lf 1794253) (lf 141303352131776) (lf 1297071879269580816)) (node (lf 8560118009301034123400) (lf 6107619411) (lf 3309887) (lf 8560118009301034123400))) (node (node (lf 11610988677) (lf 169328146415636) (lf 9445746397716005126304) (lf 3441021)) (node (lf 1261025489527668744) (lf 17114325167) (lf 13577312605488242360368) (lf 1261025489527668744)) (node (lf 12953329809) (lf 15906611405) (lf 3277079) (lf 12953329809)) (node (lf 11879686285) (lf 122060287959190) (lf 3195211) (lf 11879686285)))) (node (node (node (lf 2483200005) (lf 16040452263) (lf 15101305051) (lf 3359067)) (node (lf 7674638256168252833928) (lf 101717040758936) (lf 7584161833) (lf 2080894)) (node (lf 1794203) (lf 9445602264933327044768) (lf 8523833435) (lf 1794203)) (node (lf 10847144907794660253702) (lf 14966972559) (lf 3408169) (lf 10847144907794660253702))) (node (node (lf 13355786375) (lf 91880723694654925561987088) (lf 15101321435) (lf 3408231)) (node (lf 47830433718291) (lf 499757) (lf 1957999) (lf 47830433718291)) (node (lf 14966841487) (lf 127008023044231) (lf 140754603065566) (lf 14966841487)) (node (lf 10920940892388331929636) (lf 132506252353743) (lf 3473717) (lf 10920940892388331929636))) (node (node (lf 84122371432583) (lf 132503030800529) (lf 1585320401457348640) (lf 3506545)) (node (lf 118209782161559) (lf 12953575611) (lf 140203773452463) (lf 118209782161559)) (node (lf 1319057) (lf 5436448837) (lf 3227907) (lf 1319057)) (node (lf 163831125229612) (lf 186923151409172) (lf 3440961) (lf 163831125229612))) (node (node (lf 9731956871) (lf 34638307581975) (lf 1908933) (lf 3359103)) (node (lf 101715094462601) (lf 35738356162593) (lf 9445818464107210014928) (lf 101715094462601)) (node (lf 1351717) (lf 1695823) (lf 3473689) (lf 1351717)) (node (lf 15906218149) (lf 15034163414) (lf 3342667) (lf 15906218149)))) (node (node (node (lf 10000375941) (lf 1450033) (lf 53332690034775) (lf 3277151)) (node (lf 1677893651) (lf 94905178124558541550665754) (lf 132506789404841) (lf 1677893651)) (node (lf 14832328853) (lf 565253) (lf 208915397443644) (lf 14832328853)) (node (lf 127005875314855) (lf 6510223439) (lf 3522857) (lf 127005875314855))) (node (node (lf 13355901063) (lf 132503030849705) (lf 15101321423) (lf 3539303)) (node (lf 47832446984211) (lf 1564735) (lf 69826572574799) (lf 47832446984211)) (node (lf 999903581619568782) (lf 1477237857751449668) (lf 140203706269886) (lf 999903581619568782)) (node (lf 101716168335497) (lf 123709085556881) (lf 3408183) (lf 101716168335497))) (node (node (lf 92918464454789) (lf 417811) (lf 123710025179345) (lf 3506547)) (node (lf 12282159239) (lf 140200686117047) (lf 1144046262788145326) (lf 12282159239)) (node (lf 12953329817) (lf 7315497029) (lf 3326211) (lf 12953329817)) (node (lf 1417261) (lf 52232641372183) (lf 3547567) (lf 1417261))) (node (node (lf 11745222791) (lf 1396149973036613654) (lf 13208364209916567371814) (lf 3473791)) (node (lf 119307280490633) (lf 1441187618913386528) (lf 9445818464106941382832) (lf 119307280490633)) (node (lf 11611218085) (lf 7449731143) (lf 3293467) (lf 11611218085)) (node (lf 8707709976289488437388) (lf 6376104027) (lf 3375445) (lf 8707709976289488437388))))) (node (node (node (node (lf 1204357) (lf 7449600047) (lf 1810525) (lf 3539285)) (node (lf 26939175854089) (lf 104465886920854) (lf 130857454854310) (lf 1376296)) (node (lf 7969822190145161576596) (lf 141300197728441) (lf 811091) (lf 7969822190145161576596)) (node (lf 25841275035655) (lf 14027448519) (lf 3326241) (lf 25841275035655))) (node (node (lf 1105927) (lf 26941055115281) (lf 69825364451415) (lf 3473761)) (node (lf 204821) (lf 1548349) (lf 7584194605) (lf 204821)) (node (lf 990895282853200020) (lf 6912860231) (lf 1720444884832075870) (lf 990895282853200020)) (node (lf 1035923583082487942) (lf 5436448785) (lf 3309867) (lf 1035923583082487942))) (node (node (lf 2751537159) (lf 97318390276241) (lf 14967038159) (lf 3285391)) (node (lf 100615582834835) (lf 69823350956079) (lf 13503584176538181550126) (lf 100615582834835)) (node (lf 53328528744465) (lf 745551) (lf 141304291786976) (lf 53328528744465)) (node (lf 8560118009301034123428) (lf 712787) (lf 3391803) (lf 8560118009301034123428))) (node (node (lf 95117487743109) (lf 4093943829) (lf 141302345441441) (lf 3375485)) (node (lf 1261025489527685140) (lf 17114325179) (lf 13577312605488510992464) (lf 1261025489527685140)) (node (lf 10805780625) (lf 14027432077) (lf 3547567) (lf 10805780625)) (node (lf 7315234853) (lf 119311441649815) (lf 3457353) (lf 7315234853)))) (node (node (node (lf 1409359877) (lf 16040468655) (lf 794717) (lf 3473751)) (node (lf 7674566190327676371080) (lf 106115288604825) (lf 7584161895) (lf 1835104)) (node (lf 155037179535378) (lf 9445602264933595545776) (lf 1040507) (lf 155037179535378)) (node (lf 56627600613383) (lf 16040714439) (lf 3211559) (lf 56627600613383))) (node (node (lf 9597689991) (lf 62126769446953) (lf 12913288357382577635406) (lf 3228003)) (node (lf 83572884127876) (lf 4362575917) (lf 132507057627309) (lf 83572884127876)) (node (lf 12819062927) (lf 56630687883271) (lf 14093884496544365527102) (lf 12819062927)) (node (lf 26940786647049) (lf 7583965201) (lf 3375413) (lf 26940786647049))) (node (node (lf 1677860873) (lf 132503030833297) (lf 53332690051105) (lf 3441009)) (node (lf 14429659287) (lf 11732696719620923932718) (lf 140203907735759) (lf 14429659287)) (node (lf 1297089471455625232) (lf 1794255) (lf 3162371) (lf 1297089471455625232)) (node (lf 8560118009301034107016) (lf 5839151123) (lf 3350935) (lf 8560118009301034107016))) (node (node (lf 13758472325) (lf 169328817504276) (lf 9445746397715736690848) (lf 3473789)) (node (lf 84122774184073) (lf 9371810785588751548590) (lf 13577312604388730732592) (lf 84122774184073)) (node (lf 15100813457) (lf 14832738445) (lf 3375385) (lf 15100813457)) (node (lf 15906250925) (lf 118761685827734) (lf 3244363) (lf 15906250925)))) (node (node (node (lf 10000343173) (lf 12819226767) (lf 15101305037) (lf 3391835)) (node (lf 1812111379) (lf 105565532782744) (lf 1621357445551800360) (lf 1812111379)) (node (lf 10805797013) (lf 9445602263833815416992) (lf 8523833403) (lf 10805797013)) (node (lf 100617059377319) (lf 16040714383) (lf 3424553) (lf 100617059377319))) (node (node (lf 10134610055) (lf 91882494582086001678942224) (lf 140202833862871) (lf 3424615)) (node (lf 30238247673863) (lf 12953559227) (lf 69826572574823) (lf 30238247673863)) (node (lf 855771900466610318) (lf 117661570228358) (lf 140754603065534) (lf 855771900466610318)) (node (lf 10920940888539839889416) (lf 123709085573265) (lf 3506485) (lf 10920940888539839889416))) (node (node (lf 92918464454791) (lf 132504104607889) (lf 1585320401457250336) (lf 3539313)) (node (lf 12282159251) (lf 140200686117051) (lf 131407143362735) (lf 12282159251)) (node (lf 1581217) (lf 6241787981) (lf 3252619) (lf 1581217)) (node (lf 1433773) (lf 186922480205844) (lf 3473729) (lf 1433773))) (node (node (lf 113809185431687) (lf 1396149973036711974) (lf 129757942939812) (lf 3383707)) (node (lf 119307280507017) (lf 1441187619047702576) (lf 9445818464107210014896) (lf 119307280507017)) (node (lf 3020234789) (lf 6376005711) (lf 3490073) (lf 3020234789)) (node (lf 12684992653) (lf 14564376728) (lf 3359055) (lf 12684992653)))) (node (node (node (lf 13221601413) (lf 35737416622121) (lf 69825498701915) (lf 3318163)) (node (lf 1677893651) (lf 12819341499) (lf 16175145129) (lf 1677893651)) (node (lf 12684845197) (lf 13758931077) (lf 208915397312572) (lf 12684845197)) (node (lf 127004935774343) (lf 7583965263) (lf 3162411) (lf 127004935774343))) (node (node (lf 13356032135) (lf 106114751783057) (lf 17114603743) (lf 3342697)) (node (lf 47832446984199) (lf 35738356244535) (lf 69826572574767) (lf 47832446984199)) (node (lf 999903581619536014) (lf 1477224662940811272) (lf 141304358904033) (lf 999903581619536014)) (node (lf 101716168319113) (lf 132505178579089) (lf 3424567) (lf 101716168319113))) (node (node (lf 92919001325701) (lf 3959873587) (lf 141302345490649) (lf 3252619)) (node (lf 14429642887) (lf 12953575599) (lf 1144045712428351662) (lf 14429642887)) (node (lf 15100813465) (lf 7315628109) (lf 3350935) (lf 15100813465)) (node (lf 3288703013) (lf 1540282755446358086) (lf 3211591) (lf 3288703013))) (node (node (lf 13892706439) (lf 855785096552431766) (lf 13208337187768711561254) (lf 3506559)) (node (lf 119309428007061) (lf 106115691421881) (lf 9445818463007429755056) (lf 119309428007061)) (node (lf 11342749829) (lf 5302181903) (lf 3211553) (lf 11342749829)) (node (lf 4228259887) (lf 6376087635) (lf 3391829) (lf 4228259887))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x189234bc32907bd 0x1a6e2b986998cc2 0x143c295469d88aa 0x1a861e383e08d3f) (w 0x7ce0f881f30245 0x1a8e28d850307a5 0xb5e16b82e103b5 0x9aa170c5030a55)) (q (w 0x1822352c259014e 0x19dc2dd46a78cee 0x9e4355c56f0d53 0x29c356c25901ce) (w 0x1ac633586688d5f 0x1ad628d86b38c46 0x61413b46b788aa 0x168c0bd81d50596))) (q (q (w 0x15542a885570b12 0x20a35cc0030a9e 0x12dc29446bb8432 0x14ac28282788d7b) (w 0x158c2b2867b0b86 0xd4235fc60d0c22 0xf82360c43d086a 0x96413c46c38a16)) (q (w 0x1b1e1e383d48d8b 0x19d2364c0cf07d9 0x1b3633386cb8cee 0x146c367c6b10c99) (w 0xb7c0ed46d189ce 0x19dc2fe46d385aa 0x59434546d58c12 0x19ac2e941658d1e)))) (q (q (q (w 0x1b6633285ec8daf 0x1a2c147c28f0d0d 0x19d433b86208db7 0x15a432c850c8dbb) (w 0x1b7e17681da8cb3 0x183a370c6610b65 0x16ba371c6390ca6 0xbac13f46e58d52)) (q (w 0x1ba617582828dcf 0x188c375c66b0bfd 0x18a631586288ddb 0x115e22b86ef8bb2) (w 0x9b236bc6d70b61 0x1a12378c5610b62 0x198430046f38db6 0x1bde28185268deb))) (q (q (w 0xb1429546f987be 0x1bf633b85d08df7 0x3022bdc6650af5 0x1aa42e840c18ad6) (w 0x1bfe0a981388ad7 0x192a380c25904d9 0x19ac32647038cee 0x169c30f85f28e0b)) (q (w 0x1be2383c1d50692 0xc521bfc37f0706 0x16a21c1c15d05c6 0x16c22d4c1d50abe) (w 0x18ac2db46f98cd6 0x9b4385c6050e13 0x1bf433a470d87ae 0x1c3e36b82fc8dfb))))) (q (q (q (q (w 0xf5a388c62b0c09 0x19dc319470b8e16 0x1c4e28583d68c67 0x19d22d3c5a703a9) (w 0x15ac17c46758e06 0x1b86370866c8ad7 0x1b5c13547038a3e 0x9dc35486668e2b)) (q (w 0x1c5e28782c50a3e 0x1c66162856b04ed 0x1c6e2d8866b0b29 0x191238ec0ad0215) (w 0x1314322c3490db2 0x1c86330860c8e3f 0x1c961ef87238cf6 0x1894393c6610bc9))) (q (q (w 0x16fa394c3430c4b 0x9dc2dfc67b0cc2 0x197c2aa472b8a56 0x1cbe00185a30e5b) (w 0x1cc632786610b2d 0xd24001872d0bdd 0x1ad635a84528e5b 0x1164359c6b30a3d)) (q (w 0x1cd612c82688e67 0x178a39bc42307bd 0x101239cc5ff0cd6 0x96413b473b822a) (w 0x4e415182ee8e7b 0x157c2ae42a3827e 0x19fc314845285df 0x157e35386668abb)))) (q (q (q (w 0x170c308c62b0c21 0x147c179869e8e7f 0x1884333867b08aa 0x182430685690ac6) (w 0x103c28783c707be 0x15a6162873c85e7 0xc423a0c50f0a3d 0x1bbc17c474385a6)) (q (w 0xaf439e474588aa 0x158c336851a8e8f 0xc4a3a4c3d50c02 0xf1c1ef474b854e) (w 0x1d3e1d584588e9b 0x11523a8c0a70d8d 0x7bc27a47538d66 0x1cfc13d475589fa))) (q (q (w 0x1d5e253851c8e7f 0x166c2f4c62b0bd1 0x15e23acc1b90686 0x1d6e07685798ace) (w 0xc543aec2b90da5 0x19b23afc157062e 0x140c1ea47618dea 0x159433686050a3e)) (q (w 0x15962d985b70ac6 0x15562ab85550005 0x142c2b1860107a9 0x159428f826b0cda) (w 0xf6439c833e8aaf 0x128c0ba84768ac7 0xf5436a87368b67 0x1a740764601878e)))))) (q (q (q (q (q (w 0x1a76089813a8c0b 0x1d8e05382b10aad 0x146a324c5a90c91 0x1904254476586ba) (w 0x1d9e1a485eb0aa2 0x16722cbc6990b2d 0x1a660dc859d8ace 0xd0a2e2c5670b89)) (q (w 0x14c3b4c3ab092a 0x1db608981288ed7 0x16e2380c0a70e01 0x1cbc0ea45b98ace) (w 0x14142b2826a8e5f 0x1d8c15880a70acb 0x168e2d181d48ec7 0xd223b7c50904ed))) (q (q (w 0x140c28f45ef8bde 0x17fc33483d30ee3 0x194c32845ff8ac2 0x1cea3b9c6270ca3) (w 0x19ac2b8473b888a 0x159c32b47758b62 0x9b22b3c5db09de 0x194c2f34777814e)) (q (w 0x1de6032812a8bcf 0x1dee076869b08b1 0x15c23bec31907ad 0x10341e9477f8dd6) (w 0x15442a78002881b 0x1546088813a8a9f 0x15d42ccc6530b31 0x1e0e39f83e28f03)))) (q (q (q (w 0x39a179c42305e5 0xf4a3c2c3d50efe 0x172416647878632 0x1e2e08a83508f13) (w 0x15ce2ea86610ae5 0x19223c6c3c70e6d 0x14ac10384c50582 0x1dd4136478f8a4e)) (q (w 0x1e4e12c827a8f23 0x14f23cac1570255 0x28c076479785d6 0x15ae2b5873c8f33) (w 0x2423cdc03f066d 0x141428f479d80d2 0x15842d8866904d6 0x15ae158856a8ac3))) (q (q (w 0x16c62bb870904d5 0x262384c24f0121 0x1d6c316479f8222 0x24c03583c28eb7) (w 0x1bbc22c47a1811a 0x16ec33b85928f47 0x1e9604d81068b77 0x13123d3c153027d)) (q (w 0xde410387a98c92 0x1a7c0f484e3055a 0x146c28f84530a4e 0x198433386210cf6) (w 0x1e34304860d0cee 0x1836211840f0a1e 0x1e3625382b50a39 0x1b661a486d90c35))))) (q (q (q (q (w 0xa8415d442f885e 0xaee10980828543 0x1d323d5c22d05f9 0x13a2304c6770c12) (w 0x9aa3d6c5270cea 0xe443c546e58dca 0x1ebe360813f0276 0x13da3d8c7310371)) (q (w 0x6e227bc4fd06ca 0x11ea3d9c49500a6 0xd0a3dac3e30a0e 0x1e404947b7875e) (w 0x1eee25b85268f73 0x149c3dec67509d9 0x1f0639c83448f7f 0xf521f4c43107d1))) (q (q (w 0x76a218c6a10daa 0x14e23e1c2b70572 0x1b8c1f147c5887e 0xe3c26e47c78902) (w 0x13042618706871f 0x1f2e283847e8f93 0x13b23e6c6610c9d 0x1b541f147cf8c96)) (q (w 0x1b561e383290d8e 0xc5418b82d90f85 0x76c3e187428fa3 0x1d0e3e8824d0482) (w 0x1b4a3dfc50f0f7d 0x1f4e1888317049a 0x122a31cc6530c71 0x1f5625a848b8646)))) (q (q (q (w 0x1f5e0848017020d 0x13bc2f2c7cd0bc9 0x1f3602883af068a 0xc4418b824b0da5) (w 0xa9608982a4862f 0x49a140c2dd0501 0x1b3c27747d98226 0xebc1a247db8a36)) (q (w 0xbbe17780028fbb 0xd123edc50f0fb5 0x68c14247df80a2 0x1f8619484808347) (w 0xd0a3f1c079027d 0x12dc27685e58bca 0x12dc27447e5875e 0x19a438284e88fcf))) (q (q (w 0x176e2ee85da8cd3 0xba413f8213027d 0x826104827e8427 0x1f1a2eec3c10129) (w 0x18da382c4b70652 0x82418a46378cc2 0xf1c218420985b2 0x198628785288863)) (q (w 0x1f1e0ed82e70a71 0xaea35dc3970d75 0x5643d742bb8072 0xc5e0b083168f5f) (w 0x1f321bfc42906fd 0x123c38247cd8462 0x1f9624787e48e0b 0xa2adc55b0005))))))) (q (q (q (q (q (q (w 0x156400145538aa6 0x15662cf81d48007 0x7522cfc5a103a9 0x171c14e41d58b4a) (w 0x16862f58348853b 0xd222d2c5ed0691 0x17cc1a445c78be2 0xd262fa83488bd7)) (q (w 0xe122f6c5f70709 0x185420043858bf2 0x17ce30b84008be3 0x11ca200c6190801) (w 0x18c423945f58c5e 0x17de32d850c88e7 0x17b2286c65d0a19 0x19dc2f845ed8cee))) (q (q (w 0xa76335829c8be3 0x17da2f9c66b0be5 0x194c1c245f78cd6 0x15de3158576870b) (w 0x16822acc6630ab1 0x19942a945a18cc6 0x167e332859e8aa7 0x162a2d2c6650b49)) (q (w 0x197c2fa458b8cbe 0xe32380028beb 0x171a0eac64703a9 0x187c2be45c78c8e) (w 0x161630f85848afb 0x17aa2adc61f0ab5 0x173c2c345eb8c3e 0x173e24a87cc8b0f)))) (q (q (q (w 0x17e612e825b0e5d 0x185634085c504f1 0xf941e7832b0aa9 0x1cc4277461787c2) (w 0x187e17185388c33 0x1c3c134462b8892 0x18c60a4874e8c5f 0x191e076877f07b1)) (q (w 0x1be4375871304d5 0x155e2b285568ca7 0x15960c4818f0e5d 0x196e125823f03b5) (w 0xbf232ec0b30aa9 0x36404c465f845e 0x199632d86828cc7 0xf52335c26104f1))) (q (q (w 0x188437586cb05c2 0x13b233bc4550c46 0x1d409f470f896a 0x1cbe0c6847e8e27) (w 0x1cc6223844306a1 0xc4a3e6c18b04f5 0x1a404647e985c6 0xea61d484588fd7)) (q (w 0x116232ec0b70cb9 0x7542e547ed881e 0x1fbe14c82cf859e 0x2a3f8c5130a3d) (w 0x14a23f9c0d901be 0x1fa23fac1ff0402 0x15043f447f782ae 0x17ee2d085fa8fd3))))) (q (q (q (q (w 0x1fc23fcc50908fd 0x5843f447fb8556 0x1ffe264853a8ffb 0x3b2400c2c105f1) (w 0x540db480380a6 0x14f4264854c900b 0x16640dc48078a72 0x1e063c081ba9013)) (q (w 0x2c4191841b07d5 0x203628b85289017 0x203e03d83b90121 0xee426583330731) (w 0x1a8a1ccc44700f6 0x187a1aac35506b2 0xaac400461f8a82 0x13340d084868557))) (q (q (w 0x189631283448343 0x1162168c5cb05a1 0x15cc07647298e52 0x1fcc39883ea9003) (w 0x93416b85369023 0x1b2c29542d78a82 0x20560c681b69027 0x18f240bc2cb0b4d)) (q (w 0x107c2f5463d8b8a 0x1bbc22a4819884a 0x206e07086e88ddf 0x76a22ac40f08a9) (w 0xfc240ec24d0482 0x1894229481f8646 0x174435482788c4b 0x208e08a81229043)))) (q (q (q (w 0x149a2cbc5970371 0x1ac09548258a1e 0x20a603c8090904f 0x1d4046482b8486) (w 0x20be36e869e905b 0x114a418c2b10a39 0x2c413f48338756 0x12dc28786d0906b)) (q (w 0x4e410b80828da3 0x143c3d648378276 0x35408347ad896e 0xb5e26482d69073) (w 0xf823f2c3290fc9 0x3541f7483b8a06 0x56c065810887df 0x1dcc22c483d80aa))) (q (q (w 0x15041c1477389da 0x1f2e3e58696907f 0x2106056805b0205 0xade15b865b0ebd) (w 0x17b2421c0a707a9 0x1a9c25e832506fe 0x1b8c23d437f8d96 0x1b8e371847e8bdb)) (q (w 0xc5a33ac67509cd 0x83c3e142b7856e 0x55c17183110a76 0x196c186420f8ebe) (w 0x18cc3da431782c2 0x17841a147b58d4e 0x211e393867a908b 0xffe1fe83ff07a9)))))) (q (q (q (q (q (w 0x9aa424c0bb07c5 0x57c235484b84b2 0x1346268853a909b 0x213e29d8219027d) (w 0x4fa428c3c108d9 0x132429a40818102 0x215621d853a90a7 0xe3409f4857899e)) (q (w 0x11da42dc46f10b3 0x574083485d86da 0x20621e808090bf 0x14ea430c43f0a75) (w 0x13fa431c4cf0896 0x16540dd4865877e 0x21a641082f890cf 0x143c37d486b8562))) (q (q (w 0x21be12c85f690db 0x11ba438c17108d9 0x105c235487382c6 0x21de15886a490eb) (w 0x11aa43cc0df07e1 0x1b4c186487b82b2 0x12ce0fd84b290fb 0xe2e1c4838b0a75)) (q (w 0x11a23abc2b30ead 0x9e243fc41702b2 0x2ec440c259058a 0x21ce21f88729107) (w 0x221611983af09d9 0x1752202c4150809 0x8bc27645d58e4e 0x22260358094910f)))) (q (q (q (w 0x110c1f6488b877e 0x223617582868887 0xfba447c39b08d9 0xac417c43ef806a) (w 0x224e361827a9123 0x225620b806b0249 0x1c6438b844f0e55 0xd2238bc2c50a1e)) (q (w 0x1c1a38cc35f07fa 0x1ada44bc2c90596 0x18aa44cc40f0a1e 0x2a4177462b8a86) (w 0x103c2ff489b8142 0x227e14f81da913b 0x147a2fcc5f904d5 0xe541f848a1856a))) (q (q (w 0x41a451c0830666 0x1f340bd48a587ea 0x168c2ad858b017e 0x79c29047cd8b4e) (w 0x8641cb84da914f 0xad445382688433 0x11da26dc6b10df2 0x1bdc1f048a78632)) (q (w 0x22a602680ec8def 0xf821f7c3ef0211 0x16fc294473f8e7e 0x11f2456c2c51157) (w 0x108c29348af8c66 0x103c36348b18a1e 0x22d61d684589167 0x155a43ec15d10f9))))) (q (q (q (q (w 0xdc425948b7881e 0x12ce12b87fc86e3 0xdfa3fec16f1129 0x104c1aa437f8852) (w 0xdfe1cf837e86ab 0x22561b4836b0251 0xa642d187c90be9 0x1a7c29381e9040e)) (q (w 0x17dc2f9867f0a36 0x1a8430586110d62 0xf1c13080bd012e 0x7a414c8816812f) (w 0x1ac433f851b0d3e 0x168a2f9c60b0c22 0x1964333851b03d2 0x205e13982990596))) (q (q (w 0x14ac33c82650bed 0xf7c1948473102e 0x15542ad82ef0be6 0x4342004265817e) (w 0x190425484bd0bd6 0x7a414c82cb0ab2 0x15f428d869f0a4e 0x1c842f986b10cfe)) (q (w 0x994350860b0c22 0xc6c18e83c7012e 0xbbc2398658812f 0xcac19480bd04e6) (w 0x1b2c1ef83e10d3e 0x25c1ea42658d4e 0x99433385fd0a3e 0x11ca04bc3c7063a)))) (q (q (q (w 0xb2c0f4850d0b52 0x147c19482730532 0xf7c1f0869f0a36 0x1c4435386cb0ce2) (w 0xf1c04b83d30bfa 0x7a63e083d2812f 0x224a132c53f10a1 0xf8a139c6a90d4e)) (q (w 0x100619483cf016a 0x11f2286c3f708d5 0xca423d457d8ede 0x17ce05d80e888f7) (w 0x10b23b7c0b507c1 0xf8a216c5a50c36 0x1d941e945a58652 0x186e35886eb0826))) (q (q (w 0x1c5a3b2c4d50a79 0xfc238bc2590562 0x105c23647c1886e 0xb8c3e248178776) (w 0x208641082f690a3 0x227a449c2c504b2 0x494093821703ee 0x30a0fbc13b0dfe)) (q (w 0x30e13c8277005a 0x149a10bc7bd0a59 0x4e228ac515084e 0x10a438347bd82c6) (w 0xedc1a8489f884e 0x2b400548b9877a 0xcb423f48bb8156 0x22fe1d58692917b)))))))) (q (q (q (q (q (q (q (w 0x23060bd855b0b19 0x1cf2461c3ab09d9 0x64426182cb1156 0x7ec0fc812a8323) (w 0x9ac00a88c083f7 0x60423b401584d2 0x3062a980c09157 0x17ba168c1d505a1)) (q (w 0x11a22a9c421083a 0x1cb2460c36d06ca 0x60c24548c58636 0x96405d82788917) (w 0x232624c8486918f 0xa1243cc33510f1 0x108c04b48cb81aa 0x16ec0dc48cd8a1e))) (q (q (w 0x1cf2467c18d0e7a 0x143c35e48d1831a 0x235605380e891a7 0xcf246bc4a70e0d) (w 0x8c19048d98652 0x236e2fa85f68047 0x20e246ec0bd07c1 0x33c08148398516)) (q (w 0x2386070827e91bf 0x238e15482af0b51 0x1a9c36582e10d2d 0x4a400e812685c3) (w 0x1b5e36b82f691cb 0x1f2a473c40f0ec5 0x14cc37f47cb8652 0x23c0818119026e)))) (q (q (q (w 0x1f12299c0750196 0x1fe413b48e985d6 0x23ae2e286330ff3 0x302476c0e107e1) (w 0xaf441a40c18142 0x1a9c31987ca906b 0x23be25d87068f97 0x2382478c26705f9)) (q (w 0x29c32948e185b6 0x1bbe37782fc91e7 0xbf247ac1750375 0x1b0c30a48019002) (w 0x2ec43686158d7e 0x1c943dd46bf858a 0x141c31b847a8d87 0x12dc3dd86c30cf6))) (q (q (w 0xec19c46c38652 0x23de32e85a28e4b 0x149a47cc25b04d1 0x1902260c4250982) (w 0x17ec1d948fb8ab2 0x17ee160880c8767 0xd1247ec58502a1 0x62c2aa48ff80a6)) (q (w 0x8bc17b49018b46 0x2d405c82ee9207 0x241e28787ba920b 0x242627681e309cd) (w 0x163a485c4070a19 0xdec19e458f8b3e 0x163c0ca490d86ee 0xb1c16085a68b1f))))) (q (q (q (q (w 0x186e1e3861a921f 0x1eec488c50108f9 0x6343e547bb896e 0x244e05f85548f97) (w 0xbdc39e81ad04d1 0x24562ed85c50b72 0xe06180030ad9 0x13b2061c0a90aa9)) (q (w 0x20922b6c38106ee 0x245e21483df06fa 0x6ea132c43f04c9 0xcec074404d809a) (w 0x44c09b491987c6 0xf1c48c83d69237 0xc74192872c9233 0xa2c16e82828e5b))) (q (q (w 0xb4c16c81da923b 0x201216cc28305a7 0x5bc132400f801e 0x88611085a284cb) (w 0x6ea060c0a90181 0xb6c188480583c6 0x9640bb86b8923f 0x10603a80408d73)) (q (w 0xa6628b82990a55 0x145e24c84c90909 0x168a490c28b020d 0x17ba491c2290446) (w 0x882492c4130816 0xab447c4221844e 0xc6c195872c844f 0x4fc1cb853c8e5b)))) (q (q (q (w 0x232626488c891f3 0x19aa493c18d0901 0x8bc277466b817a 0x24ae16185a69253) (w 0x1342496c8970859 0x19401244d185da 0x24c61588520925f 0xbda499c50504d1)) (q (w 0x24d6134801503be 0xaa615482af0b4d 0xf8a499c9330a3d 0x86409f49378656) (w 0x213e176884e9273 0x1f1a3b2c2ed0ec9 0x2fc49b484f909e 0x24ee03c808c926f))) (q (q (w 0x5ea49ec11303b5 0xb940ed493f8b12 0x4440fb494185d2 0x251625a88849287) (w 0x250a060c0a70181 0xc744624943818a 0x251e25f8528918b 0x1af623d85010d79)) (q (w 0xbda4a4c1e704d1 0x1e34487852909ca 0x243e28782b10a3a 0x1d0a4a5c3b508d9) (w 0x1a740ed494d8a8a 0x1fd417b494f9282 0x1e262cf87888feb 0x2a0f2c1e502f5)))))) (q (q (q (q (q (w 0x121a06ec0dd01ae 0xdc4012438f871e 0x86409e495188ee 0x314065800a92a7) (w 0x1336266848692ab 0x212245ac14b1169 0x11141a846e38dc6 0x2466308891892af)) (q (w 0x16f42e186eb0aee 0xdfc192884492b3 0x233620788cc92b7 0x22124aec4b5090d) (w 0x103c3c2464b8c96 0x2216088813c8f0b 0xd4246bc4a511ad 0x14a24afc415082e))) (q (q (w 0xde42744205840a 0x1b4012496189de 0x10cc21d835092c7 0x255e225895692cb) (w 0xc9443687230e99 0xb1c3fa47238852 0x259e02280e88feb 0x231a4b4c9050691)) (q (w 0x1a0a4acc0bb12b2 0x86429e496b828a 0x444005496d827e 0x176c2dc893492df) (w 0x25ce10e87be92e3 0x108c3a0855f0d41 0x25d604d85568abf 0x1c1a4bbc18304f5)))) (q (q (q (w 0x1fba4bcc4130816 0x23ec25447ef8406 0x16162c285a691f7 0xca434b85010bd9) (w 0xec422c45ed8d86 0x2b44aa497b828e 0x25fe173869c92fb 0x260626784ad09f5)) (q (w 0x51402782331001 0xf5437684529003 0x260e06686888ddb 0x1fba43dc43f10f5) (w 0x8cc17d4985856a 0xb0c0ca49878296 0x262603c81da832b 0x14aa4c5c78b0275))) (q (q (w 0xcbc3c1498d8cf2 0xafc49541938326 0x1d2e15e874a9257 0x1f924c7c1110251) (w 0x12dc2f649918466 0x264e00283208bdb 0x64a35cc1790d71 0x1b4c09d4193817e)) (q (w 0x62c1958782932b 0x265e01d83368317 0x135c1c983970545 0xe4e0b4891e8547) (w 0x1f7a3eec0510fb9 0x1443b447df875a 0x22a60a388a8923f 0x3a24acc0a712b1))))) (q (q (q (q (w 0x1dd407447818f02 0x266e03e81da9333 0x114a104c0cd0411 0x1a043dd499d8c46) (w 0x18cc36587ba933f 0x8260ae82088f77 0x242a1c7c38f0911 0x794352490b8836)) (q (w 0x16262c481e58e02 0x216a4d0c77504dd 0x123c348485b887a 0x1ee612187b89347) (w 0x4ac08a807106a1 0xb043e449a5824e 0x1b7a3e4c52b0a4e 0x250409f42e785ce))) (q (q (w 0x269e4a082828dbf 0xbda4d4c0cd0211 0x11c3b449ab8ba6 0xdfc25e87ce8ed3) (w 0x12e447747cf873e 0x33449c879691df 0x115c17e493985d6 0x26b60bb826888af)) (q (w 0x4aa3bcc0ad0ef1 0x1b5c13549af9176 0x2a36bc259058a 0x2fc0c549b180aa) (w 0x110622083f08317 0x2532428c54310a1 0x12543ee494d82e2 0x1b2621c86c88fbb)))) (q (q (q (w 0x25a151c4d30545 0x54c0fb40978a1e 0x1b0e24786c283ef 0x256a2f6c48f0bd9) (w 0x554299495b873e 0xfce1f986c88a67 0x14ca364c0ab1285 0x14c2f9453380aa)) (q (w 0x51402780ec8be7 0x25043f1894e9287 0x181c47585fc8fc7 0x11fe31e847e91d7) (w 0x9b231ec1150275 0x14243c149b382f2 0x261a371c0bb0dc6 0xec60a583b10f46))) (q (q (w 0x11b24c3c05b0209 0xeec36043b7876e 0x26de238846b136b 0x26e60ac86c108d9) (w 0x183c2e286390ff1 0x19442e047f98c26 0x26f608881229377 0x1d6a4dfc69b01cd)) (q (w 0x22e4047475b80a6 0x4fa4e0c115025a 0x271621e89c380f6 0x1ec09f83890125) (w 0x82e10581da8713 0x270603281591381 0x9aa4e3c25d04d5 0x77c17e49c984b6))))))) (q (q (q (q (q (q (w 0x14aa157c2af04de 0x6ea4e5c5c50d02 0x5dc3e649cd845a 0x23c647881ba8f9b) (w 0x23c23e6c2590f99 0xf82478c5db0b3a 0x274621389cf879a 0x1cf246ec3cf11b9)) (q (w 0x115a4e9c2cb030a 0x23a22bc3ab045e 0x212c34449d580ea 0x276629288dc93af) (w 0x1c6e0dd871b04dd 0x23421c9c28b0725 0x1dd442549db8b8a 0x16c4073477581ce))) (q (q (w 0x277602786828b63 0x3b239bc50b0e6d 0x141c23f49a19342 0x122223fc78304f6) (w 0x142c23f478392ee 0x10cc42946e38dc6 0x214e17188628867 0x63419480bb0dc5)) (q (w 0x1b9637288c68dc7 0x1b8a3c8c7910be5 0xec09f46e38926 0xe8c1ce83488077) (w 0x87e10f82fa90c7 0x87a17dc0511399 0x90c0ed421f858e 0x82614582088487)))) (q (q (q (w 0x17b636185030bd9 0xb42361c18d0f75 0x8ac49542d1840e 0x40a115c2fd05f2) (w 0x81c262497780aa 0x1ec3d344c58a4e 0x244e05e8912939b 0xaa62f582a90455)) (q (w 0x1dba4efc2c10ac9 0xcbc3da43cf879e 0x9d4240432f8172 0x1af23b7c6330f6a) (w 0x1af625b86330d96 0x121a026c2310099 0x16aa3cdc4850f36 0x100c20c49e18ab2))) (q (q (w 0x48c1b184610833 0x14da4f1c0950256 0xb7616e85410992 0x21c229bc4cb0909) (w 0xce41f848718a8a 0x279e05380e693cb 0x2492480c1851201 0x139441849e98aaa)) (q (w 0x16e436586730a52 0x96413586d70b5e 0x1f3413446d78a1e 0x27ae12c85c50b72) (w 0x216621e885908d1 0xa1a461c4951185 0xd7425449ed81aa 0x15dc388891893df))))) (q (q (q (q (w 0x83e21f820e9233 0x1c360bc831d0e19 0x1ca286c1630a19 0x760948127003a) (w 0xf62039c0cf0211 0x15e405280ed0026 0x4e31186eb0c5a 0x1212093c48f11b1)) (q (w 0x208246cc4d30666 0xb6c14148219256 0x145c01f88c893e3 0x2536145894c807f) (w 0x17424d6c2b51359 0xac417b48139026 0x5c43e1831093e7 0x27de0a287aa93eb))) (q (q (w 0x27e61e684270d2d 0x21fa372c2590dc9 0x1b64215487f877a 0x28405480028db3) (w 0x284061400384b2 0x27ee1e583d48187 0x1ed21c3c3870671 0x1b2c25b88d3106a)) (q (w 0x27f60708286906b 0x20324f0c9e10469 0xb2c46b480d8592 0xc6c25286a293ff) (w 0x2806070888c8d47 0xfc2501c0e10fc5 0x102c28f4a058892 0x21ae12c886a940f)))) (q (q (q (w 0x156a351c4130d45 0x137204fc09f014a 0x2962448485042a 0x267a10ac4910d85) (w 0x13762e085c50c72 0x1f0a361c05311a9 0x103c22948d580f2 0x11ee25b847a933f)) (q (w 0xf1c1e98739024d 0x1eae0a587aa824f 0x282637c86b11265 0x1162280c5010a3d) (w 0x14da505c3a30822 0x6343c94a0d8666 0x1e4612c87908f27 0xe3604a838d0119))) (q (q (w 0x1e8c3d54a0f82da 0xca423f47a3875a 0x8bc4f9447f831a 0x205602988148f57) (w 0x1b22508c2ad1201 0xa8409546c982a6 0xa2c1f742a1824a 0x7840ef826e87df)) (q (w 0x78636688d283bf 0xfb2509c4bd12f1 0x18dc2be4a158fe6 0xe44392457d8b8a) (w 0x10c621184308723 0x103c31bc6b308a5 0x1c963e183128d67 0x187a50bc25f1201)))))) (q (q (q (q (q (w 0x1d6c3a74a198892 0x1a042be867a8eb7 0x185434f457d8a52 0x286e08a813c8c2b) (w 0x55c3e982410f85 0x8a427747d38ebe 0x1dfc3634229892a 0x26fc22c45f38be6)) (q (w 0x12c02285548eff 0x3840ab813a808b 0xc3446a813c8aab 0x145c01f8336943b) (w 0xf2c480827a8a2f 0x254c29e4a1f8a16 0x28860aa813c92a7 0x1032511c06f06e5))) (q (q (w 0x1264506440d8636 0x1316262852a941b 0xcc2512c05513a9 0xae19e83450056) (w 0x114a198c1551405 0x1882501c425073a 0x150426f47bb8f76 0xa12513c4f909fe)) (q (w 0xacc166428581b6 0x209410382990e0e 0x17ac2e6850f0a56 0x28a6096808c8b9b) (w 0x1db2515c0750121 0x8fe11f865b0f86 0x11a23b6c5410ffd 0xc821b7c36706de)))) (q (q (q (w 0x82a00fc01f06d6 0x246a105c29f03d6 0xa7e0aa865b05aa 0x4da16ac18312b9) (w 0xa1e08982870576 0x131414c82070c91 0x143c21385150d3e 0xc8606589768533)) (q (w 0xacc17b81e30a39 0x1a7c103882486d7 0x4f6089813c898b 0x214a28ac23f0129) (w 0x59c3bc46498a82 0x1ffe0b189c48ef3 0x14da429c0e113e1 0x112c47c45378932))) (q (q (w 0x11ee247847a91f3 0x1552068c0d107dd 0x5543f143ef85b6 0x1af624786bc8aab) (w 0x8fa3f1c4931029 0x124c23f423f82da 0x1c36054870c88ff 0x28223d1c14b0f45)) (q (w 0xc641e889310b66 0xa821e8c2b10d62 0x10ca1b8c37103f6 0x7c401244338a7e) (w 0xd8c1b082a10256 0x2406d89e48b67 0x205603481288013 0x246e16f86d30f86))))) (q (q (q (q (w 0x24b2426c4151099 0x212446383e106f6 0x212605d86a90d4e 0x81e10182070901) (w 0x1114240c1530c79 0x1f9e24887e6925b 0x254a202c1150809 0x111429c4953822a)) (q (w 0x25de0bc82ee92bb 0x2312190c15b0641 0xf641ea83c90796 0x10361e5840c938b) (w 0xece20584130765 0x2092302c0530c09 0x62423e49e5913e 0x93c121447d8976))) (q (q (w 0x12ee1b284768487 0x27c620783c707a5 0x1632384c0690e11 0x6c45548fd91fa) (w 0x28b625a88c29157 0x146a4c3c0ad130d 0xd66208845306b2 0x8a2517c2c30ab1)) (q (w 0x192428b4229894e 0x33c17188f88a2f 0xd1602583449463 0x27824b3c0b712cd) (w 0x278627384ed03c6 0x28ce0918113062d 0xa4221dc43b1295 0x252e082810700c2)))) (q (q (q (w 0x24ee3e1823f1275 0xe0438389470ecd 0x1d9a51ac69f0a52 0xbdc418838109ca) (w 0x174c339869f0a52 0x16bc37c85b90d96 0x1bac271899c89cb 0x138e20783d50e92)) (q (w 0x196c12586d30279 0x9861308a16933b 0x22da50bc40f07a9 0x1fbc13d48b7814e) (w 0x2ec46382b50862 0x171420782591096 0x29c45986070b72 0x26b437088a0946f))) (q (q (w 0x15c428586f09473 0x1bc605389e70f0a 0x4da202c4350809 0x9fa09bc13b072a) (w 0xc32018c0330062 0xb6c06689a7049a 0x1f621cac28b0067 0x55c120881d0f86)) (q (w 0x1e1601e813e8483 0x16e4390873704d1 0x1c8645886810cf6 0x17fa39bc73907b1) (w 0x29c45943d187a2 0x18f6222863c8bff 0xd4239cc6cb1161 0x1414418431f863e))))))))) (q (q (q (q (q (q (q (q (w 0x22c60ac82a08fb3 0x13611886190099 0x9aa30cc3bd08e1 0x138c39c47d98fb2) (w 0xf1c2ff80a70bfa 0x28da271c50f0846 0x102c424473991ce 0x17cc2b781770826)) (q (w 0x2ec1e386c30f22 0x106409145f3814e 0x1e4620e89ce8833 0x231c13d898504d5) (w 0x96405d85c30b6e 0x22ce158884a9093 0x102620485110c6d 0x103c15883d10aad))) (q (q (w 0xe016800287a3 0x1d0433985c51102 0x18de15882c50e2e 0x96413c800304ed) (w 0x2a38bc5c50007 0x24944e240d381a6 0x21bc23985f51136 0x7443b349858dd6)) (q (w 0x98413e49cf8e3e 0x179c3ee426184f2 0x2156269885493cf 0x24522e7c5190b9d) (w 0xe044e7491584b2 0x21b429483fd06be 0x19cc34087411062 0x21b6158850f122a)))) (q (q (q (w 0x2a44e7c2b51421 0x56c5124a118142 0x21b6162886c944b 0x227a30cc16f0c31) (w 0x1941e24a378636 0x235a51dc78b024a 0x27fc2944a3d897a 0x143c338867f0a36)) (q (w 0x17f43658711101a 0x28fe37589c493ff 0x29062e1857701d1 0x197413d86ab0d85) (w 0x1aae12c85a31202 0x22b628788ad1101 0x1fb2521c4bd112d 0xab450f47ed937e))) (q (q (w 0x1aa435289ad142e 0x15c42b786f90dd6 0x26fe05382590d86 0x1a6e454869b12f5) (w 0xdaa411c1571045 0x16e427285d30ce6 0x1a94209840b0df2 0x1396162850f0562)) (q (w 0x1b8628e86e11095 0xb2c25f8675128d 0x9ec101858e9153 0x1ab4073856f0d52) (w 0x612c8001013a 0x163e05389191091 0x212615a89490a39 0x13a4277835711dd))))) (q (q (q (q (w 0x23be0b5846e89df 0x28ba4a3c0d907d9 0x105c30c4949857e 0x25ee2ae89068c33) (w 0x16362ad858d03c9 0x114a4bac9750215 0x217a1d0c3a10842 0x95c444485f819e)) (q (w 0x3642a8488982da 0x287e0ab82e30892 0x1732225c44b1385 0xe1a2e6c69f112e) (w 0x1a43ce808d006a 0xac42ab40358722 0x50408b813e9387 0x4ec43f878a822f))) (q (q (w 0x4bc48d41418ffe 0x92e369824b0f3a 0x1b6243fc3bf0129 0x143c294869f0702) (w 0x6e424583429237 0x24be056892e8917 0x23da517c17704dd 0x23de12c827b13a6)) (q (w 0x26ca520ca4104f5 0xb2447b49b38146 0x1f8c0bc81770e7a 0x16bc2da86a90b32) (w 0x22160ac88848fc7 0x1f6210ac2150c41 0x205a3ecc6f90d62 0x22ec08148f782b2)))) (q (q (q (w 0x1a0c33287ea948b 0x5dc40241d983b2 0x20c41af84a88fd7 0x2442402c2b10a3e) (w 0x15f62e0857d0c72 0x15a61628569096e 0x18de20786371385 0x221a488c949127d)) (q (w 0x15f4468493f896e 0xa2c4eb457d831a 0x142423e85f89293 0x9bc135817702f2) (w 0x275e2a3831288fb 0x1dfa28ac1610a29 0x108c37b477f8736 0x215a37bc6cb0d4e))) (q (q (w 0xca43b748578a7e 0x1ac02d85b28edf 0x250e05389428b67 0xa4cfc3ab133d) (w 0xe8c19e4003814e 0x17ea524c31b148f 0x17ee3b388fb0702 0xfc2525c0271389)) (q (w 0xda420c40db81b6 0x30c4e24369803e 0xede21e83b68833 0x1cf24e2c6c90015) (w 0xb2c35486cb040a 0x17402b800a840b 0xd341e24a4d8d0e 0x1444503434d869e)))))) (q (q (q (q (q (w 0x11f42b288bc869f 0x142412d825d02f2 0x96e249826b04de 0x2de05980b70a9d) (w 0x162212ec89b0c7d 0x1fb431680b70b72 0x4aa05bc0a708b2 0x17b4348436986d2)) (q (w 0x17d223ec68d0d2a 0xd3c2f789e90326 0x1ac430d886f0e82 0x9641e382b10a1e) (w 0xcfa2c4c0a10152 0x23140a783a70112 0x109c1ee85810bde 0x220449b86fb1226))) (q (q (w 0x182c33c82f905ee 0x16242e985bd0bc6 0xf1c15880a90142 0x22639188cd0a1e) (w 0xf5c418836b13dd 0x1c442e986730c82 0x16dc37c85b90b42 0x212c36b840b0826)) (q (w 0x143c39180891386 0x14a2044c3c70562 0x29c2d8436b8cea 0x73e0e78686874f) (w 0x34a294c15d11bd 0x255438940c98192 0x1a6430340d38016 0x16602c86868b13)))) (q (q (q (w 0x1a1a2d0c18d0eb1 0x8942d441cb8396 0x238c17c82fd0582 0x1d44b7421f843e) (w 0x100c1b183508b63 0x4ac0918a0f012a 0x100e03283070616 0x1b42126c24d03f9)) (q (w 0x1b1231fc4a50822 0xd8401246759396 0x1b0403589d486c3 0x1c244a085550062) (w 0x281234cc3c100ea 0x57451846c5819e 0x1bee0b389868daf 0x10ea389c1671081))) (q (q (w 0x35c3cf443b8a7e 0x1d661df88888e47 0xeda3cfc05b125d 0x150c107416382c6) (w 0xe560ae8394841f 0x26721dbc4930f95 0x12fc51e47cb82ae 0x1f6615887d88fdb)) (q (w 0x254a143c2e5050d 0x103c1d942e5888a 0x111628787f48767 0x1f323fac1611275) (w 0x58450e47cd82f2 0x21be0aa8a329083 0xa62410c2591041 0x9143434299868e))))) (q (q (q (q (w 0x91e1238686848b 0x1a1a124c2490d0d 0x94434342398472 0x94e129868684a3) (w 0x1a1a1a3c49f0d0d 0x1274343449b8936 0xa261448686893b 0x1a1a12ac2550d0d)) (q (w 0x8ec343423d847a 0x18603086868477 0x1a1a02fc05f0d0d 0x15c343405d80ba) (w 0xa36146868680af 0x1a1a0e1c1c30d0d 0x6643434197832e 0x67e0cf86868333))) (q (q (w 0x1a1a0cec19d0d0d 0x5fc343417d82fa 0x6f60de868682ff 0x1a1a0e0c1c10d0d) (w 0x66c34341bf837e 0x71e0e386868337 0x1a1a0e2c1c50d0d 0x72434341cd839a)) (q (w 0x6960d581a48393 0x12820d3c1ab034d 0x6ac031449f8356 0xa5e0d5829680c7) (w 0xa4214ac1ab0529 0x2cc00041ab8356 0xa460ce84888003 0x9fa0d2c2110349)))) (q (q (q (w 0x1f0a108c19d0512 0xb6c13f830d032e 0xc52250c28901c2 0x1772343c2530512) (w 0x19412a85dd82de 0x3a4008826c9103 0x5f40e440118146 0xa1400540a38492)) (q (w 0x232a142c019037e 0x5f40e24889851a 0x91c02e8094917b 0x95443f406780ce) (w 0x27c4fd855a90ff 0x232e03c8a20813f 0x1c1c1ad835711fd 0x92411e81da86b7))) (q (q (w 0x33c224896c847b 0x103c49848df82a6 0x8ae38a822a91c7 0x1c442dc86711265) (w 0xa2414047158c0e 0xf41414281833a 0xa441698289066e 0x1a0c4ee87b6807b)) (q (w 0xcde11d88288523 0xc3e1868467061d 0x2652233c01700c5 0x126c24447b78872) (w 0x26a4018800a9053 0x344055800a8063 0xa2c0b488390fae 0xa2c3a140d181aa))))))) (q (q (q (q (q (q (w 0x19cc280872e8e87 0x14062d785b90c66 0x4fa397c21d0389 0x22ca41cc3eb0722) (w 0xb14044470b8e16 0x44c4cd800a8113 0x23fe09d813f0222 0x72a1abc3570859)) (q (w 0xab44e4492f82fe 0xf8c1bd83e09263 0x89c4bb834887c7 0x23ea113c8d7094a) (w 0x15c416493386be 0xb1c2618660905b 0x24ee4cc826e8987 0x12602481790e35))) (q (q (w 0x15a6248818d0ad1 0x133238dc2e30ed9 0x13fa266c49d0332 0x1db61a384ad0492) (w 0x205a477c3b511dd 0xed44c0481782e2 0x1c960b8872492a7 0x25de02c805f0015)) (q (w 0x7be0f781f5039d 0x7d622482eb12d9 0x260622482eb0a71 0xe6c032805d011d) (w 0x86406f84ed0016 0xbd429e896d096a 0x261e2248143057a 0x190e0bd858b0c85)))) (q (q (q (w 0xf64153809b06d1 0x1bac18c801f113a 0x10fc49c4995881e 0x1ac03b83509333) (w 0x1de45c8a2b0126 0x26624b6c43712d9 0x60c3f0415f82be 0x190e32188049333)) (q (w 0x14fc42b895d06a1 0x257603d8350900b 0x43c289825f0539 0x8dc2d6857b0b3e) (w 0x8de17188de821f 0x94c12fc28f0705 0x174005429d8a82 0x48408f882d0fea))) (q (q (w 0x5b4128830d1082 0x4860b4871c823f 0x1f621c1c54d1301 0xd422d6c93111f6) (w 0x56e0ad892d0896 0x112e205851909dd 0xd3c2f784a50a41 0x1dc450b44ef924a)) (q (w 0x1c7620786eb0d62 0x5c418a823913e9 0x1cbe0c1872e862b 0xe340fe83650785) (w 0x22221b2c069012a 0x19142634771833a 0x1a41238094898f 0x37c020464582aa))))) (q (q (q (q (w 0x10619a819f00ae 0x14fc264843f0a69 0x1e411d821a8993 0x66626a819905da) (w 0x7d210dc32d0ed1 0x59c41341f581c2 0xe0c06a891c8477 0xe0e06185f885db)) (q (w 0x1b0c3d980b3139d 0x17e432e89228bf3 0xd5426345f98d86 0x8bc494896109d2) (w 0xd0c1be888686ab 0xea2263c053073e 0x16c1b243a98822 0x196c0ed800b0302))) (q (q (w 0x1e44bf8a1f0f86 0x33c171813f00ea 0x1f5c018476982ba 0x14841ab83e08063) (w 0x140c288892912c2 0x8bc1598757094e 0xd5e03d895e8567 0x27b23abc3910d89)) (q (w 0x6d60bb81b50306 0x14721aec35d11f5 0x20123ebc51f1266 0x11c462480591ee) (w 0x232401f81a4904f 0x69612c89ac807f 0x22261e882b11355 0x238c44e87fb06b9)))) (q (q (q (w 0xd7615886b1081e 0x3540b38757027d 0xab43f847578892 0x1fee47d851a8fe3) (w 0x44404a805b0015 0x1c41df824300ea 0x25fc09f85550276 0x90e0aa80cd02b6)) (q (w 0x278a471c0cd02b5 0x4c4091492980d2 0x14fc175880492c3 0x24561588914900b) (w 0x1e8202fc05f0241 0x1e1419c412182c2 0x1ac43f41618722 0x59e0b3888a8f0b))) (q (q (w 0x40a3d0c17d03f9 0x24a43fc28d01aa 0x24e0aa888b12ba 0x222c04983b906a1) (w 0xa34141409384aa 0x4ec088897692bb 0x91407082d89303 0x93400f847685b3)) (q (w 0x23824cdc4ad02fa 0xa3c18648e1833a 0xeac49f428f82d2 0x221c16887aa927f) (w 0x1c2422386de85a3 0x55407083b900f6 0x114410f83488773 0xd0a10fc41f0746)))))) (q (q (q (q (q (w 0x207c223c33d104e 0x35420d841f043e 0x11c0c781b688a3 0x6de4d688fa831f) (w 0x1b7e25f82231185 0x23fa373c19d0dcd 0x209e032806905ce 0x24a039c15300e5)) (q (w 0xaf44ae499d82aa 0x8043d440d581aa 0x26a6478862c92bb 0x27da4d5c4490ec9) (w 0x190a2b9c9430ae6 0x17641578643863a 0x15dc37c86b10ca6 0x250e4a189a10ae2))) (q (q (w 0x1eb43df839f11ad 0x1e408b47ad896e 0x25fc15081db05ce 0x204c17c415582aa) (w 0xd406d8a4c85f3 0x36e19882470c8a 0xe3403b80650015 0xd42409ca4d02de)) (q (w 0x22e4409809500d6 0x23b2409ca4d02de 0x38434c83b90672 0x18a19cc1590872) (w 0x1d42ee84991156 0x93c0348339095a 0x1a241e083310e12 0x5642b984e50d06)))) (q (q (q (w 0x1a14207868f0872 0xce617882970562 0x22ae34184051171 0x10e40ac846d0ae6) (w 0x101c19c85490562 0x1a14207868f05e2 0x15c00543398a46 0xcc4004864500ce)) (q (w 0x56421c83c10772 0x27740a289428013 0x15ce15880a70d06 0x24272c4e50d11) (w 0x1384207868f0ae6 0x26342850f0672 0xcfc29683770765 0xac447985e30cf2))) (q (q (w 0x7e427c84b5114e 0x4444fe8129057a 0xa14021800b0646 0x1914033806907e2) (w 0x10e40708331033a 0x127412a83c1010a 0x5642b980090082 0x1384203840f0d1e)) (q (w 0x139419c86850a1e 0x200445540098d0a 0x101c21c815908da 0x1a14053840f0d1e) (w 0x242a486930562 0xd42004c52305e2 0x56421d853f11ee 0x6e4072865e80cf))))) (q (q (q (q (w 0x1aa42cc85d30f26 0xac42d785b50df2 0x1244344818d10ee 0x8bc0ac869103ea) (w 0x1fac1aa40e58d26 0x14c24a84c706b6 0x179c2cc840b08f2 0x16dc38885b50ca2)) (q (w 0xb0c15f85b90ce6 0x21dc37c85d30f56 0x39440d86890d26 0x1a14203840500ce) (w 0x1a3c21b82f1052e 0x3960048695081e 0x2c406c89870ee9 0x1a244d182bd12da))) (q (q (w 0x10dc20288b901b6 0x1a4c400868302b2 0xd43e040d98562 0x2c410e882702aa) (w 0x174c06c827905ee 0x16d437c86a90ca2 0x1a2412c88770b5e 0x200434188b901b6)) (q (w 0x56434280a705e2 0x101403382b10d26 0x67450040d9886e 0x2c41f3878281b7) (w 0x60c3a3813a83eb 0x5f440981c70222 0x1aa40fa8155048e 0xa4c12c88770b5e)))) (q (q (q (w 0xd4403580db0d12 0x126c45c88d908d2 0xbc406c88010d06 0x1a4c0ac82b1014e) (w 0x1a1421b840500ce 0x2434a840701ca 0x1e12004c40f0d1e 0xfcc00440d980c2)) (q (w 0x1f8a004c40f0d1e 0xe1c04740db831a 0x12dc1b5408f8722 0x24c415a870681cb) (w 0xad451741559096 0x246c4238342838f 0x172c1cf8327059a 0x96a0fac1d50e0e))) (q (q (w 0x167431986570896 0x88c0c487b30b26 0x102c49881c703ea 0x62602984910826) (w 0xe1411a80870685 0x1c1c2d5839f064e 0x19f425b87ad0ab2 0x123c483867b0e4e)) (q (w 0x1e340ef8668810f 0x24c404341df894e 0x241c34085b903be 0x21e247850f096e) (w 0x77e0ab82df0625 0x1e344128a430d3d 0x188c31086b10d96 0x64404341f58a1e)))))))) (q (q (q (q (q (q (q (w 0xad444b40878a1e 0x3aa11ac7750d5a 0x55c25040eb8cba 0xae40b6881484b7) (w 0xee01d88ec850b 0x2772149c40f0d1d 0x1a4219cc0430eb2 0x179c1484355807e)) (q (w 0x1a94465835b8b6a 0x239415387c30eba 0xdde2c581e486d7 0xad432b85a30b72) (w 0x143c37084e7055a 0x22e41ad4385814e 0x128c28c8a230d4a 0x4543c5831f070a))) (q (q (w 0x1b641ba832706d6 0x101c25b8191010e 0x5c4349850f089a 0x1a2c209840b014e) (w 0x13c520435b801a 0x161c0c1823502a2 0x24941a484890cba 0x102c05383750666)) (q (w 0xe121c3c2590826 0x22a415682b51426 0xc7c23b84a30dc2 0x294191836b022a) (w 0xd6c348849b070e 0x101c1ed800d02fe 0x5c4349850f089a 0x1a5405380090d16)))) (q (q (q (w 0xc74393890c86b7 0xe1627383850c9e 0x2034148808513c1 0x16d436585e70ca2) (w 0xe1428c86a50b5e 0x64404386d9064e 0x102c053850f096e 0xccc1f840858826)) (q (w 0x1edc14288368667 0xcd40058111050b 0x126c199c333014a 0xd6c3f980850d22) (w 0x1a4c226840707b6 0x1a54004868b02e2 0x4ec006896e810b 0x8d402080b10cba))) (q (q (w 0x161c04381510d22 0x24941a486d90496 0xe6c1d7839f0d06 0x113420383db010a) (w 0x102c05381710d26 0x2434586950826 0x84c122893c810b 0xa2412d80e107de)) (q (w 0x1a2c0b880850d12 0xaec24340858012 0x4fc08a88130d76 0xc1c181830b11ca) (w 0x5c4234846d07ce 0x12ea003c005000e 0x21e1a683c5063e 0x17408a87f50251))))) (q (q (q (q (w 0x5c404388b900ca 0x8e4186408782fe 0x1b8436981db054e 0xc7c51184a30962) (w 0xa1408981150f16 0x21c234800707ce 0x143c2268387014a 0x268c2468695014e)) (q (w 0x101c004868b02e2 0x3400280850d26 0x21e14488e0800f 0x1a2400387f30665) (w 0x1a4c20389a3010e 0x1234004868b02e2 0x10e41498685010a 0xc741a240078526))) (q (q (w 0x1a2c4288006810b 0x10aa003c2930012 0x18e41fe8927064e 0x18743c985c109ba) (w 0xb242d181d50cba 0x36c2be81a51366 0x143c12c818d0322 0x622043c491096e)) (q (w 0x29605385710df2 0x4fc06dc39111d9 0x2c40b882db0313 0x1fc05789a483ab) (w 0x75436140af8572 0xf6c0438689014a 0x243458685089a 0x1a4400386930526)))) (q (q (q (w 0xdec2f2856c810f 0x15dc36140a58db2 0x24940aa865d0b6e 0x102c05384bf097a) (w 0x2943df41558826 0x75624a8231075e 0x92c18788d50121 0x8d611f817108d2)) (q (w 0xfa408a832306d5 0x8d415b88b908ca 0x5540ea868300ca 0x113420383db001a) (w 0x1a2c209840b02e2 0x8fe24a80530012 0x5e402485190099 0x8c41d781d502aa))) (q (q (w 0x14c209840b014e 0x1a447f404d892a 0xadc23282350496 0x1fcc50a804d0d06) (w 0xf6c1388295047e 0x1a4c342844d080e 0x243458171000e 0x24c4383404d8526)) (q (w 0x1e042b881770df2 0x55602980a70d86 0x8d62cc85e70915 0x1eca11fc4bf1425) (w 0x195c3c4859d0406 0x24c411f84ed042e 0x8d433785b50f1a 0x1aec11883af014a)))))) (q (q (q (q (q (w 0x102c053850f0d06 0x29624a80530826 0xae44d280170a29 0xcc403287ff1172) (w 0x101c1ed8005014a 0x38416d813f089a 0x1a2c1f7811502e2 0x2a052c6890012)) (q (w 0x44405288ff015e 0xb6c07083ef027e 0x5c40038693080e 0x1a2414980090d16) (w 0xa0a003c685009a 0x13600b812b060e 0x5e428c89c705dd 0x6ec2748979030e))) (q (q (w 0x19440e389310f66 0x15c42ba86f90b32 0xd2424a8053014e 0x21a052c4130816) (w 0xa4c21c8695000e 0xa4c004868b0c56 0x205c2028350800f 0x266c36940878a8a)) (q (w 0x21c41da8086815f 0x243458293080e 0xfbc14a4007800e 0x1a004c7d3022a) (w 0xb4a003c2930872 0x22ea043c7d1048a 0x1cc42f818780b2 0x1c1f9829280e7)))) (q (q (q (w 0x19402e8a0e800f 0x55c03d813f0fe6 0x5c514420384a2 0xfac09581290fe6) (w 0x80c1a8816100d6 0x262200bc25102ae 0x239402e81210226 0x9440ab8a150406)) (q (w 0xb6412d41218da6 0x1fc210bc6890512 0x225c38388d30d9a 0x25ec253841f084a) (w 0x1c45f863f0da2 0x268c28786930322 0x2da125c6910d26 0x1e6407540b78026))) (q (q (w 0x81400085a3008a 0x188415682b50af2 0xeac3a787330c5a 0x6f41b240018a1e) (w 0x148c24d817d071e 0xadc18981df0da6 0x40a3868304a2 0x92c23c88b7054e)) (q (w 0x1c291854702ae 0x6342868f0d26 0x1a4c1d580b70e9d 0xd8c04a4045800e) (w 0xd4403583f9002e 0xb941288203149a 0x1a0c22482e3143e 0xa9c0228143028e))))) (q (q (q (q (w 0x1a54342868f116e 0x11434240178002 0xd941b18120808b 0x8412883f90786) (w 0x19429c80950806 0x47c101800b0f86 0x9440208199149a 0x1a0c22482e3143e)) (q (w 0x5c0228143028e 0x1a3c34280010d2a 0x1c0c4254001842e 0x19740098a0a802f) (w 0x168c33b86af1032 0x5c15682b50b4e 0x4cc0ec40138a1e 0x1cc440883eb00ba))) (q (q (w 0x10634186d302ae 0x1043ac81c309ed 0xd4034880f09be 0xfe400981470d06) (w 0xc4c0ef82bd0da6 0xa9c0ab82530fa6 0x143c00b86910322 0x1a3c0008a190d2a)) (q (w 0x1dea022c0070d0a 0x2de34189dd075a 0x2c4006817b0de1 0x80c0b083eb1022) (w 0x1ada075c1570e62 0xce440c864713de 0x2dc15e80eb06a6 0x162c2d384e10026)))) (q (q (q (w 0xad42d185590c82 0x5c15686910322 0x286434a80070a1e 0x8427981c88027) (w 0x1e409181a9012a 0x45406f806500ba 0xd441f588111436 0x94c398820302c2)) (q (w 0xdb44c740df82ae 0x17419b8a270016 0x1ac1df81c300ae 0xc3406f834b0eb2) (w 0x7f202bc15704a6 0xefc2578a270382 0x1a440780410eb2 0x15c16f86d3006a))) (q (q (w 0xfe400981470d06 0x55c1388253008a 0x1a542878017054e 0x1a1434780011432) (w 0x24f400e4013800e 0x2c43bf8094803b 0x28541f6806500ba 0x8143fd40358e62)) (q (w 0x3b42b8856f0d62 0xfe401a83530672 0xab40ab825309c2 0x2dc2878017056a) (w 0x1a143478a190d2a 0x11da01ac001000e 0x84099831309e2 0x48c04680950046))))))) (q (q (q (q (q (q (w 0x4541f6806500ba 0x94c3988351142a 0x861cc849d02ae 0x225409481bf10b9) (w 0x285409a8131061a 0x1d64035809100ba 0x1a0c1fc8021077e 0x55c1298035028e)) (q (w 0x1a542878017054e 0x1c342868f1432 0x60008013093a 0x4e15682b50b45) (w 0x85c34280a70001 0x1a3c473868a8003 0x114a000c6850002 0x188c361876b1016))) (q (q (w 0x861d585710bc6 0xfb4189841b12e5 0xf243f680e105b6 0xadc1ea851b052a) (w 0x125401086eb0d62 0x1a0c0b683f90756 0x143c00380a70d36 0x445b82ad054e)) (q (w 0x1a542a3868f0d0a 0x1a22011c68b0d26 0xfb405880e1137e 0x1bac1ec8449063a) (w 0x400383f90042 0x8c34280a70d1e 0x12544d440218d26 0x5243ad80530c62)))) (q (q (q (w 0x43498021045e 0x8600386850d1e 0x19cc1ce85db043d 0x143c3a087330ea6) (w 0x1d9c28d40238562 0x140c1ce877702ee 0xf541ff84590a16 0x1be437586b10c5a)) (q (w 0x191c2b885790636 0x29c27088030c0a 0xc6c3b3403580a6 0x146c50180418792) (w 0x1ac431683d507b2 0x143c2b885790dd6 0xf64020851a808b 0x10637586b107aa))) (q (q (w 0x64089824d03b5 0x20ac23380630246 0xefc03584ab1456 0xd4200cc2570eb2) (w 0x1761dc80578886 0x1b4c034880f00ad 0x6402e8295061a 0xa9c02286c30162)) (q (w 0x95c34a88b7056a 0x50c0a386831432 0x400383f9006a 0x29c347802109c2) (w 0x1a14473868b0d0a 0x141c45740018d1e 0x4c18e83768033 0x1be4375820507b2))))) (q (q (q (q (w 0x29c00b85710ade 0x1cdc04240218a1e 0xc7404f4035863a 0x81438885a707b2) (w 0x11605385af0b6e 0x4407388fd03c9 0x1612008c259014e 0x3b42fe8151040a)) (q (w 0x163418e804b07b2 0x259c02280110166 0x207c2b14011814e 0x2c4059858d063a) (w 0x441d7804f01d2 0x259c022844d0872 0x5c15682b50042 0x1c000850f014e))) (q (q (w 0x1a4c34a82170d0a 0x4345862b0d16 0x5e31586948023 0x26cc1ea83cb0d55) (w 0x15bc37c86eb040a 0x8612c80a70ae2 0x26cc35c85bb0bf1 0x259c05980450e02)) (q (w 0xab412c80210d86 0x143c0538557056a 0x23b424189fc8043 0xaf420d8477093e) (w 0x1ddc51a882502ea 0xf2418c84a30fda 0xf64351851b0a16 0x1bac35886cb07aa)))) (q (q (q (w 0xab42b8856f0df2 0x143c0538557056a 0x1c34980210d12 0x4fc01d88a2808b) (w 0xb6c09f865b041a 0x75201dc3ef0226 0x12e25283c90fda 0x180c328870f0469)) (q (w 0xebc3ed804b07aa 0x252025c4950462 0x22e44af800b009a 0x1ffc198806900ea) (w 0xec189804b0d06 0x4fc088811501b6 0xf6c21c82db07de 0x1b0c0588171089a))) (q (q (w 0x14c0108689008a 0x155c15682a70d26 0x40038685014e 0x1a2c0088001002e) (w 0xa9c1a380ae8023 0x1a5200bc0a70aae 0x5c18940219432 0x5c40538557054e)) (q (w 0x94c0008545000e 0x5e342868b0022 0x442a282950fa5 0xee00b80010d16) (w 0x4fc1a88a0d01b5 0xb6c070800911ee 0xec00885450872 0x43458171002e)))))) (q (q (q (q (q (w 0x1a1400387628003 0x1ec446140018002 0x2624a84b7031a 0x1b7a008c21508a5) (w 0x114a00bc9d31376 0x201dc41b0f76 0x1dc43444045819e 0xd8c22083508097)) (q (w 0x13604680950722 0x4441f883910dfd 0x1b4c188404f819e 0x8e412287c300af) (w 0x40b485470ebe 0x1a2c00080e30de6 0x144118800880bb 0x1e43e189d68013))) (q (q (w 0x44c00486830cca 0xaf420d813f0276 0x1c344857d0022 0x5a425b83ab091e) (w 0x1a5402280010d16 0xea004c6930d1e 0xb6c13f81890306 0x123c00380090516)) (q (w 0x434581690756 0x1a54348805d008a 0x1a22004c6930d1e 0x1a5407183db0c6e) (w 0x7843a040118002 0x1c00880d50562 0x1a5434886930002 0x1142008c0090d1e)))) (q (q (q (w 0x106420f85ef081a 0x1c50184530436 0x15a434483ab0002 0x193437586570bb6) (w 0x1954314864f0e4e 0x24008848f127e 0x1a3c34986910d2a 0x26c52588ba8013)) (q (w 0x4240c381068023 0x411b868a8077 0x4bc0fb40458012 0x20b4026808d1176) (w 0x1a0c4138247071a 0xb9c02789770762 0x237c0678449057a 0x1a4c000800702a6))) (q (q (w 0x13634780450012 0x8bc46f82bd1111 0x216000849f0d26 0x13204fc83d1175) (w 0x1a3c0048045010a 0x21f41a3899a8013 0x1c44338851f054e 0x280a022c50f04a6)) (q (w 0x1a7a026c4c10dba 0x1a0c20d83ad0aba 0x14a44bb8061009e 0x143c02680450022) (w 0x11600386910002 0x1a0c20d83ad0d65 0x14a44bb8061009e 0x147c33686f50022))))) (q (q (q (q (w 0x11415e830d054e 0x143c026825302d2 0x11600386910002 0x97a039c0730001) (w 0x94c02286950a82 0x1a2c00080e30de6 0x4c0c78418808b 0x1042cc851f04ce)) (q (w 0x16f42e086eb0d62 0x642f040418926 0x206418d87df03d2 0xeb402884930a4a) (w 0x18944f786b48033 0x124c02883ad0032 0x12041a840198a1e 0x59c1c480858e62))) (q (q (w 0x190400c868304ae 0xaf416485a70ab2 0x1340c8804111a2 0x63412c850f1472) (w 0x1c080828b0d12 0x4067816909c2 0x1d4c20d88fe815f 0x1c4c18682a70572)) (q (w 0x64341814d04ae 0x169c2ac857f0c82 0x234415e82c90b3e 0x96451c81910082) (w 0x13427080e3031a 0x2ce34581690a1e 0x2bc05988530d11 0x1a2c3488007019e)))) (q (q (q (w 0x12a2057c001008a 0x106c398889906a6 0x190400c814d1072 0x167c2d385590afe) (w 0x10446882bd0592 0x143c51c8191009a 0x13840718007019e 0x1a4412c818d02d2)) (q (w 0x2bc0688689008a 0x1a2c010868b0002 0x21fc02789768033 0x1bd434f80110836) (w 0x199c33680d50d96 0x18dc3a0804d0d12 0xf6c0a982b10a1e 0x1a5400c80e3000e))) (q (q (w 0x28fa008c0010d22 0x188c196832711e2 0x52c45a87290c5a 0x124c02883ad045a) (w 0x6e402384188043 0xbd40da85650b46 0x114429582bd0582 0x1b2c37a87270986)) (q (w 0x199c33685db0b3a 0x1a2405080a90ce6 0x270c0118741009a 0x124c158850f0c6e) (w 0x38c00383db0022 0x1a4434a80190002 0x136c4888a088023 0xac431686230e2e)))))))))) (q (q (q (q (q (w 0x8e4e180a904b2 0x209c220882d011d 0x11244bf823d0126 0x26c43f86888083) (w 0x22d4311871d0046 0x25dc15880410d06 0x54c0678449009e 0x64071800707b6)) (q (w 0x2a020c0010022 0x1d5a022c3210e26 0x1a0c02281ab05d6 0x13c4e180210136) (w 0x1a4400380cf0892 0x104000801105e2 0x26c4e140118032 0x11244a38977020a))) (q (q (w 0x40038153019e 0x1a3c00880088033 0x38c37980728013 0x1452008c68b0002) (w 0xfcc000402180d6 0x91414740098012 0x2b408d804191fe 0x287c09d89770a52)) (q (w 0x40b4844905c6 0xcd40cf8828808f 0x38c3798046809b 0x11e000805d0d16) (w 0x135400f87c306d1 0x126c0bf848512a2 0x3cc07b80c907ce 0x440b4805d008e)))) (q (q (q (w 0x11e00480010d16 0x38c1ed86370095 0x11c34780090002 0x54c000404b8d2a) (w 0x16cc1b189c4809f 0x209c322838d0786 0x18ba02ec8bb048e 0x52c11983b11222)) (q (w 0x172039c2590562 0x2a4039868300c2 0x1f1c34481dd1386 0x1c4d5844905da) (w 0xbc42a6804f0096 0x1a4c000804d008e 0x406780090d1e 0x22ec0cf81cc808f))) (q (q (w 0x444331404b81fa 0x12c0b4810312ee 0x38c379868b04a6 0x4004849d0022) (w 0x1a52008c001019e 0x4407183db0c6e 0x400487710d12 0x8e01188b48097)) (q (w 0xcfc24b802904b9 0x16f42f1827d067a 0xc8c0c18319132a 0x7c41cd88c908ee) (w 0x278c322844103f2 0x56c15e80610126 0x8c34180d9104e 0x8f40ed89c30136))))) (q (q (w 0x12c224897f099a 0x38c00383db02a6 0x4424e84e108f2 0x11c3b886890d1e) (w 0x12a011c0010012 0x1a3c00880230032 0x4600080cf008e 0x1c1a00cc82f133d)) (q (w 0x1bac35887f10d46 0xc8c52487068047 0xc2ab83f1055a 0x107c01185bd0bc6) (w 0xf6c00c841b084a 0x143c51c8017092a 0x1984b2 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1761432),(1,1396163167646048277),(3,1761373),(4,1884375),(7,10920940888539839766533),(8,15034146856),(9,26575609902),(10,93089501944819464907407366),(11,4685981954810124296233),(12,4361089485184458929056008970362921),(14,66498447197159077107204240),(15,1613965),(16,8117504253867590819976),(21,812187197062890234389511913540),(24,534847527736942039470343110802),(25,72844901921771756960612505),(26,3837337142479447818245),(29,7969822190145161576488),(30,574474001590633503574113746984),(31,9408924972108479905833),(32,4503172834296748119029064523612200),(34,6789090952341408071825),(36,31434285135464527468593157),(43,9445602263833815384224),(44,84121834545192),(46,23295358739314979666343125503656834198311521009704),(47,7969862735735947305000),(48,84122371432488),(49,684622468900487209),(51,9408924968812025708762),(59,68010120926460533521055879),(64,8301967182757513920662),(66,7933027805381283487894),(67,77378373758837415247872040),(68,572004985794387992),(75,572008835897286711),(79,972878684850659473),(81,8892375573760450822184),(82,695756458291490401633115119641),(96,29688357625862),(97,26642391046),(104,972895729965523097),(105,67102393472019991643693188),(110,12282159236),(114,314473646385435442613838282814),(135,4649857835349088115986988077658870101271789584),(139,999903580948439182),(147,4169428082003351830596),(155,932349587209011350),(158,999903583431557262),(160,68010268680573601973452945),(170,2109593451563702696322542367612950),(175,9408920467961378431129),(177,1153045214430617745),(178,10805313600),(179,8892253978218906919048),(190,11611185192),(191,11074052136),(197,3210102794234831904775),(200,572024229798010927),(201,3800421137435417001991),(202,727939573106564261282660540422),(203,100617059360808),(205,100616522227752),(206,127005875298344),(208,1085495069048758447),(209,1040432681274491015),(210,169328482033705),(211,1035923583015108649),(213,105565532897321),(219,762604918144475972484307730473),(226,6789194543930004275240),(227,169327810912276),(229,8560118003803140194344),(231,8560118009300698333224),(236,7121222423157882814480),(244,3837337143582650826760),(247,8744801627218558124072),(249,779213455983067284),(250,106692389562944187873722423),(251,8191345245317726650516),(253,1067474069577007252),(259,13208337187766832455727),(260,1153027619761283225),(261,12819341489),(263,140202833617080),(264,8523265061247782141992),(265,8191183131675536392342),(268,131957436235919),(272,1783457341564592145),(275,6247261965320142336255855782150150),(276,1657386790648389673),(277,1000289706295338351192487231508),(282,1052320973001704484498896658440),(284,106114751782952),(285,8117490733720175542417),(287,4685981962509255917612),(288,1085488469428805780),(289,77077913330979721054462097),(290,106114751766568),(291,97318390079528),(292,132503030833192),(296,106114751537192),(297,132504104607784),(298,132503030603816),(304,93694038664121072536961028),(306,1148550411231920273),(313,15237433991081509568534),(320,1148544911525994536),(323,7600900832114706137232),(324,106115288719400),(326,101717107744808),(328,12101712692829194076185),(331,105565532651561),(332,945824577541333384205777215532),(334,1148550409083887656),(335,869292044929081486),(336,8117432178129396465804),(337,72241841050086835198623894),(338,12752224443),(340,6490650874821122007319212233965600),(341,1441221704109482016),(343,11807303351596491210772),(345,4237642540191978701531102728309130972298027030),(349,113260906021007),(359,4648867771589467684908),(360,500948815783316230797015625579472196304937),(362,127558851878951),(363,1148550411634352305),(366,1148550411634352311),(368,15237582618667923464254),(371,17114325164),(374,9408920464662172459161),(375,224851335888900),(377,572010484829044801),(380,38387896201692564689485856),(381,10920940901734180749329),(394,9445746381771073060904),(395,7121298999747664085137),(399,119860593467525),(407,124825649627337670323806215),(408,999917327058567313),(419,16175145000),(420,224306412503116),(423,25502113852),(426,9408924950117642715177),(427,123709890371727),(428,14021110830164813267021),(430,15385089013962707943468),(432,63173937978606307440132229),(439,8302034751047588905101),(440,8855504629451436851348),(447,1860056472676393039),(449,119997251061342620035891204),(453,1153061706366836926),(455,9372026980913873535142),(457,1153027620096893081),(458,1085473625686335641),(460,1085494518219399313),(464,12987016787981905879119),(467,270243467580612630),(468,1585329197751574560),(473,504454290992644112),(475,15237474527328594223145),(487,1540282755445891091),(488,229263744442433),(497,1540278906820091926),(505,15101255833),(511,186923352809492),(512,1540287703248216083),(513,636359517689497831742335156357),(514,1843419),(516,436900847009005628),(524,1788115975217463302),(534,4649011904371877331020),(535,4649007398023202455628),(536,4685909894469454577684),(537,1148550411634614491),(546,14094753694018206924847),(547,812120101163293704815928221714),(552,29964351977188519468811980879036730287874084511762),(554,193520556818464),(555,34155733495837676966060064),(563,684629066171596841),(569,27381252195),(573,13208440776058034995287),(574,1144040763551522910),(575,3800421122591674408982),(576,999919526551429270),(581,6653363282440613975428273344421896),(589,15638257704),(601,1148550409084174481),(609,1720444883556638767),(610,210015244501039),(612,140203907670241),(616,1153061708514443439),(621,229254348816429),(625,572019281593294873),(631,1783634367231934524),(640,765078380150118639083020804137),(646,77379554490089514397270161),(651,1148550411634524353),(665,77682892686567404177858695),(667,132506654990534),(679,213856219611140),(680,999903581619536019),(681,1783478785128718412),(682,999899734134145169),(683,6174507028),(685,222652312633348),(687,4685909894469454888982),(688,229254348898324),(691,11843318661460032880688),(693,292768064330842144),(694,13577312602189103489072),(699,3514649),(700,3547417),(701,3219739),(708,12581147859022191575048),(711,4648971354930451521558),(715,13023869716791220813832),(716,3481897),(718,3547433),(719,216057927548972),(720,257522660963008507887502041096),(721,217707194990636),(722,1540287703248683030),(723,222105241501740),(724,224854020571180),(726,1032535084184530457532156968980),(728,85221883109508),(732,3547445),(735,3137847),(738,3547447),(739,220458121805900),(742,945824576877196547209141133356),(743,4169383032811193442321),(746,2695489),(749,3547457),(750,8892344050210917417096),(755,3481929),(756,3514697),(757,222657145061452),(758,572019281996005463),(759,217709342736460),(760,124826092304153396034289690),(761,432393396674699289),(762,26643054691),(763,1878068121400131634),(765,63473212942080912227097048408796807212),(767,186923486994457),(768,4685909894469454970900),(772,227055460081734),(774,572013234279342150),(776,3514711),(778,4685896380920115945494),(779,14648255077280829849604),(780,1153045214162165905),(781,229256362385485),(783,140203907596481),(791,2398346973050896154656),(793,3383655),(795,4685909891169443569688),(798,1148538314254712982),(801,940871306226768711735472095269),(802,936843839980765224),(804,140203907473601),(805,15200626083974682779665),(808,3481969),(809,229252738285588),(812,1860053722890649650),(815,11806425149670160670752),(816,210015244632126),(821,1396163717401862163),(826,4686022485557973016598),(835,77380144655278989154451496),(843,1540287703718486098),(844,596755107802132681220376633479),(846,999903583431557270),(847,210015244501054),(848,188022797295638),(849,208930027216973),(850,169328817659929),(851,3383639),(852,3383607),(856,3416445),(857,549492487162036284),(858,4501491996077509541968),(862,15237582624166085582910),(863,4685896380920317272089),(864,15101321420),(865,153934379556886),(866,140202162569369),(867,186923151450132),(868,122060555886739),(869,3383679),(871,3121521),(872,38387564223371075929210960),(873,12953575596),(874,463921344992690196),(875,1148536116372578457),(877,101715093749800),(881,463918594066292761),(882,3210012724991398977556),(883,9408879910273145815080),(884,140200082071702),(885,3416405),(886,3579091739247664300052),(887,29319919527907518755242016),(890,3449173),(891,15237582622516415488022),(892,3416373),(893,972861642219069573),(894,3137857),(898,38387564200843730533793814),(899,3320765255823988736044),(900,8892267487368991350926),(901,369332557202251796),(902,45083332517893),(904,3514709),(906,187472907042852),(908,1837528577726980174),(909,1148550411634589889),(911,33854018585810625662386222),(912,38387453493357689707135012),(913,12282134675),(914,9445746381771072995502),(915,3449161),(917,38387896201690914952200230),(918,405371799984447506),(919,6789140484234083106855),(920,14967038156),(922,169328817659940),(924,53332152868889),(925,17114562779),(926,170428463505446),(927,28412966863738020437475350),(928,208915732856892),(929,9445818439364641030297),(930,29319919527907518889558048),(932,549498534341787668),(933,9445602257235134111805),(934,188022797295686),(936,186923151450137),(938,9445818464106941382829),(940,1085480223091335304),(942,12953575613),(943,140750441873584),(944,3121493),(945,6174547993),(946,140203236507823),(947,4132561614353581309996),(948,631421963849862080298644349073),(949,12101573072442370629657),(950,1153054009718054952),(951,124825649627337670324117559),(953,279807698175895011507852148768),(956,990895282383364229),(958,186930197839892),(963,186930197921874),(964,2361467000100808409132),(965,13826097307),(966,208915397484589),(967,7748194942241286616875219410231340),(968,1540284404982276118),(970,990898033511268492),(971,140203706269879),(973,1071984270166900942),(974,7674638263316085088398),(975,882795697186939013),(976,8707709976289488240680),(977,3579082717203525869585),(978,7969822190145161576469),(979,999903581149773966),(980,33854018585804027250196524),(981,1441214007528112169),(983,1013422079700615318),(986,124825649627337670324174870),(988,8892267488468502978696),(990,8302034716959037333646),(993,12953559214),(994,140754602959038),(996,7748194942240954539450896461865004),(997,999905232027787406),(998,767549120633582424443339448338),(999,4685981958660562739248),(1001,140753663172792),(1002,127004733988935),(1003,114852454373379904234700844),(1004,229255422681108),(1006,1477242804748230673),(1008,13208364209916567281702),(1010,38387564200843728251920392),(1011,111225861386506744732450857),(1012,9408924951217557602464),(1014,4685981962510329921594),(1015,4648867771589668995111),(1016,25502122043),(1019,1153061705292939440),(1020,103669226418631032005124134),(1022,1013422626436186257),(1023,1013423728363749521),(1024,4169256927621164466193),(1025,1261030437799796756),(1026,1148550411231936695),(1027,9408879932265995960510),(1028,15680200863405396246536),(1033,8302016714654887321640),(1035,9445818456959444689089),(1036,1824027674583752780),(1038,132504104681649),(1040,122103906128053346320613398),(1041,986394433883897996),(1042,210015244632158),(1043,9408839364680145313933),(1045,8892267488468502978700),(1046,6493974569610130808872),(1048,208915397443649),(1049,1585329197751713884),(1050,68625127698899583331962192166675734598),(1053,1540298698834763798),(1055,9408924951217289167001),(1056,67102504287609467165687953),(1057,186923151409177),(1058,1855540226450571272),(1060,1711537191379157037),(1062,9445746397715938082969),(1063,9445881505701604622486),(1064,17114603713),(1065,118210453504183),(1066,9445881510652964102334),(1067,1148550411231813822),(1068,68010194893606654997430422),(1069,77379554463060768196919446),(1072,1153061708313141438),(1073,224306882363473),(1074,77380144848956864352092305),(1075,15348159470078624301064),(1076,19647332235249081641074710),(1077,292768064330792982),(1078,4685977453959947149353),(1079,58337681405931762257895564),(1081,9445881507353825247377),(1082,9445746397715736666272),(1084,127008492937351),(1085,1153061707440685272),(1088,8892344033167883149352),(1089,11437553330685716389913),(1090,1013431974700933262),(1091,111225344864159681416273961),(1092,1044888444226486320),(1093,8892253978219376681096),(1094,140200014823574),(1095,9445746397716004733009),(1096,175926223028256),(1097,4685765761687045406742),(1099,38386715538020300621275180),(1101,27447697414),(1102,229254684508220),(1103,38386900045993434027507756),(1104,208915397312557),(1106,67707741933633084106915988),(1110,572017630178107414),(1112,8302025730651979939980),(1113,169329153204244),(1114,1585320401322909713),(1115,6510051353),(1116,123709689569425),(1117,10268876934),(1118,6789194547778429190184),(1120,8744770122914773704864),(1121,13577312605487772336169),(1122,405366852047486982),(1123,1396163717401862169),(1125,999903582626201745),(1126,69825498636343),(1127,31435871618512959398289416),(1129,1720444884228038718),(1131,4169455102501000265774),(1133,15386372553602887204914),(1134,1540282755446136851),(1137,9408758316381741719697),(1138,990895282853200005),(1139,6510092313),(1140,140754602959031),(1141,103064763508823717417771046),(1143,77380144799411771631329433),(1146,10921215642752396894216),(1147,1153054010859307213),(1148,1148531717184946326),(1149,4132561606655657492524),(1151,8191210147224979947652),(1152,17531453724441157293981700),(1153,11806425149670295044137),(1154,1842020078028251140),(1156,13577312605488242360365),(1157,77379554454027727868256349),(1159,122115602805093649527742529),(1160,19647369106213182938324996),(1161,1787976884513071108),(1162,1950094376940527657),(1163,14094852773211485651023),(1164,1932092070575652884),(1166,1148524020133732502),(1167,12101573072442370629649),(1168,65289115526649130328965268),(1169,1783487578738401321),(1170,26575872078),(1171,108202919607636518030991401),(1172,537322803057410051529591890056),(1173,1819489987813892140),(1174,1148538314254655638),(1175,8560118003801261121576),(1176,20670013460),(1177,4132561616001506328620),(1178,6491133663880066565158790462849030),(1179,1540278906819895303),(1180,77077876473537962840424601),(1181,2213771432177103437832),(1184,12819292332),(1186,13577880060690558361617),(1188,11364063645848260018196),(1189,534848132125961283850170695825),(1190,1085491218207924377),(1191,8191178623127905370262),(1192,72544109348923648565641349),(1193,77380661380305078199910573),(1194,10268893316),(1195,17114587340),(1196,47832917008409),(1197,4685981958660562739208),(1198,33854018585804027250221100),(1199,15101305038),(1200,8228094621575269179532),(1201,7231902889799566033029),(1202,140202833862860),(1204,27204041026120535947534340),(1205,79169199546393),(1208,1072075721353374564394832379910),(1210,65288783381669162695491644),(1211,84122438541352),(1212,418877650191630380),(1214,10268893333),(1215,1148539963320828054),(1216,67102393472019991912063016),(1217,10268893238),(1218,126035018159791323797184518),(1221,8191282222413217267862),(1222,1873567272162541630),(1224,38387564200843729392771080),(1225,13691822215),(1226,1878124203137564769),(1227,117661570228367),(1228,13208620918393929523287),(1230,1085487366695616552),(1231,193521630584926),(1233,15435964521),(1234,8117495237321145188500),(1235,101167352086678),(1239,8117414157133347389574),(1240,689131017068421252),(1242,132506252468433),(1243,9445818456959310561440),(1244,1153045214430625996),(1245,3023159),(1246,846764700809191564),(1248,8301732974134400450693),(1249,6174547988),(1254,8191286718313780134033),(1256,1540300897656692758),(1260,103367843549992908285730835),(1261,1950115267661455401),(1262,9663881225),(1263,2576121054959223988849867835457540),(1266,945824577467478845668244963372),(1267,1914091968603168785),(1269,8782498778084036313992251207467012),(1271,1639371844329447468),(1272,186923486994500),(1273,175926223028272),(1276,1540300898462031959),(1279,844313494356861719158444376119),(1281,1585336894333091919),(1285,193520556679200),(1286,132506655056079),(1288,274749816591147029),(1292,140203907539137),(1297,8707854109071898083461),(1298,936832844864520327),(1302,13577880060690088460329),(1307,38386900045989585736810540),(1308,549489735429890089),(1309,594277717488728213050944028805),(1314,6789122479188201242758),(1315,12101532540046194294852),(1318,80274080735272)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2295830,get4 s2295830 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2295830 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf2440c81f5133d 0x1bac35885f70d46 0x2062011c50f04b2 0x280c4cf802b0636) (w 0x11cc01185e30c46 0x167c2d385a90bbe 0x143c51c80190592 0x1c1ed8259002e)) (q (w 0x12541d5800908f2 0x214a00bc6950d26 0x1a3c00b86890516 0x406780010d16) (w 0x15b44dd8276802f 0x5e41e5842f1202 0x96413683d507fe 0x170448088088033))) (q (q (w 0x8e00180a90142 0xf2c4cf89010b2d 0x9b41ea801902f2 0x1bac37c84950046) (w 0x1ac43f8825909b6 0x247c3ea88c28033 0x166c2ce85e90cae 0x28b424540238462)) (q (w 0x12541d585e30c9a 0x643f882ce8053 0x6140bb80290d62 0x8c401181b90376) (w 0x1da434182bb00a2 0x4fc1a8868906a6 0x1b5c17182ed0902 0x1c1ed80cf0892)))) (q (q (q (w 0x1a4c24a868f0012 0x148c000868b02d2 0x8d200bc011002e 0x22d43b98627096a) (w 0x12541d580510296 0x17543d54019845e 0x4ec19182bd0686 0x112402181110d8a)) (q (w 0x6ac34a8103008a 0x38c1ed82710c6e 0x54c17884950756 0x1142011c001019e) (w 0x19b421285db0e4e 0x143c3a086b30ce6 0x8c34482ed0d2a 0xac44e1809b0142))) (q (q (w 0x6434184950756 0x2434786930002 0x5e0088017000e 0x1a040d9895d0cc1) (w 0x17042e284250b32 0x9b450880030e56 0x146c251847702ea 0x1ac44ca851f0fe2)) (q (w 0x143c12c8a390df2 0x1cf416a86608007 0x126400185bd0cf2 0x212001c4e108f2) (w 0x206435a4019819e 0x169c00c835311f6 0xc15e82cb0592 0xf6c02883ad141a))))) (q (q (q (q (w 0x5c270868f0012 0x96451c800102a6 0xe003850f0022 0x21e403488bb1045) (w 0xd4400c875d0da6 0x1f0c4de40238e62 0x3f4080882b008a 0x8c0b383bf00d6)) (q (w 0x33c0a9839904ae 0xe540d087c28053 0xc344402b8932 0x401486830056) (w 0x5c50c86950012 0x22ec3e189608053 0x1ac02a882b0122 0x8c1f68167077e))) (q (q (w 0x33c0a9839904ae 0x8c00186828047 0x1a5401480d10d12 0x400b80091432) (w 0x112401f85508007 0x21b40d58695008a 0x1384004847904e2 0x1a2c00080cf02a6)) (q (w 0x111c0d8833e8047 0x13fc19183190736 0x12b40f983f108ee 0xd442aa83fb022a) (w 0x2192014c21d0e62 0xa610e80290956 0x12d4198841b0a4d 0xefc27f84f5049e)))) (q (q (q (w 0x222415e80190956 0x143c501854b0052 0x28406781530a46 0x19e431185e3141a) (w 0x1a0c011868907a2 0x270c04d82b10f46 0x4003868f0d16 0x90a004c0090932)) (q (w 0x1a54224801985d6 0x1a0c01186890012 0xac44e187a30136 0x400380030d16) (w 0xfcc00b80110d1e 0x91402b40018002 0x2422001c75f02ae 0x1ac427740078ca2))) (q (q (w 0x463f782788013 0x5e0b880870629 0x1a4c00084e30d19 0xc52011c6850d2a) (w 0x2792014c0030eba 0x19fc2db8849047e 0xb2c16489190ce2 0x1a4c4ac80a70826)) (q (w 0x2ec12c86950a1e 0xae34280010d1a 0x12dc31989991069 0x135c01e40458652) (w 0x6741c7848703ae 0x454420403d8936 0xfdc12884691172 0x106c2f0829105b6)))))) (q (q (q (q (q (w 0x268c19485ed008a 0x101c346803d0d22 0x8c34786850002 0x59414486930d2a) (w 0x1a2c011802b0d12 0x55425f80a48047 0x102c20984950d86 0x23142e780488057)) (q (w 0xac05c80b5120a 0x102c1a480a70462 0x104c029849512b6 0x25e411180a48057) (w 0x1be449881c7047e 0x200a022c0a70ae2 0x160c015804502a2 0x29c209840b0b8e))) (q (q (w 0x1a3434a895b081e 0x14c0008693092a 0x2392011c6850046 0x253c0ed80dd0226) (w 0xa243e1830d048a 0x16fc330402b85b6 0x18643604045918e 0x200434786830a1a)) (q (w 0x101c05388e707ee 0x415882f10a92 0x8e34980230d0a 0x147c33686f50ea1) (w 0x8c34280010d1a 0x112023c6950a1e 0x10a444f8897097e 0x6ea022c2b5055a)))) (q (q (q (w 0xf41318053092a 0x7fc2fa86890cb2 0x198438385ef13fe 0x1fb42ce86cb06fe) (w 0x1d2430385fd094a 0xad405383c70d8e 0x1a343428047055a 0x143c34980230002)) (q (w 0xf6348868b0d2a 0xb342e4857b0219 0x1a7c262829b0176 0x1b2c2f889d1079e) (w 0x109c28786670d4e 0x11e000868d079a 0xb2c30588db0025 0x96405d867513a2))) (q (q (w 0x4e1e684270a1e 0x1b2c34f84c50f11 0x17f44214049884e 0x147c45080130092) (w 0x8c34280470fe2 0xf41e686950a1e 0x1f9a009c0010d1a 0xa241138269035a)) (q (w 0xaf4103868904fe 0x2c405d85090306 0x100423d87e111a6 0x1b2c19787b50ca2) (w 0x19bc2dc86a70c66 0x143c28f86730cce 0xca423c89a3096e 0x1a342f68429084e))))) (q (q (q (q (w 0xe94368403d8002 0x143c0c8804511ae 0x1161568429084e 0x1e2446b83a501c9) (w 0x234a023c50f0e0e 0x17f431986cb040e 0x11402380a70d8e 0x10a401e82ad056a)) (q (w 0x17b44d18329084e 0x1a2c34280010d1a 0x1a54011801308f2 0x8c3b140138d26) (w 0x1a3a009c0130d0a 0x1a2c207802390a2 0x2ec2c7403d8026 0x4c291868d0d12))) (q (q (w 0x1daa022c6850002 0x2144347899f07ba 0x179c31182810d86 0x181c30186eb0af2) (w 0x1a3402280a70d8e 0x434580130d26 0xf601e86910d0a 0xc6c20e842112d1)) (q (w 0x49c37680350daa 0xf1c24783ab081e 0x1a3401e80a70046 0x4c34986850002) (w 0x12c41b940238d16 0x239c011403580e2 0x7ac3ce403d8d0a 0x8cc4098682808b)))) (q (q (q (w 0xbf2023c693043a 0x1cec45c40498ace 0xfdc40084690d06 0x101c15880a70d26) (w 0x1d8c0ac8013087e 0x1a3c00080230d0a 0xed44dc4013807a 0x145c34a40238696)) (q (w 0x1514129874a807b 0x5942f988c70d4a 0x1ce42e185b70d1e 0x1a2c00986891232) (w 0x43468685014e 0x1a4416e86948097 0x4c20786d50862 0x43468685014e))) (q (q (w 0xf5448586a0809b 0x15c42b786eb0d4e 0x5942a286870d86 0x12c16d804d0d1e) (w 0x4c34680a7078e 0x12e34280010d16 0x1360ab87c30619 0x20740898137050d)) (q (w 0x13e0ab82db04ae 0x15e2a288171315 0x150434b841b0a71 0x18042fe86950d4e) (w 0x1a2c009840f0bfe 0xca41e38685014e 0x11c2038c0010d1a 0x216c4af8057136a))))))) (q (q (q (q (q (q (w 0x1c434781650a8a 0xb6c05880130d22 0x1a1402580bb0d12 0x41fb868b0d1a) (w 0xa641d185cc80e3 0x22dc37686cb056a 0x183421185fd064a 0xf1c053840f0bfe)) (q (w 0x1514027872480e7 0x1a540d080730d1e 0x1c423c85170932 0x2c405d868905b6) (w 0x1a14000868d0096 0x12e345801309c2 0x1a1402588e70d1d 0x96405d83a6809f))) (q (q (w 0x1a14000868d0d12 0x16a2038c04b0562 0x1ce17e871903c6 0x3b2042c2e90101) (w 0x1ca043c685014e 0x1d0428e82ab088a 0x15dc35886cb0bb2 0x10a404385710ade)) (q (w 0xac4000868d0a1e 0x3744a740738096 0xf04043c6450f72 0x1cc02189dd1102) (w 0x1a1403888050d2a 0x13c0ac841b0026 0x274424810e811f 0x1b9410086f90d62)))) (q (q (q (w 0xb1444988ad0b7a 0xac412c80bb1106 0x29c34240938a1e 0x79c22285a8813b) (w 0x1b2c2ec89310e32 0x15dc37c85610fb2 0x3a449d85710ade 0xfdc23440a58562)) (q (w 0x15543ce807b12be 0x27405280b1015f 0x109c21480930d12 0x106c00084e10d1a) (w 0x95402783c102b2 0x1a1404781450d06 0x21ca059c0130096 0x2d61e0853f07ee))) (q (q (w 0x10c3448881010d 0x1a5421380b30126 0x51434183c1016a 0x43468159011e) (w 0x12c00984e10d0a 0x11ba043c41b009e 0x1b8c436408f87ee 0x45451183508127)) (q (w 0x7ec092801b0167 0x17744af846700c6 0x93c3ce806900f6 0x2c42aa86990037) (w 0x24c344809d014a 0x1cc0a286830782 0x1384346842902b2 0x106c02780010026))))) (q (q (q (q (w 0x21c14b868500a6 0x1c2031c04b05e2 0x1c640280b512d6 0x1a1400080630d2a) (w 0x106c027804b0026 0x1764157893280c7 0x15dc37c85610fb2 0x29c15880ed0ae2)) (q (w 0x1ce17c82c70582 0x143c158801309c2 0x21e025868500c6 0x35c06e8a4d1101) (w 0x2760ac80ae8127 0x194c13781e70c85 0xac437c86b10fb2 0x245c38f8824814b))) (q (q (w 0x182c33c84450d2e 0x26c05240af8ba6 0x1d8c1e3840b015e 0x1ac0488131024a) (w 0x10f4360895f06a6 0xf0412a8093013a 0x1a2404381450d06 0x1384346850f0d7e)) (q (w 0xac434280010026 0x13c0ac80630096 0x1c621f8070810f 0x1a1400080870d2a) (w 0x21e027804b0026 0x1ce28782b100e5 0x71c1af84c50b59 0x1be42b087d90d96)))) (q (q (q (w 0x24615885710ade 0x269c1e081590035 0x3a200dc1590d32 0x6c05880a70122) (w 0x1a2403981450d06 0x4c270868d0d7e 0x18c02786850002 0x12c1788087052e)) (q (w 0x1a1400080708037 0x1a54027804b0026 0x10d42aa401b8036 0x1a244ce86450126) (w 0x12c000868d0d7e 0xf04029804300c6 0x13c342801b13ba 0x2594047404b8026))) (q (q (w 0x1a5429f816f1116 0x14c1e082550096 0x13c00d804313ba 0x4e00986850002) (w 0x1d7c00182390f85 0x113429185470007 0x25dc06285508037 0x25f4085404b8026)) (q (w 0x11341fa804b0212 0xb8c009815d0836 0x1b6c00d86950002 0x147a00dc68b0026) (w 0x188435886a71076 0x103c025c8330c46 0x1a34349801b009f 0x260c01d401b8002)))))) (q (q (q (q (q (w 0x20fc34a83f5119a 0x4c000868d02ba 0x1b6c00d8253089a 0x8a200dc68b0026) (w 0x1c82029c78d0d9e 0xc944ad87cf035e 0x10440298897097a 0x143c30a804b0812)) (q (w 0x18e24a83ab0846 0x2314277876113e1 0x155c0c580a10186 0x12c20e8421078e) (w 0xa2c3448259081e 0x434686930026 0x1a54031868880e3 0x1f0a031c0010d1a))) (q (q (w 0x18c039c3930412 0x1a4c22680130a8e 0xfd4207897480c7 0x4009815d00e2) (w 0xbc08b4087889a 0x226a047c0ef1176 0x1a2412c85570316 0xd240478107019a)) (q (w 0x103c1e381e90636 0x1084043804307ea 0x4346841b083a 0x1a4c24a83ab089a) (w 0xb8c009815d00e2 0x13c345801b00c6 0x13e34980010d1a 0x18e207855f0d29)))) (q (q (q (w 0x106c211871b0d29 0x14741ac81b680e3 0x21e33385af0c42 0x1c7c3d484111471) (w 0x1bdc3c883e506fa 0xb2c16480870d4e 0xf412c850f0c2a 0x11fc348807109c2)) (q (w 0x4c145868904b2 0x1a4201ec0010d1a 0x1a32043c47f0a2e 0x1f4a047c00100c6) (w 0x13c01e808f0a82 0xea00dc68b0036 0x4009815d07ea 0x2c400986db089a))) (q (q (w 0x291201ec01b0d16 0x1cb4304404f82d2 0x154c4cf84090c42 0x41402181e90636) (w 0x103c2ab809b0186 0xeac24a83f5078e 0x2f401e80b10d26 0xa2c344815d017e)) (q (w 0x1a34009868b0036 0x2112047c44d0002 0x1441948493076e 0x233434a4091875a) (w 0x4c14586890127 0x291a04ec0010d1a 0x1484320834913de 0x1ac42f4854f05de))))) (q (q (q (q (w 0x1cd431a863b02f2 0x124c2808927034a 0xf7429d8691096a 0x106c20e842100e2) (w 0x150427080bf017a 0x1c6000868d05c6 0x218a052c0010a2d 0x3c229851105de)) (q (w 0x164c31089490a3e 0x6341db85010cce 0x29434883290926 0x2f404e840f00e2) (w 0x4c1458689017e 0xf404780010d1a 0x13ba007c68b0036 0x1c4431186710742))) (q (q (w 0xf620789f1113a 0x103c1fa87a50aad 0x2c4345801302ba 0x4226800f0036) (w 0x4049868c801f 0x1c636988fe8037 0x4c14588cd0d11 0x434686950d16)) (q (w 0x4c2a38392811f 0x113400782a70d16 0xca049c01b0d12 0x6c344809302d2) (w 0xa9c3458013011e 0xa940ed4033801e 0xb8c1868239048a 0x3c0b48033054e)))) (q (q (q (w 0x23e00986db0d16 0x1c1c20c81850b11 0x8c40f4831b0aa6 0x107424a83ab00a2) (w 0x9641e3818b0842 0x1b243bc80d28127 0x4ec37d85b0813b 0x4b43e540a5827e)) (q (w 0x19420181230fee 0x29407880f512aa 0x103c1fa80930d06 0xad4156844d054e) (w 0x23c349800f02d2 0xb8c009828b0d12 0x1a3420d868b0066 0x4413940a78002))) (q (q (w 0x20cc31686210b8a 0xad40198523081e 0x43468693001e 0x1a2c145868904b2) (w 0x1f32008c0a70026 0x8c40dd81b9030a 0x6e2057c49500a2 0x244c480833b1246)) (q (w 0xf1c386874d07a6 0x18842ce86eb0d4e 0x103c419862d0c46 0xab40538011017a) (w 0x4346800f056a 0x964349808f092a 0x4c345828b0d12 0x1a0c20780928023)))))))) (q (q (q (q (q (q (q (w 0x3c34982b5055a 0x24e04780010d1a 0xdc04588bb10dd 0xc3418b87cb12fe) (w 0x24c01bc16905c6 0xa9c01980110836 0x22e009868b001e 0x24e34480cd1239)) (q (w 0x4c34580330116 0x1a9c46e80ae8117 0x18b431085c50b3a 0x3c1568683133e) (w 0x1a4c04780010d1a 0xfd404f408b8116 0xdc4ab806b10de 0x113400082e30116))) (q (q (w 0x1a2c0078033054e 0xcc04980110026 0x187a008c0130d16 0x24434840378836) (w 0x1fa425982d70d06 0xa743a18689006e 0xcc0b480110a82 0x1a2c00980010d1a)) (q (w 0x26c2007c00f054e 0x3044e1401180b6 0x18c179840f0656 0x1a54000868d0036) (w 0x6e00782b1001e 0x1ba2019c6f90029 0xaa201bc0cd051a 0xb0c2e886210752)))) (q (q (q (w 0x4fc05888690f6a 0x1a444d182190652 0x1a4c344815304b2 0x108420e841b0026) (w 0x3c15880010d1a 0x6c29d8807096a 0xbc4226854d0836 0x2f40194063801e)) (q (w 0x21ac0ee85d3005a 0xaf417388910ad6 0x96400d82b100c6 0x4346800f0d12) (w 0x182c49b80c2805b 0x1e7c18c8995007a 0x270c052895502fe 0xac40a983f5078e))) (q (q (w 0x4c226868d0d26 0x172019c00f0002 0x91c416808d0266 0x18401982e700d2) (w 0xb40a5844f0d06 0x6c178844d0836 0x4c007868902a6 0x16e405f8014805b)) (q (w 0x188c02584db0142 0x267c20789c30c5a 0x1a2412c802d0562 0x1a4c000868d001e) (w 0xb600d8013006e 0xaf4354891304c1 0x129425381790bde 0x107421080630ba2))))) (q (q (q (q (w 0x115c32f80490c5e 0x125411783ab0d1a 0x3c1588693005a 0xce34482590002) (w 0x42c01ec05b12a9 0x103c4e1809b114a 0x52c341804987ea 0x4c0d581530066)) (q (w 0xb4226800105e2 0x19441684033801e 0x141428985db09b6 0x1acc31686230c4e) (w 0x14e420d840f133e 0xac4019827105d6 0xeac01684950a9a 0x6c29182f10d26))) (q (q (w 0xf42016c44d001e 0xce016800f068e 0x282c061855308a9 0xcc3058623126e) (w 0x1a341e3840f1386 0x41a025c00f0002 0x26c341810b007a 0xfd420789c30f46)) (q (w 0xac40a9804b0356 0x422682f10026 0x65201ec00f0d12 0x9e413d85a50b22) (w 0x252c49b80b10ab6 0x26c05085bd0c16 0x103c4e180a90066 0xbc400983f5078e)))) (q (q (q (w 0x964000844d0d1a 0x52c34181430d12 0x122019c00f007a 0x52c34180330356) (w 0xbc4009803d0286 0xce2268001001e 0xcc00d80370025 0x7fc112835c806f)) (q (w 0x11543a286ef0c46 0x6201ec2b1081e 0x1e8c341803d0836 0x4c20782b1006e) (w 0xb4270800f0036 0x1c8c00840198066 0x289445d83f5020a 0x334471806b077e))) (q (q (w 0x50c0a5868305d6 0x4c01680330032 0x4007801b089a 0x662a18002801f) (w 0x1b4c18281190f41 0x6e08b81390eba 0x10436983051179 0xb601c807d0f86)) (q (w 0x123424d80e50d21 0x128c0ec81ef075e 0x45c00d82bd0da6 0x2b445d80f3005a) (w 0x60c38286908037 0xb60e781c50936 0x4ac03782450039 0xb412882390612)))))) (q (q (q (q (q (w 0x40c058895502fe 0x118c36489770036 0x5cc000868d08be 0x83c34a850f0052) (w 0x1a3c34580130db6 0x17c4aa401b801e 0x1a2c0b986db0076 0x76007868f0026)) (q (w 0x1a341e3801b0d25 0xa00dc01d0002 0x1a2c36d801b0a8a 0xe007868f0026) (w 0x25e42d1891307c5 0x6e1e382c3057e 0x6c39e872f13e5 0x1c442e983d7063a))) (q (q (w 0x7740be86a90d4e 0x213c2d785b70df2 0x3cc07f88b31386 0x5200ec3c70136) (w 0x1a9c37c866b126e 0x27cc2e885d30d52 0x14e200ac2b104b2 0x4540238015057a)) (q (w 0xf1c42781f703ba 0x22434a843f0d92 0xc000868d01c6 0x3c347816b0d12) (w 0x28449a40298026 0x18442e8826b126e 0x16f42e186a90df2 0xac41e3825904f2)))) (q (q (q (w 0x28ec1b38360805b 0x5fc01682bd0716 0x7401480b112aa 0x1b244bb816b08da) (w 0x38c0448695087e 0x4346800f0d1e 0x7600986890006 0x244c4b8867309dd)) (q (w 0xac412c802d017e 0x156c0ee88208053 0x64c0ed80b1008e 0x1a4409e813f110a) (w 0x218442a84d9072e 0x2840548029057a 0x257c20a855706ea 0x1a4c12c801d080e))) (q (q (w 0x1a5421f83c702d6 0x1a3c00980e30112 0x434682b1001e 0x27ca00ec6890006) (w 0x1be434185d30466 0x22ec07f88b30a66 0x1a3c23280130136 0x2040594033801e)) (q (w 0xb9c0ed801f11fe 0x11c00a81dd1162 0xcc1b881f7022a 0x1a4c01680b112fe) (w 0x11941e3816b05e2 0x10fc00e84630d92 0x4c07180890d2a 0x4346800f0d1e))))) (q (q (q (q (w 0xd200ac6890006 0x16dc1a887110efa 0x22cc47f892d00fe 0x2b445d80f3022e) (w 0xf1c009816b0136 0x1a3c21f80010d1a 0x1c543c34033801e 0x774488802512f2)) (q (w 0x76c006817f00da 0xdd403f80810016 0xafc16182bd0562 0x288c01a88fe806f) (w 0x168c061870a807b 0xa8400581dd004e 0xf418c801f063e 0x24b409f803706a2))) (q (q (w 0x1b244bb83c712fe 0xdc415f82c3087e 0x119400a82bd0066 0x1a3407180890d2a) (w 0x118c009816b0d12 0x4007868f003a 0x185a00fc00305e2 0x102c49286a7085a)) (q (w 0x22cc4e185af0826 0x30c004860a806f 0xf1c12c81930b4a 0x1a44269853c8013) (w 0x1a4c1ba80370012 0x38c0448695087e 0xac4007868f0026 0x1a2400180010d1a)))) (q (q (q (w 0x16bc35383e28083 0xde1e388b3006e 0x126c4a88405063d 0x1c2d1404782fe) (w 0x30c307839f0972 0x268c0c985a50012 0x10401b80470d22 0x7c0588955001a)) (q (w 0xaf416182bf0066 0xf1c3498259002a 0x118c364897708ca 0x22434a843f003a) (w 0xac4007868f01c6 0x1a2400180010d1a 0x129c49540078026 0xe0411984eb13e6))) (q (q (w 0x160411583df029e 0x244c2ad88c50e5a 0xf5c18e8037017a 0x1a9c32887110ba6) (w 0x16d42db86f90816 0x22cc4e180270b5e 0x964007809b1176 0x38c04482b1078e)) (q (w 0x26000868d0026 0x10451d836f06c1 0xb4006817f057a 0x2408280b112aa) (w 0x1b2423489770736 0x1a5421f816b0d26 0x1a3c00980e30112 0xc003868d001e))))))) (q (q (q (q (q (q (w 0x412006c6890002 0x2c402040159302 0x2a401482bd002a 0x155c1ba809b0142) (w 0x1c006840712be 0xac40448695087e 0x1a4c34480e30d1a 0x1a3c0b580010006)) (q (w 0x11da003c013001e 0x5f425681a91326 0x7da006c3470146 0x340ed4015822a) (w 0x1344264815312fe 0x1a5429f843f11ee 0x1c00980e30112 0x1a24001800f0d1e))) (q (q (w 0x24ba006c0010d1a 0x32c07c81a9068e 0x1344264800d12aa 0x22434a853f087e) (w 0x3c347801301c6 0x1a2400180010d1a 0x1db40ed400d800e 0x3dc364897f08c2)) (q (w 0x13440a9800d12ee 0x22434a853f087e 0x1a24001801301c6 0x1a34003800f0d1e) (w 0x23bc4af400d8002 0x14fc21f800d10f6 0x38c34680890d2a 0x4007868f0026)))) (q (q (q (w 0xe00386890006 0xac00b84630075 0x1a440cb85ed0836 0x64108827f0d2a) (w 0x1a3c0b982db019a 0x4c001828d001e 0x1e000868d0d26 0x1a0c25b86bd0c95)) (q (w 0x123424d82470d22 0x25040be81cb038a 0x22ec0cd827f057a 0x4346828d0206) (w 0x334007868f02d6 0x1c8a006c0030026 0xec006897701fa 0x5ac001828d019a))) (q (q (w 0x1a54009800f0d1e 0x334373815e801b 0x1c345800d051a 0x4c001800f0d1e) (w 0x92445e40078d26 0x22ec0cd827f1282 0x1c14681530206 0xc06680130006)) (q (w 0x22ec04c40078026 0x25dc06380590222 0xe0098003000e 0x14c44b89851319) (w 0x125402883af12b6 0x102c2f683c70a1e 0x1d414f4007812e 0xd4c003868300ee))))) (q (q (q (q (w 0x5cc20d86c1086a 0xf1c0c586930026 0x3c347868904b2 0x3600180010d1a) (w 0x26140fe859511e9 0x21d44ad87e50616 0x46402882311182 0x4ec03f868306a2)) (q (w 0x125408b81410902 0x9641e3818b0a1e 0x3403882b901fe 0xc05680fb1176) (w 0x434686890d26 0x3c347801302e6 0x47403f8138802f 0xc0c235895f0033))) (q (q (w 0x22ec07f800d002e 0x1a3c009817301f6 0x2614433400d801e 0x944ad87e502ea) (w 0x1a0c03780510462 0x20403c831f0f16 0x4ec09f811303b6 0x5cc24a80710902)) (q (w 0xf1c0c5850f0026 0x1a24000868d04b2 0xc349800f0d1e 0x1c0108682802f) (w 0x1b0422e845b06a6 0x9641e3818b0836 0x1a34007868f0d12 0x180a003c0030002)))) (q (q (q (w 0x27341e9868313ce 0x1e5418c831f080e 0x2c0c0806d12c6 0x4ec00b81110572) (w 0x434683c70902 0x5cc08280070006 0x1a4c007868f0026 0xd0c1ee869e802f)) (q (w 0x16f42f1867904c2 0xebc4ad87e5130a 0x143c24a80510462 0x9641e3870d0316) (w 0x744948682803b 0xbfc369830103ba 0x5cc0828017057a 0xc007868f0026))) (q (q (w 0x434686890d26 0x27640574017801a 0x182c32682c909da 0x261400e85bd0b2a) (w 0x8c41d787e500a6 0x9641e3818b0a1e 0x1b2200ec49512b6 0x1ff436087bd06ae)) (q (w 0x7434180110222 0x3c34780130086 0x1a3434486930006 0x257c4d2401f8002) (w 0x76028801c8043 0xae4010807f03b2 0x5c003800500e2 0x5cc006801f020a)))))) (q (q (q (q (q (w 0xc007868f0026 0x434686890d26 0x1c403a81d8800b 0x40c0278007015a) (w 0x1a0c00981730212 0x3c3478689003a 0x1e000868d0006 0x1c02a88bb003d)) (q (w 0x1a34002801d0d06 0x1a2400080030026 0x22434540058d26 0x38c3468695000a) (w 0x1600086890026 0xc00288510355 0x12003c00f0d1e 0x1c007868f041e))) (q (q (w 0xe7c4898924801b 0x26c00489c3006e 0x3c00183c70e1a 0x4346868904b2) (w 0x5e19485a08013 0xaf444389150cad 0x10fc29a87c5096a 0x1a2c0028683075e)) (q (w 0x3c3478495001a 0x7e00186930d12 0x13bc20c81a50035 0x180c30785b51206) (w 0xa8c11a85d70cde 0x1c340c5849506ea 0xac41178259078e 0xbc3b280828037)))) (q (q (q (w 0x1eac11a85d68043 0x8409f82bd0a62 0x5c348801f0036 0x8bc24a8683075e) (w 0x240818043087e 0x14291800d0d16 0x1a24001816b0d26 0x3c34780010d1a)) (q (w 0x4e200dc013000e 0x4408886c906ae 0x10fc00481030036 0x5ac003800d0d16) (w 0x1a3c00980050a46 0x1f0a002c693001e 0x48c360875d1196 0x16c03289c10ffa))) (q (q (w 0x255400e8683015a 0x1a2400080030d1a 0x3c347801302e6 0x1c4288694800f) (w 0x3c34780050d26 0x1a340448694800f 0x4344801301c6 0xaca004c0070d16)) (q (w 0x27ac30986570ce6 0x156c41081d303a2 0xac40c580370142 0x2429183c70e1a) (w 0x2c4003868b045e 0x1a343498495000a 0x964000800f0006 0x541a840058d12))))) (q (q (q (q (w 0xa9c1c140078d82 0xaf416483130b46 0x17142dc8279034a 0x1cfc1f081850c26) (w 0x1a02004c3c704b2 0x1264297869113b6 0x12ac27d84ff096a 0x3c34783bb0006)) (q (w 0x106c28782c9001b 0x2243458545102e 0x4346801301c6 0x164a00ac00f0d1e) (w 0x12640dc86910ede 0x13fc13a84b5091a 0x1a34255800d09f6 0x1a3c1dd80030002))) (q (q (w 0x143c00a8221001e 0x106c004891300a2 0x2243458545102e 0x62c009816b01c6) (w 0x434683c70e1a 0x964007868f0006 0x15140118241000e 0x4c07180890d16)) (q (w 0x3c34780010d1a 0x2074180869c8013 0x132c24c84fc801b 0xf4c4fc88c4802b) (w 0xca41e388eb0ff2 0xaf404087248037 0x63423f80bd0036 0x3400a86910926)))) (q (q (q (w 0x257c22d846106ea 0x5ac1e3818b080e 0xc2a287d30026 0x1a3412c800f0d1e) (w 0x1d64341400d8002 0x340118009000e 0x15143e9810101fe 0x224345800f0d1e)) (q (w 0x4346801301c6 0x257c36088ee8013 0x360b589b7082e 0x1f4c00680f90011) (w 0x1a54044868b0a8a 0x1a3c002801301c6 0x43468689001e 0xb8c32480568013))) (q (q (w 0x21c0024015887e 0x4346868904b2 0x5200dc0090006 0x5ac002801b0162) (w 0x24009800f0d1e 0x1a442498016802b 0x10cc1cd8051045a 0x994033846d0d06)) (q (w 0x22ea00bc43f0a7e 0x11fc1aa40198032 0x1a3434482590006 0x233c348401b8002) (w 0xaf43448003007e 0x7410e8952803b 0x123400c81030086 0x6ac4bf81db0eaa))))))))) (q (q (q (q (q (q (w 0x34230843f09a2 0x257c26788570a7e 0x5ac00a868b002e 0x1a3434480030026) (w 0x24007868f0002 0x2c400d400d800a 0x5c4af8857001a 0x5ac00480150d16)) (q (w 0x43468689000a 0x3c34780030026 0xe40f689ae800b 0x4fc3e1894f009a) (w 0x1cc13f845f0426 0x3340b5828b05b6 0x22ec07f81a28013 0x17aa006c6910026))) (q (q (w 0x19f448786a3069e 0xac42eb866f0c06 0x1a444a28234802b 0x125402883af1322) (w 0x221a00bc651045e 0x11f425b841b111e 0x6634a84950d22 0x11b409880450541)) (q (w 0xef43fe806b0476 0x6423c800d000e 0x194400b868302c6 0x152411787cf002a) (w 0x1406680090d16 0x1a4c34a816b092a 0x1a3c000868d0006 0x1ffa003c013001e)))) (q (q (q (w 0x176c3418903057a 0x1d0400a8673002e 0xdd4039868b0562 0x1c203895f08c6) (w 0x1a3c00186930d2a 0x334000868d001e 0xc2003c0050026 0xa2c49082db0156)) (q (w 0x22e42374009819a 0x1a0c30c86c1109a 0x8bc3e78015002e 0x1c004868b0a92) (w 0x1a3c009869502d6 0x1a4c24a8005001e 0x1e000868d0006 0x193c18c87270fb9))) (q (q (w 0x12d41a88887006a 0xebc232879711f2 0x10fc24a868311d2 0x252004c2eb0c7a) (w 0x44413809d03d6 0x214434580091172 0x10fc09d81110c7a 0x2606682eb02d6)) (q (w 0x244af846310a9 0xbac21f89390d26 0xaec446400982d6 0x23e406682eb027e) (w 0x1d944a78009014a 0x33421f82eb1272 0x3c347800702d6 0x1e0018013000a))))) (q (q (q (q (w 0x940f5847509f1 0x1b40c081010256 0x22ec0d3800b04fe 0xed43d3807f072e) (w 0x10f44a784ad0d92 0x1c0b580cd010a 0x4c002800f0d1e 0x1d9c41840098006)) (q (w 0x1a9c358861b13f2 0xaf417b85d10ba6 0x2144a781dd0012 0x5ac2708375087a) (w 0x1a34158850f045a 0x1c4a6868b0002 0x1a44066800f0d1e 0x1400986950006))) (q (q (w 0x1a9c06085a48013 0x178c2f080270ca6 0xc6418f83410016 0xd441dd84ab007a) (w 0xca40b582710902 0xac41e380030926 0x253434580010d1a 0x334007868f000e)) (q (w 0x2e00986c9000a 0x27e426185fb1061 0x1b2c17086b10c36 0x7742e885d30d4e) (w 0x143c15e894105ee 0x5dc3e440158562 0x1ac433f82fb069e 0x184c30586110b3a)))) (q (q (q (w 0x106c360869706a6 0x124c158850f078e 0x1a2c000868d0006 0x3c3478007129a) (w 0x216200bc013000a 0x1440b5800b0012 0x1a2c1168015019a 0x1c2708013129a)) (q (w 0x1a34007868f000a 0x1a4400180170002 0x277c0dc40098d2a 0x176c2ce81dd05ee) (w 0x19cc05080a9129e 0x257c3a089c3010a 0x33400b8009080e 0x5ac028822d0562))) (q (q (w 0x1a3c003894d0d16 0x1a540098005001e 0x2600186910926 0x44034824f0bb9) (w 0x2e06686c90aaa 0xcf429383790765 0x179c33f831907a6 0x183c30883730dd6)) (q (w 0x1a5c03584ab0c16 0xf1c005841b0d82 0x1434a850f09c2 0x434683290026) (w 0xf0400186910926 0x3c34780090d06 0x1c242aa4011800e 0x257c06686c100f6)))))) (q (q (q (q (w 0xf040088015882e 0x1c0b580090d06 0x4c002800f0d1e 0x7b4105812a8013) (w 0x12b400684f90f5e 0x11e40b584990a6e 0xd2c0028013019a 0x132c007868f076a)) (q (w 0xed42348009000e 0x1c24c81a1129e 0x3c347816b0012 0x360028013019a) (w 0x4617b86fd0cc1 0x4fc4cb82bb0911 0x1e6c25a8011057a 0x241588499001a))) (q (q (w 0x5ac34180cd045a 0x1c4a6868b0002 0x1a54007868f0006 0x1f5a006c0050026) (w 0xb1c16086790d62 0x12d40ee8011104a 0x12640d0879b03b6 0x138420d843d050e)) (q (w 0x8b4004850f0562 0x40b58683019a 0xc003894d0d16 0x4c34a800f0d1e) (w 0xb0451b4011800a 0x111417b878f07a6 0x176c36586f503ba 0x199c33683c7129e)))) (q (q (q (w 0x1d041ba80850ce6 0x44006840712be 0xc341822d019a 0x143c34682b109c2) (w 0x1a2c34a800102d6 0x3c3478007129a 0x2423c8013000a 0xa8409887088003)) (q (w 0x1ac51288bb0ffa 0x144a6800b0d82 0x41e0801302d6 0x54003800f0d1e) (w 0x1c0b580010782 0x4c002800f0d1e 0x1421f88048003 0x3c3478001000e))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h28 h44 h58 h59 h64 h78 h79 h100 h114 h122 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u114 Z2974 114) 121) 122)
  have u126 := (R u122 (R u121 (R u114 Z2977 114) 121) 122)
  have u106 := (R u122 (R u121 (R u114 Z2980 114) 121) 122)
  have u90 := (R u122 (R u121 (R u114 Z2981 114) 121) 122)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u26 := (R (R (R Z4047 u60 60) u90 90) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u36 := (R (R (R Z4111 u60 60) u100 100) u124 124)
  have u42 := (R (R (R Z4121 u60 60) u106 106) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have u62 := (R (R (R Z4165 u60 60) u124 124) u126 126)
  have good : Claims4 f s2295830 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1133 21),Z2299,Z3710⟩,⟨(R u79 Z346 79),(R (R Z1389 u89 89) u123 123),(R Z2619 u59 59),Z3886⟩,⟨Z611,Z1637,(R u57 Z2923 57),Z611⟩,⟨(R u114 Z928 114),(R u37 Z1972 37),Z3471,(R u114 Z928 114)⟩⟩,⟨⟨(R u65 Z69 65),Z1188,Z2387,Z3758⟩,⟨(R u42 (R u26 Z469 26) 42),(R u85 Z1481 85),(R (R Z2698 u100 100) u124 124),(R u42 (R u26 Z469 26) 42)⟩,⟨(R u78 Z707 78),(R (R (R Z1760 u97 97) u100 100) u106 106),(R (R u62 (R Z3184 u58 58) 62) u64 64),(R u78 Z707 78)⟩,⟨Z980,Z2019,Z3519,Z980⟩⟩,⟨⟨Z139,Z1217,Z2420,Z3810⟩,⟨(R Z533 u15 15),Z1557,Z2823,(R Z533 u15 15)⟩,⟨(R u79 Z776 79),(R (R u36 Z1842 36) u44 44),Z3299,(R u79 Z776 79)⟩,⟨Z1031,Z2057,Z3577,Z1031⟩⟩,⟨⟨Z184,(R u57 Z1251 57),Z2472,Z3861⟩,⟨(R u79 Z557 79),Z1588,Z2859,(R u79 Z557 79)⟩,⟨(R u79 Z811 79),(R u101 Z1932 101),Z3331,(R u79 Z811 79)⟩,⟨(R u21 Z1078 21),(R (R Z2193 u44 44) u59 59),Z3652,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1156 85),(R u62 Z2332 62),Z3716⟩,⟨Z370,Z1425,(R (R Z2644 u113 113) u123 123),(R (R Z4062 u60 60) u124 124)⟩,⟨Z616,Z1647,(R u57 Z2927 57),Z616⟩,⟨Z943,(R u101 Z1986 101),Z3488,Z943⟩⟩,⟨⟨(R u1 Z90 1),Z1195,Z2399,Z3762⟩,⟨(R u42 (R u26 Z479 26) 42),(R u26 Z1501 26),(R (R Z2776 u50 50) u53 53),(R u42 (R u26 Z479 26) 42)⟩,⟨(R u78 Z721 78),(R u36 Z1773 36),(R (R Z3233 u59 59) u64 64),(R u78 Z721 78)⟩,⟨(R Z988 u81 81),Z2025,Z3525,(R Z988 u81 81)⟩⟩,⟨⟨Z155,Z1221,(R u79 Z2427 79),Z3825⟩,⟨Z542,Z1566,Z2837,Z542⟩,⟨Z796,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z3312 u124 124) u126 126),Z796⟩,⟨Z1038,(R u57 (R u42 Z2070 42) 57),Z3608,Z1038⟩⟩,⟨⟨(R u78 Z287 78),(R (R (R u26 Z1310 26) u28 28) u58 58),Z2483,Z3874⟩,⟨(R (R Z589 u28 28) u44 44),(R u79 Z1596 79),(R Z2881 u64 64),(R (R Z589 u28 28) u44 44)⟩,⟨(R u78 Z815 78),(R u101 Z1936 101),Z3341,(R u78 Z815 78)⟩,⟨(R u21 Z1085 21),(R (R Z2217 u105 105) u123 123),Z3658,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1166 85),(R u62 Z2343 62),Z3722⟩,⟨Z403,(R (R Z1442 u90 90) u124 124),Z2654,(R (R Z4151 u60 60) u124 124)⟩,⟨(R u79 (R u78 Z645 78) 79),Z1655,(R u62 (R u57 Z3111 57) 62),(R u79 (R u78 Z645 78) 79)⟩,⟨Z954,(R u101 Z1997 101),Z3505,Z954⟩⟩,⟨⟨(R u65 Z116 65),Z1201,Z2409,Z3774⟩,⟨Z512,(R u62 (R u26 Z1513 26) 62),(R u114 Z2798 114),Z512⟩,⟨(R u79 Z765 79),(R Z1791 u33 33),Z3246,(R u79 Z765 79)⟩,⟨Z1008,Z2031,Z3564,Z1008⟩⟩,⟨⟨(R u36 Z160 36),Z1225,Z2444,Z3829⟩,⟨Z546,(R Z1579 u15 15),Z2841,Z546⟩,⟨(R (R Z801 u14 14) u15 15),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3318,(R (R Z801 u14 14) u15 15)⟩,⟨(R u21 Z1044 21),(R u42 Z2135 42),Z3614,(R u21 Z1044 21)⟩⟩,⟨⟨(R u78 Z293 78),Z1341,Z2487,Z3878⟩,⟨Z594,Z1606,Z2899,Z594⟩,⟨(R u78 Z819 78),(R u101 Z1941 101),Z3433,(R u78 Z819 78)⟩,⟨(R u85 Z1107 85),(R (R Z2222 u105 105) u123 123),Z3666,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1171 85),(R (R Z2376 u106 106) u126 126),Z3737⟩,⟨(R (R Z455 u89 89) u105 105),(R u21 Z1449 21),(R u114 Z2674 114),(R (R Z455 u89 89) u105 105)⟩,⟨(R u78 Z702 78),Z1712,(R u62 Z3178 62),(R u78 Z702 78)⟩,⟨Z969,Z2009,Z3512,Z969⟩⟩,⟨⟨(R u65 Z126 65),Z1213,(R u79 Z2415 79),Z3789⟩,⟨Z521,(R u78 Z1540 78),Z2812,Z521⟩,⟨(R u79 Z772 79),(R (R Z1814 u97 97) u100 100),(R (R Z3260 u123 123) u125 125),(R u79 Z772 79)⟩,⟨(R Z1014 u28 28),Z2047,Z3570,(R Z1014 u28 28)⟩⟩,⟨⟨Z175,(R u57 (R u26 Z1239 26) 57),(R (R Z2461 u44 44) u64 64),Z3833⟩,⟨(R u79 Z551 79),Z1584,Z2852,(R u79 Z551 79)⟩,⟨(R u79 (R u78 Z807 78) 79),(R u37 Z1908 37),Z3323,(R u79 (R u78 Z807 78) 79)⟩,⟨(R u85 Z1062 85),(R (R (R u42 Z2143 42) u44 44) u58 58),Z3618,(R u85 Z1062 85)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1364 u28 28) u59 59),Z2594,Z3882⟩,⟨Z601,(R (R Z1629 u28 28) u64 64),Z2908,Z601⟩,⟨(R u26 Z897 26),(R u37 Z1961 37),Z3439,(R u26 Z897 26)⟩,⟨(R u85 Z1111 85),(R (R (R Z2275 u100 100) u106 106) u124 124),Z3684,(R u85 Z1111 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1140 21),(R u101 Z2311 101),Z3712⟩,⟨(R Z349 u69 69),(R (R Z1390 u89 89) u123 123),Z2630,(R (R Z3915 u60 60) u124 124)⟩,⟨Z612,Z1639,(R u57 Z2924 57),Z612⟩,⟨Z936,(R u37 Z1974 37),Z3472,Z936⟩⟩,⟨⟨(R u65 Z70 65),Z1189,Z2388,Z3759⟩,⟨(R u26 Z473 26),(R u85 Z1487 85),Z2753,(R u26 Z473 26)⟩,⟨(R u78 Z718 78),Z1765,Z3211,(R u78 Z718 78)⟩,⟨Z982,(R u36 Z2022 36),Z3521,Z982⟩⟩,⟨⟨Z141,Z1218,(R u79 Z2421 79),Z3813⟩,⟨(R Z534 u15 15),Z1558,Z2824,(R Z534 u15 15)⟩,⟨Z777,(R (R u36 Z1843 36) u44 44),Z3300,Z777⟩,⟨Z1035,(R Z2058 u100 100),Z3578,Z1035⟩⟩,⟨⟨(R Z191 u100 100),(R u26 Z1293 26),Z2473,Z3866⟩,⟨Z565,(R u79 Z1589 79),Z2862,Z565⟩,⟨(R u79 Z812 79),(R u101 Z1933 101),Z3333,(R u79 Z812 79)⟩,⟨(R u21 Z1080 21),(R (R Z2194 u44 44) u59 59),Z3653,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1157 85),(R u62 (R u42 Z2335 42) 62),Z3718⟩,⟨Z382,Z1426,(R (R Z2646 u113 113) u123 123),(R (R Z4076 u60 60) u124 124)⟩,⟨Z617,Z1650,(R u57 Z2928 57),Z617⟩,⟨Z944,(R u101 Z1987 101),Z3491,Z944⟩⟩,⟨⟨(R u1 Z92 1),Z1197,(R Z2404 u15 15),Z3763⟩,⟨(R u78 Z486 78),(R u62 Z1504 62),(R u114 Z2791 114),(R u78 Z486 78)⟩,⟨(R u78 Z723 78),(R u36 Z1774 36),(R (R Z3234 u59 59) u64 64),(R u78 Z723 78)⟩,⟨Z989,(R u36 Z2028 36),Z3545,Z989⟩⟩,⟨⟨(R u36 Z156 36),Z1222,(R u79 Z2428 79),Z3826⟩,⟨(R u79 Z543 79),Z1571,Z2838,(R u79 Z543 79)⟩,⟨Z797,(R u101 Z1889 101),(R (R Z3313 u124 124) u126 126),Z797⟩,⟨Z1039,(R u57 (R u42 Z2074 42) 57),Z3610,Z1039⟩⟩,⟨⟨(R u78 Z288 78),(R (R (R u26 Z1311 26) u28 28) u58 58),Z2484,Z3875⟩,⟨(R (R Z590 u28 28) u44 44),(R u79 Z1598 79),(R Z2883 u64 64),(R (R Z590 u28 28) u44 44)⟩,⟨(R u78 Z816 78),(R u101 Z1938 101),Z3424,(R u78 Z816 78)⟩,⟨(R u85 Z1104 85),(R Z2218 u105 105),Z3661,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1167 85),(R u62 (R u42 Z2346 42) 62),Z3724⟩,⟨Z404,(R (R Z1443 u90 90) u124 124),(R u36 Z2657 36),(R (R Z4162 u60 60) u124 124)⟩,⟨(R u79 (R u78 Z647 78) 79),Z1656,(R u62 (R u57 Z3112 57) 62),(R u79 (R u78 Z647 78) 79)⟩,⟨Z956,(R u101 Z1998 101),Z3508,Z956⟩⟩,⟨⟨(R u65 Z117 65),Z1202,Z2411,Z3784⟩,⟨Z515,(R u62 Z1515 62),(R (R Z2803 u117 117) u126 126),Z515⟩,⟨(R u79 Z767 79),Z1808,Z3247,(R u79 Z767 79)⟩,⟨(R Z1010 u28 28),Z2035,Z3566,(R Z1010 u28 28)⟩⟩,⟨⟨(R u36 Z161 36),Z1226,(R (R Z2456 u44 44) u64 64),Z3830⟩,⟨Z547,Z1580,Z2849,Z547⟩,⟨(R u79 (R u78 Z804 78) 79),Z1905,Z3319,(R u79 (R u78 Z804 78) 79)⟩,⟨(R u21 Z1046 21),(R (R (R u42 Z2138 42) u44 44) u58 58),Z3615,(R u21 Z1046 21)⟩⟩,⟨⟨(R Z296 u69 69),Z1353,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3879⟩,⟨Z595,Z1609,Z2902,Z595⟩,⟨Z822,Z1957,Z3434,Z822⟩,⟨(R u85 Z1108 85),Z2256,Z3668,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1180,Z2382,Z3752⟩,⟨Z459,(R u21 Z1461 21),(R u114 Z2677 114),Z459⟩,⟨(R u78 Z703 78),(R u42 (R u36 Z1723 36) 42),(R (R u62 (R Z3179 u58 58) 62) u64 64),(R u78 Z703 78)⟩,⟨Z970,Z2011,Z3514,Z970⟩⟩,⟨⟨(R u65 Z127 65),Z1214,Z2416,Z3791⟩,⟨Z522,(R (R Z1548 u90 90) u126 126),Z2813,Z522⟩,⟨(R u79 Z773 79),(R u36 Z1822 36),(R Z3261 u125 125),(R u79 Z773 79)⟩,⟨(R Z1015 u28 28),Z2051,Z3572,(R Z1015 u28 28)⟩⟩,⟨⟨Z178,(R u57 (R u26 Z1242 26) 57),Z2462,Z3835⟩,⟨Z554,(R u79 Z1585 79),(R Z2855 u117 117),Z554⟩,⟨(R u79 Z808 79),(R u37 Z1910 37),Z3325,(R u79 Z808 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2170,Z3619,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z1365 u28 28) u59 59),(R Z2615 u59 59),Z3883⟩,⟨Z605,(R (R Z1631 u28 28) u64 64),Z2909,Z605⟩,⟨(R (R Z906 u17 17) u50 50),(R u37 Z1969 37),Z3443,(R (R Z906 u17 17) u50 50)⟩,⟨(R u85 Z1112 85),Z2276,Z3689,(R u85 Z1112 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1142 21),(R (R Z2325 u105 105) u125 125),Z3713⟩,⟨Z353,(R (R Z1391 u89 89) u123 123),(R (R Z2641 u113 113) u123 123),(R (R Z3937 u60 60) u124 124)⟩,⟨Z613,Z1641,(R u57 Z2925 57),Z613⟩,⟨Z941,Z1983,Z3473,Z941⟩⟩,⟨⟨Z87,Z1193,Z2390,Z3760⟩,⟨(R u42 Z474 42),(R (R Z1496 u89 89) u125 125),(R u62 Z2767 62),(R u42 Z474 42)⟩,⟨(R u78 Z719 78),(R u36 Z1770 36),Z3231,(R u78 Z719 78)⟩,⟨(R Z983 u81 81),(R u36 Z2023 36),Z3522,(R Z983 u81 81)⟩⟩,⟨⟨(R u36 Z150 36),Z1219,(R u79 Z2424 79),Z3820⟩,⟨(R u79 Z539 79),Z1560,(R Z2829 u53 53),(R u79 Z539 79)⟩,⟨Z794,(R (R u36 Z1844 36) u44 44),Z3310,Z794⟩,⟨Z1036,(R Z2060 u100 100),Z3579,Z1036⟩⟩,⟨⟨(R u78 Z284 78),(R u26 Z1294 26),Z2478,Z3868⟩,⟨Z570,(R u79 Z1591 79),Z2863,Z570⟩,⟨(R u79 Z813 79),(R u101 Z1934 101),Z3337,(R u79 Z813 79)⟩,⟨(R u21 Z1081 21),(R (R Z2195 u44 44) u59 59),Z3654,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1158 85),(R u42 Z2340 42),Z3719⟩,⟨Z400,Z1428,Z2647,(R (R Z4130 u60 60) u124 124)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1653,(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R (R Z639 u5 5) u14 14) u15 15)⟩,⟨Z945,(R u101 Z1988 101),Z3495,Z945⟩⟩,⟨⟨(R u1 Z102 1),Z1199,(R Z2406 u15 15),Z3764⟩,⟨(R u78 Z496 78),(R u62 (R u26 Z1507 26) 62),(R u114 Z2792 114),(R u78 Z496 78)⟩,⟨(R u79 Z761 79),(R u36 Z1775 36),(R (R Z3236 u59 59) u64 64),(R u79 Z761 79)⟩,⟨Z990,(R u36 Z2029 36),Z3546,Z990⟩⟩,⟨⟨Z158,Z1223,Z2435,Z3827⟩,⟨(R u79 Z544 79),(R Z1574 u15 15),Z2839,(R u79 Z544 79)⟩,⟨(R (R Z798 u14 14) u15 15),(R u101 Z1891 101),(R (R Z3316 u124 124) u126 126),(R (R Z798 u14 14) u15 15)⟩,⟨Z1040,(R u57 Z2076 57),Z3611,Z1040⟩⟩,⟨⟨(R u78 Z290 78),(R (R (R u26 Z1312 26) u28 28) u58 58),Z2485,Z3876⟩,⟨(R (R Z591 u28 28) u44 44),(R u79 Z1599 79),(R Z2884 u64 64),(R (R Z591 u28 28) u44 44)⟩,⟨(R u78 Z817 78),(R u101 Z1939 101),Z3427,(R u78 Z817 78)⟩,⟨(R u85 Z1105 85),(R (R Z2219 u105 105) u123 123),Z3663,(R u85 Z1105 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1168 85),(R u78 Z2359 78),Z3733⟩,⟨Z405,(R (R Z1444 u90 90) u124 124),(R u36 Z2666 36),(R (R Z4166 u60 60) u124 124)⟩,⟨(R u79 (R u78 Z648 78) 79),Z1657,(R u57 Z3117 57),(R u79 (R u78 Z648 78) 79)⟩,⟨(R Z959 u17 17),(R u101 Z1999 101),Z3509,(R Z959 u17 17)⟩⟩,⟨⟨(R u65 Z118 65),Z1203,(R u79 Z2412 79),Z3786⟩,⟨Z516,(R u62 (R u26 Z1518 26) 62),Z2806,Z516⟩,⟨(R u79 Z770 79),Z1811,(R (R Z3258 u123 123) u125 125),(R u79 Z770 79)⟩,⟨(R Z1011 u28 28),Z2045,Z3568,(R Z1011 u28 28)⟩⟩,⟨⟨Z172,Z1227,(R (R Z2458 u44 44) u64 64),Z3831⟩,⟨Z548,(R u79 Z1582 79),Z2850,Z548⟩,⟨(R u79 (R u78 Z805 78) 79),(R u37 Z1906 37),Z3321,(R u79 (R u78 Z805 78) 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R (R u42 Z2140 42) u44 44) u58 58),Z3616,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u79 Z331 79),Z1358,(R u122 (R u114 Z2581 114) 122),Z3880⟩,⟨Z599,Z1614,Z2906,Z599⟩,⟨Z883,Z1958,Z3436,Z883⟩,⟨(R u85 Z1109 85),(R (R (R Z2270 u100 100) u106 106) u124 124),Z3670,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1182,Z2383,Z3754⟩,⟨(R u26 Z462 26),Z1470,Z2680,(R u26 Z462 26)⟩,⟨(R u78 Z704 78),(R u42 (R u36 Z1727 36) 42),(R (R u62 (R Z3180 u58 58) 62) u64 64),(R u78 Z704 78)⟩,⟨Z971,(R u36 Z2016 36),Z3515,Z971⟩⟩,⟨⟨(R u65 Z129 65),Z1215,(R u79 Z2417 79),Z3792⟩,⟨Z528,Z1553,Z2814,Z528⟩,⟨(R u79 Z774 79),(R (R u36 Z1839 36) u44 44),(R (R Z3263 u123 123) u125 125),(R u79 Z774 79)⟩,⟨Z1023,Z2052,Z3574,Z1023⟩⟩,⟨⟨Z179,(R u57 (R u26 Z1245 26) 57),Z2466,Z3840⟩,⟨(R u79 Z555 79),Z1586,(R Z2856 u117 117),(R u79 Z555 79)⟩,⟨(R u79 Z809 79),(R u37 Z1911 37),Z3327,(R u79 Z809 79)⟩,⟨Z1076,Z2188,Z3620,Z1076⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z1366 u28 28) u59 59),(R Z2616 u59 59),Z3884⟩,⟨Z606,(R (R Z1632 u28 28) u64 64),Z2910,Z606⟩,⟨(R u114 Z922 114),(R u37 Z1970 37),Z3447,(R u114 Z922 114)⟩,⟨Z1128,(R u37 Z2278 37),Z3707,Z1128⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u21 Z1144 21),Z2329,Z3715⟩,⟨Z359,(R (R Z1393 u89 89) u123 123),(R (R Z2642 u113 113) u123 123),(R (R Z4031 u60 60) u124 124)⟩,⟨Z614,Z1645,(R u57 Z2926 57),Z614⟩,⟨Z942,(R u101 Z1985 101),Z3475,Z942⟩⟩,⟨⟨Z88,Z1194,Z2394,Z3761⟩,⟨(R u42 (R u26 Z475 26) 42),Z1500,(R u62 Z2768 62),(R u42 (R u26 Z475 26) 42)⟩,⟨(R u78 Z720 78),(R u36 Z1771 36),(R (R Z3232 u59 59) u64 64),(R u78 Z720 78)⟩,⟨(R Z985 u81 81),(R u36 Z2024 36),Z3524,(R Z985 u81 81)⟩⟩,⟨⟨(R u36 Z151 36),Z1220,(R u79 Z2426 79),Z3823⟩,⟨Z541,Z1562,(R Z2832 u53 53),Z541⟩,⟨Z795,(R u37 Z1879 37),(R (R Z3311 u124 124) u126 126),Z795⟩,⟨Z1037,(R u57 (R u42 Z2067 42) 57),Z3591,Z1037⟩⟩,⟨⟨Z285,(R u26 Z1305 26),Z2480,Z3873⟩,⟨(R (R Z588 u28 28) u44 44),(R u79 Z1595 79),(R Z2880 u64 64),(R (R Z588 u28 28) u44 44)⟩,⟨(R u78 Z814 78),(R u101 Z1935 101),Z3339,(R u78 Z814 78)⟩,⟨(R u21 Z1083 21),Z2205,Z3656,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1159 85),(R u62 (R u42 Z2341 42) 62),Z3721⟩,⟨Z401,Z1437,(R u36 Z2653 36),(R (R Z4138 u60 60) u124 124)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1654,(R u62 (R u57 Z3106 57) 62),(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨Z946,(R u101 Z1996 101),Z3500,Z946⟩⟩,⟨⟨(R u65 Z115 65),Z1200,(R Z2408 u15 15),Z3769⟩,⟨(R (R Z509 u90 90) u106 106),(R u26 Z1511 26),Z2795,(R (R Z509 u90 90) u106 106)⟩,⟨(R u79 Z764 79),Z1785,(R Z3237 u59 59),(R u79 Z764 79)⟩,⟨Z1001,(R u36 Z2030 36),Z3563,Z1001⟩⟩,⟨⟨(R u36 Z159 36),Z1224,Z2439,Z3828⟩,⟨(R u79 Z545 79),(R Z1577 u15 15),Z2840,(R u79 Z545 79)⟩,⟨(R (R Z799 u14 14) u15 15),(R u101 Z1895 101),Z3317,(R (R Z799 u14 14) u15 15)⟩,⟨Z1041,(R u57 Z2080 57),Z3613,Z1041⟩⟩,⟨⟨(R u78 Z291 78),(R (R (R u26 Z1314 26) u28 28) u58 58),Z2486,Z3877⟩,⟨Z593,Z1601,(R Z2885 u64 64),Z593⟩,⟨(R u78 Z818 78),(R u101 Z1940 101),Z3432,(R u78 Z818 78)⟩,⟨(R u85 Z1106 85),(R (R Z2220 u105 105) u123 123),Z3665,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1169 85),(R u78 Z2370 78),Z3735⟩,⟨(R u1 Z411 1),(R (R Z1446 u90 90) u124 124),(R (R Z2669 u50 50) u60 60),(R u1 Z411 1)⟩,⟨(R u78 Z698 78),Z1658,(R u57 Z3118 57),(R u78 Z698 78)⟩,⟨Z967,(R u101 Z2000 101),Z3510,Z967⟩⟩,⟨⟨(R u65 Z125 65),Z1205,Z2414,Z3787⟩,⟨Z520,(R u78 Z1529 78),Z2811,Z520⟩,⟨(R u79 Z771 79),(R (R Z1813 u97 97) u100 100),(R (R Z3259 u123 123) u125 125),(R u79 Z771 79)⟩,⟨(R Z1013 u28 28),Z2046,Z3569,(R Z1013 u28 28)⟩⟩,⟨⟨Z173,Z1228,(R (R Z2460 u44 44) u64 64),Z3832⟩,⟨(R u79 Z550 79),Z1583,Z2851,(R u79 Z550 79)⟩,⟨(R u79 (R u78 Z806 78) 79),(R u37 Z1907 37),Z3322,(R u79 (R u78 Z806 78) 79)⟩,⟨(R u85 Z1060 85),(R (R (R u42 Z2141 42) u44 44) u58 58),Z3617,(R u85 Z1060 85)⟩⟩,⟨⟨Z333,(R (R Z1363 u28 28) u59 59),(R u114 (R Z2590 u113 113) 114),Z3881⟩,⟨Z600,(R (R Z1628 u28 28) u64 64),Z2907,Z600⟩,⟨(R u26 Z894 26),(R u37 Z1960 37),Z3437,(R u26 Z894 26)⟩,⟨(R u85 Z1110 85),(R (R (R Z2273 u100 100) u106 106) u124 124),Z3680,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1187,Z2385,Z3756⟩,⟨(R u42 Z463 42),(R u85 Z1475 85),(R u114 Z2686 114),(R u42 Z463 42)⟩,⟨(R u78 Z705 78),(R u114 Z1757 114),(R (R u62 (R Z3181 u58 58) 62) u64 64),(R u78 Z705 78)⟩,⟨Z972,(R u36 Z2017 36),Z3517,Z972⟩⟩,⟨⟨(R u65 Z130 65),Z1216,(R u79 Z2418 79),Z3800⟩,⟨Z532,Z1554,Z2815,Z532⟩,⟨(R u79 Z775 79),(R (R u36 Z1840 36) u44 44),Z3298,(R u79 Z775 79)⟩,⟨Z1029,Z2053,Z3575,Z1029⟩⟩,⟨⟨Z181,(R u57 Z1248 57),Z2467,Z3854⟩,⟨(R u79 Z556 79),(R u79 Z1587 79),(R Z2858 u117 117),(R u79 Z556 79)⟩,⟨(R u79 Z810 79),(R u37 Z1913 37),Z3328,(R u79 Z810 79)⟩,⟨(R u21 Z1077 21),(R (R Z2191 u44 44) u59 59),Z3644,(R u21 Z1077 21)⟩⟩,⟨⟨(R u79 Z344 79),(R Z1388 u89 89),(R Z2618 u59 59),Z3885⟩,⟨Z607,Z1633,Z2911,Z607⟩,⟨(R u114 Z925 114),(R u37 Z1971 37),Z3470,(R u114 Z925 114)⟩,⟨(R u21 Z1131 21),(R u37 Z2287 37),Z3708,(R u21 Z1131 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
