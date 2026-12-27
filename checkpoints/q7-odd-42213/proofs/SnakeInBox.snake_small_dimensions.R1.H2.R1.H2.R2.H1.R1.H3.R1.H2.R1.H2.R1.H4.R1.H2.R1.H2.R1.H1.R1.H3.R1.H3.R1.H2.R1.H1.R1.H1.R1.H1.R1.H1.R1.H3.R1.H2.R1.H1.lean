import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2598599 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 141300197744801) (lf 9445881521099734106334) (lf 141838207991812)) (node (lf 117108525703317) (lf 5704933395) (lf 3490121) (lf 117108525703317)) (node (lf 106113677893777) (lf 121510733455517) (lf 85772107743256) (lf 106113677893777)) (node (lf 1387141674136010772) (lf 138554371571884) (lf 1387141674136010772) (lf 1387141674136010772))) (node (node (lf 2617434119) (lf 5839118407) (lf 3162371) (lf 2617434119)) (node (lf 1253401) (lf 990910679573102740) (lf 3490135) (lf 1253401)) (node (lf 319495) (lf 69825498701915) (lf 123157382692916) (lf 319495)) (node (lf 9224227824150620029082) (lf 1007715) (lf 9224227824150620029082) (lf 9224227824150620029082))) (node (node (lf 139273) (lf 1794255) (lf 3522841) (lf 139273)) (node (lf 119859250946194) (lf 123709622509721) (lf 3506535) (lf 119859250946194)) (node (lf 15906250925) (lf 140202699612375) (lf 139652339056726) (lf 15906250925)) (node (lf 106115557187765) (lf 2023639) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 29139004465171) (lf 14966972615) (lf 3506485) (lf 29139004465171)) (node (lf 6509830169) (lf 68725718605909) (lf 3506557) (lf 6509830169)) (node (lf 401453) (lf 1941701) (lf 401453) (lf 401453)) (node (lf 69823350956091) (lf 68726792364093) (lf 69823350956091) (lf 69823350956091)))) (node (node (node (lf 9798992004) (lf 141300197630113) (lf 9445881518900173848766) (lf 9798992004)) (node (lf 117110136348821) (lf 14295916691) (lf 3293515) (lf 117110136348821)) (node (lf 123705863905425) (lf 123709890928797) (lf 117657945423896) (lf 123705863905425)) (node (lf 846777897163571348) (lf 909359) (lf 846777897163571348) (lf 846777897163571348))) (node (node (lf 13355835527) (lf 118211393151111) (lf 3293443) (lf 13355835527)) (node (lf 1261025489527668744) (lf 1540278906820018198) (lf 3318163) (lf 1261025489527668744)) (node (lf 162730942431240) (lf 6510338135) (lf 1753174) (lf 162730942431240)) (node (lf 68723570860085) (lf 811059) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 112710479093893) (lf 7315628109) (lf 3309861) (lf 112710479093893)) (node (lf 103914654638235) (lf 14564368537) (lf 3408241) (lf 103914654638235)) (node (lf 4228259887) (lf 1843297) (lf 4228259887) (lf 4228259887)) (node (lf 106115557138605) (lf 2056315) (lf 106115557138605) (lf 106115557138605))) (node (node (lf 29138736029701) (lf 1712209) (lf 3375425) (lf 29138736029701)) (node (lf 18143888220177) (lf 68725987057741) (lf 3408255) (lf 18143888220177)) (node (lf 401425) (lf 7449665575) (lf 401425) (lf 401425)) (node (lf 8523341871) (lf 1711436585126035516) (lf 8523341871) (lf 8523341871)))) (node (node (node (lf 4630814725) (lf 9445602263833815416992) (lf 17249067233) (lf 4630814725)) (node (lf 1677910035) (lf 51132995510293) (lf 3424597) (lf 1677910035)) (node (lf 3557138469) (lf 139103053717709) (lf 98966515908636) (lf 3557138469)) (node (lf 106115288703129) (lf 17047609550) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 1122313) (lf 1477224662940811272) (lf 3449251) (lf 1122313)) (node (lf 7969822190145161576596) (lf 8191327264458147414166) (lf 3473761) (lf 7969822190145161576596)) (node (lf 1532077) (lf 69825364451415) (lf 116561118134336) (lf 1532077)) (node (lf 68723839311925) (lf 2023603) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 5570224147) (lf 14832738501) (lf 3506473) (lf 5570224147)) (node (lf 10551960982613844508686) (lf 14832853147) (lf 3539313) (lf 10551960982613844508686)) (node (lf 12819243183) (lf 12986944728738600452128) (lf 12819243183) (lf 12819243183)) (node (lf 139101174472861) (lf 8523833435) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 46731190509573) (lf 663569) (lf 3506497) (lf 46731190509573)) (node (lf 53328528777233) (lf 68725718556701) (lf 3539327) (lf 53328528777233)) (node (lf 97318457409680) (lf 196819963920422) (lf 97318457409680) (lf 97318457409680)) (node (lf 1581121) (lf 1153060609606779068) (lf 1581121) (lf 1581121)))) (node (node (node (lf 13221666949) (lf 1459212463857246212) (lf 17249050817) (lf 13221666949)) (node (lf 47830433718279) (lf 1531274456545656852) (lf 3359063) (lf 47830433718279)) (node (lf 12148121765) (lf 9298167940976811278492) (lf 123155772080156) (lf 12148121765)) (node (lf 105565532881048) (lf 202317522370608) (lf 105565532881048) (lf 105565532881048))) (node (node (lf 1677795333) (lf 745549) (lf 3375385) (lf 1677795333)) (node (lf 10404369013426366930962) (lf 123709622509781) (lf 3359079) (lf 10404369013426366930962)) (node (lf 7315234853) (lf 140202833862875) (lf 117661971955796) (lf 7315234853)) (node (lf 68723570810925) (lf 1859795) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 7748434236364146507923) (lf 7449862223) (lf 3309867) (lf 7748434236364146507923)) (node (lf 4362346525) (lf 1810525) (lf 3375485) (lf 4362346525)) (node (lf 4362477615) (lf 9445746397716005191888) (lf 4362477615) (lf 4362477615)) (node (lf 7084401006900703232156) (lf 16980598971) (lf 7084401006900703232156) (lf 7084401006900703232156))) (node (node (lf 99516339626131) (lf 114912791199888) (lf 3375433) (lf 99516339626131)) (node (lf 53330676293657) (lf 123709890978005) (lf 105562780467216) (lf 53330676293657)) (node (lf 12148170899) (lf 1639378441399271468) (lf 12148170899) (lf 12148170899)) (node (lf 11806208975238779502624) (lf 1720444884832075838) (lf 11806208975238779502624) (lf 11806208975238779502624))))) (node (node (node (node (lf 1106053) (lf 106115557171361) (lf 9445881521099734106302) (lf 1106053)) (node (lf 99516071190661) (lf 5839151123) (lf 3539273) (lf 99516071190661)) (node (lf 123705863938193) (lf 139103053766813) (lf 1245208) (lf 123705863938193)) (node (lf 103915996995749) (lf 1957999) (lf 103915996995749) (lf 103915996995749))) (node (node (lf 4764917767) (lf 647239) (lf 3187075) (lf 4764917767)) (node (lf 1261025489527685140) (lf 1761367) (lf 3539287) (lf 1261025489527685140)) (node (lf 1368198) (lf 6510338139) (lf 139650057355316) (lf 1368198)) (node (lf 1548349) (lf 1007699) (lf 1548349) (lf 1548349))) (node (node (lf 204809) (lf 14631420108) (lf 3326235) (lf 204809)) (node (lf 1286173) (lf 14564384921) (lf 3309933) (lf 1286173)) (node (lf 15906349229) (lf 140202699579599) (lf 138553498501216) (lf 15906349229)) (node (lf 139101174472891) (lf 17114783959) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 46732801122323) (lf 16040714439) (lf 3522869) (lf 46732801122323)) (node (lf 4362346513) (lf 53332555767885) (lf 3539325) (lf 4362346513)) (node (lf 4362477613) (lf 1941669) (lf 4362477613) (lf 4362477613)) (node (lf 4362592303) (lf 1711436586065690716) (lf 4362592303) (lf 4362592303)))) (node (node (node (lf 1409359877) (lf 9445602264933595545776) (lf 17249067261) (lf 1409359877)) (node (lf 117110136283269) (lf 14698602707) (lf 3342667) (lf 117110136283269)) (node (lf 123708011454617) (lf 139103322218701) (lf 123155503644696) (lf 123708011454617)) (node (lf 828761849185206420) (lf 8523735087) (lf 828761849185206420) (lf 828761849185206420))) (node (node (lf 11208417415) (lf 13826056326) (lf 3326211) (lf 11208417415)) (node (lf 101715631349911) (lf 1540282755446259734) (lf 3375457) (lf 101715631349911)) (node (lf 385069) (lf 69825498701903) (lf 1835104) (lf 385069)) (node (lf 68723570860061) (lf 679987) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 918820095555379332) (lf 14027432133) (lf 3408169) (lf 918820095555379332)) (node (lf 8117288054694580748428) (lf 15101272217) (lf 3457393) (lf 8117288054694580748428)) (node (lf 3288719375) (lf 1585320401457348688) (lf 3288719375) (lf 3288719375)) (node (lf 106115557138589) (lf 8523849851) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 46730922074117) (lf 6510223439) (lf 3408193) (lf 46730922074117)) (node (lf 35736342732825) (lf 53332555702301) (lf 3441023) (lf 35736342732825)) (node (lf 4362477585) (lf 196819964149830) (lf 4362477585) (lf 4362477585)) (node (lf 140200686117051) (lf 141304224522429) (lf 140200686117051) (lf 140200686117051)))) (node (node (node (lf 10000343173) (lf 1613893) (lf 17249067201) (lf 10000343173)) (node (lf 47830433718291) (lf 1531274456545771588) (lf 3473749) (lf 47830433718291)) (node (lf 3557072901) (lf 139103053717661) (lf 1277980) (lf 3557072901)) (node (lf 12953526453) (lf 16040706222) (lf 12953526453) (lf 12953526453))) (node (node (lf 1677795335) (lf 180324605132808) (lf 3514795) (lf 1677795335)) (node (lf 7969822186296669536392) (lf 9076798002144061571222) (lf 3490145) (lf 7969822186296669536392)) (node (lf 1532079) (lf 69825364418639) (lf 123158187999296) (lf 1532079)) (node (lf 68723839311917) (lf 2056419) (lf 68723839311917) (lf 68723839311917))) (node (node (lf 10134659219) (lf 15906611405) (lf 3522857) (lf 10134659219)) (node (lf 10551960982613844475918) (lf 16846151899) (lf 3252619) (lf 10551960982613844475918)) (node (lf 16040468655) (lf 1585320401457250336) (lf 16040468655) (lf 16040468655)) (node (lf 139100905971885) (lf 8523833403) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 46732801187861) (lf 6510223377) (lf 3522881) (lf 46732801187861)) (node (lf 53330676293661) (lf 105181121531399715726983196) (lf 83572547584016) (lf 53330676293661)) (node (lf 3959857203) (lf 1941613) (lf 3959857203) (lf 3959857203)) (node (lf 11806208975238779502624) (lf 1153060608667254972) (lf 11806208975238779502624) (lf 11806208975238779502624)))) (node (node (node (lf 13221798021) (lf 14295867589) (lf 141304224555201) (lf 13221798021)) (node (lf 118207768879251) (lf 990910679573217476) (lf 3408215) (lf 118207768879251)) (node (lf 12148056197) (lf 9298154428528259072156) (lf 138548935098396) (lf 12148056197)) (node (lf 4228358203) (lf 1657385143260282928) (lf 4228358203) (lf 4228358203))) (node (node (lf 1677795333) (lf 181425459019852) (lf 3408153) (lf 1677795333)) (node (lf 102265051635858) (lf 14564384981) (lf 3408231) (lf 102265051635858)) (node (lf 7315365933) (lf 123710025162959) (lf 123159530176596) (lf 7315365933)) (node (lf 68723570810909) (lf 1859763) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 1220629) (lf 14027448519) (lf 3326251) (lf 1220629)) (node (lf 6509830173) (lf 53332555817045) (lf 3391869) (lf 6509830173)) (node (lf 401455) (lf 9445746397716005191840) (lf 401455) (lf 401455)) (node (lf 9298023808194401632412) (lf 17114816731) (lf 9298023808194401632412) (lf 9298023808194401632412))) (node (node (lf 117110136283283) (lf 1728595) (lf 3408201) (lf 117110136283283)) (node (lf 88521223381137) (lf 139103322218715) (lf 116557896908816) (lf 88521223381137)) (node (lf 1482805) (lf 16980484301) (lf 1482805) (lf 1482805)) (node (lf 1441187619047604256) (lf 1720444884831944766) (lf 1441187619047604256) (lf 1441187619047604256))))) (node (node (node (node (lf 1204357) (lf 106115557105825) (lf 9445881521099733975230) (lf 1204357)) (node (lf 117110136316053) (lf 14430150867) (lf 3162443) (lf 117110136316053)) (node (lf 123708011454621) (lf 123709890928845) (lf 105563317338136) (lf 123708011454621)) (node (lf 103916265447573) (lf 1040495) (lf 103916265447573) (lf 103916265447573))) (node (node (lf 10134560903) (lf 712775) (lf 3227907) (lf 10134560903)) (node (lf 1261021641035644936) (lf 1540282755446358086) (lf 3178845) (lf 1261021641035644936)) (node (lf 1333091880531165192) (lf 53332690001999) (lf 1572928) (lf 1333091880531165192)) (node (lf 35738222026805) (lf 1007667) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 84122371432583) (lf 5436448837) (lf 3359007) (lf 84122371432583)) (node (lf 51129237069845) (lf 15101272277) (lf 3342701) (lf 51129237069845)) (node (lf 8707709976289488437388) (lf 1144037465621479630) (lf 139653010145376) (lf 8707709976289488437388)) (node (lf 139100906021045) (lf 2105529) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 29139004497941) (lf 13893165199) (lf 3178813) (lf 29139004497941)) (node (lf 6509830161) (lf 68725987057749) (lf 3359103) (lf 6509830161)) (node (lf 4362477585) (lf 1613989) (lf 4362477585) (lf 4362477585)) (node (lf 69823350956079) (lf 1711436586065690684) (lf 69823350956079) (lf 69823350956079)))) (node (node (node (lf 2483200005) (lf 9445602264933595545760) (lf 141304359002337) (lf 2483200005)) (node (lf 6641530511650192507012) (lf 14430134419) (lf 3375445) (lf 6641530511650192507012)) (node (lf 123708011454609) (lf 123709890863261) (lf 138548666662936) (lf 123708011454609)) (node (lf 846776247694688404) (lf 8523735119) (lf 846776247694688404) (lf 846776247694688404))) (node (node (lf 13355901063) (lf 5436399685) (lf 3350935) (lf 13355901063)) (node (lf 101715631349909) (lf 12617996332616565440534) (lf 3408225) (lf 101715631349909)) (node (lf 163831125229612) (lf 6510338127) (lf 2064508) (lf 163831125229612)) (node (lf 35738221977645) (lf 2056439) (lf 35738221977645) (lf 35738221977645))) (node (node (lf 1543675923) (lf 14832771277) (lf 3424553) (lf 1543675923)) (node (lf 8117414157133615890572) (lf 1008925627905638552) (lf 3482023) (lf 8117414157133615890572)) (node (lf 4228243495) (lf 12986944728738600452128) (lf 4228243495) (lf 4228243495)) (node (lf 139101174472885) (lf 8389615707) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 46732801155093) (lf 663631) (lf 3440961) (lf 46732801155093)) (node (lf 53328528777241) (lf 68725987057693) (lf 3473791) (lf 53328528777241)) (node (lf 106114751783057) (lf 196819964149798) (lf 106114751783057) (lf 106114751783057)) (node (lf 140200686117039) (lf 1153060609606910172) (lf 140200686117039) (lf 140200686117039)))) (node (node (node (lf 11074084997) (lf 5704884293) (lf 141304358772929) (lf 11074084997)) (node (lf 1677910023) (lf 1531274456545771540) (lf 3490133) (lf 1677910023)) (node (lf 1315079681447600132) (lf 139103053652125) (lf 105563585773596) (lf 1315079681447600132)) (node (lf 12416622745) (lf 7449976913) (lf 12416622745) (lf 12416622745))) (node (node (lf 1677795335) (lf 180325276237832) (lf 3547567) (lf 1677795335)) (node (lf 7969822190145161576584) (lf 9076770979996205891734) (lf 3514795) (lf 7969822190145161576584)) (node (lf 12483674284) (lf 8523604055) (lf 138551351017536) (lf 12483674284)) (node (lf 68723839311901) (lf 2056403) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 10403094675) (lf 1695823) (lf 3162411) (lf 10403094675)) (node (lf 1318945) (lf 14967070875) (lf 3449251) (lf 1318945)) (node (lf 16040583343) (lf 1585320401323032608) (lf 16040583343) (lf 16040583343)) (node (lf 139100905971869) (lf 17114833147) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 46732801122309) (lf 123709085573265) (lf 3547567) (lf 46732801122309)) (node (lf 35736342700049) (lf 105181121517887267174711324) (lf 85771570872336) (lf 35736342700049)) (node (lf 3557187603) (lf 8389501005) (lf 3557187603) (lf 3557187603)) (node (lf 1441187619047702576) (lf 2089087) (lf 1441187619047702576) (lf 1441187619047702576)))) (node (node (node (lf 1105927) (lf 14295801989) (lf 17248821441) (lf 1105927)) (node (lf 118207768879239) (lf 990910679573217428) (lf 3424599) (lf 118207768879239)) (node (lf 98967590576260) (lf 1826911) (lf 139648446742556) (lf 98967590576260)) (node (lf 12819341499) (lf 202317522141232) (lf 12819341499) (lf 12819341499))) (node (node (lf 1677860873) (lf 1695949) (lf 3424537) (lf 1677860873)) (node (lf 119857237680274) (lf 119311441764505) (lf 3424615) (lf 119857237680274)) (node (lf 11879686309) (lf 140202833862871) (lf 138552693194836) (lf 11879686309)) (node (lf 68723570745373) (lf 1728691) (lf 68723570745373) (lf 68723570745373))) (node (node (lf 29138736029715) (lf 14966989007) (lf 3391797) (lf 29138736029715)) (node (lf 2214797329) (lf 68725987057755) (lf 3416479) (lf 2214797329)) (node (lf 4362477615) (lf 9445746397715736690848) (lf 4362477615) (lf 4362477615)) (node (lf 1564735) (lf 17114816699) (lf 1564735) (lf 1564735))) (node (node (lf 86321931657349) (lf 5839167571) (lf 3424585) (lf 86321931657349)) (node (lf 106113677893785) (lf 123709890977949) (lf 117657408552976) (lf 106113677893785)) (node (lf 1387141674136125460) (lf 16980484269) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 1441187618913386528) (lf 1720444884026638398) (lf 1441187618913386528) (lf 1441187618913386528))))) (node (node (node (node (lf 1204359) (lf 141300197728417) (lf 9445881521099197104318) (lf 1204359)) (node (lf 99516339626117) (lf 14698586323) (lf 3244363) (lf 99516339626117)) (node (lf 106113677861009) (lf 139103322218709) (lf 116558433779736) (lf 106113677861009)) (node (lf 846777897163571364) (lf 909391) (lf 846777897163571364) (lf 846777897163571364))) (node (node (lf 13355786375) (lf 581639) (lf 3252619) (lf 13355786375)) (node (lf 1261025489527685128) (lf 1540282755446358038) (lf 3342685) (lf 1261025489527685128)) (node (lf 162730942447624) (lf 69825498701911) (lf 1736788) (lf 162730942447624)) (node (lf 68723839311931) (lf 811091) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 84122371432581) (lf 6241787981) (lf 3522847) (lf 84122371432581)) (node (lf 88521223397525) (lf 123709622493337) (lf 3375473) (lf 88521223397525)) (node (lf 1433647) (lf 1144036915530088654) (lf 139654889193596) (lf 1433647)) (node (lf 139100906021021) (lf 140753998905528) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 46731190542357) (lf 16040845519) (lf 3350935) (lf 46731190542357)) (node (lf 6510092321) (lf 53332555767837) (lf 3383707) (lf 6510092321)) (node (lf 532529) (lf 129757540286628) (lf 532529) (lf 532529)) (node (lf 8523358271) (lf 1711436586065559612) (lf 8523358271) (lf 8523358271)))) (node (node (node (lf 4630683653) (lf 9445602264933327044768) (lf 141304359002305) (lf 4630683653)) (node (lf 1237015) (lf 1744981) (lf 3391829) (lf 1237015)) (node (lf 1351717) (lf 139103322218653) (lf 139648178307096) (lf 1351717)) (node (lf 846777897163456660) (lf 8523735087) (lf 846777897163456660) (lf 846777897163456660))) (node (node (lf 13356032135) (lf 180325276237892) (lf 3416479) (lf 13356032135)) (node (lf 119307817394325) (lf 9076798002144061571270) (lf 3440993) (lf 119307817394325)) (node (lf 1433773) (lf 8523620447) (lf 2080894) (lf 1433773)) (node (lf 35738221977629) (lf 2023635) (lf 35738221977629) (lf 35738221977629))) (node (node (lf 1812127763) (lf 15906513101) (lf 3457321) (lf 1812127763)) (node (lf 10551960982613844508694) (lf 14967087323) (lf 3506545) (lf 10551960982613844508694)) (node (lf 7449600047) (lf 1585320401457348640) (lf 7449600047) (lf 7449600047)) (node (lf 139101174472877) (lf 8389615675) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 29139004465157) (lf 794705) (lf 3473729) (lf 29139004465157)) (node (lf 35736342732817) (lf 68725718556749) (lf 3506559) (lf 35736342732817)) (node (lf 106114751766673) (lf 196819158614054) (lf 106114751766673) (lf 106114751766673)) (node (lf 105565935583406) (lf 1153060609606910140) (lf 105565935583406) (lf 105565935583406)))) (node (node (node (lf 13221568645) (lf 5704818693) (lf 17249050849) (lf 13221568645)) (node (lf 5838675991) (lf 1531270608053633044) (lf 3539285) (lf 5838675991)) (node (lf 99517413499013) (lf 8265136760400524181660) (lf 116558702215196) (lf 99517413499013)) (node (lf 12953526425) (lf 202317522370640) (lf 12953526425) (lf 12953526425))) (node (node (lf 73735) (lf 180325276221448) (lf 3383707) (lf 73735)) (node (lf 7969822190145161560200) (lf 9076798002144061472918) (lf 3539297) (lf 7969822190145161560200)) (node (lf 7315267629) (lf 123710025195735) (lf 139650862661696) (lf 7315267629)) (node (lf 33538661785629) (lf 2056371) (lf 33538661785629) (lf 33538661785629))) (node (node (lf 10403111059) (lf 7449747535) (lf 3244331) (lf 10403111059)) (node (lf 2214830105) (lf 9224371956933029675162) (lf 3187075) (lf 2214830105)) (node (lf 8781505959783715618958) (lf 123709890961569) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 139100905906333) (lf 16980599003) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 99516071190675) (lf 123709085556881) (lf 3178821) (lf 99516071190675)) (node (lf 53328528744465) (lf 105181121531399715324264476) (lf 1179664) (lf 53328528744465)) (node (lf 12550840499) (lf 8389500973) (lf 12550840499) (lf 12550840499)) (node (lf 1441187619047702560) (lf 1720444884832075870) (lf 1441187619047702560) (lf 1441187619047702560)))) (node (node (node (lf 1543626759) (lf 1630279) (lf 1157564759124213952) (lf 1543626759)) (node (lf 117657878806662) (lf 972894631594852500) (lf 3473751) (lf 117657878806662)) (node (lf 385063) (lf 53332690034775) (lf 1474612) (lf 385063)) (node (lf 12685107355) (lf 202317387923504) (lf 12685107355) (lf 12685107355))) (node (node (lf 1677860873) (lf 1794253) (lf 3473689) (lf 1677860873)) (node (lf 119859250954395) (lf 15101272279) (lf 3457383) (lf 119859250954395)) (node (lf 12685025453) (lf 140202833862863) (lf 139652204838996) (lf 12685025453)) (node (lf 95507501207548606221221916) (lf 2089207) (lf 95507501207548606221221916) (lf 95507501207548606221221916))) (node (node (lf 46730922074131) (lf 16040730831) (lf 3424565) (lf 46730922074131)) (node (lf 4362346521) (lf 53332555816989) (lf 3441021) (lf 4362346521)) (node (lf 4362477613) (lf 9445746396616225063072) (lf 4362477613) (lf 4362477613)) (node (lf 4362592315) (lf 2072701) (lf 4362592315) (lf 4362592315))) (node (node (lf 99516339658901) (lf 6107603027) (lf 3457353) (lf 99516339658901)) (node (lf 123705863938201) (lf 139103053766869) (lf 123154966773776) (lf 123705863938201)) (node (lf 1387137825643986964) (lf 139104127393965) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 106115691389089) (lf 14093884496544365527102) (lf 106115691389089) (lf 106115691389089))))))
set_option maxRecDepth 65536 in
private def p2598599 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12ba2a4c2250549 0xfea2a5c43d09aa 0x9f4153454d8796 0x7ac0f681348a9f) (w 0x10dc24c82aa83d7 0xca421bc0a70872 0x154e036817c8aa3 0x15561e18343055d)) (q (w 0x11e42abc4e70931 0x156e26e84da8ab3 0xd3c1f1855d895a 0x15861c283f88abf) (w 0x158e1d783b50801 0x15606380550175 0x32c066819f0181 0x31e2ab84388183))) (q (q (w 0x32e1f683b50539 0xa52066c3d507d9 0xf0c159456584fa 0x15a627384e48acf) (w 0xcd41f383fb09b2 0xebc15b456b8796 0x1940be42b18562 0x33215bc3ab035e)) (q (w 0x105c29940cd8816 0x107429a456d8832 0xfc229ac56d0a86 0x12322b6c3d5081e) (w 0x11aa2b7c49909ce 0xf541f8457189ba 0x15d627384aa8ae7 0x15e61a9857789ca)))) (q (q (q (w 0x15ee25f84cd093d 0x12b42bec4dd091d 0x12662ba84988aff 0x1264152434d869a) (w 0x12ce25a84b28aeb 0x11722c0c35308e2 0x12cc1a845838ae2 0x1354248458589de)) (q (w 0x16261ea83ee8b0f 0x15ca2c5c4e708d1 0xec40c4458d881a 0x164627384c68b1f) (w 0x164e28f80850a4d 0x8ec22c84a90911 0xf041e34459825a 0x165e0bc81888b2b))) (q (q (w 0x116a2ccc1cd07e1 0xa7222dc12d085a 0x7541f8459b850a 0x16761ec813483ab) (w 0x4d22cfc1dd03f5 0x137422e45a1827a 0x162e2c584e48b47 0x12d424a45a583f6)) (q (w 0x16a6172850c8b4f 0x12e22d5c37307e5 0xf441fd44b989ce 0x16b61eb82d687a3) (w 0xf1a2d7c3ab052d 0x164427245b1877e 0x164618781d489cb 0x2da2d9c58b0ac1))))) (q (q (q (q (w 0x8422dac0fd00fe 0x222dbc0fd03a2 0x86c12145b9843a 0x16f617683e68b77) (w 0x147a078c0f106a1 0x170628185bf832a 0x112a2b8c57109b5 0x11b2225c45d09ba)) (q (w 0x222e1c44d09aa 0x135424e45c580a6 0x171e15284eb093b 0x11f22e4c1e703f5) (w 0x12be257847d89aa 0x17361a985cb846a 0x13ca2e7c3d50801 0x134c21245d18082))) (q (q (w 0x174e000845709a7 0x121a226c4d50899 0x134e11d800109a6 0x175621784db07cd) (w 0xd542ebc55d07cd 0x176e19382a48bb3 0x11ee24784dd08f5 0x4d2247c119030d)) (q (w 0xfea2eec1c703ae 0x10b421545df8aee 0x13bc259834a8857 0x128625a84a0885b) (w 0xa522cbc0790b2d 0x90a2f0c2e700e6 0xf2c1f345e386f6 0x15762ae83548bcb)))) (q (q (q (w 0xf8a2bac575069d 0xa54248843109be 0x5f42c181f68bcf 0x17a613783548b07) (w 0xd3a2f5c5d7069d 0xf7409a45ed8932 0x38404b855087bb 0x114425a84808aa3)) (q (w 0x110621a844088a3 0x137a2f7c0670a21 0xe8c14a45878b0e 0x10cc26f849507ce) (w 0x10ce22f84610862 0x109621384250001 0xeac21884910529 0x10cc1f3817d09be))) (q (q (w 0x28a213c06d0362 0x1b428f4431811e 0x114e21a845288bf 0x8d2230c1790011) (w 0x1256021849184de 0x4b2231c43508c5 0x46c23044df8ba6 0x12bc1aa44618312)) (q (w 0x10ce219817c8ba7 0x109c0d8806d074a 0x115e22b812c884f 0x8ea2f8c0430465) (w 0x70409a4487890e 0x17d62b883e88be7 0x12c4265c4cd0995 0x17e61aa839f0bef)))))) (q (q (q (q (q (w 0x10ea2fdc4af045d 0x134226ec45d09ba 0x10d6239839f086a 0x11fa2fec06d02fd) (w 0x17fe21f847f899a 0x2a22f7c06d0bdd 0x11ec14b46018bfe 0x180e23681fa852f)) (q (w 0x180602186010921 0x181607c80ed0a29 0x10ea303c3a507f5 0x108400046098afa) (w 0x133422744218846 0x10642924423887e 0x10f626a843c889f 0x17b42ed460b88da))) (q (q (w 0xf5420145db864e 0x183617385128bdb 0x1502307c1e703ed 0xa2400446118652) (w 0x185600d80088c27 0x2a230bc60b014d 0xca41a9406980d2 0x5f41d283e68c33)) (q (w 0x10be217845d09b6 0x1176155849906a5 0x117226dc5ff014d 0xc4c14e445d84de) (w 0x6ec03984328bff 0x186e14282b28867 0xf961bb81b907c9 0x15d230ec4990695)))) (q (q (q (w 0x17ca30fc32901ce 0x13941cc45f38392 0x18861c5815b07ee 0xa7a311c0df014d) (w 0x3ac0fe4625850a 0xbc42194627836a 0xcd40f383fa8867 0x18ae2c383e68c53)) (q (w 0x6ec03982f10aca 0x49c21180a88c5b 0x10c093462f8086 0xdac1d083fe8c63) (w 0x18ce1d3836a87ff 0x5b42f946358552 0x144a31bc20f041a 0xbc42b2463980ce))) (q (q (w 0xfbc1b181868c77 0xf1c1d683b10c7b 0x8440b781ea8c7f 0xafc2ca4641841a) (w 0xedc09e81868b2b 0x8d209ec14107de 0x18ac14a418784e2 0xfda315c3cb05e2)) (q (w 0xbc414a4643870a 0xfdc272839c8c8b 0x191e16283c689cb 0x8340a9813f02e1) (w 0x11ec11b413f841e 0x192620e859482e3 0x192e1458337055d 0x120624084b50981))))) (q (q (q (q (w 0x116225ac31b06b1 0xaa2260c38d071e 0x9f411285650ade 0x2dc00a818a8adf) (w 0xe841b5464d8106 0x13961e584e48c9f 0xd6a25fc4cd097d 0xa7a266c33705fa)) (q (w 0x4c058465186ca 0xedc0c44653816a 0x186e15c861a8cab 0x4e0098015031d) (w 0x168200ac37306cd 0x6240c7817702a2 0x21414f45a18422 0x19661c284e48caf))) (q (q (w 0x100a32dc2850cad 0x93c1af465d82a6 0x10ae21580008cbf 0xff22b5c1e70ad5) (w 0xe140fc86618b16 0x159e19e856683f3 0x198e0028003013d 0x8ca0fcc16703f1)) (q (w 0xbc42b54297852e 0x11d4239456b836a 0x19960b484f288e7 0x12f2333c16909f5) (w 0xc1c14e44bd89aa 0x73c0e1813489ab 0x61e02081868387 0x111a334c16909f1)))) (q (q (q (w 0xf2c1fc444788ea 0x18a61e5862888eb 0x19ae29681b50a25 0x169631481e70b49) (w 0x832314c3b306cd 0x10222d0c1cd0b42 0x27a203c407075a 0xaf432d409f82f2)) (q (w 0x16d60c885b48813 0x209ec1d30279 0x115409640018852 0x74e242823a825b) (w 0x8ea214c4890475 0x139c222423b8916 0x4b626b812c888b 0x20e9c4d703a5))) (q (q (w 0x12a421440018952 0x110e23384428853 0xb641dc801507d1 0x90a00ac2a1053e) (w 0x6c428d43b9867e 0x5cc26f4455835e 0x5f4089846782ea 0xce41dc44858302)) (q (w 0x10140aa81ee8913 0x8da245c3d50b9e 0x182414c44a984de 0x174c11b44d78152) (w 0x15f42d7817c89cf 0x5042ce45af8b46 0xf1a0a0c3f307e2 0x137a2cec3c10576))))))) (q (q (q (q (q (q (w 0x101226fc11f0242 0x5b409a45d387aa 0xc841e8416f82de 0xe0c18e84008643) (w 0x18260b381fc87a3 0x2232dc44109a1 0x130c1bc466d803a 0x15dc1a744298852)) (q (w 0x19be1e185d28987 0x19c602f80910145 0xa72339c3410485 0xfc233ac3130112) (w 0x196c1cd467784a6 0xcc04a80a68737 0x196e17283548067 0x4b60968465037d))) (q (q (w 0x6fe0d583cf07cd 0x2a2232c02306dd 0x119233cc03900d6 0x10c11a40218042) (w 0x17c028829488cb 0x2a4211812880a3 0x19ee04782b08847 0x19f610f831d0561)) (q (w 0x7da11bc4af046d 0x172c1aa44af88e6 0x10f423681f68b97 0x182e30580a88cff) (w 0xfea330c66103f5 0x130c2a646818ad2 0x19c433c84248987 0xf2c2f540338066)))) (q (q (q (w 0xa1415d829c8bd7 0x19e620585888ce3 0x2a4341c54b06a5 0x1a1e172852c8d0b) (w 0x63a11bc2370695 0x17d40fe46898396 0x180a2fac1b306ee 0x1ec14f4603887a)) (q (w 0xd3c2bf829480f7 0x1a360aa83928d17 0x19e2337c66f0b9e 0x16cc0fd46778cee) (w 0x75428945b38796 0xfda33cc2d905ce 0x19822bbc34f0aee 0x1a46197868f83ce))) (q (q (w 0xd4a349c21f055d 0xd041574695865a 0x1a66131822a8d2f 0x1a6e1e082c3078d) (w 0x16c234ec417078d 0xc1c150469f8822 0x1a8e013822a8d43 0x16c2352c2cb0d3d)) (q (w 0x126415345b18826 0x17542744499869e 0x2da353c54d0796 0x10641e34047808e) (w 0xacc130822a8d53 0xf0414682b50d57 0x1abe1c283fc8d5b 0x1ac61ce85f706a9))))) (q (q (q (q (w 0x2d2359c1eb0419 0x2da022c045013a 0x63a35ac0b1004a 0x5c00d80b7040e) (w 0xfa62ae83e88037 0x18622aec36307dd 0xa1415a461981ce 0x1e603c80088d6f)) (q (w 0x16722efc5df069d 0x26421546b98832 0x15ec1b546bb8126 0x1af61df85d28af7) (w 0x166a247c1c9091d 0x12e431a46bf8572 0x11e411a46358aae 0x1b0618383f288f3))) (q (q (w 0xd6a03cc08700f1 0x6414e4087883a 0x3b41aa46c38536 0x6240bc86148d8b) (w 0x1240604615831e 0x306039817c8093 0x2f22bac3290ae9 0x7441f940bd81fa)) (q (w 0xf540e783ee8d8f 0x11cc0fe46c986fa 0x164620b85908d97 0xad2366c27506b9) (w 0x2c2130c2b304c2 0x1b3e0cb82cb0216 0x1b461e082bb0565 0x622369c1950311)))) (q (q (q (w 0x65c34d46d58326 0x1af620586bc8daf 0x1b6614e8251053d 0xb6157802d0565) (w 0xb2114c2290561 0x1b6e1e082850576 0x1a8236ec02b0569 0x1012065c0cb06c2)) (q (w 0xefc346c4010d1a 0xaf404085fe8d43 0xed401645ff850a 0x197c1f946df875a) (w 0x1b8606f81f68cbf 0x1dc0bc828d00b1 0x27411440598136 0xa3619b85ac8453))) (q (q (w 0xa6c2d6c3b507d9 0xb2127c24b049e 0x11f423646e38516 0x1b9e0b3839c8dcb) (w 0x19c2374c57907f9 0xca41a746eb8102 0x1bbe11582ae8ddb 0x166e04282bd0b35)) (q (w 0xa92365c1670d95 0x102c1e346f1866a 0x1bd6183829a8de7 0xd1237bc0850315) (w 0x6c40fb46f9847e 0xb941e5855e8df7 0xb941e585768abf 0x18c03a842a8aef)))))) (q (q (q (q (q (w 0xbec145828c80eb 0x50c0ce8134851b 0x5f20a1c3f107da 0xa2c34b446788ce) (w 0x10642d046978786 0xf2c0dd85bc8b43 0x19fe33f80a28b7b 0x154602182250aa1)) (q (w 0x195a37ec26f0b95 0x7da32bc6f706ca 0xef40c546f781b2 0x1bfe0ca869a8317) (w 0x1c061e5832707ed 0x1592381c2ed06a9 0x3a4054470585ca 0x12cc07086ec81d3))) (q (q (w 0x16ae0d185aa8ddb 0xd7a383c30f07e1 0x91c17a425d84ba 0x1c260cb86a885eb) (w 0x197a385c33d06b5 0xae426a465f8616 0xa14368470d850a 0x1b2620786c88da3)) (q (w 0x93a379c3bf0de5 0x1c356424f849a 0x19de1ea86768d5b 0x19ba2d0c1930b41) (w 0x39c348466f8786 0x6600c801a8d23 0x19da00dc1630be9 0x64400c41638816)))) (q (q (q (w 0x174602185d08033 0x14522fac40d0b9d 0xc0c0ea4677861e 0xec432b470f87ae) (w 0xb240ca83c7075e 0xa0c04982a88caf 0x31c2a74283844a 0x161c32240c78146)) (q (w 0x161e1d283ab07ce 0xaa2322c22506d5 0x20c02342a9844a 0x26c03b80b0808f) (w 0x184619786108e23 0x39606d80e509e9 0x173a12ec25d06b5 0x15e432147138816))) (q (q (w 0xac01782b08e2b 0x9401382b08057 0xcc41998458804b 0x154e0b985528e2f) (w 0x9d613b82750485 0x188a38cc37d07d9 0x91c1a74623812e 0x9ac22c424786a6)) (q (w 0x1b860f386e08e37 0x142615d82c90a11 0x14e629c82c30a0d 0xcbc30380e70b05) (w 0x7c215471d83ce 0x31403080cf01a2 0x7c068406180de 0x18c03a80b9019e))))) (q (q (q (q (w 0x110c252806105ea 0x91c12b823b03a6 0x11a4222834f06a6 0xdba00fc4710966) (w 0x142429c4061844e 0x1c7400f81f680c7 0x153419083fb07a6 0xcbc0f383fd01ce)) (q (w 0x7c25784f0803f 0x14ba00fc0e703ce 0xefc389406f877e 0x31615f869c80eb) (w 0x7aa067c26f0739 0x19428b41d38d92 0xe94219425780da 0x4cc0ec42f58c5a))) (q (q (w 0x2542124321825e 0x3060d780c087f7 0xa9a215c21509a5 0x1582153c335012e) (w 0x37405344458796 0x12be03680a4894b 0x1bba269c4410149 0x14e61e086db050a)) (q (w 0x8ba316c37708b1 0xa14361471d844a 0x6b422d471f860e 0x10c3114721834a) (w 0xbe01786dc8c47 0x7a36ec38908b1 0x155c154401f8362 0x15241d386448e47)))) (q (q (q (w 0x1c9e0b484e48e4b 0x1c5619780e10e29 0x16ca394c0810161 0x182c0fe45b383ce) (w 0x171e2e386428c17 0x13ac1d384bd0c89 0x8941c286430b8e 0x7f42e181288b8f)) (q (w 0x11142c581f48b87 0x1cb6014822a8e57 0xfda397c1e70e55 0xdba1c6c32b071a) (w 0x66c2a9436f89be 0x1cc60b381f487ef 0x1bea399c3cb0c85 0x193c2b046fb81f2))) (q (q (w 0x1ca607e87288c9f 0xbf617e830d0485 0x84239ac3390485 0x4a239bc1cd0836) (w 0x602006c00b001a 0x14920d6c111035a 0x115a39cc51303a2 0x14ca39dc16102b6)) (q (w 0xc3c28946778cee 0x77c0f184568e7b 0x1d060c8818e8e7f 0x5d40b984df06d9) (w 0x6dc0c047438752 0x4e408a41b78222 0xbec1858242822b 0x1d160e481ea8273)))))))) (q (q (q (q (q (q (q (w 0x100222fc45f0a05 0x9cc27b474784c6 0x18e631c85028e93 0x16623a5c3890739) (w 0x10aa2ccc1cd0caa 0xe2c1fc442b842e 0x19562fb839c8717 0x15ca096c13b0259)) (q (w 0x105c38345738816 0x1d3613b82428e0f 0x1a723a7c37d0269 0x11cc26847518596) (w 0x134e26984a28ea7 0x7ea316c3750c59 0x1c8c21c47558ea6 0x15662ac822e8e47))) (q (q (w 0xe14112863508f1 0xbbc170845888f3 0x9bc30e85488eaf 0x1c041ca85e68c3b) (w 0xd2c172827d0796 0x12342be8569095a 0xe56172827d052a 0x8942a483a10af5)) (q (w 0xe1419383a18b8e 0xe5619383948af7 0x1c0607b827306a9 0xd2a3acc4250e7d) (w 0x18722bfc2950afe 0x10d40fa475b8652 0xc3c2ee858c8ebb 0x1d860f386ae8ebf)))) (q (q (q (w 0xe823b1c2cb06b9 0x17dc1a943a1870a 0x1bcc29745f7872e 0x8340a881408ecb) (w 0xa540d182d90422 0x9f42bd421182fa 0x144c39c87068ecf 0x14aa3b4c3ad0a56)) (q (w 0x1cc3b387690ea2 0xdaa3b5c503032e 0x15f425f82110752 0x128c24d849f08c6) (w 0x14ac08583850de2 0x1d9c112819704fa 0x84629285030ed6 0x1aca1b5c1d10ad9))) (q (q (w 0x11fc24846b381fa 0xb3c2e944918082 0x1b24359831703d6 0x65c3a881630ada) (w 0x127c24884f48adb 0xc7410782a5020e 0x7ac20185d302a6 0x744248c5190386)) (q (w 0xf54112856d039e 0x9f414787510a5e 0x13d60378073032e 0x12342ab83290a91) (w 0x5440a082d9052a 0x9f42db80fd041a 0x155c30885488283 0x54628e85e1091a))))) (q (q (q (q (w 0x50613e82a30282 0x15140a081d102a1 0x65c3a8827d0546 0x65c3a884908283) (w 0x7440e7822507aa 0x15f42f0852a82a3 0x174c18e82a50936 0x5440e7827d03d6)) (q (w 0x8940cb875104fa 0x13d40a0828f0ada 0x506108850300de 0xf5420182670ba5) (w 0x5060a0852482a3 0x63c36983b70ab9 0x12462c7851e8423 0x18f227ac1cd0a3d))) (q (q (w 0x4f409a83d902ee 0x14bc2bd852a827b 0x9f428f863f0596 0x50428184f5032e) (w 0xa3c1df856c8abb 0x152406a834c8adb 0x100c0a9820f04de 0x70c0f5832905ce)) (q (w 0x7440e685210a22 0x65c165856d039e 0xf541df85030e12 0x5060a0827d0aba) (w 0xc5c12082cf0d41 0x58c1f8821100fe 0x14920b1c3d5032a 0x33a0a0c44f0282)))) (q (q (q (w 0x38406341c38996 0xc9c03681cf812e 0xb341e3434d8282 0xa8c147851f0326) (w 0xd3420c83490142 0x134c2a7444f8282 0x17f40b9873a8a23 0x153e22984630252)) (q (w 0x137a269c4d30551 0x4441b883ff07ee 0x153c25f84ef070a 0x128c24f84a108c6) (w 0xa5c10b8425054a 0x134c0498099044a 0xfde13e806d0086 0xfdc19983310855))) (q (q (w 0x134c04c8093052e 0x1b413e82250086 0x25c19a85108133 0xb340c986a8852f) (w 0xd5c1e343338a42 0x147c0c985a10b32 0x4f21abc41900b6 0x734086873702da)) (q (w 0x4f42e88296827b 0xccc1ab851f0326 0x106405082a3051e 0x2660a0844f0132) (w 0x73436a805b039d 0x50419383b10a3e 0x31a09ec34d0132 0x31e04b833501ae)))))) (q (q (q (q (q (w 0x31a0b6c0d506b9 0x2640a0876900ce 0x6dc2424067827a 0x148c0e686d48133) (w 0x17ba063c3b707aa 0x90a09ec1d1039a 0x17bc0f5830302a2 0xd8c0c741cd8a46)) (q (w 0x94c1be81cd0326 0x31c20c83f107de 0x134a063c13d00b6 0x1b409ec043012e) (w 0x73e0a081cd84fa 0x4f2129c1930a3d 0x19c0a0827d018e 0x1494033806f039e))) (q (q (w 0x1be2f1858880cf 0xdba063c4dd0301 0x5061d4817502e6 0x1d3a0e7c3930bd9) (w 0xc541f6429787b2 0x1cd41ad430386f6 0x12cc30c431584ba 0x6b2199c067099e)) (q (w 0xb6c251842908c6 0x18742a4838705c6 0xe74033827d07be 0x9bc0b38333073e) (w 0xa442ac42db80ce 0x9f430e82250a92 0xcce16d829184de 0xcca1a6c0f90c01)))) (q (q (q (w 0x3fc1af43338652 0xa5c1f943578596 0x49a14bc5dd07e2 0x68c24280370242) (w 0xb6414b83f1028e 0x118c2be81ad0aca 0xa94251849b08a6 0x19c0b3827d044a)) (q (w 0x1cd4245412787aa 0xefc16580ff04ba 0xc0c38381c7061e 0x5543af414787aa) (w 0xc740e3c7130d7a 0x49e1df852b024e 0x6b406082170281 0x127c23185af097e))) (q (q (w 0x5060d784a30936 0x8f412083170285 0x1c4c35e86a102aa 0x8940a082a5063a) (w 0x19c13e828f0a32 0x73a0a0c3bf07aa 0xb640a141cf82a2 0xa9424d857d0aca)) (q (w 0xf5413e81cf044a 0x155c2a44297877e 0x163416c8565091a 0x7c413e82970642) (w 0x137a14bc14100ce 0x14040d281130126 0xea4060817d02fe 0x12e40d6864506e2))))) (q (q (q (q (w 0x15bc24b848d08c6 0x762049c2250aca 0x163438c80c1833a 0x6bc0f9417f87aa) (w 0x24c3b180d50a26 0xb642b2849708e6 0xe0c0ee825f02fe 0xc7438986bd0d42)) (q (w 0x49c0a08167052e 0xefc1ea806703e2 0x14ac0a3845e8127 0x144c049806703e2) (w 0xccc297809300e6 0x49e0b386908127 0x182a0a0c3350741 0x51e0d7804301d6))) (q (q (w 0x24c0bfc27d0281 0xa8c30882da8127 0x76620584170a8a 0x15140ec83290521) (w 0x7660bf840b082e 0x24a01bc0370855 0x12a2049c51f03b2 0x2e005800d08a2)) (q (w 0x1b9a006c3870db9 0x16040fe41d986d2 0x168c303817c83e7 0x7d4234846b0ad2) (w 0xf04062429183ce 0xa5e15c871e818b 0x161a152c2bb0a71 0xd8414d42db85e2)))) (q (q (q (w 0xc1c1f682c5075e 0xc5e20b8647075a 0x1a2a199c31d0915 0x9f409e436384fa) (w 0x714199861c827b 0x1a94295867902c6 0xa3c09e85030b82 0x5ec03381f104fa)) (q (w 0x14bc20583d5077e 0x140a09ec17f0126 0x3ac05141638596 0x3ae1c281268147) (w 0x49e295852f00ce 0x7740fd86ed08e1 0xefc121816702a2 0x75416c83030e1e))) (q (q (w 0x140c07c840b07aa 0x24c033813d0c72 0xefc245417f824e 0x19e430e41d58816) (w 0x7140ea831d04fa 0x16c0bf81950422 0x19c0f883d5027a 0x14ac093840b0126)) (q (w 0x9f40a0852e80cf 0xf542c88638824f 0x5040ca86a48283 0x19c09e8093024e) (w 0x24e039851280cf 0x1222093c47f030d 0xc44121413d8606 0x19541a9414185fe))))))) (q (q (q (q (q (q (w 0x61e16c85e882ff 0x1a120e2c3130d8d 0x145a0eac04304de 0x5f2108c307061e) (w 0x152c2f442ff82e6 0xcce0b281288623 0x9741af83390e99 0xdf634180a686df)) (q (w 0x7ca005c00f0015 0x602007c26f02ce 0x5420f9c1290896 0xb24384415183a6) (w 0x14940d7851283a7 0x4bc09881ee8727 0x31e06380a88263 0x1c920f7c4db0469))) (q (q (w 0x14c04643af8706 0xf661da86f480a7 0x32e16283070195 0x1b041f8836107b1) (w 0x16b437a43d9860e 0xfbe18385bb0bc6 0xaa21ecc2c507b1 0xcfc1ae43ab8756)) (q (w 0x5660ac81fa867f 0x562199c0410665 0x36c28a415983ca 0x171c1d183a081b7) (w 0xe8601c806883cb 0xff21fbc42108ed 0x8942f843fd83d2 0x108619a81e487ff)))) (q (q (q (w 0x6bc37b444b8a5e 0xa1415c82ae889f 0x117e16186f288a3 0x19ba043c105010d) (w 0x32405d4477881a 0x14a202bc057033e 0x1c11540c980ce 0x67c02b80bb0562)) (q (w 0x40c064828d07e2 0xf5c11f824104f2 0x15e17d835b06b2 0x135416b819f00a9) (w 0x149c17d83d7050e 0xbec1ad83d707e2 0x37427c405580ae 0x80c1f9405781be))) (q (q (w 0xf425240bb86f6 0x67e1e185f48193 0x1b3213cc25b0485 0xcdc02a428d8676) (w 0x57c0d985c280ab 0xb7411d42d781f2 0xf5e04486be85f7 0xec61d883bd055d)) (q (w 0x121629480670a4d 0xde622d84c506f1 0x11a2244c32703c9 0xf34316448b8d02) (w 0x6c40fa43cd879e 0x1176112845c892f 0xaaa24dc1670e55 0xaae2ab863507a2))))) (q (q (q (q (w 0x168c2ab82b70551 0x194051843b0872 0xade1a186728147 0xa520cfc33d033d) (w 0x9bc38143d18502 0x129618e8692893f 0xa82067c755019d 0xcf430d44a98612)) (q (w 0xd6c10183f0897f 0x5ac07a81fc898b 0xf5e18483d6899f 0x17e02f806b0001) (w 0x12ba035c2bb053d 0xb1c254429f8086 0x12be19d802c8953 0x1692269c3370059))) (q (q (w 0x11ec38e44db81c6 0x76a149c27d0526 0x6760ce812f03da 0x7b60b280e303f9) (w 0x11ee03382e50a8d 0x33a1bec04306f9 0x59c24b40cf82ce 0x1376194845c892f)) (q (w 0x9e2035c28500d5 0xd6c1ae82f9060a 0x98c13382b085f3 0x1ee144807a84cf) (w 0x7f210cc2450431 0x17320dac1b501de 0x1472122c0ed0086 0xc0414e42898102)))) (q (q (q (w 0x12a604084a88603 0x2dc14e80170c25 0x3fc18484a90d6a 0x144618b852c802f) (w 0x17aa290c73f03f5 0x96c1584523864e 0xcec12e83590156 0x8fc18680488a73)) (q (w 0x4fe09f84028093 0x23211fc16509b5 0xd840e2408d8006 0xd8606f85c8838b) (w 0xd2a1b1c2e506c5 0x10da201c2e50bae 0x5841cf40dd81ba 0x1a5c371822a82c3))) (q (q (w 0xec01a8424886f 0x89c111842a806b 0x96c2b185548077 0xa14157425b84be) (w 0x188a26dc3c10576 0x15a432745478882 0x3c22a5c3850972 0xf0c0a840f184e6)) (q (w 0xcf423b4151881e 0x11de11e86f884e7 0xacc10f831d0b99 0xc8c22c454f856a) (w 0x1b6c2e286d08647 0x157618282428ab3 0x8ca003c0070119 0x178a046c2350432)))))) (q (q (q (q (q (w 0xf6c34642198682 0x50c0aa85ce8467 0x19c20a1c3d5080a 0xa1415d86c30ab2) (w 0xf6e135869482ab 0x3fc002807d0091 0x98435182b4800b 0x24404a87588093)) (q (w 0x25604883fa80fb 0x8e617b823905e5 0x1822179c6170c11 0x37c30b42f78346) (w 0x59c334436186c2 0x159607184fe87f7 0xb6e219807305b5 0x4b20b2c1650369))) (q (q (w 0x434146412d8336 0x3a603280e8836b 0x12fa0c7c461031d 0xb7438d44338786) (w 0x91e123834f06a6 0x19221a7c4190dad 0x105c06544618326 0xf6620b83d88197)) (q (w 0x96a145c28b09a5 0xb0429c425b8686 0xb6e0dd82da8583 0x14b225fc41b0989) (w 0x8f418d44c580ce 0x134e04187408637 0x14e61e1833d0059 0x1334146874d06bd)))) (q (q (q (w 0x15be081830f0adb 0xeb411e86df0ddd 0x122c307457b876a 0x53c1b8448b83ce) (w 0x6541e3414d829a 0x161e12d835c8b03 0x9361ad824d06b9 0xd7c167831b068d)) (q (w 0x23218dc2cb0ec6 0xa04215408d87ee 0xd1e14c829504fe 0x196a179c09705e5) (w 0xcc29043f781f2 0xe2408f836c8067 0x25c13881ee86db 0x39c19785de8857))) (q (q (w 0x1b2c25b452183ce 0xe8c2ea458986aa 0x8842e6458d895a 0xbb4362422184d6) (w 0xddc0b0458f84de 0xde609b837882c3 0x90411941498292 0x996132872c8467)) (q (w 0x5e60bc80770da9 0x5fa2c8c5f30a3d 0x12bc1214599870a 0xb9c29e44af8516) (w 0x9641c5845885cf 0x116212cc54d07f2 0xd04119415d82ba 0xfe6242852c8717))))) (q (q (q (q (w 0xd8a2a6c2f10a25 0xc241ad4363864e 0x1ad400445a1820a 0x16b630a86248b4b) (w 0x145a08bc11709a5 0x154a269c2e505da 0xafc02a41a5834a 0x37c3474055882e)) (q (w 0x11042184553863a 0x9de13b835e8863 0xbca0d9c1b308b5 0x12940f742f381be) (w 0x10c2a7808f06fa 0x3a2a7c26f094b 0x14b22d7c32901ce 0x16ea2dbc0670e0a))) (q (q (w 0x64c3444337866e 0x6600c851e8327 0xa6e14282bb0535 0x64e28f80890325) (w 0xd6a022c0450011 0x16b428f436f86de 0x1c4400985a48b5b 0x3f42da807f0396)) (q (w 0x19043a286368027 0xa1e143830081fb 0x1c4403f80470b49 0x50a0cac2c3032a) (w 0x65428f43018816 0x19440c6419581f6 0x6362008563076e 0x15b213bc10304ed)))) (q (q (q (w 0x15f41a3456d8206 0x29c02e80348b4b 0x9de13b831480bb 0x12d218ac7470d19) (w 0x1a34200823d04be 0x162c222425f8466 0x10060d881e70dc2 0x19e033863b0a59)) (q (w 0x147a222c3c10c95 0xbe426d41cb8396 0xce411942f9857e 0x10b43994233877e) (w 0x10b632b851e8673 0x50425ac5bb0535 0x155413185ce8283 0x18922aac3c30686))) (q (q (w 0xf5c28f421d843a 0x226044851e87af 0x1a22dac4110b01 0x8942ba4035806a) (w 0x1fe03f851e80d3 0x10de1208341086d 0x62a2bac26f0bf5 0x62e14e82a106ca)) (q (w 0x147a071c0e30b65 0x62428f41918322 0x7060e0851e8313 0x147a0e4c1c90a3d) (w 0x1dc28f4085810a 0x20e041851e80ef 0x147a0c2c1850a3d 0x60c28f408b8116))))))))) (q (q (q (q (q (q (q (q (w 0x5de0bb851e8307 0x147a08cc1190a3d 0x5ec0cc411b8236 0x4760bd811c8333) (w 0x147a14ec4090a3d 0x18dc28f43658c9a 0x16ce33a851e8813 0x147a04fc09f0a3d)) (q (w 0x1b5428f407980f2 0x171630a851e8b87 0x147a02cc0590a3d 0x166c28f45c78dfe) (w 0x1726388851e8b37 0xc82023c0470a3d 0x165c28f432182f6 0x3060bd80c08b2f))) (q (q (w 0x147a029c17b00a5 0x118428f45cf8e82 0x1ee03d851e88c3 0x147a003c17b000d) (w 0x45c28f417b831e 0x5e60bc851e822f 0x147a0c7c5810a3d 0x3f428f40138026)) (q (w 0x6360c6851e81fb 0x147a247c48f0a3d 0x62c28f45818b6a 0x147e08881808317) (w 0x2fa01fc03f01d1 0x8140ab40bf85a2 0x4ce09981db033a 0x6ca00bc2c7002d)))) (q (q (q (w 0xcf42c3419d834e 0x76e0c880fc8367 0x52163c6630ca5 0x6ec2964015821e) (w 0xdb423342d18a26 0x5f408881130752 0x56c3a5436d8302 0x32606484f682b7)) (q (w 0x262233c0970a51 0xdc42318121023e 0x10bc1f384bb09c6 0x2660dd83850796) (w 0x1d8208fc3430b75 0x15540a043718b0a 0x10be37282348283 0x862180c3bf0601))) (q (q (w 0x9b41cb42198686 0x1114145822a84db 0x9e2145c3c1057e 0xed415783590af6) (w 0xe5e2b584c48687 0x90a17ac2f50989 0xa2a126c24d0366 0x2ec06242418482)) (q (w 0xd0a05dc30b0836 0xfc2145c3ad0676 0x73e1ea81cf0642 0x9f417283290afd) (w 0x91c1ed83228617 0xdb426f8060848f 0xea40b981750226 0x149a030c17d0302))))) (q (q (q (q (w 0xb9c28d41738d0e 0x1834293417589a6 0xda40e1843e8303 0x10c1a6862f0152) (w 0x1620e1c0f902ce 0x240e581c1017e 0x64414e859b0b8a 0x13d418c4059810a)) (q (w 0x9435b82cf0922 0x2cc394810b004e 0x2140c8809d0d6a 0x166c14e8251057a) (w 0x94620985c6817f 0x46e041811b0b9d 0xa7629484610a55 0x45a167c3bd0311))) (q (q (w 0x2fc02c41178392 0x1724023804480b3 0x1161618191020e 0x5d4072868b0a4d) (w 0x9413d831d017f 0x1ad405a805b0092 0x4c2e48009013a 0x682012c0590322)) (q (w 0x4640a240b582ee 0x55c02580b5026a 0xe4423b82d505a6 0xacc1b98029068a) (w 0xf8c01782b504c2 0x122017c3a304f6 0x6442e180b3077a 0xba024c3c10586)))) (q (q (q (w 0xd4405f84ad0ab6 0xbe13781750692 0xa40ab848f0269 0xe4405e83bd016a) (w 0xb401586df0562 0xbc18e82290dc6 0x4c1a7852d0782 0x35402c80450322)) (q (w 0x16c10082090586 0x5e4004809d0092 0xb0c01285c7040e 0x4e022834f0782) (w 0x8f423b822b0761 0xeec0c183670702 0x6408d820706ca 0x171c0098003022e))) (q (q (w 0x14a40c882c3069e 0x14a4128829d0692 0x9c16782b48007 0x622009c09d0166) (w 0x6440c44019876e 0x4d432e820a804b 0x104c08c802783d6 0x64248802502ee)) (q (w 0xa012c5cf0322 0x94297852b0912 0x2c404f8188804b 0xc15181910d6a) (w 0x9416580250216 0x115c0388424804b 0x53c0cd812d0046 0x176c24c804d0276)))))) (q (q (q (q (q (w 0xd8c2af85770a46 0x8e172827d0986 0xc6c13484790a5d 0x10b405b808f0062) (w 0xb2c36785b1083a 0x72c00182a30322 0xa6085802509ea 0xc74295826f0805)) (q (w 0x54c09f84070792 0x7040d1820502de 0x7240f58591077e 0x14ac26980688057) (w 0xa3c27a852d0396 0x83c06a800304fa 0x13d429681910056 0x940e481eb0052))) (q (q (w 0xb621685268057 0x175c078402b8056 0x13ec26983cb064e 0xc21685170a7e) (w 0x13d429681cb0346 0xa4295402f8a56 0xc9c3a48402808b 0xbc022852f0796)) (q (w 0x13d429681a30006 0xbe012802b0052 0xb9430886a70a5d 0x774016852b0546) (w 0x64401781070812 0x13d429681a30006 0xa60158029004a 0xa8c30880230a4d)))) (q (q (q (w 0x104c01440238a5e 0x84c13782368057 0x2401882d900f6 0x1ad405b82c70316) (w 0x184410381910592 0xa400182a3008a 0x190a014c0250056 0xf2c1f384d90ad2)) (q (w 0x68c01484d30a5e 0x9427a852d0396 0xa8c022802b0c22 0x64435240258006) (w 0x79400140298a5e 0xc01483350052 0xae2c980248053 0xb6262826f0615))) (q (q (w 0x76c249812709fd 0xb428c854500ce 0xac03f805b044a 0xb601280290006) (w 0x8342b481dd04b1 0x6ac246833106ea 0x7942f381a3037a 0x1464178862b00ce)) (q (w 0x64401683cb072a 0x9f4012807f00b6 0xa4001802b098a 0x15a40a68258805b) (w 0xcc41ba87170972 0x179c0de81ab091a 0x18ac033822503ca 0xf2c1ca851905e2))))) (q (q (q (q (w 0x116a017c4c504fa 0x8ec0b0815b037e 0xc9426584e1042a 0x124c2d38293063e) (w 0x11ec2db826f0c3a 0x104c01785450a3a 0x1512022c4c504fa 0x2bc2d88023005e)) (q (w 0x7c4022802d01aa 0x21403f805b0322 0xac2628029004a 0x9f43ad40038006) (w 0x1a94295402385ca 0x1cca011c023032e 0xcd42a484a109de 0x8e011852f04fa))) (q (q (w 0x14bc0cb8413078d 0x8c29483c10586 0xb0c04d86ac804b 0x9bc19783388053) (w 0x14aa012c02505ca 0x14a4012802b8c92 0x14b2011c1970046 0x13142948025869e)) (q (w 0x122429540238046 0x144401285290a5e 0x14b40e983bf032e 0x8e0118526804b) (w 0x65c0154025804a 0xb419a8528805b 0x182016c0250e66 0x1b3c168802f80b6)))) (q (q (q (w 0xe9c156808f0e52 0xcd429582250c8a 0x8c16483df032e 0x12742788463070a) (w 0x156c1f284eb097a 0x941e5802d09d2 0xac294402d8006 0x1aa016c197005a)) (q (w 0x204014809d0b72 0x156c2de85130e52 0xc197873309d2 0x8c1648025032e) (w 0x12242944025805a 0x960168025008b 0x14ba00bc081002d 0x65c01182c90b62))) (q (q (w 0x57c22d4023804a 0x1c840fb81fd03c2 0x37c285402582b2 0x39c2b2402d81ce) (w 0xe00185028093 0xe2a025c4110465 0xf0c21b404d8786 0x19e165858080b3)) (q (w 0x9da034c3250441 0x5ac071406b8206 0x1ee097813280e3 0xd0a04dc13702b9) (w 0xf44000409d875a 0x44046400180be 0xa0c31881290242 0x10c112849d089a))))))) (q (q (q (q (q (q (w 0x9b2008c47d07fe 0x4c0bd405f870e 0xccc1098014811b 0x10423e844d0462) (w 0x27e1428140802b 0x16c2057c6ab0d6d 0x19f42a540b584a6 0x2de23485690d5e)) (q (w 0xbfa057c285015d 0x44c0f940bd8352 0x14e437740398072 0x3f205fc3c3067a) (w 0x98c05f40e3821a 0xa1415c8451080e 0x1a6415740bf867a 0x101420383b50dbe))) (q (q (w 0x3e428140e58786 0x103409e81c681e3 0x3bc2c1410787aa 0x42e09c814281df) (w 0x103c0a8804d00dd 0x1314294404d89ea 0xcf4206810a80df 0xce01680328217)) (q (w 0x43620681b304e5 0x59c39885ab0731 0x72c03c817a8227 0x67c133810a80f3) (w 0xc292410b8786 0x45e0ef82468007 0x2141f580130b59 0x1b62009c2bd0b36)))) (q (q (q (w 0x46e14282bd010a 0x6bc2a185ff0a31 0x39c06d41218362 0x34402780b881b7) (w 0xdc11a404f81a6 0xff422c4037845e 0x117c28140b98982 0xc0c15b40d18a5e)) (q (w 0x34e180840b07aa 0x111c02741278a5e 0x2e433084f10296 0xc02027c12b071e) (w 0xd4a05cc0cd0432 0x1ada094c26f0aea 0xd4c10f84b70862 0x302094c26f0252))) (q (q (w 0x102c15b81cf06fe 0xf0406683010ae6 0x14c00380ae8183 0x14e02e867e800f) (w 0x14c04880350129 0x10f425983db090e 0x6c437d846d08e2 0xe8403e403581f2)) (q (w 0x9ac196844106fa 0x3e408b8459096e 0xd601a81df03c6 0x10c01a811105ad) (w 0x143a01ac2e905ba 0xadc00f80538512 0x55414d86710436 0xf7c176803502e6))))) (q (q (q (q (w 0x9bc2cc401f85b2 0xe1c214403582ce 0x132c0db839f0dce 0x1824235846f0b46) (w 0x3cc0d7816704de 0x1f60eb811c80bb 0x149a048c0d30a7d 0x25616c805b0ce2)) (q (w 0x19c404081c30a19 0x70c02940af8a7a 0x30c048867101a6 0x14e16c80af01d6) (w 0x17617582df00b9 0x1472048c0530a36 0x7c406080eb00ba 0x254029809105b2))) (q (q (w 0xb64093401f803e 0xa3c0c080eb0d0e 0x1b0c003401f803e 0xf0414282bb0ce2) (w 0x14e0cc859c800f 0x59c1c2802d0d1d 0x105c2a2831d082e 0x7c40aa80d300a6)) (q (w 0x1b9c3a98024805b 0x14fc13880f5070a 0x105c2b7810709f6 0xb429d8507057e) (w 0x1bac29340258782 0x8e42538025005b 0x30c00f82d907be 0x14e19d8336804b)))) (q (q (q (w 0x17614d81550a56 0xd6412d809d0d41 0x246208804b067a 0x141c15f84010a7e) (w 0x176296805d0a76 0x17204ac4110e15 0x7c16c8025005a 0xb600f852a804b)) (q (w 0x66202ec28b0bc5 0x30606280af83e2 0x13441f8847305ed 0x35413486e7013a) (w 0x18a2069c35b06b2 0xc0c125865f00fa 0xb04121800506f6 0x31406080ff06ae))) (q (q (w 0xb415f841700aa 0x79c24d400585b2 0x1d0a07ac1b100fb 0x6940d6817d001a) (w 0x11a423584b90b46 0x37c0b381fd0072 0xafc048403980da 0x24401c850e8123)) (q (w 0xb8416c80f50362 0x94002852d05de 0xafc04a4025805a 0x9407f80f50a5e) (w 0xb4002852d05b2 0x960038526800b 0x7c429681990189 0x100428e402d8a56)))))) (q (q (q (q (q (w 0x24401682f10a02 0xb6401282d90a56 0x7e2012c005003e 0xadc2a280d903ce) (w 0xc7409085190436 0xb629d81550536 0x105c16080550969 0x2562938039818a)) (q (w 0x554029c0530535 0x14b422a807c820f 0x2560168095022f 0x24404a81070a7d) (w 0xc74148402d805a 0x6bc0b3838501a6 0x105c02a851300e6 0x14ac16c81170586))) (q (q (w 0xb6429580910a5e 0xb640028025005a 0x9240a44005803e 0x17dc0bf86e907a6) (w 0xc74137871501c2 0x5542998505070a 0x10640e2401f85b2 0xb6414d8007003e)) (q (w 0x75200fc3df000a 0xde2012c32f01c2 0x17dc0bf83d303d2 0xe1407087150dd2) (w 0x1b4012402d865e 0x7e281801f0a4e 0x10e42d184b900c1 0x14aa039c1110876)))) (q (q (q (w 0x16c012401f803e 0x14ac28182d90ce2 0x2562d48506804b 0x14aa083c1b90a3d) (w 0x7e00f802502e6 0x9616c80b90a5d 0x446297836b0a25 0x55414d8341023d)) (q (w 0xf040708128822f 0x84c0aa831d0576 0xb64338805b0536 0x45c287411d82e6) (w 0xb64012811d012a 0xe3200fc52b003e 0x1d5a012c26b0af2 0x1841f0805f0c42))) (q (q (w 0x12f42658107017a 0x13c427584ed08c6 0x12fa02fc3cb0c86 0x43c0634095813a) (w 0x92c0d183b306ce 0xdec1af865f07da 0xcec12180bb0086 0xafc20e80c5012a)) (q (w 0x95c28980d700aa 0x197a05dc503000e 0x90c05d810503a2 0x31402a80950676) (w 0x149a04ac41d057e 0x25429680070a9a 0x139205dc01f05b2 0x2f629f83850cce))))) (q (q (q (q (w 0x17e297806d00bd 0x17c28786650cb1 0x9a4125829b017a 0xd7c266831d0486) (w 0x414043856d04ba 0x107404a852d0176 0x7c16c8091057e 0xfcc02e83f0803f)) (q (w 0x12e40db80610346 0x2a421d84390b46 0x95c06b85050086 0x141415f80070a2a) (w 0xd2429680550a6a 0xdcc1cd80a8800f 0x27429883ed00da 0x14dc1c282bf02aa))) (q (q (w 0x1ca02ec0550122 0xfcc05484230346 0x90c298837b00da 0x9c402e833b00a6) (w 0xfec02b803d00aa 0x14d4003856d09f2 0x141415f83490a5a 0x1400f8524800f)) (q (w 0x8c0028524803f 0x8c2924005803e 0xa0413f803a803f 0x39c19783708077) (w 0x17942b88496807b 0x1c5202ac1b103ce 0x17e137805d8796 0xa52030c1710531)))) (q (q (q (w 0x10e42be84b90c66 0x135c054822d0876 0xa5401d846480e7 0x10ec21f857d08fe) (w 0xda01dc04300c2 0x9fc11380210902 0xa540288347074e 0x11cc2cf85ec8043)) (q (w 0xd5435884b70706 0x149a028c0e7006f 0xc4405440618576 0x1b4043c0e10086) (w 0xafc295850300c2 0x3842524061800a 0x276142826f0782 0x27e02c840b013d))) (q (q (w 0x274043806d0a4d 0x21e03080050a06 0x27629384270a49 0xa5c18380530ab1) (w 0xa1429584d50177 0xcec2ae8052817b 0x144c032809880a7 0x1144184821f0a5e)) (q (w 0x14ac120805302aa 0xf0400280bd0a5a 0x266281808700c2 0x13dc138803b01d1) (w 0x4e40368513036a 0x10c04a8527061e 0x5b40394095882e 0xa3427c407384d2)))))))) (q (q (q (q (q (q (q (w 0xec054803f01aa 0x4e433b833b00e6 0x10c298800700da 0x34a003c41707be) (w 0x59c20b82110aa6 0x9542be8020807f 0xec09c84c9053e 0x10c03980d30dce)) (q (w 0x105c0a3803f0aa6 0xfa010c167070a 0x1c010806d00ca 0x1e0028385012a) (w 0x1c04a80c10a6d 0x2642958241000a 0x1c9a003c061010e 0xd7c18e84f704d2))) (q (q (w 0xa7a010c35b0ada 0xd7401d82790cf6 0xbf4186833b00e6 0xb6c28981050042) (w 0x10c1c2852700da 0x274120841d0a5e 0x1429580070a5a 0x140c04c808700c2)) (q (w 0x86043852a800f 0x16540cc81ff0499 0x16419e841101ca 0x1e03080070042) (w 0x7c137803d0a5d 0xc1c01c40218a56 0xee02a852c8073 0x2dc0fd40398072)))) (q (q (q (w 0xfe06a80ab007b 0x131c227873d0225 0xe4c077405588d2 0xc3c27b85130126) (w 0xc743b1835b04ea 0x15a42b086af074a 0x105c0f3803f00aa 0x8c16183c10d3a)) (q (w 0xec1c281670482 0x7c29780390a4e 0x8600280070042 0x102c295826f00a1) (w 0x39c2c440398782 0xe4137852d0362 0xe6295801f02ce 0xee08680ab0215))) (q (q (w 0xcf421980ab05f1 0x3fc0d9403f8822 0xf9c1e4825f0d42 0x6c424b846b0ab6) (w 0xec296803f0a4a 0x1044072869b03ba 0xb0c1e08039067a 0x1c00280210046)) (q (w 0x13ac24e82a6800b 0x1e13e83350e66 0x7f2010c04305e5 0xeac0be4039886a) (w 0x10ec21c85a30aae 0x163430e403b814a 0x173201fc26f0696 0x10bc0f64051844a))))) (q (q (q (q (w 0x11d2020c04104e2 0x176202ac1f50b16 0x11202cc1bb05da 0x10c37e4045800a) (w 0x14ac022852e80c3 0xca41128244808b 0x14294826f0a06 0x12ac0c3830080db)) (q (w 0xefc22e82ab063a 0x25c11283d50816 0x38400285290a02 0x1b6022806d0a02) (w 0x1d40ee8383019d 0xc7400740738d7a 0x8c292839300e6 0x8c06d804500da))) (q (q (w 0x14a2007c52b00da 0x3b40304045800a 0xe72030c2ed044a 0xdd404d84cb001a) (w 0xfa425883cf06ee 0x1494079835500b2 0xc9403085030046 0x9bc176803f063e)) (q (w 0x3c022852d05a2 0x140a006c52b0a26 0x12c297400f803e 0x97418e83ef03ca) (w 0x6641ec820306b6 0xc5c18385350142 0x1142628527058a 0xfe00683490a5a)))) (q (q (q (w 0x1402184670075 0xfc0dd804500ca 0x8e01185028077 0x28a01dc03b001d) (w 0xec022800508ce 0xdcc06c8038807f 0x93c12182d307da 0xd7c1ad825d04d2)) (q (w 0xc5c0658199015a 0x6bc0f882c5060e 0x14b42428167082e 0x6bc03e4039800a) (w 0x540b0802e80b3 0x11a425c846d04e2 0x132c235855b0b46 0xee43b1401588de))) (q (q (w 0x4241b78275060a 0x592017c411058a 0x12c01784f7002a 0x89402c85030a5e) (w 0xbd429381af058a 0x14a401d800d0072 0x362898005007e 0xc4c29584890221)) (q (w 0x14a4006852d0186 0x14f2017c525000a 0x14a4262802f090a 0x39c26e402f800a) (w 0x12e41d785ec8073 0x1d7426381dd0aae 0x68c18e8373073e 0x102c2b98301019a)))))) (q (q (q (q (q (w 0x1224137852f077e 0x59c294800d0626 0x14b401780050a56 0xbc00283f8805f) (w 0x14b439c83d8805f 0x2bc017800d0186 0xbc29683170142 0x1429484c50a4e)) (q (w 0x8c04081988077 0x149c29683170196 0x14a4262802f0076 0x112011c00d000a) (w 0x6c4010402f8aa2 0xbe017852a8043 0x140a01dc1b10b5d 0x14a200fc01f005e))) (q (q (w 0x14ac00f80230076 0x37427b401f800a 0xc74297806b012e 0xc24162841d0b42) (w 0x13e402b842a805f 0xbc29b841100d6 0xb1402182250842 0x3400285290612)) (q (w 0x764318402f803e 0x11bc00a844d0996 0x13f413884cf08da 0x10042a0841100d6) (w 0x341628309000a 0xbc0b381b1003e 0x8c01780210046 0x16ec1e2825c8043)))) (q (q (q (w 0x5c1628309050e 0xbe04080ff0952 0x1ac279801503d9 0xc2407a850f0822) (w 0x89400781b1058a 0x140108529005e 0x149c006801f0046 0x3c00ac045039a)) (q (w 0x8c0d8872e8043 0xbf2017c02102ce 0x40c0358275067e 0x1044025816309ee) (w 0x6c411280410a5e 0x1400a8529005e 0x84011801f001a 0x361958024800b))) (q (q (w 0xbea00ac4af0011 0xf04009401f85d2 0x14b400285c70b7e 0xb242df87648027) (w 0x8600285290912 0x21401080cb0a55 0x4e2968013000a 0x22c10e40218a06)) (q (w 0x9605d870c8047 0x27c28780eb0a16 0xa8c00985090a0a 0x18142a740138a5a) (w 0xaec14285b30782 0x94295402f800a 0x4e2968013005e 0x14b400982530d71))))) (q (q (q (q (w 0x6141ec4013800a 0x9600280cb062e 0x4c29485510041 0x4e29680250a56) (w 0x38a010c0050045 0x189a011c005082a 0xcbc245402582ce 0x110c027819c805f)) (q (w 0xba416e801f034e 0xcbc0f38521005e 0x1b6c004403b8796 0xfe014811b056e) (w 0x14287841f031d 0xfe002803e8083 0xa408d8015083d 0xf7c1fa8503031e))) (q (q (w 0xf0414280210026 0x56002800f03e2 0xf7c020803f0a05 0x7c41e080210026) (w 0x140a00ac015001e 0x14c36d80090052 0x14a401080150482 0xea00ac28f00c6)) (q (w 0x19ac01740298186 0x14ac078800d0052 0x4c1e580a107be 0xa6335807c801b) (w 0x4c1ef800d07ae 0x3c42a7400d800a 0xaec14280a10a56 0x1ec1ee402f8782)))) (q (q (q (w 0xbe418a8131031a 0xf0415d8411017e 0x136c131826507ae 0x48c2978005054a) (w 0x90402986db0ab2 0xaec010800d005e 0x14a40f8801307be 0x17c297400d802a)) (q (w 0x149412980b50056 0x3400a80130576 0x5dc013400d800a 0x72c08c85c30032) (w 0x104c12980890326 0x342944015800a 0x3541948050801b 0x6605980b10062))) (q (q (w 0x9bc00c808f0071 0x140c16480850b82 0x14ba00cc005001a 0x14ac35280170052) (w 0xf7c28185c10032 0x7a00bc0050026 0x172c00581ef0d76 0x8940e1826f00d2)) (q (w 0x4c07c81670086 0x120a005c017001a 0xa8410983ff0a8e 0x9428980890612) (w 0x14ac162801108da 0xa3c00b81670016 0x2e002800d0026 0x11fc07684b1093d))))))) (q (q (q (q (q (w 0xefc00a84950a26 0x4c11284890a5e 0x2c2928003001a 0x1a7c2254011800a) (w 0x94c008852b058a 0x14006800b0a4a 0x1dc33683468017 0x36002805b0106)) (q (w 0x3ec35a80470011 0xf2004c00500fe 0xb6401b4011811e 0x122009c40b0172) (w 0x7c41a480db032a 0x40407e4015800a 0xcbc01a4017800a 0x1400185c101a2))) (q (q (w 0x17640d1808c8033 0xe1c1e6857d001a 0x1ac42fc84ad0712 0x64296817306aa) (w 0x9bc00585c10a4e 0x140c0b382c30782 0xc00a80050006 0x187a006c0050a06)) (q (w 0x121413e822502e6 0x149c001800d0a52 0xca001c0050016 0xfdc25b84730882) (w 0x6c0b380a10692 0x4a006c0f905ca 0x3e4296806f0782 0xc137800b0a4e)))) (q (q (q (w 0x34075852f02ce 0xc005852704de 0xb94171802c801b 0xc005852704de) (w 0xb410a84e68027 0x4c02e826f01c2 0x2c293804304de 0x112408a40138006)) (q (w 0x114c2be81250002 0x12dc256821706d2 0x1bf427385f90d62 0x13dc07b81690e02) (w 0x104c03c8017003a 0x1340b9804304de 0x28412985b1059a 0x3429283490006))) (q (q (w 0x2c29380130a5e 0x89c2d24001800a 0x163c37e84ad0446 0x4289863901da) (w 0x10c026852d02e6 0x4c29785b1059a 0x34293852504a6 0x2c1a480030142)) (q (w 0x141294001800a 0x3600285c08007 0x1182009c0050b2d 0x140ca4015800a) (w 0x160028066802f 0x14a423387230c45 0x19ac00b84f68033 0xe14296805500e2))))) (q (q (q (w 0x140c0f3800d018a 0x14bc00781670a56 0xf0c00240178002 0x42958503002e) (w 0x79c0088360800b 0x54292816701be 0x10c000852b057e 0x99c2b14011800a)) (q (w 0x18e404782fd0ace 0xcf405080a9014e 0x59c06f81dd0c06 0x1044048852501ca) (w 0x14bc19e82bf002a 0x149c000852b0022 0x1600280430016 0x13dc0d180130011))) (q (q (w 0xe5c11f807d0a26 0x3416586a50a5e 0x1bc294800f0a06 0x14ac00580050a4e) (w 0x8c06440098002 0x149425180030882 0x1c29780190552 0x9f4037800908ce)) (w 0x2c00285270a52 0x10a56 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2598599 : (runProg 5 (evenMask 217) (s2598599,get4 s2598599 0) p2598599).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h44 h58 h59 h64 h91 h114 h116 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have u124 := (R (R (R Z4062 u27 27) u60 60) u91 91)
  have u115 := (R u124 (R u116 (R u114 Z2675 114) 116) 124)
  have u120 := (R u124 (R u116 (R u114 Z2684 114) 116) 124)
  have u100 := (R u124 (R u116 (R u114 Z2687 114) 116) 124)
  have u84 := (R u124 (R u116 (R u114 Z2688 114) 116) 124)
  have u122 := (R u124 (R u121 (R u114 Z2974 114) 121) 124)
  have u20 := (R (R (R Z4018 u27 27) u84 84) u91 91)
  have u36 := (R (R (R Z4053 u27 27) u91 91) u100 100)
  have u51 := (R (R (R Z4058 u27 27) u91 91) u115 115)
  have u56 := (R (R (R Z4061 u27 27) u91 91) u120 120)
  have good : Claims4 f s2598599 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1642,Z3258,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z498,(R u57 Z2074 57),Z3658,Z498⟩,⟨Z817,Z2362,Z3918,Z817⟩,⟨(R (R Z1314 u28 28) u58 58),(R (R Z2803 u117 117) u120 120),(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R u1 Z102 1),(R u36 Z1770 36),Z3317,(R u1 Z102 1)⟩,⟨Z565,(R Z2169 u122 122),Z3722,Z565⟩,⟨(R u51 (R u20 Z946 20) 51),Z2385,Z4041,(R u51 (R u20 Z946 20) 51)⟩,⟨Z1496,(R u57 Z2923 57),Z1496,Z1496⟩⟩,⟨⟨(R u36 (R u20 Z160 20) 36),(R u101 Z1895 101),Z3439,(R u36 (R u20 Z160 20) 36)⟩,⟨(R (R Z670 u69 69) u79 79),Z2256,Z3791,(R (R Z670 u69 69) u79 79)⟩,⟨(R u85 Z1106 85),Z2420,Z4132,(R u85 Z1106 85)⟩,⟨Z1527,(R u124 (R u121 Z3028 121) 124),Z1527,Z1527⟩⟩,⟨⟨Z465,(R u101 Z1995 101),Z3569,Z465⟩,⟨(R u15 Z784 15),Z2335,Z3878,(R u15 Z784 15)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R u116 (R u114 Z2579 114) 116),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z1557,Z3178,Z1557,Z1557⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1652,Z3262,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z504,(R u121 Z2100 121),Z3668,Z504⟩,⟨Z821,Z2368,Z3930,Z821⟩,⟨(R Z1337 u122 122),(R u56 (R u51 Z2813 51) 56),(R Z1337 u122 122),(R Z1337 u122 122)⟩⟩,⟨⟨(R u65 Z127 65),Z1809,Z3325,(R u65 Z127 65)⟩,⟨(R (R Z591 u28 28) u44 44),(R (R Z2194 u44 44) u59 59),Z3756,(R (R Z591 u28 28) u44 44)⟩,⟨(R (R (R u20 Z1015 20) u28 28) u52 52),(R u15 Z2389 15),(R (R Z4055 u27 27) u91 91),(R (R (R u20 Z1015 20) u28 28) u52 52)⟩,⟨Z1507,(R u57 Z2927 57),Z1507,Z1507⟩⟩,⟨⟨Z291,(R u37 Z1913 37),Z3495,Z291⟩,⟨Z700,(R u124 Z2265 124),Z3827,Z700⟩,⟨(R u21 Z1131 21),Z2435,(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨Z1537,Z3105,Z1537,Z1537⟩⟩,⟨⟨Z473,Z2011,Z3614,Z473⟩,⟨Z788,Z2343,Z3882,Z788⟩,⟨(R u56 (R u20 Z1201 20) 56),(R u51 Z2613 51),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R u15 Z1573 15),(R (R Z3184 u58 58) u64 64),(R u15 Z1573 15),(R u15 Z1573 15)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1658,(R u124 Z3296 124),(R u1 Z45 1)⟩,⟨(R u15 Z513 15),Z2135,Z3710,(R u15 Z513 15)⟩,⟨(R u20 Z894 20),Z2372,Z3944,(R u20 Z894 20)⟩,⟨Z1432,(R (R (R Z2853 u115 115) u117 117) u120 120),Z1432,Z1432⟩⟩,⟨⟨Z141,(R (R u36 Z1841 36) u52 52),Z3333,Z141⟩,⟨Z614,Z2218,Z3761,Z614⟩,⟨(R u85 Z1062 85),Z2394,Z4068,(R u85 Z1062 85)⟩,⟨Z1513,(R u121 Z2938 121),Z1513,Z1513⟩⟩,⟨⟨(R u1 Z421 1),(R u101 Z1936 101),Z3514,(R u1 Z421 1)⟩,⟨(R u15 Z748 15),(R u101 Z2311 101),Z3832,(R u15 Z748 15)⟩,⟨(R u85 Z1157 85),(R Z2459 u64 64),(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨Z1542,(R u57 Z3117 57),Z1542,Z1542⟩⟩,⟨⟨Z477,(R u56 (R u36 Z2030 36) 56),Z3618,Z477⟩,⟨Z792,Z2348,Z3886,Z792⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R u51 Z2619 51) u52 52) u59 59),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z1606,(R Z3207 u122 122),Z1606,Z1606⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z1737 u33 33) u50 50),(R u124 Z3303 124),(R u65 Z70 65)⟩,⟨Z521,(R (R Z2143 u44 44) u58 58),Z3716,Z521⟩,⟨(R u114 Z927 114),Z2379,Z3952,(R u114 Z927 114)⟩,⟨(R (R Z1441 u84 84) u91 91),(R (R u56 (R Z2881 u52 52) 56) u64 64),(R (R Z1441 u84 84) u91 91),(R (R Z1441 u84 84) u91 91)⟩⟩,⟨⟨(R u20 Z155 20),(R u37 Z1875 37),Z3432,(R u20 Z155 20)⟩,⟨(R Z643 u5 5),Z2250,Z3784,(R Z643 u5 5)⟩,⟨(R u21 Z1083 21),Z2411,Z4114,(R u21 Z1083 21)⟩,⟨Z1518,(R u121 Z2942 121),Z1518,Z1518⟩⟩,⟨⟨Z455,(R u37 Z1972 37),Z3524,Z455⟩,⟨(R u15 Z780 15),Z2329,Z3873,(R u15 Z780 15)⟩,⟨(R u20 Z1187 20),Z2482,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z1547,(R u121 Z3138 121),Z1547,Z1547⟩⟩,⟨⟨Z491,(R (R Z2060 u100 100) u120 120),Z3652,Z491⟩,⟨Z796,Z2356,Z3903,Z796⟩,⟨(R u121 Z1271 121),(R (R Z2778 u50 50) u53 53),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z1630 u64 64),(R (R Z3233 u59 59) u64 64),(R Z1630 u64 64),(R Z1630 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1644,Z3259,(R u65 Z19 65)⟩,⟨Z499,(R u57 Z2080 57),Z3660,Z499⟩,⟨Z818,Z2365,(R (R Z3924 u27 27) u91 91),Z818⟩,⟨Z1319,Z2806,Z1319,Z1319⟩⟩,⟨⟨(R u1 Z103 1),(R u51 (R u36 Z1771 36) 51),Z3318,(R u1 Z103 1)⟩,⟨(R (R Z588 u28 28) u44 44),Z2170,Z3724,(R (R Z588 u28 28) u44 44)⟩,⟨(R (R (R (R Z986 u81 81) u84 84) u91 91) u115 115),(R u15 Z2386 15),Z4049,(R (R (R (R Z986 u81 81) u84 84) u91 91) u115 115)⟩,⟨Z1500,(R u57 Z2924 57),Z1500,Z1500⟩⟩,⟨⟨(R u36 (R u20 Z161 20) 36),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3449,(R u36 (R u20 Z161 20) 36)⟩,⟨Z671,(R u124 Z2259 124),Z3816,Z671⟩,⟨(R u85 Z1111 85),Z2425,Z4139,(R u85 Z1111 85)⟩,⟨Z1530,(R u121 Z3037 121),Z1530,Z1530⟩⟩,⟨⟨Z469,(R u101 Z1996 101),Z3570,Z469⟩,⟨(R u15 Z785 15),Z2340,Z3879,(R u15 Z785 15)⟩,⟨(R u56 Z1197 56),(R u116 (R u114 Z2580 114) 116),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u15 Z1561 15),(R (R Z3179 u58 58) u64 64),(R u15 Z1561 15),(R u15 Z1561 15)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1654,(R u124 Z3291 124),(R u1 Z37 1)⟩,⟨Z505,(R u121 Z2102 121),Z3670,Z505⟩,⟨Z822,Z2369,Z3931,Z822⟩,⟨(R Z1338 u122 122),(R u56 Z2815 56),(R Z1338 u122 122),(R Z1338 u122 122)⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1814 u97 97) u100 100) u115 115),Z3327,(R u65 Z128 65)⟩,⟨Z597,(R (R Z2195 u44 44) u59 59),Z3758,Z597⟩,⟨(R u21 Z1044 21),Z2390,(R (R Z4056 u27 27) u91 91),(R u21 Z1044 21)⟩,⟨Z1510,(R u57 Z2928 57),Z1510,Z1510⟩⟩,⟨⟨(R Z295 u69 69),(R u101 Z1932 101),Z3509,(R Z295 u69 69)⟩,⟨Z719,(R u124 Z2268 124),Z3829,Z719⟩,⟨(R u21 Z1132 21),(R (R Z2456 u44 44) u64 64),(R u21 Z1132 21),(R u21 Z1132 21)⟩,⟨Z1538,(R u57 Z3106 57),Z1538,Z1538⟩⟩,⟨⟨Z474,(R u36 Z2016 36),Z3615,Z474⟩,⟨Z789,Z2344,Z3883,Z789⟩,⟨(R u56 Z1202 56),(R (R (R u51 Z2615 51) u52 52) u59 59),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z1583,Z3200,Z1583,Z1583⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1712,(R u124 Z3297 124),(R u65 Z63 65)⟩,⟨Z516,(R (R Z2138 u44 44) u58 58),Z3712,Z516⟩,⟨(R u20 Z897 20),Z2374,(R (R Z3945 u27 27) u91 91),(R u20 Z897 20)⟩,⟨(R u124 Z1433 124),(R (R (R Z2855 u115 115) u117 117) u120 120),(R u124 Z1433 124),(R u124 Z1433 124)⟩⟩,⟨⟨(R u20 Z149 20),(R (R (R u36 Z1842 36) u44 44) u52 52),Z3337,(R u20 Z149 20)⟩,⟨Z615,Z2219,Z3762,Z615⟩,⟨(R u85 Z1066 85),Z2399,Z4070,(R u85 Z1066 85)⟩,⟨Z1515,(R u121 Z2939 121),Z1515,Z1515⟩⟩,⟨⟨(R u65 Z434 65),(R u101 Z1939 101),Z3515,(R u65 Z434 65)⟩,⟨(R u15 Z749 15),(R u101 Z2316 101),Z3854,(R u15 Z749 15)⟩,⟨(R u85 Z1159 85),(R (R Z2460 u44 44) u64 64),(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨Z1544,(R u57 Z3118 57),Z1544,Z1544⟩⟩,⟨⟨Z478,(R u56 Z2031 56),Z3619,Z478⟩,⟨Z793,Z2352,Z3895,Z793⟩,⟨(R u57 Z1242 57),Z2753,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z1627 u28 28),(R Z3210 u122 122),(R Z1627 u28 28),(R Z1627 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u114 Z1755 114),Z3306,(R u65 Z71 65)⟩,⟨Z542,(R Z2164 u122 122),Z3718,Z542⟩,⟨(R u114 Z929 114),Z2380,Z3959,(R u114 Z929 114)⟩,⟨(R u21 Z1449 21),(R u56 (R Z2882 u52 52) 56),(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩,⟨⟨(R u36 Z156 36),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3433,(R u36 Z156 36)⟩,⟨(R (R Z665 u69 69) u79 79),(R u124 Z2252 124),Z3786,(R (R Z665 u69 69) u79 79)⟩,⟨(R u21 Z1085 21),Z2413,Z4115,(R u21 Z1085 21)⟩,⟨Z1519,(R u121 Z2943 121),Z1519,Z1519⟩⟩,⟨⟨Z459,(R u101 Z1985 101),Z3525,Z459⟩,⟨(R u15 Z781 15),Z2330,Z3874,(R u15 Z781 15)⟩,⟨(R u56 (R u20 Z1189 20) 56),Z2484,(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z1550,(R u121 Z3143 121),Z1550,Z1550⟩⟩,⟨⟨Z495,Z2064,Z3653,Z495⟩,⟨Z814,Z2358,Z3907,Z814⟩,⟨Z1288,(R u114 Z2796 114),Z1288,Z1288⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z3234 u59 59) u64 64),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1646,Z3260,(R u65 Z21 65)⟩,⟨Z501,(R u121 Z2093 121),Z3661,Z501⟩,⟨Z819,Z2366,Z3925,Z819⟩,⟨Z1326,(R u56 (R u51 Z2811 51) 56),Z1326,Z1326⟩⟩,⟨⟨(R u65 Z116 65),(R u51 (R u36 Z1773 36) 51),Z3321,(R u65 Z116 65)⟩,⟨(R (R Z589 u28 28) u44 44),(R (R Z2191 u44 44) u59 59),Z3742,(R (R Z589 u28 28) u44 44)⟩,⟨(R (R u20 Z1012 20) u52 52),Z2387,(R (R Z4050 u27 27) u91 91),(R (R u20 Z1012 20) u52 52)⟩,⟨Z1501,(R u57 Z2925 57),Z1501,Z1501⟩⟩,⟨⟨Z172,(R u37 Z1906 37),Z3460,Z172⟩,⟨Z678,(R u124 Z2261 124),Z3817,Z678⟩,⟨Z1128,(R Z2432 u79 79),Z4140,Z1128⟩,⟨Z1533,(R u124 (R u116 Z3096 116) 124),Z1533,Z1533⟩⟩,⟨⟨Z471,(R u101 Z1997 101),Z3598,Z471⟩,⟨(R u15 Z786 15),Z2341,Z3880,(R u15 Z786 15)⟩,⟨(R u20 Z1199 20),(R u116 (R u114 Z2583 114) 116),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z1562,(R (R Z3180 u58 58) u64 64),Z1562,Z1562⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1655,Z3293,(R u1 Z43 1)⟩,⟨Z506,(R u121 Z2106 121),Z3707,Z506⟩,⟨Z823,Z2370,Z3938,Z823⟩,⟨(R Z1339 u122 122),(R u51 Z2823 51),(R Z1339 u122 122),(R Z1339 u122 122)⟩⟩,⟨⟨(R u65 Z129 65),(R u36 Z1819 36),Z3328,(R u65 Z129 65)⟩,⟨Z603,(R Z2196 u59 59),Z3759,Z603⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u15 Z2391 15),(R (R Z4063 u27 27) u91 91),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1511,(R u121 Z2935 121),Z1511,Z1511⟩⟩,⟨⟨(R u1 Z408 1),(R u101 Z1933 101),Z3510,(R u1 Z408 1)⟩,⟨Z723,(R Z2271 u100 100),Z3830,Z723⟩,⟨(R u21 Z1140 21),(R Z2457 u44 44),(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨Z1539,(R u57 Z3111 57),Z1539,Z1539⟩⟩,⟨⟨Z475,(R u56 (R u36 Z2017 36) 56),Z3616,Z475⟩,⟨Z790,Z2345,Z3884,Z790⟩,⟨Z1216,(R (R (R u51 Z2616 51) u52 52) u59 59),Z1216,Z1216⟩,⟨Z1588,(R Z3205 u122 122),Z1588,Z1588⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u36 Z1723 36),Z3300,(R u65 Z64 65)⟩,⟨(R u15 Z517 15),(R (R Z2140 u44 44) u58 58),Z3713,(R u15 Z517 15)⟩,⟨(R (R Z908 u17 17) u50 50),Z2375,Z3946,(R (R Z908 u17 17) u50 50)⟩,⟨(R u124 Z1436 124),(R u56 Z2862 56),(R u124 Z1436 124),(R u124 Z1436 124)⟩⟩,⟨⟨(R u36 Z150 36),(R (R (R u36 Z1843 36) u44 44) u52 52),Z3339,(R u36 Z150 36)⟩,⟨Z616,Z2220,Z3763,Z616⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u15 Z2401 15),Z4077,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1516,(R u121 Z2940 121),Z1516,Z1516⟩⟩,⟨⟨(R u65 Z437 65),Z1958,Z3517,(R u65 Z437 65)⟩,⟨Z777,(R u101 Z2317 101),Z3861,Z777⟩,⟨(R u85 Z1170 85),(R (R Z2461 u44 44) u64 64),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1545,(R u121 Z3132 121),Z1545,Z1545⟩⟩,⟨⟨Z479,Z2046,Z3620,Z479⟩,⟨Z794,Z2354,Z3896,Z794⟩,⟨(R u57 Z1245 57),(R u56 Z2767 56),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z1628 u28 28) u64 64),Z3211,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨Z88,(R u114 Z1758 114),(R u124 Z3309 124),Z88⟩,⟨Z547,(R Z2166 u122 122),Z3719,Z547⟩,⟨(R (R Z930 u81 81) u84 84),Z2382,Z3960,(R (R Z930 u81 81) u84 84)⟩,⟨(R u85 Z1475 85),(R (R u56 (R Z2884 u52 52) 56) u64 64),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨(R u20 Z158 20),(R u101 Z1889 101),Z3434,(R u20 Z158 20)⟩,⟨(R (R Z666 u69 69) u79 79),Z2253,Z3787,(R (R Z666 u69 69) u79 79)⟩,⟨(R u85 Z1103 85),Z2414,Z4122,(R u85 Z1103 85)⟩,⟨Z1520,(R u121 Z2944 121),Z1520,Z1520⟩⟩,⟨⟨Z462,(R u101 Z1986 101),Z3564,Z462⟩,⟨(R u15 Z782 15),Z2332,Z3875,(R u15 Z782 15)⟩,⟨(R u56 Z1191 56),Z2486,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z1553,(R u121 Z3144 121),Z1553,Z1553⟩⟩,⟨⟨Z496,(R u57 Z2067 57),Z3654,Z496⟩,⟨Z815,Z2359,Z3908,Z815⟩,⟨(R (R Z1311 u28 28) u58 58),(R u114 Z2797 114),(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z3236 u59 59) u64 64),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1648,Z3261,(R u65 Z25 65)⟩,⟨Z502,(R u121 Z2096 121),Z3665,Z502⟩,⟨Z820,Z2367,Z3929,Z820⟩,⟨(R Z1336 u122 122),(R u56 (R u51 Z2812 51) 56),(R Z1336 u122 122),(R Z1336 u122 122)⟩⟩,⟨⟨(R u65 Z118 65),(R u51 (R u36 Z1775 36) 51),Z3322,(R u65 Z118 65)⟩,⟨(R (R Z590 u28 28) u44 44),(R (R Z2193 u44 44) u59 59),Z3749,(R (R Z590 u28 28) u44 44)⟩,⟨(R (R (R u20 Z1014 20) u28 28) u52 52),Z2388,(R (R Z4054 u27 27) u91 91),(R (R (R u20 Z1014 20) u28 28) u52 52)⟩,⟨Z1504,(R u57 Z2926 57),Z1504,Z1504⟩⟩,⟨⟨Z178,(R u37 Z1907 37),Z3467,Z178⟩,⟨Z698,Z2262,Z3826,Z698⟩,⟨Z1129,(R Z2434 u79 79),Z4167,Z1129⟩,⟨Z1536,(R u124 (R Z3101 u122 122) 124),Z1536,Z1536⟩⟩,⟨⟨Z472,(R u101 Z1998 101),Z3613,Z472⟩,⟨(R u15 Z787 15),Z2342,Z3881,(R u15 Z787 15)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R u114 Z2592 114) u122 122),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u15 Z1563 15),(R (R Z3181 u58 58) u64 64),(R u15 Z1563 15),(R u15 Z1563 15)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1657,Z3294,(R u1 Z44 1)⟩,⟨Z512,Z2117,Z3708,Z512⟩,⟨Z883,Z2371,Z3939,Z883⟩,⟨(R Z1340 u122 122),(R u51 Z2824 51),(R Z1340 u122 122),(R Z1340 u122 122)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R u36 Z1839 36) u44 44) u52 52),Z3331,(R u65 Z130 65)⟩,⟨Z604,Z2217,Z3760,Z604⟩,⟨(R u85 Z1060 85),(R u15 Z2392 15),(R (R Z4064 u27 27) u91 91),(R u85 Z1060 85)⟩,⟨Z1512,(R u121 Z2937 121),Z1512,Z1512⟩⟩,⟨⟨(R u1 Z417 1),(R u101 Z1934 101),Z3512,(R u1 Z417 1)⟩,⟨(R u15 Z747 15),(R u101 Z2304 101),Z3831,(R u15 Z747 15)⟩,⟨(R u21 Z1144 21),(R (R Z2458 u44 44) u64 64),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨Z1541,(R u57 Z3112 57),Z1541,Z1541⟩⟩,⟨⟨Z476,(R u56 (R u36 Z2028 36) 56),Z3617,Z476⟩,⟨Z791,Z2346,Z3885,Z791⟩,⟨Z1222,(R (R (R u51 Z2618 51) u52 52) u59 59),Z1222,Z1222⟩,⟨(R (R Z1600 u79 79) u91 91),(R Z3206 u122 122),(R (R Z1600 u79 79) u91 91),(R (R Z1600 u79 79) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u36 Z1727 36),(R u124 Z3302 124),(R u65 Z65 65)⟩,⟨(R u15 Z519 15),(R (R Z2141 u44 44) u58 58),Z3715,(R u15 Z519 15)⟩,⟨Z926,Z2377,Z3950,Z926⟩,⟨(R u124 Z1439 124),(R (R u56 (R Z2880 u52 52) 56) u64 64),(R u124 Z1439 124),(R u124 Z1439 124)⟩⟩,⟨⟨(R u36 (R u20 Z151 20) 36),(R (R (R u36 Z1844 36) u44 44) u52 52),Z3341,(R u36 (R u20 Z151 20) 36)⟩,⟨Z617,Z2221,Z3764,Z617⟩,⟨(R u21 Z1080 21),Z2409,Z4078,(R u21 Z1080 21)⟩,⟨Z1517,(R u121 Z2941 121),Z1517,Z1517⟩⟩,⟨⟨(R u65 Z443 65),(R u37 Z1961 37),Z3521,(R u65 Z443 65)⟩,⟨(R u15 Z778 15),Z2325,Z3866,(R u15 Z778 15)⟩,⟨Z1180,Z2474,Z1180,Z1180⟩,⟨Z1546,(R u121 Z3137 121),Z1546,Z1546⟩⟩,⟨⟨Z488,Z2052,Z3632,Z488⟩,⟨Z795,Z2355,(R (R Z3902 u27 27) u91 91),Z795⟩,⟨(R u121 Z1268 121),(R u56 Z2768 56),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z3232 u59 59) u64 64),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1765,(R Z3314 u120 120),(R u1 Z99 1)⟩,⟨(R (R Z564 u79 79) u91 91),(R Z2167 u122 122),Z3721,(R (R Z564 u79 79) u91 91)⟩,⟨(R u51 (R u20 Z943 20) 51),Z2383,(R (R Z4034 u27 27) u91 91),(R u51 (R u20 Z943 20) 51)⟩,⟨(R u85 Z1481 85),(R (R u56 (R Z2885 u52 52) 56) u64 64),(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩,⟨⟨(R u36 Z159 36),(R u101 Z1891 101),Z3436,(R u36 Z159 36)⟩,⟨(R (R Z668 u69 69) u79 79),(R u124 Z2255 124),Z3789,(R (R Z668 u69 69) u79 79)⟩,⟨(R u85 Z1104 85),Z2416,Z4123,(R u85 Z1104 85)⟩,⟨Z1521,(R u124 (R u121 Z3026 121) 124),Z1521,Z1521⟩⟩,⟨⟨Z463,(R u101 Z1987 101),Z3566,Z463⟩,⟨(R u15 Z783 15),Z2333,Z3876,(R u15 Z783 15)⟩,⟨(R u20 Z1193 20),Z2487,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u15 Z1556 15),Z3158,(R u15 Z1556 15),(R u15 Z1556 15)⟩⟩,⟨⟨Z497,(R u57 Z2070 57),Z3656,Z497⟩,⟨Z816,Z2361,Z3909,Z816⟩,⟨(R (R Z1312 u28 28) u58 58),Z2799,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z1638,(R Z3237 u59 59),Z1638,Z1638⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2598599 ok2598599)
