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
private def s2598594 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244337) (lf 57349) (lf 57349)) (lf 6509830161) (lf 106115691389089) (lf 140202833862871)) (node (node (lf 92918464454791) (lf 1179664) (lf 92918464454791) (lf 92918464454791)) (lf 1532079) (lf 14564335817) (lf 16980517101)) (node (node (lf 29138736029715) (lf 1835104) (lf 29138736029715) (lf 29138736029715)) (lf 132503030833297) (lf 123709085573265) (lf 1728691)) (node (lf 119307817394325) (lf 35738222026781) (lf 123709622493385) (lf 141304359002353))) (node (node (node (lf 4630814725) (lf 3162439) (lf 4630814725) (lf 4630814725)) (lf 106113677893777) (lf 1613893) (lf 53332622835744)) (node (node (lf 95117487743109) (lf 109961363914776) (lf 95117487743109) (lf 95117487743109)) (lf 15906349229) (lf 5167947789) (lf 69826572574767)) (node (node (lf 83418980732527781374738436) (lf 117661166649416) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 33538661834773) (lf 5839167571) (lf 16577781975)) (node (lf 102265051635858) (lf 95509714830349899919622172) (lf 6241869907) (lf 141303956119745))) (node (node (node (lf 4764852231) (lf 3178845) (lf 4764852231) (lf 4764852231)) (lf 99517413499013) (lf 1630279) (lf 61029808365639)) (node (node (lf 26939175854089) (lf 123155772080156) (lf 26939175854089) (lf 26939175854089)) (lf 16040468655) (lf 7449862223) (lf 1080995317645164718)) (node (node (lf 117110136348821) (lf 131955757547606) (lf 117110136348821) (lf 117110136348821)) (lf 9002857885867424645268) (lf 50583239802900) (lf 17114816731)) (node (lf 103914654638235) (lf 139100905971869) (lf 68725987057749) (lf 3227913))) (node (node (node (lf 22541666164743) (lf 3342701) (lf 22541666164743) (lf 22541666164743)) (lf 1384489) (lf 118210990497927) (lf 1974473)) (node (node (lf 7674638256168252833928) (lf 139649252048936) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416605713) (lf 53331750412305) (lf 811059)) (node (lf 1253401) (lf 8254890043) (lf 122610110881943) (lf 1153060609204256956)) (node (lf 1812127759) (lf 105565935583406) (lf 53332690001999) (lf 3260709)))) (node (node (node (node (lf 1106053) (lf 3244349) (lf 1106053) (lf 1106053)) (lf 53328528777241) (lf 106115557171361) (lf 1008928926708973774)) (node (node (lf 110510650499205) (lf 117657408552976) (lf 110510650499205) (lf 110510650499205)) (lf 4094042157) (lf 745551) (lf 139104396091565)) (node (node (lf 46732801122323) (lf 2064508) (lf 46732801122323) (lf 46732801122323)) (lf 132504104607889) (lf 132506252353741) (lf 16712114357)) (node (lf 7969714099905612644488) (lf 68723570860061) (lf 119311307448473) (lf 141304358969537))) (node (node (node (lf 11074084997) (lf 3342663) (lf 11074084997) (lf 11074084997)) (lf 123705863905425) (lf 1459212463857246212) (lf 1153045214564909216)) (node (node (lf 112711552966797) (lf 126454038577176) (lf 112711552966797) (lf 112711552966797)) (lf 3288719399) (lf 15906513101) (lf 13503521126143398363182)) (node (node (lf 117108257235091) (lf 136352864600136) (lf 117108257235091) (lf 117108257235091)) (lf 32988906012692) (lf 5839151123) (lf 9445854497302812229816)) (node (lf 1286173) (lf 139101174472891) (lf 8255135771) (lf 9482761497348356702400))) (node (node (node (lf 9597689991) (lf 3293533) (lf 9597689991) (lf 9597689991)) (lf 1368103) (lf 56630687899719) (lf 60480052543526)) (node (node (lf 26940249612297) (lf 138548935098396) (lf 26940249612297) (lf 26940249612297)) (lf 16040583343) (lf 14966989007) (lf 62129856946225)) (node (node (lf 1237015) (lf 126458870415456) (lf 1237015) (lf 1237015)) (lf 101716973658265) (lf 972894631594852500) (lf 68726792364093)) (node (lf 6936696433977169445004) (lf 9298023808194401632412) (lf 68725987057693) (lf 3293455))) (node (node (node (lf 40133315338245) (lf 3309935) (lf 40133315338245) (lf 40133315338245)) (lf 26391030841380) (lf 127008023044231) (lf 1646761)) (node (node (lf 1812127763) (lf 116560312827956) (lf 1812127763) (lf 1812127763)) (lf 62125695639569) (lf 53331750395921) (lf 2056437)) (node (lf 18143619751945) (lf 3959840795) (lf 9076770979996205891734) (lf 69827176546366)) (node (lf 279240770828025870) (lf 35738356260897) (lf 6510338127) (lf 3211559)))) (node (node (node (node (lf 1089541) (lf 3244351) (lf 1089541) (lf 1089541)) (lf 35736342700049) (lf 141300197728417) (lf 53332690051153)) (node (node (lf 110511187435657) (lf 136349106503696) (lf 110511187435657) (lf 110511187435657)) (lf 7315234853) (lf 1794255) (lf 15906480301)) (node (node (lf 29138736029701) (lf 117660629778496) (lf 29138736029701) (lf 29138736029701)) (lf 3959857203) (lf 123709085524113) (lf 2007253)) (node (lf 7969822190145161560200) (lf 35738221912093) (lf 136904298930329) (lf 141304224751857))) (node (node (node (lf 11074183301) (lf 3260747) (lf 11074183301) (lf 11074183301)) (lf 1351717) (lf 14295834821) (lf 23757373539)) (node (node (lf 1171471) (lf 139648178307096) (lf 1171471) (lf 1171471)) (lf 4228243495) (lf 1062963875027648652) (lf 140203907735759)) (node (node (lf 86321931657349) (lf 123159530176596) (lf 86321931657349) (lf 86321931657349)) (lf 103916265447573) (lf 14295916691) (lf 8389615675)) (node (lf 51129505521685) (lf 106115557138605) (lf 1126021967331868826) (lf 3227907))) (node (node (node (lf 13355835527) (lf 3228003) (lf 13355835527) (lf 13355835527)) (lf 1324083581899038726) (lf 56630151012359) (lf 1974503)) (node (node (lf 2951623176328392572936) (lf 105564391079976) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 35737416622121) (lf 13893165199) (lf 508967238280806448)) (node (node (lf 5838675991) (lf 131956831289446) (lf 5838675991) (lf 5838675991)) (lf 136901614182553) (lf 1098997070629994644) (lf 563017030879117372)) (node (lf 846764701413179532) (lf 4362592303) (lf 68725718491165) (lf 3326229))) (node (node (node (lf 22541666230281) (lf 3219847) (lf 22541666230281) (lf 22541666230281)) (lf 97318121808009) (lf 40136939708425) (lf 1117024664419893416)) (node (node (lf 10134659219) (lf 131953475846196) (lf 10134659219) (lf 10134659219)) (lf 91882494649641645491191824) (lf 62128917192721) (lf 2056439)) (node (lf 17593863946248) (lf 12685107355) (lf 119311441764553) (lf 140203773386943)) (node (lf 2214830105) (lf 35738289143856) (lf 8523604059) (lf 3162411)))) (node (node (node (node (lf 4630585349) (lf 3227973) (lf 4630585349) (lf 4630585349)) (lf 87046201075363972785569808) (lf 9445602264933595545760) (lf 53332622934096)) (node (node (lf 1155085) (lf 92369177608216) (lf 1155085) (lf 1155085)) (lf 12685025453) (lf 6241787981) (lf 69826572574823)) (node (node (lf 46731190509573) (lf 136352327729216) (lf 46731190509573) (lf 46731190509573)) (lf 12148170899) (lf 8855378520966094717072) (lf 16712130791)) (node (lf 6107389979) (lf 68723570810925) (lf 9150562459341049888920) (lf 141304224686273))) (node (node (node (lf 1105927) (lf 3211601) (lf 1105927) (lf 1105927)) (lf 1315079681447600132) (lf 117111747289221) (lf 1613989)) (node (node (lf 113809185431687) (lf 105563585773596) (lf 113809185431687) (lf 113809185431687)) (lf 4058562945784431820814) (lf 7449747535) (lf 140203773452463)) (node (node (lf 117108257235077) (lf 138552693194836) (lf 117108257235077) (lf 117108257235077)) (lf 9002857885867424759972) (lf 1744981) (lf 13946306041455445753914)) (node (lf 2213753419977885646860) (lf 139101174472877) (lf 68725718605909) (lf 3326211))) (node (node (node (lf 7305658333200028598407) (lf 3195245) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 127005338427527) (lf 12027736550504854511622) (lf 16175128777)) (node (node (lf 6493974569610265067656) (lf 123156577386536) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62126769446959) (lf 1712209) (lf 1007715)) (node (node (lf 118207768879251) (lf 138554572243056) (lf 118207768879251) (lf 118207768879251)) (lf 1116998273120665752) (lf 51682885648454) (lf 9445872513900345131196)) (node (lf 2214780943) (lf 8523341871) (lf 1826911) (lf 3326241))) (node (node (node (lf 79790579942186610048679940) (lf 83572547584016) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 483375) (lf 40136872591368) (lf 62129722466349)) (node (node (lf 14161240211) (lf 1572928) (lf 14161240211) (lf 14161240211)) (lf 132503030849681) (lf 101553901350691461298487312) (lf 2056403)) (node (lf 101715631349911) (lf 16845856923) (lf 136904298930391) (lf 9445881521099197104318)) (node (lf 2214797329) (lf 35738154827808) (lf 8523604047) (lf 3309867))))) (node (node (node (node (node (lf 155653) (lf 3227955) (lf 155653) (lf 155653)) (lf 6510092321) (lf 141300197744817) (lf 140202833862863)) (node (node (lf 92919001325703) (lf 105562780467216) (lf 92919001325703) (lf 92919001325703)) (lf 12483674284) (lf 7969930299079227113608) (lf 16175177933)) (node (node (lf 46730922074131) (lf 1884262) (lf 46730922074131) (lf 46730922074131)) (lf 106114751733905) (lf 132505178595473) (lf 16980582645)) (node (lf 101715094446217) (lf 68723839311931) (lf 136904298930389) (lf 141304359002337))) (node (node (node (lf 2508919334607006007301) (lf 3211591) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 123705863938193) (lf 46734412161093) (lf 53332488618016)) (node (node (lf 95118293082253) (lf 116558433779736) (lf 95118293082253) (lf 95118293082253)) (lf 15906218125) (lf 7315628109) (lf 62129856700463)) (node (node (lf 83418980840616371454885892) (lf 123158724870216) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 29140480991253) (lf 6107603027) (lf 2039929)) (node (lf 119857237680274) (lf 95509714816837451367415836) (lf 8255152219) (lf 141303419248833))) (node (node (node (lf 2617434119) (lf 3195229) (lf 2617434119) (lf 2617434119)) (lf 12148121765) (lf 47834058006599) (lf 56631493189671)) (node (node (lf 44531361898505) (lf 126454307012636) (lf 44531361898505) (lf 44531361898505)) (lf 12819226791) (lf 7449731087) (lf 1144045712428351662)) (node (node (lf 117110136283269) (lf 136353804124246) (lf 117110136283269) (lf 117110136283269)) (lf 106115288703145) (lf 46734747664404) (lf 17114816699)) (node (lf 86322065875085) (lf 139100905906333) (lf 53332555767837) (lf 3326217))) (node (node (node (lf 40133852209159) (lf 3211631) (lf 40133852209159) (lf 40133852209159)) (lf 26940786663461) (lf 127008023109831) (lf 1974441)) (node (node (lf 1204243) (lf 1474612) (lf 1204243) (lf 1204243)) (lf 62126769446957) (lf 53331750395977) (lf 679987)) (node (lf 18143619768341) (lf 4228341811) (lf 9076798002144061571270) (lf 2089087)) (node (lf 4228079639) (lf 139650796044462) (lf 69825498701911) (lf 3309861)))) (node (node (node (node (lf 1204357) (lf 3277117) (lf 1204357) (lf 1204357)) (lf 35736342732817) (lf 141300197728441) (lf 1144037465621479630)) (node (node (lf 92919001325701) (lf 123154966773776) (lf 92919001325701) (lf 92919001325701)) (lf 7315267629) (lf 181425459019852) (lf 132507057627309)) (node (node (lf 15944596496389) (lf 2080894) (lf 15944596496389) (lf 15944596496389)) (lf 7084346957107568115856) (lf 123709085556881) (lf 2072821)) (node (lf 7969822190145161576596) (lf 35738221977645) (lf 136903762026649) (lf 141304358904033))) (node (node (node (lf 13221568645) (lf 3162443) (lf 13221568645) (lf 13221568645)) (lf 123708011454617) (lf 117111747322053) (lf 1153045214564843680)) (node (node (lf 918828891648401540) (lf 131951596797976) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228259887) (lf 14027432077) (lf 13503584177088541343790)) (node (node (lf 99516339626131) (lf 138551887888456) (lf 99516339626131) (lf 99516339626131)) (lf 29140413874196) (lf 12470404365078758055954) (lf 2056315)) (node (lf 33537051025429) (lf 103916399665309) (lf 4501428942933745877018) (lf 3162371))) (node (node (node (lf 10134560903) (lf 3342685) (lf 10134560903) (lf 10134560903)) (lf 25841275035655) (lf 47833655336967) (lf 56631426072614)) (node (node (lf 44532435656713) (lf 139648446742556) (lf 44532435656713) (lf 44532435656713)) (lf 16040452239) (lf 16040730831) (lf 62129856716849)) (node (node (lf 1677910035) (lf 131956428636256) (lf 1677910035) (lf 1677910035)) (lf 136901614280857) (lf 1098997070630109332) (lf 68727664902236)) (node (lf 720662262378037388) (lf 1564735) (lf 68725718556749) (lf 3326223))) (node (node (node (lf 22541666164741) (lf 3342703) (lf 22541666164741) (lf 22541666164741)) (lf 22542538801160) (lf 1035941177416278150) (lf 16712081609)) (node (node (lf 3422740499) (lf 117659824472116) (lf 3422740499) (lf 3422740499)) (lf 62126769446929) (lf 62128917192777) (lf 2007267)) (node (lf 144128933447761928) (lf 8254873627) (lf 9076798002144061472918) (lf 69827176415294)) (node (lf 423372451980984334) (lf 35738356162593) (lf 8523620447) (lf 3227943)))) (node (node (node (node (lf 872488965) (lf 3277119) (lf 872488965) (lf 872488965)) (lf 53328528744465) (lf 141300197630113) (lf 53332690051105)) (node (node (lf 110512261243017) (lf 138548129792016) (lf 110512261243017) (lf 110512261243017)) (lf 7315365933) (lf 14631420108) (lf 139104127393965)) (node (node (lf 46730922074117) (lf 123158187999296) (lf 46730922074117) (lf 46730922074117)) (lf 3557187603) (lf 132506252353681) (lf 2007221)) (node (lf 1946378259) (lf 68723839311917) (lf 136903761928345) (lf 141304224751841))) (node (node (node (lf 13221666949) (lf 3293515) (lf 13221666949) (lf 13221666949)) (lf 29140078370853) (lf 117111478853765) (lf 1892579)) (node (node (lf 3154255887) (lf 92369446043676) (lf 3154255887) (lf 3154255887)) (lf 3154436111) (lf 1695823) (lf 140203907735727)) (node (node (lf 99516339658901) (lf 126458065109076) (lf 99516339658901) (lf 99516339658901)) (lf 103915996881045) (lf 14698602707) (lf 8523833435)) (node (lf 51131384602653) (lf 106115557138589) (lf 53332555817045) (lf 3252619))) (node (node (node (lf 11208417415) (lf 3309923) (lf 11208417415) (lf 11208417415)) (lf 1324114368627269638) (lf 56630687883271) (lf 2040039)) (node (node (lf 2951695233922430500872) (lf 109962437656616) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 26941189333009) (lf 16040845519) (lf 62129789599792)) (node (node (lf 47830433718279) (lf 138553901154406) (lf 47830433718279) (lf 47830433718279)) (lf 864792845361676440) (lf 1761367) (lf 68726725247036)) (node (lf 2214813719) (lf 69823350956079) (lf 105180088500219139439820828) (lf 3244315))) (node (node (node (lf 40133852274697) (lf 3277179) (lf 40133852274697) (lf 40133852274697)) (lf 6789194545579406164104) (lf 44535120453641) (lf 1941613)) (node (node (lf 10403094675) (lf 136351522422836) (lf 10403094675) (lf 10403094675)) (lf 106114751783081) (lf 101553901350691461298487368) (lf 2023635)) (node (lf 17593863929864) (lf 16845873339) (lf 136903762043093) (lf 9445881521099734106334)) (node (lf 2214830097) (lf 35738289143840) (lf 69825364418639) (lf 3195179)))) (node (node (node (node (lf 4630618117) (lf 3260741) (lf 4630618117) (lf 4630618117)) (lf 88521223381137) (lf 9445602264933595480224) (lf 436900847076114464)) (node (node (lf 24740957888517) (lf 98966247473176) (lf 24740957888517) (lf 24740957888517)) (lf 15906250925) (lf 7315529805) (lf 62129856897103)) (node (node (lf 46732801187861) (lf 138551351017536) (lf 46732801187861) (lf 46732801187861)) (lf 12550824083) (lf 8855446076609906933904) (lf 16712130775)) (node (lf 10404369013426366930962) (lf 68723570810909) (lf 9150593986187843141784) (lf 141304224555201))) (node (node (node (lf 1543577607) (lf 3293521) (lf 1543577607) (lf 1543577607)) (lf 99517413531813) (lf 13758931077) (lf 15906414757)) (node (node (lf 113811198713999) (lf 109961632350236) (lf 113811198713999) (lf 113811198713999)) (lf 11879702695) (lf 6375989319) (lf 131407143362735)) (node (node (lf 117110136316053) (lf 139652204838996) (lf 117110136316053) (lf 117110136316053)) (lf 9002857885867424759956) (lf 51132995624981) (lf 17114833147)) (node (lf 3394471143134332141588) (lf 139101174472861) (lf 51133398294557) (lf 3350935))) (node (node (node (lf 1122313) (lf 3244397) (lf 1122313) (lf 1122313)) (lf 95668787273862) (lf 118211393167559) (lf 16175128745)) (node (node (lf 7674566190327676371080) (lf 126455112319016) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 35737416605737) (lf 53331750412361) (lf 1007699)) (node (node (lf 118207768879239) (lf 139654083887216) (lf 118207768879239) (lf 118207768879239)) (lf 4228358203) (lf 51682885648406) (lf 1153060609606975676)) (node (lf 4228128791) (lf 11732696719620923932718) (lf 53332690034775) (lf 3178789))) (node (node (node (lf 79791760533807327459983364) (lf 85771570872336) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 163831125229612) (lf 43985364631560) (lf 1639378441600868428)) (node (node (lf 7748434236364146507923) (lf 1638472) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751766697) (lf 123709085573321) (lf 2056371)) (node (lf 119309428007063) (lf 9224227824150620029082) (lf 123709622509721) (lf 9445881518900173848766)) (node (lf 4362346521) (lf 106115691421881) (lf 123710025195735) (lf 3326251))))) (node (node (node (node (node (lf 155655) (lf 3309875) (lf 155655) (lf 155655)) (lf 18143888220177) (lf 141300197744801) (lf 140202699612375)) (node (node (lf 110511187370119) (lf 109960827043856) (lf 110511187370119) (lf 110511187370119)) (lf 1417261) (lf 647245) (lf 16175177901)) (node (node (lf 29139004465171) (lf 1966192) (lf 29139004465171) (lf 29139004465171)) (lf 132504104607913) (lf 123709085556937) (lf 2040053)) (node (lf 119307817394313) (lf 33539064504349) (lf 123709622493337) (lf 141304359002305))) (node (node (node (lf 9463472261) (lf 3227975) (lf 9463472261) (lf 9463472261)) (lf 123708011454621) (lf 46734143692805) (lf 1153045214564909264)) (node (node (lf 112710479126669) (lf 117657945423896) (lf 112710479126669) (lf 112710479126669)) (lf 8707709976289488437388) (lf 6241755149) (lf 69826438291535)) (node (node (lf 86321931657363) (lf 126457259802696) (lf 86321931657363) (lf 86321931657363)) (lf 33538661720085) (lf 5704933395) (lf 17249018073)) (node (lf 119859250954395) (lf 106115557187765) (lf 6241869851) (lf 9482770506747171700960))) (node (node (node (lf 4764917767) (lf 3244381) (lf 4764917767) (lf 4764917767)) (lf 12148056197) (lf 56630151028807) (lf 61029808136231)) (node (node (lf 44533509398543) (lf 131951865233436) (lf 44533509398543) (lf 44533509398543)) (lf 16040452263) (lf 4058707078566841466894) (lf 1974385)) (node (node (lf 6641530511650192507012) (lf 138552827412566) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106115288703129) (lf 50583239688212) (lf 2072701)) (node (lf 103914654638229) (lf 7084401006900703232156) (lf 68725987057741) (lf 3244301))) (node (node (node (lf 40134925950983) (lf 3244399) (lf 40134925950983) (lf 40134925950983)) (lf 22542605918217) (lf 118211393151111) (lf 2040009)) (node (node (lf 1543675923) (lf 105565196386356) (lf 1543675923) (lf 1543675923)) (lf 35737416572945) (lf 62127843418185) (lf 67076786634802)) (node (lf 13745439023113) (lf 4228341787) (lf 8191327264458147414166) (lf 69826438225983)) (node (lf 4228046863) (lf 1581121) (lf 6510338135) (lf 3326245)))) (node (node (node (node (lf 1204359) (lf 3309885) (lf 1204359) (lf 1204359)) (lf 53328528777233) (lf 106115557105825) (lf 1144036915530088654)) (node (node (lf 110511187370117) (lf 126453501706256) (lf 110511187370117) (lf 110511187370117)) (lf 4094009381) (lf 1695949) (lf 16980484301)) (node (node (lf 29139004497941) (lf 109964048269376) (lf 29139004497941) (lf 29139004497941)) (lf 8855301943827497320616) (lf 132505178579089) (lf 16980549845)) (node (lf 7969822186296669536392) (lf 35738221977629) (lf 136904298930377) (lf 141304358904001))) (node (node (node (lf 11074117765) (lf 3195211) (lf 11074117765) (lf 11074117765)) (lf 123708011454609) (lf 13758963909) (lf 9445746397715736690848)) (node (node (lf 918828892453732493) (lf 136349643374616) (lf 918828892453732493) (lf 918828892453732493)) (lf 3288719375) (lf 13758931085) (lf 13503584176538181550126)) (node (node (lf 117108525670547) (lf 139651399532616) (lf 117108525670547) (lf 117108525670547)) (lf 32988905898004) (lf 14430150867) (lf 8523849851)) (node (lf 51129237069845) (lf 139100906021045) (lf 14967070931) (lf 3187075))) (node (node (node (lf 13355786375) (lf 3318163) (lf 13355786375) (lf 13355786375)) (lf 56628003282983) (lf 56629748359175) (lf 60480052314150)) (node (node (lf 44533509398537) (lf 98967321215016) (lf 44533509398537) (lf 44533509398537)) (lf 8781505959783715618958) (lf 14966972615) (lf 62129789829200)) (node (node (lf 47830433718291) (lf 138553498501216) (lf 47830433718291) (lf 47830433718291)) (lf 106115288604825) (lf 9002984002601856041108) (lf 68727664902204)) (node (lf 846764701413228692) (lf 4362592315) (lf 51132995575837) (lf 3178773))) (node (node (node (lf 40133852209157) (lf 3252619) (lf 40133852209157) (lf 40133852209157)) (lf 26391030841352) (lf 1646665) (lf 16174882985)) (node (node (lf 5570224147) (lf 123157382692916) (lf 5570224147) (lf 5570224147)) (lf 91880723694654925561987088) (lf 53331750363153) (lf 2007251)) (node (lf 17593863946260) (lf 4501284810151336230938) (lf 9076798001593970114710) (lf 69826371108926)) (node (lf 423372451980951566) (lf 35738221944865) (lf 69825364451415) (lf 3309863)))) (node (node (node (node (lf 1409359877) (lf 3350935) (lf 1409359877) (lf 1409359877)) (lf 53330676293657) (lf 7121298999747529801888) (lf 53332689952801)) (node (node (lf 7379454313395251101828) (lf 139647641436176) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3984766962290204639244) (lf 1679437) (lf 1135039063399170220)) (node (node (lf 46732801155093) (lf 126456722931776) (lf 46732801155093) (lf 46732801155093)) (lf 1378133375302656018) (lf 8855446076609906966728) (lf 16443416757)) (node (lf 3959660571) (lf 68723839311901) (lf 9150593986187843240136) (lf 141304224751809))) (node (node (node (lf 13221798021) (lf 3342667) (lf 13221798021) (lf 13221798021)) (lf 29139809902597) (lf 13490495621) (lf 1941701)) (node (node (lf 9961593105863934074886) (lf 98966515908636) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 7449468967) (lf 5436465223) (lf 132507191861423)) (node (node (lf 117108525703317) (lf 131955623329876) (lf 117108525703317) (lf 117108525703317)) (lf 134702859460773) (lf 14430134419) (lf 8523833403)) (node (lf 51129237020685) (lf 139101174472885) (lf 68725987057755) (lf 3260675))) (node (node (node (lf 13355901063) (lf 3342691) (lf 13355901063) (lf 13355901063)) (lf 96218610196615) (lf 12027664488512367419398) (lf 1892553)) (node (node (lf 2951695242168969052172) (lf 116559507521576) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 62125695688745) (lf 16040714383) (lf 62129655382064)) (node (node (lf 5838659603) (lf 139653412798566) (lf 5838659603) (lf 5838659603)) (lf 1116998273120764072) (lf 47834326425623) (lf 141304224768189)) (node (lf 4228128795) (lf 8523358271) (lf 105181121531399715726917660) (lf 3326235))) (node (node (node (lf 40134926016521) (lf 3309947) (lf 40134926016521) (lf 40134926016521)) (lf 385069) (lf 44535120437257) (lf 68727060930637)) (node (node (lf 10403111059) (lf 138550545711156) (lf 10403111059) (lf 10403111059)) (lf 106114751783057) (lf 101553310987325458780586000) (lf 2023603)) (node (lf 88520954929301) (lf 12819325083) (lf 119311441764505) (lf 9445881521099734106302)) (node (lf 4362346525) (lf 292768064666468384) (lf 6376054863) (lf 3244331)))) (node (node (node (node (lf 2483200005) (lf 3293509) (lf 2483200005) (lf 2483200005)) (lf 106113677893785) (lf 9445602264933327044768) (lf 53332622934048)) (node (node (lf 9887797121271134789636) (lf 1245208) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 12684992677) (lf 6241755205) (lf 62129856897071)) (node (node (lf 46732801122309) (lf 139650862661696) (lf 46732801122309) (lf 46732801122309)) (lf 1482805) (lf 8855446076609772716176) (lf 17114783975)) (node (lf 102814874558611) (lf 68723570745373) (lf 1794139) (lf 141303956250849))) (node (node (node (lf 2617319431) (lf 3342673) (lf 2617319431) (lf 2617319431)) (lf 99517145063557) (lf 14295801989) (lf 1099008066618687652)) (node (node (lf 113261375774854) (lf 116558702215196) (lf 113261375774854) (lf 113261375774854)) (lf 12819243183) (lf 7449731143) (lf 140203773255855)) (node (node (lf 99516339626117) (lf 123159664394326) (lf 99516339626117) (lf 99516339626117)) (lf 9002839869819446395028) (lf 51132995510293) (lf 16980599003)) (node (lf 3394471143134332141580) (lf 103915996946589) (lf 68725718605853) (lf 3178761))) (node (node (node (lf 13745036271623) (lf 3260781) (lf 13745036271623) (lf 13745036271623)) (lf 126455112851590) (lf 113812943986823) (lf 15503794345)) (node (node (lf 7674638256168252850316) (lf 131952670539816) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 26941055115281) (lf 62127843434569) (lf 1007667)) (node (node (lf 83573018345606) (lf 139654889193596) (lf 83573018345606) (lf 83573018345606)) (lf 4094124083) (lf 47834259308566) (lf 1153060609606910140)) (node (lf 6375612439) (lf 140200686117051) (lf 69825498701915) (lf 3195173))) (node (node (node (lf 79791760605864921497911300) (lf 92368640737296) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1433773) (lf 43985364615176) (lf 1639371844329504812)) (node (node (lf 1220629) (lf 1736788) (lf 1220629) (lf 1220629)) (lf 106114751766673) (lf 114912858284177) (lf 1859795)) (node (lf 88520954912905) (lf 1548349) (lf 119311441666201) (lf 9408965512754617893054)) (node (lf 6509830169) (lf 106115691421857) (lf 140202833862875) (lf 3178801))))) (node (node (node (node (node (lf 141838207991812) (lf 3178813) (lf 141838207991812) (lf 141838207991812)) (lf 35736342732825) (lf 106115557171377) (lf 140202699579599)) (node (node (lf 84122371432581) (lf 116557896908816) (lf 84122371432581) (lf 84122371432581)) (lf 3288703013) (lf 745549) (lf 139104396091597)) (node (node (lf 46731190509587) (lf 2031736) (lf 46731190509587) (lf 46731190509587)) (lf 132503030800529) (lf 114912724066449) (lf 16712114389)) (node (lf 6789122479188201341064) (lf 68723570860085) (lf 136903762026697) (lf 141304358969569))) (node (node (node (lf 10000343173) (lf 3293511) (lf 10000343173) (lf 10000343173)) (lf 106113677861009) (lf 1459208065542299652) (lf 1013431976446263456)) (node (node (lf 112710479093893) (lf 123155503644696) (lf 112710479093893) (lf 112710479093893)) (lf 1433647) (lf 14027432133) (lf 69826438291503)) (node (node (lf 99516071190675) (lf 131954818023496) (lf 99516071190675) (lf 99516071190675)) (lf 32988906012708) (lf 6107619411) (lf 17249018041)) (node (lf 119859250946194) (lf 106115557187741) (lf 6376087635) (lf 9482770504547611443392))) (node (node (node (lf 4765048839) (lf 3277149) (lf 4765048839) (lf 4765048839)) (lf 810742502202318980) (lf 43435608825863) (lf 60480052543558)) (node (node (lf 18143082815497) (lf 136349911810076) (lf 18143082815497) (lf 18143082815497)) (lf 12819226767) (lf 14027448519) (lf 62129856946257)) (node (node (lf 7822230220957683957892) (lf 139652339056726) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 136902151184565) (lf 1098997070630109380) (lf 68727731888189)) (node (lf 103914386137229) (lf 9298023808194401697964) (lf 53332555702301) (lf 3244303))) (node (node (node (lf 13745036271621) (lf 3285391) (lf 13745036271621) (lf 13745036271621)) (lf 26940786647049) (lf 127007486173319) (lf 2039977)) (node (node (lf 3422724115) (lf 109963242962996) (lf 3422724115) (lf 3422724115)) (lf 62126769446953) (lf 62128917192781) (lf 2023669)) (node (lf 18143619768329) (lf 8254906427) (lf 9076798002144061571222) (lf 69827176546398)) (node (lf 6375858199) (lf 35738356260913) (lf 69825498701903) (lf 3162407)))) (node (node (node (node (lf 9798992004) (lf 3326269) (lf 9798992004) (lf 9798992004)) (lf 53330676293661) (lf 141300197728433) (lf 1843297)) (node (node (lf 92919001391241) (lf 131951059927056) (lf 92919001391241) (lf 92919001391241)) (lf 3020201997) (lf 1794253) (lf 16980484269)) (node (node (lf 46731190542357) (lf 116561118134336) (lf 46731190542357) (lf 46731190542357)) (lf 1466419) (lf 132506252353737) (lf 16980549813)) (node (lf 7969822190145161576584) (lf 68723839311925) (lf 123709622395033) (lf 141304358772929))) (node (node (node (lf 13221601413) (lf 3244363) (lf 13221601413) (lf 13221601413)) (lf 1008894837687255184) (lf 112713432342661) (lf 1153045214162190496)) (node (node (lf 918828892453707908) (lf 138548666662936) (lf 918828892453707908) (lf 918828892453707908)) (lf 7449485359) (lf 15906480269) (lf 140203907735783)) (node (node (lf 117110136283283) (lf 117661971955796) (lf 117110136283283) (lf 117110136283283)) (lf 103915996995749) (lf 14698586323) (lf 8389615707)) (node (lf 33537319477269) (lf 139100906021021) (lf 14967070875) (lf 3195139))) (node (node (node (lf 10134610055) (lf 3162467) (lf 10134610055) (lf 10134610055)) (lf 56627600613383) (lf 56630687948871) (lf 9076870067985174806694)) (node (node (lf 44533509529617) (lf 1376296) (lf 44533509529617) (lf 44533509529617)) (lf 1450033) (lf 16040714439) (lf 62129789829168)) (node (node (lf 1677910023) (lf 139653010145376) (lf 1677910023) (lf 1677910023)) (lf 136902151184537) (lf 1098995421161226388) (lf 68727664771132)) (node (lf 846764701413228684) (lf 69823350956091) (lf 68725718556701) (lf 3277077))) (node (node (node (lf 40134925950981) (lf 3187075) (lf 40134925950981) (lf 40134925950981)) (lf 26391030824968) (lf 44535120453701) (lf 16711753897)) (node (node (lf 3025491222364862709779) (lf 126455917625396) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 91882494582086001678942224) (lf 62127843385361) (lf 2007219)) (node (lf 13745371906056) (lf 12819341499) (lf 123709622509781) (lf 141304358756543)) (node (lf 1318945) (lf 292768064666468384) (lf 6376087639) (lf 3326247)))) (node (node (node (node (lf 2483101701) (lf 3178821) (lf 2483101701) (lf 2483101701)) (lf 53330676293649) (lf 9445602264933595545776) (lf 53332555735073)) (node (node (lf 7379454317793297612932) (lf 85772107743256) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 11879686309) (lf 5436448837) (lf 1957999)) (node (node (lf 29139004465157) (lf 131954281152576) (lf 29139004465157) (lf 29139004465157)) (lf 12550840499) (lf 8265082710607389065360) (lf 17114800375)) (node (lf 6107144219) (lf 33538661785629) (lf 8265118743802991411352) (lf 141304224686305))) (node (node (node (lf 7231862348606289805445) (lf 3178833) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1315075283132653572) (lf 14295867589) (lf 1941669)) (node (node (lf 96216999387271) (lf 1277980) (lf 96216999387271) (lf 96216999387271)) (lf 7449600047) (lf 6376005711) (lf 140203773452495)) (node (node (lf 99516071190661) (lf 136353669906516) (lf 99516071190661) (lf 99516071190661)) (lf 6936804533563976614036) (lf 14698569875) (lf 8255135803)) (node (lf 51131384569877) (lf 106115557073053) (lf 53332555816989) (lf 3293443))) (node (node (node (lf 13356032135) (lf 3178861) (lf 13356032135) (lf 13356032135)) (lf 127004935774343) (lf 12027736546106405347334) (lf 1892521)) (node (node (lf 2951695242168969035784) (lf 117659019165736) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 35737416622097) (lf 8781650092566125265038) (lf 9445818464107209818288)) (node (node (lf 5838659591) (lf 136355548954736) (lf 5838659591) (lf 5838659591)) (lf 1116994424494424216) (lf 52232641372183) (lf 1153060609606975724)) (node (lf 6375612443) (lf 8523341883) (lf 105181121517887267174711324) (lf 3244321))) (node (node (node (lf 40134926082057) (lf 3342715) (lf 40134926082057) (lf 40134926082057)) (lf 483373) (lf 43985364631620) (lf 68727060930605)) (node (node (lf 14161207443) (lf 139650057355316) (lf 14161207443) (lf 14161207443)) (lf 132504104607919) (lf 101553901283135817486237712) (lf 2056419)) (node (lf 101715094462613) (lf 16845889723) (lf 123709622509769) (lf 9445881521099733975230)) (node (lf 6509830173) (lf 35738289045536) (lf 8523604055) (lf 3260715)))) (node (node (node (node (lf 4630683653) (lf 3342661) (lf 4630683653) (lf 4630683653)) (lf 123705863938201) (lf 9445602263833815416992) (lf 436900847076114464)) (node (node (lf 86321394720901) (lf 105563317338136) (lf 86321394720901) (lf 86321394720901)) (lf 11611185293) (lf 7315497029) (lf 69826572574799)) (node (node (lf 83417800140907063963435012) (lf 116561655005256) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 33538661834789) (lf 1728595) (lf 17114783959)) (node (lf 120407060603027) (lf 95507501207548606221221916) (lf 6376104027) (lf 141303956250817))) (node (node (node (lf 4764803079) (lf 3277139) (lf 4764803079) (lf 4764803079)) (lf 12148088997) (lf 954875284611965060) (lf 1892455)) (node (node (lf 9346855575561) (lf 117658213859356) (lf 9346855575561) (lf 9346855575561)) (lf 11879702671) (lf 5302181903) (lf 1144046262788341966)) (node (node (lf 117108525670533) (lf 126458199326806) (lf 117108525670533) (lf 117108525670533)) (lf 9002857884217955877012) (lf 50583239802948) (lf 16980598971)) (node (lf 88521223397525) (lf 139100905971885) (lf 53332555767885) (lf 3211529))) (node (node (node (lf 22541129293831) (lf 3309933) (lf 22541129293831) (lf 22541129293831)) (lf 126455515504774) (lf 127008023060679) (lf 2040049)) (node (node (lf 7674638256168252850312) (lf 138549740404776) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62125695672361) (lf 62128917192783) (lf 811091)) (node (lf 117657878806662) (lf 4094124059) (lf 51682885550102) (lf 1139548161054703804)) (node (lf 6375858209) (lf 140200686117039) (lf 6510338139) (lf 3227941))) (node (node (node (lf 84122371432583) (lf 98965710602256) (lf 84122371432583) (lf 84122371432583)) (lf 1532077) (lf 14027399367) (lf 1639378441399271468)) (node (node (lf 15944596496403) (lf 1753174) (lf 15944596496403) (lf 15944596496403)) (lf 132504104607917) (lf 132506252353743) (lf 1859763)) (node (lf 101715631349909) (lf 35738222026805) (lf 136903762043033) (lf 141304359002361)) (node (lf 4362346513) (lf 141300197744829) (lf 123710025162959) (lf 3211569))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15624afc4490ab1 0xd024b0c44f0bc2 0x1daa19bc3370dde 0x14842ad49638e5a) (w 0xa7414f81c892cb 0x1d2c36d853e92cf 0xf741ef828292d3 0x25b636d876a92d7)) (q (w 0x25be042808d001d 0x1d724b8c4ad0155 0x157a3aec7610dd2 0x45419447618bca) (w 0x25d61a2833a92e7 0x181c2b149778766 0x1a643b449798e3e 0x1bcc37c877292f7))) (q (q (w 0x1cf4340875692fb 0x3cc0d0497f8e1a 0xdc40d341bf837e 0x156a4c0c1cb03a2) (w 0x4b400749838dc6 0x15443768548930b 0x1d5c37c854a8a93 0x1cec3ab45518e1a)) (q (w 0x15024c4c70d130f 0x1c7c2b3498b8a42 0x49c09b800e931b 0x2646396874e931f) (w 0x15962b286f30ad5 0x15322b5c5ff08b6 0xca24c9c1430866 0x5443b04995821a)))) (q (q (q (w 0x97e161825e8ec3 0x261e381877f130d 0x265e478868111e9 0x26663ca87931225) (w 0x26644a687a11235 0x266e37887569333 0x26761a4834511a1 0x267e2c58593123d)) (q (w 0x267c4948589126d 0x22842c388a2933f 0x1d6a2c3c99f115a 0x152a4d0c73b0f0a) (w 0x1a044c449a38276 0x235446e88e111be 0x2696438882c91ab 0x1d6a42ec86710b9))) (q (q (w 0x1c3c4d049a78e76 0x1e3c31449a9876a 0x24342c4890e9357 0x26be1a688ce935b) (w 0x26ce44e89b191f2 0x1ca24dac45f0ad1 0x1b6c3b349b78e06 0x151a4ddc5591373)) (q (w 0x163c48949bd8856 0x1cec3ac49bf921a 0x268e38a89a29383 0x270e47d858911f9) (w 0x22f24e2c783134d 0xcea4e3c8b50276 0xbec14149c98dea 0x239c2c988f29397))))) (q (q (q (q (w 0x22e41a688b2939b 0x27462158548939f 0x23024e9c50f0c5d 0x23f24eac8bb0b1e) (w 0x24da4ebc8e30276 0x1d72479c8f30276 0x1c3449b49d98d02 0xd3446649db8e06)) (q (w 0x23a24cec99d11ca 0x4ec49d49dd8e1a 0x1c3c4ee49df91ee 0x23c409d893493bb) (w 0x1fe4426883293c3 0x1ca24f1c27b0916 0x4bc00749e58e36 0x12fc26189ba93cf))) (q (q (w 0x26ee18284168987 0x1d6a4f4c461001d 0x27b638789eb876a 0x1fee13d87bb0ff5) (w 0x105a4f7c52d0a95 0x1c3c3ad49f192d6 0x1cfc14149f38782 0x4cc09a88e893eb)) (q (w 0x1c342a548e9938e 0x238c1a488ce938f 0x27e614b828293ef 0x15224fdc6870eb9) (w 0x23924fec42b025a 0x244a4ffc8ed0456 0x622500c21f043a 0x1ccc3b54a03843e)))) (q (q (q (w 0x281e39e85b0940b 0x9ea504c6e30a85 0x1c5c39447f98ff2 0x14dc0cf85b09417) (w 0x14de0ac800e833f 0x4cc0c84a0d82b6 0xeec20f4a0f843a 0x50c4f34a11843a)) (q (w 0x284e21b849293cf 0x153250ac5c90e9d 0x4a40074a178862 0x2440c44a198272) (w 0x2876048818e9437 0x227450fc34b11c5 0x288e21b85469443 0x28960988125001d))) (q (q (w 0xca2513c1310321 0x3c40074a298dc6 0x28b6101861c9457 0x1aa424589a510c5) (w 0x28be1ea83f6934b 0x1cec3b94a318406 0x28d603a88789467 0x1fd451bc86d0f61)) (q (w 0x205c2144a39800e 0x28ee245882b0f5a 0x28f61d683bf0505 0x122c0038a37105d) (w 0x28fe2f18558946f 0xce2520c5eb0c41 0xf0c1414a438486 0x1eec3dc4a45875e)))))) (q (q (q (q (q (w 0x1eee10183f68f73 0x291e3d68817084d 0x1daa524c48b1056 0x1d2a525c3cb0e56) (w 0x1b7c2a14a4d8e5a 0x170c08d8540949f 0x294e346849294a3 0xa0a52ac4eb0c45)) (q (w 0x19dc3a64a578e86 0x7f40a8817094b3 0x29760a4817094b7 0x22d252fc4f10c41) (w 0x1ec40034a61821e 0x1b8c2a047b18f66 0xaec20d47b38656 0x17ac30e4a638586))) (q (q (w 0x299e1be874e94cb 0x1d3a534c07102e1 0x1fec4354a6b871e 0x29be0a4816c94db) (w 0x19f2538c49f0e95 0x122c41587ad10ae 0x29d608a88e294e7 0x1da253bc319001d)) (q (w 0x13ac23d4a798796 0x9ea53ec07714f7 0x91453b4a399472 0x19cc3a54a778676) (w 0x45436e832894ff 0x11da535ca6b071e 0x1fd413d4a8189d6 0x2a0e1e5877c8feb)))) (q (q (q (w 0x2a162a086db0e95 0x122a543c07708f1 0xe94141482f905e 0xef41d582829513) (w 0x2a2e36d874e8757 0xa741234a8d8a7e 0x2a46504832a951f 0xcaa549c29d0675)) (q (w 0x4545304a95822a 0x13ac278888494c3 0x2a6604f81d0952f 0x22e254dc1fd1481) (w 0x1daa54ec2150412 0x16fc29f4a9f8dba 0x1eb43d580069543 0x1c52387aa8f5b))) (q (q (w 0x291e2e1861c8f57 0x23e2551c1fd02e1 0x1cec3ba4aa58f2a 0x2aa62e188b6954f) (w 0x7bc555c15102d9 0x2abe0368172955b 0x251a558c3d507e5 0xac0074ab38bca)) (q (w 0x2ade298800e956b 0x5ca55cc035001d 0x17943104abb8222 0x2afe36e874e957b) (w 0x17644c64ac18652 0x2b16275892c9587 0x151a563c30101b9 0x178c4704ac98862))))) (q (q (q (q (w 0x21c06d4acb91ae 0x3642558514959b 0x297c4404acf81be 0x2b4e08d832895a3) (w 0x159a56aca6d0d51 0xe643a64ad78a5a 0x17945164ad98cee 0x2b3604f8acc95b7)) (q (w 0x6421e3c371078d 0xec45444add8126 0x2b7e122833c9513 0x150a570c6a10ecd) (w 0x10842a44ae38db6 0x2b9e33986ce95cb 0x1532574c1fb02e1 0x81c1fc4aeb8a5a))) (q (q (w 0xf543b54aed872a 0x173c4c54aef8bee 0x2bce03b826c95e3 0x2bd622485f70abd) (w 0x157457bc6df0c8d 0x106417a8a8895f3 0x43c45b4afb883a 0x1d6431b833895fb)) (q (w 0x1ca437886f515ff 0xbf44b54b018e12 0x2792581c419083e 0x1bfc31e49e58af2) (w 0x1bec14b8338960b 0x1502583c29b0eb2 0x1a643b34b098b9e 0x6540cb89e29617)))) (q (q (q (w 0x1c1c2c18728832f 0x2c3e05181d0961b 0x2792588c6b90505 0x2c563848b138f42) (w 0x158a58bc5ff0ac5 0xcda58cc5330bf6 0x221214bc41f052e 0xa0a58dc07700e2)) (q (w 0x107a58ec3a7076e 0x199447d4b1f844a 0x1a9435389e29643 0x2c9636f864a9647) (w 0xcf2593c7050e51 0x2ca609b81910052 0x191a595c2f70839 0x173c3a74b2d8db2))) (q (q (w 0x2cc6282862e965f 0x1d9a599c3b51601 0x13fc3164b358e5a 0x13fc2ff862c966f) (w 0x2cee2fd86289673 0x153259ec08d144d 0x110432746398c72 0x2d060998336967f)) (q (w 0xcea15dc2bb0839 0x3f43ad8b438df6 0x11242af4b458a86 0x2d262e78990968f) (w 0xcda56bc56f15ad 0x18f25a5c0270052 0x14c12d4b4d8ce6 0x1a043ac425b8586))))))) (q (q (q (q (q (q (w 0x24d434c8932969f 0x2504224892696a3 0x27e615e89f896a7 0x107c19d8341062e) (w 0x2d5609d854c8683 0x19c25abc6991669 0x1bfc19c4b598c9e 0x108423e4b5b8dd6)) (q (w 0x2d7e277847c96bb 0x2d8637586ff0679 0x2d8e38a852d16a9 0x18ba5b2c2c10ee9) (w 0x1ee40034b678952 0x2da603a847c8f73 0x193256fc71315bd 0x11042ac4b6b8892))) (q (q (w 0xcf25b7c05916db 0x18044c64a939526 0x2dce34c86ce96e3 0x2dd617382e5111d) (w 0x2dde339872b0ebd 0x1dd25bcc72d15dd 0x197c4824b7b94ae 0xee41d4828296fb)) (q (w 0x2e06385875896ff 0x245a5c1c11b1611 0x1d5a5c2c88305d2 0x1cb43b44b878c6a) (w 0x2e2e38289e49713 0x2e364848395116d 0x1dec3bb86b314ad 0x2e4633a8a48971f)))) (q (q (q (w 0x2e4e1d882ff083d 0x1d5c5cac6f70c79 0xed41a08418972f 0x1de4378877a8683) (w 0x1dee18c815e8ef3 0x25c25ccc5f712c5 0x15dc2b54971805e 0x2d8e2ba8b628ad7)) (q (w 0x283a4bbc13312ed 0x86c5664a0f868a 0x2d5638a8b54959b 0x2e5a5cdc15115e9) (w 0xefc5834b978e16 0x130e2f984c2960f 0x1a5a2c70f1689 0x1ebc00347b78f6e))) (q (q (w 0x1e3da80068f5f 0x9ea3dac7f104f5 0x1fdc13d47f18fe6 0x1fce401831484f7) (w 0x122a18ac8050629 0x20b424547f79056 0x2016418848a9007 0x122a415c8330915)) (q (w 0x20fc295448b906a 0x20b642886308a57 0x18c2418c8550c61 0x213c318483390a6) (w 0x20d643987388c63 0x1ce241fc8770e71 0x21bc3f3473990ea 0x208643788208fcf))))) (q (q (q (q (w 0x1fda3dac86f0f69 0x21bc31847f790de 0x1f7643887dc8c63 0x2162421c8711085) (w 0x21c43d7484f90e2 0x1fc643887f08f5f 0x1f02401c8711005 0x21b43ef47c190da)) (q (w 0x1fae43687ea8fbf 0x209240cc86d1031 0x21b43f9482590da 0x20b6436882c8fe7) (w 0x206a3f0c8670fc1 0x219c003481b90ce 0x9ee433827a800f 0x1f22402c8671009))) (q (q (w 0x213440e47c9909a 0x209e4268826903b 0x212241dc84d1075 0x21343db4849909a) (w 0x20ae426882a8f6f 0x1f923e5c8150f95 0x20543ea47e5902a 0x1fbe40a87ee8fab)) (q (w 0x1f423e1c8150f85 0x205440747d1902a 0x1f6640a87d8901f 0xcaa40ac70f160d) (w 0x2d343a9484d8dc2 0x214e301849290a3 0x21561c6838f1191 0x216618983111471)))) (q (q (q (w 0x219e1968329046a 0x1d6a429c5fd10a5 0xc6419e486d8542 0xe341fc486f847e) (w 0x21ce08d854290e3 0x2ac243ac139001d 0x11244774877871a 0xb241f04b0791ce)) (q (w 0x2e7639d8a330eee 0x14a45cfc44b0f61 0x20aa5d0c55b0abe 0x242a5d1c5f50bde) (w 0x13fc3124ba587aa 0x2ea655b89a2974f 0x10725d5c4ef0da9 0x10842a74bad87be))) (q (q (w 0x2ec610a8a54975f 0x2ece15e82c701b1 0x2ed62928523146d 0x15b25dbc4eb08f9) (w 0x28241944bb98bb2 0x1d6c14d89f49413 0x15cc394429b8eba 0x28e24fac71b0e0e)) (q (w 0x1dda5ddc24d049e 0xbd41414bbd8e76 0xf2c20a4bbf85fa 0x28162ee8a049783) (w 0x2f0e26f84e70915 0x18725e2c10b02e5 0x17643b94bc78bbe 0xb9c1fc4bc98d2e)))))) (q (q (q (q (q (w 0x220411088b69797 0x20ac42f867e979b 0x2f462918540979f 0x14fa537c1ef14dd) (w 0x177430e4bd38b66 0x2ef25ebc5b317ab 0x16cc5e34bd98e3e 0x40c0a5816c97b7)) (q (w 0x2f7e302849297bb 0x202a5f0c73f0eb5 0x2f961d18be384f6 0x2f525f3c0070f9d) (w 0x12b40574bd58b6e 0x1c3c0a0854a97d3 0x2fb622d897897d7 0x1d9a5f7c0ff0f6d))) (q (q (w 0x2240704b7796ee 0x19cc3664bf1813e 0x2fd6273862297e7 0x5c25fbc3d70ed5) (w 0x5c25fcc061029e 0x1a643664bfb80ee 0x2ffe2e0862297fb 0x30063da8807073d)) (q (w 0x3f42a54c0386c2 0x1d4c601874a980b 0x301e1e5841a9807 0xe24604c7310e9d) (w 0x303638f877c9817 0x1da24c9c7151325 0x1db2607c2ab055e 0x1ff2608c2ab055e)))) (q (q (q (w 0x30561788c138f6a 0x13dc60bc7f7106d 0x1c8422f85629833 0x30763c08a329837) (w 0x2f6260fc4ed1219 0xa243a94c218f02 0x30961c18c089847 0x192a091cbe70245)) (q (w 0x44c0b94be7808a 0x13043234c2780d6 0xecc4644c298976 0x10c5f34c2b876a) (w 0x30b60cd81ea97cf 0x30be3878a3d067d 0x2412618c4db105d 0x30d647c8c338f32))) (q (q (w 0x3fc2eb4c379212 0x20143d888470206 0x1bec3ad4c39905e 0x1c3c1da8c3b867e) (w 0xf3c39a876a987b 0x1e043c28916987f 0x24743cc895a9883 0x1e344ae4c419882)) (q (w 0x310662089591236 0x1de261dc70f1875 0x14b42a74c438d5e 0x311e1c081b8988b) (w 0x1d5a624c37d07e5 0x1dc23d4c4b8ce6 0x188425c8766989b 0xf3c1f94c4f8bce))))) (q (q (q (q (w 0x314e072812298a3 0x31561c183cd07e5 0x9aa616c2ad1859 0xa2c6114c57803a) (w 0x14b42b889b49847 0x14b40a0854e98b3 0x31761e883f698b7 0x270262fc7350ed1)) (q (w 0x318638783bf0d12 0x318e3878781134d 0x319624b849b12d1 0x3142633c29314e5) (w 0xb6c3fc4c518706 0x4bc50b4c6985a2 0x14b42b64c6b8e2a 0x31be61f89e298db))) (q (q (w 0x2e3a638c5230a7d 0x2dea639c78d12d6 0x1e3417f82f712d6 0x31d643486a896f7) (w 0x306e2b8852d1835 0x1d6263bc00d0179 0x1540ae4c798e7e 0x309c3d84c7b8ac6)) (q (w 0x11e25fccbf917ba 0x17744154c7d8842 0x17744174c7f8bce 0x148c5e94c818bce) (w 0x14b42b9854a97a7 0x32163bf89c09907 0x1872643c1e702e1 0x172430e4c898b82)))) (q (q (q (w 0xbfc17b82829917 0x3186630896a991b 0x1162647c6fb0679 0x11042b64c919046) (w 0x17044844c938292 0x116e22d8492992b 0xfe24c9c52d1325 0xb243604c978726)) (q (w 0x326e5ec8a331933 0x22421785070905 0x10be29a800e8113 0x1dd264ec0a503a1) (w 0x1a1c4c44c9f8d66 0x299e3958a669943 0x2c2262ec2d718b9 0x30a43104ca3821e))) (q (q (w 0x329602384549853 0x329e213881d10bd 0x12d43234ca98cfa 0x30a66148cab8972) (w 0x1882656c2e107f1 0x18142b14caf8bd2 0x1df434b86489963 0x32ce3a7872b0db2)) (q (w 0x11aa65ac38f0e99 0x15fc3944cb7899e 0x13ac30c4cb98e36 0x37c01280ae9977) (w 0x83c5234cbd81ba 0x24405780e0997f 0x330e27d862c9983 0x282a4dbc793136d)))))))) (q (q (q (q (q (q (q (w 0x2140074cc58f0e 0x23409b8190998f 0x25ac1d882969993 0x1c3c1a042978f1e) (w 0x1d5a665c79b0683 0x333e3408ccd8f2e 0x334638e86af16f5 0x15a42ff804d08d5)) (q (w 0x1e845c54cd38ace 0x16443828cc49717 0x282e3c48a0a8e0b 0x2a9a66ac7110a99) (w 0x13ac3104cd78f0a 0x336e043819099b3 0x1e543944cdd8262 0x1c4c4bb4cdf8e06))) (q (q (w 0x33862108b4c92ef 0x338e2b384cd08d5 0x339638d85350ad2 0x339e34d84450c8d) (w 0x17ac674c6990ed9 0x25ac20c4ceb87aa 0x63a677cb9319db 0x2cca678c07f02b6)) (q (w 0x12c0c84b338f2a 0x104419b4cf38316 0xd601580350322 0x153a592cb2512bd) (w 0x1c043af8cf58c76 0x33e619d8cf78df6 0x3a67dc6370eb1 0x80c55e4cfd8262)))) (q (q (q (w 0x3406296856899ff 0x1522095c12b001d 0xeec4d04d038862 0x27d63ca89f49a0b) (w 0x1ee2683c69f0ecd 0x2e84684c14d02a6 0x1312685c82f0916 0x1a7c22184c38986)) (q (w 0x34363ef882e898b 0x2ef2687c52d0a8d 0xec45214d118e2e 0x2b262c08ac89487) (w 0x27ba689c5811a05 0x1cc5af4d158ade 0x4ae09e812a9a2f 0x34662da85db0c39))) (q (q (w 0x346e1c98c2307f1 0x15dc68ec50f0c59 0x167c2d385409a3f 0x348e3cc89d89a43) (w 0x107c20c837513f1 0x349e3d086289a4b 0x34a62a380330a95 0x8243114d2b8e0e)) (q (w 0xcec18c8ab89a5b 0x4340b64ab9866e 0x2ae655c854e9a5f 0x1de2698c5e3197d) (w 0x80452f4d338d66 0x34de388854a9a6b 0xcfa69cc5851345 0x15dc3124b05960a))))) (q (q (q (q (w 0x1c2c3ad4d3b8a1e 0x4fc21985489a7b 0x3506289862a9a7f 0x350e1a4823f066d) (w 0x351638e86af0ee5 0x26026a3c4d90c4d 0x1c2c3ab40a7814e 0x352e39d8d498d02)) (q (w 0x1ac46a6c6030ef1 0x21be389886e9a9f 0x57a6a8c5e50c39 0x8740d14d538aa6) (w 0x355639085688347 0x26d26abc3bb0eb9 0xeec3ad49b58e42 0x356e3c2870b1ab3))) (q (q (w 0xcda692cd25066d 0x1d7a6aec23f0686 0xee43ac4d5f8e1a 0x1d66347870b0e76) (w 0x6226b0c68d0ebd 0x9609881d1004a 0x18b26b1c79313e5 0x13342b44d658a02)) (q (w 0x8ac0c544cd8ace 0x159a6b3c34f0b22 0xcea6b4c71b0ae6 0x1a343ae4d6b8696) (w 0x35be1a3833a9adb 0x34426b8c34f1971 0x7f430e4d118efe 0x35d617283f69ae7)))) (q (q (q (w 0x1dda6b5c7091ad5 0xfda1bcc37906ea 0x8943154d7783f6 0xde429981a69af3) (w 0x158c02a85669af7 0x35fe23285649afb 0x1c6c29685731af9 0x360e11f833c9b03)) (q (w 0x361626c85d90c49 0x361e2a886350a91 0x1dda6c4c07302e1 0x1c5c64cc7731932) (w 0x35be3848d6e9b17 0x26f250bc711142d 0x14b42b88d8d8e1a 0x1c3409a854a9b1f))) (q (q (w 0x364e29685751b23 0x35726cac3450681 0x1be46be4d97876a 0x2d9c3ae4d998de2) (w 0x366e115862896cf 0x81c1f94d9d8f36 0x6241a281469b3f 0x14143134da1831e)) (q (w 0x369634c8b889b47 0x340a6d3c1fb07e5 0x14d407d4d038276 0x36a60ac81270632) (w 0x152a6d5c6010c49 0x1a0463c4dad8a62 0x35fe0ad8d7e98f3 0x3f40c44daf8bfe)))))) (q (q (q (q (q (w 0x36ce15186949b63 0x281a6dac531142d 0x1e6c4f54a078bf6 0x2d3e3858b4e93d7) (w 0x16c26dbc70d1a09 0x1de26dcc5fd0e82 0x1d5a6ddc4c90996 0x129c25485470df2)) (q (w 0x2342414dbd8e1a 0x29661c98a589b7f 0x370617584ef0da5 0x1b4a6e1c5331af9) (w 0x14d44da4dc585ce 0x371e05280e0936b 0x2d3a6e4c3c113b1 0xfca6e5c73b0782))) (q (q (w 0x11ac2b14dcd841e 0x87409981cc9b9f 0x340e2c48d029ba3 0x27ba6e9c20307e5) (w 0x343a4f7c13b0aea 0x7fc5174d0f8862 0x375e29985669bab 0x36d26ecc1f71915)) (q (w 0x2140c74db58252 0x37762fb85589bb7 0x1d5a6efc79713b1 0x1c2c39d86810f02) (w 0x1c0c3bf87289bc3 0x379638685469bc7 0xcf26f3c7831311 0x1d726f4c13b0e2a)))) (q (q (q (w 0x123c3054deb86de 0x21de0fa88768c17 0xcf26f6c2e507dd 0x37be389823f024e) (w 0x37c62c78093031d 0xfe26f9c7eb04a5 0xa7c1234df58406 0x13e441d87ec9bef)) (q (w 0x37ee1c783f29bf3 0x15942b38469085d 0xc5c19c442f8e42 0xbcc4e54dfd847e) (w 0x128c2cf848a9397 0x31663908c589bff 0x942700c3c11171 0x380e323864b056a))) (q (q (w 0x13943a5849d08ed 0x59c3104e058cea 0x1e643ae416788f6 0x4743dc4e078776) (w 0x17045464e098212 0x281e2998a069c17 0x383627d85050925 0x1d5c150836f0505)) (q (w 0x7c46974e0f8eb6 0xc401382729c23 0x216642c83289c27 0x32c2687c7111a1d) (w 0x2852658c71f0a66 0x38563968a158736 0x188270bc3990e9d 0x18f270cc4ed0402))))) (q (q (q (q (w 0xa443a946918d22 0xb2c26a86c09c37 0xe6470d83268597 0x387625a84569c37) (w 0x17dc1ea896d0ab5 0x296e03b8a5a9c3f 0x264a710c5911989 0x54470f49938ae2)) (q (w 0x38960fa83f29c47 0x156a713c22901bd 0x1c40b949b99372 0x38ae380833c9c53) (w 0x38b62968571142d 0x38be357871d154d 0x1d7a718c13b1ab9 0x1b541fc867306fa))) (q (q (w 0x85e17584f1042e 0x32e2719c49f08ed 0x1d9a65cc7090696 0x262a71ac72d0bc6) (w 0x19f43a64e378b82 0x38ee27686229c73 0x37f2635c53118d5 0x37f61a18713074a)) (q (w 0x186271ec20502e5 0x25ac5954e3f88de 0x2cae6778b931512 0x1b325c9c083030d) (w 0x1c442a74cef8d2e 0x7f46a84e418862 0x274e2c789d29c87 0x2b72722c7971a91)))) (q (q (q (w 0x24c2ca4add8b1e 0x2fd2723c18b030e 0x1e045a74e498b7e 0x109c40d880a9c97) (w 0x1be42a74e4d8742 0x39463598b7e9c9f 0x18ba729c0930311 0x12642eb44c98992)) (q (w 0x12d436d8a3e9cab 0xd3c66f4e57989e 0x3966300862899bf 0x396e1a6808b0321) (w 0x18b24dac1591369 0x152a72ec2290a26 0x397e296870d0ade 0x2fc2730c3bb13f5))) (q (q (w 0x36ca5f8c2230a22 0x1c0c6424db3895e 0x320e3838c82990b 0x1d626b4c52d1ad1) (w 0x1e0471747598f0a 0x378e38b8de29c5f 0x36d2687c5711a1d 0x1c544f74db58b12)) (q (w 0x26d62be89b493df 0x316a730c7991cc1 0x1c445644c5b8e2a 0x31e63858c789593) (w 0x372a4f5c70f13d5 0xecc6e84dcb8f02 0x37be1a48dee9ba3 0x3172672c00d19c9))))))) (q (q (q (q (q (q (w 0x1c7c64d4c5d83fe 0xce01980349937 0x318201ac78d1655 0x1bcc6bd4b2b8f1a) (w 0x2ae638a8ab898c3 0x1882262c5f30989 0x123428d4d7b8bc6 0xc646f7451b8a3a)) (q (w 0x37be3bf89a68a3b 0x3182019c3450065 0x172c63240f981f2 0x131626e84c498c3) (w 0x31962d985bf0915 0x33d25f7c10b17dd 0x1d6c3ae8c3b0df2 0x33d60a083c11877))) (q (q (w 0x28d658d8a351141 0x2c6e127806104d5 0x3502731c7831465 0x1cf44f94d418f16) (w 0x14a40a6855c9ccb 0x11243234e678892 0x11dc28f8bae9cd3 0xefc3ae4baf8ab2)) (q (w 0x15ec72e43bf8d12 0x1b7c2a04e6b8c02 0x39be0a6855a9cdb 0x1cdc0cc81e506d9) (w 0x39c62278a368333 0x15b2739c4490ab9 0x14fa73ac71f0a66 0x1eac73bc48b0b72)))) (q (q (q (w 0x29c429f4e798f72 0x1f3408f4e7b8b96 0xd247234e7d8f5a 0x3a0614382389cff) (w 0x62a66dc13719b5 0x642741c159024e 0x9ca742c5850456 0x198c6d942c5858a)) (q (w 0xed421e863d006e 0x22c11e833716c2 0x36ce1a2813b0e2a 0x224a559c5eb1565) (w 0x9ca743c87b0b92 0x14740074e89847e 0x3a22745c0830a3b 0x95428e4e89868a))) (q (q (w 0x2a246d98e8b1d12 0x147671883a51396 0x36ce0fb820110f5 0x2c4638e8b110c9d) (w 0x38c627884ed124d 0x28ca264c4c90c51 0x18042b64e898efe 0x14243154e8d8e3e)) (q (w 0xaa415a86d29d1f 0x341e36d8d069d23 0x18aa749c56f1bc9 0x2f3a74ac4fb0c06) (w 0x3a5e36686d30516 0x32b2295c5a70a55 0x15c2b245a78422 0x1342b24cad80a6))))) (q (q (q (q (w 0x117c58c4e998096 0x17b43b34e9b8e42 0x17dc4dc4e9d8e66 0x17bc2ad4e9f82a2) (w 0x20a422b4ea182a2 0x25ce18889729d47 0x3a9628585010925 0x2ba2753c68f0ead)) (q (w 0x126430e4ae982a2 0x136c4f14ea98c42 0x369e1ea8da69d57 0x250e45685751285) (w 0x250c2b9858b1149 0x3ab638c89029287 0x3954757c805108d 0x3ac63f682509cab))) (q (q (w 0x2192759c44d0c95 0x12f422586a90f62 0x278a75ac95f147e 0x3aa475bcc1905c2) (w 0x2d40f54eb98c42 0x3af60ab855a9d77 0x122a75fc3d51ba5 0x1eb43de4ec19c12)) (q (w 0x1f8a762c07d1d87 0x30b2763c2370f6e 0x1edc3d887f90fa6 0x3b2638b890a985b) (w 0x9463fa87eb04a1 0x26da765c5f30ed9 0x13ac3694ecd8af2 0x20d42f1876c9d9f)))) (q (q (q (w 0x20c0c74ed18dca 0x1c5c38c89549da7 0x136c22184769dab 0x3b661078c8a9daf) (w 0x292258fcb1d163d 0x88420d4edb89d6 0x3b7e3ac896a9dbb 0x2d32728ce5119ad)) (q (w 0x22f2377c6ff0dde 0x18ba5a6c115021a 0x742770c22b0af6 0x622771c2a30542) (w 0x174a772c15b1d32 0x3b1a773c7f71082 0x3b1e1938329003a 0x21c5df80a101b1))) (q (q (w 0x33261a28cc88143 0x3ba62f984430ab1 0x11242258e091061 0x3bb60fd8aaa9dd7) (w 0x3bbe13e82810789 0x39f2778c14f0f61 0x176c4174ef381ca 0xabc3544ef58bc2)) (q (w 0x173c08d8ac09def 0xa8e15180ac9df3 0x28da569c38d15a5 0x17045164efb8846) (w 0x3bfe2c485489dfb 0x2cfa780c4330272 0x5442ad4b3f8492 0x1c045aa4f038bee)))))) (q (q (q (q (q (w 0x20bc41284569e0b 0x3c26416882e9e0f 0x3c2e0c780f10321 0x834786c5c30c45) (w 0x3c460fc81709e1f 0x373a789c11502dd 0x3c5638d8d810a5a 0x1fe278bc67713c5)) (q (w 0x4e47424f19870e 0x3c6e22484769d0b 0x2d7278ec71d0ee9 0x1ee47514f1f80ee) (w 0x3c8629486e49d47 0x335a791c82d0dc9 0x7d45174f258e3a 0x564094818c9e4f))) (q (q (w 0x86c51281889e53 0x3cb60fd8a2e9e57 0x34a2749c52d1d25 0x1fea797c70d0a5a) (w 0x2eea798c37f0716 0x373a799c3110626 0x1ee44144f359afa 0x3ce611a826e9e6f)) (q (w 0x1ea592c4491649 0xa341fc4ec39d86 0x3cf610a83f69e77 0x1d2a79fc7df0fe9) (w 0x2ba27a0c72f0b72 0x5246d84f4380ee 0x36c629089650a82 0xce27a2c1ef07ed)))) (q (q (q (w 0x9ba7a3c6e70dea 0x2eec1344f4980ee 0x3d3602b846a9e97 0xfe27a7c69d13c5) (w 0x1cb43a64f51864a 0x11240b3855e9ea7 0xe3c75f416789d6 0x380c3db87ec9eab)) (q (w 0x3d662da8b229eaf 0x19227adc2310659 0x1b7c7344f5d84c6 0x178c30c4f5f92be) (w 0x4d40c54f6189d6 0x3d9627286d49ec7 0x11aa7b3c07f031d 0xf546d24f6980a2))) (q (q (w 0x3db601882469ed7 0xc9a7b7c101146d 0x1a943b34f718622 0x16e46384f738bce) (w 0x3dd63da885698e3 0x13e27bbc64504d5 0x12743114c17982e 0x28227bcc4e308fa)) (q (w 0xf3c62f4f7b822a 0x12d468385589efb 0x3dfe5fc87f49a0f 0xd5a7c0cbf9105d) (w 0x1dc23e4f83863a 0x3e1e28886269f0b 0xfc27c4c2b104d9 0x3e361e58f8b85ce))))) (q (q (q (q (w 0x1d2a6bbc3cb1aed 0x9aa7c7c72f0b3e 0xe1c3a64f91846a 0x1a843fa4f938e62) (w 0x3e5e17183f09f2b 0x1b327ccc6991d3d 0x2f0c7cdc6d30516 0x1f063e087f49f3b)) (q (w 0x1b326fdc2151bf5 0xc441b64f9f8946 0x3e8e2df86229f43 0x1b327d2c4990da9) (w 0x3e9e33a874b0932 0x3ea625b84bb08ed 0xf3e1e983cf0ff1 0x39ea7d5cb2d12f5))) (q (q (w 0x12f42454fad8a42 0x3ec63cd8d569f5f 0x19227d9c1331cfd 0x1a645858fb58db2) (w 0x3ee625c89e29f6f 0x18827ddc07508f5 0xdf46a14fbd9b66 0xac415b86489f7f)) (q (w 0x3f0e0fb8a469f83 0x3d8a7e2c2930da9 0x1b8c5284f63843a 0x11a43274fc795a6) (w 0x3f2e23084829f93 0x1b4a7e6c11d0f61 0x54c0b74fcf897a 0x11c1364fd180c2)))) (q (q (q (w 0x3f5622b803f1fa7 0x3f5e26084b70da5 0x3f661fc8391079d 0x15647edc0451de5) (w 0x3f3a7eec52112ca 0x1ee44148fd51c3a 0x14844b28559008a 0x3f7e3c18bbc9f9f)) (q (w 0x9a40b48f3b0471 0x19d436a4f3b84da 0xf3c7654fe198c2 0x3b2e2138a49103a) (w 0xc541b1835d07e1 0x207c2138e769fc7 0x3f962d186e49cef 0x17527f3c4bd1669))) (q (q (w 0x17527f4c805108e 0x1847e94feb8912 0x3f4e68487b90aba 0x3fb62dc872f0e9d) (w 0x20ba7f7c59f1871 0x3aa430e84b50b66 0x3fc629086210ab2 0xc52700c3b51c01)) (q (w 0xaa4129436386c6 0x9ba7f9c26b04de 0x11c1354ff580e2 0x54c030855d1fef) (w 0x3fee42085d49ff3 0x3ff611c82770629 0x3ffe3af872b0ecd 0x256c6e4c7971b91))))))))) (q (q (q (q (q (q (q (q (w 0x372c4855001929e 0x38e26e5c8b7120a 0x278c42b90038e62 0x1d32802c5b90fee) (w 0x9d412950078e62 0x3fcc740823904da 0x402e3f78ff2a013 0x403632284bd0916)) (q (w 0x2592807c78f1201 0x12dc245501182a2 0x53468487ab189a 0x40147fd50138aae) (w 0x1ac5244ffb8fee 0x15740b784bb00ee 0x150c690849d02a2 0x405680885210a82))) (q (q (w 0x3fe2801c3832005 0x1f947e987b91d02 0x1c4c1e089c49fa7 0x22e4489891b123a) (w 0xf0439d88caa02f 0x7a280cc9d91a92 0x2d41e683f306be 0x1b9280dc2d118d2)) (q (w 0xd6c32187398e72 0xfe41fb8f3b1fc6 0x1edc75187e32036 0x2fe403080710f8e) (w 0x3e1480b81fb15d2 0x43c24585cb0932 0x44c0818fd30aba 0x17dc29e8521063a)))) (q (q (q (w 0x157425d859f0bca 0x148480a81512022 0x1fa43f19008a03b 0x1df280fc7af0f6e) (w 0x3a047ea4cef99de 0x1eb43f084531ff2 0x3f4c41488071016 0x245c14486d49017)) (q (w 0x1d4c3308731073e 0x243440590171cf6 0x122c2118497093e 0x14fc18e8fd30aba) (w 0x232a1cfc5211d42 0x20fa405c95d2002 0x190c5dd86e51a36 0xfdc79d8fe306b6))) (q (q (w 0x1c4750901b07f2 0x3f4c0fd8bf90f8e 0x18475187b70fc6 0x40c08985210aba) (w 0xe7c5748077063a 0x43c80e85e50bee 0x12ec80a81030226 0x404429081510aba)) (q (w 0x24244d4890a873f 0x3f4c24585cb1e77 0x44c2908ea1063a 0x3a041364fe38206) (w 0x308c6014ff984d6 0x2412601c6d505aa 0x405e47d90018cc2 0xf9418e8f3b1806))))) (q (q (q (q (w 0x207c2138497093e 0x148429f831d1fa6 0x406e211848a9807 0x3a847f1853f1806) (w 0x157425d810f0bee 0xc7408981031fa6 0x40540a8839f0a42 0x11c43d5439fa022)) (q (w 0x11c45244c038032 0x15740b784bb0032 0x12744b28d211fa7 0x54429085410a86) (w 0x40565858ea29fc7 0xfda1cfc39f119d 0x3f6661f8c691fb2 0x1db25f1cbe30741))) (q (q (w 0x19147f9501d8c8a 0x2cd425e89e2a043 0x409622789e2a047 0x34847e890131fa5) (w 0x14842a08543093a 0x13ec2494fd3a022 0x18a4346873d0b32 0xeec385875b0c56)) (q (w 0x404e112879b1f62 0x3f4e1cf8a751fa5 0x13043f486471fe5 0x9bc15489e30fe2) (w 0x7740b7502784d6 0x3f4c089806b184e 0x1fbc8104fd3a022 0x3a5e135848b1d2e)))) (q (q (q (w 0x3eba810c2150c45 0xf3c3b5876d0b46 0xadc8114faf8f6e 0x3f8a811cb3512c6) (w 0x3f4c4668fe3822a 0x1e5c4e9439f873e 0x40ae32086e4a053 0x12242d18e9d08ae)) (q (w 0x4024105807aa05b 0x29242ea844f1fb2 0x1f943e18845205a 0x207440c87e71042) (w 0x109c0758817103e 0x1564022849d0f56 0x1f6c3f590088f87 0x94a410c7f7105e))) (q (q (w 0x1eaa422c2690c8a 0x1fbc804502f82aa 0x11c42248820a063 0x17f424950338886) (w 0x11c42249008a06b 0x122c3f787e51492 0x847bb8f06a06f 0x12f481b84250032)) (q (w 0x40c281cc5b9166a 0x40c631888310fb6 0x2bbc2d190330f85 0x23e42ac8045093a) (w 0x40923e1c52112ca 0x1fd43f98253205a 0x31a441387f10fd2 0xaa447c8c3f05b6)))))) (q (q (q (q (q (w 0x64010826f04d6 0x12743e18003084a 0x25942908559008a 0x1564022849d2072) (w 0x40ba3e1c9650a42 0x20823f9c045093a 0x3ac81886e50b46 0x11c42248821a03e)) (q (w 0x14843f9c7f30886 0x2422812c045093a 0x1e0c6a5502d9b96 0x40c647a88f711e2) (w 0x7aa816c5bb2059 0x2d40fa8197079a 0x278c42087cb0baa 0x23b23e5c7f70916))) (q (q (w 0x402c4185031a062 0x7aa805c26b0c86 0x17540fa83cd032a 0x3fcc3f488430fe2) (w 0x40b43e584bf089e 0xb9413582a9008a 0x40c413782e705b6 0x8413788f905ce)) (q (w 0x12744b290250032 0x1f0e3e185210ab2 0x16e44f183831ff5 0x210e1c190068f97) (w 0x1fa442790030fe1 0xb9c3e5844f1fe6 0x9bc13582a905b6 0x1fcc24e80190042)))) (q (q (q (w 0x11424e852111f2 0x10942218a368fe7 0x1f0c57887f29ff7 0x14842ac85410a86) (w 0x3fe23e1c39f12ca 0x207c37287e50c86 0x292421380eb0b46 0x1fce022849d0f56)) (q (w 0x400e20f83b51211 0x400c3cd87a312b1 0x348a801c3450456 0x400c4a6894b076a) (w 0x409617484f4a007 0x23c274bc26f1d2e 0x239c47a89ff2052 0x3a5c801d00311da))) (q (q (w 0x191474e87f7106e 0x84137826b059e 0x2594022849d0fe6 0x1564227844907ca) (w 0x190474e47f38a42 0x292407585a30dca 0x113c3f980191806 0x1564022849d0892)) (q (w 0x40223f9c9650a42 0x205c40f87e70fca 0x19fc36647e7884e 0x387425e900305be) (w 0x1fb4427882708ae 0x9bc7f982cf0fd2 0x1f9e1f287e70042 0x1f9c21284431041))))) (q (q (q (q (w 0x1f9e022849d0a42 0x1fcc3f381551805 0x14842ac8045093a 0x3cec47147e792ca) (w 0xed43cd841e8fe7 0x1f9e3f387f2909f 0x10940108f7708ad 0x12f44179037104a)) (q (w 0x14842ac8045166a 0x403c4854e9792ca 0x4cc6e883b31a4a 0xf941a288b71402) (w 0x127474b8f7791c6 0x3dda74bc7e70b72 0x11c452484bd166a 0x2bc42dc8e970032))) (q (q (w 0xe7c44e87c30fce 0x15642a08543093a 0x1ee47d747c38a42 0x113c12689e28fcf) (w 0x37ce6f987f49d2f 0x20827d7c3610dc9 0x257c212844308e2 0x2086022849d0a42)) (q (w 0x2fce25a84bd17e5 0x9bc17282e709ed 0x20dc00c802119fe 0x16cc24e87f71492) (w 0x20dc25a8cfe906f 0x249c32a8950a007 0x208480188f8a05b 0x400e4b285210ab2)))) (q (q (q (w 0x40be2ac8045205d 0x1054818c21d116d 0x12f43228f06a067 0xb3c81983cb0eda) (w 0x64010826f04d6 0x22746158345205e 0x40be4718559008a 0x356a819c5c11e75)) (q (w 0x23d447b88b50e76 0x400c410902f2066 0x14842ac8965073e 0x170c2e085b3093a) (w 0x14842a085430f86 0x1d6c52584188f87 0x16ec2e68a369043 0x5462b4a4b8232))) (q (q (w 0x5400e826e98af 0x3fcc1ea901c9ab7 0xb4416d87f50fd6 0x5400e8d5b04d6) (w 0x6dc5585003808a 0x30fc8018ef30362 0x1143e1839f11f2 0x40764b285210ab2)) (q (w 0x240445b878313e5 0x40ce485902f8e76 0x23ec2218c1708f9 0x241410f878b13a6) (w 0x16e44858901116e 0x40cc44e89090b96 0x546ad82e505ce 0x14842ac853d1fba))))))) (q (q (q (q (q (q (w 0x9b406a807aa06f 0xf441e6825318d2 0x12fc221844f03d6 0x1efc3f48a4b096a) (w 0x6d40d687af0f6e 0x39481b81190362 0x25942908559008a 0xe7c80e88f9035b)) (q (w 0xb9c6e541b58f86 0xd14508501d9212 0x240444e88b70f36 0x16e48068b34a06f) (w 0x9ac02289090b96 0x1f0c7ee8015003a 0x25942908559063a 0x356c1679037073e))) (q (q (w 0x6d43e1839f1fba 0x2fcc525500d863a 0x1e6c3cc875f1296 0xd1419d8b450df6) (w 0x3f438783b5113a 0x2d1629085590a7a 0x62c221858f1255 0x22bc11583451496)) (q (w 0x40342e78b45129a 0x5240728559008a 0xe7c2908965036a 0x6d618e87c301fa) (w 0x23e45a2c1f51fb1 0x2fce2ac80450f6e 0x16c23889bf1b61 0x26fe29085590a7e)))) (q (q (q (w 0x1ee440f8ffb084d 0x1145f98ef29b63 0x6d429f801f0ab2 0xc743e1896501ca) (w 0x1fd25f9c521073e 0x302c1ce8fd9856e 0x40365a48b3512c6 0x24041a2822b1995)) (q (w 0xb4c3fa5037913a 0x3f41cf9036a073 0x40ee5f9831d0f86 0x24aa81ed00d115d) (w 0x3fcc2248645166a 0x163c02d8ff904c6 0x524115818b030e 0x25942908559008a))) (q (q (w 0x302c6118fd8a07f 0x40fc4a68b3512c6 0xdf45a489089fb3 0x16c1378231066e) (w 0xd140a4822b030e 0x40fc806894ca07f 0x1ebc3f4831d1fb2 0x40f41a287b70fc6)) (q (w 0x14842ac80450f62 0x3bcc5f9903b12ca 0x14fc2ac801f008a 0xe7c290896501ca) (w 0x6d418e87c301fa 0x8cc1c5832c836b 0x3f660aa87e697e7 0xcb413783e7153d))))) (q (q (q (q (w 0x403600c80210656 0x150c24e8bf31fb2 0x25942908559008a 0xad43fa4fd99136) (w 0x1db4192838b04d2 0x1edc63483d507e2 0x40ee08e81090f62 0x11481d8fd90a81)) (q (w 0x226c4b285210ab2 0x40343f34fd9987e 0x1f9e2a18bf3093a 0x6d41cf8fd9113d) (w 0x3bcc3db8b449fb3 0x30fc07280452006 0x6d41cf87c311ca 0x2d164b285210ab2))) (q (q (w 0x400e11982890659 0x1fd25fbc73517ed 0x122a806d0031822 0x1db43b584bd0e66) (w 0x8cc601826ea07b 0x403481e83d90fea 0xa2c137500d97ee 0x150c24e900ca07f)) (q (w 0x1143dc87b10a82 0x40364b285210ab2 0x113c34c8e9d1491 0x1fec81e50418892) (w 0x3fa2821c2d107ce 0x1dac3b68733097a 0x1124129826ca08b 0x20743f5842708e2)))) (q (q (q (w 0x41141e983cf0fea 0x410e61f8ad32086 0x411e4b281552019 0x245c3f58b0b1fe5) (w 0xa241548ddf0fea 0x244c36e831106fa 0xcac196826f04d6 0xc11a80190fce)) (q (w 0x1142a08543208e 0x41264b285210ab2 0x1db46ef86a1122d 0x1fd415383d9148a) (w 0xf6454f504b8466 0x20241d087f5064e 0x1e5c34086d6a09b 0xb7c44189170a26))) (q (q (w 0x1a5c42282cf05ba 0x377c48b484584ea 0x126419386cd06fa 0x1d9c2ea86dd0946) (w 0x412c82688451d3a 0x14842ac804517ee 0x46c45c874512ca 0x24348148916908b)) (q (w 0x3fcc137844905be 0x26fc5fb904b209a 0x11445c8a01108a 0x1d144b285210ab2) (w 0x30fc81d48458236 0x212c3d88845137f 0x4243d787e91c12 0x25942908559008a)))))) (q (q (q (q (q (w 0x1b92422d049023a 0x108c7fd8eeb0e66 0x244a814c1090a42 0x2d148248845137e) (w 0x14842ac80451fb2 0x7c80f484592ca 0x6d60da88e2937f 0x24125a2c39f1139)) (q (w 0xd6c3fa4fd99bbe 0x1b94570876b105a 0x4104385875b0e56 0xca4119837d1fb2) (w 0x156480683130656 0x15042a1849d0f36 0x2c2c129501f8a42 0xaa43f88fd90fd2))) (q (q (w 0x1b74188837d0512 0xcac196826f04d6 0x11480f82350032 0x14842a189650ab2) (w 0x22ec33088c4a03f 0x40ec1dd8fd8a077 0x127c7518bfd2077 0x40a42138485092e)) (q (w 0x207c084811d0236 0xeec45b4bfd9c12 0x1a843b64fd99fb2 0x3f645fb87f507b2) (w 0x4743d8811b0466 0x14842ac80450212 0x11247f9504192ca 0x121480a504988e2)))) (q (q (q (w 0x1b7482484272076 0x1fa440f811b17fa 0x3824084811d0f5e 0x25942908559008a) (w 0x3a7425185d497fb 0x9a4129864516e6 0x2fdc826827505be 0x41045fe853f1fb2)) (q (w 0x1ec408d83e50e8a 0x1ebc3f48e091096 0x14842ac8045023a 0x2ff680f810912ca) (w 0x21127ecc0d51d85 0x211648081b517fa 0x156402290431235 0x15042a1849d12ca))) (q (q (w 0x408a5fec3290a42 0xca45fe85b9070e 0x8d4119900d0626 0x15042a1849d0ab2) (w 0xe648114bfd8a42 0xc443f3891b0b72 0x2ff4195832d0626 0x12744b28559008a)) (q (w 0x2ff629085410a86 0x3a5c59a85bb0741 0x1fac4038ff30c8a 0xaa480187f50f6a) (w 0xcb4135826f0622 0x11411a80190656 0x150c24e89650ab2 0x411c80ac5210a82))))) (q (q (q (q (w 0x16aa5fecbfd07ca 0x78c25e882f0b72 0x1cb44b18b351cf6 0x47408487b11212) (w 0x14842ac804517fa 0x6d642281b512ca 0x1d9c1b184bd1055 0x3fca1b1c6dd153e)) (q (w 0x9ac3fa8e970fd6 0x2ff60ed8620908b 0x257c3228c190eda 0x12d45fe501f92c2) (w 0x1fbc4018bfda07a 0xb7480f8ff30fd2 0x16fc5fb884505be 0x9ac29f8bd31822))) (q (q (w 0x5400f801d1ab6 0x15640228fc31fba 0xe7c3e189650a42 0x257c524501f836a) (w 0xd6c3b5502392c2 0xad43b6503b8e6a 0x30441d0826d079e 0x20ac4f1880f08e2)) (q (w 0x16fc2d98c651e0e 0x3932820d03b0b82 0x410425e84431d96 0xc4c19490232076) (w 0x11411a8233201a 0x150c52889650ab2 0x15042e085bf0b66 0x40548064e4d8a42)))) (q (q (q (w 0x393419583130fce 0x14842ac80450a82 0x2ff463247e792ca 0x125c81e4bfd8b7e) (w 0x14fc30e861903b6 0x1143f38e0917fa 0x407c4b285210ab2 0x352c48241b5836a)) (q (w 0x252a5fec90b0fcf 0x256c4628a45138a 0x10843858b970d02 0x9b415a86d09a97) (w 0x41243d546d185aa 0x31a41e883f09c9b 0x1b94188831f0fea 0x11247fd88330b46))) (q (q (w 0x8d43d887b70f56 0x3b2e022849d0a42 0x31748248ec304dd 0x1edc3fa87e918d2) (w 0x403602287b10f5e 0x1f2424485a51d75 0xb941f383ed108a 0x9ac13782a918d2)) (q (w 0xcb4188900d0032 0x12745f98ecb0656 0x352c4844489808a 0x1fd415386d11882) (w 0x16e4372867f0622 0x11bc41985a30b76 0x1eac43084491ff6 0x1ee43d887b71806)))))))) (q (q (q (q (q (q (q (w 0x148411882350466 0x1fa472647c9893a 0x15042a1849d0f5e 0x25942908559008a) (w 0x16ec2dc83a09a97 0xaa43da8845100e 0x64135826f2006 0xcac19683111a96)) (q (w 0x150c24e84890f92 0x14842ac80450a82 0x110c21347c992ca 0x210442387f71036) (w 0x3c226a5c49d0baa 0x18c2726c4430892 0x109c5248817089e 0x352c3a386e51c9a))) (q (q (w 0x13cc06a4d4b893a 0x3b2e13686cf00f6 0x110c726882b0e71 0x25940aa87c88e73) (w 0x1f260da839f0f86 0xf4476181ff07dd 0x1ec463487f504da 0xf341b650158f6e)) (q (w 0x3bac4198643202a 0x14842d185a50dca 0x8cc08e81090f6e 0x405280fc3250646) (w 0x168c41f50159776 0x410619386e506fe 0x410e45b83bb11f1 0x411e16f82d50fe9)))) (q (q (q (w 0x20ba825c4a30cfd 0x40e2826c5cb0b72 0x1c2c4d342dd85ba 0x31a414a9014a073) (w 0x413e3db83110642 0x9aa828c2191d75 0x1fd416e82a91d86 0xe1c7b850538f62)) (q (w 0x41567618ff29ee3 0x415e1e683d10fe9 0x2cc1598ec304d9 0xe040d587f503d6) (w 0x1ec482b81f507de 0x245c330890c8357 0x112423889be87df 0x3dde7bb889c937f))) (q (q (w 0x6f41ce83890fe9 0x9340f980d503c2 0x1ec413782691d86 0x1cc41c48750a0b3) (w 0x1264133847c8713 0x407c82b85d507e2 0x212c08d8233064a 0x94a82dc53d1c12)) (q (w 0x31a413483f107a2 0x410482ec3110642 0x1124704852120b6 0x3ed41b650419dd6) (w 0x74c751905b8d56 0x121413182d118d2 0x415c2ea83f107e6 0x8cc1918325203e))))) (q (q (q (q (w 0x39408e87b70f62 0x114704884b10d6 0x12147f5501f8236 0x1b9419083f89fd7) (w 0x9a4761864303fe 0xdfc7d0505f84de 0x417c16d8c6920ae 0x1edc3d885a30b4a)) (q (w 0xdfc6348f4aa0bf 0x128c82783270716 0x1edc82f85d5094a 0x3e2a7a5cfeb1d46) (w 0x8cc192901f20ae 0x46c29090411e96 0x382442587b70f62 0x11408e87af0fd2))) (q (q (w 0x401c6344f4b81ca 0x401e82b867d07e2 0x401c119905d064d 0x12d425e844f1b8a) (w 0xe3c7f685cb0916 0x21843db87b11e96 0x4743d787e91c12 0xfc27a5c0e5008a)) (q (w 0x3fec82b873718d2 0x8cc19183250dca 0x148477584232092 0x1ebc3f487b70f62) (w 0x74c82d5007823a 0xfcc13c826305ce 0xc9482b901507e2 0x3943d882330646)))) (q (q (q (w 0xe2c1bf900ca02b 0x3a8c80a904f064e 0x1eac242849f0942 0x21ac072811d200e) (w 0x3d2c29f80451c12 0x1d48284f4b8a42 0x9e41b3849908fa 0x168c41f836b0baa)) (q (w 0xacc0f550079096 0xaac0f5500d8562 0x40568068269055a 0x3aee80a83db1d75) (w 0x86475d85a50335 0xc441918ff300ea 0x3bac82690070dca 0x14842ac84430892))) (q (q (w 0x1f4c3e388111c12 0x1ebc3f487b10fae 0x401e29e811b023a 0x2cc76581db0571) (w 0x1ebc3df826d1d86 0xaac10c81eaa03f 0x407c156c2dd055a 0x1f1404e87d70fea)) (q (w 0x344178501f8f62 0x409436644f389e6 0x76c765826709e6 0x407c13c819906da) (w 0x169437286430c82 0x175433f809d0b46 0x1efc3d888010f8a 0x1147f58ea30f5e)))))) (q (q (q (q (q (w 0xae40ed80d48333 0x2ce1368ec30166 0x66c3728641055a 0x1f4c41f8bbb0fea) (w 0xae602287b10fae 0x7840e98fd904d9 0x114372836d0c86 0x8640ec80d289e7)) (q (w 0x7ac06b80b481a7 0xdac324826501a6 0x1f5c3e384f30db2 0x9e40228ea30f62) (w 0x3b0c321826c816b 0x7941b380d50dca 0x1b5435580b503b6 0x2d613c80451d46))) (q (q (w 0xd9c35582e920a1 0x9e4372864906d6 0x76c0e9836c81af 0x7940f0836c83b3) (w 0x1b3417881d901a2 0x99c06b86d90c82 0xae413c80b504c6 0x12942518499016b)) (q (w 0xc8c1928199090e 0x21ac430883d0466 0x1ec440087d70f8e 0x1144258feb1d46) (w 0x414c13440d181ca 0x19ec14a40d79776 0x32c06381998da6 0x2fc0618198818f)))) (q (q (q (w 0x3b0c32280c703d6 0x3aea05fc26f04d2 0x2fc061c2dd0432 0xc8406b827507b6) (w 0x1f5c3e388110622 0x7aa05fcea30f62 0x32406082dd06b6 0x402c3218ec304d2)) (q (w 0x169405f83270dca 0x3a8c3d885d50b46 0x30c14a40bf9fd6 0xc44190819b01ae) (w 0x1f5c3e987c71022 0x190c13440c38f62 0xe8441f82890dca 0x32406081ea818f))) (q (q (w 0x402c3218ec304d2 0xd841ad835f0dca 0x30c19380c70193 0x2fc24384a50946) (w 0x212c7f58ea301a2 0x3943d8880910c2 0x34c80640bf808a 0x1f5c059826501a3)) (q (w 0x86461640b38f62 0x1fd405982dd0556 0x27437287310336 0x1f4c3e282330646) (w 0x2ce07287b10fae 0x3f3c816866111f5 0x3fcc76187b105ba 0x156402287af0fd2))))) (q (q (q (q (w 0x2cc7b889650a42 0x12d425e844f1066 0x2fc2e585b9209a 0x1edc3d88e09200e) (w 0x3d2c02280e5023a 0x46c4b285210ab2 0xab4068826c8167 0x1b942d487370fea)) (q (w 0x3fec1198323013a 0x11bc77584232092 0x1f1408d852108e2 0x1ebc3f487b10fae) (w 0x2760728045023a 0xc8c19287530169 0x1f5c3e3886b0466 0x11475187b11002))) (q (q (w 0xe6406340b581ca 0x3243d8880901ae 0x3a8c05a80c3064e 0x121c24b849f0942) (w 0x14fc04e87ab090a 0x11408e8e090166 0x14842ac8f4b01ca 0x6d41cf811b12ca)) (q (w 0x12646fc409d8f92 0x11f47f982e505ce 0x3f7400a801d1ab6 0x11244df853f1496) (w 0xfca059c5210886 0x6ac82b8c690702 0x2d60fa87b70f62 0x2fe16d839107f1)))) (q (q (q (w 0x3947ee81f5016a 0x25942908559008a 0x163c1148a1a816b 0x23b444d88e710fe) (w 0x356c29f82e5035a 0xe7c05980b5003e 0x3940a480fd036a 0x14842ac80450f92)) (q (w 0x14fa059c09d12ca 0x148422189bf1496 0x30e36682f0816b 0x3f7447c85cf0fe5) (w 0x3540f081bc818f 0x190c1368ec303e6 0x1d4c751883f0dca 0x12142438497062a))) (q (q (w 0x9dc1468291051e 0x1f8c3dc82390f56 0x32629080450f6e 0x1c2c1be89971381) (w 0x78448481bd206e 0x1b5406a90591882 0x125c24f84a11d46 0x3b0c0f987ab090a)) (q (w 0x242c47c804504de 0x1f8c74040c98192 0x402c37240d18f6e 0xb746118ec3107e) (w 0x1ec43dc831520a6 0x191436640d38f6e 0x200476182f11ff2 0x6663db87e30f62))))))) (q (q (q (q (q (q (w 0x7ac37280c12015 0x6f41ad835d06c2 0x9e40ca819903e6 0x128475180d304ee) (w 0x12142438497093e 0x14fc06480d10f56 0x3f47ee80b5018e 0x14842ac804501ca)) (q (w 0x1fbc12940b592ca 0x30622184490916 0x2d408c8f7711f1 0x2743e481b5073e) (w 0x12743d5409d8166 0x14fa059c5410a86 0x127c3a940b5a036 0x32671f853e818f))) (q (q (w 0xc4c39c8faf0651 0x3462908e4d1ff6 0x16fc6328e090a86 0x34e22185210b66) (w 0x25942ac80450192 0x170406441958a42 0x3262908559032a 0xdfc1f486311da1)) (q (w 0xca431088171036 0x258425a84bd084e 0x122441b80030626 0x16cc4b285210ab2) (w 0x656064853d0b7e 0x6663d58c031e71 0xd8437290231065 0x2074119880f0742)))) (q (q (q (w 0x109c194832b103e 0x21120d5c0030626 0xcac13583110552 0x300c0cc82352006) (w 0x14f40ca81ab0f56 0x14842ac804514a2 0x16fc2d980c912ca 0x1ec41018ff0832b)) (q (w 0x156402280e5023a 0x150c4b281998a42 0x94a0d5c521032a 0xc8c0cd8269202a) (w 0xd9c0f541ad8622 0x6b4372883f06d6 0xc8c13c8ed0835b 0x3b0c136826f04a6))) (q (q (w 0x1c0d681db0402 0x1ebc3f487b10fa6 0x12f425f883301ca 0x11407287b712c2) (w 0xb7482a41ad8ab2 0x1fa43d883110646 0x80406141bd8f5e 0x9dc13c81eb2096)) (q (w 0x1b9441f836b06ce 0x1ec44008861037a 0x6b407287b71066 0x258425a84bd097e) (w 0x47470481ab18ca 0x29442d981950a86 0x25942908559008a 0x125c30c40c38192))))) (q (q (q (q (w 0x14fc072811d0f56 0x156402280c30a82 0x27406489650a42 0x39da061c39f036a) (w 0x47470484b5092e 0x17042a0853f0c32 0x156402280c90186 0x2740da852112ca)) (q (w 0x23d46f088f08187 0x9bc173901d11ee 0xe7c7ee8015003a 0x2742e185c1036a) (w 0x23e2064c0c30f86 0x32406181958fe6 0x3260da809d0b82 0x1eac0fb84970c35))) (q (q (w 0x11400f80e5137e 0x14fc2ac801f1fba 0x2741cf852112ca 0x27606480c30f86) (w 0x14fc2ac801f1fb5 0x246a061c52112ca 0xcda064c8e5185e 0x1e044a541ab868a)) (q (w 0x3eea0d6c7e70f06 0x18ac449892b09b2 0x6d63c58d4113a6 0x215444981e71bd9) (w 0x6d40f7821f0452 0x6b44a688af12b2 0x3420dec5d90aae 0x76649580d18896)))) (q (q (q (w 0x15740d689590cc2 0x150424e8d21037a 0x6f62f285210a86 0x7861be8f5b172d) (w 0x7963408ddf0f2e 0x78634081e113b1 0x253a131c47b084d 0x25744ad81e50bca)) (q (w 0x14842a18421037a 0x7962f281ac837b 0xa3e211844b1ff5 0x122c2ae81571c11) (w 0x4242908423051e 0xab62c78d1c852b 0xae62fa85ef0529 0x18ac44984d916d1))) (q (q (w 0xab449582b91a82 0x23242ec878b043e 0x17944a642dd8236 0x794457895905ba) (w 0x7961cf809d037a 0x333427f873d0925 0x1e5c10f8e8f0c56 0xd7c559894e86bf)) (q (w 0x256c465870b0d02 0x46c0f288b112ba 0x17641cf8553037a 0xfc7fb41bd813a) (w 0x38240f2c1570aba 0x14842fa85ef0916 0x6f42fb809c86bf 0xab40ec81b4837b)))))) (q (q (q (q (q (w 0x246c457894d0456 0x108462081e112ba 0x25643f3895a836b 0x7642f281b483b3) (w 0x15042a18d21093a 0x6d662085d90a42 0x1f9c45782dd1299 0x1794620890b120a)) (q (w 0x1a0470341b5836a 0x6f42fb81b483b3 0xfc20dac09d073e 0x3fa41c6887103be) (w 0x12745e786d50c22 0x15042a18d2117e6 0x1b520dec2e71fae 0xd8624b82dd893e))) (q (q (w 0x4747eb82b91492 0x128c7d243678bde 0xd9c29f836b9fd2 0x46c7eb85210bde) (w 0x18f40168df686cf 0x3f5c2cf836a8913 0x2f0c16e848a86d7 0x1b5424f8bce85bb)) (q (w 0x8cc19283f90c2a 0x3f5c16e8e0903ca 0x176c29081bd05ce 0xfe419281e485bb) (w 0x14fc63286131c12 0x6f41738fd705ba 0xb9c0de83670a42 0x6f60da809d0a42)))) (q (q (q (w 0x34416ec1570ab9 0x8d41898a490f72 0x122c290832d0652 0x9a418f86e481a3) (w 0x1b3c34e82b51066 0x1fec41a8bcf05aa 0x3fa44028385072e 0x17d45d180d10916)) (q (w 0x253a068c49d0a42 0x348406843678f36 0x34629085410a86 0x244a252d0432071) (w 0x247225fc7850f06 0x242a1b3c4bf06ce 0x46c4848367094a 0x6d404e85e501a2))) (q (q (w 0x19423d40d1837a 0x8cc1cb832c836b 0x2742fb80d0837b 0x129618987b881a3) (w 0x122a279c6af1e39 0xc4c3dc85a58bea 0x122c0aa87b88b53 0xca46a5855d0bea)) (q (w 0x172c2e08b830b52 0x14842a18d210a82 0xb5416984f88b53 0x20e4125847b04da) (w 0x200c4f1844b00ca 0x411c71c424b9492 0x109c40e881910be 0xec021847b04da))))) (q (q (q (q (w 0x92c25d84b70aba 0x8cc36e8311063e 0x2074419461b83ca 0x10c23d864d084e) (w 0x157425b84c10076 0x1d1c6a5824b0dca 0x8cc30d8329070e 0x17045c185a903ca)) (q (w 0x150c69085410b96 0x2114813424b8a42 0x1b8418883990552 0xcac196826b04de) (w 0x92c00082350032 0x15042a18d210b96 0x127c1af424b8a42 0xc8436e853d0ea2))) (q (q (w 0x172c1af45a98646 0xc8c2d4853f06bf 0x1d4a2d4c24b0a42 0x77406a461b864a) (w 0x9a403d855d0566 0x35c8298ff308ae 0xc9c1c383990ff2 0x1eb43de87b70c36)) (q (w 0x127c25087af0fd2 0xae42138485092e 0x474704881f1052 0x14f429085a90212) (w 0xae452440d58496 0x19f43a940d7823a 0x217c3728731208e 0x205c40e88190c62)))) (q (q (q (w 0x11ec136864d084e 0x13042ae803b0086 0x47406b84bb096e 0x79419282330a7a) (w 0xc947f680c70a42 0x16a429e80d503ca 0x274068824b0a42 0x38242d240d5873e)) (q (w 0x112c03284788567 0xb441739004890b 0x77c1fc44a18b96 0x128625085a587e2) (w 0x8640f4461b8bea 0x278c0cd82d30556 0x9b441686e50e62 0xfc02384530082))) (q (q (w 0x1f643ea81570aba 0x1704290904d0916 0x186c2fa85cb0b3e 0xd7c11983250566) (w 0x35429f859f0b96 0xe7c12581090b52 0x14840688b83013a 0x39cc23890088083)) (q (w 0x1ee407580d18aba 0x17dc0ca40d5884e 0x17540dc81f5032b 0xd742f28805108e) (w 0xc00d831506d2 0x1f8c3f6881701aa 0x348441587f70916 0x14842a08543093a)))))))))) (q (q (q (w 0x1f8c7fe40038bea 0x12ec25b81b483d3 0x7a440e882b084e 0xc002800103ca) (w 0x15042a18d21093a 0xe020809d0a42 0x3be0c9815501dd 0xb6c6348197188d)) (q (w 0x3fcc135826f049a 0x1ee401080190036 0x3fa43f681f501de 0x17d424e882b0916) (w 0x150c04e8d210006 0xb72001c5210a82 0x4524801b8896 0x109c40e87e281df))) (q (w 0xec021847b1ff2 0x425d84b70aba 0x3fe4021855c8327 0x29243f1844b00ca) (w 0x64e00081931056 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,3407751851560653192592944059809798),(3,220453289377796),(13,47834259333127),(18,65288930955623952536486021),(25,77681453790995008613195909),(26,9408924951217289207968),(32,756652571858739241),(68,7969916788280344584325),(78,756656420283916329),(80,477901076598062975933941399685),(83,65894021054729772913016965),(89,25692699257109127823933444),(90,123313828206972439588618313),(95,292758717542432797),(96,222855504012178968678792224774),(97,232760535889618931535023636501),(99,563000536124137532),(100,475422778704764485921533329460),(104,400220582085642462211869749404830412095492),(105,20937856192591756162153659048044961798),(106,37363248725213949893173085441234267845819870789636),(107,1927051767851252933157742895865877),(119,27204041044136037391572999),(124,9445881505704490721435),(145,25389360799403214108672004),(149,99516339626118),(179,34155954870293305093595161),(201,1927051767851142243682251952168967),(202,558498586435256372),(204,240188780588241027647509028885),(207,1126021967331434643),(209,8043649699386536173714),(213,7121289988698641997972),(214,140204712001632),(222,238715522013962260),(223,102265387180181),(236,139104395731101),(240,9445872508949320081428),(242,391858250309730311),(267,76473782561602588071436305),(296,2140029502325107515398),(301,105014636109975),(303,126456656355462),(305,97925943210148815897165828),(317,220455974060076),(327,27204041057644087159070738),(330,222855504344242881104756252693),(331,631417429234200764237563035796),(333,9445872510598051668142),(337,1067465272343003277),(342,77380144799411770624311449),(345,235235811505279897966051762182),(348,28715198332162373493104661),(349,77378373754333815083688096),(354,72240106916522971331068040),(357,131957436235919),(411,846777897163456660),(416,77380587377133459514589332),(432,62127574917168),(433,314465183056003779485535461394),(435,1157564200911634496),(437,37480869804611960045961244),(444,9445881518899099820187),(452,563009333223710749),(463,92364815900697),(469,103915996954781),(479,1153060609002479789),(483,9298023808193998979227),(487,1819524072808636460),(503,105560633049152),(535,8523395679932774531204),(557,981902929958609095),(578,391853304319385607),(580,73753182877616450571665549),(581,224306412503116),(592,2535536437174584629094805269741609),(594,1842001388075270148),(607,1157565308946088000),(609,38387453479846891496267846),(610,572019280922140745),(612,1153045214162182304),(614,9076770979996205965462),(633,9445881521099398504638),(653,1080987069898621072),(654,959372835650085017),(661,14757823148216879308818),(667,968358042658717828),(676,118761551593620),(680,9445872506201884500116),(690,999917878962077846),(693,1013428127551529110),(707,977347095474798616),(722,52231164887088),(723,292766964148019217),(773,1144037465621381325),(796,9002984002601855787156),(840,9003029034199143522468),(872,4169450593401734242312),(887,107764153352301),(898,1148554809278136473),(940,140204712665261),(942,140754468831420),(944,53332152991769),(956,1153061708313116862),(957,963869838073323654),(981,2804229396311381688324),(982,213856219611140),(983,216055242866692),(984,218254266122244),(985,414377898519330836),(986,213858904293420),(987,222652312633348),(988,224851335888900),(989,53330676531248),(992,145689183371308),(997,170159794599751825044327099640472939102236),(1000,3350805),(1002,3350811),(1006,3219749),(1007,3252517),(1008,3285285),(1010,3350821),(1013,3252519),(1016,216057927548972),(1018,217707194990636),(1019,213861052039244),(1020,222105241501740),(1021,224854020571180),(1025,216060075294796),(1026,220458121805900),(1029,76773467834405365738111004),(1031,3350845),(1034,9445872477612233072813),(1036,3252549),(1038,3318085),(1040,5192923329946302317432322583945310),(1042,3252551),(1043,3318087),(1045,222657145061452),(1046,26643054691),(1047,217709342736460),(1048,27381252195),(1049,27112816739),(1053,3318097),(1057,68726725025851),(1060,3318109),(1062,54429382639636),(1063,76472859994754359898800288),(1064,73752813807609391681863740),(1065,140202833862860),(1066,1134992872366907445),(1068,18135842856281024290144260),(1070,3285357),(1075,18135842856281025699545094),(1078,9445872513900345139373),(1079,828761848581095571),(1080,292763116058705949),(1081,382851052867067933),(1082,959350843269857414),(1083,69823350874141),(1130,77377451128866763877023784),(1140,689132662241525788),(1145,9150274193224595308596),(1185,977398225181523992),(1199,463922444504809545),(1200,463924093772251215),(1201,69827377741886),(1202,51682885672982),(1203,6383316631413488566420),(1204,563009333223923780),(1205,140200686117036),(1206,69825297276990),(1207,110511187443849),(1208,108313439240333),(1209,382838957635182617),(1210,73751596286481079238598804),(1211,869294245831483545),(1212,9408812373322977894598),(1213,572024230469492798),(1214,1153061708313116883),(1215,1153060609002791125),(1216,8043501078399339872396),(1217,51682885394454),(1218,959353042293014660),(1219,140204713124076),(1220,1153061709319864533),(1221,50583374045204),(1222,9408839395470833500310),(1223,99516071190662),(1224,69827377725500),(1225,968391031363379333),(1226,270245118056046617),(1228,1157562001754161216),(1229,1153060609405649132),(1230,833250047998459944),(1231,977365239832674376),(1232,1148557009576534204),(1233,972894631594729625),(1234,33854018585810625662386222),(1235,1153061709319930044),(1236,140204712665269),(1237,9408852909568317464736),(1238,8006751703236677795904),(1239,106115288473640),(1240,101715093749800),(1241,101709120864280),(1242,1040449724912705683),(1243,9335174032859279851704),(1244,572017632124526614),(1245,77380144655278989490192553),(1246,9002984002601856114889),(1248,9445881522748867313852),(1249,119307279958088),(1250,1148557009576796348),(1251,1139529467276443796),(1252,9113790554088039424148),(1253,106115355779241),(1254,8006697660043565269044),(1255,6825997952931338715164),(1256,972894631259349140),(1257,9445818456958035034265),(1258,8006589573650897764380),(1259,84122639433780),(1260,140754468872380),(1261,139104663568468),(1262,139104663273524),(1263,9371635122109512581172),(1264,8855126288044705611828),(1265,3320765255823988736044),(1266,9445854496202025525432),(1267,117110136283270),(1268,968384434159108228),(1269,1139548159779283125),(1270,1153060609606557877),(1271,118211795656857),(1272,77380661164111953577509036),(1273,1153060609606459549),(1274,9335174015816044126392),(1275,101715093651496),(1276,105015844151461),(1277,1153060609002676412),(1278,7969952819276588228755),(1279,6641553030194527731764),(1280,725165861937872960),(1281,68010047053911997807755400),(1282,69825498669118),(1283,1139534415481462938),(1284,382843355748802580),(1285,9408961008054002262200),(1286,118207768879236),(1287,7969862734086948462728),(1288,77380587377133459179020441),(1289,119861063303365),(1290,563017030140600349),(1291,972894631594893460),(1292,117108257235078),(1293,65289410570967669760229521),(1294,65289410679057909309161617),(1295,136901614051380),(1296,136901613223960),(1297,1098997070630109389),(1298,86321931657350),(1299,65288783381671362859958405),(1300,45633759518740),(1301,83023128215684),(1302,53332622934081),(1303,69823350833184),(1304,69825498456112),(1305,9445881522749001547998),(1306,900803498021822473),(1307,3320765255821304053764),(1308,2140029502323630850052),(1309,3320792278522472734724),(1310,139100905971886),(1311,572010484829143110),(1312,69825498578976),(1313,9002880403865561612461),(1314,139100905914525),(1315,436900846605959197),(1316,3320765255824928448516),(1317,28110661603829374198628358),(1318,69827377856604),(1319,54431530385428),(1320,436895898602479645),(1321,139104127500494),(1322,508960090381426720),(1323,140204578291884),(1324,563017031214440493),(1325,436896997510029337),(1326,83015275585544),(1327,508960090515308561),(1328,810733700538114069),(1329,9445602263833211363488),(1330,69825498677280),(1331,138001393885276),(1332,184665178586136593),(1333,4612100396326712680473),(1334,201764276387884),(1335,88520819679252),(1336,563017029805252677),(1337,4132561614353581309996),(1338,98961750958101),(1339,73751411801025942761144454),(1340,105011884277870),(1341,508960089106333704),(1342,4169401049959085973529),(1343,130300517498972),(1344,508960089106333764),(1345,9408965512754617892927),(1346,563009333223923732),(1347,328801260268757017),(1348,106115557138606),(1349,68725651431484),(1350,563000536661000252),(1351,851279296895164548),(1352,382843355278901268),(1353,9002839869819446468756),(1354,382835108740366361),(1355,900799097895395409),(1356,6936696433976766767237),(1357,69825498578969),(1358,864776896871931929),(1359,69825297104947),(1360,436895898602676292),(1361,53327991848968),(1362,141304224751680),(1363,9445881522749001547966),(1364,85768417288277),(1365,47830903496724),(1366,88516524711956),(1367,328780366661976069),(1368,69823350931488),(1369,139652338819167),(1370,108311694352518),(1371,117112149426308),(1372,64383048373767858728108166),(1373,238708374114467845),(1374,53332153073696),(1375,68725651243059),(1376,563000534983155732),(1377,9408812373322977427551),(1378,9371846778646742966353),(1379,72845455256526777146785932),(1380,123709354033353),(1381,9371909852130196578344),(1382,7674552683927042113669),(1383,4868332964281059952614886513688712),(1384,648580475258650656),(1385,382841706011574301),(1386,33854018585804027250196524),(1387,9076811516241478590614),(1388,563017031214342189),(1389,53332488675393),(1390,68009493773195773224362132),(1391,828761849185075333),(1392,572024230469419055),(1393,67625669918740),(1394,118761551200325),(1395,130299712094256),(1396,47833118089224),(1397,9002984003701568995476),(1398,562985690770677785),(1399,69827176357953),(1400,562997787881611284),(1401,328789163828887577),(1402,572013783363952662),(1403,60480052420678),(1404,495452589698629654),(1405,77378373754333815486283921),(1406,85767611424789),(1407,633901773896676344573948502194),(1408,77380587629352631303340213),(1409,77380661164111953577377937),(1410,73753182742504063771115668),(1411,8486403092793753395252),(1412,562996688168656916),(1413,572024230469492830),(1414,9445854497301537136824),(1415,6936754982421794029713),(1416,77077544414117043620905126),(1417,9187577550725923217592),(1418,9187491976833968570549),(1419,74357239914028594649227462),(1420,9076811514592278274246),(1421,463893304023654407),(1422,106115557081245),(1423,77379554359465331444269213),(1424,2039880),(1425,38387490413869084560539692),(1426,463922444504735782),(1427,1153058410315055288),(1428,604180027954741832651149353093),(1429,9408979020801700782261),(1430,67627347927110),(1431,563017029335351325),(1432,9445746394416463552672),(1433,9335174016364457689269),(1434,69827377872990),(1435,77380144799411771631329440),(1436,77380144799408473029337248),(1437,9445746396066469306528),(1438,65289410679057909577621637),(1439,9076870067985173766183),(1440,6936804533563037032601),(1441,9261364506677715837076),(1442,92369177993301),(1443,463922444504735766),(1444,572025877857533981),(1445,846777897163235461),(1446,954848886466486293),(1447,1153060609606951100),(1448,8855473099851636269140),(1449,8855401035659521876039),(1450,7969952822025031950489),(1451,572025879736934494),(1452,5030646720749273517214485154431142),(1453,1022420481855627428),(1454,108307264643080),(1455,508946894630821896),(1456,1022418282630906004),(1457,968391031027835033),(1458,77380661420849018577494191),(1459,77380587521266241387331744),(1460,360328106927792145),(1461,495452589698654246),(1462,109407715909714),(1463,411041433000469680566739591250),(1464,9408852906269715611798),(1465,572019282331623472),(1466,1080943079768596521),(1467,76473560948479821878239326),(1468,69827377684545),(1469,9408947495607329104049),(1470,2039920),(1471,139101174472878),(1472,1153060609606910140),(1473,562996688168853533),(1474,8855301925678172479529),(1475,1153060609606975685),(1476,69827377872958),(1477,1121520016703365304),(1478,138548934615101),(1479,77380661402831873436532908),(1480,309519165997544756919897989124),(1481,55616823422429918951276679),(1482,1130537662727880868),(1483,1153060608667058340),(1484,69827377684542),(1485,572013783363952665),(1486,77380661434359819607212218),(1487,14647106647829904506884),(1488,14647138180724011745284),(1489,222657480679500),(1490,17046183999),(1491,9445818456959444779215),(1492,7969952806079227281540),(1493,508966136420106257),(1494,77380661164109754017374368),(1495,604179119931819685171450945606),(1496,4169401060404647960601),(1497,7047444454062500708488),(1498,3136320334185749331972),(1499,508960089106317320),(1500,9076766473646993752159),(1501,31131979875570177766735876),(1502,9445881522749001416894),(1503,106115355779217),(1504,7121289990348714803263),(1505,1837530776884428881),(1506,144131132672245765),(1507,53332488708128),(1508,9445881521099733065823),(1509,508942496047636512),(1510,106113676836880),(1511,4575283472122610548780),(1512,50583642480660),(1513,53332421550148),(1514,572010485097168925),(1515,572010485097603104),(1516,9445881522747390746814),(1517,53332421550112),(1518,46731391868947),(1519,1148540514956067020),(1520,1153060609203863739),(1521,37479061866046405432672284),(1522,37478951172067865758367772),(1523,56631425687559),(1524,887303695062114436),(1525,9335025395928627847325),(1526,9408812373322977894601),(1527,1823973793681547270),(1528,8301940153461960220805),(1529,292763115857453076),(1530,508960090381459488),(1531,8523595835),(1532,1787975784061992985),(1533,328785314934104086),(1534,140754467930224),(1535,563003285440167968),(1536,19345063877848428137775132),(1537,2804224892711754342406),(1538,1098997070630109205),(1539,9445602263833278414911),(1540,68725651243067),(1541,68725651234845),(1542,9408965508355497582782),(1543,69827176046639),(1544,69825296998447),(1545,167679415926828),(1546,33852284393686771224117264),(1547,33853465129440271045066768),(1548,33853243727977340482420752),(1549,1040453574143418569),(1550,9408979023553701462238),(1551,7379562373944026071057),(1552,9408979020803647135934),(1553,68725651152941),(1554,68725651284027),(1555,382828510462550021),(1556,463924644199129120),(1557,869298644079050780),(1560,14610258205025279508553),(1561,141304224292976),(1562,141304223629376),(1563,141295566585920),(1564,2515249074903823188992562502352900),(1565,77380587606832983899021460),(1566,9445872482560035291284),(1567,69825297129531),(1568,1157494381789184064),(1569,9445881516150925017278),(1570,1098996520874180756),(1572,103908211408928),(1573,1153060609606975597),(1574,360328107062009881),(1575,572024229395554336),(1576,572025876515348512),(1577,25389360799404313821626372),(1578,68723839295520),(1579,22542538678277),(1580,1040449725718405270),(1581,968391031027835037),(1582,4362461201),(1583,69826370846779),(1584,68725181653069),(1585,1148557009375166645),(1586,1837521980522930254),(1587,4132561614353581310013),(1588,1819489987478298665),(1589,972894630990749843),(1590,9076798001594171441302),(1591,314465183056012789434441646124),(1592,68725584339012),(1593,9408947495606255362220),(1594,14905473675745324285998),(1595,113261375807631),(1596,1153060609002537147),(1597,609133602681357536390898966674),(1598,108306794856456),(1599,1824027674583752780),(1600,1783495277937418316),(1601,136903627808916),(1602,1148557009912430780),(1603,427876601364160520),(1604,563003286044188704),(1605,563003286043754525),(1606,132504104681649),(1607,9261364504478491115668),(1608,14462706768234515324934),(1609,9076798001593969074199),(1610,138544975421525),(1611,562985690770808864),(1612,633902378359595187678180262094),(1613,633902378470248625024578281678),(1614,7564011834922329342097),(1615,77380661420849022000152751),(1616,9445881522748665798861),(1617,562996688168656921),(1618,12027664488512367419431),(1619,1643855650264489988),(1620,33853944681730844303654916),(1621,56631426162767),(1622,999917878961823879),(1623,53331683303456),(1624,1148538315999994054),(1625,5172623582532897679568312717508646),(1626,563017030878896181),(1627,1076486768202145926),(1628,1153058408234393753),(1629,508960090515800137),(1630,515044718053547161499015979150),(1631,436900846606229533),(1632,34564065999672052511452006068327161988),(1633,77379554490087314904653984),(1634,9408961008054606430392),(1635,905307647540011140),(1636,65289410719601851297374341),(1637,76472859994754359898669204),(1638,9335178535360469500129),(1639,1139548161054744801),(1640,1148550411634352305),(1641,4990042282926429514369593045598345),(1642,972894631594852500),(1643,9408979023553499766974),(1644,508960090515644448),(1645,65288783476248604302254213),(1646,65288783381671362860032133),(1647,9335174032858675683481),(1648,1099002564899086405),(1649,4990042280206309504225034221305990),(1650,75264118746180302954217619),(1651,508963389319012425),(1652,572019281996005438),(1653,572019281996030017),(1654,77380661164111953577476256),(1655,631424986976067842365536960592),(1656,65289927187891973176565895),(1657,7969822190145161560199),(1658,9445872510599729422493),(1659,76473561061103352298119316),(1660,626471412212558664776046387348),(1661,9445872513900344737957),(1662,707149264137109638),(1663,53332153073729),(1664,9076770979996407218326),(1665,117111478722713),(1666,1148557009576534173),(1667,4685981953163004616783),(1668,1842020078028251140),(1669,232759931426677612220204130308),(1670,161084493905996),(1671,14430150857),(1672,1148557009912316094),(1673,123709353959572),(1674,1099002018566676628),(1675,508946894630887441),(1676,563003285842878496),(1677,563000535318634528),(1679,77380144799411771564171424),(1680,52232909922324),(1681,139104395731132),(1682,633883637721715640168799756436),(1683,9187491980683802845344),(1684,1098997070630109317),(1685,1121515068766961797),(1686,436899746758762521),(1687,238708374383042582),(1688,4685909891720541642781),(1689,9445881516150320775343),(1690,62128917299217),(1691,118761551708308),(1692,1013427028241064089),(1693,9445818456959444771017),(1694,140754468946108),(1695,972894630990553221),(1696,9408924968812025217169),(1697,846776247090618516),(1698,9445881521099398504670),(1699,1013431976445870161),(1700,140754468946161),(1701,130683882998723660298043400874237402251268),(1702,9445881514501254799550),(1703,9445881516150522241214),(1704,53332488675360),(1705,83022926889047),(1706,8523368657784919343254),(1707,1153060608667033757),(1708,9445872513900344778909),(1709,26391030702085),(1710,869298094323605652),(1711,1139548160517644476),(1712,1139548161054449852),(1713,9335178538108174377117),(1714,77379554490087314904318097),(1715,9187491964736656031892),(1716,1121518367436087446),(1717,9187325324955051303060),(1718,140754468577468),(1719,9187347846801680384148),(1720,9445854496201354256537),(1721,53332622934041),(1722,292768063391268881),(1723,105007722922009),(1724,9445746397715199697053),(1725,572010484829126688),(1726,9076798002144061571207),(1727,8191327264457945718919),(1728,1121518367436087431),(1729,9002839869819446435988),(1730,1153045214161264721),(1731,1153060607325020308),(1732,328780366661992465),(1733,633902378359608698477062373582),(1734,9335025395928628043977),(1735,1139528917520589001),(1736,9335025395928627650713),(1737,1139528917520195737),(1738,77380587377131808837804180),(1739,1139516820744904852),(1740,1130525566757953671),(1741,9445746397715736567961),(1742,9335065933273479258265),(1743,292768064666312729),(1744,35893456234921920675547322936431018116),(1745,8302034751047589240992),(1746,572025879736934462),(1747,69823350931481),(1748,968373436022988947),(1749,9445881507353825304784),(1750,1098997070629601427),(1751,8302007728900203028615),(1752,1825632291587963886026666780180484),(1753,85771571437601),(1754,117111478493331),(1755,1148557007496159389),(1756,1148541614736162970),(1757,1153061706366836926),(1758,9445872495206566863053),(1759,65289669010057028514816133),(1760,508967235931873297),(1761,9076798003793396162695),(1762,508967236401635369),(1763,62871706577752443885592712),(1764,1139543211976859805),(1765,1139510219983683612),(1766,436884902144081949),(1767,4990042282019735149658621567631494),(1768,869294244422172825),(1769,53330676531260),(1770,69823350833169),(1771,9076798003793396162710),(1772,68725987065885),(1773,65289410679057909309161607),(1774,69824827506758),(1775,139104395993276),(1776,17114833137),(1777,1148557009912266936),(1778,1139529467276443844),(1779,1148557009039925461),(1780,7859141737249454194841),(1781,1153060608667017403),(1783,1148557009912496316),(1784,68009493773195773224362134),(1785,3763397025106856566790),(1786,53330676514864),(1789,4612122903329531928601),(1790,106115422920873),(1791,1837528577726980174),(1792,1139514621720789020),(1793,10847149439983603220486),(1794,4612235519709502054470),(1796,1842018980395655174),(1797,563003285440069692),(1798,123709689569481),(1799,9445872513900344762542),(1800,29139004497942),(1801,6789194545579406041221),(1802,572025878662783005),(1803,563017029805056045),(1804,53332622778385),(1805,563000534513369133),(1806,12027736547755672788998),(1807,69824827367446),(1808,9408961008054606168217),(1809,69824827367449),(1810,35738289143837),(1811,68009751991575211039375496),(1812,184665178586120209),(1813,9002961468658854166676),(1814,118211795820692),(1815,1148557009375518910),(1816,1080973868241920017),(1817,490936345016475718),(1818,572025879535558743),(1819,563003285574426644),(1821,436899746289025041),(1822,130618134431408136),(1824,117112082866324),(1825,53332488675353),(1826,139105000104161),(1827,41210611658986026705938331489403060372),(1828,508960089911697440),(1829,1148557009979580604),(1830,3652860698394811244615),(1831,1130537661184376980),(1832,77078356160951919358492861),(1833,65289410611503914898604180),(1834,307037240588872628475169177628),(1835,4685909891720273322016),(1836,9445881507353825304736),(1837,65289115463598735545761925),(1838,77380144799411771630887057),(1839,1139534415213011092),(1840,1139543210634780829),(1841,9408979023553500029150),(1842,1153060607526084765),(1843,463918595274121235),(1844,495452590436966473),(1845,77380661380305078736593041),(1846,54432000286740),(1847,423386199231766547),(1848,255042852133805447216663412740),(1849,463918595878494230),(1850,9408839397120100843670),(1852,2535511675048994654128691340165124),(1853,563017029335531597),(1854,15717068780756244143063044),(1855,41210611658986026595257867047145750676),(1856,1315079681783144452),(1857,65289927187903518518485139),(1858,68009936535594184767242373),(1859,9297861653862831333392),(1860,9408979025203304448222),(1861,815244451555385476),(1862,9408852905719624155286),(1863,9445818456959444689056),(1864,62127776063527),(1865,1139534415213011140),(1866,9445881507353221210272),(1867,2089311044680134223620899460161575),(1868,999917878961578119),(1869,8523409192380991725769),(1870,69826371084375),(1871,69826371051545),(1872,50033618206745),(1873,30830486416546749686530052),(1874,123709689569425),(1875,1153060609606975661),(1876,53332622811168),(1877,240187571441019956135555612716),(1878,16712130662),(1879,191870819483724),(1880,1819479540909793286),(1881,463924642588180487),(1882,172882053839365383047538598453573272616964),(1883,18611017558423014092934938014148599854),(1884,152462619176798679263589277488309508358176),(1886,51682885648391),(1887,69825498456124),(1888,27203967239144242988359686),(1889,21761550277852453192908804),(1890,21762140573662811898560516),(1891,18135842874295424141901830),(1892,16712130686),(1894,9335174032859279843512),(1895,508967237542551600),(1897,65288783422205408773849223),(1898,136905774579814),(1899,436896997912944708),(1900,563003286044024861),(1901,279803768650400364608279322628),(1902,77378373754336014173970577),(1903,140204712665279),(1904,9445746393866908999833),(1905,1067448230181314708),(1906,67103352950413652806238343),(1907,29017651170518961356374044),(1908,572004986935435337),(1910,47833118089236),(1911,864795044384989340),(1912,1787942797505085444),(1913,15717068780757343856017412),(1914,1783478785128718412),(1915,13503521126143398363185),(1916,562996686692458525),(1917,222854899623056136557652131844),(1918,563003286044188737),(1919,959377234703098004),(1920,117111478493317),(1921,69824827506713),(1922,7969952814327443906713),(1923,30830929165428868883472390),(1924,459421593857802316),(1925,7969822190145161552008),(1926,436895898468089885),(1927,436895898468065297),(1928,13745371881480),(1929,382835107062530056),(1930,616563660990074482535658275016),(1931,309519165997544756920166334510),(1932,14905532195049400811564),(1933,463918595744276548),(1934,9445881521099197178046),(1935,887253111956381721),(1936,549493036447842323),(1937,1787996129121157170),(1938,9408979019154983493822),(1939,69823350833181),(1940,65289927318509556509859976),(1941,65287787225962336325009542),(1942,69823350833177),(1943,1139529467410686085),(1944,1842007985816510510),(1945,31131795439656287464644612),(1946,609136020754362200886062203080),(1947,179771359150084),(1949,106115019817084),(1950,436884902143983641),(1951,161082346160172),(1952,68726725238869),(1953,391853304118059033),(1954,88515048620080),(1955,1112492474403037348),(1956,328789163828871193),(1958,1035941177416278183),(1959,279808000370424894123485380652),(1960,2398315446753254703125),(1961,69827377856572),(1962,572025878662881333),(1963,31133455732189113677299716),(1964,2576175538225075449395465706487852),(1966,4058747620857078947877),(1967,495452590168531017),(1968,4685981954812607651913),(1969,65289853441461269392728214),(1970,508966136688746544),(1971,65288783381669163635449991),(1972,1035941177416278159),(1973,572025879736934465),(1974,810742502202318997),(1975,222852783928994738480156295172),(1976,68723436593188),(1977,572024229798355023),(1978,200664764760108),(1979,7121010718784983629848),(1980,436891499951816712),(1981,382843355748802585),(1982,69826370871355),(1983,25691813696313195137073177),(1984,27203967239144242183143449),(1985,1116994423688986677),(1986,360328106927792153),(1987,8302034751047320469649),(1988,283753167957860360),(1989,508942496182009897),(1990,860249655597301801),(1991,68726725271643),(1992,238713322789208069),(1993,68726724976693),(1994,14610393325660497461292),(1995,508942496182009901),(1996,572019281995948057),(1997,62129789599789),(1998,15053052131384536809517),(1999,508967237274173517),(2000,4501284810151336255514),(2001,436895898468458528),(2003,563017031214809165),(2004,52232104517700),(2005,4685981961960171290686),(2006,563017029469773901),(2008,1139540463197888669),(2009,41210611658986026595257867047414210710),(2010,67627347927078),(2011,572019281996005414),(2012,33551012273072582468943916),(2014,702640713217327184),(2015,815244451555475517),(2016,56631426015279),(2017,53332622876701),(2018,508950742452011053),(2019,436895897461628957),(2020,74357719596934553157288071),(2021,65289927296000907107434631),(2022,14647097629632178044934),(2024,391835709247488007),(2025,756652571858640921),(2026,98531217785703672605704233),(2027,62128782958640),(2031,9408979023552627589310),(2032,563012081533165616),(2033,47834460495897),(2034,441403896880578610),(2035,572025878461669447),(2036,37480242601799905253621788),(2037,12839492374438441771036),(2038,68725584339004),(2039,2515254027570674695224633979879428),(2040,14610258207224705490976),(2041,10847144905045612494854),(2042,216195324518277137),(2043,319778115947659271),(2044,10773132748769539981316),(2047,76473561164686140237529182),(2048,1646704),(2054,423364206113587226),(2055,141304358510688),(2056,51682885672985),(2057,5132063715993626837453504102244504),(2059,917576),(2060,9445872508948314046492),(2064,436899746759057433),(2068,21103259213192929372145870189560504326),(2069,4501505510174121058354),(2071,1148557005347880988),(2072,106113677860892),(2073,1139510219983552540),(2074,1148541615004565708),(2075,9334921795540850835480),(2076,140754603188412),(2077,69825297096763),(2078,15053115172981817532478),(2079,490917101146767368),(2081,139100905013276),(2082,2576173057811192995662985037332508),(2083,1783487578738401321),(2085,1639378441399410732),(2086,1783494178157273166),(2091,217707664891948)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2598594,get4 s2598594 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2598594 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12740c980030329 0x1042a18d210a82 0x2742f28521013a 0x15742298fd48007) (w 0x79424281571d02 0x208c08381191496 0x20ac4018fe90fc6 0x202a0cac53d0a42)) (q (w 0x17340ca4197835a 0x65e2fa859f032e 0xb9c0ca85cd06d5 0x238c2cf85f5032e) (w 0x17d40c98a36832b 0x1fb406841978bde 0x64c52480e50fc6 0x17d400f81971746))) (q (q (w 0x198449640d18bde 0x3442119016835b 0xd8406841b58a42 0x14fc0dac1b505ce) (w 0x6562908909032a 0x654471903711f1 0x23ea0cac0fd1212 0x1e5c48241e9855a)) (q (w 0x41c52542199202 0xe7c2fb81948497 0x17940018041013a 0x1ae47314003813a) (w 0x5423e41958e3a 0x24741158d94855b 0xb4e1b388b1129e 0xd1411582970831)))) (q (q (q (w 0xc5617386d485bb 0x6de0db81b107e5 0xab2169c2d311ed 0xabc35642ad8932) (w 0x8e21aec6cd0daa 0x179404e435f8522 0xec7fc436184c2 0x2272021c55d0086)) (q (w 0x12ec0214369868a 0x1f343e787f70fc2 0x160028001023e 0x1b3435682d50da9) (w 0x47e149867c8087 0xb7420e82c11511 0xe7e3c783450456 0x8ac3c781e91209))) (q (q (w 0x8e40f241e99202 0x308c82387df0f62 0x98402085211fc2 0x22740f4890a83cb) (w 0x127c1c481e511f2 0x3f4c02080d10846 0xd84130809d0bb2 0x173c29f8119020e)) (q (w 0x98404e85f70a42 0x87411588c083cb 0xa5c1cf877883d3 0x22743c781e9052f) (w 0x23e41b4890b1202 0x3f4c0f285f711c6 0x98404e85d90082 0x984001836101fa))))) (q (q (q (q (w 0xe2609988b683cb 0x1047e98af11eed 0x79471b88f904c2 0x2742fb82610006) (w 0x127c06841e584c2 0x173c1ca853f0ea6 0x984020809d0a42 0x6d404e40d183ca)) (q (w 0x9840f2853f0082 0xb6c2d241b58a42 0x190c41944718942 0x31a411c86e504d2) (w 0x11c41c183930e8e 0x12ec826882b0fbe 0x39f477980e70aba 0x7947e980410a42))) (q (q (w 0x172c130809d0b3e 0xb9c2fa87ca81cf 0x356c11cc2d105b6 0x167c2e5800501ce) (w 0x10404e8521036a 0xd840f282611fa6 0x352c2ae400581a2 0x1fb40aa881901aa)) (q (w 0x65c417848b0fc6 0x3460c985f51746 0x10406885f508e1 0x38dc04e8d210a86) (w 0x142a085cb15e2 0x10613081e50a42 0x8400c823904dd 0x172c2a18af11c6e)))) (q (q (q (w 0x2740f280050a82 0xc020852104c2 0x92c2a1400384c2 0x1063598a88800b) (w 0x2763c7878d1295 0x105a068c1150a81 0xec44b540418082 0x39e20e841f01ab)) (q (w 0xbcc17d8a8919d9 0x392476d40e781ce 0x1bbc3a941938c46 0x1c4c0cbc37d067a) (w 0xd0c0dacd5d047e 0x35740878c2a83cb 0x10840f24239915e 0x3f45a285210a7e))) (q (q (w 0x262c5a280fd0472 0x107c17d896a83cb 0x29d444e42398832 0x7964c581e506c3) (w 0x272238c003119d 0x1bec4b587770bca 0x357419e83b10dea 0xd342ec823f0e26)) (q (w 0x1bec3398cee813b 0xcf431e83ff0dea 0x8fc3898d5d16c2 0x64c0f7861501ce) (w 0x176c29f8421003e 0x3f42ec85210bc2 0x8ac14b43ff869a 0x108442842978f1e)))))) (q (q (q (q (q (w 0x35745b0837d0a7e 0xffc4a6823f0e26 0xd3407e82970a42 0x27607e809d0bb2) (w 0x2b7449382b90a7d 0x231410e85e51296 0xd3429088f10236 0x46c0f4429781fa)) (q (w 0x198c14b43ff93fe 0xa5e0f28471013a 0x1d4c1be900f0471 0x148429f82951722) (w 0x12162f785f5023a 0x2b7449582950a7d 0x17d42f78485129a 0xffc471834d0a42))) (q (q (w 0x3f404e82970bca 0x2aca04ec1e508e2 0xae447b42958aa6 0x8ac56e892d036a) (w 0x14fc21085e5129e 0x148407e809d12ba 0x262c0f28471069a 0x1c4c0cb8336813b)) (q (w 0x27604e88f8832f 0x29820cbc23f032d 0x45429c88ed2026 0x150407e889d1b2e) (w 0x1c8c29085530bca 0x6d65a2809d0bb2 0x26ea0f2c3a91395 0x272c20e42979656)))) (q (q (q (w 0xee41d4848592d6 0xa5a250c7850472 0x262a14bc3b50f0a 0x341445945a581fa) (w 0x3f41cf88cd0236 0x1d644b587790a82 0xc29088d90e16 0x272c4f8439f8f0a)) (q (w 0x1e141da8dfd0eb2 0xffc25045a9869a 0xe7c2d48541069a 0x2742ec85210bca) (w 0xdd44e5439f836a 0xeec5088419039a 0x3f4169811b1196 0x8ac1b3834d02c2))) (q (q (w 0x37f44e541cd929e 0x7342a042d3909e 0x6d41cf88e1052a 0x23e404e80030a42) (w 0x1bd418b8b9c813b 0x27220dac70f1b06 0x45444e41cd8dce 0xdd65f38e02852b)) (q (w 0x24241cfc38f0ea5 0xfc2ae43ff91c6 0x34240b885a98f72 0x17be29082150206) (w 0xc9a0cbc1971211 0x125c24546158dba 0x14fc00f90210bde 0x2ba22f7c98b0a42))))) (q (q (q (q (w 0x148408181510b52 0x186e245889d0b53 0x3f40018197119d 0x148429f84211316) (w 0x18c60478884832f 0x34240b2881f04c5 0x186c25d84b70aba 0x148429f801f013a)) (q (w 0x2c12131c98b113a 0x19cc1be823f0e26 0x3f41318f8f1fda 0x148429f84211316) (w 0xc7400189f7168a 0x19a44674197832e 0x65c21188fb04c7 0x2424290853f0006))) (q (q (w 0x186e32b8902832f 0x35c25d84c10c8e 0xe3c3a78fed0db2 0x150400188cf11c6) (w 0x148404e81970a7e 0x35c24f83fe81af 0x148404e81970a7e 0x65e2c78e5281af)) (q (w 0xffe1bf838b0ff1 0x122a06bc0d71211 0x18543a745a98b52 0x2ef435c8e0e8cf7) (w 0x1e0c39d871d1cc6 0x17842ed85ee8ddf 0x150408790328bdf 0x274290889d0bde)))) (q (q (q (w 0x83c0c945ef81ae 0x198c1e08905116e 0x14fc00f84711a86 0x17842ed898b01fa) (w 0x17bc06b809d0a42 0x1e0c2d281b48327 0x242c467890113ee 0x64c18e83e50006)) (q (w 0x17bc06b809d0bb2 0x64e1b08540813b 0x298444b811b1135 0x148404e81928b4b) (w 0x163c15c88fa8327 0x1e0c45b821f0c52 0x176447189010236 0x148404e85410a7e))) (q (q (w 0x242c2f280d70326 0x35e5229038813b 0x16a20c9c497179d 0x2742cf8eed0226) (w 0x89407342b98bea 0xae447c83430f1e 0x172c5a2889d1202 0x16a648488b7013a)) (q (w 0x24222f7c1f102d9 0x16a604e85a90b9e 0x40bc47c85cd0571 0x2742d489a9113a) (w 0x39fc46c42b98bca 0x1cde2f289008b53 0x14840a48e730c35 0x233c0998add11f6))))))) (q (q (q (q (q (q (w 0x3a2a39cc21f0006 0x1ce40c387518116 0x27dc45b8133043e 0x39a39cc003119e) (w 0x173c39c47598f1e 0x1ce639b82b9013a 0x9cc24982bd1b75 0x1f0e6dc82550952)) (q (w 0xccc0df800f0c4a 0x49c09b817d0302 0xc0da88ce82fb 0x1f0a0dac7830bb2) (w 0x3c0d0862b0106 0x49c09b833302fa 0x28f45ce86f3036a 0x27140d48757075a))) (q (q (w 0x1cec387902f0f06 0x233c4fb89091e76 0xae42f285d90006 0x6320bec7390e6e) (w 0x12120dac0930b1e 0x1e3c11c83a7076e 0x35e3c180d68573 0x238a242c05d02e1)) (q (w 0x544708417d82fa 0xa1c1e889e28e73 0xcb41fc83f30622 0x7d41c6811b15a6) (w 0x22747f1817c8f87 0x22dc15c88f88f8b 0x183c45b8a01119e 0x87c45c42b99362)))) (q (q (q (w 0xc15c47c78456 0x1f263e287370573 0x240a3e5c21f116d 0x112c22988fb0cba) (w 0x148415981570aba 0x8407787b88f9f 0x150c194832d0626 0xe3c2fa848b0f9e)) (q (w 0x1f242cf85210b96 0xc467809d02fa 0x217482586cc81df 0xdac42384c105c6) (w 0x12745fe85d51fd2 0x240a1b5c9090b3e 0x11dc22480d7032a 0x163c26c88fb06d6))) (q (q (w 0x24243c186290c56 0x1f2c30785d901de 0x27439b87c50f92 0xca421284a481af) (w 0x148400d82b30a86 0x22da00dc5f50916 0x8ac47c40d781ae 0x6563e2873701df)) (q (w 0x2922159c5f50f85 0xcb401085f50036 0x14840ca838d10e6 0x17340be811b0b3e) (w 0x242200dc09d01ae 0x233c0cac8f90942 0x173c3e280031362 0xacc00d809d01ae))))) (q (q (q (q (w 0x2742cf80d70b9a 0x227200dc90b02fa 0x35e00d809da022 0x391a0bec4cf0ee5) (w 0x3f430e82b383de 0x1c8c2a985391316 0x524238836b8c1e 0x58400189b312ca)) (q (w 0x242481884a0894b 0xc46781611366 0x12942e085c311f2 0xdaa250c01b01ae) (w 0x34a1b5c9650292 0x11bc3d540d38b82 0x14fc072801f092e 0x1564022898b0c32))) (q (q (w 0x2412252c9650a42 0x1e040f7821b15a2 0x1c8c2a989f31f66 0x14e4471873b0c1e) (w 0x242446788b70292 0x170c2e089650006 0x175600d80d7094a 0x1eae00d8c950949)) (q (w 0x66c806869d0c91 0xcb4188838b13c6 0x150c010832b109a 0x1ec478387d51c12) (w 0x5547f884b51786 0x378446e820319fe 0x25942908559008a 0x12942e185bf0b66)))) (q (q (q (w 0x259402280d30006 0x12942ea85210ab2 0x12863d5801b0942 0x34c3d5c66911f5) (w 0x14842ac8965008a 0x6c25084a50baa 0x128657e889c81a7 0x1d622eac151113d)) (q (w 0x240447c88e30456 0x1f0e0a489648eb3 0xc4ce875908e1 0x16aa3acc0d301ae) (w 0x1cbc6d847c58e5e 0xe543a9874f093e 0x14fc07280c30232 0x156402281610a82))) (q (q (w 0x186a061c9650a42 0x1f2647d861b8892 0xe2400188cf036a 0x173c0a4800313ee) (w 0x259429085591202 0x1562061c8e30186 0x11c40da85210f92 0x34c48089650292)) (q (w 0xc06b89f70036 0x9cc15f8b6e8713 0x28f4007808304aa 0x242438789c50666) (w 0x5241c48127026e 0x14844fb847112ca 0x35c06189010006 0x30e00d80d30eb2)))))) (q (q (q (q (q (w 0x1484221828f0009 0x30c47140058b76 0x8414780b28187 0xcb42a183130713) (w 0x1d667f685210652 0x3702069c0d31201 0x46c15c47cf8d2e 0x1f4e06980d70186)) (q (w 0x35c0698af10571 0x3bc0ca42b98fa6 0xae400189b1119e 0x14fa0cac0d701a6) (w 0x1484221828f209a 0xfcc17090568573 0x286a3e9c1ff07f2 0x234c43e821f0b1e))) (q (q (w 0x8a443d47d79166 0x65c47d47d9843e 0x5243e987d70fb2 0x4743d882b901fa) (w 0xe3c7f687590212 0x11400185211706 0x31741ff87d28573 0x1f2c0cb87c88eb3)) (q (w 0x3f40a48003119e 0x259429085590236 0x30c06980d70036 0xc4c1c4832c8f93) (w 0x1f2c569838d0b76 0x14842a18541008a 0x18a459890348713 0x1e0c2c787cb9d2a)))) (q (q (q (w 0x11c430d890911f6 0x25942ac82b90712 0x1f2406980d70036 0x6e06181950a42) (w 0x242a061c5c31195 0x1a74369401b8036 0x35e2fb801a81a7 0x6562dc8e4d0dc9)) (q (w 0x3c1a15cc1511141 0xd8c14786e50c82 0x1d9c25e804502aa 0x16e42a185210ab2) (w 0x1cb44c589650b96 0x27b21b1c01b0a42 0xe2638783b51686 0x2d2320c0d70139))) (q (q (w 0x165205ac24b0f72 0x41c05a424b8cd2 0x2aa41b540b58232 0x11c41158901043a) (w 0x35c3208003133a 0x4661258da0820f 0x49c09b800f0106 0x25940a48fb31c8e)) (q (w 0x1c8c2a985390c1e 0xcdc13884148497 0x20ac5af8c748f93 0x21ec2dc853d0892) (w 0xecc5a4899113aa 0x12f415b87c906fa 0x156459a805b011e 0x5247d681870316))))) (q (q (q (q (w 0x258c1b189650796 0x92c00d85210e5a 0xc4ce80d7020e 0x16a23e4c4710c82) (w 0x1c8c2a985390f86 0xb4c48445a98006 0x92c3e485a90f87 0xc4ce80d7020e)) (q (w 0x462125c4710c82 0x154c29c89650292 0x1f0c00780830e46 0x95404182728233) (w 0x4dc1b1811884ab 0x92c07e8133024e 0x19044ce8471020e 0x238c47c80d70006))) (q (q (w 0x4662128efa820f 0x92e08181130f71 0x11e21b1c6a10ed1 0x1096225855d0076) (w 0x11f22d4cb790035 0xab482246418932 0x46405a853f1de6 0x11457783d50e66)) (q (w 0x259407285a90ab2 0x58400d85211dd2 0x63205ac10701ae 0x2d430785950ea2) (w 0x52439185530a72 0x11c41a480d712ca 0x1cb40ca40b588da 0x1482241958a42)))) (q (q (q (w 0x1145bc83d502aa 0x183c1598620855b 0x150c24e846f055a 0x154c29c80b51316) (w 0x52429085590e46 0x6c08380d712ca 0x156205ac4710692 0x150c24e8965055a)) (q (w 0x6c07e898b0a42 0x3f42a1846f19fe 0x148406b8559016a 0x6d447d40b5820e) (w 0x11c4156c3491202 0x35c4b280b50292 0x16a67df83f48567 0x66c27b81eb018a))) (q (q (w 0x1f5441c8ceb07aa 0x12d463288031e0e 0x16cc72381ef0c42 0x183c69884a50b7e) (w 0x154c29c80e50566 0x1140a48c3f0e46 0x35c4b285210ab2 0x11c41a4801b020e)) (q (w 0x52415640c5816a 0x1a9c75c85a8855b 0x3c1c67583d50eda 0x391c0f78621096a) (w 0x1274156860f0b66 0x14e4062898b0a86 0x52461f87230aa6 0x25942908559008a)))))))) (q (q (q (q (q (q (q (w 0xd2400d810701ae 0x23ea062c0b508e2 0x1c3c66742ad9be2 0x63c2c7890916a6) (w 0x19b444742b38692 0x1d441598229110a 0xe441fa82e11202 0x7d47838ce91646)) (q (w 0x1ccc3b69045097a 0x2de457783d50e56 0x1140a48c3f0aa6 0x6c4b285210ab2) (w 0x34c445b42b3893a 0x4cc4c585430566 0x11c405a80c501fa 0x6c083852101ae))) (q (q (w 0x6c711889c816b 0x2d647180b5020e 0x150a062c291064d 0x13fc315410786c2) (w 0x1e8c3cb891a8567 0xd2660783f085c3 0x65614783130329 0xcb41488021046d)) (q (w 0x1b3a238c38f0e9a 0x1ec482644a58d42 0x150c29f8109023a 0x7a415689008b53) (w 0x5444d983ef113a 0x209422b847116ae 0x41342e081950fbe 0x3eb40a4853d0b72)))) (q (q (q (w 0x12f42d48b830e5a 0x14842ac8045166a 0x42408e8a38832b 0x26442a08e172076) (w 0x2cd402282b7032a 0x1cb44b189650ab2 0x2d400d80030a42 0x11f4318419581ae)) (q (w 0x1e43ec8499030e 0x5841ea8759207a 0x3b8c05541b5836a 0x410c7d881d1095e) (w 0x6d4045808f11f2 0x6d645b821f030e 0x1d6481e80790c81 0x23ec0da89b107aa))) (q (q (w 0x1ee410f87bf032e 0x22dc3d787b70f62 0x42408d811d008a 0x5242a1855901fa) (w 0x6c001852112ca 0x24240b080d7016a 0x8747234079832a 0x66407e89b311f2)) (q (w 0x259445b81490a86 0x58403c89010b86 0x1c8c29085530a72 0x41c06b80b50006) (w 0x1e605a831d0a42 0x127443b83d52089 0x35c29085590036 0x15642378cff016a))))) (q (q (q (q (w 0x410a083c0d70a42 0x20840aa8157000a 0x23e4115879b0ab2 0x14844b281071362) (w 0x1c2c06b801b0006 0x160ca890900f2 0x8740128ed3001d 0xa3c45b904301c6)) (q (w 0x16542d985c30ab2 0x5244d888f91202 0x11b44b28107000a 0x1c8c29085530a72) (w 0x242403c80d70006 0x35c04e87ab032a 0x1b740f185aa800b 0x3ba48148119207a))) (q (q (w 0x3824084853f0846 0x14842a08559008a 0x1ec43db8758804b 0x86c50080451116) (w 0x47472388c10ab2 0x52407e81090236 0x14e44b2898b06d6 0x148405a87230aa6)) (q (w 0x27610f819680f3 0x240403c8a2d1361 0x22dc01288fb013a 0x262c0a480fd0236) (w 0x35c00d800312ca 0x2d400280d1113a 0xe00188cf0a42 0x16194828d046d)))) (q (q (q (w 0x299200dc49908ed 0xa4c600402583ee 0x1d6a04ec2b700f3 0x142c24940b58f26) (w 0xc14020877881a3 0x144c31740418f1a 0x1ad436b40d78f2e 0x41e34c8b2c81c7)) (q (w 0xa0a0cac3c11681 0xc48341978d1e 0x6d611084148333 0x26da0f4c6670331) (w 0x19d478b428f8b22 0x22d41dd88e4855b 0x2cf4785800e86d7 0x1b5425c86ce87df))) (q (q (w 0x16a61648a4488e3 0xd22318c45d0925 0xab465a434987a6 0x1d660108a088ea3) (w 0x1f0e23c803d0c95 0x1f2634c844915f1 0x278a3e9c4d10905 0x2f023ebc5cb0b72)) (q (w 0x3dd433e47d986fa 0x1f9e2f1895e8fc3 0x1fbe10984f10c45 0x1fce35886850dad) (w 0x18ba400c7b120ad 0x2c7411c48098a12 0x87458e841e8473 0x8e610e82389017)))))) (q (q (q (q (q (w 0x8e41ef82f30839 0x114c7384239843a 0xcac1c582369023 0x132c249481b8652) (w 0x20d626c84769067 0x33a241bca451389 0x1424249483d87aa 0x206a422c4ff107f)) (q (w 0x378c485484d8dc2 0x106415e829a909f 0x2522439c41f10bb 0x194c461487f8ca6) (w 0x23363298902916b 0x37724b2c6e10c8d 0x233459084490a42 0x265e76f87769317))) (q (q (w 0x1dd24cec21d19d9 0x230c5bf896b0d72 0x26de39d83b90776 0x2704347899d1169) (w 0x22d61a78703136e 0x29ea4cec7031341 0x87442e49b780ea 0x2944465485d9422)) (q (w 0x2176290885d1377 0x253c42e83bb1375 0xd3c14787030a42 0x22d4528887e90bb) (w 0x21fe1a7828f0a42 0x25ac5de85d912bd 0x21fc4ce85210772 0x22747648b2110ba)))) (q (q (q (w 0x134c5de485d9316 0x23e243fc73b0eea 0x1bec67d485d90ba 0x28fc74e8810916b) (w 0x226c1a383889317 0xcdc45a8d6a8713 0x1f9c476489b8e06 0x194c44d88b591de)) (q (w 0x26ee1a7828f0a42 0xd3c4dd889b11ed 0x194c3f388ee9377 0x26fe1da88f711da) (w 0xd3c290828f1376 0x7360e688e29377 0x238a4ddc9bb069e 0xe244dd89c9876a))) (q (q (w 0x1cfc18b8afe8713 0x23da40ac8150506 0xaf43298815116a 0x1c0c2908419083e) (w 0x337c1478181137e 0x240215ec34f0a42 0x164448589030fce 0xd3c29088e31602)) (q (w 0x22744e482bd0e32 0xaf642e8b210712 0x1c8c4e683b51339 0x23ba1c4c71719be) (w 0x17943ba86b912be 0xed44768b7f12d6 0x16441c4899d0772 0x1cec38b889d19be))))) (q (q (q (q (w 0xaf642e8521057a 0xe2639d87030eb5 0xaf655282bd11f1 0x5b23f3c21314d1) (w 0x21760a8881583fa 0x219a45ac2131c51 0x54473948ed837a 0x148459088cd133b)) (q (w 0xd1c47142bd857a 0x26fe26f8c389377 0x270215ec2bd120d 0x31e464649c194a6) (w 0x2dfc35c8f24939b 0x9847c149d59dbe 0x27c618980b293db 0xaf24ffc2a711d9))) (q (q (w 0x197c48342bd8006 0x282651a84789403 0x65a50dc6c1154d 0x1a343ab41978e7e) (w 0x132481a8628945b 0x292e26f8bce9473 0xaf2530c3d310cd 0x1840b84a659dda)) (q (w 0x29d603b817294d3 0x14844af4aa5842a 0xf2c10183f495a3 0x25546428aa706fa) (w 0x19cc34b8ad11daa 0xb9c32986d50da6 0xfd615e890509d6 0xfd2569cad11205)))) (q (q (q (w 0x257c46d43f58bca 0xfd42f285210ca6 0x164410f862e87eb 0x1d6c0cb875c91b7) (w 0x93c1364197948a 0x257c4544a4580ca 0x2bfe15e85211dda 0x87c26490351739)) (q (w 0x2d41d787170b22 0x2d6381873b145a 0x3a2468882c9106d 0x240405a8aff0bb2) (w 0xaf438b870307ca 0x34441648e0e875f 0x11242ac85d91d12 0x1cec38185211292))) (q (q (w 0x21fc50d4aff8e2e 0x2c064af89029437 0x3a9c582c36f0789 0x1764688873b138a) (w 0xf941d78aff15a6 0xd821d7c2bd0e06 0xaf41f28901016a 0xebc08d88b7075e)) (q (w 0x2d61fa86531216 0x257a1b0c2e71461 0xfd64a483af8bee 0x194c569c3af1205) (w 0x2d605a8aff8a42 0x2b423b2c7650da5 0x154c32989551566 0x2cae3bf8793129e))))))) (q (q (q (q (q (q (w 0x2b4259ec06514f5 0x257c4a84ad18bca 0x252c2f185210ca6 0x2d0605a8b2b0f26) (w 0xfd25a1c3610579 0x1e4c2908b430ca6 0xf543b643f59656 0x2d0e03281189657)) (q (w 0xfd605a83f51681 0x35ea5a0c2d907fd 0x1dfc47082bd0406 0x2d43c988d909d6) (w 0x280447183f511ba 0xfd648380b59642 0xc9a5a2c69b1e9d 0x4c454c4b538466))) (q (q (w 0x69e2d781a69533 0x2fa22d7c3d507e1 0x12bc1514b5f805e 0x12be2bb8e9a8547) (w 0x3b325b7c6051ce9 0x15bc7974b838e36 0x2e8e3c58e6a9723 0x3ca25dec71319e9)) (q (w 0xd0c14b4bc18aea 0x28b63858a2c852f 0x3c525f4c5271d41 0xd0c0734bfd8ae6) (w 0xb4e1a182d281cf 0x34d211cc34d0471 0x1c2c0cb4c2b8bd6 0xb763c782dc832f)))) (q (q (q (w 0x302020c3430081 0x12dc68340c18896 0x30b65da8e788897 0x50419b870f19f1) (w 0x18d42a34c2f8782 0x1bc43ab85830de6 0x2c363c98703161a 0x282601c03f1805)) (q (w 0xe6c77c40a1844e 0x31962ec8b9c988f 0x257a4cec5211339 0x240c1c483ad18ca) (w 0x1c5c15e83e50a42 0x194c590890b0efe 0xd844824389816a 0xaf432f890118cb))) (q (q (w 0xa3c38c8ad298eb 0x14845108c75113a 0x28da147ca65063a 0x233a38cc4e500de) (w 0x2d41c48b21051e 0x1cc0b9428f8cce 0x227251bc2110713 0x17dc41e4a658b22)) (q (w 0xa3e147890695a7 0x11e263ac2930d9d 0x5b238cc4770e32 0x29b43564c79840e) (w 0x29b611a832a8d5b 0xaf2642c46d1641 0x242c32f88cf18ca 0xfda632c9071202))))) (q (q (q (q (w 0x124c173887f0796 0x28b47328717120a 0x227410a877f0e76 0xfd415e828f0942) (w 0x2e72667cc650cbe 0x2c82677c77f0e2e 0x33bc2ec85211602 0xd2c44d8653075a)) (q (w 0xf9414780fd199e 0x31943bf83f5057a 0x21c0c442bd919e 0x240415e890687eb) (w 0x242c1d78b20857b 0xebe29086531206 0x226e39d8d630941 0xebc44d834b0e09))) (q (q (w 0x2d615e828f016a 0x241a147c11b116d 0x3ed44bd40b5816a 0x2d60f480b4857b) (w 0x7a617182d90ff5 0xa0a05ac0030169 0xebe3878a3d17c2 0x226e37b86eb0eb5)) (q (w 0x5b24bdc4730c41 0x54c0b64b01829a 0x38742d0855897c3 0x156a632c8271056) (w 0x20ac63285a102a6 0x94a677c4df199f 0x110463e4cf5807a 0x33e6329890698fb)))) (q (q (q (w 0xa6a4d0c9d51341 0x262214dc41b05ea 0x21b6386873b10da 0x28fc29387b91785) (w 0x178c31084df1d46 0x342c2938a3e93ab 0x33ee03684db08e6 0xdf482189ff16fd)) (q (w 0x341e1bf8c6893ff 0x2272688ce570c41 0x1954486485d90ba 0xfcc5a083f69a3b) (w 0x3fca690c3cf1683 0x3bb468e4d31846a 0x34760a8816f00ee 0x347668e8eed11a1))) (q (q (w 0x1c3434684370c79 0x27fe1f289fe9a87 0x1e6c4ff8aad10e5 0xd5c4808fd10e1a) (w 0x347446788e311fa 0x217467c8723016a 0x136c685485d913a 0x33e617183ce955b)) (q (w 0x34761c083910ff1 0x33e61f98cf907f1 0x17b429387330b55 0xe141cb87f88b57) (w 0x33e413a83fe872f 0x195c42e42759a42 0x3486188832890bb 0xe2c196828707f1)))))) (q (q (q (q (q (w 0x358e71188f89a97 0x8547548cef04e9 0x187431084eb0bc6 0xfca677c2150bc6) (w 0x284c2a44d6b842a 0x12f401f8ea29b07 0x4440b2855f1372 0x3ad26cac5e30202)) (q (w 0x149c74e8a0507a6 0x365e2f184db1a16 0x20bc2a784e51e3d 0x156c5d0851f0a4e) (w 0x36c611288729b43 0x22dc480904306ae 0xf9442e810d0cae 0x27626e0c70d1ac6))) (q (q (w 0x19742cd4ddd8776 0x410c3ad86f9138e 0x183c1f285530e1a 0x13140b18da09bdb) (w 0x36862f180fd19b2 0x4440a9816313a9 0x365455189d58202 0x27540f781709547)) (q (w 0xd5c6d088731b2a 0x18fc4829043119e 0x37b438683e50222 0x3f40868d631b82) (w 0x19642cd435790ba 0xeec3ad86f9138e 0x37043078357116e 0x43407e85530e1a)))) (q (q (q (w 0x33621abcd6310ba 0xd5c47e49d583fa 0x1e6c4804357816a 0x2a8a6cacd6306ae) (w 0x147c2ad4aa388da 0x33644e381631b43 0x3f42a988fb0b36 0x1e6c31f89051546)) (q (w 0x365447e85e30f32 0x358c1ab885d016a 0x2edc2cd8ae486af 0x11e2551c46d00ee) (w 0x54c5344ae5892e 0x12f42938c189ac7 0x157c3f3855b1372 0xd5c47147e78bc6))) (q (q (w 0xeec3cd8db086af 0x36c639e8e449b2b 0xd5a6e0cf5104dd 0x365c31043578ca6) (w 0xfca6cbc5e31ef2 0x1ae478e81fb0796 0x271441b878306fa 0x22dc48589010e76)) (q (w 0x1c3442e810d06ae 0x2684465483791f2 0x36dc4854ded8e1a 0x4341ab88371bda) (w 0x17f4068483790ba 0x2b9a6f6c4c90c5e 0x67c2494ae7856e 0x2d441b88fc9be3))))) (q (q (q (q (w 0x218c6ff835c906f 0x1ebc3dc855b14aa 0x3b5c212816502d2 0x152428f8421176e) (w 0x11b4275859b138e 0x40408880fd0aa6 0x137c75141658c1e 0x18fc0b2890486bb)) (q (w 0x59642e8357106e 0x5c4310803f06b9 0x18fc0fe85e50ec2 0x39042f28da086af) (w 0x3f40a88357124e 0x20dc0b281010222 0xfc4df416590ba 0x390c0b886211d52))) (q (q (w 0x7f42f2876117d2 0x1d140b2893502a2 0x20dc42e8111016a 0xfc25a8c3882cb) (w 0x390c0b886211d52 0x5440fe876117d2 0x23e21abc5531566 0x36dc0fe875b1892)) (q (w 0x1e0471783cb116e 0x4343a283570e76 0x59441b885d0222 0x59605a88fd0e1a) (w 0xd5e246848f0c11 0x596471865302c9 0x156a1aec3710789 0x4821e2c5ed0a4e)))) (q (q (q (w 0x3e52212c7ad0f9a 0x139436a86d30cf2 0x2e8233cc82f208e 0x22720abc7b102ae) (w 0x2f54618416582ca 0xc9a3e6cea90c42 0x171c4f148378dc6 0x2fcc53083f090bb)) (q (w 0xb9c175887c937f 0x21f45ba88dc90fb 0x21f60f7822910e2 0x119c32784d500b1) (w 0x36742fb891c80b3 0x2e8433c44d58bb2 0x22da530c55b0a4e 0x31264858c3190ee))) (q (q (w 0x37de0b28da1826a 0x95c04180591425 0x1bcc2a4843d001e 0x271c29785310dfa) (w 0xd546fb81650b0a 0x87c624405987ca 0x1646d0818b04af 0x26c202cc1650b0a)) (q (w 0x362624c16504c2 0x101c5af8519016e 0x3a9c6f2865516fe 0x124c39e852f0eb6) (w 0x1e6c31784c91b7a 0x5fc0078c4906aa 0x4a42c2870d0306 0x5fe0b281350272))))))))) (q (q (q (q (q (q (q (q (w 0x27fc0c1c79b10e5 0x63c04188cf11f2 0x5fc00780ef0072 0x3f402c85850e1a) (w 0x5fe0b281390252 0x14c42a48ab50311 0xd52203c585138e 0x18d42a8818b0f36)) (q (w 0x15240c484070106 0x1640bf80ef0b0a 0x354a02cc8e302ca 0x16146d089c70a62) (w 0x129c419417f82ca 0x176412b8626880f 0x14c32784070ab6 0x1bf4297817f00aa))) (q (q (w 0x271c2a486f30a3e 0x5240b285851b42 0x60c47c405580b2 0x13544c1832906fa) (w 0x1c3407e817502ee 0x156a0bfc1490b0a 0x5fc4e3851f09aa 0x5240b2858500aa)) (q (w 0x15648088e300b2 0x18bc264897f107d 0x3ba02cc7970b0a 0x242c02c821f1862) (w 0x24040b2805500b3 0x2dfa02ac65311c6 0x3be20e841f0586 0x5fe386852f0a8d)))) (q (q (q (w 0x22da12bcedf10fd 0x101e6db889d0e72 0x23b226ac6df0ab1 0x1b5a2a8c10d02a6) (w 0x5b2419c8950a06 0x337a2a8c10d0aa2 0x25ac728487f8b16 0x1b8c4af49ff8772)) (q (w 0x1a2414c86d6956b 0x23e41c688b68d13 0x9f413f83e096bf 0x337e3868d589893) (w 0x23b60868fd111d9 0x7826a9c6f90a8d 0x786386854f01fa 0x356631e8f6d0a9d))) (q (q (w 0xea45bf8c8d01c5 0x25d609d897481c7 0x36226a6c3df1a99 0x16246c64d89840a) (w 0x161481a8d9c9b1b 0x238a6d0cde70d1a 0x101e4d48da1080e 0x36e469c8d9106b9)) (q (w 0x161438689c50a5e 0x23dc15388ec86bb 0x27ac1be8b7f1196 0x23b6386875b19be) (w 0x36462c2822b0991 0x2dfc35ec6bd1a99 0x2c126a6c70d138a 0x132c6dd897d1a72))))) (q (q (q (q (w 0x16142648625043e 0x119c3274da18c06 0x189212cc6bb04b2 0x124a233c58109f6) (w 0x5121aec35d1b42 0x1be46f240f181e2 0x1aee2c18d8689f7 0x1c3439e8b8702fd)) (q (w 0x1d6c31a84fa970f 0x294a27dc70d0eba 0x13ea6d0cde70c06 0x3f40b744fb8b06) (w 0xefe1df83ae9bef 0x2bba6fcc2f716fd 0x37fe469895f0db6 0x138c2e3c5c70c45))) (q (q (w 0x381e16883f69c07 0x331a70ec10b1a11 0x38be2a581890a62 0x122c60c80670f71) (w 0x4340b98b0117c2 0x178c3108ea917aa 0x16247808e2e9603 0x22d670e88b497c3)) (q (w 0x30644f183910b4d 0x18847548bd51cae 0x381a2d3c5e3187e 0x7dc4654c3f87a6) (w 0x38766f0890a9c0f 0x38c26c85031f79 0x78450988f91aae 0x276439e86f90d02)))) (q (q (q (w 0x38e70e85e31a92 0x1b5c4738b071069 0x356464686610842 0x1c341da83b90ca2) (w 0x1be437b89d90d02 0x284a41acd490e7e 0xbe42a786d70a06 0x83444f88830276)) (q (w 0x307c4414503953a 0x136436b82f90cc2 0xefc70085030c42 0x38c41a88e5177a) (w 0x1cac39e87670d2e 0x1c346a489d90df2 0x38e70e85e30d02 0x20da281c1f71171))) (q (q (w 0x2acc592895f04ca 0x2554496844908f2 0x10c44678ebf0aa6 0x378432881e10842) (w 0x27641be8d490df2 0x2e5c199854e906b 0xb9441948378e1a 0x284c35a83f9059e)) (q (w 0xefc80c820f106e 0x1b143a288d511ee 0x1cf437c8de10d02 0xefe4ec837d1a92) (w 0xefc6a4872b15dd 0x240407180b5106a 0xbe617c828281c7 0x32f21dfccf504d1)))))) (q (q (q (q (q (w 0xea45bf8bbf0176 0x89c14d43a98772 0xda655583688d6b 0x152c2a784310b35) (w 0x2db424148338e1a 0x36342c480910a3e 0x235615b86ce906b 0x227247bc0e31209)) (q (w 0x1bcc2a885470b12 0x2dfc2188aa7054e 0x1a5c47c88fb12d6 0x33641be870d0d9e) (w 0x27664c4867310da 0x23ec1138f011981 0x1a3443688f91102 0x2272553c2cf1312))) (q (q (w 0x6a41be8aa70aa2 0x136466c89d905aa 0x2aaa2a8c62109e2 0x154447149d981fa) (w 0xed447c4551a086 0xdaa2a8c90b0aa2 0x17942a8436b9c02 0x410a2a8c8cf11ee)) (q (w 0x15462a88aa783ee 0x269a583c1f7116d 0x22c22a8c5510e1a 0x151c07e85891556) (w 0x10c43ad86f90a9e 0x1c342f28cd9125a 0x15462a8890a8a9f 0x4143718ebd0f61)))) (q (q (q (w 0x8cc0de8327022e 0x2f54153882f13c6 0xeec1be88c516fe 0x3b0a5b6c5e31d52) (w 0x9a408b8105007a 0x8cc16f81bd04de 0x3aa45ea873913c6 0x33645fb86211cae)) (q (w 0x124a5cbc5e314be 0x225c41a82270752 0x22ec2ce8be90862 0xa9c5cb887b1caa) (w 0xeec05a874516fe 0x395c26c8ea90c3a 0x178c52f8cd90c42 0x188472b8bf716da))) (q (q (w 0xed446788e30bc6 0x2db63958c4a8753 0x38c2a88aa70751 0x120c318800e8753) (w 0x36d441a8f0102fe 0x2d44d686318122 0x23e241ac90d0862 0x1b6c4af43a98752)) (q (w 0x162478249ad9616 0x16242a34aa792ea 0x223c7188c1f8862 0x1cac3b583cb0d6a) (w 0x1c34310875b0df2 0x166c6028a749897 0x30164558723124e 0x301423681510fcd))))) (q (q (q (q (w 0x1884754875b0df2 0x22ac2f1870d0aa6 0xea446785e31896 0x2212602c0e30aa2) (w 0x1d6c37c8c1f0d6a 0x276472046b58e1a 0x1d6c37c88a9124a 0x8ba4ecc6b50e1a)) (q (w 0xda44108417177e 0x5945de883301fa 0x1dac1e586b513b2 0x1be4395873f1616) (w 0x301466c8a5f0eb6 0x178c391870d0aa6 0x1d6a117c3a90aa2 0x301a1b4c70d1aa6))) (q (q (w 0x1cac36a876b059e 0x13ac3ae875b0ce6 0x10c41b446b58bc6 0x1ad405a89c311f6) (w 0x223235ac1ef0e1a 0x22a41e582130536 0x1d6c3958b0b0ed6 0x1c340b2821383de)) (q (w 0x96424948218bc6 0x4bc0a1888d801e 0x1be439e83af1066 0x84c347868d0de2) (w 0x154c3ae875b1136 0x20842f187230e1a 0xea407189050d6a 0x38e47c822f0aa2)))) (q (q (q (w 0x3aa45ea8e571055 0xfcc16d83cf0c42 0x18c2109c5e307f2 0x233a117c4310b12) (w 0x23dc1be80e31796 0x30ea1d4c0e30406 0x9ec40945518e1a 0x1c344d3854e84f7)) (q (w 0x23dc1d480e30406 0xea41b088ce8753 0x38e48080e311ee 0xea65858b6d16e5) (w 0x41408b824f0f71 0x2f3c11981bd04d2 0x3a74369849b0916 0x21c2082c69916e6))) (q (q (w 0x2f14685411783ea 0x304479e454f99f6 0x395c2a785a707a6 0x2b2c5ea8ea90c42) (w 0x154c362878111c2 0x2b9c3af45a7841e 0xfe479e837d1a3a 0x4c0dc4631841e)) (q (w 0x171a009c10b02e6 0x2fa472a410b89ce 0x187431084df0d6b 0x237405a87451d52) (w 0x5540ab4813842a 0x3abc2eb41579742 0x1f9c45a8c188baf 0x188472b854f0916))))))) (q (q (q (q (q (q (w 0x178c1048bd51d52 0x1f9e03f81868a9f 0x153e620854f1155 0x30e2410c06b1a11) (w 0x34240b6817100c2 0x226e0358bc49067 0x1ac55d48339066 0x3fc03087b8916b)) (q (w 0x226c684816d02e2 0x23de104810b0916 0x23dc44f49a79162 0x1d1462089a70f0a) (w 0x269e0b2891491ef 0xe4461f8bd518dd 0x83c2f182131a22 0x270e2f18d108427))) (q (q (w 0x38c3a286c5186d 0xadc35449d98c1e 0x8bc44a4a5f8ece 0x20d4441422f925a) (w 0x356c14981b8906b 0x1fe416f809b16e6 0x1cd40aa81e31316 0x2c2c4dc824d0db6)) (q (w 0x20ac34c8fb719d2 0x18742db862109be 0x1b6c5708b968137 0x156c0228f0682ab) (w 0x55447341b98ab2 0x1f9c55c415599b2 0x89c1da813b068a 0x52460f888502aa)))) (q (q (q (w 0x1d9c3658fd50abe 0x26c0dc86db0a3e 0x1e1411788031046 0x336427884df106a) (w 0x18842db84d9120a 0x26e2f2870d0c3a 0x137c44e88330915 0x1874310854f0b6e)) (q (w 0x23da0aac09b0e8a 0x5542f185e10bb6 0x1e14117409b8136 0x5444584155906a) (w 0x156c0aa85d50f0a 0x137c2788e550a4e 0x2d43a28c4119b2 0x13ac482415589b2))) (q (q (w 0x2764117c6210373 0x4d410e8be08a9f 0x17540a888aa8bab 0x52438688c5124e) (w 0x195409a88c28bab 0x23ec21885890a92 0x94c035826c8fcf 0xae432a88a91a12)) (q (w 0x115c3f688290fce 0x175458586cb18ca 0x156c15b80450a9e 0x1ccc5028e9d0ab2) (w 0x34443d38e550a4e 0x187431081550ec6 0x26c39180b50e8a 0x183c07188cf13b2))))) (q (q (q (q (w 0x4d42a4409b8bca 0x26c2f28ea882ab 0x156a129c1f70137 0x2b2c2938a0503b6) (w 0x38c3c288e10aa6 0x10522a7c8d10c1e 0x5844b683cb1366 0x175646883bb11c2)) (q (w 0x156c0a489b3030d 0x2edc167805b0baa 0x175c251849d0daa 0x94c45981350a9e) (w 0x23747b084c509d6 0x1e143cc88e11596 0x2d42a9874511a2 0x26c0f7860f01c6))) (q (q (w 0x2fdc530454f82c2 0x2edc23b806f0aaa 0x13ac29385d7093a 0x18f431986708aab) (w 0x9bc21086730462 0xba403a8b690daa 0x55c33c45d588da 0x12745db806f17ee)) (q (w 0x13ac30c84c50bae 0x28123f3c745016a 0x15542ad87e703b6 0x186448584c503ee) (w 0x2d43a28c3509d6 0x38c3c2854f0136 0x154c3c28ab30c1e 0x205a2a7c60f01c6)))) (q (q (q (w 0x153c47c45558f5a 0x183c61980e28a9f 0x25540a081648f5b 0x22c446581671546) (w 0x357a0b3c60f0aa6 0x50437c85490c6a 0x22a41dd816517d6 0x50445b47e7912e)) (q (w 0x1f9c551867102ca 0x233c3cc8167135a 0x1c8c2cd80e30f0a 0x59e236860f0aa6) (w 0x29f42ab8df71545 0x59c2f188b100ee 0x1e143d688cf03ee 0x1c8c2a7809b01c6))) (q (q (w 0x269a0b3c60f0aa6 0x29f455184490282 0x234444f8a9d186a 0x1c8c2a9854f02ce) (w 0x59e04d860f01c6 0x5522a7c4fd0925 0x232c21881558b12 0x4d445b4557925a)) (q (w 0x23ec2c484310a92 0x22720b3c16704a6 0x26c0b3825383fa 0x191c12686aa8137) (w 0x257c2248b250dbe 0x166e6f0890482cf 0xf547938ef70ed9 0x25523d6c8e11bfe)))))) (q (q (q (q (q (w 0x1eb410981670ca2 0x166c3d3882b10d2 0x33fc66c85b709b6 0x183c39185e515b6) (w 0x183c0718e0307ca 0x16dc30e41678136 0x2f3c46a459b8bb6 0xfdc1c883810ff6)) (q (w 0xb9c5e58bc309be 0x24b21c0cea90c42 0xe0449382130f02 0xe462cd87451d52) (w 0x38c0b388d30bca 0x120a0b3c09b0c1e 0x156422087ad998e 0x13647808c1f0a3e))) (q (q (w 0x36d42c484310c42 0x352c16888668fcf 0x3f401c838d10e2 0x340c2a4800f11e2) (w 0x36d42c484311e02 0x1f9e2f287e68fdb 0x24120b3c70d02ce 0x205e30780e30f02)) (q (w 0x39542d18aef1215 0x59c05a874509b6 0x188404d861d1d52 0x59e2f2881711f6) (w 0x17940b38cd911f5 0x342a0b3c70d0fce 0x237445584db1136 0x169c44c45a3924e)))) (q (q (q (w 0x226c55683908b4f 0x1e042d382131162 0x3aa4310859b0b46 0xfc4088ea28427) (w 0x1d8457480ff096a 0x22ac44d859b1556 0x11b4754862111ba 0x183c07182130cc2)) (q (w 0x84e2f2809b02ce 0x5c42af803f1871 0xd940098d0918f2 0xb8c68e89e31ad6) (w 0x2f0c415863105b2 0x42c2cd87451132 0xe0431084df0c3a 0x1cec2f2859b0e8a))) (q (q (w 0x1c3410986c50f4e 0xf9430780e30e46 0x6b2009c1670136 0x1d142eb8d1109b6) (w 0x6b67548621016a 0x18740d68be91139 0x12d43b041ad8f02 0x1d140d688ab0d6a)) (q (w 0x59c30780e3016a 0x188430e8ea90026 0x26c4098898835b 0x6b4362801302ce) (w 0xa343e0807a8427 0x19141368269002e 0x2fa445086551152 0x19cc02286cf056e))))) (q (q (q (q (w 0x149c3af855b0ab2 0xfdc72a837d06b6 0x1cec10982e71796 0x336427884df0f4e) (w 0x188475481ad0d8a 0x1c3405a87450c3a 0xf9430780e30e46 0x179400981670136)) (q (w 0x1ee2188efe8027 0x4e04d82030025 0x188430e85b71785 0x38e1ec876c8137) (w 0x10740b3c2c716fd 0x23c11380df083e 0x20ba0d6c34d0606 0x198c009421382ae))) (q (q (w 0xb1c0fb822e858f 0xb1e163890486cb 0x22dc09a861b175d 0xd9438682c709d6) (w 0x1eac00942c78026 0x30bc45c42c7858e 0x11dc00c842886cb 0x206477a438188f6)) (q (w 0x179416343918702 0x166e00e8236858f 0x4442d1c1010f71 0x1884239855e8b4f) (w 0x30e230dce031dea 0x3aa42af84b50b6e 0x171a318c6210c3a 0x1f43188ef509d2)))) (q (q (q (w 0x1ec43d787bf0c36 0x227207fc01501fe 0x113c72a44e9858e 0x3aa439c8be90ec2) (w 0x2d43a286210c3a 0x230a2e3c8e309d2 0x13a448a8db70e72 0x18c639c86b48c37)) (q (w 0x3aa430d89551a22 0x171c47786210c3a 0x59427480b50e8a 0x14a4091461b858e) (w 0x157c00a803f01fe 0x3fe0b8816d0ab6 0x37844a884df0c61 0x188475480b50e8a))) (q (q (w 0x171c47784e90c3a 0x365a318c2c702ca 0x33ec0b98abb0202 0x1aa235acea90c42) (w 0x39545028e9d07a6 0x1ad46678b0110d2 0x18c44aa89c319de 0x187475485c711de)) (q (w 0x2d43a2861b0c42 0x1794163816509d2 0x1d140a880fe858f 0xb1c18e8261016a) (w 0x7f42f284e90026 0x3cc0a2401389d2 0x3fe07e8eec81e7 0x2a1a163c0131201)))))))) (q (q (q (q (q (q (w 0x1640f0889d0842 0x240c47d88e30892 0x2b246f38797119e 0x1c343408ccd0df2) (w 0x11245434059858e 0x240c47d889d03c3 0x34e441b8421119e 0x333437c8ac900b2)) (q (w 0x1a0416387970eba 0x17dc4d640598e1a 0x108428f8de489d3 0x13642ec847712be) (w 0x8ac2c2862f0c52 0x353420345c78892 0x186e274890a880f 0xd72318cf991209))) (q (q (w 0x379c4e2886d0d1a 0x32c13746b58e1a 0xa4c14884f507f2 0x112c4018bcf1072) (w 0x3a745b98dc50936 0x19c2065c69905ce 0x34da225c72300b2 0x1b6458544f5826a)) (q (w 0x41436985f31956 0x1b847e041058d32 0xea46c286d28f57 0x1ad444f43a98d32) (w 0x364424946b5880e 0xea23dfc91d1162 0xcb419486e11eba 0x12640dd47c18d32)))) (q (q (q (w 0x156c39a8e9703c6 0x3edc5858ce90ab2 0x189431785d903de 0x1a6474e86cd09b2) (w 0x1f041b583a905be 0x1a3435a87bf0377 0xda43ab837d0ce6 0x1604218817f0e1a)) (q (w 0x3f4564851f0df2 0x220a1b5c9051a26 0xb3c17480511c4e 0x21470681050906) (w 0x55400788e51172 0xd9c44f8f011a06 0x1d14482836b0f36 0x1604218817f0026))) (q (q (w 0x124a082cac90a62 0x10c40bf8da108ce 0x1c343ab868d0b02 0x24721b5cac90df2) (w 0x24141b581bb11da 0xda43ab837d0ce6 0x1be421885810e1a 0x344c07e8ac90a3e)) (q (w 0x3e6448b41bb820a 0x4140dd879b06ce 0x21f446241058026 0x278424981550992) (w 0x18ba0ddc5811156 0x38344ef855710fa 0xb9c1d4836b1162 0x344c23680b50376))))) (q (q (q (q (w 0x4142c0843102fe 0x1d5c3468059119e 0x112c56486f90e1a 0x344c07e8eed058e) (w 0x112c46782c7020a 0xfac54f41bb80b2 0x17643f68329137e 0x38341c6887d0c4e)) (q (w 0x55400788c50072 0x22ac4f0895b1e02 0x2b2429884310b02 0x219a1b4cd1301fa) (w 0xe41f883290f56 0x3c042ab800f071a 0xdae5f9846d1162 0x18f43af829d1ed9))) (q (q (w 0xc741b58b730ce6 0xb9c07e84310e1a 0xdae4ef88b0853b 0x1a346a18a8f0ebd) (w 0x3834241845d0926 0x3c04681800f010a 0x1604218817f0e1a 0x2b2429886fd0df2)) (q (w 0xa74065836a8753 0x4c05a874506d2 0x10c40bf8d1308da 0x14c437e86f90b02) (w 0x1e0c77681051592 0x344c07e81050376 0x112c02c88cf058e 0x364439c88a880b3)))) (q (q (q (w 0x23bc461868d0926 0x1e6c4f58cdf0eae 0x1604218817f0e1a 0x1644a48ac90df2) (w 0x22a2065c44b0026 0x32c48a83a91dda 0x1644a48d1301fa 0x389202cc0130896)) (q (w 0x2b4c48240cb871a 0x5fe00f8478820b 0x3d5a0ddc5291cdd 0x3e1a14ec4491cce) (w 0x114c57c43698446 0x79420e43a982a6 0x22c4115834d0306 0x1c3416386b5123a))) (q (q (w 0x253a0c1c01306ce 0x18320f2c9131dbe 0x16146c88d9d170e 0x79435a891d1162) (w 0x4c2a983670306 0x27143c1835c8307 0x379c347868d0e1a 0xf94485889d03cb)) (q (w 0x60e16380590306 0x23ec47c879b0b8d 0xb1c44e80590cd2 0xd74082818286bb) (w 0x23e2082c0590cc6 0x4c1b38183880e 0xd765cd82c71216 0xd9c0c186691259)))))) (q (q (q (q (q (w 0x198c1ae86310026 0x60e02c8105058e 0x18c03686df0539 0x9840a88ae91ce6) (w 0x3fc68988fa86bb 0x60c02c82c706ba 0x5c202cc903020a 0x3fd207fc15103e2)) (q (w 0xf4c1f8410585d2 0xd761038a748307 0xd9e5f78aaf0f6d 0x22ec49382071795) (w 0x101e072842487d7 0xd144ba8cf7066d 0xcfa212c3b50e1a 0x29d2225c75f0c76))) (q (q (w 0x12fc35a446783e2 0x4c0b2805502c2 0x18ec3af44bf80b2 0x124c12c8a3d0192) (w 0x14bc21b843d001e 0x1bcc37c87010a62 0x4ec69c84250a92 0x18cc38687450b0a)) (q (w 0x1dc07f40c9863a 0x1096468889f01ff 0x12fc0648551076a 0x10922abc059058e) (w 0x12fc06485570f36 0xd92212c059058e 0x38042a8879b06b2 0x12fc0648723084a)))) (q (q (q (w 0x5ba1b2c059058e 0x2234141442582a2 0x1cfc39e868d0d1e 0xed44f5875d0de2) (w 0x3fc45c45578c66 0x155e4678557113e 0x234444f84671171 0x50c0a085570f36)) (q (w 0x3241b280fd025e 0x32602c82c7097e 0x3c2498259075d 0x4bc0a1868d0d1e) (w 0x15443ae86f10e7a 0x24343cd83b513d6 0x16431984bf0192 0x79402a40c9858e))) (q (q (w 0x4e02c801302ca 0x112c00782591479 0x14c4297843d1426 0x152437986f90e02) (w 0x1c342c2813b1a72 0x3d0c44e40558c66 0xf940098055119e 0x79602c82c70192)) (q (w 0x234c1be865107d5 0x388c49643658782 0x7944508365138a 0x3241f2801300aa) (w 0x195c16380590e1a 0x4e02c865500b2 0x29d202ac2230c55 0x15bc2b1405983fa))))) (q (q (q (w 0x15fc6f140c98a5a 0xb1e3d18d7883cb 0x349a1b2c6ed0ac5 0x79c0b643af844a) (w 0x112e08a83eb83be 0x150225fca130a8d 0x4540b645319452 0x155e24f867c8aa3)) (q (w 0x135665584b709a9 0x326a15dc2c30575 0x7040d042c38f06 0x34f42e3c0f506e2) (w 0x12444bf85188c1b 0x18ee2978ac9091e 0x1244347ce450a31 0x159235ac73d091e))) (q (w 0x1cf4503860d08fe 0x23fa23fc6290c4a 0x11fe23f87ab816a 0x11aa3dfc39710b1) (w 0x171c0d08565001a 0x1a186e2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8120885333),(2,88253540411941717050294276),(3,220453289377796),(9,139102516093015),(13,418877101442646084),(18,69825498677277),(25,77681453790995008613195909),(26,9408924951217289207968),(32,77077913330981370791895209),(33,906210194089666827543739220009),(42,9445746397715199402129),(44,436889298781020180),(60,32945590042491546430193692),(61,117111478493332),(68,7969916788280344584325),(77,15053052124237509427229),(78,274855634311405921422960656412),(80,58337533764408135539343493),(83,65894021054729772913016965),(89,25692699257109127823933444),(90,16979255381),(95,292758717542432797),(96,27204041017111690512547879),(97,9371648620262064889941),(98,490925348289396781),(99,563000536124137532),(100,9076811516241478590662),(101,35738289086493),(104,1013429776953229457),(105,508963388110798895),(106,1148524020670898357),(107,9335137992516784357521),(113,69826371108911),(115,9445881489759290073248),(119,77380587377133459179102368),(120,6641530511650326749316),(121,6641530513299661299844),(124,9445881505704490721435),(127,391853302507347993),(130,508929300297359377),(131,572024780225306694),(133,508960089374457885),(139,35737685065757),(140,27203967239142594794635270),(143,1639371844329504829),(145,25389360799403214108672004),(149,99516339626118),(170,959377234703130777),(171,1787980734951661572),(178,1139537711398584407),(179,1139516821416157327),(190,77380661420849020725223623),(191,328801257114370053),(193,571992890830880815),(201,37480722203630075017469996),(202,9334881263145278742681),(203,140754468323485),(204,16643711061),(207,1126021967331434643),(208,38219808108603426351866516555871518875),(209,8043649699386536173714),(211,122608030015634),(213,7121289988698641997972),(214,77380587444692400922108049),(218,58337681405931764137042065),(219,418870503634346005),(220,131947905556553),(221,51682885181459),(222,238715522013962260),(223,102265387180181),(230,1112492474402766900),(236,139104395731101),(240,3800421132488487018521),(242,9408979025201223631001),(244,1842034374364053553),(265,28413077566733106960474116),(267,76473782561602588071436305),(268,141304223629408),(279,1080917243191697440),(284,9445881489758484668569),(293,1842018978516606982),(296,2140029502325107515398),(297,10201341985),(298,55617081744409742328144007),(299,9445881522749001294017),(300,9076838540037728886919),(301,105014636109975),(303,126456656355462),(305,1646632),(314,14905541230836763238432),(317,175375997321260),(327,85767611654165),(330,83568588398613),(331,9408979020801700700329),(333,633901773675085733208217878673),(334,255045269985431148634170245124),(337,130302598054029),(342,37783101318059662709833774),(345,9445818456959444705440),(348,900803494196871191),(349,9445602261634188107936),(350,4685981961960171225126),(353,631425893449107672498691563726),(354,72240106916522971331068040),(355,8892344075503913148573),(357,131957436235919),(361,9335065917328211648672),(366,77077322904563873509220500),(368,1157557610485874752),(380,1085469776657350801),(394,508966136890007593),(411,846777897163456660),(416,77380587377133459514589332),(420,572024227247915055),(427,123160269340877),(430,2693517391279308349460),(431,1315111018065862660),(432,572019281593114665),(433,572024230469156911),(434,9076901588234093125830),(435,122406432604747098205863942),(436,8302034751047320445073),(437,9371617095063800545304),(442,10847149439983603220503),(444,9445881518899099820187),(448,11953868506118054551622),(452,328780366661976081),(456,240189082819691435953056456774),(459,1819487788119474205),(463,563009333223759925),(468,495452589698260999),(469,103915996954781),(471,9187491980683802845341),(479,88859811093664354722414601),(482,69825095983126),(483,9298023808193998979227),(487,1819524072808636460),(501,52231030382612),(503,534850852282842395259876475014),(506,65287897906426778783719557),(511,1819489987679658030),(515,25388475337674377253666820),(530,47830433693704),(535,8523395679932774531204),(549,427888698072670233),(557,981902929958609095),(563,328785314732777492),(568,62129655373872),(575,633901772974240078741246648405),(578,144128933447737351),(580,73753182877616450571665549),(581,224306412503116),(592,85772108210197),(594,572019282331172911),(599,1040455223679312073),(607,9002993011450579665102),(609,38387453479846891496267846),(610,572019280922140745),(612,1153045214162182304),(614,9076770979996205965462),(618,463918595811434566),(628,572019281995948105),(633,9445881521099398504638),(634,972894631594533017),(637,9445872513349314060476),(641,864776896872185889),(653,1080987069898621072),(654,959372835650085017),(661,14757823148216879308818),(664,414377898989232148),(667,968358042658717828),(676,118761551593620),(679,981899631423725713),(680,382835107532316694),(682,178671847522308),(683,1639371844329447468),(690,999917878962077846),(693,1013428127551529110),(707,977347095474798616),(717,1315075283132653589),(721,15089675356819968540676),(722,810733705034899477),(723,1842001386330562566),(724,1139542110183596189),(725,572007736318550042),(727,69823350931504),(746,5030641768986533322550329240526865),(747,37480131907821365579317276),(759,15944596504596),(773,1144037465621381325),(774,9445872513894774431895),(778,67623992074276),(781,1143976434672001097),(792,1080933736470208537),(796,9002984002601855787156),(797,77380587521267891191816336),(800,418877101442629640),(828,980486898678163469707078221865),(829,563000534983155748),(836,77380587593335930254500013),(839,626473226044104532177184161936),(840,9003029034199143522468),(854,38085258954455229361668140),(858,9335065931623742111888),(861,9445872513349314060436),(862,9445881507353221144751),(872,4169450593401734242312),(887,9408979022453518639326),(898,1148554809278136473),(908,2292135137996457148764911801876486),(923,15033163863),(924,47832312815641),(936,2535603291981519605143532657352750),(940,3136216737647807332357),(942,140754468831420),(944,53332152991769),(946,4685981953712290521136),(956,1153061708313116862),(957,963869838073323654),(981,16980295765),(982,534852968530387177593373868164),(983,216055242866692),(984,218254266122244),(985,414377898519330836),(986,213858904293420),(987,222652312633348),(988,224851335888900),(989,53330676531248),(991,1000271571706995785064201109508),(993,3800470672084522532871),(994,4612109407376003186714),(995,1013398437112578076),(996,4685981958110806876182),(997,9445881507353825190048),(998,119688342051743856322674717),(999,1076422438247997457),(1000,3350805),(1001,65289669037080275546398856),(1002,3350811),(1003,37782363340203724858834988),(1004,7121271971551084273725),(1006,3219749),(1007,3252517),(1008,4132561606655657492524),(1010,3350821),(1013,3252519),(1015,508960090381033489),(1016,216057927548972),(1017,77380661380295732351074477),(1018,217707194990636),(1019,213861052039244),(1020,222105241501740),(1021,224854020571180),(1024,2398360480549229871108),(1025,216060075294796),(1026,220458121805900),(1028,9445818456959042035872),(1029,77378373727307819205763225),(1031,3350845),(1032,31133160660864922755940356),(1034,53327991848980),(1036,3252549),(1037,88253983147315782721110020),(1038,3318085),(1040,15089828488003660734473),(1042,3252551),(1043,3318087),(1045,222657145061452),(1046,26643054691),(1047,217709342736460),(1048,27381252195),(1053,3318097),(1054,572019281996005441),(1055,1085491219885859022),(1057,68726725025851),(1058,132506252427473),(1060,3318109),(1062,88255237579957639766507524),(1063,1139547609419415678),(1064,73752813807609391681863740),(1065,140202833862860),(1066,1134992872366907445),(1068,18135842856281024290144260),(1070,240188478467435059386320781341),(1075,18135842856281025699545094),(1079,828761848581095571),(1081,77380587606821988782768288),(1082,959350843269857414),(1083,69823350874141),(1087,9335174032858474356889),(1101,184665178854596613),(1114,238713322386694149),(1126,2039910),(1133,9445854485755523735705),(1140,689132662241525788),(1145,9150274193224595308596),(1185,977398225181523992),(1199,463922444504809545),(1200,463924093772251215),(1201,69827377741886),(1202,60480052314163),(1203,6383316631413488566420),(1204,563009333223923780),(1205,140200686117036),(1207,110511187443849),(1208,108313439240333),(1209,382838957635182617),(1210,73752334178765874249744537),(1211,869294245831483545),(1212,9408812373322977894598),(1213,3579091728801565245449),(1214,1153061708313116883),(1216,8043501078399339872396),(1217,51682885394454),(1218,959353042293014660),(1219,140204713124076),(1220,1153061709319864533),(1222,9408839395470833500310),(1223,99516071190662),(1224,69827377725500),(1225,968391031363379333),(1226,270245118056046617),(1227,77380661434362020241326273),(1228,1157562001754161216),(1229,1153060609405649132),(1230,463918596079820825),(1231,977365239832674376),(1232,1148557009576845505),(1233,972894631594729625),(1234,33854018585810625662386222),(1236,140204712665269),(1237,9408852909568317464736),(1238,4685981958111276752969),(1239,106115288473640),(1240,101715093749800),(1241,101709120864280),(1242,1040449724912705683),(1243,4169401049959085973521),(1244,572017632124526614),(1245,136902151184436),(1246,9002984002601856114889),(1248,77380661434358719827263676),(1250,1148557009576796348),(1251,1139529467276443796),(1252,139101174472756),(1253,106115355779241),(1254,9445872508949119860913),(1255,6825997952931338715164),(1256,972894631259349140),(1257,9445818456958035034265),(1258,508960090515644441),(1259,84122639433780),(1261,139104663568468),(1262,139104663273524),(1265,3320765255823988736044),(1266,9445854496202025525432),(1267,117110136283270),(1268,968384434159108228),(1269,1139548159779283125),(1270,1116994422614433833),(1271,118211795656857),(1272,210474592314386612064247398404),(1273,1153060609606459549),(1274,9335174015816044126392),(1275,101715093651496),(1276,105015844151461),(1277,1153060609002676412),(1278,7969952819276588228755),(1279,9408979023553701093565),(1280,1974392),(1281,68010047053911997807755400),(1282,69825498669118),(1283,1139534415481462938),(1284,60451899439488349652942889),(1285,9408961008054002262200),(1286,118207768879236),(1287,7969862734086948462728),(1288,77380587377133459179020441),(1289,119861063303365),(1290,563017030140600349),(1291,972894631594893460),(1292,117108257235078),(1293,633902378470275652120437309614),(1294,65289410679057909309161617),(1295,136901614051380),(1296,136901613223960),(1297,1098997070630109389),(1298,86321931657350),(1299,65288783381671362859958405),(1301,83023128215684),(1302,140754468946125),(1303,69823350833184),(1304,69825498456112),(1305,9445881522749001547998),(1306,900803498021822473),(1307,328798508603834385),(1308,9445881507353825214624),(1309,3320792278522472734724),(1311,572010484829143110),(1312,69825498578976),(1313,9002880403865561612461),(1314,463910897015136263),(1315,436900846605959197),(1316,3320765255824928448516),(1317,307043285919005528165165137964),(1318,69827377856604),(1319,54431530385428),(1320,436895898602479645),(1321,139104127500494),(1322,508960090381426720),(1323,140204578291884),(1324,563017031214440493),(1325,436896997510029337),(1326,83015275585544),(1327,906210496653181138927253831743),(1329,9445602263833211363488),(1330,136904298930200),(1331,138001393885276),(1332,184665178586136583),(1333,4612100396326712680473),(1334,238718270792957957),(1335,88520819679252),(1336,563017029805252677),(1337,4132561614353581309996),(1338,328785314934104084),(1339,73751411801025942761144454),(1340,105011884277870),(1341,508960089106333704),(1342,4169401049959085973529),(1343,130300517498972),(1344,508960089106333764),(1345,9408965512754617892927),(1346,563009333223923732),(1347,328801260268757017),(1348,106115557138606),(1349,68725651431484),(1350,563000536661000252),(1351,851279296895164548),(1352,382843355278901268),(1353,9002839869819446468756),(1354,382835108740366361),(1355,900799097895395409),(1356,6936696433977102311557),(1357,69825498578969),(1358,864776896871931929),(1359,69825297104947),(1360,436895898602676292),(1362,3578997148809330630676),(1363,604179121887633982428020121753),(1364,85768417288277),(1365,47830903496724),(1368,69823350931488),(1369,139652338819167),(1370,463922444504735795),(1371,117112149426308),(1373,238708374114467845),(1374,53332153073696),(1375,68725651243059),(1376,563000534983155732),(1377,9408812373322977427551),(1378,9371846778646742966353),(1379,72845455256526777146785932),(1380,123709354033353),(1382,7674552683927042113669),(1383,4868332964281059952614886513688712),(1384,463924093772275785),(1386,33854018585804027250196524),(1387,9076811516241478590614),(1388,563017031214342189),(1389,53332488675393),(1390,68009493773195773224362132),(1391,828761849185075333),(1393,67625669918740),(1394,364833905914200072),(1396,47833118089224),(1397,9002984003701568995476),(1398,562985690770677785),(1400,562997787881611284),(1401,328789163828887577),(1402,572013783363952662),(1403,60480052420678),(1404,495452589698629654),(1405,77378373754333815486283921),(1406,85767611424789),(1407,1121466132042784841),(1409,77380661164111953577377937),(1410,7084410015749225414812),(1411,10469777441),(1412,562996688168656916),(1413,572024230469492830),(1414,1139547610023633080),(1415,6936754982421794029713),(1416,77077544414117043620905126),(1417,9187577550725923217592),(1418,9187491976833968570549),(1419,74357239914028594649227462),(1420,9076811514592278274246),(1421,463893304023654407),(1422,106115557081245),(1423,77379554359465331444269213),(1424,2039880),(1425,38387490413869084560539692),(1426,463922444504735782),(1427,1153058410315055288),(1428,604180027954741832651149353093),(1429,69826371108929),(1430,67627347927110),(1431,563017029335351325),(1432,9445746394416463552672),(1433,9335174016364457689269),(1434,69827377872990),(1435,77380144799411771631329440),(1436,77380144799408473029337248),(1437,9445746396066469306528),(1438,4169401049959085973511),(1439,9076870067985173766183),(1440,14905478154053499658272),(1441,222854899623056136559195734025),(1442,34156250045217882449068076),(1443,463922444504735766),(1444,572025877857533981),(1445,846777897163235461),(1446,954848886466486293),(1447,1153060609606951100),(1448,8855473099851636269140),(1449,270245118056177705),(1450,7969952822025031950489),(1451,572025879736934494),(1452,5030646720749273517214485154431142),(1453,1022420481855627428),(1454,108307264643080),(1455,105563585749045),(1456,1022418282630906004),(1457,968391031027835033),(1458,77380661420849018577494191),(1459,77380587521266241387331744),(1461,495452589698654246),(1463,1148538315932745878),(1464,9408852906269715611798),(1465,572019282331623472),(1466,1080943079768596521),(1467,76473560948479821878239326),(1468,69827377684545),(1469,9408947495607329104049),(1470,2039920),(1471,139101174472878),(1472,1153060609606910140),(1473,1139547610023649464),(1474,8855301925678172479529),(1476,69827377872958),(1477,1121520016703365304),(1478,138548934615101),(1479,77380661402831873436532908),(1480,1139534415213011077),(1481,55616823422429918951276679),(1482,1130537662727880868),(1484,69827377684542),(1486,77380661434359819607212218),(1487,14647106647829904506884),(1489,9408924968811555397777),(1490,17046183999),(1491,9445818456959444779215),(1492,7969952806079227281540),(1493,508966136420106257),(1494,77380661164109754017374368),(1495,604179119931819685171450945606),(1496,4169401060404647960601),(1497,7047444454062500708488),(1498,3136320334185749331972),(1499,508960089106317320),(1500,9076766473646993752159),(1501,31131979875570177766735876),(1502,1153060607123431581),(1503,106115355779217),(1504,7933059319581075726472),(1505,1837530776884428881),(1507,53332488708128),(1508,9445881521099733065823),(1509,508942496047636512),(1510,106113676836880),(1511,4575283472122610548780),(1512,50583642480660),(1513,53332421550148),(1514,572010485097168925),(1515,572010485097603104),(1516,9445881522747390746814),(1517,53332421550112),(1518,46731391868947),(1519,1148540514956067020),(1521,37479061866046405432672284),(1522,37478951172067865758367772),(1523,56631425687559),(1524,6107619353),(1525,9335025395928627847325),(1526,9408812373322977894601),(1528,8301940153461960220805),(1529,292763115857453076),(1530,508960090381459488),(1531,8523595835),(1532,1787975784061992985),(1533,328785314934104086),(1534,75264118773201901591314632),(1535,563003285440167968),(1536,19345063877848428137775132),(1537,342312608973602825),(1540,68725651243067),(1541,68725651234845),(1542,9408965508355497582782),(1543,69827176046639),(1544,69825296998447),(1545,167679415926828),(1546,33852284393686771224117264),(1547,33853465129440271045066768),(1548,33853243727977340482420752),(1549,1040453574143418569),(1550,9408979023553701462238),(1551,1098995421161267353),(1552,9408979020803647135934),(1553,68725651152941),(1554,68725651284027),(1555,382828510462550021),(1556,463924644199129120),(1557,69826572460049),(1558,309510702373046268248740380676),(1559,1139527816062607517),(1560,85770430324789),(1563,141295566585920),(1564,2515249074903823188992562502352900),(1566,9445872482560035291284),(1567,571992889958408224),(1568,1157494381789184064),(1569,9445881516150925017278),(1570,1098996520874180756),(1571,68725181423645),(1572,12886466733),(1574,360328107062009881),(1575,572024229395554336),(1576,572025876515348512),(1577,25389360799404313821626372),(1578,68723839295520),(1579,22542538678277),(1580,1040449725718405270),(1581,968391031027835037),(1582,4362461201),(1583,69826370846779),(1584,68725181653069),(1585,1148557009375166645),(1587,4132561614353581310013),(1588,1819489987478298665),(1589,972894630990749843),(1590,9076798001594171441302),(1591,314465183056012789434441646124),(1592,68725584339012),(1593,9408947495606255362220),(1594,508967235126427693),(1595,113261375807631),(1596,292749920375586836),(1597,609133602681357536390898966674),(1598,109414628007944),(1599,1824027674583752780),(1600,1783495277937418316),(1601,136903627808916),(1602,2040009),(1603,427876601364160520),(1604,563003286044188704),(1605,563003286043754525),(1606,132504104681649),(1607,9261364504478491115668),(1608,14462706768234515324934),(1609,9076798001593969074199),(1610,138544975421525),(1611,562985690770808864),(1612,633902378359595187678180262094),(1613,633902378470248625024578281678),(1614,7564011834922329342097),(1615,77380661420849022000152751),(1616,9445881522748665798861),(1617,562996688168656921),(1618,12027664488512367419431),(1619,1643855650264489988),(1620,33853944681730844303654916),(1621,56631426162767),(1622,999917878961823879),(1623,53331683303456),(1624,1148538315999994054),(1625,5172623582532897679568312717508646),(1626,563017030878896181),(1627,1076486768202145926),(1628,1153058408234393753),(1629,508960090515800137),(1631,436900846606229533),(1633,77379554490087314904653984),(1634,9408961008054606430392),(1636,65289410719601851297374341),(1637,76472859994754359898669204),(1638,9335178535360469500129),(1640,1148550411634352305),(1641,4990042282926429514369593045598345),(1642,972894631594852500),(1643,9408979023553499766974),(1644,508960090515644448),(1645,65288783476248604302254213),(1646,65288783381671362860032133),(1648,1099002564899086405),(1649,4990042280206309504225034221305990),(1650,75264118746180302954217619),(1651,508963389319012425),(1652,572019281996005438),(1653,572019281996030017),(1654,77380661164111953577476256),(1656,65289927187891973176565895),(1657,7969822190145161560199),(1660,14905541230836763295776),(1662,707149264137109638),(1663,53332153073729),(1664,9076770979996407218326),(1665,117111478722713),(1666,1148557009576534173),(1667,14905261979071758606377),(1668,1842020078028251140),(1669,232759931426677612220204130308),(1670,161084493905996),(1671,14430150857),(1673,123709353959572),(1674,1099002018566676628),(1675,508946894630887441),(1676,563003285842878496),(1677,563000535318634528),(1678,1819489987679600669),(1679,77380144799411771564171424),(1680,32989308690452),(1681,139104395731132),(1682,633883637721715640168799756436),(1684,1098997070630109317),(1685,1121515068766961797),(1686,436899746758762521),(1687,238708374383042582),(1688,88859811116179601865359365),(1689,9445881516150320775343),(1690,62128917299217),(1691,118761551708308),(1692,1013427028241064089),(1693,9445818456959444771017),(1695,972894630990553221),(1696,9408924968812025217169),(1698,9445881521099398504670),(1699,1013431976445870161),(1701,292763115857379348),(1703,9445881516150522241214),(1704,53332488675360),(1706,8523368657784919343254),(1707,1153060608667033757),(1710,869298094323605652),(1711,1139548160517644476),(1712,1139548161054449852),(1713,391835709717291015),(1714,77379554490087314904318097),(1715,9187491964736656031892),(1716,1121518367436087446),(1717,436884902144081945),(1718,140754468577468),(1719,9187347846801680384148),(1720,9445854496201354256537),(1721,53332622934041),(1722,292768063391268881),(1723,105007722922009),(1724,9445746397715199697053),(1725,572010484829126688),(1726,9076798002144061571207),(1727,8191327264457945718919),(1728,1121518367436087431),(1729,981903480318443668),(1731,1153060607325020308),(1732,328778717394550801),(1733,633902378359608698477062373582),(1735,1139528917520589001),(1737,1139528917520195737),(1738,9335151503314123161757),(1740,1130525566757953671),(1741,9445746397715736567961),(1743,292768064666312729),(1745,8302034751047589240992),(1746,572025879736934462),(1747,69823350931481),(1748,968373436022988947),(1749,9445881507353825304784),(1750,1098997070629601427),(1751,8302007728900203028615),(1752,139104395993307),(1753,85771571437601),(1754,117111478493331),(1756,1148541614736162970),(1757,1153061706366836926),(1758,9445872495206566863053),(1759,65289669010057028514816133),(1760,19647000139804861551255560),(1761,9076798003793396162695),(1762,508967236401635369),(1763,62871706577752443885592712),(1764,1139543211976859805),(1765,1139510219983683612),(1766,436884902144081949),(1767,4990042282019735149658621567631494),(1768,869294244422172825),(1769,53330676531260),(1770,69823350833169),(1771,9076798003793396162710),(1772,68725987065885),(1773,65289410679057909309161607),(1774,1153060609002578077),(1775,139104395993276),(1776,17114833137),(1780,7859141737249454194841),(1781,1153060608667017403),(1782,77380661308246385254203537),(1783,1148557009912496316),(1784,9224371949235441213587),(1785,3763397025106856566790),(1786,53330676514864),(1787,81915294171144),(1788,1139543209829441713),(1789,4612122903329531928601),(1790,106115422920873),(1793,436891499951816733),(1794,4612235519709502054470),(1795,1144000075715584033),(1796,1842018980395655174),(1797,563003285440069692),(1798,123709689569481),(1799,9445872513900344762542),(1800,29139004497942),(1801,6789194545579406041221),(1802,572025878662783005),(1803,563017029805056045),(1804,53332622778385),(1805,563000534513369133),(1807,69824827367446),(1808,9408961008054606168217),(1809,69824827367449),(1812,184665178586120209),(1813,9002961468658854166676),(1814,118211795820692),(1816,1080973868241920017),(1817,490936345016475718),(1818,572025879535558743),(1819,563003285574426644),(1821,436899746289025041),(1822,130618134431408136),(1828,508960089911697440),(1829,1148557009979580604),(1831,1130537661184376980),(1834,307037240588872628475169177628),(1836,9445881507353825304736),(1837,65289115463598735545761925),(1838,77380144799411771630887057),(1839,1139534415213011092),(1840,1139543210634780829),(1841,9408979023553500029150),(1843,463918595274121235),(1844,495452590436966473),(1846,54432000286740),(1849,463918595878494230),(1853,563017029335531597),(1854,15717068780756244143063044),(1857,65289927187903518518485139),(1858,68009936535594184767242373),(1859,9297861653862831333392),(1862,9408852905719624155286),(1863,9445818456959444689056),(1864,62127776063527),(1865,1139534415213011140),(1868,999917878961578119),(1871,69826371051545),(1873,30830486416546749686530052),(1874,123709689569425),(1876,53332622811168),(1877,240187571441019956135555612716),(1878,16712130662),(1880,1819479540909793286),(1881,463924642588180487),(1883,18611017558423014092934938014148599854),(1887,69825498456124),(1888,27203967239144242988359686),(1890,21762140573662811898560516),(1891,18135842874295424141901830),(1895,508967237542551600),(1900,563003286044024861),(1902,77378373754336014173970577),(1903,140204712665279),(1904,9445746393866908999833),(1906,67103352950413652806238343),(1907,29017651170518961356374044),(1908,572004986935435337),(1910,47833118089236),(1911,864795044384989340),(1912,1787942797505085444),(1914,1783478785128718412),(1918,563003286044188737),(1920,117111478493317),(1921,69824827506713),(1924,459421593857802316),(1925,7969822190145161552008),(1926,436895898468089885),(1927,436895898468065297),(1928,13745371881480),(1929,382835107062530056),(1932,14905532195049400811564),(1933,463918595744276548),(1936,549493036447842323),(1937,1787996129121157170),(1939,69823350833181),(1941,65287787225962336325009542),(1942,69823350833177),(1944,1842007985816510510),(1945,31131795439656287464644612),(1946,609136020754362200886062203080),(1947,179771359150084),(1950,436884902143983641),(1951,161082346160172),(1952,68726725238869),(1953,391853304118059033),(1954,88515048620080),(1955,1112492474403037348),(1956,328789163828871193),(1958,1035941177416278183),(1961,69827377856572),(1962,572025878662881333),(1964,2576175538225075449395465706487852),(1967,495452590168531017),(1969,65289853441461269392728214),(1970,508966136688746544),(1971,65288783381669163635449991),(1972,1035941177416278159),(1973,572025879736934465),(1975,222852783928994738480156295172),(1976,68723436593188),(1977,572024229798355023),(1981,382843355748802585),(1982,69826370871355),(1983,25691813696313195137073177),(1984,27203967239144242183143449),(1986,360328106927792153),(1988,283753167957860360),(1989,508942496182009897),(1990,860249655597301801),(1991,68726725271643),(1992,238713322789208069),(1993,68726724976693),(1995,508942496182009901),(1997,62129789599789),(1998,15053052131384536809517),(1999,508967237274173517),(2000,4501284810151336255514),(2001,436895898468458528),(2003,563017031214809165),(2004,52232104517700),(2005,4685981961960171290686),(2008,1139540463197888669),(2010,67627347927078),(2011,572019281996005414),(2012,33551012273072582468943916),(2016,56631426015279),(2017,53332622876701),(2018,508950742452011053),(2019,436895897461628957),(2020,74357719596934553157288071),(2021,65289927296000907107434631),(2022,14647097629632178044934),(2024,391835709247488007),(2027,62128782958640),(2031,9408979023552627589310),(2034,441403896880578610),(2035,572025878461669447),(2037,12839492374438441771036),(2038,68725584339004),(2039,2515254027570674695224633979879428),(2043,319778115947659271),(2044,10773132748769539981316),(2047,76473561164686140237529182),(2048,1646704),(2059,917576),(2069,4501505510174121058354),(2071,1148557005347880988),(2077,69825297096763),(2079,490917101146767368),(2081,139100905013276),(2091,217707664891948)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2598594 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3cd22e3cd7d08d5 0x6860d0875b0dce 0x1244347c2290d1d 0x18a4312873d091e) (w 0x1b9c63d8dd68f83 0x14cc50381c10eb6 0x70639e819f0c52 0x684390860d1bad)) (q (w 0x1eac2998a070343 0x11fc6d885190446 0x189439e848f0922 0x12440d0447f8c52) (w 0x281c29986290e7a 0x199448341a18382 0x124434781a08383 0x18a4312873d091e))) (q (q (w 0x16c41d681be8343 0x4c29789c711d6 0x27743ad88fd0e7a 0x11fc0d086290e7a) (w 0x22f40a88d2e875b 0x16c2306c8a3125e 0x14bc4e38d2901e6 0xeb418e860d0e1a)) (q (w 0x1cf43e086b50446 0x11fc31481ef0c4a 0xdc40df40f38342 0x1cf429789c70b62) (w 0x3cc4ed875b11fa 0x3ce23f86290e7a 0x11fc288863b11f9 0x11ea079c62501e6)))) (q (q (q (w 0x1ee20d0c1711926 0x6fe245814b029e 0x220a1b8c1711576 0x1da21d6c1fb03f2) (w 0x1a5c5ac447f9f6a 0xf641b145b18882 0x15dc2ff8cc28c1b 0x1a3e0388f108c77)) (q (w 0x193a35ac70b0ba9 0x193e39085630dfa 0x124a39ec71f1cc5 0x1c0c6b847ab898e) (w 0x142435a89048f83 0x124c47d88cf1102 0x3b8426c84c90f82 0x8ac2bd86290bf6))) (q (q (w 0x3b84249850b0f36 0x15ec31485fb0992 0x359235ac79b0456 0x384c05747e78bfe) (w 0x6b40778bb30a16 0x28440c883b916fe 0xc0c047841f083a 0x3be1a6822b0f36)) (q (w 0x3b820d6c6630d69 0x15ec07781ad0a32 0x266a0d6c79b0d6a 0x195c66943b98dce) (w 0x56478585350772 0x3b846de84a9028e 0x28442bd82d3035a 0x1ad41a6879b05e6))))) (q (q (q (q (w 0x33cc29b41478456 0xd342bd81470316 0x396a0a3c22b0d6a 0xbcc15d81471c26) (w 0xd342bd822b0f36 0x17ec07941478d6a 0x15ec5bf8b66835b 0x51c249822b0f36)) (q (w 0x51e2bd879b035a 0x24145d586731701 0xd92169c8fb1102 0x3bc16943658dce) (w 0x1ad41a6841f059e 0x15ec0a3822b1672 0x10644e583770f36 0x1ad41a68b7f083e))) (q (q (w 0x9ca077c22b0f36 0x396c01882f30576 0x56400780ef0116 0x18b4263856502b6) (w 0x1ad41a681470bfe 0xc63cd857b0456 0x15ec0d68b310925 0x1e6c11580310c76)) (q (w 0x18ec537856a8063 0x179c34f876c81df 0x5c400a816c828f 0x85416d8c9685a7) (w 0x1c7c3008fde869b 0x1d7c39d87a686ef 0xe645a943b98eba 0xec00c8bb48ad7)))) (q (q (q (w 0x5b40b985450a82 0xb5c16c8c188d6b 0x1c540a08d1485af 0x1bd438085628fdb) (w 0x23fc05a88fc9027 0x20a60018910902f 0x19fa419c4ef0ba9 0x26b241ac7fb10c2)) (q (w 0xe3475f48378bc6 0x21b639782ac9073 0x21c62e48c0b0e9e 0xfc2436c73110d9) (w 0x2d14366487d871e 0x2be45e4855e911b 0x149c2f6895e9133 0x2d4009893091a3))) (q (q (w 0x23563038bde91a7 0x3b9a00dc49d0035 0x180439e48dd8946 0x23861018cd88e7b) (w 0x3f32472c73b1c95 0x14942a048e78212 0x188a476c10911d7 0x1862477c61903be)) (q (w 0x1b643b348f18bd2 0x311247bc6490976 0x25b607e816916ba 0x25a24bfcc1305d9) (w 0x15b24b4c4230cea 0x3294323498b82ba 0x1d1c194499b8c92 0x180456b47478dba)))))) (q (q (q (q (q (w 0x18a4204875a934f 0x173c5458b088813 0xbac10883f8937f 0x270e1088e2885d7) (w 0x25a24e3c03d02dd 0x44c3db49698b96 0x15bc66a49d98206 0x20bc412899a93b7)) (q (w 0x277e03b8f1293bb 0x278620c89f9083d 0x2752503c7150a8d 0x170430c4a298bd6) (w 0x164e2c98a0a947b 0x29862938f8f0ab1 0x13ac537c5db0c31 0x2ab62f286189547))) (q (q (w 0x35f2557c5850a91 0x17ec6be4ab98bfe 0x2b4e11589aa9597 0xf22570c6db0ab9) (w 0xdbe1b7827d07be 0x2cd2079c78301e5 0x1d32573cfd70d3e 0x2bbe3fd82ad073a)) (q (w 0x3a580c1390a99 0x4043d74b0980fe 0x16343c387ca96a7 0x1f2e08a8aaa8b1b) (w 0x2aae17281ff07f1 0x1c3c37d87550675 0x1b4031829c8eab 0x2d663798638853b)))) (q (q (q (w 0x138c5aec5c50c45 0x2db6173887c96d3 0x15925c0c5e5168d 0x682269c4cf09a6) (w 0x118c58b4b8780ee 0xa2c1fc4b178e42 0x19dc3a94b978526 0x12141774b9b873a)) (q (w 0x1fc43db87ff02a6 0xfe41f982ab0ff2 0x187425b84f6890b 0x160431344f78c46) (w 0x2eae2e48e3a9743 0x72e0e583c703a1 0x10a21e3c20d1755 0x82c1fc4bab892e))) (q (q (w 0x1e74312420b872a 0x10cc5804bc589fe 0x2c0609a88ca8867 0xcb2557c135155d) (w 0x2ada5e4c289050e 0x33cc0c8854b0056 0x242255bc21f155e 0x7fc6ba4be1961a)) (q (w 0x301682b83f697df 0x301e2e08c610c45 0x18722b4c1590ad1 0x10dc2a44c138bc6) (w 0x5e426385649867 0x30d62ff84c90c4a 0x1f5a053c48f014d 0x1f4c566448f8d3e))))) (q (q (q (q (w 0x2c2a3e9c08d09fa 0x200c6408c3b8e66 0x2772412c823104a 0x5124eece491852) (w 0x18d46ab41458012 0x18bc2fd88449853 0x174c3a548458c52 0xf641eb8aef055a)) (q (w 0x1cb42458805108e 0x2112402c5f90be2 0x2eb440548478ade 0xb7c36a4bad843a) (w 0x319610086229897 0x31ee5c481e71669 0x273617b8b7f1399 0x336207dc31b01f5))) (q (q (w 0x370c235431b8bd6 0x18c3d84b7f9962 0x158a649c06d1903 0x188a64bc52d0aea) (w 0x83c3114ca583ee 0x33061018622997b 0x132c263897d12f1 0x15cc2968562898f)) (q (w 0x20641c04cc78e36 0x334e0fa8bca999f 0x32f266ac6991f55 0x17ac5954cbd89d6) (w 0x27363cc89cc9657 0x95a66fc5eb148d 0x1c7c4cb42578e3e 0x1e1412b49978f0a)))) (q (q (q (w 0x158c220864684af 0xb0a677c51f0dbe 0x2f5c4ee42c38c02 0x182e246860a93bb) (w 0x3b7260ec71f1839 0x181c60e4cf58612 0x108c55046b18d62 0x297e52f876a9543)) (q (w 0x136c3b384bd08ed 0xfc22c44bd8bce 0x186260ec47708fa 0x2cd267bc5e709b6) (w 0x26441ad874b013a 0x31ca04ec72d12c6 0x11a46aa4c738e3e 0x1f363d887cc99f7))) (q (q (w 0x159c688c5d90c41 0x34f62ef89e29a4f 0x350e113830901c1 0x280a511c70d1445) (w 0x4fc4c24a03826a 0x36045158d68930b 0x276104809c9457 0x2726a4c5eb1ae5)) (q (w 0x51204ec61d042a 0x3204417400d801a 0x11ec5d58478828b 0x32063888c449757) (w 0x5c26a6c7411931 0x1e346214d539926 0x32863c08ca09887 0x1ddc70782c91465))))))) (q (q (q (q (q (q (w 0x28ac6414d558e76 0x355e29685731a56 0x32ba6acc2230c4d 0x1ec44178d5b89b6) (w 0x35526b2c14b029e 0x29a6b4c70d0f02 0x35c610f800b0262 0xbe01784ad087d)) (q (w 0x135221fc11116a5 0x14a438c44ad896a 0x1b742b544d58a4e 0x1224258471994b2) (w 0x156436f83748913 0x53c40043758abe 0x5c416d88018296 0x29660fd83f307f2))) (q (q (w 0x1ed25a9c14b1de1 0x18f26b9c3d1079a 0x10ee38982450876 0x1a4638982430d21) (w 0x222a5c2cb751709 0x17946ec4d7583fe 0x148c2dc87c49b0b 0x82e172820a8f8b)) (q (w 0x1d4c155849b13c5 0x346c61283f907e6 0x1e61ad80789a37 0x29da6c6c10d1c79) (w 0x15253bc3370e26 0x88c6a040558a26 0x269e38f89a68a27 0x187431085b51d55)))) (q (q (q (w 0x1e0c6aa4d419d52 0x1d326cbc70b1b23 0x36761c983f10516 0x6c526849b1c65) (w 0x36c615b8b349b43 0x1e3c35e4db792c6 0x1f063ca87c08d7b 0x3ca1a3c3471629)) (q (w 0x9fc05040f38bfa 0x9fe10d8a988143 0x1aea4bac71512e9 0x1e4c27d46bb8f26) (w 0x2a663888c1e89f7 0x2b2a4dec5811379 0x14d42b44acb8a66 0x276e29689da8ad3))) (q (q (w 0x280a263c607098d 0x1c545534a038b0a 0x2e00580a6954f 0x3a053c57b1869) (w 0x126472a4b1582b6 0x10263cd8408983f 0x3ada14ec0770539 0x1dc52c42d785ae)) (q (w 0x20ce130883294b3 0x38406d82bf0179 0xafe05a890881b7 0x23d6457811511e9) (w 0x1b9261ac78f1af1 0x174c5264d799e12 0x122c39682ad15de 0x1d3a420c7f71082))))) (q (q (q (q (w 0x167c3a74aef8b82 0x138c7d14dbd8e5e 0x2a434584b09bb3 0x2464414890e8153) (w 0x1b1c25c8ad49053 0x2cd430c8b23056e 0xe6c4ca491992c6 0x378e09b81aa932b)) (q (w 0x1e643408b95169d 0x28c0e74de58e16 0x1c7c3008d7c839f 0x4b60968dac9bcf) (w 0x2cec3f380d10c5d 0x2d4009893281a3 0x14042ff86269b5b 0x158c282846a9bff))) (q (q (w 0x1bc424686251b32 0x12ec7f345058df2 0x6bc0d889909c03 0x12e425b8b348363) (w 0x383e1c783f88973 0x384e27882011579 0x1932407c80f0915 0x1ca270ec2b1056e)) (q (w 0x131c31647298696 0x171e2e383649c4b 0x3cb2713c6b914ad 0x15545d54e2f85ce) (w 0x38ce21e89da8aab 0x34ba71cc52f1591 0x3bd404d4e3b8412 0x38fe2978d389c7b)))) (q (q (q (w 0x20aa720c3d517dd 0x1ba46474e438bd2 0x38ae3768e2a991f 0x462722c4eb1949) (w 0x15142a085230a4a 0x56c2be8dda9c8f 0x392e2f4882e9bb7 0x33246ed8e83001d)) (q (w 0x2dc2726c57d068a 0x2dc62bd81590a6a 0x39462dc85cb182d 0x20860b6882102e5) (w 0x36da5aecbc316b9 0x13c46324e538bc6 0xfbe6ed83ee89e3 0x2b9423d4c658afa))) (q (q (w 0x218c43288031926 0x89c50e46ab8d56 0x287610a8bfe90c7 0x1922572cbf91809) (w 0x2fe2602c69d049a 0x10e42a44e5583f2 0x3996277847a9caf 0x159a17cc30105f1)) (q (w 0x171a180c1490a3e 0x1f5c3a545c78dda 0x30fe61f8f7e8ddb 0x159423080911e55) (w 0x39ae26d862088c3 0x1b063608a570ef9 0x2184245867d1e81 0x293403c874e9cdf)))))) (q (q (q (q (q (w 0x28c56340798e5a 0x39c616a87d6958f 0x34b26bbcd7706ed 0x39d62758d2d8b92) (w 0x5cc0b8814f0495 0x2f74245882f1926 0x11862be84608497 0x2f6c6ec8d5b0495)) (q (w 0xfd609883f48497 0x188a73bc4ad0915 0xabc3264d1b9a36 0x5442af4e798552) (w 0x204616988109cff 0x171430c849b0e95 0x5440dd88109d03 0x20462f281fd0ec2))) (q (q (w 0xe42125c1fd0495 0x160450b43918c22 0x285e1678f488c23 0x17c40ef85f91f01) (w 0x64010826e9d13 0x3a5633b8c4a9d17 0x8e2556c5c51559 0x7e40d042398f1a)) (q (w 0x1d3414486ce9d2f 0x35362488d4c9d37 0x1b34369828b12fd 0x2ed65da854292ff) (w 0x35ba268c4d11ed1 0x2ba74ec319024e 0xbd45d980df0956 0xa247dc40af84fa)))) (q (q (q (w 0x28145fb8ea90c42 0xfdc5588b2b1822 0x2cda595c3d50406 0xd1401a4b378c06) (w 0x180c159403591c6 0x180e2fe8ad28567 0x238a544ca8911c5 0x12745384dfd9bfa)) (q (w 0x3a86009890894e3 0x2ae65658ab90925 0xbf61d882fd0835 0x1892753c5c31271) (w 0xdcc1414eab8f2e 0x3abe10a83f886e7 0x13044f1836314e5 0x2c2a75ac9630ed2))) (q (q (w 0x56c67d4107820e 0xed44e6841e99f7 0x214c6618492876b 0x330e3028d4c939b) (w 0x242275bc5c10a81 0x173c45b4eb9902e 0x3af630089969d77 0x1d04302819f13d1)) (q (w 0x30261c38c08833f 0x32a275fc2250c51 0x117c3d64ca9893e 0x375a3d6c57d136a) (w 0x3a4dac71f0c0a 0x176430e4dd799e6 0x25ac52b837a9d87 0x172455f4ec98506))))) (q (q (q (q (w 0x3a8a4cac9950736 0x3aa425a803f1022 0x179468c87610c42 0x12d60fe82d302e2) (w 0x322460385e90d69 0x1ad60fe81150b82 0x3d4a408c3131e41 0x3c4c49d4abf8736)) (q (w 0x4543d94d199162 0x22fc00188bc9d47 0x3b362fd8d3a9d97 0x1f124e8c58113a1) (w 0x1874740891903aa 0x1cb42f589632076 0x7562e08a4d0526 0x9248cc3b703a1))) (q (q (w 0xa441964ed18b92 0x3b561cc8f531da7 0x3b5e1eb83d913c5 0x2642120c2411bc5) (w 0x22f23ecc9630fb2 0x24fa6f1c5c10b92 0x234c49e4dad9b5a 0x3b6e2e28f58927b)) (q (w 0x25ca76ec1111edd 0x132c28a497386fe 0x1e4c2bc81ac9dc7 0x3bc636e8cb49dd7) (w 0x22da779c1fb1795 0x12ac7714b1f963e 0x3bd6285862e9dc7 0xca277bc3930ff5)))) (q (q (q (w 0xb446a04ef19de2 0x80c62a83f905b6 0x5245fd4ef98bca 0x3bee2758d279a4e) (w 0x74277fc2031795 0x31844f14f058756 0x2d471b89089e0f 0x6241fa8b089c6f)) (q (w 0xce01988e287eb 0x1c1c29685730a8d 0x395e72b84929613 0x1ca23d7c7af1921) (w 0x33c400747298e12 0x33c658a842e9923 0x18a26f6cded0c51 0x56421747c78f8e))) (q (q (w 0x2d2c6eb442f99e2 0x283c09983b31d06 0x35457d4cf1843a 0x14bc2a540d59606) (w 0x4cc66d8dd69e13 0xd2e2bf834b1d06 0x175e310859f0bad 0x238a6ebc77f1aa9)) (q (w 0xcfa1a5c21b0696 0x1dcc4be86fb0c72 0x3bd61118ef48c73 0x3562068c22301a1) (w 0x181c519450b8a16 0x38c44474f0b8d6e 0x176c2da8618911f 0x38c634f82ac8bb7)))))))) (q (q (q (q (q (q (q (w 0x3c4e1168ea50c5d 0x1d3251ccef51471 0x3262062c399018a 0x5f42e34c9982fa) (w 0x18040bec6e906ca 0x1b5424c8b448b8f 0xe3c6d344998d9e 0x3c5629189e29deb)) (q (w 0x2bc605a8af11211 0x124a58cc71b1631 0x1c7c6a64f178bf6 0xece1d988e29e3b) (w 0x353278fc5790c51 0x353632987170bfa 0x28ca790ca131611 0x1c7c3038979099e))) (q (q (w 0x28ce21e8aea92f3 0x2bae26f85e10c31 0x1dcc36b872b14fd 0x3b067608e4694ff) (w 0x3c962ba81351b05 0x371e11083091b8d 0x12d2794c57113f9 0x15320ddc1bb02a2)) (q (w 0x5ba25ac6e90df2 0x124a2a6c06d0222 0x1ba472746038c06 0x17040ea89909c9f) (w 0x10746fc841883ab 0x8c41be8de49bf3 0x6b42494de58842 0x1a8460886d29e57)))) (q (q (q (w 0x2bbc6338a4c9e5f 0x177439685c11b42 0x17ac5954c678bce 0x6ee2f281ba9657) (w 0x238a3f6c7ed11c5 0x1e1c3944f358282 0x3cee2ff8bc49e73 0x2aea755c5091d55)) (q (w 0x17847354f4b9926 0x3d4609a8c329e9f 0x2b02099c13311c5 0x18145bf4f57871e) (w 0xc644714b7f8922 0x3d662da861c8633 0x3c127adc6e30189 0x1ba45ca41418282))) (q (q (w 0x1a8460786d2972b 0x1d963b283f69e0b 0x2dca1a2c34511c5 0x4346a54b738522) (w 0xa1c30a4f5d840e 0xe2c5cb83f9196a 0x21042758e948c2b 0x139423e4f6193c6)) (q (w 0x3ac2ae4f6994e2 0x1ec470e84d51af2 0x19e47d3847308ea 0x1cb435083631e0a) (w 0x13560378065098a 0x30043fd88311021 0x174434c8c4b062a 0x3d843d88fa709ca))))) (q (q (q (q (w 0xab47a98a4d0cf2 0x194262872d09aa 0x3ac791431580de 0x3a543fc87f50f6e) (w 0x26b46db855b08e6 0xc5429385ed0ab2 0x3ae03780650e5a 0x238a18ac3bd11c5)) (q (w 0xce4471423b8476 0xcf619e88e28673 0x238a19dc33b11c5 0xec447143a5874a) (w 0x4ee09d88e28763 0x238a19fc33f11c5 0x1c4c4714337866e 0x4f609e88e2877b))) (q (q (w 0x238a093c12711c5 0x4dc471412f825e 0xcc619888e2826f 0x238a0a1c14311c5) (w 0x1c3c47144d58e12 0x17b638a88e28abb 0x238a1a1c34311c5 0xcbc471423d847a)) (q (w 0xc5e18b88e2865f 0x238a11fc23f11c5 0x91447142438486 0xd4e18e8352848b) (w 0x91a1aac31d06a9 0xccc4714247863a 0xcd619a88e28667 0x238a1e0c3c111c5)))) (q (q (q (w 0x283c47147099346 0xeae1d588e28e1f 0x238a389cb4b11c5 0x2d8c471471596aa) (w 0x20c654988e29023 0x238a4d1cb2911c5 0x2bec4714a0f95be 0x2b7e5ad88e29527)) (q (w 0x238a57dcb6111c5 0xd044714b2997d6 0x2d2e5d488e28683 0x238a3bdc77b11c5) (w 0x318c471486f90de 0x2d6e62d88e296ab 0x238a5b0cc6b11c5 0x30f447149a99352))) (q (q (w 0x279e4f388e296c7 0x238a4f9c9f311c5 0x4ac4714ba99a06 0x2fae6ae88e28257) (w 0x238a600cd6f11c5 0x27ac4714c3d9a4a 0x312e69c88e293d7 0x238a62dcda911c5)) (q (w 0x263c4714c639972 0x31ae6f488e2931f 0x238a65ccdd111c5 0x27bc47149939326) (w 0x340e6e488e293df 0x238a28ec51d11c5 0x336c4714d259d06 0x2ef65de88e299b7)))))) (q (q (q (q (q (w 0x238a664ccc911c5 0xc747774d399e8e 0x35be6e588e29abb 0x238a16ec2dd11c5) (w 0x1044714da9a05e 0x25de4bb88e28083 0x238a2d2c31d0b49 0x332c47140e781ce)) (q (w 0xa5e14b88e29997 0x238a0cac19511c5 0x25d44714c2f985e 0x2c1618e8b0492eb) (w 0x592553caa711c5 0xc740784165863a 0x6ae0d588e281e3 0x238a0e5c31d0395))) (q (q (w 0xc745474a07940e 0xd1e1a388e2951f 0x23d23aac75511c5 0x10ec47148f5863a) (w 0x1a4634888e28877 0x32244c31d0911 0x29dc471400d863a 0x29de71f88e2863b)) (q (w 0x238a647cc8f11c5 0x39344714dc99c56 0xed61da88e29b97 0x238a17ec2fd11c5) (w 0x3a7447142418482 0x2cce59988e29ba3 0x238a394c72911c5 0x3544714cf199e2)))) (q (q (q (w 0x18e631c88e281ab 0x238a521ca4311c5 0x5044714de99e72 0x150c3718a948283) (w 0x24ca471c019002e 0x2dfa499c9370ca6 0xba41374e2b8af6 0x17e42f88ed69c7f)) (q (w 0x3a0e6fe89ca9c9b 0x14ec6bc4e9d882a 0x12e4700847a9daf 0x4743ac832c9ddf) (w 0x7740ed89628eb3 0x1bac12485b09e73 0x20cc13686d308f6 0x1c8c174807509de))) (q (q (w 0x926130846d0d8a 0x16c61368b3f08f5 0x17ba375c2330659 0x1cc6c645ef821e) (w 0x36360d88170967f 0x2012536c11114d9 0x2d449f48059f4e 0x12bc78e4f479266)) (q (w 0x18043168d1f1c1a 0x12fe38884be8c5b 0xb3268fc56f0a5a 0xa041e4836f081a) (w 0xdbe2c28ab68503 0x3bda206c71f18d9 0x36fc3d64ab78706 0x96c3be47ad88be))))) (q (q (q (q (w 0x159435b865d0c9e 0x117c39085630df2 0x19dc79f835e84b7 0x193e1158cc886bf) (w 0x18f2289c5fd0a25 0x152437e8139151e 0x343c49645478a8e 0x24dc4cf8b328bfb)) (q (w 0x10143be4937868a 0x10ec056499f8ee6 0x87411383b10546 0x10d40d5803715f6) (w 0xd141228cc9011a 0x2b61138034806f 0x1c7c3a086050ee5 0x9a41458f528547))) (q (q (w 0x20ba145c2330732 0x4440b187b11d52 0x15940bc833c82c7 0xcf20bcc3651026) (w 0x2cba21dc6e70dea 0x180471247738736 0x2cbe119903e951f 0x37e2599c60115a5)) (q (w 0xb40554c6d8f32 0x36fe3818dee9993 0x32d46f7c4a30cf9 0x10526fcc38f0e9e) (w 0x1ca217ac2f5044e 0x2d64712ca1f0876 0x3bde11f819496b3 0x3c761e081330675)))) (q (q (q (w 0x389401486650129 0x3e4a712c19119e6 0x124a6f7c2771bde 0x4c47f4f3f8e82) (w 0x117450c807a9ec3 0x36d44b785890906 0x1b743a6445d8862 0x3db6194890912df)) (q (w 0x3dbe45b839b1211 0x19cc34680fd1eda 0x2ea403d848902aa 0x1c44334845d0926) (w 0x117629786fd0862 0xca443386e11809 0x252c460839b037a 0x2162244c8d91292))) (q (q (w 0x8cc11a86e1180a 0x34a46cc32d0652 0x29bc15640d385aa 0x12542a74a6f8e92) (w 0x176c17489e310f6 0x25840698a6f0daa 0xe6c1c38399117e 0x153e26c851f11b2)) (q (w 0x176e1cd85c91581 0x230c459854f1189 0x2172244c4890bb6 0xe14652854f8b6e) (w 0x6f44b088d901a6 0x237c4a988c9129a 0xe4244894512b2 0x3c07e86610caa))))))) (q (q (q (q (q (q (w 0x10c4780807b02aa 0x383426c852d0a3e 0x1ee6da852f08ba 0x12a4069c5471abd) (w 0x14bc37c87110926 0x1be438880d282ab 0x222417486d481a7 0x241c00988d71282)) (q (w 0x55427e80d30ce6 0x10c403d86650cc2 0x117426c852d0b12 0x1ee54c8ba90cd2) (w 0x23fa069c68f1101 0x172445b415582a2 0x1c40fc817288bb 0x4c0dd89088913))) (q (q (w 0x14be3c68c9e89fb 0x38b44c9812f001d 0x20846b185a68a8f 0x113c57b85588b6f) (w 0x26e22acc5e10d36 0x8da2edc5e30d32 0x3ccc19548219a1a 0x20145ab426584ca)) (q (w 0x21763c58d4e900b 0x5c2459c243067d 0x36c450248c396a6 0x217c53987b518fe) (w 0x1d2433e8cf710ae 0x237e2f58bf691af 0x284a46bc29311ad 0x2f546b249618c0e)))) (q (q (q (w 0x25e479049939c06 0x2a66706862494df 0x94257bc7171bad 0xdfc6904ba9808e) (w 0x1b3c14983f0980b 0x7bc55843f185c6 0x3a041ad88d6993f 0x258c57785c1149a)) (q (w 0x45451b48d78e5a 0x27c09e81d09a9f 0x357e2758a3c827b 0x1b326b1c4eb0d99) (w 0x56c0c34d6589ba 0x2b2c2354db180fe 0x2c6638d85791632 0x1a647828e911f69))) (q (q (w 0x108c27184769b6b 0x189428287aa9baf 0x39f2282c6f90ac6 0x540b487b71e32) (w 0x376423e8525035e 0x29cc21184e31cf6 0x293422682931c8e 0x179c2e08aef18ce)) (q (w 0x3df20b4c72d0bba 0x6be53987e10982 0x1eae2f885f90915 0x1fc436c88231335) (w 0x3ed24cdcc5f0ed2 0x2c62607cc0f0552 0x343258cc6530922 0x8411b85230846))))) (q (q (q (q (w 0x45475185410a8a 0x186416c8fd698cf 0x1fdc43084db0cfa 0x8dc3ed87e50f6a) (w 0x1cc433d8aa1073e 0xe3c57786db0e5e 0x386a397cf57023a 0x2bbc3978d0d8dba)) (q (w 0x47479b472f871e 0x2edc60e8525007e 0x108c5508dd70a8a 0x239c7234c1d89d6) (w 0x277634c89dc9baf 0x1cf41bb85a90eb9 0x3cc54c45a98f06 0x2a662bb86010f06))) (q (q (w 0x3c663cd85771e55 0xcda75ec73b1d79 0x135a790c343047a 0x35743ad44d78d2e) (w 0x15b23adc73b1436 0x9220bdc56302f6 0x98439185d50dce 0x20bc60b8cce8bab)) (q (w 0x1a942f984c29437 0x1a6415e44c38972 0x1bb642186ec857b 0xc9a1b4c57706d1) (w 0x239c11b845112ca 0x34f2228c7df023a 0x3aca421cd411ab6 0xc4c11a88d91776)))) (q (q (q (w 0xca419686e10622 0x5401f8e7c91b3 0x2a124b2c47d08ee 0x325447e4a858b82) (w 0x378c75388c8999f 0x121630a84849a7b 0x251a554caa911f9 0x242a73ec93b016a)) (q (w 0x23fa753c909149a 0x3cae47e8eb38006 0x1f9a3e3c57b0f8d 0x8fc46747e78af6) (w 0x1cec3c187569e67 0x3d5e4f788fe9e6f 0x6aa7b6c78918c5 0x18f27bac137048a))) (q (q (w 0x2bec3a98673077a 0xecc1be802b1d76 0x242447e80290e26 0x8ac665857b0322) (w 0x23fc1a281371202 0x3494007402b9eae 0x332e2bd83450456 0xcea7bbc3b3066d)) (q (w 0xcea7bcc55d1392 0x49c18c8f7f877a 0x332c4804f83801e 0x1dd2015c02b11fe) (w 0x26fc47e4775991e 0x332e1be80fd116e 0x10641e589631215 0x17643008ccb0f46)))))) (q (q (q (q (q (w 0x56c0c781331d32 0xc42bd890919e6 0x391a665c3450456 0x220448582e915ce) (w 0x23f42e788fb120a 0x18044678ccb116e 0x3f4099807f0106 0x2424679818f1d32)) (q (w 0x8ac018857b1bb6 0xac01c815b1202 0xae47f83451eae 0x11040ac85351771) (w 0x13ac53d800f0c32 0x332e121896a85d3 0x376e09983b30355 0x3d5e09383190679))) (q (q (w 0x242c4c8837d1efd 0x333c05681270632 0xd144f78095001e 0xf1c45b40958e8a) (w 0xa40438ddb1102 0x242c38f82e89f0f 0x241418e837d1322 0x3c04a8ccf024e)) (q (w 0xd1447d8f8713de 0x2ee204ac05b0e8a 0x25dc30c81cd0e02 0xd141e388b70266) (w 0xecc45b42e989da 0x333c44082e9078e 0x27bc03f804d11f6 0x2563a2809502b6)))) (q (q (q (w 0x7545238ac31215 0x34940f7821d116e 0x3c47e81590a6a 0x2344f7857d068a) (w 0xac47f8095010a 0x2561d88240810b 0x23fc2be8137006d 0x23fc0ad8159001e)) (q (w 0x27a47618564806f 0x4dc09d81271bc6 0xdc431818d1b66 0x23fc1a2857d0e1e) (w 0x329201bc0850056 0xe445b8e4709b6 0x4cc09d8de301fa 0x9064c788fb0056))) (q (q (w 0x58401a802506d5 0x247c1e38887044e 0x4cc09d8de311d2 0x247c722893485d3) (w 0x23a40998de305d2 0xdc01582410276 0xba64f788fc8483 0x223a18ec2451bb5)) (q (w 0x90c19b436b952e 0x18742ec8c730762 0x1c3e1a2803503de 0x22da0dcc1b911f5) (w 0x56c00781f7063a 0x188c0f7818702b2 0x17041a2870f0372 0x754485431d85d2))))) (q (q (q (q (w 0x218e0ea892c8e1f 0x904174831d0e1d 0xac47f8085006e 0x22ec7878884806f) (w 0x74434680aa810b 0x1d5412282430ebe 0x4cc10e81950682 0x9064e4855d068a)) (q (w 0x170c43d82491189 0x1342b685d90c32 0x914007815b030e 0x73404287010632) (w 0x27241a28f79066e 0x2312122c36b0482 0x18642e1887b0baa 0x90446785d9010a))) (q (q (w 0xac1b580371212 0x231403a8e3e863b 0x33dc44a434190f6 0x170c3118e47041a) (w 0xdac11880850682 0x11a418e856c841b 0x34e419c87010ce2 0x3c01c815b041a)) (q (w 0xd1407e8137024e 0x9044e4855d119e 0x1c8c47f80371212 0x3c341a0420d8056) (w 0x914042823103de 0xd141b5820d066e 0x242412089c9119e 0x348c47f802b006e)))) (q (q (q (w 0x21601b89091392 0x21ca106c7990769 0xd1411389c90aba 0x91601288ba8483) (w 0x91427580251189 0x9145628c40848b 0x18642f58e06848b 0x8341f282450c46)) (q (w 0x2141208345044e 0x90601580371212 0xd1409383191ef1 0x14e45548240848b) (w 0x2dc05742418056 0x89c004807f07c6 0x10545d98282815f 0x2efc3898095005a))) (q (q (w 0x6546d88317001e 0x89c12081331e3a 0x157447f8345010a 0xdc48482451392) (w 0x2de17488fe810b 0x225446585c309e1 0x874615887a8483 0x170c01242e9844e)) (q (w 0x241412082e9063b 0x372c10e82270cc2 0x23fc01580b7010a 0xde01b89091352) (w 0xdec0c380f51629 0x272c13883170e86 0x3c8411d896b082a 0x4cc1d9821d1bb6))))))))) (q (q (q (q (q (q (q (q (w 0xb143be4085868a 0x323c2b08a89081e 0x22c72d8f2112d6 0x56c0078095047a) (w 0x39c38f834502b2 0x3d66d9861c816f 0x21bc00742418bb2 0x2dc0c380830116)) (q (w 0x1c0452140b7868a 0x9cc02b856d077a 0x25ac3b784030476 0x103c12a40578e3e) (w 0x15c74e8a890666 0x49c007815b0106 0xd1407380b7026e 0x2de1b5862280af))) (q (q (w 0x15c113866903de 0x26a448480851bc6 0x60465640578a3a 0x1041fe825f066e) (w 0xd40f7861d0bb2 0x376c139865b1bc6 0x24241828345047e 0x147447f8057052e)) (q (w 0x13ca020c02b006e 0x69423583dd0e86 0x6142b489b5099a 0x14d462d80350472) (w 0x104041800f02b2 0x15c334878d0e3e 0xd647f80370056 0x8e46398de30481)))) (q (q (q (w 0x242401a8095015a 0x147447f8057052e 0xda01ac02b006e 0x218c48f40418cc6) (w 0x87461e8cb880af 0x1e9469e81330766 0x2e4a042c60f068a 0xd14790800f02b6)) (q (w 0x22ea073c2451392 0x2aa2093c91f0b86 0x147404283451dee 0x89c05b40858e46) (w 0x19a4042818183de 0x4cc6d980b6830b 0x10546fe80ae816f 0x27241a280b70606))) (q (q (w 0x91409b800f0266 0x214334818501ce 0xd140c0841e815f 0x15c7038842816f) (w 0x256c39886750cee 0xa9c4c8874f0ea6 0x376c05b837d1512 0x21428e8e83047e)) (q (w 0x2424391860f0f4a 0xd40208669015e 0x241c01588ff006e 0x106418b89f8806b) (w 0x376c4bb8037883e 0x3242020c345043a 0xd141138d2519b6 0x34f407a40578afe))))) (q (q (q (q (w 0x63c74c85d9010b 0x33c4692800f02b6 0xdea057c9ef068a 0x34f430f40b7862e) (w 0x290c14140e786d6 0x1c0405b8051059a 0x36642b286bf0346 0x35fc6e18d7d195a)) (q (w 0x1c6c33280e70bb2 0x33c43e0865309aa 0x7bc4f78057068a 0x56c20284130afe) (w 0x10443cf8dd1001e 0x1f042bf80af18c6 0x11ac409405180ae 0x18f434a848d0c16))) (q (q (w 0x372c4d186ff065e 0x2540198f750822 0x13543cf80510012 0x194c2bf87c118c6) (w 0x183c47f8345006a 0x32dc3be402b8056 0xac7b680348067 0x89c7b3402b91fe)) (q (w 0x1462f18962806b 0x15e37486fb0675 0x105a04ac3451efd 0x2be4b5828316ca) (w 0x241c3c480b78486 0x15c0e68095062e 0x2da073c1ab068a 0xd1402b81cd0f1a)))) (q (q (q (w 0x2de04a83170356 0x3d64a58d851189 0x1d44918431154d 0x8c40018e3f1262) (w 0x21449841818056 0x34d444240858e8a 0x2146d98cd900f6 0x60444541858006)) (q (w 0xa0c17a81850303 0xac16e824312d6 0x6ac0738095062e 0x68e5f588cf068a) (w 0x25ac3be85d901ea 0x15c0e6802b0486 0x2dc0d582dd068a 0x259c5df8cc8834b))) (q (q (w 0xd5c0d384150392 0x24620d3c9e10ede 0x69c3be896b053e 0x7340158553043a) (w 0x6ac16e834500ae 0x69e04a8319062e 0x6920e4cedf19ad 0x7340e48909034e)) (q (w 0x13c444041a5868a 0x1ec33841a79202 0x179449841c98e46 0xc07a81a30392) (w 0x1054484821d17d6 0x2bc35c82c10f0a 0xd1402b81cd0506 0x25418b802b05ba)))))) (q (q (q (q (q (w 0x90c0d280b701ce 0x2560d58ccb0356 0x2be015801311f9 0x24cc4988837126d) (w 0x21fc48340b78056 0x2bc1a281cd016e 0xac15f80951216 0x21fc49a40b79212)) (q (w 0xafc05780b712ae 0xd140e6802b1212 0x2de4668906815f 0x2492073c02b106e) (w 0x172460941a38cca 0xac33288bb03ee 0x233a073c0e7120e 0x39c48041a58cce))) (q (q (w 0x2bc04a89051216 0x6042f1818481cf 0xc5c4f082271216 0xef45f5833b119e) (w 0x39c39187a5120a 0xd1401580af0e8a 0x33ca057c0950356 0x37447ba800f0e4a)) (q (w 0x87404a83450f4a 0x23f2020c0af0082 0x2bc02080b5185e 0x3caa020c02b068a) (w 0x39e48380af8aa6 0x1dec7bf41818056 0x154c1a28cf30316 0x616020822b0056)))) (q (q (q (w 0x6142c285910301 0x14448040418082 0xc5c64684150796 0x1462ca89751216) (w 0x83448480950aa6 0x6160158041068a 0xd140c28cf31f05 0xda014c1ab0052)) (q (w 0x64201bcc010f3e 0x242401b802900a2 0xd140158553041a 0xa602080950356) (w 0x2acc01bc45d0c39 0x8740f785531202 0xa601580950052 0xa44848799169d))) (q (q (w 0xa6020834500ae 0x19ac028c1990055 0x61603d88fc812b 0xa60208029012a) (w 0x1e8c4f083171efd 0x6ac02080290456 0x2d840c04029868a 0x8ac679864f001e)) (q (w 0x3892020c58f068a 0x64404880410f42 0x8ac1a2858f15ba 0x24143e48eac8083) (w 0x524394865f1216 0x135447d8a0b0f42 0xac1a285911ace 0xcd42a540418082))))) (q (q (q (q (w 0x1dec07b80e718d6 0xa4015855302be 0xd140c58cf30082 0x16140c040958456) (w 0x2d2a020c041012a 0x28f204ac08700fe 0x1de42ec890106d6 0xe9417b8bbf0582)) (q (w 0x39e1d8896b1512 0xecc4808de31aa1 0xac29c89c91212 0xd14073841d03de) (w 0x25ac02089c91212 0x164a073c0290762 0xac0cc834509aa 0x1c2404240e781ce))) (q (q (w 0x182428b85ad0902 0x2161ab85d91b76 0x1b5c31b843b0ee9 0x2b43598d33010a) (w 0xac2a98a8912d6 0x272448483b10766 0xd1407380410052 0x21601483a5191a)) (q (w 0x240430e8e131d0d 0xecc07a8737015b 0x7bc11389c91212 0xd141d8896b083a) (w 0xac0208029010a 0x23040f9888a81cf 0x2b407a40f79b66 0x24241d9802b01ee)))) (q (q (q (w 0x2efc04280411392 0xb043bc85d9074a 0xec44b58a8901ce 0x2bac43840858052) (w 0x2402056c5c90ea6 0x381c64540e78082 0xf2c55989631196 0x154c1a28a931202)) (q (w 0x272448483b30056 0x89c04280410052 0xecc22e8c1282bf 0x242c01589c91212) (w 0x57c07b80851202 0x21601483b30082 0xdf407a80ad116d 0x1044e489090766))) (q (q (w 0x2a24153802b01ce 0x10601480850f1a 0x232a042ced1116d 0x39c02080851b0a) (w 0x272448483b30056 0x12e45d740298052 0x4ec05740418be6 0x241a042c02b0052)) (q (w 0xef404283451c42 0x66447940ad9216 0x214014802b16fa 0xa402888f2815f) (w 0x26b40574051810a 0x2b42fb80ad0056 0x14433288fb0056 0x2b64eb8028810b))))))) (q (q (q (q (q (q (w 0x3f471b8af11181 0x21401580ad0266 0x20c46740298052 0xa446680508057) (w 0x2c8456888cc8053 0xd3c382890080a3 0x2bfc485405180a2 0x146332805111f6)) (q (w 0x242c1a78789164d 0x14447f871b0afe 0x2162848ee08107 0x15fc329815919c9) (w 0x2be5ab8902815b 0x2df404186530bd6 0x39e5c589008107 0xd3c02888ff0106))) (q (q (w 0x20e3e0890880a3 0x14602882bf11fe 0x240a07ac07b1255 0x241448080f7906e) (w 0x194c32f88fb1216 0xd3c5f0808311fe 0x1ec484887f0e2e 0x14602888fc8107)) (q (w 0x2c4c48040838106 0x57e0288707069e 0x2d5c0af85f711fd 0x17ac5ab415f8106) (w 0x20e0af80830303 0x240a0afc07b11f5 0x20e5be86530106 0x242a0ccc13506dd)))) (q (q (q (w 0x144383858b1416 0x2422028c083069e 0xf1c48280839942 0x22dc44088fb19b2) (w 0x124c2ec89e91202 0x26d44c68d01099a 0x6ae007815b0e3e 0x1ec0e4ce1911f5)) (q (w 0x242c48088810bd6 0xd40f7822b0356 0x3c0ad8f63031e 0xd6c62f40359782) (w 0x27c20581d08357 0x7ce17f82a4839b 0x2162106c3bf04dd 0xec1f98f5d0556))) (q (q (w 0xe340b9816d07f2 0x43c4df4239821a 0x7600e84068477 0x225a11fc315161d) (w 0x229a120c1f503f6 0x221a121c20303f6 0x91644488910006 0x3b2a12ac2031ae9)) (q (w 0x10212fc8bf0026 0x1e5c4fd40418886 0x278c34b8c7484e3 0x18742ec85df0efa) (w 0xa5e31184df09ce 0xa9647f8013102d 0xa9e1be873b0ebd 0x1b3c34b88d50ef9))))) (q (q (q (q (w 0xa9438f873b0d1a 0xf2c5d2890507ce 0x2f0c65742c18ce6 0x80c1c58f3113c6) (w 0x157416082a6858b 0xa5c2df85b3058a 0x1cec1e683d107ce 0x240448282030e3e)) (q (w 0x2e941e582a506ee 0xa9e12588fc852f 0x342a160c78b1b55 0x5442f28be905a6) (w 0x19b446742cd83fa 0xb76014889c85a7 0x3d1a174c7871a99 0x194c5fe42f59b5a))) (q (q (w 0xcbe38f8cc285ef 0x395a159c78b0565 0x1604598413f827e 0xcd638e8f0a8667) (w 0x37a21a0c71f16fd 0x14346e343458b22 0x96e303825a869f 0x18b21abc5890865)) (q (w 0x1c0c57b436f8aee 0xe962bd8b3286f7 0x362a1dac3df0a5d 0x1cec4cb43bf8ca6) (w 0xf7638f8e2a878f 0x3c4a1f1c57d0f59 0x88c51c43e7835a 0x5f6373817c87fb)))) (q (q (q (w 0x303a201c71f0b8d 0x1a847184405855e 0x102e1c78ef0880f 0xd22207c5c11ca1) (w 0x86c1fa43498e5a 0xa0613e828087eb 0x238a208c44f0985 0x1bc428244138226)) (q (w 0x20c41b98056882b 0x233a02bc6fb0dd2 0xbec467435186a2 0xbce17988ce85f7) (w 0x233a181c303119d 0x19bc4674305860a 0x105e33188ce86e7 0x233a20cc657119d))) (q (q (w 0xd0c467441d8cba 0xc1e18388ce8687 0x233a047c08f119d 0x22c46740938126) (w 0x20604088ce8117 0x233a11ec23d119d 0x98412e427384e6 0x91e130824684bb)) (q (w 0xd62185c2610615 0x984186435984c2 0x10c61308670861b 0xd4a04bc261012d) (w 0x9841aa435384c2 0xd562f6863884c3 0x3d4a219c6c51065 0x2f1a21dc399165e)))))) (q (q (q (q (q (w 0x52c649444f8b6a 0x1a9c7e0876888bb 0x12364d78bac8903 0x346a261c7110c79) (w 0x133631184b71b7a 0x4440b780170655 0x13c637189f089ab 0xcb2282c49d084d)) (q (w 0xe3411c8173002e 0x1eda00bc207021a 0x278a11cc9d911d6 0x14448a45179e0a) (w 0xe7a28ec6531152 0x1a341dc439f8b82 0x15862bc8f3a8a5f 0x3722b4c69b1ac9))) (q (q (w 0x1dda024c0e10092 0x84a2c4c7791c4e 0x91a109c52714da 0x18f4258829f005a) (w 0x240c5a388fa805b 0x3cd47bb429f91fe 0x9e01380968b1f 0x16463d08f2b120d)) (q (w 0x174c17686751ec9 0x1fec3da884b0ffa 0x16563c7890a8b27 0x3e1468b82890b25) (w 0x1744272849d0daa 0xab44208a4d1ea6 0x131435083d7078a 0x24142fb89b912c6)))) (q (q (q (w 0xf942ca88fb1212 0x14e43cd87a30c1e 0x16462c8815511fe 0x241a2cacf330b1d) (w 0x147c79145ad8f42 0x171e1c38d370fea 0x524011805b1405 0x260c190831f0132)) (q (w 0x16141be85c703a2 0x8e5578421026a 0x11f40cc80eb135d 0x8c7a986c70e22) (w 0x8ac0018aaf0842 0x23ec56c8b35135a 0x24243c7890b0e5a 0xa43d189050f36))) (q (q (w 0x1d3c2de82ac8047 0x8c45b8f6f1ea6 0x1a7c56c87f502ae 0x258c59a83d907ae) (w 0x241439680290bee 0x2424485889d1e56 0x16442d688ff11f6 0x8e3c7879b0f46)) (q (w 0x20ba04cc08b1d09 0x2b643fa40eb89ba 0x13540ab88fa863f 0x36dc3fa81511306) (w 0x17dc5fb872d15b2 0x4c451447d913a 0x4c17a4591915e 0x24240b2c55302ca))))) (q (q (q (q (w 0x11f42c88e9f0d32 0x1a42c942f58006 0x40378d3080d3 0xc7a037c7eb02ae) (w 0x17dc03786790e66 0x22dc2c28f62863f 0x16ac66c85bd1202 0xf140a481e303b6)) (q (w 0x154c15289090bee 0x3a040348f6883c7 0xab4415874b157e 0x23e43fa815703c6) (w 0x2de456c87f91362 0x2e646db831f0e5a 0x2fdc47e82a51212 0xbd42a984c50bee))) (q (q (w 0x247a034c8fb0006 0x26b449581578026 0x17dc0018699166a 0x166c194406980d2) (w 0x1fc41c383111ee2 0x4e469b41e38fba 0x4a46c142f58a5a 0xbd4217800f0bf6)) (q (w 0x20146d2431f962e 0xd21e2c72d0d32 0x3f44ed447d8056 0x164e1c58f968b23) (w 0x166e01f804502dd 0x67e69f819f1961 0x24c207dc19d01f5 0x67607e81151c5a)))) (q (q (q (w 0x34022d5c52d14dd 0x26ec50545ad99c6 0x14b44d7847c8b7b 0x4dc50740098012) (w 0x1ca409d8b58826f 0x171e799833c88fb 0x171a2d6c52d0b59 0xac51245c78632)) (q (w 0x305a2eac18b031e 0xe1c69045f3892e 0x3a5435686cc8c13 0x79c0ee83f28c17) (w 0x2e220f3ce7312be 0x324a1e9c3d30d4e 0x26bc508461f9cce 0x1c7c4ff462d860a))) (q (q (w 0x1cec34387568c73 0x18e447c463d8aba 0xdf43ae463991ca 0x170c08d86810a62) (w 0x4346ee88ca8c9f 0x181452989888caf 0x2e9a32dc257078e 0xc2c36b465d8bfe)) (q (w 0x2f9a185c6c30d12 0x12a46f546638dbe 0x6b43128493173a 0xcd41bb857b0062) (w 0x391a19ac6010e3e 0x373a254c5410cc6 0x198e38f86011bce 0xbf2333c22d01a9)))))))) (q (q (q (q (q (q (q (w 0x15c4cf42fd845a 0x133c4f386290d7a 0x15bc06486631bce 0x15e300871f0a5a) (w 0x3243bc84cf0cc5 0x19a6300852d0ade 0x1dda335c2251d1d 0x3a5a336c85d1e7e)) (q (w 0xb1c299888109b2 0xb1e38f86010a26 0x3a3227fc4ff0fe5 0x2024301451392fa) (w 0x1b5a301c5850456 0x19c6284866f8d16 0x16942e7839b0a61 0xe6e45788a3112e))) (q (q (w 0x84a2d2c5851b35 0x124a109c95f0dc6 0x8ac59c8b3b010a 0x214c2c08628810b) (w 0x38a444043338666 0x19de44e88fd0942 0xb3c06f8ee301b1 0x36634b82cb0da6)) (q (w 0x20ac2ec8a831681 0x37645ed8d5b19b2 0x23c06c82cb8406 0x241427582171102) (w 0x240447c88fb11fa 0x1ea4385873b0e3e 0x32f445b40d98e46 0x23e447d89051552)))) (q (q (q (w 0x22c00742179202 0xb2a344c02b0117 0x85c10d88810f9e 0x23ec47e890501b2) (w 0x1ea439d890111f2 0x1ea4152871f0e46 0x3ccc0ca40d98e46 0x3640cac9f7042e)) (q (w 0x227206cc7230f52 0x85e48088fb054e 0xb2e40087b71681 0x243c44f81fd0aa1) (w 0x1ab6220801a8d2b 0x2d0206cc0d9042d 0x17644158bd90796 0x356c66c8dd917b6))) (q (q (w 0x23ec47e89050406 0xa9448080d911f2 0x2424667872e81b3 0x36447c88fb11fa) (w 0x11443ef884c81b3 0x2d144f187f519ce 0x65406c890088a3 0x6562758cc081b3)) (q (w 0x23e447d8905199e 0x122a06cc90101b2 0x36410b41e983d2 0x1af61448fc481b3) (w 0x158a35fcf3304e5 0x1de437c8d99196e 0x3622b1c71f0eee 0x85444e40d9882e))))) (q (q (q (q (w 0x16862d08fe48daf 0x365a378c4db11e1 0x1c4e38f870f8c02 0x36479587179212) (w 0xb6462a84508e4b 0x3fb43ac8e0f0c2a 0x11464828969071e 0x15ec2858dff0925)) (q (w 0x7fc4404729843e 0xf74300872908a2 0x3cac62388b71206 0x114647c872501b2) (w 0xb0c39e84cb0c55 0x362265c6010f06 0x1e0c1fe47178e2e 0x1c9400b825e8e4b))) (q (q (w 0x22944848d4f048a 0xc39187170b32 0x37e2122c45101b2 0x1f943fb886119ce) (w 0xa4437082370fb6 0x1d1c194832d0b96 0x227408a8a6b0816 0x97e1c78fed0eb2)) (q (w 0x137416c86a30da5 0x8dc3ed87f70f6a 0x25cc205832d0522 0x25444548969022a) (w 0x1d6412f838f1fda 0x8de2288245071e 0x1b8456c8ce71041 0x3fb4194832d0dba)))) (q (q (q (w 0xf6a122c9690eb2 0x1d24736425f84f6 0x192213dcce70ad2 0xaa473c846f149e) (w 0x1f5c5a284990d9a 0x9ec63385b90e92 0x25a430482450732 0x227c08a87131236)) (q (w 0x8dc4148915122e 0x23ec06c872308a2 0x3ccc0ba8178846f 0x1cf454784cf09a6) (w 0x15ec48487830586 0x367c6d441758c02 0x242430783770796 0x15744e24179913a))) (q (q (w 0x5d40bc837d1212 0x5d611b80d91e56 0x87c772808b0321 0x22e4fb857b0266) (w 0xef42108afb10a1 0x26fc54680fd1e66 0x1d145c688b70b9e 0x8dc5b889f70116)) (q (w 0x22e06c860102ea 0x37c05280b90925 0x36675280b98092 0x5b4171806d1001) (w 0x7ec1f983f902e6 0x20046a987f482f3 0x44c1e882e3046f 0x5e41f983f918aa)))))) (q (q (q (q (q (w 0x227448281fb17ba 0x5c40a789d88523 0xf6e5ee8c9302e6 0x7ec1e890570ff2) (w 0x1fe41ed87f48817 0x7ec20583f705b2 0xa4448283830726 0x3acc0ba808b113a)) (q (w 0x5d613d8e468117 0x22e47d808b11f1 0x18540808111046d 0x7ec0bc83cd07a2) (w 0x22e04588fc82f3 0x149c65a8ce70559 0x79c1e686db0dbe 0x39a211bc4491c3a))) (q (q (w 0x1b7c43e8cb50d92 0x8de0f382370db6 0x22a148c6870925 0x3784484408b882e) (w 0x22dc5c689be8707 0x1acc1bc83e087b7 0x1e2c29982a31b72 0xe22151c71f0c02)) (q (w 0x22e402a8883075a 0x33b21bccc47022a 0xeec10e838985f6 0xf863c289af091a) (w 0x13ac5548ca5116d 0x24241f08901120a 0x1fea1f0c8fb0116 0x1a743a78e1b070e)))) (q (q (q (w 0x192c32686e10db2 0x375c226847b007a 0x1bc42ef882f0916 0x17042758d5f12d2) (w 0x240c0148901120a 0x85c04583e111f6 0xf8635a889c807b 0x242201ec4170079)) (q (w 0x1364366440b9d7a 0x16e43a48c35168a 0x9141cc827b18ce 0x311c48288b712d2) (w 0x240c30081150c12 0x9161d2840b113a 0x8941d98389083d 0x12a21c4c3430f1e))) (q (q (w 0x173c102816b04f6 0x22dc25080730476 0x240c44e89051102 0xd0c333840b0712) (w 0x5ae3c783a5048a 0xf2102c7d718cd 0x105c47d808b02d6 0x1d24446403d91fa)) (q (w 0x289a045c5b50b8a 0xf4759416b843a 0x246a01ec26311fa 0x137c65742458c72) (w 0xb140f483f88713 0x20ac5a083d1079a 0xb165ed8e490712 0x5cc417841316a5))))) (q (q (q (q (w 0x7f45ed83891c92 0x114644f81150d2a 0x2d4c7628c5d0fe9 0x25cc2098bdd029e) (w 0x5cc0b681151a96 0xb12237c1fb022a 0x239448444a98406 0x2412269c37d071e)) (q (w 0x1d2424c453385a6 0x3c1c36a44998b72 0xf6a238cf4108e2 0x29c45a243db8942) (w 0x148c6778c0b1736 0x328c2e785450db6 0x1e2c69d4569821e 0xf6c1c145998c02))) (q (q (w 0x1cec4f943db91f2 0x2fb42ec8c9a8d2b 0x242428f861d0f0a 0x2aa46238a5103ee) (w 0x22ba34ec8b71202 0xcbc4e046a383fa 0x95e3c282570e16 0x15441c48bdb037d)) (q (w 0xc0c0da455183fa 0x5cc2098550836b 0x272412b46b39c92 0x1c5e104810a8d6b) (w 0x1c9648284a91201 0x1e0c19a472991f2 0xf620c803c866b 0x2682397c2bf11fd)))) (q (q (q (w 0xa9448447378e16 0x1d0e3008d908e7b 0x1bbe300855d0ddd 0x167c2f485c503d1) (w 0x336431183f9079a 0x1d2610184eb1ba6 0xe3c0fd817907e5 0xfdc68383f282f3)) (q (w 0x1d5e1218ae48eab 0x95e47c904304ad 0x23e23bac44d1679 0x95a1e3c725078e) (w 0x1c941e385d91f86 0x7f4613855084af 0x2d412b88fe878f 0x1bc42ef8ec0816b))) (q (q (w 0x17046af89690eea 0x2d447d803d1212 0x124c28380da84af 0x10d43e9809f065e) (w 0x56c0bb800f039a 0x2442308c6502b2 0x333c34e81a70442 0x95c2be8729016a)) (q (w 0x36c2168fca82ef 0x2f3404880a50a0e 0x3f0c2be869d1102 0x181c3028d350926) (w 0x95c39481770bb2 0x5de1f089088123 0x1a8c4578e49078d 0x2d40488176839b))))))) (q (q (q (q (q (q (w 0x24648289031e56 0x236413d8e710931 0x2d6304874715b2 0x53c05a81751581) (w 0x24448040b593be 0x2a642018d548123 0x15ec300871f0f06 0xf720bac0911212)) (q (w 0xab4259849306d2 0xf4444084710a16 0x2db45558fed079a 0x22dc173838f0e32) (w 0x311c2bd860111f2 0xe9401e81750122 0x16a412041758122 0xf2c36783f70ce6))) (q (q (w 0x1c7c73183770d2e 0x2fcc57242578c02 0x22bc47a827b83f6 0x95e01e82e704ae) (w 0x24412b87131235 0xda4450425782ea 0xab45a28dc509ba 0x90423888790cea)) (q (w 0x2aac1e683d103f6 0x2db47f68bcb05ce 0xcbe300838f0e32 0x2d444183691219) (w 0x45462388b90912 0x180412b832f113e 0x95e0ba8091007a 0x23ea197c40b0121)))) (q (q (q (w 0x22dc05a822506de 0x311c3c78295113a 0xf40ba8257065e 0x3bca048c9050122) (w 0x24448140b5871e 0x2a3c16140919e56 0x12a447c41758f06 0x95e04887371202)) (q (w 0xab443683871f41 0x29ec023826d05aa 0x21a46eb804300ca 0x177c0eb882b105e) (w 0x357c4b486f111de 0x1d8c47d84eb0c46 0x2444808ccf0c7e 0x10e01e82571212))) (q (q (w 0x10bc2498089034d 0x117c2be8cb104b6 0x95c4808ccf0086 0x10b41f140438122) (w 0x186424988fb09b2 0x176430386051abe 0x95c4848ccf0086 0x3272021c0911202)) (q (w 0x239c42c40898436 0x194223847a834f 0x11a4007406589ba 0x1d042498df116de) (w 0x1cc457742578926 0x30243fa42c3870e 0x1142197c8ed0f62 0x24425481cd0e6e))))) (q (q (q (q (w 0x10c1f08043007a 0x2a1c26e81188087 0x10c48041cd989a 0x415c3aa4043920a) (w 0x1ac3d887b71a96 0x5b40b9814b029e 0x3374440436f83fa 0x7bc1e3c261116e)) (q (w 0x1c8c6238bcb1556 0xf86484838f0af6 0xf21f1c65511f5 0x10bc1d288f907c2) (w 0x180404883350af6 0x1c7438743358086 0x9ea1f0c0430122 0xf84484427b85ce))) (q (q (w 0xda403288a087c3 0x21e423881a7055a 0xf3482b81fb0482 0x2f2c5558fed07a2) (w 0xb9c38c875910fa 0xf40218601071e 0x2c420d3c3e1066a 0x2c741d384410576)) (q (w 0x1f1458181cd076e 0x53c0e981dd1102 0x29d44ef81f90296 0x1e3c11283e30c66) (w 0x27b414a88f9116e 0xf46238723113a 0xf8419a80430122 0xc47f8905034e)))) (q (q (q (w 0x2f2c14b83f68087 0x242448082e70406 0xa447c4091807a 0x2460218091034f) (w 0x1b3c14983d117c9 0xf2c1ad8c0d0d2e 0xb9c1218bcb07ee 0x1cec021803d0122)) (q (w 0x1b3c339875e839b 0xdf41e58c0d0d2e 0x7341078bcb07ee 0x157439d803d05ce) (w 0x2fc3ab42418086 0x90445381cd040e 0x2fe01e82e70122 0x15741f287230a5d))) (q (q (w 0x23541218bcb06fa 0xf40488043017e 0x19fc6538bd2817f 0x1b3c26f8293179e) (w 0x3e020e6c6d31d9e 0x73434d824197b6 0x8547578c271c92 0x2fc4a688af12a6)) (q (w 0xa56048803d05ce 0x90672483890481 0x24444e81fd007a 0xaee4d48912852f) (w 0xaea19ac1fd0481 0xa560218295052e 0x227414a82411299 0x244351803d0122)))))) (q (q (q (q (q (w 0x244a14ac295129a 0xa5414b80bf0e6e 0x22bc3518240817f 0xf404880bf129a) (w 0x2f6c1e882ac8123 0x12dc3bb872b0e96 0x187431183cb0bb2 0x3094173871f07ee)) (q (w 0xf943d482030b82 0x2443a2803d0e46 0x24402181a68123 0x94c120889c8123) (w 0x3d02048c03d0122 0x240205fcc7119c2 0xf2c7a240918122 0x2424377837702ea))) (q (q (w 0x5d62bd802911f2 0x8fc120c0bb0619 0x21c566809f01c2 0x124c12488810a02) (w 0xa438f83dd11f6 0x4cc772800f1ae2 0x94e5b886010af6 0x9a429f85251775)) (q (w 0x207c33a835f084e 0xe4c24c8ab708e2 0x7fc62e8aab18aa 0x90406d41ff85ce) (w 0x2b3404f8bf1047e 0x2340ff88810a22 0x3c008825308da 0x2dc430081331dca)))) (q (q (q (w 0x15ec481802911f2 0x2e3466988b68023 0x5d43a28011011b 0x24401488f905ce) (w 0x23410f8043007a 0x23e417381750e8a 0x10c048803d0052 0x1d0458b84928023)) (q (w 0x2ecc60641ff8df2 0x27c09e83ab0d72 0x35c40ff8601010e 0xef421940878af6) (w 0x4401e872307c6 0x10c04388810086 0x15ec3008011085e 0x1d1404640118122))) (q (q (w 0x21c10f8010810f 0xa447c82e702ea 0x460218091007a 0x2f2c1fb839320ad) (w 0x21e17381fb17f2 0x5d6484808d913a 0x7fe1de83151165 0x106a120c17511f1)) (q (w 0xcfc4b58231142e 0x94e1de83b303fe 0xf439185770861 0x26ac47c42958122) (w 0x44300803d02ea 0x5d614a80910996 0x3e43bb81cf12d5 0x7e474688810df2))))) (q (q (w 0x3f40958a7508d2 0xecc3c786010e3e 0x95c25581d081f3 0x144a0e7c601186a) (w 0x74630086b708c6 0x30d4005813d0a31 0x23ec07c81d1039e 0x2e1d9878f0c02)) (q (w 0x8fa07cc96b0b11 0x23ec44080771bee 0x52434780f90292 0x23e43c7889d0016) (w 0xf438f8909011a 0x5d437780110c02 0x5c0430122 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,8120885333),(2,88253540411941717050294276),(3,220453289377796),(4,65289927318514504312086568),(5,42374010676327367190281982683611275349),(6,702645114753835061),(8,631421963517775616885906088021),(9,139102516093015),(11,35737684910105),(13,51132458672198),(14,25388807397082652425232390),(17,1157548813655277761),(18,69825498677277),(19,7379382258549992243241),(20,12953264180),(21,84121834545192),(22,604186074133488020024386297897),(23,116561655931021),(24,1139534415212847257),(25,5172633493308243056726681073467526),(26,4381532852988701921376667887009924),(27,702630267856863264),(30,140201960611880),(32,604179119931968324850344910921),(33,9408920458058793656373),(36,7674638256168252833927),(40,16711688345),(42,9445818456959444295825),(43,42540468449086667190567510202576732212),(44,436889298781020180),(50,508950193501446151),(52,7379269653164534194229),(55,119989651155929180966133801),(60,314474552304838721562902642716),(61,14295834777),(64,79723788034088),(65,1148550410426491004),(66,77380144799408473029222553),(67,4612194971918887362585),(68,7564011833272793464977),(69,2535581006038756241241284419207212),(71,84122371432488),(72,631421963849830553447153147989),(73,110511187370024),(74,7969952790685527646260),(75,7379382251952721133609),(76,68009936535594184767217704),(77,15053052124237509427229),(78,38388006895683750760710169),(80,7121222419309793493125),(83,9445746393866841825433),(84,8892267504963593543837),(86,1121514518138265747),(87,1035897741673111646),(89,25692699257109127823933444),(90,4612194960922965778457),(91,983142),(92,539804727765020336780639010951),(95,9003029011654389751893),(96,27204041017111690512547879),(97,9371648620262064889941),(98,563017027187785773),(99,563000536124137532),(100,9076811516241478590662),(101,35738289086493),(104,9445746394417134280849),(105,79167588868118),(106,77380661164109752943386676),(107,9335137992516784357521),(108,557138910629564697202163515527),(109,62871743399174749788635270),(113,69826371108911),(115,1121514517668757600),(117,14610330262619317436489),(119,77379554458557169306640404),(120,5756068781163868618805),(121,1148557008301678808),(122,1135024214354395208),(123,8486074293187987038281),(125,7748474770410060284051),(127,391853302507347993),(130,508929300297359377),(131,572019281996005446),(133,508960089374457885),(139,35737685065757),(140,27203967239142594794635270),(143,1639371844329504829),(145,25389360799403214108672004),(147,7822320292946741272648),(149,86321663098932),(150,1098997070629675155),(151,117107988783156),(153,86321931657268),(155,828760198239789108),(157,117108257234996),(159,8043753310768690602117),(160,7859096689706898915380),(161,117107988668468),(162,222852783929084810472502403076),(163,572019281593229374),(170,14361501719),(171,9334953287748799856712),(175,14295441480),(177,16118796218247631296296920847959080966),(178,9334737114967692730421),(179,1139516821416157327),(180,2576175538527306904300223115894830),(181,65289115531151080688779397),(186,5172608729671200623282463364227157),(187,1134990675491332149),(188,4612194965321817694233),(189,74357129229057803179991193),(190,633902378175055679450502586568),(191,328801257114370053),(192,572025879736934497),(193,571992890830880815),(194,13490135124),(201,37480722203630075017469996),(202,508960090381426753),(203,140754468323485),(204,9003024534996757225625),(206,67707778903647234107318293),(207,77077101647232625978974365),(208,4990022472863264430258459691393032),(209,136904633532488),(210,2039848),(211,10268180532),(213,69826370838587),(214,9445872500154771898583),(215,2576143351179295940261280410353708),(216,572025874367619093),(218,58337681405931762861875240),(219,418870503634346005),(220,131954817900625),(221,563003285574320153),(222,238715522013962260),(223,3320765255821773955076),(224,1646712),(228,109957673107473),(229,623979814585573784367605579829),(230,2515298598550724719111942181355524),(234,69827377766485),(236,139104395731101),(240,3800421132488487018521),(241,14499703821029274386472),(242,9408979025201223631001),(243,3800421137436625084476),(244,34155475169369098644045873),(249,72846488364282292471103628),(255,801735851965055028),(258,20770911632096332070896339322220642329),(261,562985690300915729),(262,10847144908894574551076),(265,2089320948200522316165638569402393),(267,123159531028632),(268,141304223629408),(279,1080917243191697440),(283,309519165776170314487252353077),(284,14942277077601376845828),(285,562996686692261913),(286,90718635196456),(288,9298023787848536858665),(289,123155503390753),(290,9408924963312453517376),(291,774709854475821097),(292,9076343081947317477393),(293,53332018798617),(296,2140029502325107515398),(297,348491516784352439301528122857052973637657),(298,123154966519841),(300,9076838540037728886919),(301,9408879927867479810249),(302,126455045472297),(303,4648867771589467684908),(304,1116998273119723561),(305,1646632),(306,255031667983396377978766172164),(312,1139543211977056444),(313,6789194543930004275240),(314,14905541230836763238432),(317,34155290643368920398110740),(319,846763051877277829),(320,5172638442649035714316601402818702),(325,4686035973815725793318),(327,85767611654165),(328,1139543212782469326),(333,633901773675085733208217878673),(334,3800470679781304901641),(335,1035945575461928982),(337,77077913344506465002979519),(338,16980295801),(339,116554742702105),(342,37783101318059662709833774),(345,1148550411231813792),(348,900803494196871191),(350,572019281995743270),(351,8322211925),(352,9408924968811623014608),(353,563003285439995957),(354,4169401056555820294176),(355,42374030983497887801395278725668610056),(357,18776663928321117592314124711709687812),(358,3579060206353288601625),(361,16174882856),(363,2271852729299684337516471925555249),(366,12952436760),(368,1157557610485874752),(372,1148554810285105371),(373,508942496047505425),(377,106114751782952),(378,972895731307454597),(379,9187478466036428816584),(380,132503634845841),(381,106114751766568),(382,77379554359468629777588276),(384,9076798002144060530711),(385,106114751537192),(386,132504104607784),(387,132503030603816),(389,23386858736340463184978859726896522857180858286121),(395,12550823988),(396,12013690932),(397,572019281593180192),(398,69825498619933),(399,571996308197160840768966041734),(407,309512818251381413798393987076),(408,103916265185332),(409,9445881507353623863456),(410,508960089911402521),(411,846777896022474804),(412,9002857885867223318580),(413,9002857885867223187508),(414,9002839868169239298100),(415,9002857882567748780084),(416,9408875425917187055816),(417,106115287646248),(418,9408961009154117541940),(419,1121520016703365172),(420,572025876515356719),(421,9187446908949172985908),(422,4612122903328390979609),(423,8892253987565024190600),(424,136901614051368),(425,864792843481686057),(426,42540468488704677714881361521472077876),(427,9002970490153102155909),(428,1116998273120534569),(430,2693517391279308349460),(432,572019281593114665),(433,572024230469156911),(434,1103503968993730758),(435,122406432604747098205863942),(437,1080973871396167761),(439,3578961113415241900052),(440,27203708975707366006923272),(441,16711753768),(442,10847149437785721061416),(443,1148557008301646014),(444,348489191284505871409286789794740914528281),(445,140204713124062),(448,11953868506118054551622),(449,17114734716),(452,62128917176352),(456,240189083041065877835476443206),(459,1819487788119474205),(461,9298113862042724507672),(463,4612172460519162650677),(466,1148541614467588249),(468,495452589698260999),(470,105562780213273),(471,9187491980683802845341),(472,106115557072948),(473,106115556941876),(474,9408965512754818982063),(476,626472622282310627746024784060),(478,2007092),(479,77380661420850671200747726),(480,139100905775156),(482,4686036006804967391316),(483,41210449345224118584502896648593309712),(487,1819524072808636460),(489,572025879065534511),(493,77078319244918833284317269),(499,77380587521266242058461329),(501,52231030382612),(503,534855084150508433008705609864),(504,508967235394977837),(506,65287787225962336526418065),(510,9445881507353824829585),(511,1819489987679658030),(514,69825900978223),(515,38388006967750691788636218),(516,626473226745152873369083322553),(518,9408839394920943370390),(519,37783064352511172675223568),(520,572025879065714767),(521,382835107062423557),(522,633901168695811224612038705367),(523,1974312),(524,1892392),(526,15503794216),(530,47830433693704),(535,8523395679932774555780),(536,1117024664419893289),(537,9150684000996322254865),(541,4686035973815725793288),(543,1769943792292634630),(549,427888698072670233),(551,68725987041312),(557,981902929958609095),(558,1787969185918410761),(563,328785314732777492),(567,3136270787441479450649),(574,77380440032882045167542324),(575,572017632728301606),(576,572024229798363183),(578,1393949035865217486133147554436188881264197636),(581,224306412503116),(582,77380661164105354695614504),(583,2576175538829833489089161882615852),(592,85772108210197),(594,572019282331172911),(596,508960089911599157),(598,56630687965263),(599,1040455223679312073),(602,1130522268021588116),(604,69827377635407),(606,4686022487208381456452),(607,981903480318476494),(609,1062973771169169572),(610,572019280922140745),(611,9445881502405955821775),(612,1153045214162182304),(614,37782510959200007860224032),(616,126457260597391),(617,1148550400493199413),(618,238718269719232517),(619,8191291231262276173935),(628,572019281995948105),(632,25692330236676303277309956),(633,9445881521099398504638),(634,972894631594533017),(635,831929559901807477600748306448),(637,1139547610023633084),(638,7858857964287333826585),(639,77380661380305078199910573),(641,864776896872185889),(642,1459217411391135748),(651,2576168111188822955005774448246828),(653,1080987069898621072),(654,136896043286552),(661,14757823148216879308818),(664,414377898989232148),(665,13489799208),(667,968358042658717828),(675,968391031362994228),(676,118761551593620),(678,328791911534084101),(679,29319882571365127322697757),(682,25390135751803844320870404),(683,1639371844329447468),(684,508963389251969103),(688,1121528813467656399),(689,633902377621617325143594959038),(690,999917878962077846),(692,40878264100173255108909730283802304537),(693,562979093835259945),(707,977347095474798616),(710,1148554809278275744),(711,7859182271294428389428),(712,1013428127954141205),(713,508942496181952557),(714,7859182271293957767208),(716,1148550411231879369),(717,39034340671495),(720,53882311630898),(721,15089675356819968540676),(722,9445746397715535241369),(723,1842001386330562566),(725,633902378470289150823752196309),(726,609136020532996767301737037958),(727,69823350931504),(728,4990062091780815136696132941717512),(731,15089828494601804316697),(734,9408961008054002262068),(739,9002839851675423244328),(746,65288783381671362860073000),(747,2515258979331053215718157349814300),(749,4685981958111478079510),(758,16443416628),(759,46731190542358),(761,33853465129440271045009424),(766,1144032517147312200),(769,633902378027459203914215727257),(772,68723436593172),(773,20937876514619975096159613612529664041),(774,69827176570927),(776,1013427028241227924),(778,562985691106353184),(781,1143976434672001097),(783,14647178713120658104329),(790,77380587593311187820027944),(792,1080933736470208537),(796,1148557009375387712),(797,9445746393866841956512),(798,9445881522748665733172),(800,418877101442629640),(807,77380587593258406429237277),(811,5192925808548234892242969260400661),(813,9445881522746920968385),(814,9445818456959042117839),(817,631418941572179510276503748808),(819,77380661308229890432180276),(820,5192928282312287594472423474921662),(821,77380144799411770893017245),(822,633902378211998708843492769982),(823,77380144857950869467300013),(824,77380144857960215316136109),(827,7822122132367267405856),(828,980486898678163469707078221865),(829,563000534983155748),(836,84122438541352),(840,1017926228882333748),(842,1153061709319217204),(853,20937612838337926415639070233078210578),(854,109407648718921),(856,1148557009375387855),(857,34155733455298681370779668),(858,77078356133924275756736564),(861,1139547610023633044),(862,62127776178221),(863,6789194543928124538920),(864,5172623587974540044265836049186988),(872,4169450593401734242312),(875,83569393803297),(885,270245117720600596),(886,309521886043722883689515171884),(888,53332488609865),(898,1148554809278136473),(900,972894631594500148),(906,7969952822025031721012),(907,508960089374433305),(919,14362312789),(924,47832312815641),(926,14362312825),(929,9408979023553902682327),(932,4612194978516494196796),(936,2535603291981519605143532657352750),(940,46733271146501),(941,348491518001465400756475900795322434289717),(942,140754468831420),(944,53332152991769),(946,38387564164811084083363872),(953,563017029335293981),(956,1153061708313116862),(981,224308895670348),(983,30830781591473526803578884),(984,218254266122244),(985,414377898519330836),(986,213858904293420),(987,222652312633348),(988,224851335888900),(989,53330676531248),(991,1000271571706995785064201109508),(993,3800470672084522532871),(994,563001636575420442),(995,77379554490086761523839004),(997,391859900382445593),(998,2576106208443833637324310746021892),(1000,3350805),(1002,3350811),(1003,37782363340203724858834988),(1004,477900472245833618766617624668),(1008,4132561606655657492524),(1010,3350821),(1011,77379554458557166556225681),(1013,3252519),(1014,1013428127953821748),(1015,508960090381033489),(1016,216057927548972),(1018,217707194990636),(1019,213861052039244),(1020,222105241501740),(1021,224854020571180),(1025,216060075294796),(1028,9445818456959042035872),(1029,77378373727307819205763225),(1031,174278633439308),(1032,968391031027605556),(1033,999917878962077875),(1034,53327991848980),(1035,16980295892),(1036,3252549),(1037,88253983147315782721110020),(1038,3318085),(1042,98834371735454046510235724),(1043,3318087),(1045,222657145061452),(1046,26643054691),(1047,217709342736460),(1050,4575283464424686731308),(1051,4685981958111478079561),(1052,572010483352510493),(1053,3318097),(1054,572019281996005441),(1055,1085491219885859022),(1057,309514329076704617347842146336),(1058,9445818456959042117792),(1059,9445818456958974992544),(1060,3318109),(1063,1139547609419415678),(1065,140202833862860),(1066,1134992872366907445),(1068,18135842856281024290144260),(1070,1148550411231813822),(1075,18135842856281025699545094),(1082,959350843269857414),(1083,69823350874141),(1100,633902378359595112352035946518),(1101,184665178854596613),(1114,238713322386694149),(1121,1787946645929918468),(1126,2039910),(1128,572013783632502857),(1129,1139533859148005463),(1130,140202699579596),(1131,38388006963239394573197385),(1133,9445854485755523735705),(1134,32946770778245046251143196),(1135,8523620411),(1136,508960090515644481),(1138,140204713058492),(1139,1787975784867209222),(1142,50583239565331),(1143,53332488618047),(1147,4685968447311387877414),(1182,1139533865389334624),(1185,977398225181523992),(1199,463922444504809545),(1200,9408843900169972523205),(1201,69827377741886),(1202,198092471690860207566194122770),(1204,563012081533165641),(1205,140200686117036),(1206,604179726792743163973760917525),(1207,68726724984883),(1208,108313439240333),(1209,382841706414252057),(1212,77380661434343326463181007),(1213,3579091728801565245449),(1214,1153061708313116883),(1215,279807697290302658488111005712),(1216,8043501078399339872396),(1217,51682885394454),(1218,117108525670534),(1219,140204713124076),(1221,609133602644441523648273203334),(1224,69827377725500),(1225,314466089122981010476131082244),(1226,563003283292266521),(1228,1157562001754161216),(1229,2576138397605417973879515526840364),(1230,463918596079820825),(1231,77078245480485829779923105),(1234,33854018585810625662386222),(1235,1148541614467752086),(1239,106115288473640),(1241,101709120864280),(1243,4169401049959085973521),(1245,136902151184436),(1246,9003024534998502449353),(1249,292756517445337105),(1250,1148557009576796348),(1251,175654130839355399),(1252,139101174472756),(1254,633902377437131870007251771552),(1255,6825997952931338715164),(1256,1013427027905683604),(1257,9445818456958035034265),(1258,508960090515644441),(1261,1013428127954141332),(1262,2576145825246096493595024995975200),(1263,3136275284443231625238),(1265,3320765255823988736044),(1266,9445854496202025525432),(1267,117107988676660),(1268,968384434159108228),(1269,1139548159779282996),(1270,1116994422614433833),(1271,118211795427380),(1273,1153060609606262836),(1274,9335174015816044126392),(1275,101715093651496),(1278,7969952819276588228755),(1280,1974392),(1282,69825498669118),(1283,972894631594852404),(1284,60451899439488349652942889),(1285,9408961008054002262200),(1286,118207768879236),(1289,119861063303365),(1290,563017030140600349),(1292,117108257235078),(1293,2271867587300460226150969687719952),(1294,4612122914325856264217),(1295,136901614051380),(1296,136901613223960),(1297,1139529467276443853),(1300,572019281593180185),(1301,9187478466036428349572),(1302,140754468946125),(1303,69823350833184),(1304,69825498456112),(1305,9002984003701568602245),(1306,900803498021822473),(1307,328798508603834385),(1309,3320792278522472734724),(1311,572010484829143110),(1312,69825498578976),(1314,463910897015136263),(1315,436900846605959197),(1316,3320765255824928448516),(1317,307043285919005528165165137964),(1318,69827377856604),(1320,436895898602479645),(1322,508960090381426720),(1323,140204578291884),(1324,2693517401725474119684),(1325,436896997510029337),(1326,83015275585544),(1327,110621398517234025747955790),(1328,563009333156831302),(1329,9445602263833211363488),(1330,136904298930200),(1331,138001393885276),(1332,184665178586136583),(1333,4612100396326712680473),(1334,238718270792998917),(1336,68727664648261),(1337,4132561614353581309996),(1338,328785314934104084),(1339,1013430326977044532),(1340,105011884277870),(1342,4169401049959085973529),(1343,42540468488705584999568901700238418012),(1344,508960089106333764),(1346,563009333559468052),(1347,328801260268757017),(1348,106115557081140),(1349,68725651431484),(1352,382843355278901268),(1354,382835108740366361),(1357,69825498578969),(1358,864776896871931929),(1359,69825297104947),(1360,436895898602676297),(1361,4169401060405856100425),(1362,3578997148809330630676),(1364,116558702321757),(1365,35738154770449),(1366,563003285574385741),(1367,1013427027301343385),(1368,69823350931488),(1370,463922444504735795),(1371,1842040971433844782),(1372,74357239914028594649202823),(1373,238708374114467845),(1374,53332153073696),(1376,563000534983155732),(1379,72845455256526777952116878),(1380,123709354033353),(1381,9076811514592278274183),(1383,4868332964281059952614886513688712),(1385,9408852909568317464729),(1386,33854018585804027250196524),(1387,9076811516241478590614),(1388,563017031214342189),(1389,53332488675393),(1391,1022420481855488052),(1392,67625804152854),(1393,67625669918740),(1395,572025879736737840),(1396,47833118089224),(1398,562985690770677785),(1401,328789163828887577),(1402,572013783363952662),(1404,495452589698629654),(1406,85767611424789),(1408,9371905340287721914396),(1410,7084410015748688412725),(1411,10469777441),(1412,136903627808964),(1413,572024230469492830),(1414,1139547610023633080),(1415,6936754982421794029713),(1420,1121520016971981000),(1421,463893304023654407),(1423,77379554359465331444269084),(1424,2039880),(1425,38387490413869084560539692),(1426,463922444504735782),(1428,9335025395928627650612),(1429,8523620417),(1430,67627347927110),(1431,490921499461754888),(1432,9445746394416463552672),(1434,69827377872990),(1435,77380661380305078804144288),(1439,328791911802544145),(1441,222854899623056136559195734025),(1443,463922444504735766),(1444,572025877857533981),(1445,7969952790684789407796),(1446,954848886466486293),(1448,8855473099851636269140),(1449,218254736023556),(1450,1148557009375166516),(1451,572025879736934494),(1453,968391031027638324),(1454,123315045795670693455175712),(1455,105563585749045),(1457,9445872482558894309428),(1459,77380587521266241387331744),(1460,563003284903239712),(1461,495452589698654246),(1462,4612194960923569856553),(1464,1148541614467260563),(1465,4685981958108189401125),(1466,1080943079768596521),(1467,76473560948479821878239326),(1468,69827377684545),(1469,9408947495607329104049),(1470,2039920),(1472,463924093772177430),(1473,1139547610023649464),(1474,1080969473349263401),(1475,4990022472863264430258460295430169),(1476,69827377872958),(1478,138548934615101),(1479,77380661402831873436532908),(1480,1139534415213011077),(1482,138004548583588),(1483,59927746158624),(1484,69827377684542),(1487,14647106647829904506884),(1488,8302034749398523125920),(1489,9408924968811555397777),(1490,17046183999),(1492,2619698892536864374823),(1493,11953868502269360668676),(1495,604179119931819685171450945606),(1496,4169401060404647960601),(1498,25692551701197325070286852),(1499,508960089106317320),(1501,31131979875570177766735876),(1502,1153060607123234868),(1503,106115355779217),(1504,7933059319581075726472),(1505,1837530776884428881),(1506,9187564039927511056591),(1508,29140346839060),(1509,508942496047636512),(1512,50583642480660),(1514,572010485097168925),(1515,572010485097603104),(1517,53332421550112),(1518,46731391868947),(1519,1148540514956067020),(1521,37479061866046405432672284),(1522,37478951172067865758367772),(1523,56631425687559),(1524,6107619353),(1527,35738288988177),(1529,292763115857453076),(1530,508960090381459488),(1531,8523595835),(1532,1787975784061992985),(1533,328785314934104086),(1535,563003285440167968),(1537,342312608973602825),(1538,35738087759892),(1539,563003285440143392),(1540,68725651234869),(1542,9408965508355497582782),(1544,69825296998447),(1546,33852284393686771224117264),(1547,33853465129440271045066768),(1548,33853243727977340482420752),(1549,1040453574143418569),(1550,18777414486429685263587256680030216245),(1551,37480131907821365780660252),(1552,9408979020803647135934),(1553,68725651152941),(1554,68725651284027),(1556,1153060606049788061),(1557,69826572460049),(1558,309510702373046268248740380676),(1560,85770430324789),(1561,118761551667348),(1563,141295566585920),(1564,2515249074903823188992562502352900),(1565,572019281996005467),(1567,314462462050491363246976794649),(1568,1157494381789184064),(1569,9408924972110560370878),(1570,1098996520874180756),(1571,68725181423645),(1572,12886466733),(1573,1013427028240834612),(1574,360328107062009881),(1575,572024229395554336),(1576,572025876515348512),(1577,25389360799404313821626372),(1578,68723839295520),(1579,22542538678277),(1580,1040449725718405270),(1583,69826370846779),(1584,68725181653069),(1588,1819489987478298665),(1590,9335137974922853679264),(1591,314465183056012789434441646124),(1593,9408924967162288283820),(1594,508967235126427693),(1595,113261375807631),(1596,292749920375586836),(1597,69827377872919),(1598,109414628007944),(1599,1824027674583752780),(1600,118211795779732),(1601,136903627808916),(1602,2040009),(1603,427876601364160520),(1604,563003286044188704),(1605,563003286043754525),(1607,1130504672546816052),(1609,1787969185918369801),(1610,138544975421525),(1611,9076798001594171441305),(1612,633902378359595187678180262087),(1613,633902378470248625024578281678),(1614,7564011834922329342097),(1615,88519209394236),(1616,1148557009375371469),(1617,562996688168656921),(1620,4132561604457372418052),(1621,56631426162767),(1622,999917878961823879),(1625,5172623582532897679568312717508646),(1626,563017030878896181),(1629,508960090515800137),(1631,436900846606229533),(1634,9408961008054606430392),(1635,1121518367436087494),(1638,9335178535360469500129),(1639,138552692973661),(1640,1148550411634352305),(1642,572019281995808830),(1644,508960090515644448),(1647,572010484694515741),(1652,572019281996005438),(1653,572019281996030017),(1657,7969822190145161560199),(1658,77380144655278989489971345),(1659,572010485164662857),(1660,14905541230836763295776),(1661,8523368657784918974599),(1662,707149264137109638),(1663,53332153073729),(1664,9076770979996407218326),(1665,1139543211976663092),(1666,1148557009576534173),(1668,1842020078028251140),(1670,563017579560869933),(1671,14430150857),(1672,122602056712224),(1673,123709353959572),(1674,1099002018566676628),(1675,508946894630887441),(1676,76774611649632621593542664),(1678,1819489987679600669),(1679,1013429777355940046),(1683,40878142403238240929875604352962658329),(1684,1098997070630109317),(1685,1121515068766961797),(1686,563003285104205849),(1687,238708374383042582),(1691,118761551708308),(1692,1112492474402897972),(1693,9445818456959444771017),(1695,972894630990553221),(1696,309514329740787404001386004512),(1697,72845455346594921403482248),(1698,9445881521099398504670),(1699,1013431976445870161),(1700,69825498677273),(1701,292763115857379348),(1706,9445881522749001597150),(1707,136904097587413),(1708,8302034751047790207121),(1709,53331616145440),(1710,864795044049289269),(1712,1139548161054449852),(1713,508967238280945737),(1716,9408979023553701331157),(1717,436884902144081945),(1718,140754468577468),(1719,1139479982473904156),(1720,1013422626637553797),(1721,213859374194732),(1723,77078356066362024941453337),(1724,36876001039406278252265522),(1725,572010484829126688),(1726,9076798002144061571207),(1728,1121518367436087431),(1730,68725987008541),(1731,1153060607325020308),(1732,328778717394550801),(1734,38388006589401038250483720),(1735,1139528917520589001),(1737,1139528917520195737),(1738,9335151503314123161757),(1742,563017027993190445),(1744,572025877320769606),(1745,8302034751047589240992),(1746,572025879736934462),(1747,69823350931481),(1751,8302007728900203028615),(1753,85771571437601),(1754,572019281995890735),(1755,69827377741871),(1759,140204713124028),(1760,19647000139804861551255560),(1764,950360687451996212),(1766,436884902144081949),(1769,53330676531260),(1770,69823350833169),(1772,436895898267099168),(1774,1153060609002578077),(1775,139104395993276),(1776,17114833137),(1778,9335137974914732498981),(1779,9408852906269715611783),(1782,9445881507353824854161),(1783,13429792697192867651637),(1785,3763397025106856566790),(1786,53330676514864),(1789,4612122903329531928601),(1791,8302007728900203085969),(1792,69827377619015),(1793,436891499951816733),(1794,4612235519709502054470),(1795,1144000075715584033),(1796,1842018980395655174),(1797,563003285440069692),(1798,123709689569481),(1799,562985691106377760),(1800,29139004497942),(1802,572025878662783005),(1803,563017029805056045),(1804,53332622778385),(1806,56629546967087),(1807,69824827367446),(1809,69824827367449),(1815,572019279445434393),(1817,1013428127953748101),(1818,572025879535558743),(1820,123709756711113),(1821,436878302859436054),(1822,1010278759882413210262051225629),(1824,69823350775825),(1825,1824011181775077452),(1827,3394583758416736583686),(1828,508960089911697440),(1829,1783478785128742988),(1830,572009384579162156),(1831,138003005079700),(1833,572025878663061551),(1834,1787975784061935633),(1836,9445881507353825304736),(1838,77380144799411771630887057),(1839,1139534415213011092),(1840,1139543210634780829),(1841,9408979023553500029150),(1842,508946894765039624),(1843,463918595274121235),(1845,436900846203641888),(1847,123315045791160495952724012),(1849,463918595878494230),(1850,4612194978516493901849),(1851,15053007084392475664460),(1852,56629546852399),(1853,563017029335531597),(1854,1144053407936053374),(1855,51682885550105),(1856,563017030140936269),(1860,38386900036986235108270105),(1861,37936372719621),(1863,9445818456959444689056),(1864,62127776063527),(1865,1139534415213011140),(1868,999917878961578119),(1869,4612235519711716933677),(1871,69826371051545),(1872,117106310848599),(1873,414377898519330841),(1874,123709689569425),(1875,139654889046108),(1876,53332622811168),(1877,9335137992517187469517),(1879,436884902009765913),(1880,1819479540909793286),(1882,2576175541549842782730036271595564),(1883,563003285440184340),(1884,14363033724),(1885,85770296336469),(1887,9445746397715736567965),(1891,18135842874295424141901830),(1892,77076142290419659933319322),(1894,9445818456959243444425),(1895,508967237542551600),(1897,490925348289355796),(1898,572025875709927444),(1899,2474706539524364112119894490103829),(1900,563003286044024861),(1901,314474553005990655443782287404),(1902,27203708975707365537128454),(1907,29017651170518961356374044),(1908,572004986935435337),(1909,1139547610023682263),(1910,47833118089236),(1911,572025877454987272),(1913,508942496047636505),(1914,572025876515299353),(1916,37782510923160765480796201),(1917,40878142403238241520247975905333608473),(1918,563003286044188737),(1919,508960088569380905),(1920,117111478493317),(1921,69824827506713),(1924,1098998720098902164),(1928,13745371881480),(1930,25692736177649662017519660),(1931,1013432526134952140),(1932,76472860093845647872565441),(1933,463918595744276548),(1935,9445854485756463734944),(1938,8043748807169063231641),(1939,69823350833181),(1940,7933059331129169125523),(1941,14363033721),(1942,69823350833177),(1943,572019281391910959),(1945,11073388584),(1946,117108525670452),(1947,1148557009576886497),(1948,69827377242135),(1950,436884902143983641),(1952,68726725238869),(1953,391853304118059033),(1954,88515048620080),(1956,328789163828871193),(1957,119988581060095081298673669),(1958,1035941177416278183),(1959,436896997912944672),(1960,972894631258988697),(1961,69827377856572),(1962,572025878662881333),(1963,9002839860471919697972),(1964,563003286044237856),(1965,563017029201076269),(1967,495452590168531017),(1968,139102583955577),(1972,4612235519709502054408),(1973,572025879736934465),(1976,68723436593188),(1977,572024229798355023),(1981,382843355748802585),(1982,69826370871355),(1986,360328106927792153),(1988,283753167957860360),(1989,508942496182009897),(1990,860249655597301801),(1992,238713322789208069),(1993,68726724976693),(1997,62129789599789),(1998,15053052131384536809517),(1999,508967237274173517),(2003,563017031214809165),(2004,52232104517700),(2008,1139540463197888669),(2010,67627347927078),(2011,572019281996005414),(2016,56631426015279),(2017,53332622876701),(2019,436895897461628957),(2020,74357719596934553157288071),(2024,391835709247488007),(2037,12839492374438441771036),(2038,68725584339004),(2039,2515254027570674695224633979879428),(2043,319778115947659271),(2044,10773132748769539981316),(2047,76473561164686140237529182),(2048,1646704),(2059,917576),(2069,4501505510174121058354),(2077,69825297096763),(2081,139100905013276),(2091,217707664891948)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2598594 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x368c257825b0925 0x18040ba800b0aee 0x35dc484400b8122 0x43c233408d85ce) (w 0x23407cc8b9121a 0x44048803d113a 0x227404380f8811b 0x23601e8011011a)) (q (w 0x3e645b84a108cd 0xf444e810f91f6 0x2452005c00b0022 0x4f604388b90ad2) (w 0x189a0e7c37d1795 0x2c2bb84af1c1a 0x2e048860102ea 0x9040bac7830d29))) (q (q (w 0x10c0488011011a 0x2bf40b9408d807a 0x8941168a3505ba 0xf40488043011a) (w 0x23600581ef0022 0x415a0e8c0111139 0xfdc72a8105051a 0x41648d88931796)) (q (w 0x2e14082808711f1 0x21e0f7822302ea 0x4161e583771211 0x7bc47c82e707ee) (w 0x4f401e80910016 0x180438f8043010e 0x74404685770016 0xcea043c03d0122)))) (q (q (q (w 0x5240b680fd06b2 0x1594409836506fa 0x21c47c845f1796 0x4430080430e46) (w 0x2342bb800b03de 0x10e01e809103a2 0x89411686770079 0x4400581ef0086)) (q (w 0xc47f89050122 0x3cc59889cc8017 0x1843d840118f06 0xdbc82b81011b82) (w 0xe2c10a88b51e7a 0x2da442140439d5e 0x1ee45ae882e810f 0x5b403081010f62))) (q (q (w 0x113c1c488b502e2 0x2462e28bf4811b 0xe2422781bf0119 0x2360fe8091116a) (w 0x1d0a005c00b11f9 0x1b44305413d8e3e 0x4747458a9082eb 0x134c1fc41d1846a)) (q (w 0x8fe00589010406 0x9060058c210549 0x80c1fc8cbf0745 0x242412085d91202) (w 0xf2c6b98807047e 0x37d4480423f879a 0xdf45aa42418716 0x2c480820307f2))))) (q (q (q (q (w 0x8fe11f82411212 0x90615f824511fd 0x124c1208e61116d 0x1ac42ec86051f86) (w 0xafc00588ff1842 0x2a120c9011212 0x23fc122c9090c72 0x8fc1204257857e)) (q (w 0x113c721423f8796 0xe4c3fc8c071dfa 0xf341e8820307f2 0x97a120c901047e) (w 0x19ec36c82331f82 0x17c616425b8e9e 0x220413684ed09c2 0xdf41cc8cf51776))) (q (q (w 0xb0c4778c6104b6 0x23e41e5890303a2 0x17044768c47116e 0x13cc533841a80bf) (w 0x87402f825b99a2 0x1d141e5876302ee 0xf462388b70b82 0x17e00588f90f1a)) (q (w 0x8cc65486f114e5 0x3fb43a9867b093e 0xa362e087591c16 0x3224603844f1c95) (w 0x23e214ac1fd17f2 0xa5614a829785ba 0x90402f82bb807a 0x2f7a02fc901047e)))) (q (q (q (w 0x1e0461086b10c7a 0x90624f87e0847f 0x170470585570ea5 0x2a146548544861b) (w 0x172c3f043158b82 0x17a19dc74f0e9a 0x41600188ff020a 0x111402a84211411)) (q (w 0x22a445088970d22 0x34ec2bd8bf90dda 0x32d41ca83e90c4a 0xf4482b87e10676) (w 0x142424a86c5079a 0x1bdc5c78105007a 0x124c3bc86af0e56 0x180438f87770e82))) (q (q (w 0x17c1e5885d0f16 0x41600188ff0016 0x2fe444f866b112d 0x18ac42d857b03de) (w 0x1d342e7867d0c4a 0x142424a86c50e9e 0x2e5401781f28677 0xbe34588f90cc2)) (q (w 0x227c16e866b0735 0xba1acc00b0f16 0x97c15882690462 0x1d8c19d837d06b6) (w 0x1ddc3a084930e56 0x18045c7890910ba 0xf2c1bb878b0e3e 0x414001800b11fe)))))) (q (q (q (q (q (w 0x2e3a017c03d00be 0x4163c5871f0c02 0xc017828511fe 0xbe00583cb00be) (w 0xbc02fc7bb1201 0x29c4601864a84bf 0x15042a286db0dbe 0x9a41368cb3064a)) (q (w 0x23b40e882c31776 0xf415d82858b82 0x194400542b18e3e 0x244c15889150677) (w 0x240a158c25f048a 0x2c621803d050a 0x1c7c15889010576 0xc52142c25f048a))) (q (q (w 0xa34192854508ea 0xb0c5dd826904da 0xac62e088ed03a2 0x240a18ac25f11f1) (w 0x17642e086190562 0x96c01e800b0d8a 0x1e342ec861d03de 0x240415d85c10016)) (q (w 0x97c1228285062a 0xa1612f824484b7 0x220434280a303e5 0x188c13482010462) (w 0x74416182b11776 0x170447686c51206 0x74662388b7076e 0x177c23b8b430b61)))) (q (q (q (w 0x186422088fb0bd2 0x1bdc26c817b0cb2 0x1abc6a28a7f12fa 0xbfc0bb880b03a2) (w 0x1e3463983df116e 0xf462388ed11f2 0x17043a2871f0016 0x19ba0bbc03d052a)) (q (w 0x136447c896b16f6 0x176438f800b0c32 0x181c24987710ede 0x24042e081770c0a) (w 0x96c017828500be 0x19ea02fc00311fe 0x8cc12b85c10732 0x240412b82bb007a))) (q (q (w 0x1d2a02fc05f04be 0x2a0bbc74f0526 0x1e2c336417b8706 0x124a0e8c6010e3e) (w 0x3a3c0e882a30566 0x2c3c583f703de 0xbc02f860107ca 0x18043e3402f9e56)) (q (w 0x16641bc890c83e7 0x96e300878b04af 0xd6412d866b116d 0x5ec6f08c4703e6) (w 0x2c300878b03a2 0x96e01788f883e7 0xbf420d81ef0ced 0x96c17f866b0762))))) (q (q (q (q (w 0x41401e81f3034e 0x23fc300878b03a2 0x2c02f8003005e 0x18043c587c6820b) (w 0x1e2c12b889e83a3 0x27b458f42578c02 0x95c4b583df05fe 0x2c3c5872303a2)) (q (w 0x5ec623817b007a 0x1dc163849283a3 0x166433588fb09fe 0x95e17f86010f16) (w 0x328c2f785770601 0xb7412b88b7021e 0x180438f825b12d6 0xf40e881a702f6))) (q (q (w 0xc00588ff020a 0x382a017c05f005e 0xe3c161839f0482 0x1b144808de11212) (w 0xbc16d82d10016 0x8fc484405f807a 0x3732082c00b00be 0x24244728d6f06fa)) (q (w 0x4141e586c50ec6 0x17e02f800b1202 0x188c27b84db1cdd 0x215c18683ed180e) (w 0x1fe43da87fb1076 0x17c48085c1184a 0xf417282d105b6 0x17e017800b0d8a)))) (q (q (q (w 0x14fc1928c0304d5 0x39e436f8eb71cf6 0x170447686491f6a 0x20aa082c2af0552) (w 0x301c3118bdb09c2 0x4143fc8c150402 0x2c3628903051a 0xf4604802f1846)) (q (w 0x17c12282bb0b82 0x17e19d8f2b1202 0x22045d1805507b5 0xb9430087450f16) (w 0x17c0bd83e5007a 0xbe795800b005e 0x43a02ac1d103e5 0x69c47c8c7304ae))) (q (q (w 0xf402a846d052e 0x17c00188ff0c02 0x23ea017c00b005e 0xc00588ff0b32) (w 0xbe47e802f00be 0x6fa01ec3cd1085 0x113c5fd8d5b16d2 0x1dc55d805583fa)) (q (w 0x34a429b405f83fa 0x1764082c5671afa 0x23e447d820319b2 0x15d429689051202) (w 0x5ee39187a90e1a 0x1c7c64b8d7d0065 0x5ea019c5750a5a 0x4120bdc02f0e3e))))))) (q (q (q (q (q (q (w 0x1c7c66c85d902fa 0x80c01785750a5a 0x241448088f911f6 0x5ee017807b02f6) (w 0x1df461c86971f3d 0x1cec3a283cb07d6 0x20ba0d3c5d90b3e 0x5245a9856d0d5a)) (q (w 0x3f431a8c4483a3 0xdf41dc81d102da 0x1c8c6ad81a71ad6 0x1b4031859f0e1a) (w 0x14b466c85d90342 0x13ac47c871f005e 0x1b5c5d88901120a 0x240447c88fb113a))) (q (q (w 0x10320d3c17b120a 0x7ce220847314ba 0x22a0bdc17b1139 0x24243a48c550d7a) (w 0x13ac5d88903034e 0x22e482817b042a 0x23ea0bdca1316b5 0x22e47c89010116)) (q (w 0x22e0458d0f005d 0x352c0b6814b0595 0x5b40b9814f00da 0x8fe38f8d68834f) (w 0xe5476c85c90999 0x3d34029856c8483 0x314c0f9817e848b 0x14e40b881730342)))) (q (q (q (w 0x5fe017852d0e3e 0x2dc450c8e33001d 0x15bc2968de7113a 0x326a0f9c08b005e) (w 0x2423542578f0a 0x25e212dc575192e 0x227448485750f0a 0x96c44e425f8a5a)) (q (w 0x96e0f9871f005e 0x10840c884b5133d 0x28640ac8a810d12 0x242b38441099e) (w 0x22744d98575192e 0x1c7c482890111f6 0xbc12d83e50a5a 0xe9444e425b83e6))) (q (q (w 0x1b020f9c1f304b6 0x96e17d82f312d6 0x11ac7a6804d0d7d 0x91402586be809b) (w 0x135a122c04d0ada 0xb3c1818ecf0a36 0x14c027804b0d7e 0x14b438f84650ada)) (q (w 0x15a027c343005e 0x5e447c40578f1e 0x3242678e631212 0x15bc29686630e3e) (w 0x241401781f30116 0x17b468a417991f6 0x15bc6f3817913ce 0x5e6017852d0116))))) (q (q (q (q (w 0x95e0bc82571211 0x74424585a31029 0x6452a8091089e 0x2a040fe838908f6) (w 0x14b438f890109d6 0x11ac01c8441005e 0x24044ca88b684d3 0x2440808144850b)) (q (w 0x2054227838902e2 0x24040a2c54d03fa 0x95c134856d0292 0x7cc38f802f0a5a) (w 0x355212bc90511f6 0x1c7c484870d0f0a 0xa36017817904d3 0x29540d0806d03a1))) (q (q (w 0x1c7c0fe8145089e 0x2404275802f0a5a 0xa340f982570966 0x22da0d0c8fb120a) (w 0x1e3c0a48ebf1c22 0xbc0d089a70ade 0x171a0d0c1f302f2 0x262a0e8c5ed025e)) (q (w 0x1c7c12d804d048a 0x1361a1802f0a5a 0x133c1d8896b1819 0x8f42b68337191e) (w 0x13c007815d0286 0x14b438f81d1009a 0xd0c02b81f302c2 0x240401781790342)))) (q (q (q (w 0x5e40d0834300ae 0x343c47d8905005e 0x902026c419005e 0x10e4727404f841e) (w 0x21e30a808680af 0x16520aec5d70c45 0x27f422d41798686 0x15c469f819f13d2)) (q (w 0x13620b804c833f 0x374c1e683d1010d 0x23ec47c838f0406 0x68611f8908810f) (w 0x74613b8a731f25 0x2d7c4828f8d11f1 0x242439d8d930066 0x58412f804d005e))) (q (q (w 0x15d46be8c9708d6 0x21c017852d0e3e 0xcc374854a83e7 0x159c0ac800f0272) (w 0x1c7c29685751afa 0x23ec4db88808067 0xcc4b580a1120a 0x564007844103e6)) (q (w 0x14b42ba8d7d0ace 0xbc64b84d1009a 0xbc03d89010e3e 0x5244b6816e8067) (w 0x11045c387110ada 0x227453e84eb00ee 0xbc296890511f6 0xcc480804d0e3e)))))) (q (q (q (q (q (w 0x28ca019c02f1a1e 0xbd421740a18e22 0x4e6019802f0aea 0x13ac47c8215170d) (w 0x241447d889d04d2 0x306c0f9c52d0e3e 0x4e4026802f0066 0x23444e40339202)) (q (w 0x13409c8033120a 0x370453a40339202 0x53c2aa413980ee 0x29d445a81710202) (w 0x684019423d80ee 0xbd4007423f805e 0x15d42b38d7d02b2 0x2274017852d0e3e))) (q (q (w 0x23ec02f804c8483 0xcc330823f0482 0x2d4c53487b08067 0xb6c82b81110202) (w 0x8547578d6b06de 0xce0198900847f 0x11042108a811209 0x1c7c0178c971022)) (q (w 0x134019802f03e6 0x68647d802f0342 0x7ce2b88d7d0a8d 0xbc296871f0342) (w 0x15d408241a18066 0x1c7c2f6852d113a 0x207a082c033005e 0x226c0bf42458fa2)))) (q (q (q (w 0x1dc0fe80550002 0x6840198105009a 0x1c7c0f9410591f6 0xf4455b417f8a5a) (w 0x20ac63483f907ee 0x113c62a8d5b0916 0x5fc08241a196d2 0xce4808033005e)) (q (w 0x1dc210859102dd 0x5240268241150e 0xcc0648441134e 0x343c47d802f0e3e) (w 0x15d444e4033805e 0x80c117404d805e 0x240448488f91942 0x124c30085d9005e))) (q (q (w 0x32601986070c0a 0x196a082ca23005d 0x21d40c8417f8f0a 0x23c11381f39782) (w 0x244d78e191126 0x3240bf894d115e 0x18042ec802f009a 0x7f4117404d8066)) (q (w 0x24044848ca10193 0x124c30085d9005e 0x13401986070c0a 0x227c47088aa809b) (w 0x284c6404241914e 0x21e043890084af 0x13423680330c02 0x1804688890084b7))))) (q (q (q (q (w 0x4fc01a425f8066 0x7dc44088b7011e 0x13ac2ba825f0402 0x2404482889d1366) (w 0x181c300802f0a5a 0x96c1f280330c0a 0x36cc04781f284bf 0x24020f9c57503de)) (q (w 0xcc30085d90192 0xda12fc25f0193 0x15d4004848d03e6 0x1764017889d1366) (w 0xcc300890107ca 0x113c02d8370806f 0xa140fe834f1ab6 0x24040e48881006e))) (q (q (w 0x124c24a86010bb2 0x11b401986070c0a 0x97c3c68305009a 0x1854421403784b6) (w 0xe3c6e983d1079a 0x13464588b8809b 0x4040a78162809b 0x58e0fe817302e2)) (q (w 0x18042ec80c90481 0xbc019803713de 0x5e444b40c9882e 0x17644558cd903ee) (w 0xbc01b803313de 0x176411740378192 0xdc064c1fd0066 0xcc3008901082e)))) (q (q (q (w 0x29d407e8256806f 0x14b42ba84be82f3 0xcc3028607005e 0xecc64e41c9913a) (w 0x8be43c88971e6a 0x124a064c0c90391 0xcc30386050106 0x7260648083805e)) (q (w 0x176424a8f250099 0xcc30386050926 0x31a41fc404d805e 0x13444f4241871e) (w 0x20ac42b8def0482 0x32436284950fee 0x136c30386050926 0xdc30e85b50c42))) (q (q (w 0x1360e480330bb2 0x14b42ba84f5116d 0xcc2ec8c8b005e 0x9c02b83b48483) (w 0x37402480bd012e 0xd3c1108027814a 0x90444b88790612 0x322c26c84ed009a)) (q (w 0x176438f802f0c42 0xcc30386050926 0x72401b80c908da 0x9f463b8ac6809b) (w 0x29409a81cb1302 0x80c44188b90a1a 0x7bc2498e1903ee 0x90c44f40578bb2)))))))) (q (q (q (q (q (q (q (w 0x13d4583405780ae 0x25e017852d0aea 0x14341848027069d 0x38640fb8879112e) (w 0x1340f78057012e 0x11b430085d90e3e 0x124c0648ca1006e 0xbc01986070c0a)) (q (w 0x17240bd8896804f 0x24244f785d90c3a 0x124c0648ca1004e 0xbc01986070c0a) (w 0x7dc117889e809b 0x1340f782430402 0x1804017802713de 0xcc30386050926))) (q (q (w 0x9c0fe8178804f 0xcc3028607005e 0xcc3008901006e 0x22bc6c788a0804f) (w 0x14b4082892a806f 0x181c3028493005e 0x15d420e80270066 0x1814249802f006e)) (q (w 0x21c01380330c0e 0x107401986010116 0x13601986010116 0xb4c02bc02711f5) (w 0x2f633088a0810f 0x3a026c0870099 0x15c0498bc11e02 0xbc2ba8009135e)))) (q (q (q (w 0x24aa026c04d113a 0x124c296807b1446 0x9c01986070c0a 0x22ea043c02f0aea) (w 0x124c2ec8f511916 0x9c01986070c0a 0x21c064c02f0aea 0x22aa043c02f00f6)) (q (w 0xdc44f838f1796 0x124c013804d010e 0xbc01986070c0a 0xdc01380bc806f) (w 0x9c07a4037810e 0xde017803702fe 0xbc01b807b0191 0xdc68788a0806f))) (q (q (w 0x140a01bc02f004e 0x12c007404d8406 0x3ca409f8d010906 0x21e444b8507033e) (w 0x8040fb85710856 0xbc01b80971142 0x181c30284930e3e 0x281a01bc0270066)) (q (w 0x2284025c5710856 0xbc296803713de 0xcc30386050926 0xb4c0454037804e) (w 0x3f40b6814918b2 0x15c430080370a92 0x181c30284930856 0x21e02b802f0066))))) (q (q (q (q (w 0xb9c4958ca1124d 0xbc11f8043071e 0x181c3028493121a 0x343c0198037004e) (w 0x36a021c02f010e 0x884052805b0092 0x265422788bb02c6 0xe24181817f1256)) (q (w 0x1814249890506d6 0x136401380430c0e 0x176401780370c42 0xbc68784170066) (w 0x2340bf892a8093 0x9c0248043120a 0x3b22043c02f006e 0x1bfc0e381c3076a))) (q (q (w 0x2a401684b10dee 0x1c44509868304ae 0x1814249871f005e 0x265445d80330c0e) (w 0x188426c80870106 0xdc01980270bb2 0xbc68780490086 0x9c0258056804f)) (q (w 0xbc296803703fa 0xcc30386050926 0x9e01986011202 0x24ea016c5eb1239) (w 0x9c66c85eb058a 0xb60138cd9005a 0xb448b8b2b12b5 0x17ac49d402d804e)))) (q (q (q (w 0x293470b8a728067 0x10e013890a806f 0x3a40cd40498636 0xf2c05881ed03d6) (w 0xc0c0da8acf0097 0x122c1b587d5011e 0x237c6ad8dd90c42 0x25644ad83bb0bd6)) (q (w 0x183c0138049126a 0x26bc0d4859d0922 0x24ea016c02d043a 0x13ac18d802717fe) (w 0x24d40ea895a80af 0xb6013802d00ae 0x231202bc0c31275 0x188a041c95b063a))) (q (q (w 0x13ac18d802700ae 0xb60168087920a 0xb4458831b1155 0x17ac021402d804e) (w 0x9c2f5895a8117 0x56409280fa812f 0x27c00780a98a6a 0x38405d80a30506)) (q (w 0x245c18180b901be 0xdac047821b1656 0x256c04b862109b2 0x2a414140b1804e) (w 0x9fc05d80a3001e 0xeec05c80df01c2 0x2c445540a38606 0xb424980870092)))))) (q (q (q (q (q (w 0x9c520892c805b 0x9c2f5892c8153 0x6d402580de8163 0x24344d783bb0606) (w 0x170449588df0952 0x86c3ea80b10c3a 0x2a41b58bc3011e 0x2f5c493860f0a2a)) (q (w 0x12e0d48027125a 0x24ac13a80a31219 0x86c058861d0b82 0x2a426c836b011e) (w 0x12c24884b31056 0x24b45eb89271c92 0x49c012404b804e 0x228402580a39176))) (q (q (w 0x9c016891f125a 0x9c125893a805b 0x2a60168a290097 0x188426d84751769) (w 0x2ee12589348173 0x1aca054c02d0152 0x2f648f8927022a 0x245a016c02d0152)) (q (w 0x86c07083031656 0x13641b5808f014a 0x22ac4ad80970c42 0x12601680270092) (w 0x2ec0248a290096 0x9d448640498092 0x86c41580e10606 0xdac26f808f014a)))) (q (q (q (w 0x2f5c058862109b2 0x24b449380bd1142 0x12540138049123e 0x126043802d805a) (w 0x247c4968cdf1175 0x9c01680490097 0x1263cc862c805b 0x31bc1e78c1107ed)) (q (w 0x11343e140879056 0xc9c36e86e114be 0xfe4704853d050e 0x1874043838b1a96) (w 0x136c41588690916 0x21e6ec8bd70c42 0x61c0e38c37083d 0x23c6a1809f141a))) (q (q (w 0xc1410e80491126 0x23e404bc6c5135e 0x22ba052c62109b2 0x21c052889f03b2) (w 0x187427684db081e 0xb4362808b0c42 0x71c0c340a58086 0x258c1e58a0d036a)) (q (w 0x243c4d780491272 0xc1c070809f1656 0x13b4443808f0436 0x228c2f5862109b2) (w 0x27e0168043014a 0x27a052c5eb0171 0xda04fc8fb054e 0xde2ee85e70e5a))))) (q (q (q (q (w 0x37c6368167083d 0xc1c054c2270f32 0x22e44e788c9011e 0x136c207889710f6) (w 0x187404384d909da 0x10c0458621148e 0x21e04f802d0d8a 0x15c72384db0c45)) (q (w 0x1b40318dd9014a 0x9c0438b4d02e6 0x9c0194087813e 0x24ec41c88bc8067) (w 0x26bc054408b804e 0x23c183808b121e 0x188426c84ed110e 0x24ec70a89390066))) (q (q (w 0x264a019c8bd004e 0x2d3471d817300da 0x24ec45e80331146 0x27c0168027010e) (w 0xb6013809f0096 0x106448140338406 0x6d41e58ce90097 0x410c4828c2b1102)) (q (w 0x17040d488f91212 0xcc4d9802d0c26 0x12466740878086 0x126043803311f2) (w 0x23e418287d9012d 0x186426c84ed0372 0x10c0f789b30bd6 0x2274019802d0092)))) (q (q (q (w 0x23f401681fd11f6 0x10c4016c02d160e 0x6ac5f140338e46 0x21e59588f88093) (w 0x832045cb771ac5 0x278c3f582df0466 0x16fc045869f0cf2 0x237c30c8f2f0b66)) (q (w 0x21c1dd84eb0bd6 0x10c019863f005a 0x754484408b8e16 0x23ec48280430116) (w 0x15c70386228117 0x30741c2851680af 0x33dc29886db0a46 0x170c08d81bd14a2))) (q (q (w 0x15c31f88b709d6 0x154c019808b09d6 0x9c0418027005a 0x28c49640338116) (w 0xce013808b0066 0x1b144848c371bb9 0x1b7c240405791f2 0x235c01b81691542)) (q (w 0x240c02b872d0b82 0xcc3288b2b0d8a 0x111459640378086 0x278a02bcf730d4a) (w 0x23ea041cb2301c6 0x22e5548037806e 0x3f1c4ae8c410c9d 0x2cac36288cb188e))))))) (q (q (q (q (q (q (w 0x23e0138033006e 0x1ecc2988de51211 0xa3c47c8c470a8a 0xdc045808f116e) (w 0x10a425e40338066 0x217c11a8a73103a 0x9dc7c98def1ee2 0xde2da85c50e5a)) (q (w 0x241c48581e51139 0x1cec51688d48117 0x242c047c37b0efe 0x27e1b988fa812f) (w 0x28e2f386a50ed9 0x29622c843f1045 0x261c1bd86050521 0x1a4c58240a98d62))) (q (q (w 0x36fc3bf88d50eb6 0x1c6c329898706f6 0x16b2054c0a90e06 0x36078800d1a1e) (w 0x241a058c34112c1 0x85401e40b9834a 0x24b201ecdfb07a2 0x194c7aa8aa50162)) (q (w 0x2c2464180fd0ae6 0xd3401e40b19aae 0x171448380b1123e 0x23f201ec0b90b82) (w 0xf42e080b19a1e 0x2ee58088b0807b 0x320c21b88d51eaa 0xf46678d571612)))) (q (q (q (w 0xf63a285c9120e 0x28c5028c1f0c41 0x28e2f5821507aa 0x2f6107838d1795) (w 0x2552061c3c3048d 0x254c05c808f06c2 0x241c3298951007a 0x24ea064c9070cbe)) (q (w 0x320c47e40db811e 0x24aa06ec90701fa 0x4d44578aa51a1e 0x17f206fc9391906) (w 0x320c04780bb154a 0x22aa05dc1a901b6 0x6a46c983610146 0x24d2051c0df0176))) (q (q (w 0x37c05d80a306c2 0x256405e88c88147 0x2f44ad40bb8146 0x20e446240bd9196) (w 0xf9405480bd06c2 0x2e406e80a30176 0xf60648907007a 0x24141b080971929)) (q (w 0x197c48380b9007a 0x34ac006403d920e 0x194c29685731906 0x3b3458c400d8e36) (w 0x28e41f80978f3a 0x2ee2b0879d11b6 0x18942638415077d 0x2f63c382e90c02))))) (q (q (q (q (w 0x2402064c7871cb1 0xf941a940db807a 0x2e5206fcb8301bb 0x28b42538b670186) (w 0x29c2498d710d1a 0x2e0c06f821f11b6 0x6942bc87931dd6 0x3dac45540a781b6)) (q (w 0x3861c78da70187 0x3844548e2f12a1 0x3bcc4ad40e18ca6 0x15e432980bc81d3) (w 0x2f407488b0817b 0x242432f80e1071e 0x2412070c0db014e 0x194c074c9031ed6))) (q (q (w 0x15e406440bb8176 0x38410f80bb1216 0x2ee06d80a71212 0x7bc485838f1561) (w 0x124c28482c10c5e 0x15e42b0879d012e 0xe3c6d3889c8193 0x38405e890a81c3)) (q (w 0x24c1f740c98192 0x6440ad8cfc81c3 0x3840568689031e 0x2ec064821f06a2) (w 0x29c48480db0af2 0x2b600688fc814f 0xa0c36182f90ce1 0x33346ae830b0e7e)))) (q (q (q (w 0x124c343850904e2 0x2a438186530ac2 0x2e0a054ceeb0f26 0x24041f2890906a6) (w 0x18945e280a28177 0x15e43c38601017a 0x225c77a88ca8147 0x240405180bb0b9e)) (q (w 0x29c01e80ad034a 0x142464f862e815b 0x25c054849310aa 0x15fc1f285610f3a) (w 0xb9c2d740979202 0x25c45b838d120a 0x69448080a31216 0x241c01e80a7015a))) (q (q (w 0x25e4c28d36807b 0x3aac0d6865d0925 0x275448640a78f2e 0x227c48b85d91a1e) (w 0x30a2054cd571226 0x2c2400680a90f2a 0x2c82054c65f007a 0x23ea056c11500b2)) (q (w 0x2b447e40bb80b2 0x240444e81a50152 0x3f468780ba8153 0x694480889d1906) (w 0x2ee1cc86ea815b 0x2a40568ccf1201 0x242c68288b68153 0x11142268edc815b)))))) (q (q (q (q (q (w 0x860108428817b 0x347a054c0a9120d 0x123a064c5fb0bfe 0x105420440db8d42) (w 0x321453a88fa81c3 0x345a688b703e2 0xeec5b340f1913a 0x17fc24980f1044a)) (q (w 0x1c0c5c18eeb01c2 0x3863d085790ca6 0x24240068ebb11f9 0x2a448380b901c2) (w 0x242c057890481e3 0x242407883af0bb2 0x28c2bc865301c2 0x2a605480b9120e))) (q (q (w 0x199444f8a751219 0x3445c8b4d03e2 0x4540b9400d913e 0x3c66ab80af921e) (w 0x1c407880c9015d 0x340688883075a 0x227c2bc860f1332 0xf405488f8801b)) (q (w 0x211a054c9070cbe 0x1e8c04240af8f46 0xf447c40858af6 0xf6054890700a2) (w 0x1fd2054c05111f1 0x9b2068c3870732 0x108c53940f1982a 0x15042a2874b0a46)))) (q (q (q (w 0x15bc06480a681eb 0x3ee0948688814f 0x564506868902d5 0x1e3424641058baa) (w 0x49e2bd8dae8237 0x9b2094c38f1321 0x23f209fc24d080a 0x45402c41678ae6)) (q (w 0x240447d889d02ce 0x59e48385790172 0x349a0b4cf7d1751 0x14b4275871b03fa) (w 0xd043bf85aa82d7 0x5ee08a88fc82f3 0x2274482816b00b2 0x23ec0b389070172))) (q (q (w 0x23f453588f882d7 0x2e440648a2a82ff 0x24040648d56830f 0x320c8c90702d6) (w 0x241c0708e2f0e8a 0x38406f891c801b 0x24044828907001a 0x2cd2006c16b0172)) (q (w 0x22dc11286290bb2 0x242c34c88fd188e 0x5fc32987a11206 0x24040068909120a) (w 0x241c0b58167007a 0x2402006c89d0322 0x100431440df82d6 0x5f42b189e506a6))))) (q (q (q (q (w 0x37c32986010f0e 0x241c0b380b9001a 0x242c6758902801b 0x37e48080a90ca6) (w 0x18a2070c1291211 0xf547a28ce90bb2 0x384173857f0f26 0x37c05488cd1216)) (q (w 0xf4483800d0172 0x65405440df920a 0x2db447c40e19202 0x158c1e5813d1212) (w 0x384300878702fa 0x2414028857f0ca6 0x241c006803d01be 0x241c33288fb0172))) (q (q (w 0x2df2006c9070cbe 0x17dc5ab403d8d8a 0x115c0308ff681bf 0x264446e874c81c3) (w 0xc1408d41298e5a 0x25ac1fd8b0e8237 0x59e3c78332827b 0x161440488531cb9)) (q (w 0x23fa0b5c2290f16 0x57c44e417d801a 0x646054889c82ff 0x53468487b11c79) (w 0x5ba0a6c10b02a6 0x3447d807702aa 0x54e48381a5021a 0x241a028c0511139)))) (q (q (q (w 0x45a0a9c1530322 0x54c48381a505ce 0x54e45b81c1120a 0x25244928a5b0a39) (w 0x2e400688ff0ca6 0x20dc0564195920e 0x1c1c0d488fb1202 0x3447f81531212)) (q (w 0x70447c8195120e 0x2b440b8938815b 0x241400688ff057e 0x13ac10a8d7a815b) (w 0x27c2f288e0832b 0x34480890711fe 0x73c6df409f815a 0x8540ca89550337))) (q (q (w 0x65632981a30ca6 0x24b20cfc44914f9 0x8542ed86650336 0xae20cdc195033e) (w 0x6540cf819b0cca 0x27c483800d11fe 0x240448480ad02c2 0xb9c5188900832b)) (q (w 0x361a0cdc0ad013e 0x228449681350efe 0xafc2c3819b0cca 0x241c47f819502a6) (w 0x19cc36a4195801a 0x20dc275890b130e 0x241c47f80b7032a 0x34480809f05ce))))))))) (q (q (q (q (q (q (q (q (w 0x3ae204fc909015a 0x27e482809f001a 0x6a4484904309f5 0x374483809f02a6) (w 0x24240d28b0d02c2 0xafc47e8907013e 0xd4a056c00d11fe 0x1aec0d28051026a)) (q (w 0x2b447e8909161a 0x3447f82bf013e 0x23ea028c153120e 0x199405c817d14b6) (w 0x3bfa04fc901120e 0x27c44e40ad871e 0x14204fc9070152 0x240405c809f015a))) (q (q (w 0x13a4466409f920a 0x54478888808153 0x160c3d0890b07fa 0xff47328882815b) (w 0x2a4056891d0f0e 0x23342c180770892 0x54c00688ff11f6 0x2d448380b9013e)) (q (w 0x1322054c0b900a2 0x160c7848a130e4e 0x87c55781990e0e 0x2aac43c40ad826a) (w 0x30c458878707fa 0x2d60c8838f0b06 0x233405a87070159 0x241c02880b90152)))) (q (q (q (w 0x241c3328153013e 0x1f2a054c8fd120a 0x267405440ad83f6 0x241c0be88cd11f6) (w 0x242a05ac9070322 0x23e4112858d01be 0x2d40288153119a 0x2d60be809f120e)) (q (w 0x5f405a80ad0151 0x1445bc80b48153 0x2202006c00d11fe 0x242c3c38a6507fa) (w 0x2a4006838f1556 0x2e404f8153120e 0xf448280b500a2 0xd24433400d920e))) (q (q (w 0x14615a864a807b 0x31d204fc0471755 0x179c3b340a98512 0x28a448240ad8d3e) (w 0x11ea05bc90b016b 0x230a061c44d00c6 0x44408087f51926 0x69c2c9837f05b2)) (q (w 0x3761ea8ab1145e 0x240206fc44b0789 0x29205bc89d016e 0x2d4c33c4153808a) (w 0x2fdc34f873314da 0x7743b6876b153e 0x6464ef817d83b6 0x2920cac10d08cd))))) (q (q (q (q (w 0x31ec11e814f0d3e 0x1edc04f826a814b 0x1d3c3fc8325103a 0x3e241b1409f9812) (w 0x9c152419b85aa 0x5320d1c909001a 0x43471d817300da 0x68e0d180b6829b)) (q (w 0x9c0d181550289 0xb320d1c00d016e 0x9c4a08b691e9e 0x7f40068959016e) (w 0x9c0d1894102ca 0x23fa0b2c00d016e 0x5720d1c00d004e 0x11242ac814d0036))) (q (q (w 0x14e40d18a5509d6 0x340b280b70016 0x4c4ac414d83fa 0x9c005814d1282) (w 0x1ee20a6c00d016e 0x52c245882f1e96 0x16d45b481450712 0x7f427580c314aa)) (q (w 0x11243b040c39282 0x2dc013814d0186 0x2de480800d02ca 0x30e22184dd1899) (w 0x2a8a05bc0b71139 0x6451d41458b6a 0x1eba0a6c47b0033 0x5b40b8810100c6)))) (q (q (q (w 0x1c84481415d8a9a 0x3f472f890882cb 0x5740a98172834f 0x22020a9c4dd08e6) (w 0x5762b7879b07ce 0x3a4c0ae84211a2d 0x242a0d5c8f902bb 0x4544ef8a7502fa)) (q (w 0x23fc05b81ab11fa 0x110468041ab8096 0xb9c0fd8138835b 0x4e6484804b0356) (w 0x5cc0b6845d0fe9 0x3f469b41ab8c12 0x183456c81ab036b 0x242c2b7852d0e5a))) (q (q (w 0x2b2c04080d88373 0x15bc4408303012e 0x7c40b288b70a5a 0x6e40f788f903f2) (w 0x20647f81b903f6 0x204306817b0355 0x4e43968ad9016e 0x2b9c10240979216)) (q (w 0x18240f187ff05da 0x23f43968ad9022a 0x25c04081f90c1a 0x7ec09c872d016e) (w 0x2a1a040c90b012e 0x152c21086e7035a 0x25e2b7852d0a92 0x52404b80a51275)))))) (q (q (q (q (q (w 0x29d40b880fd022a 0x6d40b740a580ee 0x2940be852d00ee 0x4e404080b70ade) (w 0xc8c2d040d99216 0x2eac02385d304d6 0x206441687b11092 0x40403b87f50ff2)) (q (w 0xf5c0eb836c8357 0x1cb41c3831117ee 0x2b640d5809e835b 0x27e08080771ed2) (w 0x5f42a6816f035a 0x6540cd81918322 0x1dc05b860f0e5a 0x37cc7c88b528357))) (q (q (w 0x3aa0dac14f0fea 0x2bcc11a8e9116a6 0x1f140da82d51e92 0x2ec30481dd03a6) (w 0x24ec68c811512d2 0x2dc05280d90356 0x29604080770272 0x108454381531f09)) (q (w 0x3e4c11886730986 0x24bc04f86331ee2 0x24fc45a8a75022a 0x1cb40ca819b0322) (w 0x20403b80a5128e 0x20609c80b70c1e 0x53c03683670f7d 0x43470881730296)))) (q (q (q (w 0x18c0368858813f 0x1240d3806382e6 0x29606e8699013e 0x2ee5e48b730659) (w 0x232444980c91ab1 0x2ec07e810d1cbe 0x3e6c05484d909de 0x5ca06cc56f0d32)) (q (w 0x1ccc3238473017a 0x36d430684e50db2 0x45403140bd8d32 0x29404f88fd0092) (w 0x18e05e80dd0d32 0x2a406c817b0175 0x2dc47f869900c6 0x2ea432440638102))) (q (q (w 0x11345d5409f8c8e 0x27a05ec7b7014b 0x12419486e10622 0x20ac40683a0813f) (w 0x139436e87330652 0x9e46da860d09ba 0x34da06cc699013e 0x2ea06ec56f0a5a)) (q (w 0x1a6406c80a98152 0x45406e88fc8177 0x7c447f80bb01fa 0x20405b806303f6) (w 0x37c6d240639216 0x18c05dc90b16ae 0x18e04080b70c1e 0x52447e809711fd))))) (q (q (q (q (w 0x29d40b880fd022a 0x124433409780ee 0x2a634c80a881b3 0x277c0b781a711f9) (w 0x1dc04b817d11fe 0x2ec03180b71216 0x68c04080b70c1e 0x11b4034890a80c7)) (q (w 0x1b7c14e4081801a 0x2060408062812f 0x28ec4178b9f08f1 0x340018f69016f) (w 0x139433a81748177 0xc05d80b70e62 0x2fa400680c300ee 0x1b7c14e80ba81bb))) (q (q (w 0x39fc7398ae10bea 0x2a05dc44902a2 0x3403180811d42 0x2ba404b8e7281bf) (w 0x25bc194409782a2 0x4e603b842481d7 0x404088876301b9 0x18c06f804b0272)) (q (w 0x153405d40818102 0x18c7338be902a2 0x18e482808101be 0x2060b98f3902dd) (w 0x2c8c4f18e1d1711 0x10444688da11daa 0x2da05dc6090892 0x2ec41781110c3e)))) (q (q (q (w 0x112420888d11b42 0x2f444f140b79cce 0x1eac59a869f01b6 0x35e206ec6090ff6) (w 0x258c75a85f90622 0x36c59a40df8e5a 0x14ec06f83d71c9a 0x2b644c88f531fda)) (q (w 0x3c5437240db8e5a 0xc84473882d00ca 0x37406d838701a2 0x25a43968ad90c1a) (w 0x18e031889c80cb 0x240a021c04311fd 0x36e03180d18ca2 0x37e4ae80271289))) (q (q (w 0x269209ccc410cad 0x258c2da84b9056e 0x352454d8e81166a 0x23f20a5c72d0bd6) (w 0x9c48841538066 0x10c0064175923a 0x7f44bd817082f7 0x5f60a887610bca)) (q (w 0x2e220c8c41700c5 0x211a0cac6a707b2 0x2920d1c7a3044a 0x1fd440e87b71926) (w 0x2f640e80bc814b 0x2532052c0a50ff1 0x3b4c07541a791a6 0x14435540eb8732))))))) (q (q (q (q (q (q (w 0x2be436f85270982 0x399c2248b471ce6 0x6ae5e48be280a3 0x6d61198bc91e91) (w 0x6e65f181dd2075 0x219c0b78a7508ce 0x1dc09f81b5089a 0x2f9a0e1ca7503f6)) (q (w 0x71e43383290dc2 0x291474582390041 0x6cc60a881d1e92 0x29d459f8385072e) (w 0x1dc0b781b5038e 0x6e45438c4d092e 0x6d409f81c714ea 0x860e1807702de))) (q (q (w 0x2eac27c8feb11d9 0x21245228e8b0f62 0xfb43fa881d1076 0x5c51b8c0507fe) (w 0x313454384970042 0x71c02c8a750386 0x1dc0b781b5027e 0x1b1402180770102)) (q (w 0x64406d8063001a 0x4fc46f80a48043 0x2eec078405980ee 0x1d9c29586e481e3) (w 0xbc413686450c86 0x113421f80070ffe 0x3c439a8311022a 0x1dc0888101027e)))) (q (q (q (w 0x44408a805881e3 0x14ac81540598202 0x1c1eb8bf718be 0x1e39a8311089a) (w 0x53c5fb85a70f55 0x1c6268a87092e 0x44408a8171014a 0x1e03b813f0202)) (q (w 0x45403b80bd0ff1 0x2a1a052c1010222 0x17c42fc8c4d0be6 0x1c0fc8bf701e2) (w 0x4fc05286c500b2 0x77c643400780ee 0x2eac32287690ece 0x169c193881f0dba))) (q (q (w 0x3d2458d826b0512 0x44408a80070466 0xdfc6d3400780ee 0x8cc16d8f4880b3) (w 0x4fc0038059014a 0x4e406f400780ee 0x1b1447f802702ea 0x253c02f8059801a)) (q (w 0x9c465893b0346 0x43408a88ff02ea 0x9b202fc00d000e 0x1dc0528bbb05a2) (w 0x2962052c1010222 0x44402f80a506fe 0x1644b7832680bf 0x2cbc7a482db0512))))) (q (q (q (q (w 0x84003805f0466 0x64403b80db00c6 0x844170862a800f 0x305c2db81a703de) (w 0x23442f1848b016e 0x176426c80030d8a 0x12b40f084970426 0x860068449189a)) (q (w 0x1b14010815100a1 0x18c06d8191000e 0x31fc735882a800f 0x2272010ce0317aa) (w 0x83c0104007800e 0x278c3098c508043 0x1cb47b985b518de 0xf3c0db812880a3))) (q (q (w 0xf4c05d882b00a2 0x10446d088d11322 0xe3c00680030892 0x2a2c00d839080a3) (w 0xc2248b471ce6 0xe4455a401b801a 0x1124560832900b3 0x19ea02fc00d0006)) (q (w 0x112400e8ec700b2 0x17c072800d0006 0x31c23b40638036 0x28fa052c4e30b8a) (w 0x4a205bc72d1eb6 0x104446880bb0362 0x2ee1c7800d0006 0x157a01bc0371811)))) (q (q (q (w 0x350456a8e011e72 0x394c2f18e35006e 0x1fe205ec00d0006 0x340018e53006e) (w 0x1d409f89e2806f 0xdc6d08a1b03a2 0x23442088da11056 0xde224800d0006)) (q (w 0x1f841c08a611ced 0x207c224800d0006 0x138c55640c78ff6 0x93c59240db818e) (w 0x17142e48391003a 0xc3048c091ee2 0x286a06fc449001a 0xdc21d80b700ea))) (q (q (w 0xc46884111b42 0x240a01bc449001a 0x230a03ac8fb0caa 0xbb406780cd1576) (w 0x1fd441a86cd0d9e 0x18ea066c7f10ffe 0x22dc78c879b044a 0x23ec484890111fe)) (q (w 0x38e2f580e2819f 0x3c618883850651 0x1fec3fc8c7f0135 0x434104871701e2) (w 0x5b401d81728137 0x20341d083288253 0xd8c502882b0dba 0x1d209cc279028e)))))) (q (q (q (q (q (w 0x19444824075800e 0x2504013895a828f 0x5d62a9873c82e3 0x240a0c8c00711f5) (w 0x1b4a0c8c191083a 0xb5435084a51496 0x82404d810b17aa 0xce019891e8347)) (q (w 0x16cc1d080ad101d 0x35c1738934815b 0x221c2bb82231e5a 0x30fa0d3c8bd1262) (w 0x32c0d341b183f6 0x256a0d3c3d517de 0x2fcc0d841b384f6 0x127405641b592e6))) (q (q (w 0x2a4419686dd0622 0x2b608a832b1d46 0x36d42028a4b0949 0x42c5ea80a90136) (w 0x27a04dc10d0412 0x115204fc6990152 0x4e44128e1d0b36 0x27c6da84e709be)) (q (w 0x307a085c09b0152 0x17ac54d83891876 0x45409cc1fd1a92 0x1d4003809b0216) (w 0x10c00388fb0a66 0x26e0068175001a 0x68a085c5390271 0x42c086c10d037a)))) (q (q (q (w 0x1c80b80750136 0x42e00680130086 0x4e2019c0330019 0x4e603a809b021a) (w 0x1b8413381cd0651 0x1a644ee8e4902e6 0x7320bac235022a 0x12416a8db509ce)) (q (w 0x184c58540498d32 0x12419485310dba 0x2a4056823502ea 0x154c0868139022a) (w 0x400400380750136 0x10c003810b0066 0x3439e800d0aa6 0x342a980431656))) (q (q (w 0x12639e800c8067 0x12204dc02f1cf9 0x343c47d40338066 0x13c40028a948093) (w 0x2f743db87e3022a 0x4540b981290826 0x33424b897e800b 0x2b608a86990152)) (q (w 0x1b643998cab0325 0x10143068db5094a 0x2b608a80a9015a 0x12447e81f10009) (w 0x42e29988fa819b 0x9e430680ad15c5 0x7e408a810b013e 0x12447e80cd000a))))) (q (q (q (q (w 0x1932002c00d054a 0x17345918a4911ee 0x3b447685430b76 0x1fe43538648813f) (w 0x27c05987b70dbe 0x5cc09488b504ca 0x45407881bd1a5e 0xa9402488fd03e2)) (q (w 0x6aa04fc00d000a 0x1d6409f826f0622 0x454035823514da 0x3dec40e8504815b) (w 0x4545f187f90a62 0x2c6c2788a948167 0xf6423f40cd822a 0x4002076c6a7049a))) (q (q (w 0x1cd41eb87690d32 0x23ec06682330166 0x23f404f80ad01da 0x1400682a50092) (w 0x3415285530086 0x3cb415e82ee800b 0x7ec0b9806707aa 0x1fc43ff800104a2)) (q (w 0x271c3254067980a 0xc4c3db859b17ce 0x1f6c033881b0dc2 0x19e60287f90f6a) (w 0x19e0338bc91e59 0x674491409f800a 0x17e41c5899a815b 0x377c49a8b51107a)))) (q (q (q (w 0x397c1ea8da706fa 0x18fc04f80fd015a 0x1d401980050aa6 0x1014796409f800e) (w 0x27c08a8066815b 0x1d40038005015a 0x388c131892080cf 0x1c03a8067000a)) (q (w 0x23ec68781a680cf 0x4540da409f800a 0x248204fc005013e 0x27c39e40ad82ae) (w 0x1d40198067001a 0x343c49d4067800e 0x1d6a04fc027125a 0x26f40e286f3160a))) (q (q (w 0x18944298ca113a2 0x1e0c00882a11c1a 0x251c79b89c501e6 0x2b4009870d0b02) (w 0x3404f809b127a 0x141f2846f0023 0x35c0d9409b8c7e 0x253c44a85770446)) (q (w 0x39f446589c3125a 0x45400b809b005e 0xf9403380110a72 0x18fc0038033000a) (w 0x1d9a002c00d00ea 0x46353824d1f6a 0x5e34c80a901b1 0x278a002c0051211)))))))) (q (q (q (q (q (w 0x183456c8091089e 0x52c0fe88df0712 0x22fa019c0050e5a 0x10a033c8cb004e) (w 0x24ea019c00d0066 0x1c0dd4075805e 0x169a019c033000a 0x122c60c8ed500ba)) (q (w 0x17145ab808302c6 0x17ac54d88df089e 0x1cb47b981fd1a92 0x10c00380050066) (w 0x12b43104033801a 0x260c26a405d8bc2 0x2466868e168107 0x1c00281bb0065))) (q (q (w 0x26e05888fe8067 0x3e9c56c8e4d1615 0x27e39686991b4a 0x1400381910216) (w 0x3caa054c00d0086 0x3f403489010c22 0x1edc229859b14be 0x1fec3fc8e0110d6)) (q (w 0xf6473f8083018a 0x1b8c28f852907ae 0x1cb47818b990bee 0x2b600681510aa6) (w 0x242c45b822502cd 0xc47c800d00ea 0x1ce4006890111f6 0x1400380a9015a)))) (q (q (q (w 0x17d43a840338066 0x1f401f855f15c2 0xfcc16c8d730f7a 0x2fa400a8e0f0c2a) (w 0x7ec62a8eed02a2 0x561c782eb15d2 0xe3c0fd8c550909 0x5477681010222)) (q (w 0x2a40028033000e 0xce623809a802b 0x1f5c70086a50c99 0x24540ca8265065e) (w 0x20403580610cb2 0xfe08a860901d6 0x1e8c45b82250c5d 0x15dc482850f007e))) (q (q (w 0x1842e58238807f 0x2043fc80dd00d6 0x3ac304803f0c1a 0xcc47f809b022a) (w 0x1439680151dea 0x58a019c00711f6 0x400201fcc1900e2 0x2cd2030c901011a)) (q (w 0x12e401f406b9d12 0x2a6c04685c50b6a 0x5201fcd490bd6 0x186002803300c2) (w 0xcc030803f1245 0xce00a8005000e 0x3d4a01ec38f0079 0x297c20380e1064a))))) (q (q (q (q (w 0x1edc43584531fa2 0x1fe43fd8e01104e 0xf5c1ec8e7f0ad6 0x3a7c04189830a52) (w 0x3c0c5cc85f717d2 0x14003872d02a2 0x5ec00ac033002a 0x17640f78ba08067)) (q (w 0x147c07e855b02da 0x38e47068ac91a26 0x34001807502a2 0x1c47d80150066) (w 0x1c0dd89008007 0x22740198003000a 0x1620b89048007 0x23e2003c22b015d))) (q (q (w 0x41200ac9090062 0x63a019c003135e 0xfe001818b01f6 0xca2030cf2b0019) (w 0xc0b08327003a 0xce10e8032803b 0xec5d582450241 0x242000c0e50002)) (q (w 0x4031801d00b2 0x112400d80a500be 0xb5a000c00302c2 0x3d64707805d03d2) (w 0x80c67f8c551d52 0xe3c29c80010bca 0x6e47c804b009e 0x10dc23b88531a8d)))) (q (q (q (w 0x1614557821f0842 0x18542e880c6803b 0x7d462a82ab1516 0x45c065823703ce) (w 0x7445b803b871e 0x23ec22480031216 0x23e4025801b1202 0xc03d800d0e7a)) (q (w 0x46c6c288b68037 0x2f9c128401d8006 0x1b645708e790c96 0x38147c986d51846) (w 0x2a040a6849f0b8a 0x24140a284eb0ab2 0x10644818449003a 0x2d1c2ec8ad2803b))) (q (q (w 0x8ac2c2803f0292 0x242c47d801d1202 0x26bc29c84191206 0x3439e80030036) (w 0x766c289008037 0x23fc001807b0035 0x12c00088fa8037 0x14e450a88f9071e)) (w 0xc01b0e5a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,4340963078091568136180867579420712),(1,1245237),(2,917544),(3,8892344071655957995673),(4,65289927318514504312086568),(5,140203840405625),(6,983093),(8,572013783833501737),(9,139102516093015),(10,1013428123927019584),(11,172884047721938725840924531721445946064902),(12,3320792278522472734729),(13,963887426701795368),(14,123153691631645),(16,14942434710188626288669),(17,1157548813655277761),(18,69825498677277),(19,17114521721),(20,12953264180),(21,84121834545192),(22,64987585124560023427915816),(23,17114497145),(24,1139534415212847257),(25,65289927228422720554704936),(26,4381532852988701921376667887009924),(27,314474553042884138092301033513),(29,37782732284089649995358237),(30,314474551308664991540586905606),(31,65289853400915678136279080),(32,604179119931968324850344910921),(33,8456708182),(36,14430150728),(37,835624),(38,105563586043937),(40,314474552710770679474372911148),(42,4612122907726168924164),(43,572013784035090505),(48,14363033653),(50,314474553079773121540581138473),(51,702630819223224348),(52,7379269653164534194229),(53,314474552969016090956185018393),(55,119989651155929180966133801),(60,314474552304838721562902642716),(61,14295834777),(64,572025873830674440),(66,1085491219684401305),(67,12885942369),(68,7564011833272793464977),(69,9335020876380444229656),(71,140204713124055),(73,110511187370024),(74,7969952790685527646260),(75,463918595274448921),(76,68009936535594184767217704),(77,13489586260),(78,38388006895683750760710169),(79,572025879736934453),(80,972895731307413637),(81,140204444491991),(82,4612122909927340032060),(83,1139543211977138389),(87,8892344071655957995680),(90,1080933736067440665),(91,38388006895679900993626157),(92,983080),(93,2576175535806965510702183295131681),(94,21104030011615395928536488712685846569),(95,9003029011654389751893),(96,27204041017111690512547879),(97,4169356017261548478489),(100,123710025162965),(103,61662337802057675920965660),(104,1974374),(105,79167588868118),(106,77380661164109752943386676),(109,20771459319059887255185722283385012268),(111,20771276762515151087606419678161993751),(113,69826371133487),(115,1121514517668757600),(116,1080990362929963073),(118,69825900961833),(119,77379554458557169306640404),(122,2535603291679361968748515425615892),(123,8486074293187987038281),(124,5756068744874883883033),(127,391853302507347993),(131,572019281996005446),(135,7379400274594278744089),(140,27203967239142594794635270),(143,1639371844329504829),(145,25389360799403214108672004),(147,1013428127551135879),(149,86321663098932),(150,1098997070629675155),(151,117107988783156),(153,86321931657268),(155,828760198239789108),(157,117108257234996),(158,631407757753829836115812712593),(160,7859096689706898915380),(161,117107988668468),(162,4612194978517702336585),(163,1892464),(169,7933054824775393484853),(170,14361501719),(174,626465669888815066516227170329),(175,14295441480),(178,16577650790),(179,9408852904619508506784),(180,314470018058256409860937941031),(181,9408924968811421180049),(184,1080933187922559062),(187,68727664771117),(188,631425893781149060877191389384),(190,53332153016345),(191,14294777880),(192,572025879736934497),(193,571992890830880815),(194,13490135124),(195,9335174021313736646805),(202,69827377815599),(203,140754468323485),(204,9003024534996757225625),(205,4686022496002326732808),(207,34155954870289455863111705),(208,4612122907727779668000),(210,2039848),(214,572025876112646177),(215,2576143351179295940261280410353708),(216,38386531012022871490109465),(222,238715522013962260),(223,3320765255821773955076),(224,1646712),(240,3800421132488487018521),(249,4361245482858188488694122246635553),(255,801735851965055028),(261,562985690300915729),(267,123159531028632),(268,141304223629408),(285,562996686692261913),(292,9076343081947317477393),(293,53332018798617),(297,348491516784352439301528122857052973637657),(298,123154966519841),(300,9076838540037728886919),(302,126455045472297),(304,1116998273119723561),(305,1646632),(313,6789194543930004275240),(319,846763051877277829),(320,5172638442649035714316601402818702),(325,4686035973815725793318),(331,4295393304),(333,633901773675085733208217878673),(335,1035945575461928982),(342,37783101318059662709833774),(350,572019281995743270),(377,106114751782952),(378,972895731307454597),(379,9187478466036428816584),(395,12550823988),(396,12013690932),(397,572019281593180192),(399,571996308197160840768966041734),(408,103916265185332),(410,508960089911402521),(411,846777896022474804),(412,9002857885867223318580),(414,9002839868169239298100),(415,9002857882567748780084),(417,106115287646248),(418,9408961009154117541940),(419,1121520016703365172),(421,9187446908949172985908),(426,42540468488704677714881361521472077876),(427,9002970490153102155909),(430,2693517391279308349460),(432,572019281593114665),(442,10847149437785721061416),(468,495452589698260999),(473,106115556941876),(478,2007092),(480,139100905775156),(482,4686036006804967391316),(483,41210449345224118584502896648593309712),(489,572025879065534511),(504,508967235394977837),(506,65287787225962336526418065),(523,1974312),(524,1892392),(535,8523395679932774555780),(537,9150684000996322254865),(541,4686035973815725793288),(574,77380440032882045167542324),(581,224306412503116),(592,85772108210197),(610,572019280922140745),(616,126457260597391),(637,1139547610023633084),(638,7858857964287333826585),(665,13489799208),(667,968358042658717828),(676,118761551593620),(679,29319882571365127322697757),(684,508963389251969103),(690,999917878962077846),(693,562979093835259945),(711,7859182271294428389428),(713,508942496181952557),(717,39034340671495),(722,9445746397715535241369),(728,4990062091780815136696132941717512),(734,9408961008054002262068),(769,633902378027459203914215727257),(774,69827176570927),(781,1143976434672001097),(792,1080933736470208537),(800,418877101442629640),(819,77380661308229890432180276),(820,5192928282312287594472423474921662),(858,77078356133924275756736564),(861,1139547610023633044),(875,83569393803297),(898,1148554809278136473),(900,972894631594500148),(906,7969952822025031721012),(919,14362312789),(926,14362312825),(942,140754468831420),(946,38387564164811084083363872),(953,563017029335293981),(981,224308895670348),(988,224851335888900),(998,2576106208443833637324310746021892),(1003,37782363340203724858834988),(1008,4132561606655657492524),(1010,3350821),(1011,77379554458557166556225681),(1014,1013428127953821748),(1015,508960090381033489),(1018,217707194990636),(1021,224854020571180),(1025,216060075294796),(1033,999917878962077875),(1035,16980295892),(1045,222657145061452),(1047,217709342736460),(1054,572019281996005441),(1058,9445818456959042117792),(1059,9445818456958974992544),(1063,1139547609419415678),(1075,18135842856281025699545094),(1083,69823350874141),(1100,633902378359595112352035946518),(1101,184665178854596613),(1128,572013783632502857),(1135,8523620411),(1185,977398225181523992),(1199,463922444504809545),(1201,69827377741886),(1202,198092471690860207566194122770),(1204,563012081533165641),(1208,108313439240333),(1216,8043501078399339872396),(1224,69827377725500),(1239,106115288473640),(1245,136902151184436),(1252,139101174472756),(1257,9445818456958035034265),(1261,1013428127954141332),(1269,1139548159779282996),(1271,118211795427380),(1273,1153060609606262836),(1274,9335174015816044126392),(1275,101715093651496),(1280,1974392),(1285,9408961008054002262200),(1286,118207768879236),(1289,119861063303365),(1292,117108257235078),(1294,4612122914325856264217),(1295,136901614051380),(1296,136901613223960),(1300,572019281593180185),(1301,9187478466036428349572),(1315,436900846605959197),(1318,69827377856604),(1322,508960090381426720),(1323,140204578291884),(1325,436896997510029337),(1327,110621398517234025747955790),(1329,9445602263833211363488),(1336,68727664648261),(1337,4132561614353581309996),(1338,328785314934104084),(1339,1013430326977044532),(1340,105011884277870),(1342,4169401049959085973529),(1347,328801260268757017),(1348,106115557081140),(1358,864776896871931929),(1367,1013427027301343385),(1368,69823350931488),(1371,1842040971433844782),(1372,74357239914028594649202823),(1374,53332153073696),(1387,9076811516241478590614),(1389,53332488675393),(1391,1022420481855488052),(1398,562985690770677785),(1402,572013783363952662),(1413,572024230469492830),(1414,1139547610023633080),(1424,2039880),(1426,463922444504735782),(1428,9335025395928627650612),(1429,8523620417),(1432,9445746394416463552672),(1434,69827377872990),(1435,77380661380305078804144288),(1444,572025877857533981),(1445,7969952790684789407796),(1451,572025879736934494),(1453,968391031027638324),(1457,9445872482558894309428),(1459,77380587521266241387331744),(1460,563003284903239712),(1461,495452589698654246),(1466,1080943079768596521),(1470,2039920),(1472,463924093772177430),(1476,69827377872958),(1478,138548934615101),(1480,1139534415213011077),(1483,59927746158624),(1484,69827377684542),(1490,17046183999),(1492,2619698892536864374823),(1495,604179119931819685171450945606),(1499,508960089106317320),(1501,31131979875570177766735876),(1502,1153060607123234868),(1503,106115355779217),(1509,508942496047636512),(1514,572010485097168925),(1522,37478951172067865758367772),(1524,6107619353),(1527,35738288988177),(1529,292763115857453076),(1533,328785314934104086),(1560,85770430324789),(1561,118761551667348),(1572,12886466733),(1573,1013427028240834612),(1574,360328107062009881),(1575,572024229395554336),(1576,572025876515348512),(1578,68723839295520),(1579,22542538678277),(1584,68725181653069),(1596,292749920375586836),(1597,69827377872919),(1598,109414628007944),(1600,118211795779732),(1601,136903627808916),(1605,563003286043754525),(1612,633902378359595187678180262087),(1622,999917878961823879),(1626,563017030878896181),(1629,508960090515800137),(1634,9408961008054606430392),(1635,1121518367436087494),(1639,138552692973661),(1642,572019281995808830),(1644,508960090515644448),(1652,572019281996005438),(1657,7969822190145161560199),(1660,14905541230836763295776),(1661,8523368657784918974599),(1665,1139543211976663092),(1671,14430150857),(1673,123709353959572),(1678,1819489987679600669),(1686,563003285104205849),(1691,118761551708308),(1692,1112492474402897972),(1712,1139548161054449852),(1718,140754468577468),(1726,9076798002144061571207),(1728,1121518367436087431),(1732,328778717394550801),(1734,38388006589401038250483720),(1737,1139528917520195737),(1738,9335151503314123161757),(1742,563017027993190445),(1744,572025877320769606),(1746,572025879736934462),(1747,69823350931481),(1754,572019281995890735),(1755,69827377741871),(1764,950360687451996212),(1770,69823350833169),(1782,9445881507353824854161),(1791,8302007728900203085969),(1793,436891499951816733),(1796,1842018980395655174),(1802,572025878662783005),(1803,563017029805056045),(1806,56629546967087),(1807,69824827367446),(1815,572019279445434393),(1824,69823350775825),(1830,572009384579162156),(1833,572025878663061551),(1838,77380144799411771630887057),(1839,1139534415213011092),(1847,123315045791160495952724012),(1849,463918595878494230),(1850,4612194978516493901849),(1853,563017029335531597),(1856,563017030140936269),(1860,38386900036986235108270105),(1865,1139534415213011140),(1868,999917878961578119),(1869,4612235519711716933677),(1874,123709689569425),(1875,139654889046108),(1880,1819479540909793286),(1899,2474706539524364112119894490103829),(1901,314474553005990655443782287404),(1907,29017651170518961356374044),(1908,572004986935435337),(1911,572025877454987272),(1916,37782510923160765480796201),(1917,40878142403238241520247975905333608473),(1931,1013432526134952140),(1932,76472860093845647872565441),(1933,463918595744276548),(1935,9445854485756463734944),(1939,69823350833181),(1941,14363033721),(1942,69823350833177),(1945,11073388584),(1946,117108525670452),(1952,68726725238869),(1953,391853304118059033),(1961,69827377856572),(1963,9002839860471919697972),(1967,495452590168531017),(1968,139102583955577),(1973,572025879736934465),(1982,69826370871355),(1986,360328106927792153),(1989,508942496182009897),(1998,15053052131384536809517),(2003,563017031214809165),(2004,52232104517700),(2008,1139540463197888669),(2011,572019281996005414),(2017,53332622876701),(2020,74357719596934553157288071),(2038,68725584339004),(2039,2515254027570674695224633979879428),(2044,10773132748769539981316),(2047,76473561164686140237529182),(2048,1646704)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2598594 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x3d4c02880bb172d 0x12c47c838f11f6 0x4c484801b0002 0x23444014001801a) (w 0x1a946d083750fd2 0x240c47d8b350892 0x23ea027c4190bc6 0x161401f814915ea)) (q (w 0x13c02589010456 0xc00089af0036 0x1ec00680131212 0x603088ff0006) (w 0x1eac0d68d9d0ff5 0xe3c39683d51562 0x264425183d512c6 0x1cb41e9838f196a))) (q (q (w 0x2cac021401b8096 0x340008553009f 0x864422405191f2 0x36d202cc901120a) (w 0x17645d4862709b2 0x335415e85931efa 0x87c02c8699107a 0x12c43b83d5116e)) (q (w 0xc00089010af6 0x10c47c80511212 0x14600680010aa6 0x10c028801b11f1) (w 0x6e00680010aa6 0xce00080330005 0x14b438683570069 0x7dc2f58a4711fa)))) (q (q (q (w 0x15f40498033116e 0x242c001801b135e 0xd60068001004e 0x1c34028ca190a95) (w 0xb42ba852d0012 0x4001801b006a 0x2d5c2994035801a 0x4013890b0bd6)) (q (w 0x242420c8903001a 0x17ac6454059806a 0x2401981f3116e 0x242402c802d0aea) (w 0xc00d89af006a 0x3400080271216 0x26429b803e805b 0x6c11589af0012))) (q (q (w 0x401689010af6 0x1dcc47e40098006 0xcc39688b70012 0xb4480857b002a) (w 0xc00d83e51216 0x60068001004e 0x342a980870085 0xb440c140099202)) (q (w 0x45f988670002 0xc72083c68037 0x10c00680010e46 0x62c6798159001e) (w 0x154c000872304c2 0x87c0d4857b001a 0x2202016c0030012 0x2d9c3cb8b751baa))))) (q (q (q (q (w 0x3a642fd84931212 0x1c8c130818f00fe 0x56c093821f0af6 0xe401e801b06fa) (w 0x340008bf3001e 0x3f400181250262 0x154c0218009005a 0x9c4858c31001a)) (q (w 0x2eea004c8f9001a 0x4740848e091f3a 0x404f8fc3002e 0x41c023869901c6) (w 0x17ac58587331f6e 0x198448288df030a 0x10c001800907ca 0x2404481800d0aa6))) (q (q (w 0x1e8c4e940178caa 0xc00480170456 0x241404f89028037 0x5c01889090036) (w 0x154c02180090006 0x6f200bc655001a 0x942a7854b01fa 0x14b46c9870d116e)) (q (w 0x9c48580010006 0x54c006401b801a 0x15d400d4025802e 0x17ac46f8011004a) (w 0x54484890100ae 0x400483e50006 0x23ec00680271216 0x3a9a008c903002e)))) (q (q (q (w 0x1d1421d8edb0fc2 0x240c0ca88df013e 0x42f58e81166a 0x9c48580110e5a) (w 0xbd4506401b801a 0x4d400d805b0312 0xc70a88b7043a 0x9c48580110012)) (q (w 0x1c480401b801a 0x241400480030036 0x9c4858011013e 0x2402003c903001a) (w 0x240018025010a 0x6c2ba80068037 0xc008809f120a 0x240c00680271216))) (q (q (w 0x33ec50c8d36800f 0x142008c5750a5a 0x15d4296870d19f6 0x544848901004a) (w 0x1c00483e50006 0xc0088024802b 0x2bc00d4011800e 0x2600180090456)) (q (w 0x1c2968cfb063d 0x23f200dc0030af6 0x24482801b00ca 0x18fc00080111202) (w 0x34013890b000e 0x1e00a801711f6 0xa004c00d0e7a 0x23e41c78ef902be)))))) (q (q (q (q (q (w 0x24000800711fe 0x240c5e581468023 0x23fc000803b03ea 0x66445b838f000e) (w 0x240447c815f0e22 0x1c8c00182610022 0x46004800d0002 0x30200acb370c05)) (q (w 0x2dc1458e170b6a 0x1cb40008037017a 0x178c740815f1ca6 0x1c47f80031202) (w 0x3ba200bc0090e5a 0x1fd4354856b0dc6 0x36dc01b806f10ca 0x44b183d7166a))) (q (q (w 0x1e8c2d285d902be 0x440048003002e 0x5e482800711fe 0x37c371856b01b5) (w 0xa7c4af8b25056a 0x2400081611ebe 0x240c0af890111fe 0xc03d80070ca2)) (q (w 0x240447f85e5120a 0x161400a401b800e 0x242c3c6801b0456 0x440018905002e) (w 0x110c037882e802b 0x32ec2e28baf0892 0x57c38884eb028a 0x24042f280150002)))) (q (q (q (w 0x2400e88b7026a 0x26001800711fe 0x1a40118ded1215 0x8ac00388ff001a) (w 0x10cc44080030b0a 0x240af807b0e22 0x1c8c0018011002a 0x1c795800d0002)) (q (w 0xe4f78001801a 0x1e0018f611211 0x43c8858b08f9 0x2600083bd120e) (w 0x2ef4463820f0c41 0x24a44ab87a709d6 0x1d8c307807b0052 0x3600080090bc6))) (q (q (w 0x194c0af80f71209 0x213a004c009001a 0x24483858b143e 0x241a004c00111fe) (w 0x4ec00489010d76 0xc00388f90002 0x1e00080291212 0x347467c4009913a)) (q (w 0x1d9445b82d90042 0x1b5c3d38621177a 0xf94482860f09d6 0x16740df400d8002) (w 0x11dc5098fa909ca 0x1b42208465020e 0x2ae40b9856502ca 0x31e400782070292))))) (q (q (q (q (w 0x32445b8421086e 0x15bc74980fd025e 0x240472f8b910fda 0x9c2968723001a) (w 0x448280130086 0x5745148900801b 0x2414021800d11f2 0x1c131841711f6)) (q (w 0x1cf400489090026 0x3ffc3228c568023 0x40d483c10246 0x22e444d87cc802b) (w 0x32042108a87002a 0x2fec07e80e5029e 0xef40fe85eb14ea 0x1a0448a80010a72))) (q (q (w 0x27243ae40158ca2 0x5e00086810f32 0x2400b8b2b0029 0x242c48480490022) (w 0x12ec7f74015804e 0x2fec66c8a55008a 0x82444d8e0314ea 0x2edc2108b5b00ce)) (q (w 0x5405a817114fa 0x2403b89090026 0x4600080110092 0x242400880a71201) (w 0x3600688f88027 0x34480815d1209 0x1240048011000e 0x3639e80131212)))) (q (q (q (w 0x2e2008c1430141 0x194c0bc4013801a 0x61c72f40158cca 0x22c41b088a7002f) (w 0x227c32f88ab002a 0x3400388ad1286 0x1e00989090aa6 0x249a006c00d120d)) (q (w 0x1994496890d06c2 0x562b9865f002a 0x1dc0b980fd1905 0x14b45948a9d002a) (w 0x240200ac0010ae6 0x1c0068015002e 0x27d2003c0131212 0x2424003800d1376))) (q (q (w 0xcc427d40078002 0x4e00086bb161a 0x245908a5b0349 0x2404006800711fe) (w 0x1e00689090026 0xac13980530319 0xf2421e8299001e 0x6647ab8715062e)) (q (w 0x161419b8dc9067a 0x1d141de813b13ee 0x260008f33000e 0x34e413982f31511) (w 0x46be8e99195a 0xc64097833c801b 0x41a1858e8027 0x159463e89da802b))))))) (q (q (q (q (q (q (w 0x36240b9814901fa 0x4200bc56f00e6 0x400940118002 0x5dc24d8a728027) (w 0x17246968bd5149a 0x2b5a00dc72d189e 0x4f420d401d8192 0x199c1168f350766)) (q (w 0x1902010c0010f1e 0x1e4011cee714e2 0x126c5388f84804b 0x1cb4526817714e6) (w 0x19d42e88a4c804f 0x94c18b8bbe8057 0x199a010c78f0042 0x2272016c0010f1e))) (q (q (w 0x29400c40038006 0x514224847b1e36 0x241448184eb0ab2 0x24041be84170832) (w 0xa44fb8009066e 0x3ccc00385390276 0x23fc0bf889d0002 0x1c2444e40098006)) (q (w 0x2cac48040198002 0xa600082970086 0x14b4014856f0031 0x80c0d0401991fe) (w 0x5fc00482971202 0x240a014c001000e 0x11e40a0844904b2 0x6241fa805b12e2)))) (q (q (q (w 0x1bf437984210276 0x3a9431340318002 0x156c4c085d90156 0x147c0ff80310292) (w 0x10f46258b4b0e02 0xef410f8aaf025a 0x161409d8c330926 0x252018c00114ee)) (q (w 0x5ac48240338002 0x387c0fa890b1796 0x6240a4820b1102 0x82c44082290066) (w 0x161401888b7171a 0x5fc14b813b0052 0x240038745113a 0x344a004c0010032))) (q (q (w 0x21a00cc0011e6a 0x10c7998901002a 0x295400d40298002 0xa445b85c90412) (w 0x1c021826311f6 0x23ea00dc9010012 0x2400d826302fa 0x343c47f401b9202)) (q (w 0x7c3228a868053 0x29d463d805518ae 0x1774013401f97f6 0x403b8eef013a) (w 0x7c4348a5e8063 0x1cb45b4882b0bd6 0xc42da80771dde 0x1c021802911f6))))) (q (q (q (q (w 0x7c30b8f84803f 0x23fc0188c810842 0xa447d80070086 0x23ec51480011e6a) (w 0x240400d80430052 0x13ac018401f8012 0x7c45b85c91a5a 0x1c021802911f6)) (q (w 0x6e00d89010012 0x240400d817d09f9 0x2e346d3401b8012 0x3200fc74511f2) (w 0x240c0078b0b0bb2 0x7c1a184190026 0x1cb479983bd000a 0x15bc00887ed0a5a))) (q (q (w 0x1c004801b11fe 0x12a006c0010086 0x23ec47c8013812e 0x47998019002a) (w 0xea47588b6a802b 0x369434c882b1c3a 0x106448188d10892 0x105c48284c50056)) (q (w 0x220200fc8b7000e 0xd0c01681511b12 0x7c485801311f2 0x98c47d8015116e) (w 0x6c004800d0002 0x3d4c2e887e0801b 0xb6c1688c511322 0x1d145768207171a)))) (q (q (q (w 0x32400b4013916e 0x211c0f7822d1102 0x1b1400988f90f46 0x1fb445b8043000e) (w 0x14e404d88fb11fe 0x36340b740138002 0xf140b2801d0292 0x22dc03b8013120a)) (q (w 0x23fc04d87ed11f6 0x2400385390086 0x4006801b0c1e 0x1dc01180268027) (w 0x3d0c47d40158e5a 0x2fa400a40178032 0x183c29c83bd0082 0x23ec79a81a9000e))) (q (q (w 0x5600086c50032 0x1bd437d84491131 0x1944129890302aa 0x8943d180151216) (w 0x3cd42a9801711f2 0x56000801911f6 0x4c0048f430019 0x5e00d801911f6)) (q (w 0x5c5cc8be90049 0x183c29c872d0336 0x241406180770352 0x6447d800d002a) (w 0x1c00980090036 0x8447c401d8002 0x88c00e890b002e 0x5448284331102)))))) (q (q (q (q (q (w 0xef479a801911f6 0x4c004800d0036 0x18c448140158002 0x5e47d86610caa) (w 0x34a00cc2e715d9 0x23e40b38151045a 0x241400b890b0032 0x3fc00388fb0cc2)) (q (w 0x3400d8015116e 0x2648380130012 0x22006c001052d 0xc47f40138cbe) (w 0x1c32f80e88007 0x3bea00ac0090ca6 0x23ec48089050dae 0x1c6c2b9852d02c2))) (q (q (w 0xd541408a56802f 0x19a478f8c991892 0x1fb438d85730f0e 0x331c267865309a2) (w 0x974485800105ee 0x5c0648d811456 0x69400880150026 0x1c3a285730cca)) (q (w 0x23fc1f280090ca6 0x60448540038006 0x23e44dd85bd01ce 0xef42b98903120a) (w 0x4c0048653000e 0xe47f80010006 0x22008c1a50011 0x7bc55e40158cca)))) (q (q (q (w 0x5245c040178316 0x194c48184eb002e 0x162c09d817f1442 0x4c4828009113a) (w 0x242a00bc0010006 0x240400dc7051ed6 0x28840098905002e 0x194c4818007113a)) (q (w 0x2200bc0010012 0x44001819f1642 0x5c00486531206 0x78200ec013120a) (w 0x22dc79a85490842 0x160c00a88fb0032 0x4c482801d1202 0x1c0088903002e))) (q (q (w 0x400180090ca6 0x112453e81a4800f 0x4c482801511f6 0xa5c32989030006) (w 0x460008009000e 0x3314482861b11f5 0x24042c1865f002a 0x240c47c89bb0022)) (q (w 0x194c1de8003000e 0x241a001c0010012 0x1e0008297009e 0x1c2a980031e55) (w 0x92c47d4007920e 0xc00388fd0cc2 0x298c1648fc88013 0x2d8c0cb829b0256))))) (q (q (q (q (w 0x43908633077a 0x58413182168023 0xcd4001860f000e 0xc47e8009120a) (w 0x47c3a74007800e 0x2df400340098e96 0x1341a582548027 0x5600083e50c1e)) (q (w 0x5e000822101a9 0x22a00cc665000d 0x23ec51087230636 0x400980070032) (w 0x746678622803b 0x6447d84eb0006 0xa5c00380150026 0x2b6a00ac001113a))) (q (q (w 0x5447f8817199e 0x560008003052e 0x23f4484808f0e5d 0x2cac48580070006) (w 0x6447d84eb143a 0x54009800311fa 0x199451488fa8033 0x760098007002a)) (q (w 0x1e2400b87ef1101 0x282c2cb86b5199e 0x540b089bb077a 0x1c329860f0cca) (w 0x74485801911f2 0x400180130d8a 0x5c73a88b6802f 0x2c842cb86b51212)))) (q (q (q (w 0x744858a0b0cca 0x58400c88f91376 0x194c00986c5002a 0xc1de860f000e) (w 0x419c40078002 0x56000833e8027 0x272200bc0010779 0x451040198002)) (q (w 0x7e0008ade803b 0x27ca010c00117c9 0x44f540238002 0xa60008d02804b) (w 0xd1a015c0011ff1 0x403c402d8002 0xce00083448063 0xeca01ac0010265))) (q (q (w 0x479940378002 0xee00089f68073 0x259201ec0010685 0x47ab403f8002) (w 0x600081368083 0x2adc7a98fed035d 0x3c5c21740459cde 0xd42bd827f0112)) (q (w 0x1cac6b040359bfe 0x17642fd876b0926 0x149401f4047802e 0x39ec5388c6101ea) (w 0x367435280450b96 0x2e943968b8912c6 0x6a4014890907a6 0x23f480088fb0ec6)))))))) (q (q (q (q (q (q (w 0x1c48089050006 0x1f9c0238e5c807f 0xfcc440837d0452 0x8641ea81f517de) (w 0x2404482889d0af6 0xfc45b8005000e 0x24245c68b48808b 0x23f401f88b7008a)) (q (w 0xfe48280d10006 0x22dc250835d11f5 0xc47e80290cc2 0x5840038901120a) (w 0x367462a81b0808b 0x11e39683d503f6 0x9e24385cb004d 0x1402280471211))) (q (q (w 0xfe00188fd007e 0x24240148661021d 0x340b0800311fa 0xa60038901120a) (w 0x1f943dc824f0055 0x122c2dc80088057 0x40c015400990c2 0x2404080d10226)) (q (w 0x23ec03b8eef004e 0x14014872d2002 0x23f4482803f001a 0x3cac50040058006) (w 0x164828003000a 0x14485802f1401 0x3a002c003120a 0x1594409815b0002)))) (q (q (q (w 0x176436c86470882 0x634c8ce90ed2 0x3fb405f837d003d 0xab474d4009802e) (w 0x14f42cd400f8fae 0x1d2c7c28c4d0232 0x1a7c36486cb1e82 0x15ec01a401f8e5a)) (q (w 0x5c21940278452 0x240c5d280008053 0x241c01780430832 0xe40d2803b0082) (w 0x154c0018005002e 0x240444e857b001a 0x3b40104001800e 0x3c9c6d28f8b07e2))) (q (q (w 0x3df434c82e707aa 0x9c48140218d32 0x22047c5837d0042 0x24047938dd5116e) (w 0x227448583d505ce 0x40028007001a 0x1c7c01989068003 0xc44e80010016)) (q (w 0x1c48080050d8a 0x33540b482bc8003 0xb8c16c804b0d32 0x2e0028f2d07aa) (w 0xf5c2fc800f0061 0x36945ab80090c1a 0x6a46ca89090e5a 0x240400188fd002e))))) (q (q (q (q (w 0x1434c88f9000e 0x8ec1ce8e4c8013 0x1cb46d28b571f4e 0x1bec012400f8d32) (w 0x3c48480190026 0x10644818009116e 0x5c00588f9007a 0x1401c80071202)) (q (w 0x241c021800311fa 0x260008553034a 0x40048e2f0009 0x154c02181c08017) (w 0x3a22005c00b001f 0x1cb46d28b571f4e 0x2cc406740138d32 0x1e6c23681a9044a))) (q (q (w 0x3c62012c9011212 0x9425080ef1ada 0x154c48480190f36 0x23f4000857702c2) (w 0x240400588f90006 0x19544818013000e 0xc47e8005001e 0x29e2005c0090002)) (q (w 0x8b4011829b0e56 0x23e407c879b0032 0xa448480211102 0x58400b87230026) (w 0x23ec00389010012 0x400188fd0016 0x23e2007c0050d32 0x3c483802d1c5e)))) (q (q (q (w 0x2400280071202 0x28c483400f8002 0x154c007890b0086 0x42007c0071202) (w 0x22041168fb10c6e 0x241c00481650492 0x1400789030ca6 0x1e6c00c800b11f6)) (q (w 0x3e2008c0071202 0x4447c401382c2 0x142a980431c5e 0x240c32989070026) (w 0x2400588fb001e 0x4600188fd0002 0x54753830f1dad 0x16c411886c7017e))) (q (q (w 0x5c34b801f04de 0xdc017863302ca 0x1cb471788f90026 0x40c07e89691dde) (w 0x1dc00889090102 0x10c002800b11f6 0x240c32989070aa6 0xc47e8009001e)) (q (w 0x1ac5c440138002 0x4448489690026 0x10c00588fb000a 0xc47e80010aa6) (w 0x3c4818653120e 0x7400d40018012 0x1cbc002800d113a 0x241c329890311fa)))))) (q (w 0x240400180011e56 0x39cc47d4005800e 0x148400281550cca 0x194c48188fd11fe) (w 0xc0008f2b120e 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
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
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h44 h58 h59 h64 h91 h110 h114 h116 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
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
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2598594 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3547,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u15 Z786 15),Z1638,Z2414⟩,⟨⟨Z173,(R (R Z3902 u27 27) u91 91),Z173,Z173⟩,(R u85 Z1066 85),(R u116 Z1861 116),(R u114 Z2790 114)⟩,⟨⟨Z462,(R (R Z4056 u27 27) u91 91),Z462,Z462⟩,Z1224,Z2046,(R u121 Z2944 121)⟩,⟨Z604,Z1503,Z2260,Z3292⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3642,(R u1 Z45 1),(R u1 Z45 1)⟩,Z817,Z1712,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z285,Z3928,Z285,Z285⟩,(R u85 Z1111 85),(R u37 Z1912 37),Z2815⟩,⟨⟨Z481,Z4104,Z481,Z481⟩,Z1294,(R u57 Z2067 57),(R u121 Z3039 121)⟩,⟨(R (R Z665 u69 69) u79 79),Z1524,(R u37 Z2281 37),Z3309⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3742,(R u1 Z101 1),(R u1 Z101 1)⟩,Z926,Z1765,Z2606⟩,⟨⟨Z359,Z3952,Z359,Z359⟩,(R u85 Z1159 85),(R u37 Z1972 37),(R Z2855 u117 117)⟩,⟨⟨Z504,Z4129,Z504,Z504⟩,Z1340,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3143 121)⟩,⟨Z700,Z1545,Z2341,Z3353⟩⟩,⟨⟨⟨Z149,Z3817,Z149,Z149⟩,Z989,Z1800,(R u116 (R u114 Z2685 114) 116)⟩,⟨⟨Z405,Z4033,Z405,Z405⟩,Z1196,Z2020,(R u57 Z2927 57)⟩,⟨Z565,(R u21 Z1456 21),Z2203,(R Z3210 u110 110)⟩,⟨(R u15 Z735 15),(R (R Z1600 u79 79) u91 91),Z2387,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3601,(R u65 Z19 65),(R u65 Z19 65)⟩,Z790,Z1644,(R Z2430 u79 79)⟩,⟨⟨Z180,Z3908,Z180,Z180⟩,(R u21 Z1078 21),(R u37 Z1879 37),Z2794⟩,⟨⟨Z469,(R (R Z4063 u27 27) u91 91),Z469,Z469⟩,Z1228,Z2051,(R u121 Z2976 121)⟩,⟨Z613,Z1510,Z2264,Z3297⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3651,(R u65 Z64 65),(R u65 Z64 65)⟩,Z821,(R (R Z1737 u33 33) u50 50),(R Z2484 u110 110)⟩,⟨⟨Z293,Z3933,Z293,Z293⟩,(R u21 Z1130 21),(R u101 Z1934 101),(R Z2829 u53 53)⟩,⟨⟨Z489,Z4111,Z489,Z489⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u57 Z2080 57),Z3101⟩,⟨Z671,Z1530,(R u37 Z2296 37),Z3316⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3747,(R u65 Z115 65),(R u65 Z115 65)⟩,Z936,Z1773,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨Z370,Z3959,Z370,Z370⟩,(R u85 Z1170 85),(R u101 Z1986 101),Z2863⟩,⟨⟨Z512,Z4134,Z512,Z512⟩,Z1434,(R Z2165 u110 110),Z3178⟩,⟨Z718,Z1550,Z2345,Z3388⟩⟩,⟨⟨⟨Z154,Z3824,Z154,Z154⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),Z1811,(R u116 (R u114 Z2689 114) 116)⟩,⟨⟨(R u1 Z417 1),Z4039,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1201,Z2026,(R u121 Z2931 121)⟩,⟨Z576,(R u21 Z1464 21),Z2220,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R u15 Z745 15) u143 143),Z1609,(R u15 Z2391 15),Z3500⟩⟩⟩,⟨⟨⟨⟨Z35,Z3609,Z35,Z35⟩,Z794,Z1648,Z2437⟩,⟨⟨Z185,Z3915,Z185,Z185⟩,(R u21 Z1083 21),(R u101 Z1895 101),(R u114 Z2798 114)⟩,⟨⟨Z473,Z4069,Z473,Z473⟩,(R u57 Z1242 57),Z2055,(R u121 (R u114 Z2980 114) 121)⟩,⟨Z617,Z1514,Z2268,Z3301⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3666,(R u65 Z69 65),(R u65 Z69 65)⟩,Z883,(R u114 Z1752 114),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53)⟩,⟨⟨Z300,Z3939,Z300,Z300⟩,(R u21 Z1140 21),(R Z1957 u110 110),Z2840⟩,⟨⟨Z496,Z4115,Z496,Z496⟩,Z1326,(R u121 Z2100 121),(R u57 Z3112 57)⟩,⟨Z684,Z1537,(R Z2325 u110 110),Z3321⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3769,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z957 u17 17) u27 27),Z1784,(R u116 (R u114 Z2674 114) 116)⟩,⟨⟨(R Z375 u136 136),Z4019,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1187,(R u101 Z1997 101),(R (R Z2882 u52 52) u184 184)⟩,⟨⟨(R u15 Z519 15),Z4150,(R u15 Z519 15),(R u15 Z519 15)⟩,Z1440,(R Z2169 u110 110),(R (R Z3183 u58 58) u190 190)⟩,⟨(R Z723 u110 110),(R u15 Z1561 15),Z2349,Z3420⟩⟩,⟨⟨⟨Z158,Z3868,Z158,Z158⟩,Z1027,Z1822,(R u116 Z2698 116)⟩,⟨⟨(R u65 Z434 65),Z4046,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1206,Z2031,(R u121 Z2935 121)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u85 Z1481 85),Z2251,Z3257⟩,⟨(R u15 Z778 15),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u15 Z2398 15),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3635,(R u1 Z39 1),(R u1 Z39 1)⟩,Z803,Z1655,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z247,Z3922,Z247,Z247⟩,(R u85 Z1104 85),(R u37 Z1907 37),Z2811⟩,⟨⟨Z477,Z4076,Z477,Z477⟩,(R u121 Z1271 121),Z2060,(R u121 Z3027 121)⟩,⟨(R u15 Z634 15),Z1518,Z2273,Z3305⟩⟩,⟨⟨⟨Z88,Z3690,Z88,Z88⟩,(R (R Z908 u17 17) u50 50),Z1756,(R u116 (R u114 Z2583 114) 116)⟩,⟨⟨Z333,Z3946,Z333,Z333⟩,(R Z1154 u151 151),(R u37 Z1961 37),Z2850⟩,⟨⟨Z500,Z4122,Z500,Z500⟩,Z1336,Z2117,(R Z3129 u53 53)⟩,⟨(R Z692 u142 142),Z1541,Z2335,Z3327⟩⟩,⟨⟨⟨Z139,Z3811,Z139,Z139⟩,Z981,(R Z1791 u33 33),(R u116 Z2679 116)⟩,⟨⟨Z400,Z4025,Z400,Z400⟩,Z1191,Z2011,(R u57 Z2923 57)⟩,⟨⟨Z542,Z4163,Z542,Z542⟩,(R Z1445 u91 91),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3206⟩,⟨(R u15 Z729 15),(R u15 Z1573 15),Z2382,Z3475⟩⟩,⟨⟨⟨Z162,Z3895,Z162,Z162⟩,(R u21 Z1050 21),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2769⟩,⟨⟨(R u65 Z450 65),(R (R Z4050 u27 27) u91 91),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1218,Z2035,(R u121 Z2940 121)⟩,⟨Z597,(R u85 Z1493 85),Z2255,Z3261⟩,⟨(R u15 Z782 15),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u15 Z2402 15),Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3557,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u15 Z787 15),Z1641,Z2416⟩,⟨⟨Z175,Z3903,Z175,Z175⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1866,(R u114 Z2791 114)⟩,⟨⟨Z463,(R (R Z4058 u27 27) u91 91),Z463,Z463⟩,Z1225,Z2047,(R u121 Z2973 121)⟩,⟨Z605,Z1504,Z2261,Z3293⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3644,(R Z61 u130 130),(R Z61 u130 130)⟩,Z818,Z1723,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z287,Z3929,Z287,Z287⟩,(R u85 Z1112 85),(R u37 Z1913 37),Z2816⟩,⟨⟨Z484,Z4105,Z484,Z484⟩,Z1296,(R u57 Z2070 57),Z3052⟩,⟨(R (R Z666 u69 69) u79 79),Z1525,(R u37 Z2284 37),Z3310⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3743,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u114 Z927 114),Z1770,Z2610⟩,⟨⟨Z360,Z3954,Z360,Z360⟩,(R u85 Z1166 85),(R u37 Z1974 37),(R Z2858 u117 117)⟩,⟨⟨Z505,Z4130,Z505,Z505⟩,Z1431,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3144 121)⟩,⟨Z702,Z1546,Z2342,Z3359⟩⟩,⟨⟨⟨Z150,Z3820,Z150,Z150⟩,Z990,Z1808,(R u116 (R u114 Z2686 114) 116)⟩,⟨⟨Z406,(R (R Z4034 u27 27) u91 91),Z406,Z406⟩,Z1197,Z2022,(R u57 Z2928 57)⟩,⟨Z566,(R u21 Z1458 21),Z2217,Z3211⟩,⟨(R u15 Z736 15),(R (R Z1605 u79 79) u91 91),Z2388,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3602,(R u65 Z21 65),(R u65 Z21 65)⟩,Z791,Z1645,(R Z2432 u79 79)⟩,⟨⟨Z181,Z3909,Z181,Z181⟩,(R u21 Z1080 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2795⟩,⟨⟨Z470,(R (R Z4064 u27 27) u91 91),Z470,Z470⟩,Z1229,Z2052,(R u121 (R u114 Z2977 114) 121)⟩,⟨Z614,Z1511,Z2265,Z3298⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3661,(R u65 Z65 65),(R u65 Z65 65)⟩,Z822,Z1749,(R Z2485 u110 110)⟩,⟨⟨(R Z296 u69 69),Z3936,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1131 21),(R u101 Z1935 101),(R Z2830 u53 53)⟩,⟨⟨Z491,Z4112,Z491,Z491⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2086 u33 33),Z3105⟩,⟨Z677,Z1532,(R Z2299 u173 173),Z3317⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3749,(R u65 Z116 65),(R u65 Z116 65)⟩,Z942,Z1774,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z371,Z3960,Z371,Z371⟩,(R u85 Z1171 85),(R u101 Z1987 101),Z2869⟩,⟨⟨(R u15 Z513 15),Z4137,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1436,(R Z2166 u110 110),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z719 u110 110),Z1553,Z2346,Z3390⟩⟩,⟨⟨⟨Z155,Z3825,Z155,Z155⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R Z1814 u97 97),(R u116 Z2690 116)⟩,⟨⟨(R u1 Z420 1),Z4040,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1202,Z2028,(R u121 Z2932 121)⟩,⟨(R (R Z587 u44 44) u140 140),(R u21 Z1467 21),Z2221,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R u15 Z748 15) u143 143),Z1614,(R u15 Z2392 15),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3610,(R u1 Z36 1),(R u1 Z36 1)⟩,Z795,Z1652,Z2439⟩,⟨⟨Z187,Z3916,Z187,Z187⟩,(R u21 Z1085 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2799⟩,⟨⟨Z474,Z4070,Z474,Z474⟩,(R u57 Z1245 57),Z2057,(R u121 (R u114 Z2981 114) 121)⟩,⟨(R u15 Z619 15),Z1515,Z2269,Z3302⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3668,(R u65 Z70 65),(R u65 Z70 65)⟩,Z894,Z1753,(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨(R u15 Z308 15),Z3943,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u21 Z1141 21),Z1958,Z2841⟩,⟨⟨Z497,Z4117,Z497,Z497⟩,Z1331,(R u121 Z2102 121),(R u57 Z3117 57)⟩,⟨Z687,Z1538,Z2330,Z3322⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3773,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z962 u17 17) u27 27),Z1785,(R u116 (R u114 Z2675 114) 116)⟩,⟨⟨(R Z376 u136 136),Z4022,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1188,(R u101 Z1998 101),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z521,Z4152,Z521,Z521⟩,(R Z1441 u91 91),Z2170,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u15 Z725 15),Z1562,Z2351,Z3445⟩⟩,⟨⟨⟨Z159,Z3870,Z159,Z159⟩,Z1036,Z1825,Z2753⟩,⟨⟨(R u65 Z437 65),Z4047,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1213,Z2032,(R u121 Z2937 121)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u85 Z1482 85),Z2252,Z3258⟩,⟨(R u15 Z779 15),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2399,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3637,(R u1 Z42 1),(R u1 Z42 1)⟩,Z814,Z1656,(R (R Z2457 u44 44) u176 176)⟩,⟨⟨Z264,Z3923,Z264,Z264⟩,(R u85 Z1106 85),(R u37 Z1908 37),Z2812⟩,⟨⟨Z478,Z4077,Z478,Z478⟩,(R u121 Z1280 121),Z2062,(R u121 Z3028 121)⟩,⟨(R Z643 u5 5),Z1519,Z2274,Z3306⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3694,(R u1 Z90 1),(R u1 Z90 1)⟩,Z920,(R u114 Z1757 114),(R u114 Z2586 114)⟩,⟨⟨Z336,Z3949,Z336,Z336⟩,(R u85 Z1156 85),(R u37 Z1969 37),Z2851⟩,⟨⟨Z501,Z4123,Z501,Z501⟩,Z1337,Z2124,(R u121 Z3132 121)⟩,⟨(R Z694 u142 142),Z1542,Z2336,Z3328⟩⟩,⟨⟨⟨Z141,Z3813,Z141,Z141⟩,(R (R Z983 u81 81) u91 91),Z1796,(R u116 Z2680 116)⟩,⟨⟨Z401,Z4027,Z401,Z401⟩,Z1193,Z2016,(R u57 Z2924 57)⟩,⟨⟨Z547,Z4164,Z547,Z547⟩,(R u21 Z1449 21),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3207 u110 110)⟩,⟨(R u15 Z730 15),(R Z1575 u27 27),Z2383,Z3488⟩⟩,⟨⟨⟨Z163,Z3896,Z163,Z163⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R Z2774 u50 50) u53 53)⟩,⟨⟨Z455,(R (R Z4053 u27 27) u91 91),Z455,Z455⟩,Z1219,Z2042,(R u121 Z2941 121)⟩,⟨Z601,Z1496,Z2256,Z3262⟩,⟨(R u15 Z783 15),Z1633,Z2409,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3560,(R u1 Z9 1),(R u1 Z9 1)⟩,Z788,Z1642,Z2420⟩,⟨⟨Z176,Z3906,Z176,Z176⟩,Z1076,(R u37 Z1873 37),(R u114 Z2792 114)⟩,⟨⟨Z465,(R (R Z4061 u27 27) u91 91),Z465,Z465⟩,Z1226,Z2048,(R u121 (R u114 Z2974 114) 121)⟩,⟨Z609,Z1506,Z2262,Z3294⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3645,(R u65 Z62 65),(R u65 Z62 65)⟩,Z819,Z1727,(R Z2482 u110 110)⟩,⟨⟨Z288,Z3930,Z288,Z288⟩,Z1128,(R u37 Z1914 37),Z2823⟩,⟨⟨Z486,Z4107,Z486,Z486⟩,Z1305,(R u57 Z2074 57),(R u116 Z3095 116)⟩,⟨(R (R Z668 u69 69) u79 79),Z1527,(R u37 Z2285 37),Z3311⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3745,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u114 Z929 114),Z1771,Z2613⟩,⟨⟨Z363,Z3957,Z363,Z363⟩,(R u85 Z1168 85),(R Z1983 u167 167),Z2859⟩,⟨⟨Z506,Z4131,Z506,Z506⟩,Z1432,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3158⟩,⟨Z709,Z1547,Z2343,Z3375⟩⟩,⟨⟨⟨Z151,Z3821,Z151,Z151⟩,Z992,Z1809,(R u116 (R u114 Z2687 114) 116)⟩,⟨⟨(R u1 Z408 1),Z4035,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1199,Z2023,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z567,(R u21 Z1461 21),Z2218,Z3231⟩,⟨(R u15 Z741 15),Z1606,(R u15 Z2389 15),Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3603,(R u65 Z25 65),(R u65 Z25 65)⟩,Z792,Z1646,(R Z2434 u79 79)⟩,⟨⟨Z182,Z3911,Z182,Z182⟩,(R u21 Z1081 21),(R u101 Z1889 101),(R u114 Z2796 114)⟩,⟨⟨Z471,Z4067,Z471,Z471⟩,Z1230,Z2053,(R u121 Z2978 121)⟩,⟨Z615,Z1512,Z2266,Z3299⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3663,(R u65 Z67 65),(R u65 Z67 65)⟩,Z823,(R u114 Z1750 114),Z2486⟩,⟨⟨(R Z297 u69 69),Z3937,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u21 Z1132 21),(R u101 Z1938 101),(R Z2832 u53 53)⟩,⟨⟨Z492,Z4113,Z492,Z492⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u121 Z2093 121),(R u57 Z3106 57)⟩,⟨Z678,Z1533,(R u101 Z2313 101),Z3318⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3756,(R u65 Z118 65),(R u65 Z118 65)⟩,Z943,Z1775,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z372,Z4017,Z372,Z372⟩,Z1180,(R u101 Z1995 101),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z516,Z4139,Z516,Z516⟩,Z1437,Z2167,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z720 u110 110),(R u15 Z1556 15),Z2347,Z3412⟩⟩,⟨⟨⟨Z156,Z3854,Z156,Z156⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),Z1818,(R u116 Z2692 116)⟩,⟨⟨(R u1 Z421 1),Z4041,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1203,Z2029,(R u121 Z2933 121)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R Z1470 u157 157),Z2222,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R u15 Z749 15) u143 143),Z1620,Z2394,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3613,(R u1 Z37 1),(R u1 Z37 1)⟩,Z796,Z1653,Z2444⟩,⟨⟨Z190,Z3917,Z190,Z190⟩,(R Z1102 u150 150),Z1905,(R Z2803 u117 117)⟩,⟨⟨Z475,Z4072,Z475,Z475⟩,(R (R Z1256 u17 17) u27 27),Z2058,(R u121 Z2982 121)⟩,⟨(R u15 Z621 15),Z1516,Z2270,Z3303⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3670,(R u65 Z71 65),(R u65 Z71 65)⟩,Z897,(R u114 Z1754 114),(R u116 (R u114 Z2579 114) 116)⟩,⟨⟨(R Z323 u5 5),Z3944,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1142 21),(R u37 Z1959 37),Z2842⟩,⟨⟨Z498,Z4120,Z498,Z498⟩,Z1332,(R u121 Z2106 121),(R u57 Z3118 57)⟩,⟨Z689,Z1539,Z2332,Z3323⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3774,(R u65 Z129 65),(R u65 Z129 65)⟩,Z968,(R Z1787 u33 33),(R u116 (R u114 Z2676 114) 116)⟩,⟨⟨(R Z377 u136 136),Z4023,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1189,(R u101 Z2000 101),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u15 Z525 15),Z4153,(R u15 Z525 15),(R u15 Z525 15)⟩,(R Z1442 u91 91),Z2185,Z3188⟩,⟨(R u15 Z727 15),(R u15 Z1563 15),Z2353,Z3449⟩⟩,⟨⟨⟨Z160,Z3871,Z160,Z160⟩,(R u21 Z1044 21),Z1831,Z2767⟩,⟨⟨(R u65 Z443 65),Z4048,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1216,Z2033,(R u121 Z2938 121)⟩,⟨Z592,(R u85 Z1487 85),Z2253,Z3259⟩,⟨(R u15 Z780 15),(R (R Z1630 u64 64) u160 160),(R u15 Z2400 15),Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3639,(R u1 Z43 1),(R u1 Z43 1)⟩,Z815,Z1657,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z272 u5 5),(R (R Z3924 u27 27) u91 91),(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1107 85),(R u37 Z1910 37),Z2813⟩,⟨⟨Z479,Z4078,Z479,Z479⟩,Z1288,Z2063,(R u121 Z3036 121)⟩,⟨Z650,Z1520,Z2276,Z3307⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3696,(R u1 Z91 1),(R u1 Z91 1)⟩,Z923,(R u114 Z1758 114),(R u114 Z2592 114)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3950,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u85 Z1157 85),(R u37 Z1970 37),Z2852⟩,⟨⟨Z502,Z4124,Z502,Z502⟩,Z1338,Z2135,(R u121 Z3137 121)⟩,⟨(R Z695 u142 142),Z1543,Z2339,Z3351⟩⟩,⟨⟨⟨Z146,Z3814,Z146,Z146⟩,(R (R Z986 u81 81) u91 91),Z1798,(R u116 Z2683 116)⟩,⟨⟨Z403,Z4030,Z403,Z403⟩,Z1194,Z2017,(R u57 Z2925 57)⟩,⟨⟨(R (R Z559 u79 79) u91 91),Z4167,(R (R Z559 u79 79) u91 91),(R (R Z559 u79 79) u91 91)⟩,(R u21 Z1452 21),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3208 u110 110)⟩,⟨(R u15 Z731 15),Z1583,Z2385,Z3489⟩⟩,⟨⟨⟨Z164,Z3900,Z164,Z164⟩,(R u85 Z1060 85),(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R Z2776 u50 50) u53 53)⟩,⟨⟨Z459,(R (R Z4054 u27 27) u91 91),Z459,Z459⟩,Z1222,Z2044,(R u121 Z2942 121)⟩,⟨Z602,Z1500,Z2258,Z3263⟩,⟨(R u15 Z784 15),Z1635,Z2411,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3598,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z789,Z1643,Z2425⟩,⟨⟨Z178,Z3907,Z178,Z178⟩,(R u21 Z1077 21),(R u37 Z1875 37),Z2793⟩,⟨⟨Z466,(R (R Z4062 u27 27) u91 91),Z466,Z466⟩,Z1227,Z2050,(R u121 Z2975 121)⟩,⟨Z612,Z1507,Z2263,Z3296⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3649,(R u65 Z63 65),(R u65 Z63 65)⟩,Z820,(R (R Z1735 u33 33) u50 50),(R Z2483 u110 110)⟩,⟨⟨Z291,Z3931,Z291,Z291⟩,Z1129,(R u101 Z1932 101),Z2824⟩,⟨⟨Z488,Z4110,Z488,Z488⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u57 Z2076 57),(R u116 Z3096 116)⟩,⟨(R (R Z670 u69 69) u79 79),Z1529,(R u37 Z2287 37),Z3315⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3746,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z930 u81 81),Z1772,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨Z364,Z3958,Z364,Z364⟩,(R u85 Z1169 85),(R u101 Z1985 101),Z2862⟩,⟨⟨Z510,Z4132,Z510,Z510⟩,Z1433,(R Z2164 u110 110),Z3168⟩,⟨Z714,Z1548,Z2344,Z3385⟩⟩,⟨⟨⟨Z152,Z3823,Z152,Z152⟩,Z1001,Z1810,(R u116 (R u114 Z2688 114) 116)⟩,⟨⟨(R u1 Z414 1),Z4038,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1200,Z2025,(R u121 Z2930 121)⟩,⟨Z570,(R u21 Z1462 21),Z2219,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u15 Z743 15),Z1608,Z2390,Z3498⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3604,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z793,Z1647,Z2435⟩,⟨⟨Z184,Z3914,Z184,Z184⟩,(R u21 Z1082 21),(R u101 Z1891 101),(R u114 Z2797 114)⟩,⟨⟨Z472,Z4068,Z472,Z472⟩,Z1235,Z2054,(R u121 Z2979 121)⟩,⟨Z616,Z1513,Z2267,Z3300⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3665,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z825 u79 79),Z1751,(R Z2487 u110 110)⟩,⟨⟨(R Z298 u69 69),Z3938,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1133 21),(R u101 Z1941 101),Z2837⟩,⟨⟨Z495,Z4114,Z495,Z495⟩,Z1319,(R u121 Z2096 121),(R u57 Z3111 57)⟩,⟨Z683,Z1536,(R u101 Z2317 101),Z3319⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3765,(R u65 Z125 65),(R u65 Z125 65)⟩,Z946,Z1782,Z2646⟩,⟨⟨Z373,(R (R Z4018 u27 27) u91 91),Z373,Z373⟩,Z1182,(R u101 Z1996 101),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u15 Z517 15),Z4140,(R u15 Z517 15),(R u15 Z517 15)⟩,Z1439,(R Z2168 u110 110),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R Z721 u110 110),Z1557,Z2348,Z3417⟩⟩,⟨⟨⟨Z157,Z3866,Z157,Z157⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),Z1819,(R u116 Z2693 116)⟩,⟨⟨(R Z429 u137 137),Z4043,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1205,Z2030,(R u121 Z2934 121)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u85 Z1475 85),Z2250,Z3247⟩,⟨Z777,(R (R Z1627 u28 28) u160 160),(R u15 Z2395 15),Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3632,(R u1 Z38 1),(R u1 Z38 1)⟩,Z797,Z1654,Z2450⟩,⟨⟨Z191,Z3918,Z191,Z191⟩,(R u85 Z1103 85),(R u37 Z1906 37),Z2806⟩,⟨⟨Z476,Z4075,Z476,Z476⟩,(R u121 Z1268 121),Z2059,(R u121 Z3026 121)⟩,⟨(R u15 Z622 15),Z1517,Z2271,Z3304⟩⟩,⟨⟨⟨Z87,Z3689,Z87,Z87⟩,(R (R Z906 u17 17) u50 50),(R u114 Z1755 114),(R u116 (R u114 Z2580 114) 116)⟩,⟨⟨Z332,(R (R Z3945 u27 27) u91 91),Z332,Z332⟩,(R u21 Z1144 21),(R u37 Z1960 37),Z2849⟩,⟨⟨Z499,Z4121,Z499,Z499⟩,Z1335,(R u121 Z2109 121),(R u57 Z3124 57)⟩,⟨Z690,Z1540,Z2333,Z3325⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3810,(R u65 Z130 65),(R u65 Z130 65)⟩,Z972,(R Z1788 u33 33),(R u116 (R u114 Z2677 114) 116)⟩,⟨⟨(R Z379 u136 136),Z4024,(R Z379 u136 136),(R Z379 u136 136)⟩,Z1190,Z2009,Z2909⟩,⟨⟨(R u15 Z530 15),Z4162,(R u15 Z530 15),(R u15 Z530 15)⟩,(R Z1444 u91 91),Z2188,(R Z3205 u110 110)⟩,⟨(R u15 Z728 15),(R u15 Z1569 15),Z2354,Z3471⟩⟩,⟨⟨⟨Z161,Z3872,Z161,Z161⟩,(R u21 Z1046 21),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2768⟩,⟨⟨(R u65 Z447 65),Z4049,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1217,Z2034,(R u121 Z2939 121)⟩,⟨Z594,(R u85 Z1488 85),Z2254,Z3260⟩,⟨(R u15 Z781 15),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u15 Z2401 15),Z3522⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3641,(R u1 Z44 1),(R u1 Z44 1)⟩,Z816,Z1658,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z284,Z3925,Z284,Z284⟩,(R u85 Z1108 85),(R u37 Z1911 37),Z2814⟩,⟨⟨Z480,Z4103,Z480,Z480⟩,Z1293,Z2064,(R u121 Z3037 121)⟩,⟨Z651,Z1521,(R u37 Z2278 37),Z3308⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3703,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u114 Z924 114),(R Z1760 u97 97),Z2594⟩,⟨⟨Z354,Z3951,Z354,Z354⟩,(R u85 Z1158 85),(R u37 Z1971 37),(R Z2853 u117 117)⟩,⟨⟨Z503,Z4126,Z503,Z503⟩,Z1339,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3138 121)⟩,⟨Z698,Z1544,Z2340,Z3352⟩⟩,⟨⟨⟨Z147,Z3816,Z147,Z147⟩,(R (R Z988 u81 81) u91 91),Z1799,(R u116 (R u114 Z2684 114) 116)⟩,⟨⟨Z404,Z4032,Z404,Z404⟩,Z1195,Z2019,(R u57 Z2926 57)⟩,⟨(R (R Z564 u79 79) u91 91),(R u21 Z1455 21),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3209 u110 110)⟩,⟨(R u15 Z734 15),Z1588,(R u15 Z2386 15),Z3491⟩⟩,⟨⟨⟨Z172,Z3901,Z172,Z172⟩,(R u85 Z1062 85),(R u116 Z1850 116),(R (R Z2778 u50 50) u53 53)⟩,⟨⟨Z460,(R (R Z4055 u27 27) u91 91),Z460,Z460⟩,Z1223,Z2045,(R u121 Z2943 121)⟩,⟨Z603,Z1501,Z2259,Z3291⟩,⟨(R u15 Z785 15),Z1636,Z2413,Z3546⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
