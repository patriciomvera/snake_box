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
private def s2598594 : Store4 := (node (node (node (node (node (lf 57349) (lf 1417261) (lf 7449731143) (lf 16712114389)) (node (lf 9887797121271134789636) (lf 8855234388183685070992) (lf 51682885550102) (lf 141304224555201)) (node (lf 47830433718291) (lf 95507501207548606221221916) (lf 6510338127) (lf 3244369)) (node (lf 6509830161) (lf 13758963909) (lf 1639371844329504812) (lf 105565196386356))) (node (node (lf 13221568645) (lf 15906218125) (lf 62128917192783) (lf 2056315)) (node (lf 44533509529617) (lf 134702859460773) (lf 119311441666201) (lf 3350935)) (node (lf 17593863946248) (lf 139100905971869) (lf 1008928926708973774) (lf 3187075)) (node (lf 123705863938193) (lf 56630687948871) (lf 69826572574767) (lf 2031736))) (node (node (lf 13355786375) (lf 12819226791) (lf 123709085573265) (lf 8389607484)) (node (lf 1220629) (lf 1116994424494424216) (lf 1827035) (lf 3309863)) (node (lf 119857237680274) (lf 35738356260913) (lf 1941669) (lf 1245208)) (node (lf 12148121765) (lf 40136939708425) (lf 62129856946225) (lf 131954818023496))) (node (node (lf 40133852274697) (lf 62126769446953) (lf 14430150867) (lf 9445881521099197104318)) (node (lf 83418980840616371454885892) (lf 35738222026805) (lf 14295867549) (lf 3244351)) (node (lf 6375858209) (lf 141300197728433) (lf 16175128777) (lf 117658213859356)) (node (lf 26940786647049) (lf 5436448837) (lf 2056437) (lf 126458870415456)))) (node (node (node (lf 1204359) (lf 4094009381) (lf 4058707078566841466894) (lf 2007253)) (node (lf 112710479126669) (lf 12550840499) (lf 8191327264458147414166) (lf 9482770506747171700960)) (node (lf 5838659603) (lf 106115557187741) (lf 8523604059) (lf 3162467)) (node (lf 53328528777241) (lf 13490495621) (lf 16175177901) (lf 126455917625396))) (node (node (lf 11074183301) (lf 4228259887) (lf 62128917192781) (lf 8523833435)) (node (lf 2951695242168969035784) (lf 9002839869819446395028) (lf 123709622493337) (lf 3178773)) (node (lf 101715631349911) (lf 69823350956091) (lf 6510329936) (lf 85771570872336)) (node (lf 123708011454617) (lf 12027736550504854511622) (lf 13503584177088541343790) (lf 116561118134336))) (node (node (lf 13356032135) (lf 8781505959783715618958) (lf 132506252353737) (lf 16980484285)) (node (lf 46731190509587) (lf 4094124059) (lf 16980386011) (lf 3244331)) (node (lf 33537051025429) (lf 35738289143840) (lf 61029808365639) (lf 117657945423896)) (node (lf 1368103) (lf 40136872591368) (lf 62129789599792) (lf 123159530176596))) (node (node (lf 79791760605864921497911300) (lf 91882494582086001678942224) (lf 14430134419) (lf 141304359002353)) (node (lf 99516339626131) (lf 68723570860085) (lf 1135030266031145116) (lf 3227973)) (node (lf 6375858199) (lf 141300197630113) (lf 1974473) (lf 138548935098396)) (node (lf 26391030824968) (lf 1712333) (lf 2056439) (lf 131956831289446)))) (node (node (node (lf 2483101701) (lf 3984766962290204639244) (lf 14027448463) (lf 16712130791)) (node (lf 3154255887) (lf 29140480991253) (lf 9076798001593970114710) (lf 3162371)) (node (lf 83573018345606) (lf 106115557138605) (lf 8523604047) (lf 3309933)) (node (lf 35736342700049) (lf 954875284611965060) (lf 16980484301) (lf 139650057355316))) (node (node (lf 1105927) (lf 3154436111) (lf 62128917192721) (lf 17114833147)) (node (lf 7674638256168252850312) (lf 106115288703129) (lf 123709622395033) (lf 3178789)) (node (lf 6789122479188201341064) (lf 8523341883) (lf 53332622835744) (lf 116557896908816)) (node (lf 29139809902597) (lf 118210990497927) (lf 140203907735727) (lf 131954281152576))) (node (node (lf 22541666164743) (lf 62125695688745) (lf 8855446076609906966672) (lf 69827176546366)) (node (lf 46731190542357) (lf 8254873627) (lf 16980336797) (lf 3178801)) (node (lf 10537312397) (lf 106115691421881) (lf 60480052543526) (lf 138548666662936)) (node (lf 1324114368627269638) (lf 647245) (lf 1007715) (lf 138552693194836))) (node (node (lf 84122371432581) (lf 132504104607919) (lf 46734747664404) (lf 141304358969537)) (node (lf 117108525703317) (lf 68723839311925) (lf 1826911) (lf 3293511)) (node (lf 2214830105) (lf 9445602264933595480224) (lf 1646761) (lf 105564391079976)) (node (lf 385069) (lf 1941709) (lf 2056403) (lf 139654083887216)))) (node (node (node (lf 4630814725) (lf 15906250925) (lf 16040845519) (lf 16577781975)) (node (lf 113261375774854) (lf 29140413874196) (lf 119311441764505) (lf 3252619)) (node (lf 18143619751945) (lf 139101174472877) (lf 140202833862871) (lf 3285391)) (node (lf 88521223381137) (lf 43435608825863) (lf 69826572574823) (lf 1753174))) (node (node (lf 2617434119) (lf 11879702695) (lf 123709085573321) (lf 17114816699)) (node (lf 10134659219) (lf 106115288604825) (lf 8265118743802991411352) (lf 3309861)) (node (lf 7969822190145161576584) (lf 140200686117039) (lf 9445746397715736690848) (lf 138548129792016)) (node (lf 99517145063557) (lf 1035941177416278150) (lf 1144046262788341966) (lf 116561655005256))) (node (node (lf 22541666164741) (lf 26941055115281) (lf 5704933395) (lf 140203773386943)) (node (lf 46731190509573) (lf 12819325083) (lf 16980385997) (lf 3178813)) (node (lf 6375612443) (lf 141300197744817) (lf 1974503) (lf 1277980)) (node (lf 126455515504774) (lf 1794253) (lf 811059) (lf 131955757547606))) (node (node (lf 92919001391241) (lf 106114751733905) (lf 1761367) (lf 141304224751841)) (node (lf 117110136283269) (lf 33538661785629) (lf 53332690001999) (lf 3244363)) (node (lf 2214797329) (lf 46734412161093) (lf 1941613) (lf 131952670539816)) (node (lf 1433773) (lf 5436465223) (lf 1728691) (lf 1433773))))) (node (node (node (node (lf 141838207991812) (lf 3288703013) (lf 5302181903) (lf 16712114357)) (node (lf 86321394720901) (lf 3959857203) (lf 423386199232135190) (lf 141303956250817)) (node (lf 1677910023) (lf 95509714830349899919622172) (lf 8523620447) (lf 3293521)) (node (lf 6510092321) (lf 112713432342661) (lf 1639378441399271468) (lf 109963242962996))) (node (node (lf 10000375941) (lf 8707709976289488437388) (lf 53331750412305) (lf 8523849851)) (node (lf 2951623176328392572936) (lf 6936804533563976614036) (lf 136903762043033) (lf 3178761)) (node (lf 17593863929864) (lf 9298023808194401632412) (lf 1144037465621479630) (lf 3219847)) (node (lf 123708011454621) (lf 56630151012359) (lf 69826438291535) (lf 2064508))) (node (node (lf 13355835527) (lf 16040452263) (lf 123709085556937) (lf 68727664902204)) (node (lf 15944596496403) (lf 1116998273120665752) (lf 1794203) (lf 3326247)) (node (lf 119859250954395) (lf 35738221944865) (lf 1613989) (lf 105563317338136)) (node (lf 11611185285) (lf 44535120453641) (lf 62129789829200) (lf 138551887888456))) (node (node (lf 40134926016521) (lf 62125695639569) (lf 14698586323) (lf 9445881518900173848766)) (node (lf 86321931657363) (lf 35738222026781) (lf 16980287645) (lf 3277119)) (node (lf 1812127759) (lf 141300197728417) (lf 16175128745) (lf 123155772080156)) (node (lf 26391030841380) (lf 7315529805) (lf 2007267) (lf 131956428636256)))) (node (node (node (lf 9798992004) (lf 3020201997) (lf 14027448519) (lf 2007221)) (node (lf 918828891648401540) (lf 12148170899) (lf 9076798002144061571222) (lf 9482770506747171700928)) (node (lf 5838659591) (lf 139101174472891) (lf 69825364418639) (lf 3228003)) (node (lf 35736342732817) (lf 14295867589) (lf 139104396091597) (lf 131953475846196))) (node (node (lf 13221666949) (lf 3288719375) (lf 62128917192777) (lf 8523833403)) (node (lf 6493974569610265067656) (lf 9002857884217955877012) (lf 119311307448473) (lf 3277077)) (node (lf 119309428007063) (lf 4362592303) (lf 53332622835744) (lf 1179664)) (node (lf 123708011454609) (lf 118211393167559) (lf 13503584176538181550126) (lf 117660629778496))) (node (node (lf 1122313) (lf 1450033) (lf 123709085524113) (lf 9445872513900345131196)) (node (lf 46732801122323) (lf 8254890043) (lf 15101288605) (lf 3260715)) (node (lf 33537319477269) (lf 292768064666468384) (lf 56631493189671) (lf 123155503644696)) (node (lf 56628003282983) (lf 43985364631560) (lf 62129655382064) (lf 126458065109076))) (node (node (lf 84122371432583) (lf 91882494649641645491191824) (lf 1744981) (lf 141304359002337)) (node (lf 117110136283283) (lf 68723570860061) (lf 1135030266031079580) (lf 3293509)) (node (lf 279240770828025870) (lf 7121298999747529801888) (lf 1974441) (lf 139648446742556)) (node (lf 97318121808009) (lf 14027432077) (lf 2023635) (lf 138553901154406)))) (node (node (node (lf 4630585349) (lf 11879686309) (lf 14966972615) (lf 16712130775)) (node (lf 9961593105863934074886) (lf 33538661720085) (lf 123709622509781) (lf 3187075)) (node (lf 117657878806662) (lf 106115557138589) (lf 123710025195735) (lf 3342701)) (node (lf 53330676293657) (lf 1630279) (lf 16980484269) (lf 1572928))) (node (node (lf 1543577607) (lf 7449468967) (lf 101553310987325458780586000) (lf 16980599003)) (node (lf 7674638256168252833928) (lf 136902151184565) (lf 136904298930329) (lf 3195173)) (node (lf 7969714099905612644488) (lf 8523341871) (lf 6510215200) (lf 117657408552976)) (node (lf 1315075283132653572) (lf 127008023109831) (lf 140203773452495) (lf 136352327729216))) (node (node (lf 40133852209159) (lf 35737416622097) (lf 1728595) (lf 69827176415294)) (node (lf 29138736029701) (lf 4501284810151336230938) (lf 15101239501) (lf 3211569)) (node (lf 6936696433977169445004) (lf 106115691421857) (lf 56631426072614) (lf 139648178307096)) (node (lf 96218610196615) (lf 745549) (lf 1007699) (lf 139652204838996))) (node (node (lf 110510650499205) (lf 106114751766697) (lf 5704810516) (lf 141304358904033)) (node (lf 99516071190661) (lf 35738221912093) (lf 53332690034775) (lf 3342663)) (node (lf 2214830097) (lf 9445602264933327044768) (lf 16712081609) (lf 117659019165736)) (node (lf 483373) (lf 1679501) (lf 2056371) (lf 139654889193596)))) (node (node (node (lf 9463472261) (lf 12684992677) (lf 1712209) (lf 2039929)) (node (lf 26939175854089) (lf 32988905898004) (lf 123709622509769) (lf 3260675)) (node (lf 144128933447761928) (lf 139101174472861) (lf 140202833862863) (lf 3309935)) (node (lf 106113677893785) (lf 56630687899719) (lf 62129856897103) (lf 1835104))) (node (node (lf 4764917767) (lf 12819243183) (lf 132505178595529) (lf 2072701)) (node (lf 10403111059) (lf 136902151184537) (lf 6376087635) (lf 3326245)) (node (lf 7969822190145161560200) (lf 105565935583406) (lf 23757373539) (lf 139647641436176)) (node (lf 12148088997) (lf 1035945575865442438) (lf 1080995317645164718) (lf 117661166649416))) (node (node (lf 40133852209157) (lf 62125695672361) (lf 6107619411) (lf 9445881521099734106334)) (node (lf 46732801187861) (lf 16845889723) (lf 15101173917) (lf 3244349)) (node (lf 2214780943) (lf 141300197744801) (lf 2040039) (lf 105563585773596)) (node (lf 1384489) (lf 1794255) (lf 679987) (lf 136353804124246))) (node (node (lf 110511187435657) (lf 132504104607913) (lf 51682885648454) (lf 141304224751809)) (node (lf 7822230220957683957892) (lf 68723570810925) (lf 69825498701911) (lf 3293515)) (node (lf 4362346521) (lf 46734143692805) (lf 68727060930637) (lf 138549740404776)) (node (lf 1532077) (lf 6376005711) (lf 9224480056518695862450) (lf 1532077))))) (node (node (node (node (lf 1106053) (lf 4094042157) (lf 7449862223) (lf 2072821)) (node (lf 95117487743109) (lf 3557187603) (lf 122610110881943) (lf 141303956119745)) (node (lf 5838675991) (lf 95509714816837451367415836) (lf 69825364451415) (lf 3277139)) (node (lf 18143888220177) (lf 14295834821) (lf 16980517101) (lf 116560312827956))) (node (node (lf 11074117765) (lf 1433647) (lf 53331750395977) (lf 8389615707)) (node (lf 2951695233922430500872) (lf 9002857885867424759972) (lf 123709622493385) (lf 3244301)) (node (lf 88520954929301) (lf 1564735) (lf 1843297) (lf 3342715)) (node (lf 106113677861009) (lf 56630687883271) (lf 69826438291503) (lf 2080894))) (node (node (lf 11208417415) (lf 12819226767) (lf 114912724066449) (lf 8389492796)) (node (lf 29138736029715) (lf 4228358203) (lf 14967070875) (lf 3162411)) (node (lf 119859250946194) (lf 292768064666468384) (lf 1099008066618687652) (lf 109961363914776)) (node (lf 12148056197) (lf 44535120437257) (lf 62129789829168) (lf 139651399532616))) (node (node (lf 40134926082057) (lf 62126769446929) (lf 14295916691) (lf 9408965512754617893054)) (node (lf 99516071190675) (lf 68723839311931) (lf 16980222109) (lf 3350935)) (node (lf 4228079639) (lf 141300197695665) (lf 15503794345) (lf 126454307012636)) (node (lf 22542538801160) (lf 7315497029) (lf 2007251) (lf 138553498501216)))) (node (node (node (lf 1089541) (lf 7315234853) (lf 14966989007) (lf 16443416757)) (node (lf 918828892453732493) (lf 1482805) (lf 9076770979996205891734) (lf 9482770506746634698944)) (node (lf 118207768879251) (lf 103916399665309) (lf 6376054863) (lf 3342691)) (node (lf 53328528777233) (lf 13758931077) (lf 139104396091565) (lf 136351522422836))) (node (node (lf 13221798021) (lf 7449485359) (lf 53331750363153) (lf 8255135803)) (node (lf 7674566190327676371080) (lf 9002857885867424645268) (lf 136903762026649) (lf 3244315)) (node (lf 119307817394325) (lf 69823350956079) (lf 6510329888) (lf 105562780467216)) (node (lf 1351717) (lf 113812943986823) (lf 140203907735783) (lf 123158187999296))) (node (node (lf 13745036271623) (lf 35737416622121) (lf 132506252353681) (lf 2089087)) (node (lf 15944596496389) (lf 4228341811) (lf 16980336853) (lf 3309867)) (node (lf 270233571774644236) (lf 35738289045536) (lf 61029808136231) (lf 131951596797976)) (node (lf 56627600613383) (lf 43985364615176) (lf 16175194349) (lf 131955623329876))) (node (node (lf 92919001325703) (lf 106114751783081) (lf 5704925252) (lf 141304359002305)) (node (lf 86321931657349) (lf 35738221977645) (lf 1135026967093543068) (lf 3342661)) (node (lf 423372451980984334) (lf 9445602264933595545776) (lf 2040009) (lf 98967321215016)) (node (lf 11342749833) (lf 1679557) (lf 2023603) (lf 139653412798566)))) (node (node (node (lf 2483200005) (lf 12685025453) (lf 16040714439) (lf 17114783975)) (node (lf 96216999387271) (lf 32988906012708) (lf 119311441764553) (lf 3195139)) (node (lf 1253401) (lf 139101174472885) (lf 140202833862875) (lf 3211631)) (node (lf 53330676293649) (lf 47834058006599) (lf 1135039063399170220) (lf 1638472))) (node (node (lf 2617319431) (lf 7449600047) (lf 101553901283135817486237712) (lf 16980598971)) (node (lf 1204243) (lf 101716973658265) (lf 136903761928345) (lf 3227941)) (node (lf 7969822190145161576596) (lf 11732696719620923932718) (lf 15101272225) (lf 123154966773776)) (node (lf 1315079681447600132) (lf 118211393151111) (lf 140203773452463) (lf 138551351017536))) (node (node (lf 40134925950983) (lf 62126769446959) (lf 5839167571) (lf 69826371108926)) (node (lf 46730922074117) (lf 12819341499) (lf 16980386005) (lf 3244337)) (node (lf 2214813719) (lf 141300197744829) (lf 60480052314150) (lf 92369446043676)) (node (lf 95668787273862) (lf 181425459019852) (lf 1007667) (lf 123159664394326))) (node (node (lf 92919001325701) (lf 106114751766673) (lf 14295916693) (lf 141304358904001)) (node (lf 117108257235077) (lf 68723839311917) (lf 69825498701915) (lf 3162443)) (node (lf 4362346525) (lf 9445602263833815416992) (lf 16174882985) (lf 123156577386536)) (node (lf 483375) (lf 15906480269) (lf 1859795) (lf 483375)))) (node (node (node (lf 10000343173) (lf 11611185293) (lf 53331750412361) (lf 17249018073)) (node (lf 26940249612297) (lf 103915996995749) (lf 136904298930391) (lf 3293443)) (node (lf 17593863946260) (lf 103915996946589) (lf 140202699612375) (lf 3342703)) (node (lf 123705863938201) (lf 47833655336967) (lf 62129856897071) (lf 1884262))) (node (node (lf 4765048839) (lf 11879702671) (lf 114912858284177) (lf 8389607532)) (node (lf 14161207443) (lf 864792845361676440) (lf 8255135771) (lf 3211559)) (node (lf 3959660571) (lf 139650796044462) (lf 1892579) (lf 85772107743256)) (node (lf 11342749829) (lf 1646665) (lf 1974385) (lf 123158724870216))) (node (node (lf 40134925950981) (lf 62126769446957) (lf 5839151123) (lf 9445881521099734106302)) (node (lf 46732801122309) (lf 9224227824150620029082) (lf 16980385949) (lf 3277117)) (node (lf 4228128791) (lf 141300197728441) (lf 1892553) (lf 109961632350236)) (node (lf 26940786663461) (lf 14631420108) (lf 67076786634802) (lf 138552827412566))) (node (node (lf 110512261243017) (lf 132504104607889) (lf 51682885648406) (lf 141304224686305)) (node (lf 1237015) (lf 68723570810909) (lf 6510338135) (lf 3342667)) (node (lf 6509830169) (lf 1459208065542299652) (lf 68727060930605) (lf 139649252048936)) (node (lf 1532079) (lf 7449747535) (lf 16980582645) (lf 1532079))))) (node (node (node (node (lf 1204357) (lf 7315267629) (lf 7449731087) (lf 16980549813)) (node (lf 95118293082253) (lf 1378133375302656018) (lf 9076798002144061571270) (lf 141303419248833)) (node (lf 47830433718279) (lf 106115557187765) (lf 6376087639) (lf 3318163)) (node (lf 35736342732825) (lf 117111478853765) (lf 16175177933) (lf 123157382692916))) (node (node (lf 13221601413) (lf 3288719399) (lf 62127843418185) (lf 8389615675)) (node (lf 2951695242168969052172) (lf 9002857885867424759956) (lf 136904298930389) (lf 3244303)) (node (lf 101715094462613) (lf 4362592315) (lf 53332689952801) (lf 83572547584016)) (node (lf 123705863905425) (lf 12027736546106405347334) (lf 13503521126143398363182) (lf 109964048269376))) (node (node (lf 13355901063) (lf 16040583343) (lf 123709085556881) (lf 17249050813)) (node (lf 46730922074131) (lf 4094124083) (lf 15101288661) (lf 3195179)) (node (lf 1286173) (lf 35738289143856) (lf 1892455) (lf 116558433779736)) (node (lf 810742502202318980) (lf 43985364631620) (lf 508967238280806448) (lf 117661971955796))) (node (node (lf 79791760533807327459983364) (lf 91880723694654925561987088) (lf 14698602707) (lf 141304359002361)) (node (lf 117108257235091) (lf 33539064504349) (lf 1008926177527169180) (lf 3178821)) (node (lf 4228046863) (lf 141300197695649) (lf 2040049) (lf 131951865233436)) (node (lf 26391030841352) (lf 5167947789) (lf 2007219) (lf 139653010145376)))) (node (node (node (lf 1409359877) (lf 7315365933) (lf 16040730831) (lf 17114800375)) (node (lf 918828892453707908) (lf 33538661834773) (lf 9076798002144061472918) (lf 9482761497348356702400)) (node (lf 118207768879239) (lf 139100906021045) (lf 8523604055) (lf 3178861)) (node (lf 53330676293661) (lf 14295801989) (lf 132507057627309) (lf 138550545711156))) (node (node (lf 7231862348606289805445) (lf 4228243495) (lf 62127843385361) (lf 13946306041455445753914)) (node (lf 7674638256168252850316) (lf 106115288703145) (lf 136904298930377) (lf 3244321)) (node (lf 119307817394313) (lf 8523358271) (lf 53332622835744) (lf 109960827043856)) (node (lf 29140078370853) (lf 127008023060679) (lf 140203907735759) (lf 126456722931776))) (node (node (lf 22541129293831) (lf 26941189333009) (lf 8855378520966094717072) (lf 69827176546398)) (node (lf 29139004497941) (lf 8254906427) (lf 14698586269) (lf 3326251)) (node (lf 103914386137229) (lf 35738154827808) (lf 60480052543558) (lf 136349643374616)) (node (lf 1324083581899038726) (lf 7969930299079227113608) (lf 9445818464107209818288) (lf 136353669906516))) (node (node (lf 110511187370119) (lf 106114751783057) (lf 5704925204) (lf 141304358969569)) (node (lf 99516339658901) (lf 35738221977629) (lf 1135030265628426396) (lf 3211591)) (node (lf 1318945) (lf 9445602264933595545760) (lf 2039977) (lf 1376296)) (node (lf 6789194545579406164104) (lf 13758931085) (lf 2056419) (lf 138554572243056)))) (node (node (node (lf 4630683653) (lf 11879686285) (lf 13893165199) (lf 17114783959)) (node (lf 113811198713999) (lf 32988906012692) (lf 136903762043093) (lf 3227907)) (node (lf 13745439023113) (lf 106115557073053) (lf 123710025162959) (lf 3244399)) (node (lf 87046201075363972785569808) (lf 56630151028807) (lf 1957999) (lf 1736788))) (node (node (lf 4764803079) (lf 4058562945784431820814) (lf 101553901350691461298487312) (lf 17114816731)) (node (lf 1543675923) (lf 136901614280857) (lf 9150593986187843240136) (lf 3260709)) (node (lf 7969822186296669536392) (lf 140200686117051) (lf 17248821457) (lf 131951059927056)) (node (lf 99517413531813) (lf 127008023044231) (lf 140203773255855) (lf 139650862661696))) (node (node (lf 13745036271621) (lf 35737416605737) (lf 6107603027) (lf 141304358756543)) (node (lf 46732801155093) (lf 16845873339) (lf 15101239453) (lf 3309875)) (node (lf 4228128795) (lf 106115691389089) (lf 9076870067985174806694) (lf 98966515908636)) (node (lf 126455112851590) (lf 1695949) (lf 811091) (lf 126458199326806))) (node (node (lf 110511187370117) (lf 132504104607917) (lf 9002984002601856041108) (lf 141304358772929)) (node (lf 117110136316053) (lf 68723839311901) (lf 6510338139) (lf 3195211)) (node (lf 6509830173) (lf 1613893) (lf 1117024664419893416) (lf 126455112319016)) (node (lf 163831125229612) (lf 1695823) (lf 1859763) (lf 163831125229612)))) (node (node (node (lf 11074084997) (lf 12684992653) (lf 62127843434569) (lf 9445854497302812229816)) (node (lf 44533509398537) (lf 103915996881045) (lf 123709622509721) (lf 3326211)) (node (lf 13745371906056) (lf 139100905971885) (lf 140202699579599) (lf 3252619)) (node (lf 106113677893777) (lf 56629748359175) (lf 69826572574799) (lf 1966192))) (node (node (lf 10134560903) (lf 16040468655) (lf 132506252353743) (lf 68727664902204)) (node (lf 7748434236364146507923) (lf 1116998273120764072) (lf 549490837693284378) (lf 3227943)) (node (lf 10404369013426366930962) (lf 1581121) (lf 15906660517) (lf 98966247473176)) (node (lf 99517413499013) (lf 44535120453701) (lf 62129856946257) (lf 126457259802696))) (node (node (lf 22541666230281) (lf 35737416572945) (lf 12470404365078758055954) (lf 9445881521099733975230)) (node (lf 83417800140907063963435012) (lf 1548349) (lf 16980287693) (lf 3309885)) (node (lf 6375612439) (lf 106115557105825) (lf 1892521) (lf 116558702215196)) (node (lf 22542605918217) (lf 1679437) (lf 2023669) (lf 139652339056726))) (node (node (lf 7379454313395251101828) (lf 8855301943827497320616) (lf 47834259308566) (lf 141304224686273)) (node (lf 1677910035) (lf 68723570745373) (lf 69825498701903) (lf 3178833)) (node (lf 4362346513) (lf 1459212463857246212) (lf 62129722466349) (lf 1474612)) (node (lf 12483674284) (lf 6375989319) (lf 2040053) (lf 12483674284))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xab23fac39b08f5 0x194a151c2a30bce 0x115423e47f78c46 0x86c10e81528ff3) (w 0x18f42e9846c8ff7 0xcdc19c81fe8ffb 0x20062e986528fff 0x200e03780770015)) (q (w 0xa9a402c0d7052d 0x202618988078562 0x202e30b851f090d 0x196a406c5990ca1) (w 0x11f2407c5eb0be2 0x115423748118bb6 0x205630b848a9027 0x205e07280f30015))) (q (q (w 0x123a40cc6230c81 0xeac244c4890bd6 0xe1c23b448f8a2e 0x33c14b481b81f2) (w 0x76612081d8903b 0x207e3c585850f1d 0x208615a82b10ee1 0x208e3b885710f4d)) (q (w 0x1e4c412c2b90edd 0x1232414c741104f 0x17f430f482b875e 0x20be2e9864e905b) (w 0x18c4325483188f6 0x1d5c07b875e9067 0x20de2f682a6906b 0x1e3241cc27303fd)))) (q (q (q (w 0x1e5a3c1c783096a 0x1db23c6c77f01ee 0x208641087810572 0x20ee3c880f70fa5) (w 0xf5436687070df5 0x184c30f483d83ee 0x210614582a6907f 0x20c2421c0eb0015)) (q (w 0x2a201c403080e 0x1a8436744078762 0x1ffc1b646cf83ee 0x3bc07887849063) (w 0x13841ee4785906a 0xad43b74835899e 0x84c0ff48458efe 0x1e1c0d48780908f))) (q (q (w 0x212631486528f03 0x11c2425c4d107b9 0x1b340fb484d8bb6 0x213e307861e8d9b) (w 0x2146087810d0015 0x214e0cd80ef0275 0x21560cd831b06e9 0xf72421c0f91085)) (q (w 0xe1423b438b8716 0x3d4073800a90af 0x216e03d813890b3 0x1d0442ec2b70efd) (w 0x3b4071800a90bf 0x218e076813a90c3 0x2a432c5db052d 0x60c29648678172))))) (q (q (q (q (w 0x21ae197834c90d3 0x18c432d486d8306 0x1c9e031872690df 0x1b24438c71f0d2d) (w 0x1b9c1bf48738006 0x21d61ea86f50d26 0x21de187831f03fd 0xf5400188710df1)) (q (w 0x21e627d847a90e3 0x212a43dc1c10549 0x1a8434f484b89ca 0x1a860c1834c8d3f) (w 0x21f634986e706f9 0x210243fc3d50dea 0x188c31e40e981d2 0x220631985fa9083))) (q (q (w 0xf72441c0db08dd 0x10ac29948858b22 0x222631c81fe910f 0x482445c57d0c7d) (w 0x482446c17d020a 0x10c4298488f81fa 0x1d5e06887569123 0x1a5e34c86970005)) (q (w 0xa6434cc5db08dd 0x2256281852c9127 0x190244bc2df0c81 0x1b3c38e489985e2) (w 0x227607e811c9137 0x160244fc3e50c79 0xf5437a86930e1e 0x228e06b877e9143)))) (q (q (q (w 0xf2a452c28b0015 0x22a603288a78856 0x2292439c87303ed 0x18f2452c2a7038a) (w 0x175414b48ab8af2 0x226644c82f101ae 0x7da456c42b078d 0x174c31e46c98d92)) (q (w 0x1941e448af88de 0x1be637c83d49163 0x7fa459c30703fd 0x1902186c31d061a) (w 0x22de23688b58ba6 0xa9a45cc84d0531 0x35c14c421b8436 0x1d5e06b87569177))) (q (q (w 0x22f621584310e5d 0x22fe0c981890eb5 0xa460c5d50ca5 0x1a42349c6930d22) (w 0x1e4a348c00310fa 0x18c432e487d8cf6 0x2316082811c9187 0xd22463c05b0245)) (q (w 0x13f43ef48c9865e 0x2336016800a9197 0x14c2467c0d30245 0x175432048d189fa) (w 0x205246ac29711a7 0x10ac3e248d789e2 0x236e03880ac91b3 0x169a46ec0db052d)))))) (q (q (q (q (q (w 0x118424548df9136 0x15f417d863e91c3 0x239627e886891c7 0x4ea46dc08311b5) (w 0xc4445948e780fa 0x23a60e282a89167 0x482475c5d308e1 0x118423b48ed82f6)) (q (w 0xbdc0c3834e91df 0x143c197865291e3 0x23d603281e691e7 0x23de1cd850f0901) (w 0x11fc47cc5d70a9d 0xdbc13788b291f7 0x3443ac48fd86e6 0x192c2a082a491ff))) (q (q (w 0x187c2f485ed1203 0x9d43ff49038c06 0x20fa482c36f06ea 0x17dc2a2483f893a) (w 0x17cc10982a4920f 0x193a484c2190c96 0x16d40ff490b8b32 0x243e342883e921b)) (q (w 0x145c24349118c06 0x119c28984869227 0xdd410982a2922b 0x19402f872e8427) (w 0xc2418b81fe922f 0x246e0d183749233 0x20f248ec56d0f29 0x154a48fc5a30b4a)))) (q (q (q (w 0x17fc30f49218bae 0x4ec00f82a89247 0x9c41b9492581e6 0x24a62e8854e924f) (w 0x14e2495c6230c9d 0x145c29c492d887e 0x1dc431492f887e 0x150e2a184769263)) (q (w 0x4d2499c3930aad 0xa8a49ac139003a 0x8e41b9493781de 0x24e61cd84808473) (w 0xa8a470c49311c1 0x151249dc01d003e 0x1140ea493d8af2 0x192a49fc24103ab))) (q (q (w 0x8ec42349418b0a 0xa9c1568289108f 0x3dc23b42ad86ea 0x25162cc892a9287) (w 0xaa24a3c5570aed 0x250a4a4c5e30bee 0x19724a5c60d08c2 0x1a7c001494d847e)) (q (w 0x253e28c84888d3f 0x23a24a8c0630799 0xe6c2aa48e98c16 0x161e2c385ce92a7) (w 0x205210dc21b0551 0x1408948158a32 0x16642e24007800e 0x98412f873692ab))))) (q (q (q (q (w 0x256631188f292af 0x1e7a4adc8890cb9 0xc2c0ff495d8ace 0x1814325495f8632) (w 0x258e010847692c3 0x259639682630f61 0x20fa4b3c6230ca1 0xbdc3ac49698bfe)) (q (w 0x16c4444496b8f46 0x21fa4b6c6630cbe 0x9dc1ba496f8af6 0x17bc2a249718622) (w 0xc54156836e92e7 0x19842f48662855b 0x198e14581128cc3 0x123a4bac50f0fed))) (q (q (w 0x12644a5448f8936 0x202607788089297 0x236a429c2b110a5 0x18344a148db8332) (w 0xc7e18f89089287 0xa201c50b0805 0x1a54001469d8d3a 0xe34d80028d2b)) (q (w 0x7da34dc6c503ed 0x1b2c0fb46c58d8e 0xa1e36b828683ef 0xf52363c6f507a9) (w 0x1bec1ea46cb8dee 0xf5637e83d48daf 0x14ea22fc70508bd 0x1c3429d46f58e16)))) (q (q (q (w 0x14ee384853a8def 0x1a6a317c7250c5d 0x1c84363469b8e42 0x14ee390853a8d8f) (w 0x1a52359c7230d65 0x1c8c36246958e46 0x1b2e39186ca8d8b 0x1afa35ac71f0d69)) (q (w 0x1c7c37446bf8e3e 0x1bd638f86f48dd3 0xa35bc7190d6d 0x1c640fb40038e32) (w 0x1bae38386ea83ef 0x1c0a378c7070de1 0x1c1c34e46fb8e0e 0x1b5e38386d68d3b))) (q (q (w 0x1b0a35dc6e50d75 0x181c18f46c38dca 0x1b9649e8644863f 0x21ca37ec51b07b9) (w 0x6c4381c2850506 0x1bf2382c29b052e 0xa2c15446fd8a2a 0xbbc1a747078376)) (q (w 0x1c2e17788c88e13 0x21bc32f82470675 0xe7434b470d8c62 0x11f4240845d0e33) (w 0x143428386d68e3f 0x1c8e19787a48e43 0xdca392c42f0b95 0x64c44349098672))))))) (q (q (q (q (q (q (w 0x8ec12280aa92ef 0x116422b887092f3 0x25f6278849092f7 0x187a426c84d052d) (w 0x25fe3098601092e 0x21ce0e581cd10e5 0x7fa4c0c6310cbd 0xdaa4c1c27504de)) (q (w 0xebc2484985864a 0x212627a8848930f 0x2626210842907a9 0x14b24c5c0cd0245) (w 0x9841a7498d89ee 0x1cac0cf8758931f 0x1b5c38885829323 0x265622b846e9327))) (q (q (w 0x14b244ec16f1139 0x185c4c0499789ea 0x31c07f811c9333 0x267628e83dc9337) (w 0xc144cfc1f70db9 0x1aae00186aa860b 0x202a4d0c3ad079d 0x30c34e49a38756)) (q (w 0x20c03980b28187 0x269e2148532934b 0x4824d4c3310ca5 0x4824d5c0510206) (w 0x16642e149ad80ca 0x1a6c36c8300935f 0x191431e82cb1363 0x26d631386409367)))) (q (q (q (w 0x185c33249b785d6 0x206e306881a9373 0x26ee114822d0ca1 0x1b424dec66d1065) (w 0x26fe13586d18d36 0x122a363c6c70dfd 0x21ba37fc461092a 0x19a44cc49c18cd2)) (q (w 0x271610286449387 0x3824e3c2e51369 0xec2a940e18d56 0x16406a81228d57) (w 0xc5418987689393 0x1aae01c86aa9397 0x1e8c3c9867f0f3d 0xca43158652939b))) (q (q (w 0x19a433687b0939f 0x1edc33f87f093a3 0x19d43f949d193a2 0x27464e887ef0f6a) (w 0xf2a4e9c5ad0cc1 0x2dc07049d580ca 0xb94193834881c3 0x271610389c493af)) (q (w 0xd324ecc0fd0911 0x18ac32849db8656 0x11dc1f684ea93bb 0x27862d7886e93bf) (w 0x1ff22c6c58d1065 0x22824f1c3e107c6 0x95c36649e5841e 0x3ac42b49e7849a))))) (q (q (q (q (w 0x118424849e98c1a 0x27b622b846c93d7 0x27be33a87ff12d9 0x9dc13887ff12b5) (w 0x18d4325495b8cea 0x266c4e4869693e3 0xddc1e449ab9356 0x13fc27a86d693e7)) (q (w 0x27de333883293eb 0x7fa4fcc1690241 0xaa24fdc27704e2 0xe4c24849fd8be6) (w 0xeac1ee49ff81fa 0x206e230881a9403 0x16ea501c0eb08ed 0x26644378a05848e))) (q (q (w 0x28261f889f6940f 0x1cc1c18445079d 0xe0e234800a80e7 0x276a505c621112d) (w 0x344237425384a6 0xdf4375871093b7 0x153a507c581141b 0x14c2508c3fd07f2)) (q (w 0x14742434a138a02 0x19942cb8550942b 0x285e32086210ba2 0xee250cc2f10c7d) (w 0x2ec0a24a1b882a 0x184c251861e943b 0x28862158528943f 0x13a627783d909d1)))) (q (q (q (w 0x2bc058801b011d 0x13be0c7852c8037 0x20b2511c4390a71 0x19bc427482d8cf2) (w 0xfcc0a8808e944b 0x2b405882170046 0x546037800a8047 0x85e03b80f30275)) (q (w 0x19dc3ff83110425 0xab630382ac8427 0x2403f43f38d02 0x24d409a813901f6) (w 0x18542d6895a926b 0x25a63428968944f 0x17fe25985ff1449 0x11da427c671109d))) (q (q (w 0x19b44614a298c12 0x28b621585309457 0x3b4517c0710275 0x17f433d861e9463) (w 0x202630588089467 0x123424584130771 0x153a51ac61308d2 0x195251bc59b072e)) (q (w 0xcbc2818a398b32 0x28f63ff836e9477 0x43c09c4a3f92e2 0xfc09d4a4180d6) (w 0xd8c1514a43826a 0x2916010802d0276 0x192a490c9210fe9 0x118424645418a82)))))) (q (q (q (q (q (w 0x25fe33d897e948f 0x292608081070d3d 0x292e37c83d50e3e 0xe54201c4030811) (w 0x1ad437c44098b3e 0x21ee188887a949b 0x293e17a89c5069d 0x126c528c4490a71)) (q (w 0x17ee29e85fa94a7 0xa8c153828b1199 0x2956067811c919b 0xaaa448c1811121) (w 0x6ec1514907920e 0x16b432d4a57856a 0x146c3304a598c2a 0x1c1a52ec5af14b7))) (q (q (w 0x13f429647078c16 0x5060cd814094bf 0xa8a415c6191055 0x192a530c1bb055e) (w 0x164c30286310632 0x2996220853894c7 0x299e24584130919 0xaec25981a90269)) (q (w 0x184c24b848a94d3 0x29b615b82a694d7 0x287a537c2b3054d 0xfb423b4a718576) (w 0x29d60be852c94e7 0x29b253bc25f0699 0x5ec1a64a6d8c06 0x121c023848a94f3)))) (q (q (q (w 0xed61da848894f7 0x184c230849714f5 0x29fe0dd82a894fb 0x197a540c0610241) (w 0x183c502c65b140a 0x29be3018a6e9507 0x4da42bc60910ad 0xab21b3c13306ce)) (q (w 0xc545304a858562 0x17a42f88a7a950f 0x2a2e0c383489513 0x4e409982b101f5) (w 0x2a362cc896681f7 0x2fa547c17b0691 0x434072828b08d2 0x27c62c289f0817f))) (q (q (w 0xed2548c23b0b9d 0x2a4e28b83b5821e 0x215a54ac2210b29 0x18144a04a9788ca) (w 0x2a6603b83ce9283 0x222a54dc1a90a71 0x119c53d488b85ea 0x20ae234882a953b)) (q (w 0x2a7e31883211281 0xf3a550c18f0691 0x43c244806f081a 0x2a961dc84869547) (w 0x21aa553c1830691 0x119c2454aa982fe 0x2ab60bb852c9557 0x4e254bc0e7152d))))) (q (q (q (q (w 0x143c23d4aaf80de 0x3dc30682a89563 0x2ad61ec85229567 0xaa2385c1750e15) (w 0x2ade30581bb01ca 0x7424f0c51b13c1 0x8740e34ab98d7e 0x122c1db83829577)) (q (w 0xa921c1c6190912 0x20e255ec1bb0512 0x8cc0e7483984da 0x18f255fc54f0aa6) (w 0x37434f4ac18af6 0x110c1ee4ac38196 0x5c452a44398872 0xa400e81ee8887))) (q (q (w 0x1c0e3818296958b 0x285630b84671429 0x188c563c2fd0c81 0x2b2e17d86409593) (w 0x2b3621681810a61 0xbec14a820d0c89 0xcbc400847c959f 0x19444648018a1e)) (q (w 0x2b462598a24911b 0x200240dc4951035 0x5d41a44ad3820a 0x20be417847c95ab) (w 0xaa256bc05f0245 0x125442b4ad98bf2 0x3dc5304adb88c2 0x2b7e1f283c695bb)))) (q (q (q (w 0x2b8630182b7143d 0x2b8e31184fb0c9d 0x27a2572c42d0a65 0xc1c55e49e988ca) (w 0x48a55ec2af0c16 0xefc2944ae7830a 0x22cc3ff892695d3 0x215a493ca3f12e2)) (q (w 0x1b409849718956 0x2bae2cb85c2947f 0x239a576c17d14bd 0x1f425b48e78962) (w 0x2502577c1350262 0x16c44af4af18cd2 0x2bd603e813295e7 0x4ea57bc2bb1465))) (q (q (w 0x20aa57cc2b900ea 0x113429c482b821a 0x112c4d24afb834e 0xfd454a49a58342) (w 0x27de2fe89f6952b 0x298a535c46114d5 0x12ac54b4a638cda 0x20ae250882a952f)) (q (w 0x2a7a4f8c60513e1 0xad455b4a9f8cd2 0x260048a34956f 0x281a129c17f04a5) (w 0xac5224a078c2e 0x249e33a89268057 0x14c2204c50b0811 0xa2c55b4a3589f6)))))))) (q (q (q (q (q (q (q (w 0xae158802a948b 0x30a204c41f0811 0x1c9c3a240c3819a 0x1440f240cd922e) (w 0x19ac4374727839a 0x245e26e875a8e8b 0x11fa55bc0eb0e0d 0x4061cd845d0202)) (q (w 0x2bea57ec39b0a9d 0x11ba57fc519093e 0xe6c23f4b018bae 0x2c16348846c9607) (w 0x37a583c89f08d9 0x2bba06fc6930d52 0x80c0da46a9856a 0x28be0798a2e9613))) (q (q (w 0x2c2e08680e50269 0x2c3625481a90275 0x2a52121c24303dd 0xe3c2a2802f0ad6) (w 0x6e41518949062a 0xac407b860d00ea 0x232e28188ca952b 0x2a587c1bb03dd)) (q (w 0x2c460368a45948a 0x2912587c2b1161d 0x2a545888b0f03a6 0x2b7418388391166) (w 0x13c432f88ca948b 0x1ca254ac5f10bd6 0x155a56ec1770302 0x1f02486c615121a)))) (q (q (q (w 0x1242587c431085a 0x1722588c6170a32 0x117a589c2270466 0x124244445f8976) (w 0x10424444bb808a 0xebc48a4b15807e 0x143c4174b178c32 0x141c23e4b19820a)) (q (w 0x1bcc1d34b1b820a 0x1414285883c963b 0x20161418804963f 0x2c86223844107b9) (w 0x1482476c10511d9 0xcbc5474b238982 0x1d3c24c87da951f 0x125c25687488fb7))) (q (q (w 0x18443ce47db8fb6 0x1f1c2518746964b 0x148e26085228e8f 0x5b23e3c6c1039d) (w 0x1f6c3a34b278126 0x2b0c1ea47478c36 0x2cae34986a29653 0x73a596c60f0f49)) (q (w 0x20b20e7c6c90d7e 0x10ac2e44b2f893a 0x183c30887ec9663 0x246e48c891a9667) (w 0xdc259ac42b10fd 0x298c3ff4b37833e 0x192c31984e69673 0x2bce5798a2a8c67))))) (q (q (q (q (w 0x179e2fb85e71279 0x24f60878b150265 0x1c44c180850155 0x85e15882169677) (w 0x175431182970f21 0xe5423d4b3d8c82 0x2b0c37b4b3f8a16 0x23125a0c39b073a)) (q (w 0x40c34b4b4382f6 0x2d1e05b80de968b 0x2325a4c0db11a9 0xbbc46e4b4b8442) (w 0x2d361bc887091bb 0x11f2499c1c91265 0x250a5a7c50f020a 0x2e409d4b518bf2))) (q (q (w 0x16642e44b538272 0x2d5e0c6853296ab 0x47a5acc1790241 0x11845524b5b81ae) (w 0x20f25aec61314fa 0xba43664b5f8afa 0x2d8e1cd83c696c3 0x2c725b2c6150cb9)) (q (w 0x18545154b1d8d3e 0x2d9e0ba886a9457 0x2da608680e7026d 0x2dae0cc88610265) (w 0x1b3a5b6c17b10d5 0x21ca5b7c2e105da 0x20f25b8c283050a 0xe6c4904b7385ea)))) (q (q (q (w 0x2cae59580669243 0xd325bac209069d 0x1ad43644b778326 0x2dee312863c96f3) (w 0xa925bec16f0699 0x7a25bfc5df0bda 0x167441e4b8180ca 0x2e16311863e9707)) (q (w 0x2e1e55f869d0d81 0x2bf63fa85d715f9 0x4d25c4c4fb0a51 0x1ac09c4b8b81e2) (w 0x2e3e229846e971b 0x2a325c8c0430771 0x3144384b93865e 0x2e5e1418294972b))) (q (q (w 0x10da5ccc69b0e1d 0xca44ee44378d8e 0x2e6e4d586c88d8f 0xb025cec9ab0df1) (w 0x1941e642c1851a 0x2e8611781e6973f 0x2e8e1928261068d 0x79253cc32514f1)) (q (w 0xba431f4ba58362 0x16843644ba78c4e 0x2eae12e83469753 0x170a5d6c5991631) (w 0x2ebe4c485c9040e 0x1b325d8c28305a5 0x20325d9c32d0652 0x3bc3544bb59252)))))) (q (q (q (q (q (w 0x2ee62e88550976f 0x15425ddc5991216 0x4da5dec22f046a 0x83c2e54bbf81ea) (w 0x2e2e0cd8b8a9783 0x237646e85db1105 0x1a5a5e1c3b1079d 0x41c08f4bc581ba)) (q (w 0xf40f34bc780a2 0x2f2e1d380371793 0x2f3620283fb0b91 0x2ece1a782f31765) (w 0x1fe423d803b168d 0x19ac4c04bcf88aa 0x4645ba81b497a3 0x172a5bac1e703c6))) (q (q (w 0xd1a5e9c9e30af6 0xb3614382cd058e 0x2f225eac4011255 0x292434f847f00a2) (w 0x2f5e31286409793 0x7940f4822703a1 0x2f6e26d83dc97b3 0x17c0f44bdd8996)) (q (w 0x2f8601e81e497bf 0x2f8e083805108fe 0x1d643cf8a9f0f49 0x79c0f881d0953f) (w 0x7465ec8b09036a 0x1e6a0f8c6c317b1 0x4143fc46c38cee 0x2f9e26e87b497cb)))) (q (q (q (w 0x2f2434f8b0917c5 0xb240b54bc98d76 0x279c04983270692 0x1ae40e8416b849a) (w 0x2fa634a869d0d7a 0x2f2a575caeb0cc9 0x1adc1d28be31612 0x1bcc36c86dd0d26)) (q (w 0x2f9c3ad46b79792 0x8142e546d98f5a 0x15a431383010f62 0x1adc36c8b070c8a) (w 0xde41f083e50f4e 0xa345e4847f07aa 0xc0622a8b1b08da 0x21cc2ee8a4f0c5d))) (q (q (w 0x2dd416682c50a96 0x2c6c0b5834f069a 0x5ec4d586a700be 0x2c7434e86b91792) (w 0x35422a847f00a2 0x23b4032828d018e 0x34427e850f0602 0xffc40980c701aa)) (q (w 0x2f9422a810508fe 0x1e6c26e87a282d7 0x2c240f342cd8eb2 0x27144d9430183ca) (w 0x1e7a35bc5cb04a2 0x1b763ca86d98ad2 0xcfc14682cd0d6e 0x1bb41be83e107ca))))) (q (q (q (q (w 0x1154236828d1792 0x1adc1bc83d48d6f 0xffc0688b1b08da 0x3540638bc908fe) (w 0x5ac27e8455051a 0x5ae5f28813020a 0x1ade00983c10d21 0x1dba4d9c90b1639)) (q (w 0x2ecc1a6416b82d6 0xc0a4e7c9cf13ce 0x228c409499f933e 0x64c299416b82d6) (w 0x2ece2a485dc96eb 0x7942a581f10ded 0xdec1ca887083e3 0xc5434083748def))) (q (q (w 0x2ae655c86c89793 0x1e6c5e5c4dd0eb1 0x1e4c0ba89ce97c7 0x2d1c23d803b0d3a) (w 0x11b400b847b0076 0xa3440987f9016e 0x1b224e7c45502d6 0x26dc17f8be7846a)) (q (w 0x2fae40c892b0fee 0x1e6c15881a907e5 0x93c3644bed8e82 0xac40d48bc8849f) (w 0x3040b58bec97df 0x1d425f8c9cf1026 0x24ac3e14bf397d6 0x7745ec839b0a9a)))) (q (q (q (w 0x4c4258804b0602 0xec07e81a9026a 0x2fd63fc845508f6 0x1fdc4db89c517cd) (w 0x2f9e5fa87e51256 0xa8c16f88190f45 0x4c402581e9035a 0x2fd615880fd0352)) (q (w 0x2f9c5fa8beb0fc9 0x1ae434a86bd051a 0x1a5c5f982b10d3a 0x1fe422a847b0076) (w 0xec5a389cf17e2 0x2dc236847b002e 0x3040b584550ff2 0xa6a4e7c28d1026))) (q (q (w 0x26a25a3c1af05da 0x18a41ea49a98c56 0x2f9e32a86530802 0x17725f5c20703d1) (w 0xde437b8b410c52 0x2fa25f8c0cb08aa 0x273c3bf4be9802e 0x2fce0b58740939f)) (q (w 0x13743ae85690ecd 0xf9458e89af17eb 0x2fc41be83d107c2 0x1bb406580dd01b6) (w 0xa4423689af9586 0x1fe422a847b0076 0xf041cd8bd897ef 0x2fd41e889b297f3))))))) (q (q (q (q (q (q (w 0x26bc2ea8bf906fa 0x1a5435e86ed01b6 0xec56180cb01ba 0x11b43fc845508f6) (w 0x26be409845517ee 0x273a4d9c0a71655 0x1be24d7c79b135e 0x2c1c0b28401097e)) (q (w 0x1e8c31187f71256 0x204c06e80cb0d2e 0x1fe422a847b0076 0x11b2200c9af139e) (w 0x2ab45e789af802e 0x10040b5881308aa 0x18ac1628652939f 0x5741f08be697eb))) (q (q (w 0x2b0c236852d0a52 0x115423d803b1026 0x100620089cf0ff2 0x9440f382330b8d) (w 0x2fe459581e88b8f 0x1b2435e89e704a6 0xec34b86950d3a 0x2cac0bf8344939f)) (q (w 0x279c36481e70656 0x2fde439869d0d2e 0x2fee3ac831b0f25 0x2ff612d82510d91) (w 0x2fda127c259049d 0xa0c14789e70422 0x245c3d642598d3a 0x2ffe0cb8b26922f)))) (q (q (q (w 0x93c1138b2b03c9 0x2e5a600c6970d92 0xcac3644b9785d2 0x2cac0f34c03864e) (w 0x1b240b680910462 0x5d41a282e30292 0x2fa20a4c6971806 0x1b221a2c39b0782)) (q (w 0x58c0a682ff05d6 0x2cac0e58173014e 0x2fa634b81e903c6 0xbae31382eb0c85) (w 0x30162d48bb905a5 0x300c31689e7068d 0xa4414985dd0dee 0x2d041bc8bf9035e))) (q (q (w 0x1af434e869708aa 0x3012603c0dd0d2a 0x7d40ee826102aa 0x300c5fb83470692) (w 0x1a5c0d782910526 0xb844e74bf7816e 0x2fdc12c829505da 0xf441f283e7163a)) (q (w 0x2dc06e8c070d22 0x11b401d8ac30e3a 0x8c40b6425988aa 0x8a40b649cf845e) (w 0x2fde4e781e30456 0x2c9e5fb8335164d 0x8ac114819702d9 0x574053422b849e))))) (q (q (q (q (w 0x79c5958091046e 0x4fc2ee85490456 0x1ab431788730d92 0x24601d86970d5e) (w 0x58c0aa89b303cd 0xec2ee82d30a96 0x65c0ad80a4846f 0x5b40548092814b)) (q (w 0xb442a881df014a 0x1abc35382370ba2 0x7d401d8b1d0d2e 0x2cac2a581e68127) (w 0x59c16780a70bba 0x172c2d4809302ba 0x24e0fa803b163a 0xb3c2d4826317fd))) (q (q (w 0x7d42ee855105a2 0x5740aa82d28153 0x59c0b182d282b7 0x170c135815b0146) (w 0x78405485d10a92 0x2440fa809303ba 0x21cc60081e28123 0x93c0cb8b268127)) (q (w 0xa3c09f80930422 0x1ab435386e10506 0x78a051c6970d5e 0x18bc10285dd0a96) (w 0x26c0b640a98606 0x152c59581e3013a 0xb1416485dd03e2 0x2944e7409d8596)))) (q (q (q (w 0x18b4364822b03ce 0xa4404085dd097a 0xde45fc86f7035e 0x11541e083bf1682) (w 0x1a5c35786a501b6 0xec06e86950d7a 0x19140484081816e 0x1c740d782910526)) (q (w 0x1a5c36a86af0d4e 0x24605b803b163a 0x1b6c04982fb0151 0x28c14a809d0d2e) (w 0xf941f38b1d0122 0x1a441e883d307c2 0x374561846d0102 0x11ec12c80b70076))) (q (q (w 0x5ac06d87f908aa 0x11b2040c8130802 0xd22048c455068a 0x52460189e705c6) (w 0x2760ba869d0d2e 0x28e12b82f3069d 0x2dc5e78175013a 0x1fe422a847b0076)) (q (w 0x2dc0b58091135e 0x115423d803b1026 0x53204ec0810ff2 0x2cac0b980a702c6) (w 0x18bc2ee854b03ce 0xf841438645163a 0x83410583d107a6 0x6d434881f30412)))))) (q (q (q (q (q (w 0xec34e86b90d3e 0x207c41940a588aa 0x5345f6860505be 0x2fa44e881630f46) (w 0xf9c58e85cb014e 0x1a441e883e107ca 0xec0f48b2b02e6 0x29605287a50f26)) (q (w 0x2a634e86b91611 0x2cac31781f10bb9 0xa1c600824f138a 0x4fe34e86970d3e) (w 0x9ac180854d0b85 0x1ae434b86d51656 0x26c0f841498d3a 0xb1c165816d0bba))) (q (q (w 0x5240b9814d058a 0x4fc0f981f5027a 0xf841f283e7163a 0x2a434883d107a6) (w 0x2f3c048846d014a 0x11ec01d80b70182 0x5ac4d787f908aa 0x20422a88130802)) (q (w 0xf943224081813a 0x11ec574846c8123 0xf84294409b88aa 0x11b405b80dd0d22) (w 0x115423d803b08de 0x26e040809b0ff2 0x1a440bb83e10a55 0xec00b80b7068a)))) (q (q (q (w 0x11b423d8017179e 0x2040b584550ff2 0xa8a040c09b1026 0xf2c1be409b8562) (w 0xde41ce86f6813b 0x11fc0858ac2814b 0x11541bc80a507aa 0x12c452840a58196)) (q (w 0x143428380a48153 0x2f8209fc46d027b 0x526085847f006e 0x143428383d51586) (w 0xf942e5414d88aa 0x9455d415b87c2 0x59e34087e682c7 0x1eb20b6c4dd0f35))) (q (q (w 0x1eda0cbc66d0cd6 0xb320b3c19702ce 0x20427e881301b6 0x6bc17c829a832f) (w 0x7862d68b6483bb 0x175432183e50299 0x11542368291051e 0xa4c322414d9026)) (q (w 0x8c40af80a683e3 0xe9c0f1806708fe 0x1b340498c0117b2 0x7c414a82e905f6) (w 0x1af434986a30d3a 0xf841f283e70d2a 0x1bcc09e837d07a2 0x32c06e8ac30dda))))) (q (q (q (q (w 0x19e4098455029a 0x24e06e813d10fd 0x189c5fe85810c89 0x1ba429d87110bba) (w 0x15541be86e70dd6 0xcc01c83cb03ce 0xffc1fd840508fe 0xa4c0d780dd0126)) (q (w 0x2f5c04884550292 0x53403381490526 0x2040cb881308aa 0x19e22a846d02d6) (w 0x11fc58183c103a1 0xdf437586b8814f 0xcc01c83cb0602 0x41ff83fb08fe))) (q (q (w 0xc0401c847e829b 0x21fc35c839d00aa 0xe6000814d0dae 0x536283850d10e2) (w 0x2dc35c86c1014d 0x534390803910fe 0xe6283850d002e 0x115401c83790db9)) (q (w 0x9840ad8038814f 0x115423680a7814e 0x1dfc5f68792829b 0x53606087a3029a) (w 0x1e7a054c0a90f29 0x5320adc79b0cfa 0x204c033808102d6 0x2a120a6c08109fa)))) (q (q (q (w 0x1d4c3f387b70352 0x84c1b7419782ce 0x1e420e8c2b10352 0x8340da4197832e) (w 0x76c27e808083e3 0x84615887408417 0x170c2d582510b95 0x8c610785808457)) (q (w 0x7441b9823f1165 0x8de33b82b10352 0x6a433b80a90f3d 0x6d40a440a98f36) (w 0x27145fe86b50d2e 0x76c033845517a6 0x1d0405487a48293 0xf9417581490f26))) (q (q (w 0x5ac033803906f2 0x82c0ed808109e2 0x115423680d90192 0xe60ed80810a1e) (w 0x2a60cd81a90ec5 0x32610982370cc1 0x1e6c3a086770152 0x1dfc3c982110f4a)) (q (w 0x19c0b580390a1e 0x3040ed808109e2 0x204c0ed814d0416 0x19c05380808073) (w 0x11540ed803908da 0xf7201cc45508de 0x22ca033c4c909b2 0x19d43f140818b62))))))))) (q (q (q (q (q (q (q (q (w 0x35c23740a78cee 0x206040836c81b3 0xdd40a4c3110ffd 0x22cc51e414d86e6) (w 0x5360a6826d04e6 0x5ae29989a71669 0xb7c15485e70c89 0x29840dd860b036b)) (q (w 0x272a108c2af0417 0x84e3a88a6101a2 0x115423683770421 0x30410980c117e6) (w 0x1ffa108c81317e6 0x84e1b7837504e6 0x204c10888a30e81 0x93e01c876e8423))) (q (q (w 0x1ffc32f84fd014d 0xaa418885ed0be6 0x13c40dd860b14c2 0x15e457540a78572) (w 0x15141aa85ed0be6 0x182c53089490552 0x5bc293814d0376 0x11b41bb801702d6)) (q (w 0x13c422a84f909e6 0x32212cc2b90182 0x1b92064c6770352 0x252416f846d06ee) (w 0x1f940dd860b14c2 0x304064845504b2 0x30405384f10572 0x239c09f87c0814f)))) (q (q (q (w 0x1d9c0cd84fd0fc6 0xae422a878b01b6 0x36c05440c98182 0x15ac06440a98f02) (w 0x326108824f014e 0x191416f86c30425 0x115423680a512de 0x4fe283850d01ba)) (q (w 0x239c3e180a508d9 0x1434283813f0fca 0x2a43bf82b908aa 0x30405380c909fa) (w 0x232a052c211049e 0x4f43c840a788f2 0x6a447387c50416 0x11b41bb84fd0fce))) (q (q (w 0x115406080a50fe6 0x204c108824f0572 0x182c0da82a2814b 0x29605287928193) (w 0x1d5a064c1bb0191 0x2a1c06b878709ba 0x13f423780c10e82 0x4f65f980a508aa)) (q (w 0xc2c3ff883906e5 0x4fe33682130632 0x1d520dac0c11025 0x8dc3b680db09ba) (w 0x1ffc330846f0182 0xe422a877514c6 0x20e4418420b8cda 0x19b418a8abd14c6))))) (q (q (q (q (w 0x2a409f42118572 0x82c108846f0572 0x294278845509fa 0x13743b540a9827a) (w 0x454060819701b6 0x2af441c413f8fce 0x4fc23741979792 0x115409e80a9014e)) (q (w 0x1c32052c793014a 0x181c53f85ed0512 0x2a62ef8836814f 0x2afa09ec0d70e81) (w 0x20c017413f8d56 0x84617886448417 0x11fa11bc77f0f46 0x48412cc69f006e))) (q (q (w 0x11540c980c71492 0x32606487a2850f 0xf52148c5d50529 0x5c5ba828707c2) (w 0xa1e409845508da 0x23b2163c1950e75 0x1154063810504b2 0x1dba12cc3d50e82)) (q (w 0x204c06080390192 0x32622a846d06ee 0x292408b86ed0139 0x9641ff83fb08fe) (w 0x11542368017014a 0x241a04ec8130e82 0x15e416f81bb0c16 0x30404e8b7b17ae)))) (q (q (q (w 0x115423683771026 0xa3401c884517e6 0x15c43b7409d8192 0x2741bc87950193) (w 0x1e8c22a846d0072 0x45e2af879c813b 0x24c1ff84050a9e 0xbc43208bd70ba2)) (q (w 0x11bc01c876f0efe 0x1154052809d08da 0x24c1f282368127 0x1154052809d08da) (w 0x2762588af48127 0x8de17082ed0d99 0x1d52049c0930f45 0xa44320425985ee))) (q (q (w 0x13e427982868593 0x11bc0688be2850f 0x29422a8741050e 0x63c0b542878126) (w 0x15ac190879f0eb2 0x11b400b824f14ae 0x13e427988130182 0xa1c04980a508aa)) (q (w 0x19ac0da80a682d7 0x1e943b7879b108a 0x5ac146833f0072 0xa1c04980a509e2) (w 0x1cf406d873e814b 0x36c5e540a78eae 0x11bc3bf816b8f36 0x13f40498455014a)))))) (q (q (q (q (q (w 0x2961f089928127 0x1dd2143c1710239 0x12c409b42cb8d52 0x134090407d80fa) (w 0xb360828442809b 0xb3e0d4819d0eb5 0x1d02168c19d0eb1 0xbae04982d397ca)) (q (w 0x104c185c4150cb5 0x5bc57743458776 0x11ac40980c10a5a 0x3f4292861b08f2) (w 0xefc34843558ff2 0x11b405b801707c2 0x11ec01d88130a52 0x24c1cec7f908aa))) (q (q (w 0xf0647f8740877f 0x12fa1e8c0fd0ff1 0xe6c08b43e78c4a 0x115423d81178f2a) (w 0x3f401c884500fa 0x1e6c3fc824f036a 0x100604983bf05d6 0x45a1dfc3bf0f35)) (q (w 0xe43b782d1013a 0x11ec06d80c101fa 0xbac04987f908aa 0x24e4098401077e) (w 0x24a08bc59d0b91 0xb4e16982d18a1e 0x1e6a175c571096d 0x93c0d4835586aa)))) (q (q (q (w 0xb4416980391042 0x1b417580fa877f 0x2bbc07280f30016 0x14943fc80fd176e) (w 0x3ee30d847908d6 0x7ae15181eb06d5 0x4c40f582df1031 0x1fdc3fc832501fa)) (q (w 0x208416883bf0126 0x7ae12782d30072 0x11e423583d10595 0x1e8a165c0390c36) (w 0x3ec0f582cb032e 0xe441082d1077e 0x7ba07dc24f05a6 0x3ea0cbc1d300da))) (q (q (w 0x3ee3bf8793036a 0x1a7a0e9c37b1699 0x19420f5c0c701aa 0x74c23642cb8b42) (w 0x11ec01d88f30c52 0x115459f87f9016e 0x204c07d82d10126 0x1e6c03e8794816f)) (q (w 0x2dc07e824f056a 0xb441ce82d10ff2 0x2b4c3a0407d836a 0x1dfc03e80fb0126) (w 0x2de106829480fb 0x171207dc9bb068d 0x59425f424f8b42 0x2fc40e98be70baa))))) (q (q (q (q (w 0x32c2368379167e 0x11bc23d803b1586 0x67404e42b588aa 0xd544348826813b) (w 0xad43ca809d0f36 0x3f406080db0eb2 0x24c01c87f91026 0x1f406c874105a2)) (q (w 0xe601c876f08aa 0x1f614b82090365 0x1d2a049c1ed0275 0x225204ec76301a2) (w 0x83c4d840d982ee 0x6560ca8ae483db 0x19d413d80810cc1 0xad6036800a8103))) (q (q (w 0x24a2168c377116d 0xc8449b42d38b32 0xd5601c87a085d7 0x12cc416437b8ade) (w 0xefe2bd8b5e873b 0xf464988b530015 0x10062e583fd0b89 0x104e2d986150e89)) (q (w 0xf7225ec4c109cd 0xcb407d4507875a 0x149e1df8a1881f7 0x23ea295c0191099) (w 0xf3a29dc5990736 0xb7c4c24549882e 0x18b65cc85808bcf 0x173a317c4fb0fe9)))) (q (q (q (w 0x300a321c5af0b12 0x2464109467d8d2e 0x66c48c83748427 0x84e0cd82128d23) (w 0x84c19c826d06e5 0xbb40d942138336 0x1764352c2970532 0x1aa62ad87648d4f)) (q (w 0x153a356c55b0f39 0x115455846af8bb2 0x1b06356891d0736 0x28f2361cb390cbd) (w 0x298c18d86d58336 0x2bdc25a87c50eba 0x15b43e244b58576 0x197225ac4b50c1e))) (q (q (w 0x1d944af87ff0b6a 0x1b6e31883190636 0x20cc2c986d50d51 0x164e15d85fd0db6) (w 0x139c3ff84c11301 0x17f45048a630daa 0x229a354c2bb073a 0x13c423d46d580c6)) (q (w 0x1aa418c87ff1302 0x11ac3d285930736 0x2cb406d84b508aa 0x196c2e68a828b27) (w 0x282427383db0982 0x156c31885fd1066 0x1d042c988128b9b 0x10644c045938d82))))))) (q (q (q (q (q (q (w 0x1e4a360c6310cba 0x17cc2a045938b26 0x28cc29a84b88a83 0xacc18a82ad0152) (w 0x150453644b98e7e 0x1e1a29ac5fd0546 0x14d42a0c7890c5e 0xaec1ce84550ab6)) (q (w 0x1b6c29a87908db7 0x18bc3c446db8576 0xc543c887870ab6 0x11541ce86db0dc3) (w 0x2a43bf46db8576 0x1b6e36d82bb0de7 0x1b6c37bc3150efd 0xef423c846b0972))) (q (q (w 0x18d414489008973 0x1e4231ac31f03fe 0x8ec2ad86350a82 0x17f422a836f06ea) (w 0x2bdc1ce812d0dc2 0x1e6a2a0c2bb08aa 0x12cc3d2879d0c5e 0xaec22a877f1206)) (q (w 0x1d0437b85410c22 0x12e62c9891d0972 0x1e0c0a383150b99 0x12cc326861b096a) (w 0x1aa225ac60f15ee 0x1e222a0c46b0c1e 0x13f432e85b50fea 0xc543c3895f0ffe)))) (q (q (q (w 0x12cc25a85410632 0x18c4307874115ee 0x164c22a846b0972 0xf6c2608a82896b) (w 0x282429a80ef09ce 0x156c31882b70bfa 0x21f425a87928973 0x15060be811c896b)) (q (w 0x2c0a2c9c4c907b9 0x247435685cd820a 0x1dfa25ac4b508aa 0x8643ff462f8566) (w 0x66c42a883306de 0x12d43d042198636 0x18d64428832896b 0x28aa354c9f113f5))) (q (q (w 0x1b6e59c895f0b6a 0x20ca160c1db0581 0xe425a45918b22 0x1b862b387a0896b) (w 0x48a390cb430969 0x11543fa473f80ca 0xc940c1834a8eaf 0x1fb44fb88c305be)) (q (w 0x15e42cb87571666 0x9842ad85cb0b92 0x13f425a879f0856 0x156c3fa87768697) (w 0xd2e1a584fd08aa 0x1db602a81cd03cd 0x1dde1eb83db09cd 0x204a3c0c7f50f39))))) (q (q (q (q (w 0x21b20b5c34b02d6 0x143c3fa434b84c2 0x1e723c3c7e10f07 0x11542ad87898f06) (w 0x1d5a0b5c16b0f17 0x11e42ad87ed1196 0x1e4633386790fce 0x1d5a3e1c055114d)) (q (w 0x1fd43f4475789fa 0x1f8c27d84550ab6 0x1fa60b587910cf2 0x1e1a3f6c34b0969) (w 0x19e422a87ed0ab6 0x1540e947878f22 0x5ac3c387e88f23 0x1fa612a82368f0f))) (q (q (w 0x1df425a81831469 0x19e43ba842b0cce 0x1dfc3c3877902d6 0x1e840b5c91d0dc2) (w 0x1df62cd8b828ef3 0x5123c3c1af0529 0xfd45a544c5898a 0x1fb624d8b1687eb)) (q (w 0x27823fcc613165d 0x19cc57f48138cd6 0x208624c8b68903f 0x2d72413c45b1635) (w 0xabc0a6482d892e 0x84e15c8212829b 0x742418c5031121 0xabc04041d18cee)))) (q (q (q (w 0x86633682188103 0x3a2419c97b1609 0x1ada074c6070642 0x69459d46b7806e) (w 0x213617e8b48906f 0x2a619080ef0151 0x1732436c4f10e19 0x21b43fa45cd88aa)) (q (w 0x2b442b384b9061e 0x1e742e6874110be 0xcfc2fe845508d6 0x199c307828d096a) (w 0x5ac2ad891d0f4a 0x21b61a5879e8973 0x21c625a85670f36 0x1d041ce86110f11))) (q (q (w 0xa3422a885f10e2 0x12e448e876f0e42 0x19a1cec56f02d6 0x12cc3a044b99026) (w 0xe761ce87a08c23 0x16aa390c20f0b89 0x6c414c45ab9136 0x1dbc43684b48f13)) (q (w 0x1e843cd87a50ace 0x1b04192834c9027 0x183c3cf83dd04c2 0x64c33384e509a2) (w 0x12d41ce83c10e82 0x1c32268c8130ace 0x2472386c6670c1e 0x1c3427884550f02)))))) (q (q (q (q (q (w 0xadc29a855b061e 0xcfc1ce80c109a2 0x204c3338779096a 0x1c4099430f8ede) (w 0x1e6c18787a0896b 0x1e943c1891c861f 0x134622a855b0f3a 0x17fa29ac4dd0781)) (q (w 0x5ac2688535056e 0x1d620b5c30f073a 0x5ac3d0430f81b6 0xe765dc880c82d7) (w 0x1b3a0b5c37b02d5 0x5aa1bdc25d04aa 0xe4c4f9416b8072 0x133426f83dc89a3))) (q (q (w 0xd243f4834c899b 0x1c360d88bd88a6b 0x1d7a3bcc4d50f35 0x1b323c0c4d509ba) (w 0x12fa179c2e305e6 0x12fe282845b0c52 0x1e0e17382f90d99 0xd3a3f4c283052d)) (q (w 0x204e176829b0406 0xf22436c17d1459 0x232c296487187c2 0xf5c1ec852090fb) (w 0x141422d847c87b3 0x17242bf8ba888fb 0x1be45fe84270b96 0x1a5c085871e8a43)))) (q (q (q (w 0x15fe38587588217 0x257a43fc2ef0691 0x22161b983750482 0x11ea360cb390d81) (w 0x12b457b489b8bae 0xc643ff8af29147 0x1e4c17787589187 0x7e40fd833a91e7)) (q (w 0x201e07b88068677 0x2a02480c33914b5 0x16dc4804903830a 0x2406060811e8b6f) (w 0x14e2209c51b0825 0x109429949078a36 0x24c6126834c9253 0x24c249bc4fb0a59))) (q (q (w 0x5dc3b54931865a 0x2bc10f801a92df 0x87e0bb875a815f 0x138c4c0c1770eb1) (w 0x174c3fa498594be 0x12ac5a849af9216 0x141c1e749b1900e 0x7de0fb86e28a0f)) (q (w 0x1c22371c9850f35 0x424085498582ea 0x1644c541098e3e 0x1c7e02c88ce8217) (w 0x262e32782350b4d 0x15da4d9c42b0f3d 0x15e40d685450a7a 0x25442e581e906ee))))) (q (q (q (q (w 0x25461de826300c6 0x1daa349c6930dcd 0x5f43a046e789c6 0x273e0a883ce9397) (w 0x257a4f0c3330ca9 0x2c41ba8373048a 0xae413c8079034a 0x27de08486f893e7)) (q (w 0xf2c1e3801306fd 0x5600a81b29413 0x28ae06980c50d3d 0x1b8a519c39b1161) (w 0x143c4d746e389aa 0x2eb43cf4a358f4a 0x29464aa87c49493 0x2b5241dc83b0ea5))) (q (q (w 0x61c43f4a5785de 0x5e00b83c890ff 0x296e1cd8101170d 0x298e08383a511f5) (w 0x29b608281710241 0x1cfa53fc26317bd 0x231c34e4a81830e 0x5c439f40c38186)) (q (w 0x29b60328a6c918f 0x47a541c38f0a89 0x231c3ad4a85820a 0x2a0e0e28a82950f) (w 0x121a194c3291079 0x2efa558c5190936 0x5f439f4abb80ee 0x11842498486957f)))) (q (q (q (w 0x2b562f2848695a3 0x472432c86508dd 0xf942c04ae981ae 0x28441fd889a95d7) (w 0x8e612082389137 0x1c0a120c66b140d 0x29ec1dc4aef8f06 0x2bd62b687a095e7)) (q (w 0x27fe09089ff0795 0xf5407f81030d3d 0x2bfe1d5848695ef 0x173a582cbb90ca1) (w 0x126c57f4b09882a 0x165c4a34aff8a2e 0xccc16549478726 0x126c28b8a22962f))) (q (q (w 0x17e02f8b589637 0x155a0eac23903a9 0x155e30c84870bea 0x15da58ec6170e89) (w 0x102c20781d50aae 0xf7449785170a72 0x6a434087f9126a 0x132426e84d9093e)) (q (w 0x24d620583dc83ab 0x2c9e2cc82630b91 0x1e743b7872b0f3e 0x106c033892f0f4a) (w 0x127c0d486810a72 0x17942c685ba9657 0x1ffc19c8351081e 0x185c4cc8b1d090e)))))))) (q (q (q (q (q (q (q (w 0x14e449a8b2b0d02 0x136424f81a90d02 0x19a0eac1d50992 0x79a0eac1d50a2e) (w 0x1cac3cf806304c6 0x155c0e487950ede 0x145c1d98539081e 0x1a040ea8067125e)) (q (w 0x29c20eac49f0352 0x29940ea43518bfa 0x1a0426a80670a2e 0x29920eac49f0352) (w 0xa04033858d8a2e 0xc7c354836f0476 0x7545f782b1062a 0x756340849f0352))) (q (q (w 0x25e42238ac5011d 0xc644af89f3110a 0xdd41b988550276 0x6a4340827900f2) (w 0x15e44b0423b8572 0x1e54395879f0e4a 0xc662ef8ad48503 0xdd4125823b0501)) (q (w 0x6a449781d50572 0xb6c340849f00ce 0x257c1ba836f1072 0x6a434081d50572) (w 0x9b411c81ee8477 0x8ec03a8af90052 0x1224087810d0016 0x19c28b85390816)))) (q (q (q (w 0x127c0d481d50572 0x185c55840298d02 0xa458d806683ab 0x123a014c6810352) (w 0x47211dcb1b113a 0x2f42140c121001e 0x1e1a15cc6170a32 0x4c4bd431f85f6)) (q (w 0x48c239846f0066 0x17e42434447823a 0x5ac3cb45fd8bda 0xe43d547258f32) (w 0x221621789508f0f 0x227636787130b05 0xefa4a8c4fb135d 0x26dc32089618c4a))) (q (q (w 0x2586313896092f7 0xdba4ccc2f1068d 0x1fd24d7c1a31232 0x1f22282c45b0a0a) (w 0x26724f9c16b0dc6 0x203c0ea4a658a3e 0x127c29c4a718a32 0x2b1628c8b1c9563)) (q (w 0x2f1256ac63115e1 0x11642374af18196 0x14ca595c0cb163b 0x14a2596c52902c2) (w 0x14645584b2f8a02 0x1b441334ab18cee 0xde42bd87fc8da3 0x2cce28c88e08ffb))))) (q (q (q (q (w 0xd3a59ac8b508dd 0x47a0c8c2650322 0x35434e4b39806a 0x124c5144b3b818e) (w 0x2d060328b5a9453 0x2d261b7884706e9 0x2c7a436c50310d9 0x15545468ac1045e)) (q (w 0x13ce2798528963f 0x13f42944b4b8856 0x2d4628b8a7a969b 0x11fa5a9c51314f5) (w 0xce4191447f8ba6 0x24aa16ac2d503f2 0x11da5accbcd0b3e 0x31434a4b5d81ea))) (q (q (w 0x231606b88c48d2b 0x2d7e12f817f069d 0x296e02d805314b5 0x67c05984110155) (w 0x2d9613089988157 0x24d25b4c4fd1271 0x2dd629c84c709a6 0x106620a84190911)) (q (w 0x244e30c83b31225 0xd3a501c60d1405 0x54a5c1c20f040e 0x51205dc0b90176) (w 0x119450141458986 0xbfc2be86449407 0x41c0268268970f 0x1b34362869d0da6)))) (q (q (q (w 0x1361a783490452 0x14cc29683fb0869 0x10d60c68ae4820f 0xd3a572c3e106fd) (w 0x2aaa0c5c2f70316 0xe1c5ae4b998a26 0x814101829a870f 0x142ae83ba96bb)) (q (w 0x2eb626a87a29753 0xd3253bc17f14ed 0x278c2994bb79806 0x2f16086848c977f) (w 0x2f261eb83db09d5 0x2b6a5e6c3e907b9 0x131c1ee40b98172 0x2f460768132979f))) (q (q (w 0x236a5e9c41711b5 0x152603b843d0a92 0xcc45ecc3bf0c79 0x144428486230666) (w 0x2f3e2698bce97bf 0x1a425f2c493125e 0x172a484c19b1212 0x604299425b84b6)) (q (w 0x259c0b4892a97cf 0x9c44af86a897d3 0x285454e83b884e3 0x257e02986968d53) (w 0x12642434bed80b6 0x5dc2994bef88c2 0x2fce0c7853297e3 0x54a5fbc1830a65)))))) (q (q (q (q (q (w 0x203c4054bf986ba 0x121a5fec40f0816 0x2ffe309849708c2 0x263a374c6e91411) (w 0x16645da4c0182ea 0x2fce2158bf2976b 0x1b02138c67f04e1 0x185c36146c18c2e)) (q (w 0x19b436046c38cda 0x11844d184cc8d83 0x121c1c9854e980b 0x902603c4530bae) (w 0xf5c55a42418a32 0x270630b89c0956b 0x270259bc27d166d 0x11b24e0c5af0a3e))) (q (q (w 0x262c3294c0986f2 0x13fc20e85289317 0x27be30b89ee9817 0x258a606c19b09d5) (w 0x13c4298496381ea 0x13dc41e4c0f8916 0x69413e80b29823 0x304e30c848a84fb)) (q (w 0x219e53e886714d5 0x29d2535c4d307b9 0x257c37c4a758a06 0xf2c57283c892bf) (w 0x305631b8a0495cb 0x274a60bcbed0241 0xcac5b949d38cea 0x64c4eb8b77069e)))) (q (q (q (w 0x2dde20e8a1296e7 0xe4601383ef0721 0x226a1f7c0d30d29 0x175418f43f987f2) (w 0x175c09f46959116 0x19f209fc48108f6 0x95c33ec0ff0206 0x5ec1a4834f0242)) (q (w 0x226e07f8b449117 0x2d1619583270d35 0x1512440c4671101 0xe3630581c5071a) (w 0x1cd24abc95712c9 0x13f4556496582fe 0xf9e22b83e69833 0x2aea0c5c25f0315))) (q (q (w 0xf8c41e4abb8956 0xd3c1a486450452 0x7b2527ca4f138e 0x6ac2c641ed858a) (w 0x2b9e0678ae69837 0x2296151860b1149 0x2cca2fdc6090bf5 0x81c31f4b338c2e)) (q (w 0x2b7a60ec2f5068e 0x24aa56fc84107c6 0x30863fb8c1f846a 0xd422dbc6770b6d) (w 0xacc48843518cf6 0x19ee0fd88368567 0x2a0a403c60d100d 0x6a455848378c16))))) (q (q (q (q (w 0x119e2338b529223 0x28a2541c4691789 0x147c5fe4a2988c2 0x26c630689b09563) (w 0x296a5a9c10f0015 0x1944454a5b80ca 0x22160ed88849117 0x2cc056823d0131)) (q (w 0x8f60b587a2815b 0x1e3e3a880d70f1d 0x1ea25e2c3bf1081 0x237a3c3c7b30f0e) (w 0x247c11a85bf07fa 0x1ece3fb892b0a52 0x26a40ec2fd1039 0x25cc4a04bfd81e6))) (q (q (w 0x2506302867f0b0a 0x308e30b851914f5 0x30960b586e30f95 0x20621ffc3ff17a9) (w 0xfec4954bd58296 0xbc41a743fd87fa 0x10c40c088d0984f 0x1d7c37187689853)) (q (w 0x8bc11a85549857 0x187e15b861e846b 0x14e2616cab10a71 0x2bcc18c4c2f87d2) (w 0x30c62da888895e7 0x2db25e8c07717a1 0x1a4c5724c3384c2 0x30d61c78a288d27)))) (q (q (q (w 0x1da20c4c18914a9 0xcbc53b4a5589ae 0x258c00f8ad8986f 0x1b5a61cc60d01ee) (w 0x17844fe4c3b8a02 0x2b662f28ad893fb 0x74a61ec42b17e1 0x11cc237845708b2)) (q (w 0x43c2508aae987f 0x310628086f8955f 0x85c5578b0b0015 0x2052621c4a10562) (w 0x311624f810d08d2 0x3082623c9890a65 0x10c45f34c4989f6 0x128455783d097cf))) (q (q (w 0x2fb443883ca87a3 0x16a438a87170d96 0x1c560d2885a8b53 0x154242dc9ab176d) (w 0x26aa438c59d0396 0x114c2454bb782f2 0x178432d4c4b81fa 0x2bce2f28af2989b)) (q (w 0x2daa5cdc9311735 0x2dae24483b100f6 0x2dea298c41d0a61 0x313e38983d50b02) (w 0x188c42081ed0c81 0x29e653c82b883db 0x7aa628c6310d1d 0x2fb409181210206))))))) (q (q (q (q (q (q (w 0x7ae4cd83d50df2 0x7aa5b5c4a116d5 0x7ae4c6892916ee 0xf5225ac0ed0969) (w 0x293c2994c5387f2 0x133262ac2f7149f 0x8b42aa4c579382 0x4142404c59844e)) (q (w 0x14a41f1863c98b7 0x7ae0be81ea98bb 0x2e7262fc4a510ad 0x318628481610a22) (w 0x318e009801903d1 0x84a12dc57d04b5 0x18542fd42138cea 0x30561ed8c148bf7))) (q (q (w 0x170c2e482070da1 0x105e20b8b90840f 0x1b4614580e514dd 0x25e405883eb011d) (w 0x24b2047c1f904de 0xac449340b18a36 0x22cc3bf43eb8efe 0x249e55e877e9167)) (q (w 0x24b6263843f07b9 0xf7255ec6e30f45 0xdc25a8c46716a2 0x197a5c8c31104ea) (w 0x7fa632c6150c6e 0x64c1a742d785ae 0xb4e169890a98cf 0xc5618a827106e9)))) (q (q (q (w 0x132c37e8a2307b9 0x147460a4a2389b6 0x31ae28c86c298d3 0x283a4dac2e91369) (w 0xebc4e74a0f87ca 0x4ca415c4a11056 0x2aaa0a8cbd102a2 0x2a4e7c6170a3a)) (q (w 0x13c42964aab9486 0x183446688ee97a3 0x207417e88d298db 0x2efc2808446903b) (w 0x234e0be80d70a5a 0x2d6e3a98b5b0fa5 0x224a637c4c10a71 0xe43af4c7181ae))) (q (q (w 0x55c1f3475f8ec2 0x2fd42968c5d0f66 0x83c31185030fee 0x5140a941579082) (w 0xa6a639c3170f67 0xbec5c28c75841a 0xcc4199883c98ef 0x6fe0df8bfc98f3)) (q (w 0x179e3fb85e71031 0x1f5a5fec01d0015 0x27cc3ea4c25984a 0x31ee1fb83dc8fab) (w 0x20125cac0d31729 0x5ec4c7480585c2 0x246e48d875898fb 0x26b263fc2f50d9d))))) (q (q (q (q (w 0x10ac607cc0f01fa 0x320e0c1898e9903 0x20f25edcc6f17b5 0x2f5c62a4c6f93c6) (w 0xae015877e98ab 0x2a30fc6030c3d 0x2d4c1c14a419482 0x32165ee875a96a7)) (q (w 0xe0a636cc6d0efd 0x2aaa1c1cb53021a 0x3bc1898b0b1276 0x23f25a9c19b10a6) (w 0x2aaa0a4c9050292 0xadc58580ef145e 0xade0cc877f0946 0x1dea555c4e30ec1))) (q (q (w 0xaaa12cc77104b2 0x196c40785f30a86 0x16cc28f886e8a87 0x1cde58787368ee3) (w 0x18fa3bdc59f077d 0x281205bc2fb016e 0x19bc5114a058616 0xc2c57944af895e)) (q (w 0x13b2185c5e10632 0xf6c1eb8539033a 0x288e1788a8e89db 0x2452579c4571079) (w 0x185c60a49158c26 0xc4e189877e961f 0x321e24e8b7517fd 0x156c30785151829)))) (q (q (q (w 0x202c20a886e8a2b 0x23ba405c6170a3e 0x13e42944c89871e 0x18844554c8b8842) (w 0x30fa455c65b0b9e 0x3c44b84b299652 0x17842f8847692e3 0x16c069811e991b)) (q (w 0x55e0ab8818991f 0xddc0d682df1281 0xeae1d58aa29923 0x2b7c32089e51081) (w 0x279627f84f50c46 0x187a551c50310d1 0x2a4432e4c938cde 0x13e429845b18b62))) (q (q (w 0x3be077877e8cbb 0x1aa61ed851d0d51 0x2da145c28b0efd 0x17844b94a918bb6) (w 0x16844dd85c892e7 0xac6158877e992b 0x204a106c20d12a9 0xa424aac187019e)) (q (w 0x2e0c1a78a190406 0x109c1e6420385da 0x19dc5584291913e 0xc743bf4a199222) (w 0x6de0db877e863b 0x1dfa152c2a50efd 0xa9c3bf42a98552 0xc1e183877e854f)))))) (q (q (q (q (q (w 0x1dfa188c3110efd 0xaac3bf40f781ee 0xa8e151877e8557 0x1dfa305c60b0efd) (w 0x3ac3bf40e581ca 0x3ce079877e81d7 0x1dfa07cc0f90efd 0x181c3bf46038c06)) (q (w 0x1836306877e8c0f 0x1dfa157c2af0efd 0xa743bf41b98372 0xa26144877e853b) (w 0x1dfa0ddc1bb0efd 0x7143bf41c18382 0xaf614682bc838b 0x71a15fc28d057d))) (q (q (w 0xa7c3bf41c7851a 0xa86150877e853f 0x1dfa190c3210efd 0xc343bf485390a6) (w 0x24ee49d877e861b 0x1dfa4a1c9430efd 0x86c3bf494b9296 0x21de43b877e8437)) (q (w 0x1dfa492c9250efd 0x23f43bf48e991d2 0x25264a4877e91fb 0x1dfa156c2ad0efd) (w 0x1c1c3bf46638cc6 0x27a64f4877e8e0f 0x1dfa421c8430efd 0x29bc3bf4a6194c2)))) (q (q (q (w 0x2336466877e94df 0x1dfa05fc0bf0efd 0x205c3bf4ab195c2 0x2ace559877e902f) (w 0x1dfa40dc81b0efd 0x2c2c3bf4a45948a 0x28be517877e95c3 0x1dfa55bcab70efd)) (q (w 0xa3459e4217842e 0x2cf65bf877e9617 0x1dfa54fca9f0efd 0x2043bf41d183a2) (w 0x2026404877e8103 0x1dfa053c28d014d 0xfcc3bf414d829a 0xbae175877e87e7))) (q (q (w 0x1dfa054c0a90efd 0x201c3bf40e981d2 0x26c64d8877e900f 0x1dfa41bc8370efd) (w 0xacc3bf409b8136 0x280e501877e8567 0x1e3a0b1c28d02c5 0xe343bf428d851a)) (q (w 0x1e3e452877e871b 0x1dfa452c9fd0efd 0x30e43bf49fd95b2 0x2dfe621877e95b3) (w 0x1dfa18ac3150efd 0x6fc3bf4b839722 0x1b46368877e837f 0x1dfa30fc61f0efd))))) (q (q (q (q (w 0x5243bf4b5396a6 0x150e2a1877e8293 0x1dfa43dc87b0efd 0x176c45d477f9926) (w 0x11c6009801108e2 0x7a25c8c49f0d51 0x142463c41e984c6 0x249c41c4c398a22)) (q (w 0xf2a621c36b1073 0xa6a63cc3fd07fe 0x1fda295c0dd0a56 0x251a649c15f02ba) (w 0x17241e585e30392 0x18c217888503ce 0xef42de861b04c6 0x24cc1e541c983b6))) (q (q (w 0x3b4105442f83ce 0x178e0d7829a8417 0x2b9a143c0d1050d 0x2f54090493380c2) (w 0x1e260698788928f 0x18543328c510cc1 0x3146261814297ab 0x294c21c87ed161d)) (q (w 0x922529c5190a72 0x7f419182d506be 0xb5630b89ea83fb 0x20aa1afc2e518fd) (w 0x1992415c3af1532 0x16cc2b28557127e 0x186424385f10912 0x2de40f84557875e)))) (q (q (q (w 0x6a410b41f18afa 0x118424a89a2927f 0xf7405c848e93d7 0x2ff205cc4d3098e) (w 0xe1442b83cf162a 0x10e4500851708c2 0x134c263849b07ba 0xd6c33240b98172)) (q (w 0xe34046448f8cb6 0x66c0d2831107ea 0xe2404d802f1292 0xac40e2821700ee) (w 0x85e17e82c8811b 0xaa21c6c1a507d5 0xc642fe84890252 0x177c2f682a887eb))) (q (q (w 0x2a6628c8c2c8bdb 0x2faa587c1fb18e5 0xfa44884b79835e 0x22e012808a97d7) (w 0xbc41778aab0fb9 0x9bc0d2836a9557 0x2aee0038aba84df 0x2ff642e85ed0c3d)) (q (w 0x2a8449880a30651 0x3bc1534329831e 0x15b403f43218642 0x4ec5218bfd003e) (w 0x19263248594985b 0xafa639c63707b9 0x1c1b3c13706ce 0x1514110802e98ff)))))))))) (q (q (q (q (q (q (w 0x31fc1a2402f8386 0x2e5c5658b1e8387 0x1e8c24185990c46 0x118422987990f3a) (w 0x4cc0d48c0c8443 0x6b43d2822101fa 0xbc23185950a8a 0x1e62110c6090bea)) (q (w 0x1e7c11083458dc6 0x17c423081c30726 0xeb442c800b0bd6 0x15a42ae83d7079e) (w 0x200c2b884ab0ada 0x2aea0e1c385152e 0xeb400581c3057e 0x15c41c283cf0ada))) (q (q (w 0x12ac2308a971006 0x88655587aa8387 0x71441b86490555 0x2164005802f0386) (w 0x17e430483d7075a 0x12ac2b483cf0bea 0x70e1c28a971006 0x3152241c96b131d)) (q (w 0x9643aa852d09f2 0x1e7a12cc7730eea 0xac43c982590906 0x4cc09b87a302de) (w 0x3dc26984e109be 0x118c1ee85690ae2 0x11840e183bb008e 0x12ac1c283cf0aba)))) (q (q (q (w 0x1e6a12cca971006 0x19843d282d3152a 0xd9c15f83571646 0x11d409b813308c2) (w 0x85c3f543678956 0x6b43cf83670eca 0x15140e381f90b76 0x138426f84d307e2)) (q (w 0x2ea41c985690ada 0x157423083bb008e 0x200c2558385079e 0x70c1ee860904b2) (w 0x15c42fa8a9708c6 0x70e2ea863e808f 0x85e3ac82fd0f45 0x2c3a12cc3e909d5))) (q (q (w 0x196c332868f06b6 0x66c003815086cf 0x196c3d240078956 0x1a3c4ab85c90b32) (w 0x1e7c30d88230f5e 0xef416482f1000e 0x30a43f24007835a 0xeee3ee87ef0e72)) (q (w 0xbc2ca8545000e 0x106c40185f10bd6 0x103c21c825908ea 0xe142fa840d087a) (w 0xf7421d855d0c12 0x11c54b846307d2 0x2e5a003caf508c2 0x13dc2a2883d035a))))) (q (q (q (q (w 0x15e42be857b0b3a 0x6042e585c90a5e 0x30a43b987d704c6 0x2d34399402f8f3e) (w 0xd9c0e3402f805e 0x16642a287a502c6 0x98c2e585c90af2 0x1dd43f087e30e6a)) (q (w 0x157400383bb005e 0x10ec207843d081a 0xfa412c83dd07ee 0x17ac1c2860908ea) (w 0x106c23085f50be2 0x2a5c23180470872 0x21c2003caf50c36 0x77414b87050bb2))) (q (q (w 0x1f843f1876305fa 0x21c4381402f8eea 0xa5c0d781b10bb2 0x94408b41638536) (w 0x71e27983be822f 0x1e921b3c2fd11a9 0x1eac2e4866d0b32 0x1ccc0c682630e12)) (q (w 0x1f543b987d90ec2 0x138c23086e3184a 0x1f6459387328777 0x1e943718c250ee6) (w 0x11842f583bb10de 0x1ccc13185ca8777 0x11d637187730fb2 0x103c21e840d0775)))) (q (q (q (w 0x1c2b4855d099a 0x118c02384390836 0x255c5aa40078ae2 0x1dd43f087e30fce) (w 0x2e2416387b68777 0x96440483bb0a66 0xb1e3cc841b0dc6 0x1b8c12c88090d1d)) (q (w 0x1574163865b0f32 0x10ec207843d081a 0x1c1f4856d07ba 0x118402384390ae2) (w 0x17ac2f885f908c6 0x26f42cc87de800f 0x98c16f82210b92 0x1f64399857902c6))) (q (q (w 0x1b8c61284750ee6 0x106c1f484511792 0x1d841b387dc808f 0x45c0e385ca82c7) (w 0x1ca4645843104c6 0xba43b287550ece 0x2d5a0e3c8d506ce 0x1fbc39c87690862)) (q (w 0xbc3f241c7838e 0x13340b181c7005f 0xc402383cf075a 0x134c21c8506808f) (w 0x2c0378385098e 0x12ac0038387152e 0x10f44d041c78c12 0xb1e0b78a5e8443)))))) (q (q (q (q (q (w 0x8e1e780430045 0xb1c011841b1699 0x8842668163005e 0xc406084ab008e) (w 0x130412c402380de 0xeac24483cf099a 0x1bc255810f0762 0x215c4a185710046)) (q (w 0x2a5c00581c70aba 0x25c430484ab070e 0x1e2b48385000e 0x1e6a011c4d50fa9) (w 0x17c395402f8172 0x58e0828798808f 0x2b6c40d80eb0015 0xe8447c847a838f))) (q (q (w 0x6ca110c4f90b36 0x2dc414c4259949a 0x2f7c4a241df83be 0xd9e3398a5c858f) (w 0x21221c3c89b0241 0x228434d89f5183e 0x1604605870f0e22 0xeb628189a88757)) (q (w 0x13321d5c20f0755 0xf40e743b19016 0x103e17087e88777 0x210462e82c50755) (w 0xeae31187f70c82 0x10c6035810f0261 0x127448a84670771 0x2c4c5dc443b8c26)))) (q (q (q (w 0x37a21ec599192a 0x3c08c869d16c2 0x24a41e684590296 0x22841bc8425160e) (w 0x21041cf820f187e 0x13d427f864113ca 0x101436341198c46 0xf520a5c8a10c5a)) (q (w 0x2ee2228c5090a22 0xf72231c9bb044e 0x10ea233cc2f1532 0x29321edc55b07b6) (w 0x640d9845706f2 0x35c638846f08e6 0x11d65788c3e8877 0x111e23983e1088d))) (q (q (w 0x13642648c7b187d 0x120e3188c6a88f7 0x12ae15781b90545 0xf5c00d809703fd) (w 0x91e123833c8037 0x4ae243812b0921 0xfc4273853f1101 0x10dc37444c989d2)) (q (w 0x142c20144df8df2 0xe721fec3fd0b46 0x1abc14a439d8b32 0x37457881b30746) (w 0x2ddc60841b38d6a 0xdc06f43a38a5a 0x37e1e683c7001e 0x86636182190979))))) (q (q (w 0x1f7a026c2030099 0x1e921e6c7d302d6 0x1e62201c7a31082 0x13a63cb84bd8072) (w 0x16320eac3af03a9 0x6ec3b744f3893e 0x173c2cb865089f3 0xc1c62880be8a0f)) (w 0x1834466800b0626 0x142e07b82b11296 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289377796),(3,14295834777),(4,75264118746180302954217619),(10,1315075283132653589),(11,328801257114370053),(13,515045625116864774940935815313),(17,139102583955552),(20,1139534415212847257),(21,77681453790995006733983796),(23,118211795820640),(28,8120885333),(35,79167588868118),(38,1393949035865217486133147554436188881264197636),(47,22541666271249),(51,16980385998),(57,7969916788280344584325),(62,88253540411941717050294276),(64,77077913330981370791796788),(69,918828893057712269),(70,65289410719586457329115188),(71,3914977999496187675971710406951044),(72,68724644683836),(73,65288783422208158022705300),(77,7121289979352054923316),(78,8264843990133075779605),(81,292758717542432797),(82,37480722203630075017469996),(83,702645110458195989),(84,9335164991570600730676),(85,62569032400989367489888392),(86,62871743399174749788635270),(87,515044718533180521813973803150),(88,77380661380305078804144288),(91,563017027187785773),(92,123709488275657),(93,6936696433976968110220),(95,968358592548855860),(97,122406432604747098205863942),(100,1646632),(102,900803498021822473),(108,8523620381),(111,198092471690860207566194122770),(112,25389360799404313821626372),(114,84122639949876),(116,1139511871331786804),(117,117107988783156),(119,86321931657268),(121,84122639835188),(123,117108257234996),(124,117107988668468),(125,572024227247915055),(128,463918595274121235),(131,101553901355192311743774736),(132,1787980734951661572),(133,184665178854596613),(139,508963388110790697),(140,2576175538527306904300223115894830),(149,74357129229057803179991193),(158,83568588398613),(159,10847149437785721061416),(160,8043649699386536173714),(162,12483518610),(164,77380661164109752943386676),(165,2576143351179295940261280410353708),(166,9445881489758484693044),(168,534850851397385166723711402130),(171,69827377766485),(173,141304223629408),(177,14361501719),(179,1157564200911634496),(181,16979255381),(182,16979828832),(196,436878302859436054),(197,562985690300915729),(200,508942496047505425),(202,53331213426705),(203,55617081744409742328144007),(217,65965170610924192557909015826998296597),(218,9999933525),(219,95119098552372),(220,92919806599220),(221,11342749748),(223,7121289984299857125428),(224,11611185204),(225,68726724984883),(226,11074052148),(227,968391031362994228),(228,9076343081947317477393),(231,2140029502325107515398),(232,77077322904563871630131252),(233,27203967239142594794635270),(234,9408879932815282159817),(236,126456656355462),(238,238715522013962260),(239,255031667983396377978766172164),(240,9445881521099398504638),(244,508929300297293832),(245,53332018798617),(246,38388006747047917942849564),(248,309519165997400627436425879556),(251,175375997321260),(254,42374254122180900571708623038769758350),(257,562985691106353184),(259,279807697290302658488111005712),(261,59243416400322270162124933),(262,4685981958108189401125),(264,68726725025845),(265,9408924951216282378393),(267,138548934582325),(268,347130056165930514056990507285861568544921),(269,9002839868169843277876),(271,864776896872185889),(272,508963389251969103),(277,906210194089666827543739220009),(280,1639371844329504829),(282,56629546967087),(283,1819489987679658030),(284,9445602261634188107936),(285,77379554458557169306640404),(286,8322211925),(288,77078356133924276428005582),(289,72240106916522971331068040),(291,139654017310906),(295,572019282331172911),(297,4362461201),(300,27203708975702418741567492),(301,563012081197359145),(311,58337681405931764069900433),(312,139104395731121),(318,72845455346594921403482248),(320,17593863946245),(323,46731190542358),(324,12550823988),(325,12013690932),(326,9297843628468399939605),(328,4612235519709502054408),(334,103915862663220),(335,103914923008052),(336,134702859329588),(337,846777896022474804),(338,9002857885867223318580),(339,9002857885867223187508),(340,9002839868169239298100),(341,9002857882567748780084),(342,77380587377133458105204788),(343,106115288604724),(344,106115288473652),(345,1121520016703365172),(346,761192459464155268),(347,9187446908949172985908),(348,1148557008301646014),(350,864792844556238901),(351,1116998273120665653),(352,1116994422614433833),(355,572025879736934463),(356,68723503702052),(357,572024230469156911),(358,47832312815641),(359,1013398437112578076),(360,108310284640316),(361,572019281996005446),(362,9408839394920943370390),(363,138001394286764),(373,9334881253798960111668),(377,1819489987679600669),(384,10773132748769539981316),(386,37478951172067865758367772),(387,106115557187636),(389,5192928282312841019316481390469320),(390,103915527053364),(391,85767611654165),(392,106115557072948),(393,106115556941876),(394,77380587593311189632024628),(396,1103503968993730758),(398,103915459944500),(399,562979093835259945),(400,76473560930493464069742644),(404,2576106207235092483328596299292701),(413,12886466733),(418,16980295893),(421,572019281593114665),(424,1139547609352380569),(426,16643711061),(431,1842040971433844782),(435,1148550411231813822),(445,1842034374364053553),(449,8523395679932774555780),(451,1787946645929918468),(453,119861063303365),(454,9408924951215208538164),(456,116561655931021),(462,572019281995743270),(465,29319255359548623061090336),(469,4686036006254808907849),(470,8523620411),(472,77380661434343326463205586),(474,8191327264457945718919),(477,2619698892536864374823),(479,37783101318059662709833774),(480,85772108210197),(486,1144053407936053374),(488,64987179224154252283945096),(490,224306412503116),(492,123160269340877),(493,1121520016971981000),(499,563001636575420442),(501,9408924951215678365748),(503,1769943792292634630),(505,76472859994754358489284660),(506,4503229787094710572013413173723188),(508,56630687965263),(510,4686036001306335371334),(511,69827377619015),(512,62129655373872),(513,17047715948),(515,968384434159108228),(516,572019280922140745),(519,35738087759892),(521,1148557008704381135),(523,126457260597391),(524,1076479072627450006),(535,4990062091780815136696132941717512),(536,64986551926765506207555719),(538,53331213131793),(539,33853465129440271045066768),(540,123709689569481),(541,25692551687678281461858329),(542,572019281995890735),(545,29139004497942),(547,3136311326983541956628),(552,224308895670348),(559,14757823148216879308818),(561,572017632728195119),(563,633902377437149885506078302368),(568,3136185197056112009221),(570,14647097643379563339782),(573,9335065857947334770694),(574,69825095983126),(575,67625804152854),(577,1148557008301646017),(580,999917878962077846),(583,77078245480485829779923105),(597,7121289982100498325556),(599,9408960997607634895005),(602,65287897924442826694860933),(604,1148557009711145185),(605,999917878961823879),(606,14362288213),(607,69825095983130),(610,122608030015634),(612,4990076948874602111767455133376668),(614,16980287694),(616,109414628007944),(623,2271867587300460226150969687719952),(628,14363033721),(630,5192920848324896140774745310879897),(631,53332622712861),(633,77379554458557166556225681),(636,11073388584),(642,572013783632502857),(643,633898146602546530435076145214),(645,64987621986540568125145140),(650,9445881520549575532763),(656,980486898678163469707078221865),(657,139653010940110),(659,2535603291981519605143532657352750),(661,46733271146501),(664,436900846203641888),(666,14905478154053499658272),(669,4685981958110806876182),(672,53327991848980),(673,348491517859483579956704191059144727494708),(676,534852666298923245296348700805),(683,77077544396112542662516937),(703,85770430324789),(707,9445818464105330745520),(710,77379554463065167384281233),(712,9445881522748867059900),(713,139103322095820),(724,20937612838337926415639070233078210578),(725,38085258954455229361668140),(728,633902378359595188228338614447),(731,1148541613930717359),(739,4169450593401734242312),(742,463918596079820825),(753,270245117720600596),(755,58337459990946486665846878),(758,1112490274037334068),(765,9408965504506602864818),(766,999917878962077875),(767,1148554809278136473),(769,16712114228),(771,16980549684),(773,2007092),(774,16443416628),(776,136904298930200),(783,9445854497300932665396),(790,4132561606655657492524),(791,136902151184436),(793,5192923329947888899567644306800796),(794,77380661434358719827263676),(801,77380661380295732351074477),(814,436896997912944672),(816,1153061708313116862),(817,963868736682508340),(829,7121222419309793493125),(830,2398360480549699772420),(840,77378373727307819205763225),(841,25390135751803844320870404),(842,4612194960922965811241),(843,218254266122244),(844,5704671252),(845,213858904293420),(846,222652312633348),(847,224851335888900),(848,53330676531248),(850,88253983147315782721110020),(851,88255237579957639766507524),(852,77078097834465200302645448),(853,56631425687559),(854,2039910),(857,3219749),(858,3252517),(859,342312608973602825),(861,3350821),(863,3252519),(864,1148557007630491841),(865,9408979025751449460929),(866,216057927548972),(867,69826370871355),(868,217707194990636),(869,216060075294796),(870,222105241501740),(871,224854020571180),(872,9187347846799801081908),(874,4169401049959085973521),(875,222657145061452),(876,1646704),(877,1148557008704118973),(878,917576),(880,1974392),(881,16980287575),(882,9003029029249193320508),(883,1144053407868239900),(885,3318085),(888,3318087),(889,1112492474402766900),(890,26643054691),(891,139101174472756),(892,217709342736460),(893,3318097),(894,140202833862860),(895,9076798001594171465878),(897,18135842856281024290144260),(898,18135842856281025699545094),(899,828755250102034484),(901,69823350874141),(902,88859811116179601865359365),(906,65289410719603500095029393),(908,14647106647829904506884),(911,238713322386694149),(912,508967235126427693),(913,17046183999),(914,16980295892),(915,463893304023654407),(923,8855337954478413062225),(927,328785314934104084),(930,9408979023553500029150),(931,1121515609998917656),(939,463924093772275785),(943,963886878959804444),(950,463910897015136263),(952,77380661434359820211380431),(955,123159531085980),(956,16980287584),(957,314474553079813667132507897902),(958,34156250045217882449068076),(959,77078208586990535132258356),(960,139103321096220),(961,1819487788119474205),(962,689132662241525788),(963,1117010369560707136),(964,238718270792998917),(965,1121466132042784841),(966,84122639433780),(967,846777894948618292),(968,222854899623056136559195734025),(985,56826376431345253139759244),(993,4169401049959085973511),(995,1819479540909793286),(1002,139103255052384),(1005,977398225181523992),(1012,32989308690452),(1014,1040455223679312073),(1018,463922444504809545),(1019,69827377741886),(1020,1139547610023649464),(1021,6383316631413488566420),(1022,563012081533165641),(1023,140200686117036),(1024,69824827367446),(1026,382841706414252057),(1027,7859182273494391136308),(1028,869292595154722868),(1029,77380661434343326463181007),(1030,572024230469492798),(1031,1153061708313116883),(1032,51682885394454),(1033,292763115857379348),(1034,9408852906269715611798),(1035,84122639843380),(1036,8523849788),(1038,68723033743385),(1039,9408924968811555397777),(1040,7933059319581075726472),(1042,106115288473640),(1043,6107619353),(1044,101709120864280),(1045,69823436044572959950012569),(1046,75264118773201901591314632),(1047,572017632124526614),(1048,69826572460049),(1049,25692551701199523959324676),(1050,14295875741),(1052,106114751733812),(1053,9371617095063800545304),(1054,3320765255823988736044),(1055,9445854496202025525432),(1056,8523849836),(1057,117107988676660),(1058,101715093651496),(1059,105015844151461),(1061,16980230301),(1062,68725181423645),(1063,9408961008054002262200),(1064,118207768879236),(1065,7969862720892540354612),(1066,77380587377133459179020441),(1068,117108257235078),(1069,25692071959737426325536793),(1070,136901614051380),(1071,136901613223960),(1072,86321931657350),(1073,65288783381671362859958405),(1074,46733271146516),(1075,9187478466036428349572),(1076,6510329921),(1077,69823350833184),(1078,572019281593180185),(1081,31131979875570177766735876),(1082,3320792278522472734724),(1083,139100905914420),(1084,572010484829143110),(1085,9002880403865360244788),(1086,139652338819104),(1087,292768064196550681),(1089,46734747541533),(1090,74962403908141016968142865),(1091,62128917127200),(1092,140204578291884),(1093,2693517401725474119684),(1094,436896997510029337),(1095,83015275585544),(1096,62128917299217),(1097,46732801245204),(1098,8523620384),(1099,12684599418),(1100,562996687028002841),(1101,218254736023556),(1102,4575283464424686731308),(1103,68727664648261),(1104,4132561614353581309996),(1105,9335174032858474356889),(1106,1130504672546816052),(1107,508960089106333704),(1108,4169401049959085973529),(1109,5192928282312693481392688195829885),(1110,508960089106333764),(1111,68726725189652),(1112,328801260268757017),(1113,106115557081140),(1114,8389287996),(1115,68725181546556),(1116,382843355278901268),(1117,382835108740366361),(1118,900799097895395409),(1119,864776896871931929),(1120,69825297104947),(1121,9408979023553701093565),(1122,391859900382445593),(1123,328785314732777492),(1124,69823350931488),(1125,139652338819167),(1127,238708374114467845),(1128,53332153073696),(1129,563003285439946777),(1131,9408812373322977427551),(1132,9371846778646742966353),(1133,7674552683927042113669),(1134,46733606690845),(1135,33854018585804027250196524),(1136,9076811516241478590614),(1137,563017031214342189),(1138,6510272577),(1139,68009493773195773224362132),(1140,828760197904244788),(1141,67625669918740),(1142,47833118089224),(1143,9002984003701568995476),(1144,562985690770677785),(1145,105563585749045),(1146,328789163828887577),(1147,572013783363952662),(1149,495452589698629654),(1150,77378373754333814076874804),(1151,85767611424789),(1152,81915294171144),(1153,328778717394550801),(1154,77380661164111953577377937),(1155,77380661308242536427020448),(1156,77380661164109754017226905),(1157,572024230469492830),(1158,77077544414117043620905126),(1159,9187577550725923217592),(1160,9408852905719489896601),(1161,8523409190731657134287),(1163,1139516265283977244),(1164,106115557081245),(1165,77379554359465331444269084),(1166,2039880),(1167,38387490413869084560539692),(1168,463922444504735782),(1169,1153058410315055288),(1170,604180027954728311956192665652),(1171,106115422822452),(1172,53331481927712),(1173,69827377872990),(1174,1085491219550314700),(1175,77380144799408473029337248),(1176,571992889958408224),(1177,328791911802544145),(1178,119860794851527),(1179,69825498636320),(1180,463922444504735766),(1181,846777894210412596),(1182,67103352950413652806238343),(1183,68010047252092371845816372),(1184,9335137976572322480292),(1185,7969952822025031721012),(1186,572025879736934494),(1187,38388006589401038250483720),(1188,1022418281489924148),(1189,968391031027605556),(1190,77380661420849018577494191),(1191,9408852906269715513494),(1192,4685981958111478079561),(1193,495452589698654246),(1194,292763115857354777),(1195,1080969473349263401),(1196,69827377684545),(1197,9408947495607329104049),(1198,2039920),(1199,222852783929084810472502403076),(1200,4612240023311276949550),(1201,73752444949314401802985605),(1202,1008885487811174433),(1203,69827377872958),(1204,1121520016703365304),(1205,138548934615101),(1206,77380661402831873436532908),(1207,1144000075715584033),(1209,138004548583588),(1210,69827377684542),(1211,508960089106292761),(1212,7047444454062500708488),(1213,37783101318053064432009245),(1214,9076766473646993752159),(1215,9335174015816044126392),(1216,10469777441),(1217,106115355779217),(1218,35737685065757),(1219,74357461301979076928020630),(1220,1837530776884428881),(1221,110621398517234025747955790),(1222,6510305312),(1223,508942496047636512),(1224,106113676836880),(1225,4575283472122610548780),(1226,6107602964),(1227,69825498669088),(1228,562985691710398512),(1229,46731391868947),(1230,1148540514956067020),(1231,37479061866046405432672284),(1233,9408812373322977894601),(1234,8301940153461960220805),(1235,62128917159968),(1236,8523595835),(1237,1787975784061992985),(1238,328785314934104086),(1239,77379554359468630516023453),(1240,64382716368408277247270964),(1241,131947905556553),(1242,8389091381),(1243,8389091357),(1244,9408965508355497582782),(1246,9408979022453853921468),(1247,33852284393686771224117264),(1248,1148557009375387855),(1249,9408979020803647135934),(1250,8389009453),(1251,8389140539),(1252,382828510462550021),(1253,10201341985),(1254,141295566585920),(1255,1148538315999994006),(1256,1157494381789184064),(1257,9408924972110560370878),(1258,360328107062009881),(1259,68723839295520),(1260,999917878962077719),(1261,46734747344921),(1262,69826370846779),(1263,5111771402567281864138860839272596),(1264,69826371108911),(1265,68725181653069),(1267,1819489987478298665),(1268,972894630990471220),(1269,1148536116775346377),(1270,6107603012),(1271,9408924967162288283820),(1272,1153060609002537147),(1273,139103254085719),(1274,1824027674583752780),(1275,28413077566733106960474116),(1276,427876601364160520),(1277,132504104681649),(1278,950360687451996212),(1279,4990022472863264430258459691393032),(1280,981902929958609095),(1281,972894630654926900),(1282,633902378359595187678180262087),(1283,633902378470248625024578281678),(1284,11953868506118054551622),(1285,16845873277),(1286,1643855650264489988),(1287,4132561604457372418052),(1288,56631426162767),(1289,53331683303456),(1290,1148538315999994054),(1291,631423777164660361275428536358),(1292,77077323008161510090875033),(1293,1076486768202145926),(1294,119859250946199),(1295,9445854496201354182809),(1296,62128917299273),(1297,572025876515299353),(1298,9408961008054606430392),(1299,1148550411634352305),(1300,1013428127954141332),(1301,1842001386330562566),(1302,508960090515644448),(1303,65288783381669163299807284),(1304,65288783381671362860032133),(1305,3800421132488487018521),(1306,1143976434672001097),(1307,508963389319012425),(1308,572019281996005438),(1309,572019281996030017),(1310,77380661164111953577476256),(1311,55616823422429918951276679),(1312,534855083523211044262495002756),(1313,7969822190145161560199),(1314,959372834844647476),(1315,9076770979996407218326),(1316,1080933736470208537),(1317,232759931426677612220204130308),(1319,37782510936674313141977120),(1320,76774168752124574848057392),(1321,77380661308242536896733344),(1322,1135030815450693660),(1323,35738289086493),(1324,9445881521099398504670),(1325,3800470679781304901641),(1327,6510272544),(1328,869298093518127156),(1329,495452589698260999),(1330,140202699579596),(1331,9076770979996205965462),(1332,9187491964736656031892),(1333,123709689602254),(1334,391853302507347993),(1335,9187347846801478811700),(1336,77380661366794279854874822),(1337,9002984002601856114836),(1338,8523620377),(1339,35738288988177),(1340,77078356066362024941453337),(1341,9076798002144061571207),(1342,1121518367436087431),(1343,508929300297359377),(1344,2693517391279308349460),(1345,9076770979995400216723),(1346,47830433693704),(1347,58034195054451157687803924),(1348,1130525566757953671),(1349,292768064666312729),(1350,572025879736934462),(1351,69823350931481),(1352,563017029201076269),(1353,8302007728900203028615),(1356,77380661308242536896782496),(1357,77379554490087314971697305),(1358,9076798003793396162695),(1359,1139479982473904156),(1360,436884902144081949),(1361,8523620417),(1362,4990042282019735149658621567631494),(1363,53330676531260),(1364,69823350833169),(1366,6510329885),(1367,7933005276386017091719),(1368,1153058408234164276),(1369,7859141735599247138868),(1370,139653010940109),(1371,959367887042273332),(1372,3763397025106856566790),(1374,14295203927),(1375,436889298781020180),(1376,68727664943181),(1377,1842018980395655174),(1378,1148557009174143191),(1379,68727664451613),(1380,69827377405981),(1381,68727664451629),(1382,53332622778385),(1383,68723033915437),(1384,9076811516241478590662),(1385,69824827367449),(1386,140204713058492),(1387,184665178586120209),(1388,65289853400911828973822004),(1389,118211795820692),(1390,85771571437601),(1391,572025877320769606),(1392,65289927187891973176582196),(1393,572025879535558743),(1394,11953868502269360668676),(1395,238706724847099912),(1396,382835107532316694),(1397,1639371844329447468),(1398,6510272537),(1399,1000271571706995785064201109508),(1400,1787975784867209222),(1401,25692736177649662017519660),(1402,1646712),(1403,3320765255821773955076),(1404,65289115463598735545761925),(1405,77380144799411771630887057),(1406,495452590168531017),(1407,9076811512392852299977),(1408,6644473876),(1409,463918595878494230),(1410,572017632728301606),(1411,563017029335531597),(1412,77380144848943670346965168),(1413,1143983028855808020),(1414,68009936535594184767340680),(1415,58337054090517623159799948),(1416,9408852905719624155286),(1417,62127776063527),(1418,999917878961578119),(1419,69827176570927),(1420,69826371051545),(1421,9445746393866841956512),(1422,5704417299),(1424,123709689569425),(1426,16712130662),(1428,27203967239144244330799110),(1429,5704687635),(1430,6510215231),(1431,6510215247),(1432,508967237542551600),(1433,1148541614467752086),(1434,68725181480980),(1435,77380144655278989489971345),(1436,175654130839355399),(1437,1824004580007124998),(1438,1112492474402897972),(1439,572004986935435337),(1440,3136275284443231625238),(1441,47833118089236),(1442,213859374194732),(1443,292763115857453076),(1444,77378373745327715944538272),(1445,508960090314432585),(1446,6510272592),(1447,69824827506713),(1448,74357239914028594649202823),(1449,65289927228437564230934580),(1451,53331682893841),(1452,572025879736737840),(1453,76774611649632621593542664),(1454,29140346839060),(1455,35738154770449),(1457,463918595744276548),(1458,4612194960923569856553),(1459,69823350833181),(1460,463924093772177430),(1461,67103315993873461336522897),(1462,69823350833177),(1463,1842007985816510510),(1465,309514329593235979306726195225),(1466,77379554490087315307290784),(1467,53331616145440),(1468,490921499461754888),(1469,8389492827),(1470,88515048620080),(1471,7933005281333819416628),(1472,328789163828871193),(1473,77378373754327766762922036),(1474,69827377856572),(1475,68727060406301),(1477,65289853441461269392728214),(1478,65288783381669163635449991),(1479,14160666644),(1480,631423777459965944126303174809),(1481,572025879736934465),(1482,27203708975707365537128454),(1483,68723436593188),(1484,9076811514592278274198),(1485,314462462050491363246976794649),(1486,27203967239144242183143449),(1487,360328106927792153),(1488,283753167957860360),(1489,860249655597301801),(1490,238713322789208069),(1491,68726724976693),(1493,508942496182009901),(1494,15101239420),(1495,15053052131384536809517),(1496,4501284810151336255514),(1497,4501505510174121058354),(1498,572019281995808830),(1499,1787975784061935633),(1500,67627347927078),(1501,572019281996005414),(1502,56631426015279),(1503,563003285440143392),(1504,508950742452011053),(1505,65289927296000907107434631),(1506,38388006967739144835907630),(1507,391835709247488007),(1509,16980385820),(1510,14631444686),(1511,15101239502),(1512,14966071328),(1513,62871780468309880617443461),(1514,5172628539734992374234409397125310),(1515,8389353532),(1516,37783433377467387991244846),(1517,77379554463061319026475165),(1518,15101182109),(1520,319778115947659271),(1521,16979329052),(1522,9445818456958974992544),(1523,7584096273),(1524,69827377872919),(1525,9408852905719288570009),(1526,1787969185918369801),(1527,9076798001594171441305),(1528,6510215197),(1529,508960089106292765),(1530,69825297096763),(1531,6510215233),(1532,636359517689497836690741559436),(1533,139100905013276),(1534,77380439906752664272273460),(1535,1121518367436087494),(1536,508942496047636509),(1537,217707664891948),(1538,9408979007059282010313),(1539,74357129233564145680179283),(1540,46734747738185),(1541,69825498570825),(1543,40878142403238240929875604352962658329),(1545,8523395679932775022742),(1546,77380661402831324217852123),(1547,14647043574892045975570),(1548,6510272541),(1549,77379554463065167384551569),(1550,563017027993190445),(1552,69827377741871),(1553,9408852906269715611783),(1555,562985691106377760),(1557,702629717429878812),(1558,42540346719954330956670609322360832052),(1560,1148555909729673388),(1561,572019279445434393),(1562,1013428127953748101),(1563,69823350775825),(1564,572009384579162156),(1565,1824011181775077452),(1566,62128917127197),(1567,382848854179086342),(1568,1783478785128742988),(1569,58337681405931763667304500),(1570,1148541614467260563),(1571,1837530776884428832),(1572,572025878663061551),(1573,9076798002144060530711),(1574,9445881518900643741918),(1575,15053106175678301700140),(1577,15053007084392475664460),(1579,1148557009375387861),(1580,56629546852399),(1581,51682885550105),(1582,563017030140936269),(1583,1013427028241227924),(1584,38386900036986235108270105),(1585,37936372719621),(1586,9445881510652762874046),(1587,436884902009765913),(1588,77380661402831324217827543),(1590,534855084593248318369779728436),(1591,309512213788597724866498904108),(1592,46732801245209),(1593,140204578554060),(1594,490925348289355796),(1595,572025875709927444),(1596,572025877454987272),(1598,508942496047636505),(1600,40878142403238241520247975905333608473),(1601,508960088569380905),(1602,1013423178741448732),(1603,77380439947316950917095584),(1604,9002984003701568602245),(1605,62128917241935),(1606,1130522268021588116),(1607,328791911534084101),(1608,9335137974914732498981),(1609,69827377242135)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2598594,get4 s2598594 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2598594 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x130437986f709d5 0x6a40208b15148e 0x43c52181371716 0xfb424c80f70562) (w 0xe3c28544eb9296 0x14fe3cc894b09d6 0x26a2c0c6711561 0x15122f5c0f3038a)) (q (w 0x252432285790c16 0x7c49d82df0042 0xfcc24f813b0f46 0xac4079879b0352) (w 0x2b8400540218f32 0xfce24f82b10352 0xa9a2fac67f0559 0xa9a31fc6070dee))) (q (q (w 0x39414586498c16 0x319460a46af8016 0x1e6a374c61713de 0x86010879907e6) (w 0x181c37b83f11379 0x30459a879687e3 0x1fdc3d243f385be 0xfcc343836f064a)) (q (w 0x4e458a84f10a32 0x127c3d18a43021e 0xfce15881a90052 0x1e941318b59187d) (w 0x1e5c3ca879f0e56 0x1b428c876f07e6 0x4e458a80c100d6 0x127c55787a31486)))) (q (q (q (w 0x43c3cd81a90052 0xac429f80210062 0x17e415340218f32 0x11a44be42638bca) (w 0x2c2948393021a 0x1ffa1f9c42b114e 0xc4c04d453f8382 0xa2c15445e581de)) (q (w 0xb7c324470981ca 0x39414587a51032 0xac403f800b071a 0x1cac21a87588e23) (w 0x1cce00f80710bca 0x20643d2861707e5 0x3943cf878f05be 0x1e54399800b0e22))) (q (q (w 0x25f21f9c04b0562 0x202429486f30bf2 0xac421a875901de 0xc4c3ac4711885a) (w 0x1e543958711086a 0xfcc087806b0082 0x14b446b87a487e7 0x11a4570816f02ae)) (q (w 0xac40058797021a 0x1bc03b850b0942 0x1be010879907e6 0x2320dfc311037d) (w 0x2c3cc84a101e6 0x2363cc810f021a 0x3942038bd10911 0x1c5409b8add01e6))))) (q (q (q (q (w 0xac42508853011a 0x23603780210f32 0x1efc018841d187d 0x2fc21f9c00b0f96) (w 0xc43ac8c3f083a 0x1e5401080ef0182 0x36441d4711902e 0x1cc40d2811507d6)) (q (w 0x3dc3c287b9086a 0x1ee461e87cc8e2b 0x1c4407b87850e2a 0x1e5a388c08d0042) (w 0x22543d2471589d6 0xd4c2f688a50cbe 0x31b4285802d0056 0x12644a582b10e2a))) (q (q (w 0x4ec4ef84c102de 0x183424c846110a6 0x18ec29282b10f2e 0x142e0e285e4805b) (w 0xa8a38ac8bd0e6d 0x13c44f783110382 0xac41f5816f0a5a 0x1cce4d987948e63)) (q (w 0x2c0bb850b0eb1 0x5bc098810d021e 0xac439887330a66 0x1cc60ab87a48a17) (w 0x1cc20abc1570f89 0x234388802d0a16 0xb6010879900de 0x1be3ae8b570e5d)))) (q (q (q (w 0x1244046c4f10a51 0x2c08781310082 0x17e40e287150a17 0xc8417580a90bea) (w 0xac4077819b01d2 0x71428540a98c0e 0xa8c37985f90516 0x1c5437b82b10c7e)) (q (w 0x8438a808c81d3 0x1d9c03181e8811b 0x302c39d41c58e52 0x7142998c3f031a) (w 0x1be38a81ad00de 0x15dc1db808d0921 0x1bc59e82a50bf2 0x3940058031021e))) (q (q (w 0x1dbc15880c101e6 0x1e8c05486f70c0e 0x8430d8799005a 0x3a40b7853280df) (w 0xb43d1871500de 0x161a037c7990042 0x18cc1b683e9048e 0x19fc138858513e2)) (q (w 0x1e6415880a900de 0x1bdc30380210a4a 0x1be235802d0f46 0xfca046c67f0629) (w 0x1e7c2e5842b14a2 0x192c2bc84c90c32 0x39414482db054a 0x92c4c180c101e6)))))) (q (q (q (q (q (w 0x149447e8375055a 0x23423586f70c0e 0x1d72054c2b1034a 0x3643b340e981b2) (w 0x2742074c0e90856 0x25ba074c0e911b2 0x3a429985290a06 0xac40d2808d067e)) (q (w 0xb43d1806f0152 0x18fa054c7990042 0x3a615880e50516 0x1ac19e8095011d) (w 0x7fa047c1a5000a 0x6fc012836b12f2 0xa2400589831276 0x3bc19082eb0862))) (q (q (w 0xac403781a50152 0x3a437b86070f32 0x31b2012c02d0f46 0xac407b849909d6) (w 0x1e6437b879700df 0x1cea04ac02d0f46 0x20c439440a997ce 0x2a406c81a50336)) (q (w 0x2dfc0d285690f3e 0x1e640108095004a 0x18c41f88218804b 0x181c37b806f004a) (w 0x1e64158802d0f46 0x1992012c0210a4a 0x121445983610486 0x2be425587ff114a)))) (q (q (q (w 0x2c0df81b900ea 0x185c158810d021e 0x2b74296402d829a 0x2a04ac4f100df) (w 0x4c403680750e0e 0x21ea016c2b1005a 0x124248860b0bf2 0x195c1ac81b703de)) (q (w 0x65a024c6170ffe 0x310c459829f06c2 0x2c087806d0092 0x53401680f301ca) (w 0x1c54299402d8562 0x6942b8816f0093 0x12ea016c02d0153 0xd4c0ec82a3025a))) (q (q (w 0x5bc29684f10102 0x6ec0f7856307d6 0x1e64016827b0562 0x782040c021004a) (w 0x50c1dc83370c72 0x4bc54189cf14ce 0x11a405f83eb0426 0x204036800b021a)) (q (w 0xb42b886750c2e 0x2063cc80250042 0xe34109809513dd 0x1e640168081037e) (w 0x92016c021004a 0x55c3dc40818ad6 0x2c0878a3e817f 0x3a437b82b10956))))) (q (q (q (q (w 0x5bc0d2804881cb 0x3bc56e8048825b 0xdac493808e8093 0x1bdc158804904f2) (w 0x3a4079800b01de 0x1262b880a901ca 0x23e158812d06e9 0x15f405f896f0745)) (q (w 0x19143f886270af6 0x22cc11288190c82 0x6ec2f2808f05be 0x14943448a451072) (w 0x15c402487a30c36 0x1e64012802d0102 0x211a012c7a10042 0xb61ba836f0512))) (q (q (w 0xac40cd85e51012 0x2b845178a408093 0x20625182b1034a 0x43c09c80951629) (w 0xac45a98ae10016 0x25614482dc811f 0x7fa054c7150a5d 0x254021824910f6)) (q (w 0x12242dc81410bf2 0x2a7453d84bb1512 0x15b405484f1076a 0xac42ad86030c26) (w 0xda4251816f0102 0x1b44005810f06b6 0x23c55883630d06 0x17f2021c0810946)))) (q (q (q (w 0x16541eb8ab50772 0x24942fb829d0a8a 0xac2f5836316fe 0x1a0c0218005037e) (w 0x128c1a88ab10c06 0x1e6415880250ab6 0x1992010c0210a4a 0x1604012402b9436)) (q (w 0x2e32010c7990042 0x98c2464025834a 0x10608781370082 0xa9a021c4fb0fed) (w 0x1922040c5e10be6 0x25341b6408f8562 0x2560e087ff03fe 0x23c14487a10ce2))) (q (q (w 0x26c15880810de6 0x1bcc33a80948153 0xa2404d82b10102 0x30643b34095811e) (w 0xe144d840bf8fc6 0x7a43e480630f7a 0x39601081ad0072 0x1cba037c06f0f91)) (q (w 0x2b7451680071122 0x1cd2037c03900de 0x9bc03780e581ca 0x7440e087ff03fe) (w 0x2a404782890042 0x29843b782b10136 0x199427880bf01d3 0x1bcc01081c10ffe))))))) (q (q (q (q (q (q (w 0x26c0e882b10102 0x260c045412d812a 0x13141b581530ff6 0x22e5a4865707b2) (w 0x19943ff821d161d 0x8423c819b0116 0x74415880810de6 0x23c14582890136)) (q (w 0x2f9c395408b825a 0x1c2bb412d8f36 0x13f43e4412f8c36 0xe405f80e9025e) (w 0x8fc1b5819b14c2 0x74415881ff0b6a 0x2a404782890042 0x26c0e0808b012a))) (q (q (w 0x1e5a045c09b0a7e 0x8411e80210dc6 0x1ab43d0408f8f46 0x24da04ac02112a2) (w 0x842b6875d02ee 0x1dba04ac0950f42 0x2543cd40a98ade 0x256045879f0f4a)) (q (w 0x1e9407284fb00dd 0x1dbc1448b49034a 0x1e7c3058a61054e 0x18ec04a861b0d12) (w 0x26c1588021011e 0x1874521406f8116 0x1a2436885eb0016 0x1240cd808b0562)))) (q (q (q (w 0x138c3cb404980de 0x84037804902d6 0x1be23c84e88093 0x256010808f8f42) (w 0x290c09a86630c91 0x6a401084790562 0x12cc04a40e58092 0x12602480e50952)) (q (w 0xdac19280430f35 0x201c3d2828913f6 0x22c23c8043896e 0x124158808d0f46) (w 0x290c35740e58042 0x26c00f82b101ca 0x29bc341802c81cb 0x394021813a805b))) (q (q (w 0x11e404687a3005a 0x22c04d82b10042 0x21f43cd402d8092 0x22c016816f08f2) (w 0xd54010402d8042 0x1c3cb40438ae6 0x12401680430117 0x2d241448648805b)) (q (w 0x12401681a90d0e 0x252016c2b10136 0x290c49f800b13d2 0x10e25882b10352) (w 0x1ec02186851859 0xac425888e70276 0x14ec59240438352 0x187c2b387a50f3e))))) (q (q (q (q (w 0x1e54427868501fa 0xac42598a690c06 0x2ba024c0430042 0x11dc539838b0882) (w 0x23c2638ab30542 0x22cc4c188fd048a 0x11e40898663017a 0xb418383130042)) (q (w 0xac409a8a430092 0x12a404a408d8352 0x1f3a046c049011a 0x1be010804900de) (w 0x12a456c8a4300fd 0x1fe0d482b1161a 0x84024835500dd 0x10c046806f80fe))) (q (q (w 0x10e021806e80ff 0x134c29b801b07b9 0x10c1aa8797098e 0x84024807f06c2) (w 0xb418383110626 0x2b6415a401b8352 0xac458684a9156e 0x6c0108685011e)) (q (w 0x12cc0498bfc8087 0x23a024c1a90562 0x11e41588113156e 0xac452181350042) (w 0x6c02180490352 0x1bc254808e80df 0x6c02180490042 0x10e52f879a8037)))) (q (q (q (w 0x10a024c52d0f35 0xc443ff837302de 0x8400d802d0562 0x1d8c0b987348087) (w 0xc4c024806f95ba 0x13c418389830036 0x22cc021823f0cc2 0x10e01683110ffe)) (q (w 0x1263228c8b12f5 0x14b203fc01b0f35 0xc9446587f712de 0x11e415888fd0f36) (w 0x1bdc3d183130042 0x694021801b005a 0x1e9449b8020811b 0x23403780430f36))) (q (q (w 0x10e01683130036 0xb7c05f80490eb1 0x6c37b87a30626 0x22cc112802100fe) (w 0x6e01680430cea 0x1daa021c0d90eb1 0x1fc00d80431832 0x6e01683130042)) (q (w 0x6c01081b50f1a 0x86036876e8037 0xb648e87570d59 0xb415d85ff0f35) (w 0x1e543c587a4805b 0x248a016c56d005a 0x128c3d282bb0ce2 0x12601687990c26)))))) (q (q (q (q (q (w 0x19ec05984110131 0x1c40d281f904ea 0x156c086800880db 0x25143ce40098946) (w 0x2574024855b0a06 0x1be4b4879a8093 0xaec01687990092 0x1261a887a2805b)) (q (w 0xb6016823d0f32 0x1e7c3cd89510f39 0x156c2b387950f4a 0x183c5d680490f32) (w 0x12600387a31146 0x124016c02d0f2d 0xaec487879a8093 0x1e6203fc02d0c02))) (q (q (w 0x1244a2807f0a1e 0x236281894480ff 0x1e52024c07f0092 0x1243ce407f800e) (w 0x1e92024c95d0ab6 0xb430084ad109e 0x1e52016c0490576 0x1e6c3ac872b086a)) (q (w 0x43c30b8a47080e 0x2b343ca40498016 0x1e6c3958503000e 0x940d480490f4a) (w 0x2c0878b8b0272 0xb144ee40259042 0x2cc2618bcc8093 0xd741b281530156)))) (q (q (q (w 0x9dc111408f8106 0x25624f8a188127 0xd244aa82290e05 0x48c08e834f0066) (w 0x2cd204cc0cf05de 0x2ec3d9409b81a2 0x2ae0fd831d010e 0x2be0ba817b0e79)) (q (w 0x2ee0c1817b0e95 0x1d7a05ec18312c9 0x1c8205fc7610dc6 0x13dc332883d0b2e) (w 0x1084214852d09e2 0x1b8c39240e58a66 0x262450940e98f32 0x60c1768b6f107a))) (q (q (w 0xcac1a080e48227 0x60c30b8631064e 0x3a415c879b0f3e 0x1e5a072c723064a) (w 0xa04525412f83d6 0x5f408284fd104e 0x50e2ba876e8283 0x14520a6c01b0e81)) (q (w 0x156c41641578cde 0x63611e8c2a82e7 0x31a20cbc1990969 0x18543b841998c2e) (w 0x6d630b86a8834b 0x155a0dbc4b30efd 0x1c410541b98a3e 0x6fe24d8a528377))))) (q (q (q (q (w 0x2e420e0c6310d85 0x128441541c58c2e 0x1b6002806c83a3 0x2aa20ecc5df0615) (w 0x8b423141e984ca 0x7fe2ad8bd483f7 0x1ba2105c5a10ef5 0x188c07d42138ffe)) (q (w 0x7e60fc81fc81f7 0x11c20fec3a107f9 0xb5c040421981aa 0x2062f985e10436) (w 0x1dba10dc2730edd 0x9ec3b7421d84da 0x8a62b5876e8447 0x1dba11fc55f0edd))) (q (q (w 0xabc3b742438aca 0x1e603c876e848b 0x1dba03ac0750edd 0x7bc3b741bd837a) (w 0x75e0ed81d683df 0x9fa123c1db0585 0x76c2bb424983b6 0x9960ed82bc84c7)) (q (w 0x150a0edc1db057d 0x16f4442426d8c1a 0xbec5bc8b8484df 0x9d607f8bec84e7) (w 0x9e62d28bbd0ca1 0x293a13dc8251211 0x9fe29983fb17ae 0x34c08f80110531)))) (q (q (q (w 0xa6630682aa8503 0x26409180110535 0x460c380cf05de 0x26659d8b1d0d39) (w 0x1be4376841f1411 0x16c0298bed0d3e 0x1984618865e853b 0x116c3c489f6853f)) (q (w 0xab633b87a48543 0x1684198847d1789 0x143c41787f70812 0xab43ca87a30f3e) (w 0x58c3cc86810d0e 0xabe34287a0855b 0x6c26b82170c81 0x1e943a084e90c46))) (q (q (w 0x1a0415682af0f46 0x107c37c42ad8cee 0x402e870c855f 0x12fa02ec6bf0212) (w 0x188c5ec847d02ca 0x3a43d189751842 0x11e4204850f1352 0x5414b41098f2a)) (q (w 0x1b141748283172e 0x244c5e740158d66 0xac61638a8c82cb 0x28a2012c0210049) (w 0xbb45d542b58182 0xdc01d811e8577 0x35c56d87c88077 0x11841d842bd8182)))))))) (q (q (q (q (q (q (q (w 0xb0e1c7894a857f 0x92163c62f109d 0x23a2002c005104a 0x13e4154402581e6) (w 0xb5e30688450516 0x4d409c802110c1 0xb761f0843685b7 0x1fa2036c08500d9)) (q (w 0x16ac2e1408585d2 0x57c1a442eb84b6 0x5a658187f502d2 0xbb619685a512cd) (w 0xf72177c10117d9 0xc1e3ea83f10d82 0x2152185c40b1611 0x230a18ac223104a))) (q (q (w 0xfa42d8431d8c2e 0x18c42c5859110ee 0xc743c943218c0e 0xfb44a0431d95aa) (w 0x224c16f81ad0c66 0x36c2c2860510ca 0x33c37340db88d6 0xcde4e08066865b)) (q (w 0x2d0419ec5d70d55 0xd0621d846f187e 0x19a17cc86505f2 0x34417c4351834a) (w 0x11bc19e8c3e85f3 0xd4e21f84ec867b 0x185c28c8c231549 0x2f741fb834086ab)))) (q (q (q (w 0x219417e82fb0eb6 0x16bc538434181ae 0x136c26583dd1402 0xd6e2ef8c4c86b3) (w 0xd760cc8beb07b9 0x84a0a4c1ab0291 0xe0c1ee844f00da 0x25424f891117d6)) (q (w 0x6ac5c1406d8a32 0xd8604a835c8427 0x2dd42db8081091d 0xd5461184151086) (w 0x185c230849315a2 0x10541aa40818a32 0x11842498ad10cc2 0x7141ee43638a32))) (q (q (w 0xda65f58365812a 0xdae1b38c730cbd 0x2c421b6c43f0c85 0x163c2e7436f901e) (w 0xe162548a9a86e7 0xe2e1c284d31259 0xa863fa85db0541 0xe360d4892f17b9)) (q (w 0xe121d0c4c70871 0xe8429c43858a36 0xe8626986fd094a 0x1e5c1e08ad70e55) (w 0x1d400543b18e82 0x1d021dbc02100eb 0x4be3cd8795025e 0xf5e33e869d0a69))))) (q (q (q (q (w 0x1ea43a1817d15d1 0x6cc35a86a687b3 0x1df441e86c9146e 0xfa62158bf68367) (w 0x1e6c3c987950f3e 0xdee1bd83d487d7 0x8145e043f196e6 0x2a2450d848687e7)) (q (w 0x185c32f86610be2 0x101e11483ea87fb 0x2cba205c1930e81 0x23cc1a44411883a) (w 0x137454c832502de 0x127c33582410572 0x10a620384e90f46 0x202c48b84531105))) (q (q (w 0x1ed424f866b0482 0x149430d84290f0e 0x275c0d94429880e 0x14ac613820304aa) (w 0x1e7c3fe82f117ae 0x6f416881ba8367 0x136c1ee83b50016 0x5fc39541bb893e)) (q (w 0x146417881bb0366 0x1d643ce8c45038a 0x10a420384e9109a 0x21fc5e541b38f26) (w 0x1e8c3a082b9064a 0x2fa0ddc1b3080e 0x1d243d184dd0022 0x6cc20380390376)))) (q (q (q (w 0x2fc44c8740817f 0xbe43ad40bf8366 0x1ebc12083f709ba 0x238c51b82588377) (w 0xa5c14d85d50bb2 0x6f63fe852b17ae 0x28da0fbc1f70669 0xbec21d82599602)) (q (w 0x6ec3da81bd837a 0x1ebc3d8874301ae 0x186c0d980bf0f0e 0xfd205fc795080e) (w 0x105420c84f9024a 0x19ac1208ac51532 0x49628c849f0f46 0xae41928a8b17c5))) (q (q (w 0x6ce3a087a30a4a 0x15e40c384470b85 0x165c3258be30782 0x2b1430384dd07ee) (w 0x149433586310482 0x6cc16f87410f46 0x101c274879f024a 0x1d409d4125817e)) (q (w 0x127c077819d127a 0x25243724075908a 0x30427c860b06ee 0x18ec4b58b35116e) (w 0x2fc622884500ea 0x1d62038519024a 0x47412e805b0cf9 0x5ec1a4834f0246)))))) (q (q (q (q (q (w 0x19f460b86c8817f 0x354195825d0367 0x2fc1a4834f13ae 0x1d043cf817b1336) (w 0x4840818b3a8377 0xb464cd8bed0246 0x5ec1958c030d9a 0x1b3416886c885f3)) (q (w 0x5ec17c834d04aa 0x6ec3cf82e505ea 0x12f409280750e82 0x49612c8c3e80eb) (w 0x1d63ca80750f25 0x80c06280d30365 0x5ec05f83270656 0x8a403a8796817f))) (q (q (w 0x185c25c87a280eb 0x6ee4b58b348367 0x28f2168c5af1155 0xc6c0cd82e58436) (w 0xbe6336882504f6 0xcd62158bf10eb1 0x1e8c17c879b0f3e 0x1b3a17cc79500ea)) (q (w 0x16743208acf05d2 0x154c2aa85d90ba2 0x11d41cf83cb006a 0x104427b86f907aa) (w 0x1e7c2158a210ffa 0x1e543ce801b0f36 0xd6097807505f2 0xd217cc8d30e81)))) (q (q (q (w 0x120c3d140358452 0x35c0de879e876b 0xd841da87410f3a 0xb941ba41bd8cee) (w 0x91433b81a30626 0x46c12c833c85cb 0x1d641e08061030a 0x1e743a0879f0e56)) (q (w 0x6f4122814905ca 0x1d401a867706c2 0xd63cb82290f2a 0x12f203ac19b10c5) (w 0x26ba01ac797006a 0x242410d821d0ffe 0xd208dc8250cee 0x108450940358192))) (q (q (w 0x44c1bd834e830b 0x1b5c29a832b064e 0x44e4c689a7030a 0x48c37c82191135) (w 0x5f44c68185134e 0x6f63a180d707b2 0x137457f80a7171d 0x2bfa053c6170482)) (q (w 0x86e5ee846f08a6 0x1e7a089c1830225 0x31bc2e541438286 0x6ea12ccb7b0802) (w 0x227c3be41bb8782 0x115c60389b7170e 0x3444ed84730ba6 0xc4e339835885cb))))) (q (q (q (q (w 0x6ee3c981bb0365 0x19b44d184f1140d 0x5dc3d184530a5a 0x1d643cd884d1106) (w 0xcf60be875082ef 0x1b0430281990c69 0x263457b43598cda 0xd860be8ae9030a)) (q (w 0xdee3cf81130f35 0x19ac1a843d98f26 0xd611f803486a3 0x139a1fac23d0f31) (w 0x7042c8851d1096 0x19b40d286db0c0a 0x101e07487a2834b 0xbc40bd80bf0691))) (q (q (w 0x10a605d885a817f 0xd663c98bfb06b1 0x1e4a218c39f0f85 0xd620e0c37b0382) (w 0xdec0e084f1155a 0x5f44e483608383 0x5ac0e0879886b3 0x104427b8b2882d7)) (q (w 0x1e8c51087fd0862 0x7060b58795006a 0x6641ee84450159 0x23c1c485490106) (w 0x43408781270016 0x67c03d8b6b07a2 0x12841ec8177025a 0xe045e1408f8382)))) (q (q (q (w 0x1ec0448445015a 0x12840bb872b1322 0x147444883dd155a 0xf6404784f10a3e) (w 0xbe43d1407b8382 0x1d444d383588113 0x1ec044408f867a 0x1e7c3ce84e902d6)) (q (w 0x2d04081812480f7 0x1ee03d879a824b 0x1374603830f08dd 0x146430b87450b2e) (w 0x49e03d87a3093e 0x9641df83f717b9 0x2f5c193832b02d7 0x984178869516ca))) (q (q (w 0x1ec42687930eb2 0xd72093c035024e 0x1ec09380950cee 0xd3426e80ae812b) (w 0x216a093c2b9064a 0x1d44146817b168e 0x49e01a8261024e 0x35c3d384dd150d)) (q (w 0x49c3da8743014e 0x29e04a807b006a 0xc9c195816b015d 0x2d945eb898f04c2) (w 0x1e9a093c2f10d2a 0x21343ad81250436 0x29c093874301ae 0x25403d80350c2e))))))) (q (q (q (q (q (q (w 0x5ae1da807a814f 0x4940d181bf0f29 0x19dc09e87410eb2 0x254053816b109a) (w 0x1ee3cf807b006a 0x1e7204ac2f118f9 0x90203dc4e900f6 0x1e4a053c66b1532)) (q (w 0x1ec0d2879b0226 0x25841748bb0824b 0xf40f38251077e 0x11d41158055114e) (w 0x56436b86f90e36 0x1ff42088b2d09ee 0x1e5421585331442 0x1ec3cd85470c9a))) (q (q (w 0x49601a81250f46 0xe0c1ee80730259 0xebc2508a150372 0x742039c07b024a) (w 0xf743ca841b0702 0x147c28e8a210a52 0x1ec3cd807309e2 0x1541cc83ca80e7)) (q (w 0x26d43644055883e 0x4b659581258d2e 0x44c04781a50379 0xbe4039803500f6) (w 0x107c0e9407380e6 0x1e6a047c9d51162 0x1b2039c79f00e6 0x1b633b81a9037e)))) (q (q (q (w 0x76c3ac8a310e55 0x263c5af816f0227 0xbc424f861b109a 0x15743ca41598f46) (w 0x1e4c0ac803482d7 0xd4424f838300da 0x1b6039851900f6 0x1cc03d841300cd)) (q (w 0x49c03941598f46 0x49e0ac806d006a 0xc241c982391219 0x241404783171232) (w 0x5540af872b07ce 0x2d040bc80ff0206 0x68c0b5853d0e7e 0x4f43c987590cee))) (q (q (w 0x213430d87410582 0x1b4039807b006a 0x1e643cf812702b2 0x3941a6406d8072) (w 0x1e6c1308183131e 0x1e4a039c0350f46 0x1b4039807b8036 0x83c195830480e7)) (q (w 0xb144dc85970b8a 0x2ec4c7834d064a 0x1b401a807304c2 0x89444e408f8c62) (w 0x165c2e287770b76 0xd3417183251372 0x63c4d3898f0146 0xd4130808f028e))))) (q (q (q (q (w 0x28c21440e58c62 0x3943a5808f030e 0x23e01a826100e6 0x29fc5c084010865) (w 0xfcc104820f0e02 0x9843a584291356 0x14b4051c0bb131e 0x13c453280bb07be)) (q (w 0x23e01a8073011e 0x264c2c18a0d13d9 0x2cc42e28421041e 0x26345ce40e58b92) (w 0x269c072859b024f 0x1fac0c98c671392 0x98404787e50ea2 0x49a047c073006a))) (q (q (w 0xd4072c9a7030a 0x49e039874102fa 0x1eb40b38199060d 0x5f4072413d8c9a) (w 0x23c093813c82b3 0x3943f2408f80da 0xd40398741011e 0x23c3f28073067a)) (q (w 0x1ef42298986811f 0x47439f846f01fa 0x7fc2d9884b013a 0xd34192833f0c2e) (w 0x28a04ec74b04c2 0x272051ca6507be 0x1cc01a80a30176 0x1eb204ec127011e)))) (q (q (q (w 0x23c093809d034a 0x1d4419e80e4811f 0xd4039808f0fca 0x263419583be80e7) (w 0xfec32f86210c7a 0x14b4299832509e2 0x271c1308617069a 0x186c19f868f0306)) (q (w 0x1ce039863b006a 0x1ce039806d00f5 0x1cc4e580e50e81 0x2df2039c79b006a) (w 0xd4415c80a7064a 0x127c00d87930f46 0x25e04b8248811f 0x236c04180b30156))) (q (q (w 0x1cac2208071032e 0x7143ca83dd0392 0x2c26d801b0c2e 0x146424f80ef127a) (w 0x1164439409d988a 0x7c41be81e308da 0xd7c12c86ed0af6 0x94c5af89d705ea)) (q (w 0x2b2051c26102fe 0x20c4d280ab012e 0x28c395844b11b6 0x2741de815100ee) (w 0x3bc49e800b001a 0x6c3c98c450a32 0x1d62006c49f0f3a 0x3403bc96b1802)))))) (q (q (q (q (q (w 0x1e4c130808f0c76 0x1b401a80730036 0x23c31d8077033a 0xd400d879304c2) (w 0x26e2006c06d00e6 0x5142d9863905b2 0x20c28c815317ba 0x27648983dc812f)) (q (w 0x26e2051c5f10c6e 0x25c18685b512f2 0x311428c80710106 0x127c26d80a301e6) (w 0x5ac305826e812f 0x1b400680350c36 0xe0c03680970e56 0x1cc24f8519001a))) (q (q (w 0x1de31d8076801b 0x23c03b819d0019 0xd400d879304c2 0x29a006c06d00e6) (w 0xbd4601407786a2 0x5ec4d5898f069a 0x25e3a0808f84c2 0x2b63c980a38f46)) (q (w 0xd430d849b04c5 0x19dc23340b380e6 0xd40da80a30f26 0x1cc26e800d0a32) (w 0x19dc05640a38166 0xd426e80a3037e 0xdba051c00d00e6 0x2f7428c85b30766)))) (q (q (q (w 0x1ffc14f40b38cee 0x19448080aa8177 0x2ec07e87950e56 0x1d0405980fd00be) (w 0x1e8c04b87930cee 0x3428c80350c2e 0x1b403980a306a2 0x1fb40dc83dc812f)) (q (w 0x28c04b849b09b6 0x29e43d1409780e6 0x34446340a384c2 0x28c055c75b0f4e) (w 0x3403980350e82 0x1d0404780aa8147 0x28e01a800d0146 0x2ae3ac83c1118d))) (q (q (w 0xd43a080b38f2a 0x1eba05dc097001a 0x346047875b05ca 0x1dc33b87410f46) (w 0x185c05d849b037e 0x340398519006a 0xb7c4c74077812e 0x2c00f801d0556)) (q (w 0x2bc1f683cf007e 0x11a421c83dd0f26 0x19dc2fe894f0632 0xebc0ea87ed0372) (w 0x1dc05d849b037e 0x146401a806d012e 0x2b200ec00d00e6 0x1cc00680a309ba))))) (q (q (q (q (w 0x23fc091401f806a 0x68c0d580cd029a 0xd4039806d003e 0x7e00e816f001a) (w 0x300a01fc00d0e81 0xd345db8a7f0412 0x1de3da8739131e 0x255c03b808f0f25)) (q (w 0x1de0b781a109ba 0x23e19282b90f45 0x5bc3c98261069a 0x34401a8073003a) (w 0x7428c861700ee 0x1cc01f801f0936 0x91c1534077806a 0xb7c07e811d0182))) (q (q (w 0x263c24485fd0632 0x186c03b8793075e 0x5bc006851900da 0xfc00f849b003a) (w 0xd200fc03500e6 0x7c0d181ab0762 0x1cc006801d02de 0x3601c87990f3e)) (q (w 0x311a00ec9290745 0x47402880c50d3e 0x2bdc4c6871f0242 0x269c38f8185131a) (w 0x343cb401f82fa 0x2b1420c8066801b 0x1b62e382ea807f 0x6c406e8c631171)))) (q (q (q (w 0xf74272875880e7 0x2704278851d155a 0x8f400687991386 0x3203bc79b0f46) (w 0x1e6404bc7a3063a 0xc9403b40a3847a 0x21a44c68c3a80ef 0xd3c17a86cd177e)) (q (w 0x1dc193832b0306 0x2ef40fb40ad8f36 0x190416485d1035e 0x108c0278832815f) (w 0x21cc39581e7085a 0x2bc16f82fb166e 0x1cc4da8b2d13c6 0x1d643c983250f3a))) (q (q (w 0xdc2027cb2b109a 0x2be51381e11416 0x1934044819b009e 0x21343ac863b064a) (w 0x343c98675006a 0x283c20888a0809f 0x191416483e5035e 0x2ee29588b717ae)) (q (w 0x14b45df898d1881 0x1e4a066c17d1356 0x33606680d1829a 0x2b402780e5806a) (w 0x2672027c79b00ee 0x19a44e189c10642 0xf9431640778c2e 0x22dc5758644815b))))))))) (q (q (q (q (q (q (q (q (w 0x22bc507847281df 0x1e64047804e81e7 0x18b431e408f8072 0xf7c2de83270656) (w 0x18dc1ee8621011e 0x19cc28c86170cbe 0x34027832506ce 0x24a047c0390f32)) (q (w 0x1e4c2b489730722 0x8bc0f181ad0b1e 0x190416f82c503ee 0x18dc1ee86210c9a) (w 0x25b43d183670cbe 0xae433986170a32 0xe40068799064a 0x23e01a804f011e))) (q (q (w 0x19cc30b851912d9 0x23c1008799024f 0x34192804f0072 0x23e350879a809f) (w 0x1adc2a9413d809e 0x11cc2e985d7113e 0x79c50b829308de 0x1cc4da887303c6)) (q (w 0xd407281459656 0x156400641518c2e 0x1eb40a887af02a7 0x1e720a8c13d012e) (w 0x344e98035028a 0x185c0a8879b01ca 0x3ca0a2c13d012e 0x2ec1498473078a)))) (q (q (q (w 0x26d443981e303ce 0x1e4a079cb2b00e6 0x3cc3ce4151827a 0x342de84f10a52) (w 0x14b40b780af006a 0x394006867509e2 0x25c0a281510f36 0x4f404b40af827a)) (q (w 0x16240438092828b 0x78c0c081ad0e56 0x26d407988730a66 0x2cac2de879d00e6) (w 0x1ce4268759062e 0x13dc1e38791085d 0x14a41c987950a02 0x17bc20d812b0ac2))) (q (q (w 0x16b452c88ab101e 0x9dc044869100e6 0x19d44f783390eb2 0xd44268b2b0f26) (w 0x33431d8617001a 0x256c1b94073806a 0x14a420d87930ffe 0x195c2788617001a)) (q (w 0x147428f83dd0cb2 0x514047879b00e6 0xe43cc80af009e 0x28c17d82c880e7) (w 0x28c0728035035e 0x1ce039813d0f36 0x21e320820f0c79 0x1cc044c1b30019))))) (q (q (q (q (w 0xdaa047c0390f32 0x24e28c86170ce6 0x22ac12388470549 0xd6c24f85f30c72) (w 0x10fc2d7892f0cb6 0x136c04984cb07ba 0xd1c0b782df12d6 0x34339861b069a)) (q (w 0x185c31d833f006a 0x1cc04789990a32 0x3212027c4e9009e 0xd043d3408f97d6) (w 0x1d62051c75b0626 0x24c044884d09b6 0x13c3c940af801a 0xdc40b783b0819b))) (q (q (w 0x9dc26d83110426 0xd4057807b019a 0x1e643398093024e 0x340398039009e) (w 0x32140df83648127 0x127c1a9808f059e 0x1d0a047c5190ce6 0x246a051c7af0146)) (q (w 0x1ffc19c82770582 0x19cc30d808f0146 0x22401a800d066e 0x224006884d0ab2) (w 0xdb426583dc811f 0x28e13b867309b6 0x276c143849b1895 0x53405187590166)))) (q (q (q (w 0x146430b80cd0ffe 0x24c01a808f00f6 0x13c01c800d0f32 0x2704425404f80e6) (w 0x84405688b680e7 0x1cc3d182f1136a 0x342de88dd0eb2 0xd40278257049a)) (q (w 0x1cc03b87a280e7 0xb7c5504077801a 0x19343d18ad5153e 0x1e6c03b83250b7a) (w 0x313a039c073001a 0x2efc2998107083a 0x1bec38780ef0686 0x271c366869b0d9e))) (q (q (w 0x93412b80730f36 0x342de803504be 0x1adc0f24073809e 0x11bc583846d0526) (w 0x15445dc8c590bae 0x1de11682271656 0x14cc4c684230dad 0x1b344df8181177e)) (q (w 0x16f43ce80bb00ee 0x26d402789c5001a 0x1cc04b80e5006a 0x1ce0a984e90f36) (w 0x1de01c87990112 0x132c26d82d107b9 0x1cac40f844d0376 0x146430b863b0ce6)))))) (q (q (q (q (q (w 0x1dc19f803504be 0x34027824b00e6 0x23c057404f89d2 0x27bc05180b280ef) (w 0xef4068807b0f26 0x1e6428c803500ee 0x3402780730072 0x5bc0d583b08113)) (q (w 0x1e4c3ca8313037e 0x13c3cc80350ce6 0x2240398039001a 0x13c3cc807700f6) (w 0xd63cb80730072 0x26b45bb892915ed 0x233c027c17d131a 0x31b2039c17d00ca))) (q (q (w 0x126407b86470082 0x2fbc53d802a8083 0xae24c84610c2e 0x1de01a800707d5) (w 0x1e4c3ca89770e81 0xb5203dc79f0f36 0x2261c983c3111e 0x1e7c4bb80770e81)) (q (w 0x23e3c9879b0f2a 0xfc2049c4951809 0x1e8c0c289d7131a 0xf741ef80930f3e) (w 0x64c01a89eb0332 0x24c34787410f36 0x23c3c980350c36 0x3fc1eb407780ee)))) (q (q (q (w 0x40c02d8813023a 0x13ba047c11d0246 0x5a04bc2f704fe 0x48c4ff80e10112) (w 0x118430b846b0242 0x30d40054017806a 0x308c3a08c4510b2 0x1dc01a849308c2)) (q (w 0x28e3368a068113 0x12645f780050771 0x1264336880a815b 0x2be23087410f46) (w 0x185c01a80ad0e81 0x323424740ad8112 0x22b41db83770276 0xe4c20a8859021a))) (q (q (w 0x12645f780050916 0x1e6c3ca87411052 0xcfc23086170f3e 0x160448035015a) (w 0x22400283690e81 0x20633b8080800b 0x1d143d180bf0f25 0xd5430b8ad1082a)) (q (w 0x1403b849308c2 0x2263ca879f006a 0xa7414c8625112d 0x44405a828b09f2) (w 0xf1c1e484270f46 0x23bc1bb811508d6 0x1e7c3ca860d0926 0x10543a280891086))))) (q (q (q (q (w 0xd546118ad10726 0x185c03b8b330926 0x1de002803508c2 0x1e6c044c17d110d) (w 0x2d640e8758815b 0x4844d380c512bd 0x5f42a0898d030a 0x2b400240bb991e)) (q (w 0x2fe3cf8795015b 0x1e6c3d184e30669 0x135c2218758819b 0xd405f8b3301fa) (w 0x2040564005800a 0xd403b8005048a 0x1e8a002c7950f3e 0x1de01a80050126))) (q (q (w 0x20601a80070e81 0x2b601a89eb1069 0x2b403b80b50101 0x6243a84077800a) (w 0x1dc0e340818ed2 0x185c002849514f6 0x1611f803508c2 0x7203bc18f012d)) (q (w 0x1384500401d8406 0x8a40024097899e 0x2b605a8740800b 0x2a9c193832b0039) (w 0x1e543c982f10306 0x2fe62b87a2803b 0x3860f988a1174d 0x1e4a040c0810fc9)))) (q (q (q (w 0xac479879f1746 0xd43d1863109c6 0xee408a80af000a 0x185c24c8a7b17de) (w 0x74057c03508c2 0x1d40cd8bf8803b 0x258c4ef8a1d004e 0x19842f08639191a)) (q (w 0x43400580f50056 0xee420a81b50916 0x2fbc230849914f6 0x1b5439540278c2e) (w 0x1ffc33d879f0f2a 0x2c1c9801d004e 0x126453d848b021a 0x2fbc20b800508c2))) (q (q (w 0x2bc31d8617006a 0x7601a80070f36 0x1b04051402780f6 0x492013c0270f46) (w 0x3f4647811f018a 0xe4c12d81170922 0x22a4218842b00ca 0x1e7c3ca87410f3a)) (q (w 0x1430b803508c2 0x9e00e80270f36 0x3f404b80ad0101 0x125404986ff090e) (w 0x118430b801d004e 0x1824644401d806a 0xe0c015c0f5004f 0x7600e80350932))))))) (q (q (q (q (q (q (w 0x1ee3cf80cd0f29 0x743cf801f0e81 0x1a4a00ec79b000a 0x1c7c09080c50206) (w 0x2a040c0650e7e 0x122c53d810d0056 0xd423086170932 0x1cc00240938e82)) (q (w 0x742b480930f2a 0x1ec01a401d8f36 0x71a03dc035017e 0x1ec04bc49514f6) (w 0x7401a84610c2e 0x20d420d8bd280f7 0x43400583c70e56 0xe4c1bb81950eb2))) (q (q (w 0x252c03b848b14f6 0x1d04068849917de 0x7401a861708c2 0x42c00b407780f6) (w 0x1940be804f0002 0x1e5400e8077000a 0x118430b8096802f 0xd34195835e809f)) (q (w 0xf5436b89e7069e 0x24a44c689d716ee 0xd4027801680ef 0x47a00bc79b003a) (w 0x22c40328377056a 0x2ccc07e80050126 0x185c00b8ad10726 0x5c05c8795006a)))) (q (q (q (w 0x3dc5394005806a 0x5e30684610932 0x260200ecbd10009 0x14741ee803509c2) (w 0x1e6c00e80050a3e 0x87a002c0050a32 0x2b2c450401d8306 0x143d2404f9082)) (q (w 0x1f4c46e876a80f7 0x140c03d40938f6e 0x28e33f8314812f 0x4c40a789cd06e9) (w 0x1e413e808310a2 0x88c0cd80a30e72 0x14b203cc5bd104a 0x188c0274083812e))) (q (q (w 0x20a027c4f509fe 0x8fc3ce40978306 0x88c2f380788147 0x106c21687330f26) (w 0x5bc41485030a52 0x1d0404b808300f6 0x2604041817d0f2a 0x1244cf40798106)) (q (w 0x20e55187928093 0x1ec21585030a51 0x4aa056c7950f3e 0xc941858507081a) (w 0x212c2f485f10c42 0x1814325837506e2 0x273418d82710b0a 0x1e4c0cd85bd0f46))))) (q (q (q (q (w 0x30242eb8278815f 0x188c1d5804f0232 0x2a8c2de879d015e 0x13e03d80ad0ab2) (w 0x1e5402781eb0e81 0x1fcc4e880da809f 0x1dac049884d11ba 0x13c55185bd0a4a)) (q (w 0x1e8a049c005015a 0x11cc44988651922 0x1d641878793109a 0x13e056804f0126) (w 0x24e1d483ef0ddd 0x992056c0a90f41 0x1e7a057c7f9067e 0x178a05fc79d1726))) (q (q (w 0xe7c5ca40cd85f6 0x641bf40db872e 0x3963438be48033 0x3be24f86870719) (w 0x1b22079c02d0f25 0x79a07ac2e905f6 0xde44504107937e 0x11bc239863d08ae)) (q (w 0x39e07383b68217 0x43442883b700e9 0x19d413d407585b6 0x45e24f8a928223) (w 0x79a08cc2f11031 0x1e5a092c1cb03f6 0x35c55f4127892e 0x1e6c3ca8741024e)))) (q (q (q (w 0x49e3d0849d015a 0x303a095c6c70775 0x1184215861302fa 0x4ee33382be8263) (w 0x2afc09ec0d70f2d 0x2b43a0879f0262 0x4c63ca81270f42 0x5163cb88990f25)) (q (w 0x2d20a6c51714d5 0x1de43d1879b09ae 0x1caa05ac7410262 0x19c3ac8c1b15ce) (w 0x53e33c806509ba 0x24cc0b7858d0e59 0x35c03389170246 0x30cc33c80650f52))) (q (q (w 0x1eda0a8c7a1029e 0x1e840a8814f015e 0x2b405a879b0f3e 0x2d02057c1270262) (w 0x145c29c893513b2 0x1d640d18bdd09b6 0xf6c3428797109a 0x1e6c05787a3028a)) (q (w 0x1e840568131024e 0x2be3ca8741016a 0x119a05ac1310f35 0xff441f826506ae) (w 0x6d428c866f03b2 0x2b405780b50ab6 0x299a057c7a1024e 0x1e7205ac00b021e)))))) (q (q (q (q (q (w 0x3cc2ad87a51476 0x4643d141278f36 0xa5a0a2c4d50263 0x175426e830f11e6) (w 0x4c4016832f101a 0x1ab43d281450f2e 0x1e84057812701e6 0xfa407941278f3e)) (q (w 0x4a401f41318f36 0x2d943c9403f814e 0x287c192803f0f46 0x146433781d907fa) (w 0xb4251855b0262 0x1e8405781270f3e 0x1e842b68795015a 0x2572016c7a10ace))) (q (q (w 0x143c4a2403f8b7a 0xe9c0288be0814f 0x4461118110815f 0x2bea093c6770741) (w 0x19cc25484d30dfa 0x4c601687988253 0x1d020a2c07f0e81 0x58c08f414f81e6)) (q (w 0x33c016879500ca 0x1e820a8c7a10152 0x26120a8c151029e 0x5443d080a904c2) (w 0x5463ac8af50f3e 0x54e0a884e30f45 0x8f40a987250fa1 0x22a20a9c02d0f32)))) (q (q (q (w 0x2eb43cb41678736 0x4c4446879482d7 0x1e6c3d0856d015a 0x5fe1788c8282ef) (w 0x1e8407981770e81 0x3cc0bf815281e7 0x3ce3cf879b015a 0x1e5c07984d702a1)) (q (w 0x5fe0bd88c482ef 0x1ab43ca85cd02ed 0x1e840a787a10262 0x12bc05387a4829f) (w 0x54435687930346 0x3cc3d0814f02a6 0x5fc0bb40a78262 0x29a098c131014e))) (q (q (w 0xb43cc815312b2 0x2c844838bdc805b 0x55c308872b0342 0xbc45af87a50cde) (w 0x5443d08131005a 0x29c0a980ad01e6 0xb63d0803f0f3e 0x154a01fc0fb0e09)) (q (w 0xf457240a78466 0x3ee102872081e7 0x4c63d2886d0f3d 0x3143648bed070d) (w 0xaec170825501a6 0xcbc464886b011e 0x1d04098879a811f 0x1e2444d85208263))))) (q (q (q (q (w 0x23044d4859f0c52 0x5740af86550ca6 0x24a0a8cb41029f 0x2fa404081030b3e) (w 0x1a7407981e48103 0x190436682930dd6 0x2e841654093936a 0x58c05d40f384a2)) (q (w 0x2ee0168131000a 0x1f64494865d0281 0x5f40168131000a 0x143cc40bb8176) (w 0x2ec3cd4131805a 0xe5420f89d48177 0x2ee05d87408283 0xf2c009c01310e9))) (q (q (w 0x55e30c879c82a7 0x1e920aec4d514a9 0x35c5a0873f029e 0x28c05d84d50f2e) (w 0xbf458541778f46 0x9d4364417d819e 0x5fe0428123023a 0x5f40c0c4d70eb1)) (q (w 0x2c5c09e817e82fb 0x188c47180bb02fa 0x10ea0bfc7a502ee 0x54369826716b2) (w 0x2c5c3cb862311c6 0x2ec0bf817d02f2 0x5fc0bd81770c46 0x2743b240158f4a)))) (q (q (q (w 0x118426384d709a6 0x2043e9409d8926 0x48406b80cf013a 0x24a040c0650e7e) (w 0x194647811f018a 0x3cc471814f08d6 0x2ec04080650c46 0x2763d28177002a)) (q (w 0x31403288e30125 0x53c647811f0127 0x188c079815182a2 0x2e9444d417d80ca) (w 0x5fe08186c91572 0x6c4589889b055d 0x5fc1288b8111ea 0x2140af815507ce))) (q (q (w 0x2d6c06b87fd019a 0x20404e817d0fa6 0x5403281770176 0x1cfc06b80928103) (w 0x188c07981510e3e 0x5403280810fbe 0x30c577401582ee 0x48c07f810300b6)) (q (w 0x1c0a040c0cf0886 0x14e091805300b6 0x16e5ae820d0535 0x3ec02d80cf02b9) (w 0x36c09140938b32 0x1744314854f0786 0x166421e8b17084e 0x12406b8052813b)))))))) (q (q (q (q (q (q (w 0x16645d680810f2e 0x16a029c09d011e 0x14c07d8093027a 0x14e00a80bb0b32) (w 0x2062a783bb0aa1 0x1a74047c39f15c9 0x176414180808127 0xc0a040c049052e)) (q (w 0x18a414b86d70dbe 0x2c5c20f84270baa 0x166404081f5087a 0x16e07d805a813b) (w 0x1e5a04ec599013a 0x27406b80c382ba 0x2ec029817b02e2 0x1e92029c7a5002a))) (q (q (w 0x54029809d8562 0x35c06780c280a7 0x12438240c38e7e 0x16e2cc805a8093) (w 0x30c0a78b4102d5 0x27402980bb0f4a 0x1e9200ac131002a 0x296a029c3bd0212)) (q (w 0x14c00a409d8bae 0x1be438c83c880a7 0xe414880bb90ea 0x15ec03640c3805a) (w 0x30c05d8627084e 0xb40a080650072 0x296c061406d904e 0x2c0c23f850d0bae)))) (q (q (q (w 0x30e1cd810518b6 0x540298abd0019 0x27458140cd805a 0xa5a04ec10511da) (w 0x19454240db8386 0x34c326806c81e7 0x33405180f3018a 0x30a029c053002a)) (q (w 0x4044138105191e 0x1e7c02980cd002a 0x48c649811e802b 0x20f411a896680a7) (w 0x141456f8c77123e 0x1b6042839b03fa 0x1be406982ef0175 0x7f42828adf00da))) (q (q (w 0x20f2036c1010736 0x1144495859f132a 0x177205dc0850d9e 0x2bc437a805515e6) (w 0x206417480f5051e 0x188c4718b170176 0x543a040558ffa 0x1ee03d8798802b)) (q (w 0x5405dc5590f39 0x1fcc00287dc8187 0x13e0278796819b 0x3ce3db80050f55) (w 0x5207ac07b0059 0xccc4b340fb8452 0x68c5f240ff8b4a 0x2fb404741318d0e))))) (q (q (q (q (w 0x23e36486eb0d3a 0x1b32049c6eb0125 0x27cc3f2408f811e 0xbec63a80da827b) (w 0x101405385a881b7 0x2c0c47d85d708b6 0x29e080839b1272 0x4060d78b5d1701)) (q (w 0x5064cf815f17e9 0x1c1408f873f118e 0x1940928101073e 0x1aaa0a7c73f02f6) (w 0x54638282970bb2 0x1db463180990031 0x1e0c4df86eb1702 0x4040a8893305ce))) (q (q (w 0x27541f08065023e 0x54439f81411162 0x19408f8101024a 0x2cac5724019829e) (w 0x1bac3b68c630d2e 0x103c11b83430d92 0x1cfc0a788b10032 0x47c080812502a2)) (q (w 0x1ec032805300ca 0x30c00a802d0b7a 0xeb4047401981f6 0x41a080c065024a) (w 0x117c2ee410790e6 0x79c2a6854b0c9e 0xfbc00186d304d6 0x18ac14180d7073e)))) (q (q (q (w 0x34c0628125020e 0x35c080410780ca 0x2eca080c0c501a6 0xcc44d489dd08be) (w 0x18ac141839f0006 0x26a451584508007 0x275445883e10206 0x35c090808f0006)) (q (w 0x19409280c501a6 0x19404986cc8007 0x23e06280d301ae 0x14444ea82dd1161) (w 0x5e44d481070a12 0x23c2de81010006 0x27e2001c065024a 0x1534328864f02c2))) (q (q (w 0xa5437685d515ca 0x1c9c0f282051456 0x35c00181af1702 0x2a3a001c06501a6) (w 0x95c5c0409385c2 0xc049808f035e 0x332001c065024a 0x1e6400287d3065a)) (q (w 0x1f9a049c0d7005a 0x1dac3e9813100e6 0x35c3cc80f3000a 0x1ce0168003019e) (w 0x23c439824d03cd 0x23e06280d300ca 0x1cc04782e11115 0x70c14a407381a6)))))) (q (q (q (q (w 0x2de45c082050126 0x640018073035e 0x3ec03280c3002a 0x1e5c26b818c8007) (w 0x1b421b813d15ce 0x1942de850509f6 0x28cc1f082a10072 0xb41cd89d507f2)) (q (w 0x6408280a68033 0x30c07d80030b7a 0x14c436b4003802a 0x56494899713ea) (w 0x1d0200ccb510015 0x63c00a40038006 0x1b645a8b02802b 0x1ce2128091078d))) (q (q (w 0x23e3118a9110f1 0x237c1ff8c930901 0x13ec57189b50a5a 0x26d436640919892) (w 0x49441e40939892 0x2b7c26f80e100c6 0x7f456f86d70126 0xe6c01680390a0a)) (q (w 0x28245bd8c528127 0xe6c01680390c5a 0x2d32053c6cf0dda 0x137a053c0a7084a) (w 0x24c139808f00c6 0xe428281fd15be 0x1e72031c39b005a 0xe1a047c7950aba)))) (q (q (q (w 0x99c050809f119e 0x1b2444e85c30b8a 0x2c6a049c6c50da6 0x1d642c986810346) (w 0x1e543d1879b0f32 0x28628189e0813f 0x30e14182e7052d 0xce08e80330245)) (q (w 0x1e7a047c003011d 0x11e420340cd8ab2 0x3860018794819f 0x38607082430f39) (w 0x2e6a079c7810f91 0x295c07940fb82f6 0x2d1c07d40f3865e 0x299c2664101900a))) (q (q (w 0x166402d80808207 0x41e53a807a8103 0x33e067811d805a 0x1e52092c0350799) (w 0x1f445d402f805e 0x1a7435c80d70d32 0x48c01982191336 0xf84103407d81ae)) (w 0x35c2cc805b0126 0x127 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,10201145397),(2,17114521721),(3,14295834777),(4,1121514518138265747),(6,140203840405625),(8,35737684910105),(9,3320792278522472734729),(10,14942434710188626288669),(11,968391031631585332),(12,609134509375722247366269616260),(13,12953264180),(14,105563586043937),(15,508960087763918873),(16,84121834545192),(17,139102583955552),(18,828760198239789108),(19,972895731307413637),(20,1139534415212847257),(21,972895731307454597),(22,983093),(23,118211794960456),(25,17593863929863),(26,17114497145),(28,8120885333),(29,39034340671495),(31,2576175524320841905651567187623942),(32,636377653827542561888771711028),(33,10470023265),(35,79167588868118),(36,172884047660994934382100993423700641611782),(38,1393949035865217486133147554436188881264197636),(39,7933054824775393484853),(41,572025873830674440),(42,314474553079773121540581138473),(45,4685981958108524945428),(46,119989651155929180966133801),(47,22541666271249),(49,314474553042884138092301033513),(51,16980385998),(54,4612149937022662311958),(55,1121514517668757600),(57,4612122909927340032060),(58,534855083855360527829352783912),(59,4612122907727779668000),(60,968383879168401448),(61,8456708182),(62,382835108069244953),(63,14295441480),(64,21104009731681973369253482876085960724),(65,12885942369),(66,68723436593172),(67,8389607469),(68,62128917127193),(69,13490135124),(70,572025879736934497),(71,10201382965),(72,314474553042879639991171325996),(73,11602052046341096194762111232293903118133920735248),(74,4612194960922965778457),(75,118205620953153),(76,1824004580007002116),(77,562996686692261913),(78,463918595274448921),(79,61662337802057675920965660),(80,69826371133487),(81,835624),(82,37480722203630075017469996),(83,20771459319059887255185722283385012268),(84,2039848),(85,5756068744874883883033),(86,983080),(87,807167736100484485985459273753),(88,77380661380305078804144288),(89,7379400274594278744089),(90,609131789255712106652380577924),(91,563017027187785773),(92,123709488275657),(93,1974374),(94,123154966519841),(95,1080990362929963073),(97,32439150026772),(100,1646632),(102,1892464),(103,68176230916121),(104,4295393304),(108,8523620381),(109,68723033874452),(111,198092471690860207566194122770),(112,83569729249320),(114,8892344071655957995680),(115,959350843269783592),(116,2072790),(117,117107988783156),(119,8892344071654615523481),(121,76472380082122483021914165),(122,8456421429),(123,117108257234996),(124,117107988668468),(125,38386531012022871490109465),(127,69827377815599),(128,38386531012020122509582356),(129,76473634861605291707482262),(131,66526963744793),(132,109959686529111),(133,309521886191296836279728439316),(136,9408924951215477039144),(137,41210449345224118584502896648593309712),(139,1013428127551135879),(140,69827377504309),(141,9408852893621439111208),(142,53332085743641),(146,1139528367697019001),(147,9408852904619508506784),(148,9408924968811421180049),(149,314470018058256409860937941031),(150,37782068048165764304257028),(151,123159531028632),(157,9408979025201290993877),(159,10847149437785721061416),(161,13489799208),(162,14294777880),(164,77380661308229890432180276),(165,2576143351179295940261280410353708),(166,1013432526336352469),(169,222854597465410731045315723333),(171,16577650790),(172,508960089911402521),(173,141304223629408),(177,14361501719),(178,8523409190731657158866),(179,34155954870289455863111705),(180,3800421137436625084476),(182,16979828832),(185,9187478466036428816584),(192,15101239324),(197,562985690300915729),(200,508942496047505425),(219,9408961009154117541940),(231,2140029502325107515398),(235,126455045472297),(237,1116998273119723561),(238,238715522013962260),(239,255031667983396377978766172164),(244,69826572197905),(245,53332018798617),(246,38388006747047917942849564),(247,6789194543930004275240),(252,5172638442649035714316601402818702),(253,69825900978223),(257,562985691106353184),(261,38388006967750691788636218),(267,138548934582325),(270,106114751782952),(272,508963389251969103),(276,1974312),(280,1639371844329504829),(282,56629546967087),(285,77379554458557169306640404),(287,1892392),(290,106115287646248),(295,572019282331172911),(310,42540468488704677714881361521472077876),(311,9150684000996322254865),(313,4686035973815725793288),(320,238718269719232517),(324,12550823988),(325,12013690932),(337,846777896022474804),(340,9002839868169239298100),(342,1157548813655277761),(344,69827377897575),(345,1121520016703365172),(347,9187446908949172985908),(350,67707778903647234107318293),(353,968391028141760564),(355,9408961008054002262068),(358,47832312815641),(361,572019281996005446),(363,7859002107516982558760),(374,572025879065534511),(377,1819489987679600669),(384,10773132748769539981316),(399,562979093835259945),(404,2576106207235092483328596299292701),(413,12886466733),(418,16980295893),(421,572019281593114665),(431,1842040971433844782),(433,5192928282312287594472423474921662),(450,633902377437109347611269669017),(453,77380144799411771429888153),(462,572019281995743270),(470,8523620411),(480,85772108210197),(493,1121520016971981000),(506,14362312789),(511,69827377619015),(513,17047715948),(515,1753212),(516,572019280922140745),(517,83569393803297),(519,35738087759892),(523,126457260597391),(524,1076479072627450006),(535,4990062091780815136696132941717512),(542,572019281995890735),(573,9335065857947334770694),(575,67625804152854),(580,999917878962077846),(605,999917878961823879),(614,16980287694),(616,109414628007944),(628,14363033721),(633,77379554458557166556225681),(636,11073388584),(642,572013783632502857),(657,139653010940110),(659,2535603291981519605143532657352750),(703,85770430324789),(758,1112490274037334068),(765,9408965504506602864818),(766,999917878962077875),(767,1148554809278136473),(773,2007092),(783,9445854497300932665396),(790,4132561606655657492524),(791,136902151184436),(845,213858904293420),(846,222652312633348),(847,224851335888900),(850,88253983147315782721110020),(853,56631425687559),(861,3350821),(866,216057927548972),(868,217707194990636),(869,216060075294796),(870,222105241501740),(871,224854020571180),(875,222657145061452),(876,1646704),(878,917576),(880,1974392),(881,16980287575),(888,3318087),(900,9002839860471919697972),(901,69823350874141),(911,238713322386694149),(913,17046183999),(931,1121515609998917656),(956,16980287584),(960,139103321096220),(995,1819479540909793286),(1005,977398225181523992),(1018,463922444504809545),(1019,69827377741886),(1020,1139547610023649464),(1022,563012081533165641),(1024,69824827367446),(1031,1153061708313116883),(1032,51682885394454),(1034,9408852906269715611798),(1036,8523849788),(1042,106115288473640),(1043,6107619353),(1056,8523849836),(1058,101715093651496),(1062,68725181423645),(1064,118207768879236),(1070,136901614051380),(1071,136901613223960),(1074,46733271146516),(1075,9187478466036428349572),(1077,69823350833184),(1081,31131979875570177766735876),(1091,62128917127200),(1092,140204578291884),(1094,436896997510029337),(1103,68727664648261),(1104,4132561614353581309996),(1108,4169401049959085973529),(1110,508960089106333764),(1113,106115557081140),(1114,8389287996),(1119,864776896871931929),(1128,53332153073696),(1136,9076811516241478590614),(1137,563017031214342189),(1138,6510272577),(1141,67625669918740),(1142,47833118089224),(1144,562985690770677785),(1147,572013783363952662),(1153,328778717394550801),(1157,572024230469492830),(1166,2039880),(1168,463922444504735782),(1173,69827377872990),(1176,571992889958408224),(1185,7969952822025031721012),(1186,572025879736934494),(1187,38388006589401038250483720),(1193,495452589698654246),(1198,2039920),(1203,69827377872958),(1205,138548934615101),(1210,69827377684542),(1215,9335174015816044126392),(1221,110621398517234025747955790),(1223,508942496047636512),(1227,69825498669088),(1231,37479061866046405432672284),(1238,328785314934104086),(1242,8389091381),(1250,8389009453),(1259,68723839295520),(1265,68725181653069),(1278,950360687451996212),(1281,972894630654926900),(1282,633902378359595187678180262087),(1288,56631426162767),(1296,62128917299273),(1297,572025876515299353),(1298,9408961008054606430392),(1300,1013428127954141332),(1306,1143976434672001097),(1308,572019281996005438),(1313,7969822190145161560199),(1316,1080933736470208537),(1329,495452589698260999),(1330,140202699579596),(1331,9076770979996205965462),(1334,391853302507347993),(1338,8523620377),(1339,35738288988177),(1341,9076798002144061571207),(1342,1121518367436087431),(1344,2693517391279308349460),(1350,572025879736934462),(1351,69823350931481),(1358,9076798003793396162695),(1361,8523620417),(1364,69823350833169),(1366,6510329885),(1368,1153058408234164276),(1376,68727664943181),(1377,1842018980395655174),(1379,68727664451613),(1380,69827377405981),(1381,68727664451629),(1385,69824827367449),(1391,572025877320769606),(1398,6510272537),(1402,1646712),(1406,495452590168531017),(1408,6644473876),(1409,463918595878494230),(1410,572017632728301606),(1411,563017029335531597),(1418,999917878961578119),(1419,69827176570927),(1420,69826371051545),(1424,123709689569425),(1429,5704687635),(1436,175654130839355399),(1438,1112492474402897972),(1439,572004986935435337),(1441,47833118089236),(1442,213859374194732),(1443,292763115857453076),(1445,508960090314432585),(1447,69824827506713),(1454,29140346839060),(1457,463918595744276548),(1459,69823350833181),(1460,463924093772177430),(1462,69823350833177),(1474,69827377856572),(1481,572025879736934465),(1484,9076811514592278274198),(1487,360328106927792153),(1491,68726724976693),(1495,15053052131384536809517),(1498,572019281995808830),(1501,572019281996005414),(1507,391835709247488007),(1509,16980385820),(1511,15101239502),(1515,8389353532),(1517,77379554463061319026475165),(1518,15101182109),(1522,9445818456958974992544),(1529,508960089106292765),(1535,1121518367436087494),(1545,8523395679932775022742),(1548,6510272541),(1550,563017027993190445),(1552,69827377741871),(1555,562985691106377760),(1561,572019279445434393),(1563,69823350775825),(1564,572009384579162156),(1575,15053106175678301700140),(1580,56629546852399),(1581,51682885550105),(1582,563017030140936269),(1583,1013427028241227924),(1584,38386900036986235108270105),(1592,46732801245209),(1596,572025877454987272),(1600,40878142403238241520247975905333608473),(1603,77380439947316950917095584)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2598594 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x17443148a110149 0x7ec58b843d049e 0x24e06b805b0126 0xbc3cb817100f9) (w 0x4c60a18794814b 0x7d458b809311d5 0x5e406b81310102 0xbc3cb80a500fa)) (q (w 0x16942a8407d81d2 0x11bc34e85d70d9a 0xcc38f81df1656 0x35c06181dd0246) (w 0x3a4017879702e2 0x267c432403380fa 0xccc582408181ae 0x1b62049c5a50396))) (q (q (w 0x18ac19886510b32 0x1e5463881af0102 0xbc3cb80330126 0x11e403d807d01d2) (w 0x9a2017c02d01d2 0x15c1978b6d073a 0x40e7817b0246 0x620786c50da6)) (q (w 0xec3558b390aa5 0x1a942ec82850d3a 0x1b3434d86b10002 0x2d745b64001881e) (w 0xce01780018002 0xcc3c082bd0f79 0x23c067802f0e16 0x7ec5b640338006)))) (q (q (q (w 0xcc06b800080af 0xc067802f00ae 0x3243dd4001811e 0x33c000802f15a6) (w 0x3ca000c003011e 0xbc3cd87950172 0xcc06b81008067 0x33c0008407005e)) (q (w 0x1f4a000c003011e 0x143e287e70172 0xcc01181248067 0x13743f34023805a) (w 0x11ac00880350ed6 0x33c01780010046 0x6016808f0006 0x462cc805b0091))) (q (q (w 0x1d82000c0010f45 0x1f4a011c76b000a 0x2bb408e402f806a 0x12640882808067) (w 0x15e3cc80b90f2d 0x2b044718c391215 0x4c402dc623151a 0x1ec000800301c2)) (q (w 0x317c274407d805a 0x262c06081090f36 0x1c7434e83a50076 0x2dc36786cd07fe) (w 0xcc41998c5b0092 0x143c2ed845308ba 0x11e43118b4f12ea 0x49a01dc02d020a))))) (q (q (q (q (w 0xbc3d287590346 0x1e5401c8793005a 0xec166802d0f36 0xcc000800300fa) (w 0x11fc28685268067 0x1a8c03480370902 0x80c1a48255168a 0x414413800f184e)) (q (w 0x23b40bd89d71686 0x132007c2f10322 0x34c178817b13ae 0xc0078b43018a) (w 0x3e03e80010066 0x4b2019c84d00ad 0x1442b087af01fe 0x35c06d805300b2))) (q (q (w 0x8ec0d18bda806f 0x112401b86870eb2 0xde06b849b0f3e 0x1b3402c80510131) (w 0x21401b8b1700a6 0x1e6402b80d701b6 0x188c0078a230066 0xce00187950002)) (q (w 0x7e3cd801f0db1 0x3a01bcc611255 0x1ef200fc033003e 0xc019801f14ea) (w 0xce178803e803f 0x82c05782931709 0x1c741d28bc71316 0x1b3c1ff86f10d3a)))) (q (q (q (w 0xccc62d831f0d9a 0x124408845d0662 0x25d428788271632 0xc3118105169e) (w 0x7e00f800f0002 0xc36e403b81ea 0x1ca40d58126807f 0x17c26b875b0ed6)) (q (w 0xbc0828095059a 0x3c000802d0072 0x1e5401f801f0076 0x2bb43cd40018006) (w 0x63a0803b0002 0x392001c2290f3d 0xa43c9400f8352 0x209403a401f8f46))) (q (q (w 0x39c09c402f8002 0xb201cc001026a 0x1184609403b89d2 0x66c017403f8932) (w 0x1264728792805f 0x13617888b502d1 0x101c3c980a30f2a 0x1d62028c001000e)) (q (w 0x16600081111832 0x31642a986ab039d 0x172c4e285d108fe 0x54c1f28ac1174e) (w 0x2d2c2158221115a 0x1e741cd80590f3e 0x3f40364059847e 0x12a408d8039042e)))))) (q (q (q (q (q (w 0x1e5402c879b0352 0x11ac11f879d0f4a 0x402888250dc6 0x1e640008007080e) (w 0x17e08c879280b3 0x4fc35e85050d95 0x24ac1cd85a315be 0x8fc27d879d0f2a)) (q (w 0x3f447b879480d3 0x1e6c0d484a90072 0x209402c80690146 0x1b8c3d1800100a2) (w 0xec3cc8001000e 0xee00387c48073 0xe2028caa300f5 0x1663c9802d012e))) (q (q (w 0x1e8c3cd870b1795 0x11e403d879300b2 0x1ec02f802d0072 0x166016803908f2) (w 0xbe01c802f0001 0x402c84a10086 0xb401c80050f4a 0x17e016803900f2)) (q (w 0x188c034cac70eb1 0x1e6c24f801f005e 0x16419f87a500be 0xb401c80050002) (w 0x11e4041807a805f 0x44a01cc79b005a 0xbc30d8001186e 0x434005807b005a)))) (q (q (q (w 0x186c0ed81351486 0x127c0168479005e 0x401c819d028e 0xf7426c87a280b3) (w 0x76c09c8b150a26 0x45c0ce849f0c36 0x2c0188033021e 0x3b4016802f168e)) (q (w 0x164060800101c6 0xb423c807b0072 0xb400287a50afe 0x2ebc43940318f26) (w 0x4406e80cb1586 0x284017805b155a 0x2eec169803d0b32 0x22c281890b0c52))) (q (q (w 0xcfc2b4879f075a 0x11e403d80010062 0x15743cd879d005a 0x4407780688023) (w 0x1e72019c0010062 0x188c019879f00b6 0x400880290f46 0xb423c807b0062)) (q (w 0x138c02140118aba 0xa601680050f4a 0xce008804f0059 0x7c3d1879b0052) (w 0x7e018833f0002 0x18ec139862d0805 0x1e7407f83ad00b6 0x188c017850318ba))))) (q (q (q (q (w 0xb400287a5003e 0xae01588508053 0x3c4014804b0266 0x456487590336) (w 0x143d2801f0062 0x3c3cd4029805a 0x1e7c01880010052 0x143d2801f00b6)) (q (w 0x1d62007c79d005a 0xcc426879b01de 0xa601880010f2e 0x1e7c0148499001d) (w 0x1e94000801f00b6 0x3e3ce802d000a 0x18645338523007d 0x53201cc49908c2))) (q (q (w 0xac01c403d9732 0x429280330932 0xae0168005001e 0x6a400f80e50051) (w 0x592014c0010062 0x424f800f08c2 0xc402a87968063 0xac3cd80290f3e)) (q (w 0x1e940078547005e 0x443ca802d000a 0x46203800f803e 0x7e00780490f31) (w 0x5d43ce898f0199 0x3c3cc802f009a 0x1fc26b875905e2 0x400f879b0f26)))) (q (q (q (w 0x2c45e7401f8022 0x18c56580908053 0x1e6c03f8623005e 0x4400787990002) (w 0xc7c2ed8b3e8057 0x17438b86c90b4e 0xcc44958c2100c6 0x13c403f802f0fee)) (q (w 0x401586870716 0x3c3cc801f0022 0xc7c053402b8f3e 0x248411989b50bb6) (w 0x440178afd0fea 0x1e7403f879b0f32 0x1e7c000800f0ab2 0x3c3cd879909fa))) (q (q (w 0x6a425480288023 0xac3d286750022 0x4600f80010f3e 0x13f40088a2100fd) (w 0x400787990f36 0xf7459083848053 0xab43d284d3098e 0x400787990212)) (q (w 0x1c304826f0e56 0x7c008802900fe 0xb4017861b0002 0x6016800f09d2) (w 0x265c00a82f30651 0x1fc29984251262 0xfdc2718759031e 0x1e94007c7a3099a))))))) (q (q (q (q (q (q (w 0x3643ad4011800a 0x6c11480110f6e 0x400287a309c6 0xb5c2f680b48023) (w 0x126407b84f9108a 0x5600082c308c2 0x1e8c26a80110f35 0xec5f987f08023)) (q (w 0x138c23c800f0046 0x14ca007c0050f46 0x1e9c3d8842b003a 0x6c3d184e3001e) (w 0x1c008879b0002 0x1e8c266801509aa 0x21743098040800f 0x1c3d080011562))) (q (q (w 0xd143d140078f46 0x3e3a08007800e 0x1de400287a514ea 0x9a002c4070f46) (w 0x14056401181f2 0xd2c26a874a803f 0x159c3a6813b0ea6 0x1c3a787db0e86)) (q (w 0x7c3d18479000a 0x1600287a0800f 0x1f143d3834b0f81 0x125c2b3813b0ada) (w 0x26b407e81028047 0x138c30988bf0046 0x143bc849708c2 0x1e00f87a3000e)))) (q (q (q (w 0x1c002862f12fd 0x2a2003c0010f46 0x1e64007891d111a 0x13543cd8005000e) (w 0x130454e40058f46 0x17b438483dd0016 0x211400a84990586 0x427c860b01ee)) (q (w 0x4da003c001002e 0x2c01081ef008a 0xa24191838f042a 0xaa426b87091286) (w 0x211425482a313fa 0x1431d860b01ee 0x22ca007c00109f2 0x12ec59e81ef043a))) (q (q (w 0x560008a7b162a 0x7e14580eb0551 0x30424484d11451 0x184481812301fa) (w 0x400840218926 0x7e000801e8023 0x8e249803d11c1 0x22841f1889f173d)) (q (w 0x9e3118841010e 0x522014c57b1081 0x1d02015c0010cee 0x1cc0094007800e) (w 0x2d2c1cd83cb16c6 0x1e7c3ce842b0442 0x1e6c16f8229047e 0x6c422800f0546))))) (q (q (q (q (w 0x13e4002846b01ee 0x1e640a287410002 0x25ac40c4007800e 0x18ec068807b001f) (w 0x2a8c3cd40138002 0x6e00080d100f6 0x1400d84d70025 0x1e6c0c180768027)) (q (w 0x140a2800701a2 0x17ec3ce401b8002 0x1e9431083c90736 0x280c40c864106ee) (w 0x1c400584650516 0x4002804b00d6 0x263c094879e805b 0x1cac40081750f4a))) (q (q (w 0xb409980fd0316 0x25ac0c5872b034e 0x6c25484d70eb2 0x1d040a280d101ee) (w 0x4c00380050c76 0x41c3cd40078002 0x1c3cd8aed000e 0x1e4c4b58a8e8027)) (q (w 0x13c400a401b8c76 0x7c3ce800b1216 0xc00d8245047e 0x118431184f90c16) (w 0x1e64249801109ae 0x1ec00280070026 0x27405140158002 0x298c3e389528037)))) (q (q (q (w 0x2a342cc86d7046a 0x8fc3ce85050736 0x8a43cf84090052 0x240c395401f800a) (w 0x1e4c122802b020a 0x1d6400f87a50036 0x4064879509ae 0x560098007002a)) (q (w 0x53200dc63b001d 0x6ac3958021098e 0x1e4c3438be502de 0x1d6403d80050036) (w 0x15c3ca879909ae 0x251c08f401b88d6 0xac40ab802301fa 0x1d64032801b0f3e))) (q (q (w 0x1e6402b84d70f2a 0x1c002846b00f6 0x4a00dc0150026 0x29243ce401f89ae) (w 0x863ca85690aba 0x11a011c26111e1 0x1e4c09381050356 0x1e7c01087a50046)) (q (w 0x29b400287950ad2 0x54009801f0eb2 0x1e3d0801b000e 0x5c5328a7d0015) (w 0x1a3430f40138012 0x4a00ac0010ea6 0x406840138002 0x7e2b380068037)))))) (q (q (q (q (q (w 0x2400b80190d19 0x193400f87410c3e 0x118400880050c76 0xcfc003856d0c26) (w 0x1d0200bc0010036 0x1431d80150026 0xcfc2b686130022 0x1c00b85670036)) (q (w 0x2c00487408027 0x4c1ed814d14fa 0x1d1c3cc80110ada 0x2fa004c00708d6) (w 0x1c2ad80050ace 0x1e7c2058c808027 0x118408a87950f36 0x222200ac613092e))) (q (q (w 0x281419d826d03f2 0x125c3378363190e 0x156c20b84d70c26 0x40b98bff082a) (w 0x29f443381d70f4a 0x7c00a83db029a 0x15b405480110026 0x156c002863b092e)) (q (w 0x243cc833f000e 0x1bc04687a48013 0x1e7c3c9862f058e 0x1430584970f3a) (w 0x2400f80070ab6 0x1a004c7990002 0x15b400340118152 0x4d40b788d08027)))) (q (q (q (w 0x5407e8b68802b 0x217c2ad879d0856 0x1d0425680f7028a 0x2400f879f000e) (w 0x2e4c3d240158002 0x543cd80178bfe 0x1d0442f801f0f3e 0x1c2ad879d000a)) (q (w 0x247400340158002 0x1e74008800902ce 0x1e7c00a80070ab6 0x8c0c04019803e) (w 0x7c3cf80190f36 0x160028011002a 0x1e541cd88a90151 0x2400f879f0026))) (q (q (w 0x14068855b0f3a 0x1e52008c001000e 0x4c512879f146a 0x443cd84a70ace) (w 0x143ce87930c5e 0x1c2ad860b0012 0x1443d040058002 0x13a2003c00101a2)) (q (w 0x1e840038479000a 0x15a40f58794800f 0x2600280070f2e 0x1c08a80c9025d) (w 0x1e7c0ac80050a4a 0x1c00287970012 0x18f41188640800f 0x464ae80068013))))) (q (q (q (q (w 0x149400e82b70179 0x1a009c001067e 0x221c3ca40158ada 0x1c0098011002a) (w 0x4e000874101a2 0x34400988e50f31 0x22448e40138002 0x1e00380110026)) (q (w 0x217a008c0010c15 0x418040138002 0x6600082b2802b 0xada00ec00103d9) (w 0x40db401f8002 0x8e00084f88043 0x37a014c0011089 0x4384402b8002))) (q (q (w 0x60008024805b 0xd7c5c28bd70295 0x11640154025989e 0x2c1c44f89e30216) (w 0x1fdc60e85a3004a 0xbb4391862312ce 0x19340a384dd0f46 0x143cb86d90f2a)) (q (w 0x19a012c0070f36 0x29dc39581a709e6 0x1e6c3a0815b065e 0x1e8a015c003000e) (w 0x2ec012802b001e 0x2a043ca400f8f3e 0x13742b487590782 0x1e6c3cf80050f2e)))) (q (q (q (w 0x3ea012c115000e 0xcbc0bd8c1d13ae 0xf4c013402b8c46 0x9401587a2804f) (w 0x143cb800f0006 0x13742b480b2801f 0x45400287970f46 0x1c3cd879f0036)) (q (w 0x1a7c0e68014804b 0x1c4c00440158d76 0x35406380148013 0x9c00480530176) (w 0x1b643ca806518f2 0x6c00180250c46 0x143cb879f001e 0xc27486e08007))) (q (q (w 0x1b82001c79f000a 0x1e7c00187a5006a 0x40054003800a 0xe4c24485fd021e) (w 0x194427885d10a9e 0x18f2000c5991472 0x2004c6230b82 0x1ec11f879d0e46)) (q (w 0xa401687a1006a 0xc00880230152 0x127c00d8479000a 0x6003879b0e82) (w 0x2f7426e868b09e5 0x2aa40b787590e56 0x1e6c19f886b16ce 0x2e3d285bd04c2)))))))) (q (q (q (q (q (w 0x7a44b5801f0e55 0x2c00987f9068e 0x9843cd8741065e 0xc00387a50036) (w 0x843d040018002 0x1d04000800d0c2e 0x1e6c00185bd000a 0x4ac1ce4001800e)) (q (w 0x9540518599176a 0xc5b6832f04ba 0x2a3458b801c8017 0x51c26e87a30c46) (w 0x3600180070f36 0x2b0404d82ff1871 0x3e3118a8d128a 0x11ec580839f0a9d))) (q (q (w 0x1d641e0800f0f46 0x8fc3ce8599001a 0x454003879b0016 0x1e5400287970006) (w 0x2a43d0807b0192 0xa005c00108f2 0x36000800b1866 0x3e23c807b15e9)) (q (w 0x2b04630400d801a 0x463118a8d128a 0xef40a384d9013d 0x19a00ac79b0f46) (w 0x1a0400a83c10476 0x408a84790f46 0x343c980050f2e 0x1e7400880070f36)))) (q (q (q (w 0x1e5c001800f0aba 0x360058001000a 0x443d184dd0155 0x1c3cd800b022a) (w 0x143cb800d0f2a 0x203a007c0030002 0x3f45ee88150832 0x45409181210782)) (q (w 0x19bc3c9817b0a32 0x1ec3d0849d0032 0x1e6c23c800f0f4a 0x1940028797000e) (w 0x4005800d0f2a 0x46003816c801f 0x1e5400881150155 0x1e5c000800b001a))) (q (q (w 0x16fc2014011800a 0x55c2cb8009085e 0x443d180350a7a 0xc006879500ca) (w 0x156c3d0847900f6 0x14005800f0f3a 0xdc4b340098002 0x443d187fd0012)) (q (w 0x1ec00687950006 0x143cb800108f2 0x3c3ce855b0f42 0x4c00b40018016) (w 0xfd4001801b0e82 0x1e842ad879d0f2e 0x1e6c002800109d2 0x2c0c3ca4003800e))))) (q (w 0x115400181630ada 0x156c3ce87970f32 0x1400084e90f42 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u46 := (R u110 Z2329 110)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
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
  have good : Claims4 f s2598594 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1076,(R u37 Z1970 37),(R u121 Z2975 121)⟩,⟨(R Z272 u5 5),Z1231,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3306⟩,⟨Z516,Z1521,(R u15 Z2391 15),Z3691⟩,⟨(R u15 Z786 15),(R u114 Z1750 114),(R (R Z2776 u50 50) u53 53),Z4035⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1112 85),Z2019,Z3105⟩,⟨Z373,Z1332,Z2258,Z3328⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1545,(R Z2430 u79 79),Z3866⟩,⟨Z818,Z1782,Z2815,(R (R Z4062 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1166 85),Z2046,(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z459,(R Z1444 u91 91),(R u110 (R u101 Z2304 101) 110),Z3505⟩,⟨(R (R Z666 u69 69) u79 79),Z1608,(R u116 (R u114 Z2580 114) 116),(R (R Z3924 u27 27) u91 91)⟩,⟨(R u114 Z927 114),Z1822,Z2863,Z4110⟩⟩,⟨⟨Z159,Z1200,(R u121 Z2093 121),Z3261⟩,⟨Z484,Z1501,(R u110 Z2373 110),Z3609⟩,⟨(R u15 Z734 15),Z1647,(R u116 Z2679 116),Z3951⟩,⟨Z1001,(R u37 Z1906 37),(R u121 Z2931 121),Z4134⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1081 21),(R Z1983 u167 167),(R u121 (R u114 Z2980 114) 121)⟩,⟨Z288,(R u121 Z1268 121),Z2218,Z3311⟩,⟨(R u15 Z525 15),Z1529,(R u15 Z2398 15),Z3765⟩,⟨Z790,(R u114 Z1754 114),(R u114 Z2792 114),Z4043⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1131 21),Z2025,(R u57 Z3117 57)⟩,⟨(R Z379 u136 136),Z1338,Z2262,Z3412⟩,⟨Z597,Z1557,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3896⟩,⟨Z822,(R Z1791 u33 33),(R Z2830 u53 53),Z4068⟩⟩,⟨⟨(R u65 Z130 65),Z1180,Z2054,(R u110 Z3204 110)⟩,⟨Z466,(R u21 Z1455 21),(R u110 Z2358 110),Z3521⟩,⟨Z677,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2606,Z3930⟩,⟨Z936,(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4115⟩⟩,⟨⟨Z164,Z1205,(R u121 Z2106 121),Z3292⟩,⟨Z491,Z1507,(R u110 Z2378 110),Z3635⟩,⟨(R u15 Z743 15),Z1652,(R u116 (R u114 Z2685 114) 116),Z3959⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u110 (R u101 Z1933 101) 110),(R u121 Z2935 121),Z4150⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1102 u150 150),(R u101 Z1988 101),(R u121 Z3027 121)⟩,⟨(R u15 Z308 15),Z1296,Z2222,Z3317⟩,⟨(R (R Z559 u79 79) u91 91),Z1537,(R u15 Z2402 15),Z3816⟩,⟨Z794,(R Z1760 u97 97),(R u114 Z2796 114),Z4049⟩⟩,⟨⟨Z88,(R u21 Z1141 21),Z2031,(R u121 Z3132 121)⟩,⟨Z404,Z1432,Z2267,Z3488⟩,⟨Z612,(R u15 Z1569 15),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3907⟩,⟨Z897,Z1800,Z2841,Z4075⟩⟩,⟨⟨Z149,Z1189,Z2061,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z472,(R u21 Z1467 21),(R u110 Z2365 110),Z3545⟩,⟨(R u110 Z715 110),Z1633,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3938⟩,⟨(R (R Z962 u17 17) u27 27),(R u37 Z1873 37),(R u57 Z2923 57),Z4122⟩⟩,⟨⟨Z178,Z1217,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3297⟩,⟨Z498,Z1513,Z2382,Z3649⟩,⟨(R u15 Z778 15),Z1656,(R u116 (R u114 Z2689 114) 116),Z4019⟩,⟨(R u21 Z1044 21),(R u110 (R u101 Z1939 101) 110),(R u121 Z2940 121),Z4164⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1106 85),(R u101 Z1998 101),(R u121 Z3039 121)⟩,⟨(R (R Z352 u69 69) u79 79),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2253,Z3322⟩,⟨Z576,Z1541,Z2414,Z3823⟩,⟨Z814,Z1772,Z2811,(R (R Z4055 u27 27) u91 91)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1156 85),Z2042,(R u121 Z3144 121)⟩,⟨(R u65 Z434 65),Z1437,Z2271,Z3495⟩,⟨Z616,Z1588,Z2486,Z3916⟩,⟨Z923,(R Z1814 u97 97),(R Z2853 u117 117),Z4103⟩⟩,⟨⟨Z155,Z1194,(R u57 Z2074 57),Z3257⟩,⟨Z477,(R u85 Z1487 85),(R u110 Z2369 110),Z3598⟩,⟨(R u15 Z728 15),Z1641,(R u116 (R u114 Z2674 114) 116),(R (R Z3945 u27 27) u91 91)⟩,⟨(R (R Z988 u81 81) u91 91),(R u101 Z1891 101),(R u57 Z2927 57),Z4129⟩⟩,⟨⟨Z184,Z1225,Z2170,Z3302⟩,⟨Z505,Z1517,Z2387,Z3665⟩,⟨(R u15 Z782 15),Z1723,Z2753,Z4030⟩,⟨(R u85 Z1060 85),(R u37 Z1959 37),(R u121 Z2944 121),(R u85 Z1060 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1077 21),(R u37 Z1971 37),(R u121 Z2976 121)⟩,⟨Z284,(R u57 Z1242 57),(R (R Z2196 u59 59) u171 171),Z3308⟩,⟨(R u15 Z517 15),Z1524,(R u15 Z2392 15),Z3694⟩,⟨(R u15 Z787 15),Z1751,(R (R Z2778 u50 50) u53 53),Z4038⟩⟩,⟨⟨(R u65 Z66 65),Z1128,Z2020,(R u57 Z3106 57)⟩,⟨(R Z375 u136 136),Z1335,Z2259,Z3351⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1550,(R Z2432 u79 79),Z3868⟩,⟨Z819,Z1784,Z2823,(R (R Z4063 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1168 85),Z2048,(R (R (R Z3183 u46 46) u58 58) u190 190)⟩,⟨Z460,(R Z1445 u91 91),(R u110 (R u101 Z2311 101) 110),Z3506⟩,⟨(R (R Z668 u69 69) u79 79),Z1620,(R u116 (R u114 Z2583 114) 116),Z3925⟩,⟨(R u114 Z928 114),Z1825,(R (R (R Z2880 u52 52) u64 64) u184 184),Z4112⟩⟩,⟨⟨Z160,Z1201,(R u121 Z2096 121),Z3262⟩,⟨Z486,Z1503,(R u110 Z2374 110),Z3610⟩,⟨(R u15 Z735 15),Z1648,(R u116 Z2680 116),Z3952⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1908 37),(R u121 Z2932 121),Z4137⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1082 21),(R u101 Z1985 101),(R u121 (R u114 Z2981 114) 121)⟩,⟨(R Z296 u69 69),(R u121 Z1271 121),Z2219,Z3312⟩,⟨(R u15 Z530 15),Z1530,Z2399,Z3769⟩,⟨Z791,(R u114 Z1755 114),Z2793,Z4046⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1132 21),Z2028,(R u57 Z3118 57)⟩,⟨Z400,Z1339,Z2264,Z3417⟩,⟨Z601,(R u15 Z1561 15),(R (R (R Z2457 u44 44) u46 46) u176 176),(R (R Z3902 u27 27) u91 91)⟩,⟨Z823,Z1796,(R Z2832 u53 53),Z4069⟩⟩,⟨⟨Z141,Z1182,Z2055,Z3206⟩,⟨Z469,(R u21 Z1456 21),(R u110 Z2359 110),Z3522⟩,⟨Z683,(R (R Z1630 u64 64) u160 160),Z2610,Z3931⟩,⟨Z943,(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4117⟩⟩,⟨⟨Z172,Z1206,Z2117,Z3293⟩,⟨Z495,Z1510,(R u110 Z2379 110),Z3639⟩,⟨(R (R u15 Z745 15) u143 143),Z1653,(R u116 (R u114 Z2686 114) 116),Z3960⟩,⟨Z1027,(R u101 Z1935 101),(R u121 Z2937 121),Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1103 85),(R u101 Z1995 101),(R u121 Z3028 121)⟩,⟨(R Z323 u5 5),Z1305,Z2250,Z3318⟩,⟨(R (R Z564 u79 79) u91 91),Z1538,Z2409,Z3817⟩,⟨Z796,Z1765,(R u114 Z2797 114),(R (R Z4050 u27 27) u91 91)⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1142 21),Z2033,(R u121 Z3137 121)⟩,⟨Z405,Z1433,Z2268,Z3489⟩,⟨Z613,(R u15 Z1573 15),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3908⟩,⟨(R (R Z906 u17 17) u50 50),Z1808,Z2849,Z4076⟩⟩,⟨⟨Z150,Z1190,Z2064,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z473,(R Z1470 u157 157),(R u110 Z2366 110),Z3546⟩,⟨Z718,Z1635,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3939⟩,⟨Z968,(R u37 Z1875 37),(R u57 Z2924 57),Z4123⟩⟩,⟨⟨Z180,Z1219,(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z3298⟩,⟨Z499,Z1514,Z2383,Z3651⟩,⟨(R u15 Z779 15),Z1657,(R u116 Z2690 116),Z4024⟩,⟨(R u21 Z1046 21),(R u110 (R u101 Z1940 101) 110),(R u121 Z2941 121),Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1107 85),Z2011,Z3052⟩,⟨Z359,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2254,Z3323⟩,⟨(R (R Z587 u44 44) u140 140),Z1542,Z2416,Z3824⟩,⟨Z815,Z1773,Z2812,(R (R Z4056 u27 27) u91 91)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1157 85),Z2043,Z3158⟩,⟨(R u65 Z443 65),Z1439,(R u37 Z2287 37),Z3496⟩,⟨Z617,(R (R Z1600 u79 79) u91 91),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3917⟩,⟨(R u114 Z924 114),(R Z1817 u97 97),(R Z2855 u117 117),Z4104⟩⟩,⟨⟨Z156,Z1195,(R u57 Z2076 57),Z3258⟩,⟨Z478,(R u85 Z1488 85),(R u110 Z2370 110),Z3601⟩,⟨(R u15 Z729 15),Z1642,(R u116 (R u114 Z2675 114) 116),Z3946⟩,⟨Z989,(R u101 Z1895 101),(R u57 Z2928 57),Z4130⟩⟩,⟨⟨Z185,Z1226,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3303⟩,⟨Z510,Z1518,Z2388,Z3668⟩,⟨(R u15 Z783 15),Z1727,Z2767,Z4032⟩,⟨(R u85 Z1062 85),(R u37 Z1960 37),(R u121 Z2945 121),(R u85 Z1062 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1078 21),(R u37 Z1972 37),(R u121 (R u114 Z2977 114) 121)⟩,⟨Z285,(R u57 Z1245 57),Z2203,Z3309⟩,⟨(R u15 Z519 15),Z1525,Z2394,Z3703⟩,⟨Z788,(R u114 Z1752 114),(R u114 Z2790 114),Z4039⟩⟩,⟨⟨(R u65 Z67 65),Z1129,Z2022,(R u57 Z3111 57)⟩,⟨(R Z376 u136 136),Z1336,Z2260,Z3375⟩,⟨Z592,Z1553,Z2435,Z3872⟩,⟨Z820,Z1785,Z2824,(R (R Z4064 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1169 85),Z2050,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z462,(R u21 Z1449 21),(R u101 Z2317 101),Z3517⟩,⟨(R (R Z670 u69 69) u79 79),(R (R Z1627 u28 28) u160 160),(R u114 Z2592 114),Z3928⟩,⟨(R u114 Z929 114),Z1831,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4113⟩⟩,⟨⟨Z161,Z1202,(R u121 Z2100 121),Z3263⟩,⟨Z488,Z1504,(R u110 Z2375 110),Z3613⟩,⟨(R u15 Z736 15),Z1650,(R u116 Z2683 116),Z3954⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1911 37),(R u121 Z2933 121),Z4139⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1083 21),(R u101 Z1986 101),(R u121 Z2982 121)⟩,⟨(R Z297 u69 69),Z1288,Z2220,Z3314⟩,⟨Z542,Z1532,(R u15 Z2400 15),Z3774⟩,⟨Z792,(R u114 Z1757 114),Z2794,Z4047⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1133 21),Z2029,(R u57 Z3124 57)⟩,⟨Z401,Z1340,Z2265,Z3445⟩,⟨Z604,Z1562,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3903⟩,⟨Z883,Z1798,Z2837,Z4070⟩⟩,⟨⟨Z146,Z1187,Z2057,Z3211⟩,⟨Z470,(R u21 Z1458 21),(R u110 Z2361 110),Z3524⟩,⟨(R (R Z695 u46 46) u142 142),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2613,Z3936⟩,⟨Z946,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u116 Z2886 116),Z4120⟩⟩,⟨⟨Z175,Z1213,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z3294⟩,⟨Z496,Z1511,(R u110 Z2380 110),Z3641⟩,⟨(R (R u15 Z748 15) u143 143),Z1654,(R u116 (R u114 Z2687 114) 116),Z4017⟩,⟨(R u116 Z1031 116),(R u110 (R u101 Z1936 101) 110),(R u121 Z2938 121),Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1104 85),(R u101 Z1996 101),(R u121 Z3036 121)⟩,⟨Z332,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2251,Z3319⟩,⟨Z565,Z1539,Z2411,Z3820⟩,⟨Z797,Z1770,(R Z2803 u117 117),(R (R Z4053 u27 27) u91 91)⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1144 21),Z2034,(R u121 Z3138 121)⟩,⟨Z406,Z1434,Z2269,Z3491⟩,⟨Z614,(R Z1575 u27 27),(R u110 Z2474 110),Z3909⟩,⟨(R (R Z908 u17 17) u50 50),Z1809,Z2850,Z4077⟩⟩,⟨⟨Z151,Z1191,(R u57 Z2067 57),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z474,(R u85 Z1475 85),(R u110 Z2367 110),Z3547⟩,⟨(R u15 Z725 15),Z1636,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3943⟩,⟨(R (R Z983 u81 81) u91 91),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z2925 57),Z4124⟩⟩,⟨⟨Z181,Z1222,(R u110 Z2150 110),Z3299⟩,⟨Z500,Z1515,Z2385,Z3661⟩,⟨(R u15 Z780 15),Z1658,(R u116 Z2692 116),Z4025⟩,⟨(R u21 Z1050 21),(R u101 Z1941 101),(R u121 Z2942 121),(R u21 Z1050 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1108 85),Z2016,(R u116 Z3095 116)⟩,⟨Z370,Z1319,Z2255,Z3325⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1543,Z2420,Z3825⟩,⟨Z816,Z1774,Z2813,(R (R Z4058 u27 27) u91 91)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1158 85),Z2044,(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u65 Z447 65),(R Z1441 u91 91),(R u37 Z2296 37),Z3500⟩,⟨(R u15 Z621 15),(R (R Z1605 u79 79) u91 91),(R u121 (R u114 Z2516 114) 121),Z3918⟩,⟨(R u114 Z925 114),Z1818,Z2859,Z4105⟩⟩,⟨⟨Z157,Z1197,(R u57 Z2080 57),Z3259⟩,⟨Z479,Z1496,(R u110 Z2371 110),Z3602⟩,⟨(R u15 Z730 15),Z1645,(R u116 (R u114 Z2676 114) 116),Z3949⟩,⟨Z990,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4131⟩⟩,⟨⟨Z187,Z1228,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3304⟩,⟨Z512,Z1519,(R u15 Z2389 15),Z3670⟩,⟨(R u15 Z784 15),(R (R Z1735 u33 33) u50 50),Z2768,Z4033⟩,⟨(R u85 Z1066 85),(R u37 Z1961 37),(R u121 Z2973 121),(R u85 Z1066 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u21 Z1080 21),(R u37 Z1974 37),(R u121 Z2979 121)⟩,⟨Z287,(R (R Z1256 u17 17) u27 27),Z2217,Z3310⟩,⟨Z521,Z1527,(R u15 Z2395 15),Z3756⟩,⟨Z789,Z1753,(R u114 Z2791 114),Z4041⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1130 21),Z2023,(R u57 Z3112 57)⟩,⟨(R Z377 u136 136),Z1337,Z2261,Z3385⟩,⟨Z594,(R u15 Z1556 15),Z2444,Z3895⟩,⟨Z821,(R Z1788 u33 33),(R Z2829 u53 53),Z4067⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1170 85),Z2052,(R u110 Z3200 110)⟩,⟨Z463,(R u21 Z1452 21),(R u110 Z2356 110),Z3519⟩,⟨Z671,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2594,Z3929⟩,⟨(R Z930 u81 81),(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R Z2882 u52 52) u184 184),Z4114⟩⟩,⟨⟨Z163,Z1203,(R u121 Z2102 121),Z3291⟩,⟨Z489,Z1506,(R u110 Z2377 110),Z3632⟩,⟨(R u15 Z741 15),Z1651,(R u116 (R u114 Z2684 114) 116),Z3957⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1912 37),(R u121 Z2934 121),Z4140⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1085 21),(R u101 Z1987 101),(R u121 Z3026 121)⟩,⟨(R Z298 u69 69),Z1294,Z2221,Z3316⟩,⟨Z547,Z1533,(R u15 Z2401 15),Z3810⟩,⟨Z793,(R u114 Z1758 114),Z2795,Z4048⟩⟩,⟨⟨Z87,(R u21 Z1140 21),Z2030,(R Z3129 u53 53)⟩,⟨Z403,Z1431,Z2266,Z3471⟩,⟨Z609,(R u15 Z1563 15),(R (R (R Z2459 u46 46) u64 64) u176 176),Z3906⟩,⟨Z894,Z1799,Z2840,Z4072⟩⟩,⟨⟨Z147,Z1188,Z2060,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z471,(R u21 Z1462 21),(R u110 Z2362 110),Z3525⟩,⟨Z714,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3937⟩,⟨(R (R Z957 u17 17) u27 27),Z1866,Z2909,Z4121⟩⟩,⟨⟨Z176,Z1216,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z3296⟩,⟨Z497,Z1512,(R u110 Z2381 110),Z3644⟩,⟨Z777,Z1655,(R u116 (R u114 Z2688 114) 116),(R (R Z4018 u27 27) u91 91)⟩,⟨Z1036,(R u101 Z1938 101),(R u121 Z2939 121),Z4163⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1105 85),(R u101 Z1997 101),(R u121 Z3037 121)⟩,⟨Z336,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2252,Z3321⟩,⟨Z567,Z1540,Z2413,Z3821⟩,⟨Z803,Z1771,Z2806,(R (R Z4054 u27 27) u91 91)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1154 u151 151),Z2035,(R u121 Z3143 121)⟩,⟨(R u1 Z408 1),Z1436,Z2270,Z3493⟩,⟨Z615,Z1583,(R u110 Z2475 110),Z3914⟩,⟨Z920,Z1811,Z2852,Z4078⟩⟩,⟨⟨Z152,Z1193,(R u57 Z2070 57),Z3247⟩,⟨Z475,(R u85 Z1482 85),(R u110 Z2368 110),Z3560⟩,⟨(R u15 Z727 15),Z1638,Z2646,Z3944⟩,⟨(R (R Z986 u81 81) u91 91),(R u101 Z1889 101),(R u57 Z2926 57),Z4126⟩⟩,⟨⟨Z182,Z1223,Z2167,Z3300⟩,⟨Z501,Z1516,(R u15 Z2386 15),Z3663⟩,⟨(R u15 Z781 15),Z1712,(R u116 Z2698 116),Z4027⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1958,(R u121 Z2943 121),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1110 85),Z2017,Z3101⟩,⟨Z372,Z1331,Z2256,Z3327⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1544,Z2425,Z3854⟩,⟨Z817,Z1775,Z2814,(R (R Z4061 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1159 85),Z2045,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z455,(R Z1442 u91 91),(R (R Z2299 u46 46) u173 173),Z3501⟩,⟨(R Z643 u5 5),Z1606,(R u114 Z2574 114),Z3923⟩,⟨Z926,Z1819,Z2862,Z4107⟩⟩,⟨⟨Z158,Z1199,(R Z2086 u33 33),Z3260⟩,⟨Z480,Z1500,(R u110 Z2372 110),Z3603⟩,⟨(R u15 Z731 15),Z1646,(R u116 (R u114 Z2677 114) 116),Z3950⟩,⟨Z992,Z1905,(R u121 Z2930 121),Z4132⟩⟩,⟨⟨Z190,Z1230,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3305⟩,⟨(R u15 Z513 15),Z1520,Z2390,Z3689⟩,⟨(R u15 Z785 15),(R (R Z1737 u33 33) u50 50),Z2769,(R (R Z4034 u27 27) u91 91)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1969 37),(R u121 (R u114 Z2974 114) 121),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
