import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2613987 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 104465887019158) (lf 3318163) (lf 9518817198302440767492)) (node (lf 46731190542357) (lf 1630403) (lf 3277149) (lf 46731190542357)) (node (lf 53328528744465) (lf 53332555816989) (lf 10469531676) (lf 53328528744465)) (node (lf 7315365933) (lf 62129856897103) (lf 139650191573046) (lf 7315365933))) (node (node (lf 11074183301) (lf 68723839311901) (lf 3522841) (lf 11074183301)) (node (lf 30238247673863) (lf 1712325) (lf 3309935) (lf 30238247673863)) (node (lf 99517145063557) (lf 69825498701855) (lf 126454441230366) (lf 99517145063557)) (node (lf 16040583343) (lf 13577312605488510992464) (lf 1597536) (lf 16040583343))) (node (node (lf 22541666230281) (lf 35738356244511) (lf 3506485) (lf 22541666230281)) (node (lf 1261025489527685128) (lf 6376005711) (lf 9663873040) (lf 1261025489527685128)) (node (lf 100616656707719) (lf 15839297700) (lf 17046683683) (lf 100616656707719)) (node (lf 106114751766697) (lf 17114816699) (lf 15435874390) (lf 106114751766697))) (node (node (lf 7674566190327676371080) (lf 140200551866527) (lf 3293511) (lf 7674566190327676371080)) (node (lf 8191075032088930599054) (lf 14027432081) (lf 12885426200) (lf 8191075032088930599054)) (node (lf 792726454291169416) (lf 909419) (lf 12080472116) (lf 792726454291169416)) (node (lf 1387141674136010772) (lf 17114718399) (lf 16912449643) (lf 1387141674136010772)))) (node (node (node (lf 1597575) (lf 4228358203) (lf 3449251) (lf 1597575)) (node (lf 83417800140907063963435012) (lf 1459208065340948484) (lf 3440993) (lf 83417800140907063963435012)) (node (lf 106113677910173) (lf 68725987057741) (lf 10469859356) (lf 106113677910173)) (node (lf 12684992677) (lf 69826438291503) (lf 12885606464) (lf 12684992677))) (node (node (lf 10134560903) (lf 139100906021045) (lf 3408169) (lf 10134560903)) (node (lf 47832447049751) (lf 1695949) (lf 3539313) (lf 47832447049751)) (node (lf 11611185285) (lf 69825364418591) (lf 11274616867) (lf 11611185285)) (node (lf 35737416622097) (lf 16175177905) (lf 16913031292) (lf 35737416622097))) (node (node (lf 11342585993) (lf 69823350956087) (lf 3473719) (lf 11342585993)) (node (lf 120407060603027) (lf 14966972615) (lf 100065222246416) (lf 120407060603027)) (node (lf 127005875298439) (lf 61029808136231) (lf 11274993704) (lf 127005875298439)) (node (lf 132503030833297) (lf 1711436585126035516) (lf 16912449622) (lf 132503030833297))) (node (node (lf 1204243) (lf 9371810785588751548590) (lf 3260747) (lf 1204243)) (node (lf 8191210140077751713934) (lf 1531274456545656852) (lf 704536) (lf 8191210140077751713934)) (node (lf 96768365985928) (lf 2056427) (lf 139650057355316) (lf 96768365985928)) (node (lf 99517749035156) (lf 2089153) (lf 138554572243056) (lf 99517749035156)))) (node (node (node (lf 2483101701) (lf 16845889723) (lf 3383707) (lf 2483101701)) (node (lf 85771907383428) (lf 56630687948871) (lf 3539297) (lf 85771907383428)) (node (lf 105563922071696) (lf 139103053652125) (lf 10603487262) (lf 105563922071696)) (node (lf 1433647) (lf 140203773452495) (lf 131954281152576) (lf 1433647))) (node (node (lf 11208417415) (lf 139101174472885) (lf 3522857) (lf 11208417415)) (node (lf 86871553228934) (lf 1925339) (lf 3391869) (lf 86871553228934)) (node (lf 30239321546759) (lf 1585320401457348688) (lf 1597475) (lf 30239321546759)) (node (lf 62126769446957) (lf 1859763) (lf 786516) (lf 62126769446957))) (node (node (lf 95118293082253) (lf 69823216705591) (lf 3375425) (lf 95118293082253)) (node (lf 85837127663781805736230924) (lf 8781650092566125265038) (lf 9664462864) (lf 85837127663781805736230924)) (node (lf 1384489) (lf 131407143297191) (lf 100067638165556) (lf 1384489)) (node (lf 8855301943827497320592) (lf 2089087) (lf 16107044960) (lf 8855301943827497320592))) (node (node (lf 14161191059) (lf 1441187619047702560) (lf 3244369) (lf 14161191059)) (node (lf 35736342749209) (lf 1540282755446259734) (lf 16107044888) (lf 35736342749209)) (node (lf 1433773) (lf 13429788191944845393964) (lf 12214501430) (lf 1433773)) (node (lf 34638307581975) (lf 139654890127552) (lf 34638307581975) (lf 34638307581975)))) (node (node (node (lf 11074084997) (lf 68723839311931) (lf 3408153) (lf 11074084997)) (node (lf 47830433718291) (lf 15503777927) (lf 3309933) (lf 47830433718291)) (node (lf 29140078370853) (lf 53332690001999) (lf 105563719991326) (lf 29140078370853)) (node (lf 16040468655) (lf 9372026984762365821102) (lf 1597524) (lf 16040468655))) (node (node (lf 13745036271623) (lf 139100905906333) (lf 3309867) (lf 13745036271623)) (node (lf 18143619768329) (lf 15906480325) (lf 3408255) (lf 18143619768329)) (node (lf 88859811120685952352403462) (lf 1892579) (lf 15435874339) (lf 88859811120685952352403462)) (node (lf 106114751783081) (lf 696373) (lf 16107044948) (lf 106114751783081))) (node (node (lf 113809185431687) (lf 106115691372719) (lf 3522881) (lf 113809185431687)) (node (lf 8117414155484147122316) (lf 62128917192721) (lf 286744) (lf 8117414155484147122316)) (node (lf 10920940892388331929636) (lf 130857387475110) (lf 12080283700) (lf 10920940892388331929636)) (node (lf 12550856883) (lf 1720444884026638398) (lf 131956831289446) (lf 12550856883))) (node (node (lf 15944596496403) (lf 12953575601) (lf 3424599) (lf 15944596496403)) (node (lf 53328528777241) (lf 9224371956933029675162) (lf 92369446043676) (lf 53328528777241)) (node (lf 128655344124076) (lf 139104127393965) (lf 12214689846) (lf 128655344124076)) (node (lf 170427993604118) (lf 3227907) (lf 170427993604118) (lf 170427993604118))))) (node (node (node (node (lf 1106053) (lf 100617260679318) (lf 3326211) (lf 1106053)) (node (lf 29138736029701) (lf 1728707) (lf 3318163) (lf 29138736029701)) (node (lf 53330676293657) (lf 53332555767885) (lf 10469670940) (lf 53330676293657)) (node (lf 11879686309) (lf 62129856897071) (lf 12885450816) (lf 11879686309))) (node (node (lf 13221666949) (lf 95509714816837451367415836) (lf 3522845) (lf 13221666949)) (node (lf 47830433718279) (lf 1613961) (lf 3375473) (lf 47830433718279)) (node (lf 12148088997) (lf 69825364451415) (lf 131951999451166) (lf 12148088997)) (node (lf 16040452239) (lf 13577312605488510992432) (lf 1925315) (lf 16040452239))) (node (node (lf 9731907719) (lf 69823350956091) (lf 3522869) (lf 9731907719)) (node (lf 1261025489527668744) (lf 7449747535) (lf 85771570872336) (lf 1261025489527668744)) (node (lf 127005875314855) (lf 1892455) (lf 98967321215016) (lf 127005875314855)) (node (lf 97318390276241) (lf 16846119099) (lf 876630) (lf 97318390276241))) (node (node (lf 7674638247921714299016) (lf 105015642808479) (lf 3342663) (lf 7674638247921714299016)) (node (lf 8191210140627843104918) (lf 16174948497) (lf 548888) (lf 8191210140627843104918)) (node (lf 96768366002340) (lf 1941739) (lf 15772057652) (lf 96768366002340)) (node (lf 103915996995733) (lf 1148555359906676926) (lf 16913358972) (lf 103915996995733)))) (node (node (node (lf 1597587) (lf 12819341499) (lf 3482023) (lf 1597587)) (node (lf 83418980840616371454885892) (lf 1679557) (lf 3473761) (lf 83418980840616371454885892)) (node (lf 106113677910161) (lf 68725987057693) (lf 131951865233436) (lf 106113677910161)) (node (lf 15906218149) (lf 110620845065368920025317422) (lf 12885688384) (lf 15906218149))) (node (node (lf 11208302727) (lf 139100906021021) (lf 3424553) (lf 11208302727)) (node (lf 47832446984199) (lf 1679555) (lf 3252619) (lf 47832446984199)) (node (lf 12148056197) (lf 140202699612319) (lf 12080021539) (lf 12148056197)) (node (lf 62126769446959) (lf 2056419) (lf 17046683715) (lf 62126769446959))) (node (node (lf 15944059559941) (lf 35738356146207) (lf 3506487) (lf 15944059559941)) (node (lf 120409073901723) (lf 16040714439) (lf 13087408144) (lf 120409073901723)) (node (lf 819750800968704134) (lf 1612349146718330918) (lf 11275075624) (lf 819750800968704134)) (node (lf 132504104607913) (lf 16980599021) (lf 17046683734) (lf 132504104607913))) (node (node (lf 1543675923) (lf 9371810785588751483038) (lf 3293515) (lf 1543675923)) (node (lf 1318945) (lf 188022797295686) (lf 786456) (lf 1318945)) (node (lf 385069) (lf 1941613) (lf 105565330604086) (lf 385069)) (node (lf 846776247694688404) (lf 2072817) (lf 139654083887216) (lf 846776247694688404)))) (node (node (node (lf 4630585349) (lf 9224227824150620029082) (lf 3178773) (lf 4630585349)) (node (lf 1237015) (lf 56630687883271) (lf 3424615) (lf 1237015)) (node (lf 303139) (lf 1826911) (lf 92369580261406) (lf 303139)) (node (lf 4228243495) (lf 131407143362735) (lf 138551351017536) (lf 4228243495))) (node (node (lf 13355901063) (lf 103915996946589) (lf 3195179) (lf 13355901063)) (node (lf 100065692762246) (lf 1053962173398220994) (lf 3416479) (lf 100065692762246)) (node (lf 56628540153895) (lf 1585320401457348640) (lf 688163) (lf 56628540153895)) (node (lf 35737416572945) (lf 137454121795762) (lf 15435874388) (lf 35737416572945))) (node (node (lf 112710479126669) (lf 69823216705567) (lf 3408193) (lf 112710479126669)) (node (lf 88521223348365) (lf 1712209) (lf 138548129792016) (lf 88521223348365)) (node (lf 26940786663433) (lf 130857387704518) (lf 105565196386356) (lf 26940786663433)) (node (lf 12282405043) (lf 210015244632158) (lf 16912449632) (lf 12282405043))) (node (node (lf 10403111059) (lf 11806208975238779502624) (lf 3375445) (lf 10403111059)) (node (lf 53328528793625) (lf 14967070931) (lf 16912449560) (lf 53328528793625)) (node (lf 1532077) (lf 16980484301) (lf 12214517814) (lf 1532077)) (node (lf 1396149973036613654) (lf 3162371) (lf 1396149973036613654) (lf 1396149973036613654)))) (node (node (node (lf 13221568645) (lf 35738221977645) (lf 3424537) (lf 13221568645)) (node (lf 17044108140551) (lf 1035941177349128326) (lf 3342701) (lf 17044108140551)) (node (lf 29139809902597) (lf 69825498701911) (lf 10603888670) (lf 29139809902597)) (node (lf 12819226791) (lf 1974385) (lf 704579) (lf 12819226791))) (node (node (lf 22541666164743) (lf 9298023808194401632412) (lf 3326251) (lf 22541666164743)) (node (lf 18143619751945) (lf 13758931085) (lf 3441023) (lf 18143619751945)) (node (lf 100617059377319) (lf 15839543492) (lf 1925155) (lf 100617059377319)) (node (lf 97318524493969) (lf 16980599003) (lf 16912449620) (lf 97318524493969))) (node (node (lf 96217938927759) (lf 106115691372703) (lf 3547567) (lf 96217938927759)) (node (lf 8117414157133615890572) (lf 12396644407632502292496) (lf 11274616856) (lf 8117414157133615890572)) (node (lf 10920940892388331929608) (lf 62129454243881) (lf 12080300084) (lf 10920940892388331929608)) (node (lf 12282388627) (lf 1720444884026638398) (lf 138553901154406) (lf 12282388627))) (node (node (lf 29138736029715) (lf 869299194305052832) (lf 3473751) (lf 29138736029715)) (node (lf 35736342732817) (lf 1810525) (lf 98966515908636) (lf 35736342732817)) (node (lf 1417261) (lf 9298240007368015970476) (lf 15772074038) (lf 1417261)) (node (lf 1396149973036613654) (lf 3252619) (lf 1396149973036613654) (lf 1396149973036613654))))) (node (node (node (node (lf 1597573) (lf 104465886920854) (lf 3350935) (lf 1597573)) (node (lf 46730922074117) (lf 1859779) (lf 3375457) (lf 46730922074117)) (node (lf 53330676293649) (lf 68725987057749) (lf 10469687324) (lf 53330676293649)) (node (lf 12685025453) (lf 69826572574799) (lf 13087801408) (lf 12685025453))) (node (node (lf 4764803079) (lf 106115557187765) (lf 3309863) (lf 4764803079)) (node (lf 47832447000599) (lf 114362498449544) (lf 3457393) (lf 47832447000599)) (node (lf 11342749829) (lf 52232909938719) (lf 138549069316126) (lf 11342749829)) (node (lf 1450033) (lf 13577312605488242360368) (lf 16107724912) (lf 1450033))) (node (node (lf 11342520455) (lf 35738356211759) (lf 3359031) (lf 11342520455)) (node (lf 102815008792731) (lf 6375989319) (lf 86871082516496) (lf 102815008792731)) (node (lf 127005875364007) (lf 61029942616135) (lf 100066832859176) (lf 127005875364007)) (node (lf 132503030833321) (lf 9372081034554964132026) (lf 1925206) (lf 132503030833321))) (node (node (lf 7674638256168252850312) (lf 140200551833775) (lf 3162443) (lf 7674638256168252850312)) (node (lf 8191210140627843104910) (lf 14698569875) (lf 1597464) (lf 8191210140627843104910)) (node (lf 92919873962120) (lf 1958123) (lf 131953475846196) (lf 92919873962120)) (node (lf 103366241173668) (lf 2089213) (lf 17046683755) (lf 103366241173668)))) (node (node (node (lf 106662426886276) (lf 16845873339) (lf 3514795) (lf 106662426886276)) (node (lf 99516339626131) (lf 1613957) (lf 3490145) (lf 99516339626131)) (node (lf 106113677893777) (lf 105181121517887267174711324) (lf 138548935098396) (lf 106113677893777)) (node (lf 15906349229) (lf 110621361574202983892762670) (lf 126456722931776) (lf 15906349229))) (node (node (lf 13355786375) (lf 106115557138605) (lf 3457321) (lf 13355786375)) (node (lf 100615985488019) (lf 1695939) (lf 3449251) (lf 100615985488019)) (node (lf 810742502202318980) (lf 139652943790286) (lf 12214255651) (lf 810742502202318980)) (node (lf 35737416605737) (lf 2056403) (lf 17047249022) (lf 35737416605737))) (node (node (lf 42333143965709) (lf 69823350956079) (lf 3522871) (lf 42333143965709)) (node (lf 1286173) (lf 16040845519) (lf 9664364560) (lf 1286173)) (node (lf 1035923583082487942) (lf 1612345848116068390) (lf 138549740404776) (lf 1035923583082487942)) (node (lf 132503030800529) (lf 16980484285) (lf 15435874400) (lf 132503030800529))) (node (node (lf 10134659219) (lf 1581121) (lf 3342667) (lf 10134659219)) (node (lf 35736342749213) (lf 188022797295638) (lf 15435874328) (lf 35736342749213)) (node (lf 876591) (lf 68727060930637) (lf 12214362166) (lf 876591)) (node (lf 103366241058964) (lf 2072769) (lf 139654889193596) (lf 103366241058964)))) (node (node (node (lf 2483200005) (lf 1548349) (lf 3277077) (lf 2483200005)) (node (lf 17044108140563) (lf 12027736546106338197510) (lf 3457383) (lf 17044108140563)) (node (lf 319523) (lf 53332690034775) (lf 98966650126366) (lf 319523)) (node (lf 11879702695) (lf 140203773255855) (lf 139650862661696) (lf 11879702695))) (node (node (lf 13356032135) (lf 139100905971885) (lf 3244331) (lf 13356032135)) (node (lf 18143619768341) (lf 6241787981) (lf 3359103) (lf 18143619768341)) (node (lf 30239724199943) (lf 1585320401457250336) (lf 704547) (lf 30239724199943)) (node (lf 62126769446953) (lf 1024085) (lf 876628) (lf 62126769446953))) (node (node (lf 918828891648401540) (lf 69823216672799) (lf 3440961) (lf 918828891648401540)) (node (lf 8117414157133615939732) (lf 62128917192783) (lf 10469212184) (lf 8117414157133615939732)) (node (lf 57727112241161) (lf 130857387704486) (lf 12080144436) (lf 57727112241161)) (node (lf 12550840499) (lf 210015244632126) (lf 17046683744) (lf 12550840499))) (node (node (lf 14161207443) (lf 1441187619047604256) (lf 3391829) (lf 14161207443)) (node (lf 53330676293663) (lf 14967070875) (lf 17046683672) (lf 53330676293663)) (node (lf 1532079) (lf 16980484269) (lf 12214599734) (lf 1532079)) (node (lf 170428463505446) (lf 3187075) (lf 170428463505446) (lf 170428463505446)))) (node (node (node (lf 11074117765) (lf 35738221977629) (lf 3473689) (lf 11074117765)) (node (lf 30238650343447) (lf 1630405) (lf 3211631) (lf 30238650343447)) (node (lf 99517413531813) (lf 53332690001951) (lf 10603905054) (lf 99517413531813)) (node (lf 11745419407) (lf 62129856913489) (lf 1597526) (lf 11745419407))) (node (node (lf 13745036271621) (lf 1564735) (lf 3391797) (lf 13745036271621)) (node (lf 1261025489527685140) (lf 8707854109071898083468) (lf 3506559) (lf 1261025489527685140)) (node (lf 96218610196615) (lf 15839543460) (lf 16107044899) (lf 96218610196615)) (node (lf 132503030849705) (lf 16980598971) (lf 17046683732) (lf 132503030849705))) (node (node (lf 113810124972175) (lf 105015911309471) (lf 3178821) (lf 113810124972175)) (node (lf 1302559) (lf 12396716465226540220432) (lf 12080021528) (lf 1302559)) (node (lf 10920940892388331913224) (lf 197919140266024) (lf 12080382004) (lf 10920940892388331913224)) (node (lf 1482805) (lf 17114816703) (lf 139653412798566) (lf 1482805))) (node (node (lf 46730922074131) (lf 581699) (lf 3490135) (lf 46730922074131)) (node (lf 53330676293661) (lf 53332555817045) (lf 100066027552796) (lf 53330676293661)) (node (lf 7315267629) (lf 1957999) (lf 131953610063926) (lf 7315267629)) (node (lf 105015642742935) (lf 3260675) (lf 105015642742935) (lf 105015642742935))))) (node (node (node (node (lf 1204359) (lf 855784546461073558) (lf 3416479) (lf 1204359)) (node (lf 46732801155093) (lf 1613893) (lf 3408225) (lf 46732801155093)) (node (lf 88521357631633) (lf 53332555767837) (lf 10469769244) (lf 88521357631633)) (node (lf 15906250925) (lf 69826572574767) (lf 12885590080) (lf 15906250925))) (node (node (lf 4765048839) (lf 103916399665309) (lf 3375401) (lf 4765048839)) (node (lf 47832446984211) (lf 12175328519692063703106) (lf 3482023) (lf 47832446984211)) (node (lf 12148121765) (lf 69825364418639) (lf 139648580960286) (lf 12148121765)) (node (lf 35737416622121) (lf 13577312604388730732592) (lf 16912449603) (lf 35737416622121))) (node (node (lf 11342520453) (lf 35738356211743) (lf 3424567) (lf 11342520453)) (node (lf 120407194837147) (lf 7449731143) (lf 98965710602256) (lf 120407194837147)) (node (lf 127005338427527) (lf 57731273252903) (lf 11274977320) (lf 127005338427527)) (node (lf 106114751766673) (lf 2072701) (lf 16107044950) (lf 106114751766673))) (node (node (lf 7674638256168252833928) (lf 140200551833759) (lf 3244363) (lf 7674638256168252833928)) (node (lf 8191210140627843072142) (lf 119860928987282) (lf 688152) (lf 8191210140627843072142)) (node (lf 96768366002312) (lf 1925347) (lf 138550545711156) (lf 96768366002312)) (node (lf 103366241173652) (lf 2089201) (lf 17047576702) (lf 103366241173652)))) (node (node (node (lf 1409359877) (lf 12819325083) (lf 3547567) (lf 1409359877)) (node (lf 99516339626117) (lf 1630279) (lf 3514795) (lf 99516339626117)) (node (lf 105563922088080) (lf 139103053766813) (lf 139648446742556) (lf 105563922088080)) (node (lf 8707709976289488437388) (lf 140203907735783) (lf 15772155968) (lf 8707709976289488437388))) (node (node (lf 11208351879) (lf 106115557138589) (lf 3506473) (lf 11208351879)) (node (lf 100615985488007) (lf 1794243) (lf 3187075) (lf 100615985488007)) (node (lf 1368103) (lf 53332690051153) (lf 12885426211) (lf 1368103)) (node (lf 35737416605713) (lf 2056371) (lf 704596) (lf 35737416605713))) (node (node (lf 86321394720901) (lf 69823350956063) (lf 3277117) (lf 86321394720901)) (node (lf 51131384569877) (lf 16040714383) (lf 9664380944) (lf 51131384569877)) (node (lf 1035927981531652230) (lf 127008828350631) (lf 139649252048936) (lf 1035927981531652230)) (node (lf 8855301943827497320616) (lf 1139548160517701820) (lf 1925216) (lf 8855301943827497320616))) (node (node (lf 10403094675) (lf 1441187619047702576) (lf 3178833) (lf 10403094675)) (node (lf 53328528793629) (lf 188022327394326) (lf 1925144) (lf 53328528793629)) (node (lf 10994736881380318609442) (lf 68727060930605) (lf 13087719478) (lf 10994736881380318609442)) (node (lf 1499191) (lf 1974465) (lf 1499191) (lf 1499191)))) (node (node (node (lf 10000343173) (lf 35738222026805) (lf 3375385) (lf 10000343173)) (node (lf 30238247673875) (lf 15503843527) (lf 3228009) (lf 30238247673875)) (node (lf 1351717) (lf 69825498701915) (lf 100066161770526) (lf 1351717)) (node (lf 12819243183) (lf 8855513644349823500462) (lf 688195) (lf 12819243183))) (node (node (lf 1122313) (lf 139100905971869) (lf 3260715) (lf 1122313)) (node (lf 13745439023113) (lf 15906513101) (lf 3383707) (lf 13745439023113)) (node (lf 56628540137479) (lf 1585320401323032608) (lf 786467) (lf 56628540137479)) (node (lf 62126769446929) (lf 1024053) (lf 1925204) (lf 62126769446929))) (node (node (lf 87420906365063) (lf 106115691405495) (lf 3506497) (lf 87420906365063)) (node (lf 8117414157133615939724) (lf 62128917192781) (lf 10603446296) (lf 8117414157133615939724)) (node (lf 10920688686960707141640) (lf 127008761233574) (lf 13087703092) (lf 10920688686960707141640)) (node (lf 12148170899) (lf 210015244501054) (lf 15772467302) (lf 12148170899))) (node (node (lf 1220629) (lf 1441187618913386528) (lf 3359063) (lf 1220629)) (node (lf 35736342732825) (lf 14698569883) (lf 10469269532) (lf 35736342732825)) (node (lf 1925295) (lf 15906480301) (lf 126456051843126) (lf 1925295)) (node (lf 170428463505430) (lf 3219847) (lf 170428463505430) (lf 170428463505430)))) (node (node (node (lf 13221601413) (lf 68723839311917) (lf 3490073) (lf 13221601413)) (node (lf 47830836387863) (lf 1630345) (lf 3285391) (lf 47830836387863)) (node (lf 11611218085) (lf 69825498701903) (lf 10603986974) (lf 11611218085)) (node (lf 16040452263) (lf 62129856716849) (lf 786499) (lf 16040452263))) (node (node (lf 22541666164741) (lf 35738356244535) (lf 3473717) (lf 22541666164741)) (node (lf 1261021641035644936) (lf 5436465223) (lf 3539327) (lf 1261021641035644936)) (node (lf 127005338443943) (lf 15168209060) (lf 16912449571) (lf 127005338443943)) (node (lf 106114751783057) (lf 17114816731) (lf 786518) (lf 106114751783057))) (node (node (lf 6493974569610265067656) (lf 140200551866551) (lf 3227975) (lf 6493974569610265067656)) (node (lf 7010483411371519295630) (lf 14027448465) (lf 12214255640) (lf 7010483411371519295630)) (node (lf 97318121824421) (lf 893035) (lf 126455917625396) (lf 97318121824421)) (node (lf 33538661720085) (lf 17114718431) (lf 16108052592) (lf 33538661720085))) (node (node (lf 29139004497941) (lf 1614019) (lf 3539287) (lf 29139004497941)) (node (lf 35736342700049) (lf 68725987057755) (lf 105563585773596) (lf 35736342700049)) (node (lf 4094009381) (lf 69826572574823) (lf 138550679928886) (lf 4094009381)) (node (lf 104465887019174) (lf 3293443) (lf 104465887019174) (lf 104465887019174))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17be148831905d5 0xccc16b8315054d 0x12b424445f1866e 0x74c10045f38836) (w 0x23c09081ec8beb 0x15615d80548bef 0x11da15dc31d05e1 0x12541a645f9896e)) (q (w 0x11121a6c47b0816 0xec41aa440b896e 0x125605280bc88f7 0x105a2fdc37f07a9) (w 0x17fe17685fd8bf2 0x11e420484bb07ad 0x180e05481f68c03 0xbb2302c4b70969))) (q (q (w 0x2a419486078c02 0xaee04f82ba8c13 0x114a305c3ed0b15 0xf942c9460d8966) (w 0xfb42ca460f87d2 0x1212308c60f0bda 0x185625a8613896e 0x11d230bc2670401)) (q (w 0x184c23b46198966 0x186e0a183568c27 0x115c30ec48f0919 0x12f2310c3350c3f) (w 0x9241eb4623881a 0x189e25b84508c4b 0x7d4314c40b08a1 0x7040bc462b84ea)))) (q (q (q (w 0x18b625b84a28383 0xa9c21c848308d5 0x75c0f3462f82de 0x5bc202843a8c63) (w 0x18ce0e981e68877 0x3231ac4b30879 0x8dc0f3463783b6 0x18ee09d82048c73)) (q (w 0x12d212fc25f02f1 0xc3c159463d8c4e 0x190621c816e8c7f 0xbe2316c62d0969) (w 0x17ea064c2e50192 0x11dc17642e58c7a 0x190e24282f98822 0x9c231cc1d30c71))) (q (q (w 0x8419f46458c52 0x6d431546478046 0xfac2e585c70492 0x13c02f462b87ca) (w 0x7ce31481f28c93 0x16f2314c24903e9 0x7d2325c58707d2 0x12c2322c2490c8a)) (q (w 0x12cc21444b18c1a 0xae41bd4429887a 0xb2417a832c887b 0x135a06fc0e701be) (w 0x45c0ac42f581ea 0x103423e82ea8967 0x92418d81f50896 0x193625684788c1b))))) (q (q (q (q (w 0x11dc175464f8976 0x12b422346518822 0x194e1eb81f50976 0xdea32ac4ab07f1) (w 0x195e19d833f0316 0xdec0c3818b02d1 0x196e11a81788cb3 0x196a32ec4ad0855)) (q (w 0x196e0f382298452 0xa9c000865508cd 0xecc1ee82008cab 0x11140fc465f83b6) (w 0x74c0f446618822 0x199618d82ea8cc7 0x139c333c3b509e5 0x8ac11c81788cd3))) (q (q (w 0x18fe188863e8457 0x341bc80230579 0x31403782b302f2 0x8ac06d80d7018e) (w 0xeec06443798c7e 0x14c02782b3001a 0xcf231fc63f06f2 0x41c31f466b8246)) (q (w 0x19be30a83d68cdb 0x19c61278321066a 0x39c070820f04d1 0x100e202840284d3) (w 0xcfc0c383a90879 0x1016091833d02d2 0x79c12e818902f1 0x10f60e985f503d2)))) (q (q (q (w 0xeca339c08d0019 0xe2c1ea467583b2 0xc7c22384090976 0x199a0fac65303ea) (w 0x123c23e438b87da 0xfd422e8288888f 0x117615384650513 0x37c07280730165)) (q (w 0x18fc0ce819b028a 0x3d426084d509ae 0xb4c16c80eb01fa 0xd414083310666) (w 0x13a427a831b09de 0x2ce046863080e7 0x1832198c5f7001a 0x23431c4631851e))) (q (q (w 0x80405684d68c7f 0x76c1eb823d049e 0xbac23c84090976 0x19de26f83e509ea) (w 0xacc06c82f70765 0xcec1b9801d0796 0x7640bc40d9867e 0xcec1ba80d905ef)) (q (w 0x13bc11582810c8e 0xf2e047863881b3 0x19dc006829d01b1 0x135431884df028a) (w 0x121403982fb060e 0xc6c17584770822 0x138433483e509ea 0x4bc14084f10716)))))) (q (q (q (q (q (w 0x13a414b834f006a 0x199a039c28f09ce 0x1ce273807307d6 0x12ec0e9862509bd) (w 0xbcc1dd84090766 0xc4c175832d08f2 0xf9427084e909ea 0xed426e84f307da)) (q (w 0x1cc164828f0772 0xeca039c4e7069e 0x36619682f30776 0xb26199861f04e1) (w 0xaec179c6130665 0xedc2ac432d81e6 0x103422581f88717 0x1896178847988fa))) (q (q (w 0x5e2318c1b504e9 0x29431243c18782 0x15aa323c31b0c4b 0x103c21046258c4a) (w 0x19a604980c08843 0x233bc2d90669 0xd021fcc3fb07f2 0xbdc100415f82be)) (q (w 0x74c0f243fb828a 0x76410883b28cf3 0x19ee0a2817907f6 0x1132218c40f0861) (w 0x103c221444d881e 0x19f609386788887 0xa9a21ac43502dd 0x8940bc446788ce)))) (q (q (q (w 0x8cc11381788cff 0x129625384a4844f 0xcdc1d386818916 0xf941f385e88d07) (w 0x17b41f585ea8d0b 0xef433a46858d0a 0x1a261dc85688d0f 0x11641d3840f0951)) (q (w 0x1a2e01081e6881f 0x19ea0c4c18903cd 0xee42a9468d824e 0x1a4622a82748d1f) (w 0x1062349c3750679 0xfcc00046958c32 0x31c07443f587ea 0x1a661dc85668d2f))) (q (q (w 0x11e6052847905dd 0x1a6e097828f0afe 0x19e40f380210ce5 0x1a32339c1d3044e) (w 0x84006807100da 0x74c1a7867903ce 0x1a3614080350bc6 0x8342fa80750765)) (q (w 0x49c00681790416 0xa74346833f0256 0xd4140814503a6 0x1cc34d85e3069e) (w 0x129c216468d8b92 0xfca253c41d085b 0xbba144c0010512 0xfce05284950bfa))))) (q (q (q (q (w 0x17f623e862307a5 0xcca311c68d0d31 0x3e4199468d860e 0x1c4036865e8d37) (w 0x19e40f38021001a 0x8f42fa465f83a6 0xcb234fc0930d3b 0xda41e0432d863a)) (q (w 0x19ce0a286728783 0x188a350c0a10181 0x4bc3124623876a 0xf1c308831b00e6) (w 0xa3c31183ed0b12 0x13fc339868e8c4b 0xd414083070d1f 0x3e434746a38b1e))) (q (q (w 0x121431286a30666 0xc6c33284770822 0xa042c486110b1e 0x1cc1e38035051e) (w 0xaca312c62307da 0x35c170868f818e 0xde6115810706f2 0x1154351c4ad0835)) (q (w 0x362353c0bd0d4b 0xde4336804f0c6e 0xa5c28a84fb098e 0xbec18382d305b2) (w 0x9d41998335049e 0x150c2288485036a 0x11dc0a181450822 0x183418d86650aa2)))) (q (q (q (w 0x156c2b485630aca 0xd4097828f0502 0x3206cc103069e 0x2f231bc63f0796) (w 0x17d40f3809300ee 0x9d413b823d042a 0x11dc208841708a2 0x143c28581b50cca)) (q (w 0x50c0e9863709f2 0x40c01a828f0502 0x13f4306850e8cdb 0x37c01b86688d53) (w 0xb64264810700ca 0x105c242833505a6 0x15f428b84770822 0xa3c18d860d0cca))) (q (q (w 0x11e42c046698206 0x7ea334c28f0cd2 0x93c31846ab848e 0x1aac2c0857d0a8a) (w 0x104420684510896 0xaec04f847708fa 0x66c0ca86690206 0x8dc198814b033a)) (q (w 0xa3c140866d0d52 0xee406c8035025e 0x188c1f283eb0c4a 0xbcc332447d80e6) (w 0x1a7c13a42f38636 0x18c620b8451017a 0x9740bc82350cf9 0x11dc17780930bea))))))) (q (q (q (q (q (q (w 0x153c0da86310822 0x16042938143028a 0xfcc17986850bce 0x11f41838081065a) (w 0x36408183c7051e 0xf941f586250772 0xcfa23ec0730c46 0xcdc1ea839d0966)) (q (w 0x1024206842b091a 0xa7413a845508ae 0x17d42a4823d036a 0x40c1a7812f0286) (w 0x172c31283b901b2 0xfac23e85c707ca 0x10ae03983070c46 0x4bc21586290ae5))) (q (q (w 0x11f41f285cb0c4a 0x10ae25a84450c46 0xcfc09580ad0019 0xc8428e81f90ae6) (w 0x12241748333050e 0x106c203840908ea 0x10ac04980bd0832 0xd40978281088a)) (q (w 0xee406c8103069e 0x11f41f285cb0c4a 0x204183862307d6 0xb5c22e440780e6) (w 0xcdc009831f062e 0x121406182e90666 0x101c208841708e6 0x189408183070102)))) (q (q (q (w 0x172c2e1859b00e6 0xfac23e85c707ca 0x18ac2a440138c46 0x19cc11b85730662) (w 0x11f42e280130a0a 0x189408183b901b2 0x4bc14083e507d6 0x4e0398623006a)) (q (w 0x199206cc62708ed 0x1026208840788ee 0xa3c20dc60d0b5d 0x161c1f285bd025e) (w 0xcca215c01307da 0x12143188277019e 0xc6c203841108a2 0x151c28181b50b5e))) (q (q (w 0x10ac2b881430c6e 0x16f401a828f0502 0x40c1f585b907ca 0x1cc00983ed0b0e) (w 0x4b400e8378819f 0x146c28184cd06ea 0xb6417d833b067e 0xcd4199824f043a)) (q (w 0x1144242827504ee 0x151c0da85590b6e 0xa742d7831b0812 0xa040a18145052e) (w 0x16f41a78035051e 0x40c1f585b907ca 0x4c1f68587019e 0x106c2b8401d80e6))))) (q (q (q (q (w 0xa3c2c385bd003a 0xf941f68013025e 0x33e1cf8334803b 0x4b60a581d30cb5) (w 0xbba14ec4850665 0x1a94060437988ee 0x185c04982ee8813 0x1144208847703a6)) (q (w 0xde2215c22104ee 0x10ac2b8845d814a 0x1234199831b0b7a 0x114422b8411081a) (w 0x146c110810304ee 0x16f2196c30b065a 0x6d42dc83e705e6 0x16bc1858103065a))) (q (q (w 0x4c2dd8073051e 0x11742d7432d803a 0x1cc14784510822 0xb042f8440d8026) (w 0x104424283370666 0x16bc160c0a506f2 0x5bc21c840108d6 0x9c40d881ab047e)) (q (w 0xf9c2dc840d04ee 0x50c2b886450b7a 0xc2c110832d0a8e 0x165c299812f051e) (w 0x7400985bb0b6a 0xcc2196c0730206 0x5ba09fc13f044e 0x10e413b821f0432)))) (q (q (q (w 0x11ac208840108a2 0x16bc05282c106f2 0x165c299828f036a 0x7d2160c1030b6a) (w 0x5bc21983f7093a 0x924322821f0432 0xb042dc83e70b7a 0x16d4299812f0686)) (q (w 0x40c00e80130b76 0x14c34741f580e6 0x133408380db01aa 0x106c2de40d58a36) (w 0x15c4097828f07ce 0x16dc19685030ce6 0x36e0098281006a 0x1dc123821501a9))) (q (q (w 0x2f413a82770082 0x104420b84510182 0xa5c2d780a506f2 0xbec06d85b9036a) (w 0x151c0a5819103ea 0x140c3398571027e 0xa3c1408103065a 0x4c2db8073006a)) (q (w 0x16bc147864681ab 0x15c406a864b025e 0x36e0398013028a 0x64607c830b0539) (w 0x19cc20385030822 0x1cc01a828f0502 0x354325831b0b6e 0x1ce009801d0b76)))))) (q (q (q (q (q (w 0x101206ac0130b5d 0x354039814b053e 0xd3c01a85b701b6 0x16ec1c5801d0026) (w 0x30a009c013003a 0x41c264401d8106 0xbc4309833480e7 0x5cc1ee83c481ab)) (q (w 0xeb41b4867b0402 0x187c19b40db875e 0x111425b842683eb 0x95612a8608853b) (w 0x19fa160c3b90b5d 0x4ac0f4432d845a 0xde603a82e68663 0x17b20f9c1f304e9))) (q (q (w 0x3dc1f9438b876a 0x4c2ea43ad8102 0xf8c1df80da875f 0xebc1f28351069e) (w 0xcec1bb83fa81b7 0x147c19582b30516 0xd3c14085bf013e 0x36c14b84eb0b9e)) (q (w 0x36e0498013075e 0x99c28f809f0b7d 0x4c1d784eb01b6 0xcae353827681b7) (w 0xebc1f283b70ba5 0x2042d843518026 0x141c10a80f70656 0xd442ae86730cbe)))) (q (q (q (w 0x173c1a780350502 0x162c1f385d1036a 0x4c1d784eb07d2 0x11e42df40db81b6) (w 0x36c2ba84eb051e 0x9da06dc013025e 0x141a1a7c22101ee 0x157409f85b1075a)) (q (w 0xd4140828f06a2 0x15d41f4858b0b9e 0x4c06d854b0286 0x16fc00984eb075e) (w 0x93c1eb40db8026 0xde41d9413f8652 0xda415883670b46 0xdde1bf83d286a3))) (q (q (w 0x73a1bcc4ad0975 0x73e0cb826b02e6 0xeb60b8817304d5 0x19e21d7c33906ad) (w 0x80a1e2c1d30d16 0xe62019c033006a 0xce41aa40358596 0x12b425d83da8597)) (q (w 0x124a1edc34b0926 0x314109437986f2 0xfde32782ec87bb 0x100600b801903d9) (w 0x16ca203c37d06a5 0xd5a206c5b906fe 0xec40f2402d805a 0x106e1d881e88823))))) (q (q (q (q (w 0x9aa201c4030001 0x99412f44278416 0x9960ba823a84bf 0x80a215c19f03fd) (w 0x10ce0e985f50336 0x9cc21cc63d07b1 0x10cc213444586fe 0x6240f444278bea)) (q (w 0xca412784448313 0x11761bf83a2888b 0x7fa22cc45b08b1 0xfdc09f4473847a) (w 0x10f4213413f8652 0x109e0e981e70866 0x24202ec05d05a1 0xb4600380038006))) (q (q (w 0x124a23ac03103fd 0xa3c2034477895a 0x11e619483d6880f 0xa6a00fc01f00a9) (w 0xd941cb40558502 0xa0e14182e68537 0xdea173c3650731 0xd9401a437b86c6)) (q (w 0xdc61af8370806b 0xa5209cc1150271 0xd841c6429584fa 0xe5e1b18658871b) (w 0x21ccc4330879 0xff400043ff87fe 0x5be21b816e8003 0xa9a1fec465054d)))) (q (q (q (w 0x11ac153443788d2 0xa9e23682a6887b 0x108a20fc48f083d 0x12bc1fe442388b6) (w 0x116e255845e87fb 0x222fc4ab092d 0x127c0b74001893e 0x10de24f843682df)) (q (w 0xffa230c48308c1 0x120c21e43ff8906 0xab6156800c887b 0x3213fc27f0019) (w 0xa0400644658a62 0xa16142800c8503 0x32155c2ab0019 0x166400642af855e))) (q (q (w 0x11ae2c2800c88d3 0x32236c5a90019 0x1694006447d8b5a 0x12262ce800c8907) (w 0x32246c56f0019 0x1684006448f89ca 0x125e2ab800c8927 0xaca006c4cb0019)) (q (w 0x14159400b8016 0x2600482b2800b 0x19c2159c3fb0409 0x11340fb43fb81ea) (w 0x75c0f4449d897e 0x97c100449f8246 0x15941bf855e8957 0x74c09081e8895b)))))))) (q (q (q (q (q (q (q (w 0x12ce01081e4895f 0x5e225ac69505d1 0xfe20dfc1c7037e 0xb5c15341c7812e) (w 0x23423444b785aa 0x13960ea83dc8997 0x7c606081f102b5 0xe8a298c1b504ed)) (q (w 0x5622abc35f06c2 0x7c2089c1150226 0xdc20f8c4310842 0xcca24cc43d0932) (w 0x25c0fb456f8c2a 0x96e12d8200812f 0x161617e83170665 0x25603e80950179))) (q (q (w 0x5be111816f089d 0xcda000c0010829 0x94c1eb422385ae 0xec04d80c084a7) (w 0x28605081c68137 0x42608681090989 0x11ba0e3c60507ad 0x8a216ec2dd07fa)) (q (w 0x22a1fec365033e 0x21406140018002 0x8bc286408b807e 0x8c431944158462) (w 0x1f403c830c889f 0x119c21b83f90902 0x11be1b083d280f3 0xc7c19a82c307a5)))) (q (q (q (w 0x8641208270898b 0x166601d86a08483 0x167606184a702b9 0x16860d381ad0c81) (w 0x2c00280090911 0xeac1f145a38b8a 0x16a622c82708b4b 0x16b6351845504e1)) (q (w 0x9d22f8c6a50185 0x102c0fb44398872 0x15be2b783d68c13 0xfe22f8c5f104e9) (w 0x25604d80950116 0x26e18f83170879 0xc5e18f831708cd 0x10f60ad84a70181))) (q (q (w 0x1142253c22f03d9 0x924304460d8c12 0xd4c0cf814a8c13 0x1a8c348414b86ae) (w 0x182422882748c47 0x4cc0f946258492 0x12ce25981e68c4f 0xf4a172c2e504e9)) (q (w 0x10e230ac3330c2a 0x7fa315c321049e 0x27435546318276 0xd4c06d8354813b) (w 0x3f434640db87a2 0xb6015802c8c6f 0xf62321c6430665 0x1916127832106fe))))) (q (q (q (q (w 0x191e1d28681066d 0x19a327c41b067d 0x4c1aa465980a2 0xce419d401386a6) (w 0x16c0ca805e8677 0x17e0d0842a80b7 0x17d21a9c149075d 0xd2a215c1d308ea)) (q (w 0xc40a6437986f2 0x196e19c801288eb 0x9ea32fc08f0661 0x19f2085c10b037e) (w 0xc5432141bf8466 0x294177423385fe 0x19b619c83b28cd3 0x2f2338c3b50b4d))) (q (q (w 0x3e418384b5896a 0x40c05e46738102 0xc6c12486008cf7 0xf942c185ab0c03) (w 0x160e13e866907da 0x18da2d5c37d0cb5 0x3bc32146378636 0xf62077c0a9063a)) (q (w 0x12f413a8335073e 0x17e42238459090a 0xe7e332831b08fe 0x19c2306c60d04e1) (w 0x166c27185970b06 0x19da2b6c59f0ada 0x3c413845838202 0x167e19c833e8b37)))) (q (q (q (w 0xe92338c24903ed 0x8f4071467f836a 0x1a2e12483d481c7 0x1a360da837f0871) (w 0x198a347c1430405 0x11c0b246918246 0x1400584688d2b 0x139234fc5b70012)) (q (w 0x7540f2426184c2 0x6e40e044e58246 0x1a8611b84fe8383 0x172352c3390c35) (w 0x40c17a405d85be 0x24005848e85bf 0x7da17ac4ef000a 0x1aa620586a7814a))) (q (q (w 0x86010801702c1 0x1aae0d182cf0535 0xbb2356c31b05d9 0x2a4357c44b088e) (w 0xed429946038c06 0x79c03684648d63 0x7fc09d8229078a 0x74c29d85f50856)) (q (w 0x8601084ae8d67 0x127a35ac02902cd 0x8435a846500da 0xd6c16585388043) (w 0x9d422a865d0226 0x14f40da84d901e2 0x1444010852907d6 0x98c0cd81970a5e)))))) (q (q (q (q (q (w 0x74c12c843300be 0xdfc29c4021847a 0x3c401983530c56 0x18fc26c84650a6e) (w 0x150412e8511078a 0x95c29781b504be 0x48c294812702f2 0x14ec010822903ca)) (q (w 0x66e1f5853d03a6 0x14e433680710121 0x115432e811306b6 0x13dc07681b504ea) (w 0x844288852f0336 0x5e4294825d04ae 0xfac09381230a7a 0x8a41e281e703ca))) (q (q (w 0x74c29d823d0042 0x3dc0da832a8043 0x85411884f70a5e 0x1b423283c50796) (w 0x14a4049842b00ee 0x13641f5853d0d66 0x1442076c0210bea 0x3dc0568535088a)) (q (w 0x13dc23281b50a72 0xcc410a852f028a 0x79c227812d0c72 0x7fc215853b01da) (w 0x14f4359852903a6 0x842fa84d907d6 0x841f285408043 0x3b62d680bc8043)))) (q (q (q (w 0x84089c6b10a7d 0x66e12c86308043 0x6ce02081b30be1 0x18e03280d300c5) (w 0x196090801702c9 0xb2a069c09f027d 0x30a090c05f028a 0x49c349413f8082)) (q (w 0x17ec1bf83788597 0x1ab405284d886f3 0x112c22385370a6a 0x8429681150c52) (w 0xfb429783e50a82 0x89427240218226 0x841dc852a8227 0x45618182228043))) (q (q (w 0x1ab2010c0210a65 0x89605282238c02 0x12621eec1d907b9 0x3d4315444586be) (w 0x6ce07f81b281eb 0x119617e8303054d 0x2f2144c0210511 0x26417644998bfe)) (q (w 0x264148865489b3 0x13de01082ed05d6 0x222288c0a703f1 0x22601083f50826) (w 0x29e05280a70156 0xe841d2817d0889 0xc8e19183d282fb 0xc9604f832505d9))))) (q (q (q (q (w 0xcca1d0c4630529 0x100a1fac335056a 0x841fc44038042 0xffe01083fe87f3) (w 0x10ea209c0210c81 0x8421a443b8042 0x1116010862e886b 0x5ba231c0210b41)) (q (w 0x8404a416f8042 0x1e60108078812b 0x282000c0210001 0x93c2cd40218042) (w 0x16ec1f585b88143 0x10de21b84808a53 0x6be16e81af0889 0x1262240c5a9097d))) (q (q (w 0x14b6040852b814a 0x2c00280090925 0x100c153452f8b9e 0x10040eb848e8a67) (w 0x4a41a0440183ca 0x3c404f84988253 0xc6418a84668a6b 0x80409d82f68a6f)) (q (w 0x97c1f142f7840a 0x119c22d82948a73 0x14f61da85b68a77 0x111205fc421017d) (w 0x11d4100453f86de 0x294330447583fe 0xe8620183a08a83 0x18922b1c3b90ac5)))) (q (q (q (w 0xbc22cdc103014a 0x19aa178c31b0c02 0x7921b1c36706c6 0xd4410145a183ae) (w 0x87c222435183a6 0xa4c05582ee8b53 0x17c608182748b5b 0x9da1c1c3830889)) (q (w 0x14f42f141df83be 0xf6229ec3ed088b 0xc6c0528249093a 0x1c1b1814c893b) (w 0x74c1a883b30506 0x4c158817706d2 0x158c1b383650b9e 0xdfc24e857b0b6e))) (q (q (w 0xd9c1b280130bae 0xf942f383eb0bbe 0x173c29e858f09de 0x194a003c4450b8a) (w 0x127418d82f10692 0x9ba0bbc0a50492 0x2f2137c5fb0c7a 0xbfc25b40218042)) (q (w 0x100a141c333066a 0xcd2158c0990146 0x18141bb42f1896e 0xd8e185869a86a3) (w 0xd9612682430825 0x56a1b3c2d508c9 0x9614a8025004e 0xac4201829305dd))))))) (q (q (q (q (q (q (w 0xbac16383d2804f 0xb1e11886a0852b 0x5e20a4c14906ad 0x1c100825704b2) (w 0x3c00a815c86d3 0x46410d81e0802b 0x82610483d6888b 0x5e212fc00704bd)) (q (w 0x1c1594179800e 0xe6600383988567 0x8aa1ebc0070809 0x1c113422b800e) (w 0x10160038656844f 0x4b2196c0070659 0x1c114412d800e 0x109e00384268453))) (q (q (w 0x12255c0070955 0x1c0044005800e 0x2e003800a8013 0x702085c0070215) (w 0x1c17b41c1800e 0x1e003853885ef 0x11b2277c0af0409 0x48c327400b8016)) (q (w 0x14004800a8a73 0x85c10d8412800b 0x13ac043855c8013 0x13c404385648017) (w 0x158e09186788a7b 0x7340b3457b846e 0x163e091859e839b 0x7160de81c502f1)))) (q (q (q (w 0x976131825d02f1 0x19da08ec11d0cf1 0xadc152459f820a 0x234047848e856f) (w 0xa40b045b789aa 0x95e12b81788b8b 0x1dc04086390a1d 0x1a3c1d8861a8b9f)) (q (w 0xac415f82a68baf 0x21419a858507ea 0x177e13e831b016a 0x15ac2c9863909fd) (w 0x13be0a084ee8bc7 0x5a20e2c1c502cd 0x44e09181130382 0x124a0e0c25904ad))) (q (q (w 0x100a12bc0ad015e 0x7122f3c07d010a 0x175c347829f03b2 0x1a041d241c58286) (w 0x143431b85d2853f 0x141c04084ea8bff 0x189605183fe8c03 0x11ec10281a10069)) (q (w 0x175e0a185d70d1e 0x187417685df05d5 0xda421345df888e 0xcb21b4c1d30312) (w 0x89c08e419b8336 0x2c208ec26304ba 0x7fc08e81970b8a 0x4760e982270276))))) (q (q (q (q (w 0x5a2001c06d0005 0x18ea2e2c3410546 0x8b6116832d0382 0x19da0cdc1d30335) (w 0xfc2309c2ed0c26 0x1aac07243a98752 0x111c25e83768c53 0x6840e280348c57)) (q (w 0xec4102847b0c36 0x4742b141c58406 0x1a44046811d8246 0x10cc11385628c37) (w 0x8a41d4461b8c36 0x8c09d816902be 0x1b40488065008e 0xf4434881230ac6))) (q (q (w 0xc6c0e343a984da 0x8a42ff85d3090a 0x17d4219823d0ac6 0x71e1da861b0752) (w 0x4ec1d4c2290b25 0x47404880650336 0x17fe348856300da 0x10cc2b1822d0751)) (q (w 0x71e1da81c70bfe 0xaa417080550549 0x8a40c281d106f6 0x4ec0a1816902be) (w 0x24403280470046 0x1a1408e839b0006 0x1a44091856300da 0x6140c685c48007)))) (q (q (q (w 0x82c11482270476 0x17d421981230ac6 0x66c2b140038006 0xed40e3800300cb) (w 0xf4c2d5855e823b 0x47c349415f86ee 0x81412e83b10337 0x27c09785150406)) (q (w 0x157c25684dd0696 0xbb414780930d4a 0x12ec326847705d6 0x15742b4831b02be) (w 0x159c1f5856507ca 0x73208ec3b5023a 0xf0413041c78092 0xd3433441cd82f2))) (q (q (w 0x6f409e8166845b 0x6f62108494827b 0x1394208869302f1 0x5940b481950452) (w 0x3dc12480ec84c3 0xa9c2d6840285d7 0x48c130434b8bde 0xd362f382a684c3)) (q (w 0x15fa05fc0bf08fd 0x188c24a43a9876a 0xd2e2fc834a8783 0xc6416a829101a9) (w 0x23c046846c88ef 0x16b6079864289cb 0x106c2e2c2a307ad 0x163a2f7c1230a72)))))) (q (q (q (q (q (w 0x14fa2e2c3390b8a 0xed42e9453f86da 0x8f42d283d68bff 0xd2423681fb008a) (w 0x5f4046808f06fa 0xc4c183832f0a1a 0xd2602484d282fb 0xa1c16982d9054a)) (q (w 0x176c0be84b5066e 0xf9c2f485c5022a 0xa3c20584a50922 0x10842f68319062a) (w 0x14ac1f98417083a 0x29433d8223076a 0x199c2ff81030752 0x5f62f780770ada))) (q (q (w 0x17dc059804508d9 0x164c20a850d0226 0xd2225ac305060e 0x164c32181130202) (w 0xd2605283b50636 0xe2c1f483b50b25 0x17fc25a83a90692 0x5f608e817d0cce)) (q (w 0x13ac18d83070591 0x16dc270824901f6 0x130424f82150462 0x137c27a848f0802) (w 0xbac2c540fb8246 0x23410a82310a0e 0x75c24f81e500ee 0x15d42ea8493014a)))) (q (q (q (w 0x127c13f42c98246 0x23427e42eb8a72 0x2342874349891a 0xd24052822308fa) (w 0x13402582888693 0x108c30c80d105d2 0x190c24884870146 0x1604264831b0c6e)) (q (w 0x12e18381030ada 0x3b4293831301c5 0x29407786430446 0x1b40f282150096) (w 0x44403481d700de 0xd2406683070122 0x12e03b826d0206 0xb1c27f80b308d5))) (q (q (w 0x1682026c30707da 0x15ac24680698462 0x130c059800c80df 0x3607c8101058e) (w 0xc6c2ca806908f9 0x1bc052800d0c86 0xb24175804b009a 0x114023804901f6)) (q (w 0x48c0be826107ca 0xc742d6400d823a 0x341da85668097 0x1a625e815e809b) (w 0x154a037c00d09b9 0x3462a880a50446 0x342071c5e7096d 0x1bc1f2856907da))))) (q (q (q (q (w 0x474006804d0aba 0x4941468340801b 0x1be12e82f6809b 0x1a3c10283e108f5) (w 0xcc14040ed8286 0x4460ca814e81df 0x11b208ec12f03f1 0x14d20afc0ad015e)) (q (w 0x91c301417d863a 0xb6419b4281863a 0xa4429942898202 0x6dc13a42c78526) (w 0x6ec0bc42e9820a 0x6a421c42f78386 0x100619485348717 0xb640db829f0b3d))) (q (q (w 0xb3416782688847 0x37c1d742698726 0xb9c0cf81a10346 0xfb427040df84d2) (w 0x27c0798498833f 0x17cc080813e8343 0xbb2080c1010cee 0xc740d040bf817e)) (q (w 0xf4c2d5858c827f 0xbb422384bd06ee 0x4741d741a18636 0x974114867c823b) (w 0x1e20d1c5f50866 0x4542c2803b05aa 0x2140608643066a 0x17e4242847f0842)))) (q (q (q (w 0x682134c31b05da 0x1dc04085e3014a 0x184430583eb0b22 0x6842c842d5878e) (w 0x184430583ed07d6 0x68c2b541a1878e 0x14640d08093014a 0x154c0cf82d5027e)) (q (w 0x4fe30583ed0772 0x67e146812b067d 0x13720d0c03106ad 0x12fc1bb42d58772) (w 0x9e432c81c08727 0x29418d860684f3 0xf761ee817888d7 0xf3a23dc0f70a0d))) (q (q (w 0xaca243c3bb061e 0x9741ee42b384ba 0x13b21e7c3cf06ea 0xf761be837f0cb6) (w 0x2fe051803b017d 0xbc2249c0df0cb5 0x196c2bb44b58876 0x14aa261c37d06fe)) (q (w 0xac41b344c98206 0x2f40458333066a 0x115422b86a30c3a 0x138601d80c086cf) (w 0x55c0ae835b0271 0x934212836502fe 0x2dc13a827707fe 0x9a422b842f0146))))))))) (q (q (q (q (q (q (q (q (w 0x177c2cd807d010a 0x4fc0da83c70206 0x5ec15941398636 0x15841e3830702de) (w 0x16ac30a417b8aba 0x15a42ae831b02f6 0x17e427b417b87ca 0xe8c2ce84a3007e)) (q (w 0x5fe0b7818102fe 0xd6c183830305fa 0x5ec256855f0c2a 0x9d413b8243049a) (w 0x12641b385150126 0x3440818401017e 0x15542b0826d078e 0xc6c2b2813f036a))) (q (q (w 0x13741f285690aba 0x34409c84dc81a3 0x15742b285550ac2 0xee42a183e50ad2) (w 0x110c22240d187d6 0x11bc316855682f7 0x10960d580088303 0xaf21c0c3810705)) (q (w 0xa2c18882e100a6 0x188413b42bd86e6 0x101c21c4311820a 0x2221b9c31b073e) (w 0x9f41d0408989c6 0x73611381cc8707 0x14fa1cfc27d0a75 0x9f416343a186be)))) (q (q (q (w 0xd861b08380858f 0x12a1c0c2370165 0x8ac1e7404b813e 0xfac1f285ea8457) (w 0xce0198352879f 0xf2c1c083e508fa 0x1c4343440783a6 0x196c02f809102f2)) (q (w 0xce409383e50baa 0x74c0f384b30cf2 0x4841144407880e 0x48606881d3080e) (w 0x105c147840b0239 0x40c052849507e6 0x4fc2c085d509ea 0x17c208ec12107ca))) (q (q (w 0x9742154121847a 0xf2c0df838108fa 0x9740368200880f 0xf140f381270122) (w 0x10ca048c1d30cf2 0x854114832b0126 0x149c2038091085f 0x6d427a810302fa)) (q (w 0x153c1f585d50bd6 0x101e06883e5027e 0x56c08a803f0695 0x102c21684910a22) (w 0xc5420b841d0842 0x175426481030cf6 0xd6c05281330bca 0x13d409f83cf036a))))) (q (q (q (q (w 0x15b42ee854f0b02 0x47608e840707ca 0xef433a80710559 0x4b41fe8179078a) (w 0xd41738353075e 0xce432d82cb00be 0xd61f581d307a2 0x147c0cf82570565)) (q (w 0x4fc20083390596 0x47401a84eb006a 0x1a34291403581a2 0xfac093825d0a42) (w 0x17d411e82290cf2 0x5f424c80930866 0x4b609f831b0206 0x16412e81cf00c5))) (q (q (w 0x16dc17a842b0086 0x18e40df82bd090e 0x13541b582d3046e 0x130431b83a30cfe) (w 0xd4421184850946 0x13c41ad81b507ba 0x4fc18d83d104da 0x16609684ed07d6)) (q (w 0x6fc12b825d0be9 0x3dc21740638796 0x6d403185070122 0x10041f585d10a3e) (w 0x1642758059027e 0xd608e80d1006a 0x15f4249810100e5 0x185418384fd07d6)))) (q (q (q (w 0x145c049865b06fa 0xc6c081817d0932 0x4fc136857509be 0x9340bf405987a2) (w 0x9dc18182fd0486 0xdfc1b386150872 0xfac2be835b036a 0x40c05f83c7019a)) (q (w 0x15e409f831b0ada 0xfac2be406383ba 0x13f418386150986 0x1642bb810300c6) (w 0x15d426f813f0636 0x52c01880de80b3 0xce414b805d075e 0xebc01880e080c7))) (q (q (w 0x324157829900ae 0x14bc1dd830f018e 0xc615e810700c6 0xc428380f70781) (w 0x181c0da84d10626 0x67c1f585d10366 0xf44136851f0672 0x29411184010492)) (q (w 0x1742018c13f00b2 0x113425f85fb07d6 0x9242e6813303f6 0xc409f80a50446) (w 0x6d41b9403180b2 0xfac06f84f101d6 0x2a426b83390cb6 0x9b427582230126)))))) (q (q (q (q (q (w 0x18e09f824907a2 0xdfc1ad831b07b5 0x13b409984f109d6 0x164124806307d6) (w 0x47401a8031027e 0x24c0d1403181a2 0x152c18d81030932 0x294111854a806b)) (q (w 0x100428980350a8a 0x34401884db027e 0x130c30a4031823a 0xf943444035860e) (w 0xef40cd817880b3 0x11ca031c22b0756 0xe740bc83d903b2 0x59c19a81c30376))) (q (q (w 0x111c0248485097a 0x184c17684c70bf2 0xf440a185d70126 0x1ce2b2800d0636) (w 0x2b424b81250d29 0x98c09d806f09de 0xfda031c06302e2 0x24618d8645013e)) (q (w 0xc1c28a806309f5 0x12b430a82fb0122 0xfac2b280730abe 0x15742a8831b0206) (w 0xc416a813f0772 0xee42ae406380b2 0xb5409f80a50446 0x160202cc05900c6)))) (q (q (q (w 0xf9413683c70006 0x15ec2854003827e 0x175c0498643060e 0x18e1f283eb0afa) (w 0xc1c30a834505e5 0x1764006857b0a16 0xc6c0ee80630afa 0xe74006406387d6)) (q (w 0x121425e833507b2 0x8f417685f9088e 0x50c2eb81ff0126 0x1ce18d81dd03a6) (w 0x17dc246804504c1 0x13f2048c2370702 0xf940398091006a 0xd0201ac3eb0636))) (q (q (w 0x48c1e680738546 0xbaa048c56304c2 0x98402280470692 0x15dc1bf8615060e) (w 0xf9403180350122 0xd609f81030636 0xc01a80910ae9 0xc04884de8007)) (q (w 0x7e2001c03100b2 0x5441ae4035868e 0x45429b845f006a 0x10842058491079e) (w 0x19ec1f9852b082e 0x7bc2b680a50206 0x7742f2800d0006 0x4fc02c83e50baa))))) (q (q (q (q (w 0x361f284f50062 0x98402280470591 0x4fc11181ef07ca 0x11c07d4035814a) (w 0xf941308049008a 0xc0f7800d006a 0xe0a001c03100b2 0x84a006c38506fe)) (q (w 0x9a427c40318196 0x20428585010a12 0x1dc31c83c70b9e 0xc6c1838642806b) (w 0x18e401a84f509aa 0x40c26a403580ee 0x180401a805981fa 0xda41f586390126))) (q (q (w 0x34409f800300ee 0x143c0538222806b 0x204042856d09fa 0x151409c857c80c7) (w 0x2462b685810af2 0x29e14c8147075d 0xd6c0fc829d02b1 0x11f405385dd0266)) (q (w 0x45c093812b02f2 0x2cc0f381ed03aa 0x88c2a785eb036a 0x18c11b8091014a) (w 0x4fc1f581dd00ee 0x13b41ad801480c7 0x12fc24980890862 0x10e41ec80eb01fa)))) (q (q (q (w 0x6d40ee826d07ba 0x24c124831b09e2 0x135c11180ab00d6 0x136c26f84f504aa) (w 0x5609f83eb00c6 0x55c09881330705 0x114433482750176 0x112c205842d088e)) (q (w 0x7b408b81f70892 0x6d41248607064e 0x21403e80a5046e 0x18042a585d50ba2) (w 0xfac00a84eb0aea 0x1dc09f80d1006a 0x8240b740158006 0x17c413881a7035a))) (q (q (w 0xf9400a40358206 0xb640fa82e8802b 0xe4406d4063820a 0xe1c21c406b8672) (w 0x9d406c82ec8113 0x27c0788329049e 0x17c435484508123 0xc6c2ef8068814f)) (q (w 0xf941f585690a7a 0x1a600180870ac2 0x7fc0b381d905ed 0x2c03482d48153) (w 0x11413f400b8006 0x14e424f8261051a 0x54005800300ee 0x2e1d882008007))))))) (q (q (q (q (q (q (w 0xdf4103823d07b1 0x24c1ab83590762 0x181433282ed051e 0x104a00ac31b0bf2) (w 0x1262034c3650112 0x86c03440898132 0x1942034c425042e 0x17c421c8451001a)) (q (w 0x12fa006c31b0206 0xffc1e9836502f6 0x40c18d80890872 0x2ae01f803b036a) (w 0x124422283230969 0x105c21086350c0a 0x30c121824d0832 0x16f418d80ab0872))) (q (q (w 0x16d42dc81b507ca 0x40c00183eb0b2e 0xc2d8865b06fa 0xc2ac80030a8e) (w 0x161a055c00309ce 0xa7c19a40b387da 0x2ac00180b2817f 0x32613e86648157)) (q (w 0xd94138842504e9 0x2f400a84168197 0xf942de85d70126 0x16c42c383eb0206) (w 0x712068c1430006 0x5e206cc14301da 0x34405540db832e 0x34600185708157)))) (q (q (q (w 0xd92055c3ed0156 0x37e13882770362 0x32c06f816b0011 0x139a06fc3ff0197) (w 0xbe2055c0030156 0x16c2070c31b014a 0xf942de40ed8006 0x105c205867101f7)) (q (w 0x2ac05280ed0cf6 0x2ae00185870006 0x105c07ec5f90d59 0x2ae1f680aa8203) (w 0x2ac08bc00309cd 0x2ec01d80de8157 0x30205dc07b0106 0x105c05d80cb0c4a))) (q (q (w 0x2ee03d808308a2 0x20c05180b501bd 0x28c27040b580f6 0x2a40d281208197) (w 0x167c01b84cd02ce 0x114420b84850182 0x54049831b0206 0x50c06c85290b62)) (q (w 0xc1e385710b0e 0x77c0ae40a987da 0x197408c815681b3 0xffc006845506ca) (w 0x3f405180b7016a 0x40c05d8015025e 0x1ec04181b501da 0x151c2da85970ae2))))) (q (q (q (q (w 0x2cc1f580030b72 0x3605480ab0006 0x29407682230165 0x118a006c003001a) (w 0x5613b82710486 0x3600680030ab1 0x2a622c843101b1 0x36006800301f5)) (q (w 0x15c03040ab822e 0x57421481e0816b 0x36603f84988177 0x37e12681a704e9) (w 0x3b6199823d0cdd 0x7207dc4370619 0x19343324117807e 0xcd426282bf0976))) (q (q (w 0x181414a411d8636 0xc6c08e84850bf2 0xccc18084b6823b 0xdfc1914121866a) (w 0x20c03d8402825b 0x20e024811280f7 0x156a00ec01d07fd 0x1a7a089c5590006)) (q (w 0x2f2098c5a30006 0x8b2007c0c1001e 0x100a09bc1370526 0x102c3518097001e) (w 0x19a04bc45108aa 0xa9a033c2e30392 0x6ac16e413985fe 0x3442b9413f8352)))) (q (q (q (w 0x10ec24d837081a3 0x51e1f385bc8287 0xe5a058c06d0161 0x9441ea401b8036) (w 0x40c0da859c82af 0x6dc07f827682b3 0x11b41da846882b7 0x1f404283fe82cf)) (q (w 0x5be226839282d7 0x9fc142839b0809 0xab415582af0262 0x5ee17082a48263) (w 0x14c205ac0430169 0xcda0bec3c90962 0x6840a5417f8612 0xc61e18030832f))) (q (q (w 0xb6a0cdc2c5073d 0xe8c1d2836d0a6e 0x116c2508471071a 0x54c162802508c2) (w 0x14440c982ef0266 0x29400086a709b2 0x104a012c03f0076 0x159a04dc0df0136)) (q (w 0x5bc0fc41138226 0xae400d41538266 0x6e092833d067e 0x12a0b7c3b50ab1) (w 0x5bc0894193860a 0x68631483e282df 0x56e144861f02b5 0x68e190824f07b1)))))) (q (q (q (q (q (w 0x17c413b824b0b51 0xde20d3c1030482 0x92413a41a98492 0x5c01484688363) (w 0x61406d41b380da 0x6ee0b080db8416 0x52205ac2e10169 0x63433c41498532)) (q (w 0x71619c8127067a 0x17d20e4c20b0c65 0x1c603881c900ea 0x844319806d0be9) (w 0xce403883b3041a 0x884281407183a6 0x7140bc40758b0e 0x80a0a2c071028a))) (q (q (w 0x7160a281d300da 0x49c19e818d03d5 0x72402f81788393 0x1c40a28355038a) (w 0x52202fc1d30672 0xc24440718672 0x17c038814588d2 0x34e069852480e3)) (q (w 0x1c619c819f00e1 0x17c0b381d30065 0xce19c819f00e2 0x14c202fc1310905) (w 0xcb433e40718812 0x12ac21341498382 0x17a0b3c1d30312 0x13a20cfc08d011e)))) (q (q (q (w 0xcea0e0c4e70006 0xb414c828b056e 0x75c098402d8672 0x4ae0f6812b03ce) (w 0x522062c0c501c9 0xd7c0a140e584b2 0x6bc0b6813e8287 0x13cc0438566827f)) (q (w 0x5260b88264810f 0x5b608180a50c85 0x5cc0ba829b000d 0x14e02980b4800f) (w 0x3dc12484810d15 0x19a40cd82ec816b 0x96c2924173814a 0x6be34c85ba8337))) (q (q (w 0x6a61ad81330351 0xe6412e81bf05a1 0x10cc1018525029a 0x13cc049809f0bea) (w 0x21a0e2c03303a6 0x66a043c07702ce 0x11720b3c093013e 0x1940d7419b86b6)) (q (w 0xfc4028806680cb 0x134c083806500de 0xac401f803d0a9a 0xc1c286811d08ca) (w 0x15fc01b85a70bc2 0x27c2928093092a 0x44a033c5ed017a 0x19c1dc856f0d3a))))) (q (q (q (q (w 0x24c24a857f0636 0x13ca033c5ed017a 0x294279406f8cd2 0x32c08a834c823b) (w 0xc5418c81030cf6 0x1084242811d09e6 0xa3c037847f0bf2 0xce42d385e10296)) (q (w 0x174c32d838f0bd2 0x4562bf854d0b26 0x7cc286823d0d2d 0x13cc05281030ce6) (w 0xd5c143812f005e 0xa642028005032e 0x164c0da8115005a 0x17a419c806b0a9a))) (q (q (w 0x15fc2e9865b071e 0x31c296850c822b 0x39c07484f301d6 0x140cb8357005e) (w 0xce4035802d0532 0xbf4071402d8afe 0x40c29580cb01aa 0x108427980a502da)) (q (w 0x52c147806f08fe 0xce42d385e1005a 0x174c32d838f0bd2 0x15fc2a68593022a) (w 0xb62e9865b07c2 0xb4017c0330d31 0x174c32d83df07d2 0xa04017857e805b)))) (q (q (q (w 0xb429285d30c1e 0xc74357809c805b 0xd6c342406b814a 0x15341e8802d0bb6) (w 0x57c050852480df 0x79c1988457042a 0x126403b85df010e 0x40c34c81d3038a)) (q (w 0x17a427983ef0b26 0xc6c2a685e106b6 0x2762e9806f0bda 0x15fc04e802f0bb5) (w 0x2760af825a805f 0x174c050c22509e5 0x3541f7859281ab 0xbc03785ed0bd2))) (q (q (w 0x2942fe82ec81ab 0x196c1be831b09e6 0x176c071c5d30bda 0x1bc01780d506b6) (w 0x8942c9402f8a9a 0xe6c2e9868507de 0xec20182f080df 0x7c4042807d090a)) (q (w 0x14ac23f85f905fa 0x6d4176816d014e 0x38a03ec103014a 0x6f2016c5db005a) (w 0x191c254830300f2 0x8b414881370cfe 0x17842d3807d062a 0x6d4081843d007e)))))))) (q (q (q (q (q (q (q (w 0xbc0168133014a 0x54a03cc54d0ba6 0x5ea042c0a50636 0x31c0d040d58516) (w 0x1440bc40c7877e 0xb3c1ca8061018a 0x41c063800500ba 0xa9414386730a1a)) (q (w 0x10141be85a4800b 0x1416982a100f2 0xdc02084d301aa 0x10f41898525047a) (w 0x40c03e806b03e6 0x17b41f48593036a 0x169c2f085e9010a 0x8b414780a50686))) (q (q (w 0x153401781330ba6 0x16279806f005a 0x1214086858309a5 0xbb418385f90a1a) (w 0x44c0e981670c86 0x142bf80eb0772 0x183c2f6831b0b26 0x9e2016c5d30bd2)) (q (w 0x18cc0cf842b0086 0xc1c169850d082a 0x17e42428643066a 0x272021c5d305da) (w 0x3cc20a8525078a 0x160c269804301f2 0x59c17685f9090a 0x17a418d811303a6)))) (q (q (q (w 0x164c01683b90ba6 0x183c2f680050afe 0xb62c983ef09e6 0x108404380670185) (w 0xccc32184910126 0x40c13680050afe 0x10e2e9802d09e6 0x142bf81c50225)) (q (w 0x90c0b5846280bb 0x85401a80cb04ee 0x79c22b84bd0842 0xbb403b85df08fe) (w 0x10c183805d0932 0x1a1418d84f30206 0x178408981d307ce 0x15fc2a685d30b4e))) (q (q (w 0xee41cd802d000a 0x134c0838648806b 0xf1401b80410476 0x6540ce812f087a) (w 0x24c0af817102ea 0x185c081847503fe 0x153429284f304ce 0x44c0e985ed04da)) (q (w 0xcc08940378afe 0xfc2021c0050afe 0xd4016826d07a2 0x119c210809480bb) (w 0x11dc17e830308fe 0xc7404f804b05da 0x40c02185db006e 0xbc2d385e109e6))))) (q (q (q (q (w 0x17a40da85d3000a 0x174016854d006a 0x6c23640058772 0x185c277800b03b6) (w 0x24c04f852504ce 0x160c04184d28037 0x29417685f9090a 0xc6c1f785e909e6)) (q (w 0xfa403285ed0afe 0x141dc81130ba6 0xee42e28112805b 0xaa41cb402f800a) (w 0x57c189804d000e 0x6c00585250c86 0xb44183814f0096 0x8ec279850d00b2))) (q (q (w 0x104411380db030a 0xfc41eb83ab0836 0x6542e9802d0b26 0xbc091816902ca) (w 0x1e00283b90226 0x794183821502b5 0x13cc26981d70a1a 0x12409882eb033e)) (q (w 0x48c0038047008a 0x174c01685930bd2 0x1e00283b90226 0x17b401680a10b25) (w 0x6e2e9800707ce 0x17b41b4815f01a5 0x164c279800707ce 0x15fc089802d008e)))) (q (q (q (w 0xbe00283b90036 0x14342fa830701d9 0x11b4017808d00da 0x13cc0818047008a) (w 0xb42c9801b0afe 0x1c1f385ed0636 0x174c1dc80050226 0xbe18d856e8037)) (q (w 0xbc18384e50a19 0x17d4101823d0282 0x1c1f385ed0ba6 0xee408981d3000a) (w 0x7c08780d6805f 0xa940e38227041e 0x50409e83ad04d6 0x57c07782d30856))) (q (q (w 0x1214047833508da 0xbec18385f90a1a 0x24c036864305da 0xf9c2f6831b005e) (w 0x44c0e9801b000e 0x174c01685930206 0x4fa00dc0050772 0x68c12982730586)) (q (w 0x116425e83fb049e 0x111c29282fd0606 0xbb40af864308fe 0x18cc2578093042a) (w 0x169c081801b06d2 0xc6c1cd802d0b26 0x174c00383e70bda 0x141dc85e10226)))))) (q (q (q (q (q (w 0x2842bf400589e6 0x1c1f385ed000a 0x1601685930ba6 0x12dc0bf4007876a) (w 0xa0c18c8315054e 0x7e10c860c8037 0x4d430e80970035 0x6ac2f881f308ae)) (q (w 0xb1a016c103014a 0xaec04f84d9001e 0xc2007c31d01e6 0x5ba017c10b03aa) (w 0x8c40b74031865a 0xde18385ba806b 0x16e4003c003000d 0x142dd40438b8e))) (q (q (w 0x1361db804b8b92 0x12a02ec3b50ae1 0xc6c3214061876a 0x19e1f7804280cb) (w 0xae01580290409 0x1ae182830b0a05 0x1b62b880d10751 0x2606f80090029)) (q (w 0x56019804d02dd 0x5bc00a80ab0581 0xce03680158066 0x16fa037c3b50b0d) (w 0x87c21d40798006 0x140c001850480fb 0x140c04784ca8107 0x23600385ca810f)))) (q (q (q (w 0x91401640958b7a 0x7bc2b6801b0876 0x8fc00f401b8206 0xb60db8310803f) (w 0x25e27381c10ccd 0x16c204ec6050d15 0xc2ff407980f2 0x5ba050c5bf0b62)) (q (w 0x89403740ab83ce 0xc242fc817280df 0xdbc298817d08a2 0x8cc00f801b043e) (w 0x31e01d80a50206 0x401281550a21 0x17e4252834f0cf6 0x116422684210862))) (q (q (w 0x31c24884850916 0x15b401f803b0082 0x60da80a503de 0x108410f84910035) (w 0x7c00080c100e2 0x40c03240018206 0x6b404d401b814a 0x115c0ab83d90be2)) (q (w 0x15b420b841f0c0a 0x7e081824903de 0x962c380030b11 0x16ba01dc5c502dd) (w 0x1061f38095044a 0x19605080970066 0x16e2038c1a5014d 0x196033858700ca))))) (q (q (q (q (w 0x19400183eb0b8d 0x2032c06500c2 0xed42c385470b6a 0x29405080650686) (w 0x2541f48033012e 0x5e40cc80128003 0x79c0c183b103aa 0x5bc11780a1094e)) (q (w 0x314166865a8027 0xbc02b80530d3e 0x1c28d84cd0216 0x42413d8013033e) (w 0x1941cd80a1045e 0xed4281401382de 0xd8c2c1806f0026 0x11ac11e80e1090a))) (q (q (w 0x194000831b04aa 0xec01980970142 0x179c0104001878e 0x7bc2b685990116) (w 0x41da85ae8027 0x6c404e84508003 0x152432d81b506fa 0xc1f685890206)) (q (w 0x28403280010096 0x982010c033012e 0x18c26780210092 0x1941f280950492) (w 0x5bc1f685890066 0x284000804b0006 0xbe1f280948043 0xee00080210b76)))) (q (q (q (w 0x16ec01d801b0165 0x25c01980210b5e 0x161a00dc0010142 0x33a010c003093a) (w 0x1824081859b090a 0xc18d80210b0e 0x4c2324021814a 0x7c21c831f062e)) (q (w 0xdf40818249036a 0x1524181865b0b12 0x15b401085c30b5e 0x6c04b803303de) (w 0x4e1f680a100ca 0x4c13082a30b1d 0x4025802f02de 0x77400682c08003))) (q (q (w 0x2006c001012e 0xd82000c00d009a 0x361d183a7056a 0x5ba009c1870251) (w 0x3e430a401b845e 0x1c2a4401f8636 0xce2fa816e8043 0x5ba01dc3c502dd)) (q (w 0x7a40b7404d83ca 0x15e0f6816e80a7 0x5ba031c08f02dd 0x78c0b7406583a6) (w 0x22e0ea816e80df 0x5ba047c12302dd 0x8dc0b74095824e 0x27611a816e8137))))))) (q (q (q (q (q (w 0x5ba053c67902dd 0x89c0b740b38732 0x316331816e8183 0x5ba063c18902dd) (w 0x10cc0b740cb8452 0x34e198816e819f 0x5ba06bc41102dd 0x113c0b740df8836)) (q (w 0x38e319816e81c3 0x5ba073c42b02dd 0x197c0b740e9837e 0x3be2db816e81db) (w 0x5ba083c1cd02dd 0x9840b741098ac6 0x396072816e8217 0x5ba086c19f02dd))) (q (q (w 0x21c0b7410f8256 0x44e00085b2810f 0x45605780ad0911 0x47628d80030a39) (w 0x48e08980030b81 0x1f2093c0df067d 0xc002407d8432 0x4a61f385ca800b)) (q (w 0x3a095c0e50409 0xc8c07d400f864a 0x121422383f5097a 0xdfc17c82ed0c86) (w 0x151a07dc4770636 0xffc00440218042 0x6ec0ff4009822e 0x4260848020822f)))) (q (q (q (w 0xde03580370a19 0xe2de80030b95 0x47408a825d0401 0xec04a807901ea) (w 0xc1bf8065014e 0x48c1f585c707ca 0x24c19540798002 0x20c06780f70102)) (q (w 0x1e410a809b0196 0x171c1f68025036a 0x171a012c5af07d6 0x1e600085c10352) (w 0x92040c08f0041 0x13a401085af0772 0x1e41f285ca804b 0xfac01285730042))) (q (q (w 0x2c2012c3ed0b12 0x39c019805f015a 0x35c151833e80bf 0x1e6012808f0216) (w 0x2c2041c0df0679 0x33c08b825d0052 0xa6037813b00be 0x42e0837f0169)) (q (w 0x85404d850509d2 0x172c1f6858900f2 0x2561f585c707ca 0x4ec0148017022d) (w 0x20c03780950ae6 0xf3404e80cb011e 0xb0401283eb00f2 0x960b48020802f))))) (q (q (q (q (w 0x146a014c0e50065 0x82037c5b1063a 0x42e0407982ca 0x147c07884ea8107) (w 0x11ec275408f85be 0x3a412e405980b2 0x40c26840958066 0x414275409b8982)) (q (w 0x254047409d81fe 0x6402d81fe812b 0x14c027825d0182 0x123c00cc0c70156) (w 0x13e066806501de 0x40c12b80630031 0x25405780ad009e 0x194047809d0136))) (q (q (w 0x11b200cc05901d6 0x64c002404f828a 0xb616c802c80b3 0x8202dc1c30041) (w 0x72c01040638372 0x1260248020811f 0x82022c0450041 0x47c01040958276)) (q (w 0x27609280208137 0x82023c0470041 0x58c01040a78282 0x860b080208157) (w 0x3ea05ac1510299 0xed402740c7800a 0x2d40ff404f88d2 0x6d431340eb8292)))) (q (w 0x94088807881df 0x81404a817881e3 0x3d6255825f03b2 0x2aa062c0810189) (w 0x7bc1ff01b6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,231),(1,17047724158),(2,8322211925),(3,712789),(4,3568500369119495685656052648375407914512433158),(5,124807321936022),(6,500914421643819640010615308132436888911916),(7,6937277362911205783907758458003481),(9,107764019208325),(10,1892535),(11,2072662),(12,100609676443681),(13,106115556941876),(14,8215069155850157857294708054753286),(15,38387453493360439626801177),(16,792724804889280552),(18,96768030212136),(19,1012738319093439244299231444996),(20,106115154231348),(21,104465886683271),(22,4169401061503622676497),(23,2072702),(24,106115557081140),(25,104465886789684),(26,139101174472756),(27,138548934877277),(29,103366375022644),(32,8891767538875709710361),(33,1966192),(34,9195020328),(35,9195003944),(36,9731907624),(37,2064508),(38,103366039732276),(39,9798992004),(41,97867541938228),(42,126457663250566),(43,103365100077108),(44,436896998315253785),(45,97318390079528),(46,12214837302),(47,8855292939925099413556),(48,2064469),(49,106114751782952),(50,12282388532),(51,1581168),(52,8194407950801318875095517702299680),(53,85770296369245),(54,1490998),(55,86867794649172),(56,53498546578146546504097817),(57,15839035529),(58,864776898751397949),(60,91270472073256),(61,15089733919008555704326),(62,15089999660526313381934),(64,11073388584),(65,835670),(66,314470925933356879279032705049),(67,671110017394835484),(68,3468379716618840866835),(69,12550823988),(70,17046683733),(71,132504104607784),(72,4685864843627156725785),(74,100617059360808),(75,24),(77,11611185192),(78,11074052136),(80,96),(83,100616522227752),(84,8782540869556344792471200375939080),(85,96768164659240),(88,86871553253510),(89,824246153050751028),(90,1035923583015108649),(93,257509664014224383754369138696),(95,279807698175895012607363776544),(96,103915527053364),(98,100615246479400),(99,172884047721946165269810483385545120776214),(100,1540300898059345987),(101,139100905914420),(103,100617059221556),(104,16980033590),(105,97866468073524),(106,112713230590088),(107,124807187562548),(108,28412966733120985450618902),(109,12819341489),(111,124805576818740),(112,1139516820878950452),(113,103366375145524),(114,106115691372596),(115,104465886666804),(116,100616925061172),(117,41875347296860095916378667174713147433),(118,97867072053300),(119,279805581116707001826910928918),(120,8486322019207656554536),(122,1148518521837371432),(123,6973693516461695598632),(126,1860056471602651158),(128,1265581320789745686),(131,9408623198495705374772),(132,103366374359080),(134,1080950232232017972),(135,846758102799622196),(137,835668),(144,8276094662233603991441753449431069),(145,16980426854),(147,107763146588212),(148,16174268502),(149,869295344537747508),(150,14093884491596093415511),(156,1010196854899879905402200621122),(161,4575283464424686731308),(163,16174268500),(172,2292169806059659504054935750869000),(173,34155733486830477711187985),(187,38387195238940657437827097),(188,12483674284),(190,309519165960660268824102510624),(192,4685981960310971154480),(200,15200680120022714261529),(205,111225861386506744732450857),(211,3568289390562598732611920067987327424508715033),(212,4685981958109330333737),(217,83023128240212),(224,2072600),(274,4685909891719199383577),(281,4612122917624860639254),(302,105015642783903),(303,140200551833772),(311,38387564200831634563891248),(352,704565),(360,10470203527),(370,38387564200831634563792928),(424,1860056472676524126),(434,14905541226988472623148),(443,1720444884228038750),(445,1135039063399170220),(453,314470018906806646047871598609),(464,309519165997544756919495245870),(508,1787965337157812228),(511,1823994134176776196),(518,1080990362929848404),(519,11843318661460032880688),(527,3514649),(528,3547417),(534,3481897),(538,1783483730447679532),(540,38387453479834795660148768),(546,11363487112520941248532),(556,3547457),(571,34155954870289456265691158),(572,1720444882482872351),(603,123314603042287727034376258),(660,8322416724),(664,11806425149670160670752),(672,1860034478551121945),(694,1491011),(695,4685909895569302077472),(705,12987016787982039588881),(778,4685968444013859799072),(789,1544804498760589406),(794,3416373),(801,3579091739247999451158),(805,8456405056),(806,3449175),(833,279807093712985204193264795680)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2613987,get4 s2613987 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2613987 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x2ee01f811b0175 0x3ee0da836504dd 0x114c0ae80b90011 0x110431a842d083e) (w 0x3ec08c8445087e 0x6d41ad80bb07fe 0x14402d818e8013 0x26c19e40518136)) (q (w 0x62c012405b86ea 0xdd4028409b830e 0x7f406d802080a3 0x6c086810e8173) (w 0x11c04e80248177 0x5e40ec8200808f 0x8e4028409d84ba 0x3ee25c837680a3))) (q (q (w 0x81402d80950139 0x4c1bd400b8016 0x50a009c0470682 0x40c06c40478436) (w 0x276207827680b7 0x10d41b283890715 0xe401e83f907fe 0x48400880268073)) (q (w 0x105c24281e10186 0x3ec31583510c6a 0x16c04c807f043a 0x40405e40118636) (w 0xf607c84e6804f 0x142c383ed0b75 0x16d42cb801080b7 0x42dc85bd0b66)))) (q (q (q (w 0x14273805b000a 0x1fe1f285ba8023 0x1401e80050022 0x140a008c3b70582) (w 0x46c0ac403d800e 0x2403483ff007e 0xd6c01380890146 0xf428240098636)) (q (w 0x142d840118022 0x4600885bf076e 0x16c00bc0170b91 0x108401c801c807b) (w 0x124410d821700d2 0x760818583005a 0x90c29880470335 0x114425182d7049a))) (q (q (w 0xc6c07e80bf0872 0xd6c08181b506fe 0x12dc25f812c805b 0x2405b807b0152) (w 0x40c1bf80bf0146 0x260da835b0636 0x604004862b0191 0x261ad81b50636)) (q (w 0x33403f80c70005 0x48c2cb85b50022 0x5c00285bb0002 0x14412e40398206) (w 0xc6c00e84cd0016 0x34428d807f0006 0x29404c80a3013e 0xf400880390126))))) (q (q (q (q (w 0x16d42dd80010246 0x5c00285b10b2e 0xc016802e8007 0x16ec00081230b62) (w 0x2e00b8005007a 0xc0058009005d 0x16ec0008123007a 0x70400b80050b62)) (q (w 0xe00b80050b76 0xc00b80050b71 0xfac0254003876e 0x4e2001c3b70006) (w 0x18c0bc40098612 0x39401d805e8017 0xc01a83ef01c2 0x7606b833c8023))) (q (q (w 0x2ac03c80db0055 0x87c006402b814e 0x121425185310666 0x6d4099854108a2) (w 0x11dc07782450742 0x272006c103014a 0x26197800900fa 0x5f4341807d096d)) (q (w 0x261d0800d0012 0x3607e831b0321 0x940c2809b0039 0x2c00ec0030102) (w 0x134022808b004a 0xc040801b0176 0x1600280168017 0x1042c3402d8a52)))) (q (q (q (w 0x25c02e8067076a 0x49a016c043005a 0x20402282a3021a 0x654083402f8006) (w 0xbc012801d00f2 0x8ea01ac0030102 0x22c19e82a30136 0x14c02b80df024e)) (q (w 0x1c201cc0030102 0xbc28d8025048e 0xbe0018081006a 0xb44266804901e1) (w 0x1ac03a803902b6 0x16f41f285bb005e 0xe6c00085af02ee 0x204016809704da))) (q (q (w 0xed400b402f8006 0x18201ac225002f 0xbc01a808d07ca 0x8cc004402f812e) (w 0x91411f83e50b76 0x16f4052847701de 0xd6c0da85b50b5e 0x12004c1030352)) (q (w 0xbc0048035876a 0x262b6802d012e 0x400480350b65 0xdc00f400980da) (w 0xfb400585af0a06 0xe6c1f485bd081a 0x2142de40018002 0x408983e90b5e)))))) (q (q (q (q (q (w 0x25c00480350b0e 0x192000c06d005a 0xc01940098006 0x7e00180b28017) (w 0xea016c0030181 0xc018402f8006 0xce00180ca8063 0x34a01cc003019d)) (q (w 0xc071403b8006 0xfe00180e6807b 0x3b2020c00301d1 0xc07240438006) (w 0x11e0018086808b 0x4aa00dc0030035 0xc04040498006 0xa60018028809b))) (q (q (w 0x62028c00300bd 0xc08440198006 0xe00180c480a7 0x3da000c0010141) (w 0x242dd8033012a 0x140008053009a 0x190c049800a80af 0x1ac18d856f047a)) (q (w 0x16bc1f385b10b7a 0x16e40158047019a 0x640298003009a 0x15c1da80570002) (w 0xc404a80aa8057 0x1342dc8587011e 0xae015800100a6 0xac023c3b500ad)))) (q (q (q (w 0x7fc0d980b88057 0x13400480950072 0x15e000800300a6 0xce00080530066) (w 0x13400e818d00e5 0x35200ec00100a6 0x74400982a900aa 0x6cc02880250046)) (q (w 0xfc400e80f504be 0x13402b802d05a2 0xac1cd80530006 0xcc000801504da) (w 0x4c1da80050027 0x840d98048800b 0x161c0188063012a 0x40018053009a))) (q (q (w 0xb42001c047000a 0xe412e80b50082 0x1084326800e800b 0x15bc25f84bb0612) (w 0xca429484790b62 0x542da85b30b5e 0x93c00080970032 0x244041400f806a)) (q (w 0x93c00781b505ca 0xc04b80010032 0x4e0a385b8801f 0x174200ec1290b8d) (w 0x25c02c85d507ce 0x4e0078013003a 0xc2423f8459034d 0x27c119864305da))))) (q (q (q (q (w 0x642d8806f08ee 0x16d400181b501ba 0x27c00a85b30b2e 0xf9402580970b5e) (w 0x4c000800f0b7a 0x1400f400f806a 0x54004800b0406 0x16ba002c0010006)) (q (w 0x9c2d8400b802e 0x24c273800b0032 0x2b4027803b00ee 0x3c28d8005015e) (w 0x3aa009c0010012 0x4c2de83e504ce 0x2b4027802f0086 0x2428d8005015e))) (q (q (w 0x3c1368003002a 0xe00580070002 0xc2c380070b12 0x3cc01b8614800b) (w 0x146c20685b100de 0x441f7801509ce 0x2c058803d0036 0x40148045007e)) (q (w 0x4402583b5000a 0x140a003c0050002 0x10c04985b1001a 0xa400380ad009e) (w 0x12c0048045007e 0x25c00280010022 0x4402583b50016 0x192a003c001000a)))) (w 0x440258003076a 0x380050002 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h58 h59 h64 h81 h92 h100 h114 h123 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u116 := (R u124 (R u114 (R u100 Z2687 100) 114) 124)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u124 (R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123) 124)
  have u108 := (R u124 (R (R (R (R Z3102 u92 92) u116 116) u122 122) u123 123) 124)
  have u5 := Z3893
  have u69 := Z3894
  have u107 := (R u124 (R u108 (R u100 Z2257 100) 108) 124)
  have u106 := (R u124 (R u108 (R u100 Z2263 100) 108) 124)
  have u112 := (R u124 (R u108 (R u100 Z2266 100) 108) 124)
  have u76 := (R u124 (R u108 (R u100 Z2269 100) 108) 124)
  have good : Claims4 f s2613987 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1390 u92 92) u123 123),Z3326,(R (R u1 Z18 1) u5 5)⟩,⟨Z472,(R u101 (R u65 Z1698 65) 101),Z3746,Z472⟩,⟨Z795,Z2333,Z3947,Z795⟩,⟨(R u21 Z1085 21),Z2812,Z4064,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z69 65),Z1516,Z3439,(R u65 Z69 65)⟩,⟨Z520,(R u108 (R u100 Z1855 100) 108),Z3824,Z520⟩,⟨Z923,Z2392,Z3974,Z923⟩,⟨(R u85 Z1170 85),(R Z2880 u64 64),(R Z4086 u112 112),(R u85 Z1170 85)⟩⟩,⟨⟨Z158,Z1556,Z3569,Z158⟩,⟨(R (R Z590 u28 28) u44 44),(R u37 Z1960 37),(R Z3895 u76 76),(R (R Z590 u28 28) u44 44)⟩,⟨Z970,(R (R (R u114 Z2593 114) u116 116) u122 122),Z4015,Z970⟩,⟨Z1219,(R u121 Z3144 121),(R Z4126 u107 107),Z1219⟩⟩,⟨⟨Z401,Z1595,Z3649,Z401⟩,⟨Z772,(R u100 Z2050 100),(R Z3925 u76 76),Z772⟩,⟨(R Z1036 u92 92),(R u37 (R u21 Z2716 21) 37),Z4044,(R Z1036 u92 92)⟩,⟨(R (R Z1309 u25 25) u28 28),(R u128 Z3246 128),Z4158,(R (R Z1309 u25 25) u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1449 21),Z3333,(R u65 Z27 65)⟩,⟨Z480,(R (R Z1735 u36 36) u50 50),Z3760,Z480⟩,⟨Z806,Z2343,Z3955,Z806⟩,⟨(R u85 Z1107 85),Z2824,(R Z4069 u107 107),(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1533,Z3509,(R u65 Z116 65)⟩,⟨Z531,(R u101 Z1889 101),Z3832,Z531⟩,⟨(R u114 Z928 114),Z2401,Z3981,(R u114 Z928 114)⟩,⟨Z1190,(R u128 Z2900 128),Z4100,Z1190⟩⟩,⟨⟨(R u100 Z186 100),Z1560,Z3577,(R u100 Z186 100)⟩,⟨Z651,(R u101 Z1995 101),Z3902,Z651⟩,⟨Z982,Z2613,(R Z4024 u107 107),Z982⟩,⟨Z1224,(R (R Z3182 u61 61) u64 64),(R Z4131 u107 107),Z1224⟩⟩,⟨⟨Z406,Z1601,Z3666,Z406⟩,⟨Z776,(R (R Z2139 u41 41) u44 44),(R (R Z3930 u76 76) u107 107),Z776⟩,⟨(R (R Z1041 u92 92) u116 116),(R u101 (R u85 Z2746 85) 101),Z4049,(R (R Z1041 u92 92) u116 116)⟩,⟨(R (R Z1338 u92 92) u122 122),(R u128 (R u124 Z3297 124) 128),Z4163,(R (R Z1338 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1488 85),Z3341,(R u1 Z38 1)⟩,⟨(R (R Z507 u76 76) u106 106),Z1782,Z3764,(R (R Z507 u76 76) u106 106)⟩,⟨(R (R Z829 u76 76) u112 112),Z2375,Z3961,(R (R Z829 u76 76) u112 112)⟩,⟨Z1129,Z2849,Z4075,Z1129⟩⟩,⟨⟨(R u65 Z128 65),Z1539,Z3515,(R u65 Z128 65)⟩,⟨(R (R Z560 u76 76) u107 107),(R u101 Z1901 101),Z3874,(R (R Z560 u76 76) u107 107)⟩,⟨Z944,(R (R Z2456 u44 44) u64 64),Z3990,Z944⟩,⟨Z1197,(R u121 Z2943 121),(R (R Z4115 u106 106) u112 112),Z1197⟩⟩,⟨⟨Z287,Z1566,Z3614,Z287⟩,⟨Z697,Z2009,(R Z3909 u112 112),Z697⟩,⟨Z989,Z2639,Z4034,Z989⟩,⟨Z1232,Z3211,(R Z4137 u112 112),Z1232⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z1629 u28 28) u64 64),Z3691,(R u65 Z441 65)⟩,⟨Z783,(R (R Z2195 u44 44) u59 59),(R Z3936 u76 76),Z783⟩,⟨(R u85 Z1060 85),(R Z2778 u50 50),(R Z4054 u106 106),(R u85 Z1060 85)⟩,⟨Z1358,(R u128 (R Z3314 u112 112) 128),Z1358,Z1358⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1504,Z3433,(R u65 Z64 65)⟩,⟨Z516,(R u100 Z1801 100),Z3816,Z516⟩,⟨Z894,Z2387,Z3966,Z894⟩,⟨(R u85 Z1159 85),Z2856,(R Z4082 u106 106),(R u85 Z1159 85)⟩⟩,⟨⟨Z146,Z1546,Z3524,Z146⟩,⟨Z570,(R u101 Z1937 101),Z3882,Z570⟩,⟨Z962,(R u121 (R u114 Z2516 114) 121),Z4003,Z962⟩,⟨Z1213,(R u58 (R u57 Z2956 57) 58),(R Z4120 u106 106),Z1213⟩⟩,⟨⟨Z333,Z1584,Z3619,Z333⟩,⟨Z722,Z2031,(R Z3920 u76 76),Z722⟩,⟨(R Z1011 u28 28),(R (R Z2645 u116 116) u123 123),(R Z4039 u106 106),(R Z1011 u28 28)⟩,⟨(R u121 Z1274 121),(R (R Z3236 u59 59) u64 64),Z4150,(R u121 Z1274 121)⟩⟩,⟨⟨Z460,(R u128 Z1641 128),Z3719,Z460⟩,⟨Z790,Z2325,Z3943,Z790⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2799,Z4059,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),Z3321,(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1391 u92 92) u123 123),Z3327,(R u65 Z19 65)⟩,⟨Z473,(R u101 (R u65 Z1703 65) 101),Z3756,Z473⟩,⟨Z796,Z2340,(R Z3950 u106 106),Z796⟩,⟨(R u85 Z1103 85),Z2813,Z4065,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z70 65),Z1525,Z3458,(R u65 Z70 65)⟩,⟨Z521,(R u108 (R u100 Z1859 100) 108),Z3826,Z521⟩,⟨(R u114 Z924 114),Z2394,Z3977,(R u114 Z924 114)⟩,⟨(R u85 Z1171 85),(R Z2881 u64 64),Z4094,(R u85 Z1171 85)⟩⟩,⟨⟨(R u100 Z174 100),Z1557,Z3570,(R u100 Z174 100)⟩,⟨(R (R Z591 u28 28) u44 44),(R u37 Z1961 37),Z3896,(R (R Z591 u28 28) u44 44)⟩,⟨Z971,Z2594,Z4017,Z971⟩,⟨Z1220,(R u121 Z3150 121),(R Z4127 u107 107),Z1220⟩⟩,⟨⟨Z402,Z1596,Z3651,Z402⟩,⟨Z773,(R u100 Z2056 100),(R Z3926 u76 76),Z773⟩,⟨(R (R Z1037 u92 92) u116 116),(R u101 (R u85 Z2736 85) 101),Z4045,(R (R Z1037 u92 92) u116 116)⟩,⟨Z1320,(R Z3263 u123 123),Z4159,Z1320⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1475 85),Z3335,(R u65 Z32 65)⟩,⟨Z484,(R u114 (R u100 Z1750 100) 114),Z3761,Z484⟩,⟨Z811,Z2345,Z3957,Z811⟩,⟨(R u85 Z1109 85),Z2829,(R Z4070 u112 112),(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1536,Z3510,(R u65 Z117 65)⟩,⟨Z532,(R u101 Z1890 101),Z3854,Z532⟩,⟨(R u114 Z929 114),Z2424,Z3983,(R u114 Z929 114)⟩,⟨Z1191,(R u121 Z2939 121),Z4101,Z1191⟩⟩,⟨⟨Z258,Z1561,Z3578,Z258⟩,⟨Z660,(R u101 Z1996 101),Z3905,Z660⟩,⟨(R Z983 u81 81),(R (R Z2616 u49 49) u59 59),(R Z4025 u112 112),(R Z983 u81 81)⟩,⟨Z1226,(R u128 Z3186 128),(R Z4132 u107 107),Z1226⟩⟩,⟨⟨(R u1 Z408 1),Z1603,Z3668,(R u1 Z408 1)⟩,⟨Z777,(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R Z3931 u76 76) u112 112),Z777⟩,⟨(R u21 Z1044 21),Z2753,Z4050,(R u21 Z1044 21)⟩,⟨(R Z1339 u122 122),(R u128 (R u124 Z3301 124) 128),Z4164,(R Z1339 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1496,Z3412,(R u1 Z39 1)⟩,⟨Z512,Z1785,Z3787,Z512⟩,⟨(R u21 (R u1 Z836 1) 21),Z2382,Z3963,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1140 21),Z2851,Z4077,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z129 65),Z1543,Z3519,(R u65 Z129 65)⟩,⟨(R (R Z562 u76 76) u107 107),(R u101 (R Z1904 u69 69) 101),Z3875,(R (R Z562 u76 76) u107 107)⟩,⟨Z945,(R (R Z2458 u44 44) u64 64),(R Z3995 u106 106),Z945⟩,⟨Z1199,(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z4117 u106 106),Z1199⟩⟩,⟨⟨Z288,Z1569,Z3615,Z288⟩,⟨Z708,Z2011,Z3916,Z708⟩,⟨Z995,(R (R Z2641 u116 116) u123 123),Z4035,Z995⟩,⟨(R u121 Z1265 121),(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z4139 u112 112),(R u121 Z1265 121)⟩⟩,⟨⟨(R u65 Z443 65),(R Z1630 u64 64),Z3707,(R u65 Z443 65)⟩,⟨Z784,(R u101 Z2313 101),(R Z3938 u76 76),Z784⟩,⟨(R u85 Z1062 85),(R u114 Z2796 114),(R Z4055 u107 107),(R u85 Z1062 85)⟩,⟨(R (R Z1362 u25 25) u28 28),Z3317,(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1511,Z3434,(R u65 Z65 65)⟩,⟨Z517,(R Z1817 u107 107),Z3817,Z517⟩,⟨Z897,Z2388,(R Z3970 u106 106),Z897⟩,⟨(R u85 Z1166 85),Z2859,(R Z4083 u107 107),(R u85 Z1166 85)⟩⟩,⟨⟨Z149,Z1550,Z3525,Z149⟩,⟨Z576,(R u101 Z1938 101),Z3883,Z576⟩,⟨Z967,(R (R (R u114 Z2588 114) u116 116) u122 122),Z4006,Z967⟩,⟨Z1214,(R u121 Z3137 121),(R Z4122 u106 106),Z1214⟩⟩,⟨⟨Z334,Z1585,Z3620,Z334⟩,⟨Z723,(R Z2033 u36 36),(R Z3922 u76 76),Z723⟩,⟨(R Z1014 u28 28),Z2654,(R Z4040 u107 107),(R Z1014 u28 28)⟩,⟨(R u121 Z1277 121),(R (R Z3237 u59 59) u61 61),Z4152,(R u121 Z1277 121)⟩⟩,⟨⟨Z462,(R Z1653 u92 92),Z3721,Z462⟩,⟨Z791,Z2329,Z3944,Z791⟩,⟨Z1076,Z2803,Z4060,Z1076⟩,⟨(R (R Z1366 u28 28) u59 59),Z3322,(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z1392 u92 92) u123 123),Z3328,(R u65 Z23 65)⟩,⟨Z474,(R u101 (R u65 Z1704 65) 101),Z3758,Z474⟩,⟨Z797,Z2341,(R Z3951 u107 107),Z797⟩,⟨(R u85 Z1104 85),Z2814,Z4066,(R u85 Z1104 85)⟩⟩,⟨⟨(R u1 Z92 1),Z1527,Z3505,(R u1 Z92 1)⟩,⟨Z522,(R (R u100 Z1867 100) u116 116),Z3829,Z522⟩,⟨(R u114 Z925 114),Z2395,Z3979,(R u114 Z925 114)⟩,⟨Z1182,(R Z2884 u64 64),Z4096,Z1182⟩⟩,⟨⟨(R u100 Z177 100),Z1558,Z3572,(R u100 Z177 100)⟩,⟨Z647,(R u37 Z1969 37),Z3897,Z647⟩,⟨Z980,Z2600,Z4018,Z980⟩,⟨Z1221,Z3155,(R Z4128 u107 107),Z1221⟩⟩,⟨⟨Z404,Z1597,Z3661,Z404⟩,⟨Z774,(R u121 Z2109 121),(R Z3927 u76 76),Z774⟩,⟨(R (R Z1039 u92 92) u116 116),(R u101 (R u85 Z2742 85) 101),Z4046,(R (R Z1039 u92 92) u116 116)⟩,⟨(R (R Z1336 u92 92) u122 122),(R u128 (R u124 Z3291 124) 128),Z4160,(R (R Z1336 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u85 Z1482 85),Z3337,(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z491,(R u114 (R u100 Z1754 100) 114),Z3762,Z491⟩,⟨Z817,Z2354,Z3959,Z817⟩,⟨(R u85 Z1111 85),Z2832,Z4072,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1537,Z3512,(R u65 Z118 65)⟩,⟨Z550,(R u101 Z1894 101),Z3861,Z550⟩,⟨(R Z930 u81 81),(R (R Z2429 u107 107) u112 112),Z3985,(R Z930 u81 81)⟩,⟨Z1193,(R u121 Z2940 121),Z4102,Z1193⟩⟩,⟨⟨Z262,Z1562,Z3579,Z262⟩,⟨Z671,(R u101 Z1998 101),(R Z3907 u106 106),Z671⟩,⟨(R Z985 u81 81),(R (R Z2618 u49 49) u59 59),Z4032,(R Z985 u81 81)⟩,⟨Z1227,(R u128 Z3199 128),(R Z4134 u112 112),Z1227⟩⟩,⟨⟨(R u65 Z434 65),Z1606,Z3670,(R u65 Z434 65)⟩,⟨Z780,(R (R (R Z2193 u41 41) u44 44) u59 59),(R Z3933 u76 76),Z780⟩,⟨(R u21 Z1052 21),Z2767,Z4051,(R u21 Z1052 21)⟩,⟨(R (R Z1340 u92 92) u122 122),(R u128 (R u124 Z3303 124) 128),Z4167,(R (R Z1340 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1500,Z3417,(R u1 Z43 1)⟩,⟨Z513,(R Z1788 u36 36),Z3789,Z513⟩,⟨(R u21 (R u1 Z842 1) 21),Z2383,Z3964,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1156 85),Z2852,Z4078,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1544,Z3521,(R u65 Z130 65)⟩,⟨Z566,(R u37 Z1907 37),Z3880,Z566⟩,⟨Z953,(R (R Z2460 u44 44) u64 64),(R Z3997 u107 107),Z953⟩,⟨Z1200,(R u58 (R u57 Z2952 57) 58),(R Z4118 u106 106),Z1200⟩⟩,⟨⟨(R Z296 u69 69),Z1572,Z3616,(R Z296 u69 69)⟩,⟨Z720,Z2019,(R Z3918 u76 76),Z720⟩,⟨Z999,(R (R Z2642 u116 116) u123 123),Z4036,Z999⟩,⟨(R u121 Z1268 121),(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z4140 u112 112),(R u121 Z1268 121)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z1631 u28 28) u64 64),Z3708,(R u65 Z447 65)⟩,⟨Z787,(R u101 Z2317 101),(R Z3939 u76 76),Z787⟩,⟨(R u85 Z1066 85),(R u114 Z2797 114),(R Z4056 u112 112),(R u85 Z1066 85)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),Z3318,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1512,Z3436,(R u65 Z67 65)⟩,⟨Z518,(R u108 (R u100 Z1846 100) 108),Z3820,Z518⟩,⟨Z920,Z2389,(R Z3971 u107 107),Z920⟩,⟨(R u85 Z1167 85),Z2865,(R Z4084 u107 107),(R u85 Z1167 85)⟩⟩,⟨⟨Z152,Z1553,Z3564,Z152⟩,⟨(R (R Z588 u28 28) u44 44),Z1957,Z3885,(R (R Z588 u28 28) u44 44)⟩,⟨Z968,(R (R (R u114 Z2589 114) u116 116) u122 122),Z4009,Z968⟩,⟨Z1215,(R u121 Z3138 121),(R Z4123 u106 106),Z1215⟩⟩,⟨⟨Z335,Z1591,Z3632,Z335⟩,⟨Z724,(R Z2034 u36 36),(R Z3923 u76 76),Z724⟩,⟨(R Z1015 u28 28),(R (R (R Z2671 u36 36) u50 50) u60 60),(R Z4041 u112 112),(R Z1015 u28 28)⟩,⟨Z1288,(R u128 Z3241 128),Z4153,Z1288⟩⟩,⟨⟨Z463,(R u37 (R u1 Z1672 1) 37),Z3722,Z463⟩,⟨Z793,Z2330,Z3945,Z793⟩,⟨(R u21 Z1080 21),Z2806,Z4061,(R u21 Z1080 21)⟩,⟨Z1384,Z3323,Z1384,Z1384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1393 u123 123),Z3331,(R u65 Z25 65)⟩,⟨Z475,Z1712,Z3759,Z475⟩,⟨Z805,Z2342,(R Z3952 u112 112),Z805⟩,⟨(R u85 Z1106 85),Z2815,(R Z4068 u106 106),(R u85 Z1106 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1532,Z3508,(R u1 Z104 1)⟩,⟨Z528,(R u37 (R Z1888 u5 5) 37),Z3830,Z528⟩,⟨(R u114 Z927 114),Z2399,Z3980,(R u114 Z927 114)⟩,⟨Z1187,(R Z2885 u64 64),Z4099,Z1187⟩⟩,⟨⟨(R u100 Z183 100),Z1559,Z3575,(R u100 Z183 100)⟩,⟨Z648,(R u37 Z1970 37),Z3901,Z648⟩,⟨Z981,Z2604,(R Z4023 u106 106),Z981⟩,⟨Z1222,Z3158,(R Z4129 u107 107),Z1222⟩⟩,⟨⟨Z405,Z1598,Z3665,Z405⟩,⟨Z775,(R (R Z2112 u106 106) u107 107),(R (R Z3929 u76 76) u106 106),Z775⟩,⟨(R (R Z1040 u92 92) u116 116),(R u101 (R u85 Z2745 85) 101),Z4048,(R (R Z1040 u92 92) u116 116)⟩,⟨(R (R Z1337 u92 92) u122 122),(R u128 (R u124 Z3295 124) 128),Z4161,(R (R Z1337 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1487 85),Z3339,(R u1 Z37 1)⟩,⟨Z502,Z1765,Z3763,Z502⟩,⟨(R (R Z828 u76 76) u112 112),Z2365,Z3960,(R (R Z828 u76 76) u112 112)⟩,⟨Z1128,Z2837,Z4074,Z1128⟩⟩,⟨⟨(R u65 Z126 65),Z1538,Z3514,(R u65 Z126 65)⟩,⟨Z555,(R u101 Z1898 101),Z3866,Z555⟩,⟨Z936,Z2437,Z3987,Z936⟩,⟨Z1196,(R u121 Z2941 121),(R (R Z4114 u106 106) u107 107),Z1196⟩⟩,⟨⟨Z284,Z1563,Z3602,Z284⟩,⟨Z690,(R u101 Z2000 101),(R Z3908 u107 107),Z690⟩,⟨(R Z988 u81 81),Z2636,Z4033,(R Z988 u81 81)⟩,⟨Z1230,(R Z3209 u122 122),(R Z4136 u112 112),Z1230⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z1628 u28 28) u64 64),Z3689,(R u65 Z437 65)⟩,⟨Z781,(R (R (R Z2194 u41 41) u44 44) u59 59),(R Z3935 u76 76),Z781⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2768,Z4052,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1341,(R u128 (R u124 Z3308 124) 128),Z1341,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1501,Z3432,(R u65 Z63 65)⟩,⟨Z515,(R u100 Z1797 100),Z3795,Z515⟩,⟨Z883,Z2385,Z3965,Z883⟩,⟨(R u85 Z1157 85),Z2855,(R Z4081 u106 106),(R u85 Z1157 85)⟩⟩,⟨⟨Z141,Z1545,Z3522,Z141⟩,⟨Z567,(R u101 Z1934 101),Z3881,Z567⟩,⟨Z956,(R (R Z2461 u44 44) u64 64),(R Z3999 u112 112),Z956⟩,⟨Z1202,(R u58 (R u57 Z2953 57) 58),(R Z4119 u106 106),Z1202⟩⟩,⟨⟨Z331,Z1580,Z3618,Z331⟩,⟨Z721,Z2025,(R Z3919 u76 76),Z721⟩,⟨(R Z1010 u28 28),(R (R Z2644 u116 116) u123 123),Z4037,(R Z1010 u28 28)⟩,⟨(R u121 Z1271 121),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4149,(R u121 Z1271 121)⟩⟩,⟨⟨Z459,(R (R Z1632 u28 28) u64 64),Z3716,Z459⟩,⟨Z789,(R u101 Z2320 101),Z3941,Z789⟩,⟨(R u85 Z1068 85),(R u114 Z2798 114),Z4058,(R u85 Z1068 85)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z3320,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1515,Z3437,(R u65 Z68 65)⟩,⟨Z519,(R u108 (R u100 Z1853 100) 108),Z3823,Z519⟩,⟨(R u114 Z922 114),Z2390,(R Z3972 u112 112),(R u114 Z922 114)⟩,⟨(R u85 Z1168 85),Z2869,(R Z4085 u112 112),(R u85 Z1168 85)⟩⟩,⟨⟨Z155,Z1554,Z3568,Z155⟩,⟨(R (R Z589 u28 28) u44 44),(R u37 Z1959 37),Z3886,(R (R Z589 u28 28) u44 44)⟩,⟨Z969,(R (R (R u114 Z2591 114) u116 116) u122 122),Z4013,Z969⟩,⟨Z1216,(R u121 Z3143 121),(R (R Z4124 u107 107) u112 112),Z1216⟩⟩,⟨⟨Z400,Z1592,Z3645,Z400⟩,⟨Z771,(R u100 Z2044 100),(R Z3924 u76 76),Z771⟩,⟨Z1016,(R u37 (R u21 Z2710 21) 37),Z4043,Z1016⟩,⟨Z1305,(R u128 Z3245 128),Z4155,Z1305⟩⟩,⟨⟨Z471,(R u101 (R u65 Z1692 65) 101),Z3724,Z471⟩,⟨Z794,Z2332,Z3946,Z794⟩,⟨(R u21 Z1081 21),Z2811,Z4063,(R u21 Z1081 21)⟩,⟨(R (R Z1389 u92 92) u123 123),Z3325,(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
