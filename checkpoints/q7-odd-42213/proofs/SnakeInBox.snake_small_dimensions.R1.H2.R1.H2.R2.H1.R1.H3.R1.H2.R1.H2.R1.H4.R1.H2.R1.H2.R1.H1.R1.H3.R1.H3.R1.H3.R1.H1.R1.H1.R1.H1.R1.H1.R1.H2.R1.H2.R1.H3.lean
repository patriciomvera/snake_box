import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2540097 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3359063) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 106114751733905) (lf 15772418144) (lf 106114751733905) (lf 106114751733905)) (lf 132505178579145) (lf 9298226494919463764140)) (node (node (lf 7674638247921714299016) (lf 3383707) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 68723839311901) (lf 136903762026697) (lf 16980549861)) (node (node (lf 85837127663780156267462668) (lf 12215148598) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 55531042054213) (lf 69825498701855) (lf 14093884496544365527102)) (node (node (lf 11342749833) (lf 12885450816) (lf 11342749833) (lf 11342749833)) (lf 745551) (lf 127008828350631) (lf 3309861))) (node (node (node (lf 10000343173) (lf 3539297) (lf 10000343173) (lf 10000343173)) (node (lf 1387141674136125476) (lf 16107044971) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 5839151123) (lf 132507191861423)) (node (node (lf 5704425491) (lf 123154966773776) (lf 5704425491) (lf 5704425491)) (lf 139100905906333) (lf 14698569883) (lf 17249018103)) (node (node (lf 4362330129) (lf 12080971828) (lf 4362330129) (lf 4362330129)) (lf 8412634141899923931268) (lf 1008928926708973774) (lf 141304358969537)) (node (node (lf 7315267629) (lf 14227767363) (lf 7315267629) (lf 7315267629)) (lf 7315497029) (lf 136905372803303) (lf 3473717))) (node (node (node (lf 10134610055) (lf 3539303) (lf 10134610055) (lf 10134610055)) (lf 12282290327) (lf 121510599237829) (lf 141303419363565)) (node (node (lf 1237015) (lf 117658213859356) (lf 1237015) (lf 1237015)) (lf 69823216672815) (lf 68725718556701) (lf 17114833147)) (node (node (lf 1466531) (lf 17047027838) (lf 1466531) (lf 1466531)) (lf 127008023060679) (lf 1859683) (lf 3162371)) (node (node (lf 4228243495) (lf 116561655005256) (lf 4228243495) (lf 4228243495)) (lf 7449747535) (lf 8855486620552901755048) (lf 3375425))) (node (node (node (lf 110512261111941) (lf 3391859) (lf 110512261111941) (lf 110512261111941)) (lf 12819341499) (lf 122610110881991) (lf 2023669)) (node (node (lf 188437) (lf 1597470) (lf 188437) (lf 188437)) (lf 1441187619047702576) (lf 123709890863261) (lf 1711436585126035516)) (node (node (lf 56628540203047) (lf 139650057355316) (lf 56628540203047) (lf 56628540203047)) (lf 12101532530700077023240) (lf 130307497435301) (lf 3391763)) (node (node (lf 1450033) (lf 131955623329876) (lf 1450033) (lf 1450033)) (lf 1712209) (lf 68726792429613) (lf 3457353)))) (node (node (node (node (lf 1597573) (lf 3490135) (lf 1597573) (lf 1597573)) (node (lf 3691421747) (lf 139653010145376) (lf 3691421747) (lf 3691421747)) (lf 132505178579089) (lf 62129856897071)) (node (node (lf 1543675923) (lf 3506559) (lf 1543675923) (lf 1543675923)) (lf 95509714830349899919622172) (lf 1117015867454570696) (lf 16443547829)) (node (node (lf 990895282651873420) (lf 1597603) (lf 990895282651873420) (lf 990895282651873420)) (lf 55531042021381) (lf 69825364418639) (lf 9445881521099734106334)) (node (node (lf 8560081976655523119240) (lf 117660629778496) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1794253) (lf 8781695141208057757862) (lf 3162411))) (node (node (node (lf 13221601413) (lf 3342691) (lf 13221601413) (lf 13221601413)) (node (lf 12685058213) (lf 16912449643) (lf 12685058213) (lf 12685058213)) (lf 14698602707) (lf 140203773255855)) (node (node (lf 3556941829) (lf 16644177936) (lf 3556941829) (lf 3556941829)) (lf 1564735) (lf 53332555817045) (lf 16712114409)) (node (node (lf 532509) (lf 1597608) (lf 532509) (lf 532509)) (lf 56630151028807) (lf 6510338141) (lf 141304224751857)) (node (node (lf 7315234829) (lf 15033172035) (lf 7315234829) (lf 7315234829)) (lf 14832771277) (lf 136904835915945) (lf 3408183))) (node (node (node (lf 13355901063) (lf 3211631) (lf 13355901063) (lf 13355901063)) (lf 16711606441) (lf 9003002018649834406036) (lf 9445818464107210014928)) (node (node (lf 5838725143) (lf 10469859356) (lf 5838725143) (lf 5838725143)) (lf 140200686117051) (lf 105181121531399715726917660) (lf 17114816699)) (node (node (lf 55528894275589) (lf 13087703092) (lf 55528894275589) (lf 55528894275589)) (lf 127008023044231) (lf 8634112179769926238370) (lf 3252619)) (node (node (lf 7449600047) (lf 126457259802696) (lf 7449600047) (lf 7449600047)) (lf 7449862223) (lf 1007723) (lf 3227973))) (node (node (node (lf 9887797121270329483268) (lf 3252619) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12819325083) (lf 9076798002144061571222) (lf 2056439)) (node (node (lf 10404368998033204142098) (lf 15033171998) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1597507) (lf 139103053717661) (lf 9445872513900345131228)) (node (node (lf 96218610196615) (lf 109963377180726) (lf 96218610196615) (lf 96218610196615)) (lf 110514274869385) (lf 9003056068993060733092) (lf 3473689)) (node (node (lf 11215908654132681342992) (lf 123159664394326) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 62127843418185) (lf 132507057823949) (lf 3244363)))) (node (node (node (node (lf 1335443) (lf 3293533) (lf 1335443) (lf 1335443)) (node (lf 3691405331) (lf 131956697071716) (lf 3691405331) (lf 3691405331)) (lf 132506252353681) (lf 69826438291503)) (node (node (lf 12013707411) (lf 11275468816) (lf 12013707411) (lf 12013707411)) (lf 139100906021021) (lf 6376087635) (lf 16712130775)) (node (node (lf 6375858207) (lf 15033720928) (lf 6375858207) (lf 6375858207)) (lf 117111747322053) (lf 105785658228184424664121374) (lf 9445881518900173848766)) (node (node (lf 1532077) (lf 12885778496) (lf 1532077) (lf 1532077)) (lf 1925327) (lf 62129454243941) (lf 3309867))) (node (node (node (lf 1105927) (lf 3457381) (lf 1105927) (lf 1105927)) (node (lf 34638307581975) (lf 16644964464) (lf 34638307581975) (lf 34638307581975)) (lf 1744981) (lf 9372022478413690945710)) (node (node (lf 46732801122309) (lf 11275567132) (lf 46732801122309) (lf 46732801122309)) (lf 35738356211743) (lf 68725718605853) (lf 16712016089)) (node (node (lf 794641) (lf 15033761888) (lf 794641) (lf 794641)) (lf 56630687948871) (lf 141302345490641) (lf 141304224686273)) (node (node (lf 11611185293) (lf 15436636262) (lf 11611185293) (lf 11611185293)) (lf 15906480325) (lf 132506789388457) (lf 3522871))) (node (node (node (lf 4899020805) (lf 3375473) (lf 4899020805) (lf 4899020805)) (lf 16711688361) (lf 1761367) (lf 9445818463007429755056)) (node (node (lf 47830836371475) (lf 139648446742556) (lf 47830836371475) (lf 47830836371475)) (lf 140200551833775) (lf 123709890977949) (lf 68727732019293)) (node (node (lf 125906229469349) (lf 123157382692916) (lf 125906229469349) (lf 125906229469349)) (lf 1646665) (lf 59930430971941) (lf 3416479)) (node (node (lf 16040468655) (lf 16644636744) (lf 16040468655) (lf 16040468655)) (lf 14966989007) (lf 2056427) (lf 3162439))) (node (node (node (lf 112711552868493) (lf 3375485) (lf 112711552868493) (lf 112711552868493)) (lf 1548349) (lf 123709622509781) (lf 2056403)) (node (node (lf 120407060603027) (lf 1925150) (lf 120407060603027) (lf 120407060603027)) (lf 811075) (lf 9298167940976811278492) (lf 9335178535360133824700)) (node (node (lf 127005875364007) (lf 125356540198966) (lf 127005875364007) (lf 127005875364007)) (lf 128107132035269) (lf 57731273482279) (lf 3244315)) (node (node (lf 132503030849705) (lf 15772336214) (lf 132503030849705) (lf 132503030849705)) (lf 62127843385361) (lf 132507057627309) (lf 3359055)))) (node (node (node (node (lf 4630585349) (lf 3318163) (lf 4630585349) (lf 4630585349)) (node (lf 1482805) (lf 131956831289446) (lf 1482805) (lf 1482805)) (lf 5839167571) (lf 132507192058063)) (node (node (lf 12013756563) (lf 9664225296) (lf 12013756563) (lf 12013756563)) (lf 139101174472877) (lf 14832853147) (lf 17114783927)) (node (node (lf 6509813789) (lf 2031651) (lf 6509813789) (lf 6509813789)) (lf 125907571875973) (lf 140202833862871) (lf 141304359002337)) (node (node (lf 1532067) (lf 138551351017536) (lf 1532067) (lf 1532067)) (lf 5436448837) (lf 132506789404901) (lf 3211569))) (node (node (node (lf 9597689991) (lf 3408231) (lf 9597689991) (lf 9597689991)) (node (lf 1396149973036613654) (lf 17047683198) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 1531274456545771540) (lf 13577312605488510992464)) (node (node (lf 117110136348821) (lf 10469531676) (lf 117110136348821) (lf 117110136348821)) (lf 34638576148511) (lf 68725987057741) (lf 8389615707)) (node (node (lf 319523) (lf 1925288) (lf 319523) (lf 319523)) (lf 98531217785703672605851654) (lf 1153045214564942040) (lf 141303956119745)) (node (node (lf 8707709976289488437388) (lf 2031811) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 8707854109071898083468) (lf 136905372803273) (lf 3277117))) (node (node (node (lf 110510650499207) (lf 3482023) (lf 110510650499207) (lf 110510650499207)) (lf 136352328237224) (lf 1540282755446358038) (lf 811091)) (node (node (lf 47832446984199) (lf 12080021534) (lf 47832446984199) (lf 47832446984199)) (lf 35738356260913) (lf 123709890928845) (lf 1711436586065690716)) (node (node (lf 6641602578041397330052) (lf 15772057652) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12101532530700077023300) (lf 13134568226422340206628) (lf 3547567)) (node (node (lf 12819226767) (lf 125358553464916) (lf 12819226767) (lf 12819226767)) (lf 16040714439) (lf 62129722662957) (lf 3342663))) (node (node (node (lf 113261375774854) (lf 3473789) (lf 113261375774854) (lf 113261375774854)) (lf 35738221977645) (lf 136904298930391) (lf 16980582645)) (node (node (lf 981886983818403986) (lf 17046683678) (lf 981886983818403986) (lf 981886983818403986)) (lf 1859779) (lf 53332690001999) (lf 1720444884832075870)) (node (node (lf 11879653543) (lf 131953610063926) (lf 11879653543) (lf 11879653543)) (lf 8560262138234951729288) (lf 13208337187768711561254) (lf 3211553)) (node (node (lf 97318390276241) (lf 139652339056726) (lf 97318390276241) (lf 97318390276241)) (lf 132506252353743) (lf 139104127393965) (lf 3424597))))) (node (node (node (node (node (lf 1106053) (lf 3408215) (lf 1106053) (lf 1106053)) (node (lf 132504104607913) (lf 131956428636256) (lf 132504104607913) (lf 132504104607913)) (lf 114912724066449) (lf 1957999)) (node (node (lf 936845489248256140) (lf 3408255) (lf 936845489248256140) (lf 936845489248256140)) (lf 68723570810925) (lf 136904298930377) (lf 16980549845)) (node (node (lf 846763051944411276) (lf 12885426211) (lf 846763051944411276) (lf 846763051944411276)) (lf 46734143692805) (lf 69825364451415) (lf 141304358985967)) (node (node (lf 15637749925) (lf 13087801408) (lf 15637749925) (lf 15637749925)) (lf 12175328519692063703106) (lf 131407143297191) (lf 3211559))) (node (node (node (lf 11074084997) (lf 3195235) (lf 11074084997) (lf 11074084997)) (node (lf 1387141674136125460) (lf 16108052592) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 14430150867) (lf 140203773452495)) (node (node (lf 46732801122323) (lf 125353990062096) (lf 46732801122323) (lf 46732801122323)) (lf 7084401006900703232156) (lf 16846119067) (lf 16712130793)) (node (node (lf 6509813777) (lf 12215189558) (lf 6509813777) (lf 6509813777)) (lf 8412670172895966150788) (lf 1144037465621479630) (lf 141304358904033)) (node (node (lf 4094009381) (lf 14228676692) (lf 4094009381) (lf 4094009381)) (lf 7315628109) (lf 132506789404873) (lf 3506485))) (node (node (node (lf 11208351879) (lf 3178861) (lf 11208351879) (lf 11208351879)) (lf 16711606453) (lf 119311307415701) (lf 132507192107217)) (node (node (lf 3691175955) (lf 123155772080156) (lf 3691175955) (lf 3691175955)) (lf 69823216672799) (lf 68725718491165) (lf 16980599003)) (node (node (lf 1859747) (lf 100067638165556) (lf 1859747) (lf 1859747)) (lf 118210990497927) (lf 6913040483) (lf 3187075)) (node (node (lf 3154436111) (lf 117661166649416) (lf 3154436111) (lf 3154436111)) (lf 6375989319) (lf 893035) (lf 3408193))) (node (node (node (lf 110512261177481) (lf 3473779) (lf 110512261177481) (lf 110512261177481)) (lf 12685107355) (lf 135804653068439) (lf 2056437)) (node (node (lf 188425) (lf 13422362654) (lf 188425) (lf 188425)) (lf 12953575613) (lf 139103322218653) (lf 141304224768237)) (node (node (lf 56628540137479) (lf 105565330604086) (lf 56628540137479) (lf 56628540137479)) (lf 12101532530700077006856) (lf 9003074085041039229124) (lf 3522835)) (node (node (lf 62126769446959) (lf 16644735060) (lf 62126769446959) (lf 62126769446959)) (lf 53331750412361) (lf 110016382146554406048989228) (lf 3490121)))) (node (node (node (node (lf 1204359) (lf 3539287) (lf 1204359) (lf 1204359)) (node (lf 3959857203) (lf 126459138850916) (lf 3959857203) (lf 3959857203)) (lf 132506252353737) (lf 69826572574799)) (node (node (lf 82814444134824463330082835) (lf 3539327) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 106115557187741) (lf 6376104027) (lf 16443416757)) (node (node (lf 990895282651824268) (lf 13423108168) (lf 990895282651824268) (lf 990895282651824268)) (lf 97926090784102505085681668) (lf 52232641437727) (lf 9445881521099734106302)) (node (node (lf 483375) (lf 123158187999296) (lf 483375) (lf 483375)) (lf 1925325) (lf 9076843046387410583718) (lf 3195179))) (node (node (node (lf 11074183301) (lf 3375461) (lf 11074183301) (lf 11074183301)) (node (lf 12685058197) (lf 16913358972) (lf 12685058197) (lf 12685058197)) (lf 14430134419) (lf 9372026984762366017742)) (node (node (lf 5704425477) (lf 139647641436176) (lf 5704425477) (lf 5704425477)) (lf 35738356244535) (lf 68725987057755) (lf 16712114393)) (node (node (lf 794653) (lf 13423149128) (lf 794653) (lf 794653)) (lf 56630687899719) (lf 6510321745) (lf 141304224751841)) (node (node (lf 11879686309) (lf 15033983072) (lf 11879686309) (lf 11879686309)) (lf 15906513101) (lf 128108608430249) (lf 3424567))) (node (node (node (lf 13356032135) (lf 3244399) (lf 13356032135) (lf 13356032135)) (lf 12953493673) (lf 9002984002601856041108) (lf 9445818464107210014896)) (node (node (lf 3691175943) (lf 15771861020) (lf 3691175943) (lf 3691175943)) (lf 140200686117047) (lf 105181121531399715324264476) (lf 16846119099)) (node (node (lf 10773348923200854310916) (lf 109963242962996) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 7896134315035445444742) (lf 1876069) (lf 3293443)) (node (node (lf 7449468943) (lf 13422649416) (lf 7449468943) (lf 7449468943)) (lf 7449731087) (lf 1941739) (lf 3260741))) (node (node (node (lf 86321394720901) (lf 3449251) (lf 86321394720901) (lf 86321394720901)) (lf 16845889723) (lf 9076770979996205891734) (lf 2023651)) (node (node (lf 10404369013426501156891) (lf 15301640222) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 565315) (lf 139103053652125) (lf 9445872513900345131196)) (node (node (lf 127005338443943) (lf 116560447045686) (lf 127005338443943) (lf 127005338443943)) (lf 119311039013063) (lf 9003074083391570215076) (lf 3490073)) (node (node (lf 11216124826914795126800) (lf 125358687682646) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 62128917192781) (lf 132507057823917) (lf 3260747)))) (node (node (node (node (lf 1597587) (lf 3342685) (lf 1597587) (lf 1597587)) (node (lf 12148170899) (lf 16644866148) (lf 12148170899) (lf 12148170899)) (lf 8265082710607389065360) (lf 110620845065368920025317422)) (node (node (lf 14161191059) (lf 98965710602256) (lf 14161191059) (lf 14161191059)) (lf 106115557138589) (lf 6376087579) (lf 16712130743)) (node (node (lf 86441664369572064459407374) (lf 15436374118) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 125907840344261) (lf 123710025195735) (lf 9408965512754617893054)) (node (node (lf 1925293) (lf 15772155968) (lf 1925293) (lf 1925293)) (lf 1794243) (lf 57731273498697) (lf 3326251))) (node (node (node (lf 2617319431) (lf 3506533) (lf 2617319431) (lf 2617319431)) (node (lf 1396149973036711974) (lf 138554572243056) (lf 1396149973036711974) (lf 1396149973036711974)) (lf 51132995624981) (lf 1974385)) (node (node (lf 117108525670547) (lf 98966515908636) (lf 117108525670547) (lf 117108525670547)) (lf 69823350956087) (lf 53332555767885) (lf 9445854497302812360920)) (node (node (lf 794689) (lf 15302197348) (lf 794689) (lf 794689)) (lf 47834057990151) (lf 141302345441489) (lf 141304224555201)) (node (node (lf 15906218149) (lf 1925187) (lf 15906218149) (lf 15906218149)) (lf 13758931085) (lf 136904835899593) (lf 3359035))) (node (node (node (lf 4899086345) (lf 3408241) (lf 4899086345) (lf 4899086345)) (lf 105565331554472) (lf 52232641470535) (lf 1007715)) (node (node (lf 47832446984211) (lf 286750) (lf 47832446984211) (lf 47832446984211)) (lf 864796144299327662) (lf 139103053766869) (lf 68727732019261)) (node (node (lf 125905424130181) (lf 125356405981236) (lf 125905424130181) (lf 125905424130181)) (lf 44535120453701) (lf 57731139018789) (lf 3449251)) (node (node (lf 12819226791) (lf 139651399532616) (lf 12819226791) (lf 12819226791)) (lf 16040730831) (lf 1941613) (lf 3211591))) (node (node (node (lf 112711552966797) (lf 3391869) (lf 112711552966797) (lf 112711552966797)) (lf 35738222026805) (lf 119311441764553) (lf 2056371)) (node (node (lf 102265051635858) (lf 16107044894) (lf 102265051635858) (lf 102265051635858)) (lf 1614019) (lf 9298167940976408625308) (lf 9445872510601273245884)) (node (node (lf 127005338427527) (lf 126456051843126) (lf 127005338427527) (lf 127005338427527)) (lf 8560262142083443769540) (lf 57731273252903) (lf 3326235)) (node (node (lf 106114751783057) (lf 131955757547606) (lf 106114751783057) (lf 106114751783057)) (lf 101553310987325458780586000) (lf 139104127590605) (lf 3178833)))) (node (node (node (node (lf 2483200005) (lf 3375457) (lf 2483200005) (lf 2483200005)) (node (lf 33538661834789) (lf 16644882534) (lf 33538661834789) (lf 33538661834789)) (lf 6107603027) (lf 132507192058031)) (node (node (lf 14161240211) (lf 109960827043856) (lf 14161240211) (lf 14161240211)) (lf 139101174472861) (lf 14967070931) (lf 16577781975)) (node (node (lf 253969) (lf 2031779) (lf 253969) (lf 253969)) (lf 125908377247941) (lf 140202833862863) (lf 141304359002305)) (node (node (lf 1925307) (lf 139650862661696) (lf 1925307) (lf 1925307)) (lf 6241787981) (lf 136904835916005) (lf 3375413))) (node (node (node (lf 10134560903) (lf 3424615) (lf 10134560903) (lf 10134560903)) (node (lf 12282388647) (lf 139654889193596) (lf 12282388647) (lf 12282388647)) (lf 1531270608053633044) (lf 13577312605488510992432)) (node (node (lf 117110136283269) (lf 13087506460) (lf 117110136283269) (lf 117110136283269)) (lf 69823216705591) (lf 68725987057693) (lf 8389615675)) (node (node (lf 811043) (lf 16107503728) (lf 811043) (lf 811043)) (lf 118211393167559) (lf 1153045214564942032) (lf 141303419248833)) (node (node (lf 3288719399) (lf 16912449603) (lf 3288719399) (lf 3288719399)) (lf 1695823) (lf 136905372803241) (lf 3211583))) (node (node (node (lf 110512261111943) (lf 3506545) (lf 110512261111943) (lf 110512261111943)) (lf 4228358203) (lf 1540278906820018198) (lf 811059)) (node (node (lf 118209782145171) (lf 12214255646) (lf 118209782145171) (lf 118209782145171)) (lf 4362592317) (lf 139103322218709) (lf 1711436586065690684)) (node (node (lf 8412490009117514285188) (lf 131953475846196) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12101424440460528091144) (lf 13134550210374361710628) (lf 3383707)) (node (node (lf 16040583343) (lf 126458065109076) (lf 16040583343) (lf 16040583343)) (lf 13893165199) (lf 68727060930637) (lf 3375433))) (node (node (node (lf 1187857) (lf 3506557) (lf 1187857) (lf 1187857)) (lf 35738221977629) (lf 136903762043081) (lf 16712114405)) (node (node (lf 119859250946194) (lf 1376291) (lf 119859250946194) (lf 119859250946194)) (lf 1613893) (lf 69825498701911) (lf 1720444884832075838)) (node (node (lf 11342766217) (lf 16644489270) (lf 11342766217) (lf 11342766217)) (lf 8560262142083443769480) (lf 13208364209916567142438) (lf 3293473)) (node (node (lf 132503030833321) (lf 125359358771296) (lf 132503030833321) (lf 132503030833321)) (lf 123709085573265) (lf 9298240007368016167116) (lf 3473749))))) (node (node (node (node (node (lf 1204357) (lf 3424599) (lf 1204357) (lf 1204357)) (node (lf 132503030800529) (lf 16644833376) (lf 132503030800529) (lf 132503030800529)) (lf 132506252353741) (lf 69826572574823)) (node (node (lf 936845489248256136) (lf 3441023) (lf 936845489248256136) (lf 936845489248256136)) (lf 68723570810909) (lf 1008925627905638600) (lf 16980549813)) (node (node (lf 990878240020267148) (lf 12886237248) (lf 990878240020267148) (lf 990878240020267148)) (lf 55530236715013) (lf 52232909938719) (lf 141304358887647)) (node (node (lf 11879653513) (lf 109964048269376) (lf 11879653513) (lf 11879653513)) (lf 1695949) (lf 9076870068535266394310) (lf 3227943))) (node (node (node (lf 13221568645) (lf 3228003) (lf 13221568645) (lf 13221568645)) (node (lf 1387137825643986964) (lf 2031723) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 14698586323) (lf 140203773452463)) (node (node (lf 3557007381) (lf 126453501706256) (lf 3557007381) (lf 3557007381)) (lf 9298023808194401697948) (lf 9224371956933029675162) (lf 16712130777)) (node (node (lf 6510092319) (lf 12886278208) (lf 6510092319) (lf 6510092319)) (lf 1630279) (lf 1144036915530088654) (lf 141304358904001)) (node (node (lf 7315234853) (lf 14362001475) (lf 7315234853) (lf 7315234853)) (lf 7315496973) (lf 132506789404841) (lf 3522869))) (node (node (node (lf 13355835527) (lf 3309933) (lf 13355835527) (lf 13355835527)) (lf 12953510057) (lf 9003002018649834406084) (lf 141303419363537)) (node (node (lf 5838659603) (lf 125354795368476) (lf 5838659603) (lf 5838659603)) (lf 69823216607263) (lf 105180088500219139439820828) (lf 16980598971)) (node (node (lf 1351717) (lf 105565196386356) (lf 1351717) (lf 1351717)) (lf 127007083520135) (lf 106993846205060452603936802) (lf 3195139)) (node (node (lf 7449468967) (lf 123158724870216) (lf 7449468967) (lf 7449468967)) (lf 7449731143) (lf 909419) (lf 3522881))) (node (node (node (lf 756683911430455428) (lf 3506547) (lf 756683911430455428) (lf 756683911430455428)) (lf 16845873339) (lf 9076798002144061571270) (lf 2007267)) (node (node (lf 172041) (lf 14227767326) (lf 172041) (lf 172041)) (lf 17248559295) (lf 139103053717709) (lf 141304224768221)) (node (node (lf 10846928735012479320070) (lf 12214362166) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 114912455614661) (lf 9003074085041039229092) (lf 3375385)) (node (node (lf 62126769446957) (lf 138552693194836) (lf 62126769446957) (lf 62126769446957)) (lf 62127843434569) (lf 110016824881924623630434348) (lf 3162443)))) (node (node (node (node (lf 1335431) (lf 3178845) (lf 1335431) (lf 1335431)) (node (lf 3557187603) (lf 15301697636) (lf 3557187603) (lf 3557187603)) (lf 123709085524113) (lf 69826572574767)) (node (node (lf 10134659219) (lf 85771570872336) (lf 10134659219) (lf 10134659219)) (lf 139101174472891) (lf 6241869907) (lf 17114800375)) (node (node (lf 2080595991) (lf 14228414548) (lf 2080595991) (lf 2080595991)) (lf 97926681079912863791333380) (lf 69825364418591) (lf 9445881521099733975230)) (node (node (lf 10994736881380318609442) (lf 125357211287616) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 1695939) (lf 9076870068535266164902) (lf 3244331))) (node (node (node (lf 13221666949) (lf 3391845) (lf 13221666949) (lf 13221666949)) (node (lf 9002857884217955877012) (lf 17046683755) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 14698569875) (lf 8855513644349823500462)) (node (node (lf 5704687637) (lf 10469228572) (lf 5704687637) (lf 5704687637)) (lf 69823350956091) (lf 68725718605909) (lf 17249018089)) (node (node (lf 6509797393) (lf 14228455508) (lf 6509797393) (lf 6509797393)) (lf 47833655336967) (lf 1585320401457348688) (lf 141304224751809)) (node (node (lf 15906250925) (lf 15301640259) (lf 15906250925) (lf 15906250925)) (lf 14027432077) (lf 136905372803301) (lf 3473719))) (node (node (node (lf 1122313) (lf 3285391) (lf 1122313) (lf 1122313)) (lf 16711688373) (lf 9003002017000365523092) (lf 8892402629997261095088)) (node (node (lf 5838659591) (lf 131951865233436) (lf 5838659591) (lf 5838659591)) (lf 140200686117039) (lf 123709890978005) (lf 9372081034554964132026)) (node (node (lf 99517413531813) (lf 116560312827956) (lf 99517413531813) (lf 99517413531813)) (lf 8486430125394151096454) (lf 59930162520101) (lf 3326211)) (node (node (lf 91277957943850287122137102) (lf 15772221512) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 100949364644900102929432590) (lf 1958123) (lf 3293509))) (node (node (node (lf 95118293082253) (lf 3187075) (lf 95118293082253) (lf 95118293082253)) (lf 12550824091) (lf 9076798002144061472918) (lf 2023635)) (node (node (lf 10404369013426366930962) (lf 15435874334) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 581699) (lf 8265136760400524181660) (lf 9445872513900345000124)) (node (node (lf 127005875314855) (lf 117659958689846) (lf 127005875314855) (lf 127005875314855)) (lf 114912455614601) (lf 9003074085041038983332) (lf 3522841)) (node (node (lf 106114751783081) (lf 126458199326806) (lf 106114751783081) (lf 106114751783081)) (lf 62128917192777) (lf 139104396091597) (lf 3293515)))) (node (node (node (node (lf 873787397950718084) (lf 3211615) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12550824083) (lf 139653278580836) (lf 12550824083) (lf 12550824083)) (lf 8855378520966094717072) (lf 110621361574202983892762670)) (node (node (lf 10403111059) (lf 100065222246416) (lf 10403111059) (lf 10403111059)) (lf 139101174472885) (lf 14967087323) (lf 17114783975)) (node (node (lf 253981) (lf 1925283) (lf 253981) (lf 253981)) (lf 125908377215173) (lf 140202833862875) (lf 141304359002361)) (node (node (lf 1532079) (lf 131954281152576) (lf 1532079) (lf 1532079)) (lf 1053962173398220994) (lf 62129454243913) (lf 3457327))) (node (node (node (lf 4764803079) (lf 3539301) (lf 4764803079) (lf 4764803079)) (node (lf 1396149973036711958) (lf 139654083887216) (lf 1396149973036711958) (lf 1396149973036711958)) (lf 51132995510293) (lf 62129856946257)) (node (node (lf 117110136283283) (lf 100066027552796) (lf 117110136283283) (lf 117110136283283)) (lf 69823350956079) (lf 68725987057749) (lf 2056315)) (node (node (lf 10625756967207314882576) (lf 15436415078) (lf 10625756967207314882576) (lf 10625756967207314882576)) (lf 56630687883271) (lf 9445746397716005191888) (lf 141303956250849)) (node (node (lf 15906349229) (lf 16107044931) (lf 15906349229) (lf 15906349229)) (lf 15906611405) (lf 136904835899561) (lf 3391803))) (node (node (node (lf 9740205138888510980100) (lf 3441009) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 136352328237236) (lf 52232641372183) (lf 1007699)) (node (node (lf 47830836371463) (lf 1335326) (lf 47830836371463) (lf 47830836371463)) (lf 1144019321196298414) (lf 121510733455517) (lf 68727731888189)) (node (node (lf 125906229502117) (lf 126455917625396) (lf 125906229502117) (lf 125906229502117)) (lf 40136939708425) (lf 59930162274341) (lf 3482023)) (node (node (lf 11745419407) (lf 117661971955796) (lf 11745419407) (lf 11745419407)) (lf 14027448463) (lf 68727060930661) (lf 3227975))) (node (node (node (lf 113809185431687) (lf 3416479) (lf 113809185431687) (lf 113809185431687)) (lf 68723839311931) (lf 136903762043093) (lf 1859795)) (node (node (lf 119857237680274) (lf 2031646) (lf 119857237680274) (lf 119857237680274)) (lf 1630403) (lf 1826911) (lf 2089087)) (node (node (lf 6715398561535624495238) (lf 12214689846) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 7969930299079227113608) (lf 13208364209916567371846) (lf 3490077)) (node (node (lf 132504104607919) (lf 16644751446) (lf 132504104607919) (lf 132504104607919)) (lf 123709085573321) (lf 139104127590573) (lf 3375445)))) (node (node (node (node (lf 4630683653) (lf 3408225) (lf 4630683653) (lf 4630683653)) (node (lf 29140480991253) (lf 138553901154406) (lf 29140480991253) (lf 29140480991253)) (lf 5704933395) (lf 140203907735759)) (node (node (lf 1220629) (lf 116557896908816) (lf 1220629) (lf 1220629)) (lf 139100905971885) (lf 16846151899) (lf 16577781943)) (node (node (lf 532511) (lf 16912769148) (lf 532511) (lf 532511)) (lf 125908377182341) (lf 140202699612375) (lf 141304358969585)) (node (node (lf 1053944579064430754) (lf 13422362691) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 7315529805) (lf 128108608659657) (lf 3391797))) (node (node (node (lf 11208302727) (lf 3457383) (lf 11208302727) (lf 11208302727)) (lf 12819292327) (lf 12544200348022960848916) (lf 13577312605488242360368)) (node (node (lf 810733704834072708) (lf 109961632350236) (lf 810733704834072708) (lf 810733704834072708)) (lf 69823216705567) (lf 68725718556749) (lf 8523833435)) (node (node (lf 1351843) (lf 2031784) (lf 1351843) (lf 1351843)) (lf 127007486189767) (lf 1153045214564909264) (lf 9482770506747171700928)) (node (node (lf 4228259887) (lf 16913031292) (lf 4228259887) (lf 4228259887)) (lf 5436465223) (lf 132506789159081) (lf 3277119))) (node (node (node (lf 92918464454789) (lf 3539313) (lf 92918464454789) (lf 92918464454789)) (lf 4228341787) (lf 1540282755446259734) (lf 679987)) (node (node (lf 118209782145159) (lf 12885426206) (lf 118209782145159) (lf 118209782145159)) (lf 4362592305) (lf 123709890928797) (lf 1711436586065559612)) (node (node (lf 8412526040113556504708) (lf 16644472884) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 99135754491495030974873608) (lf 13134568226422339960868) (lf 3227913)) (node (node (lf 16040452239) (lf 14227955796) (lf 16040452239) (lf 16040452239)) (lf 16040845519) (lf 68727060930605) (lf 3408201))) (node (node (node (lf 792713258540826760) (lf 3539325) (lf 792713258540826760) (lf 792713258540826760)) (lf 68723839311925) (lf 123709622493385) (lf 16712114389)) (node (node (lf 1286173) (lf 1376419) (lf 1286173) (lf 1286173)) (lf 46734412161093) (lf 53332690001951) (lf 1720444884831944766)) (node (node (lf 11879653541) (lf 138550679928886) (lf 11879653541) (lf 11879653541)) (lf 8560262142083443753096) (lf 131407277777095) (lf 3178789)) (node (node (lf 106114751766673) (lf 126458870415456) (lf 106114751766673) (lf 106114751766673)) (lf 132505178595473) (lf 8855504637150434525356) (lf 3490133))))) (node (node (node (node (node (lf 1335429) (lf 3473751) (lf 1335429) (lf 1335429)) (node (lf 132504104607889) (lf 138553498501216) (lf 132504104607889) (lf 132504104607889)) (lf 123709085556881) (lf 62129856897103)) (node (node (lf 936845489248239752) (lf 3473791) (lf 936845489248239752) (lf 936845489248239752)) (lf 95507501207548606221221916) (lf 1117012018962530504) (lf 16443547861)) (node (node (lf 990895282651873428) (lf 1335363) (lf 990895282651873428) (lf 990895282651873428)) (lf 55531042086981) (lf 69825364451359) (lf 140203773386943)) (node (node (lf 15637815465) (lf 116561118134336) (lf 15637815465) (lf 15637815465)) (lf 1679555) (lf 9076870068535266394278) (lf 3309863))) (node (node (node (lf 11074117765) (lf 3309923) (lf 11074117765) (lf 11074117765)) (node (lf 1387141674136010772) (lf 2031851) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 14295916691) (lf 131407143362735)) (node (node (lf 5704491029) (lf 15771762704) (lf 5704491029) (lf 5704491029)) (lf 9298023808193998979228) (lf 1810525) (lf 17249018101)) (node (node (lf 237585) (lf 1376323) (lf 237585) (lf 237585)) (lf 47834058006599) (lf 1843297) (lf 141304358772929)) (node (node (lf 7315365933) (lf 14362894422) (lf 7315365933) (lf 7315365933)) (lf 14027432133) (lf 136904835915977) (lf 3359031))) (node (node (node (lf 11208417415) (lf 3162479) (lf 11208417415) (lf 11208417415)) (lf 16711688375) (lf 8117540287063797563540) (lf 141303419347153)) (node (node (lf 3691241495) (lf 126454307012636) (lf 3691241495) (lf 3691241495)) (lf 96114251527134608856825886) (lf 105181121531399715726983196) (lf 17114816731)) (node (node (lf 55528894341157) (lf 12080144436) (lf 55528894341157) (lf 55528894341157)) (lf 127008023109831) (lf 15504023779) (lf 3227907)) (node (node (lf 4228243471) (lf 125357748158536) (lf 4228243471) (lf 4228243471)) (lf 5302181903) (lf 876643) (lf 3547567))) (node (node (node (lf 900812293645844612) (lf 3539315) (lf 900812293645844612) (lf 900812293645844612)) (lf 12819325107) (lf 8191327264458147414166) (lf 2007251)) (node (node (lf 153933104447496) (lf 14362001438) (lf 153933104447496) (lf 153933104447496)) (lf 1153027620231151792) (lf 121510330736797) (lf 141304224653533)) (node (node (lf 10847144907794593103878) (lf 13087719478) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 119310502125765) (lf 8707908163813707907236) (lf 3408153)) (node (node (lf 62126769446929) (lf 139652204838996) (lf 62126769446929) (lf 62126769446929)) (lf 62128917192783) (lf 139104396091621) (lf 3195211)))) (node (node (node (node (lf 1597575) (lf 3277149) (lf 1597575) (lf 1597575)) (node (lf 3959873587) (lf 15772450916) (lf 3959873587) (lf 3959873587)) (lf 132505178546321) (lf 69826438291535)) (node (node (lf 10403094675) (lf 9663922192) (lf 10403094675) (lf 10403094675)) (lf 139100906021045) (lf 8255152219) (lf 16712130791)) (node (node (lf 4228112411) (lf 14362632278) (lf 4228112411) (lf 4228112411)) (lf 97926681115943859833552900) (lf 69825364353055) (lf 9445881521099197104318)) (node (node (lf 1433773) (lf 126456722931776) (lf 1433773) (lf 1433773)) (lf 1794255) (lf 1908841) (lf 3260715))) (node (node (node (lf 13221798021) (lf 3424613) (lf 13221798021) (lf 13221798021)) (node (lf 1499191) (lf 17047576702) (lf 1499191) (lf 1499191)) (lf 8043744303020015894674) (lf 9372026984762365821102)) (node (node (lf 46732801187861) (lf 10940022812) (lf 46732801187861) (lf 46732801187861)) (lf 35738356211759) (lf 51133398294557) (lf 17249018073)) (node (node (lf 532497) (lf 14362673238) (lf 532497) (lf 532497)) (lf 56629748359175) (lf 123710025179345) (lf 141304224686305)) (node (node (lf 12684992677) (lf 15435874371) (lf 12684992677) (lf 12684992677)) (lf 14832738501) (lf 132506789388489) (lf 3506487))) (node (node (node (lf 4899020807) (lf 3342703) (lf 4899020807) (lf 4899020807)) (lf 16711590057) (lf 9003002018649834291348) (lf 9445818464106941382832)) (node (node (lf 5838921751) (lf 16644276252) (lf 5838921751) (lf 5838921751)) (lf 140200551866551) (lf 139103322218715) (lf 2072701)) (node (node (lf 125905692598437) (lf 117659824472116) (lf 125905692598437) (lf 125905692598437)) (lf 8486466157489704943750) (lf 55531981545509) (lf 3350935)) (node (node (lf 11879702695) (lf 131954818023496) (lf 11879702695) (lf 11879702695)) (lf 14027448519) (lf 1925347) (lf 3342661))) (node (node (node (lf 112710479126669) (lf 3219847) (lf 112710479126669) (lf 112710479126669)) (lf 16845856923) (lf 9076798001593970114710) (lf 2056419)) (node (node (lf 10404369013426501148690) (lf 876574) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 680003) (lf 9298167940976811344028) (lf 9445872513899808129212)) (node (node (lf 127004935774343) (lf 123157516910646) (lf 127004935774343) (lf 127004935774343)) (lf 119311039013061) (lf 1892455) (lf 3195163)) (node (node (lf 97318524493969) (lf 14362173526) (lf 97318524493969) (lf 97318524493969)) (lf 53331750363153) (lf 139104396091565) (lf 3342667)))) (node (node (node (node (lf 2483101701) (lf 3244383) (lf 2483101701) (lf 2483101701)) (node (lf 6863008549520194945170) (lf 15772467302) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1728595) (lf 140203907735783)) (node (node (lf 12013723795) (lf 105562780467216) (lf 12013723795) (lf 12013723795)) (lf 106115557073053) (lf 16846135515) (lf 17114783959)) (node (node (lf 4362330141) (lf 16107462768) (lf 4362330141) (lf 4362330141)) (lf 117111478853765) (lf 123710025162959) (lf 141304359002353)) (node (node (lf 1925295) (lf 16644571200) (lf 1925295) (lf 1925295)) (lf 1679437) (lf 62129454227529) (lf 3178801))) (node (node (node (lf 4765048839) (lf 3359079) (lf 4765048839) (lf 4765048839)) (node (lf 1396146124410372118) (lf 16913465468) (lf 1396146124410372118) (lf 1396146124410372118)) (lf 1531274456545771588) (lf 62129856946225)) (node (node (lf 117108525670533) (lf 105563585773596) (lf 117108525670533) (lf 117108525670533)) (lf 69823350956063) (lf 53332555767837) (lf 8523849851)) (node (node (lf 303139) (lf 1376363) (lf 303139) (lf 303139)) (lf 98530627489893313900199942) (lf 1013431976714764496) (lf 141303956250817)) (node (node (lf 15906218125) (lf 2031683) (lf 15906218125) (lf 15906218125)) (lf 15906480269) (lf 128108474212521) (lf 3178813))) (node (node (node (lf 92918464454791) (lf 3457393) (lf 92918464454791) (lf 92918464454791)) (lf 136351657132200) (lf 1540282755446358086) (lf 1007667)) (node (node (lf 47832447049751) (lf 1376286) (lf 47832447049751) (lf 47832447049751)) (lf 1581121) (lf 139103053766813) (lf 68726792364093)) (node (node (lf 125906229436549) (lf 12080472116) (lf 125906229436549) (lf 125906229436549)) (lf 57729259986953) (lf 13134568226422340206660) (lf 3514795)) (node (node (lf 16040452263) (lf 123159530176596) (lf 16040452263) (lf 16040452263)) (lf 14966972615) (lf 62129722662989) (lf 3293511))) (node (node (node (lf 113811198713999) (lf 3441021) (lf 113811198713999) (lf 113811198713999)) (lf 68723570860085) (lf 123709622509769) (lf 9224480056518695862450)) (node (node (lf 119859250954395) (lf 16912449566) (lf 119859250954395) (lf 119859250954395)) (lf 1728707) (lf 53332690034775) (lf 69827243532351)) (node (node (lf 11342766245) (lf 15772074038) (lf 11342766245) (lf 11342766245)) (lf 8560226109437932765320) (lf 13208364209916567371814) (lf 3490079)) (node (node (lf 106114751766697) (lf 138552827412566) (lf 106114751766697) (lf 106114751766697)) (lf 132505178595529) (lf 130307497500845) (lf 3391829)))) (node (node (node (node (lf 4630814725) (lf 3514795) (lf 4630814725) (lf 4630814725)) (node (lf 33538661720085) (lf 139653412798566) (lf 33538661720085) (lf 33538661720085)) (lf 6107619411) (lf 140203907735727)) (node (node (lf 3556941843) (lf 117657408552976) (lf 3556941843) (lf 3556941843)) (lf 139100905971869) (lf 14967070875) (lf 16577650871)) (node (node (lf 794655) (lf 17046986878) (lf 794655) (lf 794655)) (lf 7822338331541218279556) (lf 140202699579599) (lf 141304358969569)) (node (node (lf 3288703013) (lf 13423370312) (lf 3288703013) (lf 3288703013)) (lf 6241755205) (lf 128108608659625) (lf 3424565))) (node (node (node (lf 13355786375) (lf 3506535) (lf 13355786375) (lf 13355786375)) (lf 12819292311) (lf 1531274456545656852) (lf 13577312604388730732592)) (node (node (lf 954862087049461892) (lf 116558702215196) (lf 954862087049461892) (lf 954862087049461892)) (lf 34638307647519) (lf 51132995575837) (lf 8523833403)) (node (node (lf 1368227) (lf 16912810108) (lf 1368227) (lf 1368227)) (lf 113812943986823) (lf 1153045214430691536) (lf 9482770506746634698944)) (node (node (lf 7449485359) (lf 17046683715) (lf 7449485359) (lf 7449485359)) (lf 6376005711) (lf 136904835670185) (lf 3350935))) (node (node (node (lf 110510650499205) (lf 3359091) (lf 110510650499205) (lf 110510650499205)) (lf 94905178124558541550665754) (lf 12617996332616565440534) (lf 1666398938913718322)) (node (node (lf 100065692762246) (lf 548894) (lf 100065692762246) (lf 100065692762246)) (lf 4362575921) (lf 139103322218701) (lf 14020088513050138345532)) (node (node (lf 1368103) (lf 138550545711156) (lf 1368103) (lf 1368103)) (lf 12101532526851584983048) (lf 130307766132933) (lf 3244301)) (node (node (lf 8781505959783715618958) (lf 15772319828) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 16040714383) (lf 68726792429645) (lf 3424585))) (node (node (node (lf 936828446616682632) (lf 3359103) (lf 936828446616682632) (lf 936828446616682632)) (lf 68723839311917) (lf 136904298930389) (lf 16712114357)) (node (node (lf 6241624093) (lf 12080930868) (lf 6241624093) (lf 6241624093)) (lf 55530505183301) (lf 69825498701903) (lf 1720444884026638398)) (node (node (lf 97318121808009) (lf 139650191573046) (lf 97318121808009) (lf 97318121808009)) (lf 745549) (lf 128108608413863) (lf 3227941)) (node (node (lf 132504104607917) (lf 15033262176) (lf 132504104607917) (lf 132504104607917)) (lf 123709085556937) (lf 9298240007368015970476) (lf 3539285))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bf251ec32b08ad 0x29061618a3f8d6e 0x40a521c41908b1 0x10da0d8c1af0362) (w 0x672522c6d90caa 0x1bf2164c2c9059a 0x1c9c29f4a478caa 0x20b643a882c9493)) (q (w 0x198c3774a4b90a6 0x13f422e46ef8de6 0x293605682228de7 0x147c2324a4f8412) (w 0x22044004a518d2e 0x117452ac7db14a7 0x296644087a694af 0x290252dc2350eca))) (q (q (w 0x21d44394a5d8a02 0x159c332856c94bf 0x1d0c3be814a8acf 0x1bea2b6c0010e82) (w 0x19c43844a618c0a 0xb41904a638cda 0x1ba422284490bce 0x299621286830d86)) (q (w 0x42c533c26301f5 0x195c11a4105820a 0x22143d786fd14d3 0x201440487530eae) (w 0x29b632e845894d7 0x112401680b30029 0x14541ca4a6f888a 0x199c2234a718a36)))) (q (q (q (w 0x19c42244447889e 0x8d2227c6830dd2 0x29d606b8a738412 0x29de34186c10dd1) (w 0x11a253cc4190871 0x1a6c1a64a7b8d2e 0x21fa53ec46708d2 0x2a064388a7f9102)) (q (w 0x35c2868a6b08b1 0x19b42364a838832 0x145c19d846788ce 0x2ec18b844a88db) (w 0x2a1e52f8852950b 0x88a544c6390db2 0x3243794a8b814a 0x1cb4395898a8de7))) (q (q (w 0x281c39c8998951b 0x19a43744a8f951a 0x2a4e2a185749523 0x25744a584811299) (w 0x26142408986952b 0x1c6c3764a97932e 0x22043fa4a998d82 0x217c32f4a9b9002)) (q (w 0x21d43e14a9d8eb6 0x1c8438a8998953f 0x28ec396899a9543 0x21bc3f34aa19542) (w 0x2a9636086ec9547 0x2a9e14a86851531 0x1aca554ca9b0875 0x19f43594aab8cf2))))) (q (q (q (q (w 0x2abe38a86b2955b 0x281c502868f0b4e 0x2ac64fe8a09138a 0x265a559c86b0f3d) (w 0x2a8451b8a390e36 0x20f442c8806956b 0x2ae652c879a956f 0x207455dc8750fed)) (q (w 0x265c2da898c957b 0x16dc2b14abf924a 0x2b0e1a0858a9583 0x11aa54fca9f0f39) (w 0x21ac3fc4ac58682 0x1d5c3d18224958f 0x195437c4ac98ffa 0x1eda566c4571597))) (q (q (w 0xc4422247b790da 0x2b4635b86fa959f 0x672569c6c10dd5 0x4f40a68151141e) (w 0x2b5615986fc829b 0x1c645524ad78d6e 0x1dbe437876e95b3 0x67256dc88110e1)) (q (w 0x70c1194add83ee 0xc4422341c3838e 0x2b7e205853e838f 0x2142570c2090449) (w 0x2b9641b8ae39102 0x1dd2573c5e70ddd 0x1a0c4f147758eae 0x80c3254ae98cf2)))) (q (q (q (w 0x1e4440c87ec95d7 0x2b32576c18d0706 0x521e3c3c70796 0x9c437643cb8686) (w 0x1d3c3c94acd894e 0x199c2354793831a 0x2bc6211844895df 0x156a579ca4708ad)) (q (w 0x1a143764af58cb6 0x1b140ce4af7853e 0x2bee30286fe95f3 0x2bf627486830891) (w 0x2bfe26a84e70729 0x2c061bc83a706f5 0x52581c8750f39 0x1bba4dcc91b1372))) (q (q (w 0x1e8a582c4eb0bda 0x10ea583c7fd103e 0x21643fd4ac99592 0x156c21d8b099062) (w 0x139c05984469617 0xb3c0ce4b0d8622 0x2c3e40f87fc859f 0x1bba1e5c2f50795)) (q (w 0x220441b4b118ba6 0x2c5626f85349627 0x10ea58bc4d70729 0x1e440c64b198cba) (w 0x1a0c26d8ad88f23 0x2b8e571887e9637 0xcf41ca4b1d8df6 0x16ac1be837b075e)))))) (q (q (q (q (q (w 0x2c861ec8630963f 0xe52591c3b10c91 0xf5c592c495075e 0x1292593c53d0a7e) (w 0x1bfa078c42d01e2 0x291c22c4b298c06 0x8d43a887a8948f 0x238400a4b2b8f3a)) (q (w 0x65410b48e191aa 0x4fc128824d02ea 0x2ace5598876965b 0xa1436e8b2f8446) (w 0x29ba598c0a50976 0x21ac43b4aff95fe 0x2cd655986dc9667 0x2cde4b482491255))) (q (q (w 0x139c18880b7088d 0x10942138395002a 0x139c0e34b3995fe 0x2cf60b6892e9677) (w 0x2c962258b250891 0x8cc59fca5910e1 0x2d0635b82b30dba 0x279a5a1c2b30465)) (q (w 0x29f25a2c9870e42 0x5b44964b25964a 0x19dc3728448968f 0x2d2e18a85689693) (w 0x21f2365c6cb0ced 0x19741114b4d8eb2 0xb40468014969f 0x1274222844908d2)))) (q (q (q (w 0x2c925a8c423092e 0x94c59680970122 0x8ee211867d0476 0x5d439081950d99) (w 0x2122592c13f04a6 0x212630983831546 0xbd41a5842315fd 0x2bca551c04b027e)) (q (w 0x1d4c3ab88851012 0x13ec11987ab0f5e 0x21ac4024af38566 0x2d4e22b8b2d910a) (w 0x2bcc32b865d15aa 0x2d3436d4af389f6 0x1b043844b4d8f62 0x221443587aa96ab))) (q (q (w 0x2d5e37e82330f57 0x1e345acc8690e8d 0x6cc2ff4b5b8002 0x6725aec5630ad2) (w 0x1fa2147c28f053a 0xa761c1800116b2 0x2d663a888730db9 0x1fa25afc2090441)) (q (w 0x194c2ac4b6190d2 0x2d9627d845696c7 0x2d9e3fb88750fb9 0x17cc2b14b6986b2) (w 0x2db62f9856496d7 0x8ca5b7c65b0465 0xa840ce4b718412 0x13ac58b4b738522))))) (q (q (q (q (w 0x2dd60ea8078962f 0x1d325bbca590fb5 0x1b1c33b474d8e9e 0x9440c8873f042e) (w 0x10a418f80050bfe 0x1d3e127839516ba 0x1d3c1d881770ad1 0x2de609f852705ea)) (q (w 0x21c25bdc6590aad 0x207c4044b7d94a6 0x115c5c0c7af16ff 0x1b7416d8a3e9707) (w 0x1d6c3a98871110a 0x106422b8801100a 0x2dc25c2c4b50d6e 0x2bc21c4b878566))) (q (q (w 0x17e40ce44b7896e 0x1bb436186c5072a 0x2c5e58b8b730dde 0x2d5a5c4c6b70db9) (w 0x2d5e35b85010586 0x1b725c5c1450449 0x4cc4a24b8d90e2 0x93c5c8c251171f)) (q (w 0x2e5608f88d89727 0x4fc0e98b9302e9 0xc044c24b938096 0x10fc13e8b97931a) (w 0x1d6c3cd87f5149e 0x236a5ccc2330f4e 0x8245cc4b9b823e 0x57c1a082511736)))) (q (q (q (w 0x74c0ba82a9096a 0x2e4c056804b027e 0x1e9c1548b709733 0x236a5cdc7f50eb6) (w 0x2e6c4b68b9d8de6 0x2e6e3fa875b1002 0x9f45cfc2511311 0x1e9c3ad879b149e)) (q (w 0x197420c896d0466 0x12d41928b9b0872 0x1aca5cdc0ad0552 0x11845cc8ba18cf6) (w 0x74c0ba8b931736 0x12c0af813f0d1e 0x9444914b938afe 0x9444974b9992c6))) (q (q (w 0x2e8e13882e69737 0x2e964b885d512f1 0x14825d3c41908ad 0x198c36386b308c2) (w 0x1a3c1eb8b930e16 0x2e4e2c1857f0a4e 0x26325d4c1331329 0x1e9c5b84bab8266)) (q (w 0x2e3c5d6c8710eb6 0x17542b28baa975f 0x12d45d786d90ba6 0x2ebe09989629757) (w 0x17c41ca4bab9756 0xbd4327864b079e 0x2ec45d58ba89763 0x93c128817702f2))))))) (q (q (q (q (q (q (w 0xaa40e98175033a 0x198c35a86c70d92 0x2e4c38487110ba2 0x12c0af813f0d1e) (w 0x2e4e2c085830afe 0x158c4a9827d1319 0x1b6436e85d30baa 0x26240568a789757)) (q (w 0x1d4c3fc8133128a 0x2ece25a8bab10ee 0x2ecc5d485f10c91 0x1184242836706d6) (w 0x1b241ca86b3033a 0x174433186b50d8e 0x90c388870b07ae 0x149c17a823d048e))) (q (q (w 0x19221b3c431027e 0xd9a1b5c64f035a 0x15fc3478b9302e2 0xb4a1b3c5810b06) (w 0x74c11e817504a2 0xf5c38487110d92 0x19f435984810696 0x12c09f82f513aa)) (q (w 0x2e4e23087088be3 0x1c2c23086630d65 0x11d43594ba98e22 0x17c44728bb38cfa) (w 0x2e0422e45f1823e 0x29d45a3896a976b 0x1bcc40487570f5e 0x1c2c4a688e50552)))) (q (q (q (w 0x1a3c331867f0cfa 0x2ede3638520968f 0x2ee6388870b07ae 0x19dc1eb849b0a41) (w 0xb4c13582670e12 0x74c11e817504a2 0x17c42288b471772 0x4fc293868f064a)) (q (w 0x16042c1857f0096 0x19241b5860084cf 0x73c0bc817484d7 0x99e1b3826686d7) (w 0x26221b3c6c90339 0x17c6128849b8266 0x2cf45a3c13f02ea 0x2ee40b5892e9773))) (q (q (w 0x2e0411b4bb98096 0x33c104845d1777 0xc9427d8923177b 0x2ef25dfc9211282) (w 0x9345df4bc189f6 0x1b6a5e1c15f048e 0x4cc4924bc58bba 0x2f0e5dc8bc3178f)) (q (w 0x1b6a3f1c81f0fc5 0x2ef44a24bc98c6e 0x2f360998bcb92c6 0x13f447c4bcf89f6) (w 0x25fc4b08bbd17a3 0x93c1288bcf979e 0xc945dc8bc302da 0x4cc4c34bb982be))))) (q (q (q (q (w 0x1db25e9c2511787 0x2f4c496476d8eb2 0x1a3c5dc8bb317a7 0x23925dcc2670afe) (w 0xd044b44bd596ae 0x10fc20c830112da 0x2bac5d24bd78872 0x2f6e180843697b3)) (q (w 0x21da5eec0a71165 0x1b6421f8bdf958e 0x15942b485d305f6 0x2d1c1a0898497c3) (w 0x8dc21f80cf0602 0x1d6c3a987a70ff2 0x12c0af887110ee 0x192c4ca4b47896a))) (q (q (w 0x2d1c36c85d30baa 0x1adc0998be1131a 0x2b425a85810b06 0x10e25a3c2090afe) (w 0x1ff45f1c6dd0caa 0x1e8c3a9875710ee 0x9f45278be58f3e 0x12d45a38be79336)) (q (w 0x2e44056816b02da 0x5e40bb8251049e 0x21ec5878bd6968f 0x9f45f086dd12e2) (w 0x2d1c4bf89630d6e 0x12d42c0825102ee 0x93c5c880ad02da 0x2f5c4b84b478afe)))) (q (q (q (w 0x27bc1a089ca97af 0x1e340a5818d0602 0x1d1c3a187490efa 0xb0406580010e82) (w 0x7c5eb8bad046e 0x8941418277026e 0x197420c841d0446 0x1fe421f843905d6)) (q (w 0x1d6c3a987a70f3e 0x1d06056887110ee 0xd044c28aeb139d 0x15fc18085d511ce) (w 0x8245ab85d30b06 0x10e420c843f02be 0x23a1c4b5015a 0xbbc575c7490e8e))) (q (q (w 0x5240c6865f0f1a 0x30c06581370a9a 0x8cc11b82250582 0x1d5c3d3885f0f46) (w 0x1d0c3fa87fd0eb6 0x2b41048b5711d6 0x1b7413b82830266 0x5b43a086d90b86)) (q (w 0x1d0e35b84b502be 0x174c3a18bd912c5 0x1adc09987410db2 0x12d42c1857f02be) (w 0x9c4527474182da 0x25fc1288be68e87 0x2b45a3867b0e82 0x12d40b6824f1722)))))) (q (q (q (q (q (w 0x2d1e33d8be08e83 0x19743a987f90871 0x2f9436e822310ee 0x2eb633d85629723) (w 0x2f6621f8b6706b5 0x2ee413387411281 0x10e454d8b6497cf 0x74c0ba4be98832)) (q (w 0x74c0e782e697d7 0x2fbe1f0864897db 0x248c1048b5711ad 0x2e4413e8925048e) (w 0x57c0568be70d6e 0x99c5dc8741096a 0x193c1d5860097cf 0x9345e34bf18c96))) (q (q (w 0x1d045f3892117e7 0x239a133c2671772 0x254a3a0c4fb0a02 0x2e425dcc94b0602) (w 0x1b625f3c0ad04fa 0x2b44a143a18742 0x1ec63ac87b097eb 0x256a5fbc16b0339)) (q (w 0x254c4a285d50e6e 0x2fee39b892497f3 0x1e92570c0ad15c1 0x21dc36c47598eb2) (w 0x1cdc3fc8ba50ea6 0x197a5ebc96317ae 0x2f625fec2ef05e2 0x28444e3801f07da)))) (q (q (q (w 0x2ff400080170292 0x6343c687490e8e 0x32c06185c3026e 0x8dc36c8ae10582) (w 0x217c43b87a30466 0x1d6c3a987570f4e 0x8243fa87f90ffa 0x1adc5c882770506)) (q (w 0x271a3a3c4b5015a 0x6323a4c3090606 0x1f741ac485f96b6 0x21cc2cb83ed0ea2) (w 0x2ee439b86d912b6 0x12d44a5894517f2 0x1544071835e9297 0x261411b86d915c2))) (q (q (w 0x1e9c3ee88770f46 0x1d443a987570e6e 0x1fe43fe87470eb6 0x57c21f87f50fee) (w 0x252c10480ad096a 0x94449545518d6e 0x15445cb83010e8f 0x252c05684b517ae)) (q (w 0x154619282670d6e 0x5b43fcc2471249 0x94449945518aa2 0x4cc1a08551131a) (w 0x1d4c3cf8ae08aa3 0x1b640858877116a 0x2eb45ae85d3076a 0x564017802b004e))))) (q (q (q (q (w 0x91c0ba818f032e 0x1a9c367813f0e6e 0x5dc4928177028a 0x2e445a38271050a) (w 0x2482013c6b7015a 0x1544013894504a2 0x99c2c0857f0096 0x5d2013c133096a)) (q (w 0x19dc36681950486 0xc7c21582130712 0x2eb42b2802f002a 0x19ec025813f05ea) (w 0x258c52e88dc8aa3 0x1b341c48b5d0e6e 0x1b3c09f8175032a 0x19dc12186f50cf6))) (q (q (w 0x55c00a842b0426 0x19ec09f868f0ad2 0x63c5fd85fe8d9b 0x1b341d8824302ea) (w 0x1b64438875b10fe 0xbd42e585d3049e 0x16042bf804b027e 0x1adc13384b50d9e)) (q (w 0x1542366c0270266 0xbc0a8831f0716 0x9c3668bad0aca 0x15fc34782f50dea) (w 0x1b3c1a084310b02 0x1c845e346cd8cf6 0x54418f838b0aa2 0xbd45d68565005e)))) (q (q (q (w 0x4c444b438b8cf6 0x7540e780810266 0x17fc0ce83b70756 0x4fc390871d0d92) (w 0x84c33b89410b96 0x55c00a80670856 0x12c09f82f502aa 0x2502033c67b0d9e)) (q (w 0x5d40c785ff0e3a 0x19c2b483b10486 0x4fc1c585cb049e 0x19e33d86cf0096) (w 0x195c040cbe50445 0x2f9c13e80ad02ab 0x1c844928921039f 0x84e25a81d59282))) (q (q (w 0x19ec2188b790ac9 0x1b2410a86768717 0x53c00a819d0856 0x1cfc1c5855182a6) (w 0x12c09f852705ea 0x266a1c5c9930cf6 0x73c1c5894b8e3a 0x84c5c784b50d9e)) (q (w 0x84c0b6816b04a2 0x15fc34786cd00ce 0xd1c1a084310b02 0x2da421f406784ce) (w 0x28542cb83ed0602 0xd62109c9d3146a 0x26142cb838b87da 0x10fc3fd87550fc2)))))))) (q (q (q (q (q (q (q (w 0x1c844c68b97132a 0x1cdc4a542138426 0x2b40e780270426 0x12d41a083250432) (w 0x632033c06704ce 0x2f7c21c42138f1a 0x1b623aac6d90d9b 0x1fd443884390caa)) (q (w 0x252e32985568f1b 0x1cfa3f4c7e90705 0x1bd43678527049a 0x2d1c1278bfa968f) (w 0x9e1338133004e 0x237242bc85910ad 0x2d6e0998b47823e 0x2da612789410e42))) (q (q (w 0x2da44b08721171d 0x9e1338067004e 0x19e180859706b1 0x1aca5b4c1331541) (w 0x2de633c86c11726 0x25025c7c1331331 0x2fb25c9c961049e 0x6441694bb98536)) (q (w 0x2f662fb856497af 0x1b240bb8395033a 0x8f438481750d8e 0x1acc5d4846103a6) (w 0x19ec025813f05ea 0x15a41d8874e88c3 0x1d9a3a7c67b0aca 0x1f725f2c79d10ea)))) (q (q (q (w 0x2b41124bf9905a 0x2ff609588b697f7 0x1da43f0c8590fc1 0x2f760568bdc8ed3) (w 0x2d6a04cc099042d 0x30065e38bff84a2 0x22b2601c0531121 0x4ac08f8bed0536)) (q (w 0x3004396824702ea 0x2fb65ff804b027e 0x10ea600c5f50ac9 0x2ff2602c56905f6) (w 0x2aec3b34bfd8266 0x302608f88f6980f 0x2e3c605c251127d 0x9c5f68c08971f))) (q (q (w 0x1d443fb8438804f 0x2fb6529879a8fef 0x116a605cc0b1331 0x33c1048c0d9776) (w 0x2e1627d8b84981f 0x2fa44b1872112fd 0x12d405681cf181e 0x17441b34c118832)) (q (w 0x304e603843886cf 0x4cc47c872111b9 0x1edc4234c15823e 0xf0431a8613050e) (w 0x69c12d85c30392 0x1b7436c8a3f0df2 0x206c43888850a5a 0x2004402875b0ea6))))) (q (q (q (q (w 0x2fa45c28b65014e 0xc9460a86b709f6 0x69e20c84b50ade 0x30445f4816d03a9) (w 0xc940d38219015a 0x2cf40d3c4b502be 0x239a0eac02704ce 0x25b4104828796ae)) (q (w 0x262439089f903aa 0x69c25a815f039e 0x253a0eac02704ce 0x99c0d381d5049e) (w 0x69c4978027171e 0x69e0138b8f04ce 0x75609f824f02e9 0x75231ac2fb086d))) (q (q (w 0x200422d41d58096 0x1d4e21c87f50eb6 0x24923dbc16d1249 0x57c5e581d502d6) (w 0x24920eac32509f6 0x7545504805849e 0x1cb401389890d9e 0x69c39687b7034e)) (q (w 0x1ede0b6894083ab 0x1c2a0eac13303a9 0x4fc1b548478d82 0x253e20c8b6486d7) (w 0x211c4b0824d1335 0x1d5c3d782390552 0x33c607845b1012 0x2fac42347578832)))) (q (q (q (w 0x1d5c4c489f904a2 0x1d5e0af813f045e 0x20264c4824712d9 0x5d44bf81d3108d) (w 0x2cf609f8251048e 0x266c4b1823d108d 0x22da3abc757167a 0x90c58b8945096e)) (q (w 0x4fc4c9896302e2 0x32446d41718cf2 0x12dc5dc88b4962f 0x93412381751286) (w 0x1d6c3fa817104a2 0x202420c894f1002 0x160c3ab813f05ea 0x5c6192868f0096))) (q (q (w 0x2ef453582c311b1 0x57c067894f09f6 0x12de128824d125e 0x262427d88051795) (w 0x1d5c0b8822f096e 0x1acc242833d0266 0x9c0d3867903aa 0x149c34783250862)) (q (w 0x160c2bf804b02be 0x5c6240834a804f 0x2f3a0d3c8011739 0xbd41a583d716aa) (w 0x279a0eac451064a 0x2ef457984f516aa 0x120454b8a9512d6 0x5b412781d506a2)))))) (q (q (q (q (q (w 0x12c0af8325178e 0x1a3c35980270b06 0x2f0a0eac6790afe 0x11d424d44b7804e) (w 0x1a3c35981d5096e 0x24ba0eac6790afe 0x2efc49744b788ea 0x211c33c86b308ea)) (q (w 0x91c0ba81d3125a 0x1a3c0ea8251049a 0x15fc025815f027e 0x2f0a0eac0270b06) (w 0x1d5e01381d50e5a 0x250e04e84a70891 0x253e10b819b0729 0x11241d7809709a6))) (q (q (w 0x19da54ac44b1692 0x1b9427284d3129e 0x23400a802d088a 0x11d42118469152a) (w 0x4fc34782f5068e 0x1d0433c85810096 0x108c53e46e589ea 0x9044978341068e)) (q (w 0x12dc0b6804b05ea 0x13d427d86e502da 0x12de37988d68483 0x754099872d1249) (w 0x1cb45fe46e582da 0x29bc211849a8de7 0x4fc17a86f309d2 0x2f3433c872d0096)))) (q (q (q (w 0x1d5c120815f064a 0x9060ea872d0dca 0x258c4a28bc11311 0x90423a86f38266) (w 0x1cb40af83250dca 0x1b3c5b4875703aa 0x93c5e3424183aa 0x7560ea872d0482)) (q (w 0x90622d865d046d 0x15a2372c24f17e5 0x20041204741863a 0x19ec2b247578f4e) (w 0x2f540998b44929f 0x24b40b6896b0412 0x57c4f2894d04ce 0x9e37281d5004e))) (q (q (w 0x29be4c98aff116d 0x5d40cb8aff1161 0x4fc17a8a6f04a2 0x302a537c67d0096) (w 0x29be1048a6f1662 0x8ec33b8b511649 0x29bc4bb896304a2 0x19f4025813f05ea)) (q (w 0x29be099842308ea 0x8ec57f825117f9 0x1ad435b86771456 0xd1c23a842314de) (w 0x4fc34782f50682 0x1b940ea85810096 0x25f211dc0270cfa 0xa1a537c9f71782))))) (q (q (q (q (w 0x8ec53782091782 0xa1e192815f03aa 0x248c44a82010109 0xfb41ad804d00a6) (w 0xcf45ae896905f6 0xc941c283db079e 0x29f63ed863312ee 0x22d42e982850db5)) (q (w 0x120418a8b39175a 0xbd44388a7d0696 0x16042bf804b027e 0x25dc013867d03aa) (w 0x25b419281a694fb 0xd2c2408b38834f 0x19f4025813f05ea 0x7840268084952b))) (q (q (w 0x4c431f8361112a 0xcf44b483ed0b2e 0x22d454a83db079e 0x25c45d286db050a) (w 0x1f6c428887114fa 0x18cc39f81a70eb6 0x1adc37a80270a4e 0xc940af81d514de)) (q (w 0x69e11d828712ee 0x69c4bc87370de5 0x57c192823b050e 0x195c36e41a78dca) (w 0x1e74439823b8446 0x11d455142878ea2 0x2eba379ca950682 0x1d460d3897f0e42)))) (q (q (q (w 0x23da379c67d0de5 0x1592537cbbd09fa 0xd6c4c680e51716 0x1b6417d85d30baa) (w 0x26141f685291756 0x1f6c43886f3067a 0x2cc43ad88b70f36 0x2ef406786550eae)) (q (w 0x15fc0af8325181e 0x9c33e86e50b02 0x7544cc89930412 0xd1c3798bfc94fb) (w 0x1c744ca8a7d1312 0x9c099899b1326 0x89253ec751034e 0xbec0a2835b01ca))) (q (q (w 0x175450a8b5d0aca 0x1f6c43886d90ba6 0x14a43ab875b0f36 0x2ef406783ed0caa) (w 0xcf44fc89d3181e 0x23443798385068e 0x2a845178a350256 0x29f416b87210e6e)) (q (w 0xc940d387510412 0x7542c0857f02be 0x235a0d3c0270cfa 0x2cc4458435b823e) (w 0x249412381a68ea3 0x111a3adc1a702da 0x4cc3ad4a7d863a 0x24bc27d8940952b))))))) (q (q (q (q (q (q (w 0x4cc3ad89209543 0x69c5ca475b8dca 0x69e372875b02da 0x25f23adc249127d) (w 0x1d6c4fb815f14de 0xd1c0d3826712be 0x69e37281d5064a 0xbd43598bb302e1)) (q (w 0x4ac45941718cfa 0x1b9454a89590de6 0x15fc01381a702e2 0x8ea013c68f0096) (w 0x193a0d3c87b0f46 0xac447c41d58e52 0x2bc040426796e2 0xac45b84081850a))) (q (q (w 0x29be2ea86d88eb7 0x19da54ac42308d1 0x1b6a579c26f04da 0x2f4257fc5dd0506) (w 0x6441534b2589f6 0x2b8c31d42a5854a 0x120c49842a78df2 0xf5c359834b167b)) (q (w 0x2ea438587110cc6 0x4fc0ba81d3168b 0x27ea5a4c04b05ea 0x1b6c2e985d50aca) (w 0x9f43ab888110e2 0x27a44a8898b019e 0x10646074b5192de 0x22745f3889296af)))) (q (q (q (w 0x4bc29d8085094e 0x25145ab89629127 0xf6c4498989130e 0x120c1a583d7079e) (w 0xbd41928b5108fe 0x10644f043db8d66 0x25e44f9847f181e 0x2792449ca0312b6)) (q (w 0x27dc23f8c0f0832 0xf6c503895f12fa 0xd9c3598bb11126 0x198c35a86c70d82) (w 0xc9409f815f0ba2 0x2ae411143db8096 0xffc58f853e9127 0x1454169819b14e2))) (q (q (w 0xf5c1a5870b0906 0x5ec0bb83db0e12 0x2d24127816b04a2 0x15fc2c0802706d6) (w 0x12c17a85830d1e 0x27a45de895093ef 0x1c2427a89f712de 0xdac192815f07b6)) (q (w 0x9440b5824f0096 0x9c5a4817702f6 0x1a3c2bf85810b06 0x23a408e898a87b7) (w 0x1b6a538c51913ef 0x824056827d165e 0x275c50389fb0baa 0x280c4b789511316))))) (q (q (q (q (w 0x11843598bb108f2 0x198c35a86c706ce 0x4fc53887090ba2 0xf6c1a38b791766) (w 0x2d24127816b04a2 0x15fc025868f06d6 0xdae01385830b02 0xdac0b6823d1689)) (q (w 0x15fc02582f50d1e 0x99a11ec0270b06 0x99e3ce88750f52 0x9444cd827d149e) (w 0x19f451d89e71282 0xdae34786b30cf2 0x11fc4fc8b5713cd 0xc941b583db88f2))) (q (q (w 0x57c504897f1726 0x1edc2bf8027047a 0x19f459c423d847a 0x293c05289e711a2) (w 0x1e9c440879b0446 0x120c4fc80cf046e 0x4fc0af8341067a 0x9f4517804b05ea)) (q (w 0x1cac51d87391336 0x82411e80271412 0xdae4a0816d12fe 0xd1c20b8c0f13f1) (w 0x234426e86f30892 0x293c04e80a513ce 0x28bc192815f0446 0x28ec39c899b04fa)))) (q (q (q (w 0x8f40138a090e56 0x25040b6897f0412 0x1ce44cd815f04ce 0x25fc11e80271412) (w 0x10ea133c94102da 0x1ff4230c6db0caa 0x1e8c435881f10ee 0x2b452783010f3e)) (q (w 0x19f450a89e70baa 0x274c1ed82670cf6 0x25040b6897f06d6 0x1cd451a832502be) (w 0x28ec39c899b04fa 0x8f40138a090e56 0xdae1d8856484cf 0x23421edc2fb088d))) (q (q (w 0x99c5c9458389ba 0x1b845ef843684cf 0x8c1be479d8602 0x230c37989d68f6f) (w 0x9c50080a5015a 0x20626080808de7 0x88432a814516a1 0x254413e8209181e)) (q (w 0x1d5c440879b1316 0x93c4b789e9019e 0x16042bf832502be 0x281c38e8a030e42) (w 0x1c7c498816d0e2a 0x1d5e013823d04ce 0x99c38f824f1261 0x1182538c027047a)))))) (q (q (q (q (q (w 0x1d3a230c5d50602 0x275c23089fb0aa2 0x281c500871d1406 0x118638f89c50e2a) (w 0x1546461811711d1 0x4fc23084751546 0x262c500804b05ea 0x21dc3fe871f0e42)) (q (w 0x1e7c3d1886b103e 0x9f410486f30446 0x15fc3478a7112a2 0x262c38a8a070b02) (w 0x5b44b7816b0e42 0x1d5c1a083471262 0x9c11e82670e3e 0x21d43d4875a88c3))) (q (q (w 0x2204415457f90e6 0x2dc42ab87a70b03 0xac42bf86db0ca6 0x271447485970602) (w 0x15fe13e85d50682 0xc940af80d71819 0x27a447484190412 0x5b44b7815f0afe)) (q (w 0x27ec33e89d71262 0x254438e8a030cf6 0x1c844c584610cfe 0x99c38a871f140e) (w 0x1bf211ec027047a 0x2e42133c50d056e 0x1562230c2850982 0x20bc112857f8cb6)))) (q (q (q (w 0x21dc3e3886b0f4a 0xeac32546f390fa 0x2c7431d474f8c9e 0xcac286845c8eaf) (w 0x116c32c85748eb7 0x1e961f883608f3f 0x10e23d3c6050df1 0x160443f47fd8982)) (q (w 0x21fe435888490e7 0x1a3c2cd85470b15 0x2a8e599882e94e3 0x119258ec55d0db6) (w 0x144c2324b1f8a2e 0x10ac2354b2f8852 0x2ce634f80db1667 0x1c325a2c0db1371))) (q (q (w 0x2d2634f82cb0a32 0x2d465218a9b0871 0xa2e14582970339 0x20da5abcb970875) (w 0x17542bb86db15b6 0x1b3436e48378a86 0x1b3605386b70982 0x2bb256dc3d90c5d)) (q (w 0x15e25b2c60f0c22 0x29541af4b698cb2 0x2156435885496f3 0x20de35b8605106d) (w 0x1d4e20c832b0ea5 0x18ea5c2c50d1481 0x194c2ba4b8b9496 0x2e4e1ff853e971f))))) (q (q (q (q (w 0x2f7c36f4b9d89be 0xc1c2ef843d174b 0x20be435882e9753 0x20ea5d5cb090aad) (w 0x216441e487f90fe 0xfe428b853c907b 0x144c26885389763 0x2efe2ea86da9773)) (q (w 0x2c725e0c6030e11 0x10f258ec3010baa 0x21644184bcb960e 0x1f7e42a87de9063) (w 0x21560af83250b15 0x290a5b4cb6908b5 0x11c454a4bcd965a 0x2d263938b48952b))) (q (q (w 0x116c2ad85811001 0x16062a1832b0602 0x35c2868bcd1709 0x2e1601f858a9003) (w 0x162a5e6c66f0e15 0xfc41b14bcf8d2a 0x2f561d5853e97a3 0x2f9e2d7840b0c9d)) (q (w 0x161a3a6c74d0001 0x144c2334be98d2a 0x2fce28c846697d7 0x1b72167c2d1059d) (w 0x150c2bb42d18982 0x30461a2837a981f 0x1f1260ac51914f5 0x104404347c58f8e)))) (q (q (q (w 0x306635a86ea982f 0x14341338b2d08b1 0xd9c38542678d6e 0xf4021807c9837) (w 0x307e1aa843a983b 0x112241dc86b1075 0x13d429c486b89b6 0xa64146819c9843)) (q (w 0x308e05787fc851b 0xd825a8c41916a1 0x157c3744c2594aa 0x1c3430f8366984f) (w 0xaa438643678e22 0x30a632b86b5046a 0x1f261c18b610f91 0x19bc2b54b61861a))) (q (q (w 0x1c42616c6e91857 0x28fa387c70f0cd2 0x10c5ba47118a1a 0x85e0a0821696eb) (w 0x18aa318c5cd0c61 0xbd41a7462b8b9a 0x18b62e6862c869f 0x15221a6c2f50699)) (q (w 0xbd41a5454985f2 0x10be17b842e8697 0xc7a191c2f30645 0xbcc190431f85e6) (w 0x11b623b846c8643 0x18ba0bac13f02e9 0x172c2fd462f8b9a 0x17f62e585fc8bf7))))))))) (q (q (q (q (q (q (q (q (w 0x18022ffc5cb0bfd 0x4f40ad46018b96 0x56609e815882b7 0x2c820aec13d02b9) (w 0x1a445d94b218b9a 0x26613680989767 0x1792136c5cd15b5 0x170c2f145e58b86)) (q (w 0x59609c81648bc7 0xc3a09cc13902cd 0xbac186416785d6 0xc3e1768336861b) (w 0xc2a19bc2ed0671 0x171430a430b85d6 0x184e2e286128673 0x52a2a2c5c70a89))) (q (q (w 0x1a045b6414b826e 0x2b6e3438b4a8c2b 0x1d025a5c6811801 0x3243ad47418d0e) (w 0x2db63408c2c8eb7 0x1182593c2f3164d 0x164441b4461815e 0x2ea625e8ba8906f)) (q (w 0xf1a532c39314c9 0x165c58e43c78a12 0x2d962e28b64963b 0x209bc1370ad9) (w 0x1d14000456d8e96 0x1d163b0808a8003 0x632045c7630115 0x1e2c0c6474b8f12)))) (q (q (q (w 0x6363c7818c8ec3 0x97a0e6c7950399 0x1ed412f47638f66 0x1e263f2838284bf) (w 0xe0a3c5c7e70705 0x1fb41c1478f8fd6 0xe0e3f783828f2b 0x15121e6c7f10799)) (q (w 0x20a42a247b3904a 0x1f9641185448f6b 0x197a2a2c8270a89 0x219c32f47e790c2) (w 0x1fb6432865e8fd7 0x1d8a32fc8630cbd 0x22041e647639102 0x1d1643a8744879b))) (q (q (w 0x1f9a12fc87504bd 0x21640e647e790ea 0x1dae40f876a839b 0x22a3bbc81f0eed) (w 0x21b43e8408b8f8e 0x1d2e436874a8f8f 0x23c4c86d0f11 0x21bc3b0400190de)) (q (w 0x1e2e437878a8ec3 0x1d723e8c86f0fc9 0x21a43bf475d90d2 0x1e1643487848eff) (w 0x1eca3eac8690fa9 0x21343e547b390d2 0x636426818c8f97 0x1dea3c7c84d0f1d))))) (q (q (q (q (w 0x20643e6477b9032 0x1f5e40c87d68f9b 0x15b23f2c8191021 0x20643ca456d9032) (w 0x1dce3df87728f2b 0x521c6c38d0029 0xbcc00a42f785ee 0xba6174801485e7)) (q (w 0x5217ac2f50029 0xe1c00a42f985f2 0xe4e1c98014870f 0x523dfc9290029) (w 0x268c00a47ef933e 0x20464c180148fe3 0x5240cc9bd0029 0x259c00a481f934e))) (q (q (w 0x20964d880149047 0x52413c9ab0029 0x22ec00a48299292 0x4e0098394802b) (w 0xe52426c9090729 0x3c1ca40098012 0xe5648a884c801f 0x2622a4c1430a91)) (q (w 0x241c17440998282 0xba60a182f88283 0x151217cc13b0f69 0x4ec3e845458276) (w 0x4ee09d87b28f6b 0x1fba3d9c8fd0f7d 0x24343f847bf9216 0x1fbe48288108fa3)))) (q (q (q (w 0x207a3f8c91d1031 0x24044114811921e 0x207e48988249033 0x20a2411c911104d) (w 0x22bc00a482591fe 0x209e1c48a64802b 0xbda2c0c5930b01 0x11242238427062e)) (q (w 0x217a414c68309b6 0xdf2426c20d0416 0x216620585af062a 0x2400780131371) (w 0x35c11a485f944e 0x1ec411a48618562 0x1bb2432c88b10c7 0x21a62fe8867836a))) (q (q (w 0x112422383b10ce2 0x21b626d844f0d06 0x21be20585bd06f5 0x2d5438681db05a5) (w 0xcb457548758d82 0x220622c845d0842 0x22ee28585050f29 0x242650a830113a5)) (q (w 0x242e13e82811165 0xec4434c8690dd1 0x224c53a490f888a 0x247615889158412) (w 0x161a494ca6b1485 0x77403e494982da 0x156432986d892cf 0xa724c1c82d14be)))))) (q (q (q (q (q (w 0xd8a14ec41d0836 0x2c64111499f87da 0x2be24d1cb031576 0x269e37786ed035a) (w 0x1c320aac1551721 0x7cc0ce49ab8d82 0x30c57541fd83fa 0xf9c1f583829363)) (q (w 0xfae338846a87cf 0x246c51381fd1151 0x30c1088234937b 0x2be634b89aa94cb) (w 0x26fc2ab85d315a5 0x2e4617582f1135a 0x8d2600c3b50bf9 0x140437f4c2d8cba))) (q (q (w 0xed43764c2f8586 0x30ce19d8a509863 0x15d261ac4e5159d 0x1fba61bc5430c0a) (w 0x30e6004800f0026 0x1bf261dc06d00f9 0x32c4d842bd857a 0x30f606382349363)) (q (w 0x26b44dd85d50aad 0x28a261fc2eb05e2 0x28a62e185c90db6 0x2764620c6b7177d) (w 0x6343de4c4393ca 0x11223dec25b058e 0x1aec36e4c45813a 0x2a163458a84988f)))) (q (q (q (w 0x1bea5a2c0dd1689 0x10da624c1bd037e 0x1792625c2ef05d6 0x17962e187891086) (w 0x74185874d0f9d 0x1c5c5aa401d85d6 0x6f40dd82389087 0xc2e1cc830a8473)) (q (w 0x155a626c6170c9d 0x19cc3764c4f8a86 0x10d400e422d845a 0x8b6342822c803b) (w 0x1132339c3410b09 0x174c37446858846 0x314e4a586da98a3 0xbca1f1c3e306c1))) (q (q (w 0xfbc1b14c55805e 0x108c2398ac487df 0x315609e8c5498af 0x119a62cc0c108cd) (w 0x264c61c4c5b89ea 0x316e1928c5a9873 0x31764bc82071129 0x317e2e185c70aad)) (q (w 0x2d52630c6bf0df5 0x4c17a4c638c3a 0x1e5442285e298cb 0x211642786128bc7) (w 0x4c004800f1021 0x2d142344c6793e2 0x3742354b458d3e 0x10da634c69f0686))))) (q (q (q (q (w 0xb241b34c6b8836 0xb2460d43678e4a 0x306e39281ff03ea 0x155a636c30506bd) (w 0x180c37c4aa39546 0x16140eb819c98df 0x17bc33786c50b16 0x217a638c6ef0dda)) (q (w 0x2972639c3f70802 0xebc1904a5d8f56 0x163263ac4490896 0x3c62a4c778c36) (w 0x31e6004832098ab 0x185c384866f0b0d 0x161263dc5a10e3a 0x185c01387090cde))) (q (q (w 0x31ee38e85a118f6 0x112263ec7b11081 0x2eca63fc42308ea 0x222c37f4c818e3a) (w 0x321638a8ad29907 0x7fe0ff81f50339 0x319619d834318c9 0x1f063e08a590469)) (q (w 0xde2643c6b90db1 0x5d2644cb010646 0x322e2c5858503ae 0xdea55ecabd087d) (w 0x173c2a44c8d87a2 0xdec0128372991f 0x324e19183729923 0x18b264ac0b50895)))) (q (q (q (w 0x2be45aa8c9783b6 0x30c66188c849933 0xbda642c03b06e9 0x18741354c9b8856) (w 0x327e037810a993b 0x32862f684e514ed 0x328e346871d0d65 0x18ba652c66d0891)) (q (w 0x14c1f74ca787a6 0xbfc2ef855687df 0x32a662589a08bbf 0x32ae06382b10469) (w 0xc3a656c3b10641 0x5841194caf806e 0x58c11b4233855e 0x1e44109856d1362))) (q (q (w 0xf041de85749963 0xbac1ac899c9967 0x14742324cb585da 0x8f611e8586996f) (w 0x32e634686f50b0a 0xd3265dc27d0db5 0x15f62be8cbd87b2 0x1334046800905e9)) (q (w 0x124222844b09b2 0x33061f6852c997f 0x13be279838909dd 0x2a22279c3f50a79) (w 0x220a661c6050d6e 0x1adc1534cc58fce 0x297c5df42a78c0a 0xf5c1a74cc79106))))))) (q (q (q (q (q (q (w 0x332e33e844a9993 0x1d5e2ea86b70ead 0x111a666c699108d 0x179c3744ccf89b6) (w 0x334e2af886899a3 0x335634a86171835 0x2e122bec57d0e11 0x294c22c4b85807a)) (q (w 0x116266bc52d1036 0x2a8c3704cd98caa 0x220a551c27d0baa 0x211a5acc6b716b2) (w 0xf5c1a64cdb8e36 0xca42ba4cdd88d2 0x9c2c34cdf8c0e 0x151c5d64ce18b0a))) (q (q (w 0x108c2354ce38b36 0x339e195845c99cb 0x33a614d84e91531 0x1a3c2cd854719c1) (w 0x17960d285e499d7 0x220406280cd0e99 0xf32676c7e90706 0x294c3058327078e)) (q (w 0x2adc2ba43c794fe 0x15e2677c45d079b 0xd041b94ab7956e 0x2b8c31c4cf188f6) (w 0x33ce30287a715c7 0x1c3267ac4230889 0xc542224cf78e42 0x2bc267dc47d19f3)))) (q (q (q (w 0x14c5e84af188e2 0x294c589879e97a3 0x33f626d86ee8f3f 0x1bea67fc40b0ca1) (w 0x2eac21d4d0190fe 0x341627a8a429a07 0x1562683c301087d 0x14f2684c5430b22)) (q (w 0x343623b8d0b8816 0x343e24584910871 0x19da688c0cf08b5 0x345633d8d138a8e) (w 0x88a68bc67d0891 0xacc4df4d198412 0x127c06f84689a37 0x26ea68ec6910942))) (q (q (w 0x293c138827d0dda 0x2b421d87ff0eb2 0x11d435586af1342 0x3472355c2eb05de) (w 0x25943558469012a 0x126424f84a10946 0x1ce429c46ab8d22 0x111401684489a3b)) (q (w 0x249a690c67d1a3f 0x34964c08d2384a2 0x93c49346ab8d56 0x1aac694c9471a4f) (w 0x34ae04a80de8d57 0x251a625c4b51895 0x1bb41268271149e 0x2602696c6790e5a))))) (q (q (q (q (w 0x26ec6968d2f8266 0x1d6424c84a31896 0x34444018abb1016 0x34b64d282ed05de) (w 0x824430c86111bd 0x34ce12789469a63 0x202c3d889271a62 0x34d617682ef1a22)) (q (w 0x1bb414d812b1171 0x128c69a89810e5a 0x260269ac67d0932 0x1adc4df8cf71a62) (w 0x82411a87e70552 0x33c24f84a305e2 0x344440587b11006 0x26ec69482ed05de))) (q (q (w 0x269469689a11a6a 0x34b665589808947 0x2b44d0847f1a2d 0x346c4c04d17813a) (w 0x346e29c8d1d0e3e 0x346c23f843b1341 0x251c10482351a2e 0x2aec25189a91a4e)) (q (w 0x344440588030f62 0x128417582ef05da 0x26940678499093e 0x1434535845e8933) (w 0x13ec1598a6a8947 0x259435584989a2f 0xb845e486fa8933 0x1f0c44188711793)))) (q (q (q (w 0x82413e87e7153a 0xacc35b82f105de 0xbbc1768d109a37 0x34d608e88de9a63) (w 0x8d4104824d128d 0x34dc16188de9a6f 0x33c688880b0f62 0x34d44c082ef05da)) (q (w 0x269424c868d137e 0x88a24cc9650d56 0x187c38746ab960e 0x102c23b85349a6f) (w 0x2dc18b84469a73 0x34f609288de9a77 0x14ea69fc2b111bd 0x350e3978d418822))) (q (q (w 0x161224cc499136d 0x1a543118d45867a 0x1a5430b87089a8f 0x9f454e8b8c9a93) (w 0x2e3617882ef0412 0x14da6a5c519137d 0x128a6a6c51707ea 0x128e06b82ef05da)) (q (w 0x5026a7c51b0e1d 0xfe40a0c0130012 0x354e08b88de9aa3 0x88a5e5cbcb0445) (w 0x1a6c2354d55815e 0x35660d981589aaf 0x2b126adc29b0ddd 0xa6c3764ac58d36)))))) (q (q (q (q (q (w 0x35462028d509abb 0x112a6afc5610899 0xd041bc4d61862a 0x1a0c27486f09ac7) (w 0x324e6488c929acb 0x1a0436082990dd5 0x218c4054d678bea 0x35a6341886a90c7)) (q (w 0x138c37686c501f5 0x3d4533872b0cf2 0x26dc24c8d2f1352 0x14f2533c9b71a46) (w 0x1d6441a4d6b87f6 0x11a41eb846a9adb 0x1a4423a84689adf 0x35ce09989a89ae3))) (q (q (w 0x11e46b94d758a2e 0x35d63488d7508d2 0x26026bbc72b1ae5 0x4c04a809b1aea) (w 0x1c542914d759366 0xe1433c86ed0e56 0x25404d869108d2 0x35ee26f8d729af3)) (q (w 0x19e437686af1af1 0x1abe4c08d751af6 0x22e26bac5b91945 0x34f44d484e31aa6) (w 0x128e25188de9a7b 0x34f43768715137e 0x1abc4d28d3f0cf2 0x88a357cd231302)))) (q (q (q (w 0x128a69eca9d0f36 0x21cc2ab44a38566 0x174c2f989ad0dfa 0x163c00984df0dde) (w 0x11a435984f50a2e 0x1cac25189a508f2 0x19e417882eb1366 0x35cc15980950136)) (q (w 0x82461e44a3937e 0x21cc3f387a890e7 0xb0c10482f105de 0x9344a38c3d91be) (w 0x1b044df84a31302 0x128e35786690d6a 0x1aca07bc29b01ed 0x34fe2d386af8d1e))) (q (q (w 0xbac17780af1795 0x19e423f886a9797 0x354e4d1880290d7 0x98c69a80f71301) (w 0x12644b28a670946 0x7840c440f7936e 0x2942251c15f028a 0x35cc6924a67868e)) (q (w 0x10ac06f4d35936e 0x35ee61f89b49af3 0x35f61a085a71601 0x1c326a8c9b31aa1) (w 0x14da134c26f04d2 0x2e344da84a71aa2 0x29d25c6c6b71a36 0x26941588b839706))))) (q (q (q (q (w 0xbbc176851911be 0x331456b4d7f89ea 0x13d46bf89bf0d6e 0x331610482f105de) (w 0x1814530887f0ae9 0x249a6c0c2f105da 0x33144c04d838b52 0x249c1278251128e)) (q (w 0x1a3c2d086b29b0b 0x268440088de9b0f 0x26ec23c847f134a 0x362e2cd86ae9b13) (w 0x1b641f084a70a6d 0x20c442988790c7e 0x26b42ea8c3f105a 0x2e346944d8d9376))) (q (q (w 0x34d46c48d231302 0x26dc07b89bb0932 0x33c22f449992ca 0x12646c289ba88bf) (w 0x3dc4b28d35136e 0xbbc176845e8933 0x2e36161887288bf 0x1fb261ec6b71879)) (q (w 0x1adc17882ef0412 0x361626c84469a47 0x34c2695cd2b1829 0x2b469589a51552) (w 0x1acc333867d1342 0x1a344b282eb05de 0x34d424c89bf0e3e 0x2b45544d2b936e)))) (q (q (q (w 0x11fc4d289a11a62 0x362617582ef08f2 0x26bc30b859b1af5 0xaa438586030aea) (w 0x1f9c41e82350d6a 0x200c40387b1105a 0xbc417782ed1016 0x33c688858f0d1a)) (q (w 0x2f026bdc2ef05da 0x2c4c54e85750d6a 0x2f0617882ef05da 0x30fc6c7c5b5124d) (w 0x163c3468bc11056 0x8246bd89a50a32 0x26bc4b2871f128e 0x249c2d485bb136a))) (q (q (w 0x25944a38d891a56 0x34d424c89bf01ee 0x3de4db8d27136e 0x1266232804908d1) (w 0x34ae2a48af301f5 0x1264579849f01f5 0x2c33e842308ea 0x146429e4af38d22)) (q (w 0xf844d484790e3e 0x2bcc4d080671896 0x1f8c5878c37137e 0x30fc41588331626) (w 0x26744d78549136a 0x16fc2d485bb135a 0x26cc17689270b6a 0x19e4dd858f01ee)))))))) (q (q (q (q (q (q (q (w 0x126424f800b1a55 0x11d433c84230d22 0x363c4d980f700ce 0x2bce1d885fc8a93) (w 0x9bc2748d65088a 0x3ec07a819104c6 0x127c2a485a10b36 0x2c21184750932)) (q (w 0x19c33c869101ee 0xbac176838a81f7 0x2c27180f484df 0x14d41f08cb481eb) (w 0x11e424c842901ea 0x3d613789a90e56 0xbbc21d80ad1a65 0x26a22a4c7fb05d6))) (q (q (w 0x20f41378c371a96 0x163c17685490fc2 0x16fc4ce85b5135a 0x2e42137c5bb136a) (w 0x15d41508839105a 0xe3c301819d01f2 0x9a464c870903b6 0x26fc38a86c115f2)) (q (w 0xbc44d9890705da 0x3e64d786790d22 0x30dc41f87e301e9 0x26744da826f01f2) (w 0x16d42df85bb135a 0x26846c189af124e 0xbb42c7806701f6 0x19e34880f70016)))) (q (q (q (w 0x26a207ac0ad0875 0x1acc23c82511a5e 0x260207cc6790d22 0x3e607c872d1aee) (w 0x1a4421184750931 0x9a607c892681f7 0x2604137c27d149d 0x1d641278251128e)) (q (w 0xa8662589270ffe 0x26a22a4cbc1137d 0x2602150c4790542 0x293c4df827d0e42) (w 0x1ffc58787591a46 0xbac17780ad0876 0x126433386b31a52 0x9a44dd82a10d22))) (q (q (w 0x35ca134c0fb1342 0x9a44938d33198a 0x3e412942699a4a 0x19e434886b30e5a) (w 0x237c1288d2c81f3 0x10ec49387ff0f62 0x3e423a89a1015a 0x251c10482eb05de)) (q (w 0xacc6c040f992ca 0x26ec69380f88543 0x19c07b896504d2 0x5cc1ee862e80cf) (w 0x3a07bc58b0b0a 0x11ac23383d10852 0x1a4423d837b1602 0x1aca07cc03d008e))))) (q (q (q (q (w 0x9a634884790e6a 0x11ac233866701ee 0x162c023847917e6 0x159207bc6910692) (w 0x11c23549078bce 0x155c52586389723 0x19ec5c28c889497 0xd1435986650cfa)) (q (w 0x2f0634780030b4e 0x3d617582ef01e9 0x2602625c831187d 0x1ec4493825110c2) (w 0xbb41778d111016 0x348e3378cb890c3 0x349c4a3820910c1 0x2fe461f4861934a))) (q (q (w 0xbb44d6859706b2 0x19c4304bf985d6 0x1654150406792ca 0x26ec4da89810d6e) (w 0x1cac39a8739137e 0x3d469442a18e3e 0x218669888031576 0x1f9a114c2290ac9)) (q (w 0x157c3594c3f8d6a 0x333e2278ccf0cda 0x349e3848c970e19 0x2741114d2b8d1a) (w 0x34be3438d609a5b 0x11cc61ac6831869 0xfdc1be4d318846 0x19e03389b69a97)))) (q (q (q (w 0x2f3a668c68119a1 0x2f3e1a2854702de 0x358633486710931 0x1f9a5eacbd50ddd) (w 0xffc29b4d738412 0x22e414981069aef 0x129c04e80a7128e 0xbbc654843b01ea)) (q (w 0x3542053c9a105d6 0xc5422340f5801e 0xa4e2138448820f 0x3d20a0c00f0281) (w 0x50207ac3f91366 0x6dc2ff41419366 0x35462138d2e9953 0x10ea6c0c5470ad1))) (q (q (w 0x145c0a04d838d56 0x1a0c6744d898a26 0xf441e9870e99d3 0x364624c82f49b1f) (w 0x2f2e45c82851795 0x129c26f84e11376 0x365633886e89b27 0x1a0c1d383ab088a)) (q (w 0x26d468d89809b2f 0x1cd439c89bf1376 0x30da6ccc71f0e56 0x26b44da87ad107a) (w 0x16d42dd8873135e 0x1acc46f858f0b52 0xacc6cc82ed0d22 0x218a6cdcd7f137e)))))) (q (q (q (q (q (w 0x3676104845f019e 0x36744d28d9b04a5 0xb5c6bf89bf0566 0x13d44b289b70432) (w 0x137c29a8d251aff 0x25944db8d990cf2 0x2aec33e80a69a4b 0x117c6bd88030d66)) (q (w 0x26fc3468519134a 0x82403384f5187a 0x26ec4b289b71b32 0x13646c989a0814f) (w 0x3314053898088bf 0x34944dd845f0a6a 0x25944db82091b32 0x117e13f8bc4814f))) (q (q (w 0x29e4db80a71a51 0x8d22a4cc370a91 0x30f61048bc58566 0x251c4c08d25819e) (w 0x2694493824f04a2 0x35ee3468691137e 0x2f2e25384d11795 0x1adc3f587b11af5)) (q (w 0x35ee10482f105de 0x26fc46f82c31705 0xbbc176851511bf 0x146c46f4b8389ea) (w 0xbbc1768b830282 0x34a46c489a509ea 0x25944db80a70a7a 0x29c6cc8d28814f)))) (q (q (q (w 0x1262053c9b712ca 0x8245e548df8852 0x93c5c189469a53 0x36266c489a51707) (w 0x12944d08d291375 0x199c33e8679128e 0x16ec359824f0cc6 0x26dc03389650e6a)) (q (w 0x26845e589ba9a53 0x199c33e8679094a 0x133c4344bcb8cc6 0x34ac4df8d1b1376) (w 0x197a6c9c9b5071e 0x364c35a86c31896 0x1acc2c785a90b6a 0x251c4c082091796))) (q (q (w 0xbc4177824f04a2 0x362469489b500ce 0x2f2e4938965136e 0x2f2c625cd991a65) (w 0x2f2e49389b712ca 0xd743ed8b130a91 0x93c4a3820900a6 0x26b42c782eb05da)) (q (w 0xd762d489af0b6a 0x1acc33c867b17f1 0x2264625835d86ba 0xf441fd89b5133a) (w 0x2f2c0a080f507ea 0x29c1f089b712ca 0x1f8c65a4549924e 0x2f2e2ca8575107e))))) (q (q (q (q (w 0x181417882ed06a2 0x1a3c4d7868d137e 0x129426789ba97f3 0xfd44a381411af6) (w 0x25945fc899d049e 0x249c05383e100ce 0x1a344df866d0cd2 0x1182625c9b70a92)) (q (w 0x268445c89470d6e 0x1334268824f1376 0x26d407a84a5099e 0x249c05380671896) (w 0x1a344df866d0cd2 0x502033c9b70a92 0x269403383d11706 0x259449385490d22))) (q (q (w 0x26ea033c0a7136e 0x26046628d7f0cf2 0x25941278251128e 0xd7207ac927136e) (w 0x3d449389b517f2 0x26741f089b712ca 0x101c44c840507fe 0x363207ac0a700ce)) (q (w 0x26bc67189ad0b2e 0x260435b81e70542 0x1ce429889bf1376 0x226407a871f0e56) (w 0xeac203899d136a 0x19c1ff83a7080a 0x19e4db8965014e 0x259423c88611349)))) (q (q (q (w 0x26dc033847f1342 0x1ec464140679a6a 0x322c07c858a814f 0x3d62d383410d22) (w 0xbc417686051795 0x151c07a40f9933a 0xa8625a81ce8283 0x39a1aec06f010d)) (q (w 0xfdc3274461980e 0x152618a83728a63 0x218619d83f70b5e 0x119244cc6210c95) (w 0xc5467a48b9869a 0x25962148468928f 0x158a4d0c6750ac5 0x199c33a85691ab2))) (q (q (w 0x26be205837c934b 0x1b042f387170dd1 0x129c62849b58d02 0x8743f349bf8aae) (w 0x136c3418444843b 0x136c38c8a769707 0x2fe61c485229797 0xdd2603c51b18c5)) (q (w 0x33c4b1405f80be 0xe141fc8c9c9897 0x29b411b4c518e46 0x2400987d098c7) (w 0x326a3e8c9df001e 0x1a6c23384690692 0x326e0e8862e9907 0x192a56ec1ed15b9))))))) (q (q (q (q (q (q (w 0x1bbc5b9861b03e2 0xf6401f834e993b 0x161265ac37306fa 0x122c1c14cc58d2a) (w 0x1a6c62b4cf58746 0x185c34a858c98af 0xaec1608aec9a53 0x2ab623f8aac9a67)) (q (w 0x6bc69ac02f02b1 0x1ba43378565175a 0x356639485e715ce 0x1d3266fc59519bd) (w 0x3a6bdc0a30162 0x33326bfc3f507fe 0x29b411a4ccd859e 0x36265298a59019e))) (q (q (w 0x1ba40da82610339 0x1ec43ff4d8d8dda 0x33c21c82351b27 0x1d3467a4d998832) (w 0x1b7411186db0036 0x21341114cf58442 0x251e3438946909b 0x32de34b8429196d)) (q (w 0x1b82567c4d9159d 0x2c0c1418221034a 0x13ec5234d9b94be 0x1ebc5bf8a429b3b) (w 0x368653a80d71b3f 0x11622c0c4190b01 0x2eec22c4acb9596 0x108c2398d2e9777)))) (q (q (q (w 0x19ce2a386729b47 0x1bea5a1c7b11685 0x369e1598da58f56 0x1be26d4c8031a21) (w 0x29e26d5c6b709f6 0x5ac63b4a79896a 0x36b61ec834a98ef 0x18742984daf8b0e)) (q (w 0x5bc1a2858a8a63 0x1a3439086b29b63 0xdf26d9c67d0902 0xeac2b14db58756) (w 0x36e620b84489b6f 0x1aca6ddc6171971 0x129c31a4dbd8906 0xedc0db85fc8c6b))) (q (q (w 0xc941f083729b7f 0x138c3764dc185f6 0x11062208ce29b87 0x14fa1edc09d07b5) (w 0x11f429f4dc587a2 0x16846dd4dc78816 0xbec04e8cca9b77 0x240c08e88d29b93)) (q (w 0xc7a469c8fb04a2 0x101432848fb805e 0x137c5ea49038bda 0x372e208853c97ab) (w 0x2462582c29b1609 0xbc42a248d391a6 0x4ee178813a8a8b 0x1ed217cc2f105f1))))) (q (q (q (q (w 0xedc65442f185e2 0x246633e8c7e8f6b 0x359a63fc4231ae1 0x11cc4a3471b8e36) (w 0x2c163988b04928f 0x31ea42cc47d10b1 0x1a3c6704c7b8d2a 0x33863438cfa9953)) (q (w 0x365a67dc47b1af9 0x1a3467b4d678752 0x353623b8d4c99ef 0x218268ac68f1a29) (w 0x169463b486188e6 0x209e269882698ef 0x30da414c47d1051 0x1b046184c378b22))) (q (q (w 0xe461c88c509863 0x3562628c6971931 0x14241e34c998cf6 0x32762d28c9c878f) (w 0x16262c4866b0b19 0x32622c6c7151861 0xf941e34c318b5a 0x24f403188a8878f)) (q (w 0x2cce0468b329933 0x1bbc11686711abd 0x2e414f84e90dda 0x18840098c549ab3) (w 0x60c0be836f0c9e 0xec40ad85fd0642 0x1124226819d005e 0x1b14361813d0366)))) (q (q (q (w 0x8b437785d10ce2 0x13a405c829f15ee 0x87421d402f8d06 0x1bbc6df810a82b7) (w 0x188c28d8708845b 0x89214fc6630cc2 0x1c645aa4af78292 0x357e1d886ee98ab)) (q (w 0x318e52c8a5318c5 0x23ea6b8c40d0a7d 0x116a6bec565075e 0x365e1958421018a) (w 0x35b61128d6d0ab5 0x14e429d840b090d 0x373e06787529b9b 0x197436e8bdf0ff9))) (q (q (w 0x2dbc2bb47fd8cae 0x6f60df81bd16df 0x14d26e8c32b0ae9 0x11626e9c40b08fa) (w 0x137429f4dd5818a 0x375e39d840b08fa 0x37663c588150a21 0x155a6edc32b08b5)) (q (w 0x196417f85d78bae 0x1a5c214846e9bbb 0x12f41d0843688df 0x27e26efca5f1576) (w 0x23e2280c50109fa 0x140628088e709f6 0x35c28682c3148d 0x378e5b18bbe9bc3)))))) (q (q (q (q (q (w 0x3796447812d1159 0x379408c81231119 0x48e6e285388233 0x371620284e10a75) (w 0x6ee0dd81c50c79 0x14ea6f2c4711705 0xb826f3c3f50a36 0x1f0615982090f82)) (q (w 0x37a601d803f08cd 0x37ae34d8341165d 0x1be202fc31700bd 0x11626f6c6bd0a06) (w 0xcda6f7c0c90a0a 0x14245764df18fb2 0x29326f9c8d30a06 0xfec0044a4d8416))) (q (q (w 0x19d42264df5880e 0x1ca45554df78cca 0x234c5b24aab8d22 0x6469800096cb) (w 0x1d3214ec8d30539 0x234c575474d91a6 0x15b6469856c95d7 0x1e4a3c8c8d30f21)) (q (w 0x234c109479391a6 0x1d2e469874a8427 0x6323b0c8d30ec1 0x234c440418d91a6) (w 0x2bb64698aec9103 0x1ef200ec8d30039 0x234c4d847bd91a6 0x32c64698cb09363)))) (q (q (q (w 0x34ca676c8d319d9 0x234c4264d3391a6 0x33d64698cf4909b 0x1482469c8d31af5) (w 0x183c50c4d7b892a 0x1e1c09c4df98c16 0x16743394dfb8ada 0x37f63be814a8ce7)) (q (w 0x37fe0d981ab0c99 0x596109878502c9 0x3806346868f143d 0x4c004800f1045) (w 0x1d341c14e039402 0xb046d28b709c0b 0x11a26d2c1610c22 0x381e215869f01b6))) (q (q (w 0x13b26afc3af1abd 0x13b637586ef0d86 0x382608d81271159 0x2b4705c0a5117d) (w 0x6dc0da810a9c1b 0x2fde09f8bf69c1f 0x38463c4880d0989 0x884111801b026d)) (q (w 0x63c0ca82a28037 0x5bc1a4858a9c27 0x13dc3f44e158d36 0x2bc11d4e1789f2) (w 0x8ee52f8b030982 0x3552167c2cf0e25 0xbf47024d5584f6 0x111c01083749c33))))) (q (q (q (q (w 0x33c11a4e1b862e 0x1a744a44e1d8412 0x387e2cc85869293 0x38863f487d5066d) (w 0x2982711c6790dd5 0x18143ab4e258d6e 0x172c2e88e228eaf 0x389e3b680e69c47)) (q (w 0x3742714c5dd15d9 0x1a343854e2b8cb6 0x38b2717ca2f1c5b 0x9445134e2d8e42) (w 0xcac1ac4e319272 0x38d634a870a9c67 0x117271bc0cf18c5 0x1d346f84e39819e))) (q (q (w 0x28ac6b288ca9be3 0x174433c86e89acb 0x34d42b14e3b8b96 0x172c0c98d358aca) (w 0x10843f34e3d8b9e 0x390606984589c7f 0x24e266dc69519b5 0x23c17a4187830e)) (q (w 0x137429d402d805a 0x283c0a68564811f 0x173c2e5819b032e 0x173c2e68948829b) (w 0x390e0bc85869293 0x390a616cc2d1a21 0x1734513868f0b52 0x3792721c9390b9e)))) (q (q (q (w 0x108c68f4de58846 0x1d82722c4db0d06 0x3592723c7830346 0x1744138827b04fa) (w 0x1a240a64d658b96 0x924169414d941e 0x264c09288f09c93 0x1c2a725ce31024b)) (q (w 0x2804726c71f1c92 0x65c2e685d11c96 0x289c3468e310336 0x17342e88e4c9c9f) (w 0x3936346819b032e 0x2fba728c249144d 0xc0451183590e6a 0x195c0a68a610b26))) (q (w 0x222470e823512b2 0x201c5bf87b10fc2 0xacc0678d111016 0x10641958e5112ee) (w 0x120c4ef89f1139a 0x172c2e6847f08f2 0x28bc5138e311326 0x5367218a171c9e)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950938648330244),(4,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(13,6247229765882061438279230744051718),(14,28110329535436439895031814),(19,1121523314164293729),(22,7342691439533838475398),(23,9445872501803636400285),(47,65289853509024612403519621),(51,1491011),(64,562996686222671901),(69,130869245464505973024653331),(71,9445746397715535364253),(76,100067639189659),(83,1400689310483333182),(120,9224371956933029240979),(122,616564870247980526487073112232),(123,75264192600716641195188359),(124,7379269648765816537155),(125,1121518367436087431),(130,8117549263472565567628),(131,8449599696438547783828),(140,10470162529),(145,1153045214430691535),(146,15772156001),(155,30225580658762184805892100),(156,1324114368627269638),(157,218259904036963),(160,616564870247994037285955223720),(165,1315106069726666756),(166,8671014673466661413033),(170,4612100396326377136148),(172,810742502202318980),(173,8458606640825314068308624958464037),(174,1026919682631049348),(178,32038674285319895036256262),(179,11953940565911115702276),(184,633900564823228747904940826758),(186,819750800968704134),(195,15772491953),(198,1806001728584532012),(211,15790975927630359339028),(216,779213455781740692),(221,13577312602188096593959),(222,886458763716739078921877053478),(225,1396146124410445839),(227,8117540287063462060180),(230,128452426897000134244352014),(231,563000536660975669),(234,76473745654672370307825840),(254,8633945523490613641361),(255,8892384591956164354210),(265,1783483730447679532),(267,837769598330101906),(270,126035018141776923609833493),(276,73753182904656193364926645),(278,633901773527669423098173825172),(281,11437445232199360462895),(284,1396146124343336982),(285,15385147554160458506269),(286,616568497283720817802066059390),(288,103374594950228148538884118),(303,126035017979635242799349786),(307,38388006850641155605127190),(308,9187577559523157352663),(309,5192920853161189796119410466488524),(310,1144046262788087982),(311,11363757346092111814709),(323,15385147558008749203476),(325,8633945525139679756445),(326,9335106449725394895010),(327,9335106447525834768546),(329,9003002018649833898131),(334,262468981064678267941168398340),(335,9445881518349948297423),(336,563003285440045109),(338,1135012671898681500),(339,314474553079800153585719427120),(350,14093884496543291498527),(356,9408893426020367302818),(359,5172633493308538258687149508755618),(360,14020088513048594579485),(372,124804368744580),(376,216060880781411),(377,887298196832829572),(378,896305396087570564),(379,950348591616016516),(380,224307217989731),(389,11953868506667541897220),(390,11953940561512800755716),(391,12027664488512367419398),(399,954875284611965060),(400,1026932878649892996),(401,1026937276964839556),(411,12027736546106405347334),(412,13503584176538181550126),(421,963883583378350214),(422,1035941177416278150),(423,1035945575865442438),(429,1376353),(430,7674768869354344947848),(435,631423777865834847792350462114),(437,73753035317191154129739940),(449,15053020595190753755202),(451,923326993851793540),(453,99136086640987943144570948),(454,932334193106534532),(456,77078319244940828349309135),(457,986377388634980484),(458,119860593524899),(464,14020088513049064480837),(483,15237582624165011775561),(485,7933005284632488460420),(486,12654961887705280823366),(493,990910679572062229),(497,99135754568059523376398344),(499,123314603042287727034376258),(501,9261373529272213880982),(503,12101532540045925842961),(535,981902380739747986),(544,75264340174670879870623957),(547,990910679573102740),(551,77380587570808037050065044),(559,14020088513050473668653),(560,187468209094664),(563,999917878962077846),(566,1013428127551529110),(567,9408839397120100843670),(588,9076798002144061571207),(589,117660629868630),(593,8560050433308336906277),(603,1540323438047715398),(630,5192923329947888899567644306800796),(631,1135030266232471708),(633,9445746397715736682697),(640,139652338819167),(664,77380661380308926490812592),(674,222108194734179),(676,70126147119328882568274118),(680,123155772080193),(691,1062977070777794724),(694,1823994134176776196),(702,5192928283521803745930055792517254),(703,13134568226422339821604),(704,31133566489239492302766102),(705,9371959420870940672028),(708,1071984270166769830),(710,9408979025203169960124),(747,107598567378292548068548676),(751,107599010100150317097787465),(753,2271899778577775274351287710793772),(754,307042983687519092713074475045),(760,1121513966301618262),(765,1135039063399366860),(766,1080994217999302828),(767,1135039063399170220),(768,1135037413527748780),(777,13503521126143398363182),(778,9335097462319832735908),(789,1144046262788341966),(790,1080995317645164718),(791,1144046262788145326),(792,1144045712428351662),(794,1531345382561980498),(815,1909593318791725106),(825,9076870067985376272585),(834,9003002018100078477460),(853,1535760461839351828),(855,9445854496202495418584),(869,74357940935341590908985522),(870,4686035991410395021341),(882,16711589985),(887,1153060608667254972),(889,115154169283443240294711316),(903,1153061708313116862),(904,14093884498192089202719),(909,1148557008569901229),(928,8560320698775009263749),(929,1387212594783641653),(930,126033542186047456325828627),(931,136902621012040),(932,1026930671908069381),(933,1751958533056086060),(934,1842008532686258180),(935,9445818464106941358256),(936,50780640370982452858363954),(937,31133234447846165530722324),(938,37783433354950489835978772),(939,314474553079782138637319651376),(940,3547445),(941,12618144960200697258015),(942,3252489),(944,1769972931565568044),(945,124826092160020613624643610),(948,2695449),(949,3514649),(950,3547417),(951,3219739),(953,3350811),(954,3514653),(955,3514655),(957,3318049),(959,3252517),(962,3252519),(964,14352044320389790793794),(965,14499618272979467206722),(966,15200680126069894455316),(967,14794766178158820032578),(968,1819512527466643500),(969,1842030525603495980),(970,14942340130748496445506),(974,309517654545131344502293340220),(975,124825649627337670324174870),(978,99136086640974748803276808),(979,14093884496544566927454),(981,3137847),(984,3547447),(985,92368775725188),(986,138554573168781),(987,70125667467947571225600133),(990,311992928795602618697247981598),(991,900800198816596040),(992,38385793119740276307787798),(994,3547457),(995,3187015),(996,11990861078954968186946),(997,3285317),(998,3318085),(1000,981901280825409620),(1002,3252551),(1003,3318087),(1007,3023177),(1008,3481929),(1009,3514697),(1010,3318109),(1011,1878068121400131634),(1012,14610298737421724516418),(1013,1945622115810689074),(1014,1927607717301207090),(1015,864771401797632064),(1016,1134987379439861884),(1019,1878051627853299732),(1020,136901479956544),(1022,37782326446705681365180436),(1024,4686035992510107934751),(1026,136902084042816),(1028,1121513960731312182),(1032,963850593599782998),(1036,819735405523927094),(1039,1035908187637710950),(1041,1008886589873487968),(1042,810728206269186100),(1043,77380587593325485431103688),(1044,76472860084835697019748486),(1046,3416421),(1047,3449189),(1048,3481957),(1051,38388006967746293205008422),(1053,3449191),(1054,3481959),(1057,9408979023553701462238),(1058,15053047628335000698926),(1059,9445881522749001547966),(1060,2271904730338006202848682145497134),(1062,51177427936563469212387987540404125700),(1066,9076843046387409543207),(1067,3481969),(1068,8892362091552025682056),(1071,136354073264332),(1072,8892362086054467592393),(1073,1544768760739938326),(1074,1724912745834758166),(1075,77380587633871627382128813),(1076,633901773896676373164203933900),(1077,9335174021313602404500),(1078,633901773527669425848832401556),(1079,72846082639502610793832584),(1081,1396149973036736543),(1082,633902378470275642222282490038),(1087,3137895),(1088,983027757818548728225922727940),(1097,1400652473018236948),(1100,77380144848956864486310063),(1116,4990042282019735149658621567631494),(1117,122407650373614628820762655),(1129,15089819494550180372486),(1135,9076798003793396162695),(1136,80273342496798),(1149,954875284611965093),(1153,77380587593332632860598448),(1155,76473561187228334476247204),(1156,9371972920119111884869),(1157,810733703222796349),(1159,348491185633614272747359012979740235178194),(1162,26296424243129542303277076),(1164,1121517267924459668),(1166,26296534923593984560586772),(1172,38386863152510234679238678),(1185,9002984002601855197205),(1187,1031445275377049801),(1188,1058473471284535465),(1189,13134635782615975370820),(1191,9187541525778134745252),(1202,9076798003793396162710),(1203,8818336396984582242440),(1217,126035128867289459990429732),(1231,99136086640987943144554504),(1232,9003074085041039106244),(1233,15384967400829514850324),(1234,70126147096801536703266948),(1235,5192923329947815094563755007525026),(1237,9445881522749001416894),(1239,72846340934460285912645768),(1240,1787965339640979460),(1242,1148557009375502556),(1244,136349240836228),(1246,1116998822943662096),(1247,59155838735760517916455815964602900548),(1275,15033958496),(1300,208924121587772),(1310,12618036868861838114889),(1311,1720444885033271358),(1312,14093884498192558907423),(1313,1540282755446382614),(1314,114860497212369227316109380),(1315,115465033918152339079282710),(1316,9408852908468805959873),(1317,279807698323500494243930701892),(1318,1387155418501308469),(1319,1387155418501275701),(1320,9408812373322977894598),(1321,3383639),(1322,2810185),(1323,1481735960290443286),(1324,3383607),(1325,1265545583842967574),(1326,11474446839726003904543),(1327,3416445),(1328,14093884496544566927422),(1329,1153061708313116883),(1330,170428463505427),(1331,9408879927867479834831),(1332,1396183508611162134),(1333,12655038443398636167190),(1334,1540282755446104086),(1335,14020088513050473963612),(1336,1121523316177813670),(1337,1396149973036736534),(1338,11437373172956055117855),(1339,9445881522748330311893),(1340,12544348973408069525524),(1341,9408839395470833500310),(1342,8449599696438547349637),(1343,3383679),(1344,3137917),(1345,4685864854623212724255),(1346,7969952822025367494789),(1347,3121521),(1348,309521886228302930912586989648),(1349,1387141674136125469),(1350,1157564209166024768),(1351,1157562001754161216),(1352,9445872512251077689564),(1353,13208364209916567396422),(1354,9076811516241478590614),(1355,977386677893398592),(1356,9408979022452780179644),(1357,2810197),(1358,1860053722890649650),(1359,2629941),(1360,1144031964371361887),(1361,2535581006341135292622127065735221),(1362,9445881522748867182780),(1363,1148557007965921461),(1364,1544781406935744532),(1365,9335174030110970544343),(1366,9445854497302006997205),(1367,77078356174465470442569944),(1368,604182446986724954956697960520),(1369,3121461),(1370,141295700901952),(1371,12654934865557425012774),(1372,2548021),(1373,3416405),(1374,1589821251701473300),(1375,128105990357056),(1376,73753182891143743537709225),(1377,74357498236005668642955430),(1378,8523368657784919367830),(1379,3449173),(1380,25692699239112873404039188),(1381,115465033918161135642271766),(1382,9445872513900343959613),(1383,73752777004220180550230217),(1384,1720444885033402430),(1385,9445881522748867313852),(1386,14093884496543291547703),(1387,14093884498192558989367),(1388,9408979022453115945148),(1389,8560320698775009566884),(1390,8633945523490613698722),(1391,9445818456959310561481),(1392,1387155418165714980),(1393,14130714927699797540944),(1394,3023207),(1395,9445872508951536042172),(1396,16980549716),(1397,1787965337157812228),(1398,262470492037476332793191841836),(1399,9076901584935490994326),(1400,9003024538847128756372),(1401,1080994217999245484),(1402,13134550210372348305444),(1403,11363649242107861958661),(1404,9445881522747390746814),(1405,14093884491596093440062),(1406,9335025395928627650708),(1407,14020088513050473570349),(1408,8560262140434176327816),(1409,3416373),(1410,1139543210634780829),(1411,2793781),(1412,2924885),(1413,257522057164249056065618214932),(1414,7969952819276588228755),(1415,3514709),(1416,1153060607593250925),(1417,3383655),(1418,77380587521269540660576461),(1419,100061397041175),(1420,1531270607113969684),(1421,1148557008301629628),(1422,309521886228262385869476298788),(1423,74357239914028594649227462),(1424,1144045712428294318),(1425,77380144857964063808397509),(1426,139644487065687),(1427,77379886544991440625787077),(1428,1720506457818644542),(1429,1391646373409341462),(1430,3137879),(1431,9076811514592278274246),(1432,4612235510911798231069),(1433,9076770979995400183955),(1434,1391681012522254396),(1435,136902620020790),(1436,972895730301067411),(1437,7969952819276588228756),(1438,1121515617717125216),(1439,3121463),(1440,314474552304843223513463930918),(1441,15975452360722967052326),(1442,74961592143371466979074180),(1443,12885696576),(1444,9408965501208202059959),(1445,9335097462319832473764),(1446,1400688211777126460),(1447,1387154318989631508),(1448,3468402264857574031380),(1449,1724930340168548422),(1450,9445881522749001547998),(1451,841868142865338988141386137620),(1452,1724948484660625468),(1453,1572961),(1454,5111771407403575510474127448834244),(1455,1387141674270367780),(1456,2150183033198643116711202311913476),(1457,13134635782615975370788),(1458,314470321470415540720478142508),(1459,2793801),(1460,886468435123296013548869959702),(1461,76473561146694288360972484),(1462,77380587570812985120686244),(1463,886458763938104537795170590758),(1464,1396149973036736550),(1465,9335106447525364908189),(1466,13825794191),(1467,2695479),(1468,12654934849062871531528),(1469,13134568226422340083780),(1470,3121495),(1471,3514711),(1472,2810167),(1473,9335065929974743187652),(1474,9076843046387410083975),(1475,11437553318590417379366),(1476,1711437685778513980),(1477,13171484235866900856880),(1478,1396185707164639263),(1479,13208422760010325221446),(1480,74356907868128918665224327),(1481,9445746396616225038537),(1482,12080390196),(1483,8412616123095850721344),(1484,136901411995702),(1485,136903560536150),(1486,9445872500154570481865),(1487,1121513966301528128),(1488,9445854497302007029976),(1489,1153027620231053373),(1490,12581242475300793319484),(1491,1540282755446382662),(1492,309521885785468468857410125844),(1493,12581165904211053658180),(1494,9187541525778134745284),(1495,105565330874422),(1496,9445818456959042117839),(1497,1153058409375523029),(1498,1400671166997774358),(1499,9408970004258610659534),(1500,9445746396066469306525),(1501,28412966863738020437475350),(1502,3468379737511575330854),(1503,14020088513050473963580),(1504,9445854489054595850375),(1505,116561118240852),(1506,11437553318590417354774),(1507,12886278241),(1508,63478344906699133715569547204308222012),(1509,1148557009039925461),(1510,9445881518900173889726),(1511,77077581330140232613699719),(1512,12101573076290862874641),(1513,136903425531988),(1514,9445872500154570481852),(1515,864796144030826669),(1516,73753035317191154129543332),(1517,12544240884268099321929),(1518,98966516178965),(1519,3121493),(1520,40546159957512829663711936759556907028),(1521,114860497212360430753120276),(1522,2531609),(1523,77380144857962415681773744),(1524,9408911461862038323366),(1525,8302021240249378193558),(1526,2810165),(1528,5192920853161189796119410466226348),(1529,9408852906269715513494),(1530,819754093932625941),(1531,8634116660276118233255),(1532,1144037465621381325),(1533,1387155418031472676),(1534,12886179937),(1535,16711491681),(1536,1080994217999442092),(1537,92368641007625),(1538,6896623450106886374054148761600020),(1539,77380661434359820882550991),(1540,16912449633),(1541,138555176222784),(1542,26297162157928486757777430),(1543,13208364209916567396390),(1544,70126220906302428157116551),(1545,1265562078530912276),(1546,9408852906269715611798),(1547,8892344050210917417096),(1548,9445872510601272983675),(1549,631423777865852868787929751714),(1550,792725353370058887),(1551,102761830983071316857487369),(1552,1153045214430691423),(1553,12544348966810663952413),(1554,12654934852911363571720),(1555,633901773896676369315980345541),(1556,767600205018338591858888204310),(1557,9261364533069014925476),(1558,103374594950228149008785430),(1559,14093884489946423025695),(1560,76473745654667421699965096),(1561,9408812373322977894601),(1562,9335025395928628043977),(1563,13208440776058035019846),(1564,981897982156210240),(1565,6494033123002691993736),(1566,11437553318590417379350),(1567,1878139039900123186),(1568,14020097521898996146236),(1569,940910600596194861120471334972),(1570,9003002018649834405909),(1571,1711436584052031547),(1572,1720444884831576111),(1573,864791189852258327),(1574,77380661380308928101482672),(1575,13134568226422474448964),(1576,633902378470248625024578281678),(1577,940942028867007175288410374204),(1578,9408979023553500029150),(1579,1040449725718405270),(1580,999917878962077719),(1581,972895727079120967),(1582,7121262964898364047376),(1583,1603340298196131908),(1584,1720444884026376251),(1585,15237433991081509568534),(1586,579421832775745762476176982148),(1587,981902380337037398),(1588,7969961829224622252167),(1589,1531274456948449348),(1590,99135754586070623149162501),(1591,1720506457818873950),(1592,2854839792045954126928880629707672437950742690),(1593,1117025213370474697),(1594,604183655912936430039030988932),(1595,9076883578782177681577),(1596,70730573144651400432124101),(1597,9408961006405741690977),(1598,2941239),(1599,1121518367436087446),(1600,9408961006405808742613),(1601,69823657410009289765077124),(1602,65289669010057028514799751),(1603,1711436585126035547),(1604,574473094970082794893887996036),(1605,609136625549358428175966994566),(1606,70125925758396699048984712),(1607,15436906723),(1608,8560262142083443769477),(1609,574473094970082798742581878982),(1610,73752444949314404689027219),(1611,1080995317645164735),(1612,136352931848208),(1613,1144046262788145329),(1614,42540427911505465998566319173846450333),(1615,8117490733720443977873),(1616,9445881522748665798861),(1617,9408961008055680303320),(1618,9113790571682373214356),(1619,1144046262788169902),(1620,9187550532977523703905),(1621,1396151622304153631),(1622,1067478469435760772),(1623,12027664488512367419431),(1624,421967749342159459622661963987299036446724),(1625,13208337187768711651407),(1626,591805464962424588981524570308),(1627,1148538315999994054),(1628,9408961004756541432034),(1629,14020088513050138124341),(1630,1076486768202145926),(1631,332154474597789664431181637717706300211351),(1632,12987016787982040137801),(1633,314474553079800153585719410768),(1634,9408911461862038323398),(1635,14130768977492731273276),(1636,1035950524204638342),(1637,9187451443338951557268),(1638,633902378470239620021729198242),(1639,348491185613331859818718580726797480648852),(1640,9445872513900143747292),(1641,42540427933790804778730351012907417797),(1642,77077913385045457242562722),(1643,29319919527919614859804694),(1644,1540298698834763798),(1645,9408979019154983493822),(1646,4990042280206309504225034221305990),(1647,13208377720165357969481),(1648,8449622216635707965641),(1649,1121526065091354820),(1650,9076770979996407218326),(1651,12618036868861838041110),(1652,1148557007496159389),(1653,1121527164602982497),(1654,56826646987983072070380302455825514500),(1655,272378244514564324466885181462),(1656,75264192600710592740270276),(1657,314473646385435442613838397520),(1658,34714098371530974360876913147404806476809793323014),(1659,9408965514402811355326),(1660,73752924596188818204934345),(1661,9187518998432538239112),(1662,9445872506202488479932),(1663,77380144848956865694474416),(1664,1616862093402554430),(1665,267426484283635822124312592404),(1666,1540353673946374166),(1667,12544240884268099248148),(1668,13134590746619634556964),(1669,9445818456959444779209),(1670,9445818456959444771017),(1671,1531276106215890964),(1672,1540278906820018231),(1673,75566940623003906559590578),(1674,9224493560170953719986),(1675,103670074941846170930438166),(1676,1387141674270367764),(1677,38388006967726499579748405),(1678,9187491980684071469249),(1679,9003002018649834406021),(1680,9187469459386929922181),(1681,9408970018003512787175),(1682,11437553330685716389941),(1683,633902378359595187678180262094),(1684,9408924972660920205478),(1685,633902378359608698477062373582),(1686,1387190602873348146),(1687,8449581680390569533588),(1688,1139528917520589001),(1689,2576128490155799620174094440783916),(1690,604186074354943536044875022504),(1691,9445881516150320775343),(1692,77380144799411771899830473),(1693,8117540287063193264261),(1694,36875853429412795251048468),(1695,9445854496202428186825),(1696,9445818456959444811921),(1697,9335137992517187502225),(1698,74357719601440902302261449),(1699,9408884439714182586569),(1700,9445881521099398504670),(1701,72846340893922941463986312),(1702,1013430876867518665),(1703,9445881514501254799550),(1704,8449581680389965119635),(1705,12654849277920501211156),(1706,11363577191111095369757),(1707,8523368657784919343254),(1708,77380587606841781669765277),(1709,9445872506202152771741),(1710,77380587633871626241056925),(1711,1153060606586691772),(1712,1130525566757953671),(1713,70126220906306276448305288),(1714,1058463014783000629),(1715,9445872495206566863053),(1716,9335065929974743187604),(1717,9445746397715736682641),(1718,257522057164172478927826354196),(1719,9076770979996205965462),(1720,9445746396616225005713),(1721,15385134050509878386741),(1722,9408961008055680172233),(1723,8302034753247350726857),(1724,968389930576437382),(1725,1008928926910300366),(1726,4949492321115697447302158857339077),(1727,8634089656273023344775),(1728,9003056070092773687460),(1729,25692699239116721896177684),(1730,8302007727800557535380),(1731,9445854496203099398360),(1732,1860038328989499447),(1733,9445854496202428293336),(1734,5192923331761572821935160869372066),(1735,1153061706366836926),(1736,4990022473165680938140083596443780),(1737,2793783),(1738,9445872510601273245907),(1739,1540287703248609299),(1740,27808503967445353358573588),(1741,15385147558008279416877),(1742,115465033918153988346724374),(1743,1400671166997897238),(1744,28412966877252667945951263),(1745,1031442526463664276),(1746,4686022490505305563183),(1747,11474446838077608960055),(1748,1873545279245434935),(1749,14093884498193632993367),(1750,1076477972109123718),(1751,4990047236500344315685013342699654),(1752,74357498236005667703169159),(1753,9408961001456731234497),(1754,71637415074307212777652360),(1755,73753035317191154398240964),(1756,9003002018649833898067),(1757,1148554810352263394),(1758,77380440041904638860730569),(1759,131957302001805),(1760,8560262138227098968133),(1761,77380587633871626576560285),(1762,9445818456959444689053),(1763,9445818456959310536905),(1764,9187451443338950516757),(1765,9445818456959444779153),(1766,633900262407274883261902012628),(1767,31133234447846165530992660),(1768,108202919607636519910301769),(1769,77380144799411771899814089),(1770,1540282755446358035),(1771,8892344070555641061533),(1772,2555846082366163931527589801771038),(1773,12618036865013211799574),(1774,107598567378292547061915721),(1775,15385147574503101579341),(1776,14094852773211485429791),(1777,7708197100478707265419444872511524),(1778,1139534415213011140),(1779,9445881507354093674697),(1780,999917878961578119),(1781,8523409192380991725769),(1782,1720444884026613847),(1783,1540281106178916383),(1784,252563344724350999821138575364),(1785,2576128491667288936085707345477676),(1786,8634089656273022886021),(1787,1022438075987951764),(1788,1080990362929848399),(1789,30830043577577798159613956),(1790,1747451633954234372),(1791,8892402627796626940069),(1792,136905774579814),(1793,1008926177124515936),(1794,262470492037476332790507159556),(1795,999917878961954963),(1796,1277969),(1797,954848888547090453),(1798,116558701961237),(1799,1067474069576982676),(1800,2150173130585465956269840052797468),(1801,864795044384989340),(1802,8560329705974398263431),(1803,119687567288493311217205314),(1804,17614096571487847391846150224063021060),(1805,66498890031625530464845957),(1806,1396163717401862197),(1807,74357830308926942525276326),(1808,2150187984958800258232302042628102),(1809,1153060609539793084),(1810,14093884498193834369086),(1811,238045743972360),(1812,20771479616327491572077834781940203566),(1813,108202919607636519171989555),(1814,9408965514403885097150),(1815,77380476948900286828101758),(1816,1925313),(1817,99135754595085519656919108),(1818,9445881521099197178046),(1819,1860038328989442086),(1820,1540282755446259767),(1821,1153060609539793116),(1822,9003069581441411481768),(1823,15385134050510213890067),(1824,12617996332616565317651),(1825,15772475569),(1826,9335065929974877429893),(1827,10884056418588134064165),(1828,9187343344851655966889),(1829,1925217),(1830,9408961003106803908777),(1831,17114685609)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2540097,get4 s2540097 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2540097 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5360a68e4b1401 0x293c4e6ca9f05c1 0x19fc515895904fa 0x38c44c981e10cf2) (w 0x9f471d8a2a953f 0x33c6cc87c1094e 0x78434886a113e2 0x2b41048e311326)) (q (w 0x28ac2c8875697df 0x2804102872b1446 0x1acc0978133114e 0x15944ac8a0f17de) (w 0x172c54f817d049e 0x38c44c981e10b9e 0x23c23abce43142e 0x25646b287c1018e))) (q (q (w 0x38c44c9897703c2 0xacc3ab89df049e 0x5344c9824912ee 0x38c45138e4f145e) (w 0xcd406c8b68829b 0x5360a689388eaf 0x229e35c84ad0db1 0x61c0a6430b8616)) (q (w 0x61e0258b90829b 0x21ba478c793109d 0x18245764a9f88fa 0x173c2e5894e8c13) (w 0x2da61248938929f 0x1aca5c8c2511271 0x27c64f8869108f2 0x4a450084e31195)))) (q (q (q (w 0x1ba45c889930266 0x172c2e88a2b0cf2 0xaa41598e2e97df 0x4926b2c5cd0ba2) (w 0x11fc65241259722 0x277c04e8aad09ba 0x25dc1048a4f0446 0x2804127895904fa)) (q (w 0x264c09488cb024a 0x232e5b48bef1722 0x1e6c52c8e1d13e1 0x25640928a011196) (w 0x2e444c98d65049e 0x232e49c8b6912ee 0x28bc43e86b70db5 0x28045278e4d0eb2))) (q (q (w 0x9f42ea8939024a 0x19f44ac8a0f13be 0x264c465867f0cf6 0x2da44bb8bef1722) (w 0x17340a6864b1446 0x1064681414d8b96 0x24e233fc0ad0602 0x49450048cb849e)) (q (w 0x6a4efc14d0e56 0x82411182350112 0x2e1c22f8bbf02c6 0x1d643d886b704fa) (w 0x38944418a5f1116 0x57c5c340898566 0x17344a4858712ee 0x4cc500445f8b9e))))) (q (q (q (q (w 0x2e444c9871f1293 0x22450b49f1829a 0x1ec44bb845f16d3 0x2efc49c887d0492) (w 0x26cc465895904fa 0x1adc3508b911326 0x277c51589f1145e 0x49450087351446)) (q (w 0x161c5b4445f829a 0x38f4124817712ee 0x283c4a788cb12b2 0x280439a8a2308be) (w 0x1a9c4f88a2f024a 0x264c4ef8a2b0d42 0x173c2e6814d1722 0x16ec49c41259366))) (q (q (w 0x1bea0a6c1251446 0x117e30286b7198e 0x2efc31d82d914c1 0x20f452f8851110e) (w 0x18142ea88391626 0x2b44d142d98d6e 0x1a9e53688648b9f 0x33c56b886594d6)) (q (w 0x138c37448cb8566 0x2f6a2e5c5cb0ba2 0x1e9a4a7c6d917be 0xfa431f49df96a6) (w 0x196441d8dd093e3 0x18143d389df110a 0x65c7244a018656 0x1a8c517870b0336)))) (q (q (q (w 0x17342e881250d5a 0x5520cbc9391722 0x172c4a445cd815a 0x66c0c9824f0546) (w 0x388c3548b911326 0x64e49c81250d5a 0x285c4bb808912b1 0x26cc2d48249049e)) (q (w 0x264c0a68197024a 0x24e40c98a2b1722 0x536180843a824b 0x38e20c9c2a91c39) (w 0xc044d1419789f6 0x12b4635419b815a 0xab463042a38602 0x174620685368b97))) (q (q (w 0x1d32351c0cf1485 0x1b6a49cc0c5019a 0x1e9a4a4c6bb04ee 0x68431c49598d6e) (w 0x1d7410949778c7a 0x9024c9c1a300aa 0x90606780350066 0x14ec29c840d090d)) (q (w 0x283e3b087829367 0x1c3a50bc39b0c7d 0x283c09c4a238e4e 0xad41568790941f) (w 0x28be5c78a609457 0x10646ef4a6d8c0a 0x2da63c1813896a7 0x2e3e39984e31ab5)))))) (q (q (q (q (q (w 0x42a53ec0b714f9 0x194c2bb40298052 0x2fbe0e4863c9723 0x6223abc1630ead) (w 0x494513415d82ba 0xf241df863c824b 0x18f638c89aa877f 0x24e43a6833508b5)) (q (w 0x1e3c40784c89273 0xe0c15183368f1f 0x1b6a151c74d0fb2 0x138461c47d98bc2) (w 0x1eec1634a2789a2 0x1eee35a86f8858f 0x1bea635c6bb0db5 0xd545b04ca58566))) (q (q (w 0x116c07383c30032 0x10ec1cf8a431a1e 0x1ee21aac4190872 0x2092144c289031a) (w 0x2d4c1c147b98026 0x209628185090d6e 0x1ee6004800f0f71 0x331e13c8147044d)) (q (w 0x37323ecc27f0fb1 0x2ca42c44d658e46 0x1c643608cd09653 0x257c4b0895312b6) (w 0x9d46354d9992a2 0x17242e38a9c84eb 0xef41e2863898d7 0xaf635f82bc878b)))) (q (q (q (w 0xbe235ec6bd0705 0x331235fc74d0546 0x377e2cc86170a8e 0x1e243e583270619) (w 0xe7c264880d101e 0x12f425687e8861b 0x27ec27188c48f13 0x179c2d785668f97)) (q (w 0x1e3c1d18a169c47 0x2a721dfc3bf0916 0x185c70f421b8436 0x1c3250bc6950a8e) (w 0x1ee2165c6990596 0x256c26784df180e 0x25444b087191b32 0x19bc2b147b9824a))) (q (q (w 0x151c2cc856292b7 0xb2609282c88b33 0x2c9a0cec1250339 0x4945f84961824a) (w 0x2dce0928b72964f 0xa2a5aec12516b9 0x494135428b824a 0xa36092828c84d7)) (q (w 0x22147c125051d 0x4944d34009824a 0x7f609281fc934f 0x4a007c125001d) (w 0x4946384013824a 0x306e0928c1a97e3 0x31e21b3c12506cd 0x4940ff4c71824a))))) (q (q (q (q (w 0x31e60928cbe83ff 0x319265fc12519a9 0x4946c64c65824a 0x3d609280f499ab) (w 0x2b72666c1251999 0x49464e4add824a 0x5060928140993b 0x37d26bfc1251afd)) (q (w 0x4941674d8d824a 0x4960928bf6859f 0x34cc57682b91bb1 0x24009881897ef) (w 0x1fc600987f09033 0x24009800f103d 0x2a6e54d8dda903f 0x16c40a785eb0ac9))) (q (q (w 0x36663d88a748bd7 0x37d600480130f65 0x1a0462a86430459 0x1b0437686ef0cc2) (w 0x9f437046438a76 0x38be32b82209c3f 0x3602718c79305f1 0x3c3f84d818b3e)) (q (w 0x67c17047f18012 0x1e4271cc2210036 0x254271dc27304f2 0x4bc4464e3d815a) (w 0x390e196845a911b 0x254a2adc5430ab5 0x180c3874e49815a 0x390e06c8e429c97)))) (q (q (q (w 0x23a2726c5bd19fd 0xd402a4e4f8192 0x39c08d83010612 0x1d74064835508b6) (w 0x12d424587891bb2 0x15620c843b097a 0x1d760f881fb0339 0x1c2216fc2df077d)) (q (w 0xd3c1eb83bf87b2 0x135e26b8c389ca3 0x24009800f0029 0x394e09c8b70802b) (w 0x193a72ac3ab06ed 0x88272bc40b0b7a 0x37d272cc279028e 0x3c40c4df5801e))) (q (q (w 0x7c13c81369033 0x9e628688d6826f 0x386272dc1c10271 0xc041aa4e198606) (w 0x183437d4e5d8876 0x6960d282209cbf 0x18ea624cc4905c1 0x2bac3c44e618c1a)) (q (w 0x10ec21b80a30162 0xcac5bc84569cc7 0x179c340895a9ccb 0x37c24adccd10b62) (w 0x68c0a54df1878a 0x39a61cd83589ccf 0x308c26082851749 0x16a46d7858a974b))))))) (q (q (q (q (q (q (w 0x39ae13685869b5f 0x23d2736c7dd06bd 0x39c65028e6f89fa 0x23d4133c0c904cd) (w 0x39d628688f49ce7 0x10ea73bc39f0f1d 0x1c545524e799c32 0x370e3958dc2954b)) (q (w 0x2efa5a5c14f1695 0x186c2c34a87950e 0x39f6268885e9cf7 0x14f429c8dc507f2) (w 0x39fe230843a9b8b 0x217a6e2c7231b89 0x217a740c3fb080e 0x14fc28d851509c2))) (q (q (w 0x371639184111b8a 0x3442741c2011151 0x4a44674ab7956e 0x3a1e208853e9d0b) (w 0xc1c3c74e898e5e 0x13ec68b8a428f1f 0x106454d8bda9d17 0x2f6e08f88f49537)) (q (w 0x2aec3b58b7f06a9 0x2da2746c7a90f5e 0x1cbc66842f185e2 0x179c2d8856496d3) (w 0x3a462fa819c9d1f 0x32e24a5c94b14dd 0x14d2749c5a90c4a 0x294c6884e958a4a)))) (q (q (q (w 0xc04195843b0fea 0x1ea411a4e978832 0x376c5968a609d33 0x389e713880a9d37) (w 0x39a74ec19f0c75 0x2a0c4744e9f809a 0x176c7144ea18566 0x134427080129c53)) (q (w 0x2eae5d584369d47 0x118221bc9bf086d 0x1bea230c43b002e 0x90407341c5838a) (w 0x26fe08e88f48483 0x265a752c12f1151 0x93c1258ea7937e 0x18fc1e0863a9d53))) (q (q (w 0x390c1968b788783 0x2de65bc8d109d57 0x37ea756c11d11b1 0x3ab44a24eaf8066) (w 0x3aa44ae8ead84a2 0x1a3438f86b29d53 0x3ace18f8b5c9d63 0x23d2612c04f1849)) (q (w 0x138473e4eb58192 0x17a418985669cfb 0x145428d885e9d6f 0x2eae1808baa9d73) (w 0x3aee0ce81251cf5 0x1ec441e8e2b0469 0x38ae6ed880b100e 0x16044018abb02b5))))) (q (q (q (q (w 0x150c18084191bb6 0x2dfc7218e6282b7 0x1ea43d785091576 0x82415982351252) (w 0x2b5c5968ba68b03 0x3882596c509064e 0x290c22d8509006a 0x10643b3880301ce)) (q (w 0x160620c8580974f 0x39ca624c2b51891 0x390e3918a390832 0xf1419680a30d7d) (w 0x215c22d843b0aae 0x21e45298ac7105e 0x56c0a4887110ee 0x12f41808b1d177e))) (q (q (w 0x1afe20c85d50f3a 0x116c1e2832d0545 0x294c58788531bb6 0x2c44158833105a) (w 0x194c68185570146 0xc043ce84bd0d7e 0x152151c5d50832 0x2c3c22d8a43078a)) (q (w 0x1e8c52988570ed6 0x1afe111879b0f42 0xdc05180b11be1 0x8dc111845b0a86) (w 0x1d645298a9d10ae 0x21f443888790f62 0x8242ea8419177e 0xabc1e28bf68f3b)))) (q (q (q (w 0x8d472c845b1486 0x1d645298853163b 0x20d4415882d0f62 0x10645518557097a) (w 0x1ae432982090baa 0x37c613e82a30f3a 0x1d6452988571639 0x21f443888790f62)) (q (w 0x376258ec2090832 0x116c5218e59878a 0x1e6c3d08a5310ae 0x387c21a891d0446) (w 0x1ae46f88307163a 0x9f420c82a30f3a 0x396258ec2090baa 0x215c22d8a43023a))) (q (q (w 0x1064438887914a6 0x32ec32b86be9be3 0x2b413e84191be2 0x3aa40e784ad097a) (w 0x26dc2938eb50d7f 0x28c439e86f50baa 0xb5c51b8a131c86 0x78e0f18e609be3)) (q (w 0x37cc576833308ad 0x88c10581e3109a 0xcce02780e683c7 0xacc5278ab91c39) (w 0x390e51a89791573 0x78a72cc0ad1d51 0x1bcc66384ad0292 0x215c72c81551752)))))) (q (q (q (q (q (w 0x21c443c875914a6 0x106435b8bbf10fa 0x17540338ea904fa 0x25fc0678b1c83c7) (w 0x9240338e4303c6 0x1c7c2938ea904fa 0x2a0c47b46f38e6a 0xd3a541c97d0566)) (q (w 0x2c761bc837d079e 0x1fd25d4c6030b11 0x86e21d8b0b0436 0x2c2e284833119dd) (w 0x215c52782df0871 0x1eb40948b031576 0x2b470e89290f52 0x9244be82b3019e))) (q (q (w 0x1bcc4dd8a3b1466 0x1c7c2938ea90832 0x32ea16fcdf10e6a 0xab42848a5f1c52) (w 0x3a6c5008803056a 0x32ea379c6b71bb6 0x3a3470e49bb8c6e 0x39241598a33819e)) (q (w 0x26b450a824912e2 0x1c7c754821905be 0x2cac11142df9be2 0x376c09d49ad8182) (w 0x140c3f38b7f0fd2 0x1ea43d782fd0a12 0x106411a85811252 0x160615986b70412)))) (q (q (q (w 0x38e2595c32d1c09 0x38623e2c7c50eb2 0x21f47318b89095a 0x34c59687c50ffe) (w 0x1064159858101b2 0x234a2c0c20904fa 0x1e5411185450eae 0x1f9c5a9883d16fe)) (q (w 0x14242818b03104a 0x24a43d487ad0f5e 0x106435b82b3046a 0xd522a2c20904fa) (w 0x1e8c529876b161e 0x1d5e52783558f36 0x32ea3cace0f0bfd 0xbec2e9843b17be))) (q (q (w 0x39a412c5690aca 0x7c00b89a30ece 0x24e45b08d52965b 0x18145858383165a) (w 0x514412854712e6 0x88c113865b041a 0x73c1aa84bd095a 0x99c471493997ea)) (q (w 0x5142a38824965b 0xd54379822712e6 0x19c13e854b0832 0x1bce0e784ad0d6e) (w 0x2bac2e780511cd9 0x280428487891c32 0x12b435b827d0656 0x2c3c73c4b53839e))))) (q (q (q (q (w 0x89c3cd87a3078e 0x25cc2a38825028a 0x1bcc06280cd16a6 0x16045fa81cf095a) (w 0x9f42a582190832 0x31635b80671d52 0x86420c85451271 0x1adc033827d0a96)) (q (w 0x234c17c87ea8b03 0xacc04480d90f8a 0x10640518bf50412 0x1adc033827d0432) (w 0x222c3e18bc88147 0x88c3e28b0310fa 0x82415980d901a6 0x236a069c6b704fa))) (q (q (w 0x28c06982f984ce 0x106472180c50b02 0x9f433d85b50a96 0x1d5a051c0671d52) (w 0x25fc062c0ad019e 0x9f412480670146 0x1c7c16f854b1d52 0x2a0a069c9bf0e6a)) (q (w 0x1c7c0698a3b0492 0x19ac2b440d3937e 0xa8450242df8cc2 0x16060698ea9146e) (w 0x1f9c110854d0db5 0x303a2a6cb0314be 0x99c47446f39a02 0x393c35f42679412)))) (q (q (q (w 0x1bd438e8a030baa 0x16044d4841904ce 0xf0c02a426781a6 0x34c13389fa80ab) (w 0x3032133cea90542 0x1d5e1968eab0066 0x99c3e2c11d11ed 0x1606124858084cf)) (q (w 0x38f411180cf06a9 0x34c10c896f0412 0x3aa413e82670a96 0x17fa133c58100ce) (w 0x57c11b41ad835a 0x3aa41508266904b 0x13f41588da084cf 0x281c2c0897d11ee))) (q (q (w 0x34e754826701a6 0x2bb2133c80111b9 0x1be415e82c50c16 0x297c4448aff0e22) (w 0x200c5bf84bd095a 0x2b42868a4316a2 0x1e741aa42b18d6e 0x387215ec0ad149e)) (q (w 0x34cc70e42c58f62 0x12f425687b1078e 0x1d5414187ff0fea 0x152c2ea82a316ae) (w 0x1adc05689810832 0x12b457642a386a2 0x1d545858581897a 0x1adc20c85d50a86)))))))) (q (q (q (q (q (q (q (w 0x1c4635b8da50c0a 0x10ea3cec0c90561 0x2aec3f38ae10a9e 0x12f42568ba71606) (w 0x10642ea87110eaa 0xa0c13b8209015a 0xaf635b80cf057a 0x1df40a5801f08c1)) (q (w 0x1e7447a44618e96 0x1cec3938a311472 0x1c4675489b7132e 0x266c4c0879d11b9) (w 0x1ce438f8735132a 0x1c460698ea90e22 0x2824501879d11d1 0x26a44c587210e6e))) (q (q (w 0x34c7548711140a 0x1c445478a368e23 0x7043de471181a6 0x1ef670e82370f3b) (w 0x1c42400cbdb0e21 0x1e42069c0d3168e 0x194c1e647118ef6 0xf36500832b147a)) (q (w 0x34a469c60509f6 0x1ea2069c80104a2 0x10642a282350a9a 0xacc10486b704fa) (w 0x2a6c36885568a8b 0x20b42a1830102b6 0x153620c8ddb1006 0x22a2400c4050a7d)))) (q (q (q (w 0x14fc20889398236 0x3242868b51094e 0x121c0568a3911ea 0x28ee218845106a2) (w 0x233a51ecdc51271 0x23d451e8a83822a 0x11441a884871476 0x2f6c5024a3b8862)) (q (w 0x28ee7548a3b147b 0xb0c585c24512f5 0x290c5bf88890e02 0x1adc47a80c90a1a) (w 0x1c1c1734b539472 0x246c73e828b1aca 0x11442188a830c3e 0x2d4c29888f50406))) (q (q (w 0x16f41018e570c06 0x2d86200865096a7 0x28ec4e88b531479 0x28ee7538a3701a6) (w 0x3244db82b11471 0x46c20388a88563 0x14e4091851510be 0x4446cc4b539492)) (q (w 0x106421c8b510ffe 0x24e25d3c0c9015a 0x145442f4bc9881a 0x1034043853b00de) (w 0x46c4548c990402 0x129c5a984871bce 0x10c4122897b174e 0x28c41588a8308a2))))) (q (q (q (q (w 0x3a9c06988f5146e 0xac651e8a3b1d52 0x2b7a2a2c0cf0a89 0x9241584a3b8906) (w 0x10642a282f895bf 0x14346cf42f980ce 0x2d4e06782c314ea 0xbe617c896311ba)) (q (w 0x23e4056827d1239 0x2b7c17c899b12fe 0xc041aa42f99d52 0x342a5efca4f1b06) (w 0x15421c4bf58906 0x1dac5878d111486 0x1563cd87a314a6 0x824056841917bd))) (q (q (w 0x47446d4bdf819e 0x34060338bdf181f 0x2fd452984f50d45 0x247452788e30f36) (w 0x9f468080ad181e 0x263c2a08dba8d47 0x26345cb854d0436 0x399210dc3510832)) (q (w 0x263c0a580510606 0x1e4450b877d1176 0x8dc15f815f0e96 0xd547468ae11c3a) (w 0xa0c36a821b0a96 0x2b420c8bdf04ee 0x2e9c25e80cf0412 0x28ec4c2414b9d52)))) (q (q (q (w 0x23745d384a70296 0x2b7c03386a312c6 0xac40698ea905f2 0x1ea425387f68297) (w 0xbe63e289988437 0x2474479414b8296 0x2c5a351c0ad12f2 0x175435f891d819e)) (q (w 0x19c29386a303c6 0x34020f1cea904fa 0x25fa351cea904fa 0x19ec2418eb10146) (w 0x3144b889690b6a 0x19c15881e30d46 0xaf2051cea904fa 0x34420f1c0cf0546))) (q (q (w 0x1ec4529823710aa 0x1ffc3fa85410b52 0x15345ab8d03131e 0x2b420c83510602) (w 0xa8e2a580cf0412 0x156067841900a9 0x200c70e81111485 0x1b543f587e70f62)) (q (w 0x263c2a188dd174e 0xaf606782090832 0x14fc28a83ff1871 0xaf414f8a270a72) (w 0x1545278285116e 0x26142df84831d62 0x78c4cd868d0546 0x2b415880d30baa)))))) (q (q (q (q (q (w 0x28c4b1899500ce 0x34e7548adf0296 0x387411b81c108c1 0x3a3413b828315c2) (w 0x33c06980c506aa 0x19c05189630412 0x2b40a5841915be 0xb6c16240a39d52)) (q (w 0xc045ef843b0ffe 0xbe2069c0ad0832 0x15452740a38146 0x2b4150896f0a8a) (w 0x19c0518ea904fa 0xa0c3ce405595be 0x69c70e82370297 0x1ffc58784fb0f62))) (q (q (w 0x33c5d3843916a2 0x262c10484b5015a 0x106456f805512c6 0x15617c80a31d52) (w 0x152051c68f1b5d 0x2bea02ac2b104a2 0xc945d441a790fe 0xa8e2db8bce83c7)) (q (w 0x10e2158c7df0c71 0x2aec6aa843b0f1e 0x7c18642bd9606 0x89421d843908b6) (w 0x2c0c55d8b7f1aaa 0x106411a87a90f5e 0x7bc0ce401f8412 0x218c52141f983f2)))) (q (q (q (w 0x1ccc27d8a04858b 0xbe63678997156a 0x2b4111813717f5 0x28143998ea6826f) (w 0x3a62186cbdb00aa 0x142428182b3057a 0x217a15ec2090832 0x3032230c4cf09be)) (q (w 0x7a2a2c163066a 0x2b6200fc5030566 0x2bea2a6c4e316e6 0x45447a42b7856e) (w 0x39da35fc8cf0d47 0x1d64527478f8786 0xb1416d880b10c7 0xb6e06782091486))) (q (q (w 0x21fe4df8245132d 0x24e251dc2a91745 0x11442188adf9366 0x2e9c25384f5140a) (w 0x68c1444b1791ea 0x70407f825b0513 0x1d6411b8a4f15c2 0x2d44162880b0f62)) (q (w 0x8240678b171486 0x154367887f12f6 0x26fc75480ad061a 0xaa474182e681ff) (w 0xa6c73782c50262 0x824067812b119e 0x265c07f824512f6 0x154754830d137e))))) (q (q (q (q (w 0x7e15e801e81ff 0x92407f425b819e 0x1b3c7508a8e857b 0x25bc39587151412) (w 0x15407f872b057a 0xc3438a8b24861b 0x236a43fc05501fe 0x9244b14b258492)) (q (w 0xaf615e88da9747 0x1ea2076c0ed0225 0x214431c41138fee 0x2e9e099830c8fef) (w 0x2d5c0a282fb1b01 0x1d6455d8ae10876 0x258c521880b1006 0x234c4c782491896))) (q (q (w 0x234e056841906a2 0x1543968ba71745 0xcc4c94ba981fe 0x293c570843b0032) (w 0x1d6455d823701ce 0xaec16087b10eda 0x24a4098880b1006 0x2ea410480cf1486)) (q (w 0x2e9c55a899511a6 0x1ca4186887f015a 0x1b3c75484190e5a 0xc3602a80ff0cf2) (w 0x21fe63b8b7317e1 0xf32469c7b11879 0x9244b943cd8c0a 0x2e9e12480669327)))) (q (q (q (w 0x61474789030645 0x21bc64883730302 0x9246074ba98816 0x2f3c12d82da979f) (w 0x2e9c72c86cf1d52 0x25e212dc05501fe 0x47415e4ba78492 0x96c27d82da857b)) (q (w 0x10da12dcea9057a 0x200c35a8abb105a 0xc0420c8ddb02b6 0x2dcc376415b8a86) (w 0x2b365668222886f 0x34425fdc11d11f1 0x10ec21c8d0f0f1e 0x1ea43d78abb16fe))) (q (q (w 0x1a344d582a91c3a 0x4a427a813317f6 0x8bc03380ad05b6 0x3aa420c825b057a) (w 0xc3407f80550d9e 0x96e27584d680ab 0x4f609e8e8f122d 0x68c3768b650f75)) (q (w 0x22245278ae104e2 0x12cc4058b7f0eb2 0x116415d84a70952 0x106427d82c516a2) (w 0x1d0a0d1c209015a 0x129c40586ed0eb2 0x2b420c8b5108b2 0x38742948112857b))))))) (q (q (q (q (q (q (w 0xaf427a870d0552 0x19e420c86c10d1a 0x31bc6544113815a 0x19bc35a85a91112) (w 0x116415e898f16fe 0x44c4cd84fb0346 0x19c1288c4b12c6 0x12a633c84190492)) (q (w 0x19a415e850d11b9 0x19e42df84830d66 0x19bc0a28c048967 0x200c3768ae11576) (w 0x129c4c68abf06aa 0x10646e78e971bb6 0x2f7c13880ad0cf2 0x262c62584b3130a))) (q (q (w 0x258c4c0830d0952 0x135e75482510492 0xaec1608e470271 0x1d6470e823715c2) (w 0x2d5c3ab87ff0f62 0x2b420c854b0602 0x26044c28bdf0412 0x28c001831e8273)) (q (w 0x5140af8d810c2a 0x151c30acae1046e 0x4e44c683551d1a 0x12cc26b898f0b52) (w 0x2b433c84510862 0x260418684a91316 0x9244b182091896 0x335209ccea904a2)))) (q (q (q (w 0xaa40ed8e1d0436 0xaf427a87090e1a 0x4e44cd86c10d1a 0x92448289631896) (w 0x3aa418680ad04a2 0x151209cc6790832 0x2b343a9421b81b2 0x12a614d8dc2861b)) (q (w 0x16140af83251819 0x129c57344d78b0e 0x1c6c164454584e2 0x1c2c1ee89aa8e87) (w 0x36b464547578d82 0x10ec2a789328f1f 0x1fb43ac8abb15c2 0x1ad4405880316fe))) (q (q (w 0x33c10482bd1486 0xb9a2a7c0ad0832 0x244c14d81fd83fa 0x1b1415488c7114a) (w 0x24a409581310346 0x8bc0678067057a 0x4e41ad47bb89f6 0x24a61268920922f)) (q (w 0x1fb255fce271485 0x2dfc01982c105e2 0x2eec162854b0d6a 0x153c15e8a43157e) (w 0x82406780ad0832 0x2afe2d38dbc85e3 0x2b36491827905e1 0x91c2b7872d0cf2))))) (q (q (q (q (w 0x30167138dda96cb 0x153a637c4cf1be9 0x120c35985b304f2 0x7f22a7c72d0cf2) (w 0x387444886c50552 0x9c474680530dda 0x2f7c0ad8c05094e 0x33c2a7892b1b9e)) (q (w 0x24d447e89311246 0x1cb433c841900ce 0x38620adcb65015a 0x91c0ad41fd85d6) (w 0x56e09c89171252 0xaf22a7c7bb1245 0x19e449180cf04f2 0x1a4c334872d0272))) (q (q (w 0xb0c162415b82b6 0x56c49447bb8a1a 0x33c089415b8272 0x245e12389228227) (w 0x4e4089c9410226 0x4e4494815b0e5a 0x12a633c84a89253 0x12a45b2c1151161)) (q (w 0x250449886c111ae 0x4e40ad8929180b 0x24a62d98dbc82b7 0x4e609c815b1249) (w 0x56e4c88251126d 0x18642c441398272 0x944178892298ef 0x19e439684fb048e)))) (q (q (q (w 0xbc42b7854e85e3 0x19e4396824704a2 0x44c128824d1242 0x944490872d04a2) (w 0x154c21d4113849a 0x200c3ac8abb15c2 0x10640678a431016 0x44c5a342f1815a)) (q (w 0x153e5d189248227 0x2e8e4b7848312d1 0x294c07383571a21 0x34063ff87f50eda) (w 0x9441268acd1241 0x19e40898a8d048e 0x24c4241892a959b 0x15c46b94d038b26))) (q (q (w 0xc3411b88030d6a 0x24ac74683551bb6 0x120c0568209019e 0x340c49889211246) (w 0x9343598419159a 0x2a34123806704a2 0x4e42c786790226 0x2f965f280e6959b)) (q (w 0x2b3408982511809 0x2b46808b56959b 0x9244a289631896 0x10642a58925049e) (w 0xd5430a4b57930a 0x19e422884311d1a 0x185610480ad0a8e 0x9244a289631896)))))) (q (q (q (q (q (w 0x26344c08925049e 0x1acc4c5848316ae 0x4e40898a8d0b1e 0x373a602cacd0cf2) (w 0x258c05680c50a8a 0x26541278249128a 0x30144c78595124a 0x120c4c28b57131a)) (q (w 0x1acc56689811316 0x163c33c8113151a 0x94449a41138272 0x9e417845458d1e) (w 0x9444a089231242 0x4e4349868d049a 0x35cc6d442798226 0x8dc37b85730ae2))) (q (q (w 0x82415e8e8d1c3a 0x248c49080cf015a 0x106412682511282 0x19c34686690cf2) (w 0x9e42a2872d0d26 0x56213cc1130272 0x68c4c541af835e 0x249412789450966)) (q (w 0x4e433c8593130a 0x263c346899b00ce 0x9e44b180cf0d1e 0x4e608986a10d26) (w 0x262c18684b31309 0x2b410481a306aa 0x4e4492824f128a 0x19c33486790d42)))) (q (q (q (w 0x1a3c4c7868d1336 0x1a4c13c8963019e 0x217a089c15b0226 0x2b4c54c83b5092a) (w 0x336c3ab8625051a 0x246c38d82c91356 0x35c3dd41398d02 0x4e634a813882b7)) (q (w 0x68e50985971461 0x55e18c81570ad1 0x24f213cc0470b15 0x18d44d344b38496) (w 0xb9c0be81ed1b02 0x1a0448341ed8d02 0x18d63128cda8a8b 0x360237bc6250b0d))) (q (q (w 0x162a18cc31902a6 0x13ec58b471b9cd6 0xaa455d81ec8f77 0x290c1628a131006) (w 0x33c10487bb05e2 0x246c20c824512f6 0x7b60898a2501fe 0xbc4162ce6f162d)) (q (w 0x4e41228a1312f6 0x24f407f81ed1472 0x4e60898a1b144a 0x4e40f6c4b312b9) (w 0xb2431a41398226 0x312259c28d0532 0x9144bd87bb05e2 0x24f451280ff136e))))) (q (q (q (q (w 0xa544ae84b31472 0x286c48d813904e2 0x1ccc51e41398226 0x4e609c8113052b) (w 0x1bb231ac6811425 0x200c2b88681187e 0x290c5dd8a13094e 0x33c10482f116a2)) (q (w 0x3fc58580ad0832 0x44c73a8113144a 0x1eee125895c8ae3 0x15c6089893d0ae2) (w 0x33c15e82f10c69 0x1eec51280ff058a 0x28e4360824512f6 0xa54089893d0ae2))) (q (q (w 0x1afa07fc1130272 0x3fc08981398536 0xa560958a0481ff 0x4c004800f0f7d) (w 0x2b847338a4e857b 0x255a178c77d058b 0x3144a945719ae6 0x3161178067141a)) (q (w 0x89a31ac33d18ed 0x200c3ac89a30aa6 0x49437b45539016 0x2daa37bc695033a) (w 0x17b4328477d8626 0x44c07f89968f77 0x18641ca819c81ff 0x1b0c3628ca90c36)))) (q (q (q (w 0x44e2f685ef0cde 0x35123dfc5ef0339 0x370c46346198c32 0x1942483c67913fa) (w 0x34d42b2836f0356 0x35f42d6854719c6 0x16b42a38ce30d5e 0xdbe00181588357)) (q (w 0x235a0f1c15f03c5 0x2e746374953823a 0x2b361ad89309357 0x37d2585c95301fd) (w 0x6dc0814b178d86 0x2d5e3128ccc8207 0x3422423c62d108d 0x1a3c55f4b6b9716))) (q (q (w 0x2c5e58b8868957f 0x1ba25c5c6c51d21 0x3fa275c5f309d6 0x1eac57d4c058266) (w 0x312e1d58868987f 0x2dcc3768b8b0ddd 0x211e3ab88469717 0x2e2a625cc4b0dd1)) (q (w 0x181c3044c6f89c6 0x26c250842e8c13 0xacc4e682228137 0x19e42c6442f8412) (w 0x163623b8dea8943 0x19ca237c51d08dd 0x11c472246738d36 0x31de2d78eb6939b))))))))) (q (q (q (q (q (q (q (q (w 0x362a31ac5a30c69 0xe7c00e4ccd8cf6 0x301e38c8c06803b 0x356266dc5971bb9) (w 0x1cbc4814d018d12 0x340e33c8dc29207 0x4f2494c67b1251 0x1cd45fa413d8286)) (q (w 0x55e344815697eb 0x13aa2d1c5a30c31 0xbbc14e44eb8d02 0x186620f8dee853b) (w 0xb3a16cc59105b1 0x168408942cf8d32 0x1a663408b8a8227 0x1ff25c5c68118dd))) (q (q (w 0x1ee44af47fd8982 0x257e1768e208f73 0x1822637c5c31c51 0x5840de46098b8a) (w 0x28062ca8a00837b 0xf32321c4e30c85 0x16445b543cd8b2a 0x21fe2d2887e96d7)) (q (w 0xba5d4c72f1751 0x1a0409e402f9a02 0x8ee142823a827b 0x2ea2321c7190c85) (w 0x1cac55f4ba98b7a 0x2aec0a64d018cf2 0x2f3e5e780fe9a17 0x2c2a6a2c9cb00a9)))) (q (q (q (w 0x4744744d53979e 0x3fc09980ff1ab3 0x35f60998a089acb 0x35162c785bf1a89) (w 0x238a6c0cbfb01fd 0x3ac42418d83823a 0x3fc6a286791b02 0x1efa6a2cb0b1aca)) (q (w 0x1efe37686ef0d8a 0x18843274b7396e6 0x171c3f5462187ee 0x387400f87b10b92) (w 0xacc20c820905b6 0x33c745822f00ce 0x1b3c00fc11d11b2 0x93c6a28d5301fe))) (q (q (w 0x34c4fd42db9616 0x8bc033895113fe 0xd5c62f805481a7 0x1fec52988311a22) (w 0xc040a68e7f0fea 0x2b621abc0cf0832 0x31409482710f96 0x31607f80d3142a)) (q (w 0xd54138830d120d 0x8245ef81290c2a 0x19c06783510cf2 0x16d407f8357045e) (w 0x153409488b281a7 0x16544aa85471d26 0x15406988ff0f72 0x3604360868d0d9e))))) (q (q (q (q (w 0x30140628d650e56 0x2f3c07f83570cf2 0x31408e88ee818b 0x31658582db01fe) (w 0x3fc367801f179d 0x2c2c1278b0b018a 0x3167588940803f 0x29d43d5850d056d)) (q (w 0x26fc07f40d38566 0xfd4004401f803e 0x31f42bc40ff87fe 0xb6e4788338856f) (w 0x3032186c51b09e5 0xce60678ab70cb6 0x151c2cd86231971 0xd5e1fd853a86ab))) (q (q (w 0x19e43958abf1255 0x211c13082d28af3 0x29c11946159c26 0x361a053c2b30c22) (w 0x1a34557465b8e52 0x396400f47b98cf2 0xacc37f401f9616 0x247c30b8be88f97)) (q (w 0xba209fc13f0286 0x211e00780130012 0x22ce33786650dd9 0x1aca46cc0c11879) (w 0x2ab44e248f18902 0x52442648ff9382 0x2ab2426ccc7044e 0x24b449889078e56)))) (q (q (q (w 0x1b0c4344955927a 0x24f42bc8930955f 0x30c422084848af3 0x6aa220c65b0bce) (w 0x179c6188441155a 0x6ae2cd868f0e52 0x1106059842715f9 0x12164a987f91245)) (q (w 0x2a623fcc4e91ab5 0xac2234a998966 0x269a55bc31d0e82 0x14fa0f9c2e703e6) (w 0x136c23e88f51792 0x269e4cb8a050e66 0x29da56cc4851279 0x219e34186c110ce))) (q (q (w 0x29de39787171411 0x1f42585c47d1ae1 0x2b6a5e4c4cf09be 0x265a5e7c5470b3a) (w 0x2fa61248bdf8266 0x2b62602cd9d1471 0x139442f4be997d2 0x9247534c5f89a6)) (q (w 0x2fa41248a04998f 0x44c3764be995b2 0x2fa45d7896e8227 0x326c0c7815c97d3) (w 0x35161a5858882bb 0x354e34785a9120d 0x2fa4663897b12d6 0x25ea5f4cad9003e)))))) (q (q (q (q (q (w 0x2fa41228cc784a2 0x54c3a04ad995b2 0x138c45f4be98a8e 0x219c5ab4d5b89b6) (w 0x359626d87190a9a 0x2bd2426ce3b1099 0x2bd60a48af7060a 0x220420f8cdb0fd1)) (q (w 0xe9c19047e988b2 0x82e10582229ae3 0x9526c0c40d06f9 0x10846fd4255845e) (w 0x318c0f18aca9b17 0x16a447a41e3832e 0x366634789069597 0x261a6cec0b31371))) (q (q (w 0x35626a9c9971aa6 0xb046c54d9f8266 0x294c6c48c6308b2 0x362e067822f00ce) (w 0x367c6d0cb471315 0x23d46cc88e49b53 0x354c00f811d1596 0x36846cf8acb803e)) (q (w 0x29fc0f14acb9596 0x78e27d80cf14a6 0x36b63d8888b0df9 0x1ad447a8e1d0a1a) (w 0x2ba40f986ed0552 0x278c26d891b0e66 0x14c4548139003e 0x36be12880cf01ce)))) (q (q (q (w 0x294c53f8de111e9 0x36be1288daf0eca 0x278c6d789a713a1 0xb5c00f852704a2) (w 0x136c14a49a7947a 0x28e46748a99119e 0x94448d89e3134e 0x2b6400f8ae91596)) (q (w 0x25140998950934f 0x1a3c2d48251120e 0x7c4d3895d129a 0x2b641178252928b) (w 0x251449e49a7928a 0x48c2038b169597 0x136c2cd85a10a7e 0x24b44aa889108fe))) (q (q (w 0x2ba406780e700a6 0x2c5e293868f003e 0x29fc5298de111ad 0x36be56c89450eca) (w 0x25046dec4db1531 0x2ba46d788fd125a 0x36be4d38945003e 0x2b646d78b170af1)) (q (w 0x149c4d3872d128a 0x36b470e45799596 0x1bb40f986b50552 0x2244458829b09d2) (w 0x33c07380530256 0x13ec00f892d11fa 0x24cc57a8d8a83e7 0x65c2c7859b006e))))) (q (q (q (q (w 0x20b452981e318c6 0x7cc3b387651606 0x1cb4067856f09f6 0x7ce09588b0832f) (w 0x65c4a08af599d2 0x2ba400f892d1262 0x269c56c8945003e 0x23c20cbc5791596)) (q (w 0x24b449585798b4e 0x1a3c2bc4ad98d1e 0x2ba40cb8ad88af3 0x2b2c3968945003e) (w 0x65e4a28921134e 0x10de34184e9086d 0x161c1ec800f0695 0x1134092831b0b16))) (q (q (w 0x19a433886c50d86 0x25162cf85470d06 0x2512083c47d020d 0x251626d867119c2) (w 0x18d457e84250a49 0x18d626d847d1ba6 0x11324d3c0a51161 0x1a0c33886c318e2)) (q (w 0x3c00982f29597 0xc7418d8ad9872a 0x4c17b844c95fb 0xe54007800918e2) (w 0xd8417f8b2a962f 0xbbc22b4b2b86c6 0x17d44a242ed85da 0xbbe5c786ed045a)))) (q (q (q (w 0x25ec122c2451279 0x9542facea708af 0xa6c39982ee84ab 0x222c60242ef89d2) (w 0x1bd470e8a6b0f62 0x23d24a2c4fb019e 0xbbc50289450586 0x7c4f18ae908a2)) (q (w 0x95404e88cf127a 0x17d60cb80a50bea 0x217c2d180291959 0x19a433886c3089a) (w 0x1fe457388b30dda 0x233c14d84e9160a 0x17d43988ae913c6 0x65c04e801f014a))) (q (q (w 0x25ba014c95d04aa 0x9562d48d990492 0x94412a8249175d 0xc0b842558052) (w 0x7546fb83cf0642 0x7c473d85ed0bce 0x756124896a82e3 0x956014801f04aa)) (q (w 0x1cac23f8ccd10d9 0x65c04e89310beb 0x2552459c2550052 0x1a3c00f88b30b42) (w 0x2f1a459c2550052 0xa448b88b304aa 0x95400f892d04aa 0x222c6f088e884ab))))))) (q (q (q (q (q (q (w 0x30f43d787b116fe 0x24c406782511316 0xa42fa802904aa 0x291a459c197013a) (w 0xacc61e8d170f56 0x33c492894589f6 0x23f434c4baf97fe 0x8b46758afd0c4e)) (q (w 0x1bb433886c3089a 0x27445884e90536 0x1cb45ff80a50cf2 0x65c01488b3175e) (w 0x5ac0b8422d84aa 0x16843478c9d10fe 0x2dcc30d865b0902 0x5c633c872909d2))) (q (q (w 0x2fc432783cf1595 0x2c1414d81f50dda 0x186c0b882530356 0x230c48884e916e6) (w 0x11fc2d087290d1e 0x6ae33c865b0902 0x9444828171116d 0xa6c08987f88c37)) (q (w 0x44e394867909d2 0x251430d82531162 0x274228822d0356 0x8bc0cb80a50052) (w 0x23920d5c255019e 0x1ec45bf888b1bc2 0x9446a98c3d0f5e 0x275c496801f019e)))) (q (q (q (w 0x6ac00f82550052 0x186e128892c845b 0x8b44a2887f930e 0x6ac12a80cf0052) (w 0x196c2fa41ab803e 0x2542116c67908fe 0x253412ac22d172a 0xa40cb809d003e)) (q (w 0x359451c40298356 0x233c50286831236 0x25ec0cb80a50052 0x22bc6de88c28357) (w 0x95a2fac68311a2 0x17d46748a0905de 0x6ac1178ea70d06 0x294014809d08a2))) (q (q (w 0x6ae00f89e3032e 0x136c23e810710d9 0x219c5ab843685df 0x4a2fac6c109d2) (w 0x32ac47448af81e2 0x52459c7b10412 0x352460385ed0a2a 0x230c36086951796)) (q (w 0x28e200aca7711a2 0x145458b49458052 0x352460389b50bda 0x251436086951796) (w 0x13a43418a77013a 0x65c05281ab002a 0x18d24a8c3510052 0x274c4148b7302e6))))) (q (q (q (q (w 0x5ce2748683123e 0x3c58b83951051 0x301c4da85ed0a2a 0x1b0434a8bcb1a92) (w 0x13a4502895102e6 0x2742288683002a 0x6ac53b8197014a 0x5600f89e30052)) (q (w 0x2f7a0b9c0a5119d 0x544a2817319d2 0x5600f89e3032e 0x94a0b9c11f11f1) (w 0x28220b8c11302e2 0x54116802902e6 0x17d20b9c197013a 0x1c5412489a711fa))) (q (q (w 0x17d608f88ac8357 0xe2429046359186 0x340514521870a 0x18941298437024a) (w 0x33a42bc854719d6 0x13a4376829110ce 0x10de36086790e2a 0x21a42d0813f02e1)) (q (w 0x21d44fb8521086e 0x13a467486ed0522 0x1b0438a81ab0c6a 0x274228822d02e6) (w 0x19e40cb80a50052 0x261a09fc0150d1e 0x1b0400f84a9023a 0x5c408f89d682e3)))) (q (q (q (w 0x4fc4f388bf11ca 0x65c0528029003e 0x9544ae8015802a 0x65c04e801f129a) (w 0x3544404029802a 0x108472040d595d6 0xe9c1e9800e827f 0x209c2028df482e3)) (q (w 0x21120b9c53f0246 0xc845c141978f26 0x356c09187d08357 0x956138827b17aa) (w 0xc542d789a11a5d 0x111221bc6830bce 0x1a0c26984a9884a 0x35c5da8a748a43))) (q (q (w 0x14c4e846358586 0x64416a40539152 0x9ec45a42d5831e 0x63c5eb482992c6) (w 0xbdc05e844c908b 0xe540098009001e 0x219e34185f315fa 0x1ba46908cad0889)) (q (w 0xcac31a48758d06 0x247e4a088d71256 0x7ca0ffc8fd03fd 0x2d9446b49458536) (w 0x247c2dc8620929b 0x23f449a8df516e6 0x1bb436286c303fe 0x25342748113160a)))))) (q (q (q (q (q (w 0x11442808683128a 0x16e44784113922e 0x1a0c2748d5c83ff 0x19b43528874923f) (w 0x1b0c57e46a58cd2 0xada43accd112b6 0xade60682370cb2 0xada412c8250b15)) (q (w 0x2f215bc3390cba 0x371c0b943398026 0x2419c417389b6 0x48c4138405162e) (w 0x1a0c14d8dc70a7e 0x19c4222433989b6 0x254628a8d48928b 0x6723dfc28d0f7d))) (q (q (w 0x1b145a5875d1132 0x22662d885e70cde 0x18d24adc2cd1a9d 0x17b458b46358a1a) (w 0x209e4138683089e 0x6aa0c9c7b10325 0x6ae26d86831a3e 0xada43ac89910e9)) (q (w 0x18a44ad42b7819e 0x22661fa85348c53 0x23405e495b88fa 0x11f41ff85349343) (w 0x224e4498e1c934f 0x8a24dac1291315 0x33445738c310cde 0x6aa114c5ad0bce)))) (q (q (q (w 0x1bb42f68a778ce2 0x136c341833919fa 0x17b6625853e8673 0x19c40d58d670a7d) (w 0x136c34183390bda 0xce63388b828357 0x2ec67e86ed195a 0x11fc0b940bb8456)) (q (w 0x136c091882682e7 0x136c34180ba8457 0x312c6b38a768177 0x241a2f6c4db0d06) (w 0x333c43548278cd2 0x21ae23f84db0d06 0x1a0c3618c270a41 0x1bb42af8338920f))) (q (q (w 0xce626d868319fa 0x2bf44338d951705 0xbda433c4db0d06 0x13ac0078a77872a) (w 0x2e0c2208a7d0ce2 0x219e26d8afd10ce 0x1a0c3768339104d 0x263a19cc47f09b6)) (q (w 0x209e4ca89850b2a 0x291a565c65d1bb5 0xb0c06b8a6b0d4e 0x280432a83cc81af) (w 0x1a0c4a286ec879b 0x220406880d48d4f 0x181c1988a9281a3 0x1be40e4861281ab))))) (q (q (q (q (w 0x25163028dec8393 0x59a3f4c3270fd1 0x28061b083590032 0x115619284551049) (w 0x2096054809f0e99 0xdda3c3c7d70f0d 0x15d21bbc5b7062a 0x2b6a229c65908a6)) (q (w 0xe9c2b14a478b6e 0x2417b4a6b8756 0xdf401f8372962f 0x35e28680d696af) (w 0x2d961fb84010011 0x37525b9c05118d9 0xcd43cf44218842 0x21d45b440cd819a))) (q (q (w 0x4f6319813d09b6 0x2c4c3cf82310af5 0x4f6397813c8463 0x21d66708675148d) (w 0x1172523c18106f9 0x16ac6d847e98fd2 0x265a5b4c6750cda 0x26525c1c7290e62)) (q (w 0xbe41e64b95879a 0x2ad44e88a1b1462 0x261217ccb830d9e 0x2e5627d898f172a) (w 0x2ad417c8a8d0e5a 0x250217ccb830d9e 0x24d4550893b079a 0x249255ac4511262)))) (q (q (q (w 0x44c55a4af595ea 0x24f4495892515ea 0x4cc49082f91262 0x1cac49e41139262) (w 0x2ad635286b285f3 0x44c39781731279 0x24f4352895482e7 0xbe400f84db0a4e)) (q (w 0x44e08981730b82 0x24f40b9c6e51261 0x31f411a46e58226 0x21b2229c65d08a6) (w 0x24f423f80bb0456 0x1b9417c86e50226 0x24f40b980288227 0x2ec01441738226))) (q (q (w 0x44c395847f045a 0x119205dc93d02e6 0x162a089c51908ee 0x24da0b9c3410b56) (w 0x3ac2115c9750492 0x47c477422d88f2 0x108c238846485f3 0x255c65d89908dcb)) (q (w 0x255e39d853a92ab 0x10e257ac66708c9 0x169c2c24b4f969e 0x10043188dfe9707) (w 0x1bea5d7c18f070a 0x1d6453f887d1376 0x824111842f0f36 0xc54671442f8d6e)))))))) (q (q (q (q (q (q (q (w 0x2ed652f86e09377 0x1bca034c3a500d1 0x5d21d2c2c102c2 0x1bce2c385850096) (w 0x13041118ab30dbd 0x397236fc285015e 0x10643b58b0f16fe 0x2bc3558c22978f)) (q (w 0x2f2e38c8c508d57 0xd320ccc19901e5 0x133c29c4bd78932 0x4bc08e888e97bf) (w 0x237408d889697e3 0x662611cbf1180b 0xa6437741998022 0x2ba22f7c5ef0533))) (q (q (w 0xb2a574c9f5003e 0x91c12242cb8a2a 0x309e39981aa848b 0x2262618c33b08c9) (w 0x381c6c848998a2e 0x273443385170dca 0x312e34f842308e2 0x24ba628c301189d)) (q (w 0x11dc6184c63803e 0x300c4954c318a2e 0x11dc28b84f298db 0x318e631892c98fb) (w 0x315264ec67508c9 0x3c1a64c558d2e 0xbcc6f24ccf879e 0x1f440078013072a)))) (q (q (q (w 0x35aa67ec4071b1a 0x19845484d178a2e 0x354e2898bde9523 0x44a57ac66115e9) (w 0x37c56241138d2e 0x1a4406f846a9abb 0x3194122838d10be 0x359639984771aa6)) (q (w 0x35946b5cc7d001d 0x359639984771aa6 0x341ca80df08d9 0x35946b582f69b17) (w 0x11dc6a982451b16 0x19a41f54d658e66 0x2a4457786e887d7 0x2e746b243eb87d6))) (q (q (w 0x248a577c4770e66 0x245774cc7998e 0xc06f4d658026 0x13fc30586fe9ad7) (w 0xc542db856689ff 0x36362ca8e329b17 0x331631183471989 0x6e2ee85d50035)) (q (w 0xcd60b18335056d 0x18f634b85190c79 0x54c2b480250311 0x151c2cd85849b23) (w 0x12c50b4d958d1e 0x1364222404b9bbe 0x2e45784a1795fa 0xbdc2324af18d16))))) (q (q (q (q (w 0x9443d94d9985ea 0x25b400f896a8f67 0x36be2d4892c9b5b 0x42a6d8c59b0ad1) (w 0x1ae46374dbd8516 0x8244494dc38d76 0x371639a8d869127 0x2e226eac7d50425)) (q (w 0xe7c7344ddd9216 0x37961d18e109bc3 0x1b8262ac51918a9 0xbec2aa8447094e) (w 0x32cc19483589bcf 0x35de2708d768653 0x29ba6f5c41d0871 0xf3c1a64ded894e))) (q (q (w 0x2e4e26c8b929bdf 0x26e26f8c2c31c49 0x360068011000e 0x23f2702c32708b9) (w 0x14b2709c90504a2 0xaec6304abd957a 0xbf42ed8a4498c3 0x15dc6578574948b)) (q (w 0x321e2558c86995f 0x2c0c416857f15ed 0x1a44359457f8292 0x384c08e88d49c33) (w 0x2fb4688400d801a 0x2fb628c8a9491ab 0x29c42c38eb104d9 0x384e347867b0b36)))) (q (q (q (w 0x181435b8a870c75 0x14fa543c5d50b22 0x14e2710c4db0bda 0x1b82713c513099a) (w 0x4744704435886a 0x38a6203808691c3 0x2bc20b9c69b02e5 0x13341ca4af189ba)) (q (w 0x11c47104e3389b2 0x2c4658885569c73 0x38ee348847908c9 0x29121a9c3530aad) (w 0x2ac2b64a45897a 0x75c31740a18142 0x30e2055c58b0b0a 0x11123d9c8e10f66))) (q (q (w 0x1a2c22248e188e2 0xe4c1c687b29c83 0x1ece4dc800d070e 0x2d72721c5a71915) (w 0x1112722c5b30cf6 0x38ba723c67d09ba 0x38be57f8283028e 0x390a724c59100a9)) (q (w 0x12042224e438d1e 0x395e2da8b5c9c9f 0x5342ae821f18a5 0xc0455d882d14be) (w 0x39663028dd08abb 0x126272ec5170931 0x195422d4e618a26 0x399638c8bde9cc7)))))) (q (q (q (q (q (w 0xdcc5aecdb716b9 0x399e39d8e869b6f 0x2eae32a86531755 0x1eca734c09f0001) (w 0x35fc0098e6b8012 0x14fc28a8e6d87fe 0x120c38f85390246 0x1f4438f830c9ce7)) (q (w 0x138426e84d113ce 0x23545274e778906 0xcf464948d58832 0xa143554e798b4e) (w 0x11fc435886c8d57 0xec466986b290d7 0x111c227866d0ce2 0x26921d8c6830892))) (q (q (w 0xf5403e444f862a 0x113c69743d5810e 0x21b673186d8889f 0x21e41108657177d) (w 0x342441a88310eb2 0x9444cd4cd38baa 0x23e44a08a39023a 0x12541eb8afc9cf7)) (q (w 0x1a6c2118c8308d6 0x16141ee84649907 0xf7423345858d36 0x9e46454e7f87b2) (w 0x139c26a800884f3 0x1a6c1a38b1e9d07 0x32563458c94963f 0x89a745c4d91001)))) (q (q (q (w 0x3252747c0a5050a 0xf0c4af4c95884e 0x41e26e810692bf 0x6aa748c47d0a6d) (w 0x2bbc6a9812310ce 0x2344e684db0e66 0x38820d5c4231ad2 0x19645884d698b76)) (q (w 0x20b42e7843b04e2 0x144c4b245cf9576 0xfe439a85349623 0x19ec2a38db09d27) (w 0x3a5e323837c9b63 0x3a4274dc4d50891 0x2d42244e9189ba 0x2e9205ac68b084e))) (q (q (w 0x2aaa5d2c6570cba 0x3652750c47b0b72 0x8f62a38e01047a 0x38061c2838f09e1) (w 0x222a4c5b30a91 0x39e2632cc650676 0x2e0c055838507a6 0x38dc42a845c9cf3)) (q (w 0x37b242ac0cf14a6 0xc6c6c24ded94be 0x7760ee80789b0b 0x12a24a7cbab129d) (w 0xe441a644a98cfa 0x1aa457a8d490932 0x1aa634886630cce 0x24825d5c2d9186d))))) (q (q (q (q (w 0x10243dd49219d5a 0x3aae00180bc8f77 0x2dbe3d8883b16dd 0x94a71cc72b1c71) (w 0x312c4338d6f0356 0x36ea0d5cd530846 0x349a625cd870cca 0x2bd4331833b0682)) (q (w 0x11dc38f8519045a 0x7d43184ead8d22 0xd4c54941f58c92 0x21c443b8b13105e) (w 0x13ec5a843538a86 0x313e2c88c4e9d6b 0x2f346544eb78baa 0xa2c1734bcd8d1a))) (q (q (w 0x7fe33e81fe9d7b 0x19422bcc67d0af1 0x2dbc44241f583ea 0x28fa5b7c6fb1116) (w 0x219627d80cf10ca 0x244234849d0ced 0x25c33b449d811a 0x112422584971906)) (q (w 0x1a6c3438423093a 0x17a42cc40978a8e 0xd322cccafd092f 0x772641ccb711be) (w 0x13c57541dd87be 0x12c1a543df80a2 0x298c528404b9bbe 0x3afe490895c9bbf)))) (q (q (q (w 0xf3e1e983cf1bbd 0x1a4423a842308c9 0xc5433a8e449d83 0x28ba722c4811a5e) (w 0x28be3028b1314fe 0x1d0e34b87430ead 0x151c2ce81d70b15 0x18ac317869b0682)) (q (w 0x1d5e5348ca48c57 0x2f2a534c03702c9 0xe145fc4bcb8a32 0x210e34b884297f3) (w 0x210a761c20705cd 0x1bf230ec61d0a3e 0x167c70a41c98392 0x1a5c1b346fd8a8e))) (q (q (w 0x355e1a48d569087 0xdde02d833f06ed 0x3b1616c85911525 0x3ec63f808d05e9) (w 0x1cec74540fb9d82 0x3aae0058eaa9d8f 0xb6222802d0949 0x1a12764c6c71a4d)) (q (w 0x393a18ec687063a 0x1c5c65046858cfa 0x33540ed8b548e2f 0x2462650c6c10e1a) (w 0x108c23a8d2101f6 0x7660ec807899ab 0x393e4168a5f18a5 0x2d2a765c1db0c5d))))))) (q (q (q (q (q (q (w 0x5325a5c5470b3e 0x2aec18085d516f6 0x1f1c3f94b7b905a 0xef40f383f3061e) (w 0x3b1467982a7006e 0x18142c882d90aee 0xa9e2ea86b70a86 0x6042c583691b61)) (q (w 0x1a3c2a385b302f6 0x62432081ac861f 0x2a473441ad8b0e 0x1c24364875c86d3) (w 0x47447243bd8c9e 0x11946bc8bf287e7 0x39a2d9c6970a32 0x1374585464198da))) (q (q (w 0x29415988928e13 0x1f1e32c8d6c8ebb 0xdfe265837f098d 0x24f2263c42d0d95) (w 0x1ff2265c59f0b36 0x158a057c081015e 0x20445846cb95fa 0x1aaa3f9c92d127e)) (q (w 0x20446747fd8832 0x2064f1895d146e 0x27d2365c6870d95 0x3aaa4aec9e3003e) (w 0x1094225844509aa 0xedc1d98ce28897 0x133426c8df48767 0xcdc3c38e5a9617)))) (q (q (q (w 0x279c06b88e48f0f 0xa662fc829897e7 0x8f22fcc7351999 0x1a1c689423d8b36) (w 0x2fb634b8bec98db 0x344e11a8e5b046d 0x9fc17081a10db5 0x133426c885e8343)) (q (w 0x2ba633c8ae884ff 0x2f2232dc6790cb5 0x167c5f44bc989b6 0x18a639386288b3f) (w 0x8f2034c1a900d1 0x1c7462541a98ade 0x2fa628a8e64847b 0x23c23bec6810ef9))) (q (q (w 0x13644d348f18cfa 0x312e2718d42934f 0x2b3a19cc72b0671 0x1b1c1654acf88fa) (w 0x226623b88988597 0x39825c1c68f1705 0x11fc72344298852 0x21ae395886a9a87)) (q (w 0xf3a2a4c4810a91 0x346c04443cf8a3e 0x1efe39887be8113 0x8a2483c4d3120d) (w 0xfec67e42298cf6 0x16161a3858499fb 0x377a68dc5951cb1 0xa140574d798a3e))))) (q (q (q (q (w 0x1e1e01b8786815f 0x1a920cbc5c5032d 0x151c70946a18d42 0x220617688808d4b) (w 0xd4a068c2ed01a1 0xbac09b43538b26 0xa9630a82a4826f 0x1fa2175c68f1cf1)) (q (w 0x1c7c35442ed85da 0x173e05685ce8c2b 0x1eca0d5c4710355 0x25d2151c2a30632) (w 0x15c62e485c70ae2 0x125a354c5c312a9 0x1b1c4a844978626 0x2e9435547e98e46))) (q (q (w 0x255606b88d692a3 0x290a591cb2304d5 0x1c9c29d4ba5923a 0xe0c28181c89bbf) (w 0x1b720e4c6bd109e 0x328235ec6b90916 0x213e28c871915ea 0xb3a709c7351d0d)) (q (w 0xb3e0c881950c5a 0x2a2a316c6b714dd 0x16745614a8b850a 0xaf22cec69b0a8e) (w 0x42215ec3fb080e 0x146424c4ac380da 0x2cc1494e478d2e 0x39662d682688527)))) (q (q (q (w 0x11641e181c117ed 0x294c6888e1d046e 0x2fde067820914b2 0x33c688895f08b1) (w 0x396e128898492bf 0x25fc4b18bab12e1 0x101c40f4e6192fa 0x2ee468b853f1ccb)) (q (w 0x241c4334e6988f2 0x39e47448e209cf3 0x48c1298693155a 0x7c4ed847f0e12) (w 0x138c3958e6913da 0x14fc5dc8cfc9cd3 0x1cac50d4cfd89c6 0x7c4f68bb91cf3))) (q (q (w 0x39961fd8e649d0f 0x3a1c7328e790a7d 0x11e450d4e7989c6 0x39e600f89ed1cf2) (w 0x7e402b81690311 0x1ba41488e690ac2 0xce45c58907123e 0x2dc36185210726)) (q (w 0xa4c1d88e650bda 0x14fc384802f1d12 0x1a0c50d872b08fe 0x138c4898e7913b6) (w 0x23b4090898e805f 0x48c40f86c3123e 0x11fc01788a509c6 0x7c4ed8a1b0e56)))))) (q (q (q (q (w 0x11fc3958d6713da 0x27b400f89db1436 0x11fc271872b0a7e 0x27b400f89db1436) (w 0x25cc1248934805f 0x14d46678e3a8243 0x7e640f85171132 0x23b2148c4e30a7d)) (q (w 0xa6c4c78339823a 0x2f5423c81f88bdb 0x354c2f68d030ce2 0xbc271872b08f2) (w 0x11941ff834c805f 0x19a41c285351ac2 0xbc50d41f98ce2 0x18040c78630805f))) (q (q (w 0x6141358e4d07ba 0x11fc6c38a9f0a92 0x19b433e8acf0816 0x9a22f6c5bb155a) (w 0x1f1460547098b72 0x22961e7853c9133 0x376a3b4c76901cd 0x2bd2483c4191552)) (q (w 0x114c7154a9f97ae 0x221c3ab44538566 0xacc420883d0f62 0x2aa62dd82688eaf) (w 0x2f5e1b983af1925 0x34ea681c24d1241 0x35dc6324e2b89ba 0x10942668ce09aef)))) (q (q (q (w 0x39a644c8a369ccb 0x2f3638e86171799 0x3132490c24f1241 0x39542b14c4d8e4a) (w 0x10740fe4e558626 0x7f621f84390836 0x180273cc33f06f5 0x374a0dbc1b7076e)) (q (w 0x169c6784e878e46 0x2bb43e6830a99e3 0xf8a185c3990f22 0x13ec4654399864e) (w 0x29645298c2c87c7 0x26bc0c28e4c8f9b 0x39621d7c3af076a 0x199c54f4c2d8cf6))) (w 0x153f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1769950938648330244),(4,119860593524869),(6,163),(7,119860593524871),(9,119860593524883),(10,1139537711398051893),(13,51177813418727112107920468847133605894),(14,3431418694817707868166),(15,16979255381),(19,1121523314164293729),(20,139103724535895),(22,2787925302296982284059550938786404027631575174),(23,1139537164662710374),(37,77077913371533560258347208),(41,136352864796681),(42,6235476935654773530689),(47,65289853509024612403519621),(51,1491011),(52,1207024624592855044),(64,9298276022417515315250),(68,38388006967746290789048373),(69,130869245464505973024653331),(71,9445746397715535364253),(75,4685803661178187157829537433280644),(76,100067639189659),(77,117661972979867),(80,1824004582758588422),(81,616563963369094323334083297414),(83,38387195225417763256680495),(85,628947897750361596845895565510),(87,68725181423645),(90,990910679572979859),(93,9335079439123485098071),(98,75264635327077459491618942),(102,15237506058024617959431),(104,119998505593084561550729220),(105,314470925933311831188131192863),(106,108203030288100962368938063),(107,69824827285535),(118,389329884951174371177438964367626783047694),(120,9224371956933029240979),(122,75264155684704446714396840),(123,75264192600716641195188359),(124,7379269648765816537155),(125,75263823593770421912248452),(127,1013429776953188485),(129,8744603462786566275220),(130,8117549263472565567628),(131,8449622212786611527828),(137,9408852905719624179910),(140,10470162529),(144,136904633532470),(145,1153045214430691535),(146,1040433780048076967),(155,6247229771624791176886891294375942),(156,139104865493181),(157,218259904036963),(158,9335137994716412027049),(159,1540282755446136851),(160,75264155698215245596508328),(165,2555893127108827505275501581492254),(166,12544240880419607224340),(170,4612100396326377136148),(171,8560320698774204096645),(172,810742502202318980),(173,4685864854622742921247),(174,2832521351001025697565294186248716243516326020),(178,32038674285319895036256262),(179,11953940565911115702276),(184,1076480171736342663),(185,8523413693780588830886),(186,819750800968704134),(195,9076770979996205637767),(198,1806001728584532012),(201,1950163647850799157),(203,33854018585804027250196524),(204,10940022939),(205,15385039467770274086965),(206,102266259734690),(208,114859759342613973703311405),(209,1117024664284897353),(210,11363685274753373192237),(211,13245334264205454065726),(212,1121527164602982526),(213,42540427923882750439122341553419649186),(214,2865988803515609755594741450668489226658807944),(215,851279296895164548),(216,779213455781740692),(219,138554371768461),(221,13577312602188096593959),(222,108210298305266000844955695),(225,1396146124410445839),(226,14093884496541143916583),(227,8117540287063462060180),(228,67798375979969928268801065987965812802),(230,128452426897000134244352014),(231,563000536660975669),(234,1121512866789883958),(236,113262516625542),(238,16040190086),(241,124830151204862002941583415),(246,16644579380),(249,11275567201),(250,5192925804921273141655915116216513),(252,5192918373956085552022920585994445),(254,841831266642862133021270769670),(255,9445854497302610878665),(261,1387141674538803220),(265,1783483730447679532),(267,837769598330101906),(269,3800421137435417001991),(270,126035018141776923609833493),(276,77380587629366377950445736),(277,16710983734),(278,9408961008055076266199),(280,1022571721747150195295640870967),(281,11437445232199360462895),(284,1396146124343336982),(285,1878069769794920477),(286,1148554810352263384),(288,846844688952788766475017158663),(290,1581239),(298,42540427871885943911077454725553561653),(301,9335047910077265846336),(303,126035017979635242799349786),(307,58033125377494710493904951),(308,9187577559523157352663),(309,633901471333153050184327495884),(310,1144046262788087982),(311,11363757346092111814709),(314,1711436585125814331),(316,609136625549358428175966994583),(319,1117016417478811854),(323,15385147558008749203476),(324,307041168638452088749129244700),(325,869298643609600157),(326,1139516821281816738),(327,1139514621721690274),(328,9445872500154570506397),(329,9003002018649833971859),(330,16644833309),(332,9445872497405053116589),(334,32039670540121858879045636),(335,9445881518349948297423),(336,563003285440045109),(337,77078024051998001642938514),(338,42540468488705282472830974429813440668),(339,172884213875438210139559112320511715639361),(344,12138466567739165966416),(347,3837386685926659776550),(350,8302016732800453058632),(354,93098061459272188503171076),(355,118479379190005248588890142),(356,1148524020670759074),(357,9445881507354026451127),(359,5172633491494854327308035040927906),(360,14020088513048594579485),(362,139650796011693),(364,108505778346419773397311553),(365,311994441502579288907440308268),(367,1112516666678870180),(372,124804368744580),(373,345768261881395063263840866315044895924422),(374,59157582676319694354885823030704128004),(375,77380587588825184137191572),(376,117277168147375130702946308),(377,887298196832829572),(378,896305396087570564),(379,950348591616016516),(380,876641),(389,34712057830203448895141745416022092771068114993156),(390,9445881507353825239241),(391,9187519006128850935945),(396,9003051565391755419781),(398,8449599695888791535749),(399,954875284611965060),(400,1026932878649892996),(401,1026937276964839556),(404,886464203882927368394676707396),(409,1261048029314711559),(410,468430991934283783),(411,12027736546106405347334),(412,15435874369),(421,963883583378350214),(422,1035941177416278150),(423,1035945575865442438),(425,115154243088435036375621705),(426,1148554809681158351),(427,9445746397716005118097),(429,1376353),(430,7674768869354344947848),(435,77078097884006443927306402),(436,1769950940997263366),(437,73753035317191154129739940),(439,810742502202318983),(443,69218862422775455957721223),(447,12839492374438441811996),(449,15053020595190753755202),(451,923326993851793540),(453,99136086640987943144570948),(454,932334193106534532),(456,77078319244940828349309135),(457,986377388634980484),(458,119860593524899),(460,99135754568063921825587208),(464,14020088513049064480837),(466,314473646274736963223181254703),(471,5192893615759762749718937801924777),(472,633901773859764859622353707156),(473,1121523316177870989),(478,42540468488705584999613945395241361570),(479,77380661420849020725223623),(480,13577312604388730724400),(482,13577312604388730724423),(483,15237582624165011775561),(485,7933005284632488460420),(486,4685981958111276752969),(487,9445881502405955821775),(490,932341889620869256),(493,990910679572062229),(495,1787969188669833225),(497,4686035998007800373303),(499,123314603042287727034376258),(501,633901773380059439514267467926),(503,12101532540045925842961),(505,14227767361),(528,188022797295635),(532,9076811514592278274183),(535,2576175538828136249009048058765332),(538,114852565035843692616187925),(539,76473450452711899523522708),(544,1139529467276009619),(547,990910679573102740),(549,73752555643291295095881863),(551,4706086069875033720009534223843460),(553,21103725755664602682581972468791435286),(554,51512574883901990418802218112551149618),(555,16644579382),(559,38388006967746293205024828),(560,1139547060267884750),(563,999917878962077846),(566,1013428127551529110),(567,1148538315932745878),(578,16711483446),(587,9003096602489420095689),(588,9076798002144061571207),(589,117660629868630),(590,4990076945549871644891738849583251),(592,1148557009912176828),(593,8560050433308336906277),(596,9187469461036398715076),(601,9408979015304142626978),(603,1540323438047715398),(611,74357940935341589365407891),(613,15638257893),(619,40878588658345834222172338505426288662),(629,9445872513899338244253),(630,5192923329947888899567644306800796),(631,1135030266232471708),(633,9445746397715736682697),(639,14093884491595690663998),(640,139652338819167),(656,1139531116745236676),(664,77380661380308926490812592),(674,9335137996365948010660),(676,9187509990133973196998),(678,77078356151935922735431837),(679,136902083084342),(680,123155772080193),(681,103669263303120226372460564),(685,13134550211474074664996),(686,8458074322377402419127344983253045),(691,1062977070777794724),(694,1823994134176776196),(696,1878101112252096594),(700,1153058409308397769),(702,5192928283521803745930055792517254),(703,126034501659974902866935813),(704,2535563671855448907461402672087084),(705,9371959420870940672028),(706,70126220951342823417462991),(708,1071984270166769830),(710,1040455223679312073),(716,604187585475324561788092661965),(718,1040457422434017446),(719,1040457422299537541),(721,9076883578784056991945),(729,77077323008161509486805126),(741,1720444884026400827),(742,563000536660934709),(743,8458398706495535807934371929292853),(744,8302034753247350694033),(747,107598567378292548068548676),(751,107599010100150317097787465),(753,2271899778577775274351287710793772),(754,307042983687519092713074475045),(757,9003096601389706879145),(758,348491351827690944771328031130307094167721),(759,9445872508950931841197),(760,1121513966301618262),(762,10469777436),(764,9187564043226515775704),(765,1135039063399366860),(766,1080994217999302828),(767,1135039063399170220),(768,1135037413527748780),(772,279808000370424893023302664236),(777,13503521126143398363182),(778,347129889992151112357347701911364325531848),(780,188022595969055),(781,136903426318420),(782,1148557009375387855),(784,77380144830928721678827695),(788,1148541613930717359),(789,76775645059170552631640265),(790,14020097521898996146268),(791,1144046262788145326),(792,1144045712428351662),(794,4685864846376405737503),(798,1148557008301646014),(800,10331077493571463594004),(801,77078356066365881487433876),(813,1139547611097522392),(815,1909593318791725106),(825,1071983720276877513),(831,267426484283635823224025587765),(834,9187469457737461080260),(844,77380587539282836839481501),(848,76473745681688469708644552),(849,2031645),(850,616566683636723464728281989286),(851,77380587498748243787415740),(852,14020390286112150470763),(853,4612068869479248314397),(855,9445854496202495418584),(862,1711436584253612092),(863,2031772),(869,71335183677961896652873934),(870,4686035991410395021341),(879,37783433354946639397535773),(882,9076811516241478590662),(887,1153060608667254972),(889,609138438975003871658447847592),(891,631419546256495266526410383522),(894,1040457422433755271),(900,9187577559522687508681),(903,1153061708313116862),(904,1301598570319036460),(907,1148557009375371469),(909,628947897750361596845895303334),(928,8560320698775009263749),(929,633902378470199077181333184674),(930,126033542186047456325828627),(931,136902621012040),(932,1026930671908069381),(933,1751958533056086060),(934,1842008532686258180),(935,9445818464106941358256),(936,50780640370982452858363954),(937,31133234447846165530722324),(938,37783433354950489835978772),(939,13245334262553636167702),(940,3547445),(941,12618144960200697258015),(942,38386604799000266578239517),(944,1769972931565568044),(945,124826092160020613624643610),(948,180871139328008),(949,3514649),(950,3547417),(951,3219739),(953,3350811),(954,3514653),(955,3514655),(957,3318049),(958,9335097462319832735945),(959,3252517),(962,3252519),(963,3763487111394867273767),(964,119688268305299409180672066),(965,14499618272979467206722),(966,15200680126069894455316),(967,40878608940755437874414784485063458950),(968,1819512527466643500),(969,1842030525603495980),(970,76171182140351090248622228),(974,311992928795602618697113722910),(975,124825649627337670324174870),(978,99136086640974748803276808),(979,14093884496544566927454),(981,3137847),(984,3547447),(985,9798992004),(986,138554573168781),(987,70125667467947571225600133),(988,1148557009912398040),(989,77380587593332631518183569),(990,3456787025699210412184038061023333265229201430),(991,76473561187221734990135458),(992,38385793119740276307787798),(994,16912449601),(995,257522056610770156716539805716),(996,11990861078954968186946),(997,14093884489946221781047),(998,15237402456538739040278),(1000,981901280825409620),(1002,3252551),(1003,3318087),(1004,14020088513049668362285),(1007,3023177),(1008,3481929),(1009,3514697),(1010,3318109),(1011,1878068121400131634),(1012,1148550411634614491),(1013,1945622115810689074),(1014,1927607717301207090),(1015,864771401797632064),(1016,1135026966690889852),(1017,9298113868640062709810),(1019,15200626083974951534672),(1020,9445872506201683009693),(1022,4612077878327770497053),(1024,9445818456959310561485),(1026,136902084042816),(1028,1121513960731312182),(1032,963850593599782998),(1036,981897982156128310),(1039,1035947774888738918),(1041,1008886589873487968),(1042,1842008535035191302),(1043,8855473093258928529472),(1044,7084369465202650300469),(1046,3416421),(1047,3449189),(1048,3481957),(1051,38388006967746293205008422),(1053,3449191),(1054,3481959),(1057,77077913330993465621053602),(1058,105565935550637),(1059,124809201172684),(1060,2271904730338006202848682145497134),(1062,67132261031769992436841700808414363654),(1063,5172640920948294292569191284785314),(1066,1022612829947960112727198457911),(1067,3481969),(1068,8892362091552025682056),(1071,136354073264332),(1072,8892362086054467592393),(1073,1950105371922587701),(1074,4686035998007800348727),(1075,5192923325414011220623765154676916),(1076,633901773896676373164203933900),(1077,9335174029560744943764),(1078,940937797626638517488289628182),(1079,72846082639502610793832584),(1081,1396149973036736543),(1082,69219305198679719050289316),(1087,136903425425472),(1088,119998505593084561550655492),(1094,85771571175452),(1097,3210012724991399206932),(1100,16913473660),(1106,77380661308245835498840271),(1107,1711436585126027349),(1111,75566055071188231870718099),(1113,15975889226929923350581),(1116,4990042282019735149658621567631494),(1117,122407650373614628820762655),(1125,4686035996358532931639),(1129,15975452360722967076886),(1130,3210116313280722427957),(1132,11437661439067005837365),(1135,9076798003793396162695),(1136,73752777022235678772707524),(1144,9445854497302006898889),(1149,954875284611965093),(1151,633900564823228740750732329032),(1153,9335137996365679403184),(1155,31133049971391631775154196),(1156,9371972920119111884869),(1157,810733703222796349),(1159,348491185633614272747359012979740235178194),(1162,26296424243129542303277076),(1163,136902151045174),(1164,1121517267924459668),(1166,12214525975),(1167,9445872513898264404125),(1168,16711491636),(1172,9445854497301805670601),(1180,16644177951),(1185,9002984002601855197205),(1186,14093884491596093415511),(1187,1031445275377049801),(1188,1711436585125765173),(1189,7708197100478707265419444872773700),(1190,1376412),(1191,309517654655852345189689081929),(1192,4612172453921891459101),(1193,1376321),(1194,92367500271671),(1195,8892344075504718577857),(1196,14093884498193834369118),(1197,77379554490089514330611913),(1198,139104865665236),(1199,56826647007790112698964401252653785094),(1200,9445746394416664862917),(1202,9076798003793396162710),(1203,8818336396984582242440),(1211,13577312605488242360365),(1217,126035128867289459990429732),(1225,1121522762394681398),(1231,99136086640987943144554504),(1232,810733704968315012),(1233,15384967400829514850324),(1234,70126147096801536703266948),(1235,9445746397715535339721),(1237,633901772974235573491680747688),(1238,45639237356963609098731540),(1239,72846340934460285912645768),(1240,1787965339640979460),(1241,633900261816965561004399952017),(1242,123158187999261),(1244,136349240836228),(1245,9187541525228378824905),(1246,1116998822943662096),(1247,2031681),(1254,1139534415213011077),(1263,314473646385412919117069566022),(1272,111225344855152481960271920),(1275,15033958496),(1280,6653432566578965862614287772098630),(1287,32040297616812779986280454),(1291,4949474987839121394242693149343949),(1297,9408911458013143376062),(1299,8302030241949530955840),(1300,208924121587772),(1301,14905541226988472623148),(1303,124826276857169123924820030),(1305,2150183032292206961375767593132052),(1309,1153027619290603581),(1310,2031840),(1311,1720444885033271358),(1312,14093884498192558907423),(1313,1540282755446382614),(1314,114860497212371975625351241),(1315,70125667467947571225632933),(1316,9408852908468805959873),(1317,279807698323500494243930701892),(1318,1387155418501308469),(1319,1387155418501275701),(1320,9408812373322977894598),(1321,3383639),(1322,2810185),(1323,1481735960290443286),(1324,3383607),(1325,1265545583842967574),(1326,11474446839726003904543),(1327,3416445),(1328,14093884496544566927422),(1329,1153061708313116883),(1330,170428463505427),(1331,9408879927867479834831),(1332,32039153918684608174850087),(1333,9003056068993060839629),(1334,945894393560867997995703517246),(1335,14020088513050473963612),(1336,1121523316177813670),(1337,1396149973036736534),(1338,11437373172956055117855),(1339,65894242622850078675615876),(1340,12544348973408069525524),(1341,9408839395470833500310),(1342,8449599696438547423365),(1343,3383679),(1344,3137917),(1345,16644276255),(1346,7969952822025367494789),(1347,38388006967746293205008432),(1348,309521886228302930912586989648),(1349,1387177408264028189),(1350,1157564209166024768),(1351,1157562001754161216),(1352,1153060609405583580),(1353,13208364209916567396422),(1354,9076811516241478590614),(1355,977386677893398592),(1356,77078356151939224357576866),(1357,31133566511758590756855830),(1358,1860053722890649650),(1359,609140554521360683072675758280),(1360,1144031964371361887),(1361,2535581006341135292622127065735221),(1362,9408979025203170083004),(1363,1148557007965921461),(1364,9187577559522687508649),(1365,9335174030110970544343),(1366,9445854497302006997205),(1367,633901773675297423283573186764),(1368,604182446986724954956697960520),(1369,3121461),(1370,42540427931314924404971145740016066760),(1371,70126147164368727669645445),(1372,38386604889075008240279605),(1373,3416405),(1374,29319919527918515213860884),(1375,9445854496202428260553),(1376,73753182891143743537709225),(1377,8117414164280441520273),(1378,8523368657784919367830),(1379,3449173),(1380,25692699239112873404039188),(1381,12618036865012607639574),(1382,1835176),(1383,9003024534998502449353),(1384,1720444885033402430),(1385,9445881522748867313852),(1386,14093884496543291547703),(1387,14093884498192558989367),(1388,981897982156251268),(1389,8560320698775009566884),(1390,869296994543542434),(1391,633900261816965561004399951903),(1392,1387155418165714980),(1393,14130714927699797540944),(1394,3023207),(1395,9445872508951536042172),(1396,16980549846),(1397,1787965337157812228),(1398,262470492037476332793191841836),(1399,76472860093842898354847876),(1400,1013428127954018461),(1401,1080994217999245484),(1402,1103503968993730758),(1403,11363649242107861958661),(1404,9445881522747390746814),(1405,14093884491596093440062),(1406,1031444175731146949),(1407,14020088513050473570349),(1408,8560262140434176327816),(1409,3416373),(1410,1139543210634780829),(1411,2793781),(1412,2924885),(1413,1013431426489106600),(1414,7969952819276588228755),(1415,3514709),(1416,9076811514592278274198),(1417,3383655),(1418,77380587521269540660576461),(1419,65894242622850079749456006),(1420,1531270607113969684),(1421,1148557008301629628),(1422,574473699433001609407595872390),(1423,8523409190731657134287),(1424,1144045712428294318),(1425,633901471333153050184327495877),(1426,136900539498526),(1427,633901471333153050184327233708),(1428,945856316234855744563084771390),(1429,29961965646353279914391515904291907012083186728964),(1430,60450977016723968642056257),(1431,9076811514592278274246),(1432,4612235510911798231069),(1433,9076770979995400183955),(1434,1391681012522254396),(1435,136902620020790),(1436,972895730301067411),(1437,7969952819276588228756),(1438,1121515617717125216),(1439,3121463),(1440,314474552304843223513463930918),(1441,15975452360722967052326),(1442,74961592143371466979074180),(1443,12885696576),(1444,9408965501208202059959),(1445,1139537714687090857),(1446,1400688211777126460),(1447,102770058275970783923052564),(1448,3468402264857574031380),(1449,4685864854622742945823),(1450,9445881522749001547998),(1451,8560262142083443753095),(1452,1724948484660625468),(1453,1572961),(1454,623995533130310267332200112324),(1455,1387141674270367780),(1456,77380144848956864352297136),(1457,13134635782615975370788),(1458,1085487370991116421),(1459,2793801),(1460,1040447525889581191),(1461,34156213174254881670037540),(1462,77380587570812985120686244),(1463,314473646274736963220564008998),(1464,1396149973036736550),(1465,12101532542244949114885),(1466,13825794191),(1467,2695479),(1468,257517825333530544712203034632),(1469,1032479775865302696978226421780),(1470,3121495),(1471,3514711),(1472,2810167),(1473,9187550532427432140998),(1474,9076843046387410083975),(1475,11437553318590417379366),(1476,1711437685778513980),(1477,77380587539285585618550941),(1478,1396185707164639263),(1479,1139540463197888669),(1480,13208422760010325221414),(1481,9445746394417000456393),(1482,594280739471172763566899650624),(1483,8412616123095850721344),(1484,136901411995702),(1485,136903560536150),(1486,9445872500154570481865),(1487,1121513966301528128),(1488,9445854497302007029976),(1489,9187455929888497270838),(1490,1540331134427783253),(1491,1121528259952902198),(1492,42041784871396667034535587710961762473),(1493,38388006967746293205090369),(1494,9187541525778134745284),(1495,628946386297930151885490462885),(1496,9445818456959042117839),(1497,1153058409375523029),(1498,1878069771338743868),(1499,9408970004258610659534),(1500,9445746396066469306525),(1501,28412966863738020437475350),(1502,3468379737511575330854),(1503,14020088513050473963580),(1504,9445854489054595850375),(1505,116561118240852),(1506,11437553318590417354774),(1507,1062184593451192378466970550292),(1508,1139534415615606868),(1509,77078356133924276428005582),(1510,77078208564476386293039201),(1511,1040457422299799716),(1512,12101573076290862874641),(1513,136903425531988),(1514,9445872500154570481852),(1515,574473095154568256077478568134),(1516,73753035317191154129543332),(1517,2031713),(1518,98966516178965),(1519,9445872500154973249752),(1520,40546159957512829663711936759556907028),(1521,114860497212360430753120276),(1522,169876023050248),(1523,77380144857962415681773744),(1524,1148557008301678808),(1525,8302021240249378193558),(1526,1148541614467752086),(1527,111225344837124888371527727),(1528,1179713),(1529,1144030859423809591),(1530,1121528813467713737),(1531,562164084371668669231604741025379937329196),(1532,139653010940109),(1533,17046683713),(1534,12886179937),(1535,16711491681),(1536,1080994217999442092),(1537,92368641007625),(1538,12886081600),(1539,9408979023553701355727),(1540,16912449633),(1541,138555176222784),(1542,26297162157928486757777430),(1543,12214345782),(1544,70126220906302428157116551),(1545,1265562078530912276),(1546,9408852906269715611798),(1547,8892344050210917417096),(1548,9445872510601272983675),(1549,77078097884015240020369570),(1550,792725353370058887),(1551,102761830983071316857487369),(1552,1153045214430691423),(1553,1573008),(1554,12654934852911363571719),(1555,626466576952128180762137075892),(1556,767600205018338591858888204310),(1557,9261364533069014925476),(1558,1121528813736173783),(1559,14093884489946423025695),(1560,9076811512392852299977),(1561,9408812373322977894601),(1562,9335025395928628043977),(1563,13208440776058035019846),(1564,981897982156210240),(1565,6494033123002691993736),(1566,11437553318590417379350),(1567,11474446833129337110590),(1568,14020097521898996146236),(1569,940910600596194861120471334972),(1570,9003002018649834405909),(1571,1711436584052031547),(1572,115464222261428487545389103),(1573,9335137992517186986129),(1574,77077913376038258994585776),(1575,13134590746619634556996),(1576,107598382910852910686052425),(1577,940942028867007175288410374204),(1578,1148557009174143191),(1579,1040449725718405270),(1580,999917878962077719),(1581,972895727079120967),(1582,7121262964898364047376),(1583,1139547059999383758),(1584,1720444884026351671),(1585,139102583947432),(1586,8043748802220925706402),(1587,981902380337037398),(1588,7969961829224622252167),(1589,227056332455986),(1590,75566940564456010818404530),(1591,309519165997544756919495245870),(1592,8412697195593711812805),(1593,1117025213370474697),(1594,604183655912936430039030988932),(1595,1085493418036633764),(1596,40546017948455235769150623125876261015),(1597,9408961006405741690977),(1598,1153045214095073481),(1599,1121518367436087446),(1600,9408961006405808742613),(1601,5172623584951930333818784113606856),(1602,65289669010057028514799751),(1603,1711436585126076507),(1604,574473094970082794893887996036),(1605,609136625549358428175966994566),(1606,70125925758396699048984712),(1607,15436906723),(1608,8560262142083443769477),(1609,574473094970082798742581878982),(1610,972894630655205523),(1611,1080995317645164735),(1612,136352931848208),(1613,1144046262788145329),(1614,9076820523440800456902),(1615,8117490733720443977873),(1616,633902378470275654318923940002),(1617,9408961008055680303320),(1618,14093884496544365289527),(1619,1144046262788169902),(1620,9187550532977523703905),(1621,1396151622304153631),(1622,1067478469435760772),(1623,7261909808262209505806627541467208),(1624,421967749342159459622661963987299036446724),(1625,13208337187768711651407),(1626,591805464962424588981524570308),(1627,1148538315999994054),(1628,9408961004756541432034),(1629,14020088513050138124341),(1630,1076486768202145926),(1631,9408924972108614082722),(1632,12987016787982040137801),(1633,314474553079800153585719410768),(1634,9408884439714182652111),(1635,12953501750),(1636,1035950524204638342),(1637,9187451443338951557268),(1638,1153058409308528856),(1639,8486484173537817460935),(1640,9445872513900143747292),(1641,37783101291044111051563044),(1642,9187478468785342161058),(1643,29319919527919614859804694),(1644,1540298698834763798),(1645,13134590742770001485897),(1646,4990042280206309504225034221305990),(1647,13208377720165357969481),(1648,8449622216635707965641),(1649,1121526065091354820),(1650,9076770979996407218326),(1651,12618036868861838041110),(1652,1148557007496159389),(1653,1121527164602982497),(1654,56826646987983072070380302455825514500),(1655,272378244514564324466885181462),(1656,9187518998432739565764),(1657,314473646385435442613838397520),(1658,34714098371530974360876913147404806476809793323014),(1659,9408965514402811355326),(1660,73752924596188818204934345),(1661,9187518998432538239112),(1662,633901772974213054940499288148),(1663,77380144848956865694474416),(1664,1139547610426384585),(1665,16711688244),(1666,1540353673946374166),(1667,12544240884268099248148),(1668,13134590746619634556964),(1669,15385039467770878173204),(1670,9445818456959444771017),(1671,1531276106215890964),(1672,1540278906820018231),(1673,93702598165046504173256710),(1674,9224493560170953719986),(1675,9445746394417134690449),(1676,1387141674270367764),(1677,108203546837467422681391177),(1678,9187491980684071469249),(1679,9003002018649834406021),(1680,9187469459386929922181),(1681,9408970018003512787175),(1682,11437553330685716389941),(1683,633902378359595187678180262094),(1684,9408924972660920205478),(1685,633902378359608698477062373582),(1686,1387190602873348146),(1687,8449581680390569533588),(1688,1139528917520589001),(1689,2576128490155799620174094440783916),(1690,604186074354943536044875022504),(1691,9445881516150320775343),(1692,77380144799411771899830473),(1693,8117540287063193264261),(1694,36875853429412795251048468),(1695,9445854496202428186825),(1696,9445818456959444811921),(1697,9187491975735597891741),(1698,589329584920738304981307015302),(1699,9408884439714182586569),(1700,9445881521099398504670),(1701,72846340893922941463986312),(1702,1013430876867518665),(1703,9445881514501254799550),(1704,8449581680389965119635),(1705,9445872500154771898583),(1706,11363577191111095369757),(1707,8523368657784918950023),(1708,15033172033),(1709,1139534415614607388),(1710,571993588077150695108818124934),(1711,1153060606586691772),(1712,1130525566757953671),(1713,70126220906306276448305288),(1714,626465669999504545310672756929),(1715,9445872495206566863053),(1716,42540427931311599711379739922002411689),(1717,100065692762245),(1718,257522057164172478927826354196),(1719,9076770979996205965462),(1720,1026935627428962436),(1721,15385134050509878386741),(1722,9408961008055680172233),(1723,4564091872093495685051753457533085),(1724,77380661366789332052598982),(1725,1008928926910300366),(1726,139653010145345),(1727,1013429776953188487),(1728,70125999545369695016329352),(1729,13422362689),(1730,8449622214436684669076),(1731,9445854496203099398360),(1732,1860038328989499447),(1733,8707894644217054830756),(1734,99136086636478846428848196),(1735,1153061706366836926),(1736,604184865318429918686031954053),(1737,2793783),(1738,1121527164602982598),(1739,1540287703248609299),(1740,609133602681357510002217107588),(1741,15385147558008279416877),(1742,9150544413602230616196),(1743,1835073),(1744,15033958464),(1745,1031442526463664276),(1746,4686022490505305563183),(1747,11474446838077608960055),(1748,1835200),(1749,14093884498193632993367),(1750,1139528367697477686),(1751,1121524415823773780),(1752,1121523316177797284),(1753,9408961001456731234497),(1754,71637415074307212777652360),(1755,41875631369449486008200264007363903684),(1756,9003002018649833898067),(1757,1148554810352263394),(1758,66498041305732462637383820),(1759,131957302001805),(1760,8560262138227098968133),(1761,37783470270965980770877486),(1762,9187577559523090243800),(1763,9445818456959310536905),(1764,9187451443338950516757),(1765,9445818456959444779153),(1766,633900262407274883261902012628),(1767,31133234447846165530992660),(1768,108202919607636519910301769),(1769,77380144799411771899814089),(1770,1472735356159115308),(1771,8892344070555641061533),(1772,2555846082366163931527589801771038),(1773,12618036865013211799574),(1774,114854594393887676283191361),(1775,9408852909568586023105),(1776,12101532537847171063878),(1777,7708197100478707265419444872511524),(1778,2211045119104011747347490360803356),(1779,7707850503865366739109016880250917),(1780,999917878961578119),(1781,1531274456545263635),(1782,15385579921719079870565),(1783,1035942826683719814),(1784,115457101809203891151495199),(1785,2576128491667288936085707345477676),(1786,119860593524904),(1787,1022438075987951764),(1788,1080990362929848399),(1789,30830043577577798159613956),(1790,1747451633954234372),(1791,8892402627796626940069),(1792,1135030266232430748),(1793,1008926177124515936),(1794,12617996332616364138518),(1795,999917878961954963),(1796,1277969),(1797,954848888547090453),(1798,116558701961237),(1799,1067474069576982676),(1800,2150173130585465956269840052797468),(1801,9187564039927376838801),(1802,8560329705974398263431),(1803,119687567288493311217205314),(1804,9445854496202495295703),(1805,66498890031625530464845957),(1806,1396163717401862197),(1807,14020088505352482988085),(1808,633901773527669425848832401608),(1809,9335137994714801275044),(1810,14093884498193834369086),(1811,9445746396066469306581),(1812,8301958167859664355464),(1813,8302007727800288780421),(1814,9408965514403885097150),(1815,114859316620751259287593005),(1816,32040297805993102333558828),(1817,1013431426489106595),(1818,9445881521099197178046),(1819,1860038328989442086),(1820,626472924366137529570195841224),(1821,9187491980683735875782),(1822,1008905279020638229),(1823,15385134050510213890067),(1824,8117540287063797563573),(1825,616563963369035775440288284806),(1826,623997044287571266022216900756),(1827,9408852906269715611783),(1828,418457889344036316109309911105),(1829,1153061707239112815),(1831,126035128867289459990233148),(1832,633902378359595182179548192902),(1833,767611684168092490135570333702),(1834,604184865318429934631098302600),(1835,5111783788013115531307940503388329),(1837,1121506269720019008),(1838,74357239914028594649227399),(1839,14093884496544566591535),(1840,5152356030023180206816579912515638),(1841,1540298698364862486),(1842,1031448024424554697),(1843,8892344074404938391697),(1844,2064508),(1845,981897982155833478),(1846,1013429776953229513),(1847,136345952182359),(1848,136354475008087),(1849,1148554809278431433),(1850,136347965448279),(1851,75263934301249864528281684),(1852,70125667467950870095790215),(1853,2080894),(1854,1117016417478754461),(1855,1076479072627450006),(1856,1117016417277452433),(1857,995412629462950021),(1858,16644276289),(1859,77077913344508114606137545),(1861,9445818456959042101453),(1862,770030744659466993303550083092),(1863,1387177408263913501),(1864,8302034749398523125917),(1865,75264524615086170844102863),(1866,5192925800084979504328948749828302),(1867,636374026718118887518549606536),(1868,1873531533537984534),(1869,73752555643291296035217556),(1870,111225344864161882049978405),(1871,153940821983252),(1872,1139547611097391305),(1873,1013431426018943123),(1874,16644177985),(1875,2031808),(1876,1384500),(1877,98966516703367),(1878,77078208559972786263220425),(1879,30830043577577798159638532),(1880,9408961008055076266200),(1881,41875631369449486008200261808541991044),(1882,38386973855493776128262164),(1883,13134644792563942072388),(1884,1148554259522642124),(1885,4990069519723467428909853051265186),(1886,77378373754329416970027165),(1887,1474612),(1888,1121518367436087494),(1889,9445818439365111021713),(1891,8892344072205713907905),(1892,633902378211994207992644591822),(1893,1144046262788145343)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2540097 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x604726c3ab0acd 0x2c061898b0106e6 0x15f272cc00501bd 0x3ec63a457d8d5a) (w 0x16ec65146ad8846 0x26940118ada9d13 0xd540254ec58cea 0x26c04c86768097)) (q (w 0x14dc2538ddc8137 0x1b621aac47d1d22 0xe7625c852d073a 0x1d2a33bc0c908b9) (w 0x1441b142af855e 0x3b3606583329bbb 0x35da764c38f1d91 0xe546324d7788ee))) (q (q (w 0x92e1258ebe9d9f 0x32c21cfc39f0741 0x397400743a18186 0x11c47134e5d8852) (w 0x1a54363870c9c4f 0x1cbe3978b149da3 0xf245768e5f0bc5 0x178a58aca3f0df6)) (q (w 0xb8465d83c90c6e 0x1f0c43e8a3f0df6 0x1e6c581875914fe 0x1bee128893a85c3) (w 0xd0433282471915 0x9442d38bc1157e 0x28fe34884830e72 0x1eca55fc51d1d91)))) (q (q (q (w 0x23ca769c0b70166 0x4443ce4ed581ae 0x3ad411b845918d6 0x34640678e1d0506) (w 0x1ec420c84b50412 0x1fd452987ff0eb2 0xd6a3cec0ad14f2 0x2ecc4974a7984a2)) (q (w 0xed40fa4eb5925a 0x332401f89ae9daf 0x3124b0c40b12c2 0x8f44a040c58cf6) (w 0x3145eb8bf512c2 0x3162dc840b0a7e 0x2fd406285191281 0x2cf412887371262))) (q (q (w 0x24aa062c74704a2 0x27144e9847f1d12 0x1bec53c80c50cfa 0x9446d98940967b) (w 0x29e40628b3d0b72 0x24745a840c58df6 0x206248ec53f094e 0x1cdc63e8a3f1dae)) (q (w 0x2fd424a840b0b72 0x25ac5ee891c967b 0x14fc10c84d909c2 0x193c08d8c5c923b) (w 0x247440c83dd11b6 0x13d424a8b3d1012 0x2e8c2058bf50a7e 0x1bd439b82d712de))))) (q (q (q (q (w 0x29e412385b9018a 0x37d2404cd030df6 0xdcc2a48b2307ba 0x16e42bc84db12c2) (w 0x120c205853f092a 0x2b45a8454997ea 0x81c08d889c9033 0x1f441ee88e50c9e)) (q (w 0x129c27a85b91032 0x1cdc205853f092a 0x15240678bf50906 0x22fa2a4c2510e6e) (w 0x81c40c889d024e 0x136427083b50ca2 0x13d42dc80cf0a92 0x102c29f84a717ea))) (q (q (w 0x227a2a4c4830e6e 0x23043288207024e 0x14fc2dc84e1076a 0x206624187370816) (w 0x193c103811b113d 0x206463383dd11ce 0x14fc24a85b90a92 0x2fd424187370816)) (q (w 0x7d41da8ece8a93 0x30b451f8bb317ae 0x14fc24a854918fa 0x1cdc241840b17ea) (w 0x202449885b90dea 0x340c37d8a7904a2 0x1c02062c747018a 0x29745c641f589ea)))) (q (q (q (w 0x248c3ce892c8a93 0x224a37dc931125e 0x6f40e648098586 0xb040e1861102c2) (w 0x147407883ca837b 0x137429c41c38d8e 0x2e343d58a40839b 0x227e0628a309033)) (q (w 0xdca0e3c4d9038d 0x83471f491d867e 0x37406d87b2841b 0x3afc5ee8e0a81bb) (w 0x14f424a853e9483 0x2ce45888c6494bb 0x36e34f847701b6 0x71a59cc5131a71))) (q (q (w 0x252457641c788fa 0x317605689da967b 0x382e39b87210c5d 0x38fe1288c0f12c5) (w 0x18ac2158c8d08c9 0xc7c3d9830f0682 0x166c2a38e150d1e 0x15940da81028c57)) (q (w 0x9e46ab41038362 0x38fc49141b18692 0x2d9e5b3843e836b 0x4a139c2731499) (w 0x10b468a44c7898e 0x17fc69a4a4d8d8e 0x323623d8d628bff 0x355e39584791aa5)))))) (q (q (q (q (q (w 0x254649689511161 0x27a232bc6571975 0x3b42014c0290e56 0x2acc65d4d638a2a) (w 0x237408a88b69c2b 0x17542cb894e9d13 0x15fc3ee899e929f 0x165c02883050152)) (q (w 0x15fe20c894e860b 0x1eca4cfc2491c7d 0x3b5e69d8e3f8526 0x35e631183471af1) (w 0x314a76cc4070a7d 0x1fec587883110f6 0x195470a822290f7 0x53270ac27d0cba))) (q (q (w 0x17542cb830110f6 0x195e32b822290f7 0x2492242c99f0909 0x7c4604edb92a6) (w 0x267c49d4edd917e 0x2cae1cc8b2a9dbf 0x169c23d834105d5 0x6d4123854e9dc3)) (q (w 0x20b452f8de2836b 0x11ec5584de38baa 0x2ac65038679138a 0x3b8e4b782491261) (w 0x3b9627084d10011 0x3b9e12382491db5 0x36ec30b866f1c69 0x2e24253853e9c6b)))) (q (q (q (w 0x9f4205875910fa 0x3bae7418d1e9dd3 0x39a43cec2a10f39 0x9044af4eed803e) (w 0x12b452c8a530ed6 0x73c3cd87a3097a 0x106406780ad149e 0x90600f8e6904fa)) (q (w 0xf41bd8645194d 0x8bc5388e4303ae 0x21ea01ec547090a 0x2b42ea827d1c2a) (w 0x19e439586ae90f7 0x9445fd899a9c87 0x4a44684eef9282 0x361e39b8d869de3))) (q (q (w 0x252a779c0df1add 0x252e2ea882d14be 0x19f421184750889 0xd601a895e9deb) (w 0x13d43018d230e25 0x387429686390552 0x1a3c3d4881d10a6 0x1da45954713890a)) (q (w 0x1dcc075874507be 0x47c27c8e170706 0xbfc32a8cd70256 0x321c53786e1043e) (w 0x297c4c1894b1292 0x17542cb83050e26 0x33c117806707da 0x1fda075c4850412))))) (q (q (q (q (w 0x1a3c65488550c06 0x3814676421f890a 0xc164228b2685ff 0x387411b814b0445) (w 0x82406787af0f46 0x1c4e13e8d188297 0x11723b4c1c11d5d 0xdea06cc0d9065a)) (q (w 0x5c61bc858902e2 0x3b5c1a2805b02de 0x161c3018ca48ee7 0x2d04438815f14fe) (w 0x2cf23fbc6b71712 0xacc217495f95fe 0x29be00f88e69307 0x30437f87ab1879))) (q (q (w 0xacc232846b09ea 0x3452595c603164f 0x1672362c6c5042a 0x10ac18f86c5024a) (w 0x1622092cb4b000a 0x1a3c1a0847b1656 0x146b5431f890a 0x2dec219855c9657)) (q (w 0x15762cb85d51296 0xf24a5cccd1265 0x8bc34786f304da 0x33342cd8547090a) (w 0x9b63118d4e807b 0x1bce4ec8d551189 0x65c42484930ec5 0x19644a741978792)))) (q (q (q (w 0xf2643b882f0aae 0x1aba249c0d711b9 0x8bc23d80f50cca 0x3a6a3b1c5a7090a) (w 0x379c6f14849884a 0x2cf652f85d51c9e 0x30421b5c36b1b61 0x1e3c65c4b41970a)) (q (w 0x1e3e242822f0d1e 0x15f25b1cb631975 0x15f665b851d11be 0x237e49583011259) (w 0xdf2608c7151941 0x3a8c17a44038806 0x3fc6484c879dca 0xffc1fa8c3881ff))) (q (q (w 0x33b609488cc99af 0xffc1fa8d7f162d 0xd145c28378962f 0x29de0048a769a47) (w 0x5c26a7c00d05e9 0x2fe2023c03b008e 0x4a44c441718e0a 0x35ae1a485889aab)) (q (w 0x934402824f12a5 0x3c73548059d7e 0x2ee415e853c9bc7 0x3a8c2688de29bcf) (w 0x4c6f14e0589c2 0x3b645dc8d171bc7 0x17541e4862c9c2f 0x155c418865e8793))))))) (q (q (q (q (q (q (w 0xf941e283588cbf 0x385a735c8530fba 0x119a74dc72b09c6 0x165c499427984f2) (w 0x327413c4ea39276 0x166c2a3836a84f3 0x261c00f898886d7 0xacc71a8eee993b)) (q (w 0x2622757c4850552 0x2d52772c98b08f2 0xf2277bc6230a3e 0x3bba1e4c3010b2e) (w 0x295c1cc495592aa 0x35aa1ccc4f9064e 0x16a465482e902de 0x29de0078a7694af))) (q (q (w 0x32a624084751385 0x32a44e0847b13a9 0x12862508de29953 0x24ba6b5cb8d11cd) (w 0x201410c80150be2 0x86400a8b9a8be3 0x4744734ef9900a 0x3be477ec9891df7)) (q (w 0x3bfe4028219002a 0x5d26b5c7b11ad5 0x189c538817706de 0x864242822f07b2) (w 0x1b0c636436f900a 0x17cc6334f01884a 0x85e10b8f010d96 0x7f2362c4270d89)))) (q (q (q (w 0x9444fb4f019576 0x10ee6c9843a9e07 0x24c25e1cbc313ad 0x3bfc23c825114f2) (w 0x3bfc23c8da89b27 0x342c3d44d939b26 0x26c45758d13083a 0x1e1611780670f0a)) (q (w 0xcca3e3c7c71591 0x66c4d887850ece 0xaec16082890426 0x2b4104822f00ce) (w 0x2ddc1b14289828e 0xcce065804f14e6 0x53427f8cdb0539 0x1ec455d882d1116))) (q (q (w 0x1f7c0dd44ff8f52 0x2dc40718dfb06c6 0xccc27f8a65046a 0x4ac11780670512) (w 0x2b42cb87c707da 0x6ee3e381490412 0x26345cb89950b2e 0x2b41a882091322)) (q (w 0x5243e342898266 0x24cc46f81ba8667 0x2b410489371276 0xd44751828905ae) (w 0x24c20ddc28904a2 0x2f4c4eb42899e06 0x16242d3832086c7 0x61c1a4860317f2))))) (q (q (q (q (w 0x347c27a82f30dfe 0x1a3c2118cd51dea 0x3bbc6c9800d0cf2 0x1abc2d482528643) (w 0x201410c8485045e 0x32b227fcd930cf2 0xec43fc86a7016e 0x19e4396829b1a7e)) (q (w 0x2d6c2748d930cb6 0x22c21d8c54b17a6 0x1abe0958bfd04a2 0x139626984e51bc5) (w 0x261a1d8c3b10d5d 0x36bc72146af8252 0x1e161d88d9313ae 0x1cb469f8c271261))) (q (q (w 0x201410c867904a2 0x2e323fcc54b1b26 0x23a45bbc88b0f62 0x230c22084e90642) (w 0xa477782b30252 0x13fc3958a8f0e2a 0x152c1d887850ff2 0x1b3c4028219090a)) (q (w 0x25c57e43219b26 0x167c77a88230763 0x161412984e50dfa 0x27ec21185470b36) (w 0x8bc27f872b0052 0x344028219090a 0x309c4fd47859b26 0x1e143968ccd1a7e)))) (q (q (q (w 0x364c33c88050432 0x944396894a8f0b 0x4cc3c247f99b26 0x319a4a5c7f9131a) (w 0xc3c1b78521191a 0x545e783150efa 0x166c2a388050432 0x85a3becb4b1b26)) (q (w 0x18bc1a581950016 0x20420cac5470156 0x1c6c0ce816f0d8a 0x8bc34781950c4e) (w 0x201410c8015090a 0x151c6c9865b001a 0x1df42cf8b4b0b36 0x1ecc1d88ef4832b))) (q (q (w 0x108c2c286fd09ca 0x33ac129859f032a 0x1c544a585470b36 0x8bc3c287f909fe) (w 0x344028219090a 0x1cb45e141959b26 0x27642cd8ccd1c86 0x6566c98321032a)) (q (w 0x57c11b82fb0875 0x29c420b80c11b62 0xd1c2c28e7f06de 0x151c0ca80ad0412) (w 0x1cb41298b4b0b36 0x864242822f199a 0x10fa10bcd93100a 0x29fc58786f90a52)))))) (q (q (q (q (q (w 0x2b8432a879b0f46 0x4941b581451592 0x2b4218820905f6 0x36443d98eef0c06) (w 0x2ac01386791936 0x1ee40ca8ceb042e 0x1bf42a3859b0d1e 0x8bc666872d04a6)) (q (w 0x196c4028219090a 0x1f2c5a341259b26 0x1e6c2528a7f09ea 0x378c68a8ae10132) (w 0x17cc37386e3028a 0x10ac0928ce31b62 0x326c0138d910f66 0x1a3c37e82170156))) (q (q (w 0x151c0ca865b0cf2 0x1ee47778ceb0c06 0x333439682530b36 0x201410c8485045e) (w 0x3334396849b1b26 0x20146c98219002a 0x4cc3a38984804f 0x1214402856f0376)) (q (w 0x10c46c9865b0d9e 0x2d1a013c027032a 0x364c33c8d3f0e5a 0x9e77780270266) (w 0x13fc2be84b30941 0x1c543608ef70b4e 0x1a3c2f880270f72 0x1282013cd93001a)))) (q (q (q (w 0x318c2598ef70afa 0x1c5436085a909fe 0x364c006868f0f72 0x1902055c1950862) (w 0x304092c4a71826 0x19c420b846710d2 0x2c7c1a385171a2e 0x6ee6a980ad1bc6)) (q (w 0x2c0c527827117a9 0x6ec46b8b8d0f52 0x1cb46668ef91262 0x19e4242880504a2) (w 0x9c0ca8d930cb6 0x2a3a055c0ab1dde 0x2ac27f872b1ab2 0x3222055c0270d9e))) (q (q (w 0xc7c0b7817b1cb2 0x196c7708675158a 0x169c12987b90862 0x2ac41a0872d045e) (w 0x15bc1a882190052 0x34fc3678a8f032a 0x12144028d930cf2 0x6ee0558d01004e)) (q (w 0x19cc72a862b06f1 0x6ec2a3830f0632 0x1cb401482530682 0x2ac2d38d3f0f72) (w 0x196c0ca8431004e 0x121411786791b26 0x378a013c8050432 0x19141e98ca7196e))))) (q (q (q (q (w 0x2c04187816b06f6 0xd040a086730b3a 0x33342d38485045e 0x1bdc08184ee8053) (w 0x26c0488215094a 0x378c18a8a4d085a 0xa4013868f1cae 0x32e438287031a8e)) (q (w 0x19ec15185a70a8e 0x8bc666872104a6 0x344028219090a 0xc4c6da8ce28123) (w 0x1c84129830f0122 0x201410c8485045e 0x562048cccd0b4e 0xc4c1b583ab0f6e))) (q (q (w 0xf40c785ff1a6a 0x864048873f04a2 0x19ec2d38027100a 0x338a01ecccd0a8e) (w 0xc3c66685a71d2e 0x8bc33d8d8704a6 0x2464028219090a 0x26e1b286451b29)) (q (w 0x4475d8215098d 0x26c5a0837b1a9e 0xc3c18c85eb0122 0x361c24b85a304a6) (w 0x19ec2a38ccd007a 0x201410c822f0d1e 0x230201ec5a7090a 0x262a048c8e7022e)))) (q (q (q (w 0x275c4f489ff0482 0x235a055cb5b0137 0x39a4081c5011032 0x1c8407a8eef1262) (w 0x2014242822f04a2 0x2aa08bcd3f004e 0x2ae40284850ade 0x45c1298bff13ed)) (q (w 0x201410c8485045e 0x9445e08c8a822f 0x75c242822f1c16 0x2e0c2d3868f0b16) (w 0xc1918d228283 0x6560bd858a82d7 0x45c33e816b1916 0x1a3c242822f007a))) (q (q (w 0x357405541bb8b4e 0x5040dd8c89000a 0x8bc5c18c9307a6 0x5ac3338351090a) (w 0x169c01e81170cfa 0xd4405541418d1e 0x7040198a0e8157 0x1ec43b68a7301ce)) (q (w 0x303414182771016 0x2b420c88d508b6 0x27a44ff89d7019e 0xb5c05540338412) (w 0x5ae12886fa8157 0x8bc3ce80ab130e 0xd040138e690066 0x15bc2428805064a)))))))) (q (q (q (q (q (q (q (w 0xa840b589888157 0x39a401980ab13aa 0x19f40a083250682 0x2014117856f022e) (w 0x5aa055c027090a 0x2014242822f05ae 0x94a08bc0271cd2 0x15bc08b809b17fe)) (q (w 0x12144028219045e 0x2064474411786a2 0x22647018cb71dde 0x13d40138805090a) (w 0x3bbc40c88e48283 0x12144f287d1196e 0x6ee27a8027100a 0xbec3b68e9f06f1))) (q (q (w 0x75e2968abd1042 0x2b40eb84b51811 0xf841e881410376 0x119464980c109ea) (w 0x1a3c08b8341158a 0xf42d38027100a 0x2ca20a0c0ab0cea 0xbcc3d881871116)) (q (w 0x347c5c682c3011a 0x3bbc47b89191dea 0x20142428cb7092a 0x1a3c23284f5004e) (w 0xdec0bd893e8377 0x1fc41ee83d10b12 0x2b142d380270376 0x6ee347834108ca)))) (q (q (q (w 0x11243d48ded0189 0x2ccc475823704a6 0x1adc40c815f02f6 0x3bbc2c4837b01be) (w 0x299c1ee83d1008e 0x82410c822f071e 0x169c1a88485100a 0x119427a8ac50182)) (q (w 0x235a023c68f0682 0xc7c46e81d784a2 0x206404682f3030e 0x3bbc48c8ef51a3e) (w 0x11c4238cb7092a 0x2b1423284f50376 0x1214402868f0682 0x199433a81430b4e))) (q (q (w 0x40e08189308287 0x121440282090ea1 0x4bc45041878d6e 0x23a428688188377) (w 0x40c242421593d2 0x2ac0a08143100a 0x9446d98eef007a 0x22640a085a71b52)) (q (w 0x9c44c403d804e 0x5cc0bd8cfa8157 0x3bd41d48cf08207 0x369c61e41418622) (w 0x18c20141438d6e 0x262c0b9c3110376 0xd44402856f0136 0x12145ff803d0b4e))))) (q (q (q (q (w 0x26e01e810304a2 0x11940bd81710b11 0x19d401e834119f6 0x19942d3868f1a7e) (w 0x5cc08b409b8136 0x2ffc128898b0136 0x348a04dc03d0b4e 0x139c2228ed70cea)) (q (w 0x26c49841038622 0x40c0c38eee82e3 0x1a3c08b867d1b66 0x5c404d803d0b4e) (w 0x1c8429141038156 0x40c1a0876304f2 0x169c242822f0d1e 0x26c01e8389070a))) (q (q (w 0x864242822f04a6 0x3bba01ec09b100a 0x261c013889904ce 0x289c739409b890a) (w 0x26c758871f053e 0x106435588b70b4e 0x9c01e88990412 0x26e4028485130e)) (q (w 0x2622081ca270a7d 0x171c69e409b8136 0x2b412084190b92 0x47447281178412) (w 0x9f41a884850ade 0x3bec0138899100a 0x115442a409b8136 0x2354527879b14b2)))) (q (q (q (w 0x57431741718412 0x16c1c78e650b12 0x3b5c3b9834502de 0x26ea0aec4dd1c56) (w 0x2efc36d898d0ba6 0x2a2c142875910fa 0x8244ca815d116e 0x121411782531b8a)) (q (w 0x3bbc35b88050432 0x22642d3867d1d62 0x31020b9c027007a 0x39143d488c514be) (w 0x230404e8d25038e 0x371410c815d085e 0x3bbc159812904fa 0x22642d3867d1d62))) (q (q (w 0x12144028027007a 0x11245b487b282bb 0x13747158293013a 0x5744f988cd1126) (w 0x5cc13e82b30252 0x371475882531dde 0x1214117809b0cfa 0xf444c85a70432)) (q (w 0x378a04dc805004e 0x19f40a08423008e 0x163401480271132 0x206446e4047807a) (w 0x19d418f8e3b09ea 0x94c1758eef02f6 0x12141178dc51d62 0x9c44c88050432)))))) (q (q (q (q (q (w 0x3fc01480471912 0x26c1a0803d0b1a 0x65407a41418b4e 0x11c64481410cca) (w 0xd04014858d01fe 0x1214117868f0136 0xb9a014c03d0b4e 0x135c1388c9b1d96)) (q (w 0x33c104841911aa 0x28fc402892f125a 0xd4406286330af2 0x2f04645833d064a) (w 0x1a3c1288485045e 0xa439c8d3f0cca 0x39ca023c5a7007a 0x2354497409b9c0a))) (q (q (w 0x201414280f5925a 0x15e451f80271132 0x8bc5e08c8b064a 0x19943478251090a) (w 0xf401487391a7e 0x11c04d88b10b4e 0x2f043328c8b067a 0xa439c82511a7e)) (q (w 0x1214117868f007a 0x5ac54b40298b4e 0x1b4c36a827d0f1a 0x29641b487e71126) (w 0x150411a87d30f52 0xf0c2c58787066e 0x15bc22d8459064a 0x82411780670d1e)))) (q (q (q (w 0x11ec24084830b4e 0xd4401380291cd2 0x1214067815f100a 0x51c13b8a0e807b) (w 0x1e0c1b482251a32 0x1d6470e8d130382 0x15bc01e880b0f62 0x39a4104822f00ce)) (q (w 0x12140678805004e 0xcc3ce8bd2808f 0x11ec24084830ade 0x201401380291cd2) (w 0x15c44014033890a 0xcc01b803d008e 0x201410c8485045e 0x24bc1508b9e807b))) (q (q (w 0x120c023c9e913aa 0xa4734847b0902 0xd207fc805004e 0x343c2b880e7097a) (w 0x86411780ad0872 0x2dfc1b18abb019e 0x2eec3d487af0ed6 0x33c019803d046e)) (q (w 0x2014104856f01fe 0x39a42408483090a 0xce1a880270052 0xcc07f841906c5) (w 0xce01484810906 0xa4240848306c5 0x9f4128898a806b 0x24c44fd854702e2))))) (q (q (q (q (w 0x121434780350f3a 0xa473484830b4e 0x11c0198805004e 0x11ec2408483100a) (w 0xa601380291cd2 0x3bc0c5825d1ca5 0x1dc43c180690202 0x1d244d880010ebe)) (q (w 0xbec36f85d319c6 0x1aac21f86550836 0x30c06588e50982 0x15bc09380e7018e) (w 0x294014822f00ce 0x1dac3cd8a59050a 0x2a2c3d18b0f0eea 0x201410480271132))) (q (q (w 0x1da45394001890a 0x107400c80e3046e 0x15bc26086ab087e 0x2964052822f00ce) (w 0x2a2c3d18b0f0f36 0x6624288050412 0x6449682510d5d 0x601388990002)) (q (w 0x133426c8afd18e1 0x1b9454a8cd518f2 0x19f400680290d1e 0x23aa00cc423163e) (w 0x1114479831b1882 0x378c77784d9171a 0x2c7c00c85130a32 0x371440284850846)))) (q (q (q (w 0x16a449740338cfa 0x1ce46aa40359d62 0x27cc62089eb199a 0x29643ac887d0066) (w 0x12141048a8b0f36 0x19f46e28805050a 0xd4777403d8002 0x433e8033007a)) (q (w 0x21f43cd8a59050a 0x20141048a8b0eb2 0x129c77a4033890a 0x165c3708c5305f6) (w 0x1e8441882850baa 0x2264545875910fa 0x12144028209004e 0x26d201ac029138a))) (q (q (w 0xd44fd8ccd0e42 0x23a201ac23d1406 0x296401a8eef171a 0x9c44c8a8b0f36) (w 0x27a440284850412 0x9c44c80010066 0x11fc23a89e88067 0x609580010066)) (q (w 0xa463a80b314ad 0xce21184750cfa 0x140018ef31dd5 0x19f4242822f0d1e) (w 0x2372002c42308ea 0x2ac08f88050542 0xcc3828bb2806b 0x206477789250b52))))))) (q (q (q (q (q (q (w 0x201435684f511ba 0x1433e8905090a 0x30e2019c4750052 0x1fbc04b829309ce) (w 0x166c2c282530dfa 0x108c00280330a8e 0x22dc482867d08ea 0x864242822f130e)) (q (w 0xce01a80ab100a 0x25c14984e70025 0x20c443e8b62806b 0x9f411087a10eb2) (w 0x40998032807b 0x105c092403394f2 0x11e58f8d170246 0x235c034c11b1121))) (q (q (w 0x11a04bc4e11db2 0x37d428b834718b2 0x2b40148bb9012e 0x22c439c8479100a) (w 0x24c2023c2511262 0x1ce4666409784a2 0xd441140e388f2 0x1412881b10b0a)) (q (w 0x275c46184750846 0x151c2cd80e31222 0x1214117868f0cf6 0x35c429f4035808e) (w 0x108c26e8d43000a 0x1ce430d84790052 0x22b440c8eee800b 0x38e00c84f50a32)))) (q (q (q (w 0x25c23c8005117e 0x20142428047006a 0x1212002c0271132 0xd623c880501c6) (w 0x31243ec81971949 0x10fc35b8ad7097a 0x2c3c43e8eaf1dde 0x1f0c4418735047a)) (q (w 0x23343cd87a30eb2 0x21ec1808a4f0336 0x9f401a88bf1482 0x22f445b88c9118a) (w 0x86411780670ade 0x201401484850412 0x129c29c404788f2 0x25e104827d0fee))) (q (q (w 0x2c7c04b8a270a71 0x2b540cd8882812f 0x23ac47288e304fa 0x25c27a881911ba) (w 0x1cd433286670d6e 0x121434785a11b8a 0x11c23c8029100a 0x2f443bc8134812f)) (q (w 0x12f4256878b171a 0xf2473587a90fba 0x2e5c2cb85d50aba 0x26444c68987132a) (w 0x38e1178067130a 0x10bc077c11d11e5 0x3fe159827d015a 0x310c43e80e111a5))))) (q (q (q (q (w 0xacc07f89e1085e 0x121404b80e304fa 0x201401388990052 0x381429c4097800a) (w 0x3bbc38f85191af2 0x140238479012e 0x260a04bc0271132 0x206446e88f304fa)) (q (w 0x13d428c809d1dde 0x137400c8dc51232 0x11e402380970cfa 0x9c44c8485100a) (w 0x6600289f7000a 0x682023c00513ed 0x1d6417087c310fa 0x293c25e84ad1606))) (q (q (w 0x1adc13e822f00ce 0x167c71f40978566 0x129c07b803501c7 0x3bbc2a3827d0fee) (w 0x82433d859b045a 0x1a3c2428479100a 0x161c4b38bf0806b 0x5f40bb81810d4a)) (q (w 0x1a3c759836b0766 0x151c2fc8029004e 0x3fe33d859b08f2 0x1b6c0af8b4310f9) (w 0x159401285d3035a 0x3fc0a98db106d6 0x824347827d006a 0x151c4028027090a)))) (q (q (q (w 0x3bbc35b8479199a 0x9633d859b045a 0x397c13b8b1512bd 0x222c5278a4515fe) (w 0x141c5818abb14be 0x20643d487b10a1e 0x261c46e8b8d0586 0x152c402822f00ce)) (q (w 0x8b477786b7090a 0xa44c2867b0b36 0x11e42fc89951322 0xd426e80e2806b) (w 0x3dc1298025116e 0x151c2cd804708f2 0x226400280190cf6 0x864242822f0066))) (q (q (w 0x60008027100a 0x60008efd1736 0x3462002cb9b1311 0x397a00cc6db1566) (w 0x96160860d15c6 0x201413e82511321 0xd635c8bf68067 0x11e556873904a5)) (q (w 0x864242822f0d1e 0x23aa071c59b100a 0x9444c640f781ae 0x2f9454540ff84fa) (w 0x13746dc4101814a 0x277463588c908fe 0x5c4438809d014a 0x1a3c0198a290032)))))) (q (q (q (q (q (w 0x121400080270412 0x4962e485c3100a 0x166c09282f913fd 0x283449b867b0a8e) (w 0x47c5ff88d6824b 0x50c31b8b4c8283 0x33c13e87c11a4a 0x3dc242415d8d6e)) (q (w 0x3fc52740f78002 0x27640568bc70f46 0x3dc777871f155a 0x1a3c49989fb0b52) (w 0x1214067822f00ce 0x5040008125100a 0x283c01880a281ef 0xa0c13b82bf02be))) (q (q (w 0x5c4519814b046e 0x261c0568bc71d1a 0x15bc777871f155a 0x82411780670d1e) (w 0x406784510052 0x28e4928805090a 0xa0c13b82c11c61 0x2f1c0b88a330fda)) (q (w 0x19c2b780ad0832 0x1adc0678209045e 0x262c24980a281ff 0x166c2a38001090a) (w 0x24b407189308147 0x201434780ff04a2 0x166c2a38001090a 0x13841d98dbc81c7)))) (q (q (q (w 0x11fc75980bf0fe6 0x3334498800b0006 0x1c84128878f0c4a 0x8640718eef0352) (w 0x9c24288050412 0x400684510052 0x38e2cd85470cf6 0x1a3c38f8aad11c9)) (q (w 0x5c477788e90b36 0x28c13e811d02ba 0x3dc2a3859b01c6 0x121434781250282) (w 0x28e0008633100a 0x346400c80350f35 0xd611780671c2a 0x12f4256828317ed))) (q (q (w 0x5344a781710fea 0x8bc03380ad0832 0x3de1f9898681c7 0x1214347825101c6) (w 0x3fe05188050002 0x3fc019817113b9 0x440284850d1e 0x35c0ae88dc8067)) (q (w 0x11fc1288eb11dde 0x2ffc78180330cfa 0xce0008485100a 0x149c07180471259) (w 0x864242822f0d1e 0x24dc0518001100a 0x3ac55040e38066 0x24c41f6821f0a52))))) (q (q (q (q (w 0x2014019893701c6 0x165c2ea800108a2 0x2f1c41940338146 0x237c4968557015a) (w 0xd6c4988047126e 0x86411780670d1e 0x121400080cf0052 0x28c2cb85d5100a)) (q (w 0x3782023c0330a82 0xb045078aed065a 0x8dc71789490c5a 0xf1c3f188791c3a) (w 0x20c420f87b10eb2 0x197c41a882b1066 0x82411780670aae 0x1adc2cb85d5019e))) (q (q (w 0x3ae142801881c7 0x350c66588b7013a 0x5744c880e305f6 0x9447588eef0d6e) (w 0x2014242856f08fe 0x199405185d50002 0x11c01985410cea 0x38c12880f681c7)) (q (w 0xcc2a0867f008e 0x405185d50b2e 0x9440234033900a 0x11c5ff803313ee) (w 0xcc2d489528067 0x38e28a8de2808f 0x3fe76c85390246 0x129c26e857f1259)))) (q (q (q (w 0x235c08d889101fe 0x249435887390002 0x28c01985a9008e 0x11e01985a9129a) (w 0x2552051c0a501d5 0x16a40008485008e 0xcc2d48acd0066 0x396c0148d830067)) (q (w 0x226401980291256 0x16a449d4033804e 0x344a023c0330b42 0x14402788811702) (w 0xeec6a2404f819e 0x36ac0e4815f0c06 0xc41968889177a 0x84c4408aeb16fe))) (q (q (w 0x8bc033856f0f26 0xb0415d80cf08a2 0x1adc438839d10ca 0x27c0f1881b09f6) (w 0x69436d40eb8152 0x13c07341258506 0x13ec067856f01d6 0x1d843c182130eca)) (q (w 0x78c438879b024a 0xaec16082090d6e 0x307c22d404f90ca 0x1db44018b0f01ce) (w 0x10643f587e70fda 0x1cd455689dd015a 0x171c51089ff0b42 0x121406782090d1e))))))))) (q (q (q (q (q (q (q (q (w 0x3ae00088050066 0x536471815b1381 0x56c3d78d2511b9 0x8bc03380ad178e) (w 0x5ae07b80cf0412 0x1adc29380eb0c36 0x2ab41048029029a 0x2ac777868f0e6a)) (q (w 0x5c624288050002 0x5ac0b8815b03ad 0x1cd4556814d01d6 0xa4104868f0a4e) (w 0x1adc40284850002 0x13a075c0ab1dde 0x201410a854911de 0x121400084510052))) (q (q (w 0x3ac0558eef0066 0x27141f18984809f 0x1214075804f018a 0x2ac01980010052) (w 0x42428ed51dde 0x13e0238eef0066 0x3ae0198bff1275 0x35ec24f81091161)) (q (w 0x192c1e88847036e 0x306c171864f0e9e 0x31ec5e6871d04a6 0x3ac0258dbb0c2e) (w 0x1a3c293812b17fe 0x12144028219045e 0x342288029004e 0x3ae0238001009e)))) (q (q (q (w 0x8bc12881790609 0xa4228804b004e 0x11741928d290c2e 0xaa470e87af16fe) (w 0x352427a88051c6a 0x33c38e8dbb0cde 0x13c0238001090a 0x104c0db8c1c8213)) (q (w 0x1d3c325852f07a2 0x94c0ba8cbf0c9e 0xc9469481d30212 0x38743d78b7f08ba) (w 0x38d46a482a909ea 0x8f430b871d0cde 0x864117804b1b76 0x11440148027100a))) (q (q (w 0x13c0068485019e 0x2652013c0470002 0x1e8c527827d04a2 0x27840568bc71276) (w 0x2884501871f155a 0x1a3c02380eb004e 0x4067822f00ce 0x20140558033090a)) (q (w 0x2b447f4027809e 0x3abc129889317fe 0x26142d0871d04fa 0x13c01380c5139e) (w 0xa400080330156 0x121411788050432 0xaa444940018d1e 0x1a3455680f6804f))))) (q (q (q (q (w 0xa631980c50e3e 0x45c11b857300a9 0x23543cd8a5918d6 0x33c104827d149e) (w 0xce20c801f1cd2 0x24a420583910205 0x261445b80478906 0x39a420c86ab0066)) (q (w 0x18cc0628029003e 0x1a341278ebf0412 0x146468640298e3e 0x1c7c4c489850097) (w 0x239a027c633018a 0x1852055c5191956 0x270c23c822d185a 0x1e6c52c80ab17ea))) (q (q (w 0x1b3c027827d149e 0x93c75f80290412 0x9a424189c281d7 0x26b207bc6790f72) (w 0x1c3460a8a410552 0x198c3338391190e 0x30b457a83431a72 0x27044868519045a)) (q (w 0x3ac13e89d51952 0xa407b8899009e 0x93c75f8aad0412 0x3942014c71f0d1a) (w 0x2f5c1d783230006 0x102c1de8535196a 0x13c27a8ba4809f 0x12c4b680550aa6)))) (q (q (q (w 0x25c44be866304fa 0x24a43dc8ca3015a 0x25ac4b1890112ea 0x401489691746) (w 0x93c75f8aad0a4e 0x18cc062871f0d1a 0xcc72d40298492 0x2ab44e084791386)) (q (w 0x93c75f824912d2 0x349a025c71f0d1a 0x270c28c8af5077e 0x198c12889850066) (w 0x9244b4804b1d62 0x3afc55680011382 0xa438f868d049e 0x8cc1d08c288097))) (q (q (w 0x1aec3cd8a590156 0x6452781470292 0x9f42c885d5007a 0x26244f589f3015a) (w 0x8244f789ed13aa 0x9240338033007b 0xa412889291d5a 0x93c75f8001155a)) (q (w 0x1ee444c871f0d1a 0x2ab41f9804b0906 0x3812027c71f0d1a 0x120c38f8e73061a) (w 0x106435588b700ab 0x82401e804f130e 0x93c75f8aad0002 0x3ab4346892904a2)))))) (q (q (q (q (q (w 0x1c7c12480670052 0x12c24187b91132 0x25c4724896c807b 0x25ac4ba897912c6) (w 0x3ab4124803d12e6 0xa402582511252 0x1c7c3468001155a 0xa42df8d828053)) (q (w 0x2bd41df8a9e807b 0x396a025c5190cc6 0xa601485bf007a 0x44e480891cb5) (w 0x25a4490802913a6 0x2b0201ec9cf0492 0x25ac18a8ce10cea 0x1b742e984a70982))) (q (q (w 0x1e9c4418a5f1976 0x20a44bf89630d6e 0x3afc4b98979116a 0x433d824f0492) (w 0xa04620404f84a2 0x2ae124896312e2 0x2ac075c24912fd 0x3ac4ac89928157)) (q (w 0x944055887114fe 0x13d444c803d009e 0x2ae5d380010052 0x2564075ca811881) (w 0x2344121890b01ef 0x233445b88c7118a 0x402780ab116a 0xf412884f50052)))) (q (q (q (w 0x4a4463404f9132 0x3afc00080890157 0x21d466b8a468207 0x13044c38e65062a) (w 0x310436e898d094e 0x2564142888314be 0x3afc081898f116e 0x120c12885bf0002)) (q (w 0x93c081c8990d6e 0x13c44c803d09ea 0xf4778899a807b 0x265201ec2510052) (w 0xf6128803d19da 0x314027c0ef1329 0xf140a4830a8213 0xe946798c4f1292))) (q (q (w 0x19c2ea8c371a12 0x20ec4168605045e 0x2bfc4438857110a 0x25644418a5f0d6e) (w 0x267c5c688dc822f 0x266c4ac888b0f62 0x944000898f0052 0x53608484f51132)) (q (w 0x248208bc591022d 0x3ac56b414d829a 0x393c21a822281d7 0x2a4a0adcb0314be) (w 0x12f42c08609078a 0x17543708275114e 0x218c43e416b8b22 0x20e4429823302d6))))) (q (q (q (q (w 0x8bc033815b0f52 0x164451685d50412 0x450f8cd3028e 0xf6c627415b84fa) (w 0x21dc3ac882f0446 0x1034042416b90fa 0x79c0c488ab0086 0x1822021c05b03c2)) (q (w 0x5c631d863f0736 0x214c3ac8d2d1679 0x1ae4021817110ba 0x5ac65d86e104ea) (w 0x279c33e84dd1dae 0x334c0a2814702b6 0x17540758a1f0b22 0x16fc11780670002))) (q (q (w 0x10e13e82090906 0x276a075c0291cf5 0x282c04e80ad020e 0x3ac04482b3085e) (w 0x534490827d0086 0x226427a80290002 0xf64cf8109007a 0x27244cf80891241)) (q (w 0xa401e89d30002 0xf472d81091132 0x1ec45c688e2807b 0x261415986ff1116) (w 0x93c12889691d7e 0x273c4e986050492 0x13d401480011392 0x1bfc6b5888a8087)))) (q (q (q (w 0x27b44b682b30c0a 0x13d44c489f313f2 0x338461a8868820f 0x30fc692410989b6) (w 0x276c4f3814d8566 0x4244f0898712d6 0x19b43488107003e 0x93c3598ebf0cd2)) (q (w 0x16fc12884830492 0xf433c872b0086 0xf627a80290002 0x2ea2021c4db1b8d) (w 0x1acc335804312c2 0x16ec00086791556 0x2f9a021c7350906 0xf74649886f030a))) (q (q (w 0x41e205838507ae 0xdcc64883af15b1 0x9a44b0853f14ba 0x120c083840b0002) (w 0x56e01e85bb0e6a 0x2f5c1ca8c6512c1 0x102c29f8a5d075e 0x180467f4107820e)) (q (w 0x2c840b5c1d1031e 0x5ce2058c9304d6 0x1cd40ad867b020d 0xf424185bb0002) (w 0x2c8c0c289ae820f 0x18c20adc40b0c9e 0x16c42c815b02d6 0x19b466483d7159e))))))) (q (q (q (q (q (q (w 0x19f44788bb30bda 0x42418043020e 0xf439a85bb0052 0x136c09e86a08087) (w 0x1ec44458ad71132 0x93c0678ebf187a 0x2ecc12489c312d2 0x1cd42dd84f5155a)) (q (w 0x10c4c2802913a6 0x41e01e8633018a 0x2aac3e2881911c5 0x25a475f80331386) (w 0x16ec27a8249049e 0x3144c2802913a6 0x41c4e0803d0c66 0x2cb444c413d8086))) (q (q (w 0x11e44e1801f0832 0x261408389c1027a 0x18cc062804313a6 0x2cb201ec029007a) (w 0x396c4e989c10832 0x270c4e0801f1132 0x10e014847908fe 0x25a475f80331309)) (q (w 0x41e124824f04a2 0x67c515413d9382 0x3894684863b0fae 0x29fc4178857195e) (w 0x21c443b88791966 0xb642a1862d1512 0x1adc2c885d50c0a 0x32bc3ea878882b7)))) (q (q (q (w 0x56c25e82a70786 0xb645d586050b22 0x1cac4c289cf1132 0x267429387390e6a) (w 0x44e485431396 0x5ae097889a82b7 0xf409488bd1bce 0xa44e9815b1386)) (q (w 0x270409e8e5b0086 0x1cac0448898827b 0x1a4461686b3139e 0x41c75f89851386) (w 0x9244b4824f04a2 0x4f44e3867b0b6a 0x274c00089c91382 0x224a083c0430052))) (q (q (w 0x270c26e866d188a 0x1cd455488bd0d66 0x9f44e781290b76 0x10c00089c90112) (w 0x93c75f81070cfa 0x25a412889850566 0x4f601489d30492 0x2f7c29a82bd02d5)) (q (w 0x4f444c872b09b6 0x10c01e8251130a 0x16445514043820e 0x133425441078a86) (w 0x56e3958bde827b 0x5ae66a84cd18c9 0x18e20bac4dd0525 0x2eac2c88c4f1b82))))) (q (q (q (q (w 0x21dc41788ed0c0a 0x214c35b85d5177e 0x3bc0bbc27d023a 0x5e600085bf0906) (w 0x102c0b983af0a69 0x120c2df80010e6a 0x1b6c2aa8b1882f7 0x2aec52f82270446)) (q (w 0x1adc05681791606 0x474475417984fa 0x19ec0bd817902fb 0x2244b841799132) (w 0x303a0c2ca0b1422 0x260c4b941878112 0x9f40568001030e 0x346404b8b34830f))) (q (q (w 0x2b40c38a2112f2 0x11a204bc27d0d6e 0x105c3488a5911b2 0x346469e89f30f36) (w 0x25e42a182090066 0x2b424180011432 0x3ac04b827d0d6e 0x5da019c03d0086)) (q (w 0x25c0198bbf14be 0x10c24185bf0002 0xce13e80eb0d6e 0x19ac253814517c1) (w 0x5ec4948535044e 0xcc39a840b1dd2 0x1adc13e81790492 0x16fc01e80291132)))) (q (q (q (w 0x2b407580430906 0x3b7427185388067 0x1cac35986910252 0x16fc01e80330cf2) (w 0x3272019c0430906 0x25e33c872b1c32 0x5de05185d51319 0xb0c3d8888b1c49)) (q (w 0x61e46e8179971a 0x2654124818f92c6 0x16fc24180971132 0x2fd41288001131e) (w 0x3ac021803d0066 0x34c47240339242 0x261c4f0824912d6 0x3afc00089db04a2))) (q (q (w 0x1aca04bcbf5049e 0x2782069c6790e56 0x24a44b5817b0112 0x276c12889870492) (w 0x120c06988990002 0x2240ea417b8b7e 0x22640bd873513c2 0x1a441278ebf01a6)) (q (w 0x261c4ed809713aa 0xf401480010066 0x10c24182510b7e 0x340b5402981d6) (w 0x19f42118ec1159e 0x2c9469280908067 0xd5443e87b1023a 0x378c1fa84dd0066)))))) (q (q (q (q (q (w 0x24675f84d9099a 0x224c2ee85db1a65 0xa1405280a30a06 0x258c4ca88b70206) (w 0x3afc04889911312 0xf4019824900ce 0x94407586b70d9e 0x378c1dd84dd0086)) (q (w 0x93c01484d9099a 0x26540bb88b68123 0x4bc44a409792c6 0x5ae094888c8207) (w 0x109c75f8ce1012e 0x18c02d87b3016a 0x2c5a0bbc6b700c2 0x3994670837d084e))) (q (q (w 0x4a445a417b862a 0x120c2e8816a832b 0x5ac04b892082d7 0x120c124817702f6) (w 0x94400686b70b7e 0x292c17d813c812f 0x164474883e119ae 0x263430285d50a86)) (q (w 0x120c000898f132a 0x297c67a88ca82d7 0x1ea404f8df91606 0x33c69288930286) (w 0x9f435b8a2113e6 0x27b20bbc2090566 0x5760bb808902ba 0x20dc54384a319a5)))) (q (q (q (w 0x6140ae897912e6 0x93c75f816b04fa 0x1ecc018805b02f6 0x24404b8e2b0526) (w 0x3ac1288001001a 0x120c33e824900ce 0x10c2df80290066 0xf40218bf5007a)) (q (w 0x269c4ad8de28067 0x226439584db02b6 0x120c01e80290066 0x35fc73c40298086) (w 0x291c63b40339bc6 0x23b201ec4010626 0xbec62740918002 0x220c1f0882d06fa))) (q (q (w 0x1adc2c8895919e6 0x51c5b540978baa 0x2c2a075c1e50bb2 0x56e38f8e73061a) (w 0x2cba0aec2ab055d 0x138476c416b8d22 0xffc2898df482ef 0x31f423b853f0a72)) (q (w 0x24d40bc8ebe82f7 0x91c12680c5198e 0x250449e81858002 0xffc29e88d70a32) (w 0x31f40bd89ab127e 0x65e172892b08ee 0x24f20cfc6971d91 0x220c11d8ebf049a))))) (q (q (q (q (w 0x24ec0cf89411c4a 0x1634458840b126a 0x37d42688a5d0a26 0x26ac496893f032e) (w 0x11dc63e817b1616 0x5ee49582e50552 0x65e445884114d9 0x14f408d84111121)) (q (w 0x235c08f893108f2 0x69628c8acc8343 0x37d417d84e70889 0x1d341c183bb0652) (w 0x1b1c3f3820d083e 0x22c471686710d6a 0x82470e8a8b0552 0x24dc493824d1d7e))) (q (q (w 0x449a83350cfa 0x20f42ef8b730d62 0x1ec43ac882d0fc2 0x180c4058803100e) (w 0xcac49f8cef08ba 0x163c0d2892f0176 0x150c31980c50b72 0x449a85ad1266)) (q (w 0xbc205dc91709ea 0x237c18187a30e96 0x30344838bc702c2 0x39a405682770506) (w 0x24b463180f50832 0x8241a88937124e 0x3d6497832b019e 0x77c7168077176d)))) (q (q (q (w 0xa5c14583670c3e 0x8dc154815f1d86 0x1a3439b82091c3a 0x22446818207019e) (w 0x12dc40587b10262 0x449a832b11fa 0x24c44978633018a 0x300a03bc93103e6)) (q (w 0x309c49f81011b96 0x2ab423f85ad0176 0x24d410c820901ea 0x1a341a887370002) (w 0x24bc0678633018a 0x7320afcd0300ee 0x3d4556847f0176 0x57c458824d1d7e))) (q (q (w 0x449a80cf00ee 0x314497868d0e6e 0x68203bc9170c66 0x1de39b8077034a) (w 0x174c36b86ef127d 0x10fc6288271094e 0x164c55d882d0336 0x8a461340bb815a)) (q (w 0xd4439b847f09b6 0x57e1268633018a 0x2ec3d48b8d11ad 0x2ee61689330602) (w 0x24d40af892d18c6 0x18cc06287370002 0x248c56680771282 0x57e1268ebf048e)))))))) (q (q (q (q (w 0x24d421880bb01e9 0x18cc06287370002 0x248c56680771282 0x2ee1268ebf048e) (w 0x2ee45d88ec71be9 0x2a2c3ad88b1125e 0x1ea43d78b0316fe 0x24b423f88d7171a)) (q (w 0x8240af893f0176 0x91c12689231d7e 0x31439b8001126a 0x2b3403b89410c66) (w 0x2ee57e844480ef 0x37d20afce511c35 0x68623f87391726 0x6161a8818511ad))) (q (q (w 0x69634884231861 0x250426d8185127d 0x1ce41fa815b0a7e 0xe24557415b88fe) (w 0x1a3428a8ec8830b 0x37c44a041a98002 0x313c4158a7f0352 0x24cc0c2893f0baa)) (q (w 0x68409e8e6505f6 0x449a815b1616 0x235c39c80771276 0x91c491847f0cfa) (w 0x6ac0bc893e827b 0x1a4412685c11d7e 0x250406b892f1d6a 0x24ec000893511fa)))) (q (q (w 0x10c446b873900ee 0x4f609e82471246 0x22c426e80ff00d1 0x1ce423f813d022a) (w 0xf3c702413d91ae 0x454458853d1a3a 0x3afc07a84790a32 0x24d4123824d1246)) (q (w 0x4f446b87390002 0x1544a840f59256 0x3d449489330baa 0x1dc49d87390d1a) (w 0x4f4496892f0832 0x2b7 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(2,136903559659584),(4,119860593524869),(6,163),(7,119860593524871),(9,119860593524883),(10,1139537711398051893),(12,37783433354932895636430868),(13,51177813418727112107920468847133605894),(14,3431418694817707868166),(15,16979255381),(18,314473646385435442612294574127),(19,7047048082313670205460),(20,136904298537032),(22,2787925302296982284059550938786404027631575174),(23,1139537164662710374),(25,574472188349523076264823423111),(26,1393943594504892062658823270782897189607014420),(30,72846340952474684690604201),(33,1121520015696535624),(35,2854842515301911915704809512745603230082506816),(37,5192928282312841019318130657910984),(39,16107700336),(41,136352864796681),(42,1148554809278275741),(47,65289853509024612403519621),(51,1491011),(52,11275468831),(59,136905372475560),(64,9298276022417515315250),(68,38388006967746290789048373),(69,130869245464505973024653331),(71,9445746397715535364253),(72,16710942750),(75,38551993375929953031647752060763152478),(76,100067639189659),(77,9408960997607970775197),(80,1824004582758588422),(81,4612235516959246426141),(83,38387195225417763256680495),(85,126454307012673),(87,68725181423645),(90,990910679572979859),(93,604183958291987807583545737422),(98,136902150586440),(102,15237506058024617959431),(104,119998505593084561550729220),(105,9335174032859749687512),(106,108203030288100962368938063),(107,69824827285535),(108,12617996332615961337863),(109,68010010372119423368839315),(110,118209782145156),(113,1148541615004565708),(117,34156213151735781605679149),(118,389329884951174371177438964367626783047694),(119,16107044929),(120,9224371956933029240979),(122,9408960997607568056488),(123,38388006967746293205286972),(124,7379269648765816537155),(125,75263823593770421912248452),(127,9445881507354093748369),(128,4611924736697375571976),(129,100065222336566),(130,8117549263472565567628),(131,309519165776233375327597371445),(132,42540427933790804778676298471060422857),(137,9408852905719624179910),(139,21104030014092485154350854717103857717),(140,10470162529),(144,136904633532470),(145,1153045214430691535),(146,114859316620756203868667949),(155,6247229771624791176886891294375942),(156,139104865493181),(157,218259904036963),(158,1121520016569147560),(159,1540282755446136851),(160,2039905),(161,38388006954214600514904086),(165,71116253667620108876413680918311714836),(166,314470925933343368480821796917),(170,4612100396326377136148),(171,8560320698774204096645),(172,810742502202318980),(173,631424683969813660468381720629),(174,14352044306644888641580),(175,23386869882630504693017320501066880342888627093637),(178,32038674285319895036256262),(179,11953940565911115702276),(181,9187491979034535583942),(184,500914421643819640010615308132436888911916),(185,2854841154172281938008480652315249655596810441),(186,9003024536647970824339),(187,9445746394416463192209),(188,38388006967746290117943327),(189,8302003213204874133576),(190,15301640257),(194,77380587606847829990670555),(195,475407363092553771851985641525),(198,1806001728584532012),(199,475423985896414497993679962165),(201,1950163647850799157),(202,100066027642934),(203,130568674500338612504674366),(204,10940022939),(205,15385039467770274086965),(206,102266259734690),(207,77380661375804228358594775),(209,1117024664284897353),(210,9187491976835310936265),(211,13245334264205454065726),(212,9445881520549575532763),(215,851279296895164548),(218,16710631478),(222,8620910540316525224013882622099503),(225,5172559208745083154613084496306308),(226,14093884496541143916583),(227,1013427027905683604),(230,9445746397715736731805),(231,563000536660975669),(236,113262516625542),(238,16040190086),(246,16644579380),(250,14094316844858177601598),(252,5192918373956085552022920585994445),(254,841831266642862133021270769670),(255,9445854497302610878665),(261,1387141674538803220),(265,1783483730447679532),(269,3800421137435417001991),(270,126035018141776923609833493),(277,16710983734),(280,1022571721747150195295640870967),(281,11437445232199360462895),(284,1396146124343336982),(288,262474119147017105703138943029),(290,1581239),(293,12953395252),(298,42540427871885943911077454725553561653),(301,9335047910077265846336),(303,126035017979635242799349786),(308,9187577559523157352663),(309,633901471333153050184327495884),(310,9445881510652964102334),(311,11363757346092111814709),(313,1387155418836852789),(319,1117016417478811854),(323,15385147558008749203476),(324,16711942240),(325,869298643609600157),(326,1139516821281816738),(327,1139514621721690274),(328,9445872500154570506397),(329,9003002018649833971859),(330,16644833309),(332,9445872497405053116589),(334,32039670540121858879045636),(336,563003285440045109),(338,42540468488705282472830974429813440668),(344,12138466567739165966416),(347,3837386685926659776550),(354,93098061459272188503171076),(355,118479379190005248588890142),(356,1148524020670759074),(357,9445881507354026451127),(359,5172633491494854327308035040927906),(360,14020088513048594579485),(362,139650796011693),(365,311994441502579288907440308268),(367,1112516666678870180),(372,124804368744580),(374,59157582676319694354885823030704128004),(375,77380587588825184137191572),(377,887298196832829572),(378,896305396087570564),(379,950348591616016516),(383,56826646987983072070371293606833209348),(398,8449599695888791535749),(401,1026937276964839556),(404,886464203882927368394676707396),(409,257522056684557133011377881093),(410,468430991934283783),(412,15435874369),(421,963883583378350214),(422,1035941177416278150),(423,1035945575865442438),(425,115154243088435036375621705),(427,9445746397716005118097),(430,7674768869354344947848),(436,1769950940997263366),(443,69218862422775455957721223),(447,12839492374438441811996),(449,15053020595190753755202),(451,923326993851793540),(453,99136086640987943144570948),(454,932334193106534532),(457,986377388634980484),(458,119860593524899),(460,31435650370187261385031688),(463,1711436586065436741),(466,314473646274736963223181254703),(480,13577312604388730724400),(483,15237582624165011775561),(484,38388006967745193089605705),(485,7933005284632488460420),(486,4685981958111276752969),(487,9445881502405955821775),(490,932341889620869256),(495,1787969188669833225),(499,123314603042287727034376258),(501,633901773380059439514267467926),(503,12101532540045925842961),(505,14227767361),(528,188022797295635),(532,9076811514592278274183),(535,2576175538828136249009048058765332),(539,76473450452711899523522708),(544,1139529467276009619),(547,990910679573102740),(549,73752555643291295095881863),(551,4706086069875033720009534223843460),(553,21103725755664602682581972468791435286),(555,16644579382),(559,38388006967746293205024828),(560,1139547060267884750),(563,999917878962077846),(566,1013428127551529110),(567,1148538315932745878),(585,864760953282494519),(588,9076798002144061571207),(590,4990076945549871644891738849583251),(601,9408979015304142626978),(613,15638257893),(626,139103053717710),(629,9445872513899338244253),(630,5192923329947888899567644306800796),(633,9445746397715736682697),(656,1139531116745236676),(664,77380661380308926490812592),(674,9335137996365948010660),(676,4686035998005652791327),(678,77078356151935922735431837),(679,136902083084342),(680,123155772080193),(685,13134550211474074664996),(691,1062977070777794724),(694,1823994134176776196),(696,1878101112252096594),(704,2535563671855448907461402672087084),(705,9371959420870940672028),(710,1040455223679312073),(716,604187585475324561788092661965),(729,77077323008161509486805126),(741,1720444884026400827),(742,563000536660934709),(743,8458398706495535807934371929292853),(744,8302034753247350694033),(747,107598567378292548068548676),(753,2271899778577775274351287710793772),(754,307042983687519092713074475045),(759,9445872508950931841197),(762,10469777436),(765,1135039063399366860),(766,1080994217999302828),(772,279808000370424893023302664236),(777,13503521126143398363182),(780,188022595969055),(782,1148557009375387855),(784,77380144830928721678827695),(788,1148541613930717359),(790,14020097521898996146268),(792,1144045712428351662),(794,4685864846376405737503),(798,1148557008301646014),(801,77078356066365881487433876),(811,940927521757171778295085572116),(827,1540282755446259743),(834,9187469457737461080260),(844,77380587539282836839481501),(849,2031645),(851,77380587498748243787415740),(852,14020390286112150470763),(853,4612068869479248314397),(862,1711436584253612092),(863,2031772),(869,71335183677961896652873934),(870,4686035991410395021341),(879,37783433354946639397535773),(882,9076811516241478590662),(887,1153060608667254972),(889,762639980793634386975482355762),(900,9187577559522687508681),(903,1153061708313116862),(904,1301598570319036460),(905,11363757335096324431892),(907,1148557009375371469),(919,76473450434700799750308045),(928,8560320698775009263749),(929,633902378470199077181333184674),(930,126033542186047456325828627),(933,1751958533056086060),(934,1842008532686258180),(935,9445818464106941358256),(937,31133234447846165530722324),(938,37783433354950489835978772),(939,13245334262553636167702),(940,3547445),(941,12618144960200697258015),(942,38386604799000266578239517),(944,1769972931565568044),(949,3514649),(950,3547417),(951,3219739),(955,3514655),(957,3318049),(959,3252517),(968,1819512527466643500),(969,1842030525603495980),(970,76171182140351090248622228),(974,4612122915425703354421),(975,124825649627337670324174870),(978,99136086640974748803276808),(979,14093884496544566927454),(981,3137847),(984,3547447),(985,9798992004),(986,138554573168781),(988,1148557009912398040),(989,77380587593332631518183569),(990,3456787025699210412184038061023333265229201430),(991,76473561187221734990135458),(992,38385793119740276307787798),(995,257522056684557133011378012180),(996,11990861078954968186946),(998,15237402456538739040278),(1007,3023177),(1008,3481929),(1010,3318109),(1011,1878068121400131634),(1012,1148550411634614491),(1022,4612077878327770497053),(1024,9445818456959310561485),(1026,2039860),(1028,38386604776479519527919636),(1036,4686035996356385349663),(1039,1035947774888738918),(1042,1842008535035191302),(1043,8855473093258928529472),(1046,3416421),(1047,3449189),(1048,3481957),(1051,38388006967746293205008422),(1054,3481959),(1057,77077913330993465621053602),(1058,105565935550637),(1059,124809201172684),(1060,9002997515050206601364),(1062,67132261031769992436841700808414363654),(1063,5172640920948294292569191284785314),(1066,1022612829947960112727198457911),(1067,3481969),(1068,8892362091552025682056),(1071,136354073264332),(1072,8892362086054467592393),(1075,5192923325414011220623765154676916),(1076,633901773896676373164203933900),(1077,9335174029560744943764),(1078,940937797626638517488289628182),(1079,72846082639502610793832584),(1081,1396149973036736543),(1085,37783101282028116576313397),(1087,136903425425472),(1097,3210012724991399206932),(1100,16913473660),(1103,131954348261448),(1106,77380661308245835498840271),(1111,75566055071188231870718099),(1113,15975889226929923350581),(1116,4990042282019735149658621567631494),(1117,122407650373614628820762655),(1125,4686035996358532931639),(1130,3210116313280722427957),(1132,11437661439067005837365),(1136,73752777022235678772707524),(1144,9445854497302006898889),(1149,954875284611965093),(1153,9335137996365679403184),(1155,31133049971391631775154196),(1156,9371972920119111884869),(1159,348491185633614272747359012979740235178194),(1162,26296424243129542303277076),(1163,136902151045174),(1164,1121517267924459668),(1166,70125667467950870096281735),(1167,9445872513898264404125),(1172,9445854497301805670601),(1180,16644177951),(1185,9002984002601855197205),(1186,14093884491596093415511),(1187,1031445275377049801),(1188,1711436585125765173),(1191,37783101282031965672456265),(1195,8892344075504718577857),(1196,14093884498193834369118),(1198,139104865665236),(1202,9076798003793396162710),(1211,13577312605488242360365),(1232,810733704968315012),(1233,15384967400829514850324),(1234,70126147096801536703266948),(1235,9445746397715535339721),(1241,633900261816965561004399952017),(1244,136349240836228),(1246,1116998822943662096),(1247,2031681),(1254,1139534415213011077),(1263,314473646385412919117069566022),(1272,111225344855152481960271920),(1275,15033958496),(1280,6653432566578965862614287772098630),(1291,4949474987839121394242693149343949),(1297,9408911458013143376062),(1301,14905541226988472623148),(1303,124826276857169123924820030),(1305,2150183032292206961375767593132052),(1309,1153027619290603581),(1310,2031840),(1313,1540282755446382614),(1316,9408852908468805959873),(1317,279807698323500494243930701892),(1319,1387155418501275701),(1320,9408812373322977894598),(1321,3383639),(1322,2810185),(1324,3383607),(1325,1265545583842967574),(1326,1153045214363582672),(1327,3416445),(1328,14093884496544566927422),(1329,1153061708313116883),(1330,170428463505427),(1332,32039153918684608174850087),(1333,9003056068993060839629),(1335,139102582906910),(1337,1396149973036736534),(1338,11437373172956055117855),(1339,981900731069595794),(1341,9408839395470833500310),(1342,8449599696438547423365),(1343,3383679),(1345,16644276255),(1346,7969952822025367494789),(1347,38388006967746293205008432),(1349,1387177408264028189),(1350,1157564209166024768),(1351,1157562001754161216),(1352,1153060609405583580),(1354,9076811516241478590614),(1356,77078356151939224357576866),(1357,31133566511758590756855830),(1358,1860053722890649650),(1362,9408979025203170083004),(1363,1148557007965921461),(1364,9187577559522687508649),(1365,9335174030110970544343),(1366,9445854497302006997205),(1370,42540427931314924404971145740016066760),(1371,70126147164368727669645445),(1372,38386604889075008240279605),(1373,3416405),(1375,77380661402831324217827543),(1377,8117414164280441520273),(1379,3449173),(1381,12618036865012607639574),(1382,1835176),(1383,9003024534998502449353),(1384,1720444885033402430),(1385,9445881522748867313852),(1386,14093884496543291547703),(1387,14093884498192558989367),(1389,8560320698775009566884),(1390,869296994543542434),(1391,633900261816965561004399951903),(1394,3023207),(1395,9445872508951536042172),(1396,16980549846),(1397,1787965337157812228),(1398,262470492037476332793191841836),(1399,76472860093842898354847876),(1400,1013428127954018461),(1401,1080994217999245484),(1402,1103503968993730758),(1403,11363649242107861958661),(1404,9445881522747390746814),(1405,14093884491596093440062),(1406,1031444175731146949),(1407,14020088513050473570349),(1409,3416373),(1410,1139543210634780829),(1411,2793781),(1412,2924885),(1413,1013431426489106600),(1414,7969952819276588228755),(1415,3514709),(1416,9076811514592278274198),(1417,3383655),(1421,1148557008301629628),(1422,574473699433001609407595872390),(1423,8523409190731657134287),(1427,40878142403238244656329596767354413109),(1429,12215050373),(1431,9076811514592278274246),(1432,4612235510911798231069),(1434,1391681012522254396),(1435,136902620020790),(1436,77380144799410672321093833),(1437,7969952819276588228756),(1439,3121463),(1442,74961592143371466979074180),(1443,12885696576),(1444,9408965501208202059959),(1447,102770058275970783923052564),(1448,3468402264857574031380),(1449,4685864854622742945823),(1450,9445881522749001547998),(1451,8560262142083443753095),(1452,1724948484660625468),(1454,623995533130310267332200112324),(1455,1387141674270367780),(1456,77380144848956864352297136),(1458,1085487370991116421),(1459,1481734860644581396),(1462,77380587570812985120686244),(1463,314473646274736963220564008998),(1464,1396149973036736550),(1466,13825794191),(1467,1724948479962685471),(1468,257517825333530544712203034632),(1469,1032479775865302696978226421780),(1470,3121495),(1471,3514711),(1474,9076843046387410083975),(1475,11437553318590417379366),(1476,1711437685778513980),(1477,77380587539285585618550941),(1478,1396185707164639263),(1479,1139540463197888669),(1480,13208422760010325221414),(1481,9445746394417000456393),(1482,594280739471172763566899650624),(1483,8412616123095850721344),(1484,136901411995702),(1485,136903560536150),(1486,9445872500154570481865),(1488,9445854497302007029976),(1493,38388006967746293205090369),(1494,9187541525778134745284),(1495,628946386297930151885490462885),(1496,9445818456959042117839),(1497,1153058409375523029),(1498,1878069771338743868),(1501,28412966863738020437475350),(1502,3468379737511575330854),(1503,14020088513050473963580),(1506,11437553318590417354774),(1507,1062184593451192378466970550292),(1508,1139534415615606868),(1509,77078356133924276428005582),(1511,1040457422299799716),(1512,12101573076290862874641),(1514,9445872500154570481852),(1516,73753035317191154129543332),(1517,2031713),(1518,98966516178965),(1521,114860497212360430753120276),(1524,1148557008301678808),(1525,8302021240249378193558),(1526,1148541614467752086),(1527,111225344837124888371527727),(1529,1144030859423809591),(1533,17046683713),(1536,1080994217999442092),(1538,12886081600),(1539,9408979023553701355727),(1541,138555176222784),(1542,26297162157928486757777430),(1543,12214345782),(1544,631425893781221133864861925538),(1547,8892344050210917417096),(1548,9445872510601272983675),(1552,1153045214430691423),(1553,1573008),(1554,12654934852911363571719),(1555,626466576952128180762137075892),(1556,767600205018338591858888204310),(1557,9261364533069014925476),(1558,1121528813736173783),(1559,14093884489946423025695),(1560,9076811512392852299977),(1561,9408812373322977894601),(1562,9335025395928628043977),(1563,13208440776058035019846),(1565,6494033123002691993736),(1568,14020097521898996146236),(1571,1711436584052031547),(1573,9335137992517186986129),(1574,77077913376038258994585776),(1576,107598382910852910686052425),(1578,1148557009174143191),(1579,1040449725718405270),(1581,972895727079120967),(1582,1035944469373296661),(1583,1139547059999383758),(1584,1720444884026351671),(1585,139102583947432),(1586,8043748802220925706402),(1588,7969961829224622252167),(1589,227056332455986),(1590,75566940564456010818404530),(1591,309519165997544756919495245870),(1593,1117025213370474697),(1595,1085493418036633764),(1598,1153045214095073481),(1599,1121518367436087446),(1600,9408961006405808742613),(1601,5172623584951930333818784113606856),(1602,65289669010057028514799751),(1607,15436906723),(1610,972894630655205523),(1611,1080995317645164735),(1612,136352931848208),(1614,1139528367697559616),(1615,8117490733720443977873),(1616,633902378470275654318923940002),(1617,9408961008055680303320),(1618,14093884496544365289527),(1623,7261909808262209505806627541467208),(1624,421967749342159459622661963987299036446724),(1627,1148538315999994054),(1630,1076486768202145926),(1632,12987016787982040137801),(1633,314474553079800153585719410768),(1634,9408884439714182652111),(1636,1035950524204638342),(1637,9187451443338951557268),(1639,8486484173537817460935),(1640,9445872513900143747292),(1641,37783101291044111051563044),(1642,9187478468785342161058),(1644,1540298698834763798),(1646,4990042280206309504225034221305990),(1647,13208377720165357969481),(1650,9076770979996407218326),(1651,12618036868861838041110),(1652,1148557007496159389),(1659,9408965514402811355326),(1660,73752924596188818204934345),(1662,633901772974213054940499288148),(1663,77380144848956865694474416),(1665,16711688244),(1666,1540353673946374166),(1667,12544240884268099248148),(1670,9445818456959444771017),(1672,1540278906820018231),(1675,9445746394417134690449),(1676,1387141674270367764),(1677,108203546837467422681391177),(1679,9003002018649834406021),(1680,9187469459386929922181),(1682,11437553330685716389941),(1683,633902378359595187678180262094),(1685,633902378359608698477062373582),(1687,8449581680390569533588),(1688,1139528917520589001),(1689,2576128490155799620174094440783916),(1691,9445881516150320775343),(1693,8117540287063193264261),(1696,9445818456959444811921),(1697,9187491975735597891741),(1701,72846340893922941463986312),(1702,1013430876867518665),(1704,8449581680389965119635),(1705,9445872500154771898583),(1707,1139547610023682263),(1708,15033172033),(1709,1139534415614607388),(1711,1153060606586691772),(1712,1130525566757953671),(1713,9445881510652964200638),(1714,626465669999504545310672756929),(1715,9445872495206566863053),(1716,42540427931311599711379739922002411689),(1718,257522057164172478927826354196),(1719,9076770979996205965462),(1720,1026935627428962436),(1721,15385134050509878386741),(1722,9408961008055680172233),(1723,557140121105158536195325837469),(1726,139653010145345),(1728,70125999545369695016329352),(1730,8449622214436684669076),(1732,1860038328989499447),(1733,8707894644217054830756),(1734,99136086636478846428848196),(1735,1153061706366836926),(1739,1540287703248609299),(1740,609133602681357510002217107588),(1741,15385147558008279416877),(1742,9150544413602230616196),(1743,1835073),(1744,15033958464),(1745,1031442526463664276),(1746,4686022490505305563183),(1750,1139528367697477686),(1755,41875631369449486008200264007363903684),(1759,131957302001805),(1761,37783470270965980770877486),(1763,9445818456959310536905),(1764,9187451443338950516757),(1766,633900262407274883261902012628),(1767,31133234447846165530992660),(1768,108202919607636519910301769),(1769,77380144799411771899814089),(1770,1472735356159115308),(1771,8892344070555641061533),(1772,2555846082366163931527589801771038),(1773,12618036865013211799574),(1774,12101532530700077006853),(1775,9408852909568586023105),(1776,12101532537847171063878),(1777,14631420108),(1778,2211045119104011747347490360803356),(1780,999917878961578119),(1781,1531274456545263635),(1783,1035942826683719814),(1785,2576128491667288936085707345477676),(1786,119860593524904),(1787,1022438075987951764),(1789,30830043577577798159613956),(1790,1747451633954234372),(1791,8892402627796626940069),(1792,1135030266232430748),(1794,123709890871453),(1795,999917878961954963),(1796,1277969),(1798,116558701961237),(1799,1067474069576982676),(1800,2150173130585465956269840052797468),(1801,9187564039927376838801),(1803,77379554481080116186423441),(1805,66498890031625530464845957),(1806,1396163717401862197),(1807,14020088505352482988085),(1808,633901773527669425848832401608),(1809,9335137994714801275044),(1810,14093884498193834369086),(1811,1153045214363574485),(1812,8301958167859664355464),(1813,8302007727800288780421),(1815,114859316620751259287593005),(1817,1013431426489106595),(1819,1860038328989442086),(1820,626472924366137529570195841224),(1822,1008905279020638229),(1824,8117540287063797563573),(1827,9408852906269715611783),(1829,1153061707239112815),(1830,8560320689428623818916),(1838,74357239914028594649202823),(1839,14093884496544566591535),(1840,5152356030023180206816579912515638),(1841,1540298698364862486),(1842,1031448024424554697),(1843,8892344074404938391697),(1844,2064508),(1846,1013429776953229513),(1847,136345952182359),(1848,136354475008087),(1850,136347965448279),(1851,75263934301249864528281684),(1854,1117016417478754461),(1855,1076479072627450006),(1856,1117016417277452433),(1857,995412629462950021),(1858,16644276289),(1859,77077913344508114606137545),(1860,12886179904),(1861,9445818456959042101453),(1863,1387177408263913501),(1865,75264524615086170844102863),(1866,5192925800084979504328948749828302),(1868,1873531533537984534),(1869,76473745582602680500723857),(1870,111225344864161882049978405),(1872,1139547611097391305),(1874,16644177985),(1875,2031808),(1876,1384500),(1877,98966516703367),(1878,77078208559972786263220425),(1880,9408961008055076266200),(1883,13134644792563942072388),(1884,1148554259522642124),(1886,77378373754329416970027165),(1887,1474612),(1888,1121518367436087494),(1890,4706086068968265568331064403099785),(1891,8892344072205713907905),(1892,77380661402831324217852123),(1894,1261048031529304071),(1895,8043748803320638677191),(1896,9445881510652762874046),(1897,117108525670534),(1901,1573032),(1902,1139528367697264668),(1903,136905304703030),(1905,136904230830134),(1906,9187455935386055524416),(1907,2039991),(1910,436896998315450421),(1912,139648446742593),(1914,1121517267924459716),(1917,14362001473),(1920,1032474032692810695355735900166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2540097 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x349a0d0c2a91229 0x199c3318c330a32 0x1b7c04d88b08357 0x33dc33886b51866) (w 0x8240ad851902f6 0x91c12689231d7e 0x120c49489330baa 0x1dc49d80f506a2)) (q (w 0x1a3409e892d0e72 0x3d628c88a48137 0x24fc63184791796 0x1ce403b80010136) (w 0x345c034409b827a 0x1ad40fa81f880d3 0x1a46fa84df0dda 0x2c0c4458a4f04e2))) (q (q (w 0x340c43987a90f62 0x248c23c8d570586 0x24fc33c824518c6 0x4f449688d70e72) (w 0x24d404d89410c0a 0x1a603b893b0002 0x449a8179122d 0x250446b80771276)) (q (w 0x93475f80690136 0x176c5004069959a 0x1e0416240778baa 0x5246b6409b8ada) (w 0x134c0c2413d8612 0x56e5bb8c2e8293 0x5ee2728afd1de9 0x2d520c2ccf910d1)))) (q (q (q (w 0x1a5c28f8a5107b2 0x6c6034893c835b 0x2fba0dbc20706b9 0x2a407341bb8472) (w 0x3a742ac405180a2 0x6c476d41c98bb2 0x74e5788ebe83a3 0x3a4a05cc0b91d7d)) (q (w 0x147464141d58a2e 0x198c61541d7871e 0x78e343859883bf 0x2f8a0f3c7310bdd) (w 0x24f20f9c7ff10fa 0x86405e41f58b6e 0x2fe10c80be817b 0x3afa103c68b1d7d))) (q (q (w 0x54475f420d8d12 0x85610c825682a3 0x2620acc21902b1 0xa3c75f40998432) (w 0x87e5428ebe842f 0x2692110caa71d7d 0x86471e42278432 0x8b610c8bdc8453)) (q (w 0xa920abc1571d7d 0x86400a42378432 0x8e610c8c26802b 0x268211dc21910cd) (w 0x2d475f423d8432 0x90e7208ebe816b 0x3afa0d7c219035d 0x8640404247992a))))) (q (q (q (q (w 0x92610c86a88103 0x112a126c2190ae1 0x864755424f8432 0x95e10c8ec484a7) (w 0x276a10cc219089d 0x32ba12ec9e30002 0x378a133c5430c0a 0x2cc213ac4d509ce)) (q (w 0x19e455a42798d6e 0xa3e53788e48503 0x2264435802918c5 0xa8e63e8bca853f) (w 0x438f8899053e 0x1184427429f86a2 0x1a5c23b86230682 0x8dc10b42a598aa))) (q (q (w 0xc8c2af874315a6 0xc6f4803306ea 0xe146a985190b66 0x15345e583d907ea) (w 0x1c6434b84770356 0x18f462a81db001a 0x257415282a28067 0x1c641778719001a)) (q (w 0x26e20d5c29f146e 0x224a02cc05900be 0x3a144cb405f814a 0x8de0978996842f) (w 0x11f426e85d11d49 0x85c4cb81c71d72 0xa1405281a0842f 0x198410389f50e1a)))) (q (q (q (w 0xd94224811312f6 0x14d436384250596 0x233c13f885f088e 0x71c75c847d039a) (w 0x1c9c47a84f30e4e 0x11f40d58eb9042e 0x11f42794113838e 0x71c0d48de30a36)) (q (w 0x39b2089c1130e3e 0xa476d41a187ea 0x16340cf41ab86a2 0x146429e8d0d0342) (w 0x108c34380ba833f 0x51c66940bb88e2 0x82413c42078506 0x9e669d8d9c842f))) (q (q (w 0xa7e21184731865 0xa8e5818a5f0cad 0x265a152c5191d0d 0xa9e21183110d0a) (w 0x682157c6631a3d 0xaee23b8e1b165e 0xc441538685137d 0x108c00880db054f)) (q (w 0x108c15340db848a 0x1cf429c42a7848a 0x14dc20582cf057b 0x198c28984a501e6) (w 0x38ac68f89cd0012 0x30c423b80071a42 0x36c12284230d3e 0x19f43844007854e)))))) (q (q (q (q (q (w 0x31a400387b28597 0x1e06d84770846 0xa9c003858d1bc5 0x1e211869f1862) (w 0x144c4898cd51435 0x2c7c50d40db8b1a 0xa9e2118477034a 0x36e15380db1bc5)) (q (w 0x36c18886851435 0xec3d942a78846 0xd0415d808d06ea 0x2b3c33082a718ae) (w 0x36c1ff8311038e 0x339206dc42308ee 0x37a153c343190a 0xa9c0e38007011a))) (q (q (w 0xc442118acf0cc2 0x25ea15dc47707fe 0x284c51b8a39022e 0x2a5427a8a31144a) (w 0x251c1a882bb17da 0x1a1469880db000e 0x108c56786610486 0x23d208bc4770622)) (q (w 0x1e6c52c82bb971a 0x9e446782091516 0x1c51b8a3912f6 0xa9412186851a62) (w 0x2b3c33082a7022e 0x11dc1ff83110846 0xb40094117838e 0x2f423684670022)))) (q (q (q (w 0x19843348d1f047a 0x4608b842308ee 0xd0c6f4886f04b1 0x1afa016c73b08ee) (w 0x96627a800d19aa 0x37c5888ecf08d5 0x9e623b8c311cba 0x6641ca85130949)) (q (w 0x19a406f82f308da 0x2fac007419984f2 0xa961a1847708da 0xb6003802d1ba5) (w 0x284c51c8097146d 0x14dc1a8889f06e2 0x98c57986f1057a 0x378a04bc0f30322))) (q (q (w 0xb404b84a51a9a 0x66415284630076 0x1a4434b8d1f088a 0x11dc13c86610cd2) (w 0x36c00389470846 0x2592016c259022e 0x11b400985130022 0x11dc00580b5011a)) (q (w 0x8da005c02d022e 0x22a40bc8a3715de 0x25ec5188a3911ea 0x118c2e880b31a76) (w 0x1a4434b8117054a 0x1c06d800b03a6 0x102c29b401188ee 0x11dc15284630022))))) (q (q (q (q (w 0x11dc69d87b3022e 0x2cc13c800b0166 0x45c00384230016 0xc5c48c89b8800f) (w 0x11243308e5d088e 0x11dc08b8423000e 0x259404a84a48017 0x30c400580130a26)) (q (w 0x1c22486610cc6 0x1e2118477022e 0x2a0a005c86f1279 0x4c0d288f509ba) (w 0x4600384d9099a 0x99c63081c91ba9 0x2c4c53f882f10ae 0xe94438887710f2))) (q (q (w 0x18142a185910c5a 0x164032402d8d6e 0xdd42db8de90042 0x284c18a8d2f1b6e) (w 0x28c451c8a37005a 0xd442288a2512f6 0x2bd414f83bb0846 0x16644f8994805b)) (q (w 0x19ac34f802d1435 0x69428b8b1f1862 0x346f181a118ca 0x136c253842308ee) (w 0x4400384d9099a 0x37c01d800a805b 0x11b401682cb0022 0x30c434f84770676)))) (q (q (q (w 0x16f4585400b8846 0x2417a82f306e6 0x102c005800f1c66 0x133426c8011005a) (w 0x39a2003c477000e 0x44cb400b803e 0xb614282d08023 0x64445489bd1875)) (q (w 0x2c0c55d8b4e8077 0x4340878234811b 0x17a42d78562812b 0x19e455240978626) (w 0xac0d98158816b 0x19b416f8bad1996 0x2d941be40db8cd6 0x20f45c840df8b5e))) (q (q (w 0x2e1c30287ad16de 0x5746fe40f38566 0x45e5cd89f4821b 0x1b2a0aec3a909e1) (w 0x64627888470bce 0x6662d7818115b5 0x7fc467812d1151 0x362a096c40f0c8e)) (q (w 0x2282096c12d0302 0x102c09688c3024e 0x1940cc866b081e 0x6442128d2f0042) (w 0xea4205840f07ee 0x16bc18a837906e6 0x34c42908190825b 0x66643085af062a))))))) (q (q (q (q (q (q (w 0x1cec2058cc90a79 0x8412b8d2e834b 0x5620d9c31500c2 0x4ac46741c982fe) (w 0x191c5d981d3940a 0x84015837d0ace 0x1c6d185af062a 0x25ec10b8a388043)) (q (w 0x29ec51b8a05119e 0xbd411e80fb1c0e 0x1c6d1800d0042 0xf40ac40218846) (w 0x31dc2d78d75175e 0x31dc1be802303a6 0x8424a84f102ba 0x1a1c00383410332))) (q (q (w 0x8609685af062a 0x193443e85d31c3d 0x564747817f0eb2 0xf640d28dff132e) (w 0xd3c1b681b31c02 0x129c2d78315163a 0x5144678021025a 0x9fc14a4023946e)) (q (w 0x233c0968023067a 0x37fc0e4864c8047 0x31cc01583d9163a 0x10dc2f38c5f002a) (w 0x16bc18a80230a42 0x8e01089f5025a 0x38040d28129132d 0x8c5e78e23069e)))) (q (q (q (w 0x840968315119e 0x1cd406d81fe8047 0x16bc18a83510052 0x179c39486488057) (w 0xdb41ec802b1c02 0x8c0008b1d069e 0x16bc18a812d0042 0x25c42c84f08043)) (q (w 0x10dc10c867500b6 0xc129824f1a5e 0x16bc18a86870042 0x109c55b80bc8043) (w 0x8422284470cea 0x862d783150d0e 0x25c02d8d4b001d 0x19d4212822705ee))) (q (q (w 0x342228a7d0526 0x842d783150d0e 0xbdc1fb83768047 0x342138a77044e) (w 0x2472015c5af062a 0x19201ec00f07ee 0xdcc56d840f0302 0x2cc17a82e906f2)) (q (w 0xf4006802b1a5e 0x8401184e709aa 0x37a015c3150b5e 0x8c26a802b0366) (w 0x862d783150042 0x29dc01e81570719 0x2cec69788490cea 0x16bc343800d0172))))) (q (q (q (q (w 0x8e18a8021048e 0xdcc121840b0321 0xbd41c3838d05ee 0x8412385af001a) (w 0x2d5a015c023062a 0x87a01ec03d0802 0xaa032c1570cea 0x840328315007a)) (q (w 0x464450402b8b5e 0x103c73280231c12 0x194015839316ae 0x16bc0108247001a) (w 0x7b44cb4021862a 0xae73789f48047 0x28f201ec0d711e9 0x86010847d0902))) (q (q (w 0x2d5a032c2c90e15 0x38ac0ba89b903ea 0x68423e83150d0e 0x25e35f8a051cca) (w 0x25a05cc0b31aa1 0x92c0d8409797b6 0x3ae4393853c81af 0x37e2738c9e81b7)) (q (w 0x14d207dc1ad02f5 0x1a3460841198342 0x55e1f28638825b 0x11e40b584290699) (w 0x7e466741598d22 0x57633884650a6a 0x566000838f02b1 0x4620b5c6d7087d)))) (q (q (q (w 0x11dc28c871917d2 0x137c3118de28233 0x1c08c8c550066 0x4667508a388067) (w 0xe5400780091b31 0x146430e872f0026 0x354c20581190d2e 0x1a2004c73308ee)) (q (w 0xd4451c800f8052 0x354c00480330027 0x26399822f08ee 0x68449684db1491) (w 0xd44014848317d2 0x109c0af82f68053 0x71c56782530cda 0x2fa4314885f1ace))) (q (q (w 0x33a41108a99051a 0x246c26d8b1b08fa 0x2ba4360873312ba 0xa400f8b9a8067) (w 0x2600480130066 0x4e39984771739 0x1ccc23b8d531ac9 0x4e399801318fa)) (q (w 0xd44009800f12b9 0x136c3998122801f 0xce007847d0053 0x1a623e8e650475) (w 0x1ccc0a481a11d29 0x371c23e868309b6 0x1bd4399803300d2 0x3c26d80130012)))))) (q (q (q (q (q (w 0x11fc35f400981ae 0xf451c400f8052 0x33a4019c9f50027 0xa423f8471001e) (w 0x274467389f4801f 0xf612881d08053 0xd5a007c00f12ba 0x46c46788a909c6)) (q (w 0xf439988f5022a 0x24aa007c00f0a2e 0x440f40438086 0x49c454406990be) (w 0x1c5c75c8d368233 0x4c48d87330592 0x9444ae891b0f7e 0x2f240f381d115d2))) (q (q (w 0x4e08b800f003e 0x2c14625851310bd 0x45408d88cf1152 0x2be2093c013001e) (w 0x52639985190592 0x742093c12711e9 0x4c09386791552 0x1a9c23f80328027)) (q (w 0x1ccc26d8b1b1abe 0x11fc11d8e20824f 0xe2409381390e66 0x49e004800f0026) (w 0x378c361891f0d7d 0xf4399800f024e 0x354c11d8238824f 0x24399812708e2)))) (q (q (q (w 0x77401d4127801e 0x3c405f800300ba 0x1ec08a88cf0c86 0xa640348415042a) (w 0x52429d856f0966 0x1b0428c8c551796 0x4c0068733045e 0x49c004800f08c2)) (q (w 0x38a42fe413991ea 0x1b0c6f141499b7e 0x52434085f30dda 0x39c173804d05aa) (w 0x1dac1008b8f0536 0x7443d788a9119e 0x28e45c6811b022a 0x23d405680c70272))) (q (q (w 0x1ccc117846113c6 0x4e60938013001e 0xc595834d07d5 0x14fc1d38b6d035e) (w 0x170426f8bd50be6 0x355c12886b31bc6 0x433c869108f2 0x24399822f0272)) (q (w 0x45a004c013001e 0xa3a009c009003e 0x49c14d8edd022a 0x2d44f141178012) (w 0x2f244ea811717e6 0x3c09380090026 0x35a4140400981ae 0x136c007c47f0e56))))) (q (q (q (q (w 0x4e1a88c9d132e 0x26fc26d8351001d 0xfca007c0090026 0x4c0078efb003e) (w 0xf32007c1d10012 0x4e067860508a6 0x1bb205ac2b914e9 0x2dc208bc6eb1802)) (q (w 0xb0452c8a7f038a 0x4e60a781d0824f 0x1b720a4c5b103a1 0x5b40e8414f9286) (w 0x8fc5318a7a82bf 0x5b638f84790a32 0x5b411f8e7f192d 0x31420b6c00108f2))) (q (q (w 0x12d412e41758b26 0x5ee2b78001146e 0x5fe4f3801f13f1 0x1ca42b2866f0dd5) (w 0x25b20c0c5e70b5a 0x3bec00241919dce 0x1b0438c86e88333 0x6be2d281d0834b)) (q (w 0x3b220d8c5bd03a1 0x6ce34b88431da2 0x7420e2c5b503a1 0x5440e8416f82de) (w 0x71e56e81d082a3 0xb20e4c0971425 0x243c374402d8d6e 0x297c0a78d1883cf)))) (q (q (q (w 0x16fc0e8414f9606 0x1a650b806883db 0x7d639282c905cd 0x15420fcc5951435) (w 0x147c6f141ff8266 0x6240e842158a3a 0x85e2dd81d08313 0xc042e742199556)) (q (w 0x10602081d8843f 0x6a20ecc6791131 0x164406a41a98e3e 0x8862e4824881ab) (w 0x78a113c697157d 0x11f45c941e3870a 0x75e34b81d6846b 0x67a0dbc409036d))) (q (q (w 0x19e4096419f88ee 0x8de0008d2a825b 0x127211cc5c505b5 0x170c2f140938126) (w 0x12e34b804a8477 0xa8a058c0b10279 0xb240d9413d84fa 0x8fe13e842e8367)) (q (w 0x79a084c6830211 0x1a1c03441e78d06 0x90e0038e3880d3 0x572123c0ad1465) (w 0x1b4410e415d8cd2 0x3aa42a18a9b02ea 0x20b42ad890703a2 0x164c20c8ddb1006)))))))) (q (q (q (q (q (q (q (w 0x74210ec3010016 0x7ec0e841f783ee 0x80610081d083f7 0x742101c20303a1) (w 0x8140e842498b56 0x7c60f881d0840b 0x7420f7c1ef03a1 0x1740e8406380c6)) (q (w 0x15e02b81d080bb 0x74202dc05b03a1 0x5a40e841838306 0x54e0a981d082d3) (w 0x15a2030c06103a1 0x162a0e8c20d02a2 0x66a0afc69d02be 0x2b4180817502d6))) (q (q (w 0x15aa0b5c82d1576 0x81460b419b8d0e 0xcac0288dfa841b 0x5c112424b806e) (w 0x15b200bc0a901ce 0x2612050c0a11bd6 0x3144cc89891d42 0x7c40ce424f80b2)) (q (w 0xcac33b41fb83f6 0x37ba128c9d113ea 0x126457a853d1a1a 0x199c0ec8ad709ea) (w 0x1a44000821704d2 0x75212bc4790e6a 0x108c47041d588f2 0x80c39d865084b3)))) (q (q (q (w 0x233c213810484bb 0x136404e80a5089a 0x5442b185f30f6a 0xc6c34385470ad2) (w 0x11fc1c481e30b1e 0x98e1008086820b 0x1dac073804d00a6 0x82406782250f46)) (q (w 0x9144bd810504cf 0x29ac26c825913ea 0x15a40a881450f6a 0x17cc23e838903c6) (w 0x1a1c2c785470ac6 0x42082c47f0636 0x41623f8105137e 0x10142f4825d1d4d))) (q (q (w 0x274408281f91462 0x41623f847d0b1e 0x80c39d81490ca1 0x28e4301806482a3) (w 0x19648d8d1b1ba2 0x274112820908ad 0x27d403288410eb2 0x9762a0866f0cd6)) (q (w 0x28e413cce750799 0x1e92146ca1b0e4e 0x972147c8a900a6 0x159c6fb8139051a) (w 0x4141c483850d96 0x1a1c12c89f51436 0x11f44e884d90636 0xedc1d681511462))))) (q (q (q (q (w 0x464467429588fe 0x974038c07300e2 0x1a1c12c81051bee 0x11f44e884d90636) (w 0xedc1d681511462 0x60c0cd407388fe 0xedc18d8a1b00e6 0x28c2039c29508fe)) (q (w 0xedc1d6815104f2 0x27d423e89d11436 0x136418d868704b2 0x11fc03987271472) (w 0x46614789d080e7 0x14ec27a825111e9 0xa34032883f16fe 0x77c335854100e2))) (q (q (w 0x28c403981450ad6 0x4141db83ad02a2 0x1a1c12c89f51436 0x11f44e884d90636) (w 0x2cc35f406588fe 0x15c3d98427089a 0x804203808700ba 0x11fc26c831b0d0e)) (q (w 0x180c1648a2280e3 0x19dc3cf8a3909ea 0xcac48d80c90eb6 0x286c039c8f514a6) (w 0x349c68d8a388307 0x14cc297866b0a82 0x4e41dc856b03be 0x1f6c58981830bee)))) (q (q (q (w 0xcac1c286330232 0x5420c1c9d11436 0x35a0a8c4050bd2 0xc6c26c83b900ca) (w 0x3a041d6818280cb 0x27d4082838900ca 0x136418d868704b2 0x11fc0a88a3108fa)) (q (w 0x46403987da80cb 0x1c44e88a1b0656 0x1942f987b50bee 0x41423e81511462) (w 0xc6c343825913ea 0x3a9a032c47f09b2 0x55a032c06508fe 0xe404140718c0e))) (q (q (w 0x59c5bc4039810e 0x1d342c587cf064a 0x109c17b803102de 0x27c226866d082e) (w 0x10c404e80e50152 0x387c1e08e108063 0x215c43e81e50d72 0x4a413e80350032)) (q (w 0x8944cb87a10eb2 0x10c4104803104ce 0x26dc4fa891b144a 0x3a92018ca3113a2) (w 0xfc022899700fe 0x25ec0af82450696 0x5140a98a370062 0x15a42e985f30f6a)))))) (q (q (q (q (q (w 0x132c3658a6b03a2 0xc6c2a58397070a 0x151c1c481e30d0e 0x1a1c12c852700ca) (w 0x11fc23e84d90636 0x124454e4031820a 0x5941e18c6f0412 0x15dc2ba81c1006e)) (q (w 0x2c4c3028e250f4e 0x170c13b828314fe 0x176c4f840358da6 0x204c3cb84c503d2) (w 0x263a01bc7930e96 0x3a0c69d40118022 0x32dc26a81c2807f 0x1eca022c29f007e))) (q (q (w 0x262a02dc06100b6 0xa245024061807a 0x139c18d844680cb 0x1fe21180fa80e7) (w 0x1d02041ccdd19c9 0x35e265854702a6 0x28ba07dcd1f0479 0x41653f8afb18b6)) (q (w 0xc9427a81a7186d 0x5463488ce518fe 0x25ba041c4230105 0x602024c049164e) (w 0x8945038271028a 0x19ec10487130446 0x55e3b082c682a7 0x57e2ea8e2f1292)))) (q (q (q (w 0x2b420c0c2770415 0xf7a0c1c2b50c22 0x51c2ac419b9b2e 0xca42f241a78bc2) (w 0x70e2a181750ab6 0x45a0e8c1b116c1 0x45e169884504c2 0x77e26f84cf1bc5)) (q (w 0x158c2a2890311f5 0x3344132866f03f6 0x1a042f3800d15ce 0x7c431841498292) (w 0x7460d881d10c92 0x261c004824512d5 0x146472388b883c7 0x35c422341e58d2e))) (q (q (w 0x18940fb819c83d3 0x1c3438782e70d92 0x67409c8bd883e3 0x198c3648de30c4a) (w 0x343868ed10e1e 0x92c22e419d8a8e 0x358c6f141fb8842 0xabc06e420b84da)) (q (w 0x108c2388bed1692 0x1d3c1fc8de28497 0x1fa40d78203189a 0x3a2c6f141af8c2e) (w 0x9662388bb11c4e 0x97629c84cd0341 0x14f2130c51b1bc5 0x38a12ec47d04ba))))) (q (q (q (q (w 0x38e11a825d0a36 0x297429f83b51bc5 0x149211ac47718fa 0x14f452e826b07ba) (w 0x32f4232425d9d8e 0x1c3438786711ac2 0x1d46f142658d2e 0xe601c808500de)) (q (w 0x1d620383fb1bc5 0x301c0ef40398072 0x83c12f40859942 0x1dbc3b080e90d76) (w 0x212074c1eb0f32 0x21634b85190e46 0x1c3417386c9038d 0x387c35c8170838f))) (q (q (w 0x9f408685d5177e 0xc1c2eb410d8556 0xdec2688d7682e3 0x3420680630ba2) (w 0x8040c441df88ee 0x162c1a481dc83d7 0x378a0eecb750b0e 0x3c405f420f880a)) (q (w 0x378c085805d0d8e 0x3814203806d00fa 0x36409f8dfa80fb 0xd243d940bf857e) (w 0x1b1c6f188af08de 0x17cc0d240f19bc6 0x107454e413f8d02 0x9dc62341a58422)))) (q (q (q (w 0x15c02e87b28423 0xf2c5868c6480af 0xa7c239803f008a 0x2dc18e403f801a) (w 0x1763918258808b 0x98a05bc7270399 0xc24199425f80de 0x20e441881c284c7)) (q (w 0x88c4d187a10fba 0x7244e841c38602 0x72650d81f90b22 0x24a0fcc11d1159) (w 0x1cfa049cde3191e 0x7b44788311042a 0x3b9c4b542678d22 0x2b540a7888284f3))) (q (q (w 0x1c5427582148513 0x79c00686c1025a 0x11d421186c10e2a 0xa3601789fc842b) (w 0x85c5d9826913ad 0x27ea147c6790e52 0x34c6cf42958486 0xa6623a8691038a)) (q (w 0x28ac0a880dd0091 0x27fc501860501d6 0xa6412182951412 0x24646908ed3042a) (w 0xa34348842308ea 0x146409640498002 0x33f4097889c81bb 0x1244eb84790e56))))))) (q (q (q (q (q (q (w 0x1b3c1bf87e5051e 0x12607e8133094e 0x3ae39a8b3902b1 0x1adc144420f841e) (w 0x9a47738a0912de 0x11d433e8c8109ea 0x85c13e842319aa 0x5dc6114215801a)) (q (w 0x75439a80eb1bc6 0xb5c10a89d708f2 0x3bc07b8338842b 0x2fec27a827d02fa) (w 0x145c289851915fa 0x466a8ef51ab2 0x8da07bc00d1132 0x14d40d083cf02ba))) (q (q (w 0x57638f81a90a32 0x226410a80f707e5 0x12609984a70092 0xacc52c88d90209) (w 0x1ec4532856c81ef 0x58c3cd888b109a 0x3dc05880a715f6 0x150c10482b301e6)) (q (w 0x1f9426440a78b22 0x1e6c415884d02e2 0x3cc07b816302c2 0x228a079c5910a86) (w 0x2e344474105825e 0x87c09787a9112a 0x163c082872b0086 0x416348847901a6)))) (q (q (q (w 0x4145fd800d01b9 0x385c77381c503da 0x367c23c872b01a6 0x1260248691094e) (w 0x1cd407588011bc5 0x3ae23c80dd83aa 0x40e0ac80750205 0x2a1a082cee7181d)) (q (w 0x474475845f05ba 0x224082416384fa 0x419c817d81de 0x40ae41d581d6) (w 0x3b9c4bf415d88f2 0x7540ae8bfa842b 0x10cc38940eb81d6 0x222c44187591ae6))) (q (q (w 0x22640758d9e83ab 0x24a024c4a70092 0x20c6b789470622 0x19f4129823d017a) (w 0x3bd423a89191a42 0xfcc34880010846 0x14d4749820e8107 0x11e438f851902ba)) (q (w 0x9ec10481c28127 0x28444e784af097e 0x19c50c88cd12f2 0x29c24580f2817b) (w 0x231c46488b5118a 0x8b405e812900ce 0x163c0e281ed1de2 0x226406982191dce))))) (q (q (q (q (w 0x24c23c86910002 0x95a053c4a703fe 0x3b9c2a188b503aa 0x44638c2d118a) (w 0x24c26088d10d6e 0x231c468817d094e 0x7fc04980a70982 0x409984a70106)) (q (w 0x2982024c9bf0092 0x1ac3d940838caa 0xe602b83d50072 0xe4043806f1bc5) (w 0x112201cc0571d02 0x152446e406b81f6 0x29e01e8da080df 0x56c46e40bd8092))) (q (q (w 0x6041418aec81d7 0x2f451e40f39a32 0x3ee14b8ac2817b 0x56e02681b700a5) (w 0x23d2004c00908ad 0x2ea0aeca1b02f2 0x57205dc5130a2e 0x3b4c4bd84990d36)) (q (w 0x1a1c0228449168a 0x11623884231462 0x297c71789490319 0x18e442e88530eb2) (w 0x3844262860b101e 0x1ec01b415d8baa 0xe5c20a8e2f1292 0x2c7c5818a5f10ae)))) (q (q (q (w 0x286c3d487ad02ba 0x20640bc8b8d0916 0x23d4122897b004a 0x11450981a30baa) (w 0x149c253853707c2 0x28c435b89b7144a 0x265c07e8009146e 0x11c421184310092)) (q (w 0x115a012c00713a2 0x1ee27a88f51032 0x265c0048a37004a 0x1dfc16240258092) (w 0x222c72f80f282bb 0x143c3d487b11606 0x1adc40c8b8d0586 0x26dc51288f508ae))) (q (q (w 0x12f425680ad1462 0x28dc51c802513c6 0x1afc02489970012 0xc0c6ee4025817a) (w 0x1a1c11e81e881e7 0x92c29a806b1656 0x108c003847117da 0x129c46784c113c6)) (q (w 0x1c9c28c8009146e 0x5f605e8049132e 0x3a040c6c93911e9 0x39320dbc727044e) (w 0x77403e8415074e 0xb240fb82970272 0x151c2658cc5033a 0x1c9c0cf8519036e)))))) (q (q (q (q (q (w 0x1f20cec00d0d2e 0x11bc0d98041052e 0x3a041fd82271da2 0xd6445483250402) (w 0xc045bd87dd17a2 0x2b40ce8a130346 0xf844e8847113c6 0x5f46ef819f0a72)) (q (w 0x129c01285190e4e 0x1244cb8009146e 0x960068a31017a 0x129c03ecd410319) (w 0x1244cb80bd0e76 0x28dc51c807b004a 0x2f402489970012 0x1ec28c807c80f7))) (q (q (w 0x265c05e873b094e 0xf4012c0250092 0x2a3c70b8c0480f7 0x3a2425384790a4e) (w 0x12405e802500f6 0x266c773818e80fb 0x2654000898f0126 0x12403d807d094e)) (q (w 0x11e406e80bd004a 0x9625380bd004a 0x115a024c7b10575 0x1ee43e87591a32) (w 0x84a03ecb351a31 0x8ea05ec2770506 0x10fc36c841b05fa 0x37655d8a5f0872)))) (q (q (q (w 0x28e435b807d08ad 0x28dc14280a5004a 0x9fa0beca3d0012 0x1c9c5f6806b01ea) (w 0x108c467868702fa 0x1b82035ca3d08e2 0x1ac50985d500f6 0xa140528a31004a)) (q (w 0x28f40048a37119e 0x337c19781fc80d7 0x1ee5898ac70aea 0x2451b80af119d) (w 0x1ae03589e3147a 0x21f2022c0bb0089 0x114509862d0092 0x945188a3d09ba))) (q (q (w 0x2451b824512f6 0x2da022c06b147a 0x11c40228a390a32 0x572022c06b147a) (w 0x49c21f80bd0606 0x1d9c3b28b031576 0x12635b80ad00fa 0x2de1818b6701e5)) (q (w 0x1e4421f83030141 0x1e6c3d18127161e 0x1dec3c040a1815a 0x82400b82c5026a) (w 0x4d409387108177 0x26c181843f0fea 0x3b3405080bb0186 0x3c043d440bb815a))))) (q (q (q (q (w 0x23d440c8b8d0a1e 0x2b451280491d9a 0x265c0048a370792 0x944e889e3147a) (w 0x1b6432c80348093 0x1d9455d8a5f0872 0x1db40f986b70ece 0x28e40248456806b)) (q (w 0x1264cb80451462 0x1e4113800301e1 0x3a0420380411cfa 0x134043803b07aa) (w 0x22a40368a5b01ce 0x7dc47a80c70236 0x71c15482c9059a 0x25ec104815504e2))) (q (q (w 0x1a5c28c8727048a 0x1144f180ad0092 0x1ac0048a37004a 0xe0068a3d132e) (w 0x26c15480cb14b5 0x10741808303038e 0x23421c843f04e2 0x8243b38b031576)) (q (w 0x77a01dc00d015a 0x13d44548a1b0492 0x23d440c811b02f2 0x278c05788cf1462) (w 0x2451b8003000e 0x28e422b8a3d132e 0x1c9c0cf4041932e 0xc4cb8041147a)))) (q (q (q (w 0x10600682c88007 0x2e2a022c00d0515 0x3434c4049801a 0x1e6006812c80d7) (w 0x212043c00d03e9 0x340f84085801a 0x360068ebc811b 0x1adc51c805d0101)) (q (w 0x233c052828500fa 0x265c0048a37004a 0x1761048003147a 0x3b3457b8aeb0179) (w 0x1db43ac812714ca 0x10fc3ff87f50f62 0x2b40aa82090602 0x143c06e40818d6e))) (q (q (w 0x23d45c688190f52 0x26dc51286b70102 0x27440aa82830c66 0x20615489e3015a) (w 0x1b4073804d0419 0xec47a8939018e 0x28e434b8519010e 0x55413882e70102)) (q (w 0x17412c89e3015a 0x2451b89b7004a 0xc1018a3d0e76 0x265c22b89d1132e) (w 0x6c411a8cfe8077 0xec205873b0406 0xe51e89970006 0x2aec53f80830871))))))))) (q (q (q (q (q (q (q (q (w 0xa01dc7670eca 0x6b42724003937e 0xf45a3404d83ce 0x20623c80a680bb) (w 0x1d6453282731961 0x367a041c2090f62 0xc040800308f2 0xb1476680a08103)) (q (w 0x196403d4087815a 0xb4366887110ee 0x165430280ad050a 0x36943bf80bc805b) (w 0x1ee13b86b7010e 0x3ada043c1410005 0x286180843f1612 0x132057c1c51741))) (q (q (w 0x282a026c6c10846 0x1fa061c5950b2e 0x22cc0cb407f8e2a 0x16543028b27064a) (w 0x25bc4fe8a090566 0x2bc77380d3151a 0x108c3488001038a 0x3043ab8c36818f)) (q (w 0xacc5938151064a 0x3b8c30284230d22 0x27ec4fe898b1412 0xf400080c70486) (w 0x34c0e282428183 0x30450140c78d22 0x1fc02640c1818e 0x406081d70e2a)))) (q (q (q (w 0x10e420e8136809b 0x3b343cd87f5087e 0x1654114803b01ee 0x28244eb82090566) (w 0x34c546896f13fa 0x152c0e280af1dce 0x2aa01dc6910002 0x44c789fd005e)) (q (w 0x306454e402f807a 0x5d414e82710ba6 0x3b345278cdf02e2 0x1db43ac8b131062) (w 0x98c3ff87f50ff6 0x2e5c0568543087e 0x2a344c38991131a 0x82400080c30cf2))) (q (q (w 0x1bcc74d88a280ff 0x8a468340ab93f6 0x341c12a40c193ae 0x33f444e40c78446) (w 0x1cac06380ad1c1a 0x4bc05580c102b2 0x30c07b879b0fea 0x1fc5fd82090002)) (q (w 0x40c148819480ff 0x1fc4b789630e56 0x13401d802f007a 0x20404380251dce) (w 0xf4027402f8006 0x31540ed81168077 0x3b9c4fb86c10c7a 0xec0178715015e))))) (q (q (q (q (w 0xc3488679007a 0x266a017c0870102 0x46008804d830e 0x1f40a780e11d31) (w 0x9f410486b70566 0x337c6e18e1e809f 0x1ea441c887d0466 0x1f414387590ca6)) (q (w 0x1fe13e82090e26 0x27405285831231 0x440278a1f00fe 0x4633e84230002) (w 0x19c008810512c5 0x2bc01e8ee70e7e 0xd4c66140118d22 0x263c30285d50c5a))) (q (q (w 0x2ae061898d1336 0x285403f8dc9020d 0xf4055804f143e 0x108c000822f00ce) (w 0x2eac47540c38cfa 0x256427a86e5064a 0x2e2408e887114fe 0x9f419c8ee317f6)) (q (w 0x44061803d0156 0xec44c86910002 0x79438f80f48023 0x44211800100ca) (w 0x940408087005e 0xf244ed40118006 0x282032ca1f1416 0x279c50a80c3815a)))) (q (q (q (w 0x263c0e789da818f 0x2ec1f880b68197 0x1f413b828300f6 0x2644056802d006a) (w 0x1adc0bc8089130e 0x73c4cd402d8b2a 0x73c4b1403593ce 0x32c01a802d12d6)) (q (w 0x42a58ee700ce 0x1940b180c6805b 0x401e802d0156 0x21c01780251132) (w 0x2652016c0110006 0x32c201ac03d039e 0x8240d281bd0302 0x19658980ad0d6e))) (q (q (w 0x94016803513c1 0x44001802f1132 0xd60e789d6805b 0x19ec01e8eb11316) (w 0x8a4050407b838a 0x2864fe89d713f6 0x2ae4c380c31319 0x1fc70680f51c09)) (q (w 0x25c443d896a816f 0x19c06580ab016e 0x1c7c132803d02da 0x1ec05080930a32) (w 0x2c1c13740938002 0x5b44ca843f12f2 0x2844132803d0602 0x1ec28c871f015a)))))) (q (q (q (q (q (w 0xb40498a0313c2 0x9401788990022 0x21c04080030002 0x4402189c48023) (w 0x3aa008c0870006 0x263c4c5802d8c0a 0xbe000803d1336 0x1ee000803d131d)) (q (w 0x263a017c02f0369 0x34c44c8001030e 0xf40f6847b0d22 0xbc01e899b0a9e) (w 0xc0088133005f 0xc008802f1ab2 0x22462e823e8103 0x18c6c040938566))) (q (q (w 0x10f445582fb00c7 0x1f45878655025e 0x279c52780ad0f46 0x2252050c27d0126) (w 0x10f417d80631dce 0x4bc05682230cba 0x21dc563887d0eb2 0x34c44c827d1712)) (q (w 0x28410a827903da 0x20400380d31132 0x1a440008025005e 0x4400181ed08f6) (w 0xbc0778058805f 0x1112017c01106a2 0xfc13a8ec104ce 0xbc75680a6807f)))) (q (q (q (w 0x18e001801103da 0x7b43dc8ead007d 0x108c14f803d08f6 0x7b475681ff0cfa) (w 0x4cc01a8a06807f 0x11ec0f687b91d5a 0xbc0128063007e 0x29a008c0030022)) (q (w 0xff412d402f985a 0x8143dd865109da 0x9c444b85d30dde 0x20c452783ef02ea) (w 0x1ffc3fd87590fc2 0x261c0568b971a0e 0x93c4c684750b26 0xf410c87290cf2))) (q (q (w 0x85c31984510d9e 0xbc03d8c0b0a4e 0xf4037899a806b 0xc0088035007f) (w 0xd600181b5004a 0x114401e8ee50431 0x1d640a3806480c7 0x1ea43ff87f50ff6)) (q (w 0x2c40b5843f0f8e 0x2ecc4c380ad172e 0x263439a85430b26 0x263c4c8899b1316) (w 0x824033803d130a 0xbc10b8001045e 0xd40da80631132 0xbe0018011004a))))) (q (q (q (q (w 0x262c01ac04b1945 0x1c7402e803d1dca 0x42288217005e 0x25ba017c0110006) (w 0x12e5048899009e 0x11d410c8ee70266 0x13e33d8c2d0846 0x329202ec0010241)) (q (w 0x10e40fe86550c1e 0x29fc3b58b0f1d9a 0x27fc0a9879b0f46 0x3b8c0008c2d13fa) (w 0x28244e289d70452 0x13e616804f0266 0x8641348ee70095 0x85c21184750cfa))) (q (q (w 0x6f40a380828097 0x98c6b687b11626 0xacc3ff87f50ff6 0x164c18082290412) (w 0x275c4b780c10a86 0x27144fe89a913fe 0x11e477389fb1412 0x12c02780010432)) (q (w 0x95c13c40638266 0x29fc0e7806593ae 0x1be13e8b8910e2 0x1ffc4bf875904dd) (w 0x2b4484843f1dce 0x18c44c806f13ce 0x9402781330096 0x13e01780110006)))) (q (q (q (w 0xba031c2171901 0x30b46ac406f8266 0x19e40428d588103 0x423c80348107) (w 0x9bc77140358e3a 0x271406087ff0eb2 0x226401a89d713f6 0x20403182170106)) (q (w 0x13c017802500de 0x258a017c0030022 0x93c0628ee7007e 0xc22880110c66) (w 0x74201ac02f06a2 0x1cd40b9840b046a 0x11ec2dc8c2d1d42 0x199c61880070002))) (q (q (w 0xd44c586910e12 0x18cc0178351018a 0x192003c0030022 0x9f40e789e716b2) (w 0x3a8409988990096 0x440178025000e 0x1c740cf40078006 0x31404389f6804b)) (q (w 0x1c012863306a2 0xe0018011005e 0x1e6c2ee83c71a65 0x130c54580a31126) (w 0x82435b80a50962 0xc0194007850a 0x3782008c99708ae 0x961d1839b0562))))))) (q (q (q (q (q (q (w 0xbe70e87ab15a1 0xce034803110bd 0xba008c9bf0021 0x14246f98d330c1a) (w 0x74a017c28304ee 0x28dc4ae8ce90012 0xc4cb8011006b 0x1c3c3128044807f)) (q (w 0x11634a8727011a 0x284c2ea80a3119e 0x1c3461486710066 0x2814393826d1ac6) (w 0x28c470e82a90a52 0x25ec0678a1b0d2a 0xce27a800313ea 0x26dc708850b11e9))) (q (q (w 0x2c0c5458529144a 0x82421880330f52 0xce00189f512f6 0x42c025c06d1271) (w 0x224c47a8297013a 0x114027c2a90082 0x12e42618a05119e 0x129c50d84f50066)) (q (w 0xce00189f512f6 0x215c3b581bb03f5 0x1e8c52c8a531c6e 0x3464449879b0f42) (w 0x29541c54063819e 0xe62032c32d01b2 0x194412838301ca 0x18c04e844705f6)))) (q (q (q (w 0x7aa032c3ed019e 0x5bc5c288a9028a 0x1e6c3d9813116be 0x1a1c06b88550526) (w 0x1942c781a30a8e 0x149c25d8489119e 0x27445188a25136e 0x25ec25380110d2a)) (q (w 0x2092032c00313ea 0x204c22e8063184a 0x3844262832707ca 0x33c51289b70d46) (w 0x18e00189f512f6 0x15a42b2831b0f29 0x2a2c04e8145119e 0x21543cd8d1916be))) (q (q (w 0x163c0d185470d0e 0x28c44fa806500c6 0x1a54367800313a2 0x82421884a70022) (w 0x19601f899712f6 0x1ebc36d8b7f19b1 0xaa46c48e1d10e2 0x12e450287270416)) (q (w 0xcc03283970746 0x286c01f89970022 0xc4fa897b019e 0x33c10487bc8067) (w 0x18fc0df803680cb 0x383a01bc11b0c72 0x4e45ae85650886 0x163c0d185470d0e))))) (q (q (q (q (w 0x1eb442b8069806e 0xaa40208e1d11ea 0x1b3c5188a25011a 0x27d421884a70d2a) (w 0x23c1f081cd0006 0x233c4cb8a050e4e 0x2744008852909ea 0x9dc138897b1436)) (q (w 0xcc14286d70506 0x5c17f406f807e 0x1ebc581876b16fe 0x47c03240818f52) (w 0x33c10484b90102 0xafc3a540838506 0x2044068e1d00ca 0x2060678209098a))) (q (q (w 0x362447a885100d1 0xaa4020808f039a 0xe5c1cd820b1d72 0x20c50287270102) (w 0xa0c36b88cf00de 0x25ec019828504ee 0x28c44fa8a25136e 0x27444cb80110dea)) (q (w 0x286c01f86cf0006 0xaa019c431094e 0x9144cb402b8006 0x1ca019c03300d3) (w 0x2efc04e8a130062 0x165c31d406f9a32 0xb9c11c813b03c2 0x9c413b86d7017a)))) (q (q (q (w 0xaa40e0820b00de 0x1f9c42b8e1d15fe 0x201c3d8875914be 0x2eec22c880b1006) (w 0x28944bd8209019e 0x1bd4518800313ea 0x233c12287271436 0x1ae4245848d140a)) (q (w 0xcc1c084ab0962 0x4401f89d1132e 0x1c9c07f818c8067 0xcc243817b140a) (w 0xfc3678003132e 0xce25380111436 0xaa429d8d6300e9 0x294080889300a6))) (q (q (w 0xc4fa80cf0412 0xc02789f480a7 0x14c4678045009f 0x1be0188d8480a7) (w 0x38dc10881c102ad 0x47c52f8d9b1b12 0xac296881d1036 0x28c45128a0507da)) (q (w 0xfc4e880110dea 0x27d44bd82090066 0xaa402f402b8006 0x9fc26e826d119e) (w 0x336202fc00313ea 0x33c143807d1006 0x294c41782ec80e7 0x1754370887110ee)))))) (q (q (q (q (q (w 0x274054806f1426 0x14c27a8eb900e6 0x2894015872700be 0x27444cb80111462) (w 0x33c0198a1b007e 0xae00189f512f6 0xfc01585cd13c5 0x39c44fa402b8066)) (q (w 0x31b42fd40538006 0x1b1c21280990372 0x101c03680fb028a 0x2c0c454822500ea) (w 0x23d40fb87a90236 0x11415480411c3a 0x27d44bd82090d2a 0x1b3c26e8ddf0006))) (q (q (w 0x10402588f4808b 0x27408583ad0416 0x1374020cddf008a 0x4427a80530e4e) (w 0xa144678271132e 0x14405f4045807e 0x294c6c48e3700ca 0x208440d87b10eda)) (q (w 0xe2025c283019e 0x63406f80b30402 0x10400885151d72 0x3304502872709ba) (w 0x28944db80450096 0x265c00886f51462 0x25ec0198a1b13a2 0x233c138800313ea)))) (q (q (q (w 0xae01f802b050a 0x2f1c5a881110295 0x2b420c894f048e 0x25ec067802b13c6) (w 0x28c44fa8a25136e 0xc4e880110dea 0x265c1228033007e 0x52c5bf8e628057)) (q (w 0x1f72019c0cf00fa 0xe0c1b085db176a 0x26dc019882501ca 0x27d419a832b144a) (w 0x27441f685950006 0xe65bf886c8067 0x31bc3d487af14be 0xcc13b828300ca))) (q (q (w 0x13dc27c84fd0a52 0x5840678a25136e 0xc4fa832b056e 0x92019c9d10b2a) (w 0x233c708804f1c96 0x274451289b7022a 0x962538a050e4e 0xe6c6f087df006d)) (q (w 0x9dc14186d71c22 0x23d42858025050a 0x265c51289b70916 0x27d44e885950656) (w 0x25ec01984f50006 0x4437a803f0056 0x31bc37040259462 0x180c3cf88710422))))) (q (q (q (q (w 0x233c26e804f0e1e 0x23d4282850b022a 0xadc0b080cf136e 0x165400189f50656) (w 0x281439384f513a2 0xfc015897b0066 0x265c0088a310dea 0x105201bc431004a)) (q (w 0x1066c782e70402 0x1f343d788710071 0xe5c02082a91c3a 0x141428588bb18de) (w 0x233c3c8808f11ea 0x9c414282770506 0x28143938025006e 0x28944db84f50066))) (q (q (w 0xfc4cb80110dea 0xcac15b8161019e 0x28c42ca800313ea 0x10c44bd802b13a2) (w 0x47c072814a804b 0x165419583ed06c2 0x378424780628067 0x27c00d86e10db6)) (q (w 0x1c9c17382711a32 0xaa41008033140a 0x297c3f08e1d0232 0x201c5bf87b10eb2) (w 0x94014880b1006 0x4437a8a25136e 0x824195803f132e 0xc4fa8335019e)))) (q (q (q (w 0x28c4015859512f6 0x160200dc43113a2 0x9dc14186d700e2 0x2f1c46a875310b6) (w 0x58400d89e3015a 0x26dc4bd80cf056e 0x27d4195803f144a 0x28c401585950006)) (q (w 0x57a00dc06913a2 0x297c71b8d890382 0x217442988510eb2 0x82c1428026804b) (w 0x7344d3809d119e 0x28dc00d811308fa 0x1c9c00189f5002a 0x632013c9970022))) (q (q (w 0x9c00887271366 0x1ffa014c9970006 0x381421c826d0326 0x1aac4678029094e) (w 0x9c4f180ad0832 0xc4fa8015146e 0x265c00887270412 0xa639380e2804f)) (q (w 0x46c4548c9904bd 0x278c20c86ab119e 0x3ae447a81a10052 0x2f6c50280270a2a) (w 0x265c008897b0412 0x286c00a8a370036 0x56034800313ea 0x9e0018035132d)))))))) (q (q (q (q (q (w 0x18e400c82770c11 0x2dfc22c852b0caa 0x175406780250296 0x81c29484b90956) (w 0xe0c3038a4a8033 0x27c412801d07ce 0x12e419a811f0032 0x662a185d50956)) (q (w 0x6400ec0291409 0x26dc04b81c91426 0x265c37a8a31144a 0x54013856f06a2) (w 0x4400d800313ea 0x1d6400b809a8033 0x43c405808b0eda 0x91c47a81111486))) (q (q (w 0x2b40678a25136e 0x27d410484190436 0x13d456f40178006 0x27d44f1879d140a) (w 0x1b5452740258006 0x202c40187591ae6 0x150c47a80251486 0x10645028727002e)) (q (w 0x129c00c89e30f3a 0x5401380cf132e 0x56008800313ea 0x6c4cb8bdb0039) (w 0x44470e40178022 0x1ffc58787b10296 0x2b420c843916a2 0x9c00a801713c6)))) (q (q (q (w 0x4437a8a25019e 0x25ea008c00313ea 0x46008801580d2 0x107c35e8b7d1bb5) (w 0x4f43ee8de0802f 0x20542ed836900fe 0x33c00b85111bb2 0xcac19a827d023a)) (q (w 0x464df8010802f 0xcc45298dd91485 0x9f413788d50f36 0x28ec68c40198016) (w 0x1d9c3b28b030f9a 0x38c12e401b81ce 0x1cec205802108fa 0x37345298d04803b))) (q (q (w 0x18845278e7d0f36 0x33c173800d04e2 0x1ff446782030e76 0x6c400e89e30412) (w 0x28dc00189f50022 0x2d4658400d8012 0x20b4054809f034e 0x6c2a185930f62)) (q (w 0x284c405880302c2 0xc41288bbd02b6 0x23c73384f51d72 0x1cec51289b709ba) (w 0xcac31a8a390412 0x32408a88cf13a2 0x2451b800313ea 0x46c4548411132e))))) (q (q (q (q (w 0x445ed8a0511ea 0x121c0bb80da8037 0x46c45484110036 0x18d451c8115119e) (w 0x2814008873b11ea 0x27d4195899717b6 0x286c22b89d10006 0x6e00889970406)) (q (w 0x184c0c581cb01d9 0x1c0406887711096 0x222c02886190842 0x1ec43b2877716fe) (w 0x2e341938d890f5e 0x32431a81150586 0x28e422b850d0d6e 0x27d400d856f035e))) (q (q (w 0x1cec47a86330006 0x28140048a370022 0x264e8899717b6 0x14c43838e7d12ad) (w 0x6c4101800d0c9e 0x265c008840b0e76 0x2d4c51c8bdb140a 0x4544678dd713c6)) (q (w 0xc4fa88f50022 0x244cb8bdb140a 0x3a2004c9bf002a 0x2c0c52f809f024a) (w 0x50c3d48893037e 0x33c69282b30f82 0x3635b827d0412 0x2c0c5298acb0445)))) (q (q (q (w 0x4607387670eca 0x1adc5c48de50db5 0x310459f8bc4802b 0x294003807c8037) (w 0x266a003c6b7050a 0x3b9c004401d972a 0x9e01e8008804b 0x19a43368c350309)) (q (w 0x17d2014c67911e2 0x7fc030402b8256 0x12015c0090056 0x266a002c0090006) (w 0x3c057868d0926 0x2a3c01e898512c6 0x2c0f1847f0006 0xac2938899000a))) (q (w 0x181c28840318012 0x1c22e8817083e 0x66c6ed8231022a 0x263c4c8832b0022) (w 0x224c0678985104e 0x29468c879b14a6 0x149c000803d050a 0x3c0671732)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040039),(1,1761333),(2,5771886645),(3,338961118857165648933785208150586519101469),(4,2031669),(5,8322211925),(6,1416267479901497137981562701604648459507564560),(7,9335079445721493610551),(9,314470925970277389025424187447),(10,517250301749823222766139517874676651491356),(11,772471299024234557118976317255763642450955338171053170741),(12,94294077224457587399793680187868992274712629069725718),(13,2576175538829464428093154028568598),(14,628946083992553156790731857984),(15,16979255381),(16,132506520821961),(17,16643522612),(18,1499189),(19,1581109),(20,5192923331459193784071716322582729),(21,15033663541),(22,475407362649786874788147814453),(23,1416267480067650649834985084687460047216107573),(24,7379517370386231066677),(29,16712073328),(30,2040001),(33,136904298790984),(35,2854842515301911915704809512745603230082506816),(36,9445872502354197463197),(38,628931573008509663663566020661),(40,1261048031395102725),(42,1148554809278275741),(43,9799082121),(44,131948912115776),(45,13490077833),(46,16710942774),(48,136904230830144),(51,1491011),(53,9445872502353861918877),(56,111225344855152483705151561),(59,54504919637412299927881258994663759942),(60,1148557009912316124),(61,16710942784),(68,38388006967746290789048373),(72,16710942750),(73,569516495825750508602273488949),(74,1396146124410314779),(77,6247229771624680451386450615779332),(87,1153058410315161816),(92,8449581680389965193363),(102,15237506058024617959431),(105,9335174032859749687512),(106,13208377720165559361615),(124,7379269648765816537155),(127,9445881507354093748369),(132,5192923331761425207447977000059081),(134,19084645202558091937032809702182296596117043652447142964142084),(145,1153045214430691535),(159,9408979014206778736845),(164,633901773564567417596147302600),(166,314470925933343368480821796917),(167,69290958723086510902068671892070785077),(178,32038674285319895036256262),(179,11953940565911115702276),(180,11745419399),(191,1144053407936053374),(193,14093884498193162969135),(196,1044931881714614408),(200,136903559659574),(204,16711860310),(212,1148554810285105371),(213,136904298799296),(226,16712016101),(231,563000536660975669),(236,16712114300),(241,1139534415010627648),(246,16712016073),(247,11879702673),(252,10469515292),(259,4612194981816908029997),(267,16712081641),(269,3800421137435417001991),(270,3800484190580992712726),(272,1711473419906539573),(277,16710983734),(280,1022571721747150195295640870967),(288,262474119147017105703138943029),(294,1878101107352944693),(304,1148541615004664012),(309,633901471333153050184327495884),(311,11363757346092111814709),(314,121510330744989),(320,5192923331458898618152138460274888),(326,1139537160098857056),(336,563003285440045109),(410,468430991934283783),(412,15435874369),(463,1711436586065436741),(486,4685981958111276752969),(505,14227767361),(544,1139529467276009619),(559,38388006967746293205024828),(629,9445872513899338244253),(679,136902083084342),(704,2535563671855448907461402672087084),(741,1720444884026400827),(794,4685864846376405737503),(834,9187469457737461080260),(905,11363757335096324431892),(930,126033542186047456325828627),(938,37783433354950489835978772),(940,3547445),(942,38386604799000266578239517),(950,3547417),(975,124825649627337670324174870),(981,3137847),(984,3547447),(988,1148557009912398040),(996,11990861078954968186946),(1008,3481929),(1022,4612077878327770497053),(1026,2039860),(1028,38386604776479519527919636),(1042,1842008535035191302),(1051,38388006967746293205008422),(1067,3481969),(1077,9335174029560744943764),(1087,136903425425472),(1100,16913473660),(1125,4686035996358532931639),(1130,3210116313280722427957),(1155,31133049971391631775154196),(1186,14093884491596093415511),(1196,14093884498193834369118),(1211,13577312605488242360365),(1247,2031681),(1263,314473646385412919117069566022),(1327,3416445),(1332,32039153918684608174850087),(1337,1396149973036736534),(1343,3383679),(1352,1153060609405583580),(1366,9445854497302006997205),(1372,38386604889075008240279605),(1383,9003024534998502449353),(1394,3023207),(1398,262470492037476332793191841836),(1417,3383655),(1422,574473699433001609407595872390),(1435,136902620020790),(1443,12885696576),(1448,3468402264857574031380),(1449,4685864854622742945823),(1454,623995533130310267332200112324),(1455,1387141674270367780),(1478,1396185707164639263),(1484,136901411995702),(1507,1062184593451192378466970550292),(1529,1144030859423809591),(1533,17046683713),(1542,26297162157928486757777430),(1543,12214345782),(1552,1153045214430691423),(1553,1573008),(1584,1720444884026351671),(1589,227056332455986),(1591,309519165997544756919495245870),(1617,9408961008055680303320),(1640,9445872513900143747292),(1652,1148557007496159389),(1672,1540278906820018231),(1682,11437553330685716389941),(1697,9187491975735597891741),(1708,15033172033),(1709,1139534415614607388),(1726,139653010145345),(1734,99136086636478846428848196),(1744,15033958464),(1746,4686022490505305563183),(1750,1139528367697477686),(1763,9445818456959310536905),(1767,31133234447846165530992660),(1773,12618036865013211799574),(1785,2576128491667288936085707345477676),(1800,2150173130585465956269840052797468),(1801,9187564039927376838801),(1808,633901773527669425848832401608),(1810,14093884498193834369086),(1840,5152356030023180206816579912515638),(1851,75263934301249864528281684),(1880,9408961008055076266200),(1897,117108525670534),(1903,136905304703030),(1907,2039991),(1910,436896998315450421),(1917,14362001473)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2540097 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x1c008c03d1329 0xac00280090062 0x3892003c0091dce 0xc63028a7f0462) (w 0x318436d850918dd 0x29fc43e8959128a 0x3694111879b0eb2 0xce35b86050412)) (q (w 0xa2003c129000d 0x78c26d803583da 0xc0cc801f0906 0xac00488990e56) (w 0x36b43ae817e806f 0x3ac4334866d0212 0x66424181ed01a6 0x2439586790006))) (q (q (w 0x24015889904f6 0x247738007006e 0xa140528032806f 0x19f4758899b00ce) (w 0xe64b18001131e 0x82401c87fd130d 0x7b401e898912c6 0x16400484830006)) (q (w 0xac003802506a2 0x2bb2003c129006e 0xa0c0b0885b00e2 0x12f425686d704ee) (w 0x373c46a8c0d178e 0xcac20c8209019e 0x7e445b402b8b2a 0x262a003c007004e)))) (q (q (q (w 0x664000803d003a 0x36846748898803b 0xc0048007003a 0x13a43968028803b) (w 0x12040008a1d131e 0x1ee4016899a8053 0xf44c5899912c6 0x7b477384810052)) (q (w 0x21fc0048007003a 0xc00481990016 0xce200ec0090022 0x7bc0c440298002) (w 0x72016c1c500d6 0x7600e8d590266 0xdf4342867516b9 0xde240867d062a))) (q (q (w 0xb201ccc210299 0x350c20a856100ae 0x2a44091853f09d6 0x2bc0b486690cda) (w 0x138c01a8e210092 0x3b4c23f84410e56 0x2444c800710d6 0x4fc130402d803a)) (q (w 0x3c0bf81a900f2 0x3b9c2ca896b0026 0x4e4f081e31382 0x5fc349803912d5) (w 0x120c0f687b90d66 0xa3427186790026 0x1cac00380010a4e 0x278400e889903c6))))) (q (q (q (q (w 0x240cc800b005a 0xe7c3e440138006 0x1adc6c6863900ee 0x140c2ca832b0c0a) (w 0x1f6c43883cd0a12 0x384436e401d90a2 0x21c400e83e9005e 0x165419586b70062)) (q (w 0xb61e685090a06 0x9d2017c027168d 0xdc1bc8b1d067e 0x418a80b900b6) (w 0x182018c48103da 0x4cc017c009005e 0x3545728070806b 0xfa40b340378b2a))) (q (q (w 0xd841af87cf040e 0xb740728825021a 0x29cc028871316be 0x1d6452f87e110ae) (w 0x200c40387b10eda 0x33c19a845d1016 0xe62ca832b04fa 0xd601780351ab1)) (q (w 0xfe38f80ff1845 0x26444c2802d1336 0x4c07e807b007a 0x2423f85270862) (w 0x19c003803509ba 0x944b18005045e 0x27e2012c009007a 0xc4f68089007e)))) (q (q (q (w 0x1374004847f0002 0xb60098007006a 0x23ac47c81c51d61 0x47404880890cfa) (w 0x1e7c438404188fe 0xda022c5c50442 0x149c02080170baa 0x114044822f00ce)) (q (w 0x474048832b0b2a 0x16540228039019e 0x33c11780670656 0x238c218811d0122) (w 0xf4016811d007a 0x4c0128009006a 0xad41568a68802f 0x240018190806f))) (q (q (w 0x172c4bb81648073 0x33442b857b0306 0x7443c8b1314fe 0x18142ca832b002a) (w 0x8ac1e685090a06 0x13d429b83e101f2 0x2fec29380fd079a 0x9413e803900ba)) (q (w 0x5c003843109ba 0x4c004803508fe 0x11fc01e84dd007e 0x2cdc0048007006a) (w 0x263a00ac009002e 0x5e0008963009a 0x6e505801b143d 0x47400d808911f1)))))) (q (q (q (q (q (w 0x4104802d019e 0x7b4758801704fa 0xc401e847f0cfa 0x5477380030d9e) (w 0x4c0048007006a 0x20dc10380368037 0x25c44bf8e6108be 0x9f400d897312ea)) (q (w 0xc401e8eb1002e 0x400181ed1dce 0x19f400986cf000e 0x54004803508fe) (w 0x140c097800c802b 0x28d2006c11d1196 0x11fc07e800d007e 0x4416b8a2109ba))) (q (q (w 0x5400189f31dbe 0x4c0048007006a 0x262c77689868023 0x247738b99007a) (w 0x277a00ac0050022 0x12f42c08df30662 0x37ca00bc6b70832 0x5c5a887550bb6)) (q (w 0xcc6d282770506 0x5200bc4190d6e 0x33c00c401b8266 0x12b425e8093023a) (w 0x6c6ac401d839e 0x9c4c34015802a 0x934015401b8022 0x8bc68880671006)))) (q (q (q (w 0x96056832b0832 0x14004807b1732 0x2477380130036 0x1600a80090086) (w 0x33c00b80551335 0x2604009800712c6 0x2b4000898f1322 0x54002803d1312)) (q (w 0x3b9c00d80030012 0xc77d80058012 0x1400883f2800f 0x7401289ca802f) (w 0x149c0008067181e 0x2400b80291dce 0x4c00280150022 0xb5c0d54007800e))) (q (q (w 0x1e6c63580188023 0x9bc067811d00ce 0x12f420c822f0412 0x1a009c1cf095a) (w 0x1400a80090022 0x1401d8008800b 0xc0cc8008800b 0x1ca439b8998800f)) (q (w 0x27440488dc8023 0x11244b1899b04e2 0x1ee4334866d0dda 0x2ab426d8ee7007a) (w 0x22640ec81e308fe 0x85c0038011005e 0x2372008c009000a 0x1c0200ac32b0c6a))))) (q (q (q (q (w 0x14341618b8d0f56 0x2b3c135860311ba 0x544c2840b0042 0x1a4c4cd89630d6e) (w 0x11fc5568eb10cda 0x9c4c3898f0cfa 0x44367802f0e6a 0x1410b80070002)) (q (w 0x1d1404d40118012 0x1ebc3d18303012a 0x2f1c10e89071006 0x86c06780ad1bb6) (w 0x261200ac4190412 0x266c3468015008e 0x1ff445b88dd16a6 0x1410b89630412))) (q (q (w 0x2604003800b003e 0x26440048001131e 0x3b9c0178011004e 0x3bb42a740018012) (w 0x439a87371316 0x1c00280090022 0x2ab426d8a908003 0x5240948d5a8023)) (q (w 0xc00785e70022 0x40048005042e 0x53c3d4400386a2 0x3e13e8d250d6e) (w 0x13740978e131155 0x19b4007812911a2 0x19f423f8aad1946 0x1c0048005042e)))) (q (q (q (w 0x22641f9800f8002 0xd400480010006 0x33446e382808007 0x11fc55684db0cd2) (w 0x2444c8005042e 0x120c3dc8bf28023 0x85c44c80111382 0x1c01a8009000a)) (q (w 0x39dc45f40118006 0x102c094853f001a 0x3c4ee89c10906 0x1431980030022) (w 0xd400480070002 0x247738001181e 0x2c13e8ab88007 0x4003811d11b6))) (q (q (w 0x4c120400f8006 0x1e6c3d18c6b178e 0x1064104826f019e 0x303c00582a1015a) (w 0x40038067001e 0xe0048ee70006 0x4a44ff800d12dd 0x431988990266)) (q (w 0x1400187350e52 0x46be8009000e 0x2400187350e3a 0x60048ee7000a) (w 0x26fc0114003900a 0x30002 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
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
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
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
  intro h12 h16 h20 h28 h44 h58 h59 h64 h79 h92 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2540097 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3716,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1225,Z4136,Z1225,Z1225⟩,Z2049,Z2804⟩,⟨⟨Z402,Z3881,Z402,Z402⟩,Z1516,Z2263,(R u121 Z2977 121)⟩,⟨⟨Z696,Z3986,Z696,Z696⟩,Z1726,Z2392,(R Z3237 u59 59)⟩,⟨⟨(R u92 Z1029 92),Z4065,(R u92 Z1029 92),(R u92 Z1029 92)⟩,(R u37 Z1879 37),Z2636,Z3495⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3764,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1310 u28 28) u58 58),Z4154,(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩,(R u57 Z2080 57),Z2842⟩,⟨⟨(R u12 Z463 12),Z3909,(R u12 Z463 12),(R u12 Z463 12)⟩,Z1546,(R u101 Z2320 101),(R u92 Z3085 92)⟩,⟨⟨(R u16 Z785 16),(R Z4017 u20 20),(R u16 Z785 16),(R u16 Z785 16)⟩,Z1761,(R Z2430 u79 79),Z3297⟩,⟨⟨(R u21 Z1080 21),Z4081,(R u21 Z1080 21),(R u21 Z1080 21)⟩,(R u37 Z1911 37),Z2678,Z3568⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3792,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u92 Z1375 92),Z2154,Z2887⟩,⟨⟨Z512,Z3951,Z512,Z512⟩,Z1571,Z2348,(R u121 Z3132 121)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),(R Z4033 u20 20),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1799,Z2488,Z3317⟩,⟨⟨(R u21 Z1140 21),Z4103,(R u21 Z1140 21),(R u21 Z1140 21)⟩,(R u37 Z1961 37),Z2696,Z3614⟩⟩,⟨⟨⟨Z183,Z3835,Z183,Z183⟩,(R u85 Z1475 85),Z2201,(R u121 Z2930 121)⟩,⟨⟨(R u16 (R u12 Z566 12) 16),(R Z3968 u79 79),(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,(R (R Z1628 u28 28) u64 64),Z2370,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z954,Z4049,Z954,Z954⟩,(R Z1843 u44 44),Z2586,Z3403⟩,⟨⟨Z1182,Z4120,Z1182,Z1182⟩,Z2011,Z2771,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3722,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u57 Z1239 57),Z4140,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2053,Z2813⟩,⟨⟨(R u1 Z408 1),Z3885,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1524,(R Z2274 u76 76),(R u121 Z2981 121)⟩,⟨⟨(R Z721 u80 80),Z3992,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1732,Z2399,Z3258⟩,⟨⟨Z1038,Z4069,Z1038,Z1038⟩,(R u101 Z1891 101),Z2643,Z3517⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3774,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u92 Z1325 92),Z4158,(R u92 Z1325 92),(R u92 Z1325 92)⟩,(R u121 Z2102 121),Z2852⟩,⟨⟨(R u12 Z473 12),(R Z3915 u60 60),(R u12 Z473 12),(R u12 Z473 12)⟩,Z1553,Z2330,(R u92 Z3093 92)⟩,⟨⟨(R u16 (R u12 Z789 12) 16),(R Z4021 u20 20),(R u16 (R u12 Z789 12) 16),(R u16 (R u12 Z789 12) 16)⟩,Z1771,(R u16 Z2439 16),Z3301⟩,⟨⟨(R u21 Z1086 21),Z4085,(R u21 Z1086 21),(R u21 Z1086 21)⟩,(R u101 Z1933 101),Z2682,Z3574⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3820,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u92 Z1429 92),Z2166,Z2906⟩,⟨⟨(R u12 Z519 12),Z3955,(R u12 Z519 12),(R u12 Z519 12)⟩,Z1583,Z2353,(R u121 Z3144 121)⟩,⟨⟨Z903,Z4037,Z903,Z903⟩,Z1811,Z2537,Z3322⟩,⟨⟨(R u21 Z1144 21),Z4107,(R u21 Z1144 21),(R u21 Z1144 21)⟩,(R u37 Z1972 37),(R u37 (R u21 Z2720 21) 37),Z3635⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3854,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1487 85),Z2219,(R u121 Z2935 121)⟩,⟨⟨(R Z640 u5 5),(R Z3972 u79 79),(R Z640 u5 5),(R Z640 u5 5)⟩,Z1659,Z2374,Z3205⟩,⟨⟨Z968,Z4053,Z968,Z968⟩,Z1848,Z2591,Z3436⟩,⟨⟨(R Z1203 u20 20),Z4124,(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2023,Z2791,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3747,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 Z1251 57),Z4144,(R u57 Z1251 57),(R u57 Z1251 57)⟩,Z2057,Z2824⟩,⟨⟨(R u65 Z440 65),(R Z3900 u20 20),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1536,(R u37 Z2287 37),(R u121 Z3028 121)⟩,⟨⟨(R u16 Z734 16),Z4000,(R u16 Z734 16),(R u16 Z734 16)⟩,Z1749,Z2406,Z3262⟩,⟨⟨(R u85 Z1062 85),Z4073,(R u85 Z1062 85),(R u85 Z1062 85)⟩,(R u101 Z1896 101),Z2648,Z3524⟩⟩,⟨⟨⟨Z88,Z3780,Z88,Z88⟩,⟨Z1358,(R Z4162 u60 60),Z1358,Z1358⟩,Z2117,Z2858⟩,⟨⟨Z479,(R Z3943 u20 20),Z479,Z479⟩,Z1559,Z2339,(R u92 Z3098 92)⟩,⟨⟨(R u16 (R u12 Z795 12) 16),(R Z4025 u20 20),(R u16 (R u12 Z795 12) 16),(R u16 (R u12 Z795 12) 16)⟩,Z1782,Z2469,Z3305⟩,⟨⟨(R u85 Z1108 85),Z4090,(R u85 Z1108 85),(R u85 Z1108 85)⟩,(R u101 Z1937 101),Z2686,Z3579⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3826,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u92 Z1438 92),Z2170,Z2911⟩,⟨⟨Z525,Z3960,Z525,Z525⟩,Z1597,Z2359,Z3166⟩,⟨⟨Z924,Z4041,Z924,Z924⟩,Z1818,Z2554,Z3331⟩,⟨⟨(R u85 Z1159 85),(R Z4111 u60 60),(R u85 Z1159 85),(R u85 Z1159 85)⟩,(R u101 Z1986 101),(R u101 (R u85 Z2746 85) 101),Z3642⟩⟩,⟨⟨⟨Z289,Z3873,Z289,Z289⟩,Z1500,Z2250,(R u121 Z2940 121)⟩,⟨⟨Z651,(R Z3976 u79 79),Z651,Z651⟩,(R u37 (R u1 Z1678 1) 37),Z2379,Z3209⟩,⟨⟨Z980,Z4057,Z980,Z980⟩,Z1856,Z2598,Z3445⟩,⟨⟨Z1215,Z4128,Z1215,Z1215⟩,Z2030,Z2795,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3756,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1288,Z4150,Z1288,Z1288⟩,(R u57 Z2067 57),Z2838⟩,⟨⟨(R u65 Z449 65),Z3904,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1541,(R u101 Z2311 101),(R u121 Z3038 121)⟩,⟨⟨(R u16 Z781 16),(R Z4011 u60 60),(R u16 Z781 16),(R u16 Z781 16)⟩,Z1754,Z2414,Z3293⟩,⟨⟨(R u85 Z1069 85),Z4077,(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R u37 Z1906 37),Z2674,Z3546⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3786,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1366 u28 28) u59 59),(R Z4166 u60 60),(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩,(R (R Z2140 u44 44) u58 58),(R Z2880 u64 64)⟩,⟨⟨Z504,Z3947,Z504,Z504⟩,Z1565,Z2343,(R u57 Z3111 57)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4029 u20 20),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1788,(R Z2484 u80 80),Z3309⟩,⟨⟨Z1128,(R Z4098 u60 60),Z1128,Z1128⟩,Z1957,Z2690,Z3602⟩⟩,⟨⟨⟨Z174,Z3830,Z174,Z174⟩,(R u92 (R Z1445 u76 76) 92),(R (R Z2193 u44 44) u59 59),(R u57 Z2926 57)⟩,⟨⟨Z532,(R Z3964 u79 79),Z532,Z532⟩,Z1608,Z2366,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z930,Z4045,Z930,Z930⟩,(R Z1839 u44 44),(R Z2563 u58 58),Z3339⟩,⟨⟨(R u85 Z1169 85),Z4116,(R u85 Z1169 85),(R u85 Z1169 85)⟩,(R u101 Z1996 101),Z2766,Z3651⟩⟩,⟨⟨⟨(R (R Z352 u69 69) u79 79),Z3877,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1511,Z2255,(R u121 Z2973 121)⟩,⟨⟨(R Z669 u69 69),(R Z3980 u79 79),(R Z669 u69 69),(R Z669 u69 69)⟩,(R u101 (R u65 Z1704 65) 101),Z2387,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u92 Z1020 92),Z4061,(R u92 Z1020 92),(R u92 Z1020 92)⟩,Z1868,(R Z2618 u59 59),Z3470⟩,⟨⟨Z1220,Z4132,Z1220,Z1220⟩,Z2045,Z2799,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3718,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1226,Z4137,Z1226,Z1226⟩,Z2050,Z2806⟩,⟨⟨(R Z403 u80 80),Z3882,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1518,Z2266,(R u121 Z2978 121)⟩,⟨⟨(R Z718 u80 80),Z3987,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1727,Z2394,Z3239⟩,⟨⟨(R u92 Z1030 92),Z4066,(R u92 Z1030 92),(R u92 Z1030 92)⟩,(R u37 (R Z1888 u5 5) 37),Z2639,Z3500⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3767,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1311 u28 28) u58 58),Z4155,(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩,(R u121 Z2093 121),Z2849⟩,⟨⟨Z469,Z3910,Z469,Z469⟩,Z1547,(R u101 Z2322 101),(R u92 Z3087 92)⟩,⟨⟨(R u16 Z786 16),(R Z4018 u20 20),(R u16 Z786 16),(R u16 Z786 16)⟩,Z1763,(R Z2432 u79 79),Z3298⟩,⟨⟨(R u21 Z1081 21),Z4082,(R u21 Z1081 21),(R u21 Z1081 21)⟩,(R u37 Z1913 37),Z2679,Z3569⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3810,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u92 Z1424 92),Z2158,Z2888⟩,⟨⟨(R u12 Z515 12),Z3952,(R u12 Z515 12),(R u12 Z515 12)⟩,Z1572,Z2349,(R u121 Z3137 121)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4034,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1800,(R u57 Z2490 57),Z3318⟩,⟨⟨(R u21 Z1141 21),Z4104,(R u21 Z1141 21),(R u21 Z1141 21)⟩,(R u37 Z1969 37),(R u37 (R u21 Z2710 21) 37),Z3615⟩⟩,⟨⟨⟨Z186,Z3839,Z186,Z186⟩,(R u85 Z1481 85),Z2215,(R u121 Z2931 121)⟩,⟨⟨(R u16 (R u12 Z570 12) 16),(R Z3969 u79 79),(R u16 (R u12 Z570 12) 16),(R u16 (R u12 Z570 12) 16)⟩,(R u92 Z1633 92),Z2371,Z3186⟩,⟨⟨Z956,Z4050,Z956,Z956⟩,(R Z1844 u44 44),Z2588,Z3410⟩,⟨⟨Z1191,(R Z4121 u60 60),Z1191,Z1191⟩,Z2016,Z2776,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3724,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u57 Z1242 57),Z4141,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2054,Z2814⟩,⟨⟨Z429,Z3886,Z429,Z429⟩,Z1529,(R u37 Z2278 37),(R u121 Z2982 121)⟩,⟨⟨(R Z723 u80 80),Z3994,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1734,Z2400,Z3259⟩,⟨⟨(R u21 Z1050 21),Z4070,(R u21 Z1050 21),(R u21 Z1050 21)⟩,(R u101 Z1892 101),Z2644,Z3519⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3775,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u92 Z1326 92),Z4159,(R u92 Z1326 92),(R u92 Z1326 92)⟩,(R u121 Z2106 121),Z2853⟩,⟨⟨(R u12 Z474 12),Z3917,(R u12 Z474 12),(R u12 Z474 12)⟩,Z1554,Z2332,(R u92 Z3094 92)⟩,⟨⟨(R u16 (R u12 Z790 12) 16),(R Z4022 u20 20),(R u16 (R u12 Z790 12) 16),(R u16 (R u12 Z790 12) 16)⟩,Z1773,(R u16 Z2450 16),Z3302⟩,⟨⟨(R u85 Z1103 85),Z4086,(R u85 Z1103 85),(R u85 Z1103 85)⟩,(R u101 Z1934 101),Z2683,Z3575⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3821,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u92 Z1431 92),Z2167,Z2907⟩,⟨⟨(R u12 Z520 12),Z3956,(R u12 Z520 12),(R u12 Z520 12)⟩,Z1586,Z2355,(R u121 Z3150 121)⟩,⟨⟨(R Z906 u20 20),Z4038,(R Z906 u20 20),(R Z906 u20 20)⟩,Z1813,Z2541,Z3325⟩,⟨⟨(R u21 Z1145 21),Z4108,(R u21 Z1145 21),(R u21 Z1145 21)⟩,(R u37 Z1974 37),(R u101 (R u85 Z2736 85) 101),Z3637⟩⟩,⟨⟨⟨Z284,Z3861,Z284,Z284⟩,(R u85 Z1488 85),Z2220,(R u121 Z2936 121)⟩,⟨⟨(R Z642 u5 5),(R Z3973 u79 79),(R Z642 u5 5),(R Z642 u5 5)⟩,(R u37 (R u1 Z1666 1) 37),Z2375,Z3206⟩,⟨⟨Z969,Z4054,Z969,Z969⟩,Z1849,Z2592,Z3437⟩,⟨⟨(R Z1205 u20 20),Z4125,(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2025,Z2792,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3749,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 Z1271 121),(R Z4145 u60 60),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2059,Z2829⟩,⟨⟨(R u65 Z441 65),Z3901,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1538,(R u37 Z2291 37),(R u121 Z3029 121)⟩,⟨⟨Z750,Z4004,Z750,Z750⟩,Z1750,Z2409,Z3263⟩,⟨⟨(R u85 Z1064 85),Z4074,(R u85 Z1064 85),(R u85 Z1064 85)⟩,(R u101 Z1898 101),Z2650,Z3525⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3782,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1363 u28 28) u59 59),Z4163,(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩,Z2124,Z2859⟩,⟨⟨Z492,Z3944,Z492,Z492⟩,Z1560,Z2340,Z3099⟩,⟨⟨(R u16 (R u12 Z796 12) 16),(R Z4026 u20 20),(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,Z1783,Z2478,Z3306⟩,⟨⟨(R u85 Z1109 85),Z4092,(R u85 Z1109 85),(R u85 Z1109 85)⟩,(R u101 Z1938 101),Z2687,Z3589⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3827,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u92 (R Z1441 u76 76) 92),Z2181,(R u57 Z2923 57)⟩,⟨⟨Z528,(R Z3961 u79 79),Z528,Z528⟩,(R Z1600 u79 79),Z2361,Z3167⟩,⟨⟨Z925,Z4042,Z925,Z925⟩,Z1819,Z2557,Z3333⟩,⟨⟨(R u85 Z1166 85),Z4113,(R u85 Z1166 85),(R u85 Z1166 85)⟩,(R u101 Z1987 101),Z2753,Z3644⟩⟩,⟨⟨⟨Z293,Z3874,Z293,Z293⟩,Z1501,Z2251,(R u121 Z2941 121)⟩,⟨⟨(R (R Z665 u69 69) u79 79),(R Z3977 u79 79),(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,(R u101 (R u65 Z1692 65) 101),Z2381,Z3210⟩,⟨⟨Z981,Z4058,Z981,Z981⟩,Z1865,Z2604,Z3449⟩,⟨⟨Z1216,Z4129,Z1216,Z1216⟩,Z2033,Z2796,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3758,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1293,(R Z4151 u60 60),Z1293,Z1293⟩,(R u57 Z2070 57),Z2839⟩,⟨⟨(R u65 Z450 65),Z3906,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1542,(R u101 Z2313 101),(R u121 Z3039 121)⟩,⟨⟨(R u16 (R u12 Z782 12) 16),(R Z4012 u60 60),(R u16 (R u12 Z782 12) 16),(R u16 (R u12 Z782 12) 16)⟩,Z1755,Z2416,Z3294⟩,⟨⟨(R u85 Z1073 85),Z4078,(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R u37 Z1907 37),Z2675,Z3563⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3787,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u92 Z1369 92),Z4167,(R u92 Z1369 92),(R u92 Z1369 92)⟩,(R (R Z2141 u44 44) u58 58),(R Z2881 u64 64)⟩,⟨⟨Z505,Z3948,Z505,Z505⟩,Z1566,Z2345,(R u57 Z3112 57)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4030 u20 20),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1796,(R Z2485 u80 80),Z3310⟩,⟨⟨(R u21 Z1130 21),Z4099,(R u21 Z1130 21),(R u21 Z1130 21)⟩,Z1958,Z2691,Z3608⟩⟩,⟨⟨⟨Z177,Z3831,Z177,Z177⟩,(R u21 Z1449 21),(R (R Z2194 u44 44) u59 59),(R u57 Z2927 57)⟩,⟨⟨Z554,(R Z3965 u79 79),Z554,Z554⟩,(R u16 Z1609 16),Z2367,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z932,Z4046,Z932,Z932⟩,(R Z1840 u44 44),(R Z2565 u58 58),Z3341⟩,⟨⟨(R u85 Z1170 85),Z4117,(R u85 Z1170 85),(R u85 Z1170 85)⟩,(R u101 Z1997 101),Z2767,Z3652⟩⟩,⟨⟨⟨Z353,Z3878,Z353,Z353⟩,Z1512,Z2257,(R u121 Z2974 121)⟩,⟨⟨(R (R Z670 u69 69) u79 79),(R Z3981 u20 20),(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,Z1712,Z2388,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u92 Z1023 92),(R Z4062 u60 60),(R u92 Z1023 92),(R u92 Z1023 92)⟩,Z1869,(R Z2619 u59 59),Z3473⟩,⟨⟨Z1221,Z4133,Z1221,Z1221⟩,Z2046,Z2800,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1227,(R Z4138 u60 60),Z1227,Z1227⟩,Z2051,Z2811⟩,⟨⟨(R Z404 u80 80),Z3883,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1519,(R Z2271 u76 76),(R u121 Z2979 121)⟩,⟨⟨(R Z719 u80 80),Z3988,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1728,Z2395,Z3245⟩,⟨⟨(R u92 Z1032 92),Z4067,(R u92 Z1032 92),(R u92 Z1032 92)⟩,(R u101 Z1889 101),Z2641,Z3501⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3769,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z4156 u60 60),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R u121 Z2096 121),Z2850⟩,⟨⟨(R u12 Z471 12),Z3911,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1549,Z2325,(R u92 Z3088 92)⟩,⟨⟨(R u16 Z787 16),(R Z4019 u20 20),(R u16 Z787 16),(R u16 Z787 16)⟩,Z1765,(R Z2434 u79 79),Z3299⟩,⟨⟨(R u21 Z1083 21),Z4083,(R u21 Z1083 21),(R u21 Z1083 21)⟩,(R u37 Z1915 37),Z2680,Z3570⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3816,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u92 Z1425 92),Z2164,Z2893⟩,⟨⟨(R u12 Z516 12),Z3953,(R u12 Z516 12),(R u12 Z516 12)⟩,Z1573,Z2351,(R u121 Z3138 121)⟩,⟨⟨Z883,Z4035,Z883,Z883⟩,Z1801,Z2511,Z3319⟩,⟨⟨(R u21 Z1142 21),Z4105,(R u21 Z1142 21),(R u21 Z1142 21)⟩,(R u37 Z1970 37),(R u37 (R u21 Z2716 21) 37),Z3619⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3840,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u85 Z1482 85),Z2217,(R u121 Z2932 121)⟩,⟨⟨(R u16 (R u12 Z576 12) 16),(R Z3970 u79 79),(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,(R u92 Z1639 92),Z2372,Z3187⟩,⟨⟨(R Z957 u20 20),Z4051,(R Z957 u20 20),(R Z957 u20 20)⟩,Z1845,Z2589,Z3432⟩,⟨⟨Z1197,Z4122,Z1197,Z1197⟩,Z2017,Z2777,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3742,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u57 Z1245 57),Z4142,(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2055,Z2815⟩,⟨⟨(R u65 Z434 65),Z3896,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1530,(R u37 Z2281 37),(R u121 Z3026 121)⟩,⟨⟨(R u16 Z725 16),Z3996,(R u16 Z725 16),(R u16 Z725 16)⟩,Z1735,Z2401,Z3260⟩,⟨⟨(R u21 (R Z1059 u5 5) 21),Z4071,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R u101 Z1894 101),Z2645,Z3521⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3776,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1339,Z4160,Z1339,Z1339⟩,(R u121 Z2109 121),Z2855⟩,⟨⟨(R u12 Z475 12),(R Z3940 u79 79),(R u12 Z475 12),(R u12 Z475 12)⟩,Z1557,Z2335,(R u92 Z3096 92)⟩,⟨⟨(R u16 Z792 16),(R Z4023 u20 20),(R u16 Z792 16),(R u16 Z792 16)⟩,Z1774,(R (R Z2456 u44 44) u64 64),Z3303⟩,⟨⟨(R u85 Z1106 85),Z4087,(R u85 Z1106 85),(R u85 Z1106 85)⟩,(R u101 Z1935 101),Z2684,Z3577⟩⟩,⟨⟨⟨Z141,Z3823,Z141,Z141⟩,(R u92 Z1433 92),Z2168,Z2908⟩,⟨⟨(R u12 Z521 12),Z3957,(R u12 Z521 12),(R u12 Z521 12)⟩,Z1588,Z2356,Z3155⟩,⟨⟨Z920,Z4039,Z920,Z920⟩,Z1814,Z2548,Z3327⟩,⟨⟨Z1154,Z4109,Z1154,Z1154⟩,Z1983,(R u101 (R u85 Z2742 85) 101),Z3639⟩⟩,⟨⟨⟨Z287,Z3866,Z287,Z287⟩,(R u85 Z1490 85),Z2221,(R u121 Z2937 121)⟩,⟨⟨(R Z643 u5 5),(R Z3974 u79 79),(R Z643 u5 5),(R Z643 u5 5)⟩,(R u37 (R u1 Z1672 1) 37),Z2377,Z3207⟩,⟨⟨Z971,Z4055,Z971,Z971⟩,Z1851,Z2593,Z3439⟩,⟨⟨Z1213,Z4126,Z1213,Z1213⟩,Z2028,Z2793,Z3668⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3752,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u121 Z1280 121),Z4147,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2060,Z2832⟩,⟨⟨(R u65 Z443 65),Z3902,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1539,(R u101 Z2304 101),(R u121 Z3036 121)⟩,⟨⟨(R u16 (R u12 Z778 12) 16),Z4008,(R u16 (R u12 Z778 12) 16),(R u16 (R u12 Z778 12) 16)⟩,Z1752,Z2411,Z3291⟩,⟨⟨(R u85 Z1066 85),Z4075,(R u85 Z1066 85),(R u85 Z1066 85)⟩,(R u101 (R Z1904 u69 69) 101),Z2653,Z3540⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3783,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1364 u28 28) u59 59),Z4164,(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩,Z2135,Z2862⟩,⟨⟨Z495,Z3945,Z495,Z495⟩,Z1562,Z2341,Z3105⟩,⟨⟨(R u16 Z801 16),(R Z4027 u20 20),(R u16 Z801 16),(R u16 Z801 16)⟩,Z1785,Z2482,Z3307⟩,⟨⟨(R u85 Z1111 85),Z4095,(R u85 Z1111 85),(R u85 Z1111 85)⟩,(R u101 Z1939 101),Z2688,Z3591⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3828,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u92 (R Z1443 u76 76) 92),Z2188,(R u57 Z2924 57)⟩,⟨⟨Z530,(R Z3962 u79 79),Z530,Z530⟩,(R Z1605 u79 79),Z2362,Z3168⟩,⟨⟨Z927,Z4043,Z927,Z927⟩,Z1822,Z2560,Z3335⟩,⟨⟨(R u85 Z1167 85),Z4114,(R u85 Z1167 85),(R u85 Z1167 85)⟩,(R u101 Z1988 101),Z2764,Z3645⟩⟩,⟨⟨⟨Z333,Z3875,Z333,Z333⟩,Z1504,Z2252,(R u121 Z2942 121)⟩,⟨⟨(R (R Z666 u69 69) u79 79),(R (R Z3978 u60 60) u79 79),(R (R Z666 u69 69) u79 79),(R (R Z666 u69 69) u79 79)⟩,(R u101 (R u65 Z1698 65) 101),Z2382,Z3211⟩,⟨⟨Z983,Z4059,Z983,Z983⟩,Z1866,(R Z2615 u59 59),Z3456⟩,⟨⟨Z1217,(R Z4130 u60 60),Z1217,Z1217⟩,Z2042,Z2797,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3759,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1296,Z4152,Z1296,Z1296⟩,(R u57 Z2074 57),Z2840⟩,⟨⟨Z459,Z3907,Z459,Z459⟩,Z1544,(R u101 Z2316 101),(R u121 Z3040 121)⟩,⟨⟨(R u16 (R u12 Z783 12) 16),Z4014,(R u16 (R u12 Z783 12) 16),(R u16 (R u12 Z783 12) 16)⟩,Z1758,Z2420,Z3295⟩,⟨⟨(R u85 (R Z1075 u69 69) 85),Z4079,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,(R u37 Z1908 37),Z2676,Z3564⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3789,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u92 Z1372 92),(R Z2142 u58 58),(R Z2884 u64 64)⟩,⟨⟨(R Z506 u76 76),Z3949,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1569,Z2346,(R u57 Z3117 57)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R (R Z4031 u20 20) u60 60),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1797,(R Z2486 u80 80),Z3312⟩,⟨⟨(R u21 Z1131 21),Z4100,(R u21 Z1131 21),(R u21 Z1131 21)⟩,(R u37 Z1959 37),Z2692,Z3610⟩⟩,⟨⟨⟨Z179,Z3832,Z179,Z179⟩,(R u21 Z1461 21),(R (R Z2195 u44 44) u59 59),(R u57 Z2928 57)⟩,⟨⟨Z558,(R Z3966 u79 79),Z558,Z558⟩,(R u16 Z1614 16),Z2368,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z934,(R Z4047 u60 60),Z934,Z934⟩,Z1841,(R Z2567 u58 58),Z3353⟩,⟨⟨(R u85 Z1171 85),Z4118,(R u85 Z1171 85),(R u85 Z1171 85)⟩,(R u101 Z1998 101),Z2768,Z3653⟩⟩,⟨⟨⟨(R Z400 u80 80),Z3879,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1513,Z2260,(R u121 Z2975 121)⟩,⟨⟨Z671,(R Z3982 u20 20),Z671,Z671⟩,Z1723,Z2389,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u92 Z1026 92),Z4063,(R u92 Z1026 92),(R u92 Z1026 92)⟩,Z1870,Z2626,Z3488⟩,⟨⟨Z1222,Z4134,Z1222,Z1222⟩,Z2047,Z2802,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3721,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1228,Z4139,Z1228,Z1228⟩,Z2052,Z2812⟩,⟨⟨(R Z405 u80 80),Z3884,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1521,(R Z2273 u76 76),(R u121 Z2980 121)⟩,⟨⟨(R Z720 u80 80),Z3991,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1729,Z2398,Z3257⟩,⟨⟨(R u92 Z1033 92),Z4068,(R u92 Z1033 92),(R u92 Z1033 92)⟩,(R u101 Z1890 101),Z2642,Z3505⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3773,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1314 u28 28) u58 58),(R Z4157 u60 60),(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩,(R u121 Z2100 121),Z2851⟩,⟨⟨(R u12 Z472 12),Z3913,(R u12 Z472 12),(R u12 Z472 12)⟩,Z1552,Z2329,(R u92 Z3091 92)⟩,⟨⟨(R u16 (R u12 Z788 12) 16),(R Z4020 u20 20),(R u16 (R u12 Z788 12) 16),(R u16 (R u12 Z788 12) 16)⟩,Z1770,Z2435,Z3300⟩,⟨⟨(R u21 Z1085 21),Z4084,(R u21 Z1085 21),(R u21 Z1085 21)⟩,(R u101 Z1932 101),Z2681,Z3572⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3818,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u92 Z1427 92),Z2165,Z2899⟩,⟨⟨(R u12 Z518 12),Z3954,(R u12 Z518 12),(R u12 Z518 12)⟩,Z1577,Z2352,(R u121 Z3143 121)⟩,⟨⟨Z901,Z4036,Z901,Z901⟩,Z1808,(R u121 Z2516 121),Z3321⟩,⟨⟨(R u21 Z1143 21),Z4106,(R u21 Z1143 21),(R u21 Z1143 21)⟩,(R u37 Z1971 37),(R u37 (R u21 Z2719 21) 37),Z3620⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3841,(R Z191 u76 76),(R Z191 u76 76)⟩,(R u85 Z1484 85),Z2218,(R u121 Z2933 121)⟩,⟨⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R Z3971 u79 79),(R (R (R u12 Z589 12) u28 28) u44 44),(R (R (R u12 Z589 12) u28 28) u44 44)⟩,(R Z1656 u80 80),Z2373,Z3198⟩,⟨⟨(R Z959 u20 20),Z4052,(R Z959 u20 20),(R Z959 u20 20)⟩,Z1846,Z2590,Z3433⟩,⟨⟨Z1202,Z4123,Z1202,Z1202⟩,Z2019,Z2790,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3746,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u57 Z1248 57),Z4143,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2056,Z2823⟩,⟨⟨(R u65 Z437 65),(R Z3897 u79 79),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1533,(R u37 Z2284 37),(R u121 Z3027 121)⟩,⟨⟨(R u16 Z727 16),Z3998,(R u16 Z727 16),(R u16 Z727 16)⟩,Z1737,Z2402,Z3261⟩,⟨⟨(R u85 Z1060 85),Z4072,(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R u101 Z1895 101),Z2647,Z3522⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3778,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1341,Z4161,Z1341,Z1341⟩,Z2112,Z2856⟩,⟨⟨Z478,Z3942,Z478,Z478⟩,Z1558,Z2336,(R u92 Z3097 92)⟩,⟨⟨(R u16 (R u12 Z794 12) 16),(R Z4024 u20 20),(R u16 (R u12 Z794 12) 16),(R u16 (R u12 Z794 12) 16)⟩,Z1775,Z2466,Z3304⟩,⟨⟨(R u85 Z1107 85),Z4089,(R u85 Z1107 85),(R u85 Z1107 85)⟩,(R u101 Z1936 101),Z2685,Z3578⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3825,(R u12 Z150 12),(R u12 Z150 12)⟩,(R u92 Z1435 92),Z2169,Z2910⟩,⟨⟨(R u12 Z522 12),(R Z3958 u60 60),(R u12 Z522 12),(R u12 Z522 12)⟩,Z1592,Z2358,Z3158⟩,⟨⟨Z922,Z4040,Z922,Z922⟩,Z1817,Z2551,Z3328⟩,⟨⟨(R u85 Z1156 85),Z4110,(R u85 Z1156 85),(R u85 Z1156 85)⟩,(R u101 Z1985 101),(R u101 (R u85 Z2745 85) 101),Z3641⟩⟩,⟨⟨⟨Z288,Z3868,Z288,Z288⟩,(R u85 Z1493 85),Z2222,(R u121 Z2939 121)⟩,⟨⟨(R Z644 u5 5),(R Z3975 u79 79),(R Z644 u5 5),(R Z644 u5 5)⟩,(R u37 (R u1 Z1677 1) 37),Z2378,Z3208⟩,⟨⟨Z972,Z4056,Z972,Z972⟩,Z1855,Z2594,Z3443⟩,⟨⟨Z1214,Z4127,Z1214,Z1214⟩,Z2029,Z2794,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3753,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1282,Z4149,Z1282,Z1282⟩,Z2064,Z2837⟩,⟨⟨(R u65 Z446 65),Z3903,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1540,(R u101 Z2310 101),(R u121 Z3037 121)⟩,⟨⟨(R u16 Z780 16),Z4010,(R u16 Z780 16),(R u16 Z780 16)⟩,Z1753,Z2413,Z3292⟩,⟨⟨(R u85 Z1068 85),(R Z4076 u60 60),(R u85 Z1068 85),(R u85 Z1068 85)⟩,Z1905,Z2659,Z3545⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3784,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1365 u28 28) u59 59),(R Z4165 u60 60),(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩,(R (R Z2138 u44 44) u58 58),Z2863⟩,⟨⟨Z503,Z3946,Z503,Z503⟩,Z1563,Z2342,(R u57 Z3106 57)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4028 u20 20),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1787,(R Z2483 u80 80),Z3308⟩,⟨⟨(R u85 Z1112 85),(R Z4097 u60 60),(R u85 Z1112 85),(R u85 Z1112 85)⟩,(R u101 Z1941 101),Z2689,Z3598⟩⟩,⟨⟨⟨Z173,Z3829,Z173,Z173⟩,(R u92 (R Z1444 u76 76) 92),(R (R Z2191 u44 44) u59 59),(R u57 Z2925 57)⟩,⟨⟨Z531,(R (R Z3963 u20 20) u79 79),Z531,Z531⟩,Z1606,Z2365,Z3178⟩,⟨⟨Z929,Z4044,Z929,Z929⟩,Z1828,(R Z2562 u58 58),Z3337⟩,⟨⟨(R u85 Z1168 85),Z4115,(R u85 Z1168 85),(R u85 Z1168 85)⟩,(R u101 Z1995 101),Z2765,Z3649⟩⟩,⟨⟨⟨Z336,Z3876,Z336,Z336⟩,Z1507,Z2254,(R u121 Z2945 121)⟩,⟨⟨(R (R Z668 u69 69) u79 79),(R Z3979 u79 79),(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,(R u101 (R u65 Z1703 65) 101),Z2383,Z3227⟩,⟨⟨(R u92 Z1017 92),Z4060,(R u92 Z1017 92),(R u92 Z1017 92)⟩,Z1867,(R Z2616 u59 59),Z3465⟩,⟨⟨Z1219,Z4131,Z1219,Z1219⟩,Z2043,Z2798,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3763,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1305,Z4153,Z1305,Z1305⟩,(R u57 Z2076 57),Z2841⟩,⟨⟨(R u12 Z462 12),Z3908,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1545,(R u101 Z2317 101),(R u121 Z3041 121)⟩,⟨⟨(R u16 (R u12 Z784 12) 16),Z4016,(R u16 (R u12 Z784 12) 16),(R u16 (R u12 Z784 12) 16)⟩,Z1760,Z2425,Z3296⟩,⟨⟨(R u21 Z1077 21),Z4080,(R u21 Z1077 21),(R u21 Z1077 21)⟩,(R u37 Z1910 37),Z2677,Z3566⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3791,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u92 Z1373 92),(R (R Z2143 u44 44) u58 58),(R Z2885 u64 64)⟩,⟨⟨(R Z509 u76 76),Z3950,(R Z509 u76 76),(R Z509 u76 76)⟩,Z1570,Z2347,(R u57 Z3118 57)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4032 u20 20),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1798,(R Z2487 u80 80),Z3314⟩,⟨⟨(R u21 Z1133 21),Z4101,(R u21 Z1133 21),(R u21 Z1133 21)⟩,(R u37 Z1960 37),Z2693,Z3613⟩⟩,⟨⟨⟨Z180,Z3833,Z180,Z180⟩,Z1470,(R Z2196 u59 59),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z3967 u79 79),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,(R u16 Z1620 16),Z2369,(R Z3183 u58 58)⟩,⟨⟨Z936,Z4048,Z936,Z936⟩,(R Z1842 u44 44),Z2579,Z3375⟩,⟨⟨Z1180,Z4119,Z1180,Z1180⟩,(R u101 Z2000 101),Z2770,Z3654⟩⟩,⟨⟨⟨(R Z401 u80 80),Z3880,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1515,Z2261,(R u121 Z2976 121)⟩,⟨⟨(R u16 Z687 16),Z3984,(R u16 Z687 16),(R u16 Z687 16)⟩,Z1724,Z2390,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z1027,Z4064,Z1027,Z1027⟩,(R u37 Z1875 37),Z2630,Z3491⟩,⟨⟨Z1223,Z4135,Z1223,Z1223⟩,Z2048,Z2803,Z3715⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
