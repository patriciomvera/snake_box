import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2612791 : Store4 := (node (node (node (node (node (lf 57349) (lf 7315365933) (lf 5704933395) (lf 3522833)) (node (lf 13892706439) (lf 99517816152213) (lf 123709890978005) (lf 3227975)) (node (lf 118209782161559) (lf 16980091053) (lf 1099008066618687652) (lf 3473791)) (node (lf 1297071879269580816) (lf 1777863) (lf 8523849851) (lf 1297071879269580816))) (node (node (lf 11074117765) (lf 12819243183) (lf 9003002018649834406084) (lf 3293467)) (node (lf 5570224147) (lf 101717107859607) (lf 9298167940976811344076) (lf 3424599)) (node (lf 1261025489527668744) (lf 12953575607) (lf 1040495) (lf 1261025489527668744)) (node (lf 15100813457) (lf 6241787981) (lf 1711436585126035516) (lf 15100813457))) (node (node (lf 13355901063) (lf 3288702993) (lf 9076770979996205891734) (lf 3326251)) (node (lf 117108257235091) (lf 105565532881048) (lf 15101321431) (lf 3514795)) (node (lf 1532059) (lf 1441187619047604256) (lf 1007715) (lf 1532059)) (node (lf 1368103) (lf 5436465223) (lf 9445881521099734106334) (lf 1368103))) (node (node (lf 1155085) (lf 3557187603) (lf 6241869851) (lf 3326269)) (node (lf 30238247673875) (lf 11658900734477227950124) (lf 1585320401457348688) (lf 3539313)) (node (lf 10403111055) (lf 1745093) (lf 2056403) (lf 10403111055)) (node (lf 162730271342600) (lf 6510223439) (lf 3195139) (lf 162730271342600)))) (node (node (node (lf 9798992004) (lf 12684992677) (lf 14698586323) (lf 3178773)) (node (lf 82209907429036952849072136) (lf 9002857885867424759972) (lf 14832853205) (lf 3260747)) (node (lf 12282159239) (lf 35738356211759) (lf 196819158614054) (lf 1179664)) (node (lf 1581217) (lf 1777873) (lf 8523833403) (lf 1581217))) (node (node (lf 1105927) (lf 11745419407) (lf 9003002017000365523092) (lf 3309861)) (node (lf 29138736029715) (lf 9076653869361651925158) (lf 53332690001999) (lf 3359067)) (node (lf 101715094446217) (lf 17114341567) (lf 8523735087) (lf 101715094446217)) (node (lf 123708011454617) (lf 7315628109) (lf 9445872513900345000124) (lf 123708011454617))) (node (node (lf 13745036271623) (lf 532529) (lf 14564384981) (lf 3473717)) (node (lf 10268876933) (lf 12819341499) (lf 140202699612375) (lf 3457383)) (node (lf 10805797013) (lf 141300197695665) (lf 811059) (lf 10805797013)) (node (lf 450599) (lf 7449731143) (lf 9445881518900173848766) (lf 450599))) (node (node (lf 11610988677) (lf 12550840499) (lf 14967070875) (lf 3309887)) (node (lf 47832447000599) (lf 12685107381) (lf 1585320401323032608) (lf 3219847)) (node (lf 14966546575) (lf 14295801989) (lf 1728691) (lf 14966546575)) (node (lf 483375) (lf 6510223377) (lf 3293443) (lf 483375)))) (node (node (node (lf 4630585349) (lf 15906218125) (lf 1744981) (lf 3375385)) (node (lf 114910844559501) (lf 9002857885867424645268) (lf 15101305045) (lf 3375445)) (node (lf 7896026202252887867526) (lf 69823216672815) (lf 8389500973) (lf 139650191573046)) (node (lf 15100813465) (lf 647245) (lf 17114816731) (lf 15100813465))) (node (node (lf 4765048839) (lf 16040452239) (lf 1540282755446358086) (lf 3457321)) (node (lf 46730922074117) (lf 9076653868811560468630) (lf 69825364418639) (lf 3211615)) (node (lf 7969822190145161576596) (lf 12819292335) (lf 16040706222) (lf 7969822190145161576596)) (node (lf 3557072901) (lf 14832738501) (lf 2089087) (lf 3557072901))) (node (node (lf 9739988966106397196292) (lf 106114751766673) (lf 14564384921) (lf 3408183)) (node (lf 117108257235077) (lf 68723839311931) (lf 14967038159) (lf 3309933)) (node (lf 14832328845) (lf 9445602264933595480224) (lf 2007267) (lf 14832328845)) (node (lf 3691307015) (lf 16040730831) (lf 141304358772929) (lf 3691307015))) (node (node (lf 1171471) (lf 12550824083) (lf 68725987057755) (lf 3408193)) (node (lf 10268893331) (lf 12953559221) (lf 9445746397716005191840) (lf 3441021)) (node (lf 999903581619568782) (lf 5839052807) (lf 16980549813) (lf 999903581619568782)) (node (lf 1532079) (lf 123709085573265) (lf 3449251) (lf 1532079)))) (node (node (node (lf 9463472261) (lf 4228243495) (lf 1531274456545656852) (lf 3490073)) (node (lf 7674638256168252850312) (lf 1396149973036711958) (lf 139103053717709) (lf 3490133)) (node (lf 10330320810210796666888) (lf 106115691405495) (lf 16980484269) (lf 1835104)) (node (lf 10805780625) (lf 1794255) (lf 68726792364093) (lf 10805780625))) (node (node (lf 10134610055) (lf 3288719377) (lf 12617996332616565440534) (lf 3195179)) (node (lf 10182981044251920580612) (lf 106115288703129) (lf 140202833862875) (lf 3408225)) (node (lf 1269787) (lf 1581121) (lf 202317522370608) (lf 1269787)) (node (lf 12148121765) (lf 14832738445) (lf 1720444884831944766) (lf 12148121765))) (node (node (lf 9731907717) (lf 105564995944592) (lf 15101272217) (lf 3522871)) (node (lf 14295670933) (lf 68723839311917) (lf 1843297) (lf 3408241)) (node (lf 990895282853200020) (lf 178125984538628) (lf 2023651) (lf 990895282853200020)) (node (lf 3288653833) (lf 16040845519) (lf 141304291655872) (lf 3288653833))) (node (node (lf 11745239183) (lf 1387141674136125476) (lf 68725987057741) (lf 3522881)) (node (lf 12282175639) (lf 16980123837) (lf 1859683) (lf 3359103)) (node (lf 35736342700049) (lf 14430036103) (lf 17114783959) (lf 35736342700049)) (node (lf 4094042157) (lf 15101206673) (lf 3178761) (lf 4094042157))))) (node (node (node (node (lf 155653) (lf 11879686309) (lf 6107619411) (lf 3358995)) (node (lf 13892968591) (lf 103916265447589) (lf 139103322218715) (lf 3162443)) (node (lf 12282159251) (lf 1564735) (lf 7449665575) (lf 3506559)) (node (lf 1297089473536073744) (lf 1630345) (lf 8389615707) (lf 1297089473536073744))) (node (node (lf 11074183301) (lf 11879702671) (lf 8117540287063797563540) (lf 3244321)) (node (lf 82814444134824463330082835) (lf 100617327796375) (lf 1826911) (lf 3473751)) (node (lf 101715094462613) (lf 140200686117047) (lf 909391) (lf 101715094462613)) (node (lf 15101075617) (lf 7315529805) (lf 139104127525053) (lf 15101075617))) (node (node (lf 13356032135) (lf 401453) (lf 9076798002144061472918) (lf 3375413)) (node (lf 12147925139) (lf 4228358203) (lf 140202833862863) (lf 3539297)) (node (lf 1794203) (lf 1441187618913386528) (lf 1007699) (lf 1794203)) (node (lf 3691372583) (lf 6376005711) (lf 9445881521099734106302) (lf 3691372583))) (node (node (lf 9731940485) (lf 3959873587) (lf 6376087635) (lf 3211583)) (node (lf 47830433718291) (lf 106115557187765) (lf 1585320401457348640) (lf 3252619)) (node (lf 12819062935) (lf 14295801989) (lf 2056371) (lf 12819062935)) (node (lf 162730942447624) (lf 53331750412305) (lf 3227907) (lf 162730942447624)))) (node (node (node (lf 1089541) (lf 11611185293) (lf 14295916691) (lf 3277077)) (node (lf 82209907429036952849055752) (lf 9002857885867424759956) (lf 16980353243) (lf 3293515)) (node (lf 14429642887) (lf 69823350956087) (lf 196819963920422) (lf 1245208)) (node (lf 1843361) (lf 1712265) (lf 17114833147) (lf 1843361))) (node (node (lf 2617319431) (lf 16040452263) (lf 9003002018649834291348) (lf 3375401)) (node (lf 46730922074131) (lf 9076653869361651925142) (lf 69825498701911) (lf 3391835)) (node (lf 119309428007049) (lf 12819325111) (lf 8523735087) (lf 119309428007049)) (node (lf 123708011454609) (lf 14832771277) (lf 9445872513899808129212) (lf 123708011454609))) (node (node (lf 1677795335) (lf 401425) (lf 119311441764505) (lf 3506485)) (node (lf 12147957909) (lf 9224227824150620029082) (lf 14967070935) (lf 3506535)) (node (lf 14832378011) (lf 141300197695649) (lf 679987) (lf 14832378011)) (node (lf 319495) (lf 7449862223) (lf 9408965512754617893054) (lf 319495))) (node (node (lf 13758472325) (lf 12148170899) (lf 9224371956933029675162) (lf 3326271)) (node (lf 47832446984211) (lf 139100906021045) (lf 141302345441441) (lf 3375485)) (node (lf 855771900466610318) (lf 1630279) (lf 9224480056518695862450) (lf 855771900466610318)) (node (lf 163831125229612) (lf 12396644407632502292496) (lf 3326211) (lf 163831125229612)))) (node (node (node (lf 2483200005) (lf 1433647) (lf 1531274456545771588) (lf 3408153)) (node (lf 6493974569610265067656) (lf 1499191) (lf 139103322218701) (lf 3391829)) (node (lf 1253401) (lf 11732417495893935570990) (lf 7315497005) (lf 1572928)) (node (lf 12953329809) (lf 745549) (lf 17114816699) (lf 12953329809))) (node (node (lf 10134560903) (lf 8781505959783715618958) (lf 1540282755446358038) (lf 3506473)) (node (lf 46732801155093) (lf 106115288719541) (lf 12913288357932669026382) (lf 3318163)) (node (lf 7969822186296669536392) (lf 140200551833775) (lf 7449976913) (lf 7969822186296669536392)) (node (lf 29140078338053) (lf 15906480325) (lf 69826438225983) (lf 29140078338053))) (node (node (lf 9731907719) (lf 105564995961004) (lf 15101272277) (lf 3424567)) (node (lf 117110136316053) (lf 68723570860085) (lf 17114587351) (lf 3342701)) (node (lf 14832607373) (lf 9445602264933327044768) (lf 2007251) (lf 14832607373)) (node (lf 100617059360903) (lf 14966972615) (lf 141304224555201) (lf 100617059360903))) (node (node (lf 1216014783430647814) (lf 1482805) (lf 68725718605909) (lf 3440961)) (node (lf 100615582834835) (lf 139101174472885) (lf 9445746397716005126304) (lf 3473789)) (node (lf 999903581619536014) (lf 1468220762757849094) (lf 2007253) (lf 999903581619536014)) (node (lf 12483674284) (lf 15101206733) (lf 3514795) (lf 12483674284)))) (node (node (node (lf 10000343173) (lf 4228243471) (lf 121510599237843) (lf 3522841)) (node (lf 7674638256168252833928) (lf 1396146124410372118) (lf 14832804045) (lf 3539285)) (node (lf 1261025489527685140) (lf 12953575611) (lf 15906480301) (lf 2064508)) (node (lf 12953329817) (lf 14631420108) (lf 1711436586065690716) (lf 12953329817))) (node (node (lf 11208351879) (lf 401455) (lf 9076798002144061571270) (lf 3244331)) (node (lf 10182981059645083369476) (lf 105565532897460) (lf 15101321435) (lf 3440993)) (node (lf 155035032051730) (lf 35738356260897) (lf 1657385143260282928) (lf 155035032051730)) (node (lf 11611185285) (lf 15906480269) (lf 1720444884026638398) (lf 11611185285))) (node (node (lf 10268778629) (lf 1466419) (lf 1008925627905638552) (lf 3178813)) (node (lf 117110136283269) (lf 68723570810925) (lf 53332690051153) (lf 3441009)) (node (lf 990895282853200012) (lf 14295867589) (lf 2023635) (lf 990895282853200012)) (node (lf 3288637449) (lf 16040714383) (lf 141304157438144) (lf 3288637449))) (node (node (lf 13892722831) (lf 1387141674136125460) (lf 68725718556749) (lf 3547567)) (node (lf 14429659287) (lf 12685058221) (lf 1859749) (lf 3383707)) (node (lf 53328528744465) (lf 117661570228358) (lf 17114783927) (lf 53328528744465)) (node (lf 7315267629) (lf 1728595) (lf 3211535) (lf 7315267629))))) (node (node (node (node (lf 141838207991812) (lf 12685025453) (lf 5839151123) (lf 3391763)) (node (lf 927837190414786694) (lf 101716973625493) (lf 15101305051) (lf 3195211)) (node (lf 14429642899) (lf 35738356244535) (lf 196819964149830) (lf 3539327)) (node (lf 1319065) (lf 1712325) (lf 8389615675) (lf 1319065))) (node (node (lf 13221798021) (lf 16040468655) (lf 9003002018649834406036) (lf 3277089)) (node (lf 7748434236364146507923) (lf 135802505322663) (lf 53332690034775) (lf 3490135)) (node (lf 101715094462601) (lf 12953575599) (lf 909359) (lf 101715094462601)) (node (lf 106113677861009) (lf 6241755205) (lf 9445872513900345131228) (lf 106113677861009))) (node (node (lf 7305658333200028598407) (lf 4362477613) (lf 9076798001593970114710) (lf 3391797)) (node (lf 14295408787) (lf 4094124083) (lf 15101321423) (lf 3359079)) (node (lf 12550627475) (lf 141300197744825) (lf 1007667) (lf 12550627475)) (node (lf 385063) (lf 7449747535) (lf 9445881521099733975230) (lf 385063))) (node (node (lf 11611021453) (lf 3691405331) (lf 104576584825608357357961242) (lf 3244351)) (node (lf 30238247673863) (lf 12953559227) (lf 12986944728738600452128) (lf 3449251)) (node (lf 14966546583) (lf 1613957) (lf 1859795) (lf 14966546583)) (node (lf 162730942431240) (lf 5436465169) (lf 3252619) (lf 162730942431240)))) (node (node (node (lf 1409359877) (lf 12684992653) (lf 14698602707) (lf 3211543)) (node (lf 97316511015053) (lf 9002839869819446395028) (lf 123709890928845) (lf 3342667)) (node (lf 14429905047) (lf 69823350956079) (lf 1941613) (lf 1474612)) (node (lf 10805780625) (lf 1777801) (lf 16980599003) (lf 10805780625))) (node (node (lf 4764803079) (lf 12819226767) (lf 1761367) (lf 3408169)) (node (lf 46732801122323) (lf 9076626847213796245654) (lf 69825498701903) (lf 3277149)) (node (lf 6789122479188201341064) (lf 140200551866551) (lf 140203773255855) (lf 6789122479188201341064)) (node (lf 1351717) (lf 15906513101) (lf 9335178535360133824700) (lf 1351717))) (node (node (lf 1677795333) (lf 4362477585) (lf 15101272279) (lf 3522869)) (node (lf 14295441557) (lf 1548349) (lf 17114587355) (lf 3539303)) (node (lf 10403094669) (lf 7121298999747529801888) (lf 2023669) (lf 10403094669)) (node (lf 30239724199943) (lf 14027448519) (lf 141304359002337) (lf 30239724199943))) (node (node (lf 13758734477) (lf 12550856883) (lf 1810525) (lf 3350935)) (node (lf 47832446984199) (lf 16980091067) (lf 9445746397716005191888) (lf 3391869)) (node (lf 999887088542466190) (lf 5839118407) (lf 2072821) (lf 999887088542466190)) (node (lf 1433773) (lf 15101206735) (lf 3350935) (lf 1433773)))) (node (node (node (lf 4630683653) (lf 4228259887) (lf 1531274456545771540) (lf 3424537)) (node (lf 7674566190327676371080) (lf 34638307581975) (lf 15101305037) (lf 3424597)) (node (lf 18143619768341) (lf 11732696719620923932718) (lf 1639378441399271468) (lf 1736788)) (node (lf 15100813457) (lf 181425459019852) (lf 2072701) (lf 15100813457))) (node (node (lf 11208302727) (lf 1450033) (lf 1540278906820018198) (lf 3522857)) (node (lf 46732801122309) (lf 101717107974297) (lf 12913288357382577635406) (lf 3342687)) (node (lf 7969822190145161576584) (lf 17114325175) (lf 7449976881) (lf 7969822190145161576584)) (node (lf 1315079681447600132) (lf 13758931085) (lf 1720444884832075870) (lf 1315079681447600132))) (node (node (lf 10268778631) (lf 97318457409680) (lf 123709622493337) (lf 3473719)) (node (lf 12147925125) (lf 35738221977645) (lf 17114587343) (lf 3285391)) (node (lf 846764701211852940) (lf 9445602263833815416992) (lf 2007219) (lf 846764701211852940)) (node (lf 12215238823) (lf 16040714439) (lf 141304291885280) (lf 12215238823))) (node (node (lf 9731956871) (lf 33538661834789) (lf 53332555767885) (lf 3473729)) (node (lf 118207768879251) (lf 12953559213) (lf 9445746397715736690848) (lf 3506557)) (node (lf 999903581216882830) (lf 14430101703) (lf 2007221) (lf 999903581216882830)) (node (lf 1417261) (lf 14027432081) (lf 3547567) (lf 1417261)))) (node (node (node (lf 11074084997) (lf 7449600047) (lf 119311307530389) (lf 3162395)) (node (lf 1204243) (lf 1396149973036613654) (lf 16980353237) (lf 3359063)) (node (lf 1261021641035644936) (lf 140200686117051) (lf 138554371571884) (lf 2080894)) (node (lf 15100813465) (lf 1679437) (lf 1711436586065690684) (lf 15100813465))) (node (node (lf 13355835527) (lf 4362477615) (lf 8191327264458147414166) (lf 3260715)) (node (lf 10268876947) (lf 101717040857240) (lf 123710025162959) (lf 3473761)) (node (lf 155037179789339) (lf 1441187619047702576) (lf 202317522141232) (lf 155037179789339)) (node (lf 12148056197) (lf 8707854109071898083468) (lf 141304358985967) (lf 12148056197))) (node (node (lf 10268844169) (lf 3691421747) (lf 1794139) (lf 3277117)) (node (lf 7822230218758660702340) (lf 11658630518499585720364) (lf 53332690051105) (lf 3457393)) (node (lf 990895282853150860) (lf 1679557) (lf 2023603) (lf 990895282853150860)) (node (lf 1333091880531165192) (lf 8781650092566125265038) (lf 3162371) (lf 1333091880531165192))) (node (node (lf 113811198713999) (lf 1387137825643986964) (lf 12839492374438441861196) (lf 3178821)) (node (lf 100615582834823) (lf 139100905971885) (lf 1941701) (lf 3408255)) (node (lf 53330676293657) (lf 14564335815) (lf 16577650871) (lf 53330676293657)) (node (lf 4094009381) (lf 5839167571) (lf 3440913) (lf 4094009381))))) (node (node (node (node (lf 1106053) (lf 15906250925) (lf 14430150867) (lf 3522835)) (node (lf 44532435656713) (lf 6936804533563976614036) (lf 139103053766869) (lf 3244363)) (node (lf 118209782145171) (lf 69823350956091) (lf 196819964149798) (lf 105562780467216)) (node (lf 1319057) (lf 1777861) (lf 8523833435) (lf 1319057))) (node (node (lf 7231862348606289805445) (lf 12819226791) (lf 9002984002601856041108) (lf 3227941)) (node (lf 1220629) (lf 7010591510958326464662) (lf 69825498701915) (lf 3539287)) (node (lf 119309428007063) (lf 140200686117039) (lf 8523735119) (lf 119309428007063)) (node (lf 123705863905425) (lf 7315497029) (lf 9445872513900345131196) (lf 123705863905425))) (node (node (lf 1122313) (lf 4362477585) (lf 123709622509781) (lf 3424565)) (node (lf 117110136283283) (lf 4094124059) (lf 17114603743) (lf 3424615)) (node (lf 12550627475) (lf 141300197728441) (lf 811091) (lf 12550627475)) (node (lf 3691307015) (lf 6375989319) (lf 9445881521099197104318) (lf 3691307015))) (node (node (lf 13758505101) (lf 12282405043) (lf 14832853147) (lf 3277119)) (node (lf 47830433718279) (lf 139101174472891) (lf 1585320401457250336) (lf 3187075)) (node (lf 12819062927) (lf 14295867589) (lf 1859763) (lf 12819062927)) (node (lf 385069) (lf 6510223437) (lf 3260675) (lf 385069)))) (node (node (node (lf 2483101701) (lf 15906349229) (lf 14430134419) (lf 3326231)) (node (lf 97316510998665) (lf 9002857884217955877012) (lf 139103322218709) (lf 3293521)) (node (lf 118209782145159) (lf 69823216705591) (lf 8389501005) (lf 1490998)) (node (lf 12953329817) (lf 972891882010476680) (lf 16980598971) (lf 12953329817))) (node (node (lf 4764917767) (lf 16040583343) (lf 52232641372183) (lf 3424553)) (node (lf 29138736029701) (lf 9076653869361651826838) (lf 69825364451415) (lf 3293533)) (node (lf 7969714099905612644488) (lf 17114325179) (lf 17047609518) (lf 7969714099905612644488)) (node (lf 3557138469) (lf 14027432077) (lf 9445872510601273245884) (lf 3557138469))) (node (node (lf 1677860873) (lf 106114751783057) (lf 123709622509721) (lf 3359031)) (node (lf 99516071190661) (lf 35738222026805) (lf 140202699579599) (lf 3178861)) (node (lf 14832328853) (lf 9445602264933595545760) (lf 2056437) (lf 14832328853)) (node (lf 3691372583) (lf 14966989007) (lf 141304359002305) (lf 3691372583))) (node (node (lf 918828891648401540) (lf 12282388627) (lf 53332555817045) (lf 3375425)) (node (lf 10256632912558071889926) (lf 106115557138605) (lf 8302034753247350751392) (lf 3416479)) (node (lf 999903581619568790) (lf 5302181895) (lf 16980549845) (lf 999903581619568790)) (node (lf 1532077) (lf 14027448465) (lf 3416479) (lf 1532077)))) (node (node (node (lf 4630814725) (lf 7449485359) (lf 1531270608053633044) (lf 3473689)) (node (lf 7674638256168252850316) (lf 1396149973036711974) (lf 16980386013) (lf 3473749)) (node (lf 13745439023113) (lf 11732696719070832541742) (lf 16980484301) (lf 1753174)) (node (lf 15101075617) (lf 1695949) (lf 68727732019261) (lf 15101075617))) (node (node (lf 13355786375) (lf 4362477615) (lf 1540282755446259734) (lf 3162411)) (node (lf 10182836929063844724740) (lf 106115288719513) (lf 123710025195735) (lf 3375457)) (node (lf 7969822190145161560200) (lf 17114325167) (lf 202317522370640) (lf 7969822190145161560200)) (node (lf 99517413499013) (lf 15906611405) (lf 1720444884832075838) (lf 99517413499013))) (node (node (lf 84122371432581) (lf 105564995960976) (lf 14564368537) (lf 3506487)) (node (lf 14295408773) (lf 68723839311925) (lf 9371954918371161194702) (lf 3375473)) (node (lf 990879889287708812) (lf 1613893) (lf 2056439) (lf 990879889287708812)) (node (lf 11678310534) (lf 13893165199) (lf 141304291885248) (lf 11678310534))) (node (node (lf 113809185431687) (lf 33538661720085) (lf 68725987057749) (lf 3506497)) (node (lf 10268893319) (lf 139101174472877) (lf 9445746396616225063072) (lf 3539325)) (node (lf 1318945) (lf 13893165191) (lf 16443416757) (lf 1318945)) (node (lf 3288703013) (lf 123709085556881) (lf 3383707) (lf 3288703013)))) (node (node (node (lf 13221568645) (lf 11879702695) (lf 121510599237781) (lf 3244315)) (node (lf 1543675923) (lf 105015777091735) (lf 16980353229) (lf 3408215)) (node (lf 1261025489527685128) (lf 106115691372719) (lf 1957999) (lf 1261025489527685128)) (node (lf 12953329809) (lf 5436448837) (lf 1711436586065559612) (lf 12953329809))) (node (node (lf 11208417415) (lf 4362477613) (lf 9076798002144061571222) (lf 3309867)) (node (lf 99516071190675) (lf 105565532897432) (lf 140202833862871) (lf 3490145)) (node (lf 1269907) (lf 1441187619047702560) (lf 202317387923504) (lf 1269907)) (node (lf 98967590576260) (lf 1695823) (lf 141304358756543) (lf 98967590576260))) (node (node (lf 684626317392527492) (lf 3959857203) (lf 6376104027) (lf 3309885)) (node (lf 1237015) (lf 11658900736126696767532) (lf 53332555735073) (lf 3482023)) (node (lf 12819112087) (lf 13758931077) (lf 2056419) (lf 12819112087)) (node (lf 162730942447652) (lf 1712209) (lf 3187075) (lf 162730942447652))) (node (node (lf 11745222791) (lf 1387141674136010772) (lf 12839492372788973043788) (lf 3293509)) (node (lf 118207768879239) (lf 16980091061) (lf 1941669) (lf 3441023)) (node (lf 53330676293649) (lf 1712327) (lf 2056315) (lf 53330676293649)) (node (lf 7315234853) (lf 6107603027) (lf 3457297) (lf 7315234853))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c7e1b684a90861 0xb34390c49d0b59 0xa9c2ae82ae8e47 0x185437286ba854f) (w 0xa1c2aa8290855f 0x3540db82fb050f 0x1c9613382aa8d77 0x10ca393c5810b71)) (q (w 0xc9c0f9472987fa 0x150c2dc431d863a 0x5cc02083dc8e57 0x1cb61108225098a) (w 0x10da397c5d109ed 0x47c30885f70d3a 0x16bc2a785aa8e63 0x16be059827a8b57))) (q (q (w 0xae4145473384ba 0x133c21d473585e2 0x1bec34e47378af2 0x1cee37d864e8e73) (w 0x97408d82990c22 0x1bb239fc0b30e7b 0x1d0e35c87418dde 0xc443a2c1c3052d)) (q (w 0x178c2f2863b03d6 0x3a408d4747800a 0x1d2e29085b68e93 0x1d362ad85610b81) (w 0xa623a7c7390c21 0x1bfc32b85b90a8a 0x1a8435285f10be6 0x1d4e2a584328ea3)))) (q (q (q (w 0x108e21585530845 0x1052215c25d0531 0x15e421f475587fa 0x1be23acc0fb0eaf) (w 0x1d76375875b8df6 0x1d7e09f80c302a9 0x10f621e855b0885 0x109a3b0c4bd06ea)) (q (w 0x1d0436c476386c6 0x16923b2c5370b36 0xc940f947678aae 0x63c09a47698636) (w 0x1db622b87148ed7 0x1c2c3b7c4590e31 0x162c2e785a88ee3 0x1a7437d86908ee7))) (q (q (w 0x1c640cb87128eeb 0x1de637786708eef 0x1dca3bdc6e90d09 0x1ada3bec2f30ae2) (w 0x1e0637c877f8df6 0x1b94323478389ce 0x1e1e1bc80448f0b 0x1e2626983290b89)) (q (w 0x1c6c38e85cf0e25 0x1b2436f86a28f17 0x15ec19a82aa8f1b 0x1e4637786928f1f) (w 0x1dfc34e47938d72 0x1afe36086be8eff 0x1e5e27387958cee 0x1a523ccc7790c89))))) (q (q (q (q (w 0x150c2da479b8dca 0x1e7e2c585a68f3b 0x15e426983790885 0x1e861bc843c8887) (w 0x19ba3d1c30b0b71 0x183407747a58df6 0x1e9e39d866e8c1b 0x108a3d4c55d0515)) (q (w 0x6140b6435b86b6 0x1eb612e827c8f57 0x1ebe236850d0b59 0x151412f85b5062d) (w 0x1ece37d86d68f63 0x1c523dac7a70681 0x1bbc36c47b78ade 0x18fc359868a8f73))) (q (q (w 0x1c323ddc1eb072a 0x9ac14547bd8ae2 0x1f061bc80088f7f 0x19023e1c2f30b51) (w 0x1102320c1eb0bda 0x15ec15547c58aa6 0x1f2619481728f8f 0x15c42d447cb8e3a)) (q (w 0x163c0f947cd85fe 0x1d6626987588f9f 0x183a3e8c185025d 0x80c0f9460f8bda) (w 0x1f5637786448fa7 0x1a643ebc6c10c95 0x1f6e20b87d984fa 0xa2a3eec4510e2d)))) (q (q (q (w 0xcb40f947df85fe 0x1e963d286f8865b 0x1b0434c47e18682 0x1f9626381728fc7) (w 0x16e23f3c6fb0d89 0x15a415647e98b0e 0x152c20b47eb8ab6 0x18fe31f81ea8fdb)) (q (w 0x1be23f7c0bd025d 0x119c27846f98f66 0x1fc624b87cc8f67 0x1f260cb84c70f91) (w 0x10ca3f9c7a50e95 0x15c43ef472b8e56 0x1e1437847df84ce 0xd6a3fac59f0f0b))) (q (q (w 0xd84213435b8936 0x1fe63cc827a8fef 0xa5a3fdc05d025d 0x1de437647fd8616) (w 0x18b23ffc33f0ef3 0x4da400c6450dde 0x11a426b48038192 0x135e0b9816b07a6)) (q (w 0x1a82402c7f90685 0x10c437f88078dca 0x202e2c585c09013 0x194e37f86e50ca5) (w 0x178a406c5b9052e 0x1431d880f8dc6 0x204e17e81f29023 0x1b6c317c6e50c5d)))))) (q (q (q (q (q (w 0xbae1758812902b 0xe54002880f0d0d 0x204e35f84e6901f 0xa6a40bc7430b3d) (w 0x9e240cc5f70c9e 0x12ac218481b84ba 0x207e0a1846a903b 0x20860a1848b08d5)) (q (w 0xa22411c25d052d 0xc040f948258372 0x1e042dc42ed85da 0x17ae2f685ea8603) (w 0xa2c195820903e5 0x17b61338725051a 0x1baa413c3210555 0x1b0435248298e72))) (q (q (w 0xd62416c6571057 0x1a0c417c5df0cfa 0x30c3df4831872a 0x167c19d87268f7f) (w 0x1adc37586ff09c6 0x1a7435085f70be2 0x11dc2c083fd0862 0x1a7618588228bef)) (q (w 0x167a350c547082d 0x1d0c27448338b02 0x17c4378859a906b 0xcfa41bc4150d2a) (w 0x1d523ccc27b0f32 0x205c27148398166 0x20f63bf84e29077 0x167241fc59303e5)))) (q (q (q (w 0x210616b83430ef2 0x1672421c82d0535 0x17d430d48458a22 0xd4c17a87688c37) (w 0x139a423c18906aa 0x150c20a484987d2 0x17cc37886990b3e 0x17ce323864b0be2)) (q (w 0x178e2f285e30009 0x152c2f886950829 0x17cc2cf827b0de2 0x10543ba881c8bcb) (w 0x87c1a845f187fa 0x5040b74647844e 0x1a66027811e8d2b 0x212e05982d70bc9))) (q (q (w 0xa22426c3a70b35 0x17d431a484f84ce 0x1962428c1e30c6b 0xc0c2db46598bea) (w 0x14d611a8535069a 0x1eb2429c14102b5 0x17d432647ad8166 0x204640881ea8c9b)) (q (w 0x9ea42ac1b9109d 0x2cc2f9c5450be6 0x7aa425c84b05ae 0x152414b463b8c76) (w 0x15142a5883690af 0x1a1e343839490b3 0x7ca171c2e303e5 0x168242dc2fb05d2))))) (q (q (q (q (w 0x150c2cf485d8ef2 0x17bc34986ed0826 0x1b7636f86dc90bf 0x13a429f88618d7a) (w 0x1f342b1828e90c7 0x1644266881e90cb 0x1914377861290cf 0x14fc2fa86e090d3)) (q (w 0x82414545f58cf2 0x21b6059827c90d7 0xd02437c5190b59 0x15142dc48718ce6) (w 0x21d63c8861290e7 0x177e2ef85dd0009 0x105243bc13f02dd 0x190a43cc5ef0d26))) (q (q (w 0x1b7c318487b8e72 0x177243ec6170c63 0x10d22eec005105e 0x3a43a4882f8e9e) (w 0x210c21a487f87fa 0x17de25585f69103 0x220e20a88750235 0xc4a442c0e5023d)) (q (w 0x1b9430a48878cc6 0x46c444c6730c2b 0x223613682ca9117 0x20f6255883d1039) (w 0x16d2447c3fd1039 0x97414d48918a8a 0x2226444811e9127 0x172a44ac18902b9)))) (q (q (q (w 0x2bc0904897866a 0x226e09f81589133 0x167a44ec065012d 0x1bb444fc27b0a8a) (w 0x18722f7c5ef0c8a 0x1f5c13d461d8dce 0x1dfc27346458c32 0xda421146ed886e)) (q (w 0x22861b084208faf 0x228e08f80df02e5 0x314452c13f0149 0x22a619785ca914f) (w 0x227e37a864b113d 0x252455c79509d1 0x1bec31548ad80ae 0x1274212464f8c9e))) (q (q (w 0x22c60a18158915f 0x1672459c18502e5 0x1ac245ac51105b6 0x12d625a83950ef6) (w 0x22a23bdc0631159 0x8a404248a98b26 0x22de1238342810b 0xb8a416c82d0869)) (q (w 0x6f414642e385de 0x22ee37c85389173 0x1e9c14e48bd8b6a 0x130427747a78682) (w 0x23064458342917f 0x10d4461c5470a09 0x158c1018288918b 0x5c2463c2070b4e))))))) (q (q (q (q (q (q (w 0x14842da48c98106 0x233637c853c9197 0x1940ae48cf8b6a 0x234e083800891a3) (w 0x105246ac5810e39 0x1b2a46bc7290eea 0x1a96352850b0d82 0xbd617282f503e5)) (q (w 0xab2365c4c70b89 0x142246cc0410086 0x1b9436d48db8a8e 0x75a36dc6c70a72) (w 0x12bc3dd48dd844e 0xe8c288830f0622 0x14e42db85b50786 0x1b9436b86ff0a7a))) (q (q (w 0x142c36286c70df6 0x1b1629085810392 0x237236dc6db0a0d 0x110415682ab11b2) (w 0x1a9421848dd8202 0x150428246a58a42 0x124c1f984f691bf 0x233e2c088ce91c3)) (q (w 0x13c2364c6df0d91 0x200a471c4b7090a 0x6c098480380b6 0x9443b448e5826a) (w 0x10d2473c34f06aa 0xc640f948db91b6 0x23a60a082ca8633 0x1402475c14102b1)))) (q (q (q (w 0x174c3f848ed8a1a 0x9a411087d291df 0xa461aa828b0522 0x10f22f5c5eb0009) (w 0x81c28047d3897e 0x22e62ba88b891e3 0x262479c07902e5 0xccc19648f580ea)) (q (w 0x23de28f85c2865b 0x8ac15448f98606 0x162c19985c311f7 0x89c15648fd8af6) (w 0x16ea113c2670e4a 0x1ee434948ff8f4a 0x21ac14646938a72 0x1d5e25f87568f73))) (q (q (w 0x21ae0e08303054d 0x19e2480c5210a71 0x87c15346798cf6 0x241619687249207) (w 0x24122f6c2270bd9 0x1ec1ee49058af6 0x1b1e37286c6920f 0xd4a372c225107d)) (q (w 0x235a481c31f1206 0x143c41848d787fa 0x99c07c878e9213 0x24362af85009217) (w 0xcbc2e2490f8b4a 0xd3a488c83f03e6 0x1722148c2f30522 0x2122e3c5c70aae))))) (q (q (q (q (w 0x11343b040858076 0x1d8615a890a8b93 0x110a39ac0cb0e69 0x6643bd44438216) (w 0x242e2b6890e8ef7 0x239a17ec2fd118d 0x15bc39148c78326 0x1cb6111872c8e47)) (q (w 0x123d8c25d0f61 0x178400245e98bd2 0x162f380048bc3 0x28a2f3c6030145) (w 0x181c05146038c0a 0x181631b81ea8147 0x7aa303c63903d5 0x1a0c1ca41eb8c7a))) (q (q (w 0x18e634283948c6f 0xe5231ec6890729 0x1a341ca46838d16 0x1a163548464872b) (w 0x179a232c6ab08c9 0x1bec34245e78df6 0x180e37786028d0b 0x17fa232c6ef08c9)) (q (w 0x1b0430c45ff8dbe 0x180633d86008c33 0x1812051c67b0145 0x1b9c31b46058dce) (w 0x178637485e08c6f 0x18e2303c6e90c0d 0x1b8c31346398dd2 0x19ee37186808c4f)))) (q (q (q (w 0x7aa002c6d50009 0x1b5431e41eb8daa 0x188635986208c7b 0x1a3a33fc6b30cfd) (w 0x1acc35746818d66 0x17a635985e88d13 0x19aa341c6b30d05 0x19b4330466b8cda)) (q (w 0xbf62b882fc8cc3 0x22336c57d11b9 0x1094211840b06c6 0x2042345c56f091e) (w 0x9ec0d8826104be 0x3cc004468d84fe 0x17bc338468f81fa 0x1aae32c82988d53))) (q (q (w 0x102c00446af8e0a 0x1b063a887288d67 0xfa40f288150a7d 0x81437246d5809e) (w 0xd4c1a785c50b8e 0xd4e2bc84d30652 0x26a36ac24b0da9 0xffc40746df87ea)) (q (w 0x1fb413d46e38802 0x1f3a372c7d50f22 0x1b9e2d585a9040e 0x20422f2c5f30bc9) (w 0x17122f9c1c50396 0x93c0f946e98b16 0x3842f146ef84a2 0x1f3e25387e88df7)))))) (q (q (q (q (q (w 0x1fa61f083e70729 0x14fa3f6c5610881 0x23a23d7c4e90f5e 0x1bbc2c7881584d2) (w 0x16cc27348dd86a2 0x9241a148e78a7a 0x132c2068820921f 0x186c37048218b1a)) (q (w 0x103c08280a49227 0x30c09f826b122b 0x24663778708922f 0x239e36186e111cd) (w 0x1b4634186d10a29 0x129c3e7878109c5 0x99414c47cf88de 0x434413491b81c2))) (q (q (w 0x1c3c2be82670566 0x11bc25384e2904f 0xc841948710923b 0x247e159884e8e23) (w 0x197617081eb0cb9 0x1c1a002c0050c15 0x724284460b830e 0x24861bb838e8e0f)) (q (w 0x1092491c3750e6d 0x132c1cd492581b6 0x71c14d492789a2 0x18c02c809a9253) (w 0x24b62e786e89257 0xd4247ac05311e9 0xacc1a6492f8652 0x24ce1f7809a9263)))) (q (q (q (w 0xaaa49ac0650125 0xc8449849378566 0x24e61f384e89263 0x1bea0edc1db0241) (w 0x42c3d046fb81ca 0x24f623b84e89277 0x199a49fc65b05b9 0x2506161831503d6)) (q (w 0x167a4a1c4d10879 0x15e42e549458b0a 0x24ac47a8008928f 0x414085800891eb) (w 0x234e08788d29293 0x85610a82170b6d 0xa1c1478267057d 0x24be0c4892e842f))) (q (q (w 0x252e131830f052d 0x253613382b30515 0x253e2038449087d 0x16824a8c3350dd1) (w 0xb444a2495383f2 0x1600280ba85a3 0x2ee02680b10241 0x25561e383cb0a09)) (q (w 0x255e2b882f31299 0x213a4acc303052d 0x256e159857105e6 0x178c35680ab08fd) (w 0x16a24aec6870c7a 0x16242dc495f8ac6 0x21962b8886492c3 0x12b427383c50b69))))) (q (q (q (q (w 0x24de133893692c7 0x1052442c04b1109 0x254a050c0ab0142 0x18c40f1495383f6) (w 0x21f40f249658c2e 0x15044b149678242 0x25a608682b092c7 0x18fa4b5c58f11d1)) (q (w 0x23d211bc237047e 0x199c18b423f830e 0x15f4469843e91eb 0x1854339833e91a7) (w 0x23fe47f834092db 0x25be24f848b0735 0x15dc17880d91299 0x25c60318096929b))) (q (q (w 0x20ea3ffc7ff1065 0x196436649738b02 0x12b4253868292eb 0x12b4253868692ef) (w 0x1e563ca84e292f3 0x47a4bdc10d0f1d 0x138a43ec1e310fa 0x158c146497d88ee)) (q (w 0x48415784e692ff 0xe6a4c1c0a71303 0x1cec14c498586ea 0x218427249878cde) (w 0x144442e834289cb 0x50c0aa485d85b2 0x262e3bc83429313 0x13461ba84d10875)))) (q (q (q (w 0x109a438c61510e1 0x1e4c20a498d818e 0x8bc298498f89c6 0xd7c1fa838e9323) (w 0x1fcc1a0499380b2 0x11b43e647f38b02 0x138c3c085b4932b 0x265e2c085b48f03)) (q (w 0x139a4bdc26712f5 0xc41b9495592aa 0x1d1618487448063 0x18ec2f486fb1251) (w 0xf0428249998c7e 0x13d21e2c955078a 0x266e262895587da 0x1d9629085810ec9))) (q (q (w 0x22f629085811179 0x16ea148c5710521 0x404098499d8e06 0x26862a18432933f) (w 0x1dfe271877f0865 0x11024d1c101087d 0x22220c1010fd6 0x15d439a49a580aa)) (q (w 0x9341f488628e6b 0x26a607b8134934f 0x13a24d5c5210b75 0x9524d6c53d10c2) (w 0xcc09b49af844a 0x150c3bf49b18262 0x20d42d049b39076 0x2676415899c906b)))))))) (q (q (q (q (q (q (q (w 0x22e247dc22f11f5 0xd8421149b581b6 0x26e601f81d6936f 0x211e17286ef108d) (w 0x26ee17c849d0ee5 0x1052180c30109c5 0x1e3428449bd8166 0x232c37c85368f1b)) (q (w 0x101c21046f98a42 0x211e42388c6937f 0x2092463c0d51171 0x1bbc1a642ef85de) (w 0x114c45048258326 0x270622989b69143 0x231639c87e71189 0x21524e1c21f03ad))) (q (q (w 0x100c3bf485585f6 0xd0a4e2c471094a 0x10524a9c2d912a6 0x10d2231c45f08c6) (w 0x97413d49c781d2 0x272e3c884129393 0x46a4e6c2f90b51 0xc2c3a849cf82fa)) (q (w 0x8c40b949d18956 0x15cc21249d38b8e 0x1f5e06b87d693ab 0x5ca4ebc1bd051d) (w 0xf7c27749d98106 0x27761f684ee93b7 0xe3a261c4c30b8d 0x15cc3fb49df86ca)))) (q (q (q (w 0x173c2b689cc8fef 0x276626289d893c3 0x1c824f1c4c70b8d 0xbdc2d347218ade) (w 0xbde28c856d0b16 0x1a9a3f8c58b0fe1 0x3544eb46ab8d56 0x57400c812e93af)) (q (w 0x19e41a140198192 0x279e0c7834e93cb 0xd023fdc18d0ff5 0x16043d14247848e) (w 0x10ec020843e8f47 0x27ae16b873293d3 0x13c24f6c10b0889 0x26442e249ef8316))) (q (q (w 0x19643fe49918b82 0x12ac3d147fd8d9a 0x27c6053827a8f47 0x22ba4f9c17b1091) (w 0x101c225856f019a 0x4bc1a58132915f 0x27d602a812e8697 0x113c07f84c10f41)) (q (w 0x1304226893a8f43 0x11a623487b293ef 0x13ca3d9c3f309dd 0x34c4db49f9898e) (w 0x26de205842481a7 0x1fda4fdc2110a39 0x174c3e149fd8816 0x26ee2b789ba8f87))))) (q (q (q (q (w 0x171a4ffc7d504f5 0x2112500c3cf07a2 0xc2c14c484585b2 0x83c28e4a0384ba) (w 0x281e242846a940b 0x14ea504c2490a79 0x1e0c2dd4a0b8dba 0x34e22b80d2941b)) (q (w 0x10fa4dfc361137d 0x10fa507c40d0996 0x3044fe4a11881a 0x285602a81349427) (w 0x9244f24a1781fa 0x28660ce813093cb 0xac250dc3350561 0x15ec44b4a1d8afa))) (q (q (w 0x287e19182a6912f 0x15f401a80370881 0x288606681308883 0x286a105c20b037d) (w 0x51c1654a1b8af6 0x288e02c838e828f 0x2052512c7530535 0x27c4084a27865e)) (q (w 0xa5c3a2829b060a 0x28a61b6888e852f 0x117e1d4845f0729 0x1e02483c3ef120d) (w 0x28b623b8a2b8b02 0xd4e2e8819706a5 0xe6a42fc47710bd 0x28c61f68a2f87e6)))) (q (q (q (w 0xa9a164c2c903e5 0x28ce04282b701f2 0x1f424dfc573137d 0xb6c2cf4a3581ee) (w 0x28e602e812c946f 0x28ee080844f0879 0x17a4494c0ed1251 0xf6c2984a3d8c7e)) (q (w 0x61409b4a3f8462 0x25b64b6811a9483 0x29251dc4bf1475 0x1e742194a438aa6) (w 0x291602781208f3b 0xa32220c4410269 0x210c2194a478ad2 0x101c22487f69087))) (q (q (w 0x292e32985b69493 0x29362e585610889 0x232a527c561087d 0x12ac2da4a518946) (w 0x11dc3aa4a538b02 0x33422b87f68eab 0xd842b9842894ab 0x296640c862a94af)) (q (w 0x13da49cc4751271 0xe8423f4a5b879e 0x297e13688e894bb 0x24aa530c4770bc9) (w 0x27ea531c1a107f2 0x173c17b49fb8776 0x26fe22489be85ef 0x2152509c4571425)))))) (q (q (q (q (q (w 0x15cc45048558aea 0x1f0e2b887c29143 0x1a2a492c5771249 0x91442e468b88a6) (w 0x23760c488dc90bb 0x95e12b81ed04b1 0xe5212cc2f911b9 0x78246ec46f08ea)) (q (w 0x202a532c1cb0096 0x3a446b4a678b9a 0x163424587cc94d3 0x1cec39c8a248917) (w 0x29b61fc84f694d7 0x1ca24a8c57b12a1 0x141a537c11b0e9e 0x15ec2b5485790ae))) (q (q (w 0x29ce071843294e3 0x38c53ac36d101d 0x12ca53bc7290862 0x104a358c6390d62) (w 0x17ac2ee839508e6 0x3ac132829a94f3 0x11ec426841294f7 0x2da426c7410f22)) (q (w 0x13c205bc5df0c12 0x3b405b4a5b94b6 0x16b253ec0e901d6 0x7ec3684a7f892e) (w 0x232a540c5370a7a 0xb642cf47838f06 0x232619b88c89507 0x9744c3c9870679)))) (q (q (q (w 0x8341644a858616 0x1eac0ab8159045a 0x10c21e420d82de 0xdc21e422d807e) (w 0x23342dd40378066 0xd8e1b18a228593 0x23362c384af0b69 0x1eea511c19502d9)) (q (w 0x16ba543c4af0962 0xfc41cd45af84be 0x17344a84a8987ee 0x15442b284289517) (w 0x139c1d084e28aa3 0x1c2c2258716951b 0x2f406480088897 0x2a4631e86ac951f))) (q (q (w 0x2cc3cc4a5d94ba 0x2a562ef85f89527 0x263a54bc4b10b75 0x16ea54cc4a508de) (w 0x3a45374a9b8956 0x2a7e2a48506953b 0x1964550c7e70536 0xc4452588229547)) (q (w 0x572295c1cf0a56 0x89a107c211041e 0xdc3c34227856a 0x183201bc0ff045a) (w 0x7ac47a422d8bc2 0x183604f80b683d7 0x1e1e25484a50d0d 0x22e606782b51171))))) (q (q (q (q (w 0x108a47ac32d0b95 0x159c1654a4b88ae 0x3a414c42cb8abe 0x2f40984aa584ba) (w 0x2aa60e48822954f 0x4723a5c5810e95 0x14443dd4aab8c36 0x24dc4dc82a8955b)) (q (w 0x29c52b493784ce 0x2246448827a9373 0x2abe418801704fd 0x29aa400c80104f1) (w 0x13c0f14ab181d2 0x117e2f5845e9567 0x2ad614d854b138d 0x22ca55bc0c90259))) (q (q (w 0x4c255cc03f0076 0xadc4cf4abb8182 0x27c62a589f0933f 0x2af6209801514f9) (w 0x2afe25589d1086d 0x4ba560c0bd0011 0x19020ccc199151e 0x212a561c2cf05aa)) (q (w 0x6c40f24ac588ee 0x2a5654a8050958f 0x236e1b880ed11b5 0x1eaa564c17d0681) (w 0x4b40a6816b0b7e 0x16fe03a80f7012a 0x1b2a313c6270c75 0x10f23d5c57b066a)))) (q (q (q (w 0x17cc0ef4acb81f6 0x2b3e056822c959b 0x16ea568c5250f75 0xc2c4e887530d5e) (w 0x2032569c4ab01d2 0x274455f87530a06 0x3a41858ad30956 0x1e563ca83428a07)) (q (w 0x1abe3a887530d5d 0xcf23a8c8091195 0x1e963a587538f4a 0x9e2404c1ad0a01) (w 0x40c4534abf84be 0x46a453c40b04de 0x113445f4ad38df6 0x2b561fc84ee917f))) (q (q (w 0x2b5e31d81c70bc5 0x289256cc49d137d 0x1fa256dc0e90392 0x2b7627184e708e2) (w 0x2b7e07180e70bd5 0x1672570c04d0bc5 0x1eec571c58505a6 0x2b9e2c088ca95cb)) (q (w 0x139a4eac0d713a9 0x7ec29b4ae98fd2 0x1ab423e41fb8a7a 0x114c27746ad8c7a) (w 0x2bb61d286ac95d7 0xac55a4aef878e 0x13ca015c0e9005a 0xc1c31f4ab587f2))))))) (q (q (q (q (q (q (w 0xff44264af1861a 0x2bce0e0850a909b 0x232c57ac5410a0d 0x196c16f4af78a42) (w 0xf8446e4af98c0a 0x2bf607685e295f7 0x141a46dc1d111b5 0x229257fc219043a)) (q (w 0x66c5104b0184de 0x91e0bf82469443 0x472581c0b50bc5 0x14f2582c04b01ce) (w 0x2a2a1e5c3cb0786 0xdc421a4a8b898e 0x75a583cadf0bd6 0x2c2e01d8b098452))) (q (q (w 0x62c50d833502e6 0x2a5e5788a96961b 0x265a586c4c71619 0xf2625884310792) (w 0x792477c58b11dd 0x12c08e4b0f809e 0x39c07185dc9623 0x16b42bf85b49627)) (q (w 0x2c5e1d285dc962b 0x20c258cc0110bb9 0x10d408e83c70022 0x2c760a0816a9637) (w 0xe9439484631635 0x118e1fe8415082e 0x9642e389af06a1 0xca417885cf05ee)))) (q (q (q (w 0x79c18a42598312 0x17a4331865f05ba 0xcec43942dd8bc2 0x1b9c32382b0862b) (w 0x174c2d483510aae 0x19ac18946478ada 0x198e2e687f08cbf 0x1b9e06582b50fbd)) (q (w 0x3ba3efc2b7143d 0x2374418860f0006 0xaaa077c46f074a 0x2782307c2b70646) (w 0x21ac4d547f18b16 0x4c0f2486b95ee 0x8e431d4873801a 0x6bc16a827e8473))) (q (q (w 0x278605a8ace935f 0x191e323856d12bd 0x8b24afc321069d 0x2582116c02f016a) (w 0x6bc3a34961861e 0x1d4022474784ba 0x162416185b8943f 0xb7c0fc81de8b73)) (q (w 0x183a0fcc30b052a 0x2c5c20b42df8af6 0x15ec158460f882a 0x2c5e15b8130959f) (w 0x2c6e121823b0c75 0x1a1a58fc3a90a29 0x8e2590c47b08e6 0xb3c56642398482))))) (q (q (q (q (w 0xb4c55f424185aa 0x10c404f822c957f 0x86e10d8072845b 0xa1a566c5450b35) (w 0xf6c2e54b238572 0x841054b2582e6 0x24b2593c5010417 0xa6a496c57b0646)) (q (w 0xc8c2e24b298392 0x7242854b2b8af6 0x2cbe124853e965b 0x2a540ec894b0471) (w 0x5405b41d98bc6 0x7fe0ff81b4816f 0xa9a11cc2350699 0xc2431f494b8212))) (q (q (w 0x24fe302893e9663 0x182a47dc8fb11e9 0x37c098460b8312 0xe441c984b29667) (w 0x12ce19b81f28727 0x9a3d4c54d0f51 0x151413c4b3580c6 0xb3c16a863e966f)) (q (w 0xe4e35a83929673 0x5ca35acb370b3d 0xcbc2e38b37947e 0xcdc4e94b3b83e6) (w 0x2cf619b85c693a7 0x23ee2c5857b11f5 0x1eea4e9c9d31675 0x1e40494b3b85aa)))) (q (q (q (w 0x1940a081f28127 0x2cfe176815d02b2 0xcae198832b03e5 0xdec1e983d50b81) (w 0x2d0e00b860e9683 0x1c7a0c0c3e90301 0x50c1064b458e72 0x83609f820c968f)) (q (w 0x9f2232c58308c9 0x27825a4c4171686 0x2d360178b4b8166 0x2d225a1cb4304fd) (w 0x149429e4b498f22 0xbb447581f2969f 0x2b7c1e0839491d7 0x2c4273891d151a))) (q (q (w 0x5ca1e0c4ab022a 0x3c41064b518606 0xc6618f8318841b 0x224fac45913e9) (w 0x17aa5a9c1030212 0x16da5aac0ab0162 0x161c3564b578a52 0x7ca2c3c36d1196)) (q (w 0x14e2356c32b0d2a 0x181c4434b598a52 0x221e07c8a188c0f 0x26b2430c8610a79) (w 0xf042184a1987d2 0xff441586bf0e52 0x241634789048783 0x5c249fc201127d)))))) (q (q (q (q (q (w 0x1a40aa4b5b947e 0x1b243818af696bb 0x1ca45afc6a31056 0x3c407b800896c3) (w 0x7cc41f8a2696c7 0x105c43a8748944f 0x1e344e3487587fa 0x4fc521828a8f1b)) (q (w 0xe6a521c26b0186 0x13341cd4b65898a 0x12ac4e8872896cf 0x2dae126870896d3) (w 0x118a5b6c0990e11 0x195c3c886191056 0x14640f94b6f8ca2 0xe5446d85ea96e3))) (q (q (w 0x216c1434b738e3e 0x178c3c34b758196 0x2de633c86e096ef 0x1a9a5acc21516b1) (w 0x21c43a44aab9556 0x1ce43f38b728e93 0xae015811e96e7 0x12a41f0836d0dd9)) (q (w 0x2dee23b88828ddb 0xe6a556c50f1559 0x166a5bec485092a 0x1a40134b7f8dea) (w 0x2e06433839a80d3 0x47a5c1c011082d 0x14b42e54b8590e2 0x219c1cd84d5170f)))) (q (q (q (w 0x27ba5c4c55d0ad2 0x2fc0044b8b892e 0x2d9e26a8b66971b 0x169c1a785190ed1) (w 0x3a45b78aa48b4f 0x5cc51f85ca971f 0x2e4e09f80089723 0x1ce430c87e308c5)) (q (w 0x1ca2231c6430c96 0x20a625588331052 0x46a4d3c17f134d 0x23640044b9590d2) (w 0x11ec23987ba91b3 0x2e6610c8940972f 0x16045298533106d 0x1ae4270847707fa))) (q (q (w 0x105434887910eb6 0x2e6e255847707fa 0x2e760bd83e909d1 0x20ac364870310d5) (w 0xcbc34a4b9f8d46 0x20cc3ae87a28d2b 0x10543c984e08ebb 0xe6c2348b5a8f27)) (q (w 0x13c427a83ab1402 0xca426385c7032e 0x13d625c839a88d3 0x29d2500c2db1731) (w 0x1f545a44a7586e2 0x1d41be80449693 0x70412387090b7e 0xdf60c281351046))))) (q (q (q (q (w 0xc2dfc4751061 0x1e445a48417082a 0x2d1e5a3839a9743 0x1ca2000c0010b7d) (w 0x1e5c12345bf8d56 0x2ba2355c3e902fe 0xb5419d86411532 0x12ac38c4ba387fa)) (q (w 0x1654389878b0ba6 0x105c5768414974b 0x2ea62f48af0974f 0x2a5a5bbc93916ed) (w 0x2bb423e85270d12 0x149c16a8890952f 0x105c1d28aed152e 0x1a7c41587910e06))) (q (q (w 0xff439488d708c6 0x38c58c48918166 0x1dc45c54a9781ce 0xdc44404aed8e32) (w 0x1dc44704b1983a2 0x12ec1cd4bab8e32 0xc145984bad9336 0x2bb45d58bac9663)) (q (w 0x1c6438581910ee2 0x156c2968b8095db 0xbb419b85c50b8e 0x15b42d285a90a2e) (w 0x145c5b34b818b16 0x162c2b68b810b4a 0x1e445a186e49703 0xd0c3388b438faa)))) (q (q (q (w 0x2ebe2f1861e975b 0x128c25589510e39 0x220c22e8aee92a3 0x5e41cd887510fe) (w 0x13cc38483f307da 0x16541fe84a3156a 0x21d638c818b01d2 0xcec353864d0e65)) (q (w 0x2cc54e87290b7e 0x21d22dfc0e904ba 0x16fc0598719092e 0x190416a873290eb) (w 0x237418283090faa 0x12a439f88830c26 0x11aa39fc17d139e 0xbe40a185a90aa6))) (q (q (w 0xfcc1f6839b0b1a 0x7f457c446b89e6 0x2314308811a956b 0x1cfa577c0e706e2) (w 0x3a42df80b307fa 0x1cfe0d887468b7f 0x10523a3c0ed1631 0x7e413c47d98fb2)) (q (w 0x1934554830f0e7e 0x7e612e86590c6a 0x192c0ec87e31705 0x1cfc13e81df03c2) (w 0x19443168aa9061e 0x7660e4825d1692 0x1d6c21980df10d5 0x257a39fc7390fce))))))))) (q (q (q (q (q (q (q (q (w 0xbdc18e486b8336 0x1dce17c87729633 0x162c2e183d90dd1 0xd5417e876887b3) (w 0x5ec34c42fd869e 0x1a660bd8a4486ab 0x1ba60bd8849055e 0x11d4307877514ed)) (q (w 0xff454c898f0176 0x197c3f447758166 0x233427081c50b12 0x1ae457b88cb1356) (w 0x1a443c887e70eb6 0x148425583fd082a 0x21260598b8e8cbf 0x2ca253bcaab0e51))) (q (q (w 0x2aae074825d16de 0x8ac1534b838166 0x187630e813c971f 0x28c33e827b058e) (w 0x105c307835904c2 0x1a7c026804b0f22 0x118c23a846f0d4e 0xff446b843314ee)) (q (w 0x1be2051c0b30956 0x48443684df0a8a 0x118e059861b0c9a 0x247402583e112b9) (w 0x47c3bf84e71272 0x1a9c30d80b107fa 0x12ac39487390d6e 0x187630e867c8df3)))) (q (q (q (w 0x7ca104c209037d 0x71c421467d80fe 0xbcc17e41c781da 0x3e448142f3831e) (w 0x240e02d8ab685fb 0x269248ec0550259 0xa2c09681bd04d6 0x1ae42704ab7850e)) (q (w 0x2ece3828af69763 0x177c32d81f90d9a 0x210c07581d9016a 0x165457684ab03f3) (w 0x1c3412e87470392 0x1c2c15b870f0572 0xf541c7465b87fa 0x9c12a85310122))) (q (q (w 0x494091812716c6 0x171c27f84fd044a 0x63c5b3835113a6 0xbdc58c879f0a2e) (w 0x1c2c32d871d0ada 0xc0c2bf880c8123 0x2bb41a785a70956 0x15b412e870b031e)) (q (w 0x1c7458c89e6824f 0x24438581c9024e 0x1c2c048886a824f 0x1c2a093c1270e1e) (w 0x49c386809105e6 0x9740e381f88123 0xadc386870f0392 0x49e38583fd0572))))) (q (q (q (q (w 0x29c098838d0259 0x210c06f80eb03b2 0xff40e4825d038e 0x3bc20b41d98e16) (w 0x10cc1b889e1082a 0x3e45cf8a29103a 0x1c3c39f86910e16 0x1c2c0c781d907fa)) (q (w 0x165409385d30e32 0x1f9c3ad8af681df 0x37c0658ab683b3 0x7240c78b5f0866) (w 0x1b9c38741f987fa 0x3bc3de870d03f2 0x2e943858595024e 0x2462ca80910f16))) (q (q (w 0x242077c18f05f9 0x163c446409185f2 0x12ac37489190282 0x49c24b8718824f) (w 0x2124190870e83f3 0xbce0c4834f0606 0xa4217bc4ab0d81 0x8fa148c0a70312)) (q (w 0x19c17ec39b07de 0x5640ae8143027e 0xc84093834c89fb 0x169e5c1870e89ff) (w 0x1c34059818909fe 0x1e2c2e987190122 0x209438444ff8b2a 0x1b0437c830302f6)))) (q (q (q (w 0xa2c387826901d2 0x15c42ca80a712ae 0x1c3c07482f68cb7 0x246441289310606) (w 0x205217bc7090326 0xbdc2c7880d8636 0x196e32d82f78dd2 0x2cc190812706a1)) (q (w 0x49e08982bd0e1a 0x163c18c891906a1 0x15b42d585a90a32 0x29dc46b804f08da) (w 0x191a40ac70d0166 0x37c190835103f2 0x2cc0938719102a 0x1c3417982bd0312))) (q (q (w 0x11aa093c0910226 0x254438c81f9892e 0xbcc15e81270946 0x24438681130312) (w 0xbce28b879e824f 0x169c4968b670ada 0x24438681270e3a 0x1b242908506824f)) (q (w 0x1ca442186a30a92 0x72404880e907fa 0x1c643bb81f888d7 0x7e623584a30956) (w 0xc6417b8777069d 0x244148895b0372 0x1ddc4af42918566 0x1c3c159829112a2)))))) (q (q (q (q (q (w 0xe3a0fcc12703f2 0xfbc0f08291808e 0x1c241ab81ad06d6 0xd54209828f0a12) (w 0x1a4412d85490d92 0x210c35186110c56 0x3a40e4872914d6 0x1c3c1cd871908b6)) (q (w 0x29c4ab848b11de 0x44c1fe842d0822 0x15c43cf83b708da 0x23f449b42f78efa) (w 0xacc133857b0646 0x11b417b8a68869f 0xbde1a7870f0efa 0x1c7417b84a304b1))) (q (q (w 0x49e048812703f2 0x1bfc5a486c7153d 0xac42da81c10dfa 0x7e62ab85630afe) (w 0x1b643ba84df0a6d 0x118c38242598c26 0x9d42a28a970b6a 0x1e445a18b49082e)) (q (w 0x7e42d6850d04b2 0x37c07380e30ada 0xd1423684750146 0x2e0c27f870f0cbe) (w 0x16543c5852107fa 0x2e94048870d0166 0x28e09385d30e32 0x7e607481c916c1)))) (q (q (q (w 0x7e438782b30cb5 0x16543c580910146 0x49c2e98719174a 0x21a413f409185f2) (w 0x24604887128147 0x5740a1806d0735 0x49e4b7806d82b2 0x7ca0fcc05b1349)) (q (w 0x5f44c7425994be 0xc1451e42758166 0x2aa43a28a7b05ef 0x1a6c0d781b10cb2) (w 0x9741fe84150fb2 0x3e4158434f8392 0xcbe19784b288c7 0x263a235c9af0d19))) (q (q (w 0x1a443ad84ab062a 0x9fc3ec83fd082a 0xff420a869b0c9a 0x12ce1f78094862b) (w 0x6bc017864d0d19 0xc542f888d70d36 0xc5625583fd082a 0x139a27fc1c10db5)) (q (w 0x3e409a43e387c6 0x1ae405d8b768b4f 0x1e4407380e30c36 0xff420a88830d36) (w 0x17c62c78b708b6b 0x230407380e31759 0xcac12c464787fa 0x2e8a12cc5ad0a32))))) (q (q (q (q (w 0x19c435c83410612 0x18741ac465b859e 0x105c00180eb0c06 0xb3c32d87911692) (w 0x263c23a8a9904ba 0xe12e880507fa 0x2e8420a8001082d 0xc1459d40018f22)) (q (w 0xd041a189390612 0x196e3418af08c3b 0x9241a080bb1751 0x29da32fc61b0cf2) (w 0x1a7a36dc0e70096 0x224421984610c06 0x118613080e311ae 0xcf44d7830d0d19))) (q (q (w 0x72c1b886a48d1b 0x10cc578899c8397 0x2d41fe89e10bd2 0x1a9625580b3015a) (w 0x1c0c19e87b104f1 0x1a9c41586790c9a 0x10cc33481e7035e 0xff44f085e90d4a)) (q (w 0x12ac05980ad016a 0x1af458f8a0a8cd3 0x2a644c786cf0fd2 0xcec30286411746) (w 0x12ac2ca83fd061a 0x1dd604882cf05aa 0x23fc37e84df10f1 0x92429089ab0592)))) (q (q (q (w 0x149c46e898e8efb 0xb543ba833b0c82 0xc3418384ab07fa 0xff4230433b8122) (w 0xac2230c0910b2a 0xe8c36844ff89fe 0x1a92368ca090a72 0x2d42f48b390a52)) (q (w 0x2a72352c2d5015a 0x2b7c57d477582fa 0x46c05d84e309ce 0x19cc33b86150d7e) (w 0x1ec6025811e8f3f 0x17a457881fd03c9 0x39c08b83410686 0x2c437c86770c66))) (q (q (w 0x16540be83c10156 0x45e25580910492 0xbb42d485f10b55 0x1b744d786d08b53) (w 0x92434d86970c9a 0x12c42578ba70be3 0x1b4611e8b388c67 0x9d237cc4970b51)) (q (w 0x9d60be83fd0b6a 0x225a3ecc52315a1 0x2e2447d4805966e 0x16b40f6851716ce) (w 0x11b41668259066a 0x9d432382c10e1e 0x92419c81130b7e 0x2442c5856d0e1a))))))) (q (q (q (q (q (q (w 0x1eec5a286d684eb 0x1f6428682130a72 0xb5416785ad04b2 0x2aba2dfc56d059a) (w 0x1ce43ea86e50e3e 0x2a641a1866f0ce2 0x1d1c001464787fa 0x191c2df870f04ba)) (q (w 0x2a644c7846d08ea 0x2012001c09107fa 0x18722dfc33501f2 0x97400086710d72) (w 0x128c25485bf0e1e 0x9d438581850006 0xff438682491532 0xef2000c0910b16))) (q (q (w 0xd7424f83f500ce 0x2d441be40038a2e 0x2a3c338865100ea 0x37c075812d1692) (w 0x11b426e8b811086 0x9740e4834f0e8e 0x2d9c2df870f0576 0x1c2c384805d0006)) (q (w 0x40bb817d02fe 0x162c1fe870d0672 0x21d438740018122 0x17340488aed1516) (w 0x1c7438680010e32 0x5fc3cb83428003 0x1c2416683e904eb 0x25bc28b80030b5a)))) (q (q (q (w 0x162c25184d516ce 0x193c14b434f8ada 0x97413b82d503be 0x6bc13c437d8392) (w 0x1cec3ea8297093f 0x72412e866f0ce2 0x78c0d78800852f 0xc1418480510c76)) (q (w 0xa5c1a1833d02fe 0x178c2ef85f906fa 0x14612e81c90e8e 0x162c0c2834f0b7d) (w 0x90613b8240852f 0xff402882970e1d 0x2d438e80910492 0x4059870b015a))) (q (q (w 0x2eac27a42978e1a 0x67424b84f114b6 0xa5c38c87710b9a 0x1c7400080b30e16) (w 0x28a454040018e1a 0x191c39c86dd09be 0x11d423786430c92 0xc3419d831508d6)) (q (w 0x12ac29081cb0efa 0x244124859507fa 0x16541fe8632852f 0x13456343158122) (w 0x1cfc31586910c1e 0x1c3c18a84610db6 0xff438582c11706 0x24414b82490672))))) (q (q (q (q (w 0xcee00085210e1a 0x10c4466836d0be1 0x148434887390eb6 0xcc428684fe86fb) (w 0x159c27c825914fe 0x125c2b685590abe 0x145445d88cc88c3 0x181434486cf08fa)) (q (w 0x78a235c30d15e2 0x1b3c0238605038a 0x14e41b58515071e 0x18d440386dd0862) (w 0x1c1437f870107be 0xe9423589ab0592 0xdf420b841506ae 0xff416a82cf062a))) (q (q (w 0x148404882490b2a 0x1d6c2c384308593 0x190c346446b8e72 0x10541d2846b0cde) (w 0xc540e5837d082e 0x244124859507fa 0xcec3b782c90a42 0xa5e000870d052e)) (q (w 0x1440e586a50cd1 0x9241fe84ab0a42 0x2d405980910002 0x1463868297015a) (w 0x18ac39c822d0e51 0x3e4097804703ca 0xa4c05980a707fa 0x2d1a116c0b30e16)))) (q (q (q (w 0x13bc1f983ed01f2 0x29c11682c98946 0x8b6059870b033a 0x1c3c15d8b331509) (w 0x282218ac70d0672 0x76437084a313b6 0x9042f9862b0c6a 0x148412482d5059e)) (q (w 0x2bc43a989aa8483 0xb2412481cb0bd2 0x90418a822d035e 0x1c643b88497033a) (w 0x2d4056870b00a2 0x414b80a70166 0x244124870d07fa 0x14613388b88003))) (q (q (w 0xda0e5c4d51191 0x15ec47a403788a2 0x90642d8a26845b 0x1be214bc56d0b51) (w 0x174423442c98ada 0xcee2018a98862b 0x13f21bec5631711 0x15b412c43a5830e)) (q (w 0xb7616182dc84b3 0x1efa234c6e314f1 0x832235c57105fe 0xcdc1be420d817a) (w 0x966176825886fb 0x11f61fe85b5131d 0x78c49c800f16e5 0x18d435c8a7b03be)))))) (q (q (q (q (q (w 0x1a6c34887910cb2 0x7241fe84150676 0x137e1fe898e8677 0x13d60e48b6f0539) (w 0x2b2227cc1911335 0x14b41cd44fd847a 0x50c2d682590a2e 0xcd40b981750296)) (q (w 0xac227fc58b112e 0x2d922c3c5570ac6 0xc5b545a98976 0x263a1a7cb67069e) (w 0x7cc10f8587132a 0x5ac09f8141047e 0xc1cd83ef00f6 0x19740fa848b030e))) (q (q (w 0x1c2418182c3061a 0x1ba43cf83410686 0x29bc06f85d90492 0xff42ca870b02fa) (w 0x1c3c00082730672 0x24438e87190956 0x16d437380008b6b 0x1a4c30745b58e1e)) (q (w 0x197c1a180bb0402 0x148412486790c36 0x5c00889668be3 0x17c434d84170c1e) (w 0x29bc2f8c0e30492 0x1b6c38e809107fa 0x23cc35645f38e16 0xe1c28045f98656)))) (q (q (q (w 0x11842fc81b90a32 0x13bc17f85710a42 0x125c1fc80030b52 0xe1c4eb8b52870f) (w 0x5dc0bc870905fe 0x118612482670ae2 0x148457783fd0be1 0xe8c100865a8be3)) (q (w 0x19dc50485390682 0x230430b86190dba 0x92429085f10236 0x11842f984af0962) (w 0x1c3c38e80010122 0x2e321d1c70b0b6a 0x64444388e5142e 0x422c82b501f2))) (q (q (w 0xe8e1d185b50e1e 0x1c74048830b09e9 0x11861d1870b01d2 0x644fa8b9302b1) (w 0x1164065849705fe 0xff43be40198322 0x1c741d1830b0956 0xe6a1d1c7190122)) (q (w 0x5940a1806b13ba 0x640ae815916c6 0x1164065849705fe 0x11841d180198322) (w 0x25d428441658002 0x11860748aec8747 0x9641a7822b112d 0x2a2c38c858b08da))))) (q (q (q (q (w 0x5f41338a1b08fa 0x1c6400087610e16 0x2440b2870f1516 0x1734230447d81be) (w 0x3c54a44618e32 0x22ca257c1e303be 0xe6c1208083066e 0x16b41dd81430a32)) (q (w 0x6141a7815d02b2 0x15c423680cb05fe 0xc0c12344f58b16 0x5fc31a84ae8a13) (w 0xff420a833b0d36 0x13d419dc1c90492 0x3ac076870b08c2 0x406f847d01d2))) (q (q (w 0xb82230c09102ca 0x19ac330831703ce 0x138c273846f0fd2 0x145429c42e18586) (w 0x19ac367831703ce 0x225c1ca86370a3e 0xb8425184a9094a 0x1b0c56489390586)) (q (w 0x186c46086dd0cee 0x5f408d86170c32 0x1d84545870b0e32 0x16c400082730b2a) (w 0x24412481650b16 0x902170c4610e1e 0x83c147851706fa 0x61406581bd0b5a)))) (q (q (q (w 0x11b427a8b6305fe 0x235c107c58b0ae2 0x1dd438581650002 0x7240ef43178122) (w 0x1b0c49c87bb03fa 0x186c18283090c62 0x273c3a488c10c2e 0xcea23ec24902fa)) (q (w 0x1ce43f38a7b11b6 0x105434d86910cb2 0x1c2c10781c907fa 0xc5c25484a508fa) (w 0x118404881650002 0x198c38c42e185c2 0x596000816505c2 0x5ba170c8190c21))) (q (q (w 0x6c413e43178286 0x1e342a488808677 0x193c0ef446181d2 0x1adc574447d8536) (w 0x10cc3bf873908de 0x186c44244af87fa 0x10cc25786a716aa 0x2e12257c0e907fa)) (q (w 0x59227ac04f02f2 0x2e4a08bc70b022e 0x87c26b816b008a 0x26403282530442) (w 0xe6c03d83ef012a 0x1c240c2805d0006 0x2c2ec86ab0916 0x1b0406f80ed0c1a)))))))) (q (q (q (q (q (q (q (w 0x9cc373870f0616 0xce408b81130002 0x1c6438e84ab0122 0x13fa022c165085a) (w 0x9045a985cb0462 0xbfc2b8858b069e 0x45e048832d0af6 0x14b41ce896f06f9)) (q (w 0xcdc5aa85cb072a 0x24134802903e6 0xa2c25184a9094a 0xafc25787a90f7e) (w 0x6e40de81170e1e 0x1c2c0be82ff042e 0xce42c58165014e 0x11400085710122))) (q (q (w 0x9045b38b3c822f 0xfa445582468443 0xcdc5c3423182fe 0x1ee4482437d89aa) (w 0x12be15a826700a2 0x5443989cb0c59 0x94a26bc3fd14fa 0x25404c8065044a)) (q (w 0xf7c1f4870900ba 0x13fe28f8a3f135a 0x172c14d83030f69 0x104a2dac55d04b6) (w 0x1f9c53d88db016e 0x18ac3c8873b0e72 0xa3c0d681df0c5a 0xff426b84ff0b6a)))) (q (q (q (w 0x44c1398339014e 0x2de0e48249030a 0x194259c07b0965 0x6f459a4127824e) (w 0x1e40b98b6306ca 0x1740938241066e 0xd3c05b817f0e12 0x1c3c0c282ff0b16)) (q (w 0x29c0008571095e 0x45c107809102ca 0x1c6404880450002 0x2de0c584f2808b) (w 0xa4208bc3f109e5 0x14a447f412786d6 0x20c5a98172841f 0xafc0c5832b0b52))) (q (q (w 0x6f428b828b0736 0x122c43285ab0ac6 0x7b419c82ff0f9a 0x125c16480910e1a) (w 0x594053870b0166 0x2bb2048c56d008a 0x244089804509b2 0x1bc28b8a7e8123)) (q (w 0xcac0e983870b0e 0x62c17f856d16a6 0xe94396839a80df 0x3a427a87090006) (w 0x28c4037870f0616 0x4fc0a0800903e6 0x62c0ac815d0286 0x6f417f84970492))))) (q (q (q (q (w 0x1c2c17f82170372 0x1c742b68165014e 0x2442e987130b9a 0x112037c001008a) (w 0x603780010032 0x1cec39c86150055 0x190200cc66f0ce6 0xaaa015c245047a)) (q (w 0x204a022c5590ace 0x2e5413e406f8fd2 0x18fa048c26101c6 0xb3c16a8af1041e) (w 0xfc427741658da2 0xa4643084e6841f 0x108a164c053143d 0x16a427840238046))) (q (q (w 0x1c642e9877711c2 0x1434485434f8e26 0x123c229834e870f 0x1b441a0434f8e32) (w 0xfc657883a5867e 0x572245c45314d9 0x252257c06301ae 0x5860a181611512)) (q (w 0x131426bc07b02e5 0x121c24c839a89eb 0x13fe1228af0890f 0x586031818b02c1) (w 0x13fe19f84ff0685 0xfc427f81e71671 0x13fe12f827a87e3 0x14a645085611399)))) (q (q (q (w 0x222b8c0c51135 0x7dc1a145b5818a 0xe6a0fbc2d504fe 0x39c3d8436786ce) (w 0x17ce08487ea8be3 0x12742c68409103d 0x18160d78a3c8b1b 0x280c4e886530e55)) (q (w 0x1812306c4ab0616 0x12744dc460584ba 0x187620184328c1f 0x2e62ef86090171) (w 0x2e22efc187167d 0x70c411409f813e 0xadc09a40b98622 0x182603a8094826b))) (q (q (w 0x5ba319c2b710d5 0x2c641ec463796ce 0x1916322811a87b3 0xaa62ad85690551) (w 0x482323c0e906a9 0x151c1d140a38146 0x11842a588810536 0xc9e19384c28747)) (q (w 0x7241d1c0e90745 0xc9e296832688c3 0x130e247856f0a51 0x14a622983f309d9) (w 0x762077c2b701dd 0x914598464f8392 0x11fa32dc343067e 0x13456f447f9522)))))) (q (q (q (q (q (w 0x198602688988cbf 0x198e22b80cd0845 0x292a334c5650a01 0xad42f6466b86c2) (w 0x15ac1408a568d13 0x15ae29088cc8503 0x17aa346c0eb15f9 0x9f2349c0af0152)) (q (w 0x9f612d85691372 0x10de0738371086d 0x2b52352c40514e5 0xa5428546ab8342) (w 0x2c3a14ac7e7118a 0x15fc5ab46c18496 0x6f41b485008d9f 0x1b4606c8a5686d3))) (q (q (w 0x39c02583710e61 0x140c4e889a08db7 0x14c2281c4ab01d2 0x1114115853187aa) (w 0x17142e385610b0e 0xd9c21046e78af6 0x1be6059811a86cf 0x83a395c1c315ad)) (q (w 0x2de429d420f898a 0x1cc624189ee8e5b 0x2caa021c0430561 0x438b473f8972) (w 0x113425e89548e8f 0x1d4e2bc8a668e93 0x2e2a3b3c54d0ecd 0x1dbe2e9844d0982)))) (q (q (q (w 0x16923bac5570fd9 0x16963ba87670f8a 0x16ee25685270b75 0x2c409080110831) (w 0x1ae43c886c30c36 0x47c006811a8ecf 0x7441b883a2801b 0x246c00685ea8eef)) (q (w 0x19bc339873b0c2a 0x1e3659889868efb 0x16ac2d6858b0bb1 0x163c17381468b57) (w 0xb9e16d849e828f 0x103c13781070149 0x15742b4843a814b 0x19043698514820f))) (q (q (w 0xcf616b833c8877 0x1eca24fc4bf0ea5 0xf6c5264495892a 0x1d4e0b9857907ae) (w 0x28723cbc0ad1605 0xc4282479f821a 0x9244b340318a0e 0x21ec4e347b182fa)) (q (w 0x1ed624884228f67 0xd0a3e2c10d1435 0x29123e6c24d02f2 0x65c4fc47eb82f2) (w 0x101c45047ed8ba2 0xc8415848018922 0x167a402c57d021a 0x2c42f4481388e6))))) (q (q (q (q (w 0x1b245d948158156 0x55240cc6550cb2 0x99c538481d80ca 0x208e10188f0903f) (w 0x1cc23dac4550f69 0x14c30447318b9a 0xff43d9873290c3 0x16843bc890e8f67)) (q (w 0x21a60bf88b690cb 0x1ad63ea87410d69 0x224a435c47909d1 0x9401148758392) (w 0x960cf89328047 0x77a43cc6b50d71 0x92419e487b8492 0x126c244839a867b))) (q (q (w 0x15de2bb898c9103 0x15da443c7690699 0x61410645778816 0x110615b8440841b) (w 0x1ed2446c4b71421 0x124457547b5819a 0x109400f86b29123 0x12443da89b1026e)) (q (w 0x12ac4b946b3833a 0x224e064812e8f6b 0x7245af88191449 0x196436388569137) (w 0x215e25588d68d8f 0x138226fc47709bd 0xd4240bc477102e 0x2a8c37548ab85ea)))) (q (q (q (w 0x98c39548b78dee 0x22e61f084b48e57 0x1bfa45dc24b1565 0x1b1e2db87050d8e) (w 0x5c2357c6af0e4d 0x3a435748c58286 0x15f44d146af8956 0x4340c4816e9193)) (q (w 0x238622888c891b7 0x1cda477cb5b0b95 0xf361e883cd0e9a 0x20c23a6c4a31595) (w 0x15e41ec4015802a 0xa8c22243d98b9e 0x1ac1de42a38ad2 0x11443a6444586be))) (q (q (w 0x2c437184128e9b 0x102c0628a568dc7 0x23ce24887d691e3 0x214a47ac075012d) (w 0x214e12786ef05ea 0x109247dc5911321 0xc2c1a0444b8896 0x2bc41d4868291fb)) (q (w 0x16dc2ce859f0962 0x1d6c37b88cd132e 0xea62c086430c9a 0x2c722cec3f510c1) (w 0x24160c386ef0636 0x504158808502d5 0x2c9c1de492d84da 0xdac57989689263))))))) (q (q (q (q (q (q (w 0x43421f843d0ad2 0x684248848a9267 0x24de06a80268917 0x288a444c889121d) (w 0x16b24a8c1430976 0x9140f549558932 0x6e448f4957847a 0xb8e2ba831905c6)) (q (w 0xc6606180d50011 0x247e15b83230699 0x24c23a3c7470e29 0xee41dd83b5075e) (w 0x10242448420875f 0xa9c13382c0876b 0x34400443b98562 0xb0c49f40c18182))) (q (q (w 0xa2c13580088777 0x24fe1438575037a 0x265a20cc6e30831 0xe6a371c727043a) (w 0xa72393c481091a 0x20b61fe80e9105a 0x4d24adc14102e1 0x214c04d413581f2)) (q (w 0xc9e2e8832692bf 0x13e225cc4b90e61 0x65427a44f988b2 0x1236246852889eb) (w 0x1cfa1b4c57506d1 0xc6c0a345298b22 0xc6e26783cc828f 0xb8a1e6c56f12a9)))) (q (q (q (w 0x63c09a42e3863e 0xc7e26a8752826b 0x236a07ec0fd0881 0x61c2fc44418642) (w 0x17e60cf88528adf 0x2972048c0a90121 0x15d414047318742 0x104c00a84148503)) (q (w 0x121425d80b6802b 0x564268014816f 0x10ca242c1430735 0x1e0437f8115100e) (w 0x45625585211196 0x48408f80e516a9 0x125c17f815c8e7f 0xb1416182988ea7))) (q (q (w 0x1676033859c858b 0x1e062bc84bf13d1 0x472426c0c5136d 0x14da08ec04d0162) (w 0xbb4390443b8876 0xc5e0c283168a6f 0x16c4494721899a 0x72429086c690a7)) (q (w 0x236e24a89849127 0x22824aac143140d 0x29d2240c4090902 0x92c54a49698152) (w 0xbda4b9c1e103be 0x12ac44d42f78e8a 0x50c477489b81d2 0x5140aa48ef8b22))))) (q (q (q (q (w 0x2362047c08f0dde 0x51613380cf017e 0x291a4bac54f12fd 0x114450a497f8aa6) (w 0x103c3ab498781fe 0x48207ac44f01ea 0x21aa32fc11b0cbe 0x12a425283950fd2)) (q (w 0x12ac371486b95ba 0x263e0be893c931b 0x141e29281c50a0d 0x1df635f877d10d5) (w 0x2b243d38677039a 0x7360be80e9047a 0x1df6074877d0ced 0x7ca00cc0e90031))) (q (q (w 0xac4496899183a6 0x18fa496c1090656 0x1740cc4995902a 0x104a0ccc43d06f2) (w 0x21ba4cdc47707fa 0x1744294486f8ada 0x1b9e08686e68a53 0x662052c13f0149)) (q (w 0x62c448419988a2 0xe6447d499d898e 0x236e22688da8733 0x23ee0aa81411049) (w 0x29224d0c5210521 0x156c34449a381b2 0x17e404945538aa6 0x1224458409385ea)))) (q (q (q (w 0xcbc26a81708913 0x1e442998bb08d13 0x20de23b8415106e 0x1bbc128876912b5) (w 0x1cae132872a9163 0xe624adc0551351 0x35c2da43998992 0x1d8e06b87628993)) (q (w 0xa6a4d4c0b314c1 0x2a9416d88571732 0x11dc12e89c901d2 0x1d5434d864d0cb2) (w 0x1e1451b49ab8166 0x12ac26f42e785ce 0x874017881089bf 0x2d418082db05a6))) (q (q (w 0x1ed4516877f015a 0x12ac26f883d0b02 0x22017c47707fa 0x12ec4aa421d93ee) (w 0x253c2ae89148603 0x12ee08280c5027e 0x1f5c2a684d11101 0x24ec25d80090ec6)) (q (w 0x2ad225dc449080e 0xa6c14c82c50432 0x214c4d2812e858b 0x1d8e4d1870c89a3) (w 0x19b23c2c59d0735 0x2394004826f081e 0x19b60808451130e 0x24e02c80630125)))))) (q (q (q (q (q (w 0xa9a159c2b30e19 0x1c3241ec0350066 0x1cd43864915929a 0xdce01683728e6b) (w 0x16ba396c72d0685 0x21e427145af859e 0x24ee059875490f3 0x27fa4a6c75b14a5)) (q (w 0x243c42086710a8a 0x9bc3e348418492 0x2b224a7c68f0012 0x15c4004488b9116) (w 0x25dc1f84571895e 0x261e126872c92ab 0x268e3eb884d0011 0x22b24d2c65f10d5))) (q (q (w 0xc844a548ad834a 0x1a4441b894c9297 0x12ac1fe893b0166 0x2b144d548378b02) (w 0x43aa871a9277 0x9ac063828e929b 0x2ce459884fc9357 0x1876252861c89fb)) (q (w 0x9ea11bc2371591 0x192c552829b1402 0x26be12e80e90cae 0x7324d8c2d71391) (w 0x5f443586410612 0x643be86bf060a 0x9d200cc17d0cee 0x22d457241cd849a)))) (q (q (q (w 0x2da455e875484eb 0x1d7437e82d70f22 0x1d5623b83fd0f46 0x1cae14c872b0539) (w 0x5c23aec0fb1285 0x20723bec079066e 0x4fc3be824110b6 0x19412040c38186)) (q (w 0x291a40ec77d02aa 0x8e49280db0046 0x2b32407c939101d 0xa6614c872b0a22) (w 0x221405d8b5515a5 0xb3e16787988e57 0x1a64157c2af1739 0x24960c489888f33))) (q (q (w 0x250e16b8019121d 0x14e429f83a10fb1 0x2136248884c8743 0x4162078105087d) (w 0x11dc1fe81151735 0x72443d41158b02 0x21ee178870c887f 0x202a178c2f11019)) (q (w 0x15e4267873707aa 0xf8425484e0899f 0x1b46368870c8e6f 0x561fe87910029) (w 0x135a406c4d51649 0x1584213498989aa 0x7444ca49b78a9e 0x11443ae4995839e))))) (q (q (q (q (w 0x364386437586ea 0x32e065870c81b3 0x5ca3aec2d70bc9 0x20d24dcc1750292) (w 0x1c3241ac3e70a1e 0x11c441d426b84d6 0x153c48649c78b06 0xae615c870c921b)) (q (w 0x1c3217dc2fb0e19 0xa2438641b7836e 0xa36146870c8513 0x1c3235dc6bb0e19) (w 0xa2c38647258e4a 0xa3e147870c8517 0x1c32143c2870e19 0x9cc06e475f8ebe))) (q (q (w 0x15d62ba870c81bb 0x1c3206ac0d50e19 0x31c38640bf817e 0x33e067870c818f) (w 0x1c3206dc0db0e19 0xad43864285850a 0x99e133870c856b 0x1c32134c2690e19)) (q (w 0x6e438642e985d2 0x6f60de870c8373 0xaf2160c2730581 0x9cc15d42bd84e6) (w 0x6fe13981be8577 0x1c32141c2830e19 0x213c38642ff85fe 0x17b62f6870c909f)))) (q (q (q (w 0x1c3242dc85b0e19 0x1ee438647618ec2 0xbae175870c8f73 0x1c32413c8270e19) (w 0x85c3864917922e 0x25ee4bd870c842f 0x1c32069c0d30e19 0x1f0c386485590aa)) (q (w 0x231e463870c8f87 0x1c32113c2270e19 0x904386405180a2 0x272e521870c8483) (w 0x1c323d4c7a90e19 0x1efc38649cd96ea 0x11ae235870c8f7f 0x1c32110c2210e19))) (q (q (w 0xda438642818502 0x2746591870c86d3 0x82240fc81f0e19 0x15dc386420984e6) (w 0x82e139820a8aef 0x1c32171c2e30e19 0x9cc1d74937926e 0x9ce1398930875f)) (q (w 0x1c3218cc3190e19 0x26d43864931927e 0x1d4e3a9870c927f 0x1c324bac9750e19) (w 0x514386497f92fe 0x154e2a9870c828b 0x1c324d5c9ab0e19 0x207438640c38186)))))))))) (q (q (q (q (q (q (w 0x8e011870c903b 0x1c32177c2ef0e19 0x152c43642f185e2 0x3e008800f082e) (w 0x4612782f5011d 0x9d2047c0e51621 0x32459a40e596b2 0x1c360d7827e8a97)) (q (w 0x1402436c49b0735 0x2bc19d49b58aa2 0x255633c89548677 0xd8e02983630011) (w 0x1cb24ebc1c90e1d 0x1aa4487472d8a3e 0x216c46882408d53 0x276e5a9856e91a3))) (q (q (w 0x2e4a4eec0590129 0x2d4c0b9816f00ea 0xba414749e1866a 0x245c10e426984d2) (w 0x87c1148098843b 0x13da114c85b0342 0x11345be88e3145e 0x15cc1b342e98e92)) (q (w 0x19a21b3c447080e 0x36c013842713f6 0x109e2bb8009037a 0x2db222ac4550d65) (w 0x260a334c3df07d2 0x1c24036817b009e 0x2d9c0a0859d03e6 0x5cc0b582f509aa)))) (q (q (q (w 0x1c74387871103a6 0xec0e081d91562 0x1c22036c189007e 0x6241f48669120a) (w 0x128c25587ca8d67 0xec0c486b300da 0x76201fc035007e 0x1df442d406d8956)) (q (w 0x189c0ff4711903a 0x1f5c2da41ff8a22 0x101c22489228b6b 0x34410485008c4f) (w 0x82621084230aca 0x1d2624184931309 0x1c6a3bec5490e0d 0x103418047cb8002))) (q (q (w 0x232408085528faf 0x15342ae828c903b 0x1c2448c8934851b 0x3fc09741ef83de) (w 0x2bd207fc05508a2 0x2bd22a2c5450ffa 0x1ff632a86c70d92 0x1a76185869d0a42)) (q (w 0x23260e4830b0d8d 0x2aa2471c24b1431 0x14723fec1c90ffa 0xd2c15d49238b46) (w 0xaec09b41338266 0x4ce099832902be 0x6ec2808211004d 0x172c11681328377))))) (q (q (q (q (w 0x92c36241339682 0x1c5c38787090e36 0x82c38e88ad0423 0x15940dd851d0a02) (w 0x25ca1a5c4070ae6 0x18ac53d89290c0a 0x1b440c8311061e 0x72412e84ab0ffa)) (q (w 0x1c3c38e87190a42 0x44c1a5868b0e2e 0x101c099800b06d6 0x15940dd855b0ac2) (w 0xddc06080090ae6 0xe3c1ea83d307ae 0x284c0fc8457072e 0xaec520434b86c2))) (q (q (w 0xe3c1bb80c10696 0x115c50981f906c2 0xc0c07c88b28697 0x127438d82d70f4a) (w 0xf5c389871d0492 0x15940dd81330cd6 0xf4c06080090ae6 0xd841c783d506ee)) (q (w 0x15842038a1303f2 0x4d41a584570ab6 0x284c0fc84570696 0xda4491828e8267) (w 0x19ac0dd8133037a 0xe5c1bb80c10012 0xe3c2b285690ae6 0xd8450981f908ae)))) (q (q (q (w 0x1c6a060c40910da 0x30433141339082 0x1ad433840c186c2 0x194443a413590d2) (w 0x37c15b86b50e1e 0x1c4c0cd84d1026e 0x72423e434b826a 0x37c15b870f04ba)) (q (w 0x1c4c0cd84d1026e 0xd2e125834b05ae 0x14740dd8a350011 0x1c241a581ad0a02) (w 0xe6c38d871907de 0x334331835b08da 0x159422b83610ae6 0x10240608a3103f2))) (q (q (w 0x8ec5a741bb9426 0xeb410483cc8697 0x15842b9839b090e 0x8242d6435b8812) (w 0x139429e42098ae6 0x8221b4c5210956 0x1c3a104c561093a 0x7040e4830308c6)) (q (w 0x156c290806d1536 0x1e2a036c75b0ad2 0x1c7440585cb0a12 0x1b8436b867900da) (w 0x1c64384824b0a7e 0xf3c104850d0e2e 0x16541ad83d107de 0x156c22b83610376)))))) (q (q (q (q (w 0x28c41ef84070ac2 0x1c72036c4090182 0x176c0bf85c106d2 0xf7c24e87350e26) (w 0x92c38c871708da 0xf441f783cf0e12 0x1b406983ab0736 0x102420380c11462)) (q (w 0x1b62ad85610ad2 0x2952060c3ef1241 0x12ac4c0406d80da 0x6ee204839a81a7) (w 0x170a021c0410085 0xc2eb4209865a 0x122c107899d0736 0x114c24084911462))) (q (q (w 0x5f40bc87190e12 0x5dc036870b0e26 0x14c0608784841f 0x6b4476853886b7) (w 0xd6c38486c10496 0x1c1438086350dba 0x1c742c085211196 0x24210872f0aca)) (q (w 0x23cc248884d0946 0x5dc1b085731122 0x1c642408a3108a6 0x83c19c834f0e36) (w 0x1b121a7c06d0e16 0x3144fe435b86d6 0xf4c1b1838e879f 0xfbc03d823f1162)))) (q (q (q (w 0x268c2ce81ba87a3 0xf3c1e888810842 0x83c0bb83610ae6 0x1c2c1a7817b0e12) (w 0x226c38543d180da 0x112438b834f00da 0x1d6c3ce43d787a2 0xf5c38744638e72)) (q (w 0x1da438e816b0212 0x6ec0f788670286 0x1d42ce80530736 0x5ec384820f02ee) (w 0x11f6036870b069e 0x24e00480930ae1 0x42438e889b0e1d 0x8fc458890516ce))) (q (q (w 0x1d42ce847d07de 0x1c2410781770126 0x1b4385834f02f6 0x24e1e884490e2e) (w 0x82c1eb89150e1d 0x2d9c28081550e3a 0x147417281410596 0x94437788b10ed2)) (q (w 0x12741f7807b047e 0x24c440841f0936 0x83c0bb83610ae6 0x1c2c1a7817b0e12) (w 0x49c3d100da 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16979255381),(1,16980222097),(2,3099287203109908037636),(6,1261025489527685125),(7,841892317138354110433968857093),(8,58337201664465264966770825),(10,1032479776197290041062290268238),(12,794795287732137292852000817177),(17,73752592536779441709293620),(18,7637821338010592051336),(21,224854490431537),(23,38388006895679902000259104),(24,13209336990734278639694),(27,999917325045055623),(31,1022604970490998299484488392729),(33,9076694405056833142919),(34,1022421581367271574),(40,100615582687284),(52,7231902889799566033029),(54,1745049),(55,15829143937223385366560),(66,113260906021007),(71,1261038133911388167),(72,3209972179399069605907),(73,14295384097),(79,3099161103420054618116),(80,12544200348019135275027),(81,18135842811238431282331656),(82,118209782120595),(91,140752589643984),(92,1396185707164639279),(93,1261054627055607813),(95,84122639949876),(96,7969925792727263412359),(97,9408839364679943987252),(99,117107988783156),(101,10268876852),(103,84122639835188),(105,314466089639706018971379728392),(106,10000310324),(108,14295408692),(109,117107988668468),(110,7822104116319625445429),(114,520014602449234964373225888542907848818741),(119,1153027619761283225),(122,1148541614467260563),(126,65289927228437014676447367),(127,968361891083747463),(130,1108007568621101203),(131,999917878962077875),(138,4686035998007800537113),(139,77379554490089513927573649),(142,1261054626585821189),(147,972891881875234825),(153,76166311425208523954585620),(154,309514329666964400009510158353),(162,74356280539203977664962612),(163,1139516821147631763),(176,8301732974134400450693),(178,122106193677446372066238496),(192,10625761480155072831512),(204,999917325045121169),(219,95118829854772),(220,11611185204),(221,117112150016204),(222,11074052148),(223,94569074032693),(227,3468379744108645072903),(229,1148531716178313370),(230,3579091732649453518865),(236,227057674731558),(237,10330397378002202861588),(245,4648863265240792809516),(247,7121222423157882814480),(251,96725429056282854917668884),(252,10268852361),(253,202317522141229),(255,37782953514402599168942084),(260,77380661420849021798768812),(261,11074117685),(262,122060555886739),(263,14295760929),(264,9298122883535094145094),(266,1720444884831576111),(267,73751559392983584225787956),(269,1216014784571498502),(270,123709487611956),(272,9445881514499845226548),(275,9076622339214444511284),(276,68009752050129702776537140),(278,9408965508355497320620),(280,436899745752399889),(283,122113314134169622902423577),(284,7121298999747529670705),(287,114361021644945),(288,140199410892852),(291,1441205211435089937),(299,12886352016),(300,1139548159443656878),(307,12282388532),(308,1098981124422664244),(309,12013690932),(313,604186074133542064869787336757),(314,7707625171273678506501643878965294),(318,11364185258433106583588),(320,619044376919515667490627952692),(321,103916265316404),(322,101715899752500),(323,846777896022474804),(324,9002857885867223318580),(325,9002857885867223187508),(326,1112490274037334068),(327,9002857882567748780084),(328,4058720597062371901472),(330,15237506048676554334263),(331,140754468700334),(332,940928126220009526366031757316),(337,74357129229051205103542439),(339,855785096552431766),(340,950363987329343654),(343,1265564827779276817),(345,106115288719412),(346,101717107744820),(348,106115288473652),(349,105565532897333),(350,101717040627765),(352,105565532651573),(354,767560303418801815193890627606),(356,891803995751981191),(359,19647332230744382502076436),(360,1711436584052072507),(366,311980235037594164794558038020),(367,9408708772937214402710),(368,1265541735216627734),(369,106115691372596),(371,4612235508163019161645),(372,140752589611168),(373,139100905914420),(374,16980091054),(375,9002880403865360244788),(376,137451907014708),(377,9445881522748867059900),(378,12953559214),(379,6287762398346222593807962087768068),(381,12684992564),(382,981896880765157521),(383,16980090932),(384,137454054760658),(394,140202833805505),(395,999919526551429270),(396,10000318516),(397,9445881502405955821775),(398,140200686117036),(399,9408807865323961450646),(403,1148541613930717359),(405,12819292332),(406,140200551833772),(407,17114325164),(413,1387137825643896837),(414,1441220604597878837),(421,24696717359),(423,14294974497),(425,1148541614467588280),(426,1261061223655587857),(429,7342376167214393253936),(433,65289853509022959646417033),(435,8302025744948517314766),(436,38386973855493775792930848),(441,1468220762757849097),(442,14430101657),(446,1148555360443424943),(451,9445872497404448899181),(457,1837537923642941517),(458,224306412503116),(460,1153061708849963223),(464,111225160320150052597530668),(465,391851654179504153),(466,14906410399176365350944),(468,765085332285319236583472726060),(471,1099002567650811957),(474,1098998720098902212),(476,74356022311808544367902870),(477,4021678473083544305710),(480,1062190940680720776838831611925),(482,13209454077727453339680),(484,115465033918169381509677135),(485,202316515500080),(486,9335178530960543686844),(487,14497259667),(491,117106511634465),(492,1148557007630491841),(497,12986944728737727643665),(504,14906410433261427138592),(524,841827035144207538489986850822),(529,990910679573102740),(531,623995532244780965253239324724),(533,1396149973036736534),(539,1540282755445891079),(541,911161349673091961801796861996),(542,999917878962077846),(543,162732083437604),(544,999917327729746074),(545,140202229817479),(546,1062970472298815621),(549,73752592523266991143436312),(554,9003024534996757192852),(559,32946733884750297332498436),(560,47833453879321),(561,15237582622516214161430),(562,126035128804232467466305562),(564,841837008782219359177322577924),(565,139100570148916),(575,4575211414528975290444),(576,15101288661),(578,13826097307),(579,139103053717710),(580,986405429000274068),(582,1153045214564884685),(586,1013431976446238880),(591,1148557009174143191),(599,8117526762517664243845),(601,932333093527847048),(602,4649007398023202455628),(604,1148557008301678808),(605,14899929301),(609,1153060607929000129),(612,14295408774),(615,77380661434343326463181007),(616,7969714099905612644498),(619,8191286718314249896081),(623,38388006895679902000087060),(634,1013423728363749521),(636,140752589545625),(638,8194885790819266971784782083883033),(639,1387141674538803220),(641,4685909891719199383577),(643,24025776175),(660,1148541614736023735),(661,572024226576769071),(664,16040648878),(666,7748358370276404903086424935211057),(667,1139548160517644462),(674,4686026997953894735910),(677,7231862351355404419205),(680,1022438075987951764),(681,7785350241959946649652),(693,210015244476503),(695,999899734134145169),(696,8117526762517664243846),(698,2007092),(699,972894630654926900),(707,1130507972356915350),(710,139103120875733),(718,112710680453255),(722,633901773380059439514267467926),(723,7969822202790015082632),(724,15101321420),(725,76473561164705937688625340),(727,11363577191111498047513),(730,990910679572717702),(732,1720444882952626235),(733,1720444883154100286),(735,9408965499556786864281),(739,1153061708313116862),(740,123709488226454),(750,342311506039324676),(751,1139531663681945745),(752,216055242866692),(753,218254266122244),(754,4612100396326377136148),(755,124824616366432827151122451),(756,222652312633348),(757,224851335888900),(758,74357940746170611323273268),(759,15385147558008749203476),(760,1261055726567235591),(761,950360688727212167),(762,176478864670768),(763,38388006895679902000398401),(764,990898032773046412),(767,3481873),(768,3547409),(769,126033542186047456325828627),(770,6287762396230307252567782931447812),(771,2361467000100808409132),(772,7674566190327542120583),(773,10805051408),(774,38386973832963681350492182),(775,139102516822037),(778,3449113),(780,3514649),(781,3547417),(782,1540284404982276118),(784,3318043),(787,140202162692303),(791,3449129),(792,3481897),(793,1153027620096893081),(794,3547433),(795,9408758316380198224022),(796,216060075294796),(797,217707194990636),(798,220458121805900),(799,222105241501740),(800,224854020571180),(802,18135842874288826065534996),(803,10330613578273650843665),(806,3547445),(807,227057674731575),(809,3137847),(812,3547447),(813,14906410399176231149600),(814,4575067281746565644332),(815,15090697708020980457492),(816,1261037034869563397),(820,6493974567960594620497),(822,968375087236645017),(828,3547457),(829,3252551),(830,102266125279367),(831,3318085),(832,3318097),(833,222657145061452),(834,124826092304153396034289690),(835,217709342736460),(836,9408771817283475685518),(838,1787976884513071108),(839,100615582834820),(841,1842001386330562566),(842,1148539963320828054),(844,1261061223655571473),(846,571992890495377446),(848,1531278304836354068),(850,1540282755445891091),(852,37782326356633688952012820),(853,1013431976714764433),(854,8191178623127905370262),(855,38388006895679900456771609),(856,4649011904371877331020),(857,7121118830470445670481),(858,15385147558008749203492),(861,101166680678452),(863,3514721),(864,162730137034769),(866,4686035992509101301808),(867,4686022494354066038822),(868,3481959),(869,9445881521099733999806),(871,1720513054888149039),(872,120960574963764),(874,486442088486084625),(877,423386195876323335),(878,3481969),(879,7563957791725995524232),(881,1720444885033271343),(882,15384967400829514850324),(883,9445881505704490549431),(884,436900842579329041),(886,436896997912608790),(887,106115355779217),(892,10330559516384881221654),(893,1787959290313760772),(899,196819158614071),(902,1387141674136084500),(904,77077212075461949636354100),(911,1540284404713799759),(912,1148538314254655638),(913,1139548160517644349),(914,9076653869361651695668),(915,123709890928846),(916,1540282755446382614),(917,123627313031444987096858649),(918,72237302579017722796310560),(919,77077323026176458423279776),(920,4575211414528975315022),(921,11363577188362450542617),(923,1585320401323089999),(924,3383639),(925,3383607),(926,18740379584583234373206036),(927,123622995615113317506555912),(928,3416445),(929,3121505),(930,1396151622304153647),(931,16980295892),(932,1139534415615680711),(933,210015244755006),(934,118210788794463),(935,2810137),(936,4686022485559650959430),(937,9335065899184054960180),(938,38388006895679902000357431),(939,9408852906269715611798),(940,1148536666665402521),(941,3383679),(942,4612100396326712680468),(943,846764700742025268),(944,140200014716980),(945,14430150708),(946,572025879401300048),(947,13023815693936053395461),(948,12953575596),(949,7969862735735947444360),(950,14563876948),(951,139103322169537),(952,14563409944),(953,1148557009576755393),(954,1130522268155822230),(955,47832447000583),(956,3121473),(957,936832844864536709),(958,196817279442995),(959,29319919527919614859411478),(960,9408852906269715611783),(961,4686022487209388146720),(963,1783478785128718412),(964,9445881521099733917889),(966,1000275199001013014158245199894),(967,1148519072331612310),(968,3416405),(969,29319919527918515348176916),(970,29319919527907518755242016),(971,1787975784867209222),(972,436899743067701265),(973,3449173),(974,115465033918161135642271766),(975,968378385771675814),(976,123709487784071),(977,115457101809195093984813111),(978,4686035980413936566320),(979,19647332212727234408218646),(980,1112492474402766900),(981,1153061709118447799),(982,11363577185613537116185),(983,61151627840759842286550525659614412832),(984,3578961104068319281160),(985,26297272838395678129823769),(986,38388006895682650913603616),(987,16980549716),(988,9002839868169843277876),(989,3320765255823988736044),(990,16980549684),(991,1098981675520647220),(992,118210855846020),(993,9335178524913699397684),(994,1148536114761842854),(995,9408695262688423854230),(996,1148541612990840974),(997,8322211925),(998,1441187618913198097),(999,4685909893919564873760),(1000,972861642219094152),(1001,9408852906269715513494),(1002,3416373),(1003,137454054760663),(1004,499949041762123820),(1005,25692699239112873404039188),(1006,14563876950),(1007,9408708772936409096342),(1008,1724914395571945504),(1009,3514709),(1010,9408852891972372971662),(1011,3383655),(1012,224306882363473),(1013,1261043631469527057),(1014,1148541614803255489),(1015,7969714099905612636296),(1016,140204712886465),(1017,4686035980413936468000),(1018,1391681012522254396),(1019,118761551708308),(1020,1445688469291941908),(1021,972861642219094161),(1022,572017629976780853),(1023,38388006873149807692054560),(1024,15101255893),(1025,972878685320454277),(1026,968380035039117478),(1027,3449175),(1028,1099008066618687525),(1030,77078245480468785201938582),(1031,7139648368056976592122814266392580),(1032,2140029502323630850052),(1033,14020088513048997437500),(1034,1824004580007124998),(1035,37783433305411993446514748),(1036,170982581714982),(1037,1387141674270367780),(1038,67103352950426297189957684),(1039,77078245471472032650027060),(1040,16980336855),(1041,1099002567047127213),(1042,7121298999747664085137),(1043,118210452439092),(1044,314474552489432276285918773270),(1045,3514711),(1046,26297272838396777641328665),(1047,1265559329550417942),(1048,405366852517666820),(1049,1711437685778513980),(1050,4612122918173945593888),(1051,38388006895679902000259097),(1052,12544200349122673680409),(1053,37783433305411993916112928),(1054,855785096552194183),(1055,140204578291884),(1057,28412966863738020437475350),(1058,1711436586065338413),(1059,140750441873553),(1060,3210116308882340356121),(1061,4612100396326712680473),(1063,9002857885867558862900),(1064,238047488950280),(1065,972865490711134341),(1066,101167352094772),(1067,38386973855493776128262164),(1068,4612172457770383466516),(1069,12685000756),(1070,563000535318634528),(1071,15385147560759206117436),(1072,936836693155217543),(1073,3984933619668022067232),(1074,4612172457769041362976),(1077,15054128499941815541792),(1079,1139548159443697837),(1080,1265547233580154912),(1081,162730942308357),(1082,170427993726998),(1083,999903581619536019),(1084,309514329740872973494287368224),(1085,12953559092),(1086,1771058585455820980232),(1087,26297272838392927807021076),(1088,14832804046),(1089,27808430166941764950343700),(1090,1261038134381191175),(1091,7121289990348714901664),(1092,2398346963153747886088),(1093,240180014953544966570481205268),(1094,9076811514592278274198),(1095,12618144956902162473030),(1096,1013431976244936864),(1097,69827176153143),(1098,990898033511268492),(1099,1148555359906676919),(1100,10330415389651463372805),(1101,572010484828921881),(1102,7674638263316085088398),(1103,15790975927630359339028),(1104,123709823819986),(1105,693313524393284967880187912200),(1106,945853788350218387),(1107,14295687315),(1108,1148553160883421371),(1109,9445602264932790157472),(1111,139102651064473),(1112,8191223660772641087630),(1114,1711436586065240109),(1115,1715931934858985494),(1116,38084742414102567051731020),(1117,162730271252497),(1118,572025879401316400),(1119,1013430876867526816),(1120,19647258394216945212899348),(1121,196819964026950),(1122,999919526551486606),(1123,101167016222772),(1124,572024230267854903),(1125,210015244730462),(1126,1720444884026613847),(1127,4686036005155095838768),(1128,77077138351539348116217908),(1129,8191327264458147291268),(1130,17046675579),(1131,3468402264857574031380),(1132,74356280539203979342659716),(1133,8302034752147771941024),(1134,1837521980522930254),(1135,196820836663366),(1136,999917328870596761),(1137,495449291498979345),(1138,7969822190145161576581),(1139,130568674428267821642678304),(1140,1126004373065261234),(1141,9335043388884110278804),(1143,9408947485160693547168),(1144,14765695123),(1146,7674638256168252833927),(1147,9445881521099733713007),(1148,9445881521099733065791),(1149,477902286077393003013951594636),(1150,11806488200064608370720),(1151,38387453479834795660148768),(1152,202318663221296),(1153,828750302635278469),(1154,869292044929081486),(1155,1071978770998018193),(1156,4612176960270029594628),(1157,9445872506202152796324),(1158,138004548583588),(1159,175926223011872),(1160,9445881518899099713708),(1161,3023129),(1162,117110941868084),(1163,14429610036),(1164,106115355779088),(1165,1396149973036507155),(1166,6789122479188201341063),(1167,77076142290422408846508185),(1170,986394433883897996),(1171,14967038156),(1172,1396163716932059143),(1173,936845490254913669),(1174,609128765760427314932972912775),(1175,1153061705292939440),(1176,846777894948618292),(1177,886439425257565840978822488174),(1179,7231862344207974834228),(1180,1585320400853245984),(1181,37782510923167361879416857),(1182,12987070831176964505632),(1183,959367887646138420),(1184,4648867771589669011500),(1185,2535541387120615067841623148986393),(1186,1711436584052031547),(1187,9408965508355497582782),(1188,14429642884),(1189,869295895434543239),(1190,1531277205459083284),(1191,77076031591943566535999620),(1192,1013430322749120654),(1193,114859759342597481028755488),(1194,1072094460995008316588996075552),(1195,4648872275189095120945),(1196,1396220891536703526),(1197,972878685320454279),(1198,2515249074903823188992562502352900),(1199,66498594793621966526972040),(1200,1720444882952609847),(1201,115465402853036562720612384),(1202,154484605239304),(1203,1771049578256566222856),(1204,222855504012169951582523400196),(1205,1139515171947372722),(1206,19647332235236435579551764),(1207,16980353230),(1208,7674638256168252850309),(1210,1130504672546816052),(1211,1824027674583752780),(1212,1783495277937418316),(1213,1148536114828992564),(1214,12987070831177568526368),(1215,950360687451996212),(1216,29319919473846178935898120),(1218,119861197504711),(1219,33249444896445931911905297),(1220,9408771827179080302737),(1221,1715907196182986784),(1222,14093884498192760496175),(1223,106390084249001693230407705),(1224,837770147548946567),(1225,972890232742617221),(1226,25691813736845591649132565),(1227,1720444885033402462),(1228,6287690594801149836833832097169412),(1229,12544348973408069525572),(1231,65289927228437014676447380),(1232,4685909895568496656416),(1233,1098999269854716038),(1234,871594417076403652993359224852),(1235,486442092244508689),(1236,4612122914324513988633),(1237,9002970478055991173172),(1238,4058720595962860273696),(1239,8681183309034956741965301579718676),(1240,11363757335096324431892),(1241,309514329740872988338164072470),(1242,73753182850604199729987732),(1243,1130522268021588116),(1244,999903580948439182),(1245,140204712829121),(1246,12544200348022960726041),(1247,14765711573),(1248,123709823819924),(1249,11879637126),(1250,4612122917624860639254),(1251,4612122919274396745760),(1252,1387141674270367764),(1253,846777895082942516),(1254,828757999954894900),(1255,10330613566177009647636),(1256,7121289979352054923316),(1257,9445881505701604622486),(1258,990910679573217413),(1259,1490983),(1260,8301967182757513920662),(1261,999899734134104196),(1262,7674566190327676371077),(1263,972891882009985157),(1264,9408839377325200121988),(1265,1153061708313141438),(1266,238048629981216),(1269,93091900179186579986096153),(1270,9076798001593970114695),(1272,1387190604416909365),(1273,1585320401456799761),(1275,15101255815),(1277,16913375373),(1282,138554371571901),(1284,202317522141249),(1286,38387453493361538668937248),(1287,1108005919353659542),(1293,1148518522240155798),(1294,7932955736241568268438),(1296,7969952812678377578646),(1301,38388006954232195318513696),(1302,38388006954232195318456352),(1304,15101280465),(1305,62266801009150399167463567),(1308,6789122479188201341073),(1309,9408852905718818726041),(1311,1958031),(1316,14430150804),(1319,9261373532570816012438),(1320,210021687222394),(1323,120960574963860),(1324,1337599329254555670),(1329,123706870472837),(1330,162730137034759),(1333,15237433991081509568534),(1338,3320805788221507256324),(1341,1396163716931960851),(1344,111225750692521606445121612),(1345,14020088513049064382509),(1347,38386900045993434027507756),(1348,123709689569425),(1350,1585320401457225760),(1351,10268876934),(1353,210469454010749894714980565017),(1357,14093884489946423287870),(1360,15238406781245405315094),(1362,11437373172956055117849),(1363,7969822190145161576595),(1364,170428463505461),(1365,3210116305033915211796),(1366,4612176960270029504558),(1367,762598267908769965501839745044),(1372,999903582089322631),(1373,65289853400915678338400403),(1374,6896247072506069346548771553730581),(1375,1387177408666705956),(1376,84122639843460),(1377,1842007985816510510),(1378,4612122914324849532953),(1380,11806353092076257017881),(1383,9408695262138332397718),(1388,16980304085),(1389,12618969113984703586329),(1391,1842020078028251140),(1392,1787942797169467398),(1393,1711436585125765173),(1395,210015244755038),(1400,1819524072808636460),(1404,4575080794195117850668),(1407,196819158556719),(1408,945856537129287827),(1410,1261055726097432583),(1411,123625283020400499682852868),(1412,11208351878),(1413,1368207),(1414,1148541612319981718),(1417,3210075780331971207172),(1418,7748506940007999354957400151801950),(1419,65289115526649130328965268),(1421,26575585329),(1424,1783494178157273166),(1428,170427993702422),(1430,196819963920439),(1431,202317387923521),(1432,1819489987813892140),(1434,7231862348606625349765),(1436,1819489987679658030),(1442,1860039978257104975),(1445,3136189716049103593478),(1446,3136266277794537988117),(1449,12282159236),(1450,1842018978516606982),(1454,6936754982421592703109),(1457,10268893316),(1459,17114587340),(1463,11474266673745844420628),(1469,309514329408786528776199782420),(1470,15101305038),(1471,1927609368179474524),(1479,8818399452329718177942),(1480,77078245480477031539146902),(1481,10402971780),(1483,37782363340203724858834988),(1485,4686035998007800537108),(1486,1585320401322582033),(1495,155582103339012)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2612791,get4 s2612791 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2612791 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7bc34483d70e39 0x1c3c09f820f02ee 0x23c4440807b114e 0xd3c0bd87090126) (w 0xd42165c06d0e16 0x54c3b486890baa 0xb2c0088097113a 0x220424e83ef00f6)) (q (w 0x24c062813f11e2 0xd3c26c817b0e12 0x1b43858177041e 0x241c683ce8023) (w 0x14ba049c05900a6 0xf744dc822f0652 0x1c641f48980812f 0x1c2c04b84a3098a))) (q (q (w 0x204053801100da 0x31406b800906ee 0x35c00480330716 0x24c3848047018a) (w 0x1c742558a0c812f 0x147c181832907d2 0x22441ee81730e32 0x1c741f489a0818b)) (q (w 0x128c2628b670e32 0xddc019824b018a 0x2682062c3970102 0x54e1f480110496) (w 0x13145b387190e3a 0x83e1cb87090946 0x1c2438e84ab02a5 0x17a0a9ca490e2e)))) (q (q (q (w 0x1c4451405f80da 0x1c2c30d86010112 0x11b428689b480e3 0x1b0c3708b9d0a7e) (w 0x17c00e824b00e2 0x1c641f481530652 0x15cc062820f1122 0x44036870b06c2)) (q (w 0x1c5c0498709008e 0x17e1c580971492 0x22041b0838d0845 0x244c34c407180be) (w 0x25e12583e90a7e 0x1cbc25188bd0e39 0x1c6c04b87191122 0xe34139850d0a2e))) (q (q (w 0x1c2c1b085730716 0x24c384824b014e 0x1c406c805f1102 0xe341da409780da) (w 0xd842b980970736 0x286c4eb409780be 0x34c318871d03c6 0x1c6434c83e90c2e)) (q (w 0x25c2b385651142 0x2401980350496 0x1c5c03880a701ae 0x17c44089bf11e2) (w 0x1b438580930e12 0x21f202fc0470022 0xab438780e90392 0xcc01a82490582))))) (q (q (q (q (w 0x1c63858713008e 0xb0406f878f0e1d 0xb5c38588891286 0x21743da871d0e26) (w 0x11b424e871b05ae 0x22049c713008e 0x23c42a880d700e2 0x114c38b87190126)) (q (w 0x4403683610892 0x1aa2038c5670ab2 0x11b424e871b05ae 0x1c43fb8421014e) (w 0x441b085730aca 0x202409a40718e26 0xd8c43287090a1a 0x1c6c16b838b0706))) (q (q (w 0x11b4248849d0e32 0x1c4c00883610ae6 0x462038c3cf00e2 0x3a412e81c905c2) (w 0xd416082ad0e1e 0x156c2b480a70066 0x108421189a30e2e 0xd842b98071137e)) (q (w 0x1b438580470022 0x23dc38e4033871a 0x8c41b489ad0606 0xd8c124870907d2) (w 0x1c642ed838b0706 0x11b4248849d0ab6 0xf3c21187f7136e 0x3645248717071a)))) (q (q (q (w 0x441b087130066 0xcc0c4805e8067 0x7244b281188067 0xdf4440405f81d2) (w 0x159c2b482410502 0x1ea414581b90ac6 0x15cc06c887b050e 0x2454387889b0e3a)) (q (w 0x1c5a038c06d0e16 0x1c603880938ec6 0x123c3938377084d 0x1204518838f0ae6) (w 0x25e229803306c2 0x17440d582110e39 0x2004229848d09de 0x1b243be829a818b))) (q (q (w 0x10e435386a30cb2 0xddc1cd80c50946 0x15841fd80090f86 0x72404b88a10046) (w 0x1c5c1c780e906d6 0x12044008a310aee 0x1c3c038871908a6 0x1c2c1b08573122a)) (q (w 0x1f92038c03300da 0xc0c185871d032a 0x72402787a70e12 0x924387805f01d2) (w 0x29c46c8041007a 0x8c2ad85690012 0x1c5c1c788a11382 0x200451880970aee)))))) (q (q (q (q (q (w 0xd842b984530902 0xcc008806d0e16 0x1c3a011c0710e26 0x77c0e081c90be6) (w 0x92448786730c5e 0xa2c0d68009059a 0x102c20e897f127e 0x1c4c00885730ad2)) (q (w 0x108a020c6d100e2 0x1061b0804101b2 0x12ac38e8b530f1d 0x24fc14582cd0f2a) (w 0x29d202fc57304ce 0x1afc53d84e907ce 0x19bc33b84a50e76 0x724124890f0f2a))) (q (q (w 0x96c52c843e818b 0xb34143828b035a 0x72443e804d018a 0x1c3c074824908c2) (w 0x11b4008857300be 0x1c438982490082 0x1b438580230e32 0xa3a011c09301b2)) (q (w 0x1762020ca0501b2 0x118438782b3045a 0x17e1b583d307aa 0x1b0438483ef1101) (w 0xf7c27486c30c6a 0x28aa038c71908da 0x22062c4ab0a42 0x102c20d80d38182)))) (q (q (q (w 0x207c56d870e8233 0x1ce436087090232 0x1b0c35b86590c6a 0xf7208cc46d09c6) (w 0x14b404185c700be 0x464251832f0482 0x20c1ee405f8e32 0x13541ee41198946)) (q (w 0x18d4360870900fa 0x14b408c84e30d86 0x17c4db883f0702 0x11b438c80c50e3a) (w 0x1c2c008807080bf 0x17c38d407180da 0xd842b980711102 0x6f40d680330022))) (q (q (w 0x1b438584fb0372 0xa145248717012e 0x34a02fc49d0046 0xa3c4d580db083e) (w 0x1c2402085a3090e 0x11b428683b7134e 0xbec29682088083 0x364440821710b6)) (q (w 0x1c6c2ed80c50e3a 0x1c72038c71908da 0x1e5408c84ab0a5a 0xb3417583810712) (w 0x92423682170fee 0x156403884870aca 0x1c4c020890d0a02 0xd84019871904ce))))) (q (q (q (q (w 0x8c04b805f0566 0x1f62b9806d0022 0x1e6400480c10e11 0x29c06d80c7083e) (w 0x1564038848700fa 0x1c4c0208501121a 0xd842b982670566 0x11b401180330022)) (q (w 0x1c64036870b00be 0x191c3844041812e 0x27ec30c8823004a 0xa6c28086570a3a) (w 0x126c147825b0ace 0x36443d89bb1102 0x724074889b0e3a 0x15cc020870f057e))) (q (q (w 0xcc036870b06c2 0x17c04b87190046 0x2d4c1dc40418126 0x6f40ef805f8382) (w 0xc0c166828f035a 0xafc1248341121e 0x19dc30b86310e26 0x2b8458d40718c32)) (q (w 0x29ec0ef81e104c6 0x3a40e481ad0536 0x21ec387828f0eee 0x1cec31880710566) (w 0x1c638586110c2e 0x6ec2e5852d0481 0x57442180670946 0xc74002819f04ca)))) (q (q (q (w 0x46c006871d0e12 0x226c0e486470372 0x21ec387828f01d2 0x156c2b984110566) (w 0x17c41fd85690ac2 0x1f625189da801b 0xd040ef830300bd 0x10cc35386790c6a)) (q (w 0xafc1aa870900fa 0x1c400687130492 0x26fc38b855b07f6 0x1b438580110046) (w 0xa3c0de81b9035a 0x36452b85690ae6 0x23a44c8405f8082 0x17c06f832b0562))) (q (q (w 0xa3c0de81b90012 0x3415f840b0ac2 0x15cc2ad856900e2 0x26fc38b80d914ae) (w 0x8c38580110082 0x1a94002405f80da 0x21944d284db10e6 0x18bc36e86bf165e)) (q (w 0x19d433b850d0e72 0x140438d866f0ce6 0xb3414182ff121e 0x34389824900be) (w 0x15cc20880710be2 0x1b438580230022 0xd842a889bf0e2e 0x36452b85690ab6))))))) (q (q (q (q (q (q (w 0x3644e040058082 0x1602080050e32 0x3638d82d70265 0x25438e892d0421) (w 0x3438981a30e5e 0x146c1bd850d007a 0xe5c13983af0a2e 0x16d2006c0a706d6)) (q (w 0x159400681bb06ee 0x22844e0855b0ad2 0x200400280110ae6 0x12045188453071e) (w 0x12441b080330e32 0x14cc46f400d8e32 0x2c1a011c5a10b3e 0x1d0439c859f0a86))) (q (q (w 0x178c2f886130c22 0x197a01ec0af0152 0xe5401e889f0c32 0x20d41df84a50f0e) (w 0xe5456f89b2807b 0xf443c89c70362 0xefc3138717106a 0x44036870b1102)) (q (w 0x11b4002871b001a 0x197c2f88692807b 0x1ec45886688083 0x13a425187090312) (w 0x1c2202fc4e3173a 0x5c406f807b06aa 0x6241948b6702de 0x1294342813900e3)))) (q (q (q (w 0x1041ca84030b06 0x1b0c30d8005077e 0x189c38b805f0d6e 0x44019800d0e36) (w 0x1c2203ec06d0e16 0x218c11a824b004a 0xf9c287807102a2 0x17c361861b00fa)) (q (w 0xb5c38988810936 0x44036870b007a 0x1438d800d0066 0x249c25d403d88da) (w 0x4424d80c50e2e 0x1c74236871b001a 0x182c2b8403d807a 0x64c4af405f8e12))) (q (q (w 0x1043a78b0680e3 0xe545a286b680fb 0x295c1fd807d10d6 0x4423c847101ae) (w 0xf44df87170e36 0x14036870b001a 0xd2c408407d8016 0x1b742f88abf05b6)) (q (w 0x1af430d864d0d6a 0x21ac3f486c30d72 0x18c453240938122 0x25e02085eb0c2e) (w 0x1b0416682d700bd 0x1b0c35c86350d6a 0x2c03e809710d6 0x1c2c0068091000e))))) (q (q (q (q (w 0x26fc38b871b00da 0x17e0088005007a 0x2401f827d1435 0x1c3c47887130c9a) (w 0x1c7416b86c30d6e 0x20ec27180df01d2 0x160c25289c5018a 0x3438d801108e2)) (q (w 0xf44df87170e16 0xfe02f800500da 0x1f602086610125 0x8fc4af808d1161) (w 0x182c1ef84a311e2 0x13a427187130e12 0x18c436182d70d82 0x184c30b861b0d6a))) (q (q (w 0x1c6c019801100fa 0x3401e89bf0e2e 0xfc002806d0e16 0xb6c11d864080fb) (w 0x18c413f81e5157e 0x185c057804d0faa 0x24402085eb0c26 0x1f9c46184308123)) (q (w 0x12a4291836d0e72 0x21ac1ca86b70127 0x23c400480290122 0x17c01f807d08f2) (w 0x1c2c006871b0022 0x1b401e89bf0e2e 0x9dc0ed403f800a 0x11e428785a110c6)))) (q (q (q (w 0x4ea02fc7e9072a 0x167c35282c7175e 0x11c42c184a508ca 0x104049805f0806) (w 0x186c3a087390be2 0x6c436186b90d6e 0x1c3c25789e080bf 0xb5c13b89af0c16)) (q (w 0x1f6384871d059a 0x1f401189690bdd 0x138c5ce83e70946 0x2b7c4e280c509d2) (w 0x26d2011c74110d6 0x2b8c13d850d014e 0x10ca03ec57304be 0x141c1a5854709b6))) (q (q (w 0x1904169807c8123 0x1f9c36e80230122 0x18643ea87410e72 0x2b7c30986110c2e) (w 0x6c402f886b0082 0xd8401f81ad035e 0x3438d80050022 0x26fc38b806d0e16)) (q (w 0x16e438e4023807a 0x1c4c3ad8af90ee6 0x1ec4308823b0486 0x6c4051889912ce) (w 0x442b9849d009a 0x1400680af0b2a 0xf6036870b0046 0x1c3c12e80e91651)))))) (q (q (q (q (q (w 0x1b438586110e76 0x15a452b403f800a 0x74c4dc805f9436 0x225c19a8259147e) (w 0x23c4004858b16a6 0x273a03ec023093a 0x1f4387803f01d2 0x12ac38e89bb0e26)) (q (w 0x8c006803d0946 0x1b438580af0016 0x2b6438b400b800a 0x8a005c0230016) (w 0x14843ce403d95b2 0x1274011403f8956 0x1c744dd80228123 0x180c310813c8127))) (q (q (w 0xc1417b8b31080a 0x187439d825d0e7a 0x19dc0fb86110e72 0x46c30987d50c32) (w 0x295c16082a8812f 0xcd444b80d70456 0x140368b5304b2 0x306011858b0122)) (q (w 0x1c4c04b870f0e3a 0xf438b80df0126 0x44002800d0016 0x1d6c01f806d0e16) (w 0x4408d86110e72 0x1c2c01e8717001a 0x11fa01fc0df00da 0x20ac5468703119a)))) (q (q (q (w 0x118c219877f0d6e 0x24e37684ab0a42 0x1b4c29c82d50a29 0x2a34020890f0492) (w 0x1c5c00685950022 0x1c2c0118005007a 0x1adc308866f00da 0xb5427e40c78dae)) (q (w 0x44401485e90cb6 0x2c33780c10e1e 0x26ec389840b0152 0x295c1fd80930e3a) (w 0x1c5c06f8091014e 0x440068595007a 0x1b4385803f0822 0x261a069c023000a))) (q (q (w 0x1d1428687091672 0x1c3c29b85df04ba 0xe741cd80c106fa 0xdc453a87e90bd2) (w 0x1ce430e8435160e 0x2a400580d30e76 0x1c4c20485610ab6 0xfec049871d1376)) (q (w 0x37c04880a714ae 0x342ca803d0e2e 0x1c2c01f84110022 0x34e011800500da) (w 0x1cec55280c10e1d 0x147c2e583031376 0xfec049871d01a6 0x1c5c036870b000a))))) (q (q (q (q (w 0x340118595007a 0x15842ad84110022 0x24401f80a714ae 0x146419740c181be) (w 0x304337833f0e46 0x34c28f85cb0606 0x24c38e89bb0e26 0x295c2ad856107f6)) (q (w 0x37c048803f014e 0x342ca80110822 0xfe01e87170046 0xbf2060c3ef0735) (w 0x1c8c11a87090a2e 0x4419f8ac9048e 0x1b43858713001a 0x34e011849d11e2))) (q (q (w 0x1245ce845f0a75 0x31c38483e9049a 0x172c5c8851f030e 0x29c0548a570ab6) (w 0x44376811b023e 0xf438b800d0016 0x1b5c35b8611007e 0x1b438580050e26)) (q (w 0x162c0698303093a 0x12633780230b1a 0x61c59c87cd0e11 0x15ec12c8b910426) (w 0x38c07485e90e1e 0x34c181804901ce 0xf438b800b0b16 0x14389866f007e)))) (q (q (q (w 0x163424e806d0e16 0x15bc38440498046 0xa5c4f9870f03da 0x1c742ec84ab0a06) (w 0x1c5c00684d90092 0xfc036870b007a 0x8c24e87130d6e 0x2403b86b28093)) (q (w 0x67c22e839b095e 0x1c241f087310006 0x12ac27189f309ce 0x23c44dd82f90e3a) (w 0x104435b8049093a 0x342ca80330022 0x1c5c036870b0046 0x962024c03f007a))) (q (q (w 0x5cc387839b0106 0x3a428b858d0312 0x118c58a857f0606 0x12ac29088cb1536) (w 0x12744dd82f90e3a 0x118a063c75b0ae6 0x32069c4ab0a42 0x1b43858023018e)) (q (w 0x12401f803d0e2e 0x35c115805e818f 0xfc44b807d04b2 0x34c38e858b0122) (w 0xf438b80230092 0x1cb42e5405f801a 0x1fa412282d50a26 0x17ac4cc855b072a)))))))) (q (q (q (q (q (q (q (w 0x2a418181d114ae 0xa6c3a28305014e 0x1bb412e80970856 0x1f402f870e80fb) (w 0x1874069871d0b16 0x3400580110122 0x1cec01e87170046 0x31c38980490e72)) (q (w 0x17e036870b000a 0x295c2b482c10555 0x1f619a857b00da 0x2e440ba8149093a) (w 0x15ec44b8335147e 0xfc01180050b16 0x17c074870f018e 0x1b4385803d0e2e))) (q (q (w 0x23340378676807f 0x12ac037c52107e2 0x2b7c2f4803f0e3a 0x1c4c02f80e701c6) (w 0x44024875b018e 0xf438b800d0016 0xfe036870b000a 0x1f439189f10e3d)) (q (w 0xe7424c8517072a 0x37c074870f16ce 0x139c361864d0b16 0x2c35285eb0fd2) (w 0x1c2c0118005086e 0x4401e871700da 0x12601f84a3001a 0x10cc08d83fb0c1d)))) (q (q (q (w 0x139c361861b0092 0x1a942f580110fd2 0x128c01184370016 0x3401e8717007e) (w 0x1b0a024c06d0e16 0xeba02fc4e713ca 0xf7c1de82c1008a 0x126428b872300be)) (q (w 0x3a43878b67066a 0x162c024861d01be 0x15cc389806f0e3a 0x17ac3ad801106c2) (w 0x10dc00586a50bd2 0x128c01180050e72 0x3401e8717007e 0xc4a022c06d0e16))) (q (q (w 0x15042c480e915fe 0x14844658a9b08c6 0x1f9c25187170e3a 0x1144dd83390eb6) (w 0x10dc35285e30cca 0x8c006800b0e72 0xf438b806d0e16 0x2d9a005c03f0946)) (q (w 0x128c4f987090006 0x11fc22e839a808b 0x1262ca84110006 0x2c35b80450045) (w 0x3401f806d0e16 0x24042ec8386808b 0x8d406f86b30416 0x8fc049807b012a))))) (q (q (q (q (w 0x100c4788049030e 0x11438e80410fd2 0x11b438483df07c2 0x138c54689f309ce) (w 0x2c30886b70dae 0xf438b803f0946 0x3426c80230b2a 0x1c2c0088033000a)) (q (w 0x1603683610822 0xa3a005c1b7051d 0x1bdc45a400d8372 0x462c0864d0752) (w 0x13ba019ca3109d9 0xf60d083f9089a 0x24ca01fc5910fad 0x6f414740418afa))) (q (q (w 0x12642a832a808b 0x10541cf80b11061 0x1d543e5405f8826 0x5600a87ca80db) (w 0xca037c58f05e1 0x113425f85cd0972 0x130c3b787468067 0x131408b407d8ba6)) (q (w 0x19842f483f08123 0x25e1c285008127 0x43c0e983311439 0x31e2c188128153) (w 0x136057804d0145 0x19fc23a83590fb5 0xfc413080a10802 0x28c025804d0126)))) (q (q (q (w 0x46c3ea86710fc6 0x5f413f864b0c32 0xa444aa86e08097 0x12a026c2491412) (w 0x23fc5788165035e 0x1341f084db0d06 0x5f4124847508de 0x2742025c0b30a42)) (q (w 0xa2a026c0cf037a 0x24e05f826b0aea 0x2861d983ad071d 0x1f2a051c101044d) (w 0x1d0c27040af9336 0x34e07b891c817f 0x24c15c818f0012 0x1c52026c04d0572))) (q (q (w 0x21ec0264093800a 0x35e0c7895a809b 0x2e5a026c0cb0099 0x33422a40db86da) (w 0x43e06a828e81ef 0x26c23383ab0735 0xd240ae8155004a 0x1d92012c063068e)) (q (w 0x27a088c50f08f2 0x231c00440138026 0x1c2a04fc1090206 0x1640b041178ec2) (w 0x1c641338b0c8233 0x2a08dc11702fa 0x13ca005c24110b6 0x47e1cd8b7d07e6)))))) (q (q (q (q (q (w 0x153c08f852d0015 0x35426386cb13c6 0x11606a80448017 0x8cc0e5811904ad) (w 0x16f4022885b0106 0x15d410b40458a9e 0xdf4120885b036e 0x2c19c80d5008a)) (q (w 0x5dc08984c711de 0x9c02c87088017 0x1ac0ae828306be 0xa84005839b16fa) (w 0x2447780d504ce 0x131c2bd81090206 0x5e40be811b0e32 0x231c19a8177022e))) (q (q (w 0x99c08481030012 0x15343dc400b8236 0x20f401a832b055a 0x89c4e6404584ce) (w 0x33c096801d051a 0x7607c82b502ee 0x154c0228b010011 0x5dc15a80cb025a)) (q (w 0x182200ec01d01f2 0x5ac1cd814d07ee 0xc04152803509ea 0xd603a855b0aae) (w 0x7438c817d0e15 0x1e41fc8970808b 0x27e133809e80d7 0x7438581790e11)))) (q (q (q (w 0x1aec4e58008822f 0x466198832b10b6 0x270c580806b0011 0x1c94153855b03ae) (w 0x1ea2035c3190232 0xa9c41e80350452 0x254454480490e4a 0x27c08b806b00ea)) (q (w 0x1c2a01ac177008a 0xf43844045803a 0x125c02281790982 0x1d1c06c85de807b) (w 0x1140bc803d0e12 0xf3201ec1ed092e 0x74c1cd85870a2e 0x36424488eb13b2))) (q (q (w 0x42424b82ff0e8e 0x845c940498656 0xc643a9821702b2 0x8624b82ff0f7a) (w 0x12426080a90d59 0xf413380210212 0x7600e81770672 0x860b8829f02d9)) (q (w 0x218401ec0590011 0x8409f8151012a 0xfe4262807b0122 0x5a44ee80088043) (w 0x167418c8157027e 0x2df41cd84f300ce 0x5dc1fc80b70042 0x2c00e80350bae))))) (q (q (q (q (w 0x1140bc87090672 0x2e022817d0e32 0x1f2a00ec271028d 0x157415140218bee) (w 0x1160c3859c806b 0x1f2a024c5790731 0x15d4177406b89be 0x15e02b854a8123)) (q (w 0x51204fc97d0f95 0x20dc3e540b7856a 0x45e0c488b081b3 0x23ba08cc4ab0781) (w 0xbc3e5411b899a 0x47e1f481cc805f 0x2342099c1870e21 0x6c43024135830e))) (q (q (w 0x4ee0be888a8273 0x3a0a2c18711f5 0x9743c6400f8162 0x58c17d8b5c828f) (w 0x52606a815f065e 0x1aec4ba837d0481 0x21c439f414d81aa 0xaec09841518612)) (q (w 0x110c207800882a7 0x1f2c3a387dd0eb2 0x196a0abc71b0822 0x3ec3e8415d8ff2) (w 0x1d1c3ee80c900b6 0x1c6c20887cb02ae 0x57e03a81d682af 0x5862d3883d0011)))) (q (q (q (w 0x267c47280fd1581 0x3f608082b70336 0x1a1c341868d028d 0x167c2d085830a1e) (w 0x25644a3414785ae 0x2cb4383851f0a92 0x58e0e4873b0fce 0x16da0b2c62b03c5)) (q (w 0x7640b241778fc2 0x50433e800882cb 0x6860b78173027e 0xb7a0d5c5210021) (w 0xb4c27f41af84de 0x3ce07981ae836f 0x39c1b8882f1609 0x6ee0e4869c835f))) (q (q (w 0xdc0fc89df0011 0x120c1cd4037881e 0x2dc40e41cb8926 0x133c18d8036816f) (w 0x12fc24f81cb07b6 0xce0198749089a 0x57a01bc1a31155 0xcd45c8415f80f2)) (q (w 0x1b9a0e5c57b09a6 0xe520e6c4d3066a 0xdbc282402b8056 0x19c03b839a83a3) (w 0x54a03bc8f50132 0x114422180fb151e 0xce2e6803283b7 0x62c01f8a31117d))))))) (q (q (q (q (q (q (w 0x176c0e641e188da 0x1c844c4839a83cb 0xd9459a418d831a 0xc641bc89ec83ef) (w 0x82614482870ad2 0x12fc2bc80b71475 0x1a1c28785a0816f 0xe6a105cb21018e)) (q (w 0xf642b6804905e6 0x148c0e840498b9e 0x143c48485410bba 0x217c06385a10b3e) (w 0x8b20e8c74108ee 0x83e0f68333171e 0x1f1c4a385310069 0x6140ed4035854e))) (q (q (w 0xd6107803483b7 0x212108c07903ad 0xc7c0b9858702be 0x293a042c10d0396) (w 0x15e407d8b9108a2 0x72e0c484d30652 0x75a042c3350109 0x172c56782138456)) (q (w 0x2ae458440438086 0x16fc07c858702e6 0x89e2b48042842f 0x8a600487c113d9) (w 0x792012c0590049 0xbec00641e58672 0xc64498400d8aea 0x1f4c2b080428467)))) (q (q (q (w 0x1640fb40438eae 0x113c05b41f7837a 0x90e43d8232816f 0x15e447082270879) (w 0xbd448f41018202 0x158c136820f0dde 0x6960d282b705be 0x80c0aa8b351725)) (q (w 0x2541118253040a 0x23940b042038136 0x286c108816a82c3 0x264c004826f027e) (w 0x26241cd804506f6 0x264a0b5c57b0236 0x18c259839b06f6 0x424081800900b2))) (q (q (w 0x40e2bd811b02d6 0x1d7c1d880570011 0x254111885b026a 0x32c03380450136) (w 0x4ca02bc05d030a 0xd0204dc4cd0286 0x2512099c33d0016 0x3844e7416b85a6)) (q (w 0x632070c5e9102a 0x5a40aa420581f2 0x16cc11c853c82d3 0x97c16742118606) (w 0x19419781a08447 0x1e44007422780c6 0x54433886fb0faa 0xac3dd83a50276))))) (q (q (q (q (w 0x11bc46e86830d0e 0xb54059822308ea 0x3e12e817d1526 0x57209dc1fb0875) (w 0x1b920a8c6831586 0x2a3a0aec7d5155e 0x258c1e241fb808a 0x88e36186cd0e0a)) (q (w 0x11d4237815111b9 0x15cc225415184ba 0x8c38a4239819a 0x91e38d8477048b) (w 0xcac0f9826d0555 0x11dc2ca824484af 0x37c30d86f8848b 0x37c10742638dc2))) (q (q (w 0x162c16682ed1182 0xd41318538841f 0x8b4196850d0a3e 0xce4107886f0b56) (w 0x162c059817d09b2 0x3c0f38b30806b 0x11bc0be868302a2 0xa42007c0b308ea)) (q (w 0x1c3c00783e10a46 0x11b4269856d006a 0xce408982c102fa 0x1c7412482450e36) (w 0x3e00287150096 0x1b5c01a81630e1d 0x12d41e383cb0ada 0x1c742c5800f0946)))) (q (q (q (w 0x11b421682490096 0x44c16082450e36 0x1c5423a846f0672 0x22bc38a400f800a) (w 0x3c38582450e36 0x3fc4298008806b 0x7b40df890a8097 0xe6c14b835d0a2e)) (q (w 0x3ec1ba85d910a6 0x11444108157030a 0x1c6c26c833908da 0xd4007870b048a) (w 0xd610f81d4801f 0x21207fca3109dd 0x208407f415189a6 0x1c6407fc4c10316))) (q (q (w 0x1c64226846d001e 0x62c1744157801e 0x3c38c83390bae 0x1c720abc1570b62) (w 0x3c38c815703c2 0x22342ab8300801f 0x13bc5188157881a 0x1c320b1c4c101f6)) (q (w 0x1bec16241bf85b6 0x1cec39987ad0676 0x1cac30986110faa 0x1374256897911ba) (w 0x3720eac25d08ea 0x742fc85df00c6 0xbe4412834d03e2 0x6c0f7401d8312)))))) (q (q (q (q (q (w 0x56c09f816701ba 0xc943b485df00ca 0x7543748709003a 0x11b414982bd0312) (w 0xbe438580b30b2a 0x1a8200dc7130e2a 0x1f9c05d80311062 0x1b6436b861b0f22)) (q (w 0x10b42908a810dc2 0x137425689790cf6 0x11d4237859509b6 0x1438a870b0166) (w 0x135c1cd401d8e32 0x2084190810d124e 0x1c240018031833e 0x1c2c38a80b30dd2))) (q (q (w 0x6c387801d0e32 0x1c64002800f0e26 0x6c3f8871c8037 0x91c007871308da) (w 0x12f41b3401b8e32 0x2754469401d896e 0x181a06ec447080e 0x6dc3a581c9038a)) (q (w 0x19343ad81e3037e 0x14f437086d70c6a 0x2cc1ef804f0496 0x1aac38a84ef0e12) (w 0x11b42908023089a 0x68c03e871b0e16 0x1c7400d800f0e26 0xaf20adc01b0982)))) (q (q (q (w 0x56c2e88353039a 0x6e00d800f0e26 0xdfc139415b88a2 0x145c2d6855f0eea) (w 0x56c1ba839b06ba 0x3c38982f908da 0x208400d80fb0ada 0x101c11c415b8e36)) (q (w 0x1c640ad84770e2a 0x6c089846d085a 0x6a4236816282b7 0x3c389815b089e) (w 0xf9c3dd400f8036 0x56e3fa89c88037 0x58e16982db0c75 0xfc449c897709c5))) (q (q (w 0x186430d86770d86 0x13a41ff88b882cf 0x1b0c20a893909c6 0x6a6309861b0f22) (w 0xfbc08b889d110d 0xe6c49382bd00f6 0x208417c819f0062 0x2cc3cc87090006)) (q (w 0x1438c800f0e2a 0x2012018c70b0e26 0x93c136807503ae 0xc841a886ef120a) (w 0x67c42382bd021a 0x7563c88468837f 0x17544d482cd037d 0x1e6438480310e36))))) (q (q (q (q (w 0x1c6400787150166 0xc63858713000a 0x22a20dfc2f90091 0xd344128117147e) (w 0xca42bc819f057a 0x67c269808509a6 0x6fc38d89a9059a 0x2cc3cc87090062)) (q (w 0x3c38980050e2a 0x94a018c7190e16 0x5cc04c8065045e 0x1ec1f783dd0966) (w 0x61c1cd8927130a 0x37c02380031042 0x59c001c6f90242 0x2b1438d83390e3a))) (q (q (w 0x5f405987990e12 0xa023c00f0e32 0x1c2419c842d0352 0x3c0be80b30f32) (w 0x2b1438d80470b62 0xc438580050e2a 0x15e43c440038e32 0x17240ab839a8063)) (q (w 0xdcc0f14047889a 0x19ec29a8b2d0786 0x1b2436e87050422 0x20640b1859b0c62) (w 0x1ff445b86550cb2 0x14840e488750a56 0x11c06f82cd0b02 0x1f438d800f085a)))) (q (q (q (w 0x68c17485d10e3a 0x56c15e844d092a 0xba42e8871d0b02 0x1c54059870f0346) (w 0x1f438d870b1002 0xc260800f0006 0x12542e4848480f7 0x11342608441021a)) (q (w 0x1c4c001807b0346 0x216425871480f7 0x1c3c3c088d502b5 0x109406e80a70992) (w 0xb5c0078573003a 0x1244223840700f6 0x1c2c00780850006 0x3fa00ec71b00f6))) (q (q (w 0xc03dc497089a 0x7607d8003803a 0xcd43ac85610201 0x216387845109a6) (w 0x128c3a6820d0f81 0x17403380708133 0x4ec1ef83e90e12 0xe7404c864f0dae)) (q (w 0x1c6c410896f0736 0xc3c0cd801d10a6 0xdd429087fd0622 0x114438980fd0e1e) (w 0x4444bb40718006 0x148412583e9119e 0x1fec0fd89268133 0x18fc04c87090332))))))))) (q (q (q (q (q (q (q (q (w 0xc44038858105ce 0x97400e87fd061e 0x3c38980fd0e1e 0x1c74290800308a2) (w 0x1f0405085a480e3 0x214c4b7839b017a 0x3ec1ba8821025e 0x2204cc451030a)) (q (w 0x28602a8129014a 0x114354817f0e11 0x1c6c0538a8f05ae 0xe6c0508099025e) (w 0xdd450788530cda 0x74387857d030a 0x1c419c85d90376 0x114438c800f0e3a))) (q (q (w 0x72c389400f8006 0x76a00ec00f0006 0x21419c80030526 0x3e001800f003a) (w 0x3ec2608495008d 0xc007819d089e 0x24bc2c986ee8007 0x2944020400f8062)) (q (w 0x7629087e70eb6 0xc6150815f02e5 0x10638d80050e8d 0x1b7407240478006) (w 0x184430b87410eb6 0x1d2a038c5810c26 0x19343ad81b70626 0x160413a86f70dd6)))) (q (q (q (w 0x1d42042c63d0cce 0x214204cc36d0962 0xe840c186e1009e 0x79c11d81c50cbe) (w 0xe54042807103d2 0x1b02038c63d0c4a 0x105c0c188310362 0x18c430c87e30cbe)) (q (w 0xff405986490c96 0x21631e8625072a 0x9fc13081b10bc5 0x1c42cc808504f6) (w 0x2cc0d78aab01b2 0x11ec239868707fa 0x8c38a83fd0132 0x16042ca80030e2e))) (q (q (w 0x1c638580470e3a 0x2c1a042c5950045 0x2bc40ae81b30d3e 0x9fc01582610f4a) (w 0xb5c0d585af04f6 0xe5434183fd0166 0x21438a847b08e6 0x1c2c00187170e3a)) (q (w 0x2c4a015c071008e 0x1ca4372827f002e 0x201c01187150166 0x444cb86fd0dfe) (w 0xac1c885270962 0x1c4023859505ae 0xc38b871d0e16 0x5e41c87148023))))) (q (q (q (q (w 0x1c52015c085008d 0x21400b4071937a 0xc38b86f10f36 0x78c0438182802f) (w 0x864312834b0cbe 0x2ab431e8395042a 0x1d6c36e83c90e96 0x1a5c30d86350e72)) (q (w 0xff420a869b0d22 0x8c38a80b301b2 0x5c0b5859b0a1e 0x11c2c085950e16) (w 0x1c7400187170022 0x1e440118070810b 0x214201856b0dfa 0x4400187170e16))) (q (q (w 0x1c638e80470b2a 0x1c416b80171065 0x1c2c38e8011008e 0x28fc4628a308023) (w 0x174426389e30fda 0x212418180178346 0xc38b893b0e32 0x5e194801680e3)) (q (w 0x11b401580710e29 0x1c2c00880470e26 0x10543f189ae80e3 0xac38a80b307fa) (w 0x16c4385804700e2 0x1c600187170022 0x1c5423b80170e31 0x1c4c23680410056)))) (q (q (q (w 0x40a00bc0110006 0x2e7422d87090326 0x1c4387832309b2 0x1e4435c87130022) (w 0x5c38580b3082a 0x1c5c015871507fa 0xd9441140178006 0xc9c5a98911006e)) (q (w 0x153c2af8b7d0f92 0x278c3d587ed147e 0x17442bd8323098e 0x5c38c85291462) (w 0x4438980710e1e 0x11c5628092802f 0x255a015c70b002e 0x19144b688c104be))) (q (q (w 0x1c62fa8342806f 0xdb439c86b10e51 0xb5c4f587b30c86 0x81c41f40858f96) (w 0x28fc03c8445112e 0x18c25980950736 0x28c44f08a6300b2 0xcd40bc811b0e12)) (q (w 0x21438780370af6 0x11cc23d80b30b62 0x62c263846d05ae 0xc38b87cb1096) (w 0x2c2c2c340378e32 0xcd40b9857b1722 0x37c074870f00b3 0x44263818b006e)))))) (q (q (q (q (q (w 0x5c385802b0e32 0xc38b80050e2a 0x4dc0688b628023 0xbd200bc18f0ed6) (w 0x1c72015c63301de 0x74201bc4771052 0x21d432886550d92 0x11dc2f280b5015a)) (q (w 0x217c3288928810b 0x2d43c388310f2e 0x129412e84770bca 0x21438740878952) (w 0x2860498011056e 0x4b41538ab9151d 0x128c042870f01f2 0xec35940a58022))) (q (q (w 0x29c54780ad8f26 0x1c3c07c812d054e 0xca405080a5010a 0x24c1fe8477006e) (w 0x440c780030e2e 0x8c0428714814b 0x1db451040b38e1e 0x1c5c01b80d18e2a)) (q (w 0x2ca06cc0110006 0x442ca80d901e6 0x1545b180090142 0x1c4c00880a500b6) (w 0x2aec00440a1808e 0x5c06b805b16c6 0xd244e94017831e 0x60440b405b84a2)))) (q (q (q (w 0xbe2558581005e 0x7cc0d6835700d1 0x4ac40d84130012 0x19343cd80810106) (w 0x1bdc378839b09a2 0x1a54105839d027e 0x12a4043816f02e6 0x179405383fd0946)) (q (w 0x1c54008872108ee 0x165400187170046 0x1bd439b820a8107 0x2bc42f87e30d72) (w 0x2fc2d0408788ee 0x21c2ee83a707ce 0xbc38e83290106 0x17943cb80b50c46))) (q (q (w 0x44c011871508ee 0x63c07680eb01be 0x1c5c05082b70e1e 0x165400887130006) (w 0x7c4a7402f808e 0x3340968429107a 0x11b423b87150336 0xb7c2b485550646)) (q (w 0x20e23b80d0803f 0x3ac4b0813904f1 0x115c00b40a584ba 0x2d3444740af8022) (w 0x2940578715129a 0x1ce43ad879b0dc6 0x1bac37886590c9a 0x1604041859f0dee))))) (q (q (q (q (w 0x1c5c38e84ab008e 0x37c38980110006 0x5a052c02f0142 0x1c6c3e587470eda) (w 0x18da00bc7130e2e 0x242ee813f073a 0x2d448180d3010e 0x1c542f280a70f2e)) (q (w 0x3b40c783290046 0x1654001871701d6 0x21e00880df0106 0x5cc40681a51465) (w 0xc8c2bd84a3031e 0x2be00882df0ac6 0xa402a8b4b0159 0x20c0c789030012))) (q (q (w 0x1438a83fd0022 0x2bc001871701be 0x21c38780f30fbe 0x1c4c0088003002e) (w 0x29401780a101be 0x263432980b8802f 0x1563b481a0805f 0xe40468a8f0289)) (q (w 0xd3441281170d2a 0x14fa01cc19b0652 0x195400a86dd0b2e 0xa5436b40158ca2) (w 0x10bc4a0834b0a4a 0x11dc00a88751552 0x12a425280230e2a 0x12ac12582db0b2a)))) (q (q (q (w 0xfa400b80030e2e 0x16c36f40158e12 0xca40c7818d044e 0x504377402380ba) (w 0x94031892f02aa 0xe4011812316c6 0x85c3874023831e 0xca40208023002a)) (q (w 0x128c255871d031e 0x1c4c00880030e2e 0x1e5a00ac017059a 0x9741fe8b9b038e) (w 0x1c3c017863b0126 0x136438e85d50056 0x1c4c00a80030e2e 0xb6c16985950022))) (q (q (w 0xd2a012c017008e 0x1e5c35e81630dba 0x11dc3c981c709c2 0x974002871507fa) (w 0x540018717002e 0x1e4a015c3e9008e 0x1db406983fd014e 0x240c00f81610012)) (q (w 0x1c3c15b80f301f2 0xc38b83e90056 0x11c008818f002a 0x5638980250652) (w 0x11404a8a8f02d1 0x8c5b3806707ea 0x9400a870900ba 0xb343898011031e))))))) (q (q (q (q (q (q (w 0x3b40094015802e 0x193430689b104f2 0xb5c3d1870500da 0x44089825d008e) (w 0xc38b871d002a 0x229c06684d08027 0x61407c87150eda 0xdc5a6875c802f)) (q (w 0x1f2c01082d708ee 0x440018717002e 0x54009870f0e3a 0xd0c3bc81468027) (w 0x1a3431d401f85ae 0x1e544d98585047a 0x7a010c85d1076 0x217401084a90492))) (q (q (w 0x1c3c3ae80b505ae 0x1c5c3e58477002a 0x7e00287150006 0xaec04280df1471) (w 0x6143ae80a705ae 0x1c5438787cb08ee 0x7c0bf87090e2e 0x1400a83390022)) (q (w 0x2ae4109401f8006 0x176c2e385c50b0e 0xcd407c80050e8e 0xce426c80110946) (w 0x7c2bd8003002a 0xd7410140218026 0x81403383f5008a 0x47c053870900ba)))) (q (q (q (w 0xb5c19a81850eba 0x1438a87cb08ee 0x4c19c80110042 0x7c0018717002a) (w 0x5603a89048027 0x2a3c0a7808102d9 0xc8405e8160803f 0x8607c82b7162e)) (q (w 0x2d8c06b8345062d 0x562011c0c9151e 0x50c0118137068e 0x13bc1068a3103f2) (w 0x8e0ce845909e2 0x7e0648b63003d 0x4c4268834510ed 0x7e41ad89de804b))) (q (q (w 0x7c01280f116c6 0x8c5be84f907da 0x1c7422c807d0e36 0x1c640ce80030e2e) (w 0x54a00fc0110026 0x256c4018a8f16c6 0x116400f80238576 0x440098719033a)) (q (w 0xaec07b401f8e1e 0x1f2c3a387b700fa 0x4400187170e36 0x592012c0130e32) (w 0xd740e486c5024e 0x4422c80030e2e 0x16a4009871907e6 0x1c3c012801f0946))))) (q (q (q (q (w 0x7e00987190e3a 0x13c427b83f30b51 0x42eb84f916fa 0x67422c80170042) (w 0x1c5c125801f002f 0x4c38c80110006 0x2d8c3f740218e12 0x7c11a892b047e)) (q (w 0x11640018717002e 0x840d3805d07f2 0xe00880130e32 0x1c640ce84590045) (w 0x85a00bc0110026 0x131c18a8017066a 0x1c640ce800308b2 0x2ab2001c0110026))) (q (q (w 0xdb43a840118962 0xff423d8b97150e 0x4448040138b02 0x1d6c36e8ae70ad6) (w 0x278a008c6eb0de6 0x30200bc5d10652 0xfa4045401f87ea 0x86027817b0496)) (q (w 0x24ac004805300ed 0x9600f86ef0047 0xc02011c01f0045 0x1484464402b8ab6) (w 0x178c0e48a7a805f 0x1064a480548073 0x12a023c73b1541 0x11440658185122e)))) (q (q (q (w 0x1c5c025c00301f6 0x7242a2405b8e16 0x1eba02ec521005e 0x1c4a031c00305fe) (w 0x253203ac70b009a 0x128c3c88a6b157a 0x2d8c0d0862d0c56 0x6e40de843f065e)) (q (w 0x11dc1fe8185035a 0x72400287150f96 0x23e44d640778006 0x15740bf83e90462) (w 0x15c25040818ac6 0x1c2404d8135003e 0x15d442d828f0102 0xc06584d9000a))) (q (q (w 0x2163a080c68107 0xa3c35c87d9059a 0x21744d6850f060a 0x269c118808109d2) (w 0xc23b817f07d2 0x2d8c5b381a08103 0x1e400f877b00ae 0xcdc04087090136)) (q (w 0x15d403b808303da 0x32c124842d0e8e 0x1c543e58477030a 0x1d1c2ed8003000a) (w 0x136419c8005085a 0x1c3c385806d0e3a 0x1d402d80050e2a 0x25e41f140578006)))))) (q (q (q (q (q (w 0xd5434c86fb12ba 0xc037405b910a 0x208448b802280db 0x64c03686ef0006) (w 0x5ec05d805a80db 0x9202dc47508de 0x1be4628171027e 0x1d603f89b90515)) (q (w 0xb444a98b31046d 0x186c3a0888501c2 0x1b0c35c87670cf2 0x4645bf407782fa) (w 0xdc42b83110776 0x16042d880e90d5e 0x43c11440378006 0x15d42ac85670aca))) (q (q (w 0x203a03fc003122e 0x1afc48d85bb0176 0xa439d875b0c2a 0x8cc33786730cee) (w 0xc2c15f88fd0f9e 0x1c5419c817d0492 0x1c3c02b8113000a 0x86c36740818006)) (q (w 0x154014886f00e6 0x225406a83191292 0x17ec045808900c2 0x12b431c875b0bfe) (w 0x11d430886170946 0x1a64374846d08de 0x13c12583e90f32 0x624036870902f6)))) (q (q (q (w 0xc17f80050e2a 0x185435e805a8053 0x18401085fd0bfe 0x772010c46d112a) (w 0x1cc0f381c3036a 0x17ec44a896f077e 0x20542f080610c52 0x1804442808b0112)) (q (w 0x2e74361861b0c6a 0x13c12583e90042 0x2ac036870902f6 0x1c4c01480a70162) (w 0x1c6c38b82ff0102 0x1c3c00287150f96 0x1ffa010c00300ae 0x5f41858081059a))) (q (q (w 0x1c5423b80570e1e 0x541a84029800a 0x6f43b480091292 0x61c48b887b0372) (w 0x132c01240158006 0x21ec2af807f05e2 0x1560018187122e 0xc643e089490591)) (q (w 0x1bbc01a826901aa 0x724363830306a2 0x245c0c380150a42 0x2e6c3cc87170e12) (w 0x11dc02b870f0aea 0x17542c080050e2a 0x21ec26c85b10b2a 0xc01080290e26))))) (q (q (q (q (w 0x1d941f48918806b 0xc3c1888aad06a2 0x1b1c25684a70606 0x9a429081c9145a) (w 0x1438a84770aea 0x16c42ca85d50b02 0xc0c4887b09b2 0xfa4251878280b7)) (q (w 0x1da44a487090342 0x16c0dc81bd002a 0x16c42ca85d50b02 0x16e001818909b2) (w 0x8fc49289fb012d 0x1541348919004a 0x16c0bd8709002a 0x29c38b89170312))) (q (q (w 0x1c4c43d8035006e 0x165423b85d50052 0x13642ba85b10042 0x15c38780050e2a) (w 0x1d412040158006 0x8a40dc8569065e 0x1c269810b0412 0x12415f846b0466)) (q (w 0x1c6c38b82ff0af2 0x1438a85750f96 0x5438e80570226 0x89411040078006) (w 0x11443080650482 0xf7c384823f030e 0x263c5ce82330f7e 0xce403b82bf0bb6)))) (q (q (q (w 0x44c38784d90aea 0x165400a871d00ae 0x1438a800708ee 0x46c01140218006) (w 0x245c00782090692 0xca42ba857909a6 0x179a007c0030312 0x143c16e813d10b2)) (q (w 0x187c3c3820b0586 0x23c08e80390532 0x1f8c254861b0dea 0x235c252869b0d22) (w 0x3a41fe894d16de 0x1e64384800f0e2e 0x5438e80570e1e 0x1438a800708ee))) (q (q (w 0xa600180210e26 0x1c2428f817b11c5 0xca4269800f128e 0x195431888ba801f) (w 0x724012829b0e12 0x3c38b80e90236 0x157412d856304d6 0xa40538269051e)) (q (w 0x11dc02b870f0aea 0xca40028715000e 0x1c4c0c480150e3a 0x102007c0030042) (w 0x1ba014c18909a6 0x235c38484a300f2 0xd60f881890f32 0x1d7a01bc2af0c8d)))))))) (q (q (w 0x26c5b3802500ce 0xdc384807900de 0x1c5c0748035014e 0x6f412081f10052) (w 0xca40c4800f0372 0x15c38780210e26 0x1c23b80150e3a 0x3e00180050e2a)) (q (w 0x641f080850969 0x24f449c87950ce2 0x92403b885d121e 0xb3443d871302fa) (w 0x540038477001e 0x15c38780050e2a 0x78006 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(1,53),(2,213),(3,1491041),(5,100609676443681),(6,97868145918004),(8,115154870354285937186701358),(9,314474552341835804596781826092),(11,140203706294465),(13,29319771904422479869100076),(14,124829560837028690585968762),(15,14631444625),(17,981881486528626833),(21,137455531204827),(23,69827176177719),(24,67102393584626476411781265),(25,1148557008301645977),(30,80274080735366),(31,140202833830103),(33,42374132395546812791104694922352410774),(34,13758505095),(35,1860047122934841366),(37,1761433),(38,12953264180),(40,100615582687284),(44,1148539963052392598),(46,8523358263),(47,841827035328706507723881693209),(49,7464798320405254185319908294131744),(52,7231902889799566033029),(53,4685909891720541372436),(56,3984857043629607616544),(61,16980386007),(62,16980385985),(72,869295895099056180),(73,84),(76,572024228724490319),(77,1148538311436017716),(79,12986944728738264948768),(81,9076766458802043297844),(84,968374537145409671),(91,9408852905717811847220),(93,1261054627055607813),(97,9408839364679943987252),(98,4686035998008136097824),(101,10268876852),(103,84122639835188),(106,10000310324),(109,309513120556767422683436924972),(122,1148541614467260563),(130,1108007568621101203),(131,999917878962077875),(138,4686035998007800537113),(141,1148553159608090784),(142,1261054626585821189),(153,11806740434629761155120),(164,1148522918474457140),(166,77078097730863163929305140),(168,140202162446496),(187,38387896273750158727315488),(220,11611185204),(222,11074052148),(230,140754602877111),(234,1032479774832167921511787708420),(236,227057674731558),(242,9408974507857700905025),(245,4648863265240792809516),(251,81373592330292),(252,10268852361),(255,37782953514402599168942084),(270,123709487611956),(273,1945624864522625056),(287,114361021644945),(288,140199410892852),(289,106115221209140),(299,9076626847213527859350),(300,1139548159443656878),(307,12282388532),(309,12013690932),(325,9002857885867223187508),(327,9002857882567748780084),(345,106115288719412),(346,101717107744820),(360,1711436584052072507),(369,106115691372596),(374,16980091054),(384,137454054760658),(394,140202833805505),(396,10000318516),(405,12819292332),(407,17114325164),(446,1148555360443424943),(457,1837537923642941517),(458,224306412503116),(465,391851654179504153),(524,841827035144207538489986850822),(564,841837008782219359177322577924),(586,1013431976446238880),(616,7969714099905612644498),(693,210015244476503),(698,2007092),(753,218254266122244),(756,222652312633348),(758,74357940746170611323273268),(772,7674566190327542120583),(778,3449113),(781,3547417),(791,3449129),(799,222105241501740),(814,4575067281746565644332),(828,3547457),(832,3318097),(839,100615582834820),(863,3514721),(874,486442088486084625),(877,423386195876323335),(878,3481969),(916,1540282755446382614),(928,3416445),(931,16980295892),(940,1148536666665402521),(944,140200014716980),(947,13023815693936053395461),(952,14563409944),(955,47832447000583),(959,29319919527919614859411478),(967,1148519072331612310),(968,3416405),(975,968378385771675814),(976,123709487784071),(988,9002839868169843277876),(994,1148536114761842854),(997,8322211925),(999,4685909893919564873760),(1011,3383655),(1013,1261043631469527057),(1017,4686035980413936468000),(1025,972878685320454277),(1034,1824004580007124998),(1043,118210452439092),(1045,3514711),(1046,26297272838396777641328665),(1048,405366852517666820),(1053,37783433305411993916112928),(1054,855785096552194183),(1058,1711436586065338413),(1063,9002857885867558862900),(1070,563000535318634528),(1085,12953559092),(1087,26297272838392927807021076),(1089,27808430166941764950343700),(1092,2398346963153747886088),(1097,69827176153143),(1099,1148555359906676919),(1106,945853788350218387),(1115,1715931934858985494),(1117,162730271252497),(1120,19647258394216945212899348),(1122,999919526551486606),(1123,101167016222772),(1127,4686036005155095838768),(1133,8302034752147771941024),(1139,130568674428267821642678304),(1151,38387453479834795660148768),(1152,202318663221296),(1154,869292044929081486),(1155,1071978770998018193),(1158,138004548583588),(1159,175926223011872),(1163,14429610036),(1179,7231862344207974834228),(1180,1585320400853245984),(1189,869295895434543239),(1197,972878685320454279),(1205,1139515171947372722),(1213,1148536114828992564),(1221,1715907196182986784),(1223,106390084249001693230407705),(1226,25691813736845591649132565),(1234,871594417076403652993359224852),(1238,4058720595962860273696),(1275,15101255815),(1277,16913375373),(1302,38388006954232195318456352),(1311,1958031),(1345,14020088513049064382509),(1347,38386900045993434027507756),(1363,7969822190145161576595),(1366,4612176960270029504558),(1380,11806353092076257017881),(1400,1819524072808636460),(1424,1783494178157273166),(1432,1819489987813892140),(1449,12282159236),(1450,1842018978516606982),(1457,10268893316),(1463,11474266673745844420628),(1469,309514329408786528776199782420),(1483,37782363340203724858834988)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2612791 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0xf2007c00303ed 0x894120401580a6 0xe6c0328377120e 0x30c00a80450c12) (w 0x2200ac003030e 0x8c00a8319001e 0x5600181870186 0x1d041a082d103d5)) (q (w 0x1b0c35c85250cf2 0x2174124898f135a 0x269200cc17d08ee 0x26c34d80a70c36) (w 0x128c252801500be 0xf841ef8477013e 0x245a010c00307fa 0x7c00a40238006))) (q (q (w 0x29c251809b002b 0xff423b8b7b0efe 0xc145401f8006 0xa600182b2804b) (w 0x33a01ac003051d 0xc13540378006 0xf600185748073 0x6e2020c00304cd)) (q (w 0xc0de40458006 0x14e001884e8093 0x1d8202ac0030bd9 0xc3dc40578006) (w 0x186001882680b7 0x21ea032c0030cb9 0xc4bd40678006 0x1be00188c680db)))) (q (q (q (w 0x902028c00300a1 0xc17140738006 0x1de001893680eb 0xad203cc0030121) (w 0xc065407f8006 0x20e00183188103 0x7fa042c00301a9 0xc10e40878006)) (q (w 0x136001804c8113 0x28a005c0030015 0xc0a6408b8006 0x23e0018148811b) (w 0x32048c0030485 0xc05b400d8006 0x256197816e8007 0x200c5b18aa70011))) (q (q (w 0x2294004409792b6 0x15742ad808116c6 0x1ca41c984688137 0x20ac05880ab16aa) (w 0x2dbc1b683710f22 0xa7441686510cae 0x220a04fc1c901d2 0x2860e78995172e)) (q (w 0x2402051c0070e31 0x1c4a043c1df010e 0x28c38d807d00ba 0x1742c0802e80bb) (w 0x41c18088da805f 0x12401a85630ad2 0xf403380890106 0x11344fb84c1032e))))) (q (q (q (q (w 0x176051802f0e26 0x18fc59085110b35 0x1c6a03ec5e90bc6 0xfe411f40838e8e) (w 0x1f43848235013a 0x1b5c08e88bb010e 0xc3c18886110c56 0x26445b8777008e)) (q (w 0x16040e485211126 0x1c5c07483fd0106 0x14389804d0e16 0xbc051805d0126) (w 0x2841b6887e805f 0x3a41fe87cb132a 0x2d541f2839480bb 0x2304038847b08e6))) (q (q (w 0x5e416c851110ba 0x36c4414071849a 0x2cc402e88150746 0xff43e5877700e2) (w 0x5e4182830901d2 0x14042b2875880bb 0x1241b2802713f6 0x1e840fc8009006e)) (q (w 0xf438e80f50066 0x1c38c844f005e 0x252013c70b0e2e 0x134401c813f001a) (w 0x46c1cd400d8102 0x1404486855906fa 0x1dc03489fb00e6 0x23c092804906ca)))) (q (q (q (w 0x25c24a800d16c6 0xf4040819d098e 0x1c5438e87710002 0xbc38c870b004e) (w 0xe6a000c005000e 0x62c01f808d092a 0x12fc22681050012 0x2402489f70af2)) (q (w 0xc544fb8105057e 0x1c742bc84bf089a 0xbc38c80010226 0xac08d400d800e) (w 0x62c38480150b22 0x1c4c04f830300ba 0x131c38a87170106 0x1400387190e3a))) (q (q (w 0x9e0068001005e 0x22ec38488c50029 0x147c51f80470c56 0x9c00b8329032e) (w 0x438b80e90392 0x1c64006871d098e 0x1faa000c007005e 0x1b6c38288150c36)) (q (w 0x143c5568a870ad6 0x21145788b970b36 0x1fcc18683070022 0x160404c824902f2) (w 0xfac467400787fa 0x362cd850f150e 0x1c72000c0010e1d 0x95a00bc719022a)))))) (q (q (q (q (q (w 0x22c1768053008a 0xae0ca8030804f 0x24054896b03e5 0x9a004c0410046) (w 0xf4028807f0d1e 0x17a011c0010afa 0x1b7435f806309b6 0x15fc2a184ad0f22)) (q (w 0x1f3c33886750cee 0xf4564817711fe 0x148412480930016 0x1c64011870b0002) (w 0x2140078708804f 0x8040fe80090daa 0x438d806503ea 0xb441884188013))) (q (q (w 0x78c05d893909b6 0x239c111850b094e 0x1e4431786150d7e 0x19dc33c87e703b2) (w 0x148433786710ce6 0x8c004870a801f 0xc1c18683030e32 0x243c166871b004e)) (q (w 0xc0c3cf81c1001e 0x24c0058041004e 0x1c6438d80230e16 0x1c6c03d80010492) (w 0x40a582588013 0x225c51f822b02ea 0xcd43e284d302a2 0x162c0008041021a)))) (q (q (q (w 0x2638d80090e3a 0x2a0a007c44d0039 0x200ec2d91316 0x129c00d40238056) (w 0x28b44d6801d095a 0x6e2c0871908ee 0x1c2445d800f0c55 0x70400d84c10046)) (q (w 0xc1c086879f0556 0x14843f98303061a 0x1604025870b0492 0x24c2be800b0082) (w 0x792007c0010012 0x24007871d0b2a 0x22ec384401b8002 0xcd43e281c10046))) (q (q (w 0x4cc339862f00da 0x12fc00482490082 0x400d80030e16 0xd2001c00f0e3a) (w 0x10a004c049010a 0x4340e6815109d6 0x6c25f80030606 0x15f4020800f0e3a)) (q (w 0xb3401240038002 0xc38b400f814e 0x11dc007883a8007 0x10401e84ab00d6) (w 0x3e3e585810002 0xcac41e809b00a9 0x644040805b025a 0xf400787190d1e))))) (q (q (q (q (w 0x1fc028800b0082 0xf4004400f8002 0x312004c0010082 0x1c2a00dc7cb08ee) (w 0x3e0018093001e 0x1c04c80130019 0x21145788681001e 0x1fcc18683070022)) (q (w 0x2c29085810036 0x24c3e583fd0492 0x752003c0010006 0x39c07186b90ece) (w 0xf9c384801f0042 0x6423b83e107d2 0x1c2c3e5800b0526 0x4003871d00ae))) (q (q (w 0x2001c0030126 0xb34004400d80b2 0x3406f8b531112 0x46c00a8709009e) (w 0xcd42bd800b0316 0x131c00080570e16 0x1c38e80030e32 0x1c2c02687128007)) (q (w 0x18438b40078006 0xc00082930e26 0xe00187128013 0x74c01d890504a9) (w 0x2441a6894b0212 0x10403c807500ce 0x20c00b81970052 0x1c0028715085a)))) (q (w 0xc2d880090002 0x1e3c0378b52800b 0xc01480050e3a 0x10082) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h28 h44 h58 h59 h64 h78 h79 h100 h114 h116 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u52 := (R u116 Z2647 116)
  have u115 := (R u116 (R u114 (R u100 Z2676 100) 114) 116)
  have u120 := (R u116 (R u114 (R u100 Z2685 100) 114) 116)
  have u124 := (R u116 (R u114 (R u100 Z2687 100) 114) 116)
  have u84 := (R u116 (R u114 (R u100 Z2689 100) 114) 116)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u20 := (R (R (R Z4031 u60 60) u84 84) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u51 := (R (R (R Z4151 u60 60) u115 115) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have u56 := (R (R (R Z4162 u60 60) u120 120) u124 124)
  have good : Claims4 f s2612791 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1085 21),(R u57 Z2074 57),Z3399⟩,⟨(R u79 Z344 79),Z1322,Z2356,Z3645⟩,⟨Z548,(R u78 Z1546 78),(R u114 Z2592 114),Z3884⟩,⟨(R (R Z798 u14 14) u15 15),(R u116 (R u100 Z1852 100) 116),(R u57 Z3106 57),(R (R Z798 u14 14) u15 15)⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1157 85),Z2164,Z3447⟩,⟨(R u1 Z421 1),Z1375,Z2376,Z3719⟩,⟨(R (R Z591 u28 28) u44 44),(R u79 Z1585 79),(R u56 (R u51 Z2811 51) 56),(R (R Z591 u28 28) u44 44)⟩,⟨(R u78 Z818 78),(R u37 Z1907 37),(R (R Z3184 u58 58) u64 64),(R u78 Z818 78)⟩⟩,⟨⟨(R u65 Z129 65),(R u20 Z1194 20),Z2220,Z3525⟩,⟨Z489,(R (R Z1446 u84 84) u124 124),(R u79 Z2415 79),Z3763⟩,⟨(R u79 (R u78 Z647 78) 79),(R (R Z1631 u28 28) u64 64),(R u57 Z2923 57),(R u79 (R u78 Z647 78) 79)⟩,⟨Z936,(R u37 Z1959 37),Z3258,Z936⟩⟩,⟨⟨Z247,(R u57 Z1245 57),(R u37 Z2285 37),Z3604⟩,⟨Z515,(R Z1525 u14 14),(R (R Z2456 u44 44) u64 64),Z3832⟩,⟨(R u79 Z761 79),(R u114 (R u100 Z1752 100) 114),(R u121 Z2940 121),(R u79 Z761 79)⟩,⟨(R (R (R u20 Z1013 20) u28 28) u52 52),(R u56 Z2019 56),Z3319,(R (R (R u20 Z1013 20) u28 28) u52 52)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1107 85),(R u121 Z2096 121),Z3412⟩,⟨Z378,Z1336,(R u78 Z2362 78),Z3666⟩,⟨(R u79 Z555 79),Z1558,(R (R (R u51 Z2618 51) u52 52) u59 59),(R (R Z3915 u60 60) u124 124)⟩,⟨(R u79 (R u78 Z806 78) 79),(R u116 (R u100 Z1861 100) 116),(R u57 Z3118 57),(R u79 (R u78 Z806 78) 79)⟩⟩,⟨⟨Z88,(R u85 Z1167 85),Z2168,Z3495⟩,⟨Z462,Z1389,Z2387,Z3733⟩,⟨Z605,(R u79 Z1589 79),(R u56 Z2815 56),Z605⟩,⟨Z822,(R u37 Z1913 37),Z3207,Z822⟩⟩,⟨⟨Z146,(R u56 (R u20 Z1200 20) 56),(R u100 Z2251 100),Z3568⟩,⟨(R u78 Z496 78),(R u85 Z1475 85),Z2420,Z3789⟩,⟨(R u78 Z698 78),Z1650,(R u57 Z2927 57),(R u78 Z698 78)⟩,⟨(R u51 (R u20 Z945 20) 51),(R u37 Z1970 37),Z3262,(R u51 (R u20 Z945 20) 51)⟩⟩,⟨⟨(R u78 Z290 78),(R u121 Z1268 121),(R u101 Z2317 101),Z3611⟩,⟨Z522,(R u78 Z1532 78),(R (R Z2461 u44 44) u64 64),Z3868⟩,⟨(R u79 Z765 79),(R u114 Z1758 114),(R u121 Z2944 121),(R u79 Z765 79)⟩,⟨(R u21 Z1050 21),(R u56 Z2031 56),Z3325,(R u21 Z1050 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1112 85),Z2117,Z3432⟩,⟨Z395,Z1340,(R u78 Z2368 78),Z3707⟩,⟨Z562,Z1571,(R u56 Z2768 56),Z4064⟩,⟨(R u79 Z810 79),(R u37 Z1873 37),(R u121 Z3143 121),(R u79 Z810 79)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1171 85),(R (R Z2191 u44 44) u59 59),Z3512⟩,⟨Z474,Z1393,Z2399,Z3752⟩,⟨Z614,(R u79 Z1596 79),(R (R (R Z2855 u115 115) u117 117) u120 120),Z614⟩,⟨(R u20 Z897 20),(R u101 Z1936 101),Z3211,(R u20 Z897 20)⟩⟩,⟨⟨(R Z163 u36 36),Z1222,(R u100 Z2258 100),Z3574⟩,⟨Z500,Z1504,(R u79 Z2426 79),Z3816⟩,⟨(R u78 Z706 78),Z1656,(R u121 Z2932 121),(R u78 Z706 78)⟩,⟨(R u51 Z956 51),(R u101 Z1987 101),Z3300,(R u51 Z956 51)⟩⟩,⟨⟨Z300,(R u121 Z1280 121),Z2332,Z3615⟩,⟨(R u79 Z539 79),(R u78 Z1538 78),Z2484,Z3876⟩,⟨(R u79 Z774 79),(R u51 Z1785 51),(R u121 Z2979 121),(R u79 Z774 79)⟩,⟨(R u85 Z1066 85),Z2046,Z3333,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u21 Z1140 21),(R (R Z2143 u44 44) u58 58),Z3437⟩,⟨Z404,(R (R Z1364 u28 28) u59 59),Z2372,Z3713⟩,⟨(R Z586 u28 28),Z1580,(R u114 Z2797 114),(R (R Z4138 u60 60) u124 124)⟩,⟨(R u78 Z814 78),(R u101 Z1895 101),Z3178,(R u78 Z814 78)⟩⟩,⟨⟨(R u65 Z125 65),(R u20 Z1188 20),(R Z2196 u59 59),Z3519⟩,⟨(R Z481 u14 14),Z1432,Z2411,Z3759⟩,⟨Z618,Z1606,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z618⟩,⟨(R u114 Z927 114),(R u101 Z1940 101),(R (R Z3234 u59 59) u64 64),(R u114 Z927 114)⟩⟩,⟨⟨(R u100 Z180 100),(R (R Z1234 u84 84) u120 120),(R u100 Z2267 100),Z3579⟩,⟨(R u78 Z504 78),Z1515,Z2435,Z3827⟩,⟨(R u78 Z720 78),(R (R (R Z1735 u33 33) u36 36) u50 50),(R u121 Z2936 121),(R u78 Z720 78)⟩,⟨(R u20 Z995 20),(R u101 Z1998 101),(R (R Z3315 u120 120) u124 124),(R u20 Z995 20)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1310 u28 28) u58 58),Z2343,Z3619⟩,⟨(R u79 Z544 79),(R u78 Z1542 78),Z2488,Z3880⟩,⟨Z794,(R u100 Z1800 100),(R u121 Z3037 121),Z794⟩,⟨(R u21 Z1078 21),(R u100 Z2055 100),Z3351,(R u21 Z1078 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1103 85),(R u57 Z2076 57),Z3401⟩,⟨(R u79 Z346 79),Z1325,Z2358,Z3661⟩,⟨(R u79 Z550 79),Z1553,(R u51 Z2613 51),Z3885⟩,⟨(R (R Z801 u14 14) u15 15),(R u116 (R u100 Z1854 100) 116),(R u57 Z3111 57),(R (R Z801 u14 14) u15 15)⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1158 85),Z2165,Z3471⟩,⟨Z429,Z1381,Z2382,Z3721⟩,⟨Z594,Z1586,(R u56 (R u51 Z2812 51) 56),Z594⟩,⟨(R u78 Z819 78),(R u37 Z1908 37),Z3204,(R u78 Z819 78)⟩⟩,⟨⟨(R u65 Z130 65),(R u56 (R u20 Z1195 20) 56),Z2221,Z3563⟩,⟨(R u78 Z491 78),(R u21 Z1449 21),Z2416,Z3764⟩,⟨(R u79 (R u78 Z648 78) 79),(R (R Z1632 u28 28) u64 64),(R u57 Z2924 57),(R u79 (R u78 Z648 78) 79)⟩,⟨(R u20 Z941 20),(R u37 Z1960 37),Z3259,(R u20 Z941 20)⟩⟩,⟨⟨(R u78 Z284 78),(R u57 Z1248 57),(R u37 Z2287 37),Z3608⟩,⟨Z516,Z1527,(R (R Z2458 u44 44) u64 64),Z3854⟩,⟨(R u79 Z762 79),(R u100 Z1753 100),(R u121 Z2941 121),(R u79 Z762 79)⟩,⟨(R (R (R u20 Z1014 20) u28 28) u52 52),Z2020,Z3321,(R (R (R u20 Z1014 20) u28 28) u52 52)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1108 85),(R u121 Z2100 121),Z3417⟩,⟨Z379,Z1337,(R u78 Z2365 78),Z3668⟩,⟨(R u79 Z556 79),Z1560,(R (R (R u51 Z2619 51) u52 52) u59 59),(R (R Z3937 u60 60) u124 124)⟩,⟨(R u79 (R u78 Z807 78) 79),(R u116 (R u100 Z1863 100) 116),(R u121 Z3132 121),(R u79 (R u78 Z807 78) 79)⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1168 85),Z2169,Z3508⟩,⟨Z463,Z1390,Z2388,Z3735⟩,⟨Z611,(R u79 Z1591 79),(R u51 Z2824 51),Z611⟩,⟨Z823,(R u101 Z1933 101),Z3208,Z823⟩⟩,⟨⟨(R u20 Z149 20),(R u56 (R u20 Z1201 20) 56),Z2253,Z3569⟩,⟨(R u78 Z497 78),Z1496,(R u79 Z2421 79),Z3791⟩,⟨(R u78 Z701 78),Z1651,(R u57 Z2928 57),(R u78 Z701 78)⟩,⟨(R u51 (R u20 Z946 20) 51),(R u37 Z1972 37),Z3263,(R u51 (R u20 Z946 20) 51)⟩⟩,⟨⟨(R u78 Z291 78),(R u121 Z1271 121),Z2325,Z3612⟩,⟨Z528,Z1533,Z2480,Z3873⟩,⟨(R u79 Z771 79),Z1765,(R u121 Z2945 121),(R u79 Z771 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2033 u36 36),Z3327,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1129,(R (R Z2138 u44 44) u58 58),Z3433⟩,⟨Z400,Z1341,Z2369,Z3708⟩,⟨Z565,(R Z1574 u15 15),(R u56 Z2769 56),(R (R Z4076 u60 60) u124 124)⟩,⟨(R u79 Z811 79),(R u37 Z1875 37),(R u121 Z3144 121),(R u79 Z811 79)⟩⟩,⟨⟨(R u65 Z116 65),Z1180,(R (R Z2193 u44 44) u59 59),Z3514⟩,⟨Z475,Z1421,(R Z2406 u15 15),Z3756⟩,⟨Z615,Z1597,(R u56 Z2862 56),Z615⟩,⟨Z900,(R u101 Z1937 101),Z3231,Z900⟩⟩,⟨⟨(R u100 Z174 100),(R (R Z1230 u84 84) u120 120),(R u100 Z2260 100),Z3575⟩,⟨Z501,Z1507,(R u79 Z2427 79),Z3817⟩,⟨(R u78 Z717 78),Z1657,(R u121 Z2933 121),(R u78 Z717 78)⟩,⟨Z979,(R u101 Z1995 101),Z3306,Z979⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z1288,Z2335,Z3616⟩,⟨Z541,Z1539,Z2485,Z3877⟩,⟨(R u79 Z775 79),(R (R Z1787 u33 33) u36 36),(R u121 (R u114 Z2980 114) 121),(R u79 Z775 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u100 Z2048 100),Z3337,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u21 Z1143 21),Z2144,Z3439⟩,⟨Z405,(R (R Z1365 u28 28) u59 59),(R u78 Z2373 78),Z3715⟩,⟨(R (R Z588 u28 28) u44 44),(R u79 Z1582 79),(R u114 Z2798 114),(R (R Z4165 u60 60) u124 124)⟩,⟨(R u78 Z815 78),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z3179 u58 58) u64 64),(R u78 Z815 78)⟩⟩,⟨⟨(R u65 Z126 65),(R u56 (R u20 Z1189 20) 56),Z2217,Z3521⟩,⟨(R Z484 u14 14),(R (R Z1442 u84 84) u124 124),(R u79 Z2412 79),Z3760⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1609,(R (R u56 Z2883 56) u64 64),(R (R (R Z639 u5 5) u14 14) u15 15)⟩,⟨(R u114 Z928 114),(R u101 Z1941 101),(R (R Z3236 u59 59) u64 64),(R u114 Z928 114)⟩⟩,⟨⟨(R u100 Z182 100),Z1235,(R Z2272 u124 124),Z3598⟩,⟨Z505,Z1518,Z2437,Z3828⟩,⟨(R u78 Z721 78),(R u100 Z1749 100),(R u121 Z2937 121),(R u78 Z721 78)⟩,⟨(R u20 Z1001 20),(R u101 Z2000 101),(R (R Z3316 u120 120) u124 124),(R u20 Z1001 20)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z1311 u28 28) u58 58),Z2346,Z3620⟩,⟨(R u79 Z545 79),(R u78 Z1543 78),(R u116 (R u114 Z2571 114) 116),Z3881⟩,⟨Z795,(R (R Z1817 u97 97) u115 115),(R u121 Z3038 121),Z795⟩,⟨(R u21 Z1080 21),Z2064,Z3384,(R u21 Z1080 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1104 85),(R u57 Z2080 57),Z3403⟩,⟨(R Z349 u69 69),Z1328,(R u78 Z2359 78),Z3663⟩,⟨(R u79 Z551 79),Z1554,(R (R (R u51 Z2615 51) u52 52) u59 59),Z3886⟩,⟨(R u79 (R u78 Z804 78) 79),(R u116 (R u100 Z1856 100) 116),(R u57 Z3112 57),(R u79 (R u78 Z804 78) 79)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1159 85),Z2166,Z3472⟩,⟨Z455,Z1385,Z2383,Z3722⟩,⟨Z599,(R u79 Z1587 79),(R u56 (R u51 Z2813 51) 56),Z599⟩,⟨Z820,(R u37 Z1910 37),Z3205,Z820⟩⟩,⟨⟨Z139,(R u56 Z1197 56),Z2222,Z3564⟩,⟨(R u78 Z492 78),(R u21 Z1452 21),(R u79 Z2417 79),Z3784⟩,⟨(R u78 Z650 78),Z1639,(R u57 Z2925 57),(R u78 Z650 78)⟩,⟨(R u51 (R u20 Z943 20) 51),(R u37 Z1961 37),Z3260,(R u51 (R u20 Z943 20) 51)⟩⟩,⟨⟨(R u78 Z287 78),(R u57 Z1251 57),Z2299,Z3609⟩,⟨Z520,(R u78 Z1529 78),(R Z2459 u64 64),Z3861⟩,⟨(R u79 Z763 79),(R u114 (R u100 Z1754 100) 114),(R u121 Z2942 121),(R u79 Z763 79)⟩,⟨(R (R (R u20 Z1015 20) u28 28) u52 52),(R u56 Z2021 56),Z3322,(R (R (R u20 Z1015 20) u28 28) u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1110 85),(R u121 Z2102 121),Z3424⟩,⟨Z382,Z1338,Z2366,Z3670⟩,⟨(R u79 Z557 79),Z1562,Z2753,(R (R Z4047 u60 60) u124 124)⟩,⟨(R u79 Z808 79),(R u116 (R u100 Z1864 100) 116),(R u121 Z3137 121),(R u79 Z808 79)⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1169 85),Z2170,Z3509⟩,⟨Z469,Z1391,Z2390,Z3746⟩,⟨Z612,Z1592,Z2852,Z612⟩,⟨Z883,(R u101 Z1934 101),Z3209,Z883⟩⟩,⟨⟨(R u20 Z155 20),(R u56 Z1202 56),(R u100 Z2254 100),Z3570⟩,⟨(R u78 Z498 78),Z1500,(R u79 Z2424 79),Z3792⟩,⟨(R u78 Z702 78),Z1653,(R u121 Z2930 121),(R u78 Z702 78)⟩,⟨Z953,(R u101 Z1985 101),Z3293,Z953⟩⟩,⟨⟨(R u78 Z293 78),(R u121 Z1274 121),Z2329,Z3613⟩,⟨Z532,(R u78 Z1536 78),Z2482,Z3874⟩,⟨(R u79 Z772 79),(R u51 Z1782 51),(R u121 (R u114 Z2977 114) 121),(R u79 Z772 79)⟩,⟨(R u85 Z1060 85),(R u100 Z2042 100),Z3328,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1131 21),(R (R Z2140 u44 44) u58 58),Z3434⟩,⟨Z401,Z1358,(R u78 Z2370 78),Z3710⟩,⟨Z566,(R Z1577 u15 15),(R (R Z2778 u50 50) u53 53),(R (R Z4121 u60 60) u124 124)⟩,⟨(R u79 Z812 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3158,(R u79 Z812 79)⟩⟩,⟨⟨(R u65 Z117 65),Z1182,(R (R Z2194 u44 44) u59 59),Z3515⟩,⟨Z479,Z1423,(R Z2408 u15 15),Z3757⟩,⟨Z616,(R u79 Z1598 79),(R u56 Z2863 56),Z616⟩,⟨(R (R Z908 u17 17) u50 50),(R u101 Z1938 101),(R (R Z3232 u59 59) u64 64),(R (R Z908 u17 17) u50 50)⟩⟩,⟨⟨(R u100 Z176 100),(R (R Z1231 u84 84) u120 120),Z2262,Z3577⟩,⟨(R u78 Z502 78),Z1511,(R u79 Z2428 79),Z3823⟩,⟨(R u78 Z718 78),Z1658,(R u121 Z2934 121),(R u78 Z718 78)⟩,⟨(R (R (R Z984 u81 81) u84 84) u115 115),(R u101 Z1996 101),(R (R Z3311 u120 120) u124 124),(R (R (R Z984 u81 81) u84 84) u115 115)⟩⟩,⟨⟨(R u79 Z331 79),Z1293,Z2340,Z3617⟩,⟨Z542,(R u78 Z1540 78),Z2486,Z3878⟩,⟨(R u79 Z776 79),(R u100 Z1796 100),(R u121 (R u114 Z2981 114) 121),(R u79 Z776 79)⟩,⟨Z1076,(R u100 Z2050 100),Z3339,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u21 Z1144 21),Z2147,Z3441⟩,⟨Z406,(R (R Z1366 u28 28) u59 59),(R u78 Z2374 78),Z3716⟩,⟨(R (R Z589 u28 28) u44 44),Z1583,(R (R Z2803 u117 117) u120 120),(R (R Z4166 u60 60) u124 124)⟩,⟨(R u78 Z816 78),Z1905,(R (R Z3180 u58 58) u64 64),(R u78 Z816 78)⟩⟩,⟨⟨(R u65 Z127 65),(R u56 Z1191 56),Z2218,Z3522⟩,⟨(R u78 Z486 78),(R (R Z1444 u84 84) u124 124),Z2413,Z3761⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R (R Z1628 u28 28) u64 64),(R (R u56 (R Z2884 u52 52) 56) u64 64),(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨(R u114 Z929 114),Z1957,Z3239,(R u114 Z929 114)⟩⟩,⟨⟨(R u100 Z185 100),(R u57 Z1239 57),Z2276,Z3602⟩,⟨Z509,(R Z1521 u14 14),Z2439,Z3829⟩,⟨(R u78 Z723 78),(R u114 (R u100 Z1750 100) 114),(R u121 Z2938 121),(R u78 Z723 78)⟩,⟨(R (R u20 Z1010 20) u28 28),Z2009,Z3317,(R (R u20 Z1010 20) u28 28)⟩⟩,⟨⟨Z336,(R (R Z1312 u28 28) u58 58),(R Z2353 u14 14),Z3632⟩,⟨Z546,Z1544,(R u116 (R u114 Z2579 114) 116),Z3882⟩,⟨Z796,(R u100 Z1849 100),(R u121 Z3041 121),Z796⟩,⟨(R u21 Z1081 21),(R u57 Z2067 57),Z3394,(R u21 Z1081 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1106 85),(R u121 Z2093 121),Z3410⟩,⟨Z371,Z1335,Z2361,Z3665⟩,⟨Z554,Z1557,(R (R (R u51 Z2616 51) u52 52) u59 59),Z3903⟩,⟨(R u79 (R u78 Z805 78) 79),(R u116 (R u100 Z1858 100) 116),(R u57 Z3117 57),(R u79 (R u78 Z805 78) 79)⟩⟩,⟨⟨Z87,(R u85 Z1166 85),Z2167,Z3491⟩,⟨Z459,Z1388,Z2385,Z3724⟩,⟨Z601,Z1588,(R u56 Z2814 56),Z601⟩,⟨Z821,(R u37 Z1911 37),Z3206,Z821⟩⟩,⟨⟨Z141,(R u20 Z1199 20),Z2250,Z3566⟩,⟨Z495,(R u21 Z1455 21),(R u79 Z2418 79),Z3787⟩,⟨(R u79 Z656 79),Z1645,(R u57 Z2926 57),(R u79 Z656 79)⟩,⟨(R u20 Z944 20),(R u37 Z1969 37),Z3261,(R u20 Z944 20)⟩⟩,⟨⟨(R u78 Z288 78),(R u121 Z1265 121),(R u101 Z2311 101),Z3610⟩,⟨Z521,Z1530,(R (R Z2460 u44 44) u64 64),Z3866⟩,⟨(R u79 Z764 79),(R u114 Z1755 114),(R u121 Z2943 121),(R u79 Z764 79)⟩,⟨(R u21 Z1044 21),(R u56 Z2025 56),Z3323,(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1111 85),(R u121 Z2106 121),Z3430⟩,⟨Z391,Z1339,Z2367,Z3694⟩,⟨Z558,Z1566,(R u56 Z2767 56),(R (R Z4062 u60 60) u124 124)⟩,⟨(R u79 Z809 79),(R u100 Z1866 100),(R u121 Z3138 121),(R u79 Z809 79)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1170 85),Z2188,Z3510⟩,⟨Z473,Z1392,Z2394,Z3747⟩,⟨Z613,(R u79 Z1595 79),(R (R (R Z2854 u115 115) u117 117) u120 120),Z613⟩,⟨(R u20 Z894 20),(R u101 Z1935 101),Z3210,(R u20 Z894 20)⟩⟩,⟨⟨(R u20 Z158 20),Z1216,Z2256,Z3572⟩,⟨Z499,Z1501,Z2425,Z3810⟩,⟨(R u78 Z704 78),Z1655,(R u121 Z2931 121),(R u78 Z704 78)⟩,⟨(R u51 Z954 51),(R u101 Z1986 101),Z3294,(R u51 Z954 51)⟩⟩,⟨⟨(R Z296 u69 69),(R u121 Z1277 121),Z2330,Z3614⟩,⟨(R Z533 u15 15),Z1537,Z2483,Z3875⟩,⟨(R u79 Z773 79),(R u51 Z1784 51),(R u121 Z2978 121),(R u79 Z773 79)⟩,⟨(R u85 Z1062 85),(R u100 Z2044 100),Z3331,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1133 21),(R (R Z2141 u44 44) u58 58),Z3436⟩,⟨Z403,(R (R Z1363 u28 28) u59 59),(R u78 Z2371 78),Z3712⟩,⟨Z567,(R Z1579 u15 15),(R u114 Z2796 114),(R (R Z4130 u60 60) u124 124)⟩,⟨(R u79 Z813 79),(R u101 Z1889 101),Z3167,(R u79 Z813 79)⟩⟩,⟨⟨(R u65 Z118 65),(R u20 Z1187 20),(R (R Z2195 u44 44) u59 59),Z3517⟩,⟨(R Z480 u14 14),Z1426,Z2409,Z3758⟩,⟨Z617,(R u79 Z1599 79),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z617⟩,⟨Z926,(R u101 Z1939 101),(R (R Z3233 u59 59) u64 64),Z926⟩⟩,⟨⟨Z178,(R (R Z1233 u84 84) u120 120),(R u100 Z2264 100),Z3578⟩,⟨(R u78 Z503 78),Z1513,Z2429,Z3826⟩,⟨(R u78 Z719 78),Z1712,(R u121 Z2935 121),(R u78 Z719 78)⟩,⟨(R (R (R Z985 u81 81) u84 84) u115 115),(R u101 Z1997 101),(R (R Z3312 u120 120) u124 124),(R (R (R Z985 u81 81) u84 84) u115 115)⟩⟩,⟨⟨Z333,Z1305,Z2341,Z3618⟩,⟨(R u79 Z543 79),Z1541,Z2487,Z3879⟩,⟨Z777,(R u100 Z1798 100),(R u121 Z2982 121),Z777⟩,⟨(R u21 Z1077 21),Z2052,Z3341,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u85 Z1156 85),Z2156,Z3445⟩,⟨(R u1 Z408 1),Z1373,(R u78 Z2375 78),Z3718⟩,⟨(R (R Z590 u28 28) u44 44),Z1584,Z2806,(R (R Z590 u28 28) u44 44)⟩,⟨(R u78 Z817 78),(R u37 Z1906 37),(R (R Z3181 u58 58) u64 64),(R u78 Z817 78)⟩⟩,⟨⟨(R u65 Z128 65),(R u20 Z1193 20),Z2219,Z3524⟩,⟨Z488,(R (R Z1445 u84 84) u124 124),Z2414,Z3762⟩,⟨(R u79 (R u78 Z645 78) 79),(R (R Z1629 u28 28) u64 64),(R (R u56 (R Z2885 u52 52) 56) u64 64),(R u79 (R u78 Z645 78) 79)⟩,⟨(R (R Z930 u81 81) u84 84),Z1958,Z3247,(R (R Z930 u81 81) u84 84)⟩⟩,⟨⟨(R Z188 u84 84),(R u57 Z1242 57),(R u37 Z2278 37),Z3603⟩,⟨Z512,(R Z1524 u14 14),Z2450,Z3830⟩,⟨(R u79 Z756 79),(R u100 Z1751 100),(R u121 Z2939 121),(R u79 Z756 79)⟩,⟨(R (R (R u20 Z1011 20) u28 28) u52 52),Z2011,Z3318,(R (R (R u20 Z1011 20) u28 28) u52 52)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z1314 u28 28) u58 58),(R Z2354 u14 14),Z3639⟩,⟨Z547,(R u78 Z1545 78),(R u116 (R u114 Z2580 114) 116),Z3883⟩,⟨Z797,(R u116 (R u100 Z1850 100) 116),Z3105,Z797⟩,⟨(R u21 Z1083 21),(R u57 Z2070 57),Z3395,(R u21 Z1083 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
