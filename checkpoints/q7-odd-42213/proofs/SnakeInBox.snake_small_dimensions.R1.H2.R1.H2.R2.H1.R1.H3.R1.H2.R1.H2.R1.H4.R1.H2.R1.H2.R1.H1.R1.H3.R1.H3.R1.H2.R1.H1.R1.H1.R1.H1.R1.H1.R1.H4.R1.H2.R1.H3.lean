import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2297671 : Store4 := (node (node (node (node (node (lf 57349) (lf 8707709976289488437388) (lf 761885) (lf 92369177608216)) (node (lf 110512261177481) (lf 12685107355) (lf 7047028777) (lf 110512261177481)) (node (lf 1253401) (lf 127007486189767) (lf 141304358772929) (lf 1253401)) (node (lf 123705863938201) (lf 8781650092566125265038) (lf 3408201) (lf 123705863938201))) (node (node (lf 10000375941) (lf 1450033) (lf 69825364418639) (lf 10000375941)) (node (lf 112710479093893) (lf 106115557073053) (lf 7449927727) (lf 112710479093893)) (node (lf 6789122479188201341064) (lf 12101532530700077023240) (lf 3178761) (lf 6789122479188201341064)) (node (lf 94569275629700) (lf 123709085524113) (lf 3359063) (lf 94569275629700))) (node (node (lf 11208351879) (lf 106114751766697) (lf 1585320401457250336) (lf 11208351879)) (node (lf 7674638256168252833928) (lf 1581121) (lf 1657385142991847472) (lf 7674638256168252833928)) (node (lf 85837127663781805736230924) (lf 14631420108) (lf 3178789) (lf 85837127663781805736230924)) (node (lf 22542605918217) (lf 1540278906820018198) (lf 3228003) (lf 22542605918217))) (node (node (lf 40134926082057) (lf 12819308711) (lf 23757373539) (lf 40134926082057)) (node (lf 85772108734596) (lf 1459208065542299652) (lf 208915397443644) (lf 85772108734596)) (node (lf 6509830173) (lf 7449747535) (lf 3424565) (lf 6509830173)) (node (lf 1532079) (lf 6376087635) (lf 3449251) (lf 1532079)))) (node (node (node (lf 1204359) (lf 7449485359) (lf 121510666272924) (lf 1376296)) (node (lf 1155085) (lf 4362575931) (lf 128108608430249) (lf 1155085)) (node (lf 1261021641035644936) (lf 127008023109831) (lf 3162371) (lf 1261021641035644936)) (node (lf 106113677861009) (lf 5436448841) (lf 3539273) (lf 106113677861009))) (node (node (lf 7231862348606289805445) (lf 4362477615) (lf 123710025195735) (lf 7231862348606289805445)) (node (lf 3154255887) (lf 4362592315) (lf 140203773452495) (lf 3154255887)) (node (lf 7969822190145161576584) (lf 119311039013063) (lf 3457297) (lf 7969822190145161576584)) (node (lf 56627600613383) (lf 679955) (lf 3490135) (lf 56627600613383))) (node (node (lf 7305658333200028598407) (lf 864788446912544936) (lf 123710025179345) (lf 7305658333200028598407)) (node (lf 1677893651) (lf 1441187619047604256) (lf 1007667) (lf 1677893651)) (node (lf 8117414157133615890572) (lf 7315497029) (lf 3375401) (lf 8117414157133615890572)) (node (lf 10920940892388331913224) (lf 999917878962077846) (lf 3424615) (lf 10920940892388331913224))) (node (node (lf 110510650499207) (lf 104465954029718) (lf 13208364209916567371846) (lf 110510650499207)) (node (lf 1677910023) (lf 112163609419908) (lf 1720444884832075870) (lf 1677910023)) (node (lf 4362346513) (lf 7449862223) (lf 3350935) (lf 4362346513)) (node (lf 4094042157) (lf 14967070875) (lf 3416479) (lf 4094042157)))) (node (node (node (lf 4630585349) (lf 12819243183) (lf 53332690001999) (lf 1835104)) (node (lf 9887797121270329483268) (lf 532541) (lf 893005) (lf 9887797121270329483268)) (node (lf 119307280507029) (lf 1035941177416278150) (lf 3293443) (lf 119307280507029)) (node (lf 3020234789) (lf 5436416017) (lf 3342667) (lf 3020234789))) (node (node (lf 4764803079) (lf 4362477613) (lf 140202833862863) (lf 4764803079)) (node (lf 26939175854089) (lf 8523341871) (lf 131407076245678) (lf 26939175854089)) (node (lf 6107144219) (lf 7969930299079227113608) (lf 3408153) (lf 6107144219)) (node (lf 11342766215) (lf 186923151409220) (lf 3318163) (lf 11342766215))) (node (node (lf 22541666164743) (lf 4094058533) (lf 141302345441489) (lf 22541666164743)) (node (lf 1677893637) (lf 7121298999747529801888) (lf 1666398938913718322) (lf 1677893637)) (node (lf 6375858209) (lf 15906513101) (lf 3522857) (lf 6375858209)) (node (lf 8560118009301034123428) (lf 123709622509769) (lf 3408241) (lf 8560118009301034123428))) (node (node (lf 84122371432581) (lf 12752044182) (lf 130857454854342) (lf 84122371432581)) (node (lf 5838659591) (lf 43435608825863) (lf 141304358887647) (lf 5838659591)) (node (lf 53328528777233) (lf 14966989007) (lf 3473729) (lf 53328528777233)) (node (lf 12685025453) (lf 6510321755) (lf 3359103) (lf 12685025453)))) (node (node (node (lf 4630814725) (lf 11745419407) (lf 8523620447) (lf 4630814725)) (node (lf 95118293082253) (lf 499757) (lf 15906472108) (lf 95118293082253)) (node (lf 119307280490633) (lf 40136939708425) (lf 3449251) (lf 119307280490633)) (node (lf 95119098552453) (lf 123709085573265) (lf 3391829) (lf 95119098552453))) (node (node (lf 9597689991) (lf 4362477585) (lf 1585320401457348688) (lf 9597689991)) (node (lf 6493974569610265067656) (lf 17114341567) (lf 7449976881) (lf 6493974569610265067656)) (node (lf 119859250946194) (lf 181425459019852) (lf 3522841) (lf 119859250946194)) (node (lf 15503515783) (lf 186923151294484) (lf 3473761) (lf 15503515783))) (node (node (lf 40133852209157) (lf 169328817618964) (lf 9445746397716005191840) (lf 40133852209157)) (node (lf 86321931657363) (lf 9445602263833815416992) (lf 8523833435) (lf 86321931657363)) (node (lf 1318945) (lf 15906480269) (lf 3326251) (lf 1318945)) (node (lf 8560118009301034107016) (lf 123159866687688) (lf 3539313) (lf 8560118009301034107016))) (node (node (lf 110511187370117) (lf 106115288604825) (lf 1908841) (lf 110511187370117)) (node (lf 118207768879239) (lf 56630687948871) (lf 140754603065534) (lf 118207768879239)) (node (lf 53330676293657) (lf 16040714439) (lf 3178821) (lf 53330676293657)) (node (lf 11611185293) (lf 6510321693) (lf 3473791) (lf 11611185293))))) (node (node (node (node (lf 141838207991812) (lf 1433647) (lf 123709890977949) (lf 105563317338136)) (node (lf 110512261243017) (lf 104466222637210) (lf 1621353597059530792) (lf 110512261243017)) (node (lf 10330320810210796666888) (lf 127008023060679) (lf 17249059040) (lf 10330320810210796666888)) (node (lf 106113677893777) (lf 1712209) (lf 3424585) (lf 106113677893777))) (node (node (lf 11074117765) (lf 26941189333009) (lf 6376054863) (lf 11074117765)) (node (lf 112711552966797) (lf 105565801365676) (lf 8523735119) (lf 112711552966797)) (node (lf 7969714099905612644488) (lf 12101532530700077006856) (lf 3178765) (lf 7969714099905612644488)) (node (lf 1368103) (lf 1008921229322191048) (lf 3408215) (lf 1368103))) (node (node (lf 13355835527) (lf 97318390276241) (lf 1585320401323032608) (lf 13355835527)) (node (lf 84672462880915) (lf 1441187619047702576) (lf 1657384043480219696) (lf 84672462880915)) (node (lf 121506572181645) (lf 1679437) (lf 3227941) (lf 121506572181645)) (node (lf 10920688686960707141640) (lf 1540282755446259734) (lf 3309923) (lf 10920688686960707141640))) (node (node (lf 79791760605864921497911300) (lf 12819308695) (lf 1908933) (lf 79791760605864921497911300)) (node (lf 1237015) (lf 13758963909) (lf 208915397312572) (lf 1237015)) (node (lf 2214797329) (lf 6375989319) (lf 3506485) (lf 2214797329)) (node (lf 12483674284) (lf 6376087579) (lf 3187075) (lf 12483674284)))) (node (node (node (lf 9798992004) (lf 4228243495) (lf 1826911) (lf 1572928)) (node (lf 15944059559941) (lf 4094124061) (lf 15638012073) (lf 15944059559941)) (node (lf 1261025489527685128) (lf 127008023044231) (lf 3187075) (lf 1261025489527685128)) (node (lf 123705863905425) (lf 6510223437) (lf 3162443) (lf 123705863905425))) (node (node (lf 1105927) (lf 3288719377) (lf 140202833862875) (lf 1105927)) (node (lf 5301739535) (lf 4362592303) (lf 140203773452463) (lf 5301739535)) (node (lf 7969822190145161560200) (lf 119310502125705) (lf 3490065) (lf 7969822190145161560200)) (node (lf 1324083581899038726) (lf 6107619411) (lf 3539287) (lf 1324083581899038726))) (node (node (lf 1122313) (lf 797232803100295312) (lf 141302345490649) (lf 1122313)) (node (lf 172051) (lf 1441187618913386528) (lf 811091) (lf 172051)) (node (lf 2214813719) (lf 7315496973) (lf 3408169) (lf 2214813719)) (node (lf 92919941079177) (lf 122060287959190) (lf 3457383) (lf 92919941079177))) (node (node (lf 92919001325703) (lf 12752191654) (lf 13208364209916567371814) (lf 92919001325703)) (node (lf 5838675991) (lf 1630279) (lf 1720444884832075838) (lf 5838675991)) (node (lf 6509830161) (lf 7449731087) (lf 3375425) (lf 6509830161)) (node (lf 3020201997) (lf 122060556427418) (lf 3441021) (lf 3020201997)))) (node (node (node (lf 1409392645) (lf 11879702671) (lf 69825498701911) (lf 1884262)) (node (lf 9887797121271134789636) (lf 4362575917) (lf 892973) (lf 9887797121271134789636)) (node (lf 119307280507017) (lf 1035945575462789254) (lf 3326211) (lf 119307280507017)) (node (lf 2751766533) (lf 6510223377) (lf 3359055) (lf 2751766533))) (node (node (lf 2617434119) (lf 35737416572945) (lf 140202699612375) (lf 2617434119)) (node (lf 82208726765350394861289480) (lf 12953575611) (lf 139654017433774) (lf 82208726765350394861289480)) (node (lf 102814874558611) (lf 8560262138234951729288) (lf 3424537) (lf 102814874558611)) (node (lf 15503532199) (lf 186923151409172) (lf 3375457) (lf 15503532199))) (node (node (lf 40133852209159) (lf 4094058517) (lf 141302345441441) (lf 40133852209159)) (node (lf 204821) (lf 9445602264933595545760) (lf 1040507) (lf 204821)) (node (lf 4228079639) (lf 14832738501) (lf 3162411) (lf 4228079639)) (node (lf 8560081976655523119240) (lf 123709622509721) (lf 3457393) (lf 8560081976655523119240))) (node (node (lf 92918464454789) (lf 12953526441) (lf 130857454854310) (lf 92918464454789)) (node (lf 10268893331) (lf 56630687899719) (lf 141304358887615) (lf 10268893331)) (node (lf 53330676293661) (lf 16040730831) (lf 3506497) (lf 53330676293661)) (node (lf 11879686285) (lf 761947) (lf 3383707) (lf 11879686285)))) (node (node (node (lf 9463472261) (lf 16040452263) (lf 69825364451415) (lf 9463472261)) (node (lf 112710479126669) (lf 499741) (lf 1957999) (lf 112710479126669)) (node (lf 119309428007061) (lf 57729796874309) (lf 3514795) (lf 119309428007061)) (node (lf 11611218085) (lf 123709085556937) (lf 3424597) (lf 11611218085))) (node (node (lf 10134560903) (lf 91880723694654925561987088) (lf 12986944728738600452128) (lf 10134560903)) (node (lf 7674566190327676371080) (lf 140200686117039) (lf 7315529777) (lf 7674566190327676371080)) (node (lf 1286173) (lf 1695949) (lf 3440925) (lf 1286173)) (node (lf 1035923583082487942) (lf 1761367) (lf 3490145) (lf 1035923583082487942))) (node (node (lf 22541666230281) (lf 169328146415636) (lf 9445746397716005126304) (lf 22541666230281)) (node (lf 86321931657349) (lf 1613893) (lf 8523833403) (lf 86321931657349)) (node (lf 2214830105) (lf 8707854109071898083468) (lf 3178801) (lf 2214830105)) (node (lf 163831125229612) (lf 119311374549144) (lf 3359091) (lf 163831125229612))) (node (node (lf 110512261111941) (lf 105565532782744) (lf 7047274569) (lf 110512261111941)) (node (lf 14429659287) (lf 56630151012359) (lf 140754602934462) (lf 14429659287)) (node (lf 53330676293649) (lf 13893165199) (lf 3342661) (lf 53330676293649)) (node (lf 15906218149) (lf 6510321741) (lf 3506559) (lf 15906218149))))) (node (node (node (node (lf 1106053) (lf 3288719399) (lf 123709890863261) (lf 1245208)) (node (lf 7379382255801213173892) (lf 1548349) (lf 15638257865) (lf 7379382255801213173892)) (node (lf 10330320810210796666888) (lf 118210990497927) (lf 17249059008) (lf 10330320810210796666888)) (node (lf 123705863938193) (lf 5436465225) (lf 3457353) (lf 123705863938193))) (node (node (lf 13221601413) (lf 3288719401) (lf 8523604055) (lf 13221601413)) (node (lf 918828892453707908) (lf 103916332482716) (lf 8523735087) (lf 918828892453707908)) (node (lf 7969822190145161576596) (lf 114912455614661) (lf 3244301) (lf 7969822190145161576596)) (node (lf 25841275035655) (lf 712787) (lf 3424599) (lf 25841275035655))) (node (node (lf 13355901063) (lf 106114751766673) (lf 123710025212121) (lf 13355901063)) (node (lf 1220629) (lf 1441187619047702560) (lf 1007715) (lf 1220629)) (node (lf 6936696433977169445004) (lf 6241787981) (lf 3227943) (lf 6936696433977169445004)) (node (lf 10920940888539839889416) (lf 12617996332616565440534) (lf 3359079) (lf 10920940888539839889416))) (node (node (lf 84122371432583) (lf 12416508055) (lf 129757942939812) (lf 84122371432583)) (node (lf 1677910035) (lf 112713432342661) (lf 208914457788476) (lf 1677910035)) (node (lf 4362346521) (lf 7449731143) (lf 3522869) (lf 4362346521)) (node (lf 1417261) (lf 104576584825608357357961242) (lf 3375485) (lf 1417261)))) (node (node (node (lf 1089541) (lf 7449468967) (lf 53332690034775) (lf 1638472)) (node (lf 24740957921293) (lf 499771) (lf 128108541313192) (lf 24740957921293)) (node (lf 1261025489527668744) (lf 1035945575865450695) (lf 3227907) (lf 1261025489527668744)) (node (lf 123708011454617) (lf 6510223433) (lf 3244363) (lf 123708011454617))) (node (node (lf 1543577607) (lf 26941055115281) (lf 123710025162959) (lf 1543577607)) (node (lf 113809185431687) (lf 8523358271) (lf 131407143362735) (lf 113809185431687)) (node (lf 1269787) (lf 128106595147913) (lf 3522833) (lf 1269787)) (node (lf 1324114368627269638) (lf 5839151123) (lf 3359067) (lf 1324114368627269638))) (node (node (lf 13745036271623) (lf 483379) (lf 141302345490641) (lf 13745036271623)) (node (lf 1946361877) (lf 141300197744829) (lf 811059) (lf 1946361877)) (node (lf 4228128791) (lf 14027432133) (lf 3424553) (lf 4228128791)) (node (lf 128104447402121) (lf 118761685827734) (lf 3228009) (lf 128104447402121))) (node (node (lf 110511187370119) (lf 12752191638) (lf 13208337187768711561254) (lf 110511187370119)) (node (lf 47830433718279) (lf 47834058006599) (lf 1720444884831944766) (lf 47830433718279)) (node (lf 6510092321) (lf 100949364644900102929432590) (lf 3408193) (lf 6510092321)) (node (lf 7315365933) (lf 1810525) (lf 3506557) (lf 7315365933)))) (node (node (node (lf 2483134469) (lf 16040468655) (lf 6510338135) (lf 2080894)) (node (lf 86321394720901) (lf 4362575901) (lf 7315497005) (lf 86321394720901)) (node (lf 88520954912905) (lf 1035945575865442438) (lf 3350935) (lf 88520954912905)) (node (lf 3020201989) (lf 123709085573321) (lf 3457359) (lf 3020201989))) (node (node (lf 4764917767) (lf 4362477609) (lf 140202699579599) (lf 4764917767)) (node (lf 82209907429036952849072136) (lf 140200686117051) (lf 7449976937) (lf 82209907429036952849072136)) (node (lf 120407060603027) (lf 8560262142083443769480) (lf 3473689) (lf 120407060603027)) (node (lf 127004935774343) (lf 186922480205844) (lf 3408225) (lf 127004935774343))) (node (node (lf 40134925950983) (lf 4093943829) (lf 9445746397716005191888) (lf 40134925950983)) (node (lf 237589) (lf 9445602264933595480224) (lf 1007707) (lf 237589)) (node (lf 6375563287) (lf 13758931085) (lf 3244331) (lf 6375563287)) (node (lf 8560118005452542083208) (lf 119311441666201) (lf 3482023) (lf 8560118005452542083208))) (node (node (lf 110510650499205) (lf 12953526425) (lf 127558852591782) (lf 110510650499205)) (node (lf 118207768879251) (lf 47833655336967) (lf 140203773386943) (lf 118207768879251)) (node (lf 35736342700049) (lf 14027448463) (lf 3522881) (lf 35736342700049)) (node (lf 15906250925) (lf 6510321741) (lf 3408255) (lf 15906250925)))) (node (node (node (lf 10000343173) (lf 16040583343) (lf 6376087639) (lf 10000343173)) (node (lf 112711552868493) (lf 4094009373) (lf 8523735143) (lf 112711552868493)) (node (lf 119309428072601) (lf 12101532530700077023300) (lf 3547567) (lf 119309428072601)) (node (lf 11342749829) (lf 114912724066449) (lf 3490133) (lf 11342749829))) (node (node (lf 11208302727) (lf 106114751783081) (lf 1585320401457348640) (lf 11208302727)) (node (lf 7674638256168252850316) (lf 17114325179) (lf 1657385143260479568) (lf 7674638256168252850316)) (node (lf 33537050976269) (lf 1794253) (lf 3490077) (lf 33537050976269)) (node (lf 1384489) (lf 1540282755446358086) (lf 3514795) (lf 1384489))) (node (node (lf 40133852274697) (lf 1387141673934684180) (lf 9445746397715736690848) (lf 40133852274697)) (node (lf 85772108734610) (lf 5167980613) (lf 7315628093) (lf 85772108734610)) (node (lf 2214830097) (lf 1695823) (lf 3375413) (lf 2214830097)) (node (lf 1433773) (lf 1794139) (lf 3391859) (lf 1433773))) (node (node (lf 92919001391241) (lf 94905178124558541550665754) (lf 7047274537) (lf 92919001391241)) (node (lf 14429642899) (lf 12027736546106405347334) (lf 1153061708313116862) (lf 14429642899)) (node (lf 88521223381137) (lf 14966972559) (lf 3227975) (lf 88521223381137)) (node (lf 15906349229) (lf 6510321693) (lf 3539327) (lf 15906349229))))) (node (node (node (node (lf 1204357) (lf 4228259887) (lf 123160135155916) (lf 1277980)) (node (lf 7379454313395251101828) (lf 4362575931) (lf 15638257833) (lf 7379454313395251101828)) (node (lf 1261025489527685140) (lf 127007083520135) (lf 17248813248) (lf 1261025489527685140)) (node (lf 123708011454621) (lf 6510223439) (lf 3490121) (lf 123708011454621))) (node (node (lf 13221666949) (lf 35737416622097) (lf 8523604047) (lf 13221666949)) (node (lf 1171471) (lf 1564735) (lf 7449731119) (lf 1171471)) (node (lf 7969822186296669536392) (lf 110514274869385) (lf 3326221) (lf 7969822186296669536392)) (node (lf 56628003282983) (lf 745555) (lf 3473751) (lf 56628003282983))) (node (node (lf 13356032135) (lf 106114751733905) (lf 141302345490653) (lf 13356032135)) (node (lf 1677893651) (lf 11806208975238779502624) (lf 1007699) (lf 1677893651)) (node (lf 8117288054694580748428) (lf 6241755205) (lf 3309863) (lf 8117288054694580748428)) (node (lf 10920940892388331929608) (lf 122060287959238) (lf 3408231) (lf 10920940892388331929608))) (node (node (lf 92918464454791) (lf 12819161239) (lf 1892455) (lf 92918464454791)) (node (lf 47830433718291) (lf 13490495621) (lf 2089087) (lf 47830433718291)) (node (lf 6509830169) (lf 5302181903) (lf 3359035) (lf 6509830169)) (node (lf 3288703013) (lf 14832853147) (lf 3391869) (lf 3288703013)))) (node (node (node (lf 2483101701) (lf 7449600047) (lf 6510338139) (lf 1753174)) (node (lf 42333143965709) (lf 4362575917) (lf 1941613) (lf 42333143965709)) (node (lf 101715094462613) (lf 963883583378350214) (lf 3252619) (lf 101715094462613)) (node (lf 1351717) (lf 53331750363153) (lf 3293515) (lf 1351717))) (node (node (lf 2617319431) (lf 3288703017) (lf 140202833862871) (lf 2617319431)) (node (lf 113261375774854) (lf 8523341883) (lf 139654017630414) (lf 113261375774854)) (node (lf 3959660571) (lf 8560262142083443769540) (lf 3375385) (lf 3959660571)) (node (lf 11745435815) (lf 6241689621) (lf 3440987) (lf 11745435815))) (node (node (lf 22541129293831) (lf 417811) (lf 141302345474265) (lf 22541129293831)) (node (lf 1677893637) (lf 141300197744817) (lf 679987) (lf 1677893637)) (node (lf 6375612439) (lf 14832771277) (lf 3457321) (lf 6375612439)) (node (lf 6789194545579406164104) (lf 122060220711062) (lf 3375473) (lf 6789194545579406164104))) (node (node (lf 110512261111943) (lf 12349390998) (lf 13208364209916567142438) (lf 110512261111943)) (node (lf 5838659603) (lf 56630151028807) (lf 1720444884026638398) (lf 5838659603)) (node (lf 53328528777241) (lf 14027448519) (lf 3440961) (lf 53328528777241)) (node (lf 11879686309) (lf 6510321755) (lf 3539325) (lf 11879686309)))) (node (node (node (lf 2483200005) (lf 12819226791) (lf 6510338127) (lf 2483200005)) (node (lf 95117487743109) (lf 4094009373) (lf 15906480301) (lf 95117487743109)) (node (lf 101715631349909) (lf 1646665) (lf 3416479) (lf 101715631349909)) (node (lf 1315075283132653572) (lf 114912858284177) (lf 3375445) (lf 1315075283132653572))) (node (node (lf 4765048839) (lf 3288670225) (lf 1843297) (lf 4765048839)) (node (lf 82209907429036952849055752) (lf 12953575599) (lf 7449976913) (lf 82209907429036952849055752)) (node (lf 120409073885339) (lf 8560262142083443753096) (lf 3490073) (lf 120409073885339)) (node (lf 15503581351) (lf 1531274456344330260) (lf 3440993) (lf 15503581351))) (node (node (lf 22541666164741) (lf 169328817618980) (lf 8302034753247350751392) (lf 22541666164741)) (node (lf 172037) (lf 9445602264933327044768) (lf 1007675) (lf 172037)) (node (lf 6375858199) (lf 14832738445) (lf 3309867) (lf 6375858199)) (node (lf 8560118009301034123400) (lf 123709622395033) (lf 3506545) (lf 8560118009301034123400))) (node (node (lf 92919001325701) (lf 12416524441) (lf 130857387475110) (lf 92919001325701)) (node (lf 10268893319) (lf 56629748359175) (lf 140754603065566) (lf 10268893319)) (node (lf 53328528744465) (lf 14966972615) (lf 3547567) (lf 53328528744465)) (node (lf 12684992677) (lf 794717) (lf 3441023) (lf 12684992677)))) (node (node (node (lf 13221568645) (lf 16040452239) (lf 8523604059) (lf 13221568645)) (node (lf 95118293049477) (lf 106115557187741) (lf 7449927759) (lf 95118293049477)) (node (lf 119309428007049) (lf 12101532526851584983048) (lf 3383707) (lf 119309428007049)) (node (lf 11611185285) (lf 123709085556881) (lf 3539285) (lf 11611185285))) (node (node (lf 13355786375) (lf 106114751783057) (lf 12986944728738600452128) (lf 13355786375)) (node (lf 7674638256168252850312) (lf 17114325167) (lf 1657385143260479536) (lf 7674638256168252850312)) (node (lf 85837127663781805736280084) (lf 1794255) (lf 3522845) (lf 85837127663781805736280084)) (node (lf 26940786663461) (lf 1540282755446358038) (lf 3539297) (lf 26940786663461))) (node (node (lf 40134926016521) (lf 169328817504276) (lf 9445746396616225063072) (lf 40134926016521)) (node (lf 85771907383428) (lf 4899512325) (lf 208915397443676) (lf 85771907383428)) (node (lf 4362346525) (lf 5436465223) (lf 3391797) (lf 4362346525)) (node (lf 1532077) (lf 6376104027) (lf 3252619) (lf 1532077))) (node (node (lf 110511187435657) (lf 12819341499) (lf 57731273269289) (lf 110511187435657)) (node (lf 14429642887) (lf 118211393167559) (lf 140203706269886) (lf 14429642887)) (node (lf 106113677893785) (lf 16040714383) (lf 3375433) (lf 106113677893785)) (node (lf 15906218125) (lf 761933) (lf 1179664) (lf 15906218125))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16da30bc2f30779 0x13b230cc5330bc2 0xe941df461b89a6 0x7dc0fc81448c3b) (w 0x137c26383b083f3 0xad415d81e28c3f 0xaee26384ec856b 0x962310c50108bd)) (q (w 0x17cc2d0462381a6 0x189e2f485e68c4b 0x127427546298b6a 0x52414081388c57) (w 0x1894297462d828e 0xefa318c3bf0c5f 0xe941d94633899e 0x18de2f985f08c6b))) (q (q (w 0x18e627184ed0bca 0xf2231dc4d3084a 0x96231ec42d05fe 0xf5c306463f819a) (w 0x190e30286418c22 0x19162d085f30b2d 0x1822323c5e90ad9 0x16ca13cc60b04f2)) (q (w 0x192e2f886498be6 0x176c268464d8882 0x140422c45db8a3e 0x19462f085608c9f) (w 0x194e2e585d50b4d 0x16d432ac5e90b31 0x180413986028caf 0x19242d0460184f2)))) (q (q (q (w 0x147e28f855c8c07 0x16ea324c1b308e9 0x19662b985bb8b7a 0x1976163865b8882) (w 0x10fa32fc6470abd 0xf32330c5fb0b76 0x17842cd46638606 0xef426384e88ccb)) (q (w 0x19a62f9856a8ccf 0x173a335c24103c5 0x146c29e45cf8be6 0x19b62f485d08a7b) (w 0xce42ab85b10b1d 0x6c4137466f83b6 0xd9c1b586668ce3 0xdae153826c86cf))) (q (q (w 0x15660ed85150ab1 0x158a333c5e90abd 0x19d62ce86738b7a 0x78a33bc6570885) (w 0x19a42f842bd857a 0xee233cc2c90cd3 0x16f42ce467b8cee 0x17162f985c48cfb)) (q (w 0x76a33fc4cf0769 0x173c2f845578aae 0x1a060d9826e8b9f 0x17aa341c13507d5) (w 0x1a1627186518ca2 0x1fc091468784be 0x1a2e04a80b88d13 0x179a346c3ed09c5))))) (q (q (q (q (w 0x17a42a5468f8c8e 0x36c09546918abe 0x15342f0856e8d27 0x1a5e11a82ca8d2b) (w 0x169234cc16d0879 0x1a6e2fb85a58bc2 0x17842c1469d877a 0x110419085b70d3f)) (q (w 0x14642c183208d43 0x15542ef850c8b07 0x17842a646a38006 0x1a9631484e28a9b) (w 0x104c1de46a78886 0x16642f485808d53 0x1ab632584ec8d57 0x1792289c5150a25))) (q (q (w 0x16f42d445158c4a 0x142c2bc82e08b53 0x1abe19c858b0af3 0xeca358c4cb0769) (w 0x138a359c3f901aa 0x18a422146b589a6 0x1ae632b843c8d6f 0x166c28c85eb09bd)) (q (w 0x197c16246bb8766 0xe3422146bd84b2 0x1b0606986348d7f 0x10f2361c6a50879) (w 0x1a3c27046c58c06 0x1382363c2910596 0x16f42c346c98926 0x14e628e85388b0f)))) (q (q (q (w 0x19942f546cb821a 0x138c26383b28d9b 0x146c2f5859d0d9f 0x146e2b085630a32) (w 0x1436287850d0005 0x133c28c859b0765 0x146c27182590bd6 0x123c0c784648a1f)) (q (w 0x34c148850e8a33 0xd261a484de8ac3 0xc822a8c51d0aa1 0x15922cec38d0902) (w 0x1a8c0ed451d8a3a 0x1a8e28d82588acb 0xa4406986d18992 0x15540ed45618ac2))) (q (q (w 0x16362c683388aab 0x138a369c68f09c9 0x179c1d886d5898e 0x174a36bc5170b32) (w 0x1b662dc85d38baa 0x96a36dc4430986 0x145c2af85990cfe 0x1b7e069825a8dbb)) (q (w 0x5222c2c5d50b09 0x132427646e1812a 0x1b9632a85308dc7 0x142e28585090005) (w 0x14d42a7c5d50a9d 0xc2bc85088dcf 0xecc37281068a13 0x14ce2f085328af3)))))) (q (q (q (q (q (w 0x1aa2372c1070ade 0x1662354c4130d8a 0x179c26f46478c8e 0x26405e46c58a2e) (w 0x1bae20a84408dd3 0x1bb612c84c909c5 0x145e28b855f0bce 0x157e29b867304b1)) (q (w 0x1bb2339c6cb0b7d 0xe8a365c5ed0ac6 0x5f405c80bf0136 0x1bbe32c84428747) (w 0x482378c0710175 0x17cc2a446f381c6 0xfe433b86b28deb 0x3543514677874a))) (q (q (w 0x58436146a38536 0xa6427046f78536 0x16941de46f98926 0x1bc604a86f08df7) (w 0xb1a37ec2810545 0x173c25f46ff8472 0x1294112870189d2 0x1c1637282ca8e07)) (q (w 0x13b2351c4010d45 0x138a383c425055a 0x100431a87098d9a 0x71a385c29b01aa) (w 0xc82386c48100c2 0x1c241d9470f8722 0x1c4626984010e13 0xeca389c49d09d1)))) (q (q (q (w 0x4c433747158802 0x173c2604131825e 0x17da38cc4e90e2f 0x3f4005471b8bc2) (w 0x1c7e07181048e3b 0x1c8615c842f09f5 0x140427184d30c29 0x1c9621286148e47)) (q (w 0xeca2d0c6f50b41 0x78a37ac61d0c8a 0xf02393c29f0542 0x9ba394c46f0ca6) (w 0x12ca023c045008e 0x85c0dd472b86f2 0xf34137826d008e 0x19141e0421781f6))) (q (q (w 0x19161d282f30c6a 0xb5c16c82b70e4d 0x1cbe26284688e5b 0x17c2398c40109c5) (w 0x1c6c2e4451f8a3e 0x1c6626987188be3 0x11622e5c5d50b95 0x1a4a38dc4290806)) (q (w 0xbac23b473380f2 0x4a400e81248e6b 0x1cde0db826a803b 0x9aa39cc2b303c5) (w 0x1404390473b8572 0x1cf601f84748e43 0x13e239fc4010c0d 0x1d0615a82d7042a))))) (q (q (q (q (w 0x4c2289c5130005 0x57409f8141011a 0x4c63888614811b 0x4fa3a1c1b904dd) (w 0x168c29d83bd02aa 0x16642cd85e90bc2 0x1666156863a8a77 0x13ba15ec2bf0579)) (q (w 0xc1c19a459b8cd2 0x1d1e21783ca8e8b 0x179e2f3866d097d 0xb1a336c49b09fd) (w 0x10042cc46478c8e 0x15dc2ba4295852a 0xefa3a4c2c70aeb 0x134c21287070d36))) (q (q (w 0x17c62f884ee8d37 0x1c522e4c5e10b91 0x78415245e181aa 0xe9437a42a583ba) (w 0x17dc21286fa8deb 0x1d2e26984ea8df7 0x1aba383c4d30e0d 0xab433c474d8922)) (q (w 0x109430d46798e0e 0x18f61e8863c8e9f 0xd9a378c17d0de1 0xff437b43678842) (w 0xe288800287fb 0x9f20edc55303b5 0x162c19c427d8ace 0x154e2c783388a23)))) (q (q (q (w 0xdb219cc5910671 0x16541b645678b26 0x162e2d683e486db 0x11821f2c5af07c9) (w 0x170c230458f8b82 0x13462ee84d088c3 0x159a13ec5f304f9 0x17cc2c545678be6)) (q (w 0x13462f484d08b17 0xdb2294c5d50a51 0x16f4295436d8baa 0x14de2de85368a57) (w 0x14b229fc5770a7d 0x178c0ed452d8aee 0x14462f1851083b7 0x15122a1c5df0a85))) (q (q (w 0x177c2be45458bbe 0x15f62ef85cc8aef 0xa2c7c5df0b1d 0x16c42a940038b62) (w 0x149e2b485268aa7 0x15a6127824d0ac9 0x164612f82590326 0x164e07b80f30015)) (q (w 0x19122cac5170ad9 0x35414d85e10a76 0x14ee20082f3074a 0x14322d6c2bd04d9) (w 0xefc1e183ad05ea 0x108c20e85528b5f 0x8fc12287388b63 0x1afa2dec2d905a6))))))) (q (q (q (q (q (q (w 0x19fc12c45c182f2 0x143a2e1c6670caa 0x6a42b2450f8da2 0x8fc0f145cd834e) (w 0xe2c19c45d5848a 0x103c21e45dd870e 0x178e29c85d88bbf 0x177a2f4c5d50bfd)) (q (w 0x39408343ef87de 0xaec1d940c98192 0x16d42d986550c6e 0x10cc1a045df887a) (w 0x25403a80c08be7 0x1b4604c80b88cff 0x13b237bc38b0885 0x3a40854739855e))) (q (q (w 0x138a3a8c0510217 0x3fc38e475389ae 0x81c10484ea8e3b 0xa2614487528413) (w 0x4323aac03508d9 0x1d523abc05701a2 0xc0c23840338066 0x1d66030810c8eab)) (q (w 0xb22373c6e70391 0x1354271475b8556 0xb2434a81c68ebb 0x1d7e2ba82c48d2b) (w 0x1d86299856f0589 0x13b22cdc59b0591 0x1d5c28647638c6e 0x1b0a3a8c7510192)))) (q (q (q (w 0x196421e475789a6 0x1d961fb843c8cb3 0x10fa17fc2ff0681 0xb2a3b3c4c30db2) (w 0x1b4e14984930da6 0xcbe19a801f065d 0x1da621e86570765 0xf223b5c21d0961)) (q (w 0x13a23b6c30501fe 0x13a2325c43d0c96 0xbac19a476f89a6 0x89e113875a866b) (w 0xd861b0835f08d1 0x13823adc4170881 0xe3421c47718522 0x1dd61ca845c8ee7))) (q (q (w 0x1c0624e84d30e01 0x841ab81430149 0x8605d80bf03e6 0xc42052c0fb0249) (w 0xf2c1e6842d007e 0x7ce01e873c8287 0xefa1abc4c7077d 0x11ba39ec43d0c06)) (q (w 0x3ec1e542f985f2 0x106426983fc8eef 0xa6c26386c287fb 0x10f42da86550bc2) (w 0xfe42ef477987ee 0x149c2ee477b81aa 0x1df607d83cc8a4f 0x1c9a3bfc3930985))))) (q (q (q (q (w 0x1b6a3a0c2a10e82 0x11a236dc2390726 0x13ba3c0c49f05de 0x1b642214783893a) (w 0xec09546d98982 0x131c39e403b824a 0x1adc27247858d86 0x5ce0b986768d6f)) (q (w 0xf0a33bc16d0dd5 0x1ab421e46eb85e6 0x1e1e06983b28d5b 0x128c17683670acd) (w 0x11a21b3c6370c4a 0x173c25e46538ca6 0x1e2624e87130b9f 0x18e22bfc57f0641))) (q (q (w 0x18e626984010536 0x124435f862909c9 0xf841d943fb87f6 0x1dc34943e187be) (w 0x1a4e06681068c53 0x1cf233ac67504b1 0x11c23c5c41502c2 0x18b2180c4a90602)) (q (w 0xe5422b40a18142 0x10c427e478d885a 0x28c24b820089fb 0x1e462a181968f1f) (w 0xf323c9c39908b9 0x116a1bbc3cb06ee 0x1dac27d445b830e 0xe6c22b476b89ee)))) (q (q (q (w 0x1e5e0b282c48f2b 0x9623ccc1ff0931 0xa4c364479b8cce 0x8e41c884c08527) (w 0x1e7634f856e8d93 0x13ba3cfc2350981 0x105421e464d8c9a 0x1e861538270887b)) (q (w 0x1e8e13881a3038d 0x6743d2c1b303a9 0x1ea603681288f4f 0x8d416147ab81ee) (w 0x1ebe15c82688f5b 0x9e00f8027024d 0x198a3d8c03f0ef9 0x20c09447b387aa))) (q (q (w 0x1d1a3dbc3d70f6b 0x4d406147b987a6 0x85610a84b2826b 0x1ae2335c23d0cd5) (w 0x1ae61fc86b302c2 0x11a4236820d0355 0xfdc269864a8f77 0x1e0623d87808f7b)) (q (w 0x1efe06580d70a25 0x1a4a3e0c3f70dad 0x15a412c469382b6 0xe3c0b584408ad3) (w 0x49403f83d88883 0x121c32447c38242 0x87c1bf84b08f8b 0x14043a082d2843f)))))) (q (q (q (q (q (w 0x1d0613a837f8572 0xa8e0ee81e10545 0x41a1a5c34b0125 0x106432547618ec2) (w 0x19c2325c4d3093a 0x6dc23947c781fe 0xfe40b085de8f93 0x1f2e3d881288bbf)) (q (w 0x1c4a2f8c5f108d5 0xfdc31a47cd8816 0x11cc1bc830e8f9f 0x3dc035812086f3) (w 0xde61bc86488fa3 0x1bda21ec1670879 0x20c09143f587ea 0x1bde1b8845e8c93))) (q (q (w 0x198a3e9c2b704d1 0x9d4092466381ea 0x1f5e21b85028fab 0x198a1acc3590f31) (w 0xf443c6466387aa 0x1e6613b87d08f1b 0x1d02113c169044d 0x8c4369474182fe)) (q (w 0xd9e21083668da7 0x37606e800701c1 0x17fa070c38506cd 0x2a1b3c6090102) (w 0x1872037c60900de 0x1f6608387d18c5e 0x133c27186cd0e29 0xbcc23446cd8992)))) (q (q (q (w 0x1ac0d881d48e2b 0x1f7617983c08fb7 0x19541ff83490761 0xd6401447df8c4e) (w 0x1bde37b84588fc3 0xfdc21c86030c39 0x81410684c08c07 0x9cc0d9873a841b)) (q (w 0x1c5e38b84ee8fc7 0x1f96075841d077d 0x1e5a311c24d0c45 0x36c0054797855a) (w 0x12143aa47e781b2 0xab420c861a8eab 0x1fae17b846c8fd3 0x11ca3f6c0f1077d))) (q (q (w 0x17f23f7c1b3090e 0x5b415687e90ebe 0x18c28585208ebf 0x5f403e812880c7) (w 0x15542a281aa8a43 0x181429085fe8fd3 0xe3426045218c0e 0x2c03581288fe3)) (q (w 0xce23f9c6290b26 0x3f41e547f58a26 0x1c2c26486a28fef 0x7fc0fe81488ff3) (w 0x175404b80b883fb 0x67c23241ff80e2 0x59407587d88ff7 0x1ff6074850c8fb3))))) (q (q (q (q (w 0x1bb2344c3d50d11 0x189c333840101aa 0x1ffe15e84fe8ddb 0x1a62400c2dd0fe9) (w 0x68c39a469987ee 0x109407583be8e6b 0x201601f830e9007 0xbf62c6857705f9)) (q (w 0x18aa2bbc0fb04dd 0x34c084480789a6 0x202e249866e9013 0x482406c2f30639) (w 0x9d4052480f81b6 0xa1c1478558814b 0x197e32f82c29023 0x204e126824f0b99))) (q (q (w 0xb22124c1bd0491 0x1284337481582f2 0x2066118866e902f 0x151a3afc2910ebd) (w 0x34c2e145478006 0x196632c82ca9037 0x1c5234ec69d0e25 0x1a742fb84cb0b92)) (q (w 0x1a76179849d0e26 0x1632021c0430621 0xe8422b47518ea2 0x39c0768512903b) (w 0x135c14684e081cf 0x155240fc66f09c3 0x134c3894821894a 0x18ae397862a9047)))) (q (q (q (w 0x1192397c3a50fbd 0x11aa193c32d064e 0x1274389832d898a 0x1ed61ea87b48fbf) (w 0x1432412c2390591 0x3b4084482781ae 0xd943b7405180a2 0x6b2076c421077a)) (q (w 0x6b60e281c9040a 0x14220e2c05b0391 0x1aba414c0110632 0x4241b180110632) (w 0xd1c30e83e10782 0x3ac1d283b3076a 0xd8e11c84c28633 0x1fd21f0c2b909f5))) (q (q (w 0x1eba3fac2df05da 0xae4136482b84ea 0x6e423a482d84ea 0xacc15b81e2905f) (w 0x1552419c26d1063 0xa3c12f42238446 0x136c39c48358322 0x8bc112855489b7)) (q (w 0xffc1f9858c8e73 0x88e1168222906f 0x8b615482ab0aa9 0xecc1da83470a11) (w 0x20ee15c82709073 0x1fd616e82f50fe9 0x11aa41ec0f10781 0x1334127824d0b9a)))))))) (q (q (q (q (q (q (q (w 0x64414b825e907f 0x1efc2118338852f 0xbd402a831e9083 0x211621188369087) (w 0xad241ec2f51079 0x211e16982d90482 0xb5a424c2b905a1 0x19aa15ac2b50cd6)) (q (w 0xb6616c82d30566 0x1392019c0330f75 0x132412b47bb8522 0x19261eb86489097) (w 0x2136143828f0aad 0xad2425c84b09c5 0x1404423829f0542 0xaa4337429f84e6))) (q (q (w 0x1a4e0758692856b 0xa7a423c2ab0cdd 0x364092429f830e 0x6600c8838909f) (w 0x97a41cc49b0d91 0x128426040198032 0x1eae1eb87aa90a3 0x13aa400c2df1001)) (q (w 0x1cac3f74853894a 0x143441b48558f8a 0xec406580d710af 0x6043244859876a) (w 0x151e00885468c93 0xb64396823d0e4d 0x11ca42dc17f047b 0x1192395c4750e56)))) (q (q (q (w 0x38c34d47e18fc2 0x217e1c6867690bb 0x10f237dc6fb0e0d 0xecc21ec6550b6a) (w 0xd02431c3f710c3 0x1cf2432c399073e 0x1cf2433c41502da 0xbb42bf486982ce)) (q (w 0x60c168457f81c2 0x21b62ba85d890d7 0xd02405c4911015 0xb22201c403080a) (w 0x1054434486d90da 0x21be04f802890d3 0xd0211ec1870479 0x1bd2438c42b0862))) (q (q (w 0xa543034873818a 0x4a243ac7b70302 0x60431488778b26 0x183421b86410106) (w 0x19f42f687ba8c83 0xc6243cc5e10802 0x158c31285370cfa 0x41a18cc2590aba)) (q (w 0x15762f7853902ca 0x15743b884c90631 0xc5218cc0d30522 0xc56199833706de) (w 0x1412073c0e70671 0x1ca2199c2c109ce 0xe1425b8859005e 0x138c1d7831d063e))))) (q (q (q (q (w 0x195417982910ee2 0x169c2c285a30c4e 0x522017c3a50fba 0x1ffc0e7809f03e2) (w 0x1c54236849b0346 0xad218ec2f3098a 0xb1c15ac49f0942 0x17fc0b482390d92)) (q (w 0xc7e16d8029012a 0x138c01783f3076a 0x112c18e872f0df2 0x60406d87f3089e) (w 0x172c2e985e10c0e 0x169c2ba86550c4e 0x1dc0ce85ab0b46 0x38c2c980f30fba))) (q (q (w 0xc763098291074a 0x73609081cd04dd 0x11b606c86710015 0x11b225bc15f0a75) (w 0x114c0e6846d81b6 0x60442787f2839b 0xc7425b8607039a 0x73630684870c26)) (q (w 0x164c18e80770f4d 0x48218ec1cd0c1a 0x1d242c4445388da 0xe441368321054e) (w 0x1f42ff81690472 0x604229846d8096 0xa4417984b70c0e 0xbac23644e78c1a)))) (q (q (q (w 0x139c30987c50f4a 0x73418e85ad0336 0xb1a0e6c2910c1a 0x65c1108543045a) (w 0x5040c7801503b2 0x124c2ba853f04ba 0x57c2cf86cd0a36 0x3542f0840110f2)) (q (w 0x20c24586410c0e 0x6f41d281cd062e 0x12a418741cd8522 0x108c1548846863b) (w 0x139e0b287d90ec2 0x34c14883190926 0x38c2b083f307fe 0x79407584e68633))) (q (q (w 0xffc1f983190b5a 0x73430280d30ac2 0x73614883330c2a 0x96218cc39b0681) (w 0x18942d883338c66 0x14bc11885570cce 0x1c1415482ab0a62 0x3ac0b28761020e)) (q (w 0x34c273c56107fe 0xa440e682770c0a 0xb9c3d28314839b 0x9dc2c980f7033a) (w 0x181a29dc0830916 0x157606280d50c92 0xfdc1d280e310cd 0x73416085068b13)))))) (q (q (q (q (q (w 0x1ad428a861c839b 0x5ec36d45078826 0x16c6023800a8a2b 0x1fba324c4cd04b1) (w 0x1c4c3b786130936 0x109430e85a90bf6 0x215236dc4d301c6 0x1a7430981b30fa6)) (q (w 0x1b6c3db860d084a 0x14040c6861509a6 0x6f413c86110c16 0x121c3d246db839a) (w 0x1d26251866e8e5f 0x1d3c27484db0562 0xfcc31385fb0df2 0x1bd42d185a907fe))) (q (q (w 0x134c06984250c3a 0x1e961bd833089d3 0x1e9e1ff83f30cdd 0x13a630a80eb09d1) (w 0x73430586050a02 0x19fa36dc6db0c22 0xe342ff860d048e 0x181c0ac816b0706)) (q (w 0x10543c5873d0c06 0x38c1fb83a50b26 0x180c43486048c07 0x182c07183f7074a) (w 0x1f5a301c6db039a 0x182c36d8605105a 0x21820e6c603039a 0xfdc1d281cd01a6)))) (q (q (q (w 0x9cc3d741cd8db6 0x185c26286528c07 0x110a329c69d05e6 0x5de0bb86db8726) (w 0xef417687f510b1 0x17dc1f986550b4a 0x166407780f10bea 0x166634d8707084a)) (q (w 0x9dc42e88750c1a 0x1a6e3088291074a 0x174c1da8293063d 0xfcc2ba86550c4e) (w 0x16ac2d185a707fe 0xe9401787dd0c8a 0xbe38586070522 0x10ac222809f0c59))) (q (q (w 0x27e27c84f7057a 0x131404f849b0e29 0x36c31485cb005e 0x1f7430385a70302) (w 0x6743978613096e 0x3cc0718277074a 0x1832017c59300ee 0xeec01786430a76)) (q (w 0x1a6c30a8611039a 0x114a017c60b0c0a 0x184c25b86070302 0x27e0cd82770e5e) (w 0x11b417986810c25 0x9dc2d68291013e 0x1844305869b0c2a 0x9743c8822c813f))))) (q (q (q (q (w 0x22c11c86cd058e 0x15d428e853f0282 0x178420085ff0b3e 0x157430381590316) (w 0x27c30686410f6e 0x9dc01785ad03ca 0x184414881bd074a 0x182c302869b0c2a)) (q (w 0x22e3af8614805f 0xb7c04fc50d0459 0x1f0432e80ef01e2 0x110c2da841510ce) (w 0x14840f2817b0472 0x18141d282770b5a 0x10dc18b83d907ee 0xe340b9838d0776))) (q (q (w 0x22e14885890116 0x1efc248857b05c1 0x1f041d987bb01ae 0x16d407886550c4e) (w 0xe9420a869910ce 0x22c0b9c3f70522 0x139a017c60b005e 0x182c01780d30522)) (q (w 0x22e42d8606805f 0x13e43f184310961 0x1c4430a82b907c2 0x181c152828501aa) (w 0x8f60c6823d05b2 0xa4e1d986570871 0x18041d2823d0c21 0x8f630282c1037a)))) (q (q (q (w 0xe9420a86b90115 0x181416081bd0c02 0x22e01781cd047a 0x181c200815b0af1) (w 0x3ac06983a5053e 0xbe045802f09d2 0x34c01788630c21 0x9a2017c3a50116)) (q (w 0x6cc3f78855043a 0x73635c86068117 0xb2a10ec17b1049 0xab43c1423d8462) (w 0x195400c85c2853f 0x127432940198cce 0xb1e02f859c854b 0x164216cc6e70211))) (q (q (w 0x7dc0d04297852e 0xb8603c880e83ef 0x75a18fc06d0015 0x18dc3ef44538cd6) (w 0x23c046446d8b8a 0x1e418f408d8282 0xc7e09b83ea811f 0x7221f5c6e304b5)) (q (w 0x1542ce44b78b42 0x13a6114884c89cf 0x205a27cc4ab0f91 0x26c1ad4521893e) (w 0x157632d82ca8a77 0x97a2bcc0db0dc1 0xfa409c457b8cbe 0x199c371825887d3))))))) (q (q (q (q (q (q (w 0xb0c2b5856d0c6e 0x1940054589855a 0x168621983ce8b3b 0x1f92300c2770fb5) (w 0x100436646298756 0x190e23d869c8c83 0x15fa152c47b0549 0xc4414457f870a)) (q (w 0x7fe0c481fe8063 0x1da2329c29b0dd9 0x12c19a4657874a 0x196e0b28604866b) (w 0x19761cd83950681 0x96a1f5c66707d5 0x18dc1f5465f8326 0x8721f5c54b0a92))) (q (q (w 0x5ee0bd83930dde 0x17fa10ec0710245 0x8a42ac417b82f6 0xd3417442298462) (w 0x9dc2d64325864a 0x156615e826a869b 0x1864083466b8366 0x19ce03086728c33)) (q (w 0xb2234cc5d50179 0x78a274c2c509d2 0xe6c19b42118422 0xde60d983788d37) (w 0xf9234ec24f04b1 0xf9620d83ab09b2 0x96220dc2bd04e1 0x79c16544d9849a)))) (q (q (q (w 0x9a2366c28f04be 0x1a0c1a046e18372 0x130424a88208dc7 0x163439c83890986) (w 0x143407885ae892b 0xe3411a855c8dcf 0x9dc07986808abb 0x724348825e8ddb)) (q (w 0x157e2af81068d23 0x14bc33386250665 0x1832199c1070a62 0xcca02ec5ff00ba) (w 0x63431046ef81d6 0x190c26382a48c43 0x16bc07786e6854b 0xefc01a82fc8b5f))) (q (q (w 0xacc13542fd877a 0x1094152426b88a6 0x114e0c2881c877f 0xa0a0e2c2370389) (w 0x3ec3d942838566 0x190e07d87b88567 0xa442f785750f2d 0x55c08346e78ee2)) (q (w 0x34c083478b82a2 0x1ebe20b843e8f23 0x19d606a86750bc1 0x623d9c0af0171) (w 0xf8200cc4cf049e 0x16c08447b78856 0x1efe240860c8f73 0x1dd61e8842d0ee9))))) (q (q (q (q (w 0x20323c9c42d0f25 0x3f406147c988f6 0x1f4e28f84ea8187 0x9ba3b1c7630ad5) (w 0xa4416141b7836e 0x180403b800a8587 0x1bb413b81b303aa 0x1bb61e9877683ab)) (q (w 0x1e523ebc2910f59 0x32c4134795880a 0xdbe1b783108fb3 0x187a3edc86d0fe1) (w 0xb2a30fc2dd0922 0x138a3efc23902ea 0xffc30f47e387e6 0x1f9640584de8c3f))) (q (q (w 0x11d4238821b0965 0x1fc6030880888e3 0x19e2327c18d0c9d 0x131c1e0467982d2) (w 0x158442283328783 0x120c2be829101a6 0x3ac2338317005e 0xcce0de860b02ca)) (q (w 0x74c11080d30e09 0xde40d98291007e 0x183c305816501d6 0x40413d860f0666) (w 0x74c243827a83a7 0x1aac3e441d38202 0x1bba110c3a50762 0x1a3c34b433381a6)))) (q (q (q (w 0x133c384448389ca 0x146e28d825d0992 0x15f633386271095 0x1bbe11981690595) (w 0x2e233ac29b0ce9 0x1c9a384c0c106ea 0x14c08547f3847e 0x5241f3813880a7)) (q (w 0xa7424984e48217 0x51c37e8148853b 0x163442b875c87cf 0xe2628683850712) (w 0xf2a37ec2750f95 0x79c12f475d8852 0x7e40d041e783d2 0x7e6209875683d3))) (q (q (w 0x28619e84050141 0x1e9a19ec0db0245 0x8cc33c47578946 0xe5c3d286f08cf3) (w 0xfdc32b47a580f2 0x1a9635284388caf 0x1c9c16a47cb87ee 0x19ce33986be85ab)) (q (w 0x16f639687f30b79 0x101a30cc6190885 0xbbc400472d867e 0x18dc31547f385ee) (w 0x11a2315c49d0b8a 0xf1e26583c705d6 0xc0c242821b08e9 0xf32257c4af0966)))))) (q (q (q (q (q (w 0x3f413744b38616 0x203639382d09013 0x60400380db0141 0x941aa82e88143) (w 0x9fc0f88210804b 0xef426580328423 0xce2e286250786 0x27e07280e9013d)) (q (w 0x76a13fc0e50ff9 0x20ba1aac2ab0552 0xc2c41747fd860e 0x205e404800a901f) (w 0xf6a0e9c1d30c09 0x11d424280f701fe 0x9d4424481d8372 0x1a8c06a86409043))) (q (q (w 0x18b4313868c8c83 0xaf416180a30ada 0x9ec08e811b054e 0xa44264826f04e2) (w 0x5c06583888d1b 0x174c12c82570f3e 0x15b42b886670c4e 0x100c31640178522)) (q (w 0x1814308809b0236 0x1bbc0b2816d0bfe 0xb2c153826902b2 0x181c34680170586) (w 0x182c11a82910c82 0x126c23c83410056 0x18343e2860908ee 0x20ec0dc8475090a)))) (q (q (q (w 0x5e005881d0372 0x5c185830707b5 0x1efc30441658016 0x100c051862c84af) (w 0xaf430787f90c0e 0x11c08e811b04e2 0xf6402283410372 0x5c18381650616)) (q (w 0x66c30040178016 0x7a20b2c487069a 0x15ec30380c50302 0x183c11a87f90522) (w 0x7a60c786090c16 0x7a21a6c18d1041 0x11418581b90f42 0x7dc1a681390016))) (q (q (w 0x7a6005804502ca 0x184411a816d0fb5 0xa9c304860d0c16 0x95c005804504e2) (w 0xc1c0dc84730936 0x7bc0f4804502ca 0x114415800b03be 0x19620f4c00b0372)) (q (w 0x8d41fb816d082a 0x182c30786110522 0x13d427984550c12 0x1194192835304e2) (w 0x5c1a0849703d2 0x11441581650616 0x106c00581b908e6 0x5e00580450372))))) (q (q (q (q (w 0x2c0dc80450835 0x6e4022827083d3 0x17c2ff41f78016 0xd6c1c1839f0642) (w 0x217c3084325880a 0x28c34f85bb064a 0xb0c303856f0ae6 0x182c30782350ff2)) (q (w 0xbac12b86090c1a 0x20ac18381650616 0x125c00581b9008a 0x7a40fb82a708c6) (w 0x11a00bc341002e 0x20ec00b800b04f6 0x11e00580450372 0x16c415e819b03a5))) (q (q (w 0x5c023860304e2 0x2c0dc830b008a 0x1a0418883cc802f 0x83c3b740478f8e) (w 0x77c0ff41658c36 0x7a60be857883a7 0x19020fbc0f70df9 0x57404641ff8536)) (q (w 0x5762408494811b 0x30405d8213015d 0x154c429855684f7 0x1eec28c857c8587) (w 0xa4431382db075e 0xd640fe83e6860f 0x1c9c09b828283fb 0xc46280845a826f)))) (q (q (q (w 0xc9626a83df09c5 0xd3638386690f2d 0x77c0f084b10ffd 0xd4e14d863e83c3) (w 0xd6602b80d10211 0x1fc219ec0790679 0xe261d287dd0c5e 0x1bca1e6c79505fd)) (q (w 0x8cc34a43df818a 0xf24175862a8467 0xea4400441b8816 0x116e1dc83b3074e) (w 0x125607c83d50f51 0x1c52135c1b304d5 0x11aa279c4910a42 0x11c228cc4a1034e))) (q (q (w 0x1cb2238c3bd05d6 0xe941d845578676 0x66c0ea43b187ee 0x7c3fd41d5890e) (w 0x90c0fa8327010a 0x66c0ea81d10e5e 0x1f1424380450cd6 0x14043db401f8366)) (q (w 0x75606d821c810b 0xf3a10ec0fb1059 0x164191432785d6 0x15ee19f876a8af3) (w 0xbfc021c37b0085 0xd1e1a3834886f7 0x186c27583690585 0x4f4009834a8587))))))))) (q (q (q (q (q (q (q (q (w 0x10d42f9401383da 0x1acc26386a6827b 0x110c2da86550536 0xfdc1d941ed87ee) (w 0xd2e20986568693 0xa3410780350ac9 0x32c06b86ad0532 0x134c0fc87bd0e7a)) (q (w 0xe94209834b0d52 0x10cc1e5403587ee 0x2c331821683f3 0xf5424a87b5003a) (w 0x42c0a2420f81f6 0xbfc1e7410b8542 0x85e26986e6828b 0x188a17fc6ab0771))) (q (q (w 0xc1c36b434b850e 0xda606987ce860f 0x1b1c2b684c90f35 0x10ce26487708797) (w 0x9b224ac42b09f5 0xa441a645658b26 0x15f63728814869b 0x9622d8c39f08bd)) (q (w 0x61c1bf44338866 0xade15b873686ff 0xec07980710015 0x1a9201dc1250256) (w 0x207a2f9c3f109aa 0x12a427e46018df2 0x7ce0f9874489fb 0xd022d8c1850b61)))) (q (q (q (w 0x6142d8871b0f26 0x18ae251880a8c47 0xd02143c2870d79 0x16c422c86f70856) (w 0x130c1a285208b63 0x6042044345897e 0xcfc19d845508ba 0xa6c34283528813)) (q (w 0x7d43fd43538802 0x1176177856688ab 0x1ba405c803f06dd 0xca021c0430132) (w 0x4bc13e403385e6 0x4be148850e8173 0x9f626a83f10d85 0xdbe2cf85ef0d9d))) (q (q (w 0x10041b7853f0281 0xed426786de87e3 0xde2007c011001e 0x121c04587c5008a) (w 0x71c39a83208023 0xde60c8825e8117 0xea428484c7068d 0x4e41f4857a8987)) (q (w 0xfa6067865e8273 0x1f7a2b3c5950d2d 0xa440ba82390796 0x11640c3860682eb) (w 0x117a1e5c3ed0802 0xf44201871b0632 0x1d6430643198eea 0xd3e1a7834088bf))))) (q (q (q (q (w 0x10ce33386270865 0x1cc22bdc4af0ea9 0xe5420445958536 0xec418d84388813) (w 0x168c31286550b66 0xbc1fb83a50c2e 0x4400f86028637 0x9cc18d86130366)) (q (w 0x4a00fc3bb062e 0x2dc28685f30a4a 0x8dc17a87f50ece 0x17fc02582c702d6) (w 0x5fc13a803b0256 0x32c1d886070c0a 0x1a7c35c80d301ae 0x16dc062852d0caa))) (q (q (w 0x10e414985bf0b6a 0xfdc1d28257071a 0xc5c1dd843707b2 0x4e20a801f0c12) (w 0x12da00fc5930fa9 0xc39c883d00aa 0x94c26884610b1e 0x189c271828d04aa)) (q (w 0x1d3c071836a8257 0x4ac2d185f50c3a 0x134c21282a5074a 0x572095c0cb01ae) (w 0x17d42d780ed09b6 0x57621285a30ba2 0x1fb41de82ed10ad 0x1dbc251885684a7)))) (q (q (q (w 0x16a42c285fb1086 0x4ac1d782530b4e 0x10941d280d70196 0x136c0b287488257) (w 0x2002129c4250ede 0x1fb41de80ef05da 0x94c2fb85a50c3a 0xb7c0ae86270df2)) (q (w 0x18d41da83ff07e6 0x134c21283a50256 0x1e9c1f287e481df 0x136c0b286f902a6) (w 0x3842f6861d0e9e 0x19f433286250c6e 0x182412b80ef0b2e 0xa9426986130022))) (q (q (w 0xc5c3a08615084a 0x4c30882750776 0xe9406a813081df 0x18cc33a412b8536) (w 0xb4c0f8883301c6 0x9d409582b905ae 0x1c8c2cb8625031a 0xe942f0867d0bda)) (q (w 0xa6c00986110802 0x1852095c0ef0c0e 0x4ac205842507c2 0xa6c33e85ed0e46) (w 0x3bc30384010bc2 0x3be0098611074a 0x4ae30487d10fe1 0x10941e585010c29)))))) (q (q (q (q (q (w 0x195431a812b0816 0x3ac30487f10a62 0x12a4402412b81a6 0x1fbc3e2801104d6) (w 0xbc23c847b0c26 0x4c308812b04e6 0xeec07783db0c0a 0x27434c4011862e)) (q (w 0x11c1a08087073e 0x1d740948377015e 0x77c0ee818d07a6 0x4e07d82751066) (w 0x3143f385df0c0d 0x9d413682a70faa 0x185400986110832 0x177a017c0fb105a))) (q (q (w 0x1ba2023c41901aa 0x2760ee80af069e 0xf3c1b8837d0dd1 0x2640a4809d0612) (w 0x3ec08c8087026a 0x1f9c090409d8016 0x11c30382a1013a 0x9b4153882d0c2a)) (q (w 0x6ec01780130c22 0x2c41981dd1012 0x732017c0fb04ea 0x48431b87e70576) (w 0x91422080870b66 0x20cc0ef802f0bd2 0x106413a826d054e 0x185418b80130c22)))) (q (q (q (w 0x1932017c0fb105a 0x17fc1c7816b093a 0x181c3f3812100fa 0xbc3408613008e) (w 0x106413a826d054e 0x185418b80130c22 0x181a017c0fb105a 0xbc0ac817f0ef6)) (q (w 0xa9c00986110832 0xc5c416826d0c2a 0x2e2009c0fb04ea 0x2d411182af0516) (w 0xea416f80ab0a1a 0xee422d84cf098e 0x16cc29686550d66 0x106421d85bf0b6a))) (q (q (w 0x17c1fc80d5071e 0xbc10e8614805f 0x17fc0ac802b0c12 0x18440bf86070312) (w 0x11e13a87c7031a 0x20ac2ff802f0c29 0x484304803d00ca 0x4ec0b080df0f32)) (q (w 0x26015800904ea 0x1b42017c2750aed 0x2760ef85ff0bd2 0x274220846d0b65) (w 0xf4309883308fe 0xbc0d180410372 0x2430382750832 0x11c0fb83d30c22))))) (q (q (q (q (w 0x2630480fb0026 0x24017c82d0c29 0x9d4009867101f6 0x77c085400981f6) (w 0x1f9c090801b1066 0x1e002800704ea 0x181c0b0838d03d9 0x741e98611000e)) (q (w 0x1e00480fb04ea 0x5fc30383fd005d 0x3ec003818d0c22 0xb42003c0110c1e) (w 0x202a004c23f0312 0x5c436d4011881e 0x6e1a884988027 0x64c26685190ad1))) (q (q (w 0xbe12f82590322 0x183a01ec22510a1 0x69c14b4047882a 0x17bc237851d0352) (w 0x134c28b84e30b8e 0x96a05ac29b093a 0x206205cc1c11026 0x198414f40df840e)) (q (w 0x42e3ce832081df 0x12f201bc0370fd1 0x8341964119870a 0x4c621787768257) (w 0x116a09ac2190701 0x3f41e7415d8056 0x5863ec845a81fb 0x127426387cd078d)))) (q (q (q (w 0x1834375860e82e3 0x70621483408353 0x114a0e6c3cd0791 0x13543f141df87a2) (w 0x182402f8232841b 0x1faa10cc1a30366 0x93c0c9802f0b9a 0x96412f84cd049a)) (q (w 0xc7423a402f88fe 0xa94309421d88e6 0x1662111c60f0c2a 0x13aa119c3a50522) (w 0x34c2af42538b9e 0x95e1c8836284ab 0x4820ecc1d90c11 0x3e4005425b81f6))) (q (q (w 0x14ac2eb40f581ea 0x1ae035860881f3 0x2ba135c4d30b29 0x9140e980c106ea) (w 0x626038818903ba 0x1e920e9c47b0c25 0xc9413e428b85ce 0x7560be81d484fb)) (q (w 0x146214bc1830b79 0x11f401e429f88fa 0x160028188807b 0x18aa0c4c1850b61) (w 0xa4421942a1894a 0xb1e1e88746854b 0x3a168c1790af9 0x904304400f81a2))))))) (q (q (q (q (q (q (w 0x906121860881a3 0x18220ccc1990c11 0x121c3044243848e 0xb5e2458608848f) (w 0x1822176c4890c11 0x1f4304427384e6 0x206040860880fb 0x1822041c0830c11)) (q (w 0x1cc304407780ee 0x19e033860880e7 0x182213bc2770c11 0x6d430441af835e) (w 0x6ce0d98608836b 0x18220cdc19b0c11 0x1ec304419d833a 0x72e0e5860880f7))) (q (q (w 0x18220d8c1b10c11 0x73c30441d183a2 0x75e0eb8608839f 0x6820ddc1bd0375) (w 0x6f412541a1837a 0xbd60de848c8497 0x2d2043c1bd010d 0x6cc23a40b588fa)) (q (w 0x45408b81d8837b 0x45e418880c822b 0xc6e13b8077102d 0x1df218ec1b10015) (w 0x3ec09387e7060a 0xc1613b808307aa 0x1f82192c3870f5d 0x702196c19d05ce)))) (q (q (q (w 0x9cc39d41c1885a 0x114136434f8366 0x6f44188273061e 0x17fc02e870e861f) (w 0xd8e1df861286a3 0x4621a8c3510c19 0x18943144119893e 0x30401c80bc86d7)) (q (w 0x11a410580368073 0x171424e880708d6 0xde14682990c6e 0x45a05ec24708e9) (w 0x73c06081af0132 0x26441841178486 0xdc60ce81d0835f 0x7dc1bac0d90015))) (q (q (w 0x9d40bf80a5003a 0x109c40540a581f6 0x6c407f826883ef 0x6de0db872a81ff) (w 0xdd21bbc07d0251 0x3ec09481250f62 0x54c0aa84ec824b 0x54e12c813f0992)) (q (w 0xdcc0f9832f0015 0xc0c3aa8485095e 0x9b415f81ba82ab 0x1b400586631012) (w 0x3ec09380790106 0x7ce27a847680f3 0xc0e07b81b11055 0xcbe31b841b0f05))))) (q (q (q (q (w 0x1218dc1b30635 0xa3426c4005812e 0xdce079882c812f 0x9ba1bac1b30179) (w 0xffc06f41b18362 0x107412687610e0a 0x954069812f0846 0x37e14880eb0666)) (q (w 0x95602b81930d21 0xca60fc83290b41 0xcce27e84950681 0x76216ac18705a9) (w 0xc720fac1f503f6 0x13a20ccc26f0332 0xce20fdc09f0006 0x127c22e42298452))) (q (q (w 0xdf6358846a863b 0xd0217dc2fb08d1 0xe405f809b015a 0x16404f438190ca) (w 0x28c100409f8462 0xdfe139837e8463 0x15521c7c3870eb5 0x3a413f8063044e)) (q (w 0x1b341a5800f0192 0x1ccc43b406381a6 0x60404182770193 0x13741a2422787ae) (w 0x1b541a4434587e6 0xd261fb86550c4e 0x16b40cc80d10229 0xf5407d820f00f2)))) (q (q (q (w 0xbea03cc27306e6 0x1d342628509093e 0x83427284e30922 0x45631383f70f82) (w 0x16b20ccc24310d5 0x76418a811101a2 0x83e0ce82e7065a 0x206121808103b1)) (q (w 0xc0c03c820f0015 0x9cc16b808306e6 0x20616b808080f3 0x5ac14983df0e79) (w 0x83e20a83a50726 0x11d410e804504dd 0x139a022c1b3048e 0xe7413d42f785ee))) (q (q (w 0x168419580be85f7 0x1a2a05fc1f90652 0x87c05f871d00ea 0xae40f084ff0baa) (w 0x87c27f40bf8306 0xc0e15c80bb03c3 0x2c07e832b0fed 0xc0a034c07500d2)) (q (w 0x2fc1a0809b073a 0xcec0a240bf8306 0x87c3ff4145867e 0x25433f80bb048a) (w 0x2fc1cb81450e3a 0xc8205fc18300d2 0x1561c2805505e2 0x1d420a2c1bf0dbd)))))) (q (q (q (q (q (w 0x60e1fa838f07de 0x7320dfc2130491 0x2ea0e6c42f03f2 0x7bc37441bf837e) (w 0x12143fe800a83df 0x1d4a0fcc3d7067a 0x1cc0054213851a 0x3940fd406780ce)) (q (w 0xb5c0ce81d883f7 0x6cc13441d980f6 0x9a638e826c8493 0x96a100c19b0401) (w 0x674232425b84ee 0xc0e127880085e3 0xa1a18ac2770c09 0x3c0864287849a))) (q (q (w 0x9fc33386550a66 0x13a4168856d0ade 0xa1c2a9858d0452 0x972007c0d302f2) (w 0x9fc3338019032a 0xb2c382856d01d2 0x1634114866f1022 0x5e406983870bba)) (q (w 0x15d428e86cc8033 0x8a60be8688832b 0x3c15582a90031 0xa442c4400f870e) (w 0x1c641c2880a8033 0xba154c49d0e02 0x25400542d1906a 0x19c0c287090702)))) (q (q (q (w 0x30404d83408653 0x19c0c288650652 0xa8431b874a80cf 0x85c3cb82870ad6) (w 0xa441f9865b055a 0x1c7a0c2c60501a6 0x77c2ff82c700b6 0x1a5c2b7853308be)) (q (w 0x85e21780d30522 0xb2c083809f0219 0x27e2b68531058a 0x142c1aa80e90ec1) (w 0xb7c12781970a82 0x206c12c825f0926 0x183404f8667054a 0x27e148860501a6))) (q (q (w 0x123c16b82e705e1 0x1fdc2ff800b02ea 0x27c1e881df0eda 0x1854217865b042e) (w 0xfb430280d3030a 0x188a04fc3f70c22 0xb041e983ed0a0a 0x27c1fb8611085e)) (q (w 0x11dc01f8086820f 0x31430682190246 0x1b1c00c8319096a 0x1274309850509a6) (w 0xf4c160859b0936 0x1854156840b0302 0x70405080f5085e 0xfdc308809f02d2))))) (q (q (q (q (w 0x6608385ff0472 0xfe08083150249 0xf4c0e080a10032 0xfdc308809f0302) (w 0xfdc308809f0dda 0x3ec00e803e8033 0x1cfa00ec101062a 0x62c1bb40198032)) (q (w 0x21e24e8252807f 0x19ba04fc29906f1 0xd1401740f5884e 0x15242a885c50bb2) (w 0x3d411281a70e1a 0xffc1f98097013e 0x53c086410188fa 0x4042b185370fe2))) (q (q (w 0x8ec05883208203 0x156c1c282ef06da 0x127415481db0cde 0x208c2fb869f0bf2) (w 0x79c2f340b188f6 0xdf2083c4930df2 0xb7c32a85c90356 0x65c2fa85f70002)) (q (w 0xa34157825d09d6 0x19bc2a18545049a 0xffc1f984d3106e 0x49415787d2824b) (w 0xffc1f984d30cde 0x41c04b80b0824b 0x127441185fd0a3a 0xd02058c47b09a6)))) (q (q (q (w 0xfdc3084107826e 0x9cc15c826882eb 0x12f42f1878a830b 0x97a043c49d010e) (w 0x65c15888530a3e 0x21c26e8493024a 0x150c24e80d309a6 0x17c2043c427106e)) (q (w 0xac4102851d0c92 0x2c438c84dd0bfa 0x127404387891046 0xffc1f980d309a6) (w 0x7441848214810f 0x91c0d981bd08e6 0x340ce80870c26 0x64305861504e6))) (q (q (w 0x49626e84bc8163 0x16042c385c30bae 0x21c16f80590646 0x6da043c0d3093a) (w 0x21c30982470366 0x185413980b10e3a 0x45a043c0190c16 0x1ce139819d00e6)) (q (w 0x9cc07f81af0071 0x6cc02140b18486 0x9a407e88091062 0x90c03980b10016) (w 0x21c1c183910bfe 0x643058273062e 0x1194068801a8087 0x2c0ce82e703b2)))))))) (q (q (q (q (q (q (q (w 0x6e3b684570fee 0x10c30683d105ae 0x182c0c383ed04e6 0x8541b840438032) (w 0x202423983090016 0x3460d981bd101e 0x74c30683d10035 0x10c23c827301a2)) (q (w 0x181439f818707da 0x6e0ba80190c16 0x112c40481b30285 0x26c058827b0e3a) (w 0x90c039829700ce 0x61c1c183910bfe 0x9cc0e08429085a 0x3440e94043862e))) (q (q (w 0x9cc021808708f2 0x1e3a021c0190c16 0x20c416682cf0396 0x1ec03782691012) (w 0xb5c32e82e3066e 0x10c30683d10632 0x9cc0e08429030e 0x1cfc00d80190c16)) (q (w 0x15e200dc1750c0a 0x91c068404385be 0x1ce1bf873e80cf 0x5d400c860b0036) (w 0x46438187a68037 0x27c04b802f09ba 0x17e428e85c90ba6 0x134c38985fd0bee)))) (q (q (q (w 0x34c080808788fa 0x184c00d860500c2 0x25c0d380f48163 0x154428e81c7013e) (w 0x8dc38c84c10bb2 0xfcc1ff838300b6 0x114c22b85ff01a6 0x11f4058860d07a2)) (q (w 0x18141f68613093a 0x182c39f81870036 0x19ba058c1750032 0x14c40c88667012e) (w 0x18406987f105b2 0x153c2c2808a81a3 0x3d625287568117 0x8bc25c862709c2))) (q (q (w 0x9fc3f880d10a62 0xfcc25284a3106e 0x152a068c48107fe 0xb7c2a281ad0dba) (w 0x34441b80010326 0x120403080d30946 0x137402a85688003 0x25c02184bd0cde)) (q (w 0x14d433385850ba6 0xffc1f980d30a62 0x15611782250902 0x14742e981250b21) (w 0x53427785fd0bf2 0x1fc422f80e9029e 0x34c112822f00aa 0x1c5a02ac481062e))))) (q (q (q (q (w 0x1fc422f814f029a 0x15426085d90a72 0x156240831701a6 0x19bc3008651012d) (w 0x134c112822f0976 0x137434e851281a3 0x12fc3d381a50326 0x27c04b870d0392)) (q (w 0x14d4333854f0ba6 0x120403080d30a62 0x3f61ff83f30672 0x5340c983eb0359) (w 0x3a413f814f01ff 0x34407e87f108be 0x1541c288370a8a 0xc5c03084810002))) (q (q (w 0x181406984670036 0x15ea080c3ff07e6 0x2c4080860d0f1a 0x185439f818707da) (w 0x2c60ba80190c16 0x117c07480ff04fd 0x3442a280fd0fe2 0x402a8385106e)) (q (w 0xc5c0308481010e 0x17fa000c3f301a6 0x1e2411b848f0a76 0x11f424e84d30e32) (w 0x13340a2846e80ab 0x34c068836106be 0x20fa043c47d093a 0x21c1a2825904aa)))) (q (q (q (w 0x174c04f809700aa 0x17dc2fc851d0b92 0x127423e87130bfa 0xb8c25787550c26) (w 0xfcc000860d0736 0x10b40e0834301a6 0x18141f680b10816 0x1cfc0ba84d30036)) (q (w 0x6430587210c2a 0x294303400182ea 0x40ba83d30802 0x19ba000c0190c16) (w 0x174c3c085210256 0x135426b84930b8a 0x1adc2d985b9098a 0xe3435f83fb0d4e))) (q (q (w 0xf8c29340198c1a 0x7ac00a813f0122 0x146c29f838b0726 0xdbc0f683f10ef2) (w 0x18440b780010536 0x563028607019a 0xd441d483a70fe5 0x195434f81990766)) (q (w 0x642da85b7050a 0xe340e986bf0cf6 0x130a00cc6130c1a 0x189c08283b3009a) (w 0x16fc2da85390caa 0x17fc1c981770cf6 0x34c13680bf01c6 0x184c32586150572)))))) (q (q (q (q (q (w 0x6e18b800102ce 0x137c24782d705e1 0xb942da84c70c4e 0x102c09e87650ed2) (w 0xae400680190036 0x34c3258615030a 0x59c13980010c26 0x9cc1a780668033)) (q (w 0x184430280150032 0x1c740d8800a802b 0xa3414c85548033 0xb402c81fa8037) (w 0x5e430c8195021a 0x17042df85750a72 0x1844305860d071a 0x213411e402d8002))) (q (q (w 0x143427482ab045a 0x33c06380530006 0x15d429c8179005a 0x182c30685c10b7e) (w 0x3a001c0010c22 0x5e41fa844307de 0x1e44031810c801f 0x15d429c851d0caa)) (q (w 0x34c00785bf0b6a 0x5e40008003062e 0x184430280150c16 0x3e339860c8007) (w 0x5629885b50305 0xc0008167001d 0x3e30280d30c22 0x14241c380e90c31)))) (q (q (q (w 0xfa426f83470e9a 0x133c26383a9074e 0x195431383b30772 0x540b380d30cce) (w 0x4007831702ce 0xe00186110c0a 0x181a007c4a30119 0xbfc021401583fe)) (q (w 0x132c01b402d85be 0x14c429786550766 0x11a201bc53906de 0xea416e81050062) (w 0xee40ab81510996 0x199427587130766 0x17942f585c50c6e 0x3e405b4031893a))) (q (q (w 0x6c049822b0982 0x414016827f0a4a 0x17fc02e81630722 0x80200dc0d30c1a) (w 0x90c0cc88310132 0xa1424784910036 0xc437c84e309be 0x184c0e9849d006e)) (q (w 0x1854269827300ce 0x183400a813b0002 0xdfc302860b01a6 0x6e001860b002a) (w 0xb0c3b782b103ed 0x187c26f83a70542 0x195431386370766 0xa6414685310a5e))))) (q (q (q (q (w 0x183426980d30a1e 0x162c15040318002 0x17b427782bb09be 0x134c2cb867d0c6e) (w 0x143439c8716806f 0x116c16f84a3070a 0x39407480370772 0x1fc40a7814d0296)) (q (w 0xa34240803108be 0x1814069860d0a1e 0x1c8430a40318002 0x182c00d80030062) (w 0x12c01480188037 0x4b404481030186 0x4fc0a0815305b6 0x19f40c7851d076e))) (q (q (w 0x17d42f784cf0a7a 0x56c36586870a62 0xa6c329826b06a6 0x34c000860701ba) (w 0xd0200cc4d30c0a 0xa61e8863d0eba 0x76423284550931 0x1e54134803185ae)) (q (w 0x208c403840b054e 0x96426783b705b6 0x17d40c785ef0a3a 0x145c34384e30cfa) (w 0xde26983d10d96 0x2c173819d0061 0xf443ca876d0fee 0x123c0e582308087)))) (q (q (q (w 0x137c40482cf1062 0x1ec313806f04d2 0x1c4c17183370bea 0x10c20581c1089a) (w 0x19c3098037050a 0x640c3831905ae 0x430a84d304e6 0x6c06983d10c16)) (q (w 0xa00cc6050006 0x6630580190e42 0xedc20f84270e99 0x171431b81710e26) (w 0x134c298852f0caa 0xcc409b837a806f 0x175411f80950176 0x1e541d0867f00d2))) (q (q (w 0x1b12021c3d1030e 0x17fc3dc8531006e 0xb9c309847d0086 0x2c0aa80e3001a) (w 0x1e543b687f70052 0x185426983d1062e 0x34c0c383190a02 0x7fc30380010c0a)) (q (w 0x64c2e640298006 0x1ee40e281c701ca 0xd6c04d85ff00b6 0x27c26f848f0976) (w 0x154428e8627012e 0x208c2fe85f50a72 0x1d54309847d00aa 0x111c22684af05c6))))))) (q (q (q (q (q (q (w 0xa4205842d0382 0xc64280861509a6 0x40ff8607030e 0x64302800301a6) (w 0x1582001c60b0036 0xe30280030002 0x119200cc29f0c25 0x182a00dc1f50336)) (q (w 0xa63068003000e 0x183201bc6430c29 0x10640774043800e 0x430a802902da) (w 0x1834308838d0c26 0x3140ae87e6809b 0x12c193832080a7 0xd7421a80530242))) (q (q (w 0x195400180150002 0x1562db869f0b6a 0xe3420b80ab0639 0x29c20b831c80b3) (w 0x15432a83a300a6 0x5400085b50b66 0x1834308838d08f6 0x904001807d0242)) (q (w 0x14e001801502fa 0xa44144827d1015 0x1b2428a80590942 0x9dc2d680530bfe) (w 0x16e431385d301f6 0x422185b50b66 0xe34309847b0006 0x1844026816d0c1a)))) (q (q (q (w 0x584116404d8052 0x1a5c16482f7051e 0x16dc2ba86550d3e 0x110c24f85bf0b6a) (w 0x13411a816d0db2 0x423d838d0052 0x13630686110c26 0x54029c0a50c15)) (q (w 0xa02ac00307aa 0x10fa02cc015060a 0x1dfc192803d0022 0x11f40b582370726) (w 0xf602a804c8023 0x16ec2ff82890021 0x15cc11486270ba6 0xb2c062856d0ae2))) (q (q (w 0x3ec0b682910ace 0x402c803d046a 0x1343088613002a 0xf4c00e40118006) (w 0xc008801d8302 0x74001403d802a 0xf4c052401d802a 0x13600180150022)) (q (w 0xab4197856b0fad 0xc1e9861501f6 0x1834309847f0022 0x4c401e804d0c16) (w 0xf6001801107a6 0x5400883d300a5 0x141418c404d8006 0xc00a803d0302))))) (q (q (q (q (w 0x136008804d0582 0xf4c02680fb0399 0x54008803d0302 0x6d405e40118006) (w 0x12ac0f1403d8616 0x14e035831a809b 0x5ea01ec03d0fcd 0x400a800302fa)) (q (w 0x154153824880ab 0x1560088003023a 0x54008803d04b5 0x184401480550006) (w 0xf6001801100a6 0x49a02ac4b30fcd 0xc02a827700a6 0x3ec01e8011002a))) (q (q (w 0xa4434b403d8006 0xe3422185bf0aea 0x1834000802902da 0x1f5a01ec03d0c22) (w 0xa4415686b50d1e 0x7600e803c80a7 0xa400e8053006d 0x6001803d0002)) (q (w 0x4400082b30005 0x774256830e8003 0x91c0d9872b08e6 0x183430783630007) (w 0x4630586150002 0x3d43d3822501f9 0x14c43338097013e 0x3ac3f8401d81a6)))) (q (q (q (w 0x18542bf801d0053 0x18400084810c1e 0x46302860d0022 0x7600087250c1d) (w 0x208c2fb85a51005 0x18541d2801d006f 0xda01ec0010c1e 0xadc3954037884a)) (q (w 0x184c17682730366 0x1814008860b007a 0xde1d2803680a7 0x1e9a01ec03d0c25) (w 0x17ec04b809f02ca 0xbf42d585a90a3a 0x119c30a8317003a 0x430783a501a6))) (q (q (w 0x11c200ec3f307fe 0x10843b785f70b4a 0xe9400e835d0946 0x1854000860f090a) (w 0x18140088053007a 0x7601183e68023 0x4307834d0c29 0x4600880238c0a)) (q (w 0x138c2f586650d81 0x4430280010c1e 0x72201ec61509a6 0xc12880610902) (w 0x1634103858f0bb6 0x18dc070874b0cde 0x165c24882a10aa2 0xe9431a86bb0b3e)))))) (q (q (q (q (q (w 0xf4146829901a6 0x430786050c1a 0x182c30a84d30022 0x15c28940038c26) (w 0x1cac0d980510386 0x82c2ed824f04a2 0xb0c10182090b1e 0x138c337858d0672)) (q (w 0x17b424280ed0426 0x14e42a886250c6e 0x124c2cf85970cfa 0x34c1d286bb0766) (w 0x44000860f0c0a 0xf6309861509a6 0x124406983a50d75 0x43078003007a))) (q (q (w 0x185426980110c0a 0xdac2cb87868007 0xc1d580110c0a 0x1812001c0010c1e) (w 0x43078003006e 0x412001c0230c2a 0x102c07581630c62 0x62422c85ff00ba)) (q (w 0x18443038501030e 0xfdc06983a50802 0x4305860f07b6 0x461f680030c0a) (w 0xd3a011c001008d 0x18d42cf85390052 0x182c001860f01a6 0x184c30280010c1a)))) (q (q (q (w 0x104407340118022 0xb432282dd081a 0xe341fb82210526 0x1912014c3a508f6) (w 0x1844075838900e6 0x183400880d30052 0xc30280010c1e 0x90c0eb40118c16)) (q (w 0xbb40d9827306ce 0xcd408440298bfe 0x10f41b4402d8786 0x4307860507ee) (w 0x28c24b835a806f 0x2c03a827a807b 0x92c14181330136 0xb54393803d03c6))) (q (q (w 0x121427c82e30ffa 0xae4280833309fa 0x61c1bf80850cba 0xfb42008607008f) (w 0x184430580030c26 0x11a028c011006e 0x1a4c0168607088a 0x12141f0840b01d6)) (q (w 0x167c2cb85390c4a 0x34c1d280510766 0x184428080850cba 0x43078613006e) (w 0x4430580030c0a 0x148417c86ae805b 0x25c04f83b50172 0x19542e583590212))))) (q (w 0x168c2d385390a3a 0x3ac205861d0b56 0xdfc32e847d0622 0xfcc3088607010a) (w 0xe941fb840107fe 0x182c30283ed01a6 0x183c0168011062e 0x8c0030002)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,215),(1,2080920),(2,869289846107152517),(3,12953264201),(4,58337681405931764069900433),(7,5760518797758138852447634254364689),(8,10201309248),(9,1585320401322614801),(10,156),(11,77077544378092645520654468),(12,1612415117012885545),(13,8560172056894877270056),(14,544751652071331966422069969029),(15,7969862722541807894660),(16,66800826099900788803485832),(17,794719),(18,13423386765),(19,7969880750134456926341),(20,1040442027793514512),(23,886458159216800678219492958228),(24,61662633274270412191080488),(25,1022627332334852472087108984872),(26,69825498636320),(27,1245281),(28,7674638256168252833927),(29,7969822190145161560209),(30,8117504253867792375965),(31,68010047175509187746734120),(33,13423354009),(34,9408879926766961360936),(38,1148549312122667180),(59,84121834528808),(60,9408875416020038393896),(62,84122371432488),(64,7416460413525399052328),(65,110511187370024),(69,8620613410829963137028705791320072),(70,703177750485909449380766842897),(71,110511187443849),(78,58337054090517622757064720),(80,1013422626637553797),(90,38387195216413311841312788),(100,65289410679057909577621640),(111,47833118146585),(131,7600977398807741710493),(133,11843278113668143300616),(138,8458651201226746675211124569423876),(151,6174547988),(154,71939277558301698171461799),(155,986394433817002141),(156,9445881510100590616722),(185,53332153008193),(196,77380661308244735986737297),(206,11074052136),(208,94569074032681),(212,12618536826695666352150),(216,101165137190952),(217,15503515688),(221,1035923583015108649),(223,4219216620035946952770950966345769),(231,6789194543930004275240),(233,15435898953),(234,7969700589106730508421),(240,1148544363716395151),(244,8117414155484079988869),(247,62870525936592130573213838),(249,9408879931714629525670),(252,571996307643510789788023308434),(254,8744747588420203946132),(262,25502113852),(263,455610297135120755766799818769),(264,12819341489),(270,77077581330131986209357958),(271,16040902799),(273,1144040763551367241),(275,1013420427614298152),(281,69824827433025),(288,97318390079528),(299,13577290084189490126865),(309,25502408733),(315,12416393256),(316,101715093749800),(317,62871743399174749788635270),(324,208913383825467),(325,65289632116546338221596805),(330,69824827367453),(331,1153027619828244625),(334,208913383661597),(337,12886450351),(346,33551491928950896033521708),(350,17114325164),(360,886458159216800680969345769492),(363,15638011944),(368,60755311558116503454924933),(378,128108541313065),(381,510093261050143696299251269766),(384,1148545463832142025),(385,3320765254175459532806),(387,15385629443169213448213),(399,999920078253678749),(420,229254684442644),(423,140203236270120),(427,1540298698834763798),(441,140200685805715),(442,15503769640),(480,1540298698364862486),(496,140754602934465),(499,66498004403236016451911820),(513,123709890871453),(516,77379554490087314904653977),(553,68010268698602296885616785),(577,3984911086825136005152),(633,59485163851544444971702960325392810028),(636,140203303690415),(643,4685909894469454888982),(646,218254266122244),(648,213861052039244),(653,50581561704468),(654,3547445),(660,3481873),(670,3514653),(671,3547421),(675,1328599824433487878),(678,3449129),(683,15034196175),(684,140200081981606),(686,29319919442339125835145248),(690,104465953923204),(691,3394493676526437138452),(698,3547457),(705,15532626928410053623816),(710,217709342736460),(712,93089501926805066465050630),(713,10268893316),(718,689131017068421252),(726,140200081981590),(733,3514721),(737,229252738285588),(738,3383655),(741,3481959),(745,3481969),(746,106115355779217),(752,22817685533),(779,12618036868861838114889),(781,210015244501054),(782,188022797295638),(783,208930026922057),(784,77077323026176458423279769),(786,3383639),(787,3416445),(790,66498963579883003948712076),(795,3383679),(796,69825297104925),(797,572007736049909820),(803,12580972226334580670496),(807,77077323035185857238147225),(809,3416093),(810,3416405),(813,10201079841),(819,3416373),(822,140202632265839),(823,3320765255823988736044),(827,1585320400987488321),(828,572004985794273297),(830,3514709),(833,999920078253432979),(845,70125999545371894375547016),(847,3449161),(848,257520848090832965900962103304),(860,53332622852125),(868,13577299091388744867857),(869,235301662851092),(873,50581897322528),(875,229254348963900),(880,1040435979876483207),(881,8191345273908451582099),(884,62870636653085369849487502),(887,1441187618913329169),(888,7674552683927042113669),(890,423388948346355732),(893,572004986935361601),(895,11806208975238779371537),(900,7637744768020833730696),(901,8187994141),(904,572002236679561236),(916,272378244514514778272773226518),(921,65289410679057909577621637),(928,1148541612990898329),(929,127005942268039),(943,8523620417),(945,1445725307562344510),(946,193520556818464),(951,210015244632158),(953,1585320401457348681),(962,29319919527919613383016470),(970,68010268680581851062206621),(975,13577299091389214629929),(977,89467521089827690489651208),(981,8301940157860208124039),(982,1441187619047702569),(985,510084495341827310257418862726),(989,208914457788481),(993,554661821920322225003855773841),(996,12101528030949210136644),(997,549492487162036284),(1003,175926223028265),(1006,12618036865013211799574),(1008,8560172045898083270789),(1011,86321931657350),(1020,712733),(1021,1062977068563013765),(1024,3320765254175459262470),(1040,9408708775685859311769),(1041,210015244574814),(1045,1148524018992881814),(1046,140200685805718),(1049,106115221520534),(1050,1387144422378250260),(1052,13577880055740675661841),(1054,1540278906820042759),(1056,3505286745805134405638),(1074,123709689569425),(1079,59243748473242993550229637),(1080,140202833862860),(1081,671088027699437590)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2297671,get4 s2297671 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2297671 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x3ac37a840b07c1 0x34c01b86110a02 0x4307860b0022 0x37a001c0030c0a) (w 0x430780030cb6 0xd5c27140038c0a 0x16d42d986270c4a 0x183401183f70ee6)) (q (w 0x17fa008c0010c1e 0x16d40c780130102 0xfdc06a83490a36 0x83c14b85fe8027) (w 0x5fc30784370a06 0xde1a78078805b 0xfdc0098607005a 0x182c00080110106))) (q (q (w 0xa009c00304f2 0x141c30a402d84ea 0x172c08a404787ee 0x183c43987c280a3) (w 0x169c065805080a7 0x187423e86f50b46 0xfdc000860f0c26 0x78c1ce810680a3)) (q (w 0x121418084f904f6 0x3404a800500a2 0x17fc029859301ee 0x1e14303815902d6) (w 0xe941fb80470d72 0x105418b84370006 0x1601680010c1e 0x5ac20a83f70f09)))) (q (q (q (w 0x44002807f0bfe 0x182c00180010c1e 0x10c30540058026 0xb4305400d8006) (w 0x104c26987ca8023 0xe34000860f0c2a 0x182c001882d0c1a 0xd2009c00501c6)) (q (w 0x179431b861b029a 0x104c26983f709c6 0x14000860f0c2a 0x20cc107809c805b) (w 0xb84005806d0082 0x8c35c860702fe 0xfdc1b9882b074a 0x182c00180010c1e))) (q (q (w 0x4c008800501c6 0x13427f4005805a 0x17ec2dd87648023 0x17fc153816b0c36) (w 0x140c13a829705a6 0x8c14284370c2a 0x1414d860702fe 0x17fa009c0030c16)) (q (w 0x43078003041e 0xbec203402387ee 0x3dc0f480950aae 0x175441981370b26) (w 0x23c0118009048a 0x9d41b982b91042 0xa6c303817f0026 0xa1430584370006))))) (q (q (q (q (w 0x1f5a002c00d000a 0x1672004c4d30ec6 0x1d7c002400d80e2 0x1140e940138c2a) (w 0x3c42a340238c1a 0x1f2401986a1075a 0x105417986170352 0x1894306838d0c1e)) (q (w 0xb40228612805b 0x19dc2d985b70d3e 0xc13b802302da 0x430780050026) (w 0x1572009c60d071a 0xa440b6860d082a 0x430780050026 0x183c0b980048027))) (q (q (w 0x1600983170002 0x4e30680070005 0xa743dd84f30c25 0x17142f680450046) (w 0x135c2cb867d0c2a 0x178438884c509aa 0x9dc06a84010e16 0xa4430683a50006)) (q (w 0x430780130c16 0x88c1758374805b 0xe9430a84250df6 0x1f9a019c0010c1e) (w 0xd613b81210362 0x184c2b782f30b05 0xe4415381b30dfe 0x17fc136826f02d2)))) (q (q (q (w 0x9dc01a804b00fa 0x604000860f0522 0x183400180050c22 0x99c3368728806b) (w 0xad2020c0e30346 0x95c36486ff0926 0x9042ac404382d2 0x1040e780430bfe)) (q (w 0x189c2e9861f041a 0x168c2d385750caa 0x184c17987dd0b56 0x18341d28045033a) (w 0x28443880e30c1e 0x8c01a859300ee 0xa4401686070066 0x430680130c16))) (q (q (w 0xc13b80050c22 0x184c04680288027 0xf14411876f06ca 0xac429f86250c6e) (w 0x109431d85ef0bca 0x3541d2861504d6 0x4307829b0802 0x4a407182270c0e)) (q (w 0x1430883d7031a 0xc13b80130106 0x8e0098003006e 0x15941db82a70c8d) (w 0x6a013c2db004e 0x17fc11c802705ae 0x3541d285ad007e 0x18540af829b0802)))))) (q (q (q (q (q (w 0x9dc1eb8083052a 0x184400982270c0e 0x43078003000a 0xc200dc0230c16) (w 0xb5c173819d0d36 0xf5c041801b0b26 0x9dc00286110026 0x20e404540138006)) (q (w 0x1c119860a8037 0x183c30a860d0006 0x42c37740078002 0x8e240805f0722) (w 0x682013c11b04d9 0x1bc4174846503de 0x60419d839903c2 0x940d084648053))) (q (q (w 0x77415183e703d2 0x9425884fe804b 0x60401381fd0052 0xbcc01185ff05ea) (w 0x1d0430582910c26 0xc00387f90c0e 0x184430680010c1e 0x2102012c013000a)) (q (w 0x185c017861f041a 0x199c32a8627107a 0x15ac2b686250b8a 0xa9c15e87ad03ca) (w 0xf9a013c291074a 0x46c060814903e2 0x112404d826d023e 0x17fc013802510e2)))) (q (q (q (w 0x60430982f30046 0x181c3a0860b0522 0x1c30680130ff2 0x183c00180050c22) (w 0x174c00d40258002 0x17c1c886ef0ae2 0x1b8200dc2350902 0x13fa014c7e70236)) (q (w 0xc7c008402d8952 0x17fc1f3809b0682 0x60430582910036 0x181c00180070e82) (w 0x1430880130ff2 0x46000860f0c1a 0xbe3748039015d 0x5240f884fb08a2))) (q (q (w 0xb400881dd0132 0x6c2ff81810052 0x1d043058291004a 0x1c00187f90c0e) (w 0x184430680010c1e 0x1d0a008c013000a 0xb600187e70236 0x47c0e381a304dd)) (q (w 0xba018c7090096 0x126c27b402f8132 0xbc1c184510f3e 0xb40a482110062) (w 0x15bc2b8854d0ba6 0xaf415f87ad0132 0x6042408011054e 0x9400d85ff046a))))) (q (q (q (q (w 0x181c3a0860b0522 0x183c00380030ff2 0x14308860d0002 0x7c401740118026) (w 0xb60a483e70546 0xa40dc801703e5 0x26c01687e701b2 0x10c421584490142)) (q (w 0x6c2ff801110e2 0x182c1488181004a 0x18343fc86070e82 0xc0028611000e) (w 0x4600980010c1e 0x4e419f84510059 0x2540a3862d0502 0xbcc01185ff03d2))) (q (q (w 0x4c000860f0c26 0xc00286110302 0x7c43d940258c16 0xa8c31683e7067e) (w 0x6c2ff81e9012a 0x3dc0888113004a 0x604008859301e6 0x181c3a0860b0522)) (q (w 0x1844003860d0ff2 0x43078003000a 0x9c27d40118026 0x1c3a0860b0c26) (w 0x4c3fc86070006 0x1114000860f0c1a 0x143088011089e 0x9425484f6804b)))) (q (q (q (w 0x442018445089e 0x184400387f90c0e 0x46000860f000a 0x12c410f821b0091) (w 0x1a0c27f800d0016 0x115c1cc8865061a 0xb42012c1d50302 0x169c062851d0b96)) (q (w 0x185c04d802d0b56 0x102c4388431089a 0x60400980010c1e 0x182c00180050c22) (w 0x13fc15184b08053 0x941cc859303d2 0xe940c4802908ae 0x17fc01380110302))) (q (q (w 0xa4430982f30046 0x1fe430387410c16 0x43078003000e 0x4c00286110c1a) (w 0x6ec10d8134804b 0x48c032831304e2 0x1f7418385a28053 0xe64062802901c6)) (q (w 0xfb4201812f0862 0x9c01185ff004a 0xe9430982f505e6 0x1d0430582910302) (w 0x1c30687f90c0e 0x183c00180050c22 0x8e00880130002 0x9643cf84a70605))))))) (q (q (q (q (q (w 0x199c2e185d30b22 0x1eb40f2856d0ae2 0x31413882a7057a 0x2c091802b0372) (w 0x21941ee8683001a 0x60424084570706 0x6c2ff801103aa 0x1d0430582910046)) (q (w 0x1c00187f90c0e 0x184430680010c1e 0x11da005c013000a 0x1f9c06c81b9002e) (w 0x1134278809b005a 0x2c43884310856 0x440c4818103aa 0xa44011801b0bfe))) (q (q (w 0x181c00187410c16 0x183c30680130ff2 0x1430880070002 0x21bc231821c8017) (w 0xec1f38265033e 0x3dc06d8071012a 0x440c0800b0b26 0xa44011801b0bfe)) (q (w 0x1fe430387410c16 0x430780070006 0x4c00286110c1a 0x200407883c08017) (w 0x189c36b820d09c6 0x15ac2b682eb0c4a 0xa9c13087ad08ee 0x314065803b09fe)))) (q (q (q (w 0x4bc1ae84310952 0x17fc00583ed0806 0xa4400880230036 0x181c3a081810c16) (w 0x430780070ff2 0x1430880130006 0x3c3b740078c1a 0xac436585f50a7a)) (q (w 0x18e406a84010ca6 0x183c30a84250536 0x2e30385ff0002 0x1eac39987e7003d) (w 0x60433c860b04ea 0x4c000860f0016 0x1844001800707ae 0x2e2ff8615000a))) (q (q (w 0xbac24280b50c25 0xedc16d8331066e 0x35420086cb0cfa 0x4c303829b074a) (w 0x4307861507ae 0x1fc00286110742 0x3600380030016 0x9d430582ad0011)) (q (w 0x4c00684250192 0x4307861507ae 0x2c0c5800700fe 0x600180050c22) (w 0xf5c32784090805 0x101431040098a02 0xf5c00488710736 0x133400c85908013))))) (q (q (q (q (w 0x96441a802b03f2 0x171406287e7021e 0x1bbc2b686670ad6 0x17fc04780c90522) (w 0x60400480130c16 0x18441eb8001002a 0x2e0018007000a 0x11e43f087fb0039)) (q (w 0xb9c27f849b0982 0x7f4091859304c6 0x1b8c04780c90016 0x8dc22b8383072a) (w 0xa4437785710ba6 0x24009860b0bfe 0x540c087950002 0x14308800307ae))) (q (q (w 0x13c059400d800e 0x148c28680a90126 0x1244288858d0cde 0xa241ae80cb01ae) (w 0x100c2b384830da6 0x5a411b813b07da 0x189c10685710a52 0x3e14886ef0ada)) (q (w 0x5400180d90015 0x12c23c87a28017 0x2c0fe812308ca 0xf42c982bd0342) (w 0x21c41cd80a105c6 0x15bc2a6800f001a 0xf5c2ff82370dde 0x4004860b0522)))) (q (q (w 0x184400980150302 0x2e0038003000a 0x363f380ad0041 0x34091828b0b25) (w 0xe840c083d70806 0x6fc060400d80fe 0x21c404d82e3007a 0xe8403f800d08a6)) (q (w 0x540c080090016 0xc00383d70026 0x80050c22 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h28 h44 h56 h58 h59 h64 h91 h114 h120 h122 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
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
  have u42 := (R (R (R Z4121 u60 60) u106 106) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have u62 := (R (R (R Z4165 u60 60) u124 124) u126 126)
  have good : Claims4 f s2297671 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1128,(R u62 (R u42 Z2348 42) 62),Z3922⟩,⟨Z186,(R u85 Z1481 85),(R u56 Z2666 56),Z186⟩,⟨Z565,Z1797,Z3300,Z565⟩,⟨Z816,Z2009,Z3653,Z816⟩⟩,⟨⟨(R u65 Z66 65),Z1182,Z2399,(R u65 Z66 65)⟩,⟨Z291,Z1540,(R u56 Z2813 56),Z291⟩,⟨Z612,(R Z1843 u44 44),Z3351,Z612⟩,⟨(R (R Z930 u81 81) u90 90),Z2055,Z3716,(R (R Z930 u81 81) u90 90)⟩⟩,⟨⟨(R u65 Z126 65),Z1219,(R (R Z2460 u44 44) u64 64),(R u65 Z126 65)⟩,⟨Z405,Z1606,(R (R u56 Z2884 56) u64 64),Z405⟩,⟨Z697,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3488,Z697⟩,⟨Z992,(R (R Z2194 u44 44) u59 59),Z3769,Z992⟩⟩,⟨⟨Z161,(R u91 Z1372 91),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z161⟩,⟨(R (R Z511 u90 90) u106 106),(R (R Z1735 u33 33) u50 50),(R (R u62 (R Z3180 u58 58) 62) u64 64),(R (R Z511 u90 90) u106 106)⟩,⟨(R u15 Z781 15),(R u37 Z1961 37),Z3566,(R u15 Z781 15)⟩,⟨(R u85 Z1066 85),(R u37 Z2287 37),Z3861,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1133 21),(R (R Z2380 u106 106) u126 126),(R (R Z4031 u60 60) u124 124)⟩,⟨Z247,(R u62 Z1504 62),Z2683,Z247⟩,⟨(R (R Z589 u28 28) u44 44),Z1808,Z3317,(R (R Z589 u28 28) u44 44)⟩,⟨Z820,(R u56 Z2023 56),Z3660,Z820⟩⟩,⟨⟨Z87,(R u56 Z1191 56),Z2409,Z87⟩,⟨(R u15 Z308 15),(R u15 Z1556 15),Z2849,(R u15 Z308 15)⟩,⟨Z616,Z1849,Z3395,Z616⟩,⟨Z946,(R u57 (R u42 Z2074 42) 57),Z3722,Z946⟩⟩,⟨⟨Z139,(R Z1230 u120 120),Z2466,Z139⟩,⟨(R u42 Z463 42),(R (R Z1631 u28 28) u64 64),(R u57 Z2925 57),(R u42 Z463 42)⟩,⟨Z723,(R u37 Z1911 37),Z3508,Z723⟩,⟨(R Z1015 u28 28),(R Z2218 u105 105),Z3787,(R Z1015 u28 28)⟩⟩,⟨⟨Z174,(R u91 (R Z1388 u89 89) 91),(R Z2615 u59 59),Z174⟩,⟨(R u15 Z517 15),(R (R Z1760 u97 97) u106 106),(R (R Z3232 u59 59) u64 64),(R u15 Z517 15)⟩,⟨(R u15 Z785 15),(R u37 Z1972 37),Z3613,(R u15 Z785 15)⟩,⟨(R u21 Z1078 21),(R u101 Z2317 101),Z3875,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1157 85),Z2387,(R (R Z4138 u60 60) u124 124)⟩,⟨(R Z270 u5 5),(R u62 (R u26 Z1513 26) 62),(R u62 (R u56 Z2767 56) 62),(R Z270 u5 5)⟩,⟨Z595,(R Z1814 u97 97),Z3325,Z595⟩,⟨(R u26 Z894 26),(R u56 Z2030 56),Z3670,(R u26 Z894 26)⟩⟩,⟨⟨(R u1 Z92 1),(R u56 Z1197 56),Z2416,(R u1 Z92 1)⟩,⟨Z359,(R u15 Z1573 15),(R (R Z2855 u117 117) u120 120),Z359⟩,⟨(R u15 Z622 15),Z1866,Z3433,(R u15 Z622 15)⟩,⟨(R u91 Z970 91),(R (R (R u42 Z2138 42) u44 44) u58 58),Z3756,(R u91 Z970 91)⟩⟩,⟨⟨Z149,(R u26 Z1293 26),Z2478,Z149⟩,⟨(R u42 Z474 42),Z1653,(R (R (R u57 Z2929 57) u58 58) u59 59),(R u42 Z474 42)⟩,⟨(R u15 Z734 15),(R u101 Z1934 101),Z3515,(R u15 Z734 15)⟩,⟨Z1037,Z2254,Z3827,Z1037⟩⟩,⟨⟨Z178,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z2641 u113 113) u123 123),Z178⟩,⟨(R u15 Z530 15),Z1772,Z3245,(R u15 Z530 15)⟩,⟨Z792,(R u101 Z1986 101),Z3617,Z792⟩,⟨(R u85 Z1104 85),(R u62 Z2332 62),Z3880,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1167 85),(R u15 Z2392 15),(R u1 Z45 1)⟩,⟨Z287,(R u62 (R u26 Z1518 26) 62),(R (R (R Z2803 u117 117) u120 120) u126 126),Z287⟩,⟨Z606,Z1822,Z3333,Z606⟩,⟨Z921,Z2046,Z3708,Z921⟩⟩,⟨⟨(R u65 Z115 65),(R u56 Z1202 56),(R (R Z2456 u44 44) u64 64),(R u65 Z115 65)⟩,⟨Z400,(R u91 Z1586 91),(R u56 Z2863 56),Z400⟩,⟨(R (R Z670 u69 69) u79 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3439,(R (R Z670 u69 69) u79 79)⟩,⟨(R u91 Z982 91),(R (R (R u42 Z2143 42) u44 44) u58 58),Z3761,(R u91 Z982 91)⟩⟩,⟨⟨Z156,(R (R (R u26 Z1311 26) u28 28) u58 58),Z2484,Z156⟩,⟨Z486,Z1658,(R u57 Z3117 57),Z486⟩,⟨Z777,(R u101 Z1941 101),Z3525,Z777⟩,⟨Z1041,(R (R Z2270 u106 106) u124 124),Z3832,Z1041⟩⟩,⟨⟨Z182,Z1437,Z2647,Z182⟩,⟨Z547,Z1782,(R (R Z3259 u123 123) u125 125),Z547⟩,⟨Z796,(R u101 Z1996 101),Z3632,Z796⟩,⟨(R u85 Z1108 85),(R u42 Z2342 42),Z3884,(R u85 Z1108 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1129,Z2359,Z3925⟩,⟨Z187,(R (R Z1496 u89 89) u125 125),(R (R Z2671 u50 50) u60 60),Z187⟩,⟨(R Z586 u28 28),Z1799,(R (R (R Z3311 u120 120) u124 124) u126 126),(R Z586 u28 28)⟩,⟨Z817,Z2011,Z3654,Z817⟩⟩,⟨⟨(R u65 Z67 65),Z1188,(R u15 Z2400 15),(R u65 Z67 65)⟩,⟨Z293,(R (R Z1548 u90 90) u126 126),(R u56 Z2814 56),Z293⟩,⟨Z613,(R Z1844 u44 44),Z3372,Z613⟩,⟨Z936,(R Z2058 u120 120),Z3718,Z936⟩⟩,⟨⟨(R u65 Z127 65),Z1220,(R (R Z2461 u44 44) u64 64),(R u65 Z127 65)⟩,⟨(R (R Z455 u89 89) u105 105),(R (R Z1628 u28 28) u64 64),(R (R u56 Z2885 56) u64 64),(R (R Z455 u89 89) u105 105)⟩,⟨Z715,Z1905,Z3491,Z715⟩,⟨(R Z1010 u28 28),(R (R Z2195 u44 44) u59 59),Z3773,(R Z1010 u28 28)⟩⟩,⟨⟨Z164,(R u91 Z1373 91),(R u122 (R u114 Z2581 114) 122),Z164⟩,⟨Z512,(R u114 Z1750 114),(R (R u62 (R Z3181 u58 58) 62) u64 64),Z512⟩,⟨(R u15 Z782 15),(R u37 Z1969 37),Z3569,(R u15 Z782 15)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z2291 37),Z3866,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1140 21),Z2382,(R (R Z4076 u60 60) u124 124)⟩,⟨Z258,(R u26 Z1506 26),(R u114 Z2689 114),Z258⟩,⟨(R (R Z590 u28 28) u44 44),Z1811,Z3318,(R (R Z590 u28 28) u44 44)⟩,⟨Z821,(R u56 Z2025 56),Z3661,Z821⟩⟩,⟨⟨Z88,(R u56 Z1192 56),Z2411,Z88⟩,⟨(R u15 Z309 15),(R u15 Z1561 15),Z2850,(R u15 Z309 15)⟩,⟨Z617,Z1853,Z3397,Z617⟩,⟨(R (R Z957 u17 17) u27 27),(R u57 Z2076 57),Z3724,(R (R Z957 u17 17) u27 27)⟩⟩,⟨⟨Z141,(R Z1231 u120 120),Z2467,Z141⟩,⟨(R u42 (R u26 Z469 26) 42),(R (R Z1632 u28 28) u64 64),(R u57 Z2926 57),(R u42 (R u26 Z469 26) 42)⟩,⟨(R u15 Z725 15),(R u37 Z1915 37),Z3509,(R u15 Z725 15)⟩,⟨Z1018,(R (R Z2219 u105 105) u123 123),Z3789,Z1018⟩⟩,⟨⟨Z175,(R (R u91 (R Z1389 u89 89) 91) u123 123),(R Z2616 u59 59),Z175⟩,⟨(R u15 Z519 15),Z1765,(R (R Z3233 u59 59) u64 64),(R u15 Z519 15)⟩,⟨(R u15 Z786 15),(R u37 Z1974 37),Z3614,(R u15 Z786 15)⟩,⟨(R u21 Z1082 21),(R (R Z2325 u105 105) u125 125),Z3876,(R u21 Z1082 21)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u85 Z1158 85),Z2388,(R (R Z4151 u60 60) u124 124)⟩,⟨(R Z272 u5 5),(R u62 Z1515 62),(R u62 (R u56 Z2768 56) 62),(R Z272 u5 5)⟩,⟨Z600,(R Z1815 u97 97),Z3327,Z600⟩,⟨(R u26 Z897 26),(R u56 Z2031 56),Z3680,(R u26 Z897 26)⟩⟩,⟨⟨(R u1 Z102 1),Z1199,Z2420,(R u1 Z102 1)⟩,⟨Z374,(R u91 Z1580 91),(R (R Z2856 u117 117) u120 120),Z374⟩,⟨Z650,Z1868,Z3434,Z650⟩,⟨(R u91 Z971 91),(R (R (R u42 Z2140 42) u44 44) u58 58),Z3758,(R u91 Z971 91)⟩⟩,⟨⟨Z150,(R u26 Z1294 26),Z2480,Z150⟩,⟨(R u42 (R u26 Z475 26) 42),Z1655,(R u62 (R u57 Z3106 57) 62),(R u42 (R u26 Z475 26) 42)⟩,⟨(R u15 Z736 15),(R u101 Z1936 101),Z3517,(R u15 Z736 15)⟩,⟨Z1038,Z2256,Z3829,Z1038⟩⟩,⟨⟨Z179,(R u91 Z1425 91),(R (R Z2642 u113 113) u123 123),Z179⟩,⟨(R u91 Z541 91),Z1773,Z3246,(R u91 Z541 91)⟩,⟨Z793,(R u101 Z1987 101),Z3618,Z793⟩,⟨(R u85 Z1105 85),(R u62 (R u42 Z2335 42) 62),Z3881,(R u85 Z1105 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1168 85),Z2394,(R u65 Z62 65)⟩,⟨Z288,(R u62 (R u26 Z1519 26) 62),Z2806,Z288⟩,⟨Z607,Z1830,Z3337,Z607⟩,⟨(R u114 Z922 114),Z2048,Z3710,(R u114 Z922 114)⟩⟩,⟨⟨(R u65 Z116 65),Z1203,(R Z2457 u44 44),(R u65 Z116 65)⟩,⟨Z401,Z1588,(R u56 Z2875 56),Z401⟩,⟨Z671,(R u101 Z1889 101),Z3454,Z671⟩,⟨(R Z985 u81 81),Z2170,Z3762,(R Z985 u81 81)⟩⟩,⟨⟨Z158,(R (R (R u26 Z1312 26) u28 28) u58 58),Z2485,Z158⟩,⟨Z496,Z1712,(R u57 Z3118 57),Z496⟩,⟨(R u15 Z778 15),Z1957,Z3545,(R u15 Z778 15)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z2273 u106 106) u124 124),Z3833,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z183,(R (R Z1446 u90 90) u124 124),(R u56 Z2653 56),Z183⟩,⟨(R u91 Z548 91),Z1784,(R (R Z3260 u123 123) u125 125),(R u91 Z548 91)⟩,⟨Z797,(R u101 Z1997 101),Z3641,Z797⟩,⟨(R u85 Z1109 85),(R u62 Z2343 62),Z3885,(R u85 Z1109 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1130 21),Z2370,(R (R Z3937 u60 60) u124 124)⟩,⟨Z189,Z1500,(R u114 Z2676 114),Z189⟩,⟨(R Z587 u44 44),Z1800,(R (R (R Z3312 u120 120) u124 124) u126 126),(R Z587 u44 44)⟩,⟨Z818,(R u56 Z2017 56),Z3656,Z818⟩⟩,⟨⟨(R u65 Z68 65),(R u56 Z1189 56),(R u15 Z2401 15),(R u65 Z68 65)⟩,⟨(R Z298 u69 69),(R (R Z1551 u90 90) u126 126),(R u56 Z2815 56),(R Z298 u69 69)⟩,⟨Z614,Z1845,Z3375,Z614⟩,⟨Z942,(R u57 (R u42 Z2067 42) 57),Z3719,Z942⟩⟩,⟨⟨(R u65 Z129 65),Z1222,Z2462,(R u65 Z129 65)⟩,⟨Z459,(R (R Z1629 u28 28) u64 64),(R u57 Z2923 57),Z459⟩,⟨Z718,(R u37 Z1907 37),Z3501,Z718⟩,⟨(R Z1013 u28 28),(R Z2196 u59 59),Z3784,(R Z1013 u28 28)⟩⟩,⟨⟨Z172,(R u91 Z1375 91),(R u114 (R Z2590 u113 113) 114),Z172⟩,⟨(R u15 Z513 15),Z1751,(R (R u62 (R Z3184 u58 58) 62) u64 64),(R u15 Z513 15)⟩,⟨(R u15 Z783 15),(R u37 Z1970 37),Z3570,(R u15 Z783 15)⟩,⟨Z1076,Z2299,Z3873,Z1076⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1142 21),Z2383,(R (R Z4111 u60 60) u124 124)⟩,⟨Z261,(R u62 (R u26 Z1507 26) 62),(R (R Z2698 u120 120) u124 124),Z261⟩,⟨(R (R Z591 u28 28) u44 44),(R Z1812 u97 97),Z3321,(R (R Z591 u28 28) u44 44)⟩,⟨Z822,(R u56 Z2028 56),Z3665,Z822⟩⟩,⟨⟨(R u1 Z90 1),Z1194,Z2413,(R u1 Z90 1)⟩,⟨Z333,(R u15 Z1563 15),Z2851,Z333⟩,⟨Z618,Z1854,Z3399,Z618⟩,⟨(R (R Z962 u17 17) u27 27),(R u57 Z2080 57),Z3733,(R (R Z962 u17 17) u27 27)⟩⟩,⟨⟨Z146,(R u57 (R u26 Z1242 26) 57),Z2469,Z146⟩,⟨(R u26 Z471 26),Z1636,(R u57 Z2927 57),(R u26 Z471 26)⟩,⟨(R u15 Z730 15),(R u101 Z1932 101),Z3510,(R u15 Z730 15)⟩,⟨Z1025,(R (R Z2220 u105 105) u123 123),Z3795,Z1025⟩⟩,⟨⟨Z176,(R (R u91 (R Z1390 u89 89) 91) u123 123),(R Z2618 u59 59),Z176⟩,⟨Z521,Z1770,(R (R Z3234 u59 59) u64 64),Z521⟩,⟨(R u15 Z787 15),Z1983,Z3615,(R u15 Z787 15)⟩,⟨(R u21 Z1085 21),Z2329,Z3878,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u85 Z1159 85),(R u15 Z2389 15),(R (R Z4166 u60 60) u124 124)⟩,⟨Z284,(R u62 Z1516 62),(R u56 Z2769 56),Z284⟩,⟨Z602,(R Z1817 u97 97),Z3328,Z602⟩,⟨(R u26 Z900 26),Z2042,Z3684,(R u26 Z900 26)⟩⟩,⟨⟨(R u1 Z103 1),(R u56 Z1200 56),Z2425,(R u1 Z103 1)⟩,⟨Z378,Z1583,(R u56 Z2860 56),Z378⟩,⟨Z651,Z1869,Z3436,Z651⟩,⟨Z972,(R (R (R u42 Z2141 42) u44 44) u58 58),Z3759,Z972⟩⟩,⟨⟨Z151,(R u26 Z1305 26),Z2482,Z151⟩,⟨(R u42 (R u26 Z478 26) 42),Z1656,(R u62 (R u57 Z3111 57) 62),(R u42 (R u26 Z478 26) 42)⟩,⟨(R u15 Z737 15),(R u101 Z1938 101),Z3521,(R u15 Z737 15)⟩,⟨Z1039,Z2258,Z3830,Z1039⟩⟩,⟨⟨Z180,(R u91 Z1426 91),(R (R Z2644 u113 113) u123 123),Z180⟩,⟨Z542,Z1774,Z3257,Z542⟩,⟨Z794,(R u101 Z1988 101),Z3619,Z794⟩,⟨(R u85 Z1106 85),(R u42 Z2340 42),Z3882,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1170 85),(R u15 Z2395 15),(R u65 Z63 65)⟩,⟨Z289,(R u62 Z1520 62),(R u56 Z2811 56),Z289⟩,⟨Z610,(R Z1839 u44 44),Z3339,Z610⟩,⟨(R u114 Z925 114),Z2050,Z3713,(R u114 Z925 114)⟩⟩,⟨⟨(R u65 Z117 65),Z1213,(R (R Z2458 u44 44) u64 64),(R u65 Z117 65)⟩,⟨Z403,(R u91 Z1592 91),(R (R u56 Z2880 56) u64 64),Z403⟩,⟨Z688,(R u101 Z1891 101),Z3456,Z688⟩,⟨Z989,(R (R Z2191 u44 44) u59 59),Z3763,Z989⟩⟩,⟨⟨Z159,(R (R u26 Z1313 26) u58 58),Z2486,Z159⟩,⟨(R (R Z508 u90 90) u106 106),(R u42 Z1723 42),(R u62 Z3178 62),(R (R Z508 u90 90) u106 106)⟩,⟨(R u15 Z779 15),Z1958,Z3563,(R u15 Z779 15)⟩,⟨(R u85 Z1060 85),Z2276,Z3835,(R u85 Z1060 85)⟩⟩,⟨⟨Z184,Z1470,(R u56 Z2654 56),Z184⟩,⟨(R u91 Z554 91),(R Z1788 u33 33),(R Z3261 u125 125),(R u91 Z554 91)⟩,⟨Z814,(R u101 Z1999 101),Z3645,Z814⟩,⟨(R u85 Z1111 85),(R u62 Z2345 62),Z3886,(R u85 Z1111 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u21 Z1131 21),(R (R Z2376 u106 106) u126 126),(R (R Z3958 u60 60) u124 124)⟩,⟨Z190,(R u26 Z1501 26),(R u114 Z2677 114),Z190⟩,⟨(R (R Z588 u28 28) u44 44),Z1801,(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R Z588 u28 28) u44 44)⟩,⟨Z819,(R u56 Z2019 56),Z3658,Z819⟩⟩,⟨⟨(R u65 Z70 65),Z1190,(R u15 Z2402 15),(R u65 Z70 65)⟩,⟨Z300,Z1553,(R u56 Z2816 56),Z300⟩,⟨Z615,Z1848,Z3380,Z615⟩,⟨Z943,(R u57 (R u42 Z2070 42) 57),Z3721,Z943⟩⟩,⟨⟨(R u65 Z130 65),Z1225,Z2464,(R u65 Z130 65)⟩,⟨(R u26 Z462 26),(R Z1630 u64 64),(R u57 Z2924 57),(R u26 Z462 26)⟩,⟨Z719,(R u37 Z1910 37),Z3505,Z719⟩,⟨(R Z1014 u28 28),(R (R Z2217 u105 105) u123 123),Z3786,(R Z1014 u28 28)⟩⟩,⟨⟨Z173,(R u91 Z1384 91),Z2594,Z173⟩,⟨Z516,(R u114 Z1754 114),Z3211,Z516⟩,⟨(R u15 Z784 15),(R u37 Z1971 37),Z3589,(R u15 Z784 15)⟩,⟨(R u21 Z1077 21),(R u101 Z2311 101),Z3874,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1144 21),(R u15 Z2386 15),(R (R Z4130 u60 60) u124 124)⟩,⟨Z262,(R u26 Z1511 26),Z2753,Z262⟩,⟨Z594,(R Z1813 u97 97),Z3322,Z594⟩,⟨Z883,Z2029,Z3668,Z883⟩⟩,⟨⟨(R u1 Z91 1),(R u56 Z1195 56),Z2414,(R u1 Z91 1)⟩,⟨(R (R Z352 u69 69) u79 79),(R u15 Z1569 15),(R (R Z2853 u117 117) u120 120),(R (R Z352 u69 69) u79 79)⟩,⟨(R u15 Z621 15),Z1865,Z3432,(R u15 Z621 15)⟩,⟨(R u91 Z967 91),(R u42 Z2135 42),Z3737,(R u91 Z967 91)⟩⟩,⟨⟨Z147,(R u57 (R u26 Z1245 26) 57),Z2473,Z147⟩,⟨(R u26 Z473 26),Z1641,(R u57 Z2928 57),(R u26 Z473 26)⟩,⟨(R u15 Z731 15),(R u101 Z1933 101),Z3512,(R u15 Z731 15)⟩,⟨Z1036,(R (R Z2222 u105 105) u123 123),Z3826,Z1036⟩⟩,⟨⟨Z177,(R (R u91 (R Z1391 u89 89) 91) u123 123),(R Z2619 u59 59),Z177⟩,⟨(R u15 Z525 15),Z1771,(R (R Z3236 u59 59) u64 64),(R u15 Z525 15)⟩,⟨Z790,(R u101 Z1985 101),Z3616,Z790⟩,⟨(R u85 Z1103 85),(R u42 Z2330 42),Z3879,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1166 85),(R u15 Z2391 15),(R u1 Z43 1)⟩,⟨Z285,(R u26 Z1517 26),(R u114 Z2798 114),Z285⟩,⟨Z603,Z1818,Z3331,Z603⟩,⟨(R (R Z906 u17 17) u50 50),Z2044,Z3707,(R (R Z906 u17 17) u50 50)⟩⟩,⟨⟨(R u1 Z104 1),(R u56 Z1201 56),Z2435,(R u1 Z104 1)⟩,⟨Z379,(R u91 Z1584 91),(R u56 Z2862 56),Z379⟩,⟨Z654,Z1870,Z3437,Z654⟩,⟨(R u91 Z980 91),(R (R u42 Z2142 42) u58 58),Z3760,(R u91 Z980 91)⟩⟩,⟨⟨Z155,(R (R (R u26 Z1310 26) u28 28) u58 58),Z2483,Z155⟩,⟨(R u42 (R u26 Z479 26) 42),Z1657,(R u62 (R u57 Z3112 57) 62),(R u42 (R u26 Z479 26) 42)⟩,⟨(R u15 Z743 15),(R u101 Z1940 101),Z3524,(R u15 Z743 15)⟩,⟨Z1040,Z2267,Z3831,Z1040⟩⟩,⟨⟨Z181,(R u91 Z1428 91),(R (R Z2646 u113 113) u123 123),Z181⟩,⟨(R u91 Z546 91),Z1775,(R (R Z3258 u123 123) u125 125),(R u91 Z546 91)⟩,⟨Z795,(R u101 Z1995 101),Z3620,Z795⟩,⟨(R u85 Z1107 85),(R u62 (R u42 Z2341 42) 62),Z3883,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u85 Z1171 85),(R u15 Z2398 15),(R u65 Z65 65)⟩,⟨Z290,Z1529,(R u56 Z2812 56),Z290⟩,⟨Z611,(R Z1842 u44 44),Z3341,Z611⟩,⟨(R u114 Z928 114),Z2052,Z3715,(R u114 Z928 114)⟩⟩,⟨⟨(R u65 Z118 65),Z1216,(R Z2459 u64 64),(R u65 Z118 65)⟩,⟨Z404,(R u91 Z1597 91),(R (R u56 Z2881 56) u64 64),Z404⟩,⟨Z694,(R u101 Z1895 101),Z3458,Z694⟩,⟨Z990,(R (R Z2193 u44 44) u59 59),Z3764,Z990⟩⟩,⟨⟨Z160,(R (R (R u26 Z1314 26) u28 28) u58 58),Z2487,Z160⟩,⟨(R (R Z510 u90 90) u106 106),(R u42 Z1727 42),(R (R u62 (R Z3179 u58 58) 62) u64 64),(R (R Z510 u90 90) u106 106)⟩,⟨(R u15 Z780 15),(R u37 Z1959 37),Z3564,(R u15 Z780 15)⟩,⟨(R u85 Z1062 85),(R u37 Z2278 37),Z3854,(R u85 Z1062 85)⟩⟩,⟨⟨Z185,(R u85 Z1475 85),Z2657,Z185⟩,⟨(R u91 Z558 91),Z1796,(R (R Z3263 u123 123) u125 125),(R u91 Z558 91)⟩,⟨Z815,(R u101 Z2000 101),Z3652,Z815⟩,⟨(R u85 Z1112 85),(R u62 (R u42 Z2346 42) 62),(R (R Z3915 u60 60) u124 124),(R u85 Z1112 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
