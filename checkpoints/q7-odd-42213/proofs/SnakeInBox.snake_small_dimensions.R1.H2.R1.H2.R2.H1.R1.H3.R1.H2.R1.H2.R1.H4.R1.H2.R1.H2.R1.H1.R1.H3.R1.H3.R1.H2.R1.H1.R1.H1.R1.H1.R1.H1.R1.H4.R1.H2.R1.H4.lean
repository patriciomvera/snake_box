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
private def s2533235 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10201530392) (lf 57349) (lf 57349)) (lf 106113677893777) (lf 918844288368394372) (lf 9445746397716005191888)) (node (node (lf 40134926016521) (lf 548916) (lf 40134926016521) (lf 40134926016521)) (lf 483375) (lf 1794255) (lf 69826438291503)) (node (node (lf 5570224147) (lf 15772336214) (lf 5570224147) (lf 5570224147)) (lf 4362477609) (lf 123709085556881) (lf 3260675)) (node (lf 119309428007049) (lf 68723570745373) (lf 68725987057749) (lf 3162443))) (node (node (node (lf 1089541) (lf 15771861020) (lf 1089541) (lf 1089541)) (lf 29139809902597) (lf 127008023060679) (lf 495453140528185382)) (node (node (lf 110512261111941) (lf 117660629778496) (lf 110512261111941) (lf 110512261111941)) (lf 4094042157) (lf 15906513101) (lf 495455339618631728)) (node (node (lf 46732801155093) (lf 1925240) (lf 46732801155093) (lf 46732801155093)) (lf 33538661834789) (lf 50583239802900) (lf 3277077)) (node (lf 51131384569877) (lf 12953575611) (lf 123160135041180) (lf 3228003))) (node (node (node (lf 13221798021) (lf 688163) (lf 13221798021) (lf 13221798021)) (lf 11342766215) (lf 44535120437257) (lf 57731273269289)) (node (node (lf 112711552868493) (lf 15435874371) (lf 112711552868493) (lf 112711552868493)) (lf 8707709976289488437388) (lf 4058707078566841466894) (lf 114248139091603012690067514)) (node (lf 47830433718279) (lf 12752044182) (lf 122060287959190) (lf 3309863)) (node (lf 6375612439) (lf 35738289045536) (lf 8523604055) (lf 85771570872336))) (node (node (node (lf 13355835527) (lf 17046986878) (lf 13355835527) (lf 13355835527)) (lf 101716705222823) (lf 7969930299079227113608) (lf 1958123)) (node (node (lf 44533509398537) (lf 13422649416) (lf 44533509398537) (lf 44533509398537)) (lf 16040452263) (lf 5436465169) (lf 141304358887615)) (node (lf 18143619751945) (lf 1548349) (lf 6376087635) (lf 3244349)) (node (lf 6509830161) (lf 1597507) (lf 53332622934096) (lf 139647641436176)))) (node (node (node (node (lf 548871) (lf 10940022812) (lf 548871) (lf 548871)) (lf 123705863905425) (lf 43435608825863) (lf 9445746397715736690848)) (node (node (lf 79791760605864921497911300) (lf 14362001460) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1433773) (lf 1053962173398220994) (lf 131407143362735)) (node (node (lf 84672462880915) (lf 126458870415456) (lf 84672462880915) (lf 84672462880915)) (lf 106114751783081) (lf 941365585509941392) (lf 3350935)) (node (lf 7969822186296669536392) (lf 106115557073053) (lf 68725718556749) (lf 3293515))) (node (node (node (lf 2483134469) (lf 11274616867) (lf 2483134469) (lf 2483134469)) (lf 11611218085) (lf 118211393151111) (lf 131407143297191)) (node (node (lf 110512261243017) (lf 15772155968) (lf 110512261243017) (lf 110512261243017)) (lf 7315234853) (lf 15906480269) (lf 1007699)) (node (node (lf 83417800140907063963435012) (lf 17047576702) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 32988906012708) (lf 1761367) (lf 3326235)) (node (lf 103914386137229) (lf 140200686117039) (lf 6510338139) (lf 3309933))) (node (node (node (lf 2617319431) (lf 15033172003) (lf 2617319431) (lf 2617319431)) (lf 15503515783) (lf 468418346611163144) (lf 66527500509225)) (node (node (lf 918828891648401540) (lf 1597547) (lf 918828891648401540) (lf 918828891648401540)) (lf 3288719375) (lf 14027448463) (lf 68727664902236)) (node (lf 10268893331) (lf 106115288604825) (lf 123709622509721) (lf 3244331)) (node (lf 279240770828025870) (lf 106115691389105) (lf 140202833862875) (lf 9664102416))) (node (node (node (lf 7305658333200028598407) (lf 13087604776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 128104447402121) (lf 8560262142083443753096) (lf 7315497005)) (node (node (lf 2951695242168969052168) (lf 139651399532616) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 35737416622121) (lf 53331750395921) (lf 140754602934462)) (node (lf 17593863946248) (lf 33539064504349) (lf 4501428942933745877018) (lf 3211583)) (node (lf 53328528777241) (lf 811075) (lf 53332488618016) (lf 92369177608216)))) (node (node (node (node (lf 1335429) (lf 10469531676) (lf 1335429) (lf 1335429)) (lf 303139) (lf 56630687948871) (lf 129757942939812)) (node (node (lf 92919001325703) (lf 1925172) (lf 92919001325703) (lf 92919001325703)) (lf 1433763) (lf 7315529805) (lf 7449976937)) (node (node (lf 46730922074131) (lf 15033401440) (lf 46730922074131) (lf 46730922074131)) (lf 97318390276241) (lf 5704933395) (lf 3293449)) (node (lf 120407060603027) (lf 4362592315) (lf 105180088500219139439820828) (lf 3342673))) (node (node (node (lf 9463472261) (lf 12885426211) (lf 9463472261) (lf 9463472261)) (lf 1368103) (lf 8486430125394151096454) (lf 1071984270166769830)) (node (node (lf 9887797112474236461060) (lf 13422362691) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 12685025453) (lf 6376005711) (lf 679987)) (node (lf 86321931657349) (lf 32988905898004) (lf 47834259308566) (lf 3195173)) (node (lf 8117414157133615939724) (lf 35738356260913) (lf 69825498701903) (lf 3309935))) (node (node (node (lf 4764917767) (lf 1925155) (lf 4764917767) (lf 4764917767)) (lf 26940786663433) (lf 110514274869385) (lf 15638012073)) (node (node (lf 9961593105863934074886) (lf 1015875) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 7449468967) (lf 16040845519) (lf 68726725247036)) (node (lf 14429659287) (lf 4094124059) (lf 123159866687640) (lf 3178801)) (node (lf 1318945) (lf 141300197695665) (lf 140202699612375) (lf 109960827043856))) (node (node (node (lf 40133852209159) (lf 123156577386536) (lf 40133852209159) (lf 40133852209159)) (lf 6789194545579406164104) (lf 745551) (lf 1957999)) (node (node (lf 7674566190327676371080) (lf 876628) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4362477615) (lf 5436416017) (lf 17249059040)) (node (lf 119307280507017) (lf 35738221977629) (lf 122060556427418) (lf 3227973)) (node (lf 35736342700049) (lf 46734412161093) (lf 141302345490641) (lf 13087473688)))) (node (node (node (node (lf 1597575) (lf 117658213859356) (lf 1597575) (lf 1597575)) (lf 1351843) (lf 98531217785703672605851654) (lf 61029808136231)) (node (node (lf 92918464454789) (lf 12885450816) (lf 92918464454789) (lf 92918464454789)) (lf 1925307) (lf 7315628109) (lf 7315726385)) (node (node (lf 29139004497941) (lf 15436021862) (lf 29139004497941) (lf 29139004497941)) (lf 797232803100295312) (lf 51132995624981) (lf 3211535)) (node (lf 33537051025429) (lf 8523358271) (lf 123709890863261) (lf 3342685))) (node (node (node (lf 10000375941) (lf 1335363) (lf 10000375941) (lf 10000375941)) (lf 10846892702916925472774) (lf 44535120453701) (lf 7047274569)) (node (node (lf 95117487743109) (lf 14362001475) (lf 95117487743109) (lf 95117487743109)) (lf 11611185293) (lf 7449731143) (lf 8389615675)) (node (lf 1677910035) (lf 104465954029718) (lf 119311441649815) (lf 3326245)) (node (lf 4228128795) (lf 292768064666468384) (lf 6376087639) (lf 3277179))) (node (node (node (lf 11208302727) (lf 1335416) (lf 11208302727) (lf 11208302727)) (lf 468400752277372936) (lf 114912455598217) (lf 909419)) (node (node (lf 26939175854089) (lf 13422461000) (lf 26939175854089) (lf 26939175854089)) (lf 11879702671) (lf 1712209) (lf 69827176546366)) (node (lf 1253401) (lf 8254873627) (lf 6376104027) (lf 3227955)) (node (lf 2214797329) (lf 9445602264933595545760) (lf 1843297) (lf 126453501706256))) (node (node (node (lf 40133852209157) (lf 11275272232) (lf 40133852209157) (lf 40133852209157)) (lf 8560118009301034123400) (lf 1679555) (lf 8523735119)) (node (node (lf 1204243) (lf 17046683732) (lf 1204243) (lf 1204243)) (lf 3288703017) (lf 114912858284177) (lf 3187075)) (node (lf 101715094446217) (lf 68723839311901) (lf 68725718605909) (lf 3211591)) (node (lf 87046201075363972785569808) (lf 13758963909) (lf 141302345474257) (lf 123155503644696))))) (node (node (node (node (node (lf 155653) (lf 10201563160) (lf 155653) (lf 155653)) (lf 123705863938193) (lf 1630279) (lf 8302034753247350751392)) (node (node (lf 40134926082057) (lf 1597492) (lf 40134926082057) (lf 40134926082057)) (lf 876591) (lf 1925327) (lf 110621361574202983892762670)) (node (node (lf 10134659219) (lf 14362280022) (lf 10134659219) (lf 10134659219)) (lf 3288670225) (lf 123709085524113) (lf 3293443)) (node (lf 6789122479188201341064) (lf 95507501207548606221221916) (lf 53332555767837) (lf 3195211))) (node (node (node (lf 1409359877) (lf 10469965852) (lf 1409359877) (lf 1409359877)) (lf 10773096719422698307588) (lf 118210990497927) (lf 131407277777095)) (node (node (lf 92919001391241) (lf 123158187999296) (lf 92919001391241) (lf 92919001391241)) (lf 7315267629) (lf 14832738501) (lf 60480119504944)) (node (node (lf 46731190509573) (lf 1015915) (lf 46731190509573) (lf 46731190509573)) (lf 33538661834773) (lf 46734747664404) (lf 3326229)) (node (lf 3394471143134332141588) (lf 140200686117051) (lf 1826911) (lf 3309923))) (node (node (node (lf 7231862348606289805445) (lf 1335380) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15503532199) (lf 57729259970569) (lf 8121032777)) (node (node (lf 95118293049477) (lf 15436636262) (lf 95118293049477) (lf 95118293049477)) (lf 1433647) (lf 14027448519) (lf 68727732019261)) (node (lf 5838659603) (lf 12953526441) (lf 118761685827734) (lf 3326247)) (node (lf 6375858209) (lf 35738154827808) (lf 8523604047) (lf 9663963152))) (node (node (node (lf 11208417415) (lf 11274715176) (lf 11208417415) (lf 11208417415)) (lf 97318121824393) (lf 8560226109437932765320) (lf 1941613)) (node (node (lf 1771031555610981269512) (lf 15772221512) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 16040583343) (lf 53331750395977) (lf 140203773386943)) (node (lf 144128933447761928) (lf 35738222026805) (lf 8255168603) (lf 3277117)) (node (lf 6510092321) (lf 565315) (lf 436900847076114464) (lf 85772107743256)))) (node (node (node (node (lf 9518817198302440767492) (lf 92369446043676) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123708011454617) (lf 56630687899719) (lf 9445746396616225063072)) (node (node (lf 84122371432583) (lf 15033172020) (lf 84122371432583) (lf 84122371432583)) (lf 1417379) (lf 1679437) (lf 1144045712696983758)) (node (node (lf 1220629) (lf 15033262176) (lf 1220629) (lf 1220629)) (lf 97318524493969) (lf 1008921229322190992) (lf 3178761)) (node (lf 7969822190145161576584) (lf 105565801365676) (lf 51132995575837) (lf 3342667))) (node (node (node (lf 2483200005) (lf 11275624488) (lf 2483200005) (lf 2483200005)) (lf 11342749829) (lf 127008023044231) (lf 130857454854342)) (node (node (lf 7379382255801213173892) (lf 12885884992) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7315365933) (lf 8707854109071898083468) (lf 1007667)) (node (node (lf 83418980732527781374738436) (lf 1015928) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 32988906012692) (lf 52232641372183) (lf 3244321)) (node (lf 121506572181645) (lf 17114325179) (lf 53332690001999) (lf 3342701))) (node (node (node (lf 4764803079) (lf 15033720928) (lf 4764803079) (lf 4764803079)) (lf 8486285992611741450374) (lf 468418346611146760) (lf 15638257865)) (node (node (lf 918828892453707908) (lf 1925315) (lf 918828892453707908) (lf 918828892453707908)) (lf 7449485359) (lf 14966972615) (lf 68727664902204)) (node (lf 118207768879251) (lf 105565532782744) (lf 119311441666201) (lf 3260715)) (node (lf 423355958903881742) (lf 106115691323553) (lf 123710025162959) (lf 105562780467216))) (node (node (node (lf 1122313) (lf 109962437656616) (lf 1122313) (lf 1122313)) (lf 101716705222821) (lf 647245) (lf 13429788191944845393964)) (node (node (lf 114910844559501) (lf 14362001492) (lf 114910844559501) (lf 114910844559501)) (lf 26941189333009) (lf 5436448785) (lf 1153061708313116862)) (node (lf 17593863929864) (lf 68723570860085) (lf 14967087323) (lf 3244351)) (node (lf 35736342732817) (lf 1614019) (lf 123710025212121) (lf 10200973336)))) (node (node (node (node (lf 1597573) (lf 13087506460) (lf 1597573) (lf 1597573)) (lf 319523) (lf 56630151012359) (lf 1892455)) (node (node (lf 110511187370119) (lf 983092) (lf 110511187370119) (lf 110511187370119)) (lf 1532079) (lf 6241755205) (lf 7449976913)) (node (node (lf 46731190509587) (lf 139653010145376) (lf 46731190509587) (lf 46731190509587)) (lf 106114751766673) (lf 6107619411) (lf 3244301)) (node (lf 120409073885339) (lf 69823350956091) (lf 105181121531399715726917660) (lf 3178845))) (node (node (node (lf 10000343173) (lf 12886237248) (lf 10000343173) (lf 10000343173)) (lf 25841275035655) (lf 8486466154191170060422) (lf 130857387475110)) (node (node (lf 9887797121270329483268) (lf 13423370312) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11879686285) (lf 7449747535) (lf 67076786634802)) (node (lf 83572884127876) (lf 12819308695) (lf 51682885550102) (lf 3227941)) (node (lf 8117414155484147122316) (lf 35738356260897) (lf 6510338127) (lf 3252619))) (node (node (node (lf 4765048839) (lf 1335403) (lf 4765048839) (lf 4765048839)) (lf 26940786647049) (lf 119311039013063) (lf 128108541313192)) (node (node (lf 113809185431687) (lf 1597564) (lf 113809185431687) (lf 113809185431687)) (lf 7449600047) (lf 14966972559) (lf 2089087)) (node (lf 14429642899) (lf 8254890043) (lf 119311374549144) (lf 3211569)) (node (lf 2214830105) (lf 141300197695649) (lf 140202699579599) (lf 9664364560))) (node (node (node (lf 40134925950983) (lf 126455112319016) (lf 40134925950983) (lf 40134925950983)) (lf 8560118009301034123428) (lf 876635) (lf 8523735143)) (node (node (lf 7674638256168252850316) (lf 1925204) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3288719377) (lf 6510223377) (lf 17249059008)) (node (lf 119309428007063) (lf 68723839311925) (lf 1810525) (lf 3260741)) (node (lf 53328528744465) (lf 46734143692805) (lf 141302345490593) (lf 109961363914776)))) (node (node (node (node (lf 1335443) (lf 123155772080156) (lf 1335443) (lf 1335443)) (lf 1368227) (lf 98531217821735768159698950) (lf 495453140528414790)) (node (node (lf 110510650499205) (lf 13087801408) (lf 110510650499205) (lf 110510650499205)) (lf 1053944579064430754) (lf 6241755149) (lf 7315529777)) (node (node (lf 46731190542357) (lf 15436054630) (lf 46731190542357) (lf 46731190542357)) (lf 3959857203) (lf 46734814781461) (lf 3244303)) (node (lf 51129237069845) (lf 8523341883) (lf 123160135155916) (lf 3211615))) (node (node (node (lf 11074117765) (lf 1597603) (lf 11074117765) (lf 11074117765)) (lf 10847144907794593103878) (lf 40136939708425) (lf 7047274537)) (node (node (lf 112709673787525) (lf 14362894422) (lf 112709673787525) (lf 112709673787525)) (lf 15906218149) (lf 5302181903) (lf 8523833435)) (node (lf 47830433718291) (lf 12752191654) (lf 122609976533143) (lf 3162407)) (node (lf 6375612443) (lf 35738289143856) (lf 8523604059) (lf 3309947))) (node (node (node (lf 13355786375) (lf 1015843) (lf 13355786375) (lf 13355786375)) (lf 468400752277356552) (lf 119310502109321) (lf 876643)) (node (node (lf 44531361898505) (lf 117661166649416) (lf 44531361898505) (lf 44531361898505)) (lf 16040468655) (lf 53331750412361) (lf 69827176415294)) (node (lf 18143619768341) (lf 4501284810151336230938) (lf 6241869907) (lf 3277107)) (node (lf 4362346521) (lf 9445602264933595480224) (lf 53332690051153) (lf 15771762704))) (node (node (node (lf 40134925950981) (lf 11275305000) (lf 40134925950981) (lf 40134925950981)) (lf 8560118009301034107016) (lf 1794253) (lf 8523735087)) (node (node (lf 1543675923) (lf 123159664394326) (lf 1543675923) (lf 1543675923)) (lf 35737416605713) (lf 123709085573265) (lf 3195139)) (node (lf 119307280490633) (lf 33538661785629) (lf 51133398294557) (lf 3227975)) (node (lf 88521223381137) (lf 112713432342661) (lf 123709890896033) (lf 126454038577176))))) (node (node (node (node (node (lf 548869) (lf 139648178307096) (lf 548869) (lf 548869)) (lf 123708011454621) (lf 47834058006599) (lf 9445746397716005191840)) (node (node (lf 79790579942186610048679940) (lf 13422362676) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 876603) (lf 1794243) (lf 140203773452495)) (node (node (lf 10403094675) (lf 14362312790) (lf 10403094675) (lf 10403094675)) (lf 4362477585) (lf 1008921229322191048) (lf 3318163)) (node (lf 7969714099905612644488) (lf 95509714830349899919622172) (lf 68725987057741) (lf 3244363))) (node (node (node (lf 2483101701) (lf 10469998620) (lf 2483101701) (lf 2483101701)) (lf 10773132750418740527108) (lf 127007083520135) (lf 131407277777063)) (node (node (lf 110511187435657) (lf 126456722931776) (lf 110511187435657) (lf 110511187435657)) (lf 4094009381) (lf 13758931085) (lf 59380607877168)) (node (node (lf 46732801187861) (lf 1925244) (lf 46732801187861) (lf 46732801187861)) (lf 29140480991253) (lf 414377900465750036) (lf 3293463)) (node (lf 3394471143134332092428) (lf 12953575599) (lf 53332690034775) (lf 3342691))) (node (node (node (lf 1105927) (lf 14362001443) (lf 1105927) (lf 1105927)) (lf 127004935774343) (lf 468418346611163204) (lf 8121032745)) (node (node (lf 112710479093893) (lf 876611) (lf 112710479093893) (lf 112710479093893)) (lf 3288719399) (lf 14966989007) (lf 68727731888189)) (node (lf 5838659591) (lf 12953526425) (lf 122060220711062) (lf 3162411)) (node (lf 4228079639) (lf 106115691421873) (lf 105785658228184424664186958) (lf 10939924496))) (node (node (node (lf 13355901063) (lf 105564391079976) (lf 13355901063) (lf 13355901063)) (lf 128104984289447) (lf 8560262138234951729288) (lf 8389501005)) (node (node (lf 2951695233922430500872) (lf 13422755912) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 16040452239) (lf 5436448841) (lf 140754603065566)) (node (lf 17593863946260) (lf 35738222026781) (lf 6376087579) (lf 3309885)) (node (lf 18143888220177) (lf 581699) (lf 53332622934048) (lf 10200834072)))) (node (node (node (node (lf 1106053) (lf 10469408796) (lf 1106053) (lf 1106053)) (lf 123708011454609) (lf 47833655336967) (lf 13060772241828601151522)) (node (node (lf 92918464454791) (lf 15435874356) (lf 92918464454791) (lf 92918464454791)) (lf 1532077) (lf 5436448837) (lf 1076488969238724782)) (node (node (lf 15944596496403) (lf 15772418144) (lf 15944596496403) (lf 15944596496403)) (lf 106114751783057) (lf 5839167571) (lf 3211529)) (node (lf 7969822190145161560200) (lf 103916332482716) (lf 68725718556701) (lf 3178833))) (node (node (node (lf 4630683653) (lf 426019) (lf 4630683653) (lf 4630683653)) (lf 11611185285) (lf 8486466157489772093634) (lf 130857454854310)) (node (node (lf 7379454313395251101828) (lf 12885917760) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3984766962290204639244) (lf 1695823) (lf 811091)) (node (node (lf 83418980840616371454885892) (lf 17046683768) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 29140413874196) (lf 51682885648454) (lf 3326241)) (node (lf 6936696433977169445004) (lf 17114325167) (lf 69825498701911) (lf 3162479))) (node (node (node (lf 4764852231) (lf 15435874339) (lf 4764852231) (lf 4764852231)) (lf 1384489) (lf 114912455614661) (lf 15638257833)) (node (node (lf 1140973575) (lf 983107) (lf 1140973575) (lf 1140973575)) (lf 4228243495) (lf 16040714439) (lf 68727664771132)) (node (lf 10268893319) (lf 4228358203) (lf 123709622395033) (lf 3309867)) (node (lf 423372451980984334) (lf 141300197744817) (lf 140202833862871) (lf 9664225296))) (node (node (node (lf 13745036271623) (lf 11274977320) (lf 13745036271623) (lf 13745036271623)) (lf 128105521225897) (lf 745549) (lf 15906480301)) (node (node (lf 114910844559497) (lf 15033172052) (lf 114910844559497) (lf 114910844559497)) (lf 3288719401) (lf 6510223433) (lf 140203706269886)) (node (lf 119307280507029) (lf 68723570860061) (lf 14832853147) (lf 3350935)) (node (lf 53328528777233) (lf 1630403) (lf 123710025179345) (lf 105563317338136)))) (node (node (node (node (lf 1204359) (lf 109961632350236) (lf 1204359) (lf 1204359)) (lf 417827) (lf 56630687883271) (lf 61029808365639)) (node (node (lf 110512261111943) (lf 1015860) (lf 110512261111943) (lf 110512261111943)) (lf 1925295) (lf 7315497029) (lf 7449976881)) (node (node (lf 46732801122323) (lf 15435915366) (lf 46732801122323) (lf 46732801122323)) (lf 106114751733905) (lf 5839151123) (lf 3293453)) (node (lf 119859250946194) (lf 4362592303) (lf 105181121517887267174711324) (lf 3277149))) (node (node (node (lf 11074084997) (lf 548899) (lf 11074084997) (lf 11074084997)) (lf 56628003282983) (lf 8486466157489704943750) (lf 1908841)) (node (node (lf 9887797121271134789636) (lf 688195) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 15906250925) (lf 5436465167) (lf 8523849851)) (node (lf 85771907383428) (lf 12416508055) (lf 122610110881991) (lf 3260709)) (node (lf 8117414157133615890572) (lf 35738356162593) (lf 8523620447) (lf 3187075))) (node (node (node (lf 9597689991) (lf 1925283) (lf 9597689991) (lf 9597689991)) (lf 468400752277372964) (lf 119310502125705) (lf 1925227)) (node (node (lf 113261375774854) (lf 17046683715) (lf 113261375774854) (lf 113261375774854)) (lf 4058562945784431820814) (lf 16040714383) (lf 69826438225983)) (node (lf 14429642887) (lf 4228341811) (lf 123159866572952) (lf 3244337)) (node (lf 4362346525) (lf 141300197630113) (lf 1008928926708973774) (lf 117657408552976))) (node (node (node (lf 13745036271621) (lf 11275165736) (lf 13745036271621) (lf 13745036271621)) (lf 8560081976655523119240) (lf 12175328519692063703106) (lf 7449927759)) (node (node (lf 7674638256168252850312) (lf 983124) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35737416605737) (lf 101553310987325458780586000) (lf 17248813248)) (node (lf 88520954912905) (lf 35738221912093) (lf 53332555817045) (lf 3293509)) (node (lf 53330676293657) (lf 11953832472922519257092) (lf 123709890961617) (lf 10201235480)))) (node (node (node (node (lf 1597587) (lf 126454307012636) (lf 1597587) (lf 1597587)) (lf 1351717) (lf 118211393167559) (lf 495453140528414758)) (node (node (lf 92919001325701) (lf 109964048269376) (lf 92919001325701) (lf 92919001325701)) (lf 1417261) (lf 14027432133) (lf 60480388137040)) (node (node (lf 29138736029701) (lf 139653412798566) (lf 29138736029701) (lf 29138736029701)) (lf 3557187603) (lf 51132995510293) (lf 3293455)) (node (lf 51129505521685) (lf 8523341871) (lf 123160135155868) (lf 3318163))) (node (node (node (lf 13221601413) (lf 13422362659) (lf 13221601413) (lf 13221601413)) (lf 11745435815) (lf 44535120453641) (lf 66527500755017)) (node (node (lf 95118293082253) (lf 15033172035) (lf 95118293082253) (lf 95118293082253)) (lf 15906349229) (lf 7449862223) (lf 8523833403)) (node (lf 1677910023) (lf 12752191638) (lf 122060287959238) (lf 3211559)) (node (lf 2214780943) (lf 35738289143840) (lf 69825364418639) (lf 3342715))) (node (node (node (lf 10134610055) (lf 1335420) (lf 10134610055) (lf 10134610055)) (lf 97318121824421) (lf 128107132035209) (lf 1007723)) (node (node (lf 26940249612297) (lf 123158724870216) (lf 26940249612297) (lf 26940249612297)) (lf 12819226791) (lf 5436465225) (lf 69826371108926)) (node (lf 13745439023113) (lf 12685107355) (lf 8255152219) (lf 3309875)) (node (lf 6509830169) (lf 9445602264933327044768) (lf 53332690051105) (lf 9664659472))) (node (node (node (lf 22541666230281) (lf 139649252048936) (lf 22541666230281) (lf 22541666230281)) (lf 385069) (lf 1925325) (lf 7449731119)) (node (node (lf 3422724115) (lf 126458199326806) (lf 3422724115) (lf 3422724115)) (lf 4362477613) (lf 123709085556937) (lf 3227907)) (node (lf 119309428007061) (lf 68723570810925) (lf 68725718605853) (lf 3293511)) (node (lf 106113677893785) (lf 13490495621) (lf 141302345441489) (lf 10201423896))))) (node (node (node (node (node (lf 155655) (lf 10469269532) (lf 155655) (lf 155655)) (lf 106113677861009) (lf 56630151028807) (lf 9445746397716005126304)) (node (node (lf 79791760533807327459983364) (lf 688180) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 10994736881380318609442) (lf 1925339) (lf 140203773452463)) (node (node (lf 10403111059) (lf 139652339056726) (lf 10403111059) (lf 10403111059)) (lf 91880723694654925561987088) (lf 8265082710607389065360) (lf 3326211)) (node (lf 7969822190145161576596) (lf 106115557187741) (lf 68725987057693) (lf 3260747))) (node (node (node (lf 4630585349) (lf 139648446742556) (lf 4630585349) (lf 4630585349)) (lf 95119098552453) (lf 127008023109831) (lf 128108608413863)) (node (node (lf 110512261177481) (lf 12885778496) (lf 110512261177481) (lf 110512261177481)) (lf 3020201997) (lf 14832738445) (lf 1007715)) (node (node (lf 46732801122309) (lf 17046683755) (lf 46732801122309) (lf 46732801122309)) (lf 33538661720085) (lf 50583239688212) (lf 3244315)) (node (lf 103914386186381) (lf 17114341567) (lf 69825498701915) (lf 3195245))) (node (node (node (lf 1543577607) (lf 14362632278) (lf 1543577607) (lf 1543577607)) (lf 15503581351) (lf 468414498119122952) (lf 7047028777)) (node (node (lf 112711552966797) (lf 1925187) (lf 112711552966797) (lf 112711552966797)) (lf 4228259887) (lf 16040730831) (lf 68726792364093)) (node (lf 10256777027746147745798) (lf 12416524441) (lf 123709622509769) (lf 3195179)) (node (lf 6375858199) (lf 141300197744829) (lf 123710025195735) (lf 92368640737296))) (node (node (node (lf 13356032135) (lf 11274838056) (lf 13356032135) (lf 13356032135)) (lf 101716168335497) (lf 8560262142083443769480) (lf 8389500973)) (node (node (lf 2951695242168969052172) (lf 13422788680) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 1450033) (lf 6510223437) (lf 140754603065534)) (node (lf 13745371906056) (lf 68723839311931) (lf 8255135771) (lf 3326269)) (node (lf 35736342732825) (lf 680003) (lf 53332622835744) (lf 10939990040)))) (node (node (node (node (lf 1204357) (lf 105563585773596) (lf 1204357) (lf 1204357)) (lf 1335331) (lf 56629748359175) (lf 1908933)) (node (node (lf 110510650499207) (lf 876596) (lf 110510650499207) (lf 110510650499207)) (lf 1925293) (lf 6241787981) (lf 1144045712696787118)) (node (node (lf 29138736029715) (lf 15033368672) (lf 29138736029715) (lf 29138736029715)) (lf 106114751766697) (lf 6107603027) (lf 3227913)) (node (lf 10404369013426366930962) (lf 1564735) (lf 68725718491165) (lf 3211601))) (node (node (node (lf 4630814725) (lf 1335348) (lf 4630814725) (lf 4630814725)) (lf 774711505958748292) (lf 7896134315035445444742) (lf 127558852591782)) (node (node (lf 7379454317793297612932) (lf 139650862661696) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 11879686309) (lf 5436465223) (lf 811059)) (node (node (lf 86321931657363) (lf 17046683772) (lf 86321931657363) (lf 86321931657363)) (lf 270245118056103956) (lf 51682885648406) (lf 3178789)) (node (lf 8117288054694580748428) (lf 1581121) (lf 6510338135) (lf 3285391))) (node (node (node (lf 2617434119) (lf 15436374118) (lf 2617434119) (lf 2617434119)) (lf 22542605918217) (lf 119310502125765) (lf 128108608430249)) (node (node (lf 3154255887) (lf 1597560) (lf 3154255887) (lf 3154255887)) (lf 3154436111) (lf 13893165199) (lf 563017030879117372)) (node (lf 118207768879239) (lf 4094124083) (lf 123159866687688) (lf 3326251)) (node (lf 423372451980951566) (lf 106115288670369) (lf 140202833862863) (lf 13087408144))) (node (node (node (lf 22541666164743) (lf 117659019165736) (lf 22541666164743) (lf 22541666164743)) (lf 128104984289417) (lf 876621) (lf 130307833036972)) (node (node (lf 6493974569610265067656) (lf 15435874388) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737416622097) (lf 53331750363153) (lf 141304358772929)) (node (lf 101715094462601) (lf 35738221977645) (lf 14967070875) (lf 3178821)) (node (lf 53330676293661) (lf 1613893) (lf 141302345490649) (lf 10201096216)))) (node (node (node (node (lf 1335431) (lf 10469670940) (lf 1335431) (lf 1335431)) (lf 811043) (lf 98530627489893313900199942) (lf 56631493189671)) (node (node (lf 84122371432581) (lf 17046683700) (lf 84122371432581) (lf 84122371432581)) (lf 1532067) (lf 5167947789) (lf 7449747505)) (node (node (lf 15944596496389) (lf 15772467302) (lf 15944596496389) (lf 15944596496389)) (lf 864788446912544936) (lf 51132995625029) (lf 3326221)) (node (lf 1286173) (lf 69823350956079) (lf 123709890977949) (lf 3293533))) (node (node (node (lf 13221568645) (lf 1597475) (lf 13221568645) (lf 13221568645)) (lf 56627600613383) (lf 1646665) (lf 8121032807)) (node (node (lf 86321394720901) (lf 1597524) (lf 86321394720901) (lf 86321394720901)) (lf 12684992677) (lf 6375989319) (lf 8389615707)) (node (lf 1237015) (lf 12819161239) (lf 122610110881943) (lf 3309861)) (node (lf 2214813719) (lf 35738221944865) (lf 69825364451415) (lf 3219847))) (node (node (node (lf 10134560903) (lf 983075) (lf 10134560903) (lf 10134560903)) (lf 468396903785332744) (lf 128106595147913) (lf 893035)) (node (node (lf 1187857) (lf 17047249022) (lf 1187857) (lf 1187857)) (lf 11879702695) (lf 8781650092566125265038) (lf 69827176546398)) (node (lf 963853893275631750) (lf 8254906427) (lf 1794139) (lf 3309873)) (node (lf 6509830173) (lf 7121298999747529801888) (lf 1144037465621479630) (lf 123154966773776))) (node (node (node (lf 22541666164741) (lf 15771959336) (lf 22541666164741) (lf 22541666164741)) (lf 8560118005452542083208) (lf 1695949) (lf 7449927727)) (node (node (lf 7674638256168252833928) (lf 1015892) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 26941055115281) (lf 123709085573321) (lf 3162371)) (node (lf 101715631349909) (lf 68723839311917) (lf 68725987057755) (lf 3342661)) (node (lf 53330676293649) (lf 11953868503918561476612) (lf 141302345474265) (lf 117657945423896)))) (node (node (node (node (lf 873787397950718084) (lf 10469859356) (lf 873787397950718084) (lf 873787397950718084)) (lf 29140078370853) (lf 127007486189767) (lf 468430992672604198)) (node (node (lf 110511187370117) (lf 12885590080) (lf 110511187370117) (lf 110511187370117)) (lf 3288703013) (lf 14832771277) (lf 60480388137008)) (node (node (lf 46730922074117) (lf 983147) (lf 46730922074117) (lf 46730922074117)) (lf 11289668610479358230546) (lf 50583239802948) (lf 3178773)) (node (lf 51129237020685) (lf 11732696719620923932718) (lf 121510666272924) (lf 3162467))) (node (node (node (lf 13221666949) (lf 13423108168) (lf 13221666949) (lf 13221666949)) (lf 127005338443943) (lf 57729259986953) (lf 66527500754985)) (node (node (lf 112710479126669) (lf 15033983072) (lf 112710479126669) (lf 112710479126669)) (lf 15906218125) (lf 7449731087) (lf 8255135803)) (node (lf 5838675991) (lf 12349390998) (lf 999917878962077846) (lf 3227943)) (node (lf 4228128791) (lf 292768064666468384) (lf 6376054863) (lf 83572547584016))) (node (node (node (lf 11208351879) (lf 17046683683) (lf 11208351879) (lf 11208351879)) (lf 92919941079177) (lf 8560262142083443769540) (lf 1941739)) (node (node (lf 44532435656713) (lf 126457259802696) (lf 44532435656713) (lf 44532435656713)) (lf 11745419407) (lf 6510223439) (lf 141304358887647)) (node (lf 18143619768329) (lf 104466222637210) (lf 6241869851) (lf 3178813)) (node (lf 4362346513) (lf 9445602263833815416992) (lf 53332689952801) (lf 9664692240))) (node (node (node (lf 40133852274697) (lf 12885426228) (lf 40133852274697) (lf 40133852274697)) (lf 483373) (lf 1695939) (lf 69826438291535)) (node (node (lf 3422740499) (lf 14362173526) (lf 3422740499) (lf 3422740499)) (lf 35737416572945) (lf 114912724066449) (lf 3252619)) (node (lf 119309428072601) (lf 68723570810909) (lf 53332555767885) (lf 3342663)) (node (lf 123705863938201) (lf 13758931077) (lf 141302345441441) (lf 15771828248))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14b2360c65d0d81 0x16ac29649318816 0x1ad436d49338822 0x24de286852e926b) (w 0x24e636486a90a3d 0xe8e1d183a90535 0x182a1d4c6a90db5 0x1294064493b8dde)) (q (w 0x24fe2d78532927b 0x14f24a0c1210655 0x128c0d949438ba6 0x98c1eb41b3894a) (w 0x19cc36c426784ce 0x6d41ae8194928b 0x1ac42974947835e 0x252e28685209293))) (q (q (w 0x14fa4a6c6b50d99 0xcaa4a7c5cb083a 0x4fc49f49518232 0x243c2a688e4927f) (w 0x21e24aac80112a7 0x18124abc8ab0692 0x153446c49598dde 0x18dc351495b91da)) (q (w 0x23742a588fa92bb 0x15242a688da92bf 0x194444e495f92be 0xd1c432496190ca) (w 0xd0c3f64963868a 0x18ba4b2c9630fd2 0x25a621089678486 0x2284432889d114a)))) (q (q (q (w 0x25b6210862e92d7 0x1fdc3f989690fd1 0x193c452496f8ff6 0x25ae432889d12d6) (w 0x1fcc3f4864f12dd 0x10842a1496f8ff6 0x25ce4ab880092e3 0x14b44bac6a90dad)) (q (w 0x22742a688a292ef 0x23a42a6891292f3 0x25f6211853e92f7 0x1c924bfc30f0535) (w 0xd2443147058e0a 0x1e743c4472590fe 0x260614384750e9a 0x25da4c1c241067d))) (q (q (w 0x7a25fc4bb097e 0xe3c19e49778846 0xa1c384874e930b 0x261e12083388e9f) (w 0x218a4c4c12f0305 0xd1c405498b868e 0x2164467801e931b 0x263e1a38874919f)) (q (w 0xa6a4c8c23d0671 0x82c43f49938756 0xfb44bb49959116 0x23b4105889e92ef) (w 0x7fc0fe88a2932f 0x86410d82769333 0x267628685229337 0x1b6a4bec5c712f9))))) (q (q (q (q (w 0x1ac4291499f8d76 0x1d363a682869343 0x15c24d1c243067d 0x86c19f49a58322) (w 0x5340a4801e934f 0x161c36649a991ae 0x26b605281849357 0x62a4d7c0b701dd)) (q (w 0x4c40c649b1814a 0x26d6358832a9367 0x14b24dbc3010785 0x78c2f249b98b5e) (w 0x26f61cc83c09377 0x1ecc37e49bf83c6 0x270e00587491383 0x19bc15a82bb04f5))) (q (q (w 0x271e0f185e6938b 0x1e124e4c3991269 0x270623a800b1382 0x14b24e5c5850bc1) (w 0x16d42f349cd8b5a 0x274616f80d4939f 0x17a2383c7090e0d 0x1dbc1fa470983c6)) (q (w 0x11d43c089d38df2 0x27262d189c893ab 0x148a4ebc6b50d91 0x49429049d98d5a) (w 0xe841ec49db8b06 0x277e286852c93bb 0xf024f0c4ed0bd1 0xdcc1e149e38602)))) (q (q (q (w 0x279e33386ca93cb 0x20324f4c4f30bcd 0x1bf400549eb8236 0x87430846fd8dfe) (w 0x14824f6c6630dff 0x27c619689ef8d62 0x1b324f9c5b50bc9 0x4dc0b249f586e6)) (q (w 0x27e624a86c893ef 0xa6a4fdc25d0c21 0x191c224423f847e 0x27fe04189fd89da) (w 0x13b4500c1dd0bd1 0x281618a80f69407 0xcaa4e1c9c3050d 0xdcc0908a078d56))) (q (q (w 0x282e4318a0993ea 0x13b42224a0d90ca 0x1d263a48286941f 0x284629086a90d91) (w 0x11d2509c1d102d5 0x1aa436647858f0a 0x205250bc51f142b 0x4841964a198236)) (q (w 0x27ae09089ea9437 0x287627684f30fa1 0x273a50fc0b70369 0x7a440749cf83ba) (w 0x1aac36d4a2183ea 0x28962bf851e9447 0x1be637c86f70015 0x1bda513c5830a41)))))) (q (q (q (q (q (w 0x179237bc00b13a6 0xe9c37349d38b06 0x84410a8a1a9453 0x28b628689cc9457) (w 0xef2517c07902d5 0x16bc4834a318732 0x28d608e816a9467 0x179a51bc0bd01e5)) (q (w 0x1aac3664a398b5e 0x219251ec32b1477 0x25c0784a3f8486 0x290e092832a9483) (w 0x75c2f24a4586fe 0x29262b986c8948f 0x292e333837d0d95 0xe2a526c0b71481))) (q (q (w 0x2a40c6435d86ba 0xefe18283be949f 0x1b6a528c1db02d1 0x1b32529c5c10732) (w 0x252a52ac37f0b1a 0x29660928a578b1a 0x191c52dc08304b1 0x297e356861a94bb)) (q (w 0x46c52b4a618a62 0x29962c6852094c7 0xc62533c6730dad 0xf741ec82db0562) (w 0xac41c3829a94d3 0x14f2535c3dd07b2 0x54c2a14a6d8b8e 0x29c60a988ce94df)))) (q (q (q (w 0x29ce1d385cd0dd1 0xa6a53ac5c11259 0x1f2253bc3870712 0x19c19f4a7989e2) (w 0x1334347406780ca 0x19fc340898094f7 0x29f616e824a8cff 0x29f253fc0590315)) (q (w 0x150c19f833d00ce 0xe9453b4a7d82a2 0x186a540c3dd07be 0x1ad436b4a838d4e) (w 0x2a1e0a889a6950b 0x165c3024a7d94fa 0x27c4d94a898b8e 0x2a3620186329517))) (q (q (w 0x24ba547c38f1269 0x61a548c9050b82 0xcea019c18b0066 0xe8414d4a93848e) (w 0x2a5e1d3833a952b 0x18ba539c6ef14e5 0x18cc3294a9980b6 0x2a762e089369537)) (q (w 0x1b9a54fc4f10895 0x2a861d183dd05b6 0x112a383c7070015 0x2a744804aa38102) (w 0xcfa552c13702a2 0x102c3104aa78492 0x264e1d689929553 0x1502555c42508cd))))) (q (q (q (q (w 0xe3c19c4aad8b9a 0x19cc34f4aaf8462 0x2ace33886ec9563 0x2ad61bc858d1299) (w 0x294a55bc2d70671 0xc0c3df4ab98d6a 0x2af618187d29577 0xe3255fc12514c9)) (q (w 0xf721c6c2890526 0x1b6255bc3a5156e 0xde440a4ac18d6a 0x19944ea4ac391ce) (w 0x2b1e2e08934958b 0x274249ec03d1279 0x198434549d180be 0x10d61f684348d17))) (q (q (w 0x10b2346c6610d19 0xfb4218442d87da 0x10be1f6842e8863 0x253a200c3eb0801) (w 0x86c125494f8a8e 0x10ce1f684328497 0x19ba347c6610d1d 0x864117466f8cbe)) (q (w 0x29ee3308a7a845f 0x8e2335c6570cd5 0x84c11d42398426 0xc7e10a831e8477) (w 0xfd21fbc3e307ed 0xf9420b43f587c6 0x106e1f2841a882f 0x1a0a20cc3e50831)))) (q (q (q (w 0x196c30646838cb2 0x88e10882228c1b 0x26a2112c2110449 0x7ec52649a990c2) (w 0x271632f89c4949b 0x291a25fc5bd097d 0x195c5624ac98b0e 0x19fe32c867e958b)) (q (w 0x2a381c7030015 0x1c0400546fb8df6 0x1c063a282868017 0xa1a3a2c747050d) (w 0x1d6418f42878e96 0x1d2e3ad831e8e8f 0x11d218fc75d063d 0x1e0c23a47598f02))) (q (q (w 0x1d763c384748eb7 0x11d23c0c78908e9 0x1e8430644758f16 0x1e1e3d2860c8f07) (w 0x18323c4c7a30c19 0x1ee4360460d8f3e 0x1e7e3de86c08f17 0x1cea360c7bb0d81)) (q (w 0x1ed43d6473b8f6a 0x1c063da87008f43 0x18323acc7b50eb1 0x1edc398460d8f6a) (w 0x1e8e3db87a68e63 0x1d1237dc7b70df5 0x1edc3ad47458f6e 0x1c3e3d9870e8eb7))))))) (q (q (q (q (q (q (w 0x1cfa399c7b30e65 0x1ecc3b8473f8f66 0x1dee3d9877a8ee3 0x1e0a3a3c7b30e8d) (w 0x1ebc39a47838f66 0x1dce3d787728e6b 0xa1a005c7af0015 0x1ebc3ae42878f5e)) (q (w 0x1c463ce87108ebb 0x1c7238ac79d0e29 0x1e743ba471d8f3a 0x1df63ce877c8eeb) (w 0x1c0a3cbc79d0f2d 0x1e743c047038f3a 0x1ce63b687388f03 0x1d0a394c76d0e51))) (q (q (w 0x1db439147438eda 0x1d9e3b687668e47 0x1cb238bc76d0e2d 0x232c00f472d8eda) (w 0x11fe23f801e8edb 0x7a1f5c3eb003d 0x232400f479d906e 0xf861f0801e8f4b)) (q (w 0x7a1f6c3ed003d 0x121400f447988f2 0x1e9e434801e890b 0x7a3d6c8b3003d) (w 0x226c00f47af916e 0x1ed6469801e8f67 0x7a3dbc8d7003d 0x230c00f47b99176)))) (q (q (q (w 0x1ef63f8801e8f77 0x7a3f8c8bf003d 0x1f3c00f48379106 0x7e409801e8f9f) (w 0x122200ec01d0911 0x4c24448139076 0x6600c84888027 0x1db2244c8551025)) (q (w 0x83c3ce476d90aa 0x1e9642987a48f3b 0x1e1a1f0c83907c1 0x85c3c44787842e) (w 0x183610b860c8f13 0x1e9a3c1c2170f05 0x20fc3d647a79056 0x1ebe42187ae8f5b))) (q (q (w 0x1ed23d9c8330f65 0x21843db47b590ba 0x1ee642387b88f6f 0x1ef23ddc84f0f75) (w 0x212c3f847bd8fce 0x204e41788368fe3 0x7a3e2c7c50f9d 0xf8c562401f9012)) (q (w 0x20de357832c8f9f 0x20ee0a681490f65 0x21a61b883731049 0x220e18e831b1385) (w 0x226e198832b0442 0x4c00c801d119d 0xff423448b39242 0x5340a483ea916f))))) (q (q (q (q (w 0x5340a488ce9177 0x17242e78018917f 0x23264c9833c9187 0x148a465c3710785) (w 0xdc451848d3824a 0x2214205888c91af 0x145420686fc958b 0x1e02565c52f0a66)) (q (w 0x2232566c5bf0b72 0xc141e04acf8ce6 0x22ec1f6846495a3 0x2032569c149029a) (w 0x204a56ac37306f2 0x1a9256bc14d0292 0x18b256cc64309e2 0xc4c54a4adb8486))) (q (q (w 0x2a561ef83d9061a 0x3da56ec1f513c1 0x143c4e04adf89b2 0x13b422549c18a22) (w 0x26864d0832a95c3 0x2b8e11a82371385 0x2b9610e823104a9 0x2b9e189830d0535)) (q (w 0x267a574c38f07ad 0x139c23a4aeb8b4e 0x16a42f24aed89be 0x19c42d186e495df) (w 0x195c32c869e95e3 0x84c108825495e7 0x248457387dc95eb 0x2c41564af790b2)))) (q (q (q (w 0x1e043d4866a8163 0x2be628785208f53 0x27da57dc10b0a45 0x15d428f4afd83a2) (w 0x2c062ba8aee95ff 0x2c0e088813902c9 0x250a582c00b0e41 0x4343814b07883a)) (q (w 0x6400e87b29613 0x2dc07b4b0b8026 0x4c00c87b6961b 0x26c07b4b0f9252) (w 0x198c34e4b11816e 0x2c56339861a9627 0x17a258bc0bd01dd 0xe6c36d4b1989ce))) (q (q (w 0x2c7609e81689637 0x196434e4b1f80de 0x20c0b44b218cae 0x197436589229647) (w 0x1d7c1c14b258cae 0xf5c1d386f0964f 0xe9c3764b2987be 0x2cb632e86c89657)) (q (w 0xdb4597c6b90d99 0x29c60aa8a7086db 0x2cc616382cb0db1 0x2cce1f383e30a3d) (w 0x2cd616382cb0db9 0x187a59bc7590f19 0x195c5964b398d5e 0x84c1088256965b)))))) (q (q (q (q (q (w 0x2cf615086d09677 0x4b259fc367165d 0x14430f412d960a 0x1dc08f816a960b) (w 0x12dc25e861a9683 0x2c160278b049687 0x16525a2c18f0399 0x1bf43ca8111021a)) (q (w 0x1b5a086c7850eba 0x1b6a5a3c65d0cb2 0x18aa5a4c3930d7a 0x20c2244b4b8842) (w 0x179c25986d6969b 0x12d42f34b4f8b62 0x2d46041816a896b 0x2d4e1b383910779))) (q (q (w 0x2cf25a2c2c91689 0x123428f4b3d8546 0x2d5e37a86e896ab 0x2c2a5acc38f0db5) (w 0xe541e04b0b9152 0x2d7635e86d896b7 0x24e25afc01d07d9 0x270a5b0c48d0922)) (q (w 0x1adc36649c386ee 0xba417a874c96c7 0x4c00c87b896cb 0x150a5b3c901003a) (w 0x147a5b4c42302aa 0x100c29f4b6b8a1e 0x2dbe2da892e96db 0x2c7c5818b410df9)))) (q (q (q (w 0x2dc61198258963f 0x2dce2d885a70f09 0x2c3a57fc50f15fd 0x1792587c929003a) (w 0x13a42f44b758b02 0x1984372892889d3 0x10742118b5e96ef 0x13fc1fd846896bf)) (q (w 0x2dee210853e96f3 0x117a5bcc09b16f1 0x1a325bec467006e 0x13fc2304b7f85c6) (w 0x14fa1fdc09b07f6 0x6d25c0c42302aa 0xbbc5ad4b83817e 0x2e1608d8a6496b7))) (q (q (w 0x179a5c3cb331169 0x14c20b4b439686 0x12cc257861a9713 0x22c25a1cb431717) (w 0x2e361f283e3088a 0x2e3e07a803101e5 0x179a5c8c2fb0785 0x174429e4b938b66)) (q (w 0x1bb4338861c972b 0x1b2a5cbc6cd0d4e 0x14ec2174b9986e6 0x17825cdc0650996) (w 0x11ec2ce4b9d89da 0x13bc2f3459d8b42 0x4dc19c45a183e6 0x2e8627b8608973f))))) (q (q (q (q (w 0x176269805d01a9 0xe425381ab0195 0x32e07880f50566 0x61a0d5c0590495) (w 0x2adc53542b382a2 0x10c2253c6ef074e 0x150c2e58a6b80b6 0x198c3084ba38a82)) (q (w 0x2a6602c8a98974b 0x2b225d3c1510a81 0x13b42f34ba98b6a 0x1c5e38b8aec9757) (w 0x29da5d6c1510a85 0x1e9a550c3891542 0x101c30d4baf812e 0x19cc36e4bb18cea))) (q (q (w 0x2ed61cc85b51767 0x2ede0c380570319 0x3da5dcc4d908c5 0xe241eb4bbb817a) (w 0x4bc09887a6977b 0x2f060f18a38977f 0x2f0e09880970305 0x1c1a5e2c6790dad)) (q (w 0x11d4565813b0282 0x12fc2604bc78f0a 0x1e1225fc679080a 0x16d443e44c18e66) (w 0x2f2e09f8a9c9793 0x17925e6c6b514a9 0x27825e7c5770b4a 0x2cf41e14bd18b0a)))) (q (q (q (w 0x15842904bd386ee 0x48429145618ab2 0x26ca5eac3e307ce 0x16045994bd7813a) (w 0x2f6e08c816497b3 0x27a25eec58d1665 0x16bc5234bdf83c2 0x2f765ee881097c3)) (q (w 0xf8c1f28643141d 0xf9409b853097c7 0x107c3154be587ce 0x24d446a441f8d0a) (w 0x251a5f3c5a30b9a 0x13dc30140c5818a 0x9743164be98b96 0x7400983e097d7))) (q (q (w 0x2fbe1fe846097db 0xf945f8c649088d 0x1ad43594bf387c6 0x1ac321844697eb) (w 0x14c410581370306 0xf9c1f288b90a9e 0x6225fbc8b107c6 0x160c5c34bf98152)) (q (w 0x82c0fe88bd1022 0x14c445c4bfb916a 0x2ffe0418bf297fb 0x3006063866d0581) (w 0x612601c7330445 0x301609881b50062 0x150a603c4fb0c11 0x1792604c5410996)))))))) (q (q (q (q (q (q (q (w 0xbfc1e04c0b83ba 0x303e338861a981b 0x1502608c1db0781 0x283a609c53d00ca) (w 0x14fa507c3e307ca 0x19cc46a44298852 0x305e03f8168982b 0x2dfe3728b7f0dd1)) (q (w 0x61260cc1f313d1 0x306e1f183e715f6 0xf4e0c283d30311 0x251a60ecbd911a1) (w 0x9143174c1f817e 0x2fcc4334c21884a 0x309627e86029847 0x309e27e83f908c1))) (q (q (w 0xef2614c6731581 0x42c4ce4c2b83b6 0x253c4be8018985b 0x2fb600c8bec92fb) (w 0x2fb2617c1eb0785 0x53c2144bed918e 0x25f2618c5cb0853 0x24c0a78423184e)) (q (w 0x309e15f866e92fb 0x30ce1f183e5088d 0x30d62e385cb17d9 0x30de26284c70dd5) (w 0x2fd61f483e717e9 0x279a5f7c09f17dd 0x89412d49e786ee 0xc1427886a29873)))) (q (q (q (w 0x30f618086a29877 0x30fe1e0830110cd 0xf0a620c3730651 0x7bc1de4c4383c6) (w 0x311e049847e988b 0x3126048809d07c1 0xef2625c5af0bc9 0x311c2324c4d83c6)) (q (w 0x20e45af8bed14de 0x160c2924c47918e 0x42c0978811116a 0x30d41f088bd0212) (w 0x311c2a08b690ade 0x15be0a883e307ce 0x29f411488c90bad 0x11ec23b88c71072))) (q (q (w 0xd025b4c1510a82 0x2b441258c47871e 0x226411781f70512 0x18445b48345068e) (w 0x108c21087cd117a 0x119427f84fd0942 0x15be2b7815108d2 0xe3c1a0823104b1)) (q (w 0x2da617f81f70782 0x2ab446a81df1379 0x226417f8b69117a 0x230453e863f068a) (w 0x29443387cd12e2 0x5442b7806b0152 0x30d42a0456f919a 0x174460a4b6989fa))))) (q (q (q (q (w 0xfa41f2863f0c36 0x30d60fb8ad0982b 0x15025bccb790f9a 0x311c5bc4c15982a) (w 0x187c1188c1517da 0xd1c44c88670c7e 0x23041f483e5068a 0x130c5b488bd0842)) (q (w 0x54404f846908ca 0x22d42c1852696f3 0x62408581311022 0x11a45b488bd16f2) (w 0x5441f1856f013e 0x7ec3e6456f919a 0x274c277881116d3 0x7441f183e5088a))) (q (q (w 0x90c1a3833e96f3 0x1924460886717db 0x2f8c4664c158c7a 0x622623c56f1162) (w 0x204469810b1316 0x7fc3e688110a46 0x22f46198c1b0412 0x22d41f183e7188e)) (q (w 0x22c44668151182a 0xd1c6114c1b8ade 0x311e4d188669847 0x30cc31e86491182) (w 0x22c460d806b02a2 0x1ac61188cd0ade 0x23342b788b11836 0x71c0e083b88adf)))) (q (q (q (w 0x148c298852d064e 0xf8c1f383e504b6 0x1f3417f88b50c8a 0x1ac5f988b1014a) (w 0xd1c43383451132 0x15bc45c88cd1102 0x308e2d788bc9837 0x6144088c4f83fe)) (q (w 0x14b40858125026e 0xf9c1f285230a62 0x220460d88b507c6 0x26e260dc56f1172) (w 0x22e44dcc3e707ca 0x314e45e856f18a3 0x22d262acbf31161 0x62462bc10b0a46))) (q (q (w 0x306c1f183e717ca 0x23425f2c56f1172 0xe3c0e083bd06e6 0xf942968531067a) (w 0x306c1f3856f1172 0x315c0c3456f9102 0xf9c2b788990416 0x15be6298c1b07c6)) (q (w 0xf84433809f18a9 0x15bc02b81491892 0x9da2b7cbe500d6 0x306e1158be58486) (w 0x534624c0930315 0x15be2b788cc98a7 0x2ff609b815117f9 0x2f7262ac3e707ca)))))) (q (q (q (q (q (w 0x23445ec88bd03fe 0x2f7457d818697bb 0x22d462a83e307ce 0x2f645f388bc97bb) (w 0x2ab41cc88d497cf 0x22d45ec8be7117a 0xeea5ecc54111a2 0x315e1c78be78602)) (q (w 0x2f741a28bd91131 0x308e1048c2297b3 0x22f419381f70785 0xc043e6860304b6) (w 0x2fcc45880a508ba 0x168c627818500d6 0x148c29685730216 0x22d44698811170e))) (q (q (w 0xf9c1f28bd91172 0x22642b7863507c6 0x22041a38867068a 0x14c222ecbdd119a) (w 0x11722b7c3e707ca 0x30fc44c445d98aa 0x308c0c18345068e 0x2e3403584f10f9a)) (q (w 0x71c0e086431866 0x267408585310a5a 0x31541f183e707ca 0x153445885491172) (w 0x2e1e22e88bd116a 0x2f662d184d90c0d 0x22c25eec5af170d 0x117622e854b17c6)))) (q (q (q (w 0x117445c8bdd0a59 0x23345c383e707ca 0x824085818288bb 0x1d025c3c7cd0a46) (w 0x8e4388c0850e22 0x24002825101c2 0x71c0e083c081c3 0x152445c85310a5a)) (q (w 0x2fda128c3e707ca 0x15241288899068a 0xb440708a0f117a 0x187c30d8b8d0216) (w 0xf9c1f28c330a46 0x10dc0ac83e907c6 0x2d6419c40e18c7a 0x38607088b484a3))) (q (q (w 0x622507c3a70671 0x2eb25acc037007e 0x11ec2eb4bdd80b6 0x235e0ea88d697e7) (w 0x42c2ed8b790305 0x1ac291851f171a 0x22d41f183e71866 0x2de646688b1182a)) (q (w 0x6225fbc54b12e1 0x108422888b9185a 0x22d422e83e3089e 0x1ac0408b869847) (w 0xf8c1f38c151866 0xef25c3c8b5119a 0x147c40888990342 0x61c0e881ff0416))))) (q (q (q (q (w 0x22e41c7899d0216 0x9241f08a6f067a 0x22c4611854d0c5e 0x22d41f183e7170e) (w 0x305622e88391176 0x305445e8c1d1169 0x117441c88bb188e 0x308e5c388bc982b)) (q (w 0x219c1fe8b871161 0x305401b804117ca 0x2de445e4b8788ba 0x117460a83fd170e) (w 0x116c4584b8798aa 0x11740c3818301c2 0xbfc1dc40e1919a 0x82440887cd0342))) (q (q (w 0x2da20d0c1d103fe 0x160c1e0881105fe 0xe3c44c81a1117a 0x38419c81d117f6) (w 0x147c30f810b0462 0xf9431f8c550a46 0x22d41f483e307ce 0x152c62841a1919a)) (q (w 0x219c5bc80a90312 0x148c0858bfd0342 0x22d41f183e707ca 0x62a22dcb871182) (w 0x2da62a687cd8152 0x22d41f183e715f5 0x7fc469881095f7 0x22ec4408afb01c2)))) (q (q (q (w 0x11741f183e71072 0x22f45c388c1116a 0x8c430f40e188b6 0x10445882770c7a) (w 0xfa41f2803707fa 0x68443388cd08ba 0x1060708b871182 0x19dc11c84f10e21)) (q (w 0x30cc30d861f171a 0x194432688b11182 0x2400283e5049a 0x10431a815907d2) (w 0x2f8c62a8c22800b 0x684460864b1162 0x2334020800510ce 0x1062e686e4800b))) (q (q (w 0x3861f483e51629 0x15ba0d0c5491559 0x23540d088b9037e 0x22f41dd83c318aa) (w 0x226444088d106e6 0x8ea22dc005068a 0x1d2412a845d8e7e 0xe4c070832513ce)) (q (w 0x116c5fa86b5072e 0x231441a83010776 0x148c1a388670012 0xdcc1f388b507c6) (w 0xd1444c888111a2 0x2645a8c1d000a 0x42215cc2b9045d 0x191400441918322))))))) (q (q (q (q (q (q (w 0x141a388cd10ce 0x22d45ea8880800b 0x14c2004c0050fde 0x2ffc3f7445b827e) (w 0xdcc1de4711800a 0x4c00e87ae9023 0x1eba41ac8f30032 0x1a3a41cc12f0262)) (q (w 0xc244bf48bb85b6 0x25fe2868530918b 0x2bee24c855908e9 0x186c30f82d10471) (w 0x11240af85e6962b 0x2e1e31c8bb096f3 0x2e3608a81270e0d 0x1ef25d8c581142d))) (q (q (w 0x1ffc0098019003a 0x2fd60e98bda97c7 0x26aa441c8830655 0x1b324d5c6b506fe) (w 0x7842f34bfb86fa 0xc4413a4bfd89de 0x14fa5ffc099044e 0x259a60ac1510a92)) (q (w 0xaa43684c1d8c9a 0xb9426a868c9847 0xdf46118328985b 0x1bbc55083d89847) (w 0xe2a550c345074e 0x1062619c2890526 0x8546204c3f895e 0x5444224c478422)))) (q (q (q (w 0x31462d78baa989f 0x17041cc83a90a5d 0x31661f7861098ab 0xef262dc1551305) (w 0x305262ec37903aa 0x4fc62a4c5f8b9a 0x318e2d1852e98c3 0x91c3164c658dda)) (q (w 0x31a62c18a4698cf 0x62a635c9750a5d 0x16bc49b4c6d97ba 0x31c624a844498df) (w 0x1aca639c5a314cd 0x85e10b82150a1a 0x31d635a85ad0dad 0x252a63bc06b1771))) (q (q (w 0x10e42f04c798b02 0x18b4266842e98f7 0x534048818298fb 0x20a4324825698ff) (w 0x84c0c189a300d6 0x311c4164c818422 0x320e63e8966988f 0x9ea625c1dd1895)) (q (w 0x2b1c42f4c858456 0xcea643c38f074e 0x18dc414884d0486 0xc543e14c898c8a) (w 0x2bd4352882909e6 0x2a8417388491912 0x1b0c643885f07ae 0x201c0fe82170d6a))))) (q (q (q (q (w 0x20c40928361068a 0x854623832d0652 0x20b41088851041e 0x100c60e42179082) (w 0x85e10b88568d87 0x85c57aca2b0fc9 0x231210bc82d1082 0x153452749dd93ba)) (q (w 0x31be09b8c6e949f 0x61c0c180a90a9d 0x32262bf8b18990f 0x20b410882150659) (w 0xfd43b987629917 0x2a40c24c8d870a 0x3246262860a991f 0x10c210bc21710b5))) (q (q (w 0x1192265c4cb0486 0xe9419c4c938806 0xff404f8464992b 0x32660a58970992f) (w 0x32643ce814f12e1 0x85c4228421192e 0x313e10b8c4e992f 0x215c3248c971079)) (q (w 0x28ae5158840992f 0x61a64dcc4710b5 0x29dc4ee4c9d868a 0x21441078ab71502) (w 0xb9c1b083de841f 0x84c32282550652 0x215c4168211042a 0x2144107882890a3)))) (q (q (q (w 0x201c1a28c4f03fa 0x20c410a882d148a 0x20b457a885b1936 0x28ac3f2420f9082) (w 0x2776515882c90a3 0x28ae05183470305 0x2ade10786d30de1 0xce416b82670355)) (q (w 0xe9c5948c810306 0x42c1948361068a 0x8444168215065a 0x216c42b8c471062) (w 0x217c0e887e5189e 0x21242c089e1156e 0x1f942a4884110b6 0x6ae10b884513ba))) (q (q (w 0x6ac41e854b10a1 0x6ae4168217108a 0x1bc23f2c9dd0fc9 0x132c19f483d8bb2) (w 0x2743ce8a6f0a82 0xd1c0c48bdd0152 0x6ac10b8845189e 0x85e645810b0fca)) (q (w 0x132e10185031621 0x18d431f8c971099 0x85c41481ab10ae 0x201c0fd87c28f3b) (w 0x614418837105fe 0x9540d58c4f07a6 0x2cec03583290426 0x20a4107832d0216)))))) (q (q (q (q (q (w 0x8444168215042e 0x1e743f241ab8fca 0x143f741ab8356 0x83e1f48788800b) (w 0x1e1a108c3e90f05 0xfa4306421387d2 0x85e2548c26842b 0x32621e9cbd50009)) (q (w 0x151c5f443e98a96 0x183632b8afa8953 0x25a23c1c34718fd 0x77c5ad47878c9a) (w 0x1e762a5897c8f13 0x2a823d4c6570f51 0x81425347c383fa 0x12fe2de84be894f))) (q (q (w 0x12fa3f2c58916c1 0x25446744bf89ba 0x15fc23a409590f2 0x45c58447ef8aea) (w 0x1bc12b41178356 0x6ac37b4807846e 0x145409d85308def 0x186a416c40b1053)) (q (w 0x1ab429048318816 0x211602482389083 0x9da424c13b0a5d 0x4d2426c0910482) (w 0x14c2428c015001a 0x15e428f48578816 0x1c1c37b885b88ea 0x27e428f485f8356)))) (q (q (q (w 0xb44e149698b12 0x6ac290851f0d9a 0x1be438f812892fb 0xa7c11249c38356) (w 0x2a8610b804293bb 0x28ca55bc1d71755 0x1a1c3184a338b6a 0x2bee0a487f095eb)) (q (w 0x2c260eb81e10f81 0x13cc4718ae70fa1 0x743e24b3b89da 0x2d6e3ed80190026) (w 0x17825b0cc910c09 0xfcc4e04bd58b02 0x1b1c33285210a4e 0x17342a24be98356))) (q (q (w 0xb1416886a2984f 0x2f163548bc4988f 0x313e1a18243152d 0x1a7435182a30f51) (w 0x2e460f88b9098ff 0x320602b805b0a7d 0x1b5a645c42114d9 0x31aa648c6bb0b6e)) (q (w 0x14ba64bc13f0b82 0x106264cc13f0b72 0x16f44c04c9b8efe 0x250264fc1ab0b6e) (w 0x13ec00949418636 0x4fc5284ca18a02 0x179c24785e49947 0x19fe0d5867e994b))))) (q (q (q (q (w 0x2b8a44dc1ab1135 0x6ac37c4ae38356 0x2e0d5800a8df3 0x270237dc1ab0df5) (w 0x6ac38349c18356 0x1bf60d586fc8e0f 0x1d32381c1ab0e05 0x6ac3a7474d8356)) (q (w 0x1d260d587488e9f 0x1d12380c1ab0e01 0x6ac14347458356 0x2b2e0d58aca850f) (w 0x2d924c0c1ab1301 0x6ac58f4b658356 0x4360d5810c963f 0x2f1a096c1ab0259))) (q (q (w 0x6ac4414bc78356 0x6ae0d58b8c9107 0x30aa5c6c4db1301 0x4c44674ca78732) (w 0xd1c4014ca9825e 0x32b63ae87949957 0x3132657c64b1695 0x1c0c3a64cb18732)) (q (w 0x32d6207861e9967 0x14ba65bc0d10399 0x13b446d4cb9828a 0x90c326862c9977) (w 0x32fe0d58474997b 0x224660c6f90e15 0x88c38187369987 0x1d343938b44998b)))) (q (q (q (w 0x62a5a2c7030dfa 0x8e2663c1fb0146 0x1b72664c7490e7e 0x13b43514ccb8b7a) (w 0x1e2c2d686dc999b 0x2440c54ccf8d66 0x33465eb88bf119e 0x7400980190fe1)) (q (w 0x1c1c23a4cd3921a 0x149c1938a1499ab 0x54c2a04cd78b02 0x48408c881699b3) (w 0xafc15e81b499b7 0x8fe10d823e857b 0xafe0a78c810309 0x33763ac87930b21))) (q (q (w 0xca4195802b1989 0x2b9c05c80ee998b 0x8b43084cdf812e 0x1b5c258869c99c3) (w 0x10142964ce38cf2 0x6ac1094ce58b7a 0x592673c40b081a 0x33ae0ed8ce9827e)) (q (w 0x504012829f1105 0x33b60b2816b0662 0x18ba677c13d0df9 0x26b2678c2450856) (w 0x3ec4e14cf38a96 0x16ac2d2878499eb 0x16340928a3c99ef 0x189c3368ce099f3))))))))) (q (q (q (q (q (q (q (q (w 0xffe1ff833f1192 0x290a67dc9930dd9 0xfc466a4a4386e2 0x33fe2c089ba99fb) (w 0x14ba546c2311519 0x18ca680c5c1027e 0x3240d64d038486 0x61c3b680a5020e)) (q (w 0x20845458bb7031a 0x42c09081250ffe 0x1482083c47d051e 0xf34281860b0ae6) (w 0xf241e583c5020e 0xfbc5f586109a0b 0x143468283190a46 0x192c0838b4b1202))) (q (q (w 0x197c14a8661051e 0x2fae1e283cb0792 0x48409b81870ffd 0x34164a589370216) (w 0x24a468285cd16cd 0x18242b985a3126a 0x11f42848d058c16 0xf241c784870906)) (q (w 0xf344928beb0796 0x2e6c5528b769a0f 0x19840c583370c66 0x2d345468a5c9737) (w 0x2e6c3ff4d098cc2 0x3b443b88e31a12 0x191468282e709b2 0x2494683831510ee)))) (q (q (q (w 0x121c241847d17d6 0xf341e583c9071e 0xdac4c040ed9242 0x195433d894d0b4e) (w 0x168c5bb84bd118e 0x160433286670bc2 0x2cec66686a5124a 0xf3414c885505ce)) (q (w 0x11f42418cd311c6 0xe9c4944855890e 0x238c32188549677 0x160429048559242) (w 0x2fae2c089249737 0x192c5a5894b1201 0x334c42a810717d6 0x120c23e866101da))) (q (q (w 0xf141e583c9090e 0x24a4519893481db 0x41e294838f074e 0x10ba1e2c37f1041) (w 0x3b447943c980b6 0x974227861081db 0x197c330862d0c56 0x974322887684bb)) (q (w 0x28ce31a864311c6 0x8c422786ff04a9 0x197c330862d0c56 0x1bfe43b864b089f) (w 0xb9c37f864f04b9 0x97649080ed1466 0x193437fc66115b5 0x14d44ef890095b7))))) (q (q (q (q (w 0x14d62018b770b46 0x168c3498a490c0d 0x14d435a89351582 0x18cc201844909b2) (w 0x964118838f0cc2 0x2b1c494453591c6 0x1ffc2a48901074e 0xb9c42a85350106)) (q (w 0x3b451983cb071e 0x21dc12e88e3079a 0x23cc492892115b6 0x1e143bd841881db) (w 0xf2e108878484bb 0xcfa076c0ed1121 0x24d4492453582a2 0x62c081818c90ab))) (q (q (w 0x5240a6876c8207 0x41e083892493bf 0x30a2524c4f30bd1 0x24940768917071e) (w 0x334a076c3a71252 0x7640b44b778b6a 0x341e09081669a0b 0x8c419d4d0b826e)) (q (w 0x160466b851e9a1b 0x148419386cc99af 0x335c4ea850f0d6e 0x178427684e709be) (w 0x1bc42c086ed0b46 0x15843ad4cd799a6 0x217c27a81150f1e 0x12c4025843d0d5a)))) (q (q (q (w 0x188430e86d70cca 0x19cc55886b50d46 0x335c2ec86ef1252 0x121c241847d0cc2) (w 0x88449288c70caa 0x2244479825504b2 0x18ec07682e71a1a 0xa3c18c80d710ee)) (q (w 0x1db206bc3d1052a 0x1e3e081818b029e 0x1882687cb3709e9 0x16d436b4d1196da) (w 0x24a2689c6730d6a 0x19846898d158dce 0x1ad468a4d17924a 0xd8433085730d9a))) (q (q (w 0x1b9a68cc92507b2 0x2f6436b4d1b8cc2 0x24a433986b50d46 0x8344928d191a36) (w 0x2f6631d8d17121a 0x8d40168aa913a9 0x252c6488c9f0a3e 0x18ec46386550a1a)) (q (w 0x345e33986b50dae 0x8dc448832717d1 0x2f8c0418a5d04b6 0x2d9c2a3854911c6) (w 0x15cc366834d1a2e 0x168c25886090c0e 0x1b5c332866709b2 0x1ad46148ab10d46)))))) (q (q (q (q (q (w 0x11f468d89290ce6 0x231c32a84870906 0x345e47988770c76 0x18845f1806f082d) (w 0x1dec11a834504b2 0x137c2d38b731302 0x1b5c3328667069a 0x253463a86a3199a)) (q (w 0x19cc35a8c291562 0x1954243848308fa 0x2fac68a863b118e 0xf3c4928d1719a6) (w 0x198417388f317b2 0x3b4243848308fa 0x21dc14a828f0632 0x199c4c040d781ae))) (q (q (w 0x169e1a180d6879f 0x2a42a588b70f1d 0x7845d588e30ca2 0x1e3e33086ed0b46) (w 0x1e3c45bc5d50dd9 0x346c3778cd30cc2 0x11f4243848316b6 0x179c2d186ec8f1f)) (q (w 0x13cc3c78be303e6 0xf543778cd30a16 0x120c18a8b5b1a36 0x169c06b847d090e) (w 0x11123c7c66101da 0x325c4804b738816 0x24342a6854717c6 0x120c23e895d09e6)))) (q (q (q (w 0x2f664908673090e 0x180430482050b3d 0x168c26c84f3121a 0x121c23e8a6712ba) (w 0x24845ec86b50ce6 0xc545ad878f1252 0x35c23e84870906 0x25725ecc92505ce)) (q (w 0x24845ec88e309e2 0x120c18a8b5b05ce 0x35c339847d090e 0x1db25ecc78f1252) (w 0x62c2348065007e 0x293c2a684670206 0x13c447186510152 0x2484378895d09b2))) (q (q (w 0x11f4243848316b6 0xc5417389290ce6 0xf543c785a701ae 0x71c0b243d597b2) (w 0xcc25ecc1d90b4f 0x2f625f5c9d5005e 0x1b6447988910242 0x24a435a867314ce)) (q (w 0x1e3c49283d517c6 0x11f406b831516b6 0x23ca06bc4870906 0x18242d1852d0a1a) (w 0x100c18c8503041a 0xa3c316862b0486 0x19845a58901052a 0x23ca1eac0d7122e))))) (q (q (q (q (w 0x24a43158403145a 0x2d2c48080ed0dce 0x334c06b89170cc2 0x11f4241848707aa) (w 0x1fc18a87da87ab 0x190c5a6844910ee 0x296c43b478f9242 0x190c31682310486)) (q (w 0x245c17383d511c6 0x2f8c490866101ae 0xf5623e8483090e 0x111c516c21d18b1) (w 0xc5443b808304b6 0x238c3c784f10fb6 0x2f66201865f05ce 0x18b4121844f10ed))) (q (q (w 0x28cc33082e717b2 0x18ac49080d7122e 0x198406b891707aa 0x11f4241848717c6) (w 0x113e03e825887ab 0x20c519c64b11c5 0x1c1c64d4bd984b2 0x9945ec88769937)) (q (w 0x35c48b82e70462 0x342c4794bd98c6a 0x238c04183411122 0x35c48b8bd90c96) (w 0x121c5f1887701da 0x34561ea847d0906 0x2d6c47184f10f1d 0x100c68a83150c9e)))) (q (q (q (w 0x2f8c1ea8bd90c66 0x198423e8483090e 0xcea1eac0d7122e 0x2f661ea80ed07a2) (w 0x99443b8a5d1465 0x245c1738bd90462 0x120c2438be301ae 0x16046874a3388fa)) (q (w 0x2f6646386550af2 0x13c43c7840312cd 0x245c519831516b6 0x120c2438be301ae) (w 0x8c4316478f88fa 0x1e3c43b808304b2 0x248433082e70c86 0x11f4241848717c6))) (q (q (w 0x1e3e51980d7122e 0x25fc5adc1370679 0x100c5a5890111e6 0xf541e886610c56) (w 0x28cc3c788e301da 0x238a1e8c0d7122e 0x25fc48043d5995e 0xd1419e813702a2)) (q (w 0x198431588f30806 0xf4406b891701da 0x28ce28a86b28f1f 0xf425a5c2110d65) (w 0x1bb44944d15868a 0x14cc2d185c11a33 0x4dc0a884031202 0x198468a83390c66))))))) (q (q (q (q (q (q (w 0xf4406b891701da 0x88466b88f29a2b 0x1b9c377892504aa 0x121c241847d0cc2) (w 0x21dc31a88c70caa 0x346e098818299af 0x23cc52a8aa51042 0xcf252ac6b5068a)) (q (w 0x29544924d1d93be 0x1ac1e882071252 0xa5414782590632 0x8c466b88770c6a) (w 0x34541a28d1d05ce 0x193407683d10f1e 0x35e06b89170f1e 0x2242076c14d085d))) (q (q (w 0x18c53f40d781ae 0xace1a282b280c7 0x31621e8c1510315 0x4bc1f6478f8cbe) (w 0x29560fd81850262 0x35c14a828f062d 0x19846814a7f95b6 0x31661b9892495b7)) (q (w 0x10d2135c26b0675 0x1534233818500ca 0x2dc07580a30802 0x24343ff81b5127a) (w 0x48408585731042 0x267450b8cf91762 0xfbc47989250716 0xe3c0e8826b0c22)))) (q (q (q (w 0x14a462c83bb0786 0x120c23e8299051e 0x22a453f82e70cbe 0x1734379446781ae) (w 0x3ac301860b19af 0x1ffc0da8549127a 0x15cc0858821121a 0x268467c8bb10242)) (q (w 0x23cc492838b142e 0x744135861107de 0xa3c1dd83c3071e 0x22a4173865f0532) (w 0x119c4808c5901ae 0x1bb2075c0d71152 0x2242135c6610b9a 0x198402040eb81d6))) (q (q (w 0xd8c1b7874e8083 0xe2e2c08a088533 0x118a233c7070efd 0xddc4c0493d87fa) (w 0x347e110825a9a2b 0x34861c781370681 0xf0a660ccc1010d 0x3ac18b4d23854a)) (q (w 0x3ae06b8295051e 0xa3c692c24d062d 0xf02693c29501ae 0x15e43644d2983ea) (w 0xe3c19d4d2b8d6e 0x9b444883730776 0xa541478317124a 0x3ac06b88a905ce))))) (q (q (q (q (w 0x19841c786e681d7 0x34b609f893684db 0x96a697c1510671 0x29ac0c24d318106) (w 0x2b8c12a4a6b8a86 0x2e7e1c78b9e9a67 0x98e02c82630495 0x1ffa4fdc26513f5)) (q (w 0xe3c090833d154a 0x24941b983bb1342 0x197c4fd889107de 0x35c45488f305ce) (w 0x238a69ac0eb04c2 0x15242a689010816 0xa3c69a83169a6f 0x1bb269ac0d7052a))) (q (q (w 0xe3c136818d0bde 0xf0c1dd810b03a2 0x19842868c590a46 0x98c06b88a905ce) (w 0x29fc69a8929052a 0x27ec1f7826111e6 0x197c0758d2710ee 0xeec1c7826a84c3)) (q (w 0x249413083731202 0x35c45482e71122 0xc5a130cd351252 0x35c14a828f04ca) (w 0xdcc4d0426581d6 0x22441f78121124a 0xa54147831713f6 0x3ac06b88a90cbe)))) (q (q (q (w 0x243413087ff11e6 0x1e3c10e832881d7 0xdcc3668bb10d56 0x99444889250b02) (w 0x35c45480eb11e6 0x3ae33b898081af 0x14ca130c6b50d95 0x13b4205863916f2)) (q (w 0xc5e381874084cb 0x268232fc34d1301 0x16d4494478f8242 0x29fe030843093f7) (w 0x33525bcc6611451 0x27042904d27821e 0x34e618d83289a6b 0x245a69dc77b0835))) (q (q (w 0x186412b4d3d8dfe 0x112c24985e89a7f 0x15e44794d4189c6 0x1b34365849908ea) (w 0xe5c1d986790e9e 0x19545a489350dae 0x350e35a89e7118e 0x327c4808d0907a9)) (q (w 0x19ec36a83bb06ce 0x198435286a30cca 0x279c18088c70caa 0x248432287ff0d6a) (w 0xecc3498ac09a13 0x181c2b9894d0d92 0x350c2d18d0909b2 0x345a684c1d10d6a)))))) (q (q (q (q (q (w 0x342448b8c29071e 0x26f443b830103a2 0xebc18089250de6 0x342643b890d0da6) (w 0x19542bc839b1301 0x345e35a86cd118e 0x15a26a1c6790cf6 0x1b1c4c0850f0372)) (q (w 0x19944798d43069a 0x231c32a86a50cce 0x1b5c33c867b126a 0x351649086450d6a) (w 0x96c041807d17b1 0x19542bc8981054a 0x23cc5ecc48f118e 0x1a4c36486cb069a))) (q (q (w 0x1b5c33d86791a8a 0x191449286b5126a 0x35163ff88771242 0x15844c0836b1281) (w 0x19e447988910242 0x1a8c33386650cf6 0x1ffc46386550d4a 0x2b026a3c9210c8a)) (q (w 0x1ad436586930386 0x48461c4d49924a 0x1584397802d02c2 0x19544c0870116d6) (w 0x58469a4b6b918e 0xb3412c807700de 0x1a7c33386c716d6 0x231c32a86d5069a)))) (q (q (q (w 0x2dae49086450ffe 0x2f6461cc36b1121 0x2b0433d86930d92 0x1ad43f28d4916d6) (w 0x19144928d470962 0x351447987ff1242 0x70c6144b6b90ee 0x197a6a2ca671a6b)) (q (w 0x1b2436585790b12 0x24d436b86790d2a 0x197e35a88c70caa 0x351e4c0839b1581) (w 0x253436585590d2a 0x197c35a88c70caa 0x156461c89809a93 0x70c56086950d92))) (q (q (w 0x1ad446386551a92 0x249417682f90cbe 0x24045a683d49873 0xf5633085bd096e) (w 0x352633285890d91 0x1ad432f83d51872 0x1ffc4908645124a 0x23cc48b82f905da)) (q (w 0x2dac49286b51a8a 0x70c36b43d590ee 0x2dac1ea86971582 0x24d21eac9250d6a) (w 0x249435a86d71a86 0x30e658f874896d7 0x19543338b6b069a 0x1b5c33d8935118e))))) (q (q (q (q (w 0x2dae3ff89250d6a 0x1b2c352834d17b1 0x248432287ff0d92 0x2f643328b6a97b3) (w 0x24d436b867b0cf2 0x1e125b5c9250d6a 0x4841c14bd9963e 0x260438085610ebe)) (q (w 0x2f626a1c8c70caa 0x351646386550b76 0x15826a5cb6b0ffe 0x19544c08d430236) (w 0x19e43514d43918e 0x35246a54d4d8962 0x249435a8b6b1a9a 0xf5447989210c8a))) (q (q (w 0xd346a14b6b90ee 0x199456085c31a2e 0xbe4176865f0d2a 0x351268bc7ff124a) (w 0x345c67186c90b12 0x191449286b50cbe 0xbe417687ff1242 0x345e041844a8cbf)) (q (w 0x23ca6a1c5030c05 0x34241ea8b6b0cbe 0x47c4ea43d590ee 0x1aa435d851f0a42) (w 0x139c26f86930dae 0x231c32a85e109da 0xb3412c465f8ffe 0x16042da865e96d7)))) (q (q (q (w 0x1604479465f91e6 0x249435a865f0d92 0x304445443d587aa 0x10413586ef071e) (w 0xf544948d2d1202 0x34b4480465f8ffe 0xc0445486ef0082 0x1ffc1ea89290cbe)) (q (w 0x76c3ff465f90ee 0x1bb41c783c11a13 0x168c1ea89290cc2 0x2de63778b789a8b) (w 0x24a46a28d499152 0x352232fc65f07aa 0x24a443b865f0602 0x197e48688f307aa))) (q (q (w 0x1bb26a2c3731121 0x24a43308d49871e 0x1b226a5c5a307aa 0x2dd26a6c6b70ab2) (w 0x15dc5764d4f83ba 0x23ca6a8c5e50bce 0x353e3ff89251a9e 0x5043834d538cbe)) (q (w 0x352c6a94d558276 0x34a459588a89a97 0x19846a985a31a96 0x197c3ff83d51252) (w 0x352e11082568cbf 0x355e35c836b0d95 0x168c5954d599302 0x197c18088a91aa6)))))))) (q (q (q (q (q (q (q (w 0x198443b83d51252 0x18d431b8d3c87ab 0x34f665e89168cbf 0x26026a9c67b0e91) (w 0x8c0964d5b8542 0xdcc1bc804b0a2a 0x4b6299852f02ca 0x76c651813f0786)) (q (w 0x1ffc4928d2d118e 0x145401186fc9abb 0x14cc29781650096 0x328c5a9813f0e92) (w 0x24943ff88c70caa 0x35741da82f105fa 0x4fc09683bc9abb 0x357469681db1946))) (q (q (w 0x4b63ff8925118e 0x193c19c8065085d 0x120c37f824315b6 0x357635a8a668dff) (w 0x245c6ae8b791251 0x24341ea83430dfe 0x4b44548529124a 0x2cea6afc38f0dff)) (q (w 0x22a449286ff126a 0x34f2096cd5f025a 0x1ad41ea866114ce 0x24341c7826b1252) (w 0x1bfe492812d1202 0x22a40ed8d450779 0x1ffc49a892914e6 0x4b44808925121a)))) (q (q (q (w 0xbf41dd412d8dfe 0x2cee1f7899c8dff 0x4b26a2c57f1301 0x7d4408412d9a9e) (w 0x337424786a29023 0x231c32a81e7076a 0x126434e43b58ffe 0xf0c17e8c9f091e)) (q (w 0x1b541cb8393076a 0x16dc2de88c70caa 0x170449443b5825a 0x353e18d835a993f) (w 0x26026afc57f0bd1 0xdbc1b18d6185e2 0x245e56d89169ac7 0x181c30285030aa5))) (q (q (w 0x359624786a495b7 0x4b464fcb79193d 0x34244548901121a 0x1b24247869c9a13) (w 0xed44a64d678cca 0xe3c0908d19124a 0xf0c1de82f119da 0x231c32a866106e6)) (q (w 0x1ffc480812d0b46 0xed66848891124a 0x4b41da8c9f1151 0x11121dac901121a) (w 0x34f264fc4b1096e 0x359c4c04ced9852 0x195436a839d0736 0x170c49286b5118e))))) (q (q (q (q (w 0x1984676812d0b76 0x1ad4525892507aa 0x30aa676c891124a 0x1bbc1c788a906e6) (w 0x33b4494804104d6 0x1ffc48683b51122 0xe9c37a43b5924a 0x33b449486e50dda)) (q (w 0x176409685a30cc2 0xe4c3a6412d876a 0x198459543b5872e 0xf5432f812c8fff) (w 0x2a0c4a2412d9242 0x197e286896887ab 0x1db2490c38f158d 0x4b40c580331902))) (q (q (w 0x2cae18289bc9507 0x4bc4108cf911e5 0x33b63b68c81825a 0x34264928ab91151) (w 0x272469ec6f30c09 0x23cc67c882103fe 0x4b468489010a92 0xdcc4a685730da6)) (q (w 0x2494454890d1122 0x35a625c84749a13 0xd144798aa50679 0x24864928921025a) (w 0xcc0c3806319d9 0xf12031c12d0672 0x2f743b68c81025e 0x5440c58033030e)))) (q (q (q (w 0xd1449089010a92 0x2244492812d0416 0x115c2288610878b 0x24341e28d0888a3) (w 0x100c69b8916878b 0x8c43104457825a 0x1bb2490c339122f 0x19842f78aa598ae)) (q (w 0x32041368be69903 0x7041de4c819252 0x14b4684c1c719db 0x320443b845712fe) (w 0x24941b988f30a1a 0x243444883c51152 0xf14494890d16f2 0xe3c0df8c6488af))) (q (q (w 0x143433083bb0786 0x31961b9830111e6 0xe3c3ed81df0779 0x2f5c4ef8063198e) (w 0x4b41a3837303fe 0x1745c787da9903 0x17c4031830513be 0xe3c13686ed0be6)) (q (w 0x20840ea83bd0786 0x319443b83471902 0xa54330892506e6 0x2244454812d01ae) (w 0x115c1e28929121a 0xf14494890d16f2 0x18e1b98be680bb 0x7441048ad10fb5)))))) (q (q (q (q (q (w 0x54466c83471506 0x224403188770b9a 0x1bbc454812d0a92 0x2494020826b071e) (w 0xf14494805d1202 0x1a9c30e4041921a 0x19cc135ca6700bb 0xa56259898084db)) (q (w 0x2bac1b78b35194a 0x26fc0f18bc10dba 0x19545a483991962 0x10449485ad118e) (w 0x1bc41ee43c59122 0x81c4f487da88af 0x115c020812d03a2 0xd1402085d901ae))) (q (q (w 0x24a402085ad025a 0x18aa2f9c3c51152 0x41c2f9490d8c96 0x41e1e288a90082) (w 0x120c330838f116d 0x17640838529090e 0x15dc4c043c58082 0x22de0f189e28be7)) (q (w 0xd8c4c08b0111e5 0x329426f82a105e2 0x78c5e083c1077a 0xf142d788c70caa) (w 0xf1645480411122 0x1ffa32ac09d1a35 0x121c24183c50baa 0x41c02085290bb2)))) (q (q (q (w 0xf162c284e8820f 0x120e16682d30c39 0x310a243cc4d0081 0x175602084e98602) (w 0x175443b83470679 0x41c480812d02a2 0x22a22eac8a9071e 0xcf22eac5d5090e)) (q (w 0x24040968151068a 0xe3c463c5d5020e 0x26fe2a58bf8924b 0x7440fe89d31041) (w 0x24a24efc041025a 0x231c42ac3a710aa 0x31642eac9250baa 0x316a463c8a91122))) (q (q (w 0x4bc3b6812d068e 0x21523b6c12d0262 0xd144ef83d7071e 0x17541b0812d01ae) (w 0x1f3206bc8f3118e 0x16d468c45d58a96 0x35c2d18661071e 0x22dc02048558082)) (q (w 0x2156454887710aa 0x21de52186b113b5 0x35c2d186610dd9 0x1ffe3ff89fa8cc3) (w 0x35c42a85a30082 0x13bc2b985e890ab 0x3243ed81b503ee 0xa3c0c1809d0146))))) (q (q (q (q (w 0x326020812d08fa 0x24a4330838f15a1 0x7440fd87db0b6a 0x7de02080d7025a) (w 0xd84243838f1a39 0x7dc0c180c9013a 0xd1c3b689bf11c6 0x21540838901025a)) (q (w 0x21dc44840c99152 0x10445480c91042 0x35c2d187fe8193 0x54447980c90082) (w 0x10609681071202 0x1a8a064c1270df9 0x5040b340d78972 0x14c12c410780de))) (q (q (w 0x7de20c804b025b 0xa3e25e84b10d45 0xed223ec1f115a1 0x33d2243c3c306ea) (w 0x24dc296866180a2 0x35a3b6c0050a1a 0x1c1c3bf81f7187e 0x143449b852d00a2)) (q (w 0xd34152874c81af 0x96412d8703059a 0x5740a083c10786 0x348c11241f782b6) (w 0x1f6e12c825502c2 0x124430686f70a3d 0x1f6c30c895d0d3e 0x105438187070e6e)))) (q (q (q (w 0x7dc49b8531051e 0x2bcc088811f0a1a 0x105429841f78602 0x332a306cd550e0e) (w 0xfd44ea8775076a 0x1d2c35947db87c6 0x216a3a5c65d050a 0x1aca3ffc77707ea)) (q (w 0x1e542c948218aba 0x11c42c948558eba 0x14c4037812c90b7 0x1d2a096cd550e0e) (w 0x15e45b1474b8cb6 0x12bc2ba87849123 0x179c2968ca50bca 0xd5418f48a98a1a))) (q (q (w 0x96c162823a86ab 0x166458548c784ae 0x14c12b48e38b2e 0x504037853111e7) (w 0x249635c86ca9203 0x89412c827d0475 0x231a494c8c713ba 0x12c423a495d8e86)) (q (w 0x2c37b874b169a 0x14ac09d83e31aaa 0x277e17383da937f 0x4b438389dd1201) (w 0xd3c359412d8e72 0x1b0636086b29203 0x1c0c39e87371251 0x180c48549e98df6))))))) (q (q (q (q (q (q (w 0x95c4ee825893f7 0x9c21d86f69507 0x9c21d89d496f3 0x2e3e2988167096e) (w 0x2e3a5fcc02702d5 0x148c24989370ac2 0x4fc621c50d0a42 0x2d565aa85e898b3)) (q (w 0x229a632c6c70661 0x320632b865d1732 0x2d245b284870781 0xe141438762890f) (w 0x1d8e30c86dc850f 0x231a663c4730b25 0x12e44c04ccb8c32 0x34661f28a85168e))) (q (q (w 0x41c44789bf171d 0xc7435949bf87c6 0x310c5bc865d0cb6 0x11d25c7c53102ce) (w 0x136425881d113f6 0x20c5a6855302d6 0x14ac6aa86f7086e 0x168c0ac85290276)) (q (w 0x26fc5c783e3020e 0xf8c2b98561020e 0x143429085230926 0x1c0c18f49bf9a5a) (w 0x1bc0fb8418863f 0x14c425b8ca30106 0x2204096877f027e 0x7de090850d0222)))) (q (q (q (w 0x16f435a865f08e9 0x7dc43f49fb8b6e 0x7de4df81211a5a 0x1bbc5c7c3a70dd1) (w 0x27ec691c8971a3b 0x44409685a3112a 0x34b4440888f0a1a 0x26fc090888b03ee)) (q (w 0x1cf430d88c6825b 0xb144c08745097a 0x59a0fbc25704b6 0x1dc5a089bf8382) (w 0x4b6696812d023e 0x11d463f87431995 0x34b24fdc25707ca 0x35a2096c12d0b5e))) (q (q (w 0xed436d86dd0aba 0xb4c68c4ccb8e06 0x316268cca85126a 0x218c090887510ce) (w 0x1cfc4944d37825a 0x35a63ac87850e5e 0x9c017830104b5 0x140a186f69ad7)) (q (w 0x35be3a189289adb 0x275421d840b1251 0x35c623a87430e72 0x854109872f1add) (w 0x1442498d6c9adf 0x1acc2ae8d689adb 0x35a64f480ff1ade 0x35b4202843b0816))))) (q (q (q (q (w 0x14424980050a1a 0x185c4ae82129adb 0xc0443f495d84ae 0x35b4013802f04b6) (w 0x35b6286852d126e 0x3352492c3671249 0x148a6b7c3f3080a 0x34dc28685211ada)) (q (w 0x1ce430b8a829adb 0x3fc2ae87770d66 0x124c37b89d507ea 0xc0c27a4d7380a2) (w 0x1e3412d89fb1aeb 0x95c30c8c910eb2 0x1442498d73005e 0x14b4208840b126e))) (q (q (w 0x1854648478d8a1a 0x275407f855d0d66 0x10443c6802716f2 0x14b402884930816) (w 0x24a23c6c9370a1a 0x1dbc3bb873b0e72 0x19ac34e473b87ea 0x106461f84b905f2)) (q (w 0x1cf43a087a30efa 0x1cec017825b118e 0xfcc2028d688e77 0x144249850d0e76) (w 0x1df60a18b788e77 0x144249878d0e76 0x1cee49b850d0a5a 0x225c3c6c345141d)))) (q (q (q (w 0x1cbc0a186f88f47 0x96412b802f13ba 0x8c43be8051000a 0x124c09b80050f46) (w 0x14b4002873b00a2 0x106239dc9370a1a 0x1dec1f9802f1a7e 0x2a1425c87851ae2)) (q (w 0x24dc286852d00a2 0xd141d3833c8efb 0x1df44eec8970f47 0x24dc2498137000a) (w 0x1df669b873b0af2 0x275425c8a8513b9 0x15e43be80270876 0x143f58d6d0e76))) (q (q (w 0x148c24981371a6e 0x24dc286852d0a42 0x1df61808af28e77 0x332a39dc88f0e75) (w 0x8d44c049fb8e0e 0x11743a44ccb8822 0x34fe1a986b288bb 0x124c0028d6b13a9)) (q (w 0x12bc5e04d698aea 0x35c62c088949adb 0x1cee28685210e76 0x9b61368aaf1765) (w 0xa6a557c2490c5d 0xcfc1d083a50436 0x33526b9c041067a 0x35de091857b0b16)))))) (q (q (q (q (q (w 0x35e6011802b04b5 0x1cfc46383990ec5 0x95c17482f50e92 0x144011802b1af2) (w 0x35ee1808d788ec7 0x39c0434d7d8eda 0xe4411d8b6504b2 0x101420881cd072a)) (q (w 0x1d2c6bb84af0976 0x1c0c005870d0e7a 0x6740cf819b0df6 0x3ec0028d7d0246) (w 0x24dc286852d00a2 0x197432d86b28337 0x67e39e88c6833b 0x35f625784b90d39))) (q (q (w 0xfd2243c1d5090d 0x35fe38387771ade 0xcc26c0c2eb0e91 0x288a6c1c21f06de) (w 0xcb4198825b0762 0x1d226c2c027005e 0xc9c1b7825505a2 0x2d941cc83bb0dba)) (q (w 0x49c08a86fd0e06 0x36144fd4d87800a 0x27ee2918d830926 0x1d8c67a8703090d) (w 0x2d2407d8051000a 0x34dc39d888f10fe 0x121e49b850d0a5a 0x1d8e10f82a10661)))) (q (q (q (w 0x1d2258dc6bd1635 0x11d26c2c763166a 0x1b7436d84b90d76 0x87c5bc825a9b13) (w 0x36146c4839d0e92 0x148429184931636 0x14b402887070dfa 0x361600289370a1a)) (q (w 0xba41d8874f1b11 0x1aec25c88549b17 0x9626c6c6db0dba 0xfd421d840b0476) (w 0xed43a487750e7e 0x290c6c58d8d072e 0x19ec36e4d8b9692 0x339c35d86b29b1f))) (q (q (w 0x45428683f11ade 0x364e01689e89b23 0x10ec6cac40b118d 0x102c01589e89b2f) (w 0x1ac118888504ae 0x61c0c183390a9a 0xe3c105810b068a 0x225407d8487126a)) (q (w 0x1439d87eb1116 0x14b402881371a6e 0x22b2243c9370a1a 0x24dc29680511b16) (w 0x143429085230926 0x34624f4c32b168e 0xcac4f4857906d6 0x88410f8d85063a))))) (q (q (q (w 0x148c249852d000a 0x27a65a3850d0a42 0x22b42bc837d1a31 0xcc418e831b13f6) (w 0x145a389e9065a 0x124c49b852d00a2 0x27a628685210a46 0xe126c5c143126d)) (q (w 0x18646658a850af6 0x1c0439f875f118e 0xc6c16287630e92 0xcb4198825704b6) (w 0x14b40288221004e 0x14842918493126e 0x362c6c24d998a1a 0x144f483af1b32))) (q (q (w 0x15e42b449e9968e 0x25a40e284b90f0a 0x362e35a8935150a 0x2d1c58d8d87115a) (w 0x14409381150dfa 0x1aec3c24d87800a 0x147c22586b3091e 0x239c2028d9119ce)) (w 0x61c0c1854d00d6 0x2444401820b068a 0x45437e810b0a1a 0x6cdc005024e))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,548888),(4,67),(5,1805979735667294212),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,702641815212294172),(25,7969822190145161576581),(32,235),(46,554003234286264358),(49,562985691710398505),(51,13356171399),(74,7416248718502241697832),(88,44531328547216897752445456897255014404),(98,544759511306622050728527675525),(100,119989023840511190087385094),(101,66800826099900788803485832),(107,141574414202818588480566331471958793928708),(112,69825968529475),(117,2251609940426824538008949281472556),(118,7896134315035445108887),(129,7969822190145161552008),(131,391835709247488007),(134,168797668150216573936684183442075429158916),(139,14942159953224739758086),(150,4464580488033418420249),(200,986374640124461203),(205,17281870721989794184665947237509169173),(206,7181320242),(207,118478567704390695104086022),(208,1148541614467260566),(213,15089819494550180372486),(217,7564052382712138514580),(251,79328117714731251028505786785693058710411083075616774),(263,27112816739),(264,26643054691),(265,27381252195),(266,26106183779),(267,1941645),(273,1315075283132653572),(274,1315079681447600132),(279,94569275629700),(284,1324083581899038726),(285,1324114368627269638),(287,8634116660276118233255),(293,1035923583082487942),(296,6789149499135154405470),(302,2150187984958800258232302042628102),(304,69827377856572),(305,1035925232752582793),(306,3800466180030908145689),(307,58337681405923517195878537),(309,4685968447862754492454),(310,6789077428895189098590),(323,307041168638452088749129302044),(327,57180980633648),(330,2251609936497483573855380341899308),(332,15089914069593136472110),(345,7969961819876021706900),(348,92370050850948),(350,8744747577974843482260),(351,67103352950413652806238343),(395,1328598175166021636),(399,19949416080169151068422148),(426,1819488887564034066),(430,105565801250971),(438,68725651234845),(453,4612122914324849532953),(454,12685009052),(465,9408893426020367302818),(468,69825297276990),(474,14905541226988472623148),(479,292768064666337297),(482,563003284902903825),(484,963883583378350217),(485,32040297801484556246286402),(487,2535571103424878000936832075251758),(488,7969961814928219381896),(489,5704802357),(490,4685968447862754295870),(496,80273342496835),(500,1040449724912705683),(501,887298196832829572),(502,896305396087570564),(506,1459208065542299652),(507,1459212463857246212),(509,7969916788280344584325),(511,5172593874692591660207749412864133),(512,112163609419908),(523,12027664488512367419398),(524,12027736546106405347334),(525,12027736550504854511622),(527,1148545463832142025),(532,8191327264457945718919),(534,1035945575865450695),(535,963883583378350214),(536,1035941177416278150),(537,1035945575462789254),(538,1035945575865442438),(551,3837138962656239230993),(552,1062960026334036105),(555,76775054556173168509583520),(557,47834259308569),(558,32040297616812779986280454),(563,1472713363241877508),(570,15053020595190753755202),(572,923326993851793540),(574,35738288857105),(575,932334193106534532),(577,468430992672546863),(578,986377388634980484),(579,27916364077115822213694044802598207529),(580,119860593524899),(595,631420150497895525068597076118),(596,8302025743298712903840),(602,436900846203305999),(607,69824827482185),(608,10810269458237556883522),(613,8301940153461960220805),(628,53330676514857),(666,118209849376921),(688,52232909922324),(695,5839020054),(718,15034196124),(720,436900845800595473),(723,427876601364160532),(746,64987179224159200287596694),(761,20771337609745775615891122542405337132),(774,1012666085185398941849200246788),(810,55616823422432118175875205),(815,563017029469773901),(816,175807434773135138068101242884),(821,1639378441399271468),(823,15906472108),(831,314470321470415540720478142508),(833,13503584176538181550126),(837,139654017630414),(838,131407076245678),(839,139654017433774),(864,1000293637481139055464473378866),(865,15503532103),(891,22972247214609227875139588),(892,1751936540138848260),(893,1769950938648330244),(894,1787965337157812228),(895,35738289143853),(896,1751958533056086060),(897,1823994134176776196),(898,3318039),(899,1842008532686258180),(900,53332488618049),(903,3252489),(904,66525352976425),(906,3318029),(907,9924825746548594450498),(910,3318031),(913,3350805),(914,833250047998459944),(916,3350811),(918,3350817),(920,3219749),(921,3252517),(922,3285285),(924,3350821),(925,3407744426338527382975780057587732),(927,3252519),(929,3350823),(930,1769972931565568044),(931,1787960941393371154),(932,1783483730447679532),(933,1801498680323637266),(934,1819512527466643500),(935,1842030525603495980),(940,14352044320389790793794),(941,14499618272979467206722),(942,14794766178158820032578),(945,238717721305751572),(947,3350845),(950,232759024658408804971605827588),(952,3252549),(953,3285317),(954,3318085),(957,3252551),(958,58830851940393),(960,14942340130748496445506),(961,761196308224704647),(962,14610298737421724516418),(963,127008023060649),(964,4362461201),(965,14757962780698666025018),(966,1148524018992881814),(967,382843355748802585),(971,3318109),(974,8634089654623218638983),(975,15053110685878018850874),(976,3187055),(977,140200685805718),(978,80273342496875),(979,756685010740740136),(980,37480722203628425615786028),(982,900800198816596040),(983,80273342496852),(985,864771401797632064),(986,80273342496892),(987,1143994578694602878),(988,963850593599782998),(989,1035908187637710950),(990,684627416702812184),(993,77077655090075135861039257),(994,657604719426961424),(998,65289410679062857581273238),(999,37782953658532082641051652),(1005,172881721430937055523735967324806670811140),(1010,68725181653069),(1015,123314344747336099095494722),(1016,1008886589873487968),(1023,67793163348700147004681933274860765188),(1027,3837386660635610390535),(1032,4612122903329531928601),(1033,80273342496820),(1040,441403896880578610),(1044,47833453633555),(1046,463918595274121235),(1048,4058752127208774099017),(1050,119860593524820),(1051,54429382639636),(1052,707149264137011284),(1053,864775251229179968),(1054,17249058913),(1056,54432000286740),(1058,1324083581899038729),(1060,423386199231766547),(1062,8560118005452407775367),(1064,10470203527),(1066,2515281263158786803703400460992540),(1067,463918595878494230),(1069,105181121531399714988720156),(1071,170158797455621243920695779439963656994820),(1076,85766269542453),(1083,436895897461628957),(1089,2150098844208105591415719610859524),(1096,68725584339004),(1101,2150098844208105591415721020260358),(1108,980480551227332701892322541600),(1113,119860593524856),(1115,53330676531241),(1117,139654017433777),(1119,84122774044792),(1121,9408893443614701092999),(1122,8633945523490613698722),(1123,88859885123832280323784710),(1124,9408893421071289827478),(1125,292763116058705949),(1127,80273342496888),(1129,382851052867067933),(1131,69823350874141),(1137,8302030241949530955840),(1145,3837242545447534395399),(1152,549493036112388155),(1158,130857387499718),(1163,752161617890566214),(1168,57430765509114435138805830),(1170,68726725025851),(1172,5963751411892368446702149406081028),(1176,463922444504809545),(1177,463924093772251215),(1178,69827377741886),(1179,51682885672982),(1180,563009333223923780),(1181,77077323026176458423279776),(1182,8560226109437932273797),(1183,53332152991769),(1184,382838957635182617),(1185,1148536666665377990),(1186,69827176489022),(1187,66498963579883003948712076),(1188,51682885394454),(1189,50583374045204),(1190,69827377725500),(1191,1013428127551529110),(1192,270245118056046617),(1193,977365239832772680),(1194,977347096280104984),(1195,833250051756654632),(1196,77077323035185857238147232),(1197,977365238222061640),(1198,31435724085085068981239814),(1199,977365238222078024),(1200,1049444271125954600),(1201,101715093749800),(1202,101709120864280),(1203,127558852591785),(1204,563017029335531597),(1205,7084009138750291968040),(1206,1044962121573015718),(1207,5608269612853527642136),(1208,1040450275608436886),(1209,833231906056503320),(1210,69826371108947),(1211,7933005284632488460420),(1212,8006751703237483102272),(1213,9371923354684687646792),(1214,1393962650317358500624415881583126218140696582),(1215,47834460635158),(1216,262470492037476332793191841836),(1217,101166412382343),(1218,12349259839),(1219,855785095612776583),(1220,55616491367525793297227912),(1221,101715093651496),(1222,833251703238492188),(1223,101715094102056),(1224,855785096015585430),(1225,1148546560659128482),(1226,725163659089150004),(1227,725163659089313856),(1228,725165861937872960),(1229,1044936279962443912),(1230,47834460618772),(1231,69825297342526),(1232,382843355748802580),(1233,127005942423702),(1234,999920078253432979),(1235,12349366422),(1236,1143998428126150782),(1237,572025878662783005),(1238,65289410570967669760229521),(1239,53198639728292136364343429),(1240,65289410679057909309161617),(1241,65288783381671362859958405),(1242,45633759518740),(1243,35738154770464),(1244,6510272579),(1245,53332622934081),(1246,69823350833184),(1247,427860108219940872),(1248,262468981064678267941168398340),(1249,163423802254450952530827460612),(1250,8744801638214412869768),(1251,53332622835777),(1252,122604070346817),(1253,563003286044147789),(1254,572010484829143110),(1255,69825498578969),(1256,13825794191),(1257,436900846605959197),(1258,262470492037476336092465086468),(1259,69827377856604),(1260,54431530385428),(1261,436895898602479645),(1262,869278850789392436),(1263,9445602264933595349041),(1264,53332488560672),(1265,35738288988192),(1266,562985691106377760),(1267,68727664549933),(1268,21103604041397219765742288095919931412),(1269,85767611424789),(1270,127556503052325),(1271,50583239548948),(1272,414377898519330836),(1273,69825498677280),(1274,563017029805154357),(1275,83015275585556),(1276,563017029805252677),(1277,778587062877541667083582153164919909019811103223325016070),(1278,436889300727308296),(1279,436889300727308313),(1280,53332488618009),(1281,53332488560665),(1282,62871263824369476659413128),(1283,67623992074260),(1284,4612100396326712680473),(1285,50779496524210752050233369),(1286,58034638010511503456010265),(1287,1148524020200947862),(1288,563009333223923732),(1289,88512363921416),(1290,68725651431484),(1291,563000536661000252),(1292,7379400237759766667285),(1293,382835108740366361),(1294,109960827248721),(1295,66497856775238581375606917),(1296,864776896871931929),(1297,69825297104947),(1298,436895898602676292),(1299,436895898602283028),(1300,140754603065537),(1301,6235720156976914792593),(1302,129757941899301),(1303,328780366661976069),(1304,69823350931488),(1305,549493036447842323),(1306,238708374114467845),(1307,62870636653085369849487502),(1308,53332153073696),(1309,68725651243059),(1310,563000534983155732),(1311,1040437078246555688),(1312,62870046267194771252543621),(1313,382841706011574301),(1314,562996686222671901),(1315,53332622934045),(1316,53332488224785),(1317,68727664451629),(1318,7674552683927042113669),(1319,68009493773195773224362132),(1320,35735805804552),(1321,69827176357953),(1322,4381493223491685054086858595696774),(1323,562997787881611284),(1324,562997787881807901),(1325,3837251556495415623705),(1326,328789163828887577),(1327,495453140528291910),(1328,4058752127208035762198),(1329,562997787881611289),(1330,562996688168656916),(1331,69827176489054),(1332,633897540553135672388972970128),(1333,4665489063924219245439207366377620),(1334,1013430327178879174),(1335,118761685827731),(1336,118207634505848),(1337,140202833797313),(1338,139646030569559),(1339,8633945525139679756445),(1340,79170273615924),(1341,139654017376430),(1342,8486475169635755163801),(1343,1035941177416278159),(1344,633896029395834128106291200157),(1345,88255421988844984502124548),(1346,69827377872990),(1347,118209849352345),(1348,77379554476576516559077533),(1349,65289410679057909577621637),(1350,130857386434599),(1351,105011884302430),(1352,139652339040351),(1353,127006345199791),(1354,633896029395852146902847193233),(1355,140200686059686),(1356,127558852092039),(1357,8781699627763375603878),(1358,69824827531286),(1359,468414497984487432),(1360,8744639486635178786949),(1361,3837283095438514528273),(1362,9408911456353338753065),(1363,127005942268039),(1364,4058752127208035786790),(1365,70126220906302428157116551),(1366,1148541614534877334),(1367,127558852591751),(1368,572016533284118576),(1369,140202632265839),(1370,572025877857574941),(1371,53332622778397),(1372,69827377684545),(1373,684626311486185496),(1374,79170474745897),(1375,562996688168853533),(1376,69827377872958),(1377,900805692213436477),(1378,1035937871297044532),(1379,69827377684542),(1380,68725987065885),(1381,119989355976491107170304004),(1382,14942340133497879494722),(1383,126452360929332),(1384,35738288914449),(1385,574469467638996422422275620996),(1386,85770296107069),(1387,84122774044724),(1388,544994933439070225),(1389,633893310382813301942974087313),(1390,436899746289295385),(1391,6493974569610130817105),(1392,468427692459982856),(1393,2150190453584585897409895756611588),(1394,752191854459879465),(1395,8633945523490613641361),(1396,7121289990348714803263),(1397,69825498669118),(1398,15053020599039849799746),(1399,53332488708128),(1400,140754602025055),(1401,7181500464),(1402,9408884439712303276198),(1403,869296994543140880),(1404,50583642480660),(1405,8264830478786988376160),(1406,88520819679252),(1407,53332421550148),(1408,53332421550112),(1409,46731391868947),(1410,468430992672219143),(1411,1148536666665377993),(1412,85771571437601),(1413,981897982156210240),(1414,62870636594536924620849285),(1415,1144034165945630846),(1416,62871559003799854209179781),(1417,130299510718544),(1418,88859885128367218314510342),(1419,53199119357155448965939336),(1420,53332488593440),(1421,8523595835),(1422,17593863831559),(1423,14647097636780345917465),(1424,7181500496),(1425,328785314934104086),(1426,876604),(1427,117268165960611931365933084),(1428,8265010643116404113568),(1429,69823350702097),(1430,8389484636),(1431,68725651243067),(1432,69827176046639),(1433,6174711875),(1434,69825296998447),(1435,12433582936723997425730),(1436,468430990793400358),(1437,108307734503444),(1438,68725651152941),(1439,68725651284027),(1440,382828510462550021),(1441,3837386691975785865248),(1442,9683496604854182252543147880195922846789358632964),(1443,8523702366),(1444,69825297129531),(1445,1787996129121157170),(1446,3837283095438648746009),(1447,572024229395554336),(1448,328785314934104084),(1449,68723839295520),(1450,3579082728200118837280),(1451,1148541065181528254),(1452,7969880750134456926341),(1453,12752191511),(1454,69826370846779),(1455,579421832775745762476176982148),(1456,9445746396616225054880),(1457,68725651497020),(1458,14905446628855839596585),(1459,981902380337037398),(1460,68009493773195773224362134),(1461,3837206520499544596488),(1462,999917878961684551),(1463,139646299021407),(1464,3837138965954975301639),(1465,3837386685927331012676),(1466,563003286044188704),(1467,8265123243004034801759),(1468,22972210321121080456060934),(1469,8523395679932774949014),(1470,8560262142083443769477),(1471,1153061707776245966),(1472,999917878962102407),(1473,66498484090639526938181777),(1474,562996688168656921),(1475,56631426146377),(1476,12027664488512367419431),(1477,468430992672694351),(1478,17614238560735380151456110419145769004),(1479,140754602934465),(1480,292766964148019217),(1481,53331683303456),(1482,1148538315999994054),(1483,5172564151737207253092909745405990),(1484,563017030878896181),(1485,563003285440184340),(1486,53332622934089),(1487,101166210342935),(1488,77379554490087314904653984),(1489,69521536635570077278847113),(1490,127556503502957),(1491,122060287959193),(1492,69827377766429),(1493,53332622778400),(1494,118761685827737),(1495,50780529785106249844572200),(1496,563003285440069692),(1497,69825901346878),(1498,69825901371457),(1499,7969822190145161560199),(1500,8560194582591139020881),(1501,62870636653085369849487496),(1502,58337681387912967379746973),(1503,6198813158030546354216),(1504,53332153073729),(1505,55616491367525793297211525),(1506,69825297277007),(1507,17614177713508382658974751463701684228),(1508,1144006670839177256),(1509,69824827531289),(1510,572025877857476637),(1511,563003285842878496),(1512,563003284903239712),(1513,563000535318634528),(1514,563003286044188752),(1515,65288783422205409042309253),(1516,2150158272886700134584117446836249),(1517,238708374383042582),(1518,972895727280791687),(1519,6510329873),(1520,53332488675357),(1521,981897982155882520),(1522,8560329682881567031432),(1523,35738289143849),(1524,20771398479255089426386499275313020934),(1525,17614096554156082342047530916287782932),(1526,127004935659670),(1527,7969930299079226761349),(1528,4464440867097980248072),(1529,1144037465621381325),(1530,29139004497942),(1531,1040449724912705686),(1532,310765968152494085),(1533,563017029805056045),(1534,53332622778385),(1535,8560068465856640852101),(1536,7564011843719496237213),(1537,1787953244006555652),(1538,544758906216522944908151144581),(1539,77379554490087314904318097),(1540,118761685901462),(1541,53332622934041),(1542,292768063391268881),(1543,1076417492459208774),(1544,35738289045529),(1545,122060287959175),(1546,1013431976379072665),(1547,328780366661992465),(1548,53332622385169),(1549,8560329682881566802053),(1550,15503769769),(1551,544759511306622050728527675537),(1552,1044962120633229447),(1553,563000534513369133),(1554,68010268698602297154412704),(1555,1148541614467629206),(1556,69827377815614),(1557,35738289143833),(1558,16040902799),(1559,292766964349378577),(1560,8302007728900203028615),(1561,12886450351),(1562,53330676531217),(1563,1153061706366836926),(1564,2150145887743171632728848044654617),(1565,495453138514878481),(1566,495453138984640553),(1567,12027736547755672788998),(1568,562985691106394148),(1569,32039744336098752479805460),(1570,436884902144081949),(1571,57179973738535),(1572,65289410679057909309161607),(1573,53332488675353),(1574,53330676531260),(1575,140203236270249),(1576,53332153016352),(1577,7969898764533436194951),(1578,69824827367446),(1579,105007723020329),(1580,3911101603527679746068),(1581,118209849401479),(1582,68723839320093),(1583,1148541614467629209),(1584,69824827367449),(1585,122601385639958),(1586,4612176961917619044372),(1587,130857454854319),(1588,53332622876701),(1589,572017632124526614),(1590,65289927187891973176606855),(1591,83019638169685),(1592,4021858626415561875526),(1593,122604070322279),(1594,572025879535558743),(1595,8560194582591138570249),(1596,563003285574426644),(1597,3579091739247060246597),(1598,70126220897290830721892486),(1599,307042379040141845761037533250),(1600,105561505751093),(1601,70126220897290828708626566),(1602,8560118009301033877637),(1603,554661821920362761248994148500),(1604,53332018831392),(1605,8523409192380991725769),(1606,20604575576080295545902334265063079940),(1607,65289410611503914898604180),(1608,69826371084375),(1609,8560262138234817019975),(1610,869295894897672342),(1611,69826371051545),(1612,50033618206745),(1613,252563344724350999821138575364),(1614,7969862722541807911060),(1615,468426593351049284),(1616,8634089656273022886021),(1617,47833118089224),(1618,53332622811168),(1619,69823350931481),(1620,707149264137011320),(1621,101716167983128),(1622,12876304794493026664514),(1623,130857387614409),(1624,69825498456124),(1625,262463237744553761983627837444),(1626,3837386691974174916615),(1627,5476483349289677751891024563798022),(1628,51682885648391),(1629,963880277930328145),(1630,15973802153),(1631,2150158272886700134584118252052486),(1632,178283313818643190094904737796),(1633,178283314408939000453610389508),(1634,163426221028544491710826299398),(1635,105181121580940961096761372),(1636,32038674249289998237229062),(1637,144296839210555928168030771995941166981159),(1638,495453140125556784),(1639,544472392338743929706584993514618278592562),(1640,534845713794706710874597507192),(1641,1008926177124515936),(1642,262470492037476332790507159556),(1643,1157548814259380416),(1644,122060287959187),(1645,85765463941141),(1646,2150173130585465956269840052797468),(1647,38883833842328280688153713251624009861),(1648,1062977068563013765),(1649,572024230133956687),(1650,572004986935435337),(1651,245138425051357206955090681877),(1652,47830903496724),(1653,47833118089236),(1654,427877702889340951),(1655,14647012045846229434372),(1656,1044962121572753543),(1657,64987179116064012466552977),(1658,163423802254450953630540414980),(1659,119687567288493311217205314),(1660,562996686692458525),(1661,9408911462960945528994),(1662,17614096571487847391846150224063021060),(1663,563003286044188737),(1664,69824827506713),(1665,130857387475113),(1666,13745371881480),(1667,382835107062530056),(1668,52231164887063),(1669,680090276534099976),(1670,12752191527),(1671,2150173129678439523142843855552528),(1672,549710667369743584149977751590),(1673,69827377815649),(1674,20771337592410081520240230993746149422),(1675,3837283095438514528281),(1676,314474552378742798596153229356),(1677,55616491367525793297137797),(1678,140202833854657),(1679,3837161484502867968005),(1680,11140587543),(1681,1013431974902087732),(1682,864788446912544809),(1683,17614096554156082120614521895129235460),(1684,436884902143983641),(1685,68726725238869),(1686,51682885672985),(1687,968378385838686361),(1688,3837251556495415607321),(1689,144297005627674727207321776929832091926532),(1690,572025879065780257),(1691,6198651001501764984857),(1692,32989308690468),(1693,14647174208971610841094),(1694,76775091580282199944462496),(1695,441397847553171506),(1696,3837359658831538552840),(1697,68010268698602296885641361),(1698,17614238568165740802326436309092384812),(1699,21104030006664844438919634463823872044),(1700,140203706269759),(1701,3837161480654375944197),(1702,68726725271643),(1703,4501284810151336255514),(1704,123315045764145496331927584),(1705,14610393324560650289196),(1706,15089828501747556081668),(1707,68726724976693),(1708,20771378196846996932004104412875571244),(1709,2150158270771006118243477641109550),(1710,69827377815646),(1711,436895898468458528),(1712,2150158270771006118245676664365100),(1713,2150158270771006118245676865724465),(1714,486445940602413104),(1715,563017031013433421),(1716,144297005506047126508889378080347314790424),(1717,468412298760101893),(1718,436896997912928321),(1719,144294679154210597108698960016868626284550),(1720,53332555767860),(1721,106115221520534),(1722,831924723608170158330560782377),(1723,2150165700526935801809428260470790),(1724,468400752277233669),(1725,468410098126069765),(1726,59380607868999),(1727,144294679154210597108625164031722044571652),(1728,119687567112827634096349201),(1729,292763115857453076),(1730,1416241617112139754529934650778576146443419652),(1731,2141044419783206360508110230737279287629635605),(1732,1010197459362776192571587182654),(1733,65799361966890049294817884093165355031),(1734,172884047579944536523232365190066219761692),(1735,69825297104943),(1736,1416241614287347687134003805873288013120970758),(1737,17282032921839153434184896517333123078),(1738,5963285941298592584768732987981830),(1739,5963285941298592584784126486544390),(1740,1416241617112139754529935130497520798649188357),(1741,1183198812476265248810118245581576499015919942105684942854)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2533235,get4 s2533235 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2533235 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x224458d89691a31 0xc941938d9b0d6a 0x1445a38137043e 0x24dc29689e91b0e) (w 0x36544734d198a1a 0x61c0c1854d00d6 0x2444401820b068a 0x1cf46c38d191b16)) (q (w 0x49c08a86fd0df6 0x4dc00289e90216 0x24dc286852d00a2 0x121e69b8487168e) (w 0x1b5c1aa84b90f01 0xd565a386ab1446 0x332c4f4c73f118d 0x179a665c2570e92))) (q (q (w 0x34666c484af037e 0x15fc58d82f91995 0x35e428f8aff166a 0x1db4011802d0056) (w 0x1445a3800518d2 0x1cec49b850d0a5a 0x275257fc4871a6e 0x1b6a6bcc9331262)) (q (w 0x1b726c3c6bd069a 0xe1412c83b505a2 0x26043b3843b166a 0x2d1c3f7825d0f02) (w 0x361c2c0857f0aea 0x10143ed8c8c9b17 0x35e46c38d8b0972 0x87c6c2831d0656)))) (q (q (q (w 0x14b402880050442 0x15d429189db126e 0x143429085810afe 0x36646c247db968e) (w 0x1f6c196831d13f6 0x1445a380050a42 0x1f6e49b850d0a5a 0x2d1c2bf8d190fdd)) (q (w 0x6fc2468d8893f7 0x147c2f285e1191b 0x143ed81ab13f6 0x14342968051168e) (w 0x121c69b8aff126e 0x96416886a0890f 0x365c37b46a185da 0x2bfe1ca83ba8fb7))) (q (q (w 0xc6c190874916ca 0x35bc107855d0d66 0x1bf438186f70816 0x124c002850d0442) (w 0x330412d4d1980a2 0x1cf45b287891b2e 0x1bf437d87030e92 0x32da6c2c051000a)) (q (w 0x332c38e84710abe 0x2d9417f83b1076e 0x9c12b825b058a 0xcb4198831b1b0a) (w 0x124c0028d831a32 0x1a843a443b180a2 0x15e4359866b0636 0x35bc21c820f0aba))))) (q (q (q (q (w 0x2de437b87ab0816 0x87c38386fd0e06 0x124c002850d0442 0x1bec39e87da8d43) (w 0x14429085230926 0x1c7649b850d0a5a 0x1d7c2bd85790709 0x1d8c16287011996)) (q (w 0x1c74013825704b6 0x1a8419683310636 0x148c24980050762 0x143429680510a42) (w 0x10141fa46a1926e 0x1e4c3ca87590ee6 0xf2a38ec4930b26 0x8523afc4050816))) (q (q (w 0xfd44ea876f0822 0x1c7436286b30ebe 0x1e0436047db8926 0x1a82360c4050ebe) (w 0x229a350c9370286 0x1ff449387a30efa 0x1cec49b81370d42 0xee2350c4871a6e)) (q (w 0x9641ca8cc103be 0x1c0c37e8b650e92 0xe441ad4d19800a 0x339c10786171a32) (w 0x14342ae855f0d66 0x49c00281150e06 0x362e1938325043e 0x34660028ae31a31)))) (q (q (q (w 0x1acc1b1855d0f3d 0x11bc6634d958652 0xe9c4198992998f 0xbb43a44d998082) (w 0x12643354d9b85f2 0x16242bc87849b3b 0x36866cc83409b3f 0x229a17bc2f71b01)) (q (w 0x242c493881f0f86 0x360602088530ffa 0xc8c5b282ad1a31 0x346600287030636) (w 0x32da6d1c3450305 0x330412b4da583f2 0x1bf43a482f7058a 0xdac69c4da7800a))) (q (q (w 0x36a666088c69a73 0x36ae1c883950e91 0x33c1678cc104b1 0xd940cc8749039a) (w 0x1bf46d581d50772 0x10ec6c94199800a 0x27743f543b98816 0x123c129844a93bb)) (q (w 0x362c6d585930776 0x1e64092821f064e 0x362e28e80050356 0x9541dd83950475) (w 0x365418d832316ca 0x140d5850d1b16 0x1e646638ce70816 0x362e09280050356)))))) (q (q (q (q (q (w 0xf0a42dc46b10b5 0x185c0ef86b30646 0x1412d82551982 0x36ac1b18d4e9b27) (w 0x157c6c982f516ca 0x1438186fd0aba 0xd8c5b28d329b27 0x126468c832906de)) (q (w 0x1c0c6c985930936 0x1442d8c9b198e 0xc9c6d58be69a67 0x362c6998d93843e) (w 0x1bf4092850d198e 0x1cf40d587990e06 0x3ec02881270df6 0x12e461e4cc7800a))) (q (q (w 0x16245928475095e 0x6ac66383731122 0xeea663c00500a2 0x35bc6d586bf16ca) (w 0xc94193819d0d66 0x339c1f88d97043e 0x1cf438186fd0a1a 0x364a699c1270df6)) (q (w 0x362e00280fb0dfa 0xca41b783631b09 0x125c64d8d8b1a32 0x1bdc235846f092a) (w 0x1407d81271a66 0x1434663851f00a2 0x112c0408da488df 0x164c1408357091e)))) (q (q (q (w 0x1e642ae879f06b2 0xb3416781cc998f 0xb2416381cc9a33 0x32da699cd1904aa) (w 0x63a65bcd33073e 0x2040fc8cb70abe 0x1acc18d8325118e 0x102c6738d9f198e)) (q (w 0x6ac286852d080a 0x1cac393871b0ed6 0x49c37d873d0dfa 0x14740928d81000a) (w 0xb1c0fc81cc998f 0x1a72164c2f70592 0x1acc30a869f1aea 0x326c2c9866b0aba))) (q (q (w 0x19ae002805110b6 0x33c16a81bf01cd 0x33e00282591982 0x63c35986150592) (w 0x1c9c3cf8ae30e92 0x1402886fd0e56 0x7e40de80e485ab 0xd5c1818da481cb)) (q (w 0x6f614086b306b2 0x1a940de86150d39 0x126424781bd85aa 0xc94335846d0936) (w 0x1c6c3d58791043e 0x216c64d86fd0e56 0x3ec00280510f32 0x2b8c6d3825485ab))))) (q (q (q (q (w 0x37c351466b800a 0x73406d86a281bf 0x954660861901be 0x32da06fc00504b6) (w 0x37c3c8c2f703f2 0xc6c335827d073e 0x1bf4395871b0ed6 0x37e0028c9b1b02)) (q (w 0x36417b834d0399 0x185c660825501ba 0x37c19486b312ba 0x1bf42c9855d0abe) (w 0x1442d8c9b1b02 0x19ac3c882ac81bf 0x1dac18d8323031e 0x1bf439587270e36))) (q (q (w 0x952156cd81000a 0x1e7c15086b30c2e 0x3640e6455d870a 0x185c660825501ba) (w 0xd341a886b312ba 0xca42ae80d986a6 0x11b424d8499055a 0x216c64d82d501be)) (q (w 0x3ec37e87610f32 0x3766c0800500a2 0x93c06fc0e51a31 0x1437e872b019e) (w 0xb1c0fc8b44819f 0x63c3a480cf05ee 0xc9405a86b30d72 0x1cac3938713043e)))) (q (q (q (w 0x33e00280fb0dfa 0x360437e82f701ad 0x1bec39e88c71982 0x24dc286852d00a2) (w 0x83c0678d39000a 0x367c25784b90822 0x331c06e85890af2 0x49c38186fd0356)) (q (w 0x3604028800501f6 0x24dc286852d08de 0x37c12c40cf824a 0x159c35f87490592) (w 0x87c19280b50d66 0x339c1f88d971ade 0x494286843b0872 0x1cf437e872b0e26))) (q (q (w 0x3ec02881270df6 0x1b440de40d7800a 0x1c6c10f8325064e 0x14464d86fd0e56) (w 0x157206ec0fb000a 0x1bf43b0866b06fa 0xab419480d9000a 0x125424b8c9b01ba)) (q (w 0x1bdc235846d091a 0x6ac067851f01ae 0x1407d8051024e 0x1434296846f1b02) (w 0x121c69b8125126e 0x66c28f40cf8d42 0x1428683b901af 0x2d941b283bc81b3))))))) (q (q (q (q (q (q (w 0x1c0c37e81991b56 0xf0a06ec1d5000a 0x1d2c06e82f506ea 0x143b6800b03aa) (w 0x1434296805101f6 0xb406b40dd926e 0x3ec69b80d901ba 0x143429680510d42)) (q (w 0x1a9206bc0cf126e 0x37624680d9892a 0x102c23a87430475 0x277443f40df880a) (w 0x24dc09b84871a6e 0x1bda067c0d7019e 0x35e29085230926 0x2f02072c4950da1))) (q (q (w 0x666286852d0872 0x148c0d5877d0fdd 0x14400281990a3e 0x14342968405126e) (w 0xc7414086c08333 0xfc42868d6f01be 0x249c3d188a681bf 0x1406f819b8ffa)) (q (w 0x178206fc051026e 0x10e412c80df0aea 0x143449b852d0876 0x248c3f740df8332) (w 0x37c28f85230356 0x101449b8051000a 0x147a06fc50d0a5a 0x34fc195419998f6)))) (q (q (q (w 0x1d7c6b7831d0d82 0x6ac29181bd8a1a 0x14342ba857f0fde 0x66c0cc824f880a) (w 0x4dc00280df0602 0x143449b852d00a2 0x37c2c0819881bf 0x333a06fc50d0a5a)) (q (w 0x1dcc1b183b3042a 0xfd419585e70ede 0xc7449984af0972 0x14b41d88d690006) (w 0x15fc2ba89370a1a 0x66606f877d0a3a 0x66e37b8b791a3d 0x6743598d79041d))) (q (q (w 0x87c3b3838506a6 0xcac19687770eea 0xab6001831d07ea 0x229c164c3a70681) (w 0x8c41628ccb124e 0x1d8c19682570636 0x1bdc5bc819b0442 0x1428e8199055a)) (q (w 0x14b402889db026e 0x15d406f89370a1a 0x78c45441998afe 0x1407d81270dfa) (w 0x66e286852d00a2 0x63c12a8d330475 0x732156c31b064a 0x1acc3cf835906ae))))) (q (q (q (q (w 0xa0466742ad855a 0x96412d823b064a 0xab40df81e11982 0x1cf437e87270016) (w 0x83c00280fb0df6 0x1c0c49984b90976 0x14296805101f6 0xc9417b8da88017)) (q (w 0x1bec39e86fd0636 0x367434e42ad800a 0xab4359879f04fe 0x3ec381820f0f56) (w 0x12bc25c800b000a 0x6ac49187ef1266 0x15d40cc8523024e 0x14b402889db000a))) (q (q (w 0x2e06f89370a1a 0x49c37b848d0bc1 0x2c290851f01f6 0x14342968051000a) (w 0x121c06780df126e 0x12343ff400b9a6e 0x178409381ab095e 0x1604290851f165a)) (q (w 0x14b402880df0016 0x34dc002850d126e 0x2254005c0cf090e 0x178a06fc0cf0b02) (w 0xee437b81d7091a 0x14401680fb000a 0x147c296802d0eda 0x33c69b850d126e)))) (q (q (q (w 0x2e06f800b0e76 0x147c296802d0cc1 0x33e002850d126e 0x10340de40df98d2) (w 0x6f622483f48333 0x9fe1f8840d1add 0x11d429881450355 0x45428683f104fe)) (q (w 0xb562df85b9055b 0x514298804b11e5 0x16e423a81ab05ef 0xeea1a9c50d0b7e) (w 0x21541b888cb0386 0x124c3d486a50bb6 0x148429185611b06 0xd5e180828f0efa))) (q (q (w 0xa3c16a80dd13a9 0x35921acc5b9024e 0x147c1b2c8550932 0xa3c28685b906b2) (w 0xec15c4375824a 0xa3c2ac83648077 0x2bb406c84748573 0x1a9424a87a881b3)) (q (w 0x87c19383c30bbe 0x1df406c81ab05ee 0x14341ab8301051e 0xc9c17b43658b4a) (w 0x1fbc2ee81ab0786 0xa3c3be83650a3e 0xdd428683570602 0x1434180877d06ae)))))) (q (q (q (q (q (w 0xd5e0058d37000a 0x6641b2c1450a61 0x88418e89d50e0e 0x11d428683310656) (w 0x95419086b28333 0x1a7c33b82d1041e 0x1d3c3c587a905da 0x21543ae836906f6)) (q (w 0x16fc566819908ea 0x148c2b084930a1a 0x248c002850d0a42 0xdd610d833a8333) (w 0x20941d383450f86 0x24bc45688031222 0x66409283b18082 0xee603582588333))) (q (q (w 0x2c69b85af0331 0xdec198419986ae 0x17040cc4357843e 0xc7438341998016) (w 0xba4147847488df 0x8846c1889b0e0e 0x121e195831d0662 0x26040398b6516e1)) (q (w 0x30f224dc9d50f02 0x121c24d84b1097a 0xcac59282210636 0x121e1b98d830662) (w 0x11d224dc5c11b01 0x1c1c24d84bb8b7e 0x1c1a24dc005063a 0x14c42df84750286)))) (q (q (q (w 0x126c0ce832b0fb6 0x16242438581157e 0x1429185610a42 0xbb412c449b8a1a) (w 0x27544c080730466 0xfd43b88d9a8abb 0x11c027844904b2 0x157425b84b10a62)) (q (w 0x1418d8321164a 0x83a2afc2f7043e 0x112431083f50eea 0x12c425e8047009e) (w 0x1f6c2ae86b30a62 0x674195836b0d8a 0x126c17b821f0abe 0x14842c48581157e))) (q (q (w 0x143400285230ac2 0x2b041a28ae88937 0x242c4538d810416 0x7da2aec6590ffa) (w 0xb9c162855d1996 0x1abc18d836106fa 0xcb4198825704b6 0x126c0008221004e)) (q (w 0x15842c08589090e 0x2afc00285210a46 0x12541a941f78a1a 0x1aac28e86cf0cae) (w 0x121e00283250646 0xd4e2c4800506a5 0xc8c243851f164a 0x121e0fb850d064a))))) (q (q (q (q (w 0x14340ce800505a9 0x157619386d08937 0x14c416781c101cd 0x231c20c8255010e) (w 0xdf43a6866b1b4e 0x1c0c2ae832906d6 0x1bec39e86f90e16 0x123424a8497000a)) (q (w 0x1dfc24d83f508d6 0x49c00281ab0eee 0x1434243819d022a 0x2752043c1f70a3a) (w 0x366a073c12705aa 0x1dc410a86b30d72 0x96431083f50ede 0x14c4023804f0892))) (q (q (w 0x39c25b84b1097a 0x14340ce8127000a 0xbdc193889101ca 0x1434243851d010e) (w 0x34dc005819903ee 0x140d584ba810f 0xeec0e183c281cb 0x7e40e442cf8602)) (q (w 0x26040c782eb058e 0x96410886b30d72 0x12c0298415009a 0x1cb439481450a62) (w 0x367c0ce800508ea 0x1604286819d000a 0xb3c2df85890ab2 0xd4c10f832701ca)))) (q (q (q (w 0x21c28f85590b12 0x7dc08a8487033a 0x66455f800b1a6e 0x10ec49440878a1a) (w 0x3fc0ccc53110ae 0x2a5a0fbc3f50e0e 0x10341b241f9868a 0xbde00089d505d7)) (q (w 0xfd41a9c7750e6d 0x11c02784491506 0x425b84b10a62 0x2a0c027853086cb) (w 0x275439b840d00e6 0xd9600083650f02 0x10ee2dc85bf19aa 0x3ec39b87410331))) (q (q (w 0x10ec566836513aa 0x6662dc85bf005a 0x35da06ec30101ba 0x21c44a44878226) (w 0x126e18086a4892f 0xa6a1d1c0410745 0x10453b429b8082 0x15760208a808977)) (q (w 0x23222afc0411325 0x10400945678082 0x164e0208a948027 0x62330c04115cd) (w 0x10400e40198082 0x19ae02088c2803b 0x2d7a253c041094d 0x1043ce46a18082)))))))) (q (q (q (q (q (q (q (w 0x1b3e02087c28d83 0x328238dc0411189 0x10467d472b8082 0x1cee0208cde8e5b) (w 0xffa11fc041047d 0x2cb449140418082 0x1d0e154822487ff 0x1d2e12685af0015)) (q (w 0x14c402780471505 0x1c843ac8735096e 0x4094888f0e3e 0x1a92003c005000e) (w 0x1c8634e868305da 0x1c8c42b80fb0251 0xb4002847513aa 0x1c8e17382548253))) (q (q (w 0x1cd60fe820b1035 0x17044458d2310fd 0x93400585a3010e 0x4dc42b474b8e96) (w 0x6340c189790ec3 0x1d9e17383d68ec7 0x6623b5c0131025 0x223c28f86d1092a)) (q (w 0x2c286858d06f2 0x9340968005010e 0x37400541998e96 0x147c0968005010e) (w 0x376286824d0e96 0x1acc12a8617041d 0xddc3628b65044a 0x1e0439982cf06ce)))) (q (q (q (w 0x3f429884b71b3e 0x21c28689c319ea 0x15643a5812d000a 0x35ec2c4824d0016) (w 0x3742ac8589000e 0x4b4043800b0a1a 0x223c0cc874b049a 0x14c2003c24d010e)) (q (w 0x50c3b881f70fb6 0x1e1423a87370e82 0xd942df8acd0876 0x4b404382cf000a) (w 0x31e400585610a46 0x1c290858914ae 0x2e126874b0a1a 0x1d2c0038d6b0a45))) (q (q (w 0x21c447800b0a1a 0x1e1268497049a 0x148a005c701164d 0x34dc3f44087890e) (w 0x48429040dd800e 0x4b643f87ed01fb 0x66644b80fd1009 0x4840fbcd1d1115)) (q (w 0x1ae424a83ce859f 0x12ec36686d10586 0xe9c1ed436586c2 0x16e41ac836505ce) (w 0x1f8c102851f0b7e 0x1fe43f586ef024a 0x16bc00287e71006 0x1daa1b2c50d0332))))) (q (q (q (q (w 0xe8a21dc01d0032 0x121e1ec83df061e 0x168c2d782cf06c9 0x6664a5850d0332) (w 0x202c2d786cf10e1 0x21f42908863024a 0x664003850d1056 0x26540928734859f)) (q (w 0x7de2d181f686cb 0xd8424bc3a707ad 0xd643e782e70da2 0x49c286851f055a) (w 0x147a1acc5b90b7e 0x244452788e7055a 0x14342df85b906b2 0x7dc1a48159000a))) (q (q (w 0xb3c08585af06ca 0xb5444b41f78332 0x244c1058a4f11d2 0x42c0fb851f0b5e) (w 0xd240ac80050a1a 0x7e20ccc199059e 0x6644a541f78436 0x664286812c8333)) (q (w 0x293c16a889c83f3 0x203c4cc88a31132 0x143428f887f024a 0x16bc00388650216) (w 0x1c4b281f90332 0x6664a581f902b2 0x7e6009801d0f4d 0xab61d1871b07b9)))) (q (q (q (w 0xf7c1ec83a10e35 0xd664b08464859f 0x1fac44681110c19 0x2c1458a43658a1a) (w 0xf7e05b80428747 0x14c230bc3730da1 0x5a43a5c7070096 0x14340fa81111aaa)) (q (w 0x1db635583288ed7 0x1dce40189f50fd5 0x44409f874b1945 0x28c3e8474b8a1a) (w 0x1e2e2a68c8e8efb 0x1e461b1836f0e99 0x202a3ccc74b08e9 0x484445479d86f2))) (q (q (w 0x19343fd479f8ff2 0x12f410e861b0c22 0x39c3318329096e 0x1aac353861706e6) (w 0x2ccc4a587730fd6 0x14340cc851f07de 0x112437b47a981ba 0x12c4298815d0282)) (q (w 0x1ea40888799096e 0x143428f802d1666 0x2223ccc1991296 0x328c3a4870b0f12) (w 0x223420a86fd0df2 0x1fac0888403183a 0x1b443f5837708b6 0x1e641f884950c2e)))))) (q (q (q (q (q (w 0xb459f8b33000e 0x6644a5850d0a3e 0x215c3ff445b81ba 0x14ac60e8365111a) (w 0x18821b2c50d0806 0x1a4c10783c1059a 0x25f422486b305e2 0x5043ff8703063e)) (q (w 0x14c46aa815b02ba 0x1dcc088812106ca 0x11c423685631a9a 0x2cfc59980dd08b6) (w 0x252c286851f005a 0x1db4366415b8332 0x192c224886a863f 0x186c308804710e6))) (q (q (w 0x12c425e821d0a62 0x1a9c0738329096e 0x1b3444880e50d56 0x185c1b98663092a) (w 0x5641f78b3310c6 0x252c286851f02b6 0x22321b2c0070332 0x3ec09485310d86)) (q (w 0x1e1417b86fd0226 0x2b52089c02d0a1a 0x22143688a4f03fe 0x16e408983f1092a) (w 0x564599888b0b7e 0x252c085850d0a3e 0xd941a381990b5e 0x1dd40de411382b6)))) (q (q (q (w 0x88c2988737008e 0x308c19484b70962 0x224407286ab01ce 0x185c1b984950d9a) (w 0xb40ad81590226 0x14344a5851f1666 0x239a073c199000e 0x20940ff8a4f05aa)) (q (w 0x48409288031956 0x2254290851f0216 0x39c43d88d11222 0x39e003850d0b5e) (w 0x27ac3f181250fd5 0x5cc64985308227 0xd1c5274129826e 0x82456887c082b7))) (q (q (w 0x1daa0b9c1d103fe 0x74c0b24199823e 0x2a42a68188837b 0xe1c1c482ac85ab) (w 0x5a2156c6ef090e 0x444383836580da 0x4fc6758475023e 0x8143e4887f0b7e)) (q (w 0xe1e44081d10406 0x1d2a22dc3430559 0x156423a8ceb023e 0x116c43f85bf01ce) (w 0x22042ac87eb070e 0x222c417800710c6 0x163440685890b5e 0x3074562438781ce))))) (q (q (q (q (w 0x121e298846d8806 0x112a295c863026e 0x60c03580a314f2 0x221443183470a56) (w 0x14ae4318347149e 0xbdc3838143090d 0x293c442852b07e6 0x1c43183470a1a)) (q (w 0x1634406838703fe 0x16242ac84751116 0x121e44080e70b5e 0x4c456b89831025) (w 0x121a295c347025e 0x20341c3852b0b7e 0x1c43180e70b1a 0x1e7c62c4387912a))) (q (q (w 0x39c2c088bd0ff2 0xbec1c88980890f 0xdcc1e183bd05de 0x26642df87d705df) (w 0x16e645e81d103f6 0x14c420a8c4f1211 0x844ea470b828a 0x1e0c0c181490fe2)) (q (w 0x21c40548437117a 0x1dae0a689868e97 0x153c5eb8afb030d 0x206c43885290e96) (w 0x4bc09887f08e97 0x148c3b5874b0ee7 0x11d41d3870b0356 0x16e41a488bd0a1a)))) (q (q (q (w 0x15641c38589090e 0x163440d800710e2 0x121e2df80e70b02 0x10542dccc1d1211) (w 0x6ac0a285310806 0x160443888bd0a1a 0xbdc37e470b800e 0xcac198831d005e)) (q (w 0x11d438582f78a46 0x16242ac850d1b3e 0x121c4518373117a 0x16fc1c380e70b02) (w 0x1c2e09f8bf4890f 0x26023a5c3050571 0xef418d829f072a 0x49452183310786))) (q (q (w 0x24423c1c1d506e2 0x116a243c4870b5e 0x1e661d3834306ea 0x1be4154872f0445) (w 0xcc4355802f0d96 0x50409d878f0656 0x116a3d4c0070242 0x1f8c3f6845b840a)) (q (w 0x15bc62147ab8fce 0x15be1c38121027e 0x10543e1cc1d0ff5 0x3940a285310806) (w 0x162406e85590a1a 0x16246cf837305ee 0x16fc07385590a1a 0x3742b787ab000a))))))) (q (q (q (q (q (q (w 0x15bc4018387090e 0x15be09f81bc85ef 0xbdc092858d1006 0x219217bc38701ce) (w 0x1f6e415880b0d9e 0x1ffe10581ff101d 0x51444e840d0a61 0x143408581ab149e)) (q (w 0x2292206c159000a 0x4c43b188c3983a 0x1d8e2ec850d013a 0x2272462c40b1185) (w 0x2314464c9790f9a 0x176420187631076 0x23241f986fc8ec7 0x14c409b8143028a))) (q (q (w 0x1e64206899d0ec6 0x56400285d90a1a 0x1ffc00387db12c6 0x103468e880e881b) (w 0x15642c4878508ea 0x564002838701ce 0x121c17b85a30b7e 0x56424385d90762)) (q (w 0x162417743b185ee 0x1f042df882505df 0x15640e881ff0412 0xbba206c159000a) (w 0x15346a142ef83be 0xcac1f9846e9077 0x143417580e50a46 0x11be00285bf08ea)))) (q (q (q (w 0x23163e3883b10d5 0x100c20a8c1d11bd 0x39452781450a62 0x23141a3850d0216) (w 0xbbc2c4837308de 0x15640ac80050b7e 0xbbe00385a30ae6 0x11bc1778beb0a45)) (q (w 0x14342c483730b7e 0x10340ac80050ab2 0xe1c24382f70762 0x1d2c04242ef81ce) (w 0xbac22586fb0e1a 0x21ec1a38a4f11ce 0x148c0858127022a 0x16fc42a848f0926))) (q (q (w 0x1564003850d05de 0x10340ac80050bb2 0xe1c24382f70762 0x16fc3c142ef81ce) (w 0x22b21d8c159000a 0x163424385a31a3a 0x162c1d880e705de 0x39c2ac82f705de)) (q (w 0xbde44b82ef870e 0xbdc46a812118b1 0x26a40c5438785de 0x25ec4748bd70152) (w 0x103660e891c8763 0x50c29888570806 0xbac46a83f30dfa 0x39429144878a1a))))) (q (q (q (q (w 0x367c1d8848705d6 0x8141c388050b7e 0x21f42ac850d0686 0x244c2c488d5000e) (w 0x39c2c688270b02 0xec2072c2f705de 0x20140ff834708de 0x3944578373070e)) (q (w 0x1c43e855905ee 0x209c2c089130b12 0x39617780e70b1a 0x24ba073c12119d5) (w 0x1faa072c2ef01ca 0x2fe429142ef9a5a 0x66628681991aaa 0x6642f384af0fdd))) (q (q (w 0xbbe07282ee8333 0x159c17bc30f1779 0x4dc3f38965074e 0x24dc090811303a2) (w 0x3740038c7916ea 0xe1c07e8802870f 0x200a096c50d025a 0x4b42c083879a5a)) (q (w 0x117a096c0e505de 0xfbc21c87f30ca2 0x12bc3f781ab133a 0x14a42a885e709b2) (w 0x14b420183d30bb2 0x3744dd81e30a1a 0x24dc286852d00a2 0xec607282ef025a)))) (q (q (q (w 0xec40fa819901f9 0x4b449b83d30a5a 0x4b6072850d05de 0x252a0ccc00710c5) (w 0x37e6b8815901be 0xec600387a310c9 0x42c2f281d1190d 0x11be2ec85291296)) (q (w 0x259449b81370762 0xbda1d8c159000e 0x20941d3856703fa 0x259449b813703ee) (w 0x7de003887b02b2 0x7ec2f384f30f95 0x4bc0c342f783a2 0x160c0fb88ac890f))) (q (q (w 0x39409683b10b02 0x24dc09b846e83ef 0x11be01780d68763 0x1bda127c581049d) (w 0x3ec016848d0872 0x144a585e10a3e 0x24dc286852d00a2 0x7400c801e8b17)) (q (w 0x37c09645bf8026 0x19dc30e40df81ca 0xdbc4c0818f1a32 0xcb441b83310636) (w 0x1ca40d58523005e 0x12bc57686fd04ba 0x78c5e081431152 0x14342968051000a)))))) (q (q (q (q (q (w 0x160c2bf8575126e 0x14412781590b16 0x37c286852d126e 0x1407281f70b16) (w 0x1fe206fc12d02b2 0x1fb2096c13f0f56 0x4dc49b41f7827e 0xf741878567049f)) (q (w 0x20bc44586ef074e 0x1c940cc899510fe 0x39406f82ef000e 0x1d2e09f87f88b17) (w 0x4fc4014783926e 0x22a635b85688f57 0x1b3424a86b71afd 0x33c09183790da2))) (q (q (w 0x14290851f01f6 0x1434296805102b2 0x268c56240cf926e 0x218c4c5852b05aa) (w 0x33c2c6888b101a 0x143449b81370a5a 0x162c1778895000e 0x21a067c0e501be)) (q (w 0x15ec286840504fe 0x48e1b987a8810f 0xbbe06f80e50f05 0x1cd440d8773190d) (w 0x2964488452b8692 0x14a41d3876b0a56 0x1c43888a30692 0x36ac1de452b849e)))) (q (q (q (w 0x49c64386fd03a2 0xdcc09b810b01f6 0xbc13f80d68b17 0xcc4291831d0e6b) (w 0x1e0e448850d0656 0xd1c2b3829d0b15 0x1e0c09b884b117a 0x21c445e852906e6)) (q (w 0x14b44888051000e 0xbbc29589370a1a 0xbbe07280cf01be 0x24dc06f8abf0259) (w 0x33c06e850d01ca 0x37e07289370f56 0x185c13f849507e9 0x22441e9850d0a3e))) (q (q (w 0x193c4b3412d86e6 0x10443f987fb092b 0x1ddc0968d9f080a 0x3ec09381ab0dfa) (w 0x3741b981230f06 0x48e028840307a6 0x200a096c1211005 0x39449b852d0246)) (q (w 0x37e06780df0a1a 0x37a091cc1d1235 0x227206fc0e51a5a 0x1b3a295c8150f32) (w 0x3074452881d109e 0x14ac29684030816 0x14344b187db149e 0x1ffc08580e5000e))))) (q (q (q (q (w 0xbbc06f80cf024a 0x14343b1852c8a57 0x1ffc3ed89630f32 0xe9c18783dc8b17) (w 0x162c40747638dde 0x93c4d385670ec6 0x1c4b187ff0fb6 0x37c17780e514ae)) (q (w 0x82c456452b8a56 0x159c3b188ac8b17 0x162c49b8137134e 0x14ac003896310f6) (w 0x14ae06f82ef01ca 0x101413f8d9f0a3d 0xbec6d5458b8a1a 0xbee0ef83c3077a))) (q (q (w 0x1f1c0ff854d1359 0x1f023b1c80b10d6 0x1f423bbc1ff0412 0x1d8c3bb878b1456) (w 0x162c085813705f6 0x1e0c08a81270dfa 0x143455f83731122 0x1440ac8005000e)) (q (w 0xa746d581728b17 0x7fc4c688090ace 0x1e243c882fa8f07 0x60c05187df05f7) (w 0x1c43d8783068e 0x494085858b026e 0x14409386fd0e06 0x14b40ac8005022a)))) (q (q (q (w 0x14ac07289370a1a 0x1e0e06782ef01be 0x5ca237c46f0661 0x4dc003898d130a) (w 0x1cd4198417383fe 0x290c1b8857b063a 0x1440ac800502e6 0x5ce28685230a42)) (q (w 0x21ea0fcc01903f1 0x1434296858b000e 0x37c29580e5126e 0x239a2bdc2ef019e) (w 0x1cd60ac8cab16d2 0x102c09147a9826e 0x5cc2bd84030f52 0x39449b852d0b16))) (q (q (w 0x14343c182ef01be 0xa6a067c0cf0a56 0x34b440240df8742 0xec2091c0cf01ca) (w 0x160c41341738b02 0x25ec3e688e885df 0x244c0b9892e8a57 0x1c43e834901ca)) (q (w 0x5ce09180cf115e 0x1036201840b0819 0x1434296800710fa 0x39449b81370a56) (w 0xd240b985d90416 0x1c43e8123115e 0x19dc3514173819e 0x102c4d1891c8af7))))))))) (q (q (q (q (q (q (q (q (w 0xd1c48982d511d2 0x1c43e810b0336 0x24dc09b812302b2 0x5cc06788970a5a) (w 0x2f020cdc0e50a1a 0x100c3c1c6511772 0x1434474852307de 0x23a409180a90336)) (q (w 0x3940b9850d0a5a 0x66e067800710fa 0x209c3f083051195 0x14ac0e881ff0412) (w 0x21f41a3819b1226 0x24dc09b8123000e 0x33c0728173112e 0x33c43e852d081a))) (q (q (w 0x33e003850d01ca 0x33a072c3f3088d 0x1d7c35941238b82 0x12543dd41738af2) (w 0x1acc30a825c8337 0x1440a1835504fe 0x14b436b84b907c6 0x16242bc85230a1a)) (q (w 0x143435a894b126e 0x2f2c3f5440d819e 0xe9406f4495819e 0x14ae28e8a9e81bf) (w 0x7f440685830761 0x21fc0038725132a 0x14a41278c868ebf 0x99c13786308f53)))) (q (q (q (w 0x2a141c7867107ae 0x2532133c895126a 0x48c067840d0a56 0x1f241338361112a) (w 0x1ac0518403158a 0x24dc09b81830a5a 0x293c442887f0a1a 0x1d7c00387250f52)) (q (w 0x33c0cc84950246 0x42c20688948333 0x314a0ccc1230332 0xfcc67e42678a9a) (w 0x44408f870684df 0x66e0cd87ac881b 0x1b6224ac3e313a9 0x1ad40b9452b8cf6))) (q (q (w 0x25f20b9c3e50a1a 0xd5207dc0fb0a3a 0x97430a86b301fe 0x12e407d894b0af2) (w 0x24d4542865f072e 0x1441f28b490d6a 0x66449b850d0a5a 0x29ec65e40fb819e)) (q (w 0x10dc2364355983a 0x48c286852d10c6 0x2ed44454615800e 0x22144d182d5111a) (w 0x1c431898b0c2a 0x24dc291810b026e 0x664091850d019e 0x1d7e63087ea8c2b))))) (q (q (q (q (w 0x185606781990c2a 0x147416a83b11115 0x4dc00388630216 0x136463f47a9926e) (w 0x153456784611922 0x1eae4d180a91102 0x124c3d587831115 0x223420887a91296)) (q (w 0x4dc4c580a91346 0x3ec1f789370806 0x1434296846d086e 0x1c43180cf0332) (w 0x6643af81230c2a 0xaa419440fb819e 0x1b6434a83ba8333 0x18561c7876a88db))) (q (q (w 0xeea3afc38f1241 0xc740b9476b9662 0x1a7a0b9c3e304fe 0x1bf46cf47838cf6) (w 0x148c28f8115024e 0x1dec6ae84188f53 0x197c2bc8d9f02e6 0x2a1425c87a90d6a)) (q (w 0x14341e9852d00a2 0x4540938cb28f57 0x25342908bfb1b0e 0x2a1402882d30f56) (w 0x24d41e989370a5a 0x3ec067850d0d6a 0x112c3be47ab8246 0x2143bb848f0306)))) (q (q (q (w 0x141cc82fb1b12 0x246a3bec2d502b2 0xd1c4c247cd8486 0x112c33984188fb7) (w 0x1f6c36e8d89091e 0x1df43ff818300d6 0x1c343bc879310b6 0x1be438186fd0e0e)) (q (w 0x49409380510df6 0x148c296810b022a 0x1c2868937026e 0x1eac09180fb019e) (w 0x17641a38159000a 0x7ec17d87d68efb 0x1c1c4fd881b1332 0x14464387030dfa))) (q (q (w 0x42c08a8125024e 0x24dc09b85230a5a 0x3ec067850d0a52 0xd1c0ac80050246) (w 0x4b4291477d8efa 0x1df43d580fb0a1a 0x235c1cc8d8c8efb 0x176424983e30fb7)) (q (w 0x9423ffc50d0a5a 0xf8c38e87cd0d76 0x50c04342518bb2 0xf8c1f9840b04a2) (w 0x21e0288137068e 0x22744bc80a906b1 0x1ffc04387350416 0x24dc09b852d0806)))))) (q (q (q (q (q (w 0x3ec06780070a1a 0x1df41f787ab0246 0xecc19840878bb2 0x2de406b816b005e) (w 0x14741f1850d0276 0x24da128c0510926 0xe1a0fbc12303ee 0x21e04387ab0246)) (q (w 0x9fa1acc5e71211 0x102c2dc85750286 0x100c043877d07c6 0x48c49b850d0a5a) (w 0xed433f86dc84ff 0xe1c1b78cb0870f 0x124c1f188550f02 0xed635d8a52870f))) (q (q (w 0xd621c3c411070d 0xcac19c83b30486 0x1b5c36e86ab071e 0xe1c12e84af0972) (w 0xf8c5a488d7076a 0x4dc1a384930a3a 0x18543dd435980a2 0x12e4098812f0dba)) (q (w 0x15d40fe825d190e 0x268c4528909103a 0x268c48443b3868e 0xd6413683b313b6) (w 0x4dc296805104fe 0x33c2868529126e 0xf8c3d5812301f6 0xd1c043877d0926)))) (q (q (q (w 0x15d45e387c284ff 0x3394201840b0b72 0xf8c1f9850d0a5a 0x9446c643598926) (w 0x94624983e30ff2 0x15d41c38d6d04b9 0xf8c5a488d704a2 0x143429680510926)) (q (w 0xb9c22b4251926e 0x1b7435181d1071e 0x97425784b90bce 0x15d40fb834304da) (w 0x1eac36982510e96 0x14409b849307c6 0xd6449b850d0a5a 0x1df4043827f01f6))) (q (q (w 0x15a2043c0cf0246 0x9bc6c486ab038a 0x147c1f88ce51b22 0x14b402881ab022a) (w 0x1cd20fbc50d0a42 0xb540fb881503fe 0x48c0678937026e 0xd1c07e80050f56)) (q (w 0x143429081250216 0xbea128c0fb010e 0x1f5c13fc6fd0e06 0x14b40fd899900a2) (w 0x4940938c871036 0xec409b810b022a 0x1429489371296 0x94428680fb01fa))))) (q (q (q (q (w 0x9460438123068e 0x21c3d5812d1295 0x5ca043c25101f6 0x1ad432f87a90af2) (w 0x33c43d850d19ca 0x14b4028886701f6 0x1c04389370a1a 0x9fc3b1412d8246)) (q (w 0x234c0858115024e 0x5ce09b88670a46 0x162c0b984930fb5 0x37443380fb019e) (w 0x24dc286852d00a2 0x1c09685d90246 0x2afc43d4173810e 0xcc3d3812f1016))) (q (q (w 0x258c1058267030e 0x21ac2a6817310ca 0x4dc06e80fb025a 0x1c04389370a1a) (w 0x3274432412d8246 0x21ac3b1854d05f6 0x1bf438181f703fe 0x45409281271016)) (q (w 0x33c09685210216 0x4dc06e886701f6 0x24dc286852d00a2 0x3760918007010e) (w 0x4b619582a50445 0x21c40b9c58110f5 0x7de003808701ba 0x17942f081ab1919)))) (q (q (q (w 0x21c40fb851f0a42 0x219c07d80cf01ba 0x24dc286852d00a2 0x21e0918007010e) (w 0x2bca067c48f0889 0x187448a40dd8ece 0x196c32c82310486 0x48e447808681f7)) (q (w 0x249c36c838f01b9 0x229c4858a97040a 0x207c1b083730b02 0x195c55f86cb0d92) (w 0x3ec49186590cba 0x1434091800710ea 0x39c45340dd810e 0x3744c783430ffa))) (q (q (w 0x48c003808710ea 0x157418484ba800f 0x3760fe8087859e 0x18b207dcc7d0c5d) (w 0x6ae317812394f6 0x18420fbc0071125 0x13b45e042519542 0xb4c155800a84ff)) (q (w 0xbee2498854859f 0x22ca1acc5a31565 0x140445943878b2e 0x16bc4dd43b189f6) (w 0xed633786108767 0xf3a22bc20107ad 0x166400e43cf8cca 0x40c40944b98b2e))))))) (q (q (q (q (q (q (w 0x12cc68745699516 0x1a7a2c5c6a50d3e 0x10a2dcc6a50966 0x81404340438186) (w 0xe1e2cc83868187 0x18562e485cf1165 0x62a32dc3970ed5 0x2a40ff8bd7117e)) (q (w 0x197e47285d912a6 0x1c761b98a071731 0x119439ac4030a59 0x11a426184348e97) (w 0x19c4318443588ca 0x1d9e1f78ba48ec7 0x1dae1d786d30de5 0x1c48c850d0ec1))) (q (q (w 0x60c134833e8efb 0x4bc4c188ce84d3 0x17fc13487ab8262 0x7fc2438cd084d3) (w 0x1df452c882304d2 0x1c47281f70c9a 0x1df404e8c1a84d3 0x9a400388e5117e)) (q (w 0x1df63d58182890f 0x28c3ee84f10891 0x7fc3be87ab80d6 0x23942058a591046) (w 0x100c3d547c3800e 0x1f0c48c8c1d17ca 0x9a424385670452 0x1c0fb885911ca)))) (q (q (q (w 0x121e55f882284d3 0x9a421b865f8cbe 0x9a600381f70a1a 0x18423e1c685085d) (w 0x1f36328822b07fa 0x9a43edc0e71001 0x1c495876b125a 0x13f4459426983ee)) (q (w 0x9a41a387da8ed7 0x2682134c1f7000e 0x2f9421a47db805e 0x22fc0a6822b07fa) (w 0x1ffe0548651068e 0x1bd240fc5810765 0x32f2134c269075e 0x4dc54e48558ce2))) (q (q (w 0x90c64a835490b7 0x216c2e08a671232 0x22ac377892d0d6a 0x1c1268957121e) (w 0x19345f2485b84d2 0x136417386a2918b 0x234e33c89809193 0x2602490c4cf08c1)) (q (w 0x24b2494c5890af2 0x200437789339796 0x243c13480071156 0x1c495800710b6) (w 0x239418a8b1090b7 0x78426c84ed0fba 0x17945ea882303a2 0x160445f85af17c2))))) (q (q (q (q (w 0x254c625880092a7 0x22ac003892b0b02 0x254e003885b04d2 0x216c40087a31079) (w 0x254c00382691156 0x16040fb850d01fa 0x3f642d80071256 0x2922134c343141d)) (q (w 0x215c48c483d83e6 0x143411588c510b7 0x22fc04e8137068e 0x1ffc4724953800e) (w 0x2004294895312aa 0x7fc3be47ff800e 0x1df61a38a591046 0x1eac20589a31231))) (q (q (w 0x1c1a381f70efa 0x1df6003890f1256 0x197a3d5cc031b55 0x14341a387ff0efa) (w 0x200448781f71256 0x1bf46d5465f800e 0x22ac40f865e8efb 0x22ac07380071256)) (q (w 0x208a073c1f7000e 0x30c24340dd81ba 0x1434487892b10b2 0x30e1d7824d12e6) (w 0x216428689db01b9 0x20041d7824d12e6 0x1c07e81f70186 0x299441140c381ce)))) (q (q (q (w 0x37442c845a81bb 0x24ac49981210a1a 0x7dc06180e7000e 0x3745cd890e81bb) (w 0x7dc28680c30242 0xab2061c0071256 0x104466a40dd840a 0x100c3b140e7882a)) (q (w 0xd54171833881fb 0x1a8a0fbc243197a 0x194461042ad89e6 0xcb41b7822288b7) (w 0xc2c14d465f8656 0xbec290430b8622 0xd840da42fb8a46 0x11be23789a08ec7))) (q (q (w 0x209a3ffc6af0cbd 0x4dc136481f824a 0x13bc55149338a5e 0x2556357861a92a7) (w 0x231c12d873f1b35 0x9be1f1826e92af 0x289a4aec31d1435 0x346a4b1c80d0226)) (q (w 0x137c2f04973813e 0x25ee04988ce92f3 0x21aa4bec6450fd1 0x191440549838c8a) (w 0x266c38d8278930f 0x263e32288728e37 0x266a4c9c6451055 0x18b24cac83f0152)))))) (q (q (q (q (q (w 0x1914431499b8d0e 0x1f9c1a489949353 0x2a411f871a935b 0x191443a49c38692) (w 0x277631b800693ab 0x35a4f5c2db18cd 0x1a06bc3d3063a 0x643d649f58c8a)) (q (w 0x2a5a4fdc01d0026 0x190c0034a0f8686 0xa6c11f899a944f 0x25ee04f897a9337) (w 0x5a22b8c1930ae1 0xc5c11d4a2b80de 0xc5e03989fc8477 0x1e42529c3990db9))) (q (q (w 0x1a1c6334a7785e2 0x3ae33a80ea94f3 0x287a540c21f0651 0x1cc12c4a1f8262) (w 0x2a5604588ce9507 0x322a131c2d704c5 0x17442a242d78a8e 0x21361a3884c953b)) (q (w 0x20ea3ccc2050f31 0xf9c4e0483b8412 0x2a862898c989383 0x1bda551c6371561) (w 0x1467a46f787c6 0x2b161f28c9a9563 0x21a573c3e516f1 0x193c4e140878686)))) (q (q (q (w 0x2ba62da8bde9387 0x97239dc0110e75 0x195c1e7425d87ca 0x39e1f280e6879f) (w 0x2662075c65901d5 0x4402042f785ee 0x3661f180d88083 0x4a215ccaf30571)) (q (w 0x270442f412982de 0xf8e0258ae682df 0x33e239dc2070e75 0x7f417b485f86fe) (w 0x36657980d885ef 0x3352573c65717d1 0x5aa579c4e500f6 0x2c960f88afb80fe))) (q (q (w 0x1a7a593c1db1001 0x13dc0094b338556 0x2bcc2234b4589fa 0x592579c647088a) (w 0x8841964b4983ce 0x2da635d898096bf 0x1fca5b8c0970309 0x46c4054a199432)) (q (w 0x49440e4b798fd2 0x251602e8944974b 0x1d3a5dac29d0e91 0x260a5dcc2fd05e2) (w 0x127420049838c86 0x100c4bf444d889a 0x2f2e1a38566977b 0x90c5ebc55f0675))))) (q (q (q (q (w 0x2f96171835497c3 0x22325f4c1210ff5 0x18dc46f4beb8c6e 0x2fee33080f297f3) (w 0x27361f283e71399 0x29de1de8a770781 0x11a2463c221118d 0x90c6414c0389fa)) (q (w 0x259e1f689669837 0x1d325f2cbe51979 0xcaa610c36906f6 0x19c43194c438636) (w 0x313e2998c6b0806 0xf0a629c4fb1069 0x31661b78331053e 0xf0a635c4c70c65))) (q (q (w 0x92419c4c7b860a 0xf941f3852c98fb 0x320e0258ac487cb 0x67a643c5c1189d) (w 0x7745d5419f8df6 0x28ae0a08a2a9917 0xf0c1de839316c9 0x14c42d58c8296cb)) (q (w 0x144c2974c838a5e 0x4aa647c5b7191b 0x324e00286f90e3e 0x1a9435186691aa5) (w 0x19a63c28d9b09ca 0x325637e81451595 0x326618083050f8d 0x326e1a381491345)))) (q (q (q (w 0x328624e84c70031 0x20aa659c0df0679 0x1ab429649ad935a 0x1f7403f88e4996f) (w 0x331e105893a9983 0x2fe2507c21b141d 0xb9c1dc4bf98c86 0x318e63186e88773)) (q (w 0x332e1cb82e90781 0x291a667c1d7104d 0x2942304a478b46 0x81c1a283dc99a3) (w 0x299c354893299ab 0x299c35489309267 0x33960ea88ca99bf 0x50c64a4ce78602))) (q (q (w 0x32b42ca4acb9596 0x2bd61238af48b2b 0x28d264ac0771aa9 0x2d1c4934cad80ee) (w 0x14bc028825c99eb 0x1be43b7425d8a5a 0x13fc27c81f88edf 0x33f6322886499f7)) (q (w 0x9c2486c4031219 0xac1114d0f862a 0x47408787069a33 0x34b632188e89a3f) (w 0x2072699c6370ff5 0x190c40a4d378c6e 0x229431e889c9a7f 0x247431e88e89aa7)))))))) (q (q (q (q (q (q (w 0x223431e88849acb 0x35ae31b88a49ad3 0x1c6e38d83a10675 0x21226b6c5c119bd) (w 0x80c6a148498a2a 0x1bec08b8a2e9a87 0xd7a6b7c73d0e82 0xe5c1dd435f8742)) (q (w 0x35d60ed89b68743 0x45e08b8a2f0e05 0x2f82517c1d316a1 0xb6c13a4d77868e) (w 0x1d46380875085b7 0x14f25fbc15117ed 0x35ee2e68d798a8e 0x248c1ff858111e1))) (q (q (w 0x23fc4938a731216 0x223c5cc892287ff 0x18ba6bfc65d0cae 0x18c26c0c4210c9e) (w 0x592318c5450dc6 0x35fc4534d8583ba 0x100c2a143ff87fe 0x2c8427688e09aff)) (q (w 0x36262018c269643 0x6826c5c63f0c35 0x54419e41a182a2 0x36341c786d89b1b) (w 0x1b626c8c6590cba 0x36441a288a70732 0x1b726c8c6590cba 0xce42a0838f0b46)))) (q (q (q (w 0x169e0e185a69b27 0x36443fe8d958242 0x2a1444788ff07fe 0x248c1ff86591582) (w 0x26d429043ff91e2 0x36460908164936b 0x324a6cbc6631731 0x1bf43c28d9f0afa)) (q (w 0x191c6664c93800a 0x36960a883409b3b 0x32de5c584b1196d 0x10c2610cc211105) (w 0x80c2844c139826 0x205c09f8bda8a13 0x1c1a5edc7f511d6 0x369e23a8139027a))) (q (q (w 0x23626d4c0d501dd 0xd0c4c84dad8c86 0x1ac418e846e9323 0x76c0ec87ca88df) (w 0x36c62e48b8e9b5f 0x59a6d9c41d0a79 0x151c6d94db580fa 0x19c454d4db38b96)) (q (w 0x191c4724a9b8806 0x36e61ce852a9b6f 0x2e862a385cb1741 0x10c2682c07d1a09) (w 0x301a6ddc4c30032 0x2bf44a74c078b96 0x19e436e4afd9742 0x2dca6dfc5b11b7b))))) (q (q (q (q (w 0x109c3154b738c72 0x199c6624dc18d0a 0x2a1407e852c998b 0x5a4011816481fb) (w 0x2f4c59f87488047 0x1f2405288849b87 0x2a061be8a809b8b 0x148402380271381)) (q (w 0x371e0b2816b0a4e 0x14f2084c1530211 0xfe44c14dc987da 0x373600388a09b97) (w 0xcfa658c3711961 0x1adc1e74dcf848e 0xdcc1dd4dd18d72 0x37561b9832a9ba7))) (q (q (w 0x2bc65308af10a65 0x1a8c6ebc4f10fad 0x37661738311199a 0x8743558d970c21) (w 0x365e1b983310656 0x9dc426809d12cd 0x376e64d83470486 0x18ba6eec2c71301)) (q (w 0x211c2108ddf8436 0x378e2cb84889bc3 0x18226f2c347150d 0xe3c6d24de78a92) (w 0x16646f14de98436 0x7c42f882e9bc7 0x5c008801b1bc6 0x140422683b4803f)))) (q (q (q (w 0x1524104801f0c06 0x109c10c828b0b9a 0x1f14317829114f6 0x18b433888431876) (w 0x5c008801b0436 0x1a743b38444803f 0x7c425821909da 0x18b4338862f0806)) (q (w 0x443d686430436 0x213c42e801b002e 0x86c00b80fa803f 0x4442787b3003e) (w 0x1eba00fc01b002e 0x3ee00b801b0022 0x33a1dac38f19d9 0x1c07d40cf8926))) (q (q (w 0x211c00f80fb8c6a 0x1d9e24c8cdc889b 0x20ba226cde90899 0x19343d383011ba6) (w 0x5c008801b10ba 0x33b62a48ba694f7 0x213c3d9844d14f5 0x7c00d80170022)) (q (w 0x113600387ae803f 0x4400d864b1bc2 0xd1c4ca4a7b802e 0x29ec31a8993132b) (w 0x7e00f8437109e 0x1c31f89951055 0x3ec21b801f1086 0x1eb431e844c81f7)))))) (q (q (q (q (q (w 0x6c42c801f01f6 0x7e3f380170022 0x369407dc38f00c5 0x446f287a70436) (w 0x1ecc42e801b002e 0x5c00d80110f72 0x30962cc8c24932b 0x20ba064c1150191)) (q (w 0x7e3f3801f132a 0x4544cac5110a41 0x18f431f89ac9bc3 0x26b600f80070c6a) (w 0x37962f081c30bd1 0x29826f4c4c30861 0x29863398c29173e 0x211c46789ad0f5d))) (q (q (w 0x4400d8345150e 0x26b600f87e7002e 0x17825cfca150a41 0x17346f34deb8b66) (w 0x16043d74de78dde 0xebc00f8add10ba 0x2b7600b801b0022 0xd0c3d381dd1645)) (q (w 0x36941ba81370f7a 0x5c008801b0682 0xdd656e88330436 0x211c6d2c6430899) (w 0x5c00d8011119e 0xd14543437586ea 0x24d442e4a878fce 0x366443085b5071e)))) (q (q (q (w 0xdd656e83750516 0x24e23a8c751060d 0x1e9a49cc3f10cca 0x2e2430d4add8106) (w 0x191453d4b898c3a 0x26b442789c30f4e 0xa5c14587e7003e 0x444678375107e)) (q (w 0x1eba4e1c0170036 0x5c008801b0242 0xcaa4e1c9c3105e 0xa3a362c6ab0d8a) (w 0x1dc43d385e11b36 0xfd431a865109be 0xfbc0178611092a 0x27c429085270a1e))) (q (q (w 0xdd441f88530432 0x19943318a3d06d6 0x204c42185811422 0x5c00d80111386) (w 0x2854532437590ba 0x34841de48538b1a 0x270e10d81db02ca 0x299618281f10785)) (q (w 0x86610d82191a1d 0x213c41f8d811055 0x86c31b86430c8a 0x5c00d8011119e) (w 0x55e0ab83409a1f 0xdcc0ab838f1855 0x44409885d0f66 0x7c0ac801b0436))))) (q (q (w 0x377a0abc0170a52 0x18d431b884f0246 0x4446782910436 0x233c22680170036) (w 0x48e00b801b0022 0x213e10d84c318d5 0x210c0038a0f1325 0x5c46781570246)) (q (w 0x233a091c01b0022 0x48c3dc8d0f14f6 0x55e00b801b0022 0x379c302884f1bc5) (w 0x81437785cd0a92 0x109f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,548888),(3,66527433515093),(4,67),(5,262462633392378466706752110620),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,12886237208),(17,17593863946245),(25,7969822190145161576581),(29,11275640973),(32,77077544319542001067540613),(33,59243748473242993550229637),(46,554003234286264358),(49,562985691710398505),(51,13356171399),(67,9445602253386978427037),(74,7416248718502241697832),(88,44531328547216897752445456897255014404),(97,92915712581717),(98,544759511306622050728527675525),(100,14647097636781151133702),(101,66800826099900788803485832),(103,468425493705203782),(107,210474592314386612064247398404),(108,123314270960358154520010800),(110,77077322904561673680732317),(111,106115691282594),(112,69825968529475),(114,3837305613436785328133),(115,262474421489161483201370275844),(117,33551491928950896100589612),(118,7896134315035445108887),(125,860256252667011113),(126,574473999819390250738065793106),(129,7969822190145161552008),(131,391835709247488007),(132,118207835963539),(134,168797668150216573936684183442075429158916),(137,85772108210197),(139,1002753497152480338513062150150),(145,1335383),(148,574464933982809009617204076626),(150,88253540411941717050294276),(171,15503794339),(173,8301940149613870915732),(183,20771337580030681127413450389388836868),(185,756658069954011176),(200,986374640124461203),(204,490925348289396781),(205,59848063728020279710761032),(206,7181320242),(207,2109623158496576760461501847879684),(208,140202833797273),(213,1144041864204501158),(217,7564052382712138514580),(222,15944596504596),(251,1144041311294529686),(252,981897982156013608),(263,27112816739),(264,26643054691),(265,27381252195),(266,26106183779),(267,1941645),(268,7121271967702995574920),(273,1315075283132653572),(274,1315079681447600132),(279,94569275629700),(284,1324083581899038726),(285,30830043577577798159613956),(287,1040433780048076967),(293,1035923583082487942),(295,83019436843093),(296,8560172045898083270789),(302,2150187986168168849249794175631432),(304,69827377856572),(305,126455716831369),(306,3800466180030908145689),(307,8301940157860208124039),(308,1148524019194314902),(309,4685968447862754492454),(310,6789077428895189098590),(311,262470492295739760873408970758),(319,53332153016385),(323,307041168638452088749129302044),(327,57180980633648),(330,2251609936497483573855380341899308),(332,15089914069593136472110),(333,102266259734690),(342,495453140125351953),(345,7969961819876021706900),(348,307040565356287043782079545372),(350,8744747577974843482260),(351,67103352950413652806238343),(356,140200685912214),(359,2251617368972795316747496375877660),(362,68009493773195772754575508),(363,1040455223679312073),(365,72241877799447149084442760),(373,47834259333127),(375,9371648620262064889941),(379,725165861937856576),(381,20605184107795874617124120365495451668),(389,837766848812695697),(395,436889300727308295),(399,563000534983155748),(425,2662693),(426,139653480300713),(427,238715522013962260),(428,140200484135007),(430,105565801250971),(431,106115490078874),(434,144128933447737351),(438,68725651234845),(442,1335393),(451,1013431426018943096),(453,4612122914324849532953),(454,12685009052),(464,571992890830880815),(465,88859885128367218314510359),(468,69825297276990),(472,1013429776952729720),(473,53332488675393),(474,860239759992651799),(476,797212457570738214),(479,292768064666337297),(482,563003284902903825),(484,963883583378350217),(485,32040297801484556246286402),(487,37782953658532082238308398),(488,7969961814928219381896),(489,5704802357),(490,4685968447862754295870),(495,59243416400319521383055493),(496,80273342496835),(497,342312608973602825),(498,6308945987),(500,1040449724912705683),(501,887298196832829572),(502,896305396087570564),(506,1459208065542299652),(507,1459212463857246212),(509,7969916788280344584325),(511,876630),(512,112163609419908),(518,15089819494548301324294),(523,12027664488512367419398),(524,12027736546106405347334),(525,12027736550504854511622),(527,1148545463832142025),(532,8191327264457945718919),(534,1035945575865450695),(535,963883583378350214),(536,1035941177416278150),(537,1035945575462789254),(538,574473699433001609407595872390),(541,119860593524788),(550,5387052824449145176151),(551,3837138962656239230993),(552,1062960026334036105),(555,58337681405931764137042065),(557,127007083274375),(558,32040297616812779986280454),(563,1472713363241877508),(566,4686022493804511608892),(567,210471569778508172905779724294),(570,15053020595190753755202),(572,923326993851793540),(574,35738288857105),(575,932334193106534532),(577,468430992672546863),(578,986377388634980484),(579,5755947166927204007989),(580,119860593524899),(586,32039854985043498058162180),(587,9408708775686396313760),(589,486445939729899561),(595,77077322904561673210929302),(596,8302025743298712903840),(602,436900846203305999),(604,1013431426018943123),(605,869298643609600157),(607,69824827482185),(608,10810269458237556883522),(613,8301940153461960220805),(628,53330676514857),(644,68009789020199388517245085),(661,69827176153135),(666,118209849376921),(686,77378373727307818400481437),(687,140200551743650),(688,52232909922324),(691,1148519071593283734),(692,4381498181901044901968908083314740),(695,47830702170132),(696,999920078253678749),(701,468430991464464431),(709,17946728136034897073052428427879383056),(713,77378373745326614956474513),(714,2515281262251981731506388558430236),(718,15034196124),(720,436900845800595473),(723,52231030382612),(732,59380607868976),(735,981897982155915292),(746,64987179224159200287596694),(761,20771337609745775615891122542405337132),(774,1012666085185398941849200246788),(778,1148541615004549240),(779,563009333223759925),(792,631419546256445733528854118550),(810,55616823422432118175875205),(813,572024227247915055),(815,88253983147315782721110020),(816,869296994543485073),(820,65799361919847723191458143597205340201),(821,1148541615004549255),(823,15906472108),(831,314470321470415540720478142508),(833,13503584176538181550126),(837,139654017630414),(838,131407076245678),(839,139654017433774),(848,65894390187793823386845316),(864,1013428127148482695),(865,15503532103),(866,563017579627978772),(871,9408852893621774688409),(891,2804229396311381688324),(892,1751936540138848260),(893,1769950938648330244),(894,1787965337157812228),(895,35738289143853),(896,1751958533056086060),(897,1823994134176776196),(898,3318039),(899,1842008532686258180),(900,53332488618049),(901,47832312815641),(903,3252489),(904,66525352976425),(906,3318029),(907,9924825746548594450498),(909,8560158546095726968968),(910,563009331411722260),(912,906210193905181372408134221865),(913,797194311400996900),(914,833250047998459944),(916,3350811),(917,1013429776952729733),(918,1148548761762758818),(920,3219749),(921,3252517),(922,109407715909714),(924,3350821),(925,58337533764408135539343493),(927,3252519),(929,1315111018065862660),(930,1769972931565568044),(931,1787960941393371154),(932,1783483730447679532),(933,574469467639149535459931775058),(934,1819512527466643500),(935,1842030525603495980),(936,262462633281657466569179332624),(940,14352044320389790793794),(941,14499618272979467206722),(942,14794766178158820032578),(943,55616122220948195430154303),(944,680100174420918345),(945,8117288054694178029629),(947,2211045119104011747347490360803356),(949,8302016732800856170616),(950,67623992074276),(951,1463706163987136516),(952,3252549),(953,8264848494286016135264),(954,3318085),(955,1013398437112283152),(957,3252551),(958,262463238002884740209226858500),(960,14942340130748496445506),(961,572016533283668015),(962,14610298737421724516418),(963,127008023060649),(964,4362461201),(965,68009493705636830541693076),(966,1148524018992881814),(967,382843355748802585),(968,14905446628856040955950),(971,3318109),(972,1148541612990996637),(974,6198808639032118452264),(975,1008889885857849365),(976,3187055),(977,140200685805718),(978,80273342496875),(979,756685010740740136),(980,2535563669437486587768802113921030),(981,32038932580268223836233732),(982,900800198816596040),(983,80273342496852),(985,864771401797632064),(986,80273342496892),(987,1143994578694602878),(988,963850593599782998),(989,1035908187637710950),(990,684627416702812184),(993,77077839584549018143350918),(994,657604719426961424),(998,129755862343813),(999,37782953658532082641051652),(1005,3136216737647807332357),(1010,68725181653069),(1015,123314344747336099095494722),(1016,1008886589873487968),(1023,88255237579957639766507524),(1027,3837386660635610390535),(1032,4612122903329531928601),(1033,80273342496820),(1039,9371648620261259255829),(1040,441403896880578610),(1044,47833453633555),(1046,463918595274121235),(1048,4058752127208774099017),(1050,119860593524820),(1051,54429382639636),(1052,707149264137011284),(1053,8302034753246343667857),(1054,53332488167441),(1056,54432000286740),(1058,1324083581899038729),(1060,51682885181459),(1062,1044928033289609351),(1063,631419243803629898236387631257),(1064,10470203527),(1065,562996686692261908),(1066,15503532143),(1067,463918595878494230),(1069,8486042753695937536022),(1071,68725181423645),(1076,85766269542453),(1083,436895897461628957),(1089,2150098844208105591415719610859524),(1096,68725584339004),(1101,2150098844208105591415721020260358),(1108,4612109407376003186714),(1113,119860593524856),(1115,53330676531241),(1117,139654017433777),(1119,84122774044792),(1121,891818290677858368),(1122,1040432680335081608),(1123,727940178934488086356751859717),(1124,114910844272744),(1125,292763116058705949),(1127,80273342496888),(1129,2576140874392338474293128824471596),(1131,69823350874141),(1137,8302030241949530955840),(1145,3837242545447534395399),(1152,549493036112388155),(1158,130857387499591),(1163,752161617890566214),(1168,65289669037080275546398856),(1170,68726725025851),(1172,2535563671855448907461402672087084),(1176,463922444504809545),(1177,6788973833459308675159),(1178,69827377741886),(1179,51682885672982),(1180,563000536661073993),(1181,77077323026176458423279776),(1182,8560226109437932273797),(1183,53332152991769),(1184,382838957635182617),(1185,1148536666665377990),(1186,4685968447862754230310),(1187,66498963579883003948712076),(1188,51682885394454),(1189,50583374045204),(1190,69827377725500),(1191,1013428127551529110),(1192,270245118056046617),(1193,3837359656632179826705),(1194,495453140528185395),(1195,262474724163207620994697068550),(1196,77077323035185857238147232),(1197,977365238222061640),(1198,382835107800752147),(1199,977365238222078024),(1200,1049444271125954600),(1201,5756068751472759291956),(1202,101709120864280),(1203,70126220694607953212260484),(1204,563017029335531597),(1205,7084009138750291968040),(1206,1044962121573015718),(1207,5608269612853527642136),(1208,1040450275608436886),(1209,60755311558116503454924933),(1210,69826371108947),(1211,7933005284632488460420),(1212,53332622934095),(1213,905307647540011128),(1214,756688308402987032),(1215,47834460635158),(1216,262470492037476332793191841836),(1217,109962438058089),(1218,12349259839),(1219,756690507426242588),(1220,55616491367525793297227912),(1221,101715093651496),(1222,833251703238492188),(1223,1035920281392980070),(1224,869299193432580246),(1226,50583239294995),(1227,725163659089313856),(1228,725165861937872960),(1229,77077581330116591167545506),(1230,47834460618772),(1231,69825297342526),(1232,382843355748802580),(1233,127005942423702),(1234,999920078253432979),(1235,12349366422),(1236,92367097765940),(1237,572025878662783005),(1238,10939588632),(1239,53198639728292136364343429),(1240,65289410679057909309161617),(1241,65288783381671362859958405),(1242,414377898989232148),(1243,35738154770464),(1244,6510272579),(1245,53332622934081),(1246,69823350833184),(1247,427860108219940872),(1248,32039670540121858879045636),(1249,734122477416030228),(1250,8744801638214412869768),(1251,53332622835777),(1252,122604070346817),(1253,563003286044147789),(1254,69825498636355),(1255,69825498578969),(1256,13825794191),(1257,436900846605959197),(1258,92367097782377),(1259,69827377856604),(1260,54431530385428),(1261,436895898602479645),(1262,66527366406229),(1263,9445602264933595349041),(1264,53332488560672),(1265,35738288988192),(1266,562985691106377760),(1267,68727664549933),(1268,119989724978908981572468742),(1269,127558852419759),(1270,127556503052325),(1271,50583239548948),(1272,414377898519330836),(1273,69825498677280),(1274,66526292647977),(1275,83015275585556),(1276,563017029805252677),(1277,981897982156275784),(1278,436889300727308296),(1279,436889300727308313),(1280,53332488618009),(1281,53332488560665),(1282,62871263824369476659413128),(1283,67623992074260),(1284,4612100396326712680473),(1285,50779496524210752050233369),(1286,58034638010511503456010265),(1287,140200685936803),(1288,563009333223923732),(1289,88512363921416),(1290,68725651431484),(1291,563000536661000252),(1292,7379400274594278998037),(1293,382835108740366361),(1294,109960827248721),(1295,66497856775238581711151237),(1296,864776896871931929),(1297,69825297104947),(1298,436895898602676292),(1299,66526292648009),(1300,140754603065537),(1301,391835709717291015),(1302,129757941899301),(1303,328785314732777492),(1304,69823350931488),(1305,549493036447842323),(1306,238708374114467845),(1307,62870636653085369849487502),(1308,53332153073696),(1309,68725651243059),(1310,563000534983155732),(1311,1040437078246555688),(1312,62870046267194771252543621),(1313,382841706011574301),(1314,562996686222671901),(1315,122602056810525),(1316,53332488224785),(1317,68727664451629),(1318,7674552683927042113669),(1319,68009493773195773224362132),(1320,35735805804552),(1321,69826371108929),(1322,4381493223491685054086858595696774),(1323,562997787881611284),(1324,562997787881807901),(1325,3837251556495415623705),(1326,328789163828887577),(1327,495453140528291910),(1328,455612109564569950130793013318),(1329,562997787881611289),(1330,35738154639377),(1331,69827176489054),(1332,633897540553135672388972970128),(1333,4665489063924219245439207366377620),(1334,1013430327178879174),(1335,118761685827731),(1336,118207634505848),(1337,140202833797313),(1338,139646030569559),(1339,14905446628856108064800),(1340,140203303690415),(1341,1040442025780912232),(1342,8486475169635755163801),(1343,1035941177416278159),(1344,562979093835259945),(1345,3837251556495415623687),(1346,69827377872990),(1347,118210453331992),(1348,77379554476576516559077533),(1349,65289410679057909577621637),(1350,130857386434599),(1351,105011884302430),(1352,139652339040351),(1353,127006345199791),(1354,5645361291824506896504),(1355,140200686059686),(1356,127558852092039),(1357,8597083550644242866247),(1358,1148538315932745878),(1359,468414497984487432),(1360,6107619353),(1361,572023680378134576),(1362,9408911456353338753065),(1363,127005942268039),(1364,4058752127208035786790),(1365,70126220906302428157116551),(1366,1148541614534877334),(1367,127558852591751),(1368,15717068780757343856017412),(1369,140202632265839),(1370,572025877857574941),(1371,53332622778397),(1372,69827377684545),(1373,684626311486185496),(1374,79170474745897),(1375,562996688168853533),(1376,69827377872958),(1377,900805692213436477),(1378,30830486416546749686530052),(1379,69827377684542),(1380,68725987065885),(1381,14647138180724012105732),(1382,14942340133497879494722),(1383,126452360929332),(1384,35738288914449),(1385,574469467638996422422275620996),(1386,85770296107069),(1387,84122774044724),(1388,544994933439070225),(1389,633893310382813301942974087313),(1390,50780271476638871260962825),(1391,6493974569610130817105),(1392,468427692459982856),(1393,2150190453584585897409895756611588),(1394,752191854459879465),(1395,2535571097077574703578763847958534),(1396,8523620369),(1397,69825498669118),(1398,15053020599039849799746),(1399,53332488708128),(1400,77380660763244850986926102),(1401,17614096554155175573891340048665821190),(1402,1148545463832068271),(1403,869296994543140880),(1404,50583642480660),(1405,328780366661976081),(1406,77379554458557169306640404),(1407,35738154827823),(1408,53332421550112),(1409,46731391868947),(1410,468430992672219143),(1411,1148536666665377993),(1412,85771571437601),(1413,981897982156210240),(1414,62870636594536924620849285),(1415,1144034165945630846),(1416,62871559003799854209179781),(1417,130299510718544),(1418,88859885128367218314510342),(1419,53199119357155448965939336),(1420,53332488593440),(1421,8523595835),(1422,17593863831559),(1423,14647097636780345917465),(1424,109958344278113),(1425,328785314934104086),(1426,328798508603834385),(1427,83570937307169),(1428,8265010643116404113568),(1429,69823350702097),(1430,8389484636),(1431,68725651243067),(1432,69827176046639),(1433,495453137709432877),(1434,69825296998447),(1435,12433582936723997425730),(1436,468430990793400358),(1437,108307734503444),(1438,68725651152941),(1439,68725651284027),(1440,382828510462550021),(1441,3837386691975785865248),(1442,1013429776953188485),(1443,8523702366),(1444,292749920375586836),(1445,1787996129121157170),(1446,3837283095438648746009),(1447,572024229395554336),(1448,328785314934104084),(1449,68723839295520),(1450,3579082728200118837280),(1451,1148541065181528254),(1452,7969880750134456926341),(1453,12752191511),(1454,69826370846779),(1455,238718270792957957),(1456,9445746396616225054880),(1457,68725651497020),(1458,122106193731489567527477280),(1459,981902380337037398),(1460,2576170584952838601561957374214188),(1461,3837206520499544596488),(1462,999917878961684551),(1463,139646299021407),(1464,65287897906426778783719557),(1465,463918595744276548),(1466,563003286044188704),(1467,8265123243004034801759),(1468,6198808653876867432469),(1469,8523395679932774949014),(1470,8560262142083443769477),(1471,1153061707776245966),(1472,999917878962102407),(1473,66498484090639526938181777),(1474,562996688168656921),(1475,56631426146377),(1476,807170154911494033511581073480),(1477,468430992672694351),(1478,17614238560735380151456110419145769004),(1479,140754602934465),(1480,292766964148019217),(1481,53331683303456),(1482,1148538315999994054),(1483,5172564151737207253092909745405990),(1484,563017030878896181),(1485,563003285440184340),(1486,53332622934089),(1487,563000536660934676),(1488,9445746393866841956512),(1489,69521536635570077278847113),(1490,8486204891529061244949),(1491,122060287959193),(1492,69827377766429),(1493,53332622778400),(1494,118761685827737),(1495,50780529785106249844572200),(1496,563003285440069692),(1497,69825901346878),(1498,1783520567308533806),(1499,7969822190145161560199),(1500,1842030526073356337),(1501,62870636653085369849487496),(1502,109407246131222),(1503,6198813158030546354216),(1504,53332153073729),(1505,55616491367525793297211525),(1506,69825297277007),(1507,17614177713508382658974751463701684228),(1508,1144006670839177256),(1509,9408614189647384486038),(1510,572025877857476637),(1511,563003285842878496),(1512,563003284903239712),(1513,563000535318634528),(1514,563003286044188752),(1515,1148519071593316514),(1516,2150158272886700134584117446836249),(1517,7895909108658079178784),(1518,972895727280791687),(1519,6510329873),(1520,9408879910272407773346),(1521,981897982155882520),(1522,139653480439977),(1523,35738289143849),(1524,8486186877130551762965),(1525,126451958226996),(1526,127004935659670),(1527,7969930299079226761349),(1528,4464440867097980248072),(1529,1144037465621381325),(1530,29139004497942),(1531,127008023060633),(1532,126457259958377),(1533,515041393876433066745964642444),(1534,53332622778385),(1535,8560068465856640852101),(1536,7564011843719496237213),(1537,70125999545371894375547016),(1538,544758906216522944908151144581),(1539,77379554463065167384281233),(1540,118761685901462),(1541,53332622934041),(1542,292768063391268881),(1543,1076417492459208774),(1544,35738289045529),(1545,69521425955105635424600263),(1546,1013431976379072665),(1547,328780366661992465),(1548,53332622385169),(1549,8560329699376321863814),(1550,15503769769),(1551,544759511306622050728527675537),(1552,67128163885980343808785914185186852868),(1553,563000534513369133),(1554,68010268680581851062206621),(1555,1148541614467629206),(1556,69827377815614),(1557,35738289143833),(1558,16040902799),(1559,292766964349378577),(1560,8302007728900203028615),(1561,12886450351),(1562,53330676531217),(1563,1153061706366836926),(1564,2150145887743171632728848044654617),(1565,495453138514878481),(1566,495453138984640553),(1567,12027736547755672788998),(1568,562985691106394148),(1569,32989308690452),(1570,436884902144081949),(1571,57179973738535),(1572,65289410679057909309161607),(1573,53332488675353),(1574,53330676531260),(1575,8523143429417253658646),(1576,53332153016352),(1577,8302016732800721494100),(1578,69824827367446),(1579,105007723020329),(1580,292763115857379348),(1581,118209849401479),(1582,68723839320093),(1583,1148541614467629209),(1584,69824827367449),(1585,9445881488103713685526),(1586,4612176961917619044372),(1587,130857454854319),(1588,53332622876701),(1590,65289927187891973176606855),(1591,83019638169685),(1592,4021858626415561875526),(1593,122604070322279),(1594,572025879535558743),(1595,8560194582591138570249),(1596,563003285574426644),(1597,35738154696721),(1598,1040435979876483207),(1599,307042379040141845761037533250),(1600,105561505751093),(1601,2069045966237253913933491984211972),(1602,8560118009301033877637),(1603,1040422781911228438),(1604,53332018831392),(1605,53332622778393),(1606,51683154124822),(1607,69825095983126),(1608,69826371084375),(1609,20771337599837721755763337266649415684),(1610,123615875086324775648419849),(1611,69826371051545),(1612,92368640942129),(1613,127004935659667),(1614,7969862722541807911060),(1615,468426593351049284),(1616,1076480171736342663),(1617,47833118089224),(1618,53332622811168),(1619,69823350931481),(1620,707149264137011320),(1621,101716167983128),(1622,238713322386694149),(1623,130857387614409),(1624,572010483352510493),(1625,869295894696312982),(1626,3837386691974174916615),(1627,3837386685927398170694),(1628,51682885648391),(1629,963880277930328145),(1630,15973802153),(1631,2150158272886700134584118252052486),(1632,900799098364567561),(1633,178283314408939000453610389508),(1634,2535571091334512887541831674511366),(1635,77077323026176458423279769),(1636,32038674249289998237229062),(1637,571992889958408224),(1638,495453140125556784),(1639,1144000075715584033),(1640,65289669010057028514816145),(1641,1008926177124515936),(1642,9445602264932789985425),(1643,1157548814259380416),(1644,122060287959187),(1645,85765463941141),(1646,2150173130585465956269840052797468),(1647,572013783833829449),(1648,1062977068563013765),(1649,572024230133956687),(1650,35737685065757),(1651,35737685008413),(1652,47830903496724),(1653,47833118089236),(1654,123709958054041),(1655,14647012045846229434372),(1656,1044962121572753543),(1657,64987179116064012466552977),(1658,17046528094),(1659,119687567288493311217205314),(1660,562996686692458525),(1661,8043721778971679006760),(1662,864783495552901184),(1663,563003286044188737),(1664,69824827506713),(1665,130857387475113),(1666,22541666271249),(1667,382835107062530056),(1668,52231164887063),(1669,680090276534099976),(1670,12752191527),(1671,14429741161),(1672,549710667369743584149977751590),(1673,69827377815649),(1674,20771337592410081520240230993746149422),(1675,3837283095438514528281),(1676,1315075283132653589),(1677,55616491367525793297137797),(1678,140202833854657),(1679,15089733919008555704326),(1681,1013431974902087732),(1682,864788446912544809),(1683,17614096554156082120614521895129235460),(1684,436884902143983641),(1685,68726725238869),(1686,1144024264971591785),(1687,968378385838686361),(1688,3837251556495415607321),(1689,1035911485299957784),(1690,572025879065780257),(1691,1035913684323213340),(1692,68723436593188),(1693,14647174208971610841094),(1694,76775091580282199944462496),(1695,900805695502098460),(1696,3837359658831538552840),(1697,68010268698602296885616785),(1698,17614238568165740802326436309092384812),(1699,21104030006664844438919634463823872044),(1700,140203706269759),(1701,3837161480654375944197),(1702,68726725271643),(1703,4501284810151336255514),(1704,123315045764145496331927584),(1705,8486403099393105141824),(1706,15089828501747556081668),(1707,68726724976693),(1708,20771378196846996932004104412875571244),(1709,2150158270771006118243477641109550),(1710,69827377815646),(1711,436895898468458528),(1712,2150158270771006118245676664365100),(1713,2150158270771006118245676865724465),(1714,9371981927318366920809),(1715,563017031013433421),(1716,1035937873579024436),(1717,1035933475532513344),(1718,69825901289545),(1719,730406688509696678035254820870),(1720,53332555767860),(1721,106115221520534),(1722,35738154770457),(1723,9408879903675136622745),(1724,1013431976379097286),(1725,1148541614467653830),(1726,59380607868999),(1727,118761685434439),(1728,1040449724912836774),(1729,292763115857453076),(1730,53327991848980),(1731,69825297096763),(1732,1148541614467235911),(1733,4464607518428148318249),(1734,118210252177561),(1735,69825297104943),(1736,382835107532316694),(1737,65289927187895271509975150),(1738,427888698072670233),(1739,8560172024452035813396),(1741,1783483730447704105),(1742,495449290224042025),(1743,119688268305299409180672066),(1744,1148512474120765504),(1745,7121163872514973270152),(1746,5387052824449145036873),(1747,262470492037476332790977060868),(1748,510084495341827310257418862726),(1749,1783483730917580844),(1750,109959283810388),(1751,105562780213273),(1752,1153061707440677057),(1753,123709488226505),(1754,184661330094096401),(1755,109959216701481),(1756,8523825199),(1757,8486484173537817460935),(1758,69825297244222),(1759,69825498570814),(1760,1148545463832207567),(1761,119688268305298858082418720),(1762,689126064366452752),(1763,262471096758649569834780794900),(1764,67103352950414751847989380),(1765,923346236781568105),(1766,7896071221203576725568),(1767,127005942472854),(1768,4612240021110173220910),(1769,562985691710398512),(1770,562985691106394132),(1771,1008885487811305545),(1772,67706376825036978615287881),(1773,8560329674634894262425),(1774,2150158270771006118244577152737324),(1776,50583239565331),(1777,1013431426018992285),(1778,53332488618047),(1780,1035942826683719814),(1781,53332488618063)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2533235 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20c0b381371b41 0x202442787bd0242 0x1eb450787a710be 0x86c145885d02ae) (w 0x4409187b91026 0x212c1d780170036 0x20c3d6415786ea 0x4dc346816715fa)) (q (w 0xe9c6d087a70dd6 0x1eec4d68121141e 0xa4410d828b02ae 0x1ee437783af0b9a) (w 0xdd442588130246 0x55e00d8011002e 0x4844e1837310b9 0x210c0ab87b3003e))) (q (q (w 0x5c00d80111026 0x48c54387b882af 0xa2e00b801b0022 0x204c09081d915f5) (w 0x5c00d80110516 0x20ac1a189a68523 0xdd60b28b51026e 0x1e9c49a8083137d)) (q (w 0x269c1a08343071e 0x4400d80170436 0x20ac1a182188437 0x4dc0b3806b0106) (w 0xa443e283750436 0x48442e815710c2 0x6c008828b1026 0x169c6ae4219802e)))) (q (q (q (w 0x29ec3dd821b9852 0x210c0908219107e 0x343c409815710c2 0x1ee4145885d119e) (w 0x4400d80170246 0x8661b98ca68247 0x204c0ab88610f66 0x6c0088123003e)) (q (w 0x2eb2008c85d002e 0x12140ed8be30a92 0x4423c847f07da 0x5c0f18cd2802f) (w 0x4423c847f090a 0x6e0908812802f 0x309c09b812382ca 0x37242a487bd002e))) (q (q (w 0x441f685cd0f5e 0x66e31b819a82af 0x152c145cbab0f59 0x5442a285430b46) (w 0x204a148c01107da 0x334c3da87af0716 0x121423c847f02ae 0x5c14887bd0022)) (q (w 0x11e423f815719a6 0xca20abc011090a 0x19c468142918446 0xfb45d986dd0f76) (w 0xf0418087a70022 0x1bae2c4893886eb 0x151409b81230f5d 0x441f685a30247))))) (q (q (q (q (w 0xe641ba4809802e 0x55c3db80171012 0x152c1458cd286eb 0xdd45f180170a92) (w 0x44242847f08f2 0xa2e1f68bac802f 0x11fc23c837517c6 0x5e00b8011090a)) (q (w 0x15245bb48098b46 0x11e423f84851b92 0x1edc4048017107f 0x11e41ba8be302ae) (w 0x5e008848508fe 0x121423f85490bad 0x150a0abc6d30022 0xdd60a8801107da))) (q (q (w 0xfb40a8854502ae 0x47c38141578022 0x6c3d748098222 0x59c0df8b508037) (w 0x1eb43d380830036 0x55c3de864b0c9a 0x18ac170868e9087 0xfb4421884f8c5e)) (q (w 0x210e369801108fe 0x21863c2877b1711 0x1ed45428d950f5d 0x1eec33981570f7a) (w 0x341a0abc8131086 0x175c2a248438106 0x264e1528d448baf 0x4843d68add02cd)))) (q (q (q (w 0x1ef42a381370486 0x20fc29e85450c66 0x30a42d186710f76 0xfb43da89351582) (w 0x20fe40981570022 0x4dc4d3c1dd1b21 0x334c40983ed0a8a 0x121423c847f107e)) (q (w 0x264c19549ad8022 0x1af4290867b1436 0x1b6c1d486dd1446 0x1e9409089ad0b46) (w 0x2bac6df881307c2 0x11e423f883f19a6 0x55e0ab8011090a 0x1b4c1f681510bad))) (q (q (w 0x2f8c008848508fe 0x11fc242883f02ae 0x322a0abc01108f2 0x55c3d743e18b6a) (w 0x1f142a58cd082af 0x136427684f313f6 0x11fc1f683eb090a 0x1ed21f5c01108f2)) (q (w 0xfac2d185e10b02 0x55c3db85cd19a6 0x44242847908fe 0x2dd43da43eb8f5e) (w 0xfac3de81dd0f5e 0x11fc2d185cd19a6 0x1edc0088479090a 0xfb409183eb82ae)))))) (q (q (q (q (q (w 0x2f8a091c1dd0022 0x121423f812302a2 0xfb41f5854508f2 0x1e643d341238022) (w 0x59c0e980830b7e 0x1ef409b801b02ca 0x334c6bd85490f5a 0x11fc00b8b0b0246)) (q (w 0x14f42a28479090a 0x1edc00883ed07d6 0x1914226401782ae 0x11e423f801716ce) (w 0x12144598011090a 0x6e008847908fe 0xfb4467819b0185 0x2d9c3d7801b0f4e))) (q (q (w 0x11fc23c8485002e 0x46451e401b8022 0x3694467412386fe 0x11e400b8b670036) (w 0x6e008848508fe 0x224a0abc20b12b1 0x76c09f88f51b22 0x147a0cdc9031156)) (q (w 0x13fc23143eb8a1a 0x11e633c8a84889b 0xe04365447f851e 0x1ee2242c74f079e) (w 0x1bea2dfc149029a 0x48467445d7821e 0xcbe4f7832e8d7b 0xbfc3d2c1df0785)))) (q (q (q (w 0x13ec2808b0e85ff 0x20fe2c285e88f8b 0x256607b84c901dd 0xf0a4c9c30d0975) (w 0x6524d6c2ab0546 0x1b422b6c1b50ada 0x34c21c0c3810cce 0xd740da49bf8c92)) (q (w 0x324c5b141af835e 0x1bf426e84e50f0a 0xfde24683f686bb 0x31b2246c379185d) (w 0x171c2a049c3868a 0x27ee1f78d9693df 0x283e003899d0c6a 0x1f3423484fd1389))) (q (q (w 0xa7c19849c587fa 0x77c6064a7b8542 0x2b766d583c0950f 0x2bf62c087e50bd1) (w 0x1a86350841d0025 0x15ac262849f0875 0x140427d843a8ad7 0x11ec2cc80c4961f)) (q (w 0x2dde0988184818b 0x1b9a172c2e501a9 0x19e44944a6994d2 0x13e44908a4c9713) (w 0x2d0c4304921813e 0x13b461e48619912 0x5540a988129687 0x30365be881297c7))))) (q (q (q (q (w 0x12141e785910d91 0x1d743ca839d0736 0x170c2dd86b508ea 0x1e561cd89288ebb) (w 0x113a61bcc370c11 0x16d444b444f8606 0x191c17c86a498d7 0x15744c9859298db)) (q (w 0x164e0f085e88abb 0x71e56081c71509 0x2e524c9c6431109 0x13541724c8b9826) (w 0x1e403886fc85cb 0x329e281899289ab 0x33464448007110d 0x7bc2f44cd38a92))) (q (q (w 0x15cc26c85e899d3 0x7743f54d039116 0x2e9a681c88b1a06 0x30744d44d0f8a96) (w 0x259c5ff850a9a43 0x26a41218c9b1aee 0x18d44178d21084a 0x34865f5849f0a0a)) (q (w 0x24dc01680511561 0x16b42f04ab18a5a 0x195464d89669a8b 0x19240fd88631316) (w 0x22142838d690856 0x22240a88d0f0a8a 0x20bc69088971a8a 0x18d42b5857309b2)))) (q (q (q (w 0x1204681849f1116 0x141e24f859b0b3a 0xc144068ad5185d 0x127c27b843b0b2e) (w 0x22542838ca70f92 0x298c3f546559326 0x4d45274a63901a 0x2a439289c50206)) (q (w 0x26a42cb864514c6 0x19544c984f70876 0x18d444a849f1112 0x141c2fd85f5110e) (w 0x13dc16b843a8cab 0x2fac32a89930e4b 0x1faa283c49f0a0e 0x222c29e854b1402))) (q (q (w 0x1c44487250842 0x15ac2b984d9110e 0x166a32ac507093e 0x14162828c2f8902) (w 0x5a264dc655093e 0x329e3f5853f026e 0x329c444813f02d1 0x13ec3e4807f03b2)) (q (w 0x22143f5856b0986 0x130e64d85f50caa 0x74c44489f70a81 0x221c4068113000e) (w 0x17d4261843b0b2e 0x127c2b587eb1936 0x2e9c44444c38a0e 0x141c2b58887000e))))))) (q (q (q (q (q (q (w 0x18ca261c5f50986 0x14124fbc2590462 0x130e32a849f0986 0x280232ac56b1a1d) (w 0x19543f5857309b2 0x186c1f1816a9403 0x1444364866501d6 0x148429386a90d5a)) (q (w 0x44c1b6838103ca 0x155c2cb8887101a 0x13dc281843b0f92 0x15cc4408a011116) (w 0x22342838895093e 0x79632a87eb0986 0x195608583f10a4d 0x210215fc851057d))) (q (q (w 0x37a430d82bf0226 0xf6c43f42bf8806 0x30a41b08ad5071e 0xafc5ca8897129a) (w 0xe0407586a305ce 0x221c406893906da 0x136444085570b2e 0x2214283856b0ae6)) (q (w 0x2254261888d03ca 0x21fa15fc5fb0bf2 0x30ec351838f13be 0x25345678c2906c2) (w 0x36ec3e48943112e 0x17ec15f843b161e 0x127c2b984d90bf2 0x22340f288850a0e)))) (q (q (q (w 0x127c28288950986 0x17d428242bf83ca 0x79624f81e5057e 0x334215fc66101dd) (w 0x218a0f2c50703ca 0x794449436d963e 0xe0633983d483cb 0x13642798dc508c1)) (q (w 0x44c1f7854b0bd2 0x7bc50a8b9f0a3e 0x22242c68379032e 0x2e9a1eac437000e) (w 0x1c44485cd0a8e 0x14164a688968987 0x130e2c683790986 0x2dfa283c113173d))) (q (q (w 0x168c44b83d5083a 0x1bd40f785e5129a 0x22241d784c31116 0xde42c68507000e) (w 0x10841ea441d832e 0xf560038889083a 0xf544458c5f0a09 0x1c444841d0842)) (q (w 0x65c1bc858d0a0e 0x17346698ba687ab 0x253444b81970a0e 0x1c44483790b1a) (w 0x222c2768ce8883b 0x16341ea8885083a 0x10762da8a5287ab 0x186a261c8b710c5))))) (q (q (q (q (w 0x1416356853d0806 0x108432582e10c5d 0x2fca283c68b0d1e 0x22041b6455788ee) (w 0x28921b6c7eb03ba 0x12c20d456b87e2 0x17822fac4450896 0x2a122fcc5b109b6)) (q (w 0x25341a686c9059e 0x2c32167c6b5126a 0x193467845fb8132 0x18240f286048d17) (w 0x47c4e0851e83cb 0x250e2158542916f 0x26024efc153067d 0x16d455b4a018b52))) (q (q (w 0x294e2da8c0a944b 0x9d2502c20d1409 0x7cc60b4ab78486 0x11241fb844695ab) (w 0x2c3625d83d687ef 0x3452587c4d502d1 0x2d4c69483c3072a 0x80c3014b9583ea)) (q (w 0x305e26d8b9297e7 0x31264dc4d50f09 0x3160ff800f0262 0x3a407184eb0169) (w 0x1d3437e8715019a 0xc141ca83911b56 0x129420040b583be 0x4742eb403d807a)))) (q (q (q (w 0x38e2578cb6819b 0x3a60a681490f5d 0x6fc0e18c8d1301 0x2bca252c3950722) (w 0x1292275c5130a2a 0x26dc45a88f109ba 0x1a8c2488dd306e6 0xc04322869f0cce)) (q (w 0x279c3558a808baf 0x1a5c20189f68e2b 0x20c3238d17088e 0x4e409e877c8f5f) (w 0xf0c0b482f50efb 0x33ba17ac1db077a 0xe4438049f78272 0x10945574a81872a))) (q (q (w 0x319c171834095e7 0x20c5f842e3848e 0x2abe2158aae97e3 0x13642208a130c0d) (w 0x5e4ef80169427 0x2a9a0cdc19b1001 0x5542a94c67829a 0x924317864b029a)) (q (w 0x125e1a28496994f 0x251a65bc1df0fad 0x243c05f817d070e 0x76c0f187dd1002) (w 0xe3c19c81d105fe 0x33e44118dd30786 0x64455830106e6 0x224c4958c1d10f2)))))) (q (q (q (q (q (w 0x92416488f50492 0x154c613855499a3 0x1f542cc8c1e99d3 0x228442f8c3b1032) (w 0x317c669895f120a 0x30f2677c0070bb2 0x4541928cc506ba 0x2e7c18f86d10056)) (q (w 0x307c40d402b86e6 0xac2b985810fae 0xae42f80451876 0x2e7c01681150ded) (w 0x1c4af85811762 0x122c02283730056 0x2442015c1590012 0xd7643d88e71686))) (q (q (w 0x22144318b431115 0x1512015c35d0056 0x13b42f0835d8b46 0x227445688a30b02) (w 0x5f4677854f0056 0x1c1ff8aa702fe 0x33a431986710c6a 0x3074317864b0592)) (q (w 0x23aa015c01b0492 0x13744768c5f094a 0x374c1e18c3d199a 0x221c18083730e2a) (w 0x21b446c889f11ee 0x24674802b11e2 0x122c65382c919a2 0x192c31a8c1d0032)))) (q (q (q (w 0x92431986710c5e 0x10942a940098036 0x291440c402b8856 0x12964758889120a) (w 0x23644738a451029 0x6c0158008948b 0x260c6db88788057 0x227c2eb88f69307)) (q (w 0x175e003886d11b2 0x21bc48280631141 0x175e66985d7154f 0x208c1c380c7128d) (w 0x224c495890314b2 0xe3c2af85d711ea 0xd140bf817d0682 0x924316867100ce))) (q (q (w 0x153c03280110032 0x109401589830856 0x23da0bfc01b0012 0x175e436889f00c6) (w 0x1b9a5a1ccd31125 0x2a9a60fc6ed0bde 0x22aa2ebc5d7000e 0x175c43c892b00c6)) (q (w 0x153c4c18b430baf 0x188c60f838f074e 0x1094215854f02fe 0x5fe00d80090056) (w 0x19345e582291099 0x194015817f0c47 0x2600d80110012 0x221c44980071111))))) (q (q (q (q (w 0x5fe1b984e88057 0x6c12480650681 0x260c2eb802a89d3 0x109400886230856) (w 0x6c12480650f1a 0x19a274c4e9071e 0xb24274801b0696 0x19e00d80650492)) (q (w 0xb2644a8a63110d 0x29142ebc6431bb1 0x2212164c4a50592 0x22745618a1908de) (w 0xb242eb88b111b2 0x127425181b30c02 0x9d40cd86110562 0x1b840ca866d0452))) (q (q (w 0xd042af83ab0dc6 0x32f413486710266 0x19427480670c9a 0x44215842500b6) (w 0x6c00c8249008a 0x15e445440098012 0x11b45cc40678a1e 0x2602099c3730d6a)) (q (w 0xef436882c70922 0x6565e98b3f0786 0x17942f385771719 0x10c42a1419b994a) (w 0x21fa0d9cc5b1346 0x32f4431426994a2 0x34ec6cf42c98106 0xf3c13786c9088e)))) (q (q (q (w 0x4e409e81c500ce 0x19ec56782c902d2 0x24d46ae86710cf2 0x220444786b5150a) (w 0x22543218b1b000e 0x367c49c41c58daa 0x106c3bc877b0eb6 0x220444785bb163a)) (q (w 0x24d43398679000e 0x14745a842c98c86 0x1a4c65e86c910c6 0x1ad416484470892) (w 0x225456786710c86 0x186444641c5838a 0x2b72164c6710f5e 0x10c60ed83ab963e))) (q (q (w 0x2022236c881111e 0x2cfc29087490466 0x1d6444a850f0af2 0x1d0c39787370e66) (w 0x8ce440888f0552 0xe4c35f89010775 0x1d6438086830a1e 0x89439787a1042a)) (q (w 0xbd210ac881111e 0x1a7c1688215054a 0x296c440888f0466 0xfcc1f883011a62) (w 0x190c22484dd088e 0xe3c60842158106 0x225c33885cd0dda 0x18443318aa30d3e)))))))) (q (q (q (q (q (q (q (w 0x222c10a86130ca6 0x10dc22389ff07de 0x874041824d0056 0x85618086431a62) (w 0x1a7c35284390591 0x894154846c844b 0xc0452d8d31042a 0x149a10ac7eb0c86)) (q (w 0xa0411c4225916e 0xe0c1668c108467 0x26fc31082330e92 0x190c447869b0d26) (w 0x15ea119cd2b0cce 0x722164cdc305e2 0xa041a6835101a2 0x5840ae82c90706))) (q (q (w 0x1b34119844900fe 0x34ac35b86670e86 0x46c321888f08e2 0x1d943a087370dfa) (w 0x220437d87191012 0xc1a068c11f0222 0x58459e8c470592 0x2d34351862100fe)) (q (w 0x11d426e86750892 0x24e4321888f01a2 0x47c08886fd081a 0x34644088090eae) (w 0x5763538c0f0dd9 0x1b2a0e4c6b51129 0x8ce1bb83bb0546 0x33c4eb849118e1)))) (q (q (q (w 0x24d41698a8485eb 0xe0e31b898e86a3 0x26421c9c1510b7d 0xa3439d446d874a) (w 0x128e0fd8a1e893b 0x1c92252c14d1385 0xf9456544e989fa 0x16fe6048a6a8af7)) (q (w 0x19a22ebc0a11389 0x2cb40ca46198c8e 0x3c416c80d4832b 0xfe4234466981ee) (w 0x19459d84648d07 0x42c00386350036 0x62c081818d0bae 0x1c31a80a90692))) (q (q (w 0x11922ebc20b0a9a 0x1c31a803f177a 0x82c0c58137031a 0x18d40c58ad30a9a) (w 0x1c105854d0022 0x1afe322887a807f 0x61c097885f130d 0x24c00d81490d7e)) (q (w 0x82c2a6803f013e 0xd1400385d71352 0x175e31b891a807f 0x124c0b383e312fd) (w 0xf8e4ce850d0a42 0x1e0436ac52b0e99 0xc25b84948e33 0x4fc4bf83e3126e))))) (q (q (q (q (w 0x200c09088948e4b 0x90c5f2833a8e77 0x1d0c5f48bea8e87 0xd0c08987990c6e) (w 0x15840ce84948eaf 0x24dc001831d096e 0x124c09f897f07c6 0x2fac28685230a42)) (q (w 0x2a5c3a143e3800e 0x34ca2b0c3430486 0x1d5c21b856107c6 0x1c921f1c007007e) (w 0x267429084930af2 0x1afc4be89a90242 0x143401f83e313aa 0x365a01fc437000e))) (q (q (w 0x1c31a81211676 0x33f435f89a907c7 0x26a40034561800e 0x185c4f6831e8eaf) (w 0x1e861b983ef0a3a 0xec0d782b70369 0x85c15e81ae8077 0x11645698184842f)) (q (w 0x172400e801a856f 0x180c379841f0cd6 0x372c1fe82b70c16 0x15cc01d82170c22) (w 0x283c08587a10a3e 0x1d5c55f898703fe 0x33f42b0897d0a9a 0x18d428683830d7e)))) (q (q (q (w 0xee01f8011000e 0x283c2eb415b82b6 0x11942128d6b17d6 0x4c44ce801b07de) (w 0x18d40ad810b025e 0x2a42a6803f000e 0x2afc5f5415b8076 0x14340038d370bae)) (q (w 0xfbc09442b782b6 0x42c28f8a4f0f16 0x18d42868a570b1a 0x203444a803b000e) (w 0x8746ed412982b6 0x209443481250662 0x263452742bd915a 0x217c4078a0f0216))) (q (q (w 0x1c31a8129057a 0xec126803f0022 0xb52094c2b702b6 0x100c29881371316) (w 0x42c28f83ef08ca 0x143442f8a570b1a 0x153412680070c6a 0x31ea0adc03b0152)) (q (w 0x203c406877710d2 0x225215bc1ff03a2 0xadc0ad85d7057a 0x1c31a812903fe) (w 0x4a601d803f0022 0x200c456873b19d5 0x229c39287ec82b7 0x148450784930af2)))))) (q (q (q (q (q (w 0xd0215bc50d133a 0x14c42968137076a 0xdcc60e82430806 0x143415b81210fda) (w 0xec094815b086e 0xf8c69942b7807e 0x56c00382b71ad6 0x25fa01fc03f0252)) (q (w 0x1c5f5803b0d86 0x1faa01dc13f007e 0xee01d803f0252 0xfe25d819306bd) (w 0x157a094c3771721 0x18f440e415b8022 0x340044193902a 0x11dc60e8c1b002a))) (q (q (w 0x190c47342b788f6 0x18040ff8552857b 0x217c4c942d58c0e 0x18d429482b686bf) (w 0x1c01d8bf91306 0x2fe439a8c1c856f 0x1c01d850d1306 0x181428482d486ef)) (q (w 0x154c2cb83410dc2 0x19426686230032 0x30741218cbd1836 0xed6009801a85ab) (w 0x168c1af82d51a7d 0x2fe415e82b706ee 0x18d429480111306 0x306a15bc03b000e)))) (q (q (q (w 0x2fe431a89830a52 0xf2c35942d5800e 0x170407e419d833a 0xaf469682d5048a) (w 0x18d4286898317f2 0xec15b80fd800e 0xade1508260848b 0xf3c242859113ad)) (q (w 0x1d643c984750d6a 0xb562c086cc857b 0x1b321afc3611299 0x357a1bbc6b70ab2) (w 0x1a3439643cb89c6 0x22821f1c28d0526 0x1166455889f048a 0x11ee54286930bc1))) (q (q (w 0x25b2242c37f12a1 0x2f40d845098c96 0x1dc08f81668363 0x13ec2e586028ac3) (w 0x12cc2588a848c0f 0x13cc0f08a388967 0xb3416986208c47 0xb4e609853c859b)) (q (w 0xfda335c09f16ed 0x309435046c38ede 0x1cd62a58b7a8e4b 0x1d2a3abc2451255) (w 0x15fc37e88e719ee 0x5040358443004e 0x5940b585210276 0x2344491899d07de))))) (q (q (q (q (w 0x5642a886350a1a 0x244449580070a52 0x15d4086413b8eae 0x24dc2f28051095e) (w 0x248c2968ca50bce 0x1d5c488850d11a2 0x10fc6414051823e 0x3554306816912fe)) (q (w 0x11d2086c0070a1a 0x169408687ef16aa 0x47c08880510b56 0x143446889230276) (w 0x77449587571222 0x1d0a028c7571222 0x1c2eb86bf1956 0x175a086c0511256))) (q (q (w 0x8a431a885d1bb6 0x4ec1278bca8277 0x1d5c488885d0b5e 0x144401892b000e) (w 0x24ac00386bf021a 0x4361fc844c80a3 0x1ed209dc3a714d1 0xe020a0c0970116)) (q (w 0x93e2d1853f0806 0x1484287851104dd 0x152c624443f8a4e 0x52c5564443829e) (w 0x90c38d444d8a92 0x15d610a88848aa3 0x18360b28c9502d5 0x11d435fcaed107d)))) (q (q (q (w 0x1c6e6a885ab0b4a 0x25e23a1c5a31815 0x1b343688dd10b66 0x164e27985928e97) (w 0xd662f083590d45 0x37142a584430ad1 0x75c3f5880d0ad3 0x1d5e0e8888503ba)) (q (w 0x12322b4c5691109 0x81c4d8448d860a 0x19dc11a861c8edf 0x1d8e08587628f17) (w 0x26023c9c4a10c21 0x332c61c47b58b66 0x108c0528a54907f 0x30ba454c53f109b))) (q (q (w 0x16041f548b788ee 0x13b40268c3e87d7 0x1ca43bd818f0396 0x2d3c4e784750f0a) (w 0x4fc2d68849127e 0x220435a86130736 0x161c2c28577111e 0x16b435a86db112a)) (q (w 0x7742d685e5112a 0x19245a6404d912e 0x1ca612288868397 0x136449804d1116) (w 0x7261cc81c90db1 0x72443f83430675 0x90c65e8be50ce2 0x70c0b44901912e))))))) (q (q (q (q (q (q (w 0x24e65608a85038e 0xbb44944951912a 0x16ec0e18bd892db 0x1ad45608d67150a) (w 0x26a44318881111e 0x22542568893110e 0x240433882470d1e 0x20c4a8468f912e)) (q (w 0x19c43478509110a 0x218c44b804d1112 0x20c49c468f9202 0x2224657888510c6) (w 0x1b341a787469273 0x44428e851b0d66 0x1e043c28167041e 0x220444785bb0382))) (q (q (w 0x19e437586b50c26 0x221c49c8893038a 0x24044318083112e 0x22243478caf110a) (w 0x14741674111809a 0x223c0df81d302ce 0x20c0e28111126a 0x218c49c87af042a)) (q (w 0x221c3478caf110a 0x224c44b804d1112 0x13644a81591202 0x151c2748a6f1819) (w 0x109c2e58c148223 0x168c547833c838b 0x225c43f83450a82 0x1343f5854902a2)))) (q (q (q (w 0x7fc0f242cf9116 0xf544e486f3101a 0x221c4d482cf075e 0x1fac44988970a92) (w 0x222c44a824d009a 0x794394888883cb 0xaa0f2c8931116 0x26a402687eb17ee)) (q (w 0x1782167c893049a 0x221463584ed1ae2 0x7960f28887059e 0x218c121898b0a69) (w 0xac02687eb03ca 0x376c1158ad6859f 0x1343f582cf0c6a 0x2fb40f28863105e))) (q (q (w 0x1343f581e510c6 0x19341148dda809b 0x2ac01b8ce083cb 0x231418882b508a2) (w 0x2f8411481e504e6 0x90c60e864d00ca 0xde026882f1346 0x193c055c22904e9)) (q (w 0x1bf20f2c26900d6 0x1f246d5806d80da 0x79417383110782 0x4dc0ed82690046) (w 0x1fac1218881111e 0xd0c43f824d1316 0x3e607c829d006e 0xf0403582e70155))))) (q (q (q (q (w 0x193c444813f02d2 0x2ae43f81db071e 0xd0405584210c61 0xd0c121804d01f2) (w 0x93401b898b0fd6 0xad43e640ab8c9e 0x204c11380a104ea 0x193c12180ab08b6)) (q (w 0x22244bf88868157 0x4dc60e87870806 0x2ac2af82430682 0xd02055c04d105e) (w 0x13546d540f997c6 0x76c0b48b030782 0xd0434f81370cce 0x8ac04c827505ce))) (q (q (w 0x1934440888f01f2 0x1fac61d87c9110e 0xd0c43f824d1316 0x90c65e8671006e) (w 0x5aa07cc0ab110a 0xef410184b90ec6 0x9d40ed855500d6 0xc4405e88130a82)) (q (w 0xccc371822917fe 0x203407c838f02b6 0x1a14345864d07aa 0x1fac61d87c9110e) (w 0x21fc449824d1316 0x32f433880370686 0x2ac4428243009a 0x264c4494037912a)))) (q (q (q (w 0x3e401b802a81f3 0x1bbc6d840378156 0x224c4d4802a8157 0xcd43ab40f9806e) (w 0x10ec26c8a9d0bd2 0x1f2404d810d08c6 0xff428487eb107a 0x444445804d083e)) (q (w 0x2214210800d0c96 0x444445858117ee 0x221421088950c96 0x21fa088c887001a) (w 0x221c088821514e6 0xdc431804d01f2 0x160450141e59126 0x22540f2888b04d3))) (q (q (w 0x3e444381110fd6 0xb3e3d1804c83cb 0xcce07c81e502a2 0x19c437685a3138d) (w 0x44432484ed187a 0xccc43f80f9009a 0xcce449803710c6 0xccc4458b431559)) (q (w 0x44432481e502a2 0x218c44980f9009a 0x33fc4454111806e 0x1bd20f2c5a30b9a) (w 0x151c2ba43338bb2 0x1ba4199888b1686 0x4445f1804d0a82 0xdc43189a901f2)))))) (q (q (q (q (q (w 0x2252199c89310fe 0x13443f833303ca 0x2f8c167433381f2 0x1d0a167c0f90222) (w 0xd3e2e6888b0b02 0x1bbc2aa84210a89 0x1fac1a785410dd2 0x1341998895059e)) (q (w 0x221c07c811117c6 0x2bf43da8cfe81f3 0x4460f18b0116a6 0xe3c1d384c310fd) (w 0xb3e026803701f2 0x17340ed8ced0fd5 0x21fc44382451112 0x13407c8893074e))) (q (q (w 0x218a167c2cf1116 0xe3c1d3887f13c6 0xb3c026803701f2 0x5a409e840c806f) (w 0x11d43c284d502d6 0x152c454404d9606 0xbc408840f982a2 0x3e43f58b9517a6)) (q (w 0x16cc3e484ed110a 0x33fc64485930bd2 0x20bc0f185811602 0x20340158881111e) (w 0x224c01b8beb07aa 0x2dc58386688223 0x151c10185030136 0x36ac03680b4859f)))) (q (q (q (w 0xb3c3e4812915a2 0x223c3f581db1606 0xac1ea880d1102 0x1b6010889317d6) (w 0x1b40a881ff0cd5 0x151c66c8b811026 0x44444583d5101a 0xdc5f5802b03ca)) (q (w 0x367c112406d9126 0x34421c82c8816b 0x22044478d9f016a 0x112205ac8930dd6) (w 0x27dc05a84dd080e 0x5ac0b4811f027a 0x8e2068c1db1102 0x13742038621188e))) (q (q (w 0x2d429041298cea 0x1d0409489c11b3e 0x1e403884d50e06 0x8540ed8b0301a2) (w 0x22143758ced0fd6 0x794088888b00da 0xac4468881111e 0x1b6449803717d6)) (q (w 0x2c041e58c170099 0x1b60368894809b 0x1b444b8acf0391 0x4c45b8406d806e) (w 0x3460ca85e8816b 0x33da088c58706f2 0x1882094c44909aa 0xf040cac2c50596))))) (q (q (q (q (w 0x4fc29941c9859a 0x85601180e683cb 0x1b22036c06d110d 0x8962c285e10922) (w 0x224c29486370055 0x4fc42482148473 0x8562d781dd127e 0x8e601b82391119)) (q (w 0x2254164c5810b25 0x1f3a199c887059f 0xb1401686d1199a 0x2e5c3a58b9f0cee) (w 0x2ca45f58361142e 0x22344408343062a 0x1f2444985d9006e 0x168c44385810666))) (q (q (w 0x225c1d385a90b66 0xb6036887f0b6a 0xdb40ee8afd0f09 0xd3e440888f0fd6) (w 0xd3c1b6c1510f45 0x16a42da8897005a 0x8e444488870b66 0x15a2016c06d10fe)) (q (w 0x1fac406834509da 0x17942f081dd03ae 0x222444385810666 0xb4036887f0472) (w 0x1360ee804c805b 0x1792016c02d1129 0x804406858303a2 0x1b443f8887005a)))) (q (q (q (w 0x18dc34988608667 0x17a435486ad0d92 0x2234440888f12c6 0x81c0e88893006e) (w 0x8044068583112a 0x8e4443802d0f92 0x27842d4806d10fe 0x804406858303a2)) (q (w 0x21fc443802d0f92 0xb3c3e4833300da 0x284642402d910e 0x3742ae813a8473) (w 0x170c3ca40dd8dde 0xb3e53988968277 0x16ec0e185c317b1 0x260415b869e8667))) (q (q (w 0x170c1cd839d079e 0x2b3c6148d670b76 0x2234440888f0d6a 0x224c01b8beb112a) (w 0xb444585a31a46 0xb3a15bc06d10fe 0x225444682b71aba 0x2fac015806d10fe)) (q (w 0xb44458893006e 0xb60e487008057 0x112a01bc66718d9 0x12045bf406d80f2) (w 0x1a8c15187508393 0x192c5be42a38d3a 0xb3e2678a7e856f 0x133c16784890d41))))))))) (q (q (q (q (q (q (q (q (w 0x179c1508294869f 0x2cd45758b1b194a 0x78c1e08a31083a 0x124c4fc42958732) (w 0x17242e78b6686f3 0x10362b98a5287ab 0xf0a20ec58311ed 0x12f438c443b83ea)) (q (w 0xd02228c9350db2 0x1934345896702a6 0x12264a1801a88b7 0x17a2248c14f1285) (w 0x14447b44c38b02 0x2cba274c905099f 0x17442a0451b86d6 0xdfc2c38a3a8ad3))) (q (q (w 0x8545624575890a 0x179c65284af0096 0x5a42d78bcf127e 0x371a10ac1dd0046) (w 0x16045ba8afd0b66 0x274a257c1dd0242 0x29f2310c1dd0b6a 0x1754019801b07d2)) (q (w 0x110e0a8854b0886 0x28ca2eac383000d 0x54c00d4631863a 0xdfc130466b82aa) (w 0x201468388f88d1f 0x1fd401d87f68e33 0x1ca609089f08077 0x1d06483824511f1)))) (q (q (q (w 0x205a3a1c6631459 0x20d23a3c819048a 0xce23a5cb67048a 0x1a8202bc05900ae) (w 0x151c0a98a6f13de 0x23f412288ee8ea3 0x275c2da847a8eaf 0x15b40d6447b8b02)) (q (w 0xaa419841ad8712 0x26022b6c37d04c2 0x205a3b1c39b073a 0x23b23c3c5810b0e) (w 0x1ed647d87af800e 0x14823e4c6a10a89 0x47469347cd92ea 0x204e1b18940901b))) (q (q (w 0x20be665879116c9 0x31e23d0c7a1142d 0x1aac5cc48358242 0x218e280860a90c3) (w 0x2a4a06ec20501b9 0x19ac24443a5874a 0x21fe1038a408913 0x2edc0a480970035)) (q (w 0x4a440c187031a 0x2602009c5990b2e 0xddc08847e58fca 0x22162d28c8c8223) (w 0x28f2443ca4b1ab1 0x1e862c083730f42 0x8fc14d82db0c59 0x15040a7801a847f))))) (q (q (q (q (w 0xb6c0a5854085b7 0x222654c8aaa85b7 0xfb600984b907d9 0x1192445cb4516f9) (w 0x21ea212c4251532 0x2236432879d8f3a 0x165c1dac0190769 0xed2447c5990972)) (q (w 0x80c431401d803a 0x2a24603801c876b 0x2fca431c203076a 0x238c43148938a02) (w 0x19e41e74895980e 0x22a627e801c912f 0x72462c2e701ed 0xed43028b610b92))) (q (q (w 0xdf40cc86ca9203 0x1a9424780ea8333 0x7fc2cf448f8d3e 0x120423b86010c12) (w 0x180628789808b3f 0xed2304c1db10c9 0xad467046cb8b32 0x250e2d788709273)) (q (w 0x10fa4a8cb87087d 0x16044364963997e 0x4fc10a496790f6 0x12bc3f442159092) (w 0x21b443a802b0f46 0x5540a987a692eb 0x21d4257497592ea 0x152c098818692f3)))) (q (q (q (w 0x1fa44b281fd02a2 0x25d40158979075e 0xdb43f4497590da 0x25d443589671406) (w 0x15d4015496790f6 0x202c43d836d0fd2 0x31bc3d1496792ce 0x21bc01588350fd2)) (q (w 0x21f4436896710f6 0x1e408e816692cf 0x21bc122886c92eb 0x21c443e88790b9a) (w 0x1bbc1d386e912ce 0x259e4b3887110fa 0x6e425980671301 0x178411282ab073a))) (q (q (w 0x275c49a86cd0bca 0x16d458d85810d6a 0x259c61488728373 0x20ac33587c892f3) (w 0x4840f9816a92ff 0x1ac04d87e90f8e 0x2df443884630a96 0xac4bf8db307fa)) (q (w 0x134426384770902 0xe0c2108caf0a0e 0x21b44b386d30c6a 0x2f2460c446390f2) (w 0x259c369809b0f8e 0x2df42a587e9127a 0x1344263897f10e2 0x18ac23b84811b66)))))) (q (q (q (q (q (w 0x10844b386d3109e 0x19ec59a86a2909f 0x261e2da896692ff 0x28dc077805b1bd1) (w 0x21ba077c2cf017a 0xa52167c86d000e 0x4846e342958b6a 0x8562d782149317)) (q (w 0x6345db814b175d 0x28545c2418d830e 0x263e0f18864931b 0x322a4c8c3731479) (w 0x17924c9c4810ba2 0x2cc4351499d8aee 0x75c40b49a98cf6 0x270e1548aa29363))) (q (q (w 0x27160f3811918b1 0xf0c5cc829f0ed9 0x314a14fc36f135a 0x13b401b476d8a02) (w 0x112a15ec981057a 0x14c24d6c37909ca 0xb34275819d01fe 0x359c21e84410dfa)) (q (w 0x19ec29589a90c32 0x12fc35a86490506 0x20c002807b00e6 0x1d3c109863089d7) (w 0x19cc636849b0016 0x1bf46b384e50b1e 0x275c4788619057a 0x192427583cf04c2)))) (q (q (q (w 0x1ec03984bf0d6a 0x2d2a005c083000a 0x1d343a4870301fe 0xd44297843d006e) (w 0x144c2db852d19be 0x1cc35a800b08e6 0x2e041800500f6 0x286a07fc58d0349)) (q (w 0x9c01285230d62 0xd1c1c98182834b 0x11ce2a48992857b 0x96a24dc0a31409) (w 0x3272275c6450606 0x99c1c987b9025e 0xaa2dbc20b1516 0x1d1c475863190be))) (q (q (w 0x1d8a4e3c4e9040a 0xcc23b1c5c30b76 0x1d323edc1270fb6 0x1d0447f834d073a) (w 0x1b524e4c8470d9e 0x1ad43ed89c906d6 0x51c36787050e82 0x1d1c42388ff0fee)) (q (w 0x400184e910be 0x70449a400391d6 0x884322825a828f 0x1e641ed886f05ce) (w 0x1d1c4e386ef074e 0x1f6c1b084e910be 0x1b564758127034a 0x1d040a3c1bf028d))))) (q (q (q (q (w 0x13a40d28a350daa 0xe00188eb024e 0x262c27a8579166d 0x5ba0afc15f00fa) (w 0x57c12c804f0272 0x57e45c88ff0bb2 0x13c49d8573087d 0x57c21b8a5d0aa6)) (q (w 0x1a7c351866509b2 0x56447f86e70ce2 0xe9c37788eb0242 0x57e1fc84aa809f) (w 0x13743ea88db017e 0x1a8c33184d909c2 0x19c4514416f8d3e 0x12b45b3888f02de))) (q (q (w 0x36c44e382e7009e 0x1e6443786450dde 0x13a4475885f0e8e 0x2c1412388fc809f) (w 0xb0c35788830682 0xf6c1b084bb0656 0x211c47f8645009e 0xc09b89c71172)) (q (w 0x21bc1d386ef0242 0x23ac42f87470f32 0x4f4573404f89d2 0x223c36689d7095a) (w 0x24d20b7c6b50ae6 0x5bc30285a3037e 0x22e421b8b510aa6 0x4840ac885f0e8e)))) (q (q (q (w 0x27dc6cf416f91d6 0x148428787ce848f 0x48412389d70a4e 0x1f544478ada848f) (w 0x11fc54283030b46 0x5bc12384ad0cf2 0x23fc043886f0c8a 0x1d1c4e388b9108e)) (q (w 0x56400184e910be 0x21e027874111d6 0x5be2748679038d 0x23ac45c88ff048d) (w 0x1d040b7800309d2 0x51c4214003809e 0x13a4475812116a2 0x30740328c1a809f))) (q (q (w 0x23f20b7c64d03ee 0x21bc1a1816f0436 0x13a40908437009e 0x2c2027c6d311d6) (w 0x199c1be821f14f6 0x27dc0ec80870e26 0x1b544378b511086 0x13c3a086ef0f32)) (q (w 0x22e442f81210e8e 0x13e47584e90dd6 0x13c3a386cf0fed 0x23ac423802b10be) (w 0x2a6c308408789d2 0x198c35184490462 0x13c412c83ef043a 0x20454f84eb15b2))))))) (q (q (q (q (q (q (w 0x93432184370606 0x96454684488103 0x7de09883de8163 0x7dc1c989890f71) (w 0xfbc3d4421b98ce 0x1ac03989c10436 0x19cc34988fd0162 0x87445c88ff0ce2)) (q (w 0x27043d440b18442 0x96210dc0730882 0x1a8c1c7821b1a1a 0x23fc11080b11582) (w 0x11fc1a286eb1172 0x19cc22e40b18c86 0x1ec10d89a90d46 0x34e412a825b0092))) (q (q (w 0x1e0c44340498d6a 0x11fc02480b11a56 0x2043ea86b51496 0x23fc45c86eb0c86) (w 0x34ac67188868093 0x4ec1af40b18d6a 0x2a14560838f07ae 0xb9c59880b10d2a)) (q (w 0x190c09dc8b911fe 0xd1435a8a4b0dd6 0x13c3a387f70092 0x1d0447589c710be) (w 0x12601584e9010e 0x1ad452583430275 0xf5c0d482bc810f 0x126c18a80a30bf6)))) (q (q (q (w 0xe3c26c84f10faa 0x21c3398c290d46 0x1e643a0816f11fa 0x217c02787470fee) (w 0x12443783430056 0x23ac21b86430dd6 0x1fda024c9c709d2 0x9e41c9806b1a0e)) (q (w 0x8f409b86510472 0x13e475830908da 0xcc2043c95f0b6d 0xc683413b843e) (w 0xcc4237821f00de 0x23ac09088b90656 0x1624363858a8353 0x1aa41bc421b8af2))) (q (q (w 0x148429385110dee 0x94c4ae86fc8473 0x1f411c821b1b36 0xc683856100de) (w 0x19140d4836b06fa 0x13a445c88ff0bb2 0x6a647581210092 0x59447e8d351ab9)) (q (w 0x1d042b6800306aa 0x21bc1a18799009e 0x12446d81210352 0x13a4475885f0e8e) (w 0x1fdc1a280868007 0x176442f87470006 0x12446d84e911d6 0x12608d81bc8007))))) (q (q (q (q (w 0x2d7a001c0030055 0x1bbc61b404f823a 0x356a043c5cf074e 0x1a7c6a6834d1662) (w 0x2a14560826119c6 0x23ea08dc6b51ace 0x22a20d4c9030006 0xdcc53241bd89ee)) (q (w 0x2a243b5860a8437 0x8e65d08547070e 0x22ca123cb5111c9 0xa2c3de42bd893e) (w 0x1744372401f803e 0x80c37988948517 0x341402487cb101e 0x219444f81510fda))) (q (q (w 0xada024c6d3026e 0x19ac3f689cf09b2 0x12602488a302a2 0x180c15bc4d90395) (w 0xc26041816903a2 0x266c1858229156d 0x14043268b0b0ae2 0x1fc42f87cb101e)) (q (w 0x180c0b388ad00d6 0xc240b2886503a2 0x227c09088ab1066 0x150409b853d0806) (w 0x5940e88d3c8613 0x4dc44f81210612 0x141c65743098a82 0x22ac321889d0617)))) (q (q (q (w 0x22b442a8a8486bf 0xe1e2d185cd115e 0x87c33d867916d1 0x6fc4ab86dd0db6) (w 0x484421816b027a 0x2c6c30980830056 0x151c024897087bf 0x9ba024c8af0842)) (q (w 0x4f409c81bf133e 0xac090884302d6 0x229c22381cb09ba 0x2272220c0831156) (w 0x21941af804907be 0x22bc585848b070e 0x168c2e685c70b96 0x12644f88a71132))) (q (q (w 0xac42181370a89 0xd7e432889f0092 0x210c0b581c10881 0xd7c201802b0242) (w 0x227c32188650106 0x1ac685435f9156 0xa4c115823f05c6 0x2f941aa845b0512)) (q (w 0xd7c121864d0056 0x8fe44f86d31066 0x35e2149c8c310c9 0x8fc171c89d0842) (w 0x124171423f8092 0x20c683802a85c7 0xa4c09b82e3113e 0x223c40742938c26)))))) (q (q (q (q (q (w 0x1240158bf50612 0x14e4213813705c6 0x309c45742938526 0x2c2a184c293047e) (w 0x9340ac834b0082 0x17fc2fe8a368083 0x36bc1f7893913de 0x217c5a88bf1101e)) (q (w 0x22ac020828b115a 0x10644f802b0242 0x36bc05e82b70cd1 0x217c5a8880f03a2) (w 0x274402080af115a 0xc2419f85670c52 0x10dc11f88af1066 0x484455829305c6))) (q (q (w 0x564015834b113e 0x22bc6c48aaf049a 0xcfa020c293047e 0xd2c14983090c4e) (w 0x102057c24d02b2 0x8fc45780af1b82 0x144426e8c9a8083 0x148c22384450af2)) (q (w 0x2c4c30840af8a4e 0x238c05783ef1426 0x22b442f86eb101e 0xd046d086e10452) (w 0x229c44c8cbd0ce2 0xac09088ab0c86 0x1246e085450806 0x219451f864d113e)))) (q (q (q (w 0x22bc17182930082 0x1e6c2e24041847e 0x13dc2cf40498eb6 0xa2e3a38822847f) (w 0x144149c5811739 0x22fc64e42b78b5e 0x83c175870285c7 0x143436683230d66)) (q (w 0x14435a85c119be 0x324a175c115024e 0x162465c852d080a 0x1434093811505d6) (w 0x234a175c5c100a2 0x17045428b1b06a2 0x252c2c485791496 0x24b402886b505d6))) (q (q (w 0x2164466891f0d9e 0x121c15b890f02b2 0xade01580510a1a 0xbae09f884310f1) (w 0x5bc2a886850791 0x18e448c8cbd183a 0xbac1a180c30c6a 0x10dc29482b71002)) (q (w 0x27ca061ca270056 0x3045fd416f83ae 0x6cc45980ad0a02 0x27bc0c58c0901aa) (w 0xa2442c820b0a92 0x5441a28d73051a 0x32a463488228367 0x6cc48785b5193a))))) (q (q (q (q (w 0xade0a887a3125a 0x28da175c5b518d1 0xaf614480d5057a 0x151426284d3146d) (w 0x2f40da82bd084e 0x5440bd80ad0322 0x32a40c1417b919e 0xbac411838902f6)) (q (w 0x6cc48787a3125a 0xa244ef824b056e 0x5441a288cf1ae6 0x5ec5fe8af682f7) (w 0x16d41a28d73051a 0x24b421b81b3121e 0x24620bdc1510f46 0xe3c0bd89a31766))) (q (q (w 0x243c2da8345067a 0x1e8c49684370366 0x274c411417b82a2 0x16d40bd81d103fa) (w 0x1e8c49681b3121e 0x178a0bdc151086e 0x6ce2c184ef0b6a 0x7440d9836d1259)) (q (w 0x7f441182070fba 0x24b215bc20b121e 0x22c3c687dd0366 0x75c09a818300b2) (w 0x5600a8345032e 0x2c5a09ac3450a69 0x6ce14687dd15ee 0x17c02c8d7317fa)))) (q (q (q (w 0x208c1a285b5026a 0x12942a4890f002a 0x560a8817b056e 0x5402cc7a31259) (w 0xa340d6401582a2 0x32a40c180311ae6 0x4d6006800f068a 0x75c49584ed0985)) (q (w 0x152448781351046 0x540a883450066 0x1645d4892a802b 0x82c48781fd1046) (w 0x30c4818151002a 0x1660eb85e8802b 0x30e186820707ad 0x26f209accbb0bd1))) (q (q (w 0x26141de417b8602 0xa360f68a48835b 0x202c2f285ab0221 0x4464378871111a) (w 0x220a15bc4a10cdd 0x87c11086af0f16 0x1efa15ec3310656 0x157c373430983c2)) (q (w 0x1f40ec816a86ab 0xd7e2d7890280fb 0xe1e3068a2b1a3d 0x19d42088a5f0a59) (w 0x44443d43df8b56 0x219440581ef10ce 0x65c43d858710e2 0x16d458d41118bb2)))))))) (q (q (q (q (q (q (w 0x10160fe82b283df 0x310a208c0531991 0x357443d444186c6 0x111c4b3898e888f) (w 0x116c0b985e488b7 0x2de4429417390da 0x21ec436880b111a 0x264c30381f888b7)) (q (w 0x17342a4883b0412 0x26044948b6288db 0x14f46dd8602890f 0x17342a481ff08e6) (w 0x126e0908b2488e7 0x1524239847705a5 0x217c405849b0fd2 0x1734309886d10d6))) (q (q (w 0x4840f8816485a7 0x2ab409b8ba70fd2 0x173443682d30a8e 0x20ec6a1845a83e3) (w 0x1e3a169c5cd0a8e 0x116e1b9812113f6 0x1fa42a4889308d9 0x217c405865308b6)) (q (w 0xac0f887c705a6 0x2194309886d0b9a 0x5cc438887b12ce 0x21e20f8c44710fa) (w 0x111e43682d3848a 0x21c40f882d310dd 0xef20b9c86d02e6 0x88c39786091502)))) (q (q (q (w 0x484362833113ce 0xac1b987db141a 0x1b4c4b3887b10ca 0x7c643687e910ea) (w 0x225a169c941090d 0xb4c6c386c715f2 0x15b433d86790162 0xb4e0908a850dd6)) (q (w 0x21ea1cbc3971b1d 0x219c43a802b05a6 0x7c443e886d0fd2 0x1792169c86b1306) (w 0x11b6436858103ea 0x7e41da8cd71125 0x54442f89ef1016 0x1524303886d0056))) (q (q (w 0xa4c43883b58412 0xb3c169886d10d6 0x11ce1d788791306 0x326401583730f49) (w 0x3632239c4730f8e 0x24d41c7815912ca 0xb4c239886512ce 0x21ec43c8983059e)) (q (w 0x32bc3388a8485a7 0x1b5a239c87b12ce 0x21c42c089d70d22 0x11cc43782cf048a) (w 0x21e44b3887b0d6a 0x2ac45cd42cf90da 0x44423687a107d6 0x144286824510e2))))) (q (q (q (q (w 0x2194436887910de 0x1e9c1fc87508223 0x6f4445888908be 0x192c41582d70a8e) (w 0x1e4c28543eb8842 0x119467d84c7006a 0x222201ac3fd16fa 0xd43d384251942)) (q (w 0x1084657864b14de 0x11b443d403587d6 0x219401a854b0fd2 0xb3c08883eb10e2) (w 0x5cc43982d30c96 0x2a7419b8b56806b 0xd414a887d0ba2 0x142421083eb10e2))) (q (q (w 0x192c16788650222 0x21d40b9887305a6 0xe2c43d403590ce 0xac427896b0223) (w 0x21b429e854b0fd2 0x10dc30985290b46 0xfac43884210c96 0x1e840154173806a)) (q (w 0x261c432887b10da 0x19ec05842d3806a 0x1a72058c2f50236 0x319439442f589ba) (w 0x1d0c05743378242 0x7c443e80b1066e 0x219c43a89830dd6 0x21b43f4812110d6)))) (q (q (q (w 0x21c401a85a319da 0x21ec315840305a6 0x1fa2057c02b02e6 0x168c5608ced1b2a) (w 0xb4c438886d006a 0x21ec01580af0ce2 0x21f467681f0815f 0x21c401a85a3015e)) (q (w 0x1cac30140af85a6 0x152410482db14da 0x2c601a85a303e2 0x632169cd491869) (w 0x1524104842b177e 0xf02058c1f10162 0x78c62683cb1ac6 0x21d40c6c5a90b66))) (q (q (w 0x219401a886d10ce 0xcea0f8c8710056 0x7c41c786ed0c4a 0x21ac01a85a30162) (w 0x259c43e80af02e6 0x21b442f887a8163 0xd2c1da887a83e3 0x259c0f8880b0162)) (q (w 0x2acc63f40b18056 0x78c0c683cb071e 0x219c43a85a90b66 0x219401580350b46) (w 0x63643884ed10da 0x13b40c685810e11 0x259c43280b110e2 0x21ac057863510fa)))))) (q (q (q (q (w 0x21c2058c86d02e6 0x1fa433882d319da 0x2c43e3849b1876 0x21f44b388650056) (w 0x2bc31a80350b46 0x2be436817310d6 0xdac69c87db0445 0x221c3c083cf0e6e)) (q (w 0x292c2dd85c31b72 0x21d443d86eb0d6a 0xac436886b10ce 0x2be0578173006a) (w 0x19cc4d48c4700b9 0xfc427184448163 0x6362e1803482e7 0x199c0c68db90f29))) (q (q (w 0x21d4339811b1852 0x2bc439886d10ce 0x170c23a411b8d6a 0xe743a7818d8b76) (w 0x19cc6b38c29069a 0x1b34155886710ea 0xd408d89d70d6a 0x17208dc0af10e6)) (q (w 0x21ea0f8cb31058a 0x2bc1c1411b8236 0xaa08dc8790236 0x259c30481650242) (w 0x4dc43687e90236 0x2e9c01a85a30a82 0xaa169c0350b46 0x152c43887e90222)))) (q (q (w 0x219443682d30a8e 0x1e82088c11b12ce 0x21b4015887b0ca6 0x46c4b38865015e) (w 0xdcc01542d38222 0x259c43286cd05b7 0xaa1a5c11b10f6 0x1a9c1a5851d1baa)) (q (w 0x18f430d8c9f0d5e 0x259c43280af10e6 0x46c43d811110d6 0xd425b84bd10da) (w 0x15f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1013427576855535702),(2,548888),(3,66527433515093),(4,77077544378092645520654468),(5,2576175541246799644063888457408521),(8,163),(9,1013431426018943109),(10,869278848775790665),(11,968375086095581316),(12,119860593524871),(13,9798992004),(14,14631420108),(15,65289927223913072338960408),(17,17593863946245),(21,52),(22,7890119810544699950081014011101216),(25,7969822190145161576581),(26,120957554114600),(27,562993938785738793),(29,8301998714000675643416),(30,13423386765),(31,8080543201828881580189),(32,8523409190180356620313),(33,59243748473242993550229637),(36,2555846082366163931531987982581826),(38,3911146639524423548953),(39,238718270792998917),(40,8322211925),(43,104465953792135),(44,53332488618013),(46,554003234286264358),(49,562985691710398505),(51,563001636575420442),(54,3837283095438514397189),(62,22541666254865),(64,66525352763409),(67,9408852906269178601632),(74,7416248718502241697832),(85,140202833830081),(87,8117535758719184920616),(88,572014334193565743),(90,65287897924442826694860933),(97,58337681405931764069900433),(98,1013422626637553797),(100,14647097636781151133702),(101,66800826099900788803485832),(102,14499438108649850052614),(103,468425493705203782),(104,2535541388632694783153534759567392),(107,210474592314386612064247398404),(108,123314270960358154520010800),(110,9408852893623251124381),(111,106115691282594),(112,69825968529475),(113,468430991934496847),(114,3837305613436785328133),(115,262474421489161483201370275844),(116,84122774044756),(117,33551491928950896100589612),(118,7896134315035445108887),(119,569512871704852527901645709457),(124,67103315993876210384052369),(125,860256252667011113),(126,1144024264635768917),(127,37782068079683264107937804),(129,7969822190145161552008),(131,391835709247488007),(132,118207835963539),(134,8560212598639050236040),(136,990910129011753000),(137,85772108210197),(139,1002753497152480338513062150150),(141,990910126796824616),(145,563000534513197081),(148,1182081069105578630132393856218351250092269586),(150,88253540411941717050294276),(153,572025876515373109),(154,7896107236805650858016),(157,270245117720600596),(160,689131017068421244),(163,69827377242135),(171,77077323035185857238147225),(173,17114325164),(174,77077212210552893074104390),(175,8707854109071898124428),(183,69825498677277),(185,3837359663229853835334),(189,69823350775840),(191,563003284097769513),(198,15053115179580162408514),(200,986374640124461203),(201,8486403079601895841820),(202,468430990793383983),(204,563017027187785773),(205,20771337609746077662833545067477958688),(206,302088200514816231442559287346),(207,2109623158496576760461501847879684),(208,140202833797273),(210,3136185197056112009221),(212,117660696969302),(213,1144041864204501158),(214,828744799170822176),(215,66498004403236016451911820),(216,66497856833787026402918545),(217,477897147109520365625875038224),(220,4686036002956273950786),(222,123709689569481),(226,1040455223410811033),(227,69827377872919),(228,1153061707776245979),(229,4464472393944773500953),(242,51682885550105),(247,8523620411),(248,4685968447862754123823),(251,59243416400322270162124933),(252,981897982156013608),(263,27112816739),(264,26643054691),(265,27381252195),(266,4612163453320042184729),(267,8744747588420203946132),(268,572025876515299353),(269,562985691106189329),(273,1315075283132653572),(274,563017030140936269),(279,94569275629700),(281,563017027993190445),(284,77379554458553868021375096),(285,30830043577577798159613956),(287,77379554490087314904653977),(290,123703179010133),(291,7379238083981241163796),(293,1035923583082487942),(295,534855082268683801521621295166),(296,8560172045898083270789),(302,2150187986168168849249794175631432),(304,69827377856572),(305,126455716831369),(306,3800466180030908145689),(307,8301940157860208124039),(308,563003285440110617),(309,4685968447862754492454),(310,6789077428895189098590),(311,262470492295739760873408970758),(319,53332153016385),(323,307041168638452088749129302044),(325,123709420699676),(326,53332488200209),(327,57180980633648),(328,88253798679875045894193156),(329,563003286044188745),(330,572015433302425665),(332,15089914069593136472110),(333,102266259734690),(335,562985691106353184),(337,2231327531125035324546893402669072),(342,495453140125351953),(345,7969961819876021706900),(347,15906513068),(348,307040565356287043782079545372),(350,2150192940647523519575136015646726),(351,477901076192234601914083410056),(356,68725986992145),(358,468430990793498671),(359,8523301091693061455912),(361,990910126796578856),(362,563017030140862524),(363,1040455223679312073),(365,8389140541),(369,65289115423062490273054840),(370,16040190086),(373,69825498619933),(375,9371648620262064889941),(378,495455339618623561),(379,725165861937856576),(381,20605184107795874617124120365495451668),(383,35738154770449),(388,684626314707345432),(389,1144041313375207625),(395,436889300727308295),(399,563000534983155748),(407,3394583748519789887508),(409,2576128491667215149109412842774553),(411,4612176957519572533273),(421,8117535758719252135976),(423,8486484176836352336015),(424,69827377741871),(425,2662693),(426,1153061708312707234),(427,238715522013962260),(428,77076031231608313252282416),(430,118210788769887),(431,117655798030431),(434,144128933447737351),(438,140202162528409),(442,7969961797884849471620),(443,68725852823612),(444,68727664648261),(448,572014334193483838),(451,123615875086331373792002073),(453,4612122914324849532953),(454,12685009052),(457,84122774044758),(459,69825297129519),(464,571992890830880815),(465,88859885128367218314510359),(466,127006546526383),(468,69825297276990),(469,2150145887743429896153079233118233),(472,1013429776952729720),(473,53332488675393),(476,797212457570738214),(479,292768064666337297),(482,563003284902903825),(484,963883583378350217),(485,436895898267099168),(487,37782953658532082238308398),(488,7969961814928219381896),(489,5704802357),(490,9408852910117939150934),(495,468430992605634639),(496,69825498521625),(497,9408875427565783179426),(498,6308945987),(500,1040449724912705683),(501,8523409190180961452072),(502,68010231742054406217244806),(506,1459208065542299652),(507,97926828689894800309157892),(509,7969916788280344584325),(511,876630),(512,112163609419908),(514,7969961819875820380308),(518,121504558489625),(520,32039153918680209994088487),(523,12027664488512367419398),(524,12027736546106405347334),(525,12027736550504854511622),(526,68176231243805),(527,1148545463832142025),(532,8191327264457945718919),(534,1035945575865450695),(535,963883583378350214),(536,262468980437430407245248929817),(537,1035945575462789254),(538,574473699433001609407595872390),(541,436884902009765913),(543,32039928803546089866297350),(544,35738087759892),(545,968384433152589977),(547,123706333126696),(550,1148541614467260563),(551,468396903785242641),(552,21104030036375405381759748364321636396),(555,58337681405931764137042065),(556,123709420994624),(557,8559852246888259952665),(558,32040297616812779986280454),(561,7933005281334355894312),(563,1472713363241877508),(567,210471569778508172905779724294),(570,15053020595190753755202),(572,69827377741903),(573,69827377766485),(574,35738288857105),(575,572025879132758064),(577,468430992672546863),(578,562979093835128857),(579,20771337580030681127386425495774412844),(580,1040450275607986308),(582,68723839049745),(583,2190757759855823119718147621781548),(584,1040450275608043655),(586,32039854985043498058162180),(587,9408708775685859311769),(590,7121222419309793493125),(593,8117414155484079988869),(594,7969961819876021706887),(595,77077322904561673210929302),(596,8302025743298712903840),(599,4612163453319907811353),(601,69827377635407),(602,436900846203305999),(604,1013431426018943123),(605,869298643609600157),(607,69824827482185),(608,10810269458237556883522),(609,563003285440167968),(613,8301940153461960220805),(615,1015895),(618,14647043593583743614985),(628,1753212),(642,67103352950386161726840915),(643,1144045711421718729),(644,127008023060646),(653,68725651234869),(661,69827176153135),(666,118209849376921),(683,139653010940109),(686,77378373727300121684844689),(687,140200551743650),(691,1148519071593283734),(692,1148538315999994006),(693,436895898602676297),(694,572025875709927444),(695,47830702170132),(696,999920078253678749),(698,563003283292266521),(701,1787980734951661572),(713,6510313489),(714,2515281262251981731506388558430236),(718,15034196124),(720,436900845800595473),(723,52231030382612),(732,59380607868976),(735,569517707998534876020811677844),(746,1035920281392832597),(747,126452159684713),(761,20771337609745775615891122542405337132),(762,807168341448901064183173947460),(764,572010485164662857),(768,2150145892881844370974055009206316),(771,68010194893611054184792209),(778,1148541615004549240),(779,563009333223759925),(780,8032148671855894959514784274792489),(784,572010484694491161),(785,6510272529),(792,8389304349),(810,671086927717965897),(813,572024227247915055),(815,88253983147315782721110020),(816,869296994543485073),(820,62871743399174749788635270),(821,14429642884),(823,15906472108),(831,314470321470415540720478142508),(833,8560262142083712229512),(837,127008022798471),(838,131407076245678),(839,572025879400980509),(848,8043748802220925706402),(862,391859900382445593),(863,1010196854899879903752865988640),(864,1013428127148482695),(865,2109578594771852717361470510252036),(866,563017579627978772),(869,9445746394416463192209),(871,9408852893621774688409),(885,68725181620297),(891,2804229396311381688324),(892,1751936540138848260),(893,1769950938648330244),(894,1787965337157812228),(895,35738289143853),(896,1751958533056086060),(897,1823994134176776196),(899,1842008532686258180),(901,47832312815641),(903,3252489),(904,66525352976425),(906,562985691106353193),(907,9924825746548594450498),(908,9371630605860602036232),(909,123315045764145495862165536),(910,563009331411722260),(912,906210193905181372408134221865),(913,797194311400996900),(914,37389040616189916651943964324111057053),(916,414377898519330841),(918,1148548761762758818),(920,3219749),(921,3252517),(922,8523395679382079217814),(924,3350821),(925,83571205906453),(927,3252519),(928,1144038014772559993),(929,127550664253477),(930,1769972931565568044),(931,1013427574372507676),(932,1783483730447679532),(933,8302016735549635264633),(934,1819512527466643500),(935,1842030525603495980),(939,1035951623715627110),(940,14352044320389790793794),(942,2576175536713659911448000247382079),(943,55616122220948195430154303),(944,680100174420918345),(945,38387305910391853193617452),(947,2211045119104011747347490360803356),(950,1013429776952729684),(951,65289410719603500095029393),(952,3252549),(953,8264848494286016135264),(954,3318085),(955,1013398437112283152),(957,3252551),(958,262463238002884740209696759812),(960,14942340130748496445506),(962,14610298737421724516418),(963,85770296369245),(964,4362461201),(965,468430992672415785),(966,1148524018992881814),(967,382843355748802585),(968,14905446628856040955950),(971,3318109),(974,756690503667785768),(975,1008889885857849365),(976,8559852253486671994933),(977,140200685805718),(979,756685010740740136),(981,32038932580268223836233732),(982,900800198816596040),(983,1008872843964579927),(985,864771401797632064),(986,1008923972396187744),(987,1143994578694602878),(988,963850593599782998),(989,1035908187637710950),(993,77077839584549018143350918),(994,9371959419221404950654),(996,67103426737414140121596054),(998,4685968442364458082324),(999,37782953658532082641051652),(1005,46733271146501),(1010,20771337592412197324946041076980236332),(1015,123314344747336099095494722),(1016,1008886589873487968),(1023,88255237579957639766507524),(1027,3837386660635610390535),(1028,14942245541958624911366),(1030,2150158270771006118239077379776518),(1032,4612122903329531928601),(1033,382841706414252057),(1039,9371648620261259255829),(1040,441403896880578610),(1044,47833453633555),(1046,463918595274121235),(1047,122106193731489567057715232),(1048,4058752127208774099017),(1050,4612122915425703338009),(1051,54429382639636),(1052,707149264137011284),(1053,8302034753246343667857),(1054,53332488167441),(1055,21103644578973282912289126157457293337),(1056,54432000286740),(1057,3136275284443231625238),(1058,1324083581899038729),(1060,51682885181459),(1062,4381532849361518494536726897410193),(1063,70126220901794979702439976),(1064,10470203527),(1067,463918595878494230),(1069,8486042753695937536022),(1071,68725181423645),(1072,563009331411722291),(1073,77379554481080116186423441),(1076,85766269542453),(1083,436895897461628957),(1087,62871263752303636082950277),(1088,7969822190145161560209),(1089,2150098844208105591415719610859524),(1090,53332421566486),(1091,20771662155538044358540889757403488302),(1092,8560329700476370624647),(1093,70125999554385140944257157),(1095,123709890871453),(1096,68725584339004),(1099,314474553006017673191443873838),(1101,2150098844208105591415721020260358),(1113,119860593524856),(1115,15034196175),(1117,139654017433777),(1119,84122774044792),(1122,7674566190327542120497),(1123,727940178934488086356751859717),(1124,114910844272744),(1125,292763116058705949),(1127,80273342496888),(1131,69823350874141),(1137,8302030241949530955840),(1145,3837242545447534395399),(1152,633902377437140877203553362065),(1158,130857387499591),(1163,752161617890566214),(1168,534852666298923245296348700805),(1170,68726725025851),(1172,2535563671855448907461402672087084),(1176,463922444504809545),(1177,6788973833459308675159),(1178,69827377741886),(1179,51682885672982),(1180,1044942877569163397),(1182,8560226109437932273797),(1183,53332152991769),(1184,382838957635182617),(1185,1008898681883779112),(1186,4685968447862754230310),(1187,66498963579883003948712076),(1188,51682885394454),(1189,50583374045204),(1190,69827377725500),(1191,1013428127551529110),(1192,262474421784331911326796513286),(1193,3837359656632179826705),(1194,495453140528185395),(1196,7637744768020833730696),(1197,977365238222061640),(1199,977365238222078024),(1200,1049444271125954600),(1201,17614137148688570892724096254611988486),(1202,101709120864280),(1203,106114147401768),(1204,563017029335531597),(1206,20771337599839837449923810689938718761),(1207,5608269612853527642136),(1209,60755311558116503454924933),(1210,328791911534084101),(1211,7933005284632488460420),(1212,8486371561001842098216),(1213,905307647540011128),(1214,756688308402987032),(1215,572014333589585967),(1216,262470492037476332793191841836),(1218,12349259839),(1221,262471096758649569836190138393),(1222,4612100396326376939545),(1224,563000535318700052),(1225,9408875425917187055816),(1226,50583239294995),(1227,725163659089313856),(1228,725165861937872960),(1230,563003286044237856),(1232,382843355748802580),(1234,999920078253432979),(1235,436895896656093206),(1236,572024229865324591),(1237,572025878662783005),(1238,4612235514761699729416),(1239,53198639728292136364343429),(1240,85768417214497),(1241,65288783381671362859958405),(1242,414377898989232148),(1243,35738154770464),(1244,6510272579),(1245,53332622934081),(1246,69823350833184),(1247,4464440855001540362265),(1249,4686017986905208365093),(1250,292763115857354777),(1253,563003286044147789),(1254,69825498636355),(1256,13825794191),(1257,436900846605959197),(1259,69827377856604),(1260,54431530385428),(1261,436895898602479645),(1262,66527366406229),(1263,118209849376915),(1264,53332488560672),(1266,562985691106377760),(1267,68727664549933),(1268,119989724978908981572468742),(1269,127558852419759),(1271,1013430327178879126),(1272,414377898519330836),(1273,69825498677280),(1274,66526292647977),(1275,1787965337627713540),(1278,436889300727308296),(1279,436889300727308313),(1280,2150175607069564678944540112306220),(1283,67623992074260),(1284,4612100396326712680473),(1285,50779496524210752050233369),(1286,58034638010511503456010265),(1288,563009333223923732),(1290,68725651431484),(1291,563000536661000252),(1293,382835108740366361),(1294,109960827248721),(1296,864776896871931929),(1297,69825297104947),(1298,69825498521629),(1299,66526292648009),(1301,391835709717291015),(1303,328785314732777492),(1304,69823350931488),(1306,238708374114467845),(1307,62870636653085369849487502),(1310,563000534983155732),(1312,62870046267194771252543621),(1313,382841706011574301),(1315,122602056810525),(1316,53332488224785),(1317,68727664451629),(1318,7674552683927042113669),(1324,562997787881807901),(1326,328789163828887577),(1328,455612109564569950130793013318),(1330,35738154639377),(1331,69827176489054),(1335,118761685827731),(1336,118207634505848),(1337,140202833797313),(1338,139646030569559),(1339,14905446628856108064800),(1340,140203303690415),(1341,29140346839060),(1344,1751958533525987372),(1345,3837251556495415623687),(1346,69827377872990),(1347,35738288988177),(1349,65289410679057909577621637),(1351,105011884302430),(1352,139652339040351),(1354,5645361291824506896504),(1355,140200686059686),(1358,1148538315932745878),(1360,6107619353),(1362,9408911456353338753065),(1364,4058752127208035786790),(1366,1148541614534877334),(1367,127558852731015),(1370,572025877857574941),(1372,69827377684545),(1373,684626311486185496),(1374,79170474745897),(1376,69827377872958),(1379,69827377684542),(1380,68725987065885),(1382,14942340133497879494722),(1384,35738288914449),(1386,436889297707253777),(1391,6493974569610130817105),(1392,468427692459982856),(1393,2150190453584585897409895756611588),(1394,752191854459879465),(1396,8523620369),(1398,15053020599039849799746),(1399,53332488708128),(1400,77380660763244850986926102),(1401,127558852616327),(1402,1148545463832068271),(1404,50583642480660),(1405,328780366661976081),(1407,35738154827823),(1408,53332421550112),(1409,46731391868947),(1410,468430992672219143),(1412,85771571437601),(1414,477902285929783029324777259165),(1415,119988581118641876454522898),(1416,62871559003799854209179781),(1418,88859885128367218314510342),(1420,53332488593440),(1421,8523595835),(1423,14647097636780345917465),(1424,109958344278113),(1425,328785314934104086),(1427,83570937307169),(1428,8265010643116404113568),(1429,69823350702097),(1433,495453137709432877),(1436,468430990793400358),(1439,68725651284027),(1440,382828510462550021),(1443,8523702366),(1444,292749920375586836),(1446,3837283095438648746009),(1448,328785314934104084),(1449,68723839295520),(1452,7969880750134456926341),(1453,12752191511),(1454,69826370846779),(1461,3837206520499544596488),(1462,999917878961684551),(1463,139646299021407),(1465,463918595744276548),(1466,563003286044188704),(1468,6198808653876867432469),(1470,8560262142083443769477),(1472,999917878962102407),(1473,66498484090639526938181777),(1475,56631426146377),(1476,21104030009140724628202379155176013868),(1477,468430992672694351),(1479,140754602934465),(1481,53331683303456),(1483,5172564151737207253092909745405990),(1484,563017030878896181),(1485,563003285440184340),(1486,53332622934089),(1489,69521536635570077278847113),(1490,8486204891529061244949),(1491,122060287959193),(1493,53332622778400),(1494,118761685827737),(1496,563003285440069692),(1497,69825901346878),(1498,1783520567308533806),(1500,1842030526073356337),(1501,62870636653085369849487496),(1503,6198813158030546354216),(1504,53332153073729),(1505,55616491367525793297211525),(1506,69825297277007),(1507,17614177713508382658974751463701684228),(1510,572025877857476637),(1512,563003284903239712),(1514,563003286044188752),(1515,1148519071593316514),(1517,7895909108658079178784),(1518,972895727280791687),(1519,6510329873),(1523,35738289143849),(1527,7969930299079226761349),(1528,4464440867097980248089),(1530,29139004497942),(1531,127008023060633),(1532,126457259958377),(1536,7564011843719496237213),(1537,70125999545371894375547016),(1538,544758906216522944908151144581),(1540,118761685901462),(1547,53331616145440),(1548,53332622385169),(1550,15503769769),(1552,67128163885980343808785914185186852868),(1553,563000534513369133),(1554,68010268680581851062206621),(1555,1148541614467629206),(1556,69827377815614),(1557,35738289143833),(1558,16040902799),(1560,8302007728900203028615),(1561,12886450351),(1565,495453138514878481),(1566,495453138984640553),(1568,562985691106394148),(1569,32989308690452),(1570,436884902144081949),(1571,57179973738535),(1573,53332488675353),(1574,53330676531260),(1575,8523143429417253658646),(1576,53332153016352),(1578,69824827367446),(1579,105007723020329),(1580,292763115857379348),(1582,68723839320093),(1584,69824827367449),(1585,9445881488103713685526),(1588,53332622876701),(1593,122604070322279),(1594,572025879535558743),(1595,8560194582591138570249),(1598,1040435979876483207),(1600,105561505751093),(1603,1040422781911228438),(1604,53332018831392),(1607,69825095983126),(1608,69826371084375),(1609,20771337599837721755763337266649415684),(1611,69826371051545),(1614,7969862722541807911060),(1617,47833118089224),(1618,53332622811168),(1620,707149264137011320),(1622,238713322386694149),(1623,130857387614409),(1624,572010483352510493),(1625,869295894696312982),(1626,3837386691974174916615),(1627,1008885487811174433),(1629,963880277930328145),(1630,15973802153),(1632,900799098364567561),(1633,178283314408939000453610389508),(1634,2535571091334512887541831674511366),(1635,77077323026176458423279769),(1639,1144000075715584033),(1642,9445602264932789985425),(1644,122060287959187),(1645,85765463941141),(1646,2150173130585465956269840052797468),(1647,572013783833829449),(1650,35737685065757),(1651,35737685008413),(1653,47833118089236),(1654,123709958054041),(1657,64987179116064012466552977),(1658,17046528094),(1659,119687567288493311217205314),(1663,563003286044188737),(1664,69824827506713),(1666,22541666271249),(1667,382835107062530056),(1668,52231164887063),(1671,122060220735641),(1672,549710667369743584149977751590),(1673,69827377815649),(1675,3837283095438514528281),(1676,1315075283132653589),(1677,55616491367525793297137797),(1678,140202833854657),(1682,864788446912544809),(1685,68726725238869),(1686,1144024264971591785),(1687,968378385838686361),(1689,1035911485299957784),(1691,1035913684323213340),(1692,68723436593188),(1695,900805695502098460),(1696,3837359658831538552840),(1697,68010268698602296885616785),(1699,21104030006664844438919634463823872044),(1701,3837161480654375944197),(1703,4501284810151336255514),(1705,8486403099393105141824),(1707,68726724976693),(1710,69827377815646),(1712,2150158270771006118245676664365100),(1714,9371981927318366920809),(1715,563017031013433421),(1717,1035933475532513344),(1718,69825901289545),(1719,730406688509696678035254820870),(1721,106115221520534),(1722,35738154770457),(1725,1148541614467653830),(1726,59380607868999),(1727,118761685434439),(1728,1040449724912836774),(1729,292763115857453076),(1730,53327991848980),(1731,69825297096763),(1733,4464607518428148318249),(1734,118210252177561),(1736,382835107532316694),(1737,65289927187895271509975150),(1738,427888698072670233),(1739,8560172024452035813396),(1741,1783483730447704105),(1742,495449290224042025),(1743,119688268305299409180672066),(1745,7121163872514973270152),(1747,262470492037476332790977060868),(1748,510084495341827310257418862726),(1749,1783483730917580844),(1750,109959283810388),(1751,105562780213273),(1753,123709488226505),(1754,184661330094096401),(1756,8523825199),(1758,69825297244222),(1760,1148545463832207567),(1766,7896071221203576725568),(1767,127005942472854),(1768,4612240021110173220910),(1769,562985691710398512),(1771,1008885487811305545),(1774,2150158270771006118244577152737324),(1776,50583239565331),(1777,1013431426018992285),(1778,53332488618047),(1781,53332488618063)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2533235 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1242ac85630695 0x21ec43c80af0dd6 0x46c088886b05a6 0x21b443388750a52) (w 0x9144a14049806a 0x21b4024886f006a 0x2ad4028403590f2 0x2be52c80508093)) (q (w 0x44643686311015 0x21ea08dc5cd174d 0x172c5d341118222 0x16642cb81f90a92) (w 0x111c4378111006a 0xb7e16f84d685a7 0x1fa21a5c1530a89 0x21b443d82d31416))) (q (q (w 0x1302169c0350ae6 0xbc111850f07e2 0x48439485210a4e 0x219c43a802b005f) (w 0x275c35a86cd0556 0x21b44b380350ae6 0x2efc15942ab90ca 0xaac3f485490852)) (q (w 0x21e4122886f0b96 0x12b41698865040a 0x16642cb887b03f2 0x21ac01a886d0222) (w 0x21d40dc89668557 0xaac438886d10ce 0x1784178828e85a7 0x1cbc380875909b6)))) (q (q (q (w 0xc7c2b586350446 0x1aa435b86b90f42 0x2644093837305aa 0xa3c3558c22851f) (w 0x2194147c37305aa 0x21b4433887505a6 0x21c443580350ae6 0xaae43d802b0556)) (q (w 0x1444025812708cd 0x5cc2938ae10bea 0x5ce27683f10ad6 0xd2169c0c9087d) (w 0x26ea16ac5d90b3a 0xe0e01a85730b46 0x262c3e380f90fd1 0x20ac43a8c8909e6))) (q (q (w 0x15cc2f485e50962 0xe0c15581e3006a 0x3e6015886d05aa 0x15cc07c83b310dd) (w 0x103401a40f9806a 0xb5607c886512ce 0x19cc3548c730a09 0x202c08584048707)) (q (w 0x15cc1c189db0a42 0x118c4368967006a 0xaac2a580f910ca 0xaac325884e8767) (w 0x21cc1d9802a876b 0x1fa407c8865076a 0x175216ac86f05aa 0x21e416a85ad059e))))) (q (q (q (q (w 0x21b407c886512ce 0x111c43840f98556 0x1e744c642cf81f2 0x7e216ac86d1016) (w 0x21c401a85990b2e 0xb5443d41f981f2 0xece2d386d885ab 0x1aa44b3867314ce)) (q (w 0x21bc1f588730a42 0xaac07c8871059e 0xed643680350ae6 0x2de41da82d510c9) (w 0x21b43f480350ae6 0x19cc0e187cc85ab 0x15cc4b3897902ca 0xac09083eb10e6))) (q (q (w 0xd443d87e910da 0xaac0fc894f026e 0xb3c43780f910e2 0x15cc436887b141a) (w 0xb5616a87e9006a 0x253c0a58bef0f4d 0x165c0fc86a109ee 0xb5436081110b32)) (q (w 0x21c4167886f0a8e 0x20ac01a82ab01f2 0x3e63248a82806b 0x22ca088c3490069) (w 0x140dc414b8b8e 0x200c3fa87fd03f3 0x1fca155c3a7100a 0x1fea167c7f50526)))) (q (q (q (w 0x1b643388673195e 0x200401d88030d6a 0x1acc28b86cc85ab 0x1dec18d836b0bea) (w 0x1e144c08693041e 0x14ac36c88870f02 0x170c2dd86eb1852 0x141228643126a)) (q (w 0x1fd435a829d0ffa 0x1fe416a87f31006 0xe9c402802b0556 0x20041c787e701be) (w 0xaae392853e841f 0xaa16accbd0069 0x83c3f6838f0266 0x217c51b87e28693))) (q (q (w 0x100c035844909b2 0x8a4345827505ca 0x90c3268cbd183a 0x18c173803512de) (w 0x7440ef87bf1ba6 0x184c00387f7077a 0xe3c3fa802b06e6 0x20142af820f0fda)) (q (w 0x1fd21dac7e70692 0x151c6a143c1800e 0x223c3f985cd07d7 0x2bb425684dd0ff2) (w 0xbc43df874f1302 0x3ac34f869d060a 0xaa202c7fd000a 0x34ac20285890c2e)))))) (q (q (q (q (q (w 0x1abc148440d924a 0xac3f98b8707e6 0x1844160865106c2 0x1d2411480bd0e66) (w 0xbc46b080350f7e 0x1a8c61e82e7060a 0x3ac33183ef0ffa 0xaa148c005053a)) (q (w 0x83c3f684259ba6 0x14746214429871e 0x121a1b3c367167e 0xd9c1b0829108e2) (w 0x8a405e82c10056 0xbc434d80350f7e 0x10a41738301060a 0x1420686630cca))) (q (q (w 0xf043fb87ed0ffa 0x157c14e83b50ff6 0x83c1a488050fce 0x324029861a8523) (w 0x28f43a486a700ba 0x1761b98b3f0d9a 0x88c20989550651 0x10a639981270192)) (q (w 0x111420784071925 0x268408a83eb0fe6 0x173402e85730fb6 0x1a540f187bf0ff2) (w 0x374c1de830505e2 0x1fd43fe800506e6 0xa74015805d8cca 0x10ac34d84248857)))) (q (q (q (w 0x1fec1e087f70fda 0x20143f3855f076a 0xa441c7820f0692 0x1fb43fa840d0fea) (w 0xed43fd83c10fee 0x20143f3855f053a 0x1f8a148c20f0692 0x1fb41c7829118ba)) (q (w 0x1e843fc4291841e 0x1fcc6c087f50076 0x34cc4be86430486 0x1fb414886350fd6) (w 0x305c5004291841e 0x2b8c65a419b8336 0xc6c18e8221057a 0x190419583310d5e))) (q (q (w 0x1fe41738358857b 0xe9c3f380dd07ae 0x2aec15643498402 0x160450842ad8f7e) (w 0xf062c088f4876b 0x1074412440d9256 0x1f0c317441d8f0e 0x10846bd44258c5a)) (q (w 0x9ee13d80348857 0x23a2223c1510305 0x205222fc8d908f6 0x23b2231c8d90b06) (w 0x2fe400344658b5e 0x24401a446791ca 0x3dc26480d48123 0x81c1448313093a))))) (q (q (q (q (w 0x494412446d812e 0x9de13b803488e3 0x2d72239c3451a5d 0xb1c441434d869a) (w 0xf0c02383bd138a 0x4641b8816b02ca 0x18e43218918890f 0x119e23388da8937)) (q (w 0x127e4128b491159 0x12860ea81db0fc5 0x12f60f181db0ff1 0x1f543ee82450fa5) (w 0xe4c12280e88983 0x13260f18cb6898b 0x2e4a269c7111161 0xdbc14c898115da))) (q (q (w 0x2c044c044d783c6 0xef426f84e70722 0xbf417881e30bd2 0x138e1fe892089c3) (w 0x2f1a275c3771339 0x4fc2d78aa10046 0x17341ea44f583ba 0xfe14b803e87ab)) (q (w 0x2f0a05ac1fb0169 0x20d402844f783f6 0xfb66f183ec8a0b 0x15720fbc09703ed) (w 0x18ec3c5450b8402 0x36006846c8a23 0x213214bc29707c5 0x80c48043e38a96)))) (q (q (q (w 0x7c616581f088db 0x196a165c67b112d 0x18dc49945178d6a 0x47e08f81a48a3b) (w 0xd20d2c30f0069 0x89c01a430f8622 0xc4618a8034844f 0xd218ac64d0069)) (q (w 0x193c01a452d8ca2 0xd0e1a180348a7b 0xd2051c0a30069 0x2a401a40a7814e) (w 0x27604e80348153 0xd204cc0990069 0xd1c01a408d811a 0x8f611e8034868f))) (q (q (w 0xd2121c2430069 0x8ac01a42298452 0x28605080348457 0xd212fc25f0069) (w 0x9cc01a42418482 0x9c6138803484e7 0xd213cc2790069 0x934125403584ea)) (q (w 0x8be126822e8497 0x194a13ac24d0631 0x9340564319849a 0x93632b8450815b) (w 0x18ba228c57715dd 0x4e426a453f8486 0x5d40bb827a8a8b 0x5de06f8b0c82eb))))))) (q (q (q (q (q (q (w 0x2184620455183fa 0x13be27784488abb 0x305a2afc23d0975 0x161410a84f503ba) (w 0x12c41bb80d089eb 0x30f445640d18bd2 0x59c012832c8963 0x27400b4561823a)) (q (w 0x1ac406b4017868e 0x158e24983f481af 0x9da2b5c0a904f1 0x14d213bc3470152) (w 0x35bc1d14535868e 0x5ac357831d00e2 0x22b424f81e71486 0x65c0ac873b11a2))) (q (q (w 0x19cc35383b283cf 0x1cf44978b1504da 0x2c0c48886fb094e 0x21744688343009a) (w 0xb439743a39246 0x20dc195865f054a 0xc7432f402d8d5e 0x2c52152c7310df6)) (q (w 0x204c152873d005a 0x1e403883a3115a 0x23440b2816b026e 0x76c0ac873b1246) (w 0xb645681e7104a 0xb2072c11f01c9 0x170c17d402d875e 0x19ec35486bb0dba)))) (q (q (q (w 0x90c13841e79b72 0x874683891b00d6 0xd3450d81c10ce6 0x79c143831b1b0e) (w 0xe3c46889230242 0xe9c49780df053a 0xc441eb81dd10ba 0x22b41a181d106c2)) (q (w 0x1f7a0f3c02b11ee 0x3da0f3c1e703b2 0xa9605c830f0132 0x121c0b580250661) (w 0x6a1d1c11906e2 0x265438143b38482 0x26a44c043d79012 0x16142d885db090f))) (q (q (w 0x108c5d6449f8d6a 0x5440c48ca90847 0x129e1a380a90a96 0x94611583fd04a1) (w 0x2a5a0a5c5cb0295 0x162e12185878686 0xd0c21780650679 0x2462217c53f01be)) (q (w 0x2b343a645979ada 0xbd633a82f48b3b 0x15607b805501e5 0x6a2cfc3150c5d) (w 0x40e081818b029a 0x15e08180570035 0x5da2d3c4dd0f09 0x9c407b823d017a))))) (q (q (q (q (w 0x2f406f41778622 0x15ec5e286188b57 0x17046808cf51636 0x2c46345b7991e) (w 0x4dc19f400b8002 0x246a2eacc870b8b 0x239c548890519be 0x178e28986b28bb7)) (q (w 0x25242b0857b11b1 0xd443a480fd027e 0x1b4c67a86b51496 0xcea2fac5c11636) (w 0x15ec00583430486 0x1fb43f987fb0c86 0xe3c3a4873f0bea 0x2b1c6ae83511496))) (q (q (w 0x33d407e86b51572 0x17d62e08b1b0da6 0xd0c2eac2430ba9 0x22b447385db0b6e) (w 0x4fc63089490ac2 0x17041f285f51006 0x313a1f2c5290da6 0x17522dbc2430b8a)) (q (w 0x1ec12c45c5868e 0x1e441b7845d0e06 0xc045f38143028a 0x17041cc8c55072e) (w 0x1cfc005857a8287 0x1ad41a88a4b0e92 0x2c6c67a8143115a 0x2e32186d30b82)))) (q (q (q (w 0x15ec000807b118d 0x19ec5da407b8e7e 0x324464781371966 0x2c6c67a807b0c32) (w 0xd1400886d30b82 0x56400285c50016 0x3f41f28643097e 0x3f446c400b8da6)) (q (w 0x23ba005c00b0da6 0x2e0058bf9000e 0x19cc5428cdf11cd 0xcaa005c00b0b82) (w 0xdac18d8d391a32 0x3f6398874500f7 0x6a0a1c22b04e5 0xcc2528145825e))) (q (q (w 0x5441a281fd0566 0xd461cc81328567 0x35746b383ff0eb9 0xe5e35a86731852) (w 0x55612081550671 0x1bfa19ccdcf0355 0x28c0c543e586de 0x61c5ee81448af7)) (q (w 0x6a0a2c1510316 0x141c263888916fa 0x17162108caf0c96 0x1756087831d0659) (w 0x277c19e83ad0495 0x2a4049801b07d2 0x27e0a88189013e 0xf0c1d6c3731221)))))) (q (q (q (q (q (w 0x13221f4c2b31146 0x176e0a881d119e6 0xfa22fac6e30c65 0x176c04f83470602) (w 0x26da1f4c2b31146 0xac0ea881b06e2 0x9043c645db9036 0x8c468845fb829a)) (q (w 0x19cc1368d930b46 0x18164bb8bac8bff 0x5a127c24f1765 0xb7412540178486) (w 0xb760a989df067a 0xe06339875f0701 0x2d6c2e0893711d9 0x18264888ac7071e))) (q (q (w 0x18241a283511145 0x60a304c9110056 0xbc457f460d8146 0x228c015862586e6) (w 0x1ebc48746279222 0x3605c800c8c53 0x2e648789f511d9 0x242448786370c51)) (q (w 0x189c05c858b0c57 0x310a313c6091226 0x2e42c5463186d6 0x18ae31586091226) (w 0x1e8a194cb390651 0x342449846398292 0x6fc4a4464d90ae 0x31046e989e50b3a)))) (q (q (q (w 0x157433386651a72 0x167e121859e8b3b 0x15742ce86990c51 0x2444313890b117a) (w 0x18a22aec62b1146 0xb9c1a3827b0c6a 0x228c18287d70146 0x2e42ae821d0c56)) (q (w 0x1aa409b8c628c4f 0x18a614e89e70ace 0x5243f880210f55 0x18a419e890b029a) (w 0x189c6e9838f068e 0x244c42580b90aba 0x1bd448888a30c12 0xcfa05cc02b0c56))) (q (q (w 0x20b426a455d8482 0x189e0ec87d68c13 0x114e2b484531539 0x18a61d3834302a9) (w 0x1de430f846b082d 0x1bec3568ae30dee 0x8844ed8527132a 0x26d41bd836913e2)) (q (w 0x2bc21bdc63f024a 0xdfc4da4417826e 0x1fd43f181130b1a 0x21c00e446b9006) (w 0x1dcc40d40878156 0xc141c788cb02aa 0xd1c3eb84c915a2 0x24404e801a8c3f))))) (q (q (q (q (w 0xad415d827a8c57 0xcfc11383b2856b 0x9040468270844f 0xece3818a768577) (w 0x269c3f6464f8efa 0x1343f64651913e 0x194e44c889f113a 0x22e446d804d11d5)) (q (w 0x196e0518bba8caf 0x305c32fc78114ed 0x168c2ac86e9071e 0xf2c2768bab0bd2) (w 0x160427083c28797 0xf2e1e588e706e6 0x13860ac800503c6 0x13ac5a98bd11ac1))) (q (q (w 0xdcc0f18c170786 0x1427088d911ee 0x5442b3829d02b2 0x1eca270c011068e) (w 0x13dc077834b0576 0x203c3e585a3061e 0x7440eb81e10526 0x160427685e90452)) (q (w 0x1384456889f113a 0x441a381510ace 0x138629483ff0dea 0x2e1c21487330ffd) (w 0x10a607589810e92 0x744264810b0c19 0x22442148b530c62 0x159c3ed829d0dd6)))) (q (q (q (w 0xd1c0a883730c4a 0x242446e88a31222 0x14a41ff84e111da 0x5640028bf90022) (w 0x160414788da89c3 0x9fc475428f800e 0x564002828f11b2 0x373444f44eb97f2)) (q (w 0x13a464084ea8c1b 0x23ea275cbf90c1a 0x138427586258172 0x160409a44e18056) (w 0x31444754135800e 0xf2a09ac13511b2 0x66a1e5c1e307a6 0x204414f8b53072a))) (q (q (w 0x23dc45a87f517a2 0x194c0f183cb11b2 0x47c6d583b28337 0x5ac62c84d5027a) (w 0x1e7c0ed8b0302ca 0x23b446e88a30ff2 0x14a41ff819b117a 0x23aa0cdc4e10dea)) (q (w 0x4a2147c8b9051e 0x20b427681f517a2 0x1fd4477840b04ca 0xa3c00388d9116a) (w 0x2fe43068b2109d2 0x13845fc819b0f6a 0x66e5dc84748253 0x1792094c1290055)))))))) (q (q (q (q (q (q (q (w 0x3461b9858101a2 0x2082147c6570fed 0x2db427743b38ab6 0x2b5403f85a3026e) (w 0x136c6f543cb8b42 0xed43a1852689b7 0x13862c081210e52 0x13ae09481a109d1)) (q (w 0x2121e8c34707a1 0x1a6c22584450096 0x10a4386892506ce 0xa7c178830501fa) (w 0x22443ed800513ca 0x1ee2042c6eb06e6 0x8a4187812f0576 0xd1c2b384f70306))) (q (q (w 0xf540e442bb8146 0x251c0d782a50bfa 0x7dc1f78a170ae6 0x5b411580c5016e) (w 0x130415d8149098a 0xdcc122801103be 0x72642f874703fe 0x28c44081310205)) (q (w 0xd1c0e481df0982 0x21442f874703fe 0x2fe464081a10eae 0x21627581590252) (w 0x4a404281a108b1 0x59409b8c26810b 0xb439d81db0806 0x4a45fc80851006)))) (q (q (q (w 0x10a2016c4e91236 0xcac33386af0906 0xdcc44886310e3a 0xbd42078c928393) (w 0x292c333815d0da2 0xdcc1c8842882bb 0x1abc2078cc4854b 0xa0424182cd080a)) (q (w 0x72408a815d054a 0x1bac1b9889107a6 0xd9c34d805c82bb 0xf941788429124a) (w 0x1bac148815d1ba6 0xdcc44887db07a6 0x1cbc5c3875880bb 0xaa4357815d8446))) (q (q (w 0x1c7419583310b12 0xf4c02e81211412 0x1761b988910fb6 0x1374178867d0d45) (w 0x88c39787590e02 0x204c38e83310552 0xf4c3fd86eb0242 0x374a152c3731122)) (q (w 0xaa40e4842905e2 0x18c438e83310dd6 0xdcc44883d30226 0xaec2e6805c8577) (w 0x10a202ec3730fb6 0x7246e983e505e2 0x1fdc37581211026 0x1f6c44882a500ba))))) (q (q (q (q (w 0x9140168c8106e6 0x2fe404283d30252 0x1abc525815c805b 0x224419583310d56) (w 0x17637583d30fb6 0x2e1c17a86c71081 0x10e44ec861c82bb 0x123c34e82c5032a)) (q (w 0x15e4363892901d6 0x1741be815d005e 0x48445686eb0c62 0xb445388a50fda) (w 0xb65fc808507a6 0x11340ff862b07a1 0x91446d85d912be 0x186a042c85f102a))) (q (q (w 0x11bc07581c98826 0x162415487cf0d5e 0x1e3c38e832b0662 0x1fcc09088131412) (w 0x224445887db010a 0x239c46f8bf906e6 0xac094802d113a 0x2fc069801c805b)) (q (w 0x72042c05501ea 0x214152c50109f6 0xbf403c877c810b 0xef41e1816b02ca) (w 0x57421f42bb83b6 0x1d243be8b0e858b 0xe5414f810f023a 0xaee0ed82bb0722)))) (q (q (q (w 0x23dc45a88f111b2 0xc3e0d087f51856 0xc3c1b3c37311ed 0x4a4016889f0056) (w 0x2e645c383ce8253 0xe4435486ad0a26 0xb3620582cd0c9a 0x374c5cc86951061)) (q (w 0x193416686a90d5a 0x23bc47588b511ee 0xb361b388d917f2 0xaa187c2311551) (w 0xb4094889f059a 0x4441d38d8c805b 0x18ac68d4129805a 0x18a431c81510036))) (q (q (w 0x200a166c1fd0222 0x239c01583d3009a 0x4a429483ff1222 0x26411e8270880b) (w 0xd2400d84bb0456 0x168c3df8cd90622 0x1f8c16784ed0b26 0xd0c0088581095e)) (q (w 0x1f5a11ec85f0c52 0xb9c1798b290402 0x15e43638929091e 0xd841be815d005e) (w 0x1e7c40d863100ba 0xffc2aa823d0ff2 0x217c1e983430a52 0x237425787f280bb)))))) (q (q (q (q (q (w 0x17629483ff00ba 0x242446f82690ff5 0x2fe4016802b00ba 0x37202ec4050252) (w 0x24a401741298686 0xb4539805c805f 0xdfc5238b9680bb 0x23dc40b841d0462)) (q (w 0x23b41d382cd08e6 0x236401688ef0c7a 0x42c6c2423d80ba 0x80405b89f7128e) (w 0x2f4401087d30f0a 0x23dc20e801b0796 0x168c2d4857319b2 0x7745d589e1182e))) (q (q (w 0x22d4478802d0c52 0x23bc46c863d11da 0x8f43fa85551326 0xb4539802b00ba) (w 0x8f60fe89b280bb 0x8f440c858300b1 0x18e42fd862b0036 0x23fc016828f0686)) (q (w 0x2fe400388db09da 0x2fe400388fb00ba 0x237202cc05d0a9e 0x26c45d542698c7a) (w 0x17ec00d8465047a 0x1ac08888ed0c72 0x102c47684ed0892 0x58453d423d8c7a)))) (q (q (q (w 0x124c0ca89e1060e 0x1c1c3aa8cf701b2 0x1fc30480710b4a 0x8f43fa82651052) (w 0xf7c5b98449004e 0x22d447883af09da 0x23ac31e840b11da 0x153c02c88d911de)) (q (w 0x35ca013c05d005a 0xe9c1ee81a5082e 0x1bbc105811100b3 0x366001863d0816) (w 0x37402c81d117b5 0x1bbc00880d90686 0x91446c863d0816 0xb401387570006))) (q (q (w 0x2e02013c02b00ba 0x4c417b801b0b46 0x343a016c54b025e 0xb440789d30b46) (w 0x1812016c1d11146 0xd1c04f812f0262 0x21dc41280598a96 0x7440ac800501a2)) (q (w 0x9c2a580a907a2 0x7ec30f405d8022 0x206c1b881ac81a3 0x544016805d01a2) (w 0xf440e88347013e 0xb6013854b0152 0xf0a02ec4df1725 0xe541c884d70336))))) (q (q (q (q (w 0x322402e878114ee 0x12f4068cb0107a6 0x27da06cc52907fe 0x32240b58785023e) (w 0x19440ee8b0100ba 0x5863f6812107a6 0xb429483ff01b2 0x1df423e8cc281b3)) (q (w 0x3164581811f008e 0xf4c25e816b02ca 0x364451879f0ff2 0x14a41ff8027086e) (w 0x1e243a4402d805a 0x2c0c09e89f71986 0x316440983d3023e 0x4840b581650242))) (q (q (w 0x684016404783b6 0xff40858d9681b3 0x6c29680a104a2 0x6564018b8119b2) (w 0x14a41ff8437008d 0xfd41a98222835b 0xcc44d085890552 0xdcc504871d0fb6)) (q (w 0x6b40ca423d8242 0xb406c85470b9a 0x36cc4714195804e 0x4dc6d78164835b) (w 0x350c254801d13de 0x9962e68547184a 0x7440b281371559 0x217c40781ad04ca)))) (q (q (q (w 0x1fb40908547115a 0xb4013819501b2 0x3664b08468805b 0x205c1b889851889) (w 0x441a3815100b2 0x22202cc89f11da 0xcc40b28025027a 0x12c194402582d6)) (q (w 0x27dc0b48223108a 0x94087811d0e06 0x1d3438787330e7e 0x9616383911b56) (w 0x20444f2829f14ca 0x23c421b88f706e6 0x1643fa81f5116a 0x23b401388ef0c6e))) (q (q (w 0x1bf202cc02d113e 0x943be808986ca 0x7241e740259b56 0x15f42c786af01d6) (w 0x1214318871d1106 0x132c40b8cdb0246 0xf0c16382e705fa 0x6c01081db077a)) (q (w 0x22d44788b8119b2 0x18dc53287d30a8e 0x6843fa85cd11ee 0x9c44f88ef00b2) (w 0xb444f8367005a 0x1660f180d0805b 0x1c47d80d191fe 0x24243d0891a8247))))))) (q (q (q (q (q (q (w 0x48e09186350c6e 0x1894488823d0ff1 0x48e0168122832b 0x2a41a38a8b0205) (w 0x217c3a3826583fe 0x1fda138c54d09d2 0x23fc21b8271008e 0x15341324047848a)) (q (w 0x48c023802684cb 0x18dc3064047805a 0x11e0168047114a 0x2d4c1de80e31bb9) (w 0x329414f89e5133a 0x23c423281e31782 0x23dc1b988ed116a 0xb444f88eb11de))) (q (q (w 0xe446240e3808e 0x22040ea81031196 0x12343e985030412 0xd1c01380a90a9a) (w 0x9c47b82650516 0x38c0168047113e 0xef408780248073 0x33ac14f89e50046)) (q (w 0x10dc1b981db027e 0x23ac47b88b511e2 0xe43fa802711de 0x18dc0168047113e) (w 0x96015804711de 0xb62bc86c7091d 0x34ac2dc87e50d49 0x1e1433286d08073)))) (q (q (q (w 0x2e6a023cd9f1122 0x200a071c581142a 0xb243df410383ba 0x2c046d341239006) (w 0x7560ee8d9100ba 0x9c648489dd11f5 0x159c11381a502e9 0x152c0a88443013e)) (q (w 0x27e1a180110c72 0x1844118822917ad 0x1b2407586630c3a 0x1aa4356850f06f2) (w 0x2e6c1b5837d07de 0x38e2c080e30a4e 0x1a9c37b86750391 0x1b4436686650f9e))) (q (q (w 0x5d62c08bb11122 0x48c0e4c31108ad 0x454093817506c2 0x143fd880301c6) (w 0x5d61a183a70022 0x32240b5811f03a9 0x48429483ff03ba 0x5920bac17507a6)) (q (w 0x157c13c422796b6 0xd0c18880a70392 0x1fe411386270517 0x4421b81750f3e) (w 0x14b404f8343074e 0x1f8c42f880282eb 0x7a41da81e6851f 0xfbc30882270cc6))))) (q (q (q (q (w 0x27c410e89b50a4e 0x217c48841e7883a 0xa3c0f382279036 0xe9c1d781750226) (w 0x94296809f0686 0x160441e4113804e 0x4414585d70fb2 0x27c6998637074e)) (q (w 0x217c2eb41758a5a 0x18dc48481751a6e 0x29cc01380250226 0x42c0714113804a) (w 0x17ec00d84e904a2 0xd0c00880a90c72 0x23f4012827107a6 0x9c2968113000e))) (q (q (w 0x48407184e882eb 0x4429681750fee 0x9413883d30686 0x44c00388fd004e) (w 0x5b40d2856681c7 0xff4128827b086a 0x17ec3dd81758456 0xd0c00880a90c72)) (q (w 0x79c2828d3283cf 0x38c31a863711fa 0x44c013802504e2 0x79e122800281c7) (w 0xac012811301c6 0x1e144fb808881c7 0x47408781f300ba 0x5ac03a89f68113)))) (q (q (q (w 0x1743c2808902ca 0x7cc2f485770b0a 0x22d4478809f0fea 0xa2c3e984f311ee) (w 0x940718011074e 0x188c4754075804e 0x4414587d300ea 0xe9c07188ed004e)) (q (w 0x5d400d4075804a 0x2a431c85fb013e 0x2261a1852d0022 0x2243fa857511ed) (w 0x38c4768075102e 0x1d6013852d004a 0x336c2b78a730005 0x22406e87f5102e))) (q (q (w 0x38c00880750686 0x960158027004a 0x1fe2013c05101a1 0x190c30640758c4a) (w 0x90c29a409f913a 0x14a41ff805881a3 0x37406887f881bb 0x3443f640e3804a)) (q (w 0x2442071c02501c6 0x9418a80dd08b6 0x227402688a28227 0xffc07181131132) (w 0x1ff402c40e38a52 0x1094032833f068e 0x1d412183150c5e 0x22e447f804c80eb)))))) (q (q (q (q (q (w 0x44e1c5805111ce 0x44c46e8a2711f5 0x94071809f00ea 0x27e121834080eb) (w 0x26430188c90069 0x27c33585390456 0xfb461d87bf0406 0x217c14886430fc6)) (q (w 0x3442e688030fe6 0x19c45578dc10c5e 0x27e12183150c5a 0x59462c80710c9d) (w 0x4840ed8b0302d6 0x190c22d80e511a2 0x90c18a862f0806 0x38c11e88e681c7))) (q (q (w 0x9141ff8025013e 0x1043f6409f80ea 0x1734676809f01c7 0x13a204fc02500ea) (w 0xcfc1a387f708b6 0xc54317842500ca 0x116412280250486 0x142203ac075013e)) (q (w 0x9403a809f8486 0x14f43d0802681cb 0x1d421b8195004a 0x56c19d402781ca) (w 0xd1c13b8279055e 0x396121853d0152 0x228c45684e10fda 0x9403a853d004e)))) (q (q (q (w 0x940728074804f 0x10dc11e84e88227 0x44c3fb80250856 0x91401280750856) (w 0x9c2158459004e 0x92013c02500ea 0x9e01380758b16 0x44e2d781e10bc9)) (q (w 0xaa0adc6430fe5 0x5d647b8027804e 0x15642d985850335 0x2eac2f483c30722) (w 0x6560f184ed189a 0x90c0ca850911b1 0x9c45a88f1004a 0x227c476817506e6))) (q (q (w 0x9fc46c4175804e 0x656013802501ca 0xbc439c807b0e9d 0x7d421d871b053e) (w 0x6543fa407b86e6 0x5d447584e900f6 0x23b445a88f1113e 0xcfa03ac075004e)) (q (w 0xc54317842500ca 0x3940d080658486 0x1ee0128075068e 0xdcc0ed82bb0779) (w 0x10ac02088d901cb 0x1d445a88f10b16 0x23dc03d87f5004a 0x1ac46204041804e))))) (q (q (q (q (w 0x12c01a8531043a 0x1ac66182e70a7a 0x8c08783c311b2 0x33ac0ed80e51946) (w 0x299445a88f1027e 0x23dc012824306e6 0x1ec3fa804111d6 0x161c44f4035804e)) (q (w 0x9c0128243006a 0xb9c56f40278056 0x3e201ac69f0d3a 0x32415e4041846e) (w 0x108c3b940759b56 0x1ee2a585db07d2 0x3e66c184bd0755 0xdcc366865d00b1))) (q (q (w 0x5d606e84e90b02 0x1ec46e804100e9 0xdcc4f284bd00c6 0x244418082710e2a) (w 0x5d445e890b1212 0x103c18b4041804e 0x7745a081d480eb 0x16a44b1407b87a6)) (q (w 0xa4c375807509b6 0x150a0bac58107a6 0x5d444e854b07c6 0x5840a885930f96) (w 0x22b42c0885f101e 0x10400888a51142 0x65601389f507fe 0x5d4026836d1005)))) (q (q (q (w 0x9c4fa83ff07a6 0x12bc1b687f283ab 0x27d41ff81d511ce 0x19a20eac195004e) (w 0x343c0ea423d89fe 0xacc3b787c084a3 0x31a42a58151068a 0x65412885a317be)) (q (w 0x322403d425183aa 0x3d203dc1031006 0x15a42298a9d08aa 0x19ac04d89ae81eb) (w 0x1bb43308c2d01ea 0x3d610083a7052e 0x3c413bcc2d0dd9 0x115466c427f874e))) (q (q (w 0x26c047801b0696 0x2fc27f827e811f 0x26e10080f5003a 0x3d624084770f91) (w 0x3c41898c2d0e59 0x3d433580b71622 0x804047809b09f2 0x3c44e883408137)) (q (w 0x274413180f281eb 0x3d61d380f50682 0x19ac29d853707f5 0x136405f80f581ea) (w 0x174c2e885e1003a 0x1efc100809b0b46 0x1604257859308d6 0x440ea825100f6))))))))) (q (q (q (q (q (q (q (q (w 0x65401389f507fe 0x125c571872283ab 0x27c41b0837d022a 0x7dc10e8d39063e) (w 0x1e8c1c9802107fa 0x1fdc23387d503fa 0xf4c25781750b26 0x191442f88190b02)) (q (w 0x754274802713ea 0x65401389f507fe 0xdb425787fa83ab 0x6540ea88fd1236) (w 0x65601389f507fe 0x654451836d04e1 0x25b401641d58082 0x1b1452582bd02ba))) (q (q (w 0x28f210ec6310c7e 0x210c09e821d058a 0x13fc07a421d8c7e 0x174c2e8801d017e) (w 0x1f43eb82010136 0x22f4008821d11ba 0x1e7c3fc88a31216 0x754488885f1036)) (q (w 0x9c020890904e2 0x3d60d08041832a 0x6560ed8d830755 0xf4c18088030e76) (w 0x9141ff88ad004e 0x1fca0eac0f50082 0x30f444784dd07d6 0x19941e780eb095a)))) (q (q (q (w 0x76c25080390f7e 0xc0417f8391072a 0x1c540318891136e 0x350a128c5cd06e6) (w 0x1f2c44e8547035a 0x203c1e9807d043a 0x9443f6812110be 0x9c31f85cd03aa)) (q (w 0x10412283ff07a6 0x29cc020407d81ea 0xdcc6ba407d80fa 0x6843fd891b01eb) (w 0x6b603e80270082 0x1040d68a731149 0x137446d407d80fa 0x19d44478c3d1076))) (q (q (w 0x130401c83cf095a 0x22e417f83950722 0x2284180863f11fe 0x1d5c448824503ce) (w 0xfe423341ad804e 0x2fc33184dd0956 0xe41e78c3d0a02 0xe541c880eb0982)) (q (w 0xf54447848b05fe 0x1d1c44881ad0b9e 0x217c1b9871500c6 0x18fc47f88b909d2) (w 0x79c45083010eae 0x9c03e8041048a 0x23fc45c8430835b 0x6b43fb81211b06))))) (q (q (q (q (w 0x9140f388a10602 0x106013807d0082 0x223c30b84ad079d 0xbfc260883b0ae6) (w 0x18c1b983950722 0x37441b58d4e80fb 0x14c12c82ed079e 0xb4c390807313fa)) (q (w 0x6ec3c087850f62 0xf4c26d8de50b52 0x13b42f482930dd6 0x7ec5c141ad8c8a) (w 0x1643d188ac83ab 0x14a41ff891102a2 0x1bd41c786e8843b 0x6b2128c3af00c6))) (q (q (w 0x227445181ad8b02 0x1b4c39a825106da 0x220a128c1510c26 0x102422442638192) (w 0x2374138c4dd00e6 0x98c022877319e6 0xe541c88dab1302 0x74426480dd1036)) (q (w 0x18c3ed89b71122 0x19141e983730e2a 0x37642f852907fe 0x1eb213fcbf71139) (w 0x9244e88a1d093a 0x18e43c68cb30886 0x17940e8827f068a 0x5442c082930bc2)))) (q (q (q (w 0x9fc3d188a284ff 0x174400e848b01ba 0x87412885a30ba6 0x10400883ff02a2) (w 0x1d2206ec0270a52 0xf4c6f086fd0a36 0x37403d8026843b 0xafa128c52907fe)) (q (w 0x6c00e80b7007e 0x804047834b021a 0xf6c1dc810c84ff 0x9fc2e886df003a) (w 0x8c412489d10976 0x142432586850d0e 0xa441008421195e 0x48c0b087e30fe6))) (q (q (w 0x1b4c02c84af035a 0x191402086130022 0x9c42f852907fe 0x3e2086c0dd04a2) (w 0x4dc2a040f98602 0x1fe42aa88dd1086 0x9fc22787d68247 0x1a1c118824913a2)) (q (w 0x32bc284864b0d0a 0x1fe400881230842 0x2fc426e826e8247 0x19c6bf8645169a) (w 0x4dc09c813d036e 0x155446e884316a2 0x5862d1879f0ff2 0x94612c8c770d45)))))) (q (q (q (q (q (w 0x366c1ed81d1163d 0x8c425d825105ce 0xfe433886870dbe 0x108465785090c96) (w 0x174c2e8801d02c2 0x3e445183a70246 0xffc1e980410022 0x206c32286310a52)) (q (w 0x1e7c3fc891110be 0x376086802701ba 0xc040ca40f98342 0x43453988ac821b) (w 0x200c468873b1246 0x48e07c802701ba 0x223c1f582710fe5 0xe413183cf095a))) (q (q (w 0x36ac0ed84a10f7e 0xf4c44883950722 0x1f6c6e989b705fe 0xdcc18086450e2a) (w 0x3742e683af1902 0x48e09180f9004e 0x17340208d1d01c5 0x37609180f901ba)) (q (w 0x1e841ac864b1975 0x16041808063071e 0xb9c26c835881f3 0x35405b84971482) (w 0x107c57983930976 0x1f5432587a314f2 0xe9c0d6859311b6 0x23fc30980110da6)))) (q (q (q (w 0x217c40c81fd0b02 0x191447d80f91142 0x104274802713ea 0x12bc274404181ba) (w 0x23fc47d80410fee 0x10606e802713ea 0x2941ea80bf0cd1 0x9c446d850300fa)) (q (w 0xf3c13184ad008a 0xe446d584c10072 0x374c17f8891072a 0x1f6c38a874703fe) (w 0x23fc45c864510be 0x228427483730602 0x9c4fa804103ce 0x484086407d81ba))) (q (q (w 0x79c450807d0fee 0x27d445c88ff0082 0x10601580dd004e 0xaaa03ec2d91a49) (w 0x3c206ec5cd0ad2 0xabc51b407d80fa 0x43602088f681f3 0x78c01382db136d)) (q (w 0x48e02088ed021a 0x1bf438386bf0f09 0x5a40b2806f021e 0x586228805d195a) (w 0x5820cac5851631 0x32b402e84511b4e 0x23c40b0c1dd032a 0xdb43fa88f7116a))))) (q (q (q (q (w 0xac013804111da 0x48e0208123113e 0x6843fa80f511ed 0xac02080270246) (w 0x3d4539889e81eb 0x205a07ac1230082 0x220402b81d70262 0x15e476854f026a)) (q (w 0x1aa428a822501cd 0x221429785330042 0x86478813701d2 0xff43178ae503ed) (w 0xb9c2a840e78c96 0x205c32580e715ea 0x3447784031592 0x4dc07480210a66))) (q (q (w 0x188c3e985af0022 0x81c02b87a3068a 0x227c1d38639068a 0x188c3e9810d02fe) (w 0x23ac01388ed0c8a 0x23da006c04101ea 0x23c400687f502c2 0x10401388ed116a)) (q (w 0x884095400d8056 0x167438f832b0a2a 0xe5454089490a5e 0xdcc4f281bf0386) (w 0x22d447880630e2a 0x43402080f511d6 0x21fa010cce5004e 0x1344172801d0176)))) (q (q (q (w 0x1ba43b6814d01d2 0xac413a8d7306aa 0xe9c1ec83dd071a 0x1bbc05583450d9e) (w 0x44010889f132e 0x1fd400685d9004e 0x76c4f240218082 0x21a02bc021021a)) (q (w 0x18e10286ef0d96 0x1b22043cd1d0019 0x57a05dcd7d19ba 0x122c05f80bb0cc6) (w 0x14bc299874b0d52 0x21c2d185cf0bd6 0x1f4c3b680630aa6 0x2a843858d05102e))) (q (q (w 0x191445a88f1027e 0x3d4475810d0bb2 0x2ac0ac80270082 0x15c031c89f001a) (w 0x3352010c0210082 0x1bbc55e82e7074e 0x9c0108301113e 0x18a006c00d0082)) (q (w 0x1fd401380210602 0x360158041001a 0x86291857f07e9 0x9e2d984b50399) (w 0x2c8c60b8bd11b4d 0x20c51a81dd08a2 0x26400d405783ba 0x4e43274063811a))))))) (q (q (q (q (q (q (w 0x4f403c8c5902ca 0x13ba043c16502d6 0x8ac13d407f80fe 0x1b0a046c0a10a5a) (w 0x32b40b4810f027a 0xcf2055c08316a2 0x2dbc5d540bb8cd6 0x16d447c40e7801a)) (q (w 0x13b45d585e90b02 0x24ba073c00d01ce 0xbbc47c40f5801a 0x4bc09887b6821b) (w 0x1124201834a8247 0x23a2095c06b0c56 0x239a09ac00d0b6a 0x4d609a85e50b02))) (q (q (w 0x57e40a846302dd 0x39e073813511b1 0x60a09ac581125d 0xb4c0228123068e) (w 0x48e49385a90f0a 0xb020b7c1310035 0xd1c223417f8452 0x73432a8122839b)) (q (w 0x168c00681510256 0x136c0068805000a 0x48e2ef85dd03a2 0x13b42f0800d0269) (w 0xd1c19e41238246 0x75e0f180e6826b 0x54413680d11149 0x6941c48b2883cf)))) (q (q (q (w 0x4d42ec81e701be 0x442ee81d102a2 0x4bc0b741e781ce 0x75c4b281e682df) (w 0x2e720f3c0e70246 0x39c0f381230b6a 0x83c0e4830883cf 0x200a0fbc7ed12ca)) (q (w 0x253440142078b02 0x79c10381f706c2 0x48e073812303ae 0x340ebc45f11cd) (w 0x361c4a041238246 0x39c0ee812283cf 0x177449a88f68247 0x136432d41f7871e))) (q (q (w 0x16d40f085e10fa6 0x78c44f80df034a 0x7440a8813503ee 0x8a413d41e18022) (w 0x39c0f087f483ef 0x774006812311f2 0x34667412381ce 0x39c09185b503c3)) (q (w 0x9b4068881c840f 0x8962c187e302a2 0x42c29089850751 0x9460a880a3039a) (w 0x259410382251739 0x39c09181e103c6 0x7b412887d084eb 0x89413a88150fe6))))) (q (q (q (q (w 0x7840e88965040e 0x774073812303c6 0x39c09189b101ce 0x3594068880481cf) (w 0x9040b74123801a 0x5be1a3833f039a 0x1429483ff0529 0x354a0f0c0e70246)) (q (w 0x5c5fc41ed81a2 0x7b40fe816f0122 0x7840ad80e702a2 0xf4c14a401781ce) (w 0xffc073800d1a5a 0x13444e40918a52 0xcfc1218bf8809b 0x59409b804d0686))) (q (q (w 0x1360ee83d30242 0x1320b7c52907fe 0xffc07380170122 0x3443f140178a52) (w 0x34fa026c8770326 0x13451083d30746 0x13629483ff075e 0x39c0ad80d117f1)) (q (w 0x39c00b804d02de 0x24ba00bc0e71b5a 0x5c474891d02ea 0x136006852907fe) (w 0x1ea048c4d30529 0x12c43ef850b068a 0x246c33984ed0102 0xffc2ec86f111ce)))) (q (q (q (w 0x13400b800d0a52 0x136026847b0022 0x2542073c34d050d 0x207c48e884100ea) (w 0x10fa0b7c8e9021a 0x10742fc847b08e2 0xfc4243407580ea 0x17e4354850f06d2)) (q (w 0xd5c4ed89b50a4e 0x1d440e8ba50b06 0x1d60b784d309da 0x19cc35682370c39) (w 0x118c46f89db06f6 0x5bc2698075102a 0x5c29483ff009a 0x6b4497404d801a))) (q (q (w 0x184c29483ff002e 0x1d600688e9009a 0x5be0a881fb1b45 0x22b20bac27104c5) (w 0xd142854193852a 0x4404087df0326 0x34378847b00f6 0xffc00b84d30bb2)) (q (w 0x340eb80750a52 0x1f6c0ba87ee80eb 0x25fc143874f0e92 0x13b42da81ef0bc2) (w 0x43466785e880f7 0x5cc1b4848682eb 0x17e44da86a90a1e 0x160c092835713b6)))))) (q (q (q (q (q (w 0xa54407417389da 0xffc30981730327 0xebc03d41ad8a52 0x5441a28cb3053a) (w 0x44294861302e6 0x1ec1f087e280f7 0x11ec3098173035a 0x13403a84ed02ea)) (q (w 0x5c269852907fe 0x57c474404d801a 0x1360068075009a 0x23e44788091002d) (w 0x367203ac00d009a 0x260203dc67b05da 0x18c424f809188f2 0x23dc2b685850aee))) (q (q (w 0x236403d88f109a6 0x5c006804d11f2 0x1ac0b787f482bf 0x254c5708d170fa6) (w 0x7bc048416f89da 0x23dc2bb80370b6a 0x57c085816f0926 0x5c26984ed00f6)) (q (w 0x3447c88d911e2 0xde0268075113e 0x197a03ac3471001 0xa641e1409183ea) (w 0x7d426f8aed0336 0x106c066877882bf 0x5ce0fd8cf282df 0x2441ca839102bd)))) (q (q (q (w 0x29bc2e2409189be 0x6a0bac42102bf 0x80c4ac8085016e 0x2fc00e408580c6) (w 0x80c1d8808501ee 0x864495408580c6 0xdcc4db419b9002 0x4f40b241ad9256)) (q (w 0x88c39786f903af 0xcc433383f3063a 0x239438e878f0656 0xdcc4008121119a) (w 0xfac10d87dc83c3 0x2c9c0d6892b03c2 0x23d40cd892d0b9a 0x103448785731002))) (q (q (w 0x15cc37988628337 0x243c2e683af0a92 0x24b20f0c19b081a 0x243c0ef85cd137a) (w 0x7843ee8305081a 0x56403a814483c3 0x66c0f08cec83db 0x7b20cdc40d121e)) (q (w 0x56403a81510066 0x7862c688f480eb 0x66e495819b1046 0x208c0f0c1e11255) (w 0x80e104857a83db 0x260209dc37d0275 0x8d452e42078b86 0x18c409d820705da))))) (q (q (q (q (w 0x6d2103c5890af2 0x15e46a34105820a 0x103c40642098b12 0x1034487421b880e) (w 0xe2410081b0844b 0x806339869c8363 0x8043338db90411 0x299c2e186730d6a)) (q (w 0x109c45d42018d6a 0x90c29f862d04e6 0x8ac1008919062a 0x247c466892d0686) (w 0x1b2104c19b1156 0x90c19c406d87e6 0x29c41008919062a 0x233449683430412))) (q (q (w 0x8060cd88ab123e 0xd0c115809902ed 0x16ac02a40998022 0x44188834302aa) (w 0x37c12180ee82ab 0x6c05d834b13be 0x1f74188809902aa 0x10dc10084d909e2)) (q (w 0x66c45588f50686 0x69415b40ef8022 0x8ac1fe808d0c22 0x2e043018cd90036) (w 0x23942a3852d02ef 0x8142b9834301de 0x3be0cd88ab1256 0x109c00d88bb0285)))) (q (q (q (w 0x14fc55789df0c5a 0x151c0bb41438486 0xd0c0a1849b11ca 0x8142b980ef0c6a) (w 0x8940cd88ab03da 0x277c1218ba281df 0x5543348a710bde 0x2642858085017e)) (q (w 0x136427887dd0622 0x52c2e385cb040a 0x21600884370686 0x80431a81430935) (w 0x24ac47a8343010a 0x3002042c19b1156 0x37c1e383cd04be 0x28404a80bb13be))) (q (q (w 0x14b40de83f908d2 0x21447285470472 0xd0c0a585c7040a 0x3bc008819b1156) (w 0x50a042c22503da 0x440944095862a 0x22ac04281ed0133 0x3572042c2250336)) (q (w 0x247c47a8121040e 0x2144958801119a 0xc0c35140a19232 0x350c30187dd09b2) (w 0x18ec05088e50a8e 0x2142b989190ce6 0x66c45581ed040a 0x19ec5c440a1844a)))))))) (q (q (q (q (q (q (w 0x367c4fb884281df 0x8844f441298cf2 0x19e40948d9f0002 0x1b72000c6470106) (w 0x210c12381c1037e 0x600084370242 0x184c04288cd123e 0x4a649588f51002)) (q (w 0x4a447284a90615 0x7b410285730142 0x8940cd88ab125a 0x247c6ae80008143) (w 0x2462000c8f5119a 0x23942838caf14ce 0x2842d185cb0002 0x24ac35a80851002))) (q (q (w 0x22ac539892d044a 0x208a000c2250336 0x8942a481e10566 0x60cd88ab0002) (w 0x68c05985650e2d 0x139c27982a70052 0x130c07f8b75065e 0x4495837f11ea)) (q (w 0x243c0f488cd123e 0xa640088230232 0x1f72042c9e111c9 0x27cc496809b107a) (w 0x26e008800103ba 0x21404d85a316e9 0x26e0ee800111ea 0x26c1a1858b0129)))) (q (q (q (w 0x243c40080291256 0xdac1be87488053 0x17a458080908137 0x447a81f51912) (w 0xa445588cd123e 0x24aa014c90f1002 0x212048c8f510be 0x2004487800103ba)) (q (w 0x1f3c26f85e8810b 0x1aa4287804f0d92 0x48429085270d62 0x24ac042843703ba) (w 0x243c400800111ea 0x16a410d40298052 0x28642f8822810b 0x1a8a059c8f51256))) (q (q (w 0x1b44fb809b05e6 0x33040ec84f102c6 0x2394466891f0fba 0x2f40bf406d8242) (w 0x1b418881c901be 0x1b3436483610cc6 0x25448c849b0ce6 0x449686b50686)) (q (w 0x23d447280b31256 0x26400888011156 0x1b601488ab0166 0x6fc09e8dbd087d) (w 0x247c12388430382 0x4400812111ca 0x29cc496409991ea 0x22ac03680290132))))) (q (q (q (q (w 0x26605088f480db 0x151c4a789ef0039 0x184449c866e8143 0x8ac046c52d011a) (w 0x2e0466c801b07fa 0x24646398547184a 0xd0c04c8205012a 0x22ac495892d0d6a)) (q (w 0xa204cc02900da 0x266455809914e6 0x12ea07fc0110535 0x4433041298022) (w 0x52e00886ce8287 0x142a06fc01101bd 0x441f141558022 0x5de008897682c7))) (q (q (w 0xa2a0bfc011085d 0x442b3419b8022 0x4600880dc8347 0x3c4230803f069d) (w 0x23c0a1830d016e 0x81461285031622 0x36d43ee40dd8a8e 0x171409b83fd01ba)) (q (w 0x2e0466c80a10036 0x8e43778547184a 0x200447a8121040a 0x37601480911046) (w 0x141c6578d5d1231 0x24b406e85a30b96 0x208c10282390dde 0x264014892b0122)))) (q (q (q (w 0x23d2014c8ab00da 0xa4000892b1412 0x8a430840299002 0x14b40fb406d856a) (w 0x37600a88f48133 0x78647280291156 0x110a0d0c1a11259 0x23920f4c20b068a)) (q (w 0x4bc31540dd81ba 0x17a20c3c18b030e 0x78c47284ed0002 0x22aa0f6c1e1121e) (w 0x152c05981f78566 0x129c01442018052 0x8040f642058166 0x8040f181ac8403))) (q (q (w 0x6b60f6890f040a 0x6b40ff854900e9 0x30c203ac0b30052 0x152415941e38a92) (w 0x80601480b3035a 0x24b40a88399049d 0x19040d680290a92 0x80445588e51232)) (q (w 0x6b42a4811b00ea 0x15240fb40758052 0x46e01480b3035a 0x1d40ff86f30471) (w 0x46c1d780290166 0x544008411b835a 0x1d40ff85490236 0x4601480b3035a)))))) (q (w 0x253203ac68701fd 0x78449581a106e6 0x601481ed0002 0x440008bf70051) (w 0x8d40f882588003 0x23 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14429388853),(1,1013427576855535702),(2,548888),(3,66527433515093),(4,77077544378092645520654468),(5,900789752583348277),(6,2089081),(8,4685941425711475925000),(9,1013431426018943109),(10,869278848775790665),(11,7933000738147544768552),(12,119860593524871),(13,9798992004),(14,14631420108),(15,65289927223913072338960408),(16,802214465339529321655230955524),(17,17593863946245),(18,140203168571432),(19,436892598725247002),(21,52),(22,20771297059781849042184216233573220396),(23,1393940868756368088177501994520281703858372633),(25,7969822190145161576581),(26,48362382970945264763633768),(27,532374668976516881546184728629),(28,20771378196851228430582132252265005100),(29,8301998714000675643416),(30,13423386765),(31,986394433817002141),(32,17113751637),(33,59243748473242993550229637),(35,119688268305295010664300604),(36,572004987136647197),(38,64987142046908537987833909),(39,238718270792998917),(40,8322211925),(42,7674638256168252833927),(43,309517049934562005757802651673),(44,477434892520005685),(46,6510207008),(49,80274080735272),(50,9408879926766961360936),(51,563001636575420442),(54,8560172056894877270056),(58,1148549312122667180),(61,572010483889332265),(62,4219216620035946952770950966345769),(63,3837359656632313913361),(64,66525352763409),(66,144296839352552602434294840546661937389589),(67,262465353659971566105698443284),(68,9408875416020038393896),(70,61662633274270412191080488),(71,999917328266305673),(72,8053497885),(74,1144041313375027240),(76,7416419876731310112808),(77,14610384314609596538926),(78,84121834528808),(79,127008023060520),(80,1013428127350202518),(81,84122371432488),(83,110510650499112),(84,110511187370024),(85,2109578594771852717380714178543641),(86,7379346223155702169641),(87,47834460495901),(88,572014334193565743),(89,10469965877),(90,7969700589106730508421),(92,123155570753623),(93,118210252177540),(97,58337681405931764069900433),(98,1013422626637553797),(100,14647097636781151133702),(101,66800826099900788803485832),(102,14499438108649850052614),(103,468425493705203782),(104,127008022667304),(107,25692330236676303277309956),(108,4381515518200857953844874564861992),(110,109964116041848),(111,12953575596),(112,69825968529475),(113,8523409190180357341248),(114,37782842901499849178783769),(115,2576173062042875955559318969221148),(116,84122774044756),(117,33551491928950896100589612),(118,7896134315035445108887),(119,2576175538225186111841110736715820),(122,8456732793),(124,62870525936592130573213838),(125,860256252667011113),(126,118781573940566444449562664),(129,83571206004769),(130,66497856775238581845385356),(131,391835709247488007),(132,118207835963539),(134,1144000075715584093),(136,106115288473640),(137,53332488675345),(139,1002753497152480338513062150150),(143,382835107062423557),(145,64987142069435882510024728),(148,106115557081245),(149,549710362850833865257398116392),(150,88253540411941717050294276),(153,572025876515373109),(154,104463873523752),(157,562979093499682836),(160,689131017068421244),(161,106115355779217),(162,65289927187891973445066884),(163,69827377242135),(165,1148541612990898329),(170,1153027619828244625),(171,77077323035185857238147225),(173,900803496478842904),(174,309516445693067177671426285588),(175,9371986439720060657862),(176,37782843009586239430271001),(177,64987179291706597158600849),(183,2069018728835900686060352086122502),(185,64987179102553213584441489),(186,1144041313442390217),(187,968384434159108228),(189,69823350775840),(191,574474001590633507423075532840),(195,65288783381671362860073000),(198,15053115179580162408514),(200,986374640124461203),(201,58034195297668631068426268),(202,68725986926624),(204,563017027187785773),(205,70125113998065315597131816),(206,302088200514816231442559287346),(207,2109623158496576760461501847879684),(209,140200081981590),(210,106114751766568),(212,117660696969302),(213,1144041864204501158),(215,66498004403236016451911820),(216,8117436682278578372753),(217,477897147109520365625875038224),(220,4686036002956273950786),(222,123709689569481),(226,1040455223410811033),(227,69827377872919),(228,58337681405931762861875240),(229,4464472393944773500953),(230,7932820611758059225128),(234,66498484090637877402304657),(235,17593863929863),(241,1013428127551135879),(242,51682885550105),(243,4685896379820402974745),(244,1013428127148810393),(247,8523620411),(248,572014334193311791),(252,4686036002956273950744),(257,68010047175509187746734120),(263,106115691118616),(264,26643054691),(265,27381252195),(266,4612163453320042184729),(267,8744747588420203946132),(268,572025876515299353),(269,17614360255191490793514664174337335317),(270,2535563671553217339956758638018564),(273,1315075283132653572),(275,1008892084881104949),(276,11611185192),(277,11074052136),(279,94569074032681),(281,563017027993190445),(285,30830043577577798159613956),(286,510093261050143696299251269766),(287,77379554490087314904653977),(289,15503515688),(290,123703179010133),(293,1035923583015108649),(294,21104030036376312076124459336202666028),(295,65289927034751440615432254),(302,2150187986168168849249794175631432),(304,69827377856572),(306,1013420427614298152),(307,8301940157860208124039),(308,8265042131474853978208),(309,4685968447862754492454),(310,6789077428895189098590),(311,262470492295739760873408970758),(312,468417796855111687),(315,1148544363716395151),(316,8560118009300832550952),(323,307041168638452088749129302044),(326,53332488200209),(330,572015433302425665),(337,2231327531125035324546893402669072),(338,123709689569425),(342,45944494303102277114994712),(345,972895729965310105),(348,307040565356287043782079545372),(350,2150190455700501301704867608600596),(357,38388006958742391747002426),(362,15973802024),(363,1040455223679312073),(366,8486470648991214256169),(367,71939277558301698171461799),(369,65289115423062490273054840),(373,69825498619933),(378,486445941273518153),(381,20605184107795874617124120365495451668),(383,35738154770449),(389,1144041313375207625),(391,6161707973759518564425),(392,106114751537192),(394,15638257704),(396,128108541313065),(409,2576128491667215149109412842774553),(411,4612176957519572533273),(417,12953526312),(419,12416393256),(421,122060220711059),(424,69827377504309),(430,118210788769887),(431,117655798030431),(442,7969961797884849471620),(443,68725852823612),(448,6789077428895189098566),(449,7969961783588379484243),(451,123615875086331373792002073),(457,84122774044758),(459,314474552747736237861623201858),(464,571992890830880815),(466,127006546526383),(470,1008859097451700277),(473,53882311630898),(479,292768064666337297),(480,68727530594397),(482,563003284902903825),(484,963883583378350217),(487,37782953658532082238308398),(488,7969961801733609947176),(489,5704802357),(491,122407133819733020384477188),(496,69825498521625),(498,35738289086509),(502,8302030241950000717958),(507,97926828689894800309157892),(511,876630),(512,112163609419908),(520,32039153918680209994088487),(524,12027736546106405347334),(525,12027736550504854511622),(530,77077581330131986209357958),(534,1035945575865450695),(537,1035945575462789254),(543,32039928803546089866297350),(544,35738087759892),(545,968384433152589977),(552,68725987041312),(557,8559852246888259952665),(558,32040297616812779986280454),(566,77380661308244735986737297),(567,210471569778508172905779724294),(570,15053020595190753755202),(573,69827377766485),(575,572025879132758064),(580,1040450275607986308),(584,1040450275608043655),(586,32039854985043498058162180),(587,9408708775685859311769),(593,8117414155484079988869),(594,7969961819876021706887),(599,4612163453319907811353),(601,69827377635407),(604,1013431426018943123),(606,123155503390753),(607,69824827482185),(615,1015895),(617,109959283499049),(618,14647043593583743614985),(625,65289632116546338221596805),(628,1753212),(634,37782843009601085119152153),(642,436896998315434009),(644,127008023060646),(648,56631425884201),(651,572025876515356719),(653,68725651234869),(654,6788973842805157511255),(661,69827176153135),(662,15638011944),(670,128108608430120),(674,14647043593583743655945),(683,139653010940109),(686,101165137190952),(688,238718269719232517),(689,1459217411391135748),(693,70125113957525222973448232),(696,999920078253678749),(698,563003283292266521),(709,140203236270120),(714,2515281262251981731506388558430236),(715,1035897741337354313),(719,15503769640),(723,119687567256960416505995330),(731,8523224494210546327592),(735,569517707998534876020811677844),(746,29139474259987),(753,549493036716580914),(761,20771337609745775615891122542405337132),(762,9408879931714629525670),(767,65289927187886473873260647),(768,2150145892881844370974055009206316),(771,68010194893611054184792209),(774,963875881494577216),(778,1148541615004549240),(780,8032148671855894959514784274792489),(784,572010484694491161),(786,123159664861280),(792,68723436593172),(796,140200685805715),(831,314470321470415540720478142508),(833,8560262142083712229512),(838,131407076245678),(839,572025879400980509),(862,391859900382445593),(864,1013428127148482695),(869,9445746394416463192209),(885,68725181620297),(894,1787965337157812228),(897,1823994134176776196),(899,1842008532686258180),(901,47832312815641),(908,9371630605860602036232),(916,414377898519330841),(921,3252517),(928,1144038014772559993),(930,1769972931565568044),(931,1013427574372507676),(932,1783483730447679532),(934,1819512527466643500),(935,1842030525603495980),(939,1035951623715627110),(944,680100174420918345),(945,38387305910391853193617452),(947,2211045119104011747347490360803356),(951,65289410719603500095029393),(952,3252549),(953,8264848494286016135264),(954,3318085),(955,1013398437112283152),(958,262463238002884740209696759812),(960,14942340130748496445506),(962,14610298737421724516418),(966,1148524018992881814),(967,382843355748802585),(971,3318109),(977,140200685805718),(994,9371959419221404950654),(1005,46733271146501),(1027,3837386660635610390535),(1033,382841706414252057),(1047,122106193731489567057715232),(1052,707149264137011284),(1055,21103644578973282912289126157457293337),(1056,54432000286740),(1057,3136275284443231625238),(1060,51682885181459),(1064,10470203527),(1069,8486042753695937536022),(1071,68725181423645),(1076,85766269542453),(1088,7969822190145161560209),(1089,2150098844208105591415719610859524),(1093,70125999554385140944257157),(1095,123709890871453),(1096,68725584339004),(1101,2150098844208105591415721020260358),(1113,119860593524856),(1115,15034196175),(1117,139654017433777),(1119,84122774044792),(1127,80273342496888),(1131,69823350874141),(1137,8302030241949530955840),(1145,3837242545447534395399),(1158,130857387499591),(1163,752161617890566214),(1172,2535563671855448907461402672087084),(1176,463922444504809545),(1178,69827377741886),(1179,51682885672982),(1182,8560226109437932273797),(1183,53332152991769),(1186,4685968447862754230310),(1187,66498963579883003948712076),(1188,51682885394454),(1189,50583374045204),(1190,69827377725500),(1191,1013428127551529110),(1197,977365238222061640),(1199,977365238222078024),(1202,101709120864280),(1204,563017029335531597),(1209,60755311558116503454924933),(1210,328791911534084101),(1213,905307647540011128),(1216,262470492037476332793191841836),(1224,563000535318700052),(1227,725163659089313856),(1228,725165861937872960),(1232,382843355748802580),(1234,999920078253432979),(1237,572025878662783005),(1238,4612235514761699729416),(1241,65288783381671362859958405),(1242,414377898989232148),(1244,6510272579),(1246,69823350833184),(1247,4464440855001540362265),(1249,4686017986905208365093),(1253,563003286044147789),(1254,69825498636355),(1256,13825794191),(1257,436900846605959197),(1259,69827377856604),(1261,436895898602479645),(1262,66527366406229),(1263,118209849376915),(1264,53332488560672),(1269,127558852419759),(1271,1013430327178879126),(1274,66526292647977),(1275,1787965337627713540),(1279,436889300727308313),(1283,67623992074260),(1288,563009333223923732),(1293,382835108740366361),(1297,69825297104947),(1298,69825498521629),(1301,391835709717291015),(1303,328785314732777492),(1304,69823350931488),(1307,62870636653085369849487502),(1316,53332488224785),(1317,68727664451629),(1318,7674552683927042113669),(1326,328789163828887577),(1328,455612109564569950130793013318),(1331,69827176489054),(1335,118761685827731),(1338,139646030569559),(1341,29140346839060),(1346,69827377872990),(1347,35738288988177),(1349,65289410679057909577621637),(1351,105011884302430),(1354,5645361291824506896504),(1360,6107619353),(1362,9408911456353338753065),(1372,69827377684545),(1376,69827377872958),(1379,69827377684542),(1393,2150190453584585897409895756611588),(1396,8523620369),(1404,50583642480660),(1405,328780366661976081),(1408,53332421550112),(1409,46731391868947),(1410,468430992672219143),(1412,85771571437601),(1421,8523595835),(1423,14647097636780345917465),(1424,109958344278113),(1427,83570937307169),(1429,69823350702097),(1433,495453137709432877),(1440,382828510462550021),(1443,8523702366),(1448,328785314934104084),(1452,7969880750134456926341),(1461,3837206520499544596488),(1463,139646299021407),(1477,468430992672694351),(1479,140754602934465),(1484,563017030878896181),(1486,53332622934089),(1489,69521536635570077278847113),(1493,53332622778400),(1494,118761685827737),(1506,69825297277007),(1510,572025877857476637),(1514,563003286044188752),(1523,35738289143849),(1530,29139004497942),(1531,127008023060633),(1537,70125999545371894375547016),(1538,544758906216522944908151144581),(1540,118761685901462),(1548,53332622385169),(1552,67128163885980343808785914185186852868),(1556,69827377815614),(1558,16040902799),(1561,12886450351),(1570,436884902144081949),(1571,57179973738535),(1573,53332488675353),(1579,105007723020329),(1588,53332622876701),(1594,572025879535558743),(1598,1040435979876483207),(1600,105561505751093),(1611,69826371051545),(1614,7969862722541807911060),(1618,53332622811168),(1620,707149264137011320),(1622,238713322386694149),(1623,130857387614409),(1624,572010483352510493),(1633,178283314408939000453610389508),(1635,77077323026176458423279769),(1644,122060287959187),(1646,2150173130585465956269840052797468),(1651,35737685008413),(1663,563003286044188737),(1664,69824827506713),(1673,69827377815649),(1696,3837359658831538552840),(1697,68010268698602296885616785),(1701,3837161480654375944197),(1707,68726724976693),(1710,69827377815646),(1715,563017031013433421),(1717,1035933475532513344),(1721,106115221520534),(1729,292763115857453076),(1733,4464607518428148318249),(1736,382835107532316694),(1738,427888698072670233),(1748,510084495341827310257418862726),(1756,8523825199),(1767,127005942472854),(1771,1008885487811305545)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2533235 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2982014c1630a85 0x3fe2058673061e 0x18b4144868902fd 0x46e18a82430356) (w 0x447289030b2e 0x210a0b1c8ab125a 0x448188f5027e 0x58e40088e502c6)) (q (w 0x5fe0008a751205 0x6aa0d0c92d1aba 0x14f41a18243074a 0x6860d08918835b) (w 0x10dc48f817f04b9 0x4481850d0c26 0x5fe47a85790b12 0x78633c85bd1509))) (q (q (w 0x24b4000890302fe 0x106403788f282ff 0x24ac0bf81a083db 0x2ae4496416382c6) (w 0x24ac000890302ff 0x4844a5416382c6 0x4481880111ea 0x41af416382c6)) (q (w 0x200428288f48343 0x12aa0fbc0011206 0x2e3a063c0c70cda 0x1bbc09f89370b46) (w 0x22ac47a81f7121e 0x58c40080011206 0x23d459386bc82c7 0x2004000890302c6)))) (q (q (q (w 0x2262c5808882c7 0x240a0fbc34502c5 0x240c2d788f5126e 0x37445542018002) (w 0x7dc45540dd82c6 0x16b45ea88f483ef 0x13b40008903125a 0x58c49587a311ca)) (q (w 0x81610081371156 0x24ac35a83c10d99 0x44c0d94207925a 0x6c049805f1ae6) (w 0x276c41181fd12e6 0x18e43c688f50a1a 0x4481892b0782 0x80409b88ab02c6))) (q (q (w 0x17e103820503ee 0xf6203ac0750dd9 0x24b43788345151e 0x7f40d083610bb2) (w 0x17c495837f1046 0x1f72049c1631156 0x160400089030226 0x22dc11e859a8227)) (q (w 0x22fc0a684a3016e 0xc4c0a18d73007e 0x23d44bd81130186 0xd1431c83a7092e) (w 0xdfc41181fd0126 0x22ac2ec81631256 0xfe06e805f06c2 0x14202fc0971529))))) (q (q (q (q (w 0xfc0d088f519fe 0x58a01fc0011206 0x24e47a88e5002a 0x4481817f00a1) (w 0x60c2ae8ca88187 0xe3c1df40dd868e 0x28c3ee833d03be 0x1441b9834701ba)) (q (w 0x243c0ff80011206 0x216a06ec163007e 0x240c472850d00ca 0x208c06180dd026e) (w 0x23d404988ab0122 0x2460b183470002 0x23d40288bcd1259 0x24e41180011206))) (q (q (w 0x24401f890f04ca 0x2440b1808902c6 0x30e1f785248113 0x68c061852d00d9) (w 0x1442c681250a1a 0xd1c0548049125a 0x243c04882651046 0x44818163007e)) (q (w 0x12647a80891156 0xff41158c030119 0x2a402488bf0a5a 0xfc48780910a9a) (w 0x22aa024c163068e 0x23940b180151572 0x4481892d00a2 0x5f419e401591ea)))) (q (q (q (w 0x184407c822e80db 0x13ec13b8a4d0802 0x1842044c1ff08ee 0x6bc251803d045e) (w 0x1bb201ec2891866 0x85c044803d0d1a 0x1f7418c81ff00da 0x22ac028837305fe)) (q (w 0x5405788230296 0x448188f502c6 0xf6024803f121e 0x6ba036c0fb00a1) (w 0x5f407b81b50562 0x17b405f833d0302 0x1f74036803d0c2a 0x22ac1b981ff05fe))) (q (q (w 0x12405788230296 0x58c01f890f002a 0x448188f500a2 0x32a40be8c7c807b) (w 0x23634286ec8113 0x2fc459857100e9 0xdcc17f87dd035e 0x52c0ff88ab00a2)) (q (w 0x2bc4118163002a 0x23d401f890f0092 0x35203ac0011206 0x17f402aca3700aa) (w 0x2f40da82b10dd2 0x22404680750512 0xf417f87dd03fe 0x52c455805106e6)))))) (q (q (q (q (q (w 0x540b180af1046 0x243c000890311ea 0x15203ac049007e 0x315c03a4055817a) (w 0x52c455805106e6 0x540b180af1046 0x243c000890311ea 0x15203ac049007e)) (q (w 0x6d40d78c330562 0x92400485f480ab 0x154654812f0112 0x17242f680c5017e) (w 0x1f7403a86150b9e 0xdcc0ff803d05fe 0x2bc411814b1156 0x58c01f890f002a))) (q (q (w 0x448188f500a2 0xac46d4403d8092 0x30cc4a381af0902 0xbfc3ee84a3016e) (w 0x5240a6816d02e2 0xdcc0ff803d117e 0x2bc411814b1156 0x58c01f890f002a)) (q (w 0x448188f500a2 0x1b4374403d8092 0x58c00a814b1156 0x23d402480af1046) (w 0x17dc2f580011206 0xf601f890f007a 0x1a3461682e100d1 0x2694376805f119e)))) (q (q (q (w 0x180c27d82a5085a 0x24c202fc0b503fe 0x1a600089030b46 0x128c3768c330d19) (w 0x180c02f84fb117e 0xf40ff850d00d2 0x246417f87dd00da 0x52c455805106e6)) (q (w 0x58c00a80af1046 0x2394000890311ea 0x17e024803f121e 0xd0412582e105bd) (w 0x1d840c2808b0866 0x26442e784fb0216 0x1f7402f8573111e 0x143448c806d05fe))) (q (q (w 0x52c455837303fe 0x5447280af1046 0x1440b1803f121e 0x124000890311ea) (w 0x315c1a0405f807a 0xa944d288cf0492 0xf405a81ff0c06 0xdcc02f82ff0fba)) (q (w 0x208c0a588ab00a2 0x23d400a8163015e 0xfc48780011206 0x2431940698092) (w 0x154654812f0492 0x17242f886df017e 0x2d403486150b9e 0x1f7401e846d03fe))))) (q (q (q (q (w 0x1441b9805f05fe 0x208c0b1814b1156 0x240c47a8049015e 0xfc48780150002) (w 0x10c30784248013 0x22040d78335045a 0x5340988097016e 0xf40ff8009117e)) (q (w 0xdcc02f82ff0fba 0x208c0a588ab00a2 0x23d400a8163015e 0xfc48780011206) (w 0x1a1455240098092 0x17c004888f0b9e 0x208c0a588ab06e6 0x23d40288015015e))) (q (q (w 0x1240b180011206 0xb8a004c03f121e 0xd141338a8b1952 0x7fc4958ab91156) (w 0x153400089030126 0xfc48781630012 0x8fc4474001925a 0x56377854d02ae)) (q (w 0x185427e8599198d 0x1f7200ac54d002a 0x54455837305fe 0x124059892b0002) (w 0x240b1803f121e 0x32a406980ca807b 0x61427188be8087 0x7fc2a6888f0086)))) (q (q (q (w 0x3da021c0a50a06 0x2fc1fc80c700fa 0x2940218d430c2a 0x7fc00a803d0a06) (w 0x242a680490166 0x401f890f02c6 0x2604c80de8003 0x5618880a70336)) (q (w 0x226a01ec19b0fc1 0x14c1fb403f8a2e 0x1261508b328087 0x14633c85b10dad) (w 0x17e08d83430129 0x1a621b83e1123a 0x1b645780e5125d 0xf8449388d500d2))) (q (q (w 0x1fc0428afa80d3 0x1f8460c81f3078a 0x15d4378882702aa 0x10dc5908343125e) (w 0x1b446a80010c7a 0x18f459083e111aa 0x1a6000843700d2 0x5a2036c43700bd)) (q (w 0x43c3a484d513ee 0xf941b182f1023a 0xe6451889bd010e 0x1f645e890b00eb) (w 0x1a403688a31226 0x242403688a3097a 0x36541cb406d80d2 0x30a46ae80ff00ff))))))) (q (q (q (q (q (q (w 0x24440008643117a 0x1f4042c8a30686 0x244c036808503b6 0x83c19d406980d2) (w 0x1a412189650fda 0x1ff400287fb052a 0x1b603488050ff2 0x1ff457481ef0545)) (q (w 0x1b405882950ce6 0x1ff43fc880509da 0x10dc034800502b6 0x12dc2ca40698002) (w 0x350409081190ab2 0x19245a88bab13c2 0x27fc041843709a6 0x13447c406d8002))) (q (q (w 0x774036407d8002 0x10dc59084d300ae 0x15e00080690c92 0x1aec02789f70c31) (w 0x1b6c5118b1b0cf2 0x1b60df81c10dba 0x46451740859086 0x23602b89108113)) (q (w 0x2ac09e867902dd 0x4842948091838e 0x134c041816916a2 0x24e0008649086e) (w 0x84c23a83250bc5 0x12fc5158387033e 0x2d44087809311f6 0x26b421b84d3195a)))) (q (q (q (w 0x242c32480830d6a 0x10c12b40938002 0x1d3419387750e06 0x134c324851b0d9a) (w 0x14aa021c001086e 0x21204ac2ed16d6 0x216000843709a6 0x24e485809311da)) (q (w 0x86c66e84b30395 0x48408780430ab2 0x10dc2698cad16a2 0x70c35a80010106) (w 0x2540498c291aba 0x1ad452589ad0112 0x15c489890b011a 0x403486490106))) (q (q (w 0x17ca046c80300af 0x16d40f78b9d1396 0x23435a8a4b00a2 0x13b43fe843709a6) (w 0x1a43fc880500f6 0x400680570002 0x15e02f891a80a3 0x15c034c0e31149)) (q (w 0x23e202bc051086e 0x484043407b80ea 0x15a03dc05700f6 0x2414468807b03b6) (w 0x210c0368b5080af 0x1ee26988f70242 0xffc02b8437125e 0x15143a440578002))))) (q (q (q (q (w 0x21e318816b02ca 0x484046c05f11dd 0x10dc0348db9010e 0x15c35a8a4b00a2) (w 0x25e1e988b48127 0x15c04b80e50125 0x116c02f80688127 0x24c48e88f9062a)) (q (w 0x24e0288057086e 0x1d4c183847f005d 0x190c090863101fa 0x23400086b51496) (w 0x10dc03481d91b72 0x1ad40288093012e 0xbe04981db00ae 0xc5422d805f115d))) (q (q (w 0x10dc017891d11f2 0xc5422d402f80ae 0x23f447580031142 0x15c0008051005e) (w 0x48404888f8805f 0x134c3218b5102d2 0x23604184370002 0x164412b83250765)) (q (w 0x1bf43cb83f700a6 0x1d243a687710422 0x10dc00084d30c86 0xd6a029c10f0106) (w 0xc6c58d839b0376 0x10a048c6b506d6 0x20c4d68a4b00a6 0x24408780010c86)))) (q (q (q (w 0x214036897502ce 0x176435a8089012a 0x4269864300a2 0x27da021c083086e) (w 0x4f43a4845d1a96 0x311c4fb85a680a7 0xbb44df8a5d0442 0x7040db806700a6)) (q (w 0x484375813b0c62 0x23402188f90e32 0x426980570c86 0xffc0178083086e) (w 0x1e408b8c20805f 0x2fd40b58139027a 0x1e444140438232 0xcc2029c16b00e2))) (q (q (w 0x15e0008a7b1386 0x186c21e821b02d5 0x36e427286a70d76 0x19cc00086430162) (w 0x39c090805280db 0x1d4339804311ee 0x48447b404380da 0x10c024805700a7)) (q (w 0x38433980010c86 0x10e01780010c86 0xc6c30d84110c39 0x1b6073832b0d5e) (w 0xcac3c087650709 0x137427286ab0d76 0x1b414080b11b72 0x1d600086730c86)))))) (q (q (q (q (q (w 0x1d4024c04900ad 0x14c33980010c86 0x38402181db03a6 0x24bc01780010c86) (w 0x357403f8c288087 0x432180e100a7 0x2f419b803480af 0x21c33b8d730446)) (q (w 0xd0c09b806b0c86 0x4e403887030e6e 0x40b5807902ca 0x199c17a804680e3) (w 0x217c413807106fa 0x1e44fb820d11f2 0x2bec0b581650fc2 0x235407288af0c86))) (q (q (w 0x48447c40478002 0x176402b804700e3 0x1f6c0168526808f 0xe419b822307e6) (w 0x1d143998753060e 0x431886430e92 0x18c08281b08073 0x198c50880350ae6)) (q (w 0x37c05e82290582 0xb0c33b81290392 0x292a01ac3430622 0xe4031c37d140e) (w 0x1f8441388f9006a 0x76c0ec81d3115e 0x2354038804703a2 0x1442ec804300ae)))) (q (q (q (w 0xd601780010c86 0x12201cc0e71135 0x1ec00040438ce6 0x11e01a892f086e) (w 0x10dc269864300a5 0xbb401640498002 0x574033843f1302 0x6dc09e88f90dd6)) (q (w 0x18c40b382bd0382 0x124038813b16a2 0xd42698083008e 0x190c02885d9086e) (w 0x341ff802f0002 0x2c47c402f8002 0x43218007086e 0x10dc005402f805e))) (q (q (w 0x4006802e806b 0x5ac0a38166805f 0x10dc369805e808f 0x2012024c02f0ff6) (w 0xbc0008049001a 0x14601788028093 0x1fb4006880506a2 0x126000802f0092)) (q (w 0x1d8a029c6a905f5 0x30a402bcd671496 0x140288d5d0d6a 0x19cc21b815b0ffa) (w 0xbc000800d100a 0x2be44c040498092 0x634542867901de 0x672033c6310e9e))))) (q (q (q (q (w 0x24d412685c30636 0x3bc54240718d6a 0x1464038839b0ec6 0x292c4a682611122) (w 0x180435940718d6a 0xc8c064821104e2 0x19c038836b0136 0x1bac35a8a4b1b72)) (q (w 0x201402887f500e3 0x10dc0ad8005001a 0xbc02480010ffa 0x30a402b8d5c8093) (w 0x3440286b50ce6 0x1ff421b815b000a 0x1440008049005e 0x242400b88fc805f))) (q (q (w 0x5c47540498002 0x241a028c00111da 0x3447c8913009a 0x3448e40578002) (w 0x196463a890a80eb 0x355c3b3851a80f3 0x1fe4e688bc80f7 0x244a041c00d115d)) (q (w 0x13d46254085801a 0x21e48a88c11212 0x2c6c1bb85c300f5 0x34493407b86d6) (w 0x23600688d48113 0x2c12049ca7b050d 0x25644d832b0d5e 0x35ca052c0050529)))) (q (q (q (w 0x27c47d40ab82a6 0xda419540af91ba 0x17c44e40b18636 0x246c04f88e680bf) (w 0x2ce2678905005e 0x2362010c1010041 0x191400040b7809a 0x30e0ed883e817b)) (q (w 0x175403b806f0475 0xbe4322825b04aa 0x31610f827d0002 0x1e140c7839d004d) (w 0x2c0465287270e92 0x40c5818b1f03de 0x2344006862116de 0x447b80f51246))) (q (q (w 0x24442a3815e804f 0x4210800d004e 0x2cc01788e71236 0x9e05988d1018a) (w 0x2ce4098d830185 0x1b2013c02709d1 0x19cc00086370086 0x2de05b800080db)) (q (w 0x48406b812d1435 0x47c58187030e6e 0x30e090816b03ae 0xc6c04940c583a6) (w 0x13c3ed801104b6 0x48431f80770442 0x1dd42b140118002 0xa1c3a689b50f1e)))))))) (q (q (q (q (q (q (q (w 0x35c50d40938242 0x4090863f100e 0x8d41ce8944818f 0x30a064c63f0d02) (w 0x3447c40cb83b6 0xbc08180c281a7 0x9aa06ac8d111ee 0x24a06bc681046a)) (q (w 0x79c06b80c7043e 0x1884369801116de 0x4600089230c7e 0x1dd41eb80210e05) (w 0x36445a0882f03ae 0x48406a801103ea 0x2344013802f11ee 0x10c01c40119246))) (q (q (w 0x234406240218ce6 0xe7415c86dc8073 0xe0c036852103e2 0x234401c86370ce6) (w 0x13a42a381211246 0x32c000891111ce 0x74c58f403991a2 0x248c46880b10e92)) (q (w 0x2540b3406d8242 0x1b401080e700de 0x18fc09086730086 0x2cc46889230002) (w 0x23dc09080390192 0xbc01380010022 0x407a892311a2 0x65422889808023)))) (q (q (q (w 0x1746dc83ff1496 0x1ad404b81dd03de 0x1e410a40218022 0x17640178021004f) (w 0x3447440218022 0x10e00688268073 0x27c02ec00d120d 0x84017803900ea)) (q (w 0x162c493406d8002 0xbc10a80871902 0x8403680110bb2 0xebc64082148043) (w 0x44689802080db 0xffc25780d28127 0x24e00880930002 0x1582013c5d9004d))) (q (q (w 0xe7c0e740959292 0x330c06680db0ed2 0x59420a88490bce 0xa1414181690046) (w 0x77449f89b90b5e 0x24c0138215027e 0x1b401780110042 0x86008802f0126)) (q (w 0x8e369805f11bd 0x2422013c0850001 0x6b447e405f815e 0x24e04f88ee80db) (w 0x1b4c049806d1141 0x1f6429680148127 0x122200ac343103a 0xb5c210888b14de))))) (q (q (q (q (w 0x1b42a380150a7a 0x1b403488a080db 0x24c42f80c303b2 0x84008805f0046) (w 0x8e01780970da6 0x292c070876314cd 0x19cc31b8c291ace 0x8c02fc6b50002)) (q (w 0x34c00040238022 0xc44053800880d3 0x14b40ec87e1007a 0x10442f80430186) (w 0x234008834300d2 0x20c000802f0072 0x261ff80010046 0x561a185b70029))) (q (q (w 0x76400a82d51149 0x105402581690016 0x19c40cc874d0e06 0xe745a381e5012a) (w 0x1ac41f385150736 0x340456385c1192e 0x4385813f0d6a 0x9c12280d28017)) (q (w 0x44004800b0002 0x86400840098042 0x4069800b8012 0x1df41de40158242) (w 0xdcc0b280630fb6 0x23400688f903b6 0x2400a800b0112 0x23ba004c0110002)))) (q (q (q (w 0x2282005c05f02ea 0x1b4c00540038006 0x410c80030a8e 0x16241eb400b91e2) (w 0x1d34033807700de 0xffc00acdb9008e 0x4841e980630c62 0x4435a80090016)) (q (w 0x18c31880148017 0x238445888d90242 0x1ad4004802f0016 0x32bc484400b8022) (w 0x2a1200ac6710cfe 0x162400a8ac10666 0x170c5e240158af2 0x1994110850f092a))) (q (q (w 0x275c39485210a4e 0x4840318631002a 0xffc04b88fb11da 0xbc04b83ff02c2) (w 0x56008800b0012 0x22c4010c16111b9 0xbc005801511c2 0xfa005c0090022)) (q (w 0xc9c083401586e6 0x1dfc37e81ed04c2 0x25428a81e5079e 0x2a8403d874f0e92) (w 0x1c2c09f8d010b82 0x292c0f0805f1b72 0x1ad404b88f10c8a 0xbc00082450bb2)))))) (q (q (q (q (q (w 0x8e00580090022 0x14cc338890d010d 0x4fc2e08c9700be 0x1e403f802100f2) (w 0x44017800b0046 0x104c6c5400b8012 0x125407586af08de 0x2684448832b0b12)) (q (w 0x18c403189b50fb6 0xb410e40218002 0x27dc38c806f04a6 0x8431880630136) (w 0x13c044808d00ea 0x3447c8121065a 0x1914005802f0022 0x2102011c0010012))) (q (q (w 0x19141768511005a 0x2e2c34e40278002 0xcdc2bc892901d6 0x1ac4190852112d2) (w 0x9c01186ab0d5e 0x23404480750042 0x23e4090863100c6 0x1914005802f001a)) (q (w 0x5d400080110012 0xe400687410a8e 0x86000802f0016 0x4046808902c1) (w 0x440008021010a 0x26d2004c00b0012 0x69404c400b8b06 0x1fec02f88028023)))) (q (q (q (w 0x1fcc04f87f68043 0x1ff4010802f0012 0x24000800d100a 0x84294803a8043) (w 0xbc00487f30002 0x2012010c0090ff2 0x1400687f50372 0x401080090ffa)) (q (w 0x1fea010c0091006 0x1ff40ba802380be 0x34402802f0fe6 0x151c40180010012) (w 0x2401787f30ff2 0xbc3f980010076 0x6a013c0090ff2 0xab41a5808f127a))) (q (q (w 0x19c4263824909a2 0x192c65785090616 0x9c01787f30842 0x43228009001a) (w 0x20143fe80230042 0x200c0048001001a 0x1fd2011c0090fee 0x84004802313ea)) (q (w 0x22ec13c40098002 0x133446d80a9001a 0x90c16a859f01a2 0x8600483470002) (w 0x8e05081bd0d05 0x1d41cc81331235 0x2744d940278002 0x241a381870726))))) (q (q (q (q (w 0xbe0688008805b 0x1a2421b80ed1b9d 0xb542cf80210356 0xc5400483470486) (w 0x192010c8fd0da6 0x8402e4039868e 0xbe01780218002 0x5442218ba307a1)) (q (w 0x242a4820b0222 0x840178027114a 0x189406889088043 0x9e2010c0090042) (w 0x6ac26683c913d6 0xd1c12182d50b3e 0x15aa013c039062a 0xb5426680271176))) (q (q (w 0x242cf83470486 0x9e000800d062a 0x2e43ab80210a52 0x2400080210a52) (w 0xe65fb8016805f 0xee004815903f1 0xf600481fd0059 0x184c0178039004d)) (q (w 0x2472013c0090002 0x9c01288f913ba 0xec47740398002 0xe40138915005e) (w 0xd1c2e0851c805f 0x4004802f0072 0x8cc3a7402f899e 0xe64518818d0122)))) (q (q (q (w 0x1ad40048159000a 0x162447f803986e6 0x23ac1b985170d9a 0xbc01289070d6a) (w 0x23f46ae8001004e 0x40138025120e 0x11ec483403b805e 0xc0048625007f)) (q (w 0x23ac00080250076 0xe2748027005e 0x12641cc80391269 0x1ad41b98b99129a) (w 0x5640028192804b 0x274c44f402f8012 0xffc2da802f1962 0x2a41e881d10a52))) (q (q (w 0xe600180090a96 0x4bc09881771759 0xd1c2a580a90312 0x2cac3bb403b82a2) (w 0xf440e8881b101e 0xec01c854b0152 0x245a020c0090006 0x7c53789df0806)) (q (w 0x2a40c4885102b2 0x19cc0a883470a96 0x2401d80390042 0x362023c0030a52) (w 0x2a421b804716b2 0xd1c45189ef037a 0x54401d80390a96 0x10446b80030012))))))) (q (q (q (q (q (q (w 0xc00b80008073 0x9b4201835c8083 0x240a883470702 0x14a401c80410042) (w 0x235c40d40398006 0x9c5d140479146 0x12e001800902a2 0x1524016c1ff0059)) (q (w 0x401d8041010a 0x13e00185290012 0x2143f085490405 0xe3c1de8c4503d6) (w 0x13c0218371067a 0x400680390106 0xc0048151068e 0x257c01688dc8073))) (q (q (w 0xec02080210c7a 0xc29480090002 0x32c46b5402d8072 0xffc0138001005e) (w 0xe4001802d0a52 0xbc31b8020805f 0xe400185290002 0x18d40548022805f)) (q (w 0xc004815113de 0x12402082688047 0x2400085490a96 0xe40018529004e) (w 0x244c085800a8077 0x8c1b8818911f2 0x20c09180430152 0xe4016803b005e)))) (q (q (q (w 0xd1c000800d02b2 0x2e001800902a2 0x23da011c5ff1039 0x8c4e988ef1aba) (w 0xd1c3b78b090b6a 0xc294803d02a2 0x5c0058009004e 0x82011c0030002)) (q (w 0xd1c29480230bfe 0x86001800902a2 0x82c1e880a90095 0x8e00580030012) (w 0x4343f08b091491 0x240a883470ede 0x244c0058529007a 0xc00680230042))) (q (q (w 0x8448980170002 0x4001800d0046 0x2b0402986d88043 0x4d40e6838f0216) (w 0x564002819703fa 0x170c339805107fe 0x15c0a8826d0b76 0x9c1a385290092)) (q (w 0x42a580170016 0x2400180210a92 0x15242948051044e 0xc010854b002e) (w 0x4aa016c0010012 0x168c01680a31bae 0x5c46e805704da 0x842a4854b0092))))) (q (q (q (q (w 0xd1c00080270a52 0x86001800902a2 0xd1c05480111ae5 0x2c001800902a2) (w 0x12400b82688017 0x14a401380010016 0x8a005c0210006 0x24001800b0a92)) (q (w 0x240ac80a48007 0x1f2a005c52907fe 0x31a44078ae90052 0x227c00481510b6a) (w 0xa5444f400b8016 0x140058011809a 0x14a41ff800902b2 0xa43eb400b8002))) (q (q (w 0x5441cc8047150e 0x2c45180030012 0x644213801c802f 0x15041ba855714de) (w 0x340c285bf0116 0x7ec0a880b50002 0x124448440218012 0x1f5c0108773049e)) (q (w 0x5441cc8047150e 0x5c45180030012 0xba41d0400b8016 0x16447c40178006) (w 0x14a4006891307fe 0x400580830002 0x56400280108017 0x242a5805707fe)))) (q (q (q (w 0x46000800b0a52 0xc294817b00ad 0x8e1d688a28043 0x1d3c51183f10319) (w 0x8c00b832b1342 0x56400284411b06 0x23b44af800307fe 0x15c00888a30732)) (q (w 0x14a4004800b0a96 0x9bc067851e8047 0x16ec0c686a90836 0x1dfc36e86d90b86) (w 0x1cc22e870705a2 0xc9c12a825b15c6 0x141b78363076e 0xc1ff800902b2))) (q (q (w 0x2f9c09381150732 0x15c1cc80230042 0x257c45180030a96 0x2c00888ed0a52) (w 0x75400e400b8012 0x240ff85490c0e 0x86379860a8023 0x3405081bd0b32)) (q (w 0x40ff854913de 0x8e005800902a2 0x50400881c50971 0xe6454387df0b7e) (w 0x5440c289ef0006 0xd8400481ff0a92 0xc04001402786e6 0x8c01383990776)))))) (q (q (q (q (q (w 0xdcc07a40238016 0xbfc3f040278002 0x4006800302e6 0x8c0048151004e) (w 0x12e405f80548053 0x22c0e2801f003a 0x1f843e280b50b7e 0x564013802905fe)) (q (w 0x27bc000800d0006 0x7fc2a48151030a 0x7e01180090016 0x1f7c011c6f30d95) (w 0x340018399150e 0x53c4f780190002 0x5400481e30a92 0x5640028d8307fe))) (q (q (w 0x11408585290006 0x4bc098801b0016 0xa00ac009003e 0x8c3f0402785fe) (w 0x3407a8373004e 0x27bc00c8001002a 0x2c0f18549029e 0x7c09781310036)) (q (w 0x9441240158012 0x54434801711ae 0x10a00bc52907fe 0x4001801719ce) (w 0x16c2a14015802a 0x15242ec8999030a 0x3024009401782a2 0x17644cc8549180a)))) (q (q (q (w 0x240a880150016 0x6f41f680208027 0x6c0568a6f129e 0x27bc000800d0006) (w 0x240a88549030a 0x4e1b08012803f 0x336400885cb11c5 0x5c009801b003e)) (q (w 0x5442a489ef06c2 0x2c00485d91332 0x5c0054013802a 0x251a00bc0150012) (w 0x152007c00f0062 0xa940088607034e 0x3c00d801f0212 0x4c3668573002e))) (q (q (w 0x3445788ad0d6a 0x15240c289ef0002 0x242ec899902a2 0x2a007c00b002a) (w 0xa008c0090d82 0x150a009c0010102 0xa9405f80f100c2 0x4444e80130f96)) (q (w 0x78c00c814502f2 0x17644cc815113de 0x6c0058549002a 0x240078131025e) (w 0x203c42f889e8017 0x5445680150016 0x2c05e80028017 0x23bc175881c8017))))) (q (q (q (q (w 0xd1415985ff1212 0x240a8800b0a96 0x2c0f48008801f 0x43414687e08023) (w 0x3400789130086 0xd143b782b30002 0x240a8800b0a96 0x19140048bf70022)) (q (w 0x205a007c0010006 0x16d45128b9d006e 0x3403e80b7009a 0x2444008c00f0002) (w 0x1b7434b82588027 0x168c118838f0892 0x33644ef80bb0806 0x239c035801b14de))) (q (q (w 0x1524019818b094a 0xc07a80130416 0x2c1a2800f0002 0x1c2009c00902a2) (w 0x244c46e88ed00be 0xc0048159000a 0xffc0078001001a 0x4600880130a52)) (q (w 0x274400e80c101e5 0x2ac4ef84270626 0x6c1528a6f05ba 0xcc0c584a5015a) (w 0x44105854913de 0x2c1a2800f0006 0xc322800902a2 0x3e482800b8002)))) (q (q (q (w 0x1894006803f11d5 0x2c00780090002 0x1d0428b80248023 0x6a44508373001a) (w 0x23fc00080110bb2 0x23da007c00f0016 0x46000800f000e 0x1c00688f91572)) (q (w 0x1f4a009c001001e 0x1bc440b815515d2 0x3447c85d91356 0x18341a2800f000e) (w 0x24000800b0026 0x3a464e40158022 0x5e1a28a8b1072 0x170458d82cb1509))) (q (q (w 0x1a3c0048159000a 0x1ad41bf86cd0afa 0x3c003800d11f2 0x5c3a380110002) (w 0xd1446c895b04ce 0x265c00586250c1a 0x1c0098009002a 0x23e401a8001001e)) (q (w 0x40078007001a 0xac00180010c8a 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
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
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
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
  have good : Claims4 f s2533235 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3937 u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,Z817,(R Z1760 u106 106),Z2482⟩,⟨⟨Z160,(R Z4036 u90 90),Z160,Z160⟩,(R u21 Z1050 21),(R u101 Z1895 101),Z2824⟩,⟨⟨(R u1 Z421 1),Z4128,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u56 Z1200 56),Z2052,Z3323⟩,⟨Z611,Z1520,Z2341,Z3661⟩⟩,⟨⟨⟨Z35,Z3956,Z35,Z35⟩,Z897,Z1799,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z183,Z4069,Z183,Z183⟩,(R u21 Z1078 21),(R u101 Z1934 101),(R (R u56 Z2882 56) u184 184)⟩,⟨⟨Z475,(R Z4157 u124 124),Z475,Z475⟩,Z1293,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3417⟩,⟨Z690,(R u91 Z1580 91),(R (R Z2381 u106 106) u126 126),Z3769⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3995 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u91 Z970 91),Z1831,Z2657⟩,⟨⟨Z289,Z4089,Z289,Z289⟩,Z1128,(R Z1983 u167 167),Z3129⟩,⟨Z521,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z2219 u105 105) u123 123),Z3505⟩,⟨(R u15 Z731 15),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u15 Z2401 15),Z3896⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4016,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1020,Z1866,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z372,Z4108,Z372,Z372⟩,(R u85 Z1168 85),(R u56 Z2021 56),Z3246⟩,⟨Z576,Z1500,(R u37 Z2287 37),Z3601⟩,⟨(R u15 Z786 15),Z1659,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3942,(R u1 Z11 1),(R u1 Z11 1)⟩,Z821,Z1772,Z2486⟩,⟨⟨Z164,(R Z4040 u90 90),Z164,Z164⟩,(R u85 Z1060 85),(R u101 (R Z1904 u69 69) 101),Z2851⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4134,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1213,(R Z2060 u120 120),Z3328⟩,⟨Z615,Z1540,Z2346,Z3668⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3981,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u114 Z922 114),Z1809,Z2639⟩,⟨⟨Z187,Z4074,Z187,Z187⟩,(R u21 Z1083 21),(R u101 Z1941 101),(R u57 Z2924 57)⟩,⟨⟨Z480,Z4161,Z480,Z480⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2170,Z3449⟩,⟨Z714,Z1588,(R u15 Z2386 15),Z3816⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3999,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u91 Z982 91),(R (R Z1843 u44 44) u164 164),Z2667⟩,⟨⟨(R Z296 u69 69),Z4093,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1132 21),(R u101 Z1988 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u91 Z541 91),Z1437,Z2256,Z3521⟩,⟨(R (R u15 Z745 15) u143 143),Z1637,Z2411,(R Z3901 u90 90)⟩⟩,⟨⟨⟨Z139,Z4021,Z139,Z139⟩,Z1025,Z1870,(R u56 Z2769 56)⟩,⟨⟨(R Z378 u136 136),Z4113,(R Z378 u136 136),(R Z378 u136 136)⟩,Z1187,Z2026,(R (R Z3260 u123 123) u125 125)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1506,(R Z2299 u173 173),Z3608⟩,⟨Z790,(R u37 (R u1 Z1678 1) 37),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3947,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 (R u1 Z836 1) 21),Z1782,(R u114 (R Z2590 u113 113) 114)⟩,⟨⟨Z175,(R Z4045 u90 90),Z175,Z175⟩,(R u85 Z1065 85),(R u37 Z1908 37),(R u56 Z2860 56)⟩,⟨⟨Z463,(R Z4139 u126 126),Z463,Z463⟩,Z1220,(R u57 Z2074 57),Z3357⟩,⟨Z651,(R u15 Z1556 15),Z2351,Z3696⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3987,(R u65 Z62 65),(R u65 Z62 65)⟩,Z936,Z1814,(R Z2645 u123 123)⟩,⟨⟨(R Z269 u5 5),Z4079,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u85 Z1104 85),(R u37 Z1960 37),(R u57 Z2928 57)⟩,⟨Z496,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3489⟩,⟨Z721,Z1608,Z2390,Z3824⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4006,(R u1 Z103 1),(R u1 Z103 1)⟩,Z995,Z1848,(R u114 Z2689 114)⟩,⟨⟨(R Z323 u5 5),(R Z4099 u126 126),(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1142 21),(R u101 Z1998 101),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u91 Z548 91),(R u21 Z1455 21),(R (R Z2272 u106 106) u124 124),Z3545⟩,⟨Z777,Z1650,Z2420,Z3906⟩⟩,⟨⟨⟨Z150,Z4025,Z150,Z150⟩,Z1036,(R u37 Z1879 37),Z2806⟩,⟨⟨Z401,(R Z4118 u106 106),Z401,Z401⟩,(R u56 Z1191 56),(R u56 Z2030 56),(R (R (R Z3311 u120 120) u124 124) u126 126)⟩,⟨Z600,Z1512,(R (R Z2325 u105 105) u125 125),Z3635⟩,⟨Z794,Z1723,Z2469,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3951,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 (R u65 Z862 65) 85),Z1788,Z2613⟩,⟨⟨Z179,Z4065,Z179,Z179⟩,(R u85 Z1073 85),(R u37 Z1913 37),(R u56 Z2872 56)⟩,⟨⟨Z471,(R Z4151 u124 124),Z471,Z471⟩,(R Z1231 u120 120),Z2124,Z3384⟩,⟨Z677,(R u15 Z1563 15),Z2370,Z3749⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3991,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z957 u27 27),Z1819,(R u56 Z2653 56)⟩,⟨⟨Z285,Z4083,Z285,Z285⟩,(R u85 Z1108 85),(R u37 Z1970 37),(R u57 Z3112 57)⟩,⟨(R u15 Z513 15),(R u91 (R Z1388 u89 89) 91),Z2205,Z3496⟩,⟨(R u15 Z727 15),(R (R Z1627 u28 28) u160 160),(R u15 Z2395 15),Z3870⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4012 u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1014 u28 28) u148 148),Z1857,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z359,(R Z4103 u106 106),Z359,Z359⟩,(R u85 Z1158 85),Z2011,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z565,(R u21 Z1467 21),(R u37 Z2278 37),Z3557⟩,⟨(R u15 Z782 15),Z1655,Z2435,Z3911⟩⟩,⟨⟨⟨Z156,(R Z4031 u124 124),Z156,Z156⟩,Z1040,(R u101 Z1890 101),(R u56 Z2814 56)⟩,⟨⟨Z406,(R Z4123 u106 106),Z406,Z406⟩,(R u56 Z1195 56),Z2044,Z3318⟩,⟨Z605,Z1516,Z2335,Z3644⟩,⟨Z803,(R u114 Z1750 114),Z2475,Z3931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3938 u126 126),(R u1 Z5 1),(R u1 Z5 1)⟩,Z818,Z1765,Z2483⟩,⟨⟨Z161,(R Z4037 u90 90),Z161,Z161⟩,(R u21 Z1052 21),(R u101 Z1896 101),Z2832⟩,⟨⟨(R u65 Z434 65),(R Z4130 u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u56 Z1201 56),Z2055,Z3325⟩,⟨Z612,Z1521,Z2342,Z3663⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3958 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z906 u50 50),Z1800,Z2626⟩,⟨⟨Z184,Z4070,Z184,Z184⟩,(R u21 Z1080 21),(R u101 Z1936 101),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨⟨Z477,(R Z4158 u126 126),Z477,Z477⟩,Z1294,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3420⟩,⟨(R Z694 u142 142),Z1583,Z2382,Z3773⟩⟩,⟨⟨⟨Z87,(R Z3996 u106 106),Z87,Z87⟩,(R u91 Z971 91),Z1834,(R u56 Z2664 56)⟩,⟨⟨Z290,Z4090,Z290,Z290⟩,Z1129,(R u101 Z1985 101),Z3167⟩,⟨(R u15 Z525 15),(R u91 Z1425 91),(R (R Z2220 u105 105) u123 123),Z3506⟩,⟨(R u15 Z734 15),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u15 Z2402 15),Z3898⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4017 u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1021,Z1867,Z2753⟩,⟨⟨(R Z374 u136 136),Z4109,(R Z374 u136 136),(R Z374 u136 136)⟩,(R u85 Z1170 85),Z2022,Z3257⟩,⟨(R (R Z587 u44 44) u140 140),Z1501,(R u37 Z2290 37),Z3602⟩,⟨(R u15 Z787 15),(R u37 (R u1 Z1666 1) 37),(R (R Z2457 u44 44) u176 176),Z3918⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3943,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z822,Z1773,Z2487⟩,⟨⟨Z172,(R Z4041 u90 90),Z172,Z172⟩,(R u85 Z1061 85),Z1905,(R Z2853 u120 120)⟩,⟨⟨Z459,Z4135,Z459,Z459⟩,Z1214,(R Z2061 u120 120),Z3351⟩,⟨Z616,(R (R Z1548 u90 90) u126 126),Z2347,Z3670⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3982,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u114 Z925 114),Z1811,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z189,(R Z4076 u124 124),Z189,Z189⟩,(R u21 Z1085 21),Z1957,(R u57 Z2925 57)⟩,⟨⟨Z481,(R (R Z4165 u124 124) u126 126),Z481,Z481⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2188,Z3471⟩,⟨Z715,(R u91 Z1592 91),Z2387,Z3817⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4000,(R u1 Z92 1),(R u1 Z92 1)⟩,Z985,(R (R Z1844 u44 44) u164 164),(R u114 Z2676 114)⟩,⟨⟨(R Z298 u69 69),Z4094,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1133 21),(R u101 Z1995 101),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z542,(R (R Z1446 u90 90) u124 124),Z2258,Z3522⟩,⟨(R (R u15 Z746 15) u143 143),Z1640,Z2413,Z3903⟩⟩,⟨⟨⟨Z141,Z4022,Z141,Z141⟩,Z1026,(R u37 Z1873 37),(R Z2778 u50 50)⟩,⟨⟨Z395,(R Z4114 u106 106),Z395,Z395⟩,Z1188,(R u56 Z2027 56),(R Z3261 u125 125)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1507,(R u101 Z2304 101),Z3609⟩,⟨Z791,(R u101 (R u65 Z1692 65) 101),Z2462,(R Z3923 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3948,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 (R u1 Z842 1) 21),Z1784,Z2594⟩,⟨⟨Z176,(R (R Z4047 u90 90) u124 124),Z176,Z176⟩,(R u85 Z1066 85),(R u37 Z1910 37),(R u56 Z2862 56)⟩,⟨⟨Z466,Z4140,Z466,Z466⟩,Z1222,(R u57 Z2076 57),Z3375⟩,⟨Z654,Z1557,Z2353,Z3742⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3988,(R u65 Z63 65),(R u65 Z63 65)⟩,Z942,Z1815,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z270 u5 5),Z4080,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1105 85),(R u37 Z1961 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R (R Z509 u90 90) u106 106),(R u91 Z1373 91),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3491⟩,⟨Z722,Z1609,(R u15 Z2391 15),Z3854⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4007,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1001,Z1849,(R (R Z2698 u120 120) u124 124)⟩,⟨⟨Z333,(R Z4100 u126 126),Z333,Z333⟩,(R u21 Z1144 21),(R u101 Z1999 101),Z3211⟩,⟨(R u91 Z554 91),(R u21 Z1456 21),(R (R Z2273 u106 106) u124 124),Z3546⟩,⟨(R u15 Z778 15),Z1651,Z2425,(R Z3907 u106 106)⟩⟩,⟨⟨⟨Z151,Z4027,Z151,Z151⟩,Z1037,(R u37 Z1885 37),(R u56 Z2811 56)⟩,⟨⟨Z403,(R Z4119 u106 106),Z403,Z403⟩,(R u56 Z1192 56),(R u56 Z2031 56),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩,⟨Z601,Z1513,Z2329,Z3637⟩,⟨Z795,Z1727,Z2471,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3952,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 (R u65 Z868 65) 85),Z1791,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z180,Z4066,Z180,Z180⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1914 37),(R u56 Z2875 56)⟩,⟨⟨Z472,(R Z4152 u126 126),Z472,Z472⟩,(R u57 Z1242 57),Z2126,Z3385⟩,⟨Z678,(R u15 Z1569 15),(R (R Z2376 u106 106) u126 126),Z3752⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3992,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z962 u27 27),Z1822,(R u56 Z2654 56)⟩,⟨⟨Z286,Z4084,Z286,Z286⟩,(R u85 Z1109 85),(R u37 Z1971 37),(R u57 Z3117 57)⟩,⟨Z516,(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2214,Z3498⟩,⟨(R u15 Z728 15),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u15 Z2398 15),Z3871⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4013 u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1015 u28 28) u148 148),Z1859,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z360,Z4104,Z360,Z360⟩,(R u85 Z1159 85),Z2016,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z566,(R Z1470 u157 157),(R u37 Z2281 37),Z3559⟩,⟨(R u15 Z783 15),Z1656,Z2437,Z3913⟩⟩,⟨⟨⟨Z157,(R Z4032 u126 126),Z157,Z157⟩,Z1041,(R u101 Z1891 101),(R u56 Z2815 56)⟩,⟨⟨(R u1 Z408 1),Z4124,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1196,Z2046,Z3319⟩,⟨Z606,Z1517,Z2336,Z3645⟩,⟨Z814,Z1751,Z2476,Z3933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3939,(R u1 Z7 1),(R u1 Z7 1)⟩,Z819,Z1770,Z2484⟩,⟨⟨Z162,(R Z4038 u90 90),Z162,Z162⟩,(R u21 Z1057 21),(R u101 Z1898 101),Z2849⟩,⟨⟨(R u65 Z437 65),(R Z4131 u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u56 Z1202 56),(R Z2058 u120 120),Z3326⟩,⟨Z613,Z1524,Z2343,Z3665⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3959 u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z908 u50 50),Z1801,Z2627⟩,⟨⟨Z185,Z4072,Z185,Z185⟩,(R u21 Z1081 21),(R u101 Z1938 101),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨⟨Z478,(R Z4159 u126 126),Z478,Z478⟩,Z1296,(R (R Z2142 u58 58) u170 170),Z3428⟩,⟨(R Z697 u142 142),(R u91 Z1584 91),Z2383,Z3774⟩⟩,⟨⟨⟨Z88,Z3997,Z88,Z88⟩,Z972,(R (R Z1839 u44 44) u164 164),(R u56 Z2665 56)⟩,⟨⟨Z291,Z4091,Z291,Z291⟩,(R u21 Z1130 21),(R u101 Z1986 101),Z3168⟩,⟨(R u15 Z530 15),(R u91 Z1426 91),(R (R Z2222 u105 105) u123 123),Z3517⟩,⟨(R u15 Z736 15),Z1634,Z2403,Z3899⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4019,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1022,Z1868,(R u56 Z2767 56)⟩,⟨⟨(R Z376 u136 136),(R Z4111 u124 124),(R Z376 u136 136),(R Z376 u136 136)⟩,(R u85 Z1171 85),(R u56 Z2023 56),(R (R Z3258 u123 123) u125 125)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1503,(R u37 Z2291 37),Z3603⟩,⟨Z788,(R u37 (R u1 Z1672 1) 37),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3944 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,Z823,Z1774,(R Z2511 u50 50)⟩,⟨⟨Z173,(R Z4043 u90 90),Z173,Z173⟩,(R u85 Z1062 85),(R u37 Z1906 37),(R Z2855 u120 120)⟩,⟨⟨Z460,Z4136,Z460,Z460⟩,Z1216,(R u57 Z2067 57),Z3352⟩,⟨Z617,(R (R Z1551 u90 90) u126 126),Z2348,Z3689⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3983 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u114 Z928 114),Z1812,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z190,(R Z4077 u126 126),Z190,Z190⟩,(R Z1102 u150 150),Z1958,(R u57 Z2926 57)⟩,⟨⟨Z484,(R Z4166 u124 124),Z484,Z484⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3475⟩,⟨Z718,(R u91 Z1597 91),Z2388,Z3818⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4003,(R u1 Z101 1),(R u1 Z101 1)⟩,Z989,Z1845,(R u114 Z2677 114)⟩,⟨⟨(R u15 Z305 15),(R Z4097 u124 124),(R u15 Z305 15),(R u15 Z305 15)⟩,(R u21 Z1140 21),(R u101 Z1996 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u91 Z546 91),(R u21 Z1449 21),Z2267,Z3524⟩,⟨(R (R u15 Z748 15) u143 143),Z1641,Z2414,Z3904⟩⟩,⟨⟨⟨Z146,(R Z4023 u106 106),Z146,Z146⟩,Z1033,(R u37 Z1875 37),(R u114 Z2798 114)⟩,⟨⟨Z398,(R Z4115 u106 106),Z398,Z398⟩,(R u56 Z1189 56),(R u56 Z2028 56),(R (R Z3263 u123 123) u125 125)⟩,⟨Z595,Z1510,(R u101 Z2311 101),Z3613⟩,⟨Z792,(R u101 (R u65 Z1698 65) 101),Z2466,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3949,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 (R u1 Z847 1) 21),Z1785,Z2606⟩,⟨⟨Z177,(R (R Z4048 u90 90) u126 126),Z177,Z177⟩,(R u85 Z1068 85),(R u37 Z1911 37),(R u56 Z2863 56)⟩,⟨⟨Z469,Z4148,Z469,Z469⟩,Z1225,(R u57 Z2080 57),Z3378⟩,⟨(R (R Z670 u69 69) u79 79),(R u15 Z1561 15),Z2354,Z3746⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3989,(R u65 Z64 65),(R u65 Z64 65)⟩,Z943,Z1817,Z2647⟩,⟨⟨(R Z272 u5 5),(R Z4081 u106 106),(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1106 85),(R u37 Z1962 37),(R u57 Z3106 57)⟩,⟨(R (R Z510 u90 90) u106 106),(R u91 Z1375 91),Z2201,Z3493⟩,⟨Z723,Z1614,(R u15 Z2392 15),Z3866⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4008,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1011 u28 28) u148 148),Z1853,Z2700⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4101,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R Z1154 u151 151),(R u101 Z2000 101),Z3231⟩,⟨(R u91 Z558 91),(R u21 Z1458 21),(R (R Z2275 u106 106) u124 124),Z3547⟩,⟨(R u15 Z780 15),Z1652,(R Z2430 u79 79),Z3908⟩⟩,⟨⟨⟨Z152,Z4028,Z152,Z152⟩,Z1038,(R u37 (R Z1888 u5 5) 37),(R u56 Z2812 56)⟩,⟨⟨Z404,(R (R Z4121 u106 106) u124 124),Z404,Z404⟩,Z1193,Z2033,(R (R (R Z3316 u120 120) u124 124) u126 126)⟩,⟨Z602,Z1514,Z2330,Z3639⟩,⟨Z796,(R Z1735 u50 50),Z2472,(R Z3929 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3954,(R u65 Z32 65),(R u65 Z32 65)⟩,Z883,Z1796,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z181,Z4067,Z181,Z181⟩,Z1076,(R u101 Z1932 101),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨⟨Z473,Z4153,Z473,Z473⟩,(R u57 Z1245 57),Z2135,Z3388⟩,⟨Z684,(R u15 Z1573 15),(R (R Z2378 u106 106) u126 126),Z3756⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3993,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u91 Z967 91),Z1825,Z2655⟩,⟨⟨Z287,Z4085,Z287,Z287⟩,(R u85 Z1111 85),(R u37 Z1972 37),(R u57 Z3118 57)⟩,⟨(R u15 Z517 15),(R (R u91 (R Z1390 u89 89) 91) u123 123),(R (R Z2217 u105 105) u123 123),Z3500⟩,⟨(R u15 Z729 15),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2399,Z3872⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4014 u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1016,Z1863,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z370,Z4105,Z370,Z370⟩,(R u85 Z1166 85),(R u56 Z2017 56),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z567,(R u85 Z1481 85),(R u37 Z2284 37),Z3560⟩,⟨(R u15 Z784 15),Z1657,Z2439,(R Z3915 u124 124)⟩⟩,⟨⟨⟨Z158,Z4033,Z158,Z158⟩,(R u21 Z1044 21),(R u101 Z1892 101),(R u56 Z2816 56)⟩,⟨⟨(R u1 Z414 1),Z4126,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u56 Z1197 56),Z2048,Z3321⟩,⟨Z607,Z1518,Z2339,Z3649⟩,⟨Z815,(R u114 Z1754 114),Z2478,Z3934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3941,(R u1 Z9 1),(R u1 Z9 1)⟩,Z820,Z1771,Z2485⟩,⟨⟨Z163,(R (R Z4039 u90 90) u106 106),Z163,Z163⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1901 101),Z2850⟩,⟨⟨(R u65 Z443 65),Z4132,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1203,Z2059,Z3327⟩,⟨Z614,Z1529,Z2345,Z3666⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3960,(R u1 Z39 1),(R u1 Z39 1)⟩,Z921,Z1808,Z2630⟩,⟨⟨Z186,Z4073,Z186,Z186⟩,(R u21 Z1082 21),(R u101 Z1940 101),(R u57 Z2923 57)⟩,⟨⟨Z479,Z4160,Z479,Z479⟩,Z1305,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3445⟩,⟨Z705,(R u91 Z1586 91),Z2385,Z3811⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3998,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u91 Z980 91),(R (R Z1842 u44 44) u164 164),(R u56 Z2666 56)⟩,⟨⟨Z293,Z4092,Z293,Z293⟩,(R u21 Z1131 21),(R u101 Z1987 101),Z3178⟩,⟨(R Z536 u27 27),(R u91 Z1428 91),Z2254,Z3519⟩,⟨(R u15 Z743 15),Z1636,Z2409,Z3900⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4020,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1023,Z1869,(R u56 Z2768 56)⟩,⟨⟨(R Z377 u136 136),(R Z4112 u126 126),(R Z377 u136 136),(R Z377 u136 136)⟩,Z1182,(R u56 Z2025 56),(R (R Z3259 u123 123) u125 125)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1504,(R u37 Z2296 37),Z3604⟩,⟨Z789,(R u37 (R u1 Z1677 1) 37),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3946,(R u65 Z21 65),(R u65 Z21 65)⟩,Z830,Z1775,(R u122 (R u114 Z2581 114) 122)⟩,⟨⟨Z174,(R Z4044 u90 90),Z174,Z174⟩,(R u85 Z1064 85),(R u37 Z1907 37),(R Z2856 u120 120)⟩,⟨⟨Z462,(R Z4138 u124 124),Z462,Z462⟩,Z1219,(R u57 Z2070 57),Z3353⟩,⟨(R Z643 u5 5),Z1553,Z2349,Z3690⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3984 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z930 u90 90),Z1813,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z191,Z4078,Z191,Z191⟩,(R u85 Z1103 85),(R u37 Z1959 37),(R u57 Z2927 57)⟩,⟨⟨Z486,(R Z4167 u126 126),Z486,Z486⟩,(R (R Z1313 u58 58) u154 154),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3488⟩,⟨Z719,Z1606,(R u15 Z2389 15),Z3823⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4004,(R u1 Z102 1),(R u1 Z102 1)⟩,Z992,Z1846,Z2683⟩,⟨⟨(R u15 Z308 15),(R Z4098 u124 124),(R u15 Z308 15),(R u15 Z308 15)⟩,(R u21 Z1141 21),(R u101 Z1997 101),(R (R Z3183 u58 58) u190 190)⟩,⟨Z547,(R u21 Z1452 21),(R (R Z2270 u106 106) u124 124),Z3525⟩,⟨(R (R u15 Z749 15) u143 143),Z1649,Z2416,Z3905⟩⟩,⟨⟨⟨Z149,Z4024,Z149,Z149⟩,Z1034,(R u37 Z1876 37),(R (R Z2803 u120 120) u126 126)⟩,⟨⟨Z400,(R Z4117 u106 106),Z400,Z400⟩,Z1190,Z2029,Z3300⟩,⟨Z599,Z1511,(R u101 Z2317 101),Z3632⟩,⟨Z793,Z1712,Z2467,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3950 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 (R u1 Z849 1) 21),Z1787,Z2610⟩,⟨⟨Z178,(R Z4049 u90 90),Z178,Z178⟩,(R u85 Z1069 85),(R u37 Z1912 37),(R u56 Z2869 56)⟩,⟨⟨Z470,Z4149,Z470,Z470⟩,(R Z1230 u120 120),Z2122,Z3380⟩,⟨Z671,Z1562,Z2359,Z3747⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3990,(R u65 Z65 65),(R u65 Z65 65)⟩,Z946,Z1818,(R u56 Z2652 56)⟩,⟨⟨Z284,(R Z4082 u106 106),Z284,Z284⟩,(R u85 Z1107 85),(R u37 Z1969 37),(R u57 Z3111 57)⟩,⟨Z512,(R u91 Z1384 91),Z2203,Z3495⟩,⟨(R u15 Z725 15),Z1620,Z2394,Z3868⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4011 u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1013 u28 28) u148 148),Z1854,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z353,Z4102,Z353,Z353⟩,(R u85 Z1156 85),Z2009,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z560 u79 79),(R u21 Z1462 21),Z2276,Z3550⟩,⟨(R u15 Z781 15),Z1653,(R Z2432 u79 79),Z3909⟩⟩,⟨⟨⟨Z155,Z4029,Z155,Z155⟩,Z1039,(R u101 Z1889 101),(R u56 Z2813 56)⟩,⟨⟨Z405,(R (R Z4122 u106 106) u126 126),Z405,Z405⟩,Z1194,Z2042,Z3317⟩,⟨Z603,Z1515,Z2332,Z3641⟩,⟨Z797,(R Z1737 u50 50),Z2473,Z3930⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3955,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z894,Z1797,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z182,(R Z4068 u106 106),Z182,Z182⟩,(R u21 Z1077 21),(R u101 Z1933 101),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨⟨Z474,(R Z4156 u124 124),Z474,Z474⟩,(R Z1256 u27 27),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3412⟩,⟨Z689,(R Z1575 u27 27),(R (R Z2380 u106 106) u126 126),Z3765⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3994,(R u65 Z70 65),(R u65 Z70 65)⟩,Z969,Z1828,Z2656⟩,⟨⟨Z288,Z4086,Z288,Z288⟩,(R u85 Z1112 85),(R u37 Z1974 37),(R u57 Z3124 57)⟩,⟨(R u15 Z519 15),(R (R u91 (R Z1391 u89 89) 91) u123 123),(R Z2218 u105 105),Z3501⟩,⟨(R u15 Z730 15),(R (R Z1630 u64 64) u160 160),(R u15 Z2400 15),Z3895⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4015,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1018,Z1865,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z371,Z4107,Z371,Z371⟩,(R u85 Z1167 85),(R u56 Z2019 56),Z3245⟩,⟨Z570,(R (R Z1496 u89 89) u125 125),(R u37 Z2285 37),Z3598⟩,⟨(R u15 Z785 15),Z1658,Z2444,(R Z3916 u126 126)⟩⟩,⟨⟨⟨Z159,(R Z4035 u90 90),Z159,Z159⟩,(R u21 Z1046 21),(R u101 Z1894 101),Z2823⟩,⟨⟨(R u1 Z420 1),Z4127,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1199,Z2050,Z3322⟩,⟨Z610,Z1519,Z2340,Z3651⟩,⟨Z816,(R u114 Z1757 114),Z2480,Z3935⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
