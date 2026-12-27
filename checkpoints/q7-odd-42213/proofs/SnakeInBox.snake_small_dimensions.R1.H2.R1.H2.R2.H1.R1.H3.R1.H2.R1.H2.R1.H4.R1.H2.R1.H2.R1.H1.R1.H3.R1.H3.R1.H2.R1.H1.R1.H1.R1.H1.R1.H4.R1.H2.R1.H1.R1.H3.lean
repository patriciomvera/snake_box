import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s2613620 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3522869) (lf 286725) (lf 286725)) (lf 88521357631633) (lf 11806208975238779502624) (lf 53332690034719)) (node (node (lf 110512261111941) (lf 3375485) (lf 110512261111941) (lf 110512261111941)) (lf 385069) (lf 12101532530700077023240) (lf 1908937)) (node (node (lf 83418980840616371454885892) (lf 117658348077086) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 132503030833297) (lf 62127843434569) (lf 2056371)) (node (node (lf 7969822190145161576596) (lf 15436636262) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12819341499) (lf 118761685827734) (lf 3162371))) (node (node (node (lf 4630814725) (lf 3424585) (lf 4630814725) (lf 4630814725)) (lf 8265006124671624773784) (lf 581699) (lf 141302345474257)) (node (node (lf 112710479126669) (lf 109960827043856) (lf 112710479126669) (lf 112710479126669)) (lf 7315234829) (lf 8560262142083443769480) (lf 13429788191944845393964)) (node (node (lf 117110136283269) (lf 1925155) (lf 117110136283269) (lf 117110136283269)) (lf 169328817643540) (lf 132505178579145) (lf 2072827)) (node (node (lf 981886983952621714) (lf 123159530176596) (lf 981886983952621714) (lf 981886983952621714)) (lf 68723839311925) (lf 14564270233) (lf 3408135))) (node (node (node (lf 9597689991) (lf 3539285) (lf 9597689991) (lf 9597689991)) (lf 99517413499013) (lf 14295867589) (lf 129757942939812)) (node (node (lf 114908697059465) (lf 116558433779736) (lf 114908697059465) (lf 114908697059465)) (lf 4228243471) (lf 5436448837) (lf 132507192058031)) (node (node (lf 87421443301511) (lf 105565196386356) (lf 87421443301511) (lf 87421443301511)) (lf 12416508055) (lf 14698586323) (lf 139105067049149)) (node (node (lf 52228882915351) (lf 138553498501216) (lf 52228882915351) (lf 52228882915351)) (lf 139101174472885) (lf 53332555767885) (lf 3375385))) (node (node (node (lf 22541666230281) (lf 3244397) (lf 22541666230281) (lf 22541666230281)) (lf 1035923583082487942) (lf 127007083520135) (lf 62129454243881)) (node (node (lf 7748434236364146507923) (lf 116558702215196) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416605737) (lf 15906611405) (lf 13577312604388730732592)) (node (node (lf 10330320810210796666888) (lf 117660629778496) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12416524441) (lf 121510599237829) (lf 17249050865)) (node (lf 18144022437905) (lf 106115691405471) (lf 139103322218709) (lf 3309863)))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 1204357) (lf 1204357)) (lf 106113677910169) (lf 1441187619047604256) (lf 12913153249393756520526)) (node (node (lf 110512261243017) (lf 3473789) (lf 110512261243017) (lf 110512261243017)) (lf 10994736881380318609442) (lf 110514274869385) (lf 16175145129)) (node (node (lf 99516339626131) (lf 15771877406) (lf 99516339626131) (lf 99516339626131)) (lf 7084346957107568115856) (lf 62128917192781) (lf 137454121795762)) (node (node (lf 17044376608787) (lf 16107724912) (lf 17044376608787) (lf 17044376608787)) (lf 12819325107) (lf 14564384981) (lf 3252619))) (node (node (node (lf 13221568645) (lf 3162443) (lf 13221568645) (lf 13221568645)) (lf 1351717) (lf 1859779) (lf 1013430876934635680)) (node (node (lf 918828892453707908) (lf 126453501706256) (lf 918828892453707908) (lf 918828892453707908)) (lf 15906250925) (lf 876635) (lf 139104396091597)) (node (node (lf 7822230220957683957892) (lf 105564391079976) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103916265447589) (lf 132505178579089) (lf 2056379)) (node (node (lf 85837127663781805736230924) (lf 131955623329876) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 33538661785629) (lf 6376087579) (lf 3260685))) (node (node (node (lf 11208351879) (lf 3293535) (lf 11208351879) (lf 11208351879)) (lf 810742502202318980) (lf 7822338331541218279556) (lf 131407277777095)) (node (node (lf 7674638247921714299016) (lf 10201423896) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16040468655) (lf 6241755205) (lf 16040911023)) (node (node (lf 118207768879239) (lf 116560312827956) (lf 118207768879239) (lf 118207768879239)) (lf 104465954128038) (lf 14698569875) (lf 1153060609606779068)) (node (node (lf 86441664369572614550765582) (lf 138553901154406) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 103915996946589) (lf 53332555702301) (lf 3490073))) (node (node (node (lf 79791760605864921497911300) (lf 3408241) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 10920688686960707141640) (lf 127008023044231) (lf 16175145191)) (node (node (lf 46730922074131) (lf 10469859356) (lf 46730922074131) (lf 46730922074131)) (lf 62126769446953) (lf 6376005711) (lf 141303419363505)) (node (node (lf 1261025489527668744) (lf 15772155968) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 106115288703129) (lf 990909030104334484) (lf 2105569)) (node (lf 53328528793617) (lf 1581247) (lf 139103322218653) (lf 3506473)))) (node (node (node (node (lf 1597587) (lf 3506497) (lf 1597587) (lf 1597587)) (lf 88521223381137) (lf 141300197744817) (lf 1585320401457348688)) (node (node (lf 1155085) (lf 83572547584016) (lf 1155085) (lf 1155085)) (lf 1532079) (lf 128106595147913) (lf 1941739)) (node (node (lf 99516339658901) (lf 12080021539) (lf 99516339658901) (lf 99516339658901)) (lf 1482931) (lf 62128917192721) (lf 17248886969)) (node (node (lf 87421711769747) (lf 117661166649416) (lf 87421711769747) (lf 87421711769747)) (lf 9224227824150620029082) (lf 123709622509721) (lf 3326211))) (node (node (node (lf 13221666949) (lf 3293515) (lf 13221666949) (lf 13221666949)) (lf 10773096719422698307588) (lf 11953832472922519257092) (lf 9445746396616225063072)) (node (node (lf 113810124972175) (lf 86871619387416) (lf 113810124972175) (lf 113810124972175)) (lf 12684992653) (lf 1794253) (lf 16980484269)) (node (node (lf 17044108140551) (lf 116559507521576) (lf 17044108140551) (lf 17044108140551)) (lf 828761849185206420) (lf 132506252353681) (lf 208915598770268)) (node (node (lf 6936696433977169445004) (lf 14362173526) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115557187765) (lf 14698569883) (lf 3457297))) (node (node (node (lf 13356032135) (lf 3440993) (lf 13356032135) (lf 13356032135)) (lf 11745435815) (lf 56630687899719) (lf 131407143297191)) (node (node (lf 1204243) (lf 86871887822876) (lf 1204243) (lf 1204243)) (lf 12819226767) (lf 7315496973) (lf 1974385)) (node (node (lf 14429642899) (lf 12080472116) (lf 14429642899) (lf 14429642899)) (lf 104465551376534) (lf 186923151433796) (lf 17248936127)) (node (node (lf 855771900802187414) (lf 16913358972) (lf 855771900802187414) (lf 855771900802187414)) (lf 7084401006900703232156) (lf 105181121517887267174711324) (lf 3522845))) (node (node (node (lf 92919001325703) (lf 3506545) (lf 92919001325703) (lf 92919001325703)) (lf 10920940892388331913224) (lf 8486466157489704943750) (lf 16175145191)) (node (node (lf 46731190542357) (lf 10603487262) (lf 46731190542357) (lf 46731190542357)) (lf 97318524493969) (lf 14027448519) (lf 9445818464107210014928)) (node (node (lf 119307817394327) (lf 13423370312) (lf 119307817394327) (lf 119307817394327)) (lf 12416622745) (lf 1540282755446259734) (lf 17248821441)) (node (lf 35736342732817) (lf 12819325087) (lf 139103053652125) (lf 3260715)))) (node (node (node (node (lf 1409359877) (lf 3227973) (lf 1409359877) (lf 1409359877)) (lf 123705863938193) (lf 9445602264933327044768) (lf 1585320401457250336)) (node (node (lf 86321394720901) (lf 92368640737296) (lf 86321394720901) (lf 86321394720901)) (lf 3288703013) (lf 8560262142083443769540) (lf 1941613)) (node (node (lf 117110136316053) (lf 14227767331) (lf 117110136316053) (lf 117110136316053)) (lf 1466515) (lf 132506252353743) (lf 17181769912)) (node (node (lf 120409073885339) (lf 15772221512) (lf 120409073885339) (lf 120409073885339)) (lf 68723839311931) (lf 14564368585) (lf 3514795))) (node (node (node (lf 2617368583) (lf 3391829) (lf 2617368583) (lf 2617368583)) (lf 11611218085) (lf 112713432342661) (lf 129757943185604)) (node (node (lf 26939175837705) (lf 105563317338136) (lf 26939175837705) (lf 26939175837705)) (lf 4228259887) (lf 1925327) (lf 62129856897103)) (node (node (lf 10256777031044682629126) (lf 11275165736) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12416606375) (lf 8855446076609906966672) (lf 1711436585126035516)) (node (node (lf 8117414155484147122316) (lf 126458870415456) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 139100906021045) (lf 53332555817045) (lf 3227925))) (node (node (node (lf 40133852209159) (lf 3539297) (lf 40133852209159) (lf 40133852209159)) (lf 127004935774343) (lf 127007486189767) (lf 1071984270166769830)) (node (node (lf 14161191059) (lf 105563585773596) (lf 14161191059) (lf 14161191059)) (lf 35737416622121) (lf 14027432077) (lf 13577312605488510992464)) (node (node (lf 7895918115861830975622) (lf 12885450816) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1515701) (lf 1531274456545656852) (lf 17181917374)) (node (lf 1318945) (lf 35738356244511) (lf 139103053766869) (lf 3326245))) (node (node (node (lf 92918464454789) (lf 3309943) (lf 92918464454789) (lf 92918464454789)) (lf 8560081976655523119240) (lf 12101532530700077023300) (lf 128108608430249)) (node (node (lf 46732801187861) (lf 10603749406) (lf 46732801187861) (lf 46732801187861)) (lf 106114751766697) (lf 13893165199) (lf 9445818464106941382832)) (node (node (lf 119307817394325) (lf 14362894422) (lf 119307817394325) (lf 119307817394325)) (lf 12416524441) (lf 118211661586583) (lf 141304224686273)) (node (lf 53328528744465) (lf 1564847) (lf 9298167940976811278492) (lf 3391797))))) (node (node (node (node (node (lf 286739) (lf 3391803) (lf 286739) (lf 286739)) (lf 106113677910173) (lf 1441187619047702576) (lf 53332690001999)) (node (node (lf 92919001391241) (lf 3391869) (lf 92919001391241) (lf 92919001391241)) (lf 368675) (lf 12101532530700077006856) (lf 1908905)) (node (node (lf 86321931657363) (lf 123155906297886) (lf 86321931657363) (lf 86321931657363)) (lf 106114751733905) (lf 62128917192783) (lf 1859795)) (node (node (lf 7969822186296669536392) (lf 1925187) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12685107379) (lf 118211594469526) (lf 3187075))) (node (node (node (lf 9463472261) (lf 3457353) (lf 9463472261) (lf 9463472261)) (lf 8265006124671490523280) (lf 1614019) (lf 141302345474209)) (node (node (lf 112710479093893) (lf 116557896908816) (lf 112710479093893) (lf 112710479093893)) (lf 11879686309) (lf 8560262142083443753096) (lf 16980517101)) (node (node (lf 6641530511650192507012) (lf 16107044899) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 169328347742228) (lf 114912724066449) (lf 16980599003)) (node (node (lf 1286173) (lf 126458065109076) (lf 1286173) (lf 1286173)) (lf 35738221912093) (lf 8265118743802991411352) (lf 3178761))) (node (node (node (lf 10134560903) (lf 3359063) (lf 10134560903) (lf 10134560903)) (lf 12148121765) (lf 117111747289221) (lf 1892455)) (node (node (lf 114909770817673) (lf 117657945423896) (lf 114909770817673) (lf 114909770817673)) (lf 11879702695) (lf 6241787981) (lf 16175194319)) (node (node (lf 10671562903) (lf 12080144436) (lf 10671562903) (lf 10671562903)) (lf 12819259559) (lf 14295916691) (lf 141304224653533)) (node (node (lf 52231030431771) (lf 15435915366) (lf 52231030431771) (lf 52231030431771)) (lf 106115557073053) (lf 68725987057749) (lf 3408153))) (node (node (node (lf 40133852274697) (lf 3309933) (lf 40133852274697) (lf 40133852274697)) (lf 1384489) (lf 127008023109831) (lf 57731273269289)) (node (node (lf 1220629) (lf 117658213859356) (lf 1220629) (lf 1220629)) (lf 62125695672361) (lf 15906480269) (lf 132507192107241)) (node (node (lf 1261025489527685140) (lf 123158187999296) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1515689) (lf 990910679573217476) (lf 17249050849)) (node (lf 35736342749209) (lf 12953575611) (lf 123709890928797) (lf 3408169)))) (node (node (node (node (lf 1597573) (lf 3408193) (lf 1597573) (lf 1597573)) (lf 106113677910161) (lf 1441187618913386528) (lf 12913148743045081579550)) (node (node (lf 7379382255801213173892) (lf 3506557) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1433773) (lf 119311039013063) (lf 15638012073)) (node (node (lf 117108525670547) (lf 131951999451166) (lf 117108525670547) (lf 117108525670547)) (lf 8855301943827497320616) (lf 62128917192777) (lf 843863)) (node (node (lf 32437673631771) (lf 16912449603) (lf 32437673631771) (lf 32437673631771)) (lf 12819325083) (lf 119311441764505) (lf 3260675))) (node (node (node (lf 11074117765) (lf 3195211) (lf 11074117765) (lf 11074117765)) (lf 29140078370853) (lf 1613893) (lf 1153045214430691488)) (node (node (lf 87420906365063) (lf 131951059927056) (lf 87420906365063) (lf 87420906365063)) (lf 12684992677) (lf 12175328519692063703106) (lf 139104396091565)) (node (node (lf 1237015) (lf 11274838056) (lf 1237015) (lf 1237015)) (lf 103915996881045) (lf 132506252353737) (lf 16846119099)) (node (node (lf 121506840682651) (lf 138552693194836) (lf 121506840682651) (lf 121506840682651)) (lf 68723570810925) (lf 14832853203) (lf 3293453))) (node (node (node (lf 13355835527) (lf 3318163) (lf 13355835527) (lf 13355835527)) (lf 1368103) (lf 1630279) (lf 131407277777063)) (node (node (lf 7674638256168252850316) (lf 15771828248) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819226791) (lf 7315497029) (lf 131407143362735)) (node (node (lf 14429659287) (lf 117659824472116) (lf 14429659287) (lf 14429659287)) (lf 104465954128022) (lf 8043744303020015894674) (lf 1153060608667254972)) (node (node (lf 88521357615255) (lf 16107044971) (lf 88521357615255) (lf 88521357615255)) (lf 139100905971885) (lf 68725987057693) (lf 3522841))) (node (node (node (lf 84122371432583) (lf 3441009) (lf 84122371432583) (lf 84122371432583)) (lf 10920940892388331929636) (lf 7896134315035445444742) (lf 1908967)) (node (node (lf 46732801122323) (lf 15771861020) (lf 46732801122323) (lf 46732801122323)) (lf 62125695639569) (lf 7449747535) (lf 141303419347153)) (node (node (lf 84122774184073) (lf 131954281152576) (lf 84122774184073) (lf 84122774184073)) (lf 12953526453) (lf 990910679573102740) (lf 2105537)) (node (lf 53330676293663) (lf 106115691307167) (lf 139103053717709) (lf 3522857)))) (node (node (node (node (lf 106662426886276) (lf 3522881) (lf 106662426886276) (lf 106662426886276)) (lf 106113677893785) (lf 141300197744801) (lf 12986944728738600452128)) (node (node (lf 42333143932933) (lf 85771570872336) (lf 42333143932933) (lf 42333143932933)) (lf 1925295) (lf 119311039013061) (lf 1958123)) (node (node (lf 117108525703317) (lf 12885426211) (lf 117108525703317) (lf 117108525703317)) (lf 12550840499) (lf 101553901283135817486237712) (lf 17248755897)) (node (node (lf 102815008792731) (lf 123158724870216) (lf 102815008792731) (lf 102815008792731)) (lf 1548349) (lf 14564384969) (lf 3350935))) (node (node (node (lf 13221798021) (lf 3342667) (lf 13221798021) (lf 13221798021)) (lf 10773132750418740527108) (lf 11953868503918561476612) (lf 1892579)) (node (node (lf 113811198713999) (lf 10200834072) (lf 113811198713999) (lf 113811198713999)) (lf 15906349229) (lf 1925325) (lf 15906480301)) (node (node (lf 47830836387863) (lf 117659019165736) (lf 47830836387863) (lf 47830836387863)) (lf 846776247694688404) (lf 8855446076609906966728) (lf 208915598770236)) (node (node (lf 8117288054694580748428) (lf 15772336214) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115557187741) (lf 16846119067) (lf 3490065))) (node (node (node (lf 1122313) (lf 3473761) (lf 1122313) (lf 1122313)) (lf 127005338443943) (lf 47833655336967) (lf 1071984270166999238)) (node (node (lf 1543675923) (lf 10469269532) (lf 1543675923) (lf 1543675923)) (lf 16040583343) (lf 14027432133) (lf 62129722695761)) (node (node (lf 10671546503) (lf 15772057652) (lf 10671546503) (lf 10671546503)) (lf 12953526453) (lf 1531274456545656852) (lf 16846282943)) (node (node (lf 855771900802187406) (lf 138554572243056) (lf 855771900802187406) (lf 855771900802187406)) (lf 9298023808194401697964) (lf 123709890978005) (lf 3359007))) (node (node (node (lf 110511187370119) (lf 3539313) (lf 110511187370119) (lf 110511187370119)) (lf 128104447402121) (lf 1646665) (lf 132506789404873)) (node (node (lf 29138736029701) (lf 92369580261406) (lf 29138736029701) (lf 29138736029701)) (lf 106114751783057) (lf 16040730831) (lf 9445818464107210014896)) (node (node (lf 119307280507017) (lf 14227767363) (lf 119307280507017) (lf 119307280507017)) (lf 106115288604825) (lf 119311441748167) (lf 17249050865)) (node (lf 53328528777233) (lf 1564859) (lf 9298167940976811344076) (lf 3309867)))) (node (node (node (node (lf 4630585349) (lf 3342661) (lf 4630585349) (lf 4630585349)) (lf 123708011454621) (lf 9445602263833815416992) (lf 1585320401323032608)) (node (node (lf 95117487743109) (lf 98965710602256) (lf 95117487743109) (lf 95117487743109)) (lf 4094042157) (lf 7969930299079227113608) (lf 68727060930637)) (node (node (lf 99516339626117) (lf 14362001443) (lf 99516339626117) (lf 99516339626117)) (lf 1482805) (lf 123709085573265) (lf 17181638840)) (node (node (lf 120407194820755) (lf 131954818023496) (lf 120407194820755) (lf 120407194820755)) (lf 68723570860085) (lf 14564368537) (lf 3547567))) (node (node (node (lf 2617434119) (lf 3424597) (lf 2617434119) (lf 2617434119)) (lf 99517145063557) (lf 14295834821) (lf 129757943185572)) (node (node (lf 44533509398537) (lf 10201096216) (lf 44533509398537) (lf 44533509398537)) (lf 3288719375) (lf 1794243) (lf 62129856897071)) (node (node (lf 87421443301523) (lf 15771959336) (lf 87421443301523) (lf 87421443301523)) (lf 12416606359) (lf 8855446076609906933904) (lf 141304224768237)) (node (node (lf 8117414157133615890572) (lf 15033262176) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139100906021021) (lf 68725987057755) (lf 3277077))) (node (node (node (lf 40134925950983) (lf 3359079) (lf 40134925950983) (lf 40134925950983)) (lf 11745419399) (lf 113812943986823) (lf 1071983720075411622)) (node (node (lf 10403111059) (lf 10469531676) (lf 10403111059) (lf 10403111059)) (lf 62125695688745) (lf 14832738501) (lf 13577312605488510992432)) (node (node (lf 1253401) (lf 13087801408) (lf 1253401) (lf 1253401)) (lf 12953526441) (lf 1531274456545656852) (lf 17181819070)) (node (lf 18144022470681) (lf 35738356146207) (lf 121510733455517) (lf 3211559))) (node (node (node (lf 110510650499205) (lf 3449251) (lf 110510650499205) (lf 110510650499205)) (lf 8560118005452542083208) (lf 12101424440460528091144) (lf 1974505)) (node (node (lf 46732801122309) (lf 13087522846) (lf 46732801122309) (lf 46732801122309)) (lf 97318390276241) (lf 16040714383) (lf 9445818463007429755056)) (node (node (lf 119309428072601) (lf 15033172035) (lf 119309428072601) (lf 119309428072601)) (lf 1531963) (lf 118761685926086) (lf 17248952545)) (node (lf 53330676293657) (lf 1564831) (lf 9298154428528259072156) (lf 3424565))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3277119) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123705863954589) (lf 1441187619047702560) (lf 53332690001951)) (node (node (lf 110511187435657) (lf 3416479) (lf 110511187435657) (lf 110511187435657)) (lf 876589) (lf 114912455614661) (lf 15638012073)) (node (node (lf 99516071190675) (lf 126454441230366) (lf 99516071190675) (lf 99516071190675)) (lf 132504104607913) (lf 53331750395977) (lf 1859763)) (node (node (lf 7969822190145161576584) (lf 1597547) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12685107355) (lf 123709622509781) (lf 3195139))) (node (node (node (lf 10000343173) (lf 3490121) (lf 10000343173) (lf 10000343173)) (lf 303139) (lf 1630403) (lf 141302345441489)) (node (node (lf 112711552966797) (lf 117657408552976) (lf 112711552966797) (lf 112711552966797)) (lf 12685025453) (lf 876621) (lf 16175177933)) (node (node (lf 7822122132367603810436) (lf 16912449571) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1387141674136010772) (lf 132506252353741) (lf 16980598971)) (node (node (lf 33537050976269) (lf 14227955796) (lf 33537050976269) (lf 33537050976269)) (lf 68723839311917) (lf 1794139) (lf 3178765))) (node (node (node (lf 11208302727) (lf 3277149) (lf 11208302727) (lf 11208302727)) (lf 11611185285) (lf 13758931077) (lf 61029808136231)) (node (node (lf 6493974569610265067656) (lf 123155503644696) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819243183) (lf 7315529805) (lf 16175194287)) (node (node (lf 118208171548823) (lf 13087703092) (lf 118208171548823) (lf 118208171548823)) (lf 12013854871) (lf 14698602707) (lf 1153060609606910172)) (node (node (lf 52231030431767) (lf 15772467302) (lf 52231030431767) (lf 52231030431767)) (lf 139101174472877) (lf 53332555767837) (lf 3424537))) (node (node (node (lf 40134926016521) (lf 3342701) (lf 40134926016521) (lf 40134926016521)) (lf 26940786647049) (lf 118211393151111) (lf 62129453998121)) (node (node (lf 15944596496403) (lf 123155772080156) (lf 15944596496403) (lf 15944596496403)) (lf 62126769446957) (lf 8707854109071898083468) (lf 141303419363565)) (node (node (lf 1261021641035644936) (lf 126456722931776) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1515673) (lf 990910679573217428) (lf 17249050817)) (node (lf 53328528793625) (lf 12953575599) (lf 139103322218701) (lf 3424553)))) (node (node (node (node (lf 1204359) (lf 3440961) (lf 1204359) (lf 1204359)) (lf 123705863954577) (lf 106115691421873) (lf 1843297)) (node (node (lf 7379454313395251101828) (lf 3539325) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1532077) (lf 128107132035271) (lf 893035)) (node (node (lf 117110136283283) (lf 138549069316126) (lf 117110136283283) (lf 117110136283283)) (lf 8855234388183685070992) (lf 53331750363153) (lf 25099550806)) (node (node (lf 50029859676187) (lf 16913031292) (lf 50029859676187) (lf 50029859676187)) (lf 16845889723) (lf 123709622509769) (lf 3293443))) (node (node (node (lf 13221601413) (lf 3244363) (lf 13221601413) (lf 13221601413)) (lf 29139809902597) (lf 46734412161093) (lf 1153045214430625952)) (node (node (lf 113809185431687) (lf 138548129792016) (lf 113809185431687) (lf 113809185431687)) (lf 11611185293) (lf 1695949) (lf 132507057627309)) (node (node (lf 17044108140563) (lf 13087604776) (lf 17044108140563) (lf 17044108140563)) (lf 846777897163571364) (lf 123709085524113) (lf 2072701)) (node (node (lf 86322065875085) (lf 123159664394326) (lf 86322065875085) (lf 86322065875085)) (lf 68723570810909) (lf 16846135515) (lf 3326221))) (node (node (node (lf 11208417415) (lf 3375457) (lf 11208417415) (lf 11208417415)) (lf 56628003282983) (lf 47834058006599) (lf 128108608413863)) (node (node (lf 7674638256168252850312) (lf 131951596797976) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11745419407) (lf 5167947789) (lf 16040714415)) (node (node (lf 10671546515) (lf 123157382692916) (lf 10671546515) (lf 10671546515)) (lf 101167016493206) (lf 1744981) (lf 17249034479)) (node (node (lf 88521357582479) (lf 16108052592) (lf 88521357582479) (lf 88521357582479)) (lf 139100905971869) (lf 68725718556749) (lf 3391773))) (node (node (node (lf 92918464454791) (lf 3457393) (lf 92918464454791) (lf 92918464454791)) (lf 10920940888539839889416) (lf 8486430125394151096454) (lf 15638257865)) (node (node (lf 15944596496389) (lf 131951865233436) (lf 15944596496389) (lf 15944596496389)) (lf 62126769446929) (lf 5436465167) (lf 141303419347121)) (node (node (lf 119307280507029) (lf 138551351017536) (lf 119307280507029) (lf 119307280507029)) (lf 101716973658265) (lf 1761367) (lf 17248952545)) (node (lf 35736342732825) (lf 12953575599) (lf 121510330736797) (lf 3162411)))) (node (node (node (node (lf 1089541) (lf 3547567) (lf 1089541) (lf 1089541)) (lf 123705863938201) (lf 9445602264933595545776) (lf 1585320401457348640)) (node (node (lf 9887797121270329483268) (lf 86871082516496) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 128655344124076) (lf 119310502109321) (lf 1925347)) (node (node (lf 99516071190661) (lf 1597475) (lf 99516071190661) (lf 99516071190661)) (lf 12148170899) (lf 123709085573321) (lf 15638143161)) (node (node (lf 120407194837147) (lf 126457259802696) (lf 120407194837147) (lf 120407194837147)) (lf 35738222026805) (lf 14564384921) (lf 3416479))) (node (node (node (lf 7231862348606289805445) (lf 3342673) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 99517413531813) (lf 117111747322053) (lf 15906709669)) (node (node (lf 927837190414786694) (lf 92369177608216) (lf 927837190414786694) (lf 927837190414786694)) (lf 15906218125) (lf 1695939) (lf 9298240007368015970476)) (node (node (lf 47830433718279) (lf 123156577386536) (lf 47830433718279) (lf 47830433718279)) (lf 846777897163456660) (lf 8265082710607389065360) (lf 208915598639164)) (node (node (lf 8117414157133615939732) (lf 131955757547606) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139101174472891) (lf 1126020867820241050) (lf 3522833))) (node (node (node (lf 13745036271623) (lf 3490145) (lf 13745036271623) (lf 13745036271623)) (lf 11342766215) (lf 56629748359175) (lf 1071984270166999206)) (node (node (lf 10134659219) (lf 92369446043676) (lf 10134659219) (lf 10134659219)) (lf 16040452239) (lf 14832771277) (lf 62129722695729)) (node (node (lf 14429708439) (lf 131953475846196) (lf 14429708439) (lf 14429708439)) (lf 12416622761) (lf 186923151433748) (lf 17181917422)) (node (lf 855771900802154638) (lf 9298023808194401632412) (lf 139103322218715) (lf 3178789))) (node (node (node (lf 110512261111943) (lf 3252619) (lf 110512261111943) (lf 110512261111943)) (lf 6789194545579406164104) (lf 44535120453701) (lf 15638257865)) (node (node (lf 46730922074117) (lf 98966650126366) (lf 46730922074117) (lf 46730922074117)) (lf 132504104607919) (lf 14027448463) (lf 8892402629997261095088)) (node (node (lf 119309428007063) (lf 14228676692) (lf 119309428007063) (lf 119309428007063)) (lf 12953526441) (lf 119311441748119) (lf 17249050849)) (node (lf 53330676293661) (lf 12819325087) (lf 8265136760400524181660) (lf 3326251)))) (node (node (node (node (lf 2483200005) (lf 3375433) (lf 2483200005) (lf 2483200005)) (lf 106113677861009) (lf 1597507) (lf 123709890961617)) (node (node (lf 112709673787525) (lf 105562780467216) (lf 112709673787525) (lf 112709673787525)) (lf 3288702989) (lf 8560226109437932765320) (lf 68727060930605)) (node (node (lf 117108525670533) (lf 15033172003) (lf 117108525670533) (lf 117108525670533)) (lf 33538661720085) (lf 132505178595473) (lf 15571026104)) (node (node (lf 837756402579759250) (lf 138551887888456) (lf 837756402579759250) (lf 837756402579759250)) (lf 35738221977645) (lf 15101272265) (lf 3358983))) (node (node (node (lf 4764917767) (lf 3473749) (lf 4764917767) (lf 4764917767)) (lf 12148088997) (lf 117111478853765) (lf 127558517031076)) (node (node (lf 82209907429036952849072136) (lf 13087473688) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 4228243495) (lf 1053962173398220994) (lf 16175194343)) (node (node (lf 10268893331) (lf 131952670539816) (lf 10268893331) (lf 10268893331)) (lf 12819308711) (lf 8855446076609772716176) (lf 141304224768221)) (node (node (lf 1302559) (lf 15772418144) (lf 1302559) (lf 1302559)) (lf 106115557138605) (lf 53332555816989) (lf 3326229))) (node (node (node (lf 22541666164741) (lf 3228009) (lf 22541666164741) (lf 22541666164741)) (lf 15503581351) (lf 127008023060679) (lf 1908841)) (node (node (lf 14161207443) (lf 13087506460) (lf 14161207443) (lf 14161207443)) (lf 35737416622097) (lf 15906480325) (lf 13577312605488510795824)) (node (node (lf 18143619751945) (lf 109964048269376) (lf 18143619751945) (lf 18143619751945)) (lf 12953526425) (lf 119311307530437) (lf 16779165886)) (node (lf 35736342749213) (lf 1432179320012783646) (lf 139103053766813) (lf 3227943))) (node (node (node (lf 92919001325701) (lf 3187075) (lf 92919001325701) (lf 92919001325701)) (lf 8560118009301034123400) (lf 99135754491495030974873608) (lf 16175145161)) (node (node (lf 83417800140907063963435012) (lf 109961766567966) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 106114751766673) (lf 1712209) (lf 2056419)) (node (node (lf 6789122479188201341064) (lf 15033983072) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4228341787) (lf 118761685926038) (lf 17248952513)) (node (lf 53330676293649) (lf 12819226783) (lf 9298167940976408625308) (lf 3473717))))) (node (node (node (node (node (lf 1106053) (lf 3350935) (lf 1106053) (lf 1106053)) (lf 88521357598865) (lf 11806208975238779502624) (lf 53332689936415)) (node (node (lf 110512261177481) (lf 3441021) (lf 110512261177481) (lf 110512261177481)) (lf 876591) (lf 119310502125765) (lf 16175145161)) (node (node (lf 117108257235091) (lf 10604077086) (lf 117108257235091) (lf 117108257235091)) (lf 132503030800529) (lf 62127843418185) (lf 1728691)) (node (node (lf 7969822190145161560200) (lf 16107044931) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 16845873339) (lf 119311441764553) (lf 3227907))) (node (node (node (lf 11074084997) (lf 3539273) (lf 11074084997) (lf 11074084997)) (lf 319523) (lf 1728707) (lf 1153045214430691536)) (node (node (lf 918828891648401540) (lf 123154966773776) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879686285) (lf 876623) (lf 16175177901)) (node (node (lf 7822230218758660702340) (lf 98967321215016) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1387141674136010772) (lf 123709085556881) (lf 2056411)) (node (node (lf 85837127663781805736280084) (lf 15772319828) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723839311901) (lf 6376104027) (lf 3244301))) (node (node (node (lf 13355786375) (lf 3211615) (lf 13355786375) (lf 13355786375)) (lf 12148056197) (lf 14295801989) (lf 13208364209916567142438)) (node (node (lf 7674566190327676371080) (lf 126454038577176) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879702671) (lf 5436448781) (lf 16040911055)) (node (node (lf 10268893319) (lf 109963242962996) (lf 10268893319) (lf 10268893319)) (lf 12819161239) (lf 14430134419) (lf 1153060609606910140)) (node (node (lf 52231030431759) (lf 131956831289446) (lf 52231030431759) (lf 52231030431759)) (lf 139101174472861) (lf 68725987057741) (lf 3473689))) (node (node (node (lf 40134926082057) (lf 3285391) (lf 40134926082057) (lf 40134926082057)) (lf 57727112224777) (lf 127007486173319) (lf 1621353597059530792)) (node (node (lf 29138736029715) (lf 126454307012636) (lf 29138736029715) (lf 29138736029715)) (lf 35737416572945) (lf 1695823) (lf 132507192074449)) (node (node (lf 1261025489527685128) (lf 12885778496) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 106115288703145) (lf 972894631594852500) (lf 2105585)) (node (lf 35736342749201) (lf 12953575583) (lf 123709890863261) (lf 3457321)))) (node (node (node (node (lf 1597575) (lf 3473729) (lf 1597575) (lf 1597575)) (lf 123708011454623) (lf 106115691389089) (lf 53332690051153)) (node (node (lf 7379454317793297612932) (lf 3383707) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1925293) (lf 119310502125705) (lf 909419)) (node (node (lf 86321931657349) (lf 11274616867) (lf 86321931657349) (lf 86321931657349)) (lf 8855301943827497320592) (lf 62127843385361) (lf 17248887001)) (node (node (lf 32437673615379) (lf 116561655005256) (lf 32437673615379) (lf 32437673615379)) (lf 16845856923) (lf 15101272279) (lf 3318163))) (node (node (node (lf 11074183301) (lf 3260747) (lf 11074183301) (lf 11074183301)) (lf 29140078338053) (lf 46734143692805) (lf 1153045214162190496)) (node (node (lf 96217938927759) (lf 85772107743256) (lf 96217938927759) (lf 96217938927759)) (lf 15906218149) (lf 1679555) (lf 16980484301)) (node (node (lf 47830433718291) (lf 109962437656616) (lf 47830433718291) (lf 47830433718291)) (lf 846777897163571348) (lf 132505178546321) (lf 68726792364093)) (node (node (lf 88521223348365) (lf 126458199326806) (lf 88521223348365) (lf 88521223348365)) (lf 68723570745373) (lf 14832853147) (lf 3408145))) (node (node (node (lf 13355901063) (lf 3408225) (lf 13355901063) (lf 13355901063)) (lf 10847144907794593103878) (lf 56630151028807) (lf 127008828350631)) (node (node (lf 7674638256168252833928) (lf 138548666662936) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040452263) (lf 7315628109) (lf 8855513644349823500462)) (node (node (lf 118208171532435) (lf 126455917625396) (lf 118208171532435) (lf 118208171532435)) (lf 104465954029718) (lf 51132995510293) (lf 17249034431)) (node (node (lf 720663361889681550) (lf 16912449643) (lf 720663361889681550) (lf 720663361889681550)) (lf 139100905906333) (lf 68725718556701) (lf 3490077))) (node (node (node (lf 110510650499207) (lf 3482023) (lf 110510650499207) (lf 110510650499207)) (lf 10920940892388331929608) (lf 8486466154191170060422) (lf 15638257833)) (node (node (lf 29139004497941) (lf 138548935098396) (lf 29139004497941) (lf 29139004497941)) (lf 106114751783081) (lf 7449862223) (lf 141303419314385)) (node (node (lf 88520954929289) (lf 13422362691) (lf 88520954929289) (lf 88520954929289)) (lf 12416622761) (lf 52232641372183) (lf 17248952513)) (node (lf 53328528777241) (lf 12953575583) (lf 139103053717661) (lf 3244331)))) (node (node (node (node (lf 872488965) (lf 3178821) (lf 872488965) (lf 872488965)) (lf 106113677893777) (lf 9445602264933595545760) (lf 12986944728738600452128)) (node (node (lf 9887797121271134789636) (lf 9663963152) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1417261) (lf 119311039013001) (lf 2056427)) (node (node (lf 117108257235077) (lf 13422362659) (lf 117108257235077) (lf 117108257235077)) (lf 1532083) (lf 114912858284177) (lf 17181769944)) (node (node (lf 120407060603027) (lf 13422649416) (lf 120407060603027) (lf 120407060603027)) (lf 35738222026781) (lf 15101272277) (lf 3449251))) (node (node (node (lf 1105927) (lf 3375445) (lf 1105927) (lf 1105927)) (lf 95119098552453) (lf 13758963909) (lf 15637979301)) (node (node (lf 927837191354310790) (lf 98966247473176) (lf 927837191354310790) (lf 927837191354310790)) (lf 3288719399) (lf 1794255) (lf 1957999)) (node (node (lf 47830836371463) (lf 126455112319016) (lf 47830836371463) (lf 47830836371463)) (lf 12819308723) (lf 8855378520966094717072) (lf 1711436585126035516)) (node (node (lf 8117414157133615939724) (lf 138552827412566) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 103916399665309) (lf 1810525) (lf 3178773))) (node (node (node (lf 22541666164743) (lf 3514795) (lf 22541666164743) (lf 22541666164743)) (lf 15503532199) (lf 118211393167559) (lf 1044962122311188646)) (node (node (lf 10403094675) (lf 98966515908636) (lf 10403094675) (lf 10403094675)) (lf 1450033) (lf 15906513101) (lf 62129722499121)) (node (node (lf 14429642887) (lf 138550545711156) (lf 14429642887) (lf 14429642887)) (lf 12416622745) (lf 186922681532436) (lf 140754267521214)) (node (lf 855771350710796430) (lf 1564735) (lf 123709890977949) (lf 3309861))) (node (node (node (lf 84122371432581) (lf 3277175) (lf 84122371432581) (lf 84122371432581)) (lf 8560118009301034123428) (lf 44535120453641) (lf 15638257833)) (node (node (lf 46732801155093) (lf 105563719991326) (lf 46732801155093) (lf 46732801155093)) (lf 132503030849681) (lf 16040714439) (lf 9445818464107209818288)) (node (node (lf 88520954912905) (lf 14362001475) (lf 88520954912905) (lf 88520954912905)) (lf 12953526425) (lf 119311441649815) (lf 17249050817)) (node (lf 35736342700049) (lf 12819226783) (lf 9298167940976811344028) (lf 3375413)))) (node (node (node (node (lf 4630683653) (lf 3408201) (lf 4630683653) (lf 4630683653)) (lf 123705863905425) (lf 565315) (lf 123709890961569)) (node (node (lf 95118293082253) (lf 13087408144) (lf 95118293082253) (lf 95118293082253)) (lf 7315267629) (lf 8560262138234951729288) (lf 13429734148749316948012)) (node (node (lf 117110136348821) (lf 15435874339) (lf 117110136348821) (lf 117110136348821)) (lf 169328817643556) (lf 123709085556937) (lf 140753059381432)) (node (node (lf 981886983818403986) (lf 117661971955796) (lf 981886983818403986) (lf 981886983818403986)) (lf 35738221977629) (lf 15101272217) (lf 3383707))) (node (node (node (lf 79187223900077411688054791) (lf 3490133) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 11342749829) (lf 13490495621) (lf 129757540286628)) (node (node (lf 82209907429036952849055752) (lf 109961363914776) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 7449468967) (lf 1679437) (lf 132507192058063)) (node (node (lf 118207768879251) (lf 138549740404776) (lf 118207768879251) (lf 118207768879251)) (lf 12819308695) (lf 14430150867) (lf 139105067180221)) (node (node (lf 34636696870935) (lf 131956428636256) (lf 34636696870935) (lf 34636696870935)) (lf 106115557138589) (lf 68725718605909) (lf 3277079))) (node (node (node (lf 40133852209157) (lf 3178861) (lf 40133852209157) (lf 40133852209157)) (lf 15503515783) (lf 118210990497927) (lf 62129454243913)) (node (node (lf 14161240211) (lf 109961632350236) (lf 14161240211) (lf 14161240211)) (lf 62126769446959) (lf 13758931085) (lf 13577312605488242360368)) (node (node (lf 10330320810210796666888) (lf 116561118134336) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1581241) (lf 117112149942421) (lf 2105597)) (node (lf 53328528793629) (lf 12953575611) (lf 123709890928845) (lf 3260711))) (node (node (node (lf 110511187370117) (lf 3219847) (lf 110511187370117) (lf 110511187370117)) (lf 8560118009301034107016) (lf 12101532526851584983048) (lf 16175145129)) (node (node (lf 83418980732527781374738436) (lf 116558836432926) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 132504104607917) (lf 53331750412361) (lf 2056403)) (node (node (lf 7969714099905612644488) (lf 15435874371) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1414164371881811994) (lf 972895731106496662) (lf 17248821441)) (node (lf 88521357631641) (lf 1581121) (lf 53332690034775) (lf 3506485))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f144eac87b10a1 0x9041e4833493af 0xc441a542418236 0x46c11d833493b3) (w 0xf8c1f6829493b7 0x1cc03f801287c7 0x1e7c421857080e7 0x27760b383ed8f82)) (q (w 0x137c05349df8c0a 0x27863028570814f 0x210a4f1c0f70641 0x15c440e89e5911e) (w 0x279e4428882903b 0x136c0dc49e9909e 0x17400249eb89be 0xb5405a49ed80ae))) (q (q (w 0x27c6382865493df 0x1d124f9c6ff0ea9 0x27de39189f58d46 0x6cc0dd83850341) (w 0xc4085801293f3 0x1d124fdc5630aca 0x5142be49fd8e42 0x41408a801293ff)) (q (w 0x4ec0a080129403 0x281622b85809407 0x1b6439889e710d1 0x28260778320940f) (w 0x282e18c8317033d 0x1f7a4f0c13313c1 0xde449447df90ce 0x283e3af89fc941b)))) (q (q (q (w 0x1a8c4ab4a1192ae 0x1dd44b14a1392aa 0x1dfc4b64a158eee 0xa5250bca151382) (w 0x6121f0c3e107d6 0x16644a443eb8412 0x16644af4a19928e 0x16844c74a1b92ba)) (q (w 0x16644604a1d8b36 0x264a50fca1d117e 0x2312510c5a10b3e 0x288e51088bf0b3a) (w 0x1d223e6c8850f99 0x202a512c7210eca 0xddc5064a27910a 0x1dac3af896c941b))) (q (q (w 0x20ae43f882a9453 0x2132515c7210e91 0x1d7c38b4a2d911e 0x28c643d87fa945f) (w 0xd3a519c3ef0eb1 0xfec1a54a3587f6 0x28e64428838946f 0x1a0445f4a3b909e)) (q (w 0x28b65168842947b 0x195a51fc2570cad 0x215c42a4a4188ba 0x1864522c8111487) (w 0x1fe2524c407148f 0x213c30b4a4b944e 0x293e3fc8322949b 0x22e2528c45d0afd))))) (q (q (q (q (w 0x283650688b506ea 0x249a529c87b1075 0x102252ac37106f2 0x1c843a34a579022) (w 0x296e3b18a2a94b3 0x297646b811911c1 0x251a52fc2f90529 0x7fc0e74a618b42)) (q (w 0x2996345871c94c7 0x1f3a533c6a30e95 0x212c41847cf8f32 0x29a614484ab0fe6) (w 0x4a535c2550699 0x8d419a4a6d821a 0xa243c987f494df 0x29c612a834e8feb))) (q (q (w 0xd2a539c84f0c35 0xf343a44a758632 0x29e61eb840894ef 0x297408881131291) (w 0x29ee2f7856494bb 0x29f62ed85ed0979 0x1fe253fc2a30529 0x215c3ff4a81910a)) (q (w 0xc8c542c83f1507 0x16544c84a878aae 0x28ec30d4a898b42 0x2a3618c80129517) (w 0xd3a547c3cd065d 0xfcc14a4a9184a2 0x1e5441c85569527 0x2a5e525840a952b)))) (q (q (q (w 0x20fa54cca8b0ab5 0x2a142ab4a9b90ae 0x2a7e3af8718953b 0xd3242dc88f10b5) (w 0x1fcc1444aa18e0e 0x2a962f48a769547 0x95c2308a8d0699 0x2a9e1fd81d4951b)) (q (w 0x4fc47dc8fb0025 0x2402554c1450292 0x2aa655489791406 0x2a3a555c5cb0351) (w 0x4f40094a8f8622 0x11644c84aad828e 0x111c0094aaf88c6 0xc4017863c9563))) (q (q (w 0x2ad651888869567 0x2ae639a8ab78642 0x2aee07785cb075a 0x1cd253eca7d13f5) (w 0x2af61938ab5956a 0x1cd2536c12114d9 0x4742b54abf8b96 0x12f400985ed086a)) (q (w 0x2b0653e85410a86 0xc82561c43b0acd 0x2140bf4ac59496 0x2b2634c863a958f) (w 0x111c2b34acb8452 0x2b3e26b8638959b 0x22da568c53309a6 0x15f2569c36506b2)))))) (q (q (q (q (q (w 0x1c2256ac53f0682 0x2b2c370473d8e7a 0x40c0094acb84d6 0x1dac4af4ad7821e) (w 0x289e513888295b3 0x22143f14adb880a 0x43c0c34add8ff2 0x4f4556807315bf)) (q (w 0x6040818072955b 0x2032039caad030a 0x1ad2556c7e510f6 0x2b142054ae189ba) (w 0xbb40fe80e315c7 0x2b9e21d863c95cb 0xbc5734ae98452 0x1cac3844aeb8ad6))) (q (q (w 0xc9c55a88ce95db 0x158c07185b70bd6 0x2b944664aef8ace 0x135429088910ad6) (w 0x2b9621a84a30a46 0xeb42e58ab5063d 0x2bce0138ae695e3 0x2b962cc839f15ca)) (q (w 0x166457ac3590e39 0xd7c57288b895ef 0x2b9645b85990e3a 0x2b94009854315dd) (w 0xd7c45c839f15d2 0x1c740288425086a 0x1c22572c8b70b32 0x2bbe3938ae98672)))) (q (q (q (w 0x2bdc57284bd0a82 0x166438e8ac1115e 0x1934028842508b2 0x1d72572c8cb0c9e) (w 0x2bee38e8af9867a 0xeb445c8777119d 0x1fe41934afd873e 0x2ada57fc7950452)) (q (w 0x172c2b2873501c6 0x1bfc51788cf0bf2 0x15b423584b715f6 0x68c028860d084a) (w 0x4a57dc71715fa 0x15942be803101aa 0x2bf629f85ad0ac6 0x118c29f84bd15d2))) (q (q (w 0x1442128afb1186 0x2b94465864f0ca2 0x2ba645b864d0e3a 0x11ac57dcad50e39) (w 0x1442128ae9095a 0x2b2a574c64d15ca 0x2b2e28582e90cca 0x2332580c1eb1161)) (q (w 0x1f8c4348acb0ece 0xe8439a88830f2a 0xd7c1b188b9116a 0x27ec2db85ef119e) (w 0x14412584250dfe 0x1c7457288bf0c9e 0x22bc45b864d0e2e 0x6840da4acb95d2))))) (q (q (q (q (w 0x11ac29f8a7c836b 0x11e2574c051084a 0x194457c4b038856 0x2b2e565864d0e3a) (w 0x1c74565831b15a5 0x21ec4104acb8c9a 0x1204582c85115f3 0x1d6a584c619160f)) (q (w 0x1c843aa4b0b867a 0x2c3e3898b0a961b 0x18e2588c0651121 0x1ad2589c6990856) (w 0x2c5631c863d055e 0x1ad415482af04fd 0x2c661e58294962f 0x21ac58dc87b0fc9))) (q (q (w 0x2c661dc8b18963b 0x8045054b1f865e 0x282e1a581d503ae 0xd2a590c7010eb9) (w 0xc643848b238e9e 0x2c9e4418734964b 0x27a439a4b298f2a 0x2c52596c61b1657)) (q (w 0x207423c4b2f888e 0x4ac45886650c0a 0x95c592814d116a 0xe8418f481d8a16) (w 0x157440e80129663 0x109458a8b2f0856 0x193c32680510896 0xcc240ec8cd1196)))) (q (q (q (w 0x1d9c40e4b338622 0x12b458787190ebe 0x2b2c2c488c308d6 0x1442128ae5117e) (w 0x18e240ec6510c9a 0x2c4c3984acb8d32 0x7f430d4ae58aa2 0x1e54064884f1122)) (q (w 0x18ec41c86b50552 0xb401480330aa2 0x232c58a842b0892 0x2c3e46088cf0b86) (w 0x2cd641c8885103d 0x22e4466850b161d 0x11cc212876b0ece 0x12b427c84f10ebe))) (q (q (w 0x144212856d08d6 0x11cc40e864f0c9a 0x186c51d8550961f 0x2ce6154863a966f) (w 0x1b8259dc07904fd 0x199417484791626 0x2cfe3578638967b 0xcb25a0c0a1018d)) (q (w 0xf3c14a4b438486 0x8f431d43bb8776 0x1e463c98790968b 0x12ac3d2887d1051) (w 0xaa43768ae08f27 0x8f431d827f0c7a 0x1c9c38446ed86de 0x1e5441c855095c3))))))) (q (q (q (q (q (q (w 0xfc41558294968f 0xc444ec8331065e 0x46c08480129693 0x22bc1888b4b865e) (w 0xe841d388b715a6 0xc5c3844b4d8726 0xa542a2872b169f 0x18e435286a7097a)) (q (w 0x20ec2a888cb0856 0x2d3439a88870f2e 0x193c3268051084a 0x23042e188c308c6) (w 0x1df445c8b0f103a 0x1cae12e875f119e 0x2ca440f88691679 0x142c3b588b9169a))) (q (q (w 0x112c212872b119a 0x170c327864d00a2 0x22d440e88c1119e 0x1cc2395c75f04ae) (w 0x22045724b0f9596 0x128a59ec5c3106e 0x28dc009871300f6 0x1d740e887010322)) (q (w 0x224445788b107f6 0x7640fa81eb0856 0x18542a884fd0a22 0x1e5c427883b0c22) (w 0x1cd444188870f2a 0x210c2b8812b169a 0x22e42128b3d0f3e 0x2cf62e1844b0ed6)))) (q (q (q (w 0x205e3c188170861 0x12fc5a8c4ab1052 0xfec3ae8727097a 0x7c45d88c91196) (w 0x1e5c41d85510aaa 0x11643288425110e 0x207446088cf0b86 0x181445885ff0c06)) (q (w 0x2d4e45f845d1186 0x4c25e854915dd 0x121c01984370e3a 0x2d4c3988ac91596) (w 0x109446785c3167a 0x232c327864d00a2 0x230c466865108b2 0x230439588bf08ba))) (q (q (w 0xc5c14a472b903a 0x2a3e08d8a8e903b 0x1cae3b3875f0e55 0x2b2645b8ad313b1) (w 0xc7c577c2290c79 0x171407c8554967b 0x2d56569871896a7 0x186a5abc42b0c79)) (q (w 0x19445854b5993d2 0x1cac5adc64d0e32 0x2d7652284048e57 0x28ec30a4b5f8c2a) (w 0x1e5c44387309477 0x1cd25b0c5551076 0x292c2024adb95b6 0x3dc2aa4a4b8642))))) (q (q (q (q (w 0x2d96285861a96c7 0x26d25b3cb2b0c29 0x1bc25b4c90b13c2 0x18525b5c6f90552) (w 0x2db60f289e1145a 0x1c5a585cb0b0e31 0x1ca414a4b6f8b12 0x2dce513873296e3)) (q (w 0x7ec5bac3a10816 0x277e09989de96ef 0x1fa45bcc8571049 0x142c137848116f7) (w 0x1f2a5bec2e90cca 0x2dfe0b487cb8f36 0x106c20c83c307c1 0x2dc0664b818406))) (q (q (w 0x2e1607888d69707 0x154c5c3ca53110d 0x18f434c842b0e62 0x2ad44f14b898c76) (w 0x1e1c0024ab58742 0x2e225c6c7891717 0xe8455c4b898452 0x2e461af8718971f)) (q (w 0x20fc3988b130ab5 0x1ffc3cb8799110e 0x3dc5c483230ff6 0x2c4e3e181688ab7) (w 0x170c327864d0ab5 0x138431c455b8e56 0x2e4e0fc861a9713 0x7425cac3590e31)))) (q (q (q (w 0xe4c39a4b978326 0x1e5c41d85509733 0x15145764b9b910e 0x2e76095816295db) (w 0x10225cfc4cb0e61 0x217c34f4ba185ae 0x20a625588290f06 0x2e8e12e881d0695)) (q (w 0x226a5d2c3110659 0x27543f24ba78a1a 0x1c224eac61b0fcb 0xa545d18317071a) (w 0x1e6c3f5438d84ba 0x186c582847a8fd7 0x2ea618a801288f7 0x1202129c2530529))) (q (q (w 0x19c5d5c50b0cca 0x2ebe07b8322975b 0x2ea2400c79b1001 0x2ea619a832f048e) (w 0x11225d8c2431749 0x18ec31e802909ba 0x2cca5d9c23d0dda 0x2c1430d4bb586b2)) (q (w 0x142c0fc847a976f 0x24a44b5889d00ce 0x27541344bb992ba 0x22ac173850d13ab) (w 0x2eee0fd806716fa 0xba4030851113a9 0x7ec5dd899b1142 0x142c031847a93ab)))))) (q (q (q (q (q (w 0x2754497893d1132 0xb0c0648bb903f6 0x1dac3b38295059a 0x134c26f87090e52) (w 0x23c2a383150966 0x8f412180130892 0x18ec21580330452 0x92c22584250c72)) (q (w 0x142c49e447b80a2 0x7ec4ea861b125e 0x22742858b9293ab 0x3244ea895d12d6) (w 0x138c26b82cd0586 0x1d9c39486b5052a 0x213c348824b0ed6 0x1c2439888830f2a))) (q (q (w 0x4c0478547062a 0x10941148243048e 0x1a6439680510896 0x11240188bb493ab) (w 0x2ecc4ea863d09ba 0x1cb4212847b0d22 0x275607b8a4e88f7 0x19c4a08b7d12a9)) (q (w 0x2d5e1148b56949f 0x3dc41c89d50aa6 0x2eac0fd896a93ab 0x1e543e1881f02d2) (w 0x19c52780f713aa 0x2ad449349d58b86 0x2ad44ae4b939252 0x1d9c5c989d5128e)))) (q (q (q (w 0x15524eac5c30ed6 0x213c5d9c7951072 0x15425ddc61b1773 0x95c4ea4bbd8856) (w 0x1934125844b08f6 0x11742a6872b0c9e 0x11e223dcb5b0b86 0x1fbc1444bbf8a16)) (q (w 0x2f061eb875c8fdf 0x12aa5e1c06708fd 0xec414a4bc5905a 0xf241db8294978f) (w 0x2f2e4b488d91793 0x24f25e6ca270e71 0x24ba5e7c50b00ce 0x2f465e7899b05d2))) (q (q (w 0x214c436c86f10d9 0x2f5630d86e117a7 0x2f5e2858bb71755 0x274a5eccb0508f1) (w 0x16d25edc75f0ece 0x2df25eec727032a 0x95c49f4bdf80ce 0x2c2c5148bdb17be)) (q (w 0x1934125844b133a 0x1d7c5f0c45d0ca2 0x1fe444287c297c7 0x2f845f18b0c97cb) (w 0x1fac1364be18ca2 0x19c3328bab104e 0x2f8e4ae892912d6 0x204c370879b10e5))))) (q (q (q (q (w 0x88e0c882228f37 0x23a5f3c02f065d 0xaac1974be9804e 0xe36121838c97d7) (w 0x208a5f6c7130af9 0x2fbe3e3882390de 0x5a25c2c0f71709 0x2cd42ab4bf197de)) (q (w 0x754100889897e7 0x2fde1ac8ba497eb 0x2eaa5fcc80d0811 0x2e425f8c06717e2) (w 0x275c30d4bfb8eee 0x27625ffc16917fb 0x1ac431d4c0186b2 0x18f421585569807))) (q (q (w 0x7ec0f788d8980b 0x302651c87c2980f 0x17042a84c0b8aae 0x1e0c3c08004981b) (w 0x1cac23d8be08f07 0xd645e48b4a88f7 0x3541c64b4b8622 0xcbc017801301b2)) (q (w 0xd64188864f17ee 0xe36212805113a2 0xe1c60080dd0e11 0x90c00982950702) (w 0x121c1c6863d048e 0xd64188871d0b46 0x144306842504ba 0x11ec2a6864f0c9a)))) (q (q (q (w 0x21bc3f3438d93a2 0x1e025f0c7c70fcf 0x17043c0c005102e 0x19c02b805d025e) (w 0x5a40b185550aae 0x1e543cc87c3107e 0x24945d787f90ffe 0x1e660fd80f71316)) (q (w 0x95c1af893f12da 0x65c10081d0902f 0xe7c25e801311de 0x22b42058459087e) (w 0x19c0308265133a 0x202c4f08169121a 0x1e7c3ca88430f86 0x13742ab88371072))) (q (q (w 0x24fc31e863b0856 0x7ec12b8341067a 0x1934028844b084a 0x8a407b89d10c9e) (w 0x26dc1c68957102e 0x25b20cbc72b08f6 0x65e0cb881786be 0x24fa41bca290e31)) (q (w 0x20dc57782570f32 0x65c38e85a3090e 0x1934306838d12ae 0x26dc2a6872b0c9e) (w 0x7bc30a419788f6 0x1b4e369861a871b 0x4c06c80d51649 0xd645fb832f005e)))))))) (q (q (q (q (q (q (q (w 0xf5c60047998622 0x202c0b184050256 0x155441c87950f86 0x2db63028b6c906f) (w 0x28dc1f989090529 0x303e18883591802 0x1d745b8c69716e1 0xaac60783471823)) (q (w 0xe4c41b80e3176a 0x2ca440548378f32 0x2b92609c40b181f 0x1e54572c8391106) (w 0x170c30a8c15909e 0x2c3e21b8b0e982f 0x144f68135007d 0x20ec2aa80e901ea))) (q (q (w 0xb0458788870f2e 0x1e543d0880b0812 0x1e1c3f9828915ca 0x20b441887890f1e) (w 0x1c9c25e84bf0956 0x305c30185ff0eba 0x116460983a50732 0xba41fd8bdf128e)) (q (w 0x254c4aa88f5124e 0x20dc4a189511222 0x10943b3825704ba 0x194432680510496) (w 0x112c2e18b6d0c9e 0x30240b144bf83f6 0x3c409587878aaa 0x30242aa478983de)))) (q (q (q (w 0x28dc3c488d88f1f 0x23dc5a583590622 0x9743b589691282 0x14421284bf0b86) (w 0x12fe22585c316da 0x1d723c4c225175d 0xa3c19e84bd0e4e 0x10dc22c82490e3a)) (q (w 0x18ec4ea843f090e 0x112c21286990c72 0x193c328864d0496 0x221c39882570636) (w 0x3dc2aa883b0f2e 0x2e0a25fc5c3097e 0x10461f384130822 0x10444b083a70809))) (q (q (w 0x18460088a507ae 0x202c0b181690256 0x7bc22c8bb30f86 0x238c2d1848b091e) (w 0xd645a589330e3a 0x1834212825704ba 0x170c2a6864d00a2 0x12fc2ad894b1366)) (q (w 0x1cac23d819716b6 0x104e12e8b4a8823 0x238a3d0cbbd1595 0x252c20880f10826) (w 0x109425f89b30ab6 0x2d6c23d872b00a2 0x1cb45144197832e 0x11ee0f289de8823))))) (q (q (q (q (w 0x10ac25fcaef175d 0x21ec3e2455b8aae 0x58c41bc80d0fe7 0x202a4eac4091077) (w 0x1d7c0cb49ed9766 0x2c3e39087569597 0x2d2e38c8651067a 0x65e32681971596)) (q (w 0x2d2a565c35f12c1 0x16642354b4b8c9a 0x2ebe02f81689707 0x15f25a5c75f1695) (w 0x2f7c4c84bbd8a7e 0x30664b089b51266 0x306e14a873b169d 0x2bda60ec50b1369))) (q (q (w 0xc4458f4af78c9a 0x307e2cc871c963f 0x1c242a182470025 0x308e223863c9843) (w 0x9a2612c83702cd 0xe1c6104c27955a 0x166423584b9052a 0x1c7419782ab0b12)) (q (w 0x9741ac8311176a 0x1934028842514da 0x172c6094a6d8c9e 0x26a2610c1fb074e) (w 0x30841748c298ece 0x29b44d5872b16b6 0x24c2610cb4b032e 0x65c5368c2104ae)))) (q (q (q (w 0x308420988e09843 0x65c2128051134e 0x29b45ad8ad914da 0x15245704a6d832e) (w 0x263c22c8437097a 0x112c2128ad917be 0x269c395864f0496 0x168a570c19716b6)) (q (w 0xc645704c21890e 0x18e431d80330026 0x24c402884250d32 0x65c326864f04ae) (w 0x2d6c1ff8ad895c3 0xba45ba4c2b832e 0x257c617c1fb185b 0x26ac12b89311856))) (q (q (w 0x65c53689491696 0x1d72570cae10e56 0x3cc0b44c2b87f6 0x2d6c5708c289863) (w 0x29f446c4ae1832e 0x16645604a7d92d2 0x2b06028842508d6 0xc82614c09f0195)) (q (w 0x2ba2619c7950ff2 0x2b06560845d0b12 0x2abe2318c1d155d 0x1f24541ca830641) (w 0x4ac60ec16315d3 0x15c45168618986b 0x142c5b688fc986f 0x59a557c44b155e)))))) (q (q (q (q (q (w 0x19c5d68b6d97de 0x30ee09988fc9873 0x2f8c06d8ab115dd 0x13e422c81d303aa) (w 0x301c47b8ac107f6 0x112c21281d903ca 0x193c32680510496 0x95c4b48ae10e56)) (q (w 0x30e450d871c987b 0x4a61cc12b0682 0x2bbc597855d164a 0x1c4c2358be3095a) (w 0x25a422584250b32 0x3241114b258ece 0x23c15a81d703aa 0x18ec15488f70026))) (q (q (w 0x8a45b889df165e 0x25745f1875d00ce 0x12b427c84f108b2 0x25a4306844b084a) (w 0x1fec193408f9252 0x221c21a879715de 0x25a43938735097a 0x3bc2e583ad0eba)) (q (w 0x23c560846b11b2 0x30e4592871d067a 0x25843b3896b187a 0x144125844b084a) (w 0x1cac32786510c9a 0x9745708b4b032e 0x95c3b5892912d2 0x5a459487c2811f)))) (q (q (q (w 0x301c07785cb075a 0x25745608a7d00ce 0x117423185890a7e 0x1dac4b48929011e) (w 0x2b843958051084a 0x15aa047ca2904ae 0x2f7c5ed4197888e 0x92c2258459133a)) (q (w 0x95c49f872b011e 0x2bfc57342239696 0x2f6c174840b1016 0x11ac477839f01de) (w 0x14421282231582 0x7ec570864f0c9a 0x24fc4e8872b011e 0x2bba111cb4b04ae))) (q (q (w 0x1e543fc83270882 0x5a457e87c3097a 0xce41cf80ef0e12 0x2b0438e806711de) (w 0x118c2c4853f133a 0x274449f822308ba 0x193c3268051084a 0x7ec12b8ae11696)) (q (w 0x2bea111c72b011e 0x1fe6570864d0b12 0x220c02987951625 0x135407187350946) (w 0x10d42b185670b6e 0x213c30c4a7d8dfe 0x2bf621d856295f7 0x166453e84bd0b5a))))) (q (q (q (q (w 0x7ec028842508d6 0x29f637f86970742 0x277c06b81d711a1 0x235401880670026) (w 0x27ec2b288e311be 0x35e028844b084a 0x2ec1328bf511e5 0x102c30d8327038a)) (q (w 0x1fec0b18169080a 0x1e5c3e1880b109e 0x2d9c44188870f2a 0x18342db85f90e6a) (w 0x158a05dc3a103f6 0xd0419e80bb01ae 0x2c8a05dc1fb0e3a 0x1c4c61a80d78e02))) (q (q (w 0x1bfc1d081fb0176 0x116427c84b7095a 0x23c11187f914fa 0x1cac5a58ae104ae) (w 0x6e446840bb8c9a 0xab4155814d01b6 0x996223863b0026 0x1bd460c8b7113c2)) (q (w 0x210c406840b05ae 0x1f043e2879f0f2e 0x7ec1ff844b084a 0x1bd637f85b70ad2) (w 0x30dc0dc8bcf11bd 0xab4155860501b6 0x111c31d82650026 0x2dc4095844b084a)))) (q (q (q (w 0x15a434c844b1832 0x1bd40b387670dfe 0x1cd439985b70d32 0x99609581fb07fe) (w 0x1bd647e806711e5 0x1bd44f087671831 0x111c59e46f587fe 0x59c37a814d0026)) (q (w 0x1e5c42187c30ff6 0x220c443879f0f2a 0x109409582651102 0x9961d081fb0896) (w 0x11642258aaf16d1 0x75c0d581d48deb 0x213c30d87670dea 0x220c3cf87951086))) (q (q (w 0x16dc2fc87351102 0x35c389833d0aca 0x116405d80e304ca 0x12b425b84f909e2) (w 0x92c30686ff14fa 0x193c328864d00a2 0x97412b8ae11696 0x88c1d0872b03f6)) (q (w 0x2c5205dc7f9011e 0xd0c38e87090aba 0x2e720d5c75d067a 0x1c4c44280d70f86) (w 0x17e439a85631106 0x2ec0d180ef0b96 0x19343b381ab0dfe 0x2d2c30686510c9e))))))) (q (q (q (q (q (q (w 0x12dc25684b915c2 0x88c1d0872b03f6 0x3bc5e881688357 0x19443b3875d0176) (w 0xf5c39581fb08b2 0x213c202840b0c36 0x1cac0fd880b0f86 0xe8459482230742)) (q (w 0xc6438442658446 0x2ec558855d8a86 0x88c0d582650b96 0x2b843278051084a) (w 0x3860c880e08357 0x1d9c52742658216 0xffc0d58947124e 0x29b4395844b0496))) (q (q (w 0x1dac4a041ab88b2 0x29b40d5808f0deb 0x1e561fa875c8357 0x6aa3cbcb71052a) (w 0x95c49441ab84ae 0x19340d58b0a8f3f 0x2dbc5c141ab8ca2 0x21623fcc4250e2e)) (q (w 0x220607187fb96fe 0x1094235858915a9 0x11ac2c4871d00a2 0x193457081ab084a) (w 0x2e242b1488380a2 0x1bfc39384bd086a 0x10944a985990eba 0x6ac53686510c9e)))) (q (q (q (w 0x220c2cc871d067a 0xc824efcae10c9a 0x2aec39549fb8ffe 0xba44764a4f93be) (w 0x2baa53ec7671826 0x4c21e8a7d0b6e 0x293c05d88d50aba 0xd8c32784251582)) (q (w 0x23c1d0872b03f6 0x1c7402881ab0ff2 0x2b8432688830b32 0xba44e640bb93be) (w 0x23aa527c7671826 0x16dc2e5856b023a 0x1574009843d149e 0xe8405d86971276))) (q (q (w 0x10944ef808f03f6 0x6ac3fc872b0c9e 0x166438e836300a2 0x23e570864d1106) (w 0x1fe4047822312ad 0x2d2c5368ae10356 0x1c72047c64d00a2 0x19342cd80bb95a6)) (q (w 0x186a0d5c08f02b6 0x56c5694223948a 0x255a3fcc08f0e57 0x4f42a548838ebe) (w 0xe041c389d90e12 0x2ed419782ab052a 0x220c500831104ba 0x168423584b9096e))))) (q (q (q (q (w 0x10943fc871d0b2a 0x23c327864d00a2 0x56c3268b550356 0x142c61b41ab811e) (w 0x277e2ca871c9107 0x293e04783650c9a 0x207c23c850b17b5 0x21d402d8b8a94db)) (q (w 0x28a45ed882d16fa 0x170407580fb0956 0x20e42a885570b72 0x2f6a02dca6d110a) (w 0x262c492805b0cca 0x1ca4384405b939e 0x92418b80090a96 0x18e431e86a7052a))) (q (q (w 0x92c02d842b162a 0xc6c32784250896 0x24fc326825d0356 0x1dc063405b84ae) (w 0x12b402d899c81d7 0x109423584e7096e 0x306a02dca4f00a2 0x2431d8c030a96)) (q (w 0x1c22273c4490066 0x92418b80090a96 0x18f439d86b1052a 0x16c273c4e70c72) (w 0x12dc256825d0636 0x293c028842508d6 0x19340d582570c9e 0x16c27389aa80b7)))) (q (q (q (w 0x293c23584ad096e 0x97418d8051084a 0x193432781ab04ae 0x23c1b2864d0e32) (w 0x6ae2cd871c80b7 0x1c72273c1eb1219 0x20b61b2873b8b42 0x11aa527c64d011e)) (q (w 0x293c02d84b913be 0x14421283650356 0x1be202dc08f0c9a 0x2a2c5a949df8ee6) (w 0x2ae2536c5c5149f 0x2d9a53ec3ad01f2 0x2abe1d08a8b83d6 0x6aa558c3790355))) (q (q (w 0xd9438e4ad586ca 0x20fa575c59515c3 0x2d4c07c883f9506 0x5f257fc3ad1507) (w 0x2eac071812b00a6 0x210c41085550ae2 0x2214447887b1072 0x1844427884d10a2)) (q (w 0x181455748438a16 0x1e7c1b28842955f 0x20b44ae48438c0a 0x305c0ec88431617) (w 0x112c3028aaf12d6 0x1d9c047864f0c9a 0x210e02d85c30ed6 0x2abe39c86d70815)))))) (q (q (q (q (q (w 0x2aba039c36500e5 0x214251842b1736 0x14445448991114a 0x213c30d84fd0a16) (w 0x7ac59388851016 0x210c4da89610742 0x1dac3b3808f0c9a 0x211a421c05b0b86)) (q (w 0x182e30584ab1056 0x61a415c2cd0189 0x264075484786ca 0xe161c283d281d7) (w 0x32c0dd81b3054a 0x1ca41f9875c87a7 0x27c35a8638955f 0x2b5c075844907a6))) (q (q (w 0x1dac3b3831b0e5a 0x23521e9c4730a9a 0x2b5e029808316fa 0x31c16182a70f2d) (w 0x23443cbcad7019a 0x7d40ec824b07a6 0x1e56394879495af 0x2c4e1fd814303a9)) (q (w 0x13e42f98ad7112a 0x12e425684b709e2 0x1094225847308d6 0x1534396860d00a2) (w 0x2d256bc1fd03b2 0x2240c340b5859a 0x1ca591c5a106f2 0x224c45080738b42)))) (q (q (q (w 0x7d40ec808f084a 0x10940394b2583fa 0x211e2d08846964f 0x211c071883f0aa9) (w 0x16c2e1808f010a 0x280c0c881ce907f 0x13c427c80eb0026 0x11ac47e88df01d7)) (q (w 0x109456b8b25107e 0x23c421865100a2 0x16c1d0864d0c9e 0x3aa423c1f503b2) (w 0x2c9c23540eb884a 0x242c4558a0381d6 0x7d40fe884711da 0x23c028842503b2))) (q (q (w 0x2342423c8430ece 0x20fc10382111506 0x142c536483f811e 0x242c47e88d115af) (w 0x2a0a592c2070422 0x3ac4854a838742 0xf4c47e4b3d91da 0x12e4028842501d6)) (q (w 0x3ae27c84f1095a 0x3ac468879711bd 0x17cc5928a83167a 0x12b425b84f109f2) (w 0x92c41f846b0972 0x194402884250896 0x210c2a6872d0c1a 0x1934327808f0ece))))) (q (q (q (q (w 0x3ae423805b0742 0x222c41c87a10e71 0x21544278857110a 0x170c28583d38c36) (w 0x215c408840a8f2f 0x20e630d87a190aa 0x1e5c45082ed0a22 0xe842e1864f0c9a)) (q (w 0x14341e9479780b6 0x19343cb88ab1336 0x16c1d085c30c9e 0x1e5e173840a87a7) (w 0x211c075882d07a5 0x3ae326808f0ece 0x23da1e9c3ad11b1 0x142c585482d87f6))) (q (q (w 0x2b94442884f0c36 0x170c047864f0c9a 0x2362423c96b00b6 0x23c41f83ad164e) (w 0x1cc46c483f80b6 0x109441f889d03e6 0x1ce42381d9011e 0x1cc23584f91625)) (q (w 0x144212884703b2 0x3ac42188f7011e 0x257a039c7670ed6 0x1dac047864d15aa) (w 0x287438e40eb80e6 0x215c42a86190a16 0x18140f5840b1022 0x2c8451b483f85d2)))) (q (q (q (w 0x20fc47f814307f6 0x6ac4d482571262 0xe8404786510c9a 0x1d9c047836500b6) (w 0x267a075c0eb00e6 0x23c32680eb15aa 0x23c3268aeb00e6 0x3ae1b8871c80e7)) (q (w 0x20fe2ca872b0e39 0x210e039808f0c9a 0x14440fe8c150c35 0x1cc3fc48478b86) (w 0x235c501889a8ff3 0x7ac0fa81fd11ea 0x2156028842503b2 0x280e02884251405))) (q (q (w 0x7540e9813b033d 0x1e5625b84f90f2a 0x21450ec1430309 0x280c3ca846b0b42) (w 0x1e561038051084a 0x23d43ca88471135 0x252442a8c170c0a 0x23d41fd894b0356)) (q (w 0x255442a8c170c0a 0x16c328864f0ece 0x23c3fc81ab1292 0x1cc421894b0c9a) (w 0x2f1a02dc0730dea 0xaac1ea4073877a 0x2ed43cc8aaf0deb 0x193c02884250826))))))))) (q (q (q (q (q (q (q (q (w 0xcc23cac76b0ca2 0x3742a54847848e 0xe1c1c087091746 0xc445da82ab052a) (w 0x2ea412e864f084a 0x168423584b9096e 0x6ac02d8a0101d6 0x14421288430ff2)) (q (w 0x1c6202dc08f0c9a 0x16c047864d06ca 0x23e58e826e80b7 0x229c28780650dc2) (w 0x18ec34c82a90192 0xa401682950066 0x13e458a8aaf0892 0x11ac33284ad09e2))) (q (q (w 0x1c742ca85a11442 0x92c1b2825d0356 0x193c3268051084a 0xba43af89bd0ca2) (w 0x1dac4b18767137e 0x12e65ad876900b6 0x26f4327864d1629 0x11fc21584ad0ebe)) (q (w 0x9bc3f48857104a 0x1dac4b182e900ce 0x264c3b389bf0cca 0x112c25c88c508b2) (w 0x2d6c3b4805b0496 0x18e421b846a8ff3 0x12f438986b30afa 0xa5437f872701ae)))) (q (q (q (w 0x1442128aaf0eba 0x26f4328864f0c9a 0x1fe402d8b5b0ed2 0x209609580d784ba) (w 0x1c2409985731359 0xfec1a1871d1206 0x1934412874f067a 0x1da425c88c50c9e)) (q (w 0x26822b9c05b16b6 0x3bc07b88e51582 0x38c3ca894d0e9f 0x203443d87c502c6) (w 0xfec48181e30812 0xba44de875f07ae 0x1dac4b18767137e 0x2d6c3b484b9118a))) (q (q (w 0x1e562b987f900b6 0x1d3e02d89bd0e9d 0x35a3e2c83b0815 0x1934243871d0682) (w 0x1acc18580ce81af 0x2c5431c80a10a46 0x14c033899301ae 0x23944538ae902ca)) (q (w 0x1f140ec81ed03ee 0x193c32683a10e9e 0x98c3af89c1137a 0x258c3b389bf05d2) (w 0x1da425c88c50ed6 0x9743fc805b16b6 0x268206bc7950ae6 0x11ac3e28af701e2))))) (q (q (q (q (w 0x23942bb839303da 0x104c60087990e3a 0x1e5406b894d06b2 0x193c3268051084a) (w 0x1d9c4df82e9137a 0x12e4462876b12c6 0x1fe402d8b5b0ed2 0x14fc2b340d78ae6)) (q (w 0xe9c0f6840a8827 0x35c12b89348973 0x15ce2e78a7c81af 0x16c5ad876901ad) (w 0xd940a1834a81af 0x15545c387348c9b 0x162438e464f8b9e 0x1e5616680b68e9f))) (q (q (w 0x19941378be102d1 0x11642d1479980ce 0x19c13747f988c6 0x1c72421c665104b) (w 0x28062ce88558d02 0x280e0398bb10529 0x106420b82f300e5 0x2a0e2e7855494fb)) (q (w 0x105c20d82fd07c5 0x2b062c7871a955f 0x1d1c38082a30659 0x165c38d4ae58552) (w 0x2c2e319865695ef 0xa941864b138cd6 0x2c8620c84170592 0x2fda592cb350905)))) (q (q (q (w 0x15ea593c31117ce 0x151c2bf4b358a8a 0x1d625a5c151167b 0x1844504b5587d2) (w 0x19ac38c48a180ce 0xecc1e1829496b7 0x2e0e33d895496d3 0x23da5c3c78f02c1)) (q (w 0x2e260958133146e 0x5825c5c0f10c9d 0x280a0b0c48117de 0x280e1a483df07ca) (w 0x2e7602780510699 0x1c725d4c6330ca9 0x21ec4354bc78cea 0xd2c165826090f7))) (q (q (w 0x6125e7c7071542 0xf945b44bd1808a 0x1cd25efc4190836 0x70c0d34be38b9e) (w 0xb0c0a3826097cf 0x2b7a5fac3490696 0x18dc2b3407f80fe 0x1d5c3258348982b)) (q (w 0x940c04c1787d2 0x19ac38e4c19830a 0xcbc1c086f49837 0x21ec41046f58662) (w 0x19428784830dc2 0x21ee16184189043 0x105c20d82fd07c1 0xf9417f8294986b)))))) (q (q (q (q (q (w 0x30e620b841b07be 0xd220c9c1930721 0x16145de4c3d87d2 0x30fe3b88b548b0b) (w 0x1d1a620c6990c7d 0x16440c24c438d46 0x29fe1628a7e988b 0x106c19783350626)) (q (w 0x312608c8566988f 0xcb2625c6fd0ead 0x10ac2414c4d8e0a 0x31462878482989f) (w 0x12629c7050661 0xaa431f47918f22 0x315e032848298ab 0xd2262cc2f500e5))) (q (q (w 0x1ca62dc3e510f6 0x317620d841907ca 0x75262fc67b0e3d 0xfe45494c61815e) (w 0xf5614883d49527 0x1d5c631c2cf0691 0xd32632c72107f2 0x319e18889d90596)) (q (w 0x22aa5f5cbeb0661 0x1c22634c2e905ce 0x4544234c6b870e 0x204e40a881298db) (w 0xb340ea4c6f880e 0x2762638c3f7069e 0xa8c1854c739526 0x31de1f489d898eb)))) (q (q (q (w 0x31e61888c651631 0x1c6a63dcb710ead 0x1240624c7d8efe 0x19ec38c4c7f808a) (w 0x320e33588c69903 0x321600680070249 0x2242643c04d0691 0xb245b84c898a1e)) (q (w 0xf141da82949917 0x32363808756876b 0x602647c6330ca5 0x1b145b84c918286) (w 0x237a649c75b0eb2 0x28da64ac99d074e 0x30e264bc3110286 0x1d6261ccc5d18b2))) (q (q (w 0x31665b8829507ea 0x311c38086910e8d 0x311e1e08417065e 0x29a4f7c4fb13dd) (w 0x1243ca40a7805a 0x2d602480b48f2b 0x1b3a238c42508e1 0x109423646cf8d26)) (q (w 0x11ae212846a88db 0x11222a5c4270a95 0x163450244498846 0x11be212846e940b) (w 0x31da35ac6910d69 0xd5c64b4c5d86a6 0x1a8634686a098ef 0x93a34fc68d0d3d))))) (q (q (q (q (w 0x107c219424f844e 0x10c620f84308867 0x8ca118c2250461 0xd645934233844a) (w 0x325e1b58c7c964f 0x2c5a572c3cb15c9 0x82c61a4b178d22 0x2a362128a8c986b)) (q (w 0x2d22410c2eb1041 0x22f45a64b4998ce 0x1e363c68004969b 0x123c2c7850009) (w 0x1e7401f40058f16 0x1e2e3f68288807f 0xdfa144c7f10511 0x20bc255437f9006))) (q (q (w 0x1fb641884aa8f3b 0x1c32255c8330955 0x21e438647f190ee 0x1f4e44787d28e1b) (w 0xdfa01fc88f007d 0x21bc3d8437f910a 0x1ece42b87b28f63 0x1f423e4c8570f91)) (q (w 0x20543da47d1902a 0x1e2e43e878a8f6b 0x1ee23c2c87f0f09 0x21d43ee47b990ea) (w 0x200e43a88188fbb 0x1ea240ac87510b9 0x219c00247a990ce 0xa264338288800b)))) (q (q (q (w 0x1eaa3cec8670f39 0x212c42447ab9096 0x1e36425878c9033 0x1f623f6c84b0fd9) (w 0x201c3de47d9900e 0x1eb640387ac8f7b 0x4a25ac4b50025 0x108c0094427884e)) (q (w 0x201e48a80128847 0x4a417c9850025 0x1094009441d883a 0x10a62148012884b) (w 0x4a257c4af0025 0x24b400944bb8976 0x20ce4b880129063 0x4a424c9750025))) (q (q (w 0x2634009484b92b6 0x21764c4801290af 0x4a433c9790025 0x22f4009486f9302) (w 0x21de4be801290eb 0x4a43cc9450025 0x2374009487d913e 0x4600884bc8027)) (q (w 0x12f2005c00b0979 0x2e8c1a7400f801e 0x20863328820897b 0x212a376c6830dd9) (w 0x1ce243fc147027a 0x159c2db87031882 0xe8447748858ad6 0x4f4211488f873e))))))) (q (q (q (q (q (q (w 0xb14187489f828e 0x8f418a8330917b 0x2456549834a91bb 0x24b608381171061) (w 0x25164a38451129d 0xc444adc23b0661 0xe841d388d692e3 0x2a8412a842692eb)) (q (w 0x25f61528c8a92f3 0xd324c0c5ef0e95 0x2ab4135498598fe 0x26360fd8b649313) (w 0x2e8e16282d10189 0x154a620c50b0905 0x3c4645c1691812 0x2edc2414c998b8a))) (q (q (w 0x326e2848bd4976f 0x1d6264ec5890e35 0xbcc14a4c9f8e42 0x142425542fd85fa) (w 0x4244244ca18a06 0x329607681689947 0x64a653c6010c29 0xba420541938626)) (q (w 0x1a3434786da9953 0x89c112826a9957 0x32b63e5887284d7 0x4e609c80050f7d) (w 0x1efe3f688630d41 0x329a657c3e70695 0x4b40b14cb18b72 0xd4c5d24cb381d2)))) (q (q (q (w 0x32de5dc8614996b 0x32e63b283ef193d 0x2362002c0050f75 0x126a65dc89d0402) (w 0x47c2b24cbd88b6 0x33062708748997f 0x1e32661c4570af5 0x444254cc581ca)) (q (w 0x33a663c00b001e 0x1d9464f4cc98132 0x296434c86d89997 0x333e1a9834a999b) (w 0x59a668c5090c35 0x1b62669c0570262 0x59a66ac68d0d1e 0x80c44a4cd780ce))) (q (q (w 0x170c30d4cd9842e 0x337620f855099b7 0xcba66fc3fb193d 0x338e1888ce186a6) (w 0x339629f85870af9 0x327a673c7611619 0xef46494ce98ec2 0x1dbc1a983e9082a)) (q (w 0x33b6346873099d7 0x33be113822504d9 0x1cd214dc29b0e71 0x140804cf18732) (w 0x17407a8168800b 0xfe01f87c08203 0x9b2679c3fb0eb1 0x131c04a4cf580ce))))) (q (q (q (q (w 0x3a407285d099ef 0x2f143ce8b8d108a 0xae415d81c88ba3 0x1e761fd890c8577) (w 0x1202422c6990e89 0xc446674cf980ce 0x33ee0698004999f 0x32fa67ec0330845)) (q (w 0x19c0b44cbf8a7e 0xe641ec840499ff 0x340607485548733 0x294214dc29f0535) (w 0x9c214fc53f0b0e 0x15a2528c16917c2 0x331a681c53f023e 0x112c2c04cc792d2))) (q (q (w 0x1022683c12b1a0b 0x1eb441a4d0987b6 0x131e26380950a26 0xf2e1e586ab14b1) (w 0x1cc2289c0110849 0x275c0b347ad898a 0xb641708aa2906b 0x1b0412e86549a17)) (q (w 0x33ac17f8c929a1b 0x219a675c76f07d2 0x26cc008800b001e 0x186458284829a1f) (w 0xf7640283dc960b 0x20162048aad04dd 0x15fa688c6fd0eb9 0x15ea689c45f02ae)))) (q (q (q (w 0x2c1c30d4d158a7e 0x1fcc4068404960f 0x346641b81689a2f 0x120a68dc7cb0201) (w 0x338a68ec7c71046 0x1d1a68fc3bf023e 0x4045c64d218e4a 0x11fa669ccd31966)) (q (w 0x1bf432a4d238856 0x19c43b386bd0eaa 0x1d5437e86529a4b 0x19c469286bd00b6) (w 0xe9c56d4d258ece 0x2dcc2024d278b96 0x14fc2c4856496e7 0x34ae3b38b6e9a53))) (q (q (w 0x28da696ca450c29 0x1d7c52c4d2f82aa 0x34ce5f081669a63 0x14ca69ac24b1009) (w 0x170c30a4d3789e2 0x34ee2e586149a73 0xbfe17f82f50529 0x34f634986970ea9)) (q (w 0x18621e5c3cb07c5 0x35060b48d3f93ae 0x350e2c187030cad 0x351608f81210025) (w 0x144e22b845f0a25 0x351e29184390945 0xe9434e8bcd0815 0x35160868d44979b)))))) (q (q (q (q (q (w 0x351a5fcc7f317f1 0x15e45e74d4780f6 0x352e16986ce9a93 0x34c26a6cc9f161a) (w 0x290c30a4cc19982 0x35460ab85809a9f 0x151c2134d5388be 0x355e1888d2e9aab)) (q (w 0x27f635485eb13f9 0x356608f8bc9065d 0x34226adc7670e2d 0x11e44b742dd85ba) (w 0x32a6aec421083e 0x1862011c0cd0046 0x9441a44d5f8c0e 0x194c06b86549ac3))) (q (q (w 0x35961d087329ac7 0x19246b3c4f708d9 0x35ae2ca871a9ad3 0x17de2fe84b10bed) (w 0x1c6a2fec111065d 0x1da438d4d6d8eea 0x35b62cf8d6c9adf 0x15626b8c86d0db1)) (q (w 0x1a6432045599536 0x35d635286fa9ae7 0x1c6a6bbc59f1add 0x11445844d798ed6) (w 0xd3402281829af7 0x35fe0a5857c9afb 0x144167865104c1 0x360e3bb871a9b03)))) (q (q (q (w 0x36160a58aa10afd 0x2f523c9c7930129 0x15f26c3c2ed0a22 0x2f4c30d4d898a8e) (w 0x10c0c34d8b8dbe 0x2d6439c4d8d8302 0x1c044f7875c96b3 0x1a9c121863a9b1f)) (q (w 0x364e0fa8a6c9b23 0x3656329805b0ca9 0x365e0f586050c31 0x32026ccc6330c75) (w 0x1dc0be4d9b8ece 0x18cc31c4d9d821e 0x368634c8d9f8cd6 0xb0c0624da38856))) (q (q (w 0xb4c6314da5815e 0x369e090884698c7 0x15aa6d4c53f0afd 0x20c26d5c5990876) (w 0x2c4a6d6c121021a 0x321c6004daf84be 0x1dcc6404c878622 0x1d7c63c87489b63)) (q (w 0x192c3674db38e42 0x32366468c3c9b6b 0x9826dbc25d0d92 0xbf45c04db9809a) (w 0x18cc6ca4dbb8766 0x1a0460f4dbd8cd6 0x370629f85629b7f 0x1a046e1c5930e39))))) (q (q (q (q (w 0x36ee6dd8c349b8b 0x105c3ad82c916d1 0x371e5c0820307de 0x1d6c3ac8c6316e1) (w 0x46c4234dc99526 0x2f1e2c98bc69b97 0x1d625a1c3bd1685 0xf7c53f4dcd8ed6)) (q (w 0x38c5f543df974a 0x2ec61e48bb09b9f 0x1ce26e8c1571b51 0x171c34d8b6513d2) (w 0xe9414d840a93d3 0x374e31987088537 0x15926eac77f0c55 0x32626ebc5630062))) (q (q (w 0x1f456f4c9983de 0x37660f7861a95bf 0x58a66ec5c319b9 0x7ec0b14ddb81de) (w 0x3c42e285529bbb 0x378634087169bbf 0x36f22acc55913f5 0x1b143ad4de38d6e)) (q (w 0x47421e856a9bcb 0x379e298862c887b 0x194a56dc5cf15b5 0x37ae3638de988b2) (w 0x37b61b6823d0669 0x27e26f7c6bd0ea9 0x1c844fa40a38146 0x37ce361875a9be3)))) (q (q (q (w 0x9226fac0f90641 0x117424f4df7855e 0x1c841e287469bf3 0xde45324dfb8d62) (w 0x37f6409840a94cb 0x1dd439083fd0eb1 0x3dc54e89e29bff 0x38062c4857c953b)) (q (w 0x356a563c207158d 0xddc6b54e038d0e 0x81c041817c9c0b 0x38263af8c9e9c0f) (w 0x382e2b284db0acd 0x1d62706c1eb0c29 0x1c5a1c5c38f0716 0x19c438b438f8ed2))) (q (q (w 0x384633587169c1f 0x384e2bd804f0af9 0x2efe20f8421177d 0x384a70ac4650b01) (w 0x1c5a70bc53f0b12 0x18ea70cc58f0ef6 0x1acc1244e1b8d46 0x387e102862a9c3b)) (q (w 0x388620f80f70aad 0x1d62711c3290c75 0x2992712c7551a96 0x38c1904a658b42) (w 0x38a61cf83209c4f 0x159253dc11314f5 0x384a715c5b10b5e 0x302c0b14e2d8dfe)))))))) (q (q (q (q (q (q (q (w 0x150c2b24c0b883e 0x34863518d209c5f 0x385237bc2c50ded 0xad435a4e158292) (w 0x38ce2a18ac29c63 0x16d271ac6330c79 0x13cc3ad45b58e4e 0x38e621d84989c6f)) (q (w 0x1c5a71dc3710e35 0x143c36f4e3d8d06 0x15147094e3f85da 0x41e083841c9c83) (w 0x2032721c6770e39 0xba436f4e4595f2 0x3926385897e9c8f 0x34a2083c117020d))) (q (q (w 0x30240b24e4b8226 0x39361b587189813 0x393e39083cd1885 0x1072728c1f50809) (w 0x2b32729c149027e 0x14fc2be8e53022e 0x181430a4acd8b16 0x3956236857a9ca7)) (q (w 0x15f26e0c43b1b81 0x52c5de4e578a8a 0x30fe3908c3e9cb3 0x18e272dc6a50c71) (w 0x3976381863d1bee 0x7fc4bd860511f1 0x95c13d4e5f842a 0x35f2731c23f1cc3)))) (q (q (q (w 0xba46fe4d7d828e 0x1c1c5ce85809ccb 0x52c733cd7f179e 0x25fc38589771cd3) (w 0x39ae57086831836 0x100a736ca7906a1 0xd947354e6f87ae 0x39ce11f863c9ce3)) (q (w 0x142c61b81eb12b1 0x1c644c386050ed6 0x19ac6cd897b12de 0x1c2c4bf859f0b42) (w 0x52c0a1897711f2 0x39c4210812b02ea 0x1d4415784bc82eb 0x367c6de87190c7a))) (q (q (w 0x1c2c4bf866b0c66 0x167c2ca897b12ee 0x5d4738898306ca 0x1a8c3b0874482eb) (w 0x366c4c34e718e42 0x1c6a73bc65f1ceb 0x166c38d4e798ebe 0x21162db88449cf7)) (q (w 0xd3273ec7730e31 0x4641984e7f84ae 0x1140238d849d03 0x3a0e223889e9b0b) (w 0xd3a742c65d15a9 0x44c02289751cde 0x6040c28119020e 0x236c72f8976820f))))) (q (q (q (q (w 0x186430d85cb159a 0x204c429810703b2 0xba46ae88271046 0x1a0c4bd892b0a16) (w 0x3a142cd81ab1aee 0xd940ba843b12de 0x236e1ae8d78820f 0x41e2cd810712b2)) (q (w 0x41c4c3867b0355 0x166c73c410786ca 0x3a0c083898b06ca 0x306c724410782ea) (w 0x1c643358e48959b 0x28e466e898b0ebe 0x366c4c38bbf103e 0x2efe4b7810712e6))) (q (q (w 0x2efc4bd859f1599 0x2b843418e66959b 0x25dc0a585951836 0x1a045704acd959a) (w 0x2b365668bbf8b42 0x261c3328e611255 0xa4019863b0dca 0xa5266ec6330cba)) (q (w 0xd341a7831705a6 0x260e4c182570472 0x260c49586651ce9 0x227c22484dd0c76) (w 0x36f4319871919ba 0x25ec4b78e7712fe 0x1974735859f0b42 0x41e0838175159a)))) (q (q (q (w 0x9220bac0890309 0xd94083497b855a 0x260e1fd8350820f 0x2cca566c355065d) (w 0x9ea66ec355047a 0x10126aec6790102 0x444244e5f8742 0x399e4d3800f0016)) (q (w 0x21220c9c3f50325 0x35521fac105022a 0x35562c0857d08d2 0x39ae081810f1091) (w 0x297a737c67b15d5 0x77c51d4a5f85de 0x1c5a51dc5c516a6 0xcc1244e758b2e))) (q (q (w 0x18ec31c82ab1cef 0x1a8c53387450dfa 0x18cc51f4e838ee6 0xd6408f83309d0b) (w 0x7ec5804e878622 0xff43af87589603 0x170c5a34e898e42 0x3c00888749d17)) (q (w 0x2c3a746c8cb0016 0xe0414a4e8f9526 0x3a463a487450566 0x9d20edc1db1bb5) (w 0x311a6edc02f004a 0xeb455f4c478eee 0x3a5608a8bea9d27 0x1b3a74bc66f1d09)))))) (q (q (q (q (q (w 0x316a74cc2d509f6 0x8945984e9b8e02 0x3a76134890e9663 0x243a74fcb7b0905) (w 0xbb417488970106 0x1f46c488069d43 0x1a0c4874ea380e2 0x89c42c87eb04d2)) (q (w 0x2b1c44b4ea5844a 0x142c28888f1122e 0x3a9430a861b0c0a 0x3a72563c9250b86) (w 0x102c40686831636 0x3a761128227074e 0x2fc37084d1012d 0x1fa43f587b310e6))) (q (q (w 0x247a04bc2830002 0x22433b89171af6 0x144404b8269121e 0x23c444b87a90c0a) (w 0x3fc0ff82110f76 0x19745638e9d11a6 0x8940018001044e 0x14c492815b01c6)) (q (w 0x2cc2141c1d91d42 0x134648883a1152e 0xe8407e47a981d6 0x203c3d3840b0f72) (w 0x144413487e7012e 0x8447518897121e 0x3a7414188d31236 0x6040ec87a90cba)))) (q (q (q (w 0x8940018001044e 0x14c492815b01c6 0x2b7459840019d42 0xde4488890f04d2) (w 0xe112822706e2 0x243c0fe8083112d 0x1f9c52182690c36 0x89411387fd0ffe)) (q (w 0x2374403409780a6 0x1b7a141c07100fa 0x1144439891f1bc6 0x9a45be86650fd6) (w 0x2cc44888283121e 0x246428585c3012e 0x16542cd89171236 0x3a8400180010b42))) (q (q (w 0x244c112822700a6 0x1d9c49180e30ed6 0x9aa000c75f124a 0x24446f6890f0cca) (w 0x20042058b310726 0x186c42c88130fd6 0x24640ec850b0b86 0x16842cd817d122e)) (q (w 0xe3b589130e26 0x60c0ec837109a1 0x1dac489800302fe 0x3e411e89108007) (w 0x84413f891911a6 0x60c0be870f0b36 0xba444b890f06f2 0x400182d705da))))) (q (q (q (q (w 0x1d9c3af8923124a 0x6071876b1226 0x4001c7691239 0x9a43f28d968003) (w 0x1f444b890f0a22 0x89c09e880700ee 0x23c40218053044a 0x52c48d40978286)) (q (w 0x24743b38923012e 0x1d9c49140978ed2 0x1dac48980971d42 0x1ce436b8616812f) (w 0x225c10888d30b96 0x2474491860505da 0x223420587690ece 0x2a044008a431016))) (q (q (w 0x249459883a10ffe 0x7640a5891b0ebe 0x23c41b28097030e 0x25e3b589130286) (w 0x2cc42e18d4f0ffd 0xa0c3af89248507 0x247448c81eb0c0a 0x16542cf859b1236)) (q (w 0x23c43b58913012e 0x91c40340978286 0x24440a3813d176a 0x60718001012e) (w 0x201a04bccdd121d 0x246c0ab8151108e 0x201a141c3590622 0x1346593832f01aa)))) (q (q (q (w 0x321c1a482511632 0xd6418889211802 0x1ea66ed89708f4f 0x1ece021868304f9) (w 0x1ecc40380d511b9 0x201a3d4c3590f52 0xc440a3813d18da 0x19845d4891e8f67)) (q (w 0x203458d826b0cba 0x1ecc45981e30812 0xd646d8892305d2 0x244c47887a9121e) (w 0x318c1fb82cb058a 0xd6418883e518ce 0xba43cc47a987ae 0xcb41218a928f73))) (q (q (w 0xc4449087a91632 0xba43e247a986b2 0xf04469891303da 0x201c5938a8f0726) (w 0x4ac64380e301aa 0x36c449187a7121e 0x1ea460087b31166 0x1c2c14147a786b2)) (q (w 0x1e9c58f825d123e 0x300418883491242 0x201a3d3c3590f52 0x23c446981530236) (w 0x1ea606a81e303da 0x201c6438bb11525 0x3541ac89210236 0x225e68b81628f77))))))) (q (q (q (q (q (q (w 0xe9c3d480e30256 0x1e9c49287bb11a6 0x23761ac8c8707ae 0x2a0a4b8c2a51bb5) (w 0x58c3e18a8f9472 0x2b1e3408916952f 0x201c0908a971231 0x1ea43dd88d311ba)) (q (w 0x1e9c49280e301aa 0x1c2c48f47a98256 0x237648d87bb8cd6 0xd643b48b951582) (w 0x168c2b6828295bb 0x1ea456e815b0a9a 0x246a141c3590e36 0x246464e8b1f8e16))) (q (q (w 0xa0e1ac84730506 0x245c141866b123d 0x2d3a141cb950d02 0x201c14a80dd070e) (w 0xd24123863304ba 0x198c1eb891f190e 0x1f9c408826d080a 0x19c0b387c70f92)) (q (w 0x2fac1128921044e 0xe4c56e891d03f6 0xd645da8311065e 0x1ea404b812b0f52) (w 0x1ce4369826a812f 0x20444f38b1b1486 0xba4205880b101a 0x1d9c4918cdd121e)))) (q (q (q (w 0x1a0460f89190b86 0x7ec1418097122e 0xcbc1c98add123a 0x24941ac83110f52) (w 0x2f8467740978f4e 0x19c228847a8507 0x1b4e4908dc8870f 0x1b4a3d4c50b160d)) (q (w 0xd6418883bd0ed6 0x13426880971226 0x248450183590622 0x25c48983590622) (w 0x13461f28d60812f 0x24940868b8b1231 0x2f2437a88d30726 0x319c49080731802))) (q (q (w 0xd6418880970f4e 0x94341827e8da7 0x95436988071407 0xc445e486f5069a) (w 0xaac15287a700e6 0x319c6008381052a 0x1b4e4908359012e 0x249256ec42b0c81)) (q (w 0x7b41c983d715b6 0x1e9c6008bc911a6 0x319c49080731226 0x2c7a56dc359012e) (w 0xa0c0b44b1f8e9e 0x1974340891700ce 0x201c12f891f163e 0x2b6c48c810d0242))))) (q (q (q (q (w 0x7b407186d3121e 0x2f2448988d30dea 0x319c3d3892100e6 0x30041ac8311069a) (w 0x6bc0644283812e 0x90c63941af819a 0xc44141832d1242 0x237204bc09706b2)) (q (w 0x22cc1ac8b951ad6 0x373c2aa4283812e 0x213c3d98a3918e6 0x246c2e186051c1a) (w 0x24842cd85951232 0x1e9c49283590622 0x25c4598c7711e2 0xa0e141876b1226))) (q (q (w 0x4145ce89791a91 0x3a542c0857d1aaa 0x24840a58c7317d6 0x25c45983590622) (w 0xa0c38e88dd0506 0x35dc48e428386b2 0x25c45983590506 0xa0e2cd8c48812f)) (q (w 0x1b4e112822719e9 0x2ea23d3c15714d5 0x87c06647b384ba 0x1840b4421f8a62) (w 0x23c6174826a91bb 0x1c5a490c7070661 0x1a0c38c49798b3a 0x2c7e1218c0295b7)))) (q (q (q (w 0x2b0a5d4c209082d 0x2b9a5f0c53f0b0e 0x1af45874c498e06 0x23c6478890e98db) (w 0x1c72677c3711ad5 0x1d9c38c4cf58d06 0x11226a4c6891a2f 0x1bfc2c14d4f89ba)) (q (w 0x163c6b74d558eba 0x373e3b487189af7 0x186a6edc76b1c99 0x170c2aa4ded8b96) (w 0x3a76286861a9d2b 0x3a8632a84f708d5 0x3a8e0a3807102f9 0x3a9604b8b311221))) (q (q (w 0x394a753cea1147d 0x1dac38b4e5383ca 0x3a92755c5991d53 0xc38b4ead9502) (w 0x245c205859903f6 0xe32e866505d2 0x245c3318d25123d 0x356c73a8599123a)) (q (w 0x197400189230ece 0x3abe2cc8e028007 0x1b4c17489171246 0x1c62001c00304d6) (w 0x1af46b14eb18ed6 0x3ad63418eb09d67 0xc7a75bc3630e39 0x17046684eb99002)))))) (q (q (q (q (w 0x3af61b18ada9d77 0x1e2419180011165 0x604b8911044a 0x1d2275fc3651ad9) (w 0x17bc4694ec18bd2 0x3b0e1c9839f0e92 0x2ea2762c5611b3d 0x17bc3a44ba986e6)) (q (w 0x25c76189109d8f 0x1c2c5ad891e9d87 0x1c62764c76b06be 0x3572765c7670ce2) (w 0x13c403846b047e 0x3a5c1a4834f0632 0x1d44363856d04ae 0x2474385891f1b7a))) (q (q (w 0x3b363dd87191b9e 0x19940fd85c3143d 0x2234135840b0e6a 0x2a0440087e71016) (w 0x243c1748ea50ffa 0x247449283a11d9a 0x1c6438e8dcf0ebe 0x244476589230f76)) (q (w 0x244c385891f012e 0x10ac6cf47bb9d92 0x24640ae86990aae 0x9a4001840b0e66) (w 0x1f9c54d880b111a 0x1ff43ff8a811002 0x89411383a11662 0x1c2c48f80971222)))) (q (q (q (w 0x243c17483651166 0x3b2448987bb06c6 0x24740fd840a8007 0x210c38b89170b3a) (w 0x2a043f3880b0cd6 0x894113831f0ffa 0x1c2c48f80971222 0x243c17483651166)) (q (w 0x3b2448987bb06c6 0x57600189250ebe 0x3dc3c48a850aa9 0x3b0c3a489190b6e) (w 0x1c843af815d0726 0x25c4888003124a 0xd944598ec91226 0x1bf43aa40038f76))) (w 0x19c435e815d9ac6 0xc49187bb8ece 0x1c70b123e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,169342038351907),(1,712739),(2,1703885830509216145507382959587332),(5,1053962173398220933),(7,1053962173398220935),(8,1053962173398220947),(9,702641815212294172),(17,7674638256168252850309),(31,84929621543246900267909127),(45,127006949040225),(57,1053948428361834670),(63,65289410679057909577621637),(71,13614165527149926465544),(75,1482787),(81,4462669916623847844076646281920645),(83,108313439240333),(90,113260906021007),(93,127557844762648),(107,15503777959),(112,63475173286816934754680979),(117,127557845819545),(128,10330559509787811454981),(131,1253443),(156,212945635287622766310694371332),(174,140753462165735),(176,2109568691251538281200733216997384),(186,65289410679062857581273238),(201,9224218816401206665373),(203,990910679572709509),(213,127557644517529),(215,62870636581021727692275848),(218,4462669911486872350414054800654482),(237,10330415389101976133654),(271,72846082459332233862955144),(273,1445708812874547232),(280,1315075283132653572),(281,1315079681447600132),(288,828761848849604741),(295,1324114368627269638),(297,8634116660276118233255),(306,64383048328718116948459667),(309,1333122667527872547),(321,959382182505652377),(324,14794766160564486242338),(333,114859759342597481028755488),(335,1040449725718405270),(349,86441664311034065799340054),(366,11806208966990563106833),(382,1053948428160475281),(383,1085496166010273969),(447,1878035133500973082),(450,9298023808193998979227),(451,31133418915280303409061913),(453,17181401243),(454,12986944728738600034329),(455,15571099864),(460,11806479192865621934111),(474,1139539361538744494),(477,1139539361270186141),(485,77380587593333730224627893),(489,7084252354570109820981),(490,9298023808193663434908),(494,1801474489457164318),(495,70729281750959153877524657),(496,1053948428495978655),(497,128655814025388),(501,65289115531152180200521864),(502,1265563178176659478),(506,7822234722908043788372),(520,17249050688),(521,972895731307806868),(526,80273342496835),(529,108311694327940),(530,109411205955716),(531,116008275722372),(532,124804368744580),(536,1459208065542299652),(537,1459212463857246212),(542,8117540287063193264261),(548,954875284611965060),(565,963883583378350214),(566,1035941177416278150),(567,1035945575462789254),(568,1035945575865442438),(573,3579060201952221798408),(597,15053020595190753755202),(599,112709740839044),(602,113809252466820),(604,11806479192864883712025),(605,120406322233476),(606,8634116662475946819734),(607,93095848417497921314267161),(611,277323052425788736680382013444),(616,869295895099072681),(627,9297870650066969567265),(649,70730204196258027646017668),(677,981902380739747986),(684,3394583752918306299924),(685,841892322562476023827675684884),(686,137454121820307),(697,68725181423645),(706,123709488275606),(730,120960977617050),(744,1382790497486574173689316830798016512346079236),(763,1135030266232471708),(766,6936804533563976556697),(773,262472003637517751443241058334),(806,104465551319193),(807,562996686692261908),(847,1639371844329504812),(848,1639378441399271468),(858,1135039063399170220),(871,1080995317645164718),(873,10920940906132227252249),(886,77682782123219643855609992),(890,623979815286658158755778363540),(891,77380144857966262831538351),(902,27112816726),(917,12416393268),(925,127556839211161),(926,9482765988852080984242),(935,127557778972856),(960,188188649182078803550041849860),(961,14351864145614343290884),(962,14499438098204019703812),(963,3394583733124747935764),(964,1387155418031349785),(965,14352044302795457003554),(966,14942159955973048942596),(967,154487558414356),(968,15089733908562725355524),(969,2150158270771006118234128973406212),(970,113260906135695),(971,11806208974137992675345),(972,279796513545776008663348224020),(973,11843318661460032880688),(974,138551283908638),(975,1040437078246555688),(976,1589806406616612896),(979,968375086901174407),(980,279805884528888644087987830792),(981,3318029),(982,1711436584052203597),(984,3481873),(985,130857454854319),(986,3547409),(988,279796514172965307169472978964),(989,1974503),(990,3350805),(991,307042076882473917298936135724),(994,19647258394216945212899348),(996,3514649),(997,3547417),(998,3416349),(999,3514653),(1000,3547421),(1001,3383583),(1004,3350821),(1006,3252519),(1007,3285287),(1010,2892073),(1011,3481897),(1013,3547433),(1014,14942340130748496445506),(1015,14610298719827390726178),(1016,26844381270),(1017,3449113),(1018,15089914065743839068194),(1020,69823731201487537983512728),(1021,1589788262325714952),(1024,3547445),(1025,3252549),(1026,257511175503540295367743766536),(1027,80273342496803),(1033,3547457),(1034,3252585),(1035,138550881255488),(1036,3318111),(1038,128654874362028),(1040,4169450589554852831249),(1041,3481929),(1042,89464347903039054343880729),(1044,277331515939624790701357154348),(1045,53199193175658590463164552),(1046,105565934583838),(1047,80273342496875),(1048,756685010740740136),(1049,900800198816596040),(1050,1589788262325731336),(1051,2629913),(1052,29319845686888028388589600),(1053,1445673074249875476),(1055,127557778481204),(1057,89464679944432381115809817),(1058,1153060609605869661),(1059,828761849185075333),(1060,954843394345042004),(1061,864771401797632064),(1066,14497161400),(1067,1134987379439861884),(1069,3383655),(1070,1080944183911415920),(1075,963850593599782998),(1078,3481969),(1079,1035908187637710950),(1082,684627416702812184),(1083,1008886589873487968),(1084,810728206269186100),(1085,77378373754333815083688096),(1086,657604719426961424),(1087,864775251229179968),(1088,1589852584225742856),(1089,279803768798001336046537932822),(1090,940899719710343969995888762940),(1095,1134992872366907445),(1099,19647332235236435579551764),(1103,108312164229252),(1104,900799093062967305),(1118,8855301951524280041616),(1133,14497095833),(1134,10330361346455935025169),(1144,10921229158502839623715),(1149,711649014467035166),(1162,1053943479821238422),(1168,950360688592978068),(1174,7859069664260307075112),(1186,8486403092793753395252),(1197,6789217068525546537093),(1208,57128534157826009028796549),(1210,810733703222796349),(1212,140753059455177),(1213,810740302977540228),(1214,138004749852849),(1216,9445872506201682968733),(1217,97867676246166),(1218,455615738149967364520397602951),(1220,11843278096073809510436),(1222,106389641527147772022104089),(1258,19647332181193240051105812),(1259,2892057),(1260,104465954152598),(1261,6936804533563372576901),(1262,28412966809682178847457288),(1263,9335137999664684073136),(1264,12618009843414641926169),(1265,1387155418501259289),(1266,3383639),(1267,3416445),(1268,37783101264009320020279328),(1269,7564052382712138514580),(1270,176477790969876),(1271,131401304367238),(1272,1071984270166614182),(1273,17181819091),(1274,1153060609606951132),(1275,1153060609002799323),(1276,544759509646406076895413289100),(1277,235299515310100),(1278,1153060609002741965),(1279,972895731106177177),(1280,15101141176),(1281,6789194545579271823493),(1282,1013428127551529110),(1283,37783101322573159686963280),(1284,1387141674135953433),(1285,65893467760495052329197710),(1286,101709120864280),(1287,16980476124),(1288,1062970470419103796),(1289,1067452076055724084),(1290,141304223498304),(1291,141295566454848),(1292,977380080823631924),(1293,977386677893398592),(1294,7969822190145564254344),(1295,119302649348120),(1296,119307280056392),(1297,119303454654488),(1298,139102986444988),(1299,3121473),(1300,17247993920),(1301,140754468700348),(1302,2892119),(1303,16980443352),(1304,3449141),(1305,140754267152543),(1306,101166211129494),(1307,101167016435862),(1308,3416405),(1309,3579091735397427044381),(1310,128103305773080),(1311,1044962122311188649),(1312,8560329705974398525606),(1313,3514721),(1314,2892097),(1315,1445708813008764960),(1316,240188780329896536974230421536),(1317,2398355985748044546068),(1318,15348127970173423058976),(1319,29319845709414272392757277),(1320,257506036793989633953746812936),(1321,3449173),(1322,101715093651496),(1323,1927576378803617824),(1324,140754468831420),(1325,139103322210492),(1326,689132662241525788),(1327,1053948428160475305),(1328,977380085454143540),(1329,5866771765253798805646),(1330,13490266265),(1331,1153060609002799292),(1332,2150158270771006118241827568320546),(1333,828760199313670279),(1334,3579051200252001648669),(1335,6936804533563641110676),(1336,855785095612776583),(1337,1873550777474744352),(1338,104465953898643),(1339,9445872513898734067869),(1340,1441256888481480736),(1341,9335025395928627650713),(1342,633896029395861154103377002641),(1343,1053947328648847525),(1344,3416373),(1345,1531292598487195668),(1346,2793781),(1347,382843355278901268),(1348,119307279974472),(1349,37782510954696408232853535),(1350,69822882570179958338142340),(1351,1878069769794723860),(1352,855785096015585430),(1353,15705039020),(1354,229253879201812),(1355,37782067953580825005703188),(1356,29319845709414273399390228),(1357,3514709),(1358,382843355748802585),(1359,16980443320),(1360,116010826121366),(1361,14905446625006743552034),(1362,9445872513899069612189),(1363,87971601760398),(1364,689133764974657566),(1365,703187724824897537175839735820),(1366,2629929),(1367,77379886400860857776210065),(1368,127557644394649),(1369,127558516646021),(1370,4612100396326712680473),(1371,209460992057364),(1372,563000534983155732),(1373,563003283292266521),(1374,4612100382582011887636),(1375,1711436584387575837),(1376,140752589611192),(1377,972894631594893460),(1378,176475643224084),(1379,15636955171),(1380,855767502150860824),(1381,117660160016448),(1382,846776247694729364),(1383,1044959372391325892),(1384,72544109484064626829803720),(1385,12415565848),(1386,15571001497),(1387,34155733455309677896400925),(1388,141301471936576),(1389,17181376681),(1390,129757942677573),(1391,65288783422205409042309253),(1392,15571026073),(1393,2398346974700163563540),(1394,9445872477612233072813),(1395,1044959372659728548),(1396,154485410668564),(1397,15571017881),(1398,1017933926738911410),(1399,127558517030949),(1400,563003283292323869),(1401,8560307180828496044165),(1402,15571026101),(1403,140752589594808),(1404,3449161),(1405,1873550777608962080),(1406,990910679573217481),(1407,563003285439946781),(1408,711652310518341665),(1409,12101951378660031799366),(1410,257520848090832965900827885576),(1411,257520848017045989606123896840),(1412,257520848090832965900962103304),(1413,127558852591782),(1414,17181941998),(1415,140754468847806),(1416,5608458756888971116553),(1417,15503769766),(1418,76171182126846889913057476),(1419,623994324093810174514053849224),(1420,1139539361270243502),(1421,3449129),(1422,3023145),(1423,1139538264241643693),(1424,5192891141994123632034088530215056),(1425,905316444572688532),(1426,12581147876616525348872),(1427,12617949317),(1428,229256563753020),(1429,194072191664188),(1430,4612122918174146920480),(1431,623994323983129722168370888837),(1432,1387177409069359139),(1433,101167217803412),(1434,120411020517574),(1435,3579082728199984545824),(1436,1044959370243580068),(1437,70124486732194071404748933),(1438,972895730300797075),(1439,1139538264241840324),(1440,62871706505693199774892168),(1441,869295895300423853),(1442,1062977070576345257),(1443,229254349103172),(1444,8633904988343980179604),(1445,118761685827731),(1446,5608413749481610649624),(1447,137454121795771),(1448,262470492037476336092465086468),(1449,1531277205324603421),(1450,17181917377),(1451,127558515990565),(1452,37782916796576829731733536),(1453,17181761720),(1454,1589806406750928928),(1455,29319919527907518889558048),(1456,563009333223923732),(1457,1531274456545533977),(1458,12987016787981905764384),(1459,4612122919274463854624),(1460,1053948428361777309),(1461,9445818464106941382829),(1462,1481701871268839432),(1463,140753059373269),(1464,16845750444),(1465,4612172442925433061408),(1466,4612172442924828983328),(1467,37782916796561984512720921),(1468,3514697),(1469,2695465),(1470,279803768023161519357078847496),(1471,1950076232515354632),(1472,77379886400858658216075421),(1473,128105185148980),(1474,810733700538114069),(1475,27808429941757935089778696),(1476,58035228545009892223819799),(1477,562996686692261913),(1478,14647012050793696116740),(1479,563000535318700052),(1480,17181769921),(1481,475423382946137693177195593753),(1482,17181769909),(1483,7010605009111549714582),(1484,208919893876828),(1485,209463139803204),(1486,109413756452999),(1487,1711436584052170821),(1488,1441249191900200992),(1489,7047444454062500708488),(1490,103366442524836),(1491,6641476438213530296372),(1492,77378373754336013704224921),(1493,99136086609449551411879944),(1494,99136086609449551411879961),(1495,10330505461644010881029),(1496,101167217877149),(1497,229254349103124),(1498,12148048020),(1499,257520848017045989605989679112),(1500,194069977014292),(1501,3579082728199984250900),(1502,118761685950614),(1503,1646745),(1504,16779165759),(1505,99135754459968184181399577),(1506,14610298737421724516418),(1507,127008023060664),(1508,1053946228801650845),(1509,7084401004151520624668),(1510,37783101241484723135815712),(1511,8486452634594114191494),(1512,65288783413198209519108231),(1513,3023201),(1514,279807093712985204193264795680),(1515,279803768724151307705702940680),(1516,13023869734385554604100),(1517,17247993968),(1518,990912328638914717),(1519,77379886400858658216083613),(1520,118211795820692),(1521,1711436583582269469),(1522,2531609),(1523,5760439563852157033776580529463316),(1524,7379454324941129851014),(1525,828761849185280148),(1526,1157543315828580502),(1527,2695449),(1528,279803768023161506162335227924),(1529,180875367579668),(1530,69520245219349387025907865),(1531,12617949348),(1532,1265547233580154912),(1533,16980443329),(1534,1265564827779727392),(1535,29319845686869884097691656),(1536,12752167062),(1537,1139538264241578148),(1538,12544830929491865542676),(1539,864776896871931929),(1540,1535741218305245192),(1541,3136248251299521544212),(1542,1531277205324800068),(1543,176480005619772),(1544,130854635815084),(1545,4612100385331260817440),(1546,8597155632980245651604),(1547,77380476876838841680855218),(1548,7969822190145161576581),(1549,15503917240),(1550,2213847997219260776468),(1551,127557644656824),(1552,67707852749234105575055512),(1553,1044959372659425413),(1554,1445673074249875464),(1555,11843025890646184722440),(1556,62870636653085369849487502),(1557,16779165855),(1558,37783101313542317509255200),(1559,309519165960682786821769601049),(1560,10330415389651463372805),(1561,229252201357332),(1562,77379886400860857776201873),(1563,29319919505397767626555414),(1564,77380144839928223211364512),(1565,7379409246058533036055),(1566,106115221569702),(1567,16980385985),(1568,99136086640987943144554504),(1569,1153060609606951100),(1570,68010010282024888819695752),(1571,9334921797192333394068),(1572,1044952225699930276),(1573,140753462124734),(1574,1022420481855627428),(1575,12101951378660031799304),(1576,99136086640974748669059080),(1577,1022418282630906004),(1578,1017921279804940452),(1579,99135754491495030840434705),(1580,1153050159145648287),(1581,9445602261634389500064),(1582,12953493654),(1583,140753663361208),(1584,7010550965916021211281),(1585,131403989008559),(1586,1153060605177249967),(1587,101167217893526),(1588,1080943079768596521),(1589,1017928977191755954),(1590,1153060609002889406),(1591,15975173135897138167840),(1592,828758549442322582),(1593,1053943480022565014),(1594,8855301943827497287845),(1595,12148007065),(1596,9445872505100560695477),(1597,1153052359242662060),(1598,123709555220664),(1599,6494006103054195196039),(1600,17181843640),(1601,128103306018840),(1602,954848893111279751),(1603,104465954152583),(1604,5608458778881888428056),(1605,27808430103891370167140360),(1606,9445804928566228877478),(1607,130857454854342),(1608,7969822190145564254356),(1609,140753663148204),(1610,9298059818841827450941),(1611,123709555220661),(1612,3579051193653321211912),(1613,279807093712985204193063469088),(1614,140751918506168),(1615,17181941950),(1616,123314603042287727034376258),(1617,64079746868077093224218708),(1618,10330320812410021150725),(1619,12986944727639021322271),(1620,11806425149670160670752),(1621,1657386792460812336),(1622,3023129),(1623,869295895098941590),(1624,12986944727088862855199),(1625,10330559504839942021139),(1626,106115490029732),(1627,3579091739247865233428),(1628,16980123807),(1629,7084274891259944075280),(1630,65289669037080275546341511),(1631,8117540288163510395037),(1632,1153060609606656188),(1633,972895731106570441),(1634,1002751380351690879196421210116),(1635,981897982156210240),(1636,62870636594536924620849285),(1637,16980123838),(1638,911201249501394458749705191504),(1639,106115624247446),(1640,12987016787981905797152),(1641,8052809884763821792955880461033497),(1642,1657386792460812368),(1643,10330505466592283009046),(1644,869283249304879120),(1645,12987070831176964505632),(1646,12148088980),(1647,17181941919),(1648,869298094323679380),(1649,106115490029716),(1650,118211795820694),(1651,16980517102),(1652,16980517054),(1653,16174817461),(1654,208915598762076),(1655,140751918243993),(1656,1711436584052072507),(1657,17181917343),(1658,14497022121),(1659,9887819639268466335748),(1660,99135754491495030974652441),(1661,1703885830509216145508482672541700),(1662,108312969494662),(1663,10330505466592283009044),(1664,1531274456545304595),(1665,8117535783463230546077),(1666,118761685434439),(1667,118761684787223),(1668,11806208967541325561887),(1669,122105418783587037975224354),(1670,1085495069049110703),(1671,981902380337037398),(1672,15973769406),(1673,972895731106521223),(1674,118761685950662),(1675,16175136952),(1676,1445673074249859080),(1677,15975263196342934249477),(1678,10367538587771379154952),(1679,117110941851805),(1680,1153060609002537147),(1681,12101951378659562012680),(1682,16175128673),(1683,4612122903329531756573),(1684,120960709206164),(1685,132506722164949),(1686,1445708813008863264),(1687,118209849475231),(1688,16980476092),(1689,1337586683192983560),(1690,413503407590982971325019324424),(1691,8855446076609772716231),(1692,12987070831177568526368),(1693,12987070831177568092189),(1694,2097387),(1695,1265564827913945120),(1696,29319919473846178935898120),(1697,8560329699925943435414),(1698,959366236432547868),(1699,8560262140434175893637),(1700,16174743721),(1701,1080995317645164735),(1702,1153060608935772366),(1703,1067469673342738564),(1704,118761685827719),(1705,118761685852295),(1706,1071974922103275670),(1707,118209849499807),(1708,70730019589193056174588061),(1709,16175136984),(1710,69822882502617717389164677),(1711,12986944721041146249247),(1712,855785096216961193),(1713,130857454854370),(1714,1711436585125814325),(1715,1076486768202145926),(1716,1076488417469587590),(1717,140751918268569),(1718,139103321915545),(1719,15101264056),(1720,15680241429891399876688),(1721,127556503502957),(1722,9445818460806795862192),(1723,15101001881),(1724,14497095864),(1725,15101255864),(1726,7969822200040766210183),(1727,118761685926041),(1728,131404995559591),(1729,139102718009528),(1730,7969961814927749488775),(1731,279807093712985204192258031633),(1732,118761685434515),(1733,279807698175895011507852148768),(1734,7969822190145161560199),(1735,855782345155928198),(1736,1085495068713197741),(1737,3579051200252807127069),(1738,1071984270166999137),(1739,12986944724889504325663),(1740,129757943226532),(1741,1974456),(1742,55616491367525793297211525),(1743,15839584452),(1744,15503753325),(1745,15503040581),(1746,52896666541324006669254792),(1747,959367887847833733),(1748,972895731307823254),(1749,120960574890132),(1750,7859128219301800099880),(1751,15503769735),(1752,16980517048),(1753,1139539363350642869),(1754,8855513643798456811687),(1755,9445773403368837284015),(1756,1035923583082487959),(1757,77379886400858657075208337),(1758,15973802081),(1759,14295834808),(1760,990910679707459785),(1761,127557778874552),(1762,14430052536),(1763,9445786914167316537501),(1764,1153050159816786092),(1765,828761849185149061),(1766,16778797246),(1767,15571099832),(1768,972895731307823239),(1769,137454457340082),(1770,1013430876934512800),(1771,990910679573217413),(1772,12986944727638283100185),(1773,15570837685),(1774,10330613566177009647636),(1775,12544222866020157857817),(1776,17181638857),(1777,15503056993),(1778,140753663148207),(1779,9445818456959310102673),(1780,8781695141208057831625),(1781,1044962122311262409),(1782,12987070831176628568093),(1783,140754267545831),(1784,140754468872412),(1785,140753663287486),(1786,1387155418501259293),(1787,1067452079008948356),(1788,70126220906306276448305288),(1789,140754468479149),(1790,1950094376806252576),(1791,139103321841823),(1792,118211795894422),(1793,16175005897),(1794,140751918342297),(1795,55616823417926319323906193),(1796,2072766),(1797,972894631594926228),(1798,12986944728738600329247),(1799,140753663484120),(1800,17181761752),(1801,118761685926023),(1802,972895730904801415),(1803,14430150791),(1804,132506722246871),(1805,1139543212446990500),(1806,8744680027829260558468),(1807,9445746396616224661661),(1808,1531270607046877209),(1809,8707908162161957347509),(1810,1153058959668330702),(1811,169334790389813),(1812,1387144422915022868),(1813,986407079945396372),(1814,138003206561927),(1815,990910679572709523),(1816,1135039063399170189),(1817,972894630990479507),(1818,127558852575396),(1819,140751515803838),(1820,8560262144832692625606),(1821,140751985352857),(1822,17181638825),(1823,111225344864159680946511889),(1824,120411020517511),(1825,127008090030249),(1826,2695489),(1827,111225344864159681416273961),(1828,15435751491),(1829,990910129816969369),(1830,140753059193013),(1831,1153060609002479773),(1832,11806353092076257116189),(1833,12986944727638752878617),(1834,69521204589670402503540870),(1835,120411020517526),(1836,118761685950617),(1837,1085495068713394372),(1838,8560239617486827618436),(1839,11806479192865823432736),(1840,8560329682881567031432),(1841,8560329682881566802053),(1842,15975389310328519335968),(1843,981901280825409620),(1844,8486475169635755163801),(1845,7822126636516986896468),(1846,96720633357740580454924320),(1847,16174997657),(1848,16980517084),(1849,1044959371518615685),(1850,140753059455189),(1851,887308094182588581),(1852,16980312248),(1853,140751784050841),(1854,139104396050616),(1855,1040432680939102358),(1856,7859141737249454194841),(1857,9335137996365343654056),(1858,127558852591785),(1859,117110136406173),(1860,16979976351),(1861,1878069770600489028),(1862,981897982155882520),(1863,1153060608801587372),(1864,77380587633866128682901678),(1865,1711436584387518493),(1866,1531292599292960788),(1867,15503769769),(1868,131957436235919),(1869,9445863475360981967008),(1870,12986944727637813362705),(1871,10957834398130084806664),(1872,574474002033391393989526339718),(1873,6789163015433339699335),(1874,169333179818019),(1875,574474002033391393987513073798),(1876,15571026113),(1877,127557644656833),(1878,229256563531811),(1879,16174981321),(1880,15570837688),(1881,132506722296034),(1882,12953518249),(1883,15571026089),(1884,238048294379556),(1885,12987016787981436035104),(1886,2097321),(1887,16980385945),(1888,9445872513899069669533),(1890,1062976520485282005),(1891,9445872513898264363165),(1893,16175128760)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613620,get4 s2613620 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613620 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a92759c6711d65 0x170c39a888d1002 0x24443b989250742 0x1a2470c891d012e) (w 0x1c62761c0031236 0x1a247618ec986c6 0x33fe0fd8cfe9d87 0x2474459891701ee)) (q (w 0x246c2c785950b26 0x3b3604b89110006 0x3b34767c67b0e2d 0x3b0c48787ff0f92) (w 0x3b3e2ca8ece9d87 0x246c76187891166 0x3b0e04b89110006 0x170c768c88d0e69))) (q (q (w 0x249448e88010742 0x3b0c3b9877b0002 0x1b4a761c0971222 0x11a448b891f0cc6) (w 0x22cc4038dd11a26 0x34a46eb81130216 0x223446987350b6e 0x3ab440087e315e2)) (q (w 0x249448e83a11662 0x14fc11287730ef6 0x246c76189190b12 0x2bc604b89110006) (w 0x2bc4598c67b16dd 0xc48d8ec31232 0x243c3448eb695e3 0x3b0c48c858915e2)))) (q (q (q (w 0x1c62578c0031236 0x344e57889130efa 0x344c578835f1225 0x25c3c4891095e3) (w 0x2bc633d8af09a27 0x142c0338e9f0da5 0x10ac2f1891d158e 0x3bc2b3856511a6)) (q (w 0x248c04b891101c6 0x246c2c4853f15e2 0xc8e191865d0006 0xc48d822516de) (w 0x24943af80971222 0x3a7e1af89131d4a 0x89474f83230e9d 0x25c48880031236))) (q (q (w 0x244c3408eaa8647 0x9ac36982e9122e 0x1ff43f38af11246 0xd0458943238646) (w 0x245c48f829f08ba 0x197433286610e9e 0x248c001891b0646 0x162475b429f95e2)) (q (w 0x243c001891b0647 0xa7c4878683053e 0x3a7e1bb8d82853f 0x9ac3f387fd063d) (w 0x3a7c48982e9073e 0x29ec4698683121e 0x248c04b8911044a 0x246c2c4853f15e2))))) (q (q (q (q (w 0x197414f88b30006 0x1f8c34188f091a7 0x197457889231d5a 0x244a469c8d3124a) (w 0x246c2c488d311b6 0x2b5414f88b30006 0x201a14fc29f1166 0x36bc5a5849f087e)) (q (w 0x14c48b891f08ba 0x9a432e86650cc2 0x89c1748ecd04d6 0x248c001891b044a) (w 0x1f9c14f891915e2 0x8963ff87c90ffa 0x243a113c5c31571 0x3b22135c2251d6e))) (q (q (w 0x170c49288078ebe 0x24744598917131a 0x9ac2c785950b26 0x2bc449180031236) (w 0x1ffc521829f1232 0x896112890f0d06 0x1c742ca8b631165 0x1dfc492891d0b86)) (q (w 0xdd434187190eee 0xa7c48c80031236 0x1ffc54d80971222 0x1b4a135c2251226) (w 0x164c45989170cca 0x248c001891b0b2a 0x243c3fe87e715e2 0x3aa448948d384d6)))) (q (q (q (w 0x2b1a469c8d3044a 0x246c70288b30da6 0x244c3fe87e70006 0x1974135890f044a) (w 0x894489876b11a6 0xa7c0008918844b 0xd944594001844a 0x246404b89110f12)) (q (w 0x246204bc225053e 0x896112829f1a26 0xc48d80971ad5 0x611288b30002) (w 0x1eca001c0330891 0x162c72c40978d92 0x41e08388ba844b 0x321a135c4e31c61))) (q (q (w 0x14fc700429f86b2 0x1b4e71081068b17 0x31b23b2c7651bf5 0x4641fa47898ec2) (w 0x22ce2c38dc087eb 0x3a8a45dc7611c9d 0x1c8466048d386c2 0xb760f382dc91e3)) (q (w 0x311a487c7750e2d 0xd4c61c491186d6 0x1efe34687be9227 0x36ca48bc1f51a4d) (w 0x1dbc1e5491986b2 0x1dbe60581068797 0x14ea48dc2e51799 0x23c229dc53d095a)))))) (q (q (q (q (q (w 0x165c487453d8ebe 0x243e1fc8db691e3 0x1eb248ec67b1d05 0x35459e491f8b9a) (w 0x16e42e084aa9247 0x40768cc4924b 0x228458888be81db 0x2b1e592855094f7)) (q (w 0x2c323c0c0010f01 0x1db46f34af18ec6 0x2c9618086fa9623 0x2a141934b3d8d56) (w 0x16dc1c985551697 0x6825e6c7450e8e 0x1a2473e4c0b840a 0x311e1ac8db09873))) (q (q (w 0x1c6a636c4dd0e95 0x166c71d4c8786b2 0x331633d8b949983 0x18ec689c4db0005) (w 0x36ce3448ec89a4f 0x1c226dbc11510fd 0xdb42fe4dc18e42 0x1c412a827a86db)) (q (w 0x379e2a285828bfb 0x7540eb81ff033d 0x17345cf8550833f 0x3f22e6c9e71472) (w 0x3f600087830f6e 0x1c223dbc2990465 0x28b42b84b9f8e9a 0x37ee3af8b0c945b)))) (q (q (q (w 0x18b2700c72f0aa9 0x1b7a702c5250bce 0x2b3215fc2b7057e 0xe9439a4acd8622) (w 0x13402885809c43 0x10c02385809c63 0x396610681ce9c9f 0x39f6293851b0015)) (q (w 0x1d12741c76319bd 0x1c0c2b44e9f8d62 0x4cc0f181669d47 0x186426186149d4b) (w 0x1e0e00087828987 0x1e423c2c0010f09 0x45c647918002 0x1e36000878c971b))) (q (q (w 0x1fd2551c0011545 0x43f747f58002 0x1e2e000878a8fdf 0x4e2144c0010511) (w 0x453441398002 0x342e0008d0a94d3 0x1742669c00119a5 0x400245d18002)) (q (w 0x60008cfa800b 0x3ada67dc4ff14d1 0x166c4614ea98d06 0x95413e4ead8b12) (w 0x16544604ec380e2 0x166c4d44ecd933e 0x1dcc6d94ed3919a 0x3b367568ecc9dab))))) (q (q (q (q (w 0x195276bc6771d6d 0x3b6631982570cde 0x3b6e4ce850d1159 0x1a603487830f45) (w 0x1e8e118878d0fad 0x3b7634585931d6d 0x32da76fc50b0dbd 0x21da770c5ff0b72)) (q (w 0x26f4008800b001e 0x3b963c884aa9dc7 0x15f269dc1f51a75 0x31b2773c54702a2) (w 0x135424d4c6d89b6 0x382c6eb80251dd3 0x9c13b4eeb886a 0x322445f4eed84fa))) (q (q (w 0x3bc4704c89919a 0x6ea778c0f71ddf 0x319a15ac2b50566 0x743d14ef386ae) (w 0x14da3d1c31f0642 0x14de278846d0d7a 0xf4277ac2450c81 0x2e921e8c28b0522)) (q (w 0x34c07e4ba586aa 0x180c2ff8bc481fb 0xd2c128881c9def 0x3be61b1881d869e) (w 0x3bee08a8357108d 0x37d277eca930eb9 0x10b47724df5873e 0x3c062e18e0c9dff)))) (q (q (q (w 0x12cc31c80030c75 0x196a259c6950d22 0x2dec1384f038496 0x3c16023846a96f7) (w 0x61a783c70b1365 0x592784c18501aa 0x1d3c2594f0b81ee 0x385c29f8e549e1b)) (q (w 0x3c3e34e8a689cab 0xd2a788c76b0ead 0x3c426dcc3491b72 0x3c461f486930d2e) (w 0x26cc789c45108f1 0x1a0c31c8f0d0856 0x3c3623986950d22 0x1122627c067189d))) (q (q (w 0x39dc31c4f158062 0x1a441478e778c76 0x43c0be428f8d2a 0x2f460268bd09e2f) (w 0x2d1634a86911689 0x3c662c7859d08d5 0x3c6e1b08143069d 0x3c761ca839d0fe9)) (q (w 0x201278fc5c31569 0x29a2402c1fb00ce 0x7ec2044f21874a 0x40c09d8e069e47) (w 0x5f40d68a629e4b 0x6b60558141018e 0x9c22dfc5bf0e61 0x1442364a6380ce))))))) (q (q (q (q (q (q (w 0x3ca635d8a689e4f 0x18ea18ec31d0815 0xa3a795c6950d22 0x1c645ca8f2d86c6) (w 0x12ca798c76b1e5f 0xdc414744b38e76 0x1d7c7974f3386f2 0x3ccc0d584b29e6b)) (q (w 0x19c5bd8cf88357 0x26cc4cc850b08a2 0x6ac465874f183e 0x1984798896905d2) (w 0x204c5e084088967 0x269c2e185511082 0x10ac11482e90966 0x2d1431c8f2b1276))) (q (q (w 0x3cd44e886910d2e 0x1a543498d63138a 0x26f40fd8767139a 0x3cc44b48f2f0ed2) (w 0x209a259c1ab1196 0x3cac78682291d72 0x2664285865f051e 0xe8478f89a7183e)) (q (w 0x3cc44b484b312a6 0x6ac4658f3513a2 0x1a543498d63138a 0x1d9c4e68769137a) (w 0x3cb41ac81ab9e5e 0x392c47541ab8356 0x16dc2e185cb134e 0x6ac33d89cc851f)))) (q (q (q (w 0x1a4607b8c328967 0x158c2b381130bf1 0x6ac341893a8d2b 0x254e696840a9277) (w 0x3b7a4e6c6810355 0x2be44368cf90c8a 0x2014204880d101e 0x19ac4e2875d07ae)) (q (w 0x6ac32e86930d2e 0x24ec259850b05d2 0x2664788896903f6 0x1a4c6fd4b45939a) (w 0x44c581856a96f7 0x26cc4d388eb08a2 0x16dc14785c30b96 0x204457c8a430c36))) (q (q (w 0x10240d5865d101a 0x34f43ae870f07ae 0x1a4c34b8b7b13a2 0x3c444b4893b05d2) (w 0x12cc4e689990a16 0x19ac4e28b451196 0x2f44130428f8356 0x50c3ab8a350e1e)) (q (w 0xa4c349869707f6 0x242449d82630356 0x764788896903d6 0x19ac5a288cb051e) (w 0x35bc4de428f8356 0x163c7834293851e 0x271414789bd0526 0x102a147c1ab0cd6))))) (q (q (q (q (w 0x1c4469e42939a32 0x9c20d5c1ab051e 0x2d92147c40b155a 0x12c23644b38ff6) (w 0x1a5e1c983208d27 0x2465c0e71dc9 0x1e2c42f48eb803e 0x2426685840a90bf)) (q (w 0x150c18c814d04c9 0x120e033848284cb 0x3282296c52d0c51 0x24ee30a86190b76) (w 0x25a609781350f21 0x100a4ccc35513b1 0x7ec72f49a785ca 0xe362e5838c9367))) (q (q (w 0x33724dec5c10c35 0x4740cb49c581c6 0x12442448640939b 0x124604c89f88913) (w 0x24924e8c07d1e2d 0xc640704aad8a06 0x2c0e2db861a81c3 0x1b7a5a2c8011be9)) (q (w 0x1b82277c4ef09d2 0x9825bdc91f0d36 0x2f060ea8049059a 0x307e102898307f6) (w 0x23da696c98311a1 0x93a69ec9631d06 0xade1368271056e 0x93a725c06104e1)))) (q (q (q (w 0x1b644e542818502 0x3ae666f88f69cbf 0x23d2772c2e904dd 0x3a0c47e4f07946e) (w 0x3c4663b88fc9e1b 0xd4278bc3570699 0xfa41a54f2b8e0a 0x97c32b435d86ba)) (q (w 0x6ac1f1834a9e5b 0x6400e82709e5f 0x3cc61ab88ce8033 0xc9a799c3111e2d) (w 0x323a79ac22b073a 0x323e4e486690d7a 0x1fba549c1ab1525 0x237a79bc2e305b6))) (q (q (w 0xc7a79cc9930bd2 0xf6c3f74f3b8736 0x1f5c3db4f3d87b2 0x25b46f8896a8f6f) (w 0x3cfe02482609be3 0x242a7a0ccdf1161 0xac4bd4f4399be 0x332e1f48cca92f7)) (q (w 0xea611583a9064d 0x2bc27a2c14710ad 0x19a431c4f478d92 0x3d2e35882489e93) (w 0x3d227a6c2e90dc1 0x6ac1f14f498c66 0xa560d5829487c7 0x2cba1f0c1ab07c1)))))) (q (q (q (q (q (w 0x6ac25e4b2f8356 0x2d260d58b48897b 0x1bb25c0c1ab1701 0x6ac1dd46ed8356) (w 0x2f260d58bc88777 0x1ca58ac1ab1629 0x6ac5b440738356 0x2f7e0d58bde96d3)) (q (w 0x29fa489c1ab1225 0x6ac61a4a7f8356 0xed60d583b4986b 0x316258cc1ab1631) (w 0x6ac63c4c598356 0x31ce0d58c7298f3 0x245253ec1ab14f9 0x6ac00549158356))) (q (q (w 0x2abe0d58aae8017 0x3a17ec1ab05f9 0x6ac008400f8356 0x35660d58d588023) (w 0x246217fc1ab05fd 0x6ac1e549198356 0x144e0d585128797 0x36ea6e4c1ab1b91)) (q (w 0x6ac6e34dbb8356 0xf7e0d583de9b8f 0x3a3a748c1ab1d21 0x6ac52f4e8f8356) (w 0x39f60d58e7c94bf 0x3bf277cc1ab1df1 0x6ac1294efd8356 0x6ae0d5881c84a7)))) (q (q (q (w 0x215a40ec1f30c35 0x316c6dc4f4f8276 0x21e27a8c31107d2 0x54c1a74f538016) (w 0x3d5e63b88d09eab 0x3f6083813701f9 0x215a09bc6bd0ca5 0x3c4374f598022)) (q (w 0x224a7adc00b0022 0x32ee65d820b0406 0x106c7aec3bd07c5 0xf8c20b4f5f8832) (w 0xbbc17c80731ec3 0x3c7a94f5f9ebe 0xbe41f14f538022 0x18ea7b1c4170836))) (q (q (w 0x19fe33f82390d4e 0x3d960a183fb0355 0xfec51b87010eb1 0x2a4c6494f678286) (w 0x381c6c781d49ed3 0x234c0a183fb146e 0x2c008883091a7 0xf8c52f84189b1f)) (q (w 0x37961fe8de49ed7 0x234a7b6c0990069 0xe8439c48d383fe 0x3dc63378e349edf) (w 0x3d66005800f1eb1 0x3dce1ca839d1545 0x25327bac3a711a9 0x3a327bbc8c501ee))))) (q (q (q (q (w 0x1b243638e910bca 0x1d8c3908af1193e 0x224e0fb88929ef3 0x3dee46680f712a9) (w 0x2e1445780f9116d 0x3dfe1dd8a2a9efb 0x2e927c0c39d14d1 0x8f47b84f83847a)) (q (w 0x2f2c5498d609f0b 0x29ba5e5c3110792 0x29be1fc8a931792 0x3daa78bc2551e2d) (w 0xece7b183b30786 0x2bc06243c38ee2 0x3dae3b18f7e9ec7 0x251202ac05502cd))) (q (q (w 0x29c27c3c44b1d2e 0x43c43b4a71828e 0x3a5c4dc4f898206 0x76e09981da9f17) (w 0x67a469c36111a5 0x29a20cfc6cf096e 0x3a0c4794f8d87b6 0xfc414a4f8f927e)) (q (w 0x31745c443f187ee 0x3e46342849e9713 0x2e920d5ca930355 0x3c0094f93846a) (w 0x1d2a7cac00b0022 0xc445c44f978556 0x46c43a4b898256 0x3c5a7ccc8af0212)))) (q (q (q (w 0x10c13a4f178622 0x3e7674b89c89f37 0x363a7cfc3191cfd 0x1aec36f4d8f801e) (w 0x3e8e1888e7e9f43 0x19e473f8705147d 0x3d5612a8f549f4b 0xf827d3c3910529)) (q (w 0x2ea65d4841b05f2 0x21da77fc42f1dfd 0x1e427d4c14d02a6 0x2d427d5c0e901ea) (w 0x19bc13d4b51883e 0x8f471a425984b2 0xfc45cb82949c6b 0x2a365468fa4972f))) (q (q (w 0x2da27d2ce97138d 0x84c1d94fad85de 0x3ec6385894e9f5f 0x28044a34fb384ae) (w 0x19dc75086569f6b 0x15b42398fb11d43 0x9445e48acc9f6f 0x2b361888a6f0692)) (q (w 0xd227dcc6831b9d 0x3eee5e4825107f2 0x11cc7dec5a319e9 0x9ac01a4fbf8ada) (w 0x10fc11f86411f83 0x1a2c04087190ece 0x53443c8fbf128e 0x3d54469854d1e0e)))))))) (q (q (q (q (q (q (q (w 0x3ee447a83fb1c12 0xb2415182949e0f 0x1a2c0408eed04f6 0x1c141a28fb7128e) (w 0x3bb618c8879062e 0x362a7dbcbd30dbd 0x282c44d82ed0a22 0x95c3678e99096e)) (q (w 0x25547768a351522 0x1d643ae87670d6e 0x255c2e18f070e02 0x22dc7048f5503f6) (w 0x181447a88d307f6 0x234e7dc8acd129a 0x9d4505c2a51525 0x27bc0cf4acd8692))) (q (q (w 0x95c38083190eba 0x2a441468e070ece 0x50c7b38f1b0696 0x23d41fd8f651eaa) (w 0x3df47dc894d0c0a 0x67e07188d3138a 0x14c0fe8f871611 0x7fc703817d1136)) (q (w 0x3e1c2b84a91928e 0x3c1e780884d13ca 0x142c33b8945186d 0x3b543af89551d92) (w 0x23d40f58f0712ae 0x29944a3812b0286 0x381c5d38a909e37 0x7c5a34a91928e)))) (q (q (q (w 0x3c1c78080fd109e 0x1d7c75e40fd8b86 0x23d407e8957174f 0x56c5328f1b1522) (w 0x3ee44a681a301c6 0x253c2258a3e81fb 0x3ef22b8c70b0ae2 0x15c2548c56d0a9a)) (q (w 0x2794385894f0c66 0x1e022b8cd39109a 0x246c3f782df16f6 0x33c42b88135171a) (w 0x28e44f3886d0aa2 0x170c69c884f10a6 0x1d9c3af895512ae 0x2a44239868b0e32))) (q (q (w 0x22dc07480f503f6 0x250c7dc894d01fa 0x96207ec19f138a 0x8e4363846b1e0a) (w 0x1c2c4a78dbd1d2e 0x25345328f1b0356 0x271407e8f7d1f72 0x2f2a07ec56d033e)) (q (w 0x22e20cfc1a3077e 0x236463980f110fe 0xefe268807284b3 0x2fac11d819f04b2) (w 0x38c1888bb5065e 0x9663b58ebc8477 0x3f411d84d19282 0xfc45e48f9281fb))))) (q (q (q (q (w 0xe9c327423b87ee 0xc447dd836c938b 0xb147cd815886db 0x2f2412883490476) (w 0x3e0c084832b0622 0x8d4639423b8ada 0x8ec6338bc917ee 0xfc21b6c36d19ba)) (q (w 0x2b324b8c34712e2 0x5ae195831102d6 0x5ac092897102b1 0x8d4549416b81aa) (w 0xc441a4816b17ee 0x2a46385886e82d7 0xe4c385864f11cd 0x2dee38589c8959b))) (q (q (w 0x95c1288b19159a 0xdb407e8cdd02d6 0x2a42566c54d0ada 0x5ac12b8acd164e) (w 0x337406a856d0a9a 0x51c092416b86da 0x5ac566c0d5000e 0x5ae1b6854d19ba)) (q (w 0x1bd61978b190de9 0x1c7413f84950b45 0x4143418fb90c82 0x18fa5e5c56d0a9a) (w 0xd3412a84290846 0xa941598bcb1406 0x1bd41958381052a 0xc441ff8c0118ce)))) (q (q (q (w 0x5ae1b6816b1f06 0xcba195c23507c5 0x8ea0cfc311033e 0xcac425423b8222) (w 0xd345e4825517ee 0x46c11d8c0118ce 0x5ac188819f0212 0x8ee3858964833f)) (q (w 0x2c9c4b8834904ae 0x3545668159024a 0x15b42a68cdd1b6e 0xf8c6b0432b8622) (w 0xc446708beb00e6 0xefe18883be86db 0x5b407586771521 0x2b341df8b27024a))) (q (q (w 0x1534195836d01aa 0xcae7d1823a824b 0xcac1df8f931e5d 0xc440b5819f024a) (w 0x5ae3af8a2a824b 0x3c6c2b881fb116d 0x373c3af894d12ae 0x1c2c4a786771d92)) (q (w 0x67e095812511a6 0x3572195c1251f61 0x5b409385a3005e 0x35433b871d1b9e) (w 0x15b42a68fb106db 0x4947d9819f024a 0xefe3ba8ec0833f 0x19dc4f887511d91)))))) (q (q (q (q (q (w 0x4941a6834f1f62 0x16840ba419f833e 0x4947d9819e82eb 0xd247aa8eec833f) (w 0x23d41fd8a351b7a 0x28e44278d3b0c0a 0x1d7c4a689571506 0x19dc12b8ec91b9e)) (q (w 0x3f40cf88d70656 0x3f609284d1024a 0x3f2092c6770e31 0x1b0432a40fd86c6) (w 0xcae6048556833f 0x64e14a8b710325 0x18ea268c1fd1d39 0x2f2419a45719a9e))) (q (q (w 0x2e3477b43358222 0x1bd640988728d83 0x18f431d80311a9d 0x25c6385899491a7) (w 0x2592501c5c30f0d 0x12543764a2b8ed6 0x2f2e34586331c6a 0x21e2604c69b1e1d)) (q (w 0x179c008413b8276 0xfbc6e64cdd8bae 0x34ee0fe889a99c3 0x13ae37084eb0db5) (w 0x59a6a7c7cb1d49 0x2fe603182ed17f2 0x59a6b0c6cd0eb9 0x112458a4d1d9a3a)))) (q (q (q (w 0x381e41184809b6f 0x325a5fcc1f717f1 0x10dc3204c978b3e 0x1a2c2d14e358d4a) (w 0x17542f28f529d3b 0x3bb60a08f4e9d83 0x127c25184f108e1 0x3c164b484aa9e03)) (q (w 0x398a783c04f10ad 0x3a643ae4e6380fa 0x10fc3204f0f83aa 0x9e278dc685047e) (w 0x307213cc2391672 0x21aa59cc13303c6 0x3f0478d4a319462 0x3a8278dc23f087e))) (q (q (w 0x3d3e3198f2f84ae 0x215a7b2ce97009e 0x18145454adf95be 0xd3c3a889f09517) (w 0x38327c3c2571cfe 0x7f46c34e0d8c0a 0x3e4e5ce84249b0f 0x37d27cdc6771f0d)) (q (w 0x21da542cb53150a 0xd2424783191e36 0x13c1b687511d42 0x18cc12b8ed91f0e) (w 0x1c2c6a489b91f16 0x3f418d856d0a9a 0x1a0c75b83630ed2 0x51c7a7890486db))))) (q (q (q (q (w 0x21d2750ca650286 0x5340a986331ce6 0x10ac75088b1118e 0x1cd44438a530aa2) (w 0x1a0c2b68a8b0e16 0x221e78f85c30742 0x21bc47381ff13a1 0x28dc28583191b26)) (q (w 0x11bc7d28905132a 0x17f45328e0d0ada 0x222c11c88c71486 0x1cd46cd81ab1f36) (w 0x170c78f88870e16 0xe84341836306da 0x3d3c5bd446f81fa 0x221e5df856d028e))) (q (q (w 0x221c3858f871391 0x221e1b1846f0d06 0x27460a6815310ad 0x1c2c4e48633097d) (w 0x2a0451c85570856 0x3dc09581630f86 0x12fc7cd8b7a897f 0xd8c44388cf03f6)) (q (w 0x11bc4e0868301fa 0x19bc730446f8ed2 0x217e42f869e897f 0x186a443cda30db1) (w 0x21fa529c1f90a22 0x30846cf487f9cc6 0x2d8434c8b131836 0x3e6c43f88b901ee)))) (q (q (q (w 0x98c2a6879f06c6 0x170c3b586771452 0x18343858a291456 0x11bc07e856d06da) (w 0x11be5c68f3c86db 0x7dc03182ed0525 0x21fe3938cf28f3f 0x58a545c5210df5)) (q (w 0x2dfc4204c2183c6 0x368e5f289e296ff 0x3af2731c1331839 0xfec3264e7386da) (w 0x233c1bc8ada9d43 0x3eb45c0436d86da 0xf0e10d83c29e37 0x106a7a7c5cf115d))) (q (q (w 0x9f27c3c21316d2 0x123e12b8a3f091e 0x2dea7c5c37515b5 0x144436f4fa3824a) (w 0xbec17882949f4b 0x3ece0f681689f5b 0x2c3a7dccebb0d81 0x3daa7ddc6c907fa)) (q (w 0xe4c0dd4f6b8bd2 0x3efe5498c9e9f7b 0x3f0e52c8fc18d62 0x3f162e281ef0f0d) (w 0x29b27e3c75f1ce5 0x167c3174fc98a22 0x2d7e1c98b5e9f97 0x30827e6cfc71d79))))))) (q (q (q (q (q (q (w 0x3a0c4824c218266 0x3f461dd87489f9f 0x3de47a385d51d21 0x2a7a7bcc721193e) (w 0x1ac462c4fd38d06 0x3f5639083bb0e8e 0x3a7471e4e899d12 0x2d6c4734e9d9d92)) (q (w 0xd7c64187189faf 0x2b1e2158ac69907 0x315a628c06518a1 0x1d941f14c578a1a) (w 0x320e3858c829fb3 0x1d5a7b0c2131ec1 0x239c1da83e30d92 0x3f6e39083c5078e))) (q (q (w 0x29643588f611fad 0x327a7b0c3771fb6 0x1d963b28fd787c6 0x12dc3aa86e31c49) (w 0x296429e8a250bea 0x1b8e2a6866b0e42 0x68c37183c51fad 0xddc6b687191ec2)) (q (w 0x8ea1e2cc830e16 0x1b8e1b28a9f0cd6 0x16ac3ac83890e11 0x1d243588cc7052a) (w 0x28963908a590a7a 0x22e2641c66b153d 0x3b7a1e2c3c50dc6 0x28a41e246e390da)))) (q (q (q (w 0x7e446e43c58e5a 0x3d8634085a29adb 0xd7c38d8fd78e32 0x18ec2f280029fb7) (w 0x3f76351891d1b3e 0x3f7e225824b1625 0xadc13887dd1e6d 0x3f8633a89788fbb)) (q (w 0x3bfa7f1c59d1bc1 0x1c2c49b4eff883e 0x3f9e167834e9fcb 0x56c2b6854d1fb5) (w 0x3f6e1e2860d0eee 0x310c1dd83f9193d 0x28927f4c72112d6 0x36f436386c90776))) (q (q (w 0x236411d8feb8c66 0x1b3a7f7cfc51fdb 0x4cc75c4ff18cf6 0x332c3968a291fde) (w 0x156a7f7c3c501ee 0x28e4335855b8c66 0x1c2c3e189651502 0x3f8c4ae806702ca)) (q (w 0x3f341e280f71252 0x332c7f78963142a 0x3fcc0998d3c9fe7 0x34f666583c51fde) (w 0x332c1e280f11fd9 0x327c0f2882c9fdb 0x236453b85b70f0e 0xf147f687211f8a))))) (q (q (q (q (w 0x20b66658d3d1282 0x16dc3648b1914b5 0x18cc33585551ac6 0x1c2c3e189651472) (w 0x3f8c4ae806702ca 0x2a9446c80f11252 0xf14416872112c6 0x332c69e89411f9a)) (q (w 0x20b41ac8b88905b 0x332c69e8941078a 0x332c4b343c58822 0x25921e2c3c50823) (w 0x1994331896b0f76 0x1c5c50685a112ba 0x1cb445c8a290e32 0x20b67ed83c50cba))) (q (q (w 0x24a40b48267064d 0x210474e87cb1002 0xe4c58c894116a6 0x1b1c36480f1144a) (w 0x18cc6de8c0711b2 0x18342b6854d1fd6 0x3a72506c3c502b6 0x56c306856d0a9a)) (q (w 0x301c1338b7e944b 0x3dc7f48bcd0aaa 0x311c35185b71282 0x24a4330896b1be2) (w 0x1c845068965144a 0x1cb47ed882d1452 0x311c7ee482d878a 0x1974131866512d6)))) (q (q (q (w 0x24a2506c63312ba 0x16742a68a0d1d92 0x285432e871712c6 0x8ec66583c5105a) (w 0x168449743c59996 0xaac124482d916a 0x18e47a5863c941b 0x28e42888a4c942b)) (q (w 0x91c31e4a258c0a 0x348417f4a4d887e 0x28ee3028a3a94b7 0x3dc253bc6c90ca9) (w 0xd22552c43f047e 0x3c4194b7f87c6 0xc9a5c4c0110016 0x94c53b4be597ca))) (q (q (w 0x10dc59f4253852a 0x1aa635486fa94ef 0xa5259fc5dd0e91 0xbdc4ef4c478d56) (w 0x1aac15286f285ef 0x348635f8de893bf 0x34f607b81fb196d 0xeec1e786c51d1d)) (q (w 0x1d843908c429bd3 0x124c15186fa9be3 0x367c249ce770c76 0x24127a5c67b0c66) (w 0x231c6108fdb99be 0x15b42a685a31e96 0xd9438b86a3078a 0x1f2c3b9867b0e32)))))) (q (q (q (q (q (w 0x24742db85551082 0x3c346108a229fbb 0xf147ee860d1fc6 0x1f2c33d87730e2e) (w 0x24742db85551082 0x231c7a588be9fbb 0x1c5c1b28fdd01ee 0x19ec3b986a30e32)) (q (w 0x1c5c7a58d269fbb 0x349e33d86331b3e 0x124e33d84930c71 0x3f727a5c1ed11c9) (w 0x24746938fb10e16 0x3f76351854d0ee6 0x3fa673b82a30c75 0x1c6438b83650b45))) (q (q (w 0x18ec63680029fdb 0x1dcc62186fd0c72 0x31a001c67b0d46 0xb4014800b09f6) (w 0xc2411486410892 0x1bc437d8bcd054a 0x187430f8f7d07a2 0xd942f285d50bd2)) (q (w 0xf141ff856d1fda 0x19ec38c87170d46 0x153400187410ee6 0x349c7d88473123a) (w 0x3f742a686a3123a 0x19a46cc43d18ee6 0x19a61b2871a8bab 0x1bc674786c90775)))) (q (q (q (w 0x3a3a3a0c33d0cb1 0xf3c3784bcd8d92 0x181466f88f28de3 0x31c163830a9b33) (w 0xfc425e42c7819e 0x28761b28a1c9fbb 0x3d0a648c3651921 0x1bc43a44f438c0a)) (q (w 0x1e1c4e388ed0b6e 0x242c099870b1f8a 0x26fc46681fb19be 0x1c8438b8fe30b42) (w 0x3f161e2899b0d02 0x1c843a4839315c5 0x7ec69e85b7078a 0x4047dc4ae3878a))) (q (q (w 0x4d409787cb109e 0x15543c388411472 0x23e44838e910b6e 0x1c8470483f907f6) (w 0xba4571860503f6 0x3a2445748f9878a 0x1c5c2d081f51602 0x1c2c4634ae38d02)) (q (w 0x3fbe74786c91f73 0x1d2474f88af0776 0x2b8c65b85b70b8a 0x1a0439087170b42) (w 0x2b8e7e288f9078a 0x7ac7f9ccdf11f9 0xc827fac3c5196e 0x197435b86db1462))))) (q (q (q (q (w 0xf3c34c8fed1d1e 0x1d243a288df0726 0x1c847fa85b70b8a 0xba42b6854d15c6) (w 0x28c67e283c50c1a 0x1a0438b85a11e81 0xeec6984ae38c0a 0x316454286b111be)) (q (w 0x2b8c47e8e0907fa 0xf1447c8a310c0a 0x1a5c3a448f99f8a 0x1f0c3c38a810b6e) (w 0x1a5e610813303c6 0x1c847f18cdf1206 0x1c8434b4a31878a 0xf1451889931e1a))) (q (q (w 0x264c75f88be8d2f 0x23e434b8a231bc2 0x3fba34bc75f07a2 0x3df47e183bb079e) (w 0x23e634087170b42 0x23e47f6866b12e1 0x23e6306856d0a9a 0x28c635785f10e89)) (q (w 0x18aa47cc0f711f1 0x264c46f8f39042a 0x288c38b8681147a 0x1a5c07c80f711f2) (w 0x2a4c70446978ebe 0x1c842db8e9f11f3 0x366469e4a858ebe 0x3f8c4168935150a)))) (q (q (q (w 0x24bc340875f0e2e 0x23d234bc3c50d2e 0x2ab2416c60519be 0x40430a861912d2) (w 0x20443f98a4302c6 0xf5c7044aad901a 0x2ab269ecf2315c7 0x22dc0fd8d3d105a)) (q (w 0x251c340871714c2 0x2554174894312a2 0xf1434b892707a2 0x36667f1894c955b) (w 0x2ab634b8947155a 0x25a4747c05702cd 0x16e42818ca10ba2 0x290c75d86150c32))) (q (q (w 0x3d440688110fe6 0x298445b81fb1a7a 0x251c39686810e2e 0xf14174894312a2) (w 0x249c1e8882d12aa 0x251c6cc8aad0d2e 0x271a2e8c75f0d2e 0x19ac7f646978e16)) (q (w 0x20b6239856d0a9a 0x2ab634b8a618c1a 0x34f60fd80671a81 0x7ac6cb83930f41) (w 0x1c2c66f89051f86 0x2ab428582e914c2 0x1ac469847a1878a 0x2fc2556c3cf14c3))))))))) (q (q (q (q (q (q (q (q (w 0xeec59f4bf183f6 0x28c436386c91b1e 0x364c46a87211b7a 0x24f47f283c50a16) (w 0xe7c57447a18f42 0x3dac48588ed1842 0x358c46686c91d06 0x384433586330b3e)) (q (w 0x167c7084d99878a 0x26fc6cc8f7b1e1b 0x368c0b44d998f42 0x19c1cf81ed1b47) (w 0x3d0610c80cc9e73 0x3dac1dd8b3f1dc5 0x1b2436387211462 0x2cfe33586331ac6))) (q (q (w 0x78c1958b5714a1 0x234445780670266 0x3de2195c2e90cca 0x167c741832b1e72) (w 0x19ac3198b3f105a 0x2392195c3c51c22 0x2cfc7be882d8b3e 0x1e8419580f91c22)) (q (w 0x1c2c4dc432b9b32 0x2d5e3858904967f 0x3dac6ff8fb91672 0x1c841df8393078a) (w 0x3f3a6cccb3f1d7e 0x231c473839f1672 0x3a4259cc70b078a 0x3afc59c4dff8b6e)))) (q (q (q (w 0x23e259ccd99167e 0x2cfc39083bf079e 0x3df475f88e49b33 0xcac59c80f91b32) (w 0xa2c5e6432b8f42 0x3d1c6ff4b399ed6 0x3e3c09987871c12 0x2354390872d03da)) (q (w 0xf161e289351672 0x24d41e28f0d1169 0xf1619587a11fca 0xf1407b8ebf1169) (w 0xcae3d0832b126a 0xa4a1e2c4491429 0x300a149c06703da 0x300a3d0c6b11f2e))) (q (q (w 0xb7c7b94b39848a 0xcae3af832a9b33 0x19ac2d1872b0e31 0x18343af856d1c22) (w 0x37fe7d884730a9a 0x1b247608e911c11 0x19ac3198d630d8e 0x1c846ff894d1f62)) (q (w 0xf442e8832b0ebe 0xf462f48f7e8657 0x391a2e8c6b91e51 0x50c7874dff8c8a) (w 0x291c2054ebf87f6 0xc7a760c1fd148f 0x16c42a54f0d8456 0x2d3c1c880df81be))))) (q (q (q (q (w 0x44c73545b1862e 0x3bee1888efa9cd7 0x38d2538c36114e1 0xd842fe4e358cfa) (w 0x3b0e1b08ec28bfb 0x5d2794c20d1621 0x19cc690417586f2 0xf7e20683de8ce7)) (q (w 0x3952206c41f0f01 0x2f240c947818b12 0xd9e1b38f5e8327 0x3e6a1adc35b0765) (w 0xdcc7d743b386c6 0x31463328c509a43 0x37a272ac76b1d91 0xd4c7a84de98ec2))) (q (q (w 0x29be1aa8a6e9e73 0x123a5d4c2091751 0x1a34604448f8cf2 0x174634785d08cf3) (w 0xf7a0d6c2010359 0xdcc5d443df86a6 0x6b603581ac86e7 0x2ea619583591905)) (q (w 0x3c8a604c7751fc1 0x2a4a641c81107ae 0x31946dc8c7914c2 0xcac18883590ebe) (w 0x8440c3432b9752 0x199433189c694c3 0x319633b88069753 0x311a195cba70655)))) (q (q (q (w 0xeec3a4874b0e4a 0x311e24a86408e97 0x3d1e0fb806302d1 0x2e5a7a8c70106a1) (w 0x39b25cbc3f118c2 0x6540e84c618496 0x2a365528a8c9cdb 0x3d7e0fa81fb115d)) (q (w 0x35827b5c0450939 0x1b1c6b14d6187fa 0x23527bcc6330cd6 0x383a7c7c8b501e2) (w 0xc5c7d64e0f8ee6 0x1fd27cbc34904fa 0x1d1a7cdc2e505be 0x1af454986ab13be))) (q (q (w 0x1aae39087610f12 0x6aa3c4c7050695 0xc5c12949df86c2 0x2a4c1a4870504a7) (w 0x50409d4fad84ae 0x3ebe2cc87168277 0x3f164c78e751325 0x1b1c22c8741193d)) (q (w 0x14f43a485dd1cce 0x58a22cc7190e42 0x17bc46f43ed87da 0x30244d0453d8e92) (w 0x26a447889be8e83 0x264c3ba8fc49813 0x1d7c66f89029f8b 0x1dcc35184929f9f)))))) (q (q (q (q (q (w 0x36aa249c6331c1e 0x18e450a8743005e 0x1d0e21d8ae71f5e 0xe4c1cf845911c1) (w 0x337c47f44598ebe 0x1d7c22c87c50266 0x26a4174866b0656 0x18cc19584930e86)) (q (w 0x168a22cc1fb0cd6 0x383c351891d1d8a 0xdec16c8a6895cf 0xe4c14a85bd0526) (w 0x3dfc3a487a111da 0x185426184ff0b6e 0x1c8404b8f431a7a 0x2a0442c8f3517b6))) (q (q (w 0x19c0b487c30f96 0x1cb44cd89871396 0x34f60fd866b0c66 0x7ec5f88fdf0f31) (w 0xe7c29e4dab85d2 0x4cc7f9453d8726 0x1c843af853d0f8a 0x34f41748dab131e)) (q (w 0x18340fd845915ce 0x1d0222cc32b0ada 0x14f633586330e86 0x24745738e751a4d) (w 0x1d0633587730d46 0x18f4573c44b1a45 0x92c11488231626 0x5a43cc8a510f8e)))) (q (q (q (w 0x1994033866b0c66 0x268474188fe9a47 0x349c4788fce9a4f 0x30241748d2303c6) (w 0x116429e8fc50e82 0x1166335832b0ada 0x18a229ec541169d 0x17ac6c746298a36)) (q (w 0x14f46c74c098bb2 0x1d143d086af052a 0x25c7bc875f1812 0x1164498866b0e42) (w 0x255222cc6330656 0x251c3a0894d1b56 0x249c335874311e2 0xcac2b684591292))) (q (q (w 0x2b8c20444598c66 0x25c3af8fd48a7b 0x22c429e81f5115e 0x21c44098a431b2e) (w 0x142c35b86df10e6 0x23346de82e90cca 0x23c445f8741118a 0x22d4460866b0e86)) (q (w 0xcac2b6863308b2 0x14f65fd895e88b3 0x360a3d0cfb70c31 0xd7c4b14ae386be) (w 0x285c29e87191cea 0x275c0b14a178e5a 0x348e30281330c32 0x3fac6034d279d72))))) (q (q (q (q (w 0x25ac4ae850b1a4e 0x28a4195866b142e 0x18cc29e87430e5a 0x1d045fd832b0cd6) (w 0x18cc335853d0e86 0x14f622c832b0ada 0x2d6a3a0c21717bd 0x14f445c835f0eee)) (q (w 0x142c6a0445988b2 0xbc2b5453d80ce 0x2fee2238c23142f 0x3a7a3fdc0670ff5) (w 0x3b1c4574d278e42 0x360e12e82949a7b 0x36ae2ec85eb1d19 0x36662028d990811))) (q (q (w 0x3b2269ac3d71a69 0xece1d98e838cee 0x13c51f4e9f8256 0xf7275cc6771e5e) (w 0x319422c42898512 0x116612b8ea687bb 0x1f1a632c0531a31 0x18c2878d199c0e)) (q (w 0x109451f4e079e8e 0x8dc7304a3f8852 0x2a4c18b83509d4f 0x3b1e08588789d8b) (w 0xe7419382990815 0x3cbe2cb8e108533 0x3cba7a1c6751f5d 0xe7c69e4f2f8eea)))) (q (q (q (w 0x36ac7484d3d8726 0x37ec45883fd0d8e 0xcac46086051c12 0x3f421fec75f0e42) (w 0xb9c1384dab8bde 0x3c00884229f6f 0x1e327e2c4470882 0xd3a7e7c16700b2)) (q (w 0x114c4ee4fd1809e 0x4d4747445380b2 0x114e09a845293bb 0x204418ec31d04e1) (w 0x59c3e387c90fce 0x19942414e8f85d2 0x3efe6938fbe9fab 0x17bc6938bcd1b55))) (q (q (w 0x19947474bcd8e42 0x1fac18e4dab80ce 0x15bc30c431d9026 0xc744138859175a) (w 0x142c0fd82e91b56 0x337a6d5c66500ce 0x2f344724e8f8ebe 0x34fe69f81669fd7)) (q (w 0x79430280670a16 0x234446a88df0266 0x3fbe0778bcd11da 0x3fbc355c6710d55) (w 0x3bc7418e8f1fd6 0x3fae3af8f431e5e 0xf72363c6c71bf5 0x1bc47e14feb9fd6))))))) (q (q (q (q (q (q (w 0xf7407788e10ebe 0x3d4a1eecfeb0656 0x349c62c4fc38bd6 0x349c2ec8fc29a4f) (w 0x1b1e3af86c71f76 0x1d7c7418cd7124d 0x142c30c88590f96 0x4cc3af8f43128e)) (q (w 0x1b1c47a860503ca 0xcac4a48f2f129a 0x1aac4aa46c787ba 0x31a1eec3dd0d8e) (w 0x291a363c02d0052 0x2332523c50b05d2 0x34f40fa8a470d56 0x2f3445a88b9115e))) (q (q (w 0x22fc3908e831996 0x22dc1fe875f1e86 0xcac4608f2f118a 0xbb444c43dd87ba) (w 0x4f47cf43fd85d2 0x2ac06346ab86c2 0x349e3408a2e979b 0x250269ec67b1ab5)) (q (w 0x158a741c37706e2 0x14344ca4f2f8a82 0x5c425e4f9f9152 0x3eee7c58926897b) (w 0x3eba7e1c06708f5 0x34640b44feb8d0e 0x2f965f281689a33 0x12027f7c39f01de)))) (q (q (q (w 0x2ba46ee4b6d96da 0x3f126eec39f01de 0x367c35f856113ee 0x27de70786a31b7a) (w 0x48a707c6811f5d 0x166c3344faf81aa 0x247437e8e228cd3 0x1a8c4fa8db114ce)) (q (w 0xd7c38d4a678cf6 0x266c33089949c47 0x197c49b4ba99752 0x3fce5d4893d125e) (w 0xbda7fac30704f9 0x2dac54942f78d8a 0x141427f84aa96d7 0x239c0f788c69fef))) (q (q (w 0x3fee2e4861a9ff3 0x3327dbc0651f6d 0x14247fd4ffd85ae 0x3ffe035817c9ff7) (w 0x3292800c05d12d1 0x1746184ca580ba 0xe8c170840aa007 0x18542de8ca08747)) (q (w 0x3c444a350058c32 0x15ac44f81829e23 0x1a343478e5ea00f 0x11e400d84329cbf) (w 0x13cc32c44818902 0x1e4232cc5331a6e 0x231a804c0f301ce 0x3bc714500b87ba))))) (q (q (q (q (w 0x2f0e2288bc29c53 0x59c21989691035 0x2f72806c1ed194a 0x11c24c4bdd8a82) (w 0x864296500f8946 0x1e140768bae8a5b 0x392a3c2c7db0fc2 0x1045f447db85d6)) (q (w 0x3eb2020c0cf0196 0x36ac5f84baf86c2 0x204c53c875697d3 0x365c3d088590d6e) (w 0x31844214dab8c0a 0x1f1c3e487e71022 0x13dc3674c6185d2 0x160c16786511c97))) (q (q (w 0x1d643ad86ff1ea2 0x18742d785f2a023 0x33c0dd81b109aa 0x405610c862ca027) (w 0x27c41a787510e31 0xcdc5f6901093e3 0x1c143838eb313e2 0xe43e981c897db)) (q (w 0x93c30487c10262 0x19c3cc8bf102d2 0xba4225845d132e 0x129c35e89cb1a86) (w 0x1c3440c84a9050e 0xecc49c87f10fbe 0x260c48381e307ae 0x23241a883e912ce)))) (q (q (q (w 0x270c5f6834d06ca 0x269407b815d1362 0xd341b288c916de 0xe64d889c317da) (w 0x1d7c4e783a116e5 0x259c46481e30072 0xf5c1f48365120e 0x2fb41a8834d1306)) (q (w 0xe64e189b10d1a 0x156a0aec9c30cd6 0x269407b8a811472 0x1dac20c424f8b12) (w 0xb5c4b383e906be 0x5a413781d903f6 0x3dc12787c30fc6 0x265c4d289bb00ce))) (q (q (w 0x24e42c985890b1e 0x2bac46485810766 0x57412580d70cd6 0x2d820aec9c31362) (w 0x26944dd80f70b86 0x2a7c3a78dcf139e 0x30b44e542878d1a 0x1a343af8767139e)) (q (w 0x195c37e8758894f 0x24e2254c7170aee 0x78c2548363094e 0xd7c19f834112ce) (w 0x23240aa8907050e 0x170c4dd44a98296 0x156e346876916c2 0x163c38f833f0eb1)))))) (q (q (q (q (q (w 0x57433584a88c13 0x20ba0aec9c31362 0x31cc14f8151108e 0xd641888beb1526) (w 0x2540d4471f9362 0x2e1c42080630fa2 0x23a44d285c50aaa 0x2c9c08d81210726)) (q (w 0x232441781e5002a 0x4ac0a5815102ae 0x25607184a5050a 0x201446485950b01) (w 0x259c12580d705d2 0x31741a683d71272 0x1c7c04a8c010766 0x241c4e589971376))) (q (q (w 0x355c7658bc71af6 0x5744a8831106b2 0x1c343d589c31362 0x273c2ad89a4812b) (w 0x2e5454f874f01c6 0x5764d883590e3e 0x265c4dd87c319fd 0x24e42c9858f049e)) (q (w 0x93c07b89a4849f 0xd7c4b385810b12 0x35c57588c9050e 0x254425483b30072) (w 0x26c404a865d02ba 0xd9460d40399386 0x5761af8d78812b 0x35ba127c58f071d)))) (q (q (q (w 0x1da437f8759067e 0xa1e3b48e10850b 0x272a252c3591b89 0x93c23682e90d0e) (w 0x78c4e784f716ea 0xcfc4838e090eb6 0x15f42bd8e1302aa 0xd8c49c87690d1a)) (q (w 0xd7c4b3835912a2 0x397c28589968953 0x222449c886d1dba 0x7ec5ba8d6505d2) (w 0x1d9c4b389cf1396 0x162464e815d1cf2 0x35e44b3455b8d1a 0x1c3673c89cf1e3e))) (q (q (w 0x1c7e78f825912cd 0x1c7e38f8fd3139d 0x10460b481fb0821 0x10443e3886d1cbd) (w 0x273c2e18a068823 0x366c4e5850b0822 0x265c38f893900ce 0x269407b870d0b26)) (q (w 0x1046347868d0ab6 0x273c78f8eb112cd 0x19743a78a9f134a 0x1c366cd89ca8ab7) (w 0x26c2208c55b0821 0x32fc474455b9b8a 0x16dc2e185cb134a 0x33544388a4316ca))))) (q (q (q (q (w 0x272c2ad89970a16 0x1c6c4e7865d0ece 0x241c0f28e790e3a 0x281a2adc9b11aae) (w 0x272c2e1865f0a16 0x1a343af8767139e 0x24644e7468f8d1e 0x1c3238fc5b70b86)) (q (w 0x33b44458a4316ca 0x18d4698470d8e3e 0x18d65ca8c7917ee 0x1a3c31a870d139d) (w 0x164c2c48997134a 0x355c48381e50ab6 0x35ec4dd841112a2 0x34c2208c0391362))) (q (q (w 0x2ab447c455b879e 0x1f0c5408df511d2 0x3dc0fd806702d2 0x349a386cf1f139e) (w 0x1c344cb871f8b26 0x5a2386cf1f139e 0x335443987cb063a 0x272c033850b05d2)) (q (w 0x7ec340867b132e 0x1c344d28b6f0cba 0x25444b381fb094e 0xd8c1ac835f1272) (w 0x1c3646489b10822 0x1794007800b105d 0x1c847738e571d22 0x163c4dd47ab993e)))) (q (q (q (w 0x13dc1fc87aa8fbf 0x16045788763193e 0x3dc1d08ab68ec7 0x273c1ac89511aca) (w 0x16144d287df0ec6 0x26ec1af89670d1a 0x15dc2bc84a88ec7 0xa142bd44a98c86)) (q (w 0x26ec3b1858f0952 0x26c446484110e1a 0x1a3c6b542858072 0x2efc4cb8225134a) (w 0xa141b28d7b1376 0x59201cc9b10072 0xd7c63e42858256 0x12a610d8dd48823))) (q (q (w 0x27da347c35f195d 0x3dc0b1470d8ee6 0x1fd465086168ec7 0x1f7e30386168f57) (w 0x3b7a3f8c2e91825 0x170c60748058cca 0x2226188834c9033 0x2b6a47cc1fd0c31)) (q (w 0x2e7423546ed8dda 0x195c1a686bf0aee 0xec417f49198caa 0xb2e165887a85ff) (w 0x19521d8c6f50db9 0xf5c64f46f58682 0x260e38589a290f7 0x26ee0fb81e31129)))))))) (q (q (q (q (q (q (q (w 0x26ec47b81e11139 0x14602883509397 0x27de4a4832b1295 0x263a556cae902d1) (w 0x39da55bc8a300c6 0x330a156c63b055a 0x1e3c0b44b618b1a 0x2dd603380f716e7)) (q (w 0x196e3198d830cb5 0x2e1e687832b1ccd 0x2f1e278800f08d9 0x2fb621284270af5) (w 0x154a41ac0671069 0x1f2c07a81690036 0x304e4278a3910b2 0x3c4a5eec5db17b9))) (q (q (w 0x8e41294c2d8cbe 0x54421142538c76 0xeb45044c7982ae 0xb841d2828e9413) (w 0x33c43f7428f83f6 0xa441864c7d8536 0x177c2b14caf851a 0xeac7864cbf9f8a)) (q (w 0x33fe3838e0a99ab 0x172c4248d030025 0x1a82009c5b70b86 0x35da350c7f510ca) (w 0x38c41fa47f586ca 0xd94188814b069a 0x340c5f58a929a07 0x267c766814b1802)))) (q (q (q (w 0x340e188836502b6 0x31cc09e8efb1091 0xc441b28d7d17d6 0xd3412f89829a87) (w 0x350c08883f5159a 0x2b36681831106ca 0xd34549816d17d5 0x391a6a1c3110692)) (q (w 0x95c49886651bc6 0x214c436870b1346 0x26a40f5850b0c32 0x360e302876715b2) (w 0xfd45f58a9318f5 0xc4412f825d0c96 0x350c6c18fed1306 0xc441b28ea111fe))) (q (q (w 0x340c2b687f51342 0x2b342d0815b143e 0x244e3be8912959b 0x142c1cf82e91491) (w 0x3b2c1ae89a912be 0x2b344a4860503be 0x39fc498834b07ae 0x56c7668a1f06ca)) (q (w 0x23fa524c59f1342 0x238460d8a491d42 0xd941a6825f1cd6 0x31ee335863c9493) (w 0x97c424802f11a5 0x292418c870513e2 0x340e04a85a106ca 0x1c041a1864b0ead))))) (q (q (q (q (w 0x7ac1748daa8687 0x28d41f488ff12be 0x340c3878343069e 0x287c76686650a16) (w 0x26844d48931012a 0x1c046bb8ecb0766 0xd0e1b2815b1492 0xd941a1816d1835)) (q (w 0x5cc753884882db 0xecc3558baf028e 0x5ce04a83650cee 0x5f418c80771091) (w 0x228c0a1864d035a 0x7d40fe88ff11c2 0x290c2058d9703b2 0x391c43988711026))) (q (q (w 0x36f456886b70ea2 0xe8417486331ef2 0x2b344a4871915b2 0x142c76685a102da) (w 0x287c0b989310cca 0x268454f89ab02b6 0x3b2c4d480950b3e 0xe0c60b409586ca)) (q (w 0x105c152829516e2 0x5b61f4890f0832 0x267a04ac66b0129 0x268c0a581738e16) (w 0xd946cd4343812a 0x292604a89828707 0x29265248e6f133d 0xdfc00c818f01fd)))) (q (q (q (w 0x12ac1ec87bd0642 0x2afc39a85bb0cf2 0x1b8435c86bb0d36 0x279c58d886d1c8e) (w 0x202c406880f1502 0x268428581eb0816 0xe845df8d77131e 0x39e44af89ab05d2)) (q (w 0x56c4d289731af2 0x1984566894906ca 0x29244d48ea91262 0x212200cc0951346) (w 0xc6460c834f008a 0x1a3c10483e707d6 0x3fe00c88ff06ca 0x1940c282071145))) (q (q (w 0x267c2288b7d00a6 0x1c1c12589a113fe 0x263c7508a351aee 0x24c407f895f177e) (w 0xd9400c88ff1d52 0x29244d480951346 0x268c3858ecc8033 0x6600c815b012a)) (q (w 0x220a04ac31705f9 0xd0c00c40ff88a2 0x63e06a81588033 0xc441a4864b0eb5) (w 0xd0e3b48b9506b2 0x1e5a1bfc77d1c45 0xd8c25f43eb83ee 0x1ef60148b168d1f)))))) (q (q (q (q (q (w 0x28fa441c3a10641 0x95c13d85fd00fa 0x1752355c6ab06c2 0x1b5c24045d58d46) (w 0x1b5e22784788903 0x75427c84fb1aa9 0x29262858dec93ff 0x1bfc361846d0b05)) (q (w 0x11b2566c7590eb6 0x1df46404b7d89e2 0x305e3038610975f 0xba45d68e450811) (w 0x13543154c1983f6 0xbb40fb840a9a07 0x23760fb88dc9a87 0x160a6aac58f0af5))) (q (q (w 0x23ec213842502aa 0x164443a81e31b07 0x365e21384250af6 0x2aa421384250b05) (w 0x3b8c0fd81eb1d1a 0x12bc25a84bb1b2e 0x109c6aa4aa98ada 0x2e9c4184d97884a)) (q (w 0x2e9e554840905d2 0x38926d5c75f16dd 0x17143a48f950de2 0x21d4419898d0b6e) (w 0x365c77185950b26 0x1b4425d84af096a 0x204452187210ebe 0x15fc19d8e788de3)))) (q (q (q (w 0x109421487090de2 0x1bc65d38721084e 0x162464e833b0afd 0x1bc442487090ebe) (w 0x1c8421384250852 0x2c5434188308de3 0x2164409840905d2 0x10a42c9883316ca)) (q (w 0x4c36884af1552 0x10942bd88570846 0x1bc46cb8ee3084e 0x2e9e25784bb096a) (w 0x162443a8f1f1091 0x21e42bd8ded8b2a 0x3b8c2138425174e 0x12d437888571b2e))) (q (q (w 0x3702378c4af0976 0x32cc7e74ba78622 0xf641ed87cb1546 0x23ec42c8c131236) (w 0x34bc095887516ca 0x30042ca88331092 0x20bc2c9858906b2 0x1bc41eb8aa9083a)) (q (w 0x2e9c42b80130622 0x3b8c2118429084e 0x12ec25784b51b2e 0x4e21384250af6) (w 0x365c7718ded17d9 0x21e425d84af096a 0x382442b40138026 0x4e37883d70026))))) (q (q (q (q (w 0x1e32378c677147d 0x159a51fc0e901ea 0x19c7854aa98b12 0x37b67c288309b2f) (w 0x3892711c76b1939 0x331c3b586d116b6 0x12bc25d84b50026 0x12d40098cc706be)) (q (w 0x331a722c4af0976 0x12ec25a801306be 0xa2c6da4e5f895e 0xfa461e8dc90eb6) (w 0x39143808e5f0e32 0x4c663876b0da2 0x36d625784bb096a 0xd7c5aa87010695))) (q (q (w 0x25f420b4e4587d2 0x2c524bec75b0832 0x10a43688e5f8d02 0x1cb472f4e678846) (w 0x108c25784290da2 0x215c3408a149cd7 0xc6c21184291cd6 0x12d425d8b8904c6)) (q (w 0x16642b14e6b895e 0x2e2421384231d4f 0x3b2e25784b50976 0x126424f80870a71) (w 0x109421186d10d0a 0x12bc25a84bb1712 0x3e42043ce6b1062 0x21c2f181230112)))) (q (q (q (w 0x109c21284230ace 0x39ac418831b1712 0x12ec25784b51d96 0x12d425d8b890b32) (w 0x399c5c44087895e 0x36d40438b870a73 0x21e25a84af0976 0x16dc2e58d450ad1)) (q (w 0x399e2d08d788d0b 0x12bc25a84bb0a71 0x1cf464345398e5a 0x19d4712473d8622) (w 0x166439e8ea69cd7 0x10a429c8857170e 0x2e246da84270846 0x21e425784b50976))) (q (q (w 0x37b44374087810e 0x21c211865f0cca 0x1cf62cb8d6e8a73 0x1bb25c4c6831629) (w 0x142c1b78b0700a6 0x331c68f8f948ddb 0x1a1437681fb03de 0x11442148dc110ae)) (q (w 0xa0c43a86f110de 0xc6c41780fd1092 0x21c21184270a72 0x12bc25a8db51a1e) (w 0x3aa2376c3110976 0x21243768ee30b2e 0x36d4687882f01fa 0xc6c25d84af096a))))))) (q (q (q (q (q (q (w 0xd646b746ed8a72 0x196a6f6c5970de3 0x35645f5829118c6 0xc441ac8f951a8a) (w 0x2d9444085688cb7 0x68c39686850bf2 0x196c5d3885703de 0x20c403384250852)) (q (w 0x109c14188750dda 0x37b477180870846 0x2a4425d84af096a 0x12bc25a8db51a1e) (w 0x1c2c68742838976 0x12ec25784b51b6a 0x196e1888dc88ad3 0x3082342c56910dd))) (q (q (w 0x23ec0ac81e318c2 0xfa41fd80e31096 0x21d432d834317d6 0x1bb441887691aee) (w 0x12bc25a8db51a1e 0xc441ac80870976 0x378c50343438d0a 0x3b8a32dc5c30a16)) (q (w 0x1a146d0865b0686 0x21c42485390846 0x36d41418b8710ae 0x21e25a84af0976) (w 0x15a4437866b1629 0xcac21184290da2 0x12bc25a8db51a1e 0xa8c62a42838976)))) (q (q (q (w 0x2c543358a908687 0x1b443968b888a73 0x15a625784230852 0x2a441ee86771561) (w 0x343c04382831092 0x12ec25784b51b6a 0x1a52141c56910ae 0x1cb429c45698b36)) (q (w 0x343c21184290da2 0x12ec25a84af1b6a 0x28543358e248a73 0x14e442b87210ebe) (w 0x10a436880870506 0x5a2043c4b50846 0x3072141c16711d6 0x95413a453981ee))) (q (q (w 0x148c24e465b86aa 0x1a165678b148cef 0xa0411946958932 0x1e0c3c687d50fc2) (w 0x59c01d801d025e 0x19c412827102d2 0x1272140c2e90cca 0xabc26b8249004e)) (q (w 0x362a376cb150c72 0x8c23c1c7190cba 0xe5418f832101f6 0x41408a886681f7) (w 0xc7e0a38f168463 0x1f5609e814710cd 0x1f8603b806b10cd 0x21be038807d10cd))))) (q (q (q (q (w 0x2f32440c7691c3d 0x3dc73148eb80de 0x1cdc5138ca8940f 0x1e5e0fe8796944f) (w 0x9c231bc6370e39 0x171c30d4ab19a66 0x34fa5d3c505159f 0x7b47f74c5580ce)) (q (w 0x343e6548bda98c3 0x397250bc033142d 0x2bf43408d338876 0xe845f24a17942e) (w 0x13d40624afd83f6 0xd7c5d74d3f819e 0x35de33d8e5a9ab3 0x2b0a179c2f316d1))) (q (q (w 0x88c3cb4d339a66 0x181407f4da18a1a 0x180c27f8c3681ff 0x106415583e0986f) (w 0x30d61058c350606 0x2aa26f1c53f1551 0x2aa629f8033005e 0x59a6f6c4f70b01)) (q (w 0x15ea01dc0590076 0x36c0d84e1f88c6 0x16bc0d04e5b81aa 0xebc34e87368b5f) (w 0x6cc1c281ba875f 0xe9c0f8840a870b 0x1a763bd8c5e83e3 0x3aa62fc63318f5)))) (q (q (q (w 0x176c2b240eb8b2a 0x2b0c381863c98f7 0x398e2cc843b0d02 0x602765c4471ed9) (w 0x216276ec3650b36 0x13342064b45968a 0x154c680805700ce 0x2a6c65281690352)) (q (w 0x3c607887c90f9e 0x1602266c6331ac5 0x1d643aa833f0c92 0x340619f875a8c93) (w 0x38b42be8d551ad2 0x1da47f086490dfe 0x35a2324cd7b0b1e 0x355419f875b0d02))) (q (q (w 0x1da437f8e2d0afa 0x3fc2785cd7b0b1e 0x1d541fc833f1bda 0x35ec3248f0b0eb2) (w 0x3c2e127858f0ed2 0x1bec64983011135 0x1a644aa84fd0a1a 0x170c3988b650c36)) (q (w 0x1f2c4ab89e710b2 0xcfc66b8c9f0f86 0x7947648719124e 0x2534095815511ea) (w 0x251c5b789491e16 0x1c5c2ca88b70b26 0x29a46858d089927 0x32c428284ff0fda)))))) (q (q (w 0x2164678829b0c36 0x1f243e589e71022 0x1a7a684c5c30f86 0x141428587311c42) (w 0x1cc64f388610b86 0xa6c430cf3d0811 0x1cc430d88591026 0x170c4f38cf11a16)) (w 0xe63 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,207993875794555024665588318212),(1,1139543211104600252),(2,207993875794555023565875363844),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,7932757550916841644097),(12,14228332628),(17,7674638256168252850309),(28,876630),(29,10330505465492771381255),(31,84929621543246900267909127),(32,4219236426774196512525347661684876),(40,896320791397974151),(42,10330320810210796642311),(45,127006949040225),(52,178283314408939000453610389508),(57,106115557138606),(63,65289410679057909577621637),(67,80273342496881),(71,13614165527149926465544),(74,106114886017169),(75,15571148975),(81,4462669916623847844076646281920645),(83,108313439240333),(90,113260906021007),(93,127557844762648),(107,15503777959),(111,117661972979867),(112,7748348669620493910163),(117,127557778710681),(118,14942159953224739758086),(120,1062180362136924143384868921369),(125,762659318920865376213167079464),(126,6235476935654773530676),(127,279805582297411222430007156758),(128,10330559509787811454981),(131,548888),(146,140752992010409),(155,1085495069049110726),(156,25994340227052891329839108),(157,6641544022998964535348),(174,1769665),(176,2109568691251538281200733216997384),(181,16980345020),(182,9445782431459014279328),(185,117661972095060),(186,905316444572688534),(199,7895918115861831000198),(201,815247201609703581),(203,990910679572709509),(207,8892375605650314879142),(213,101166613864598),(214,62870931737938504883249287),(215,62870636581021727692275848),(218,4462669911486872350414054800654482),(237,10330568523584068886553),(248,11806479192864883712017),(271,72846082459332233862955144),(273,1445708812874547232),(274,14430150809),(275,4612122914324513988628),(280,7896021699202881994838),(281,1315079681447600132),(285,126456722808896),(288,828761848849604741),(295,15571099863),(297,8707908164913219395753),(300,1581225),(306,117108659953811),(309,138554573168781),(316,8560307158836116242568),(320,3300891424410898137691506626188913539752919065),(321,46524683745734436907960492245091680262),(322,1261090910469521416),(323,15503991000),(324,3910993502291873857566),(327,2535558721303479567159450793091080),(329,180758892994059742028555821076),(330,12483674284),(332,96725429056282854917668884),(333,114859759342597481028755488),(335,12752167047),(342,8707908162161353228429),(346,8744747577974843482260),(347,732949363142068955020605325318),(349,86441664311034065799340054),(351,13577312602188096593959),(355,4868293345967529398097962876371080),(357,9445602261634188107936),(366,1441187618040832017),(377,869298643810885777),(379,9335137996364538306705),(382,106115355779217),(383,1085473625753428145),(398,8782540869556344792471200375939080),(399,99517144965255),(401,127557778972841),(405,16979255381),(410,6789217066326187810969),(417,124257968726189),(429,1153027618821636253),(430,106114818711702),(435,1153027619627016352),(438,623972861490980345652703830040),(441,9445602263832808644761),(447,16175005889),(449,1974425),(450,5111711971772587458231506138464396),(451,31133418915280303409061913),(453,17181401243),(454,12987070831177568067609),(455,15571099864),(460,11806479192865621934111),(465,11806208965891655467037),(468,11363433064927097757716),(471,14020088508101261893661),(472,11843318662559812943920),(473,15503532182),(474,139101174472878),(477,139100905914525),(479,1139548159779242141),(481,1013416031379857565),(482,5132024102214232180264296217116804),(485,1139543209829458101),(488,1153060607928680605),(489,7084252354570109820981),(490,9298023808193663434908),(494,1139537711398584407),(495,106115691356337),(496,106115691282591),(497,12953575596),(501,11806208974137992618001),(502,28412966809682178847457300),(504,12819202207),(506,815235655193903188),(510,756683909819277361),(518,2804229396311381688324),(520,15101264065),(521,972895731307806868),(526,80273342496835),(529,108311694327940),(530,109411205955716),(531,116008275722372),(532,124804368744580),(536,1459208065542299652),(537,1459212463857246212),(542,8117540287063193264261),(548,954875284611965060),(553,3468379739159299039239),(556,70126220951341722898866310),(565,963883583378350214),(566,1035941177416278150),(567,2150098845719631791801134055735300),(568,1035945575865442438),(573,3579060201952221798408),(576,54504919607700529874655000639750848561),(577,99135754491495030840434713),(580,1062960026334036105),(583,69823804988457783964074153),(584,4462669903023358581927225664348293),(585,9335137995814312771752),(594,14430052533),(595,9482108374784523182112),(596,1013430876934512797),(597,15053020595190753755202),(599,112709740839044),(601,279803768724151286813908172808),(602,113809252466820),(604,11806479192864883712025),(605,120406322233476),(606,69823472825457920598876313),(607,1040432680335081608),(609,1585320401457225760),(611,277323052425788736680382013444),(614,15973810407),(616,12986944727637813633041),(627,9297870650066969567265),(629,13577312604388730724400),(631,13577312602189103489072),(649,8043748802220925706372),(662,8302025743848065704081),(667,72241029379841192283472006),(668,3136216737647471829014),(669,1080987069898621072),(670,279803768797938268057018507284),(677,981902380739747986),(684,3394583752918306299924),(685,139104060022941),(686,137454121820307),(692,623989487689469876103349305497),(696,70126036420842894237401220),(697,68725181423645),(706,123709488275606),(709,14430150806),(727,995397782834733202),(728,75566202618122521378521275),(730,120960977617050),(735,1711436585126027349),(742,229256563695693),(744,279808000370424893023302664236),(746,139104396042404),(763,1135030266232471708),(766,1044928033289609351),(772,9445858993204583129239),(773,262472003637517751443241058334),(788,8302025743848468381841),(794,140754468405429),(795,118760477753509),(804,128108608626903),(806,104465551319193),(807,562996686692261908),(812,594281345077924863726713372838),(813,6678514081137014407303),(820,17181614233),(825,1085494518957596873),(827,70125261608051102956265608),(828,309519165997544756919495245870),(831,132506319167657),(834,9298240004618700071108),(839,127004935749768),(840,1878047777884643353),(841,1035941177416278159),(842,623994323909315718777404965060),(843,131956831289431),(846,132506252411064),(847,1639371844329504812),(848,37480722275684918933962796),(852,77380587593332631719747760),(853,1044962118485704857),(858,1135039063399170220),(864,2150175607069896720337864199553028),(867,7674732831760427630725),(871,1080995317645164718),(873,186922681524277),(875,99135754595081671299113028),(881,128452537793668148296753200),(886,41875550220002216351079281962383638693),(888,15101264053),(890,8781695141208057651351),(891,77380144857966262831538351),(902,1139543212379775073),(911,16980304073),(917,12416393268),(920,4650255335997900516593554156655800078116847647),(925,127556839211161),(926,15101239480),(928,9445602261634255134865),(929,76473118397806123796562088),(933,9445872508950931685533),(935,127557778972856),(945,10330559516384881221654),(946,17181941953),(951,382842804113686548),(960,1035946126091075784),(961,5192752454625497773180896252657696),(962,5984004101564573910334227410468870),(963,3394583733124747935764),(964,124807321944214),(965,1751958533056086060),(966,1823994134176776196),(967,154487558414356),(968,1842008532686258180),(969,2150158270771006118234128973406212),(970,113260906135695),(971,11806353092076122742801),(972,279796513545776008663348224020),(973,11843318661460032880688),(974,138551283908638),(975,34154847921514998585786385),(976,279807698175895012607363776544),(977,762591013689665894536580317190),(979,968375086901174407),(980,279805884528888644087987830792),(981,3925084980185476507737997389529068100477354016),(982,1711436584052203597),(984,3481873),(985,130857454854319),(986,3547409),(987,1819482840048640004),(988,279796514172965307169472978964),(989,1974503),(990,5111761502976492949626276965326981),(991,37480722203628425615786028),(994,19647258394216945212899348),(996,3514649),(997,3547417),(998,3416349),(999,3514653),(1000,3547421),(1001,3383583),(1002,963854443031330902),(1004,3350821),(1005,89464680084040120937947153),(1006,49183728018801824099406388264465137670),(1007,106389051208812818512216095),(1008,7895895594564756512854),(1010,2892073),(1011,3481897),(1013,3547433),(1014,14942340130748496445506),(1015,1783483730447679532),(1016,37783101241484723941089312),(1017,3449113),(1018,1843353),(1020,69823731201487537983512728),(1021,13023730101353877544980),(1024,3547445),(1025,3252549),(1026,111225344864155832655675433),(1027,16980443305),(1033,3547457),(1034,3252585),(1035,138550881255488),(1036,1445724206372921404),(1038,12986944727638283100177),(1040,4169450589554852831249),(1041,3481929),(1042,89464347903039054343880729),(1044,277331515939624790701357154348),(1045,53199193175658590463164552),(1046,977366891314806812),(1047,80273342496875),(1048,756685010740740136),(1049,900800198816596040),(1050,13023730101353877544982),(1051,2629913),(1052,29319845686888028388589600),(1053,1445673074249875476),(1055,127557778481204),(1057,89464679944432381115809817),(1058,1153060609605869661),(1059,828761849185075333),(1060,954843394345042004),(1061,864771401797632064),(1066,14497161400),(1067,1134987379439861884),(1069,3383655),(1070,1080944183911415920),(1071,33853944816841031409844268),(1072,980545229090592852047519023135),(1075,963850593599782998),(1078,3481969),(1079,7895967656007152246870),(1082,684627416702812184),(1083,1008886589873487968),(1084,810728206269186100),(1085,17181941823),(1086,657604719426961424),(1087,17181663391),(1088,1013430876934234269),(1089,1387177409069359124),(1090,940899719710343969995888762940),(1091,111229698309275175898185797),(1092,101167217819798),(1095,1134992872366907445),(1097,5756032705080064180249),(1099,19647332235236435579551764),(1103,108312164229252),(1104,900799093062967305),(1113,120960709206217),(1117,139104395632797),(1118,8855301951524280041616),(1125,17614096554156082120614521895129235460),(1129,8560307180278673342613),(1133,14497095833),(1134,10330469437794794242065),(1141,62871558931741709610090631),(1144,139103792013525),(1148,12986944728737795022865),(1149,711649014467035166),(1156,1000352269719158943043914375200),(1159,1153048511153373359),(1160,1139516820744831124),(1161,132504104640672),(1162,101167016542358),(1163,563003284097843229),(1164,4888635188482085977076074961846438),(1165,4612194975767178092576),(1166,1139543211641307304),(1167,1711436583582441549),(1168,950360688592978068),(1169,972895730300788883),(1170,123314344747336099095494722),(1174,7859069664260307075112),(1181,8276094665860639745236720700375072),(1186,8486403092793753395252),(1193,29319919527907518755242016),(1197,6789217068525546537093),(1204,15089828501747556081668),(1208,126457259679816),(1210,810733703222796349),(1212,140753059455177),(1213,98967322140813),(1214,9445863475361384693920),(1216,9445872506201682968733),(1217,126458064986196),(1218,455615738149967364520397602951),(1220,11843278096073809510436),(1222,106389641527147772022104089),(1228,104465752727702),(1235,11806425149670295044141),(1241,96718677692073663508422681),(1245,711647910324084761),(1246,12986944723789992796192),(1250,562996687027806228),(1253,864777999537676313),(1254,990910679572783237),(1256,1134994527406293116),(1258,19647332181193240051105812),(1259,2892057),(1260,104465954152598),(1261,6936804533563372576901),(1262,10330568516987066195975),(1263,94569342640278),(1264,12618009843414641926169),(1265,1387155418501259289),(1266,3383639),(1267,3416445),(1268,37783101264009320020279328),(1269,7564052382712138514580),(1270,176477790969876),(1271,131401304367238),(1272,8560329682882238136470),(1273,17181819091),(1274,1153060609606951132),(1275,1139528367697461300),(1276,544759509646406076895413289100),(1277,235299515310100),(1278,1153060609002741965),(1279,7933032301282316247190),(1280,15101141176),(1281,37782510914131023553019924),(1282,1013428127551529110),(1283,26297272793355832021737497),(1284,1387177408263856153),(1285,12819341489),(1286,851279296895164548),(1287,16980476124),(1288,1062970470419103796),(1289,1067452076055724084),(1290,76473118397796776538341508),(1291,66498890031621680764616869),(1292,977380080823631924),(1293,977386677893398592),(1294,972865491113812104),(1295,119302649348120),(1296,119307280056392),(1297,119303454654488),(1298,844309262526116190051662815249),(1299,309519165960660268824102510624),(1300,17247993920),(1301,141302680043584),(1302,1589822351347335190),(1303,16980443352),(1304,1153060609606656157),(1305,140754267152543),(1306,101166211129494),(1307,101167016435862),(1308,3416405),(1309,3579060210200035450909),(1310,128103305773080),(1311,14942245541958624911366),(1312,8560329705974398525606),(1313,3514721),(1314,2892097),(1315,279803768797938281253037219872),(1316,106390084321065883868069917),(1317,2398355985748044546068),(1318,1044959371854258309),(1319,29319845709414272392757277),(1320,257506036793989633953746812936),(1321,12987016787981905371153),(1322,101715093651496),(1323,1927576378803617824),(1324,140754468831420),(1325,9445872508949119860913),(1326,689132662241525788),(1327,106115355779241),(1328,65288783368158364619120776),(1329,89464347903039054343864345),(1330,13490266265),(1331,1153060609002799272),(1332,262470492037476332793191841836),(1333,828760199313670279),(1334,3579051200252001648669),(1335,860287045972762772),(1336,104464947290247),(1337,1873550777474744352),(1338,104465953898643),(1339,1139538264241840329),(1340,1441256888481480736),(1341,900803498021822473),(1342,77378373754333815486283921),(1343,105015844151461),(1344,3416373),(1345,1531292598487195668),(1346,2072669),(1347,382843355278901268),(1348,119307279974472),(1349,77380144848956864352297136),(1350,1040442027190591638),(1351,1878069769794723860),(1352,1035908187637710935),(1353,1564844),(1354,229253879201812),(1355,37782067953580825005703188),(1356,29319845709414273399390228),(1357,3514709),(1358,382843355748802585),(1359,16980443320),(1360,116010826121366),(1361,1819512527466643500),(1362,127007083274373),(1363,87971601760398),(1364,118211795525765),(1365,703187724824897537175839735820),(1366,2213847997219260760072),(1367,9445602263833815285905),(1368,257506036793989633953746829320),(1369,127558516646021),(1370,4612100396326712680473),(1371,7822320286348798533641),(1372,563000534983155732),(1373,563003283292266521),(1374,4612100382582011887636),(1375,1711436584387575837),(1376,140752589611192),(1377,972894631594893460),(1378,176475643224084),(1379,59543433953165718772588552),(1380,855767502150860824),(1381,117660160016448),(1382,633898146381217139946320740486),(1383,12987070831176628936736),(1384,72544109484064626829803720),(1385,12415565848),(1386,15571001497),(1387,34155733455309677896400925),(1388,141301471936576),(1389,17181376681),(1390,129757942677573),(1391,41875063323312256233845407101609885820),(1392,15571026073),(1393,16980312257),(1394,9445872477612233072813),(1395,12101960436988187844616),(1396,154485410668564),(1397,15571017881),(1398,1017933926738911410),(1399,127558517030949),(1400,16980492513),(1401,8560307180828496044165),(1402,15571026101),(1403,140752589594808),(1404,3449161),(1405,1873550777608962080),(1406,309514328670786163637647212552),(1407,563003285439946781),(1408,711652310518341665),(1409,1585388571379499040),(1410,257520848090832965900827885576),(1411,257520848017045989606123896840),(1412,257520848090832965900962103304),(1413,127558852591782),(1414,17181941998),(1415,140754468847806),(1416,1085491220019675281),(1417,15503769766),(1418,9298240004618700030148),(1419,623994324093810174514053849224),(1420,139100905971886),(1421,3449129),(1422,3023145),(1423,1139538264241643693),(1424,5192891141994123632034088530215056),(1425,905316444572688532),(1426,77380144848956864553394321),(1427,12617949317),(1428,229256563753020),(1429,194072191664188),(1430,4612122918174146920480),(1431,76171182117836391251017861),(1432,140753663353045),(1433,101167217803412),(1434,120411020517574),(1435,3579082728199984545824),(1436,1139538264241578117),(1437,70124486732194071404748933),(1438,77380587593332631719485585),(1439,126458870366295),(1440,62871706505693199774892168),(1441,869295895300423853),(1442,1589817402068475933),(1443,229254349103172),(1444,828761847910023316),(1445,1535760461839237140),(1446,5608413749481610649624),(1447,137454121795771),(1448,32039854985043498058162180),(1449,1531277205324603421),(1450,17181917377),(1451,126454441107486),(1452,37782916796576829731733536),(1453,17181761720),(1454,1589806406750928928),(1455,57125324068530475028168736),(1456,1013428127752904905),(1457,1531274456545533977),(1458,12987016787981905764384),(1459,4612122919274463854624),(1460,106115557081245),(1461,9445818464106941382847),(1462,257515709381291294091886379016),(1463,140753059373269),(1464,16845750444),(1465,3394583733124747919368),(1466,27808430126420914249924633),(1467,37782916796561984512720921),(1468,3514697),(1469,138553901154391),(1470,1035942826683719814),(1471,869295895099048102),(1472,9445602261634255151261),(1473,128105185148980),(1474,810733700538114069),(1475,9335034403677772824780),(1476,9298240001318688686249),(1477,562996686692261913),(1478,1787965337157812228),(1479,563000535318700052),(1480,17181769921),(1481,475423382946137693177195593753),(1482,17181769909),(1483,6346400624718176764049),(1484,208919893876828),(1485,209463139803204),(1486,109413756452999),(1487,1157556511042060466),(1488,1441249191900200992),(1489,7047444454062500708488),(1490,103366241099940),(1491,12987070831176427577376),(1492,1080990367828746281),(1493,99136086609449551411879944),(1494,99136086609449551411879961),(1495,16174817464),(1496,101167217877149),(1497,229254349103124),(1498,12148048020),(1499,257520848017045989605989679112),(1500,194069977014292),(1501,3579082728199984250900),(1502,118761685950614),(1503,1646745),(1504,69520245147285744533102742),(1505,812120101642940573180854870041),(1506,14610298737421724516418),(1507,8486484173537817460935),(1508,103915996954781),(1509,77682782109703898513449129),(1510,62870046294216368882516103),(1511,8486452634594114191494),(1512,7969822193993922060423),(1513,3023201),(1514,279807093712985204193264795680),(1515,279803768724151307705702940680),(1516,13023869734385554604100),(1517,17247993968),(1518,120410818732189),(1519,9445602261634255159453),(1520,118211795820692),(1521,1711436583582269469),(1522,18135842811238431282331656),(1523,5760439563852157033776580529463316),(1524,2292152471877090238220027570757657),(1525,828761849185280148),(1526,972895726811005060),(1527,2695449),(1528,279803768023161519357078741012),(1529,180875367579668),(1530,69520245219349387025907865),(1531,12617949348),(1532,34154847921516098097430545),(1533,8560307184677793996933),(1534,1265564827779727392),(1535,29319845686869884097691656),(1536,12752167062),(1537,1139538264241578148),(1538,12544830929491865542676),(1539,864776896871931929),(1540,9335047913926496157736),(1541,68010120971497080356036754),(1542,1531277205324800068),(1543,176480005619772),(1544,130854635815084),(1545,13023815693936053395461),(1546,8597155632980245651604),(1547,12986944727638283509791),(1548,279803768023161519358488158233),(1549,15503917240),(1550,2213847997219260776468),(1551,69521536464407450164109462),(1552,10330568530181138620436),(1553,1044959372659425413),(1554,1445673074249875464),(1555,11843025890646184722440),(1556,62870636653085369849487502),(1557,16779165855),(1558,99136086636478846428848196),(1559,309519165960682786821769601049),(1560,10330415389651463372805),(1561,229252201357332),(1562,77378373727303970311102609),(1563,29319661214948090383171606),(1564,139104395657385),(1565,7379409246058533036055),(1566,106115221569702),(1567,16980385985),(1568,99136086640987943144554504),(1569,1153060609606951100),(1570,68010010282024888819695752),(1571,8707908157214960156809),(1572,1044952225699930276),(1573,140753462124734),(1574,1022420481855627428),(1575,99139185693982980500168729),(1576,12101573059248096878609),(1577,1022418282630906004),(1578,240188780329932554224498057238),(1579,99135754568056224505733137),(1580,140749166706847),(1581,9445602261634389500064),(1582,12953493654),(1583,15503753380),(1584,2398315440155648008200),(1585,131403989008559),(1586,1445730799080120340),(1587,101167217893526),(1588,1080943079768596521),(1589,1017928977191755954),(1590,1153060606586691772),(1591,15975173135897138167840),(1592,828758549442322582),(1593,101167217868950),(1594,8855301943827497287845),(1595,12148007065),(1596,118210721669252),(1597,8080646798916378140820),(1598,8032775134194596109512938606673952),(1599,6494006103054195196039),(1600,17181843640),(1601,15791273167954880364569),(1602,954848893111279751),(1603,17181638837),(1604,8855337958878606925848),(1605,27808430103891370167140360),(1606,9445804928566228877478),(1607,1135039610537082982),(1608,972865491113812116),(1609,9445777919062421200948),(1610,9298059818841827450941),(1611,123708011618457),(1612,3579051193653321211912),(1613,279807093712985204193063469088),(1614,140751918506168),(1615,17181941950),(1616,123314603042287727034376258),(1617,64079746868077093224218708),(1618,10330361346456203501573),(1619,12986944727639021322271),(1620,11806425149670160670752),(1621,1657386792460812336),(1622,3023129),(1623,1080966726785761424),(1624,12986944727088862855199),(1625,10330559504839942021139),(1626,106115490029732),(1627,3579091739247865233428),(1628,16980123807),(1629,725166955476254736),(1630,65289669037080275546341511),(1631,68010121106633660036661453),(1632,140751784026265),(1633,972895731106570441),(1634,17181843637),(1635,981897982156210240),(1636,62870636594536924620849285),(1637,2072769),(1638,911201249501394458749705191504),(1639,106115624247446),(1640,12987016787981905797152),(1641,983009019136208714960300400665),(1642,1387177408263987241),(1643,10330505466592283009046),(1644,869283249304879120),(1645,12987070831176964505632),(1646,1013431426018943123),(1647,17181941919),(1648,16778797215),(1649,106115490029716),(1650,118211795820694),(1651,16980517102),(1652,16980517054),(1653,16174817461),(1654,208915598762076),(1655,140751918243993),(1656,1711436584052072507),(1657,17181917343),(1658,14497022121),(1659,9887819639268466335748),(1660,99135754491495030974652441),(1661,17614238560735380151456110419145769004),(1662,108312969494662),(1663,972894631259168916),(1664,140753461780631),(1665,9445746394416732020896),(1666,118761685434439),(1667,118761684787223),(1668,382498151756744576290412798169307259600927),(1669,14905446628855839596585),(1670,1085495069049110703),(1671,96723547754106312634736672),(1672,15973769406),(1673,995412079304810661),(1674,118761685950662),(1675,16175136952),(1676,257515709381291294091886362632),(1677,15975263196342934249477),(1678,257515709381282286892631638024),(1679,117110941851805),(1680,1153027618821611673),(1681,29319661219429147404869652),(1682,16175128673),(1683,16980312265),(1684,120960709206164),(1685,132506722164949),(1686,6567788573550717419548),(1687,118209849475231),(1688,16980476092),(1689,574469468081893935421320233092),(1690,472943571497199703477906046984),(1691,8855446076609772716231),(1692,12987070831177568526368),(1693,6641476438212456382497),(1694,1974488),(1695,7637744768020833730696),(1696,29319919473846178935898120),(1697,11806425149670160539665),(1698,959366236432547868),(1699,8560262140434175893637),(1700,16174743721),(1701,1080995317645164735),(1702,1153060608935772366),(1703,15975272216736261414920),(1704,118761685827719),(1705,118761685852295),(1706,123709488251078),(1707,118209849499807),(1708,1974465),(1709,16175136984),(1710,69822882502617717389164677),(1711,12986944721041146249247),(1712,137452846440607),(1713,130857454854370),(1714,1711436585125814325),(1715,1076486768202145926),(1716,1076488417469587590),(1717,140751918268569),(1718,10330613552982870097937),(1719,15101264056),(1720,15680241429891399876688),(1721,127556503502957),(1722,9445818460806795862192),(1723,132506319429828),(1724,14497095864),(1725,15101255864),(1726,7969822200040766210183),(1727,118761685926041),(1728,131404995559591),(1729,968354193227153438),(1730,7969961814927749488775),(1731,34156139369260889183625233),(1732,118761685434515),(1733,279807698175895011507852148768),(1734,7969822190145161560199),(1735,981897982156013608),(1736,1085495068713197741),(1737,3579051200252807127069),(1738,1071984270166999137),(1739,84627943648308485461057558),(1740,1000352269977598010409617891360),(1741,1974456),(1742,55616491367525793297211525),(1743,15839584452),(1744,240188175608732311526922518545),(1745,25691887514808089223266312),(1746,52896666541324006669254792),(1747,959367887847833733),(1748,972895731307823254),(1749,139103791931605),(1750,7859128219301800099880),(1751,15503769735),(1752,16980517048),(1753,17181843625),(1754,968354193227153521),(1755,623994323909315716578583052420),(1756,8486358059002610696360),(1757,9445602261633114284177),(1758,15973802081),(1759,14295834808),(1760,139103389237426),(1761,127557778874552),(1762,14430052536),(1763,1153027619828261021),(1764,140749837844652),(1765,828761849185149061),(1766,16778797246),(1767,15571099832),(1768,972895731307823239),(1769,137454457340082),(1770,1013430876934512800),(1771,990910679573217413),(1772,12986944727638283100185),(1773,15570837685),(1774,3578961113414436593686),(1775,12544222866020157857817),(1776,17181638857),(1777,118211795779732),(1778,140753663025311),(1779,120410953269398),(1780,139104395698333),(1781,1044962122311262409),(1782,1076479072627450006),(1783,140754267545831),(1784,16980517052),(1785,140753663287486),(1786,1387155418836803613),(1787,1067452079008948356),(1788,70126220906306276448305288),(1789,2072814),(1790,1950094376806252576),(1791,7464206540028564911541265600159783),(1792,12544348980005004877844),(1793,16175005897),(1794,9445818456958303469725),(1795,279805883643345844957060694033),(1796,2072766),(1797,972894631594926228),(1798,12986944727638753157151),(1799,17181614281),(1800,17181761752),(1801,118761685926023),(1802,972895730904801415),(1803,14430150791),(1804,132506722246871),(1805,1139543212446990500),(1806,8744680027829260558468),(1807,1040450275608510671),(1809,118211795755192),(1810,1153058959668330702),(1811,169334790389813),(1812,1387144422915022873),(1813,986407079945396372),(1814,138003206561927),(1815,990910679572709523),(1816,118761685573767),(1817,972894630990479507),(1818,132504910110884),(1819,140751515803838),(1820,8560262144832692625606),(1821,140751985352857),(1822,17181638825),(1823,111225344864159680946511889),(1824,120411020517511),(1825,127008090030249),(1826,17181450390),(1827,111225344864159681416273961),(1828,15435751491),(1829,1080995317645107374),(1830,140753059193013),(1831,118761685328007),(1832,11806353092076257116189),(1833,12986944727638752878617),(1834,15570837673),(1835,120411020517526),(1836,8301750990182512992398),(1837,6936696433976968110220),(1838,8560239617486827618436),(1839,9298240001318688727236),(1840,8560329682881567031432),(1841,117111478583444),(1842,15975389310328519335968),(1843,110513872109721),(1844,8486475169635755163801),(1845,9445858997603166437577),(1846,8080529676185585819798),(1847,16174997657),(1848,16980517084),(1849,9297920179767735935061),(1850,140753059455189),(1851,8707908162161353261224),(1852,16980312248),(1853,140751784050841),(1854,1013429776952729733),(1855,1040432680939102358),(1856,7859141737249454194841),(1857,101715093749812),(1858,127558852591785),(1859,117110136406173),(1860,140754468200605),(1861,1878069770600489028),(1862,981897982155882520),(1863,2072735),(1864,9445872513898734149806),(1865,1711436584387518493),(1866,1531292599292960788),(1867,15503769769),(1868,131957436235919),(1869,9445863475360981967008),(1870,9445741889717794054296),(1871,15503532055),(1872,11946680473),(1873,1022438075987951764),(1874,10330568530181138620424),(1875,990909030104375492),(1876,1769641),(1877,127557644656833),(1878,119311306506264),(1879,16174981321),(1880,15570837688),(1881,16175128802),(1882,12953518249),(1883,15571026089),(1884,8523413693230765908119),(1885,12987016787981436035104),(1886,2097321),(1887,9224453027219920642201),(1888,29319919473864323226796049),(1889,1044931881915850887),(1890,102815881281686),(1891,64381941429492603098791988),(1893,64381351133681695375556741),(1894,119302783664152),(1895,140753663352985),(1896,237502900961340),(1897,1080983215097413656),(1898,16980517033),(1899,15503917225),(1900,15973802153),(1901,9298059812248247607377),(1902,959354691829022868),(1903,111225344864159682557190192),(1904,3579078225700204052500),(1905,1008926177124515936),(1906,89464680084053315413131272),(1907,14497276051),(1908,66801121450496542247518344),(1909,65289853518034010883276933),(1910,9297875169613139968124),(1911,7822122094977765023765),(1912,954848886466486293),(1913,99517547618454),(1914,1062977068563013765),(1915,119687567288493311217205314),(1916,104465148747926),(1917,12147957893),(1918,16779165868),(1919,262470492295739760873408970758),(1920,574473699433001609407595872390),(1921,1071983720075411495),(1922,2150158273491163044391430960373764),(1923,9298055312498387615868),(1924,7969822190145161552008),(1925,1843415),(1927,75566719199002082642485398),(1928,900804042945888286),(1930,954875284611965077),(1932,1013429226996031622),(1933,77378373749830215053598877),(1934,15089914069593136472110),(1935,4612122914324849532953),(1936,20771337592410081520240230993746149422),(1937,11806353092076257017881),(1938,55616823417928518548480145),(1939,1035941177416278183),(1940,1085491220019667089),(1941,124807321796758),(1942,1044962122311188615),(1943,990912329042010308),(1944,1135008823070654488),(1945,99516943638678),(1946,11363487112520941248532),(1947,14610330271413866733609),(1948,9445768899768605802656),(1949,1387177408666705956),(1950,14610298723676822274079),(1951,1035923583082487951),(1952,68009751991577410062631048),(1953,140752992248009),(1954,9297848146915528573052),(1955,10330505479785952739345),(1956,132506990731460),(1957,8264843959344669401113),(1958,111225344855152482161532969),(1959,5756068766866458976280),(1960,138001461330070),(1961,981897982156111924),(1962,855785095612850311),(1963,815237304728928284),(1964,1135026966690889852),(1965,1035947774888738918),(1966,106115691421877),(1967,702645111263600673),(1968,8597191663976556691608),(1969,53199193144132843315757192),(1970,1040449175089914007),(1971,140749837688985),(1972,17181843628),(1973,70125372288515545213755527),(1974,59243416400319521383055493),(1975,14020088505352482988085),(1976,127006747730084),(1977,14905446628856040955950),(1978,6198808639032118452264),(1979,8264952076524132671509),(1980,1892559),(1981,8855247886883912065045),(1982,810733705034899477),(1983,1153060607593136285),(1984,17614096554156082120668584884350394414),(1985,12617949353),(1986,127006747828393),(1987,77378373727307819205763225),(1988,8264848494286016135264),(1989,17181450409),(1990,17614096554156082120668585983861948447),(1991,6198808653876867432469),(1993,896317492863058052),(1995,70124708129151753072550024),(1996,6678405983748827086872),(1997,15089945617330784911409),(1998,1135015969090928742),(1999,8486403073003550941265),(2000,111225344837137533896097839),(2001,9445867974011799961687),(2002,111225344864159682556985361),(2003,75564874335436931207626906),(2004,1008893737839919200),(2005,15089819494548301324294),(2006,1044962119492403369),(2007,6641530511650326749316),(2008,126455917502516),(2009,10330469431197724475400),(2010,1013411083308302388),(2011,89464347903048400192700433),(2012,126454038454296),(2013,1153027619558948904),(2014,8117288054694178029629),(2015,17181941980),(2016,17181941997),(2017,29319661187924841405341721),(2018,119861063303365),(2019,9482387620504831451221),(2020,34155733455298681370812433),(2021,1153045213624926361),(2022,761166618121920597),(2024,896320791800758407),(2025,16980050089),(2026,99136086532888357612363801),(2027,77379517574080070172475544),(2028,16980123839),(2029,1153060608263634974),(2030,1040432680536367254),(2031,15502729255),(2033,17181712585),(2034,126455112196136),(2035,1076464776895651990),(2036,8707908162161353302184),(2037,140753663336649),(2041,1080990367829262441),(2042,72846340749786860317974664),(2043,123314344747334449559576642),(2044,8486204919017993150497),(2045,12987016787980898795549),(2046,7674566190327676338225),(2047,55616491349509745386070151),(2048,123615875086324775648419849),(2049,10330415394599735599109),(2050,8276094662233603991441753449431069),(2051,544758907138968232785326702724),(2052,15089733919008555704326),(2053,9334863232799689334808),(2054,381130708009815834488214733965315358793736),(2055,8560262142083443753095),(2057,343040685466027991641699281211697637982344),(2058,9445746396615687774353)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613620 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x213c30d8cb11fed 0x4c43c687910e62 0x334c659810119ae 0x1cc62e181fb1a12) (w 0x28e42a885cd0819 0x170c51c855501d2 0x404239894b13ba 0x21643e5859303f6)) (q (w 0x2a2e3568a8a9a13 0x17e2684cd09109d 0x38e2710c4ad096e 0x115c0054e398d02) (w 0x197419145138a26 0x3b2626a8f528647 0x3d4a786c0d517c1 0x28a789c5270a36))) (q (q (w 0x2da051c4b10bce 0x3f44a440b785aa 0x2c86590875685ab 0x3c5e0fe8065176d) (w 0x30627c8ce0912ad 0xcfc4a6857f0896 0xf5c49388b71e16 0x3e447ec83651282)) (q (w 0x1a0c3408955128e 0x2dbc29f85890cf6 0x15fe4ab875f193a 0x23d4698860516bd) (w 0x2a4c1fd89410d62 0x327c3b281ef07ae 0x17842f7894d11ae 0x3efc45b875f0b6e)))) (q (q (q (w 0x1d7c2bf894b0cd2 0x19ec712457f92ae 0x10ac0338c988ecb 0x19ec640864115a6) (w 0x19941748d8a96bf 0x251c5af89550a16 0x250475e89271292 0x2d7c35b8dfa96bf)) (q (w 0xfec4a088f503d6 0x1c7c3af8e091fb2 0x15fc50885b713ee 0x1b346fd4b5f92ae) (w 0x28c41dd85dd1ea6 0x28446988b5f11ae 0x28464ab875f0e42 0x253c429865f1ae1))) (q (q (w 0x17747a98f790c36 0x142c3af8f7f0b6e 0x16ac6e98d4a9463 0x28c474885f5096e) (w 0x31641c488f503d6 0x1adc1698941052a 0x1ac47048dfb1fb2 0x1a643518a130d5e)) (q (w 0x18344a3875f0e42 0x255c2bf89f70e3e 0x1abe16982948713 0xaac7048dfb0702) (w 0x255c1c48d311422 0xe24785894c8713 0xe264ab857f13ee 0x15fe20784f30c5d))))) (q (q (q (q (w 0x3392508c70b1295 0x14a43544a1382aa 0x14345fe8f468d53 0x4ac2258b6c9463) (w 0x14fc2c4858b0af6 0x48e003812296bf 0x20942a7803b0505 0x19c0fd848302d2)) (q (w 0x142c3328943116e 0x1fac3e5892705d2 0xee4358af910e6 0x146628c85251ea5) (w 0x18bc6ea84f11d91 0x1c9c6aa871b081e 0x1dfc3ad875513e6 0x143c0f08d1c881f))) (q (q (w 0x38b46b48d548a4b 0x2ff62c78b6f8dfe 0x2ff4712857f0eb1 0x1dfc7f1838f1ade) (w 0x19ec1c7457f8b1e 0x1dfc2078e110afe 0xacc357440f8b1e 0x15fe1c086fb0df2)) (q (w 0x163c2cb82d51295 0xc0c59d42d592a2 0x18f426e87bc8d5f 0x251a37cc23f0c76) (w 0x170c65b46fb9b8a 0x1c2c5ad894e8f7b 0x2cac3084b3b8ed6 0x2cec4a546118b86)))) (q (q (q (w 0x2cee6258d949657 0x251a595c35f1655 0x380a60cc6651fc6 0x35ac5954c4b8b26) (w 0x32763b583ff1d06 0x1c6452f866b1b71 0x1adc3ab87010e52 0x85c44d85110f06)) (q (w 0x1dac5b4841703b2 0x170c16b8d5912aa 0x253471189490712 0x3232394cb2b081e) (w 0x1dac39482c90586 0x2522394c3e906be 0x21645af8a5f99b6 0x19940338cd70f96))) (q (q (w 0x290c6584b5f8712 0x334c5cc8bc51116 0x1e0a5ccc1e50b86 0x1a6c3e58b990d72) (w 0x243c5ac8859129e 0xbac28885c319b6 0x226c4a4839316d2 0xfa43a08e23082a)) (q (w 0x25444a181e506be 0x25346ac89550ed6 0x22dc1c48b2b081e 0x2e023a0c729193a) (w 0x1dac3a088f506be 0x1ca63b58fbb0e52 0x3df40f787fb16c9 0x366c4aa8d6b116e)))))) (q (q (q (q (q (w 0x103c4a685cb0ed6 0x25241c4872911ae 0x1bec75a89271c46 0x2d7a207cb2b06be) (w 0x10ac6f146fb8a16 0x6540e9472981c6 0x1d060ca8f5283a7 0x2aba3c1c77f1fc5)) (q (w 0x35d2179cbdf05e6 0x1d623fdc67d0a42 0xe4c5b3490f8dfe 0x2d7e6698bc49657) (w 0xbd617a83b514b5 0xed659a8e4108d9 0x2e3205bc4fb016d 0x17e202fc05f00b2))) (q (q (w 0x4ec0e7819b0322 0x34947bc85328277 0x13f40f58b07128a 0x103c4a084d50b6e) (w 0x21e20c8c94d128e 0x1dc061806b0276 0x15a2060c4d50182 0x25143388d950e06)) (q (w 0x1cb45db8b070856 0x7f44a689470712 0x14d425b84f30be6 0x16dc27e889b0a76) (w 0x2534207894109aa 0x23d2061c3890e5a 0x14c06180c10322 0x15ea060c3890e5a)))) (q (q (q (w 0x308447a40c393e6 0x25343fa88b707f6 0x4ee2aa88410f96 0x4ea0c8c6211fc5) (w 0x175c3ac89491efa 0x25042db85ad0ba6 0x253431087f5081e 0x4cc1fd88f48277)) (q (w 0x226c4a383d717f2 0x3c4c28a8e3712aa 0x135409d8f530a32 0x22dc310840f1282) (w 0x30a09dc94d0fea 0x2df2061c4f309e2 0x251a0cdc473050e 0x390459a819b0322))) (q (q (w 0x4ec4a580c31ea6 0x13544a686210c3a 0x38443b287168277 0x1b9c73585328323) (w 0x16b40c8419b8eaa 0x2d7430d41cf896e 0x166c2ed8f5f12ea 0x3a7449345358b6e)) (q (w 0x18342b685a31a12 0x15a645b83891292 0x18762258c931bcd 0x33e2310cdb3124d) (w 0x187431086e78cc6 0x251c2998d25129e 0x22dc2b4894b0b26 0x135430684b70336))))) (q (q (q (q (w 0xf5c29a885115f2 0x16dc30d85ad0eb2 0xe2409d81cf09fa 0x73e395840f1282) (w 0x73c0fd8365116d 0x1c6409d840f1282 0x4ec30684d50336 0x395a0cdc5ad096e)) (q (w 0x22da0e7c595028a 0x18340cd85f30cd2 0xe2439684d50276 0x15a62c48d148a6b) (w 0x19c4ee82830905 0xa0c34189268507 0x15344a18517128e 0x21643e585f90346))) (q (q (w 0x252c30d885115f2 0x16dc7a984f10ad2 0x250429a81fb09fa 0x17cc38b865d081e) (w 0x135409d860d0336 0x249a2d6c3890e5a 0x251c29d82830d12 0x17e40d1854d1286)) (q (w 0x214457c88590f96 0x13c42b4894b0c36 0x18340cd85f31ea6 0x13f42db872d09aa) (w 0xe2409d853503f6 0x1a0432e840f1282 0x253a2d6c7170b5a 0x249c14186631b7a)))) (q (q (q (w 0x2be42d68a191d7a 0x186c42c88510f96 0x14d40fd85691296 0x13cc278854d0346) (w 0x66c7a985f30bf2 0x13542db84fd1286 0xe2409d860d0e5a 0x3d220cdc40f1282)) (q (w 0x249c33289550d4e 0x32943db82b68a6b 0xa0c25c878501da 0x250c3218fdd0a6a) (w 0x3a9447a816913ba 0x1b9a076c92700ce 0x34c076894f128a 0x19c66b81690256))) (q (q (w 0x1fac3e58813124e 0x186c4288af910b2 0x1962069c94703f6 0x34c7d882570ece) (w 0x13542d1854d0ac2 0x16dc0ad856d0c1a 0x25041c4813b09fa 0x66c3878713081e)) (q (w 0x9f41518fac81a7 0x249c7d882571cc2 0x11cc24b8a191a12 0x66c389870f01a6) (w 0x7ec27e85b70c36 0x103c4a083890276 0x3b6692813a81a7 0x16ac32b8339173d))))))) (q (q (q (q (q (q (w 0x3de472f8f53090a 0x135460d8dbd0c66 0x66c1c4872d0276 0x1a04385894f01da) (w 0x80455340ed81a6 0x14cc29d84f51c42 0x4ac47a876709aa 0x1cb40338cd71d4a)) (q (w 0x21643e5819b0c1a 0x7ec27e85b70c36 0x103c4a083890276 0x390c7d84283928e) (w 0x3b4141892706c6 0x298429d40d381a6 0x44c2cd8ad30182 0x2b54377865d1c42))) (q (q (w 0x4ec30684b70be6 0x22dc1c4872d09aa 0x22dc5df819b01a6 0x2efc29940c181a6) (w 0x1d9c09d860d09aa 0x66c06988b70182 0x10ec3818e5e8183 0x17ca069c5991586)) (q (w 0x34dc25b80ed8ad2 0x3b2141c4d50a66 0x3b626a84b709e2 0x252c0cd87670505) (w 0x18341c4872d0182 0x73c47a42838276 0x73e0fd81eb116e 0xa0c2c981551cad)))) (q (q (q (w 0x3044a580ed1ea6 0xe24396813b0c1a 0x2f9c20242b789aa 0x378c46b897501c6) (w 0x297c1c485b70bb6 0x204c3e88a430c2e 0xe242db888d1116 0xce62078941039e)) (q (w 0x10241748363124d 0x249a24bc40f1282 0x3cf45698eb719a6 0x25444a187cb092e) (w 0x336a24bc40f1282 0x125e1c4849710b2 0x125c4088a4319b5 0xe2420789411236))) (q (q (w 0x25542c98dc5092f 0x35cc39b44f58ece 0x25d43958faf005e 0x25242ed874f1bc6) (w 0xadc47a833909ea 0x15ec72b848d090a 0x16ac0e782830b26 0x3044a580ed1ea6)) (q (w 0x1cb409d860d0336 0x135420783891282 0xbd2060c4fd0b6e 0x7c5a8413b8ef2) (w 0x160a00fc5510aaa 0x339a0cdc707068a 0x742ab41cf8d86 0x303200ec233085e))))) (q (q (q (q (w 0x1e46644233885a 0x18bc060862a8507 0xc640a8834c856f 0x7e2ff801e85eb) (w 0x3b1a19cc60114d1 0x3542124345823a 0x10be2b48e170b16 0x1d02091c00d0245)) (q (w 0x7460ea81d10162 0x29a2242c7271c49 0xf6c79044ed89da 0x7ec1cc8f230816) (w 0x14d63b089fc89eb 0x16246eb842f1a51 0x16ae2db853b8a7e 0x34022d6c4ff1abd))) (q (q (w 0x11e230ecd690e22 0x38c6f1842b0646 0x249c3e58af902c6 0x142c37d885910a2) (w 0x22dc6ad895516ca 0x4ac2c485ab044a 0x58c39484788647 0x216442887cb15f2)) (q (w 0x1d9c4aa8b650a16 0xc8c32e861d0e36 0x4ac785894d03f6 0x385c2c589410896) (w 0x22dc20785890ad2 0xc8e4a385ab044a 0x14da30ecead0ac9 0x1d44313862b0432)))) (q (q (q (w 0xb426f84488a6f 0x24fc1bc88ce8c43 0x9402188488cb3 0x148c47546c381aa) (w 0x9bc35b8f028dcf 0x238a377c2e91c8e 0x3fd237dc8c301de 0x1392387c08306f2)) (q (w 0x11ba04ec443013a 0x2e32237c12d0262 0x1e2a38dc12d0262 0x1032394c3db07b2) (w 0x13262ab85550992 0x16c23a0c4611e59 0xb4c1a8474f9526 0x1d3a3b2c25d0f66))) (q (q (w 0xc4431983510702 0x151c2a186ff051a 0xcf4197474f81ba 0x421c0c3110702) (w 0x137422486b50ce6 0xee4194863d0c76 0x2431985b113b2 0x151c2a186ff051a)) (q (w 0x1d3a194c54901ba 0xca606c83290702 0xc441948b710e11 0xa4614682910c66) (w 0x1c246f587270021 0xccc08680d911a6 0x18f431d84dd0566 0x18cc12e82950486)))))) (q (q (q (q (q (w 0x1c22194c2910622 0x3641c0c3510ea6 0xca432a831101aa 0xacc19940d98c66) (w 0xa52194c2430c76 0xa4406c8329012e 0x326206cc3110c66 0x267c47189ad14f6)) (q (w 0x31aa148c9331186 0x12dc19982950a96 0x18ec23588d30d4e 0x19ce0038247149a) (w 0xccc35a83b90529 0x18ec46984450652 0x91c52686730c7a 0x194c3d9825f084a))) (q (q (w 0x36418886330caa 0x37c58c8fa68ce7 0x370439086c91526 0x19cc1888633163e) (w 0x33f43a0844881bf 0x1ad458a863b048e 0x2dc4384854b0962 0x37c06c83110c66)) (q (w 0x108a06fc6730d7a 0x18f401888d30e82 0xc4431982430652 0x37e06f874f81b2) (w 0x13c2128a4d08d5 0x97436587650cae 0x364188863301be 0x308c21140df8ce6)))) (q (q (q (w 0x109412386738c7a 0x18cc32a865304be 0x217232ac0df01b2 0x19cc12386cb810e) (w 0xca42af863c8ecb 0x1d4c54987090486 0x97c32b804f06a2 0x36418886330eca)) (q (w 0x195435e865501be 0x91c212813681bf 0x18cc06c86730eca 0xca62348f2c826f) (w 0x2c1dc86bf0d69 0x33f422283330c76 0xee631984230062 0x91c6da86bd10b9))) (q (q (w 0xa5457683b90c7a 0x195c329825d0e9e 0xca409b80d90622 0x1ad21dcc63301be) (w 0x1c2412e819f0e7e 0x2c5768545052a 0x18ec46984450666 0x1d3c21282470c7a)) (q (w 0xca409b80d90622 0xee4231845d0c66 0x149c7a040d981be 0x4de174829281bf) (w 0x39620cfcc251951 0x3b944da4195832a 0x90c65a42479266 0x2452121c3e300e6))))) (q (q (q (q (w 0x1b2a199c31117d6 0x230a1dcc1090236 0x24ca231c8c10656 0x3622afc9310656) (w 0x36bc36540d98cd6 0x19567e286388ca7 0x3b1414a46738d66 0x19bc7b880970472)) (q (w 0x29ec09985248d7f 0x26a446088ff1146 0x226a292c931131e 0x25544a388b71c0e) (w 0x14947be8a871282 0x255460c89268a4b 0x274c2b988ec8e13 0xcdc3ac473f9352))) (q (q (w 0x152c5ad83810e02 0x165c3b4866b1ac6 0x13c234825f0c66 0x367a19bc6cb0ca6) (w 0x3f143a7cc5f1bee 0x36419b85a30766 0x194c027846108d2 0x27c45ce43378d96)) (q (w 0x13c12f83650cd6 0x1b2c32983370ea7 0x1d963a986ca8ca7 0x26a23a7c0d90e9d) (w 0x23044a489a117d2 0x1e16498898f12be 0x25544a38665124d 0x1e147be8a870a4a)))) (q (q (q (w 0x10ac0d089eb0522 0x170c2858f168523 0x249c4a6889b0cca 0x255c4a08955128e) (w 0x170c1d08da08a4b 0x22fc45c88cf1122 0x2a1c07b8f77116a 0x26b2292c7850a4a)) (q (w 0x230c4db89611e3e 0x764292899f1296 0x2834064829103aa 0x3fa43a88b4f0452) (w 0xe3c3af874d0c76 0x18cc708866b1ac6 0x10ac06c81270a96 0x1d3c26f84dd09a6))) (q (q (w 0x11a42258653001e 0x12c027804708c2 0xd3a093c7650d96 0x97c148c3e906be) (w 0x49e09386cb009e 0x33fc2b185ed0245 0x1acc6cf44618e0e 0x3f1423083511526)) (q (w 0x3c12f80d9024e 0x1d94365804f0ca6 0x11867e286be824f 0x1afc1c084dd04a5) (w 0x152c76c866f0c66 0x11a4027812708c2 0x49e365800f04be 0x159c2b185db0245)))))))) (q (q (q (q (q (q (q (w 0x387462f42538a82 0x19ac3198fc50caa 0x138c26f8d9e88c3 0x7c617381f088d3) (w 0x1ce415c84c514d1 0xa6c678840b080a 0x3d2468985d489bf 0x19ac26644e38d46)) (q (w 0x5060a08ffe899b 0x33ea292c2191621 0x130c30a86190b76 0x31f416f8fa08987) (w 0x194e5a585568bab 0xd1232ac14b0fa9 0x166471c4345823e 0x1ce63b58e448d7f))) (q (q (w 0x90a387c6890e1d 0x1d7c31a424387ca 0x1a8634686a08c6b 0x28a3a7c599142d) (w 0x47476540a38012 0x1e163318bc28ecb 0x2e5a2bfca0b0afd 0x113461b478b8402)) (q (w 0x1ece0f28d22889b 0x36823dbc1f91461 0x1b5424047d583fa 0x107e20f900c8903) (w 0x3eb226fcced09bd 0x255a36ac6ab0472 0x2ca242ec8cf01ee 0x6ea475c3a10a9e)))) (q (q (q (w 0x27ae4bd83850556 0xad613582b50709 0x1b2a053c0a70709 0x37ba4f8c319154a) (w 0x1d624fec76d0e4e 0x1c0934a0d867a 0x18cc74b8459001a 0x1b2a22cc4b1095a)) (q (w 0x8f42b84a178016 0xf522b8c6331f0a 0x1df472643d58516 0x169c39a4a318d12) (w 0x26f628289bc8b4f 0x29362f483cd0375 0x18f252dc35316fd 0x1ee252fc66d087e))) (q (q (w 0x8444b188c51eee 0x24d480981d9042e 0x19b452047b99342 0x284373466d8c66) (w 0x178c2cb88808dcf 0x290634180ea9103 0x3862530c10b1c5d 0x11b46aa4aed8cf6)) (q (w 0x11b2588c6ff1c5a 0x189c716857b0a3e 0xa5258fc6ff095a 0x19fe38283170cfe) (w 0x168c51586811729 0x15b462e8f3902e2 0xdac6bc860d07fe 0x7ec41a898c9697))))) (q (q (q (q (w 0x1dc559817c96bb 0x30ac42b864b13de 0x124380831904c2 0x1e2451a8a3718e2) (w 0x192e0a183fb03aa 0x81c4778fc91159 0x192c4e081d903fe 0x192e1b2876917b6)) (q (w 0x192e32583651ecd 0x18ba4f7c6871c31 0x86c7ac8ab38186 0x163c25485d70bce) (w 0x2c440c844a98ed2 0x2dfe3b4858f1c22 0x67429b848d0c11 0x1d640e5838b01b6))) (q (q (w 0x390439385b50eaa 0x3d6472b8b350a8a 0x1da42c786270186 0x355437f8190833b) (w 0x2dfa0c8c7690b1e 0xd946bd41cb895a 0x380c712438b919e 0x1da42c781cb08ba)) (q (w 0x3f8a0e5c4ad0322 0x1924236448d8ed2 0x72c716824f091a 0x6462c784ad0322) (w 0x28145b0833f121d 0x26743c78f468397 0x56c42e8d7b0396 0x1da42c78c870716)))) (q (q (q (w 0x30c3178219115a 0x12a44d58f5912da 0x1da42c785e30bae 0x395c2fd41cb8b6e) (w 0x35521c5c58f0b16 0x1bfc3938bfd0a26 0x35ec19f87590eb6 0x72c1c58769049e)) (q (w 0x72c0ce862a8397 0x18ba0cec7690b1e 0x6720e5c62b09aa 0x38444e441918322) (w 0x26dc7d1893e833b 0x163c67a424f8ed2 0x24fc1b1893f049e 0xe2e2708d9e849f))) (q (q (w 0x7dc31685271159 0x98461e446d83b2 0x5b60a3816d18b6 0x2dea0cec70b0339) (w 0x26dc254c38901b2 0x2dec4db44d58b1e 0x179c23645378b1e 0x243467987271eb2)) (q (w 0x1da43fa88cf03c6 0x8a451c8c0488db 0x16d60b48a510f86 0x16d40f6846d11dd) (w 0x274c4b6866505d2 0x373c7598f7906be 0x1fd4467824f00ce 0x3dc29b86330cd6)))))) (q (q (q (q (q (w 0x26ac3fa88cf09aa 0x1e62127c99d0b2e 0x1da40ce446d8496 0x6444db419d849e) (w 0x19ac5bd4191833a 0x93e3b48cf2833b 0x2426ac4b10a95 0x1a043818e5d1cbe)) (q (w 0x64624681908a6f 0x1826188835512b5 0x2462317c3190c99 0x3952247c257091e) (w 0xd8c6cd46498cba 0x45408288568c9b 0x23bc51d890c8f1f 0x404097840c921f))) (q (q (w 0x1fcc2ab876313ba 0x1036405880d1472 0x13246508a3915f5 0x2774080812f12d2) (w 0x2c5248ccee10ec6 0x155c2158d9f0d66 0xa5448c87c31472 0x103465483930b62)) (q (w 0x15342b68cb70b82 0x1b72206c1fb0c66 0x155475d87bf0c1e 0x28e443688591e6a) (w 0x1f0c3e387cb1502 0x213c75d491985d2 0x25a426484ab1472 0x1d8c4ee8101025e)))) (q (q (q (w 0x3b8420686031232 0x255c42e88cf03f6 0x25b406c83fb177e 0x24fc4c589cf19c2) (w 0x1af44e986c90d6e 0x26740c889c11b7a 0x1acc21b8d9e8203 0x3de45b887271eb2)) (q (w 0x1b244ce81010993 0x4060c889c11b7a 0x24664b68a291721 0x1d8c20687c91905) (w 0xba406c895710ba 0x233c09981e51232 0x1af44e9898b139e 0x36f4364899d0992))) (q (q (w 0x2efc0c889c10c0a 0x19944ce8101121a 0x27046de86bd13a6 0x2dec32e893f0322) (w 0x25a468d8840881b 0x1cee33a873a8993 0x19da080c1011219 0x5c40b64677886e)) (q (w 0x2e54643831118ba 0x28945a9491986be 0x23bc48688ad0b8a 0x7641098209043a) (w 0xc32104c1911382 0x105c1528b211d36 0x1c624adc3e90832 0xbf418b835d02da))))) (q (q (q (q (w 0x255c104841912b6 0xfa44e9835f1232 0x8247eb815c8413 0x6442a6856d1452) (w 0xd7c5d7896d06be 0x33141c4420992da 0x323a17ec6d117b6 0xd761f6870b0896)) (q (w 0x255e3b386bd1675 0x1d62512c3fb0eb5 0x3dac1304a3b8e4e 0x18e47958afb9b02) (w 0x3d6429086a5086e 0x255c51286c51476 0x1a1c3b383fb1be6 0x4ac099890d12af))) (q (q (w 0x233c42e81fb06ba 0xbf418d81911382 0x13921aecbbf0412 0xa9c3c384390b6e) (w 0x2a2c356812b13a2 0x3d640fd89570a42 0x28ec467885d1be6 0x2f6c32583fb1ed2)) (q (w 0x1a1c1ae8605121a 0xc6c36881911382 0x1e42153c20905fa 0x168c6ad42fd845a) (w 0x6442a6856d0706 0x2432153c67b054e 0x6444e086050c96 0x10e606c838886bb)))) (q (q (q (w 0x27224abc5a11439 0x112c228824b1616 0x274c1748bf10f32 0x8240fd819d054e) (w 0x274649f81911382 0x168c4e88af510b9 0x6442a6856d119e 0x139a4e8c473033a)) (q (w 0x36f435b87a10c96 0x82449f82e9081a 0x274c0c889c10a16 0x27244e8835d054e) (w 0x1c2c4e484390e16 0x10e675d8f0486bb 0x274c28187b30201 0x2dec1ae819d054e))) (q (q (w 0x12a407b81911382 0x17042658c9a8203 0x132e07b8ee116a2 0x1f2c42784390ec5) (w 0x132c2ab88411472 0x262c4e7805d0202 0xd744e982e9081a 0xa9c07b8ee1127e)) (q (w 0x6444e0820903f6 0x18cc2da41018952 0x27040fd80f70202 0x274c174840d0322) (w 0x824254819d054e 0x1cea080cb7b127e 0x2dec08088cf06ca 0xdb2080c35d133a))))))) (q (q (q (q (q (q (w 0x27220cec101139e 0x1924080420996b6 0x188411c8384854f 0x18cc15a8d9f0c76) (w 0x234c1148a8686bb 0xeca1b6c54d01c6 0x2cda206c10102e2 0x15341b6835d0b6e)) (q (w 0x2e221aec6330636 0x10341ae842b08b2 0x197c4e486331836 0x98c32c856d133a) (w 0x270453688ef0cba 0x40415381910da2 0x2b7a153c8cf033a 0x2994153435d9e12))) (q (q (w 0x243a153c101119e 0x6444e08211040e 0x3c240188f0686db 0x128c1b68b2302ea) (w 0x267404185a10942 0x13f4288850b115a 0x27040ce865d054e 0x98c32c88cf0322)) (q (w 0x822153cbdb0202 0x98c32c82a70e16 0xc0c45642098202 0x9f40f581e912da) (w 0xd74776804d121a 0x1fe04481d900fe 0xbc4b686af1159 0x23bc09481f503e6)))) (q (q (q (w 0x2c8c0ba8f0900fe 0x764044868b0b42 0x226341810080ff 0x22413f8a291869) (w 0x243445680830606 0x7d40ef81f312da 0x233c13186590412 0x4a60c889c10202)) (q (w 0x273c0bac6491f8d 0xb2c7c342a78202 0x404181827d054e 0xa9e78d837284fb) (w 0x5d608089cf02ea 0x7a4456808304f9 0x4040ec8175121a 0x6b20bac1911382))) (q (q (w 0x18cc37c885715a2 0x24344e48f251ef2 0x7f40f5865f115a 0x274c0ba896d1f9a) (w 0x196403f899d139e 0x270408088cf04c6 0x40203fc54d0322 0x22b43878b7b04ae)) (q (w 0x270408088cf03fa 0x4a4477807f0322 0x22b20bac31b0412 0x243416581e90e1e) (w 0x1df418282a71f0e 0x270403f817512da 0x1964467831b0322 0x8240ec810104c6))))) (q (q (q (q (w 0x67203fc12911de 0x3ada03fc07f0cba 0x15342b684730b46 0x2240ad81010322) (w 0x1aec36e412980fe 0x29a43df866705be 0x1f6414c881501f6 0x2a0443688111dee)) (q (w 0x1f242e0860f124a 0x1d8c3c387c30f8e 0x404131898b139e 0x3dc0fd8ee10252) (w 0x6444e0860300fe 0xc6437c885681f7 0x4ac1a581298f12 0x24341fd8f5501f6))) (q (q (w 0x25b41b180890c0a 0x64408089c113a6 0x28dc7aa812881f7 0x4ac099890d07f6) (w 0x1c2c2258f9c8253 0xd8c07d812907da 0x6444e0896d03f6 0x1fc07b80890202)) (q (w 0x273c73981010c92 0x1934080407f8202 0x1be42b8407f80fe 0x267432f89c90c66) (w 0x390a044c9d30cba 0xdbc04481251796 0x1fc1c489cf01fa 0x35245bd854d0202)))) (q (q (q (w 0x1fc080838906de 0x22609e8f4480ff 0x1ae03b806b10ad 0x215a07dcef72009) (w 0xcca080c149027e 0x49608c815b1e62 0x2260928efb0111 0x26ac03f8a41136d)) (q (w 0x9c42b41258112 0x5d609f8d888253 0x6040c28d850f1d 0x1fc4db859506e2) (w 0x26dc0a580891356 0x60604489ab00fe 0x393c2a381291241 0x6040b781770afa))) (q (q (w 0x1fc4db83710b2a 0x1a82094c0891356 0xe8c2a98397085a 0x213c4098a391a1e) (w 0x362c30d86bb10b2 0x274c174850b17aa 0x25b460d867b1392 0x26dc2ca81d9043a)) (q (w 0x17144ce865d00fe 0x2c1a0b7c1911382 0x22b476d80651a0a 0x44447785c502de) (w 0x49449f818301c6 0x16541b8818103b2 0x3ac32e81911382 0x26ac03f89b719de)))))) (q (q (q (q (q (w 0x4a40a5899d0112 0x2244d5807f136e 0x1fc4db83711b8a 0x5b2044c0891356) (w 0x5c420c895b012a 0x3e2c0ae87190e72 0x277204ac76b07d2 0x3eac4b48057007e)) (q (w 0x1324501403f81ea 0xaf4160803f0aaa 0x1fb45348d0b1e46 0x17fc30181fb0956) (w 0x222c3d68cda807f 0x7ec51c8a9b109e 0x336c2e6884e81d7 0x7ec07585510982))) (q (q (w 0x25244a589f700fe 0x19c00e826881d7 0x342c79182bd0862 0x28fc40d87d71546) (w 0x1fac14d89dd1f56 0x250c4a888130f96 0x3d42a880eb03f6 0x252403f8cf10aaa)) (q (w 0x7a00ec94b13ee 0x253c692895516ba 0x17fc255870b12d2 0x7442c8d390c06) (w 0x3ac0fd894312a2 0x27dc03f855501ea 0x34e200ec9491296 0x1f2c52189dd0d82)))) (q (q (q (w 0x3d400e888d1116 0x250c4a8855501d2 0x252c4fb807f03f6 0x58a00ec0eb1292) (w 0x17fc2b784ab1f56 0x34e4678803f0c06 0x213c445829b13ba 0x28e454d88130f96)) (q (w 0x1fc075801d1082 0x250c4a8894913ee 0x5a200ec94b03f6 0x2b3a00fc1632002) (w 0x180c2ff84ab1942 0x7a430d403f9276 0x4cc0cf40eb8a22 0x15342e1801c824b))) (q (q (w 0x4a60fd8cda803b 0x3cf20b6ccd310c1 0x76415b416f99a6 0x286400e894c82e3) (w 0x25044a385930b3a 0x16ac4a44177881e 0x2dac3ab41818b86 0x1af44fe86fd0a32)) (q (w 0x6d20cec77b1d66 0x27e4053828d0562 0x1da415b40a78ad6 0x107c00041b58b2e) (w 0x59c0b480210a0e 0x19c53189dd19f2 0x2be458d87f30f0a 0x20344a78945128e))))) (q (q (q (q (w 0xba42048e111fc6 0x1da471e8709124e 0x15342cb81b503b2 0x1b4420789411286) (w 0x1da47088fb08003 0x2c4c5738c5e8043 0x9bc531824b0452 0x6d60338af91636)) (q (w 0x21e438a86c71de9 0x54c0a68db918b2 0x7447bc80b10d9a 0x1b6c2f386991ea6) (w 0x1d6c78986b70c5a 0x93c1fd87010e4e 0x78c4ba889b11ea 0x102420181d903ee))) (q (q (w 0x1fd445b880d10d6 0x250417482630712 0x3ec20e8c769081e 0x199401081d1036a) (w 0xba43fa88b7128e 0x820e8c40f1282 0x3d92010c1d10b3a 0x7461d983631402)) (q (w 0x7444a7865f1f69 0x84493836301fa 0x22dc4a880011292 0x251a000c56d0fea) (w 0x3aa42ce82d50cbe 0x862b681d1129e 0x3fa415682190081 0x1a6444d84fd0c76)))) (q (q (q (w 0xba436d8e3f0dbe 0x1332020c9270cca 0x12e446b80410d6e 0x19ac0da880d10d6) (w 0x103c4a082e90c66 0xe240bb86650b3a 0x8449387f5116e 0x25d414940419f62)) (q (w 0x25041c488d71efa 0x36e20bbc8b7081e 0x143c5b641d198c6 0x23d444d82098266) (w 0x1e12134c2050432 0x38c57c85670856 0x12e41498949101a 0x9a446b897502ee))) (q (q (w 0x19c3ac82b70dfe 0x5c47f18947128a 0xf5c4a786610ed2 0x103c4a082e90002) (w 0x249c3fa88b70712 0x10414380410042 0x2554338819c8003 0x252a000cfb10002)) (q (w 0x1a52000c0011e16 0xe22010c57b0e06 0x106000894d0302 0x125a0b8c72b1b89) (w 0x10fc43c417789fa 0x31e20c0c45f1dce 0x6060c08581087e 0x9c4a481770945))))))))) (q (q (q (q (q (q (q (q (w 0xa2c35a86411552 0xcfc47a875d0d9e 0x144c37e8e5702aa 0x22dc0fd80411cbe) (w 0x115c0008941129a 0x3714773845f10f2 0x8422e840f02e2 0xe24396818112aa)) (q (w 0x4a43f287da82ef 0x22cc32089490452 0x25041c480c109ae 0x44a68511081e) (w 0x122434c8d86833b 0x226c0ce84a3004e 0x253c33081771a8e 0x117c22e8ee710f2))) (q (q (w 0xe2439689550042 0x249c0208001129a 0x103c4a08171116e 0x1a0470181811d52) (w 0x2d746838b0682e3 0x2c1a0bbc50b03f6 0x109c22580771a76 0x25042be85811b12)) (q (w 0x5c44a38041081e 0x393c0298001129a 0x14c0bb88b70296 0x249c20789410082) (w 0x44a6850b1d52 0x60a0c0c171128e 0x15544f980e30e22 0x186c35b884f1472)))) (q (q (q (w 0x253428580411b16 0x6040b889470002 0x15f411289490cba 0x25044aa82e90296) (w 0x6767548927081e 0x6740ec83650309 0x19744aa81810296 0x22dc03381768303)) (q (w 0x103c4a089550302 0x251c75489270082 0x1974000894d02e2 0x2ee05d81778cf6) (w 0x18e44f584e10be5 0x60638185450c7a 0x2eb40cecd5b12a9 0x1604225883d1046))) (q (q (w 0x1cc447a817702aa 0x25044a883231292 0xe24000894d1286 0x249c0b889470176) (w 0x253a112c40f1d52 0xd44583805b0cc6 0x91444d83f10a1a 0x39740c0863d0402)) (q (w 0x15440718b850856 0x1c0c22582250aaa 0x5542be85810e0e 0xc8c4a4873111ea) (w 0x5dc05d81fb00ce 0x3aa44938171128e 0x1cb44a189510082 0x25041c48001129a))))) (q (q (q (q (w 0x2f5c4aa40bb881e 0x103c4a081fb1ab6 0x5c60338001129a 0x367c14086e512a9) (w 0x21643e587eb1b7a 0x251422884750c36 0x7ec4a1871702e2 0x103c4a0894b0856)) (q (w 0x11cc000894d0176 0x11cc335894482e3 0x2c1c2858b8282ef 0x7ec0b8865d02ee) (w 0x2ec20789411296 0x5c60338001129a 0x25543858671129d 0x253405d894b17e2))) (q (q (w 0x5de20789410002 0x11d433886ef12a9 0x19740bb844b128a 0x1f9c2b1870308e6) (w 0x38c0b487c710da 0x10ac0b885b70ad6 0x19c1c4801d1292 0x25340fd80bb1296)) (q (w 0x397420789410002 0x158c2b588d7023a 0x10ac0b885b70b96 0x250400e894904c6) (w 0x25341c480bb081e 0x3cbc7a941718002 0x226c06084f10a46 0x14c03084a3093e)))) (q (q (q (w 0x103c4a0801d1292 0x44a683890176 0x1d3c62441778d02 0x2bcc72e41819d4e) (w 0x204425c42258e06 0xd140b488d70f92 0x11c112856701c6 0x60406086bf0946)) (q (w 0x252413181fb05d2 0x2ec2078941003a 0x1a04000894d0712 0x1a040ce804782ee) (w 0x3062158171128e 0x3040b8cea9124d 0x209c3978dfc8183 0xba433284831e9a))) (q (q (w 0x172c75489270076 0x25040fd815b0712 0x253428580c1081e 0x3b5c493403b8002) (w 0x2be4616894f1faa 0x7ec01d8b6510a2 0x2ec4a5840f1282 0x44a6850b0182)) (q (w 0x10ec4a4403b92aa 0x25041c4801d008e 0x2ec000894d081e 0x5c401d894712aa) (w 0x306c7d8403b9a7a 0x2ec4a5803b15a6 0xe9c2e588388077 0x28b4706404783ea)))))) (q (q (q (q (q (w 0x367443c40bb8c0a 0x235c0d681430c5e 0x7ac0fa889b11ea 0x1d446c581d903fa) (w 0x18cc6de8ad10d6e 0x25043358b5b1ef2 0x166c4a485c3081e 0x255428583890076)) (q (w 0x3ec44a38001129a 0x366c4aa82e90cca 0x251c207894115a6 0xec2ca894b02b6) (w 0x5c675c83b28183 0x255432f894f0c66 0x295456d80fd0ece 0x252c4a480c1124e))) (q (q (w 0xec4a885950b36 0x6d443540c1928e 0x142c6de86b71c8e 0x249c0bbc66505d2) (w 0x3acc4aa8171033b 0x251c2078941129a 0x25320d6c001116e 0x103c4a08001033a)) (q (w 0x15dc74b419d916e 0x25540ce82258766 0x251c01d81ad1d66 0x2a620cec0c10c66) (w 0x11547d58c8b08ee 0x9a60ce8fb0835b 0x8fc0d581510025 0x1c1432087a70472)))) (q (q (q (w 0x35243418b89162e 0x1b3c60841ab86c6 0x9be5498f9704a2 0x9bc11c86b30c81) (w 0x11e421581ab095a 0x14c0318af91136 0x197c5b28b0710a2 0xd8c6a489550a16)) (q (w 0x251c1c4872d0d06 0x253406088b703f6 0x253c20789410002 0x9a44a58041033a) (w 0x31643538b248357 0x226c33d87671bca 0x13f4285850d12aa 0x1cc433188f5160e))) (q (q (w 0x25440d5892700ce 0x22dc0fd89471286 0x2504000894d0182 0x1040ce894f081e) (w 0x9a44a585891292 0x1a7a0d5c3890076 0x204c44585bf0536 0x210454d88650956)) (q (w 0x141423a8551035a 0x16fa0d6c44f03f6 0x8cc43284ab0d3e 0x279c2aa829b1f56) (w 0x216442788131472 0x11540fd81ad0252 0x1042c48949089e 0x2504000894d0076))))) (q (q (q (q (w 0x25444a18389081e 0x3a45c685d4835b 0x279c436855501ea 0x213c42988131472) (w 0x142c32f8b6510b2 0x25240d58455035a 0x9a44a585890082 0x22dc0fd819d129e)) (q (w 0x25344a189510182 0x103c4a083890002 0x2842020c9470076 0x30601d80410b26) (w 0x286400e8e9f124d 0x25042d088b708e6 0xec0208593081e 0x253c000894d0712))) (q (q (w 0x8dc6ae40e98182 0x3eb47aa814d10f2 0xd8c1fd82570766 0x253c00e89270d16) (w 0x23d42d088b70182 0x28642e180e90176 0x1042c9894b08e6 0x44a683890076)) (q (w 0x3a1205dc40f1282 0x3044a780bb0896 0x22dc00e89270d16 0x11cc2c985a11432) (w 0x44a6803b0082 0x61c4840f1282 0x7633782390d55 0x122404580291de9)))) (q (q (q (w 0x9dc25f82fb0552 0x13c7d68239003a 0x7612b8e970cde 0x376201dc57906a1) (w 0x2ee28580418b96 0x30614a8b71169d 0x3a62c186510eb9 0x5a40b381311f55)) (q (w 0x32cc2558bc500be 0x6ae27f8618833b 0x32c44de85ad0339 0xbcc4ad419d83ca) (w 0x8ce3b883c3035b 0x1a4a12bc4b70909 0x1364054426989f2 0x282c1688ba3019a))) (q (q (w 0x2aba054c073077a 0x2a41b4826f8ed6 0x45410e81050fc2 0x454433829f0222) (w 0x1ddc20b40a9820a 0xbfc20c427d8782 0x1052140c77d082e 0x1de41e0813b0796)) (q (w 0x19544ec413b86d2 0x1cc00042879df6 0xa4e1e0800080e7 0x315214dc43b1339) (w 0x26aa153c1e50c0a 0xd5c19942ad8b8a 0xaf600e8e7e856f 0x3a02160c0d90001))))))) (q (q (q (q (q (q (w 0x3732165c31106ae 0x1d6a168c3e90e02 0xfa432182d103a2 0x170c52742d18ed6) (w 0x1df4518891885ab 0x1df41bb8c8085ff 0xc162d083039336 0xc0c182837710a9)) (q (w 0xc166e289b48607 0xdfc38e86811335 0x1dac79c432386d6 0x1dac1b38ddb0cea) (w 0xd14489899a868b 0x26dc03f89aa868b 0xd161a2800086af 0x23b21aec7831335))) (q (q (w 0x1cfa1adc35b1d26 0x26a44da832b05e6 0x24f46b688ab06be 0x2a6c3e5888b06b6) (w 0x1fc2e185551082 0x26d44d480f70656 0x23346f085930b32 0xd744cd876b137e)) (q (w 0x1b2a1a2c3450606 0x26a21adc11d0216 0x89a1aec99b1b7e 0x35641a2422781ee) (w 0x19d43858b4a868b 0x26d43b58ddb1d3a 0x16742c98599137e 0xc0c6ac899b0646)))) (q (q (q (w 0xd9e3458e548647 0x4cc455820b1215 0xd9c49e87871ada 0x170c74a88410f96) (w 0x76407b832b13a6 0x23344cd834506ba 0xc8c00083031ab2 0x4cc54b420b86be)) (q (w 0x242c4e989a901de 0x83c61f8af711da 0x82c4df877f0436 0x3564466834503b2) (w 0xd7c19180010606 0x35644cd835f060a 0x39607286c08417 0x1b2a107ca391d29))) (q (q (w 0x3dc74a43038632 0xc0e181834a860b 0x2191c9d90001 0x544365434586a6) (w 0x4f4365435382ae 0x45c28eee86bb 0x114021834e86cf 0xdb6675800086d7)) (q (w 0x233a1b7cd1f0001 0x172c47043718112 0x9425a43738b86 0x18ec22086b486ff) (w 0x924335863318be 0x13840ec83848713 0x1a6413586b5144e 0x9ae00083a11cee))))) (q (q (q (q (w 0xe5e65480f11021 0x299a1d9cbb916c9 0xec420543c189c6 0xf0e07988ca8763) (w 0x142c33288871881 0x19ac3198d950d6e 0x1c3424983c08797 0xfb61ca89e28783)) (q (w 0x2b8456a859506ad 0x1ba433f848e8807 0x19ac68683631d7a 0x3f446d7440d8c66) (w 0x804480440f84be 0x64460441991c6 0x142c17483b0883f 0x10fc49889a9131e))) (q (q (w 0x15744cf4427888e 0x5dc499442d9dce 0xca44c889b50863 0x10e633586330e82) (w 0x2fec59784470715 0x821c5c66b0c66 0x263c010c45d087e 0x32a4407886d100a)) (q (w 0x24c44d4899f05d2 0x10b421c86cb0716 0x36543a68ea90d6e 0x1eec708866b0c66) (w 0x478f83a103f6 0xabc060442d81b2 0x10fc52f85371b3e 0x24c44d48177131e)))) (q (q (q (w 0x25c75486330716 0x478f866b0f76 0x115e216856d01b2 0x7c06880f30f21) (w 0x1d044ee803f0d96 0x20444c787f31486 0x26a46548177101a 0x18cc4b989a51262)) (q (w 0x3c7c1d081fb0cd6 0x237a22cc0d90002 0x278450488fd17ba 0x202440589e51502) (w 0xe840fd8ca902ee 0xc8407387a288eb 0x172c5ee88d48643 0x290c4f0898d11e6))) (q (q (w 0xc843fb87ff13ca 0xe8423a892f1256 0x75c0918e2a8643 0x19c23d890b17ba) (w 0x49c190893d1336 0x36bc025804f0896 0xa5c36580370e82 0x115c22c83890aba)) (q (w 0x47548ae1085a 0x36543a6875101b2 0x38447bc866b0c66 0x112c5f4404b8f76) (w 0x1d046d78439133a 0x364000866b0c66 0x48e49f87bb13a6 0x18cc2ae838b0d95)))))) (q (q (q (q (q (w 0x117421f869483af 0x75c1ab8ee70026 0x24fc0918177133a 0x1d34754804b13a6) (w 0x384433586331b2a 0x23ac5a3404b8f76 0x201455c8869085b 0x170c17483a1117e)) (q (w 0x91406044579182 0x10fc52f80210a6e 0x25c75480d90c66 0x10dc74640218cd6) (w 0x3b9c5cf85490a6e 0x115c01086cb0632 0x36400086b703ae 0x3de43198d950e9a))) (q (q (w 0x233c3dd88cd1c22 0x19ac570804b116a 0x2be423c44599d52 0x94c23ac86b0856) (w 0x49c2858665100a 0x36bc45f84570896 0x116400680070e82 0x233446788b505d2)) (q (w 0x3aa45708f790096 0x365435b80d90002 0x12e3dd866b0c66 0x12c472384751629) (w 0x22d419b850b0cca 0x15342cd8ed3143e 0x19ac3198d950d6e 0x119c006804b0f76)))) (q (q (q (w 0x168a129cdaf0896 0x18346d782530ea6 0x1d441a542538096 0x36541b2813d16b6) (w 0x116618c866b0c66 0x1c9c7bc84611d19 0x1b2c22c85a30aba 0x18cc30680d904a6)) (q (w 0x233a129c04b0f76 0x5c412944758806 0x118400842538c66 0x18cc2ae87271ef2) (w 0x1c4c51d446181b2 0x266a23bc3fb146a 0xc84485893d1f86 0x112c19b84770246))) (q (q (w 0x36bc233804f0872 0x1184365803704be 0x56c2d18389052e 0x364000817104a6) (w 0x12c3dd86330c1a 0x1c9c2a48dd28247 0x92406e8ef884a7 0x317c3598a930182)) (q (w 0x94c00884371b3e 0x19ac3198f79012e 0x39da06ec31901b2 0x37436542538d6a) (w 0x18cc09187410643 0x160a091c7bb0cd6 0xc642a3838100b6 0x48c19483530d96))))) (q (q (q (q (w 0x1eec33586331b2a 0x48e389875880b7 0x2a4c38385750696 0x18cc04b80c116e2) (w 0x3c7c4d443818cd6 0x5dc4ce438993a6 0x119e5bb8439927e 0x367c35983810095)) (q (w 0xec223cc05b088a 0x224464483a103fa 0x1adc1fe846708ea 0x317c11f86991b2a) (w 0x152c2cd80d90002 0x11146cf86b30182 0x12b4235865704ba 0x1eec319866b000e))) (q (q (w 0x16c00484790962 0x309c3cb43fd8096 0x22ac1d08a7b18d2 0x8a41fe89d3127a) (w 0x3640008c5f047e 0x3042a5859b0496 0x9742228d9f0d66 0x1c256846b0cae)) (q (w 0x12c43dd86330cd6 0x12c02d800908f2 0x7340918a3687fb 0xff406780c90f2a) (w 0x2dc45498c750e0e 0x11ac32b825d0182 0x1acc11f802708f2 0x11145688d9f18be)))) (q (q (q (w 0x19ac31984ad08d2 0x12c3dd83ff0c1a 0x3a2091c05b000e 0x7342d184770a8a) (w 0xfec0678727040e 0x13ec05b8ad10016 0x19ac3198d950c1a 0x13cc29940e9800e)) (q (w 0x73407480c8839b 0x183433586331b2a 0x3a61c488cc8193 0x73623a84571169) (w 0x10e41d08f1f084d 0x1adc07481cd03f6 0x18ec34c8b2f1b2a 0x2c5467e80290d1e))) (q (q (w 0x1eec33586330246 0x402d80070012 0x2e6c7b741cd81b2 0x73420180190b86) (w 0x10ac67e863b0d32 0x40918b15165e 0x1eec335863301b2 0x48e02d80070012)) (q (w 0x15cc45a826b115d 0x41ff85c31e3e 0x9ae04b80c0839b 0x7344608c2f1261) (w 0x367c122802f0d32 0x10fc52f80e906ae 0x16842cc8aa50b26 0x1eec025805b0246)))))))) (q (q (q (q (q (w 0x364000866b0c66 0x16e2c98df88097 0x48e3358a2f0095 0x144446e8cad0db9) (w 0x5bc48041cd85d2 0x204c3e582011e46 0xe7c1ce887311c6 0xba44bb83b10dba)) (q (w 0x3dc0e688a503f6 0x38a4669841882df 0xe264bb87cb1002 0x2f141c488410aad) (w 0x5bc284850316a2 0x122c00585a5058e 0x11cc1ff860d0ff2 0x22940fd8977002a))) (q (q (w 0x1adc4cf80f7039a 0xfcc1c985b082df 0x13f414a83b10e4a 0x5bc32b849d04ba) (w 0x118c17481fb0246 0x9c34c805b0abe 0x297c6cf897b048a 0xf746ca86b7087e)) (q (w 0x18cc025866b14ee 0x1d0419080d90002 0x19ac40386330cd6 0x8940b8405b8096) (w 0x1d22091c6331d52 0x290c1d883931606 0x26420b7c6dd10e2 0x5de2af846302ee)))) (q (q (q (w 0x300c35882ab1a61 0x5dc0e6ca2f0702 0x19ac319805b0246 0x16e06c804b07ba) (w 0x5de33586330399 0xf7401c805b136a 0x2a7a02dc04b01b2 0x12c335805b06ca)) (q (w 0x48c218899080b7 0x16647548742839b 0x230c0e689b4844b 0x36ac06c804b07ba) (w 0x36402d8ad5044a 0x16e025866b0c66 0x16c3b98ed50781 0x374a025c0d90096))) (q (q (w 0xca467e83190a8e 0x3aa202dc66b0c66 0x1d340eb41cd881a 0x18cc3a085991e86) (w 0x282446c42258cd6 0x49c23d88f717ba 0x11840eb8daf0896 0x25b4708838b0e9a)) (q (w 0x48c49480670002 0x56c1ee822512ba 0x19ac3198d9501b2 0x2c7436c425d9ef2) (w 0x367c577869904da 0x212c32b84470496 0x1c4c2ae840f08d6 0x19ac31987510e9a))))) (q (q (q (w 0x3de44ae86650d6e 0x11ac5068656858f 0x19c1638b5b1ef2 0x257428581231252) (w 0x18cc6ca896b044a 0x19cc66342c78cd6 0x23da1c4cb710e4e 0x112c027847b08ee)) (q (w 0x1c12f8daf066e 0x9741c4855d058e 0x19c2b68f79012e 0x8944ae81231252) (w 0x365406c815b07ba 0xf2a12ec66b0c66 0x9743fe882310da 0x2574091892900ce))) (q (q (w 0x19ac3198d95044a 0x3640ad83dd12d6 0x14dc35980c084bb 0x39b466384371b3e) (w 0x257446c8cbb0256 0x24a41e5857302ca 0x3dc4b6896b0c66 0x3de406c800112be)) (w 0x5961fd866b012e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1474612),(1,1139543211104600252),(2,207993875794555023565875363844),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,7932757550916841644097),(12,14228332628),(14,127005942423703),(15,1012719580152844817852717539348),(16,76171182113327293998375045),(17,7674638256168252850309),(28,876630),(29,7933050320630641475750),(31,8276094665860639745236720230613024),(32,12987070831176628543513),(35,4612122911576070422557),(37,15502942273),(40,896320791397974151),(42,10330320810210796642311),(45,1126026914865651877),(47,14647043593583743614985),(52,178283314408939000453610389508),(53,9297848144166682435708),(57,106115557081140),(63,138546787311701),(67,80273342496881),(68,138550613057660),(71,13614165527149926465544),(74,131954348851353),(75,15571148975),(78,71334740884036637108084869),(81,68009641239055924328562821),(83,23021104166695676761826806873379448093764471636112),(84,64684652607830767927697494),(90,113260906021007),(91,131402243891334),(93,106390084321065883868045337),(96,124258908225708),(97,1153040266292764879),(100,2676403880790319485766332370823610146172739681),(105,9298239994171863146644),(107,15503777959),(108,1892533),(110,127007083094148),(111,68009641311112967805321352),(112,7748348669620493910163),(114,144295842390971137499199812168315419279364),(116,623994323171112632275012427829),(117,12987016787981905420305),(118,9298167940976609992911),(120,1062180362136924143384868921369),(125,555406626740450912682315862942615488167965),(126,6235476935654773530676),(127,279805582297411222430007156758),(128,9298127371192272715900),(131,548888),(145,15503786153),(146,2292127706426732776765620066918408),(147,72544072554537786115506308),(148,106390084249001693230407705),(155,279796514173050877211459133460),(156,25994340227052891329839108),(157,1139543209829376153),(160,55616491376532992417734791),(174,1769665),(176,2109568691251538281200733216997384),(178,18481798352671900269864814579723914415731799042790283251154952),(181,16980345020),(182,3568500365629846266118971612470086499058311193),(183,348491185633289893162217255852724288094240),(184,1040455773099458729),(185,117661972095060),(186,118761685459091),(187,16980435159),(192,70125815064418159038988456),(199,7895918115861831000198),(200,16913277052),(201,815247201609703581),(202,68010157743385838343037070),(203,990910679572709509),(205,118210789007527),(206,7140101458947501073167453675315225),(207,279794096136858633875023380488),(213,12986944728737727979552),(214,77380107761787542193832093),(215,62870636581021727692275848),(218,127247965378616271093178393),(229,1153045214162165920),(230,132507192058025),(231,16980517071),(232,8818579599613415014568),(233,8080529676185585819790),(235,76171551088749411441483910),(237,10330568523584068886553),(248,11806479192864413949969),(260,18777455026484348793042802607000789000),(261,12952928328),(263,1878069770600488980),(271,72846082459332233862955144),(273,1445708812874547232),(274,9298240008467326345417),(275,4612122914324513988633),(280,7896021699202881994838),(281,8855450571411964559517),(285,126456722808896),(288,828761848849604741),(289,12953575605),(291,6004187518583481351833409825325064),(295,16779059359),(297,623994323909315712178925699240),(299,140753596367067),(300,1581225),(302,594281042182242996647295975449),(306,117108659953811),(308,126457260597391),(309,1044962122311286956),(311,869298094524858513),(316,8560307158836116242568),(318,9334921800491069776032),(320,8892199942722040537248),(321,62870636635070971340005509),(322,1261090910469521416),(323,855785096418107478),(324,3910993502291873857566),(327,2535558721303479567159450793091080),(328,12953370774),(329,139101174472756),(330,12483674284),(332,96725429056282854917668884),(333,1135024217307185224),(335,12752167047),(339,240186664709748228623375212566),(342,9298113844446847803421),(346,5111761502976050173715964948095124),(347,99516071198868),(349,86441664311034065799340054),(350,127005942497449),(351,13577312602188096593959),(352,1892404),(357,117110136406169),(360,106115221487719),(362,37782510914157413711216669),(366,1441187618040832017),(377,9445602261633181393041),(378,118209849376915),(379,9335137996364538306705),(382,123615100264526885496700934),(383,132504104640665),(385,8855292940474922352772),(386,12544348973407935045657),(398,8782540869556344792471200375939080),(399,99517144965255),(400,1080990917651906692),(401,104465953898548),(404,1044962122311327879),(405,16979255381),(409,101167217688724),(410,6789217066326187810969),(412,17614238573113873849913672600012554271),(417,124257968726189),(418,12953526324),(425,131955824976004),(427,138552828133500),(429,1080981019094589574),(430,1080948033342980228),(435,954862087518232597),(437,104465953792135),(438,16174817332),(439,117110941655092),(440,138550612819992),(441,954848891298914397),(447,932327046280978566),(448,127008157393068),(449,1974425),(450,5111711971772587458231506138464396),(451,31133418915280303409061913),(452,621516025757686247791424553024),(453,9298240004068273201285),(454,12987070831177568067609),(455,15571099864),(459,2292140091871939281655592816713753),(460,11806479192865621934111),(465,11806208965891655467037),(468,11363433064927097757716),(471,14020088508101261893661),(473,34155733486841473699938324),(474,8486488680986473775304),(476,1080963426908545158),(477,139100905914525),(479,1139548159779242141),(481,2150158270771006118239077379776518),(482,5132024102214232180264296217116804),(488,1153060607928680605),(489,7084252354570109820981),(490,1135012671898640540),(494,1139537711398584407),(495,106115691356337),(496,106115691282591),(497,12953575596),(501,11806208974137992618001),(502,11363577191111498047513),(504,12819202207),(506,815235655193903188),(519,127006345199751),(520,15101264065),(521,972895731307806868),(526,80273342496835),(527,14227767320),(529,108311694327940),(530,109411205955716),(532,124804368744580),(534,126035128795221418175799317),(535,118211795394692),(537,1459212463857246212),(542,8117540287063193264261),(548,954875284611965060),(550,3579060206902842753046),(553,3468379739159299039239),(556,127003861868641),(560,1040448623186436228),(565,963883583378350214),(566,413506127969161955176337317908),(567,2150098845719631791801134525636612),(568,1035945575865442438),(570,138554035372056),(571,986407626547126422),(576,6653432569299380998138330962509873),(577,99135754491495030840434713),(582,1843401),(584,4462669903023358581927225664348293),(594,14430052533),(595,9482108374784523182112),(597,15053020595190753755202),(599,112709740839044),(601,279803768724151286813908172808),(602,113809252466820),(604,11806479192864883712025),(605,120406322233476),(606,69823472825457920598876313),(609,479138343962291102634094280808997119688736),(611,277323052425788736680382013444),(614,1949927),(616,12986944727637813633041),(618,963886882651480210),(623,517282369375186869726752533728843304239136),(629,13577312604388730724400),(630,2150158271677700482952799449350159),(631,13577312602189103489072),(634,3568289390562598732611920067987327424508715033),(649,981902929958609095),(658,1085491220019650705),(662,8302025743848065704081),(666,139104395894989),(668,3136216737647471829014),(669,14765711573),(670,279803768797938268057018507284),(677,981902380739747986),(684,3394583752918306299924),(685,139104060022941),(687,1139528367697362984),(692,14430150854),(697,68725181423645),(703,9445818460806795747517),(706,123709488275606),(709,14430150806),(723,1711436584253612092),(725,14430150749),(726,12986944720490987782175),(727,995397782834733202),(735,1711436585126027349),(744,279808000370424893023302664236),(746,36176403166476383806971913194912287759027340320800),(763,1135030266232471708),(766,1044928033289609351),(772,99517144924293),(773,262472003637517751443241058334),(776,4612122919273994256444),(782,8117526774611486359576),(784,116561655931021),(788,8302025743848468381841),(794,16980050101),(795,118760477753509),(807,562996686692261908),(809,3136252770294190866452),(810,84122774044758),(813,6678514081137014407303),(820,17181614233),(822,127008023060646),(827,8560212598639050236040),(828,309519165997544756919495245870),(834,9298240004618700071108),(840,1878047777884643353),(843,131956831289431),(846,132506252411064),(847,1639371844329504812),(852,77380587593332631518183569),(858,1135039063399170220),(865,954846144130785364),(867,7674732831760427630725),(869,131951194325124),(871,1080995317645164718),(873,186922681524277),(874,1044962119492378777),(875,99135754595081671299113028),(881,128452537793668148296753200),(883,61964864567030738534408327),(886,41875550220002216351079281962383638693),(888,15101264053),(890,8781695141208057651351),(891,77380144857966262831538351),(893,7895909108658213396501),(903,1085460430070161553),(909,14647012049144898576388),(911,16980304073),(916,14352044306644888551455),(917,12416393268),(920,20771337609743357579739415999789916185),(924,1581206),(926,15101239480),(928,1044962122311213191),(933,9445872508950931685533),(945,10330559516384881221654),(946,7859051652060552429701),(951,382842804113686548),(960,1035946126091075784),(963,3394583733124747935764),(965,774706557619454097),(966,1823994134176776196),(969,2150158270771006118234128973406212),(970,113260906135695),(971,11806353092076122742801),(972,279796513545776008663348224020),(973,11843318661460032880688),(974,138551283908638),(975,34154847921514998585786385),(976,279807698175895012607363776544),(980,279805884528888644087987830792),(981,3925084980185476507737997389529068100477354016),(984,3481873),(985,3579060207449779937300),(986,3547409),(987,29319845655362828647956497),(988,103678037007910577467657372109838520218059106835981559974597304358),(989,1974503),(990,4612122919273993863188),(991,37480722203628425615786028),(994,19647258394216945212899348),(996,3514649),(997,3547417),(998,3416349),(999,3514653),(1000,3547421),(1001,3383583),(1002,29319845655362830996938769),(1006,49183728018801824099406388264465137670),(1007,106389051208812818512216095),(1013,3547433),(1014,14942340130748496445506),(1015,1783483730447679532),(1016,37783101241484723941089312),(1017,3449113),(1018,1843353),(1021,1153054009516957872),(1024,3547445),(1025,3252549),(1033,3547457),(1035,138550881255488),(1036,1445724206372921404),(1038,12986944727638283100177),(1040,4169450589554852831249),(1041,3481929),(1042,89464347903039054343880729),(1044,277331515939624790701357154348),(1045,53199193175658590463164552),(1046,977366891314806812),(1047,80273342496875),(1048,756685010740740136),(1049,900800198816596040),(1050,13023730101353877544982),(1051,2629913),(1053,1445673074249875476),(1055,127557778481204),(1057,89464679944432381115809817),(1058,1153060609605869661),(1059,828761849185075333),(1060,954843394345042004),(1061,864771401797632064),(1066,14497161400),(1067,1134987379439861884),(1069,3383655),(1070,9297969744653746610197),(1071,33853944816841031409844268),(1075,963850593599782998),(1078,3481969),(1079,7895967656007152246870),(1082,684627416702812184),(1083,1008886589873487968),(1085,17181941823),(1086,657604719426961424),(1087,17181663391),(1088,123709353615517),(1089,1387177409069359124),(1090,940899719710343969995888762940),(1092,101167217819798),(1095,1134992872366907445),(1097,5756032705080064180249),(1099,19647332235236435579551764),(1103,108312164229252),(1104,900799093062967305),(1113,120960709206217),(1117,139104395632797),(1118,8855301951524280041616),(1129,8560307180278673342613),(1133,14497095833),(1134,10330469437794794242065),(1144,139103792013525),(1148,12986944728737795022865),(1149,711649014467035166),(1156,1000352269719158943043914375200),(1160,1139516820744831124),(1162,101167016542358),(1163,563003284097843229),(1165,4612194975767178092576),(1166,1139543211641307304),(1167,1711436583582441549),(1168,950360688592978068),(1169,972895730300788883),(1174,7859069664260307075112),(1193,29319919527907518755242016),(1195,905311496703254664),(1204,15089828501747556081668),(1208,126457259679816),(1212,140753059455177),(1213,98967322140813),(1214,9445863475361384693920),(1216,9445872506201682968733),(1217,126458064986196),(1218,455615738149967364520397602951),(1220,11843278096073809510436),(1222,106389641527147772022104089),(1228,104465752727702),(1235,11806425149670295044141),(1241,96718677692073663508422681),(1245,711647910324084761),(1246,12986944723789791436832),(1250,562996687027806228),(1253,864777999537676313),(1254,990910679572783237),(1258,19647332181193240051105812),(1259,2892057),(1261,6936804533563372576901),(1262,10330568516987066195975),(1263,94569342640278),(1267,3416445),(1268,37783101264009320020279328),(1270,176477790969876),(1271,132506252402889),(1272,8855477597407439822982),(1273,17181819091),(1274,1153060609606951132),(1276,544759509646406076895413289100),(1277,235299515310100),(1279,7933032301282316247190),(1280,15101141176),(1281,37782510914131023553019924),(1282,1013428127551529110),(1283,26297272793355832021737497),(1284,1387177408263856153),(1285,12819341489),(1287,16980476124),(1289,118211795820703),(1290,76473118397796776538341508),(1291,8855419053362740609158),(1293,977386677893398592),(1295,119302649348120),(1296,119307280056392),(1297,119303454654488),(1300,17247993920),(1301,141302680043584),(1303,16980443352),(1305,140754267152543),(1306,101166211129494),(1307,101167016435862),(1308,3416405),(1309,17181663422),(1310,128103305773080),(1313,3514721),(1314,2892097),(1315,279803768797938281253037219872),(1316,106390084321065883868069917),(1317,2398355985748044546068),(1318,76472859940697968619978892),(1320,257506036793989633953746812936),(1321,12987016787981905371153),(1323,1927576378803617824),(1324,140754468831420),(1325,869294245831606438),(1326,689132662241525788),(1327,1040455772226748549),(1328,990910679572783251),(1331,1153060609002799272),(1332,262470492037476332793191841836),(1333,828760199313670279),(1335,860287045972762772),(1336,104464947290247),(1337,1873550777474744352),(1338,104465953898643),(1340,1441256888481480736),(1342,77378373754333815486283921),(1343,105015844151461),(1344,3416373),(1345,1531292598487195668),(1346,2072669),(1348,119307279974472),(1350,1040442027190591638),(1351,1878069769794723860),(1352,1035908187637710935),(1353,1564844),(1354,229253879201812),(1357,3514709),(1358,382843355748802585),(1359,16980443320),(1360,116010826121366),(1361,1819512527466643500),(1363,87971601760398),(1364,118211795525765),(1365,703187724824897537175839735820),(1366,2213847997219260760072),(1367,9445602263833815285905),(1368,257506036793989633953746829320),(1369,9445746394417134690464),(1370,4612100396326712680473),(1371,7822320286348798533641),(1372,563000534983155732),(1373,563003283292266521),(1374,4612100382582011887636),(1375,1711436584387575837),(1376,140752589611192),(1377,972894631594893460),(1378,176475643224084),(1379,59543433953165718772588552),(1380,855767502150860824),(1381,117660160016448),(1382,633898146381217139946320740486),(1386,15571001497),(1387,34155733455309677896400925),(1388,141301471936576),(1390,129757942677573),(1392,15571026073),(1393,16980312257),(1394,9445872477612233072813),(1396,154485410668564),(1397,15571017881),(1398,16175079639),(1399,127558517030949),(1400,16980492513),(1402,15571026101),(1404,3449161),(1405,4848070368971887026478075889385639),(1406,309514328670786163637647212552),(1407,563003285439946781),(1408,711652310518341665),(1410,257520848090832965900827885576),(1412,257520848090832965900962103304),(1414,17181941998),(1415,140754468847806),(1416,75868581696520564950810824),(1417,15503769766),(1418,9298240004618700030148),(1420,139100905971886),(1421,3449129),(1423,633901168695811223512392851661),(1427,12617949317),(1428,229256563753020),(1429,6973432263148254756896),(1430,4612122918174146920480),(1431,76171182117836391251017861),(1432,140753663353045),(1433,101167217803412),(1434,120411020517574),(1436,1139538264241578117),(1438,77380587593332631719485585),(1439,126458870366295),(1440,62871706505693199774892168),(1441,869295895300423853),(1442,1589817402068475933),(1443,229254349103172),(1444,828761847910023316),(1446,5608413749481610649624),(1450,17181917377),(1451,126454441107486),(1452,37782916796576829731733536),(1453,17181761720),(1455,381133865048022566926482073413704879431705),(1457,1531274456545533977),(1458,12987016787981905764384),(1459,4612122919274463854624),(1460,106115557081245),(1462,257515709381291294091886379016),(1463,75868913773947636611211464),(1464,16845750444),(1465,3394583733124747919368),(1466,27808430126420914249924633),(1468,3514697),(1469,138553901154391),(1470,1035942826683719814),(1472,9445602261634255151261),(1475,9335034403677772824780),(1477,562996686692261913),(1478,1787965337157812228),(1479,563000535318700052),(1481,475423382946137693177195593753),(1482,17181769909),(1486,109413756452999),(1487,1157556511042060466),(1488,1441249191900200992),(1490,103366241099940),(1491,12987070831176427577376),(1492,1080990367828746281),(1493,99136086609449551411879944),(1494,99136086609449551411879961),(1495,16174817464),(1496,101167217877149),(1497,229254349103124),(1498,12148048020),(1501,3579082728199984250900),(1502,118761685950614),(1503,1646745),(1504,69520245147285744533102742),(1506,14610298737421724516418),(1507,8486484173537817460935),(1508,103915996954781),(1510,62870046294216368882516103),(1511,8486452634594114191494),(1512,7969822193993922060423),(1513,3023201),(1514,279807093712985204193264795680),(1516,13023869734385554604100),(1517,17247993968),(1520,118211795820692),(1521,1711436583582269469),(1522,18135842811238431282331656),(1524,2292152471877090238220027570757657),(1525,828761849185280148),(1526,972895726811005060),(1527,2695449),(1528,279803768023161519357078741012),(1529,180875367579668),(1530,69520245219349387025907865),(1531,12617949348),(1535,29319845686869884097691656),(1536,12752167062),(1539,864776896871931929),(1540,9335047913926496157736),(1541,68010120971497080356036754),(1543,176480005619772),(1545,13023815693936053395461),(1546,8597155632980245651604),(1547,12986944727638283509791),(1549,15503917240),(1550,2213847997219260776468),(1551,69521536464407450164109462),(1552,10330568530181138620436),(1556,62870636653085369849487502),(1557,16779165855),(1560,10330415389651463372805),(1561,229252201357332),(1564,139104395657385),(1565,7379409246058533036055),(1566,106115221569702),(1567,16980385985),(1569,1153060609606951100),(1570,68010010282024888819695752),(1571,8707908157214960156809),(1573,16174997705),(1574,1022420481855627428),(1575,99139185693982980500168729),(1576,12101573059248096878609),(1577,1022418282630906004),(1578,240188780329932554224498057238),(1579,99135754568056224505733137),(1582,12953493654),(1583,15503753380),(1584,2398315440155648008200),(1585,131403989008559),(1586,1445730799080120340),(1587,101167217893526),(1590,1153060606586691772),(1591,15975173135897138167840),(1592,828758549442322582),(1593,101167217868950),(1594,8855301943827497287845),(1595,12148007065),(1597,8080646798916378140820),(1599,6494006103054195196039),(1600,17181843640),(1602,954848893111279751),(1608,972865491113812116),(1610,9298059818841827450941),(1611,123708011618457),(1615,17181941950),(1616,123314603042287727034376258),(1617,64079746868077093224218708),(1618,10330361346456203501573),(1619,12986944727639021322271),(1620,11806425149670160670752),(1621,1657386792460812336),(1622,3023129),(1623,1080966726785761424),(1624,12986944727088862855199),(1625,10330559504839942021139),(1627,3579091739247865233428),(1628,16980123807),(1629,725166955476254736),(1630,65289669037080275546341511),(1631,68010121106633660036661453),(1632,140751784026265),(1633,972895731106570441),(1637,2072769),(1638,911201249501394458749705191504),(1639,106115624247446),(1640,12987016787981905797152),(1642,1387177408263987241),(1643,10330505466592283009046),(1644,869283249304879120),(1646,1013431426018943123),(1647,17181941919),(1649,106115490029716),(1652,16980517054),(1655,140751918243993),(1657,17181917343),(1658,14497022121),(1659,9887819639268466335748),(1665,9445746394416732020896),(1669,14905446628855839596585),(1671,96723547754106312634736672),(1672,15973769406),(1675,16175136952),(1676,257515709381291294091886362632),(1678,257515709381282286892631638024),(1680,1153027618821611673),(1683,16980312265),(1684,120960709206164),(1685,132506722164949),(1686,6567788573550717419548),(1687,118209849475231),(1688,16980476092),(1689,574469468081893935421320233092),(1690,472943571497199703477906046984),(1692,12987070831177568526368),(1694,1974488),(1695,7637744768020833730696),(1696,29319919473846178935898120),(1697,11806425149670160539665),(1698,959366236432547868),(1701,1080995317645164735),(1702,1153060608935772366),(1703,15975272216736261414920),(1704,118761685827719),(1705,118761685852295),(1707,118209849499807),(1708,1974465),(1709,16175136984),(1711,12986944721041146249247),(1712,137452846440607),(1713,130857454854370),(1714,1711436585125814325),(1715,1076486768202145926),(1718,10330613552982870097937),(1719,15101264056),(1723,132506319429828),(1724,14497095864),(1725,15101255864),(1726,7969822200040766210183),(1727,118761685926041),(1728,131404995559591),(1729,968354193227153438),(1731,34156139369260889183625233),(1733,279807698175895011507852148768),(1734,7969822190145161560199),(1735,981897982156013608),(1736,1085495068713197741),(1737,3579051200252807127069),(1738,1071984270166999137),(1739,84627943648308485461057558),(1740,1000352269977598010409617891360),(1741,1974456),(1742,55616491367525793297211525),(1743,15839584452),(1745,25691887514808089223266312),(1746,52896666541324006669254792),(1747,959367887847833733),(1748,972895731307823254),(1750,7859128219301800099880),(1751,15503769735),(1752,16980517048),(1755,623994323909315716578583052420),(1756,8486358059002610696360),(1757,9445602261633114284177),(1759,14295834808),(1761,127557778874552),(1762,14430052536),(1763,1153027619828261021),(1764,140749837844652),(1765,828761849185149061),(1766,16778797246),(1767,15571099832),(1768,972895731307823239),(1771,990910679573217413),(1773,15570837685),(1774,3578961113414436593686),(1775,12544222866020157857817),(1776,17181638857),(1777,118211795779732),(1780,139104395698333),(1782,1076479072627450006),(1784,16980517052),(1785,140753663287486),(1786,1387155418836803613),(1789,2072814),(1791,7464206540028564911541265600159783),(1792,12544348980005004877844),(1793,16175005897),(1794,9445818456958303469725),(1796,2072766),(1797,972894631594926228),(1799,17181614281),(1800,17181761752),(1801,118761685926023),(1802,972895730904801415),(1803,14430150791),(1805,1139543212446990500),(1807,1040450275608510671),(1808,1135030266232430748),(1810,1153058959668330702),(1811,169334790389813),(1814,138003206561927),(1816,118761685573767),(1817,972894630990479507),(1818,132504910110884),(1821,140751985352857),(1827,111225344864159681416273961),(1828,15435751491),(1829,1080995317645107374),(1831,118761685328007),(1832,11806353092076257116189),(1833,12986944727638752878617),(1835,120411020517526),(1837,6936696433976968110220),(1841,117111478583444),(1842,15975389310328519335968),(1843,110513872109721),(1844,8486475169635755163801),(1846,8080529676185585819798),(1847,16174997657),(1848,16980517084),(1850,140753059455189),(1851,8707908162161353261224),(1852,16980312248),(1853,140751784050841),(1854,1013429776952729733),(1856,7859141737249454194841),(1859,117110136406173),(1860,140754468200605),(1861,1878069770600489028),(1863,2072735),(1866,1531292599292960788),(1868,131957436235919),(1872,11946680473),(1873,1022438075987951764),(1875,990909030104375492),(1876,1769641),(1877,127557644656833),(1879,16174981321),(1880,15570837688),(1882,12953518249),(1885,12987016787981436035104),(1886,2097321),(1887,9224453027219920642201),(1888,29319919473864323226796049),(1889,1044931881915850887),(1894,119302783664152),(1895,140753663352985),(1896,237502900961340),(1898,16980517033),(1900,15973802153),(1902,959354691829022868),(1903,111225344864159682557190192),(1905,1008926177124515936),(1907,14497276051),(1908,66801121450496542247518344),(1909,65289853518034010883276933),(1912,954848886466486293),(1913,99517547618454),(1914,1062977068563013765),(1917,12147957893),(1918,16779165868),(1919,262470492295739760873408970758),(1920,574473699433001609407595872390),(1925,1843415),(1926,968391031363133587),(1927,75566719199002082642485398),(1928,900804042945888286),(1930,954875284611965077),(1932,1013429226996031622),(1934,15089914069593136472110),(1935,4612122914324849532953),(1937,11806353092076257017881),(1939,1035941177416278183),(1940,1085491220019667089),(1945,99516943638678),(1946,11363487112520941248532),(1947,14610330271413866733609),(1949,1387177408666705956),(1950,14610298723676822274079),(1951,1035923583082487951),(1955,10330505479785952739345),(1957,8264843959344669401113),(1959,5756068766866458976280),(1960,138001461330070),(1963,815237304728928284),(1965,1035947774888738918),(1966,106115691421877),(1967,702645111263600673),(1968,8597191663976556691608),(1969,53199193144132843315757192),(1972,17181843628),(1974,59243416400319521383055493),(1977,14905446628856040955950),(1978,6198808639032118452264),(1979,8264952076524132671509),(1980,1892559),(1981,8855247886883912065045),(1982,810733705034899477),(1984,17614096554156082120668584884350394414),(1985,12617949353),(1988,8264848494286016135264),(1990,17614096554156082120668585983861948447),(1991,6198808653876867432469),(1993,896317492863058052),(1996,6678405983748827086872),(1997,15089945617330784911409),(1999,8486403073003550941265),(2000,111225344837137533896097839),(2002,111225344864159682556985361),(2004,1008893737839919200),(2007,6641530511650326749316),(2009,10330469431197724475400),(2011,89464347903048400192700433),(2012,126454038454296),(2014,8117288054694178029629),(2015,17181941980),(2016,17181941997),(2018,119861063303365),(2021,1153045213624926361),(2025,16980050089),(2026,99136086532888357612363801),(2029,1153060608263634974),(2031,15502729255),(2033,17181712585),(2034,126455112196136),(2035,1076464776895651990),(2037,140753663336649),(2041,1080990367829262441),(2044,8486204919017993150497),(2045,12987016787980898795549),(2046,7674566190327676338225),(2049,10330415394599735599109),(2051,544758907138968232785326702724),(2052,15089733919008555704326),(2053,9334863232799689334808),(2055,8560262142083443753095),(2057,343040685466027991641699281211697637982344),(2058,9445746396615687774353)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613620 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd8c0b8801d1519 0x31d4809401d8c66 0x297c01780210132 0xc8433580970c66) (w 0x32ec1c9895d0e82 0x89c029806711b2 0x7449481650ae6 0x394c52988f7113a)) (q (w 0x1f2c411886d109e 0xc14420883d1472 0x25b412e895f0b86 0x364000815b07ba) (w 0x15b44b5866b0c66 0x2084064889c803b 0xb422286990552 0x317c31d842b0052))) (q (q (w 0x2574570896b048a 0x212c36a8929177e 0x2d6c3a8840f08b2 0x19ac3198d9515aa) (w 0x8600e88b906ca 0x8412984d50181 0x1b541958459012e 0x22e41b28ad50032)) (q (w 0x19ac319856d003a 0x170c563401d81b2 0x1acc4b686390043 0x142c319838102ee) (w 0x24a4033896b0cca 0x22e42c9895d0246 0x19ac00e896115d6 0x25b40108b14805b)))) (q (q (q (w 0x25ac4ae850b12be 0x8459c83c48043 0x25ac4ae89290cca 0x18cc01683810043) (w 0x24a403380d912be 0x22e42c9895d0246 0x19ac00e896115d6 0x10ac57787dc805b)) (q (w 0x365c5d68fd5007a 0x21ac3e587eb15f2 0x142c03386d910e6 0xd042c0405392ce) (w 0x596336845d0193 0xa5434c837b00a5 0x24a433280011cee 0x18ec3a6805a80a7))) (q (q (w 0x84359863900b7 0x5944ae806700a6 0x384460d89290d92 0x190c4af802d1d52) (w 0x18cc6ca86b701b2 0x258457588b912d6 0x12c33587bb003a 0xe2451781d68043)) (q (w 0x162429f8e1f0d92 0x744b083290042 0x12c33586331b2a 0x1dac5ad401d8f76) (w 0x7600e802186be 0x2a4c06b87070075 0x19ac31980970182 0xb66cf8c5f055e))))) (q (q (q (q (w 0x195c1c080c91835 0xabc01686330cd6 0x2e7a016cd9f18be 0xcec1a08b130af2) (w 0xee3198e111836 0xba407b81e308d9 0x26844c989030cae 0x24d44df8963118a)) (q (w 0x1bd2025c58f0aee 0x111c0258c1b0076 0x18cc1a98155087e 0x2bac01080d90002) (w 0x2fca01dc02d0cd6 0x2a543f1404b81ee 0x112c32b824b1086 0x19c332804b08fe))) (q (q (w 0x26844c982e901ee 0x24d44df8963118a 0x18cc2c785930b12 0x18cc02d404b8cd6) (w 0x3b8a029ce110cd6 0x14c26e838f1cae 0xec266804b1bda 0x19ac575802d0856)) (q (w 0x7401080d90002 0xee1d08a9c805b 0x78c4728e6d1205 0x203420584b903b2) (w 0x3f144c98665036a 0xe8401d89a1044a 0x26fc4b188c505d2 0x1da43a889c1126a)))) (q (q (q (w 0x19ac5708a2f1ef2 0x384406c80010042 0x10fc06e84248097 0x2c4c27b804f08d6) (w 0x12e60d804b0682 0xe2c258854b04d5 0x243358633162a 0x3646cf82af0492)) (q (w 0x1dd44d6405398be 0x12c6b1405b87ba 0x384402d80530856 0x364335863315c2) (w 0x14e0c889c08097 0x1b2a064c4f71e31 0x26842208b2f08c2 0x19ac319842b0076))) (q (q (w 0x844b180d90002 0x21ac36d40d780a6 0x1a644c98665036a 0x35c6cf8c5f0dda) (w 0x36433586331b5e 0x26fc49a82e90d6e 0x11aa06ec02112c6 0x24003854b0b32)) (q (w 0xabc12484b10182 0x18cc6cf8c5f162a 0x19ac04b8f7901b2 0x240c6a788268183) (w 0x19c332847708fe 0x168c4c9804f1f8a 0x304215848701ae 0x231406e844b1b02)))))) (q (q (q (q (q (w 0x12c49a89bf12c6 0x18cc6b18f790042 0x12c409340c18cd6 0x32400680071b6e) (w 0x19ac3198d631ef2 0x36da064c59d0b2e 0x86445140d78016 0x5a462880f706ce)) (q (w 0x9b43f487c916f2 0x76400080670cca 0x257401d898e81bb 0x194a06ec00101ba) (w 0x25ac4d48f7b0742 0xec49841278002 0xee00080dd1252 0x199417489891951))) (q (q (w 0x288c45c88b5169a 0x18b40ec81270076 0x10ac26d84d30452 0x2dc435986390c76) (w 0x1da42ce85970eb2 0x92c19e8a3b01ae 0x1da406486571b5e 0x3042cb859d1b9e)) (q (w 0x19ac3198f79012e 0x84029802d0096 0x11fa01dc0d9003a 0x1f8c40f82471fbe) (w 0x24cc33280670d22 0x2dc412740c1936a 0x367c58a86b3012e 0x78c48080c10856)))) (q (q (q (w 0x19940da880d1952 0x165c2ce899f1322 0x230c4d683a105d2 0xec4b089b51266) (w 0x364000866b0c66 0x14c016804b0042 0x12f415a403b803a 0x367c58a86b309c2)) (q (w 0x18cc6b1875101b2 0x25e1b28b5b0cd6 0x229a064c89f0605 0xacc34c87b91042) (w 0xa4129863b0552 0x188406484450066 0x195c12580970856 0x1d442078f8908d6))) (q (q (w 0x15cc7bc8d6311ca 0x645ad8935137e 0x28842cf8ad5177e 0x18cc029803b06ca) (w 0x8406c80010cd6 0xee00e802d0096 0x2b5400c832b1359 0x1c9460540978b3e)) (q (w 0x240dc81bb0e46 0x3c5422485e9077e 0xe4c1cf8c6d11c6 0x267c21586210182) (w 0x3ef419340099322 0x7644718a810bd2 0x9c45288c610fc6 0x2854114897b005e))))) (q (q (q (q (w 0x19c332800918be 0x16744cf899101ee 0x230c4d682e90b2e 0x16c4b089b51266) (w 0x12c01d809707ba 0x43358633005a 0x1eec00e802101b2 0xaf43a089f08013)) (q (w 0xd8c76c81cd0246 0x26319866b0012 0x209a00ec83b1e45 0x1940fe8c57063a) (w 0xd941af88b88043 0xbe0f18124805b 0x104201dc21b0465 0xb64261404b8b2e))) (q (q (w 0x7ac1cc840b05c2 0x15bc0cf405b8c0a 0x30600f803e812f 0xa9a064c6991a61) (w 0x1dac0d640d78266 0x4f403b808681b3 0x84476e81871b1a 0x6c2043c1130b36)) (q (w 0x81c4ab40dd8b5e 0x175c0054085810a 0x46c65141238bce 0x247c534412591c2) (w 0xcac74a807e824f 0x14fc2c4856282cb 0x5de6858f2282e3 0x2ae20c3c2ed1d81)))) (q (q (q (w 0x6462e183a1085a 0x6b62cf8d031f95 0x3c0088013170d 0x4e2f285e10016) (w 0x6d65578f5d14f9 0x11a0dcc54118f5 0x3efa0e6c2e90a16 0x17bc47141d78ebe)) (q (w 0x86e1d38b8a840f 0x8964948f75127d 0x8ce4b083a711c5 0x175c122c00f142d) (w 0x912123c5e719ba 0x163c4b042458022 0x164c4ce424f92c6 0x16244c8425386ae))) (q (q (w 0x164c499425d8b32 0x164c4cf425f925e 0x2672135c25d131e 0x3efa129c2530b32) (w 0x17c412242718eea 0xe5452542a78bba 0x17642f58244856b 0xb1e78f899e857b)) (q (w 0x17a170c51f0489 0x294a181c16701ce 0x59a190cd6d13ae 0x2dbc3ad432980be) (w 0xcde2c787690eb2 0x15f219dc5e314c1 0x224a0a7c547029e 0xe3c49a433d83da))))))) (q (q (q (q (q (q (w 0xcac541807e86af 0xe060048fe486cf 0xe2610081431b39 0x170c2d18d571725) (w 0xe2e49a88b51262 0x24ca1c7c2a91de9 0x19ec73a43958702 0xec60048256874f)) (q (w 0x24da1dfc70b1265 0xf061af800905a2 0x21e2c76b1bc1 0xb2401143cb9982) (w 0xaf47e2817087bb 0x15ec27b8b0c857b 0x100e223841287fb 0x137a206c0b70189))) (q (q (w 0x248c418440f8b4e 0x104629f8e0b1dd6 0x10442b180431dd1 0x330c6c78da9086a) (w 0x161c59a853f0b0e 0x104608f80008087 0x24a439682250742 0x1b1437b87568833)) (q (w 0x3c7c76788b4884f 0x10b649883c11252 0x10c600083591b35 0x1d9c5988767085a) (w 0x32cc194442d927e 0xe2c21cc8f30e36 0x279c43683590baa 0x214c60988130f96)))) (q (q (q (w 0x7ec5c98859109e 0x22d47f9850b131a 0x24ac2ca859304be 0x24a400489371272) (w 0x24f42b6860d0782 0x10e21c5c9310b86 0x21b41ac85d51aae 0x304c40987cb13ce)) (q (w 0x263442c884f10a6 0x24e4495850b0cbe 0x24a40fd8009126e 0x10e61e085c31726) (w 0xf042e184a51725 0x24f44988439125e 0x39a221fc93f085a 0xe2c45a800906ca))) (q (q (w 0x10fe21f893f085a 0x14fc7058e171259 0x1e02222c43f0b12 0x2aec46a44578012) (w 0x115c21a81710bda 0xf5c14f4435895a 0x11661e08929080a 0x2d94497845f0085)) (q (w 0x172c22c88111486 0x408f8dad11aa 0x111445a81fb086a 0x162429f8e0b0832) (w 0x24fc216893d087e 0x24dc1df83c11252 0x17c61840438012 0x6ae30181aa823f))))) (q (q (q (q (w 0x2216c3a115d1 0x384c49641118222 0x363a21ac9310a7e 0x20c40a48e571c2a) (w 0x2e3c0008115020a 0x24cc2ca84350b86 0xf04494893f0702 0x24f20a4c0e30086)) (q (w 0x144c3b3892f0872 0x37b42be858113e6 0x280a21ace571b1e 0x24a40fd84350256) (w 0x38c021893f0782 0x162a21ac149116a 0x70c3d5443982aa 0x102c0d382e507b6))) (q (q (w 0x1f3c49e89b30732 0x27ec701880b109e 0x16dc2d287811866 0x375c46a85f91c42) (w 0x36b44188001023a 0x24e449580d502ae 0x7ec071860d0012 0xf0420c853f1252)) (q (w 0x10c45a843911e6 0x24fc0a484351262 0x10d4498853f0afa 0x10d660080008833) (w 0x14744098ba1035d 0x151474a8d8f1082 0x2e7402280490b06 0x22246338261190a)))) (q (q (q (w 0x30041ac831107ae 0x24a40fd80e30012 0x24c42e18b93072a 0x226409588b50782) (w 0x24a449885c30f6e 0x15b412f80e30782 0x22d41ca84190b12 0xe2c49f80430292)) (q (w 0x24fc1ca84190b12 0x24a40fd80e31406 0x10642c489310782 0x24fc0a488b5072a) (w 0x142434d8b588087 0x6be25b83b48293 0x3fcc4c6850b17b1 0xf044948009127a))) (q (q (w 0x4fc45a8d3d125e 0x112c22385891062 0x2f842c5857b009e 0x378c215853f0b12) (w 0x10c21f8d290b6e 0x4fe18a80008087 0x15942b586371241 0xe2e1b28d7c862b)) (q (w 0x37ca20cc5bb16cd 0x10c1df44398ece 0x221fc009126e 0xf044944445964e) (w 0xda61b4800088b3 0x173c76887d10351 0xf261e4800088bb 0x211ac2350001)))))) (q (q (q (q (q (w 0xcc4000432d865a 0x90612080008663 0x2197c32f0001 0xef4000435986b2) (w 0x46608c8000877b 0x222fc9db0001 0x424000411b8236 0x41608280008213)) (q (w 0x2086c10d0001 0x4840004115822a 0xd561aa80008243 0x2188c3110001) (w 0xedc00043138626 0x8f611e8000876f 0x2124c31b0491 0x2fdc00043cd879a))) (q (q (w 0x118e18d8b9288c3 0x2233cb490001 0x2ed400044699792 0x11b65ca800088d7) (w 0x223bcc5d0001 0x2b94000447998ee 0x12165f5800088f7 0x2243cb190001)) (q (w 0x319c000448998e6 0x123e42380008917 0x2249ca7d0001 0x314c0004497989a) (w 0x129666780008943 0x2254cce30001 0xa7c00044b19a8a 0x12f65d88000853f)))) (q (q (q (w 0x21efc3df0001 0x244400044bf9b96 0x132667780008983 0x21fac3f50001) (w 0x3a0400044cb9176 0x134e18d891c899b 0x226acb330001 0x376c00044d79d0e)) (q (w 0x13765d2800089b3 0x226fcef30001 0x266400044e19df6 0x139e799800089c7) (w 0x3df2278c31b1eed 0x3e6400044f78636 0x64e0c9800089f3 0x227dcf830001))) (q (q (w 0x3d5c000450794de 0xcd619a80008a33 0x228fc31b2015 0xc6c7d745238c6a) (w 0xe1618d83848a6f 0x218fc31f0001 0x1bc400045418cb6 0x90e12180008a8b)) (q (w 0x22a3c31b10b9 0x364400043338666 0xee61dc80008a93 0x22a5cda70001) (w 0x296c0004551992e 0x155652680008aa7 0x22aec8890001 0xc6c0c040898112))))) (q (q (q (q (w 0x29e18d80a68303 0x22b1c6090001 0xb2c0004287850e 0x15be57a80008597) (w 0x21b8c3710001 0x4ec00042818502 0x8c611880008277 0x2054c0a90001)) (q (w 0x9f400042b7856e 0x496092800084fb 0x218dc31b1a65 0x38ec00042ff85fe) (w 0x6d60da80008ae3 0x22bacb430001 0x6c2ab4001862a 0xd8432a817c8037))) (q (q (w 0xd8600489a2862b 0x155e0a9814d10cd 0x15de2ed85ed0489 0x2b2a2bcc2570341) (w 0xcac4d7458787fe 0x2b1465445a186c2 0xb8628a82e08b4b 0x117c06d804d0d95)) (q (w 0xc441aa84e30692 0x128431e45158a0e 0x5262e381488943 0x281208bc117032d) (w 0x177c2e980111e1a 0x393c1bf41979166 0x14fc21d8ac30936 0x82e105896a86ff)))) (q (q (q (w 0x914170851306fd 0x22cc2ef85d30b1a 0x38120cbc9ef032e 0xcac03f4245840a) (w 0xdfe1d68be280ff 0x1fa0dac3690369 0x3740dd449b8ae6 0x1a9433e863881bb)) (q (w 0x81c4db4513886e 0x26d2103c3a1073e 0x11cc13585a51c06 0x24cc071899f040e) (w 0x267c340843b0302 0x1c0138f008303 0x240c0831b1cc6 0x10ec340847304d6))) (q (q (w 0x133c34f4181933e 0x81e1d087351aca 0x22120c0c1811321 0x303c203431b8452) (w 0xa9c6b083ba899f 0xa9e39087450e8e 0x2b5a2d7cbbf1321 0x8a455e45b183ea)) (q (w 0x1a2418389b704fe 0x3e42d889b51872 0x1e522dac5c5073e 0xa0c1c480c50a3a) (w 0x2af407183150056 0x9fc1d085c30452 0x1a24183870f136e 0x16d447182111872)))))))) (q (q (q (q (q (q (q (w 0x3aa40ad8ecd0106 0x26b41bc89610b5e 0x7ac53942838fea 0xe2421589011d16) (w 0x20c18a823f1eda 0x17f218ac5c30422 0x40c55e88670452 0x1a0c18a80e3021e)) (q (w 0x16d447183a10b86 0x3aa40ad8ecd0106 0x26d4285896106f2 0x1fd44d685af0506) (w 0x26dc1bc8fd28207 0x22f476141038206 0xd34382868304f2 0x3b541bc825514e2))) (q (q (w 0x9441dd816a84f3 0x9e44338319069a 0x170c4db865506f2 0x1fd44d6815b1d9a) (w 0x5ae75481030b6e 0xc641a68273153d 0x170c4db816b10de 0x3b341bc87f5135a)) (q (w 0x5ae32a815b1d52 0x1a644278add168d 0x7f41d08b5909a2 0x156c4ef42738a1a) (w 0x26d432f8d870d32 0x258400489af1daa 0x26b42d78103114a 0x9e60b586550fea)))) (q (q (q (w 0x26dc141c3a11659 0x25840fe816b04f2 0x16bc08188a50a1a 0x9ca0b5c7f5135a) (w 0x9ce2e18683047e 0x5ac1398fd3136d 0x56c7548ecd06f2 0x16bc08188a512c2)) (q (w 0x26da0b5c7f5135a 0x16c44da8c3905aa 0x7f4286816b11c6 0x3aa47668103114a) (w 0xde43fa89ad02b6 0x29aa081c5af12c2 0xc4408a82310caa 0x158c32a833282d7))) (q (q (w 0x40e1bc810302d6 0x40e08183791d69 0x5ae3bb85871901 0x1adc6c5884502dd) (w 0x1c840b7c50b1bf6 0x26bc33082318ebe 0xba43fa89ad0012 0x26d4081893312c2)) (q (w 0x26445448de084e7 0x1d7c0ec8ccb04e6 0x5ec6d84279936e 0x5ee4db82791a7a) (w 0x380213cc587175d 0x279c55f80bf034a 0x216442787b51472 0x2a2430d8bd500ca))))) (q (q (q (q (w 0x35e417585110cc2 0xdcc13c89b5017f 0x39ec47188a5133e 0x161c109821d0ed6) (w 0x1fd44d68009135e 0x6960ec81031266 0x8761d088191951 0x401c383838b0119)) (q (w 0x44c2db861d022e 0x2afc47187350422 0x8744cf8ecd10aa 0xe84654880b13ce) (w 0x1fd44d681d902b6 0x24cc0bd81a512c2 0x138432a408d8206 0x216208bc1190666))) (q (q (w 0x12f430d823318de 0x26441eb8a930a16 0x24cc1748bbf050e 0x26b42e189610206) (w 0x23408b899f0fea 0xd940bd81a503b2 0x45e3958d9a811b 0x2340bdc3831369)) (q (w 0x2f3c0708866811b 0x23408180090282 0x3861b283890286 0x3a3c48081eb04e5) (w 0xd9473c8a891b62 0x5061ff87f5135a 0x50e5878a0b0de5 0x6e46488a61014d)))) (q (q (q (w 0x267c76680870226 0x26b40ad85b70b86 0xd944db808d0fea 0x38c0708900814f) (w 0x267c10e8b8f03d6 0x29c3ea88a5010e 0x142c174804711c6 0x2efc6cd8991136a)) (q (w 0x5044db83a106ca 0xffc49987f5135a 0x3b3400040a78206 0x172c2e18a5d133e) (w 0x1fd44d6815b0b6e 0x45c4da40018e56 0x29c27040e1814e 0x8cc0fa84ce822f))) (q (q (w 0xccc1eb811111c6 0x408b86550646 0x26b4053872b07fe 0x24cc07082e90fea) (w 0x5044db40a78206 0x32bc14a40a7814e 0x2a420d847b058a 0x1ddc13e813b0526)) (q (w 0x161c04681030982 0x106a054c0a712c2 0x161c046841707be 0x25843b580a712c2) (w 0x7cc05f40e1814e 0xa0424989b5114a 0x26bc1e5899f07ca 0x24cc3fa89ad0012)))))) (q (q (q (q (q (w 0x42c3808d0206 0x38403980a9136e 0x25843b580a712c2 0x3b346bc4001814e) (w 0x29c4b0858702b6 0x161c36880948153 0x26da04ac0a712c2 0x2544da8aff02d6)) (q (w 0x1fd44d680010152 0x362000c0a712c2 0x4471817b0da2 0x23405389610b0e) (w 0xb6c7d040018206 0x2561d68c32811b 0x142053c5171979 0x2a4c3ab404f809e))) (q (q (w 0x2a60858e3280a3 0x1692037c06f014d 0x1efc37040a78742 0x3861a984a4817f) (w 0x7e00f89dd2011 0xd64291403f807e 0x42e3b68df28207 0x302208bc50d11f1)) (q (w 0xaf209dce71039e 0x1d7c0d7814187fa 0x162429f80090276 0x4ec2c48d268277) (w 0x161419f83368277 0x65c2c483571ade 0xefc09d8043126a 0x299a021c009126e)))) (q (q (q (w 0x75c21f413b8ee6 0x389458f8d8e82f7 0x163c12b86270186 0x24d43b4864315da) (w 0x3dc7a3417b82f6 0x26408d81ba832f 0x6e628086d8834b 0x2f1a0ddc58f0769)) (q (w 0x1bfc2bd8627163e 0x240bd8936843b 0x126c395417b872a 0x24c4576869d1266) (w 0x24ca119c59f0086 0x95c1c08d8f1566 0x167c1198769035a 0x363a0d6c00911aa))) (q (q (w 0x1da412b81cb1566 0x6ea0e5c58f0012 0x1fa0ddc009096e 0x23540e589330436) (w 0x10c49883c11252 0x1fc2b9846c8397 0x2bb433d877b1266 0x24c40d688b50396)) (q (w 0x2c420d6c8d50086 0x17ec2568e250012 0x6ec00480430e5a 0x86e65681688397) (w 0xcdc578833f1bd9 0x1c5c0e5893f0026 0xf0449481bb1582 0xefc49e861f0c46))))) (q (q (q (q (w 0x193a009c009126e 0x157c7c7807f044a 0x4c57682331266 0x10c49883c1035a) (w 0x2aca009c8d502f6 0x179c2eb8d8f0ed2 0x24cc10a859102f6 0x35420d6c0130702)) (q (w 0x363c1ca858f08ca 0x6ee0bd85e70bae 0xd6477384bf1061 0x6ec1ca858f0622) (w 0xffc0d688b508c6 0x24fc2db80431262 0x4e0bd80130bd2 0x11620d6ca3916c5))) (q (q (w 0x1cb421f40138026 0x26320ddc013126a 0x1adc45a86d917a6 0x37ec7f984c90d32) (w 0x142c004875f1a62 0x16dc26583cd127a 0x4c49a892f02f6 0x6ec03f8933127e)) (q (w 0xf0449480431262 0x17d42568d4c8397 0x10c00486d104ae 0x1b140a142158ebe) (w 0x19ec62186a3090e 0x5ec3af8215127a 0x6ec49f87210026 0xf5c67441cb8396)))) (q (q (q (w 0x202c2858e51127a 0xe7c5a28bb30c36 0x10c49881f501f2 0x2a9a07cc3c11252) (w 0x22d447980b1028a 0x263444c81d903d6 0x24a42db84d10c36 0x32210ac50b0782)) (q (w 0x1adc16986d90776 0x247048dfb1fe6 0x142c10a885310da 0x17c46c781cf127a) (w 0x72c07c88d50bba 0x4c49a817b0b6e 0x1fc499893f125e 0x4e02189310376))) (q (q (w 0x32627483a1081d 0x1d7c195825f1bc1 0x11cc0218931087e 0x1a041ab40438026) (w 0x24d41c089330b1a 0x3d6a009c0130086 0x13dc46040438012 0xe8465440f99de2)) (q (w 0x5ee45c88cd119e 0x6ee18885070691 0x4a0e5c58d0a59 0x16b419c41cf89f6) (w 0x27cc2be42158986 0x1da42c78d7b067e 0xcfc6f68d4a844b 0x242c78d7b044a))))))) (q (q (q (q (q (q (w 0xdcc15688ee844b 0x97e074896a8467 0x2ecc47187c31f65 0x4ec03385b70bd2) (w 0x267c2ce80f71322 0x230c23688f10e2e 0x3b5400987730002 0x9ce33d8c3f12c2)) (q (w 0x2f9213cc3931be1 0x134a13ec0f300ba 0x3dc37d899f0bde 0xa0600082631186) (w 0x377c1a8842b15f5 0xeec14a88e3062e 0x15fc59e82f7161e 0x9ac0b1852f0256))) (q (q (w 0x1f2454d88a51322 0x2f943ff806100ce 0x26b40fd8009064e 0x19ec38b88c304e6) (w 0x9e4000877304c6 0x267a030c2811be2 0x16dc21585610ab2 0x8a4351813b0c82)) (q (w 0x1c5c13c828100c2 0x11b433d82630ee6 0x4a030c7730cf6 0x3b54009413b847a) (w 0x5ac4b0406180c2 0x35644b0406180c2 0x2416889ae82d7 0x8c44c8423d8b0e)))) (q (q (q (w 0x26bc3308a9f0d02 0x26d400982e90012 0x446181fb00c2 0x2582118c23d12c2) (w 0x19840b7823d0302 0x4c1748009135e 0x230c0fd8061136a 0x1c8411e89610002)) (q (w 0x5be11883590ebe 0x5a432286e30f8d 0x19840338bf10f32 0x10220c0c1fb05d2) (w 0xba4439881310f6 0x7ec03089b50026 0x8f44b080011186 0x27b465442738ebe))) (q (q (w 0x296450783930b6e 0x1ac402842798ebe 0x9e434c86db0d6e 0x1d7c0b780f704e6) (w 0x7ec11883590e42 0xba400489af0cc2 0x8f44b08061136a 0x14600980011186)) (q (w 0x1844da8fc104f1 0x1dd4009823d12c2 0x230c07b8051135a 0x3f8c4c840618002) (w 0x26b42f0827082df 0x40c030899f00a2 0x74c73e855680c3 0x2bc145862d0f16))))) (q (q (q (q (w 0x238c2f483d107ee 0x22940f1890103da 0x258400088c303ee 0x1dd403081d9047a) (w 0x1d7c75e8051135a 0x1b2c0a6818e80a3 0x4a030c29f086a 0x4fc198418f84fe)) (q (w 0x52c23b41d3820a 0xc4c1c842318002 0x9c6380832e847b 0x3ae45480eb1209) (w 0x399a139ccf50025 0xbfc1ae427986d2 0xf8c2708435053e 0x239a140c4a9077a))) (q (q (w 0x1c2c11842878e16 0x1c603880128527 0x6d47cf881d1151 0x26e4515857102f2) (w 0xd9c51c884f0aa2 0x239c04485cf04f2 0xa4c00485a11346 0xa0407181110232)) (q (w 0x2261ff82310ada 0x5e654d888b06fd 0x362044c5730111 0x2244738d210426) (w 0x366c00483770ed6 0x3732044c70b06ee 0x4a06cc76b12fa 0x165446d41b584b2)))) (q (q (q (w 0x22604482138002 0x84a0bac59502e9 0x22600c808900fe 0x4a021ccbf0085) (w 0x166c6bc42138d06 0x213a044c3770112 0x9ec0094231812a 0x172c0f78b2c84b3)) (q (w 0xd24128846884f3 0x31213dc3550622 0xb3447d809900ee 0x2fd41a48147027a) (w 0x11a4549848904f6 0x1cac23c83110792 0x22543958311065e 0x31628c811108f2))) (q (q (w 0x64c04c80271b49 0x534235848510ea 0xa7c21a834909f2 0x3d7c1fd831106b2) (w 0x7f40628b011122 0x3160ec81f503d6 0x230a140c3590e79 0xa4e46381550e16)) (q (w 0xa4c2718bc106a1 0xa4e0ec831107f6 0x984156c3590699 0xaf61888ac907f2) (w 0x11841ac82a31309 0xc4454983c9013e 0x6dc2d9875c858b 0x149c12386cf001e)))))) (q (q (q (q (q (w 0x31fc06383010a36 0x91e0248045013e 0x42c2988b41001d 0x33428d800e859b) (w 0x664166830b01be 0x91c5b88295047a 0x114024825b08d2 0xc4415e82c506a2)) (q (w 0x2a4a024c8af07fe 0x22bc1ac829f097a 0x33614988b103ba 0xf2404f8e5b01b9) (w 0x1da46e440dd851a 0x374462831106b2 0x76402480cd09f2 0x77445780c5118a))) (q (q (w 0xa4c45881e71122 0x21d406d823c8093 0x37422f8271052a 0x6ec191827b04a2) (w 0xd5445784f90a0e 0xbec11a8540819b 0x95403683491526 0x22440248355019a)) (q (w 0xa4c45881dd03ce 0x3112024c1d90622 0x3f447180cd8296 0x1cac47088e911ca) (w 0x3f4066890081b7 0x774481890711fe 0x133419a865d01b6 0xa2c17d823504fe)))) (q (q (q (w 0x20c39581d90622 0x36e27088fa819b 0x12d41838795043d 0x37e04186cb10ee) (w 0x37c07ec1150ac5 0x2a4c2448349027a 0x11e40628311019a 0x336024831f0e56)) (q (w 0x37e43e81e711f5 0x37c09e8105056d 0x33418f847901fa 0x167c5e840cd8092) (w 0x1cac26f84e704c2 0x51c09e80da81bf 0x77406dc90301be 0x12423c80c503b2))) (q (q (w 0x11e406d40df819a 0x1242cf854481b7 0xd244158db881fb 0x37403b8a9317ea) (w 0x229c43b81110132 0x51c09e80fd11ca 0x79c39584790622 0x12406680df01b6)) (q (w 0x20b203bc1d9018a 0x1145e8817d0222 0x1dc26f84e704c2 0x12439580cd01be) (w 0x3cfa022c1d9018a 0xfec0ea84e3015e 0xc4419e88d11a5a 0x1140f681e303b2))))) (q (q (q (q (w 0x9841fc84348093 0x118203bc311055a 0x146c05680cb14fe 0xf242eb85e7001e) (w 0x1da412b40ad813e 0x2b40db81a10a4a 0x2a4c1f983c9013e 0x10d40068311183e)) (q (w 0xc4460f89bb00ee 0x1de024804503b2 0x954120810911f5 0x28dc1a684890a0e) (w 0x12403b835509c6 0x12602281e30622 0x12448183fb0869 0x12602281e303f6))) (q (q (w 0x3ea41888341097d 0x1dc1ac834880ef 0x239448183fb0622 0x64c11a84dc80ef) (w 0xd5413d834904a2 0x74204fc3fb0622 0x1b2c3b6875b06b2 0x27e04f83fb0622)) (q (w 0x53404f8359097d 0x12403b831102a6 0x1140fd81e303da 0x24143858900813f) (w 0x189405b83dc815b 0x15e439381af0eba 0x6cc4fc8469076e 0x46c0d281cb0a4a)))) (q (q (q (w 0x9c31f40c58132 0x1b3436380c71a22 0x8a013ca930166 0x1d7428a80b70616) (w 0x9c2348b710362 0x48c73e810b0d6a 0x155454980c50bae 0x46c04c80dd0146)) (q (w 0x2b40a8815711f6 0x12403b809f1376 0x1140fd81e303da 0x238a011c3ff03b2) (w 0x239c46881550e16 0x78c0f680490046 0x78c4624023808a 0x2342013cb011206))) (q (q (w 0x2312022c1f503d6 0x8a024cf5f1e96 0x7ec45340238582 0x7f446240779122) (w 0x1dec1d3409f83ee 0x2b62d384188147 0x2ce43380091521 0x28aa05bc52b05c1)) (q (w 0x12c409240c58012 0x3363b483b0818f 0x1da06dc1550aad 0x8043734077813e) (w 0x376182807e813f 0x1fa06fc20d0c51 0x2471240fd9716 0x44610b82f2820b))))))))) (q (q (q (q (q (q (q (q (w 0x34a08ac7bd00fd 0xc442a940d39d5e 0x21e1b280868237 0x217a091c76d1ed1) (w 0x198404641258d1a 0x5f63468828811b 0x28a20c9c2190c55 0x14440c341999a1e)) (q (w 0x50e3b08142830f 0x720d0c69b0901 0x3d400d401d83f6 0x8617380208037) (w 0x4a07ac3790025 0xbe400941a58d12 0x6ce17d80128363 0x4a0dbc2370025))) (q (q (w 0x1a2c00941bb85de 0x7461b180128397 0x4a0eec3750025 0x20c00941e785e2) (w 0x1f603e80128107 0x4a03cc0790025 0x1d4009406d80da 0x7de1aa801280eb)) (q (w 0x4a106c2510025 0x8fc009421f8472 0x2060408012846b 0x4a11bc2550025) (w 0x9d4009423984ee 0x8f613182608027 0xc2211fc2630491 0x98c186424184c6)))) (q (q (q (w 0x1a8c33d8638848f 0x215c36584230852 0x9462dd8ca68493 0x18f212ac67b0d95) (w 0x3c7c42542578276 0x3784375849884b7 0x34ac36542618b26 0x20fc43a426384aa)) (q (w 0x20bc13188490e62 0x9546c18249083a 0x98c091887684c7 0x95421486cb0a92) (w 0x48c26c884a8247 0xabc11f412384aa 0x48c131c6390c7a 0x48e214842304aa))) (q (q (w 0x96a02fc12d00bd 0x16246cd884903ba 0x356c43a82490d96 0x108c12a82570d96) (w 0x3d438e42498852 0x92212dc59504af 0x12ec5768ee30246 0x98441984af096a)) (q (w 0x109412a84290c72 0x96a091c4230d96 0x10a4091883f04c6 0x2cc091c2550846) (w 0x6cc03c80ce8167 0x2244b240cf8136 0x1f7a124c009118e 0xaec27642558a06))))) (q (q (q (q (w 0x72465889d50c32 0x7242818f8c8393 0x32c43e087d30c32 0x7940b187cb10b2) (w 0x1a9422086408393 0x986055823c84b7 0x22fa0dcc6b90371 0x55c1a742719876)) (q (w 0xe744d34275846e 0xd2c1fc823c84ef 0x38c411e427b85ea 0xd341a5821307f2) (w 0x240a5836515d6 0x3dc5f089a084ff 0x474217428d81c6 0x34f422383528527))) (q (q (w 0xab62c582930826 0x11f47db842b0635 0xade0328af91636 0x2ca15dc009167d) (w 0xaf638385430716 0xd220a0c53f0281 0x95a160c3d5047a 0xfa407042578426)) (q (w 0xb161a28d7881c3 0x3052166c44b0ad1 0x15bc08c82cb057a 0x3e4c6e880b28233) (w 0x484554846a8597 0x7440e5871c8243 0xb4e381826285a3 0x54618c815104f5)))) (q (q (q (w 0xa5208cc4e10231 0x2a4c18b834f041a 0x8dc059427b922a 0xb5651b8a350632) (w 0x2ca170c2130e31 0xaf209ec147027a 0x13520a3c565139a 0xbf425542bd8276)) (q (w 0xbbe33c869b1e76 0x8e2178c1a51a2d 0xb42179c3491416 0xb4c75342d18b32) (w 0x46a169c6810876 0x46e1de8073041a 0x2c00780110165 0x3e019823e8017))) (q (q (w 0x42c3ac87270015 0xce05782608023 0x1c6038807d0165 0x1f615482af031d) (w 0x1572057c3fb1e1d 0x42e0fb823702ae 0x12aa130c2bb1359 0x359c2bd42af9f36)) (q (w 0x1d643ad86ff1c5a 0xbde6f48df085eb 0x225217cc4ff182d 0x4210cc219040a) (w 0xfbc17a40118eda 0xbf62818d5e85f7 0x1fba17fc2ed1f49 0x4c438d806905ba)))))) (q (q (q (q (q (w 0xfb4369801b1966 0xbfa034c0f70532 0x80461588a30d6e 0x49c37042dd91fe) (w 0x4a093c5bf09d6 0x3fea17fc3471416 0xc4c196430583de 0xfe47f38efc860f)) (q (w 0x392c0cd43098516 0xc241a7834b0eba 0x6f4013816c8337 0x66e380819a82db) (w 0x7547a880330169 0xfec0aa80af13fe 0xd44167823c8067 0x1bfc383804f0eba))) (q (q (w 0xba479a816c809f 0xbf46588b5e815f 0x80401940b59d76 0xb3e2e38cd083ab) (w 0x32c44de85ad0fd9 0xc2e1ec8aa30613 0x30a210ac3d90429 0x2c427983f10366)) (q (w 0x2c671287590eaa 0x1b603680790d95 0x136793804d0b05 0x1d920cdc19b0695) (w 0x8d40c7430d846a 0x66a189c0810396 0x13bc305431582aa 0xd142a580e0862f)))) (q (q (q (w 0xbf427a40e186da 0xb3e12882e9059e 0xc661a98a750165 0x23da18dc3a107a5) (w 0x11602288d903be 0x48c11b8aa11afd 0x52c0388183021e 0x722038c59502ea)) (q (w 0x1fbc3038d4100be 0x17042dc82df055e 0x67202fc1fb0a16 0x203440887f31486) (w 0x102413b805e821f 0xa64185405f821e 0xf6c0fd80f7021e 0x1f2c42c87c31502))) (q (q (w 0x3dc3b1876f021f 0xad402f412383f6 0x243202fc0f703f6 0x11ba0a5c79d062a) (w 0x4ac00a827b052e 0xf5c09182750632 0x1c4467405f80be 0x240e8814b00be)) (q (w 0x170c542898b13a6 0x370a02fc56d0072 0x5a2038c1cb03a2 0x1c6c51c87f30036) (w 0x366400e880b101a 0xad43f68bc5055e 0xc9200dc0f703f6 0x202c38d8a81045e))))) (q (q (q (q (w 0x29a478e840b0f8a 0x140c6508bc5055e 0x61200ec1fb01ee 0x3d404181ff028a) (w 0x228c4608ecd11fe 0x15b40fe81fb03d6 0x3d629b8bbc8107 0x225a091ca451365)) (q (w 0x47c38d41838606 0x16b45e28183025a 0x203440887f31486 0x47e0fd83a11366) (w 0x113c0dc88030341 0x102c17282af1e7a 0x214c4098af910da 0x18641ec885910a2))) (q (q (w 0x197c28583a1023e 0x19e43cd84f48307 0x181c1ed83d9055e 0x197c2858183023e) (w 0x16ec2e3841f0307 0x170c4b989a506c2 0x7441fd8314830b 0x61447f819d8012)) (q (w 0x170c4d48083131e 0x20e54285ab0466 0x20a0c2c1d105c1 0x17c4ce408380e2) (w 0x16ac04189ab0466 0xbc202fc071150a 0x17e02f808383a2 0xf415f80e705dd)))) (q (q (q (w 0x20940b486e109de 0x2c6c3f9886d1756 0x20344078a8115f2 0x67c6548a471016) (w 0xe8433282e90a16 0x11ba01ec1fb00ce 0x181c3e58c552006 0x854534885909fe)) (q (w 0x47c1ec83db03f6 0x726115828e8343 0x6820efc42d02d1 0x23fc33180670392) (w 0xd844d28973131e 0x1347a842158a76 0x10e43ac8acd0dfe 0x1d9c00483fb02aa))) (q (q (w 0x263c01e80e9009b 0x1cb42e189a512e6 0x16dc2dd853b02b6 0x170c2e385bb042a) (w 0x67a074c5b700be 0x2f1438d8b8d00ae 0x220c07381fb05fa 0x354c77380b3002a)) (q (w 0x202c4088a811486 0xe8469e89a91952 0x22cc4b989a50b26 0x16dc2e385bb03f6) (w 0x1bfc16e40158b86 0x21b40aa80330afa 0x26a46548661101e 0x23fc2c980090742))))))) (q (q (q (q (q (q (w 0x8cc1b080151896 0x1cb40fd80e91166 0x562db805f0b86 0x3a64738113118d) (w 0x170c00a853b083d 0xc7442c40158b6e 0x7147b987c4842b 0x181c3f6801b07b6)) (q (w 0x1efa117c0f703f6 0xea43708e470d72 0x202c4078a8110da 0xe7c174850b1952) (w 0x2fa13ac66303ea 0x203c540886d1e6a 0x391a05fc2e91016 0x203c05f886d0d72))) (q (q (w 0x2a144e440bf8cc2 0x324213bc009002a 0xa5e482828f83fe 0x1bf470d800f0c71) (w 0x3e33d86a313ea 0x26aa145c74b0516 0x38c694829983ae 0x267215ac0150b6e)) (q (w 0x44c46781811166 0x75c4e989ab1a52 0x9d414d42bf8b6e 0x23bc0b885c90b7a) (w 0x16dc4c589d31356 0x16dc15a81d7057e 0x5c613b801500be 0x5fc0a284910201)))) (q (q (q (w 0x84456821100d6 0x244ce8175035e 0x16dc5df859501c6 0x153c2a389d30cc2) (w 0x75c1194021950a 0x15342db802100d7 0xf6c1ec801c8043 0x3e0200dc5030036)) (q (w 0x32a435d86b907b2 0x6c05f87a11e46 0x262c33082e9045e 0x15f200ec1fb139e) (w 0x1e740aa8581009e 0x604129801d121a 0x35fa00ec009119e 0x13e2ca827f0e0e))) (q (q (w 0x842e085b9003a 0x274a00ec5b703ae 0x5c42db801d03ae 0x7613b801500be) (w 0x1b445ed8b310531 0x862db8015003a 0x16246948dd701e9 0x1dcc00740bf8a7e)) (q (w 0x16dc3b9828a801f 0xc24087817681eb 0x21643e4881103f6 0x1f0c54083ed0f96) (w 0x5a40268101921a 0x1c5c625825300ce 0x233c33d81fb17b6 0x3d44c589cf0a8e))))) (q (q (q (q (w 0x15340358e6f0da2 0x17c00a801d0042 0x162469e40158b6e 0x7457689a0803b) (w 0x30c10e81048043 0x1da40668627016e 0x14ec4d0858f00bf 0x16dc010c0210012)) (q (w 0x20dc1f5406b802a 0x2372061c197016f 0x340a840b7816e 0x9c556400d8012) (w 0x164c4c98067009a 0x13c402983a11a7a 0x2ba40cb40f5918a 0x26fc07a8082820b))) (q (q (w 0x1b4400481d481eb 0x43c01385a4821f 0x13c41d080b7114e 0x67205bc053118a) (w 0x3194202410f8da2 0x6cc10f83d7031e 0x63a0a2c27b0336 0x1f1403c823505ae)) (q (w 0x229c0a2812b06a6 0x84c6e289930f3e 0x2dc087802703a2 0x231427880f50da2) (w 0x1ac54280530742 0x1ae0278009002a 0x1e628d85270015 0x2bb42c7800900bd)))) (q (q (q (w 0x1ae03585b700bf 0x163c05bc1d104e5 0x173c0eb805281eb 0x16dc02f85b711ca) (w 0x542db806b0042 0x258c2e1896c802b 0x3d8a035c95f0043 0x170c4d4410f83ce)) (q (w 0x170c4d1414593a6 0x290c05a41519392 0x16dc29d806a82e3 0x318c11e8c3c80d7) (w 0x2d543ad81570e02 0xd7c3b580090336 0x11541e1415787d2 0x35640ab4175889e))) (q (q (w 0x1ac0bfc1b502ef 0x5a200ac015150a 0x181c3e584ab2012 0x2db458488270262) (w 0x142c3328067175a 0x86c36f406b83ca 0x19c175850f03c2 0x66e7a788c0832f)) (q (w 0x562db805f0029 0x17e2f685db0015 0x7861cd83ab0fdd 0x2f605e81c70c25) (w 0x3aec30d8cb10035 0x1a40b441c783f6 0x1f2c4008a390ec6 0x71c42c884f1026)))))) (q (q (q (q (q (w 0x1854064861a80d3 0x1f2c4f3881110b2 0xca2064c7c30f92 0x94408f8bc5038a) (w 0x32430a8ba705f2 0x213c05a411f83f6 0x2d60f281ad0f86 0x2ba0d6c39f072d)) (q (w 0x216440987cb1002 0xe6448440af838e 0x8b40c68792838b 0x1f345f281a70352) (w 0x5a43e18a810752 0xe3c35a41a981de 0x71e0e583130c82 0x10020f3c4ff0dad))) (q (q (w 0xb9c2868065017a 0x8461f08416817b 0x2164427831d1765 0x19417381fd09a2) (w 0x202c0e241fd8cc6 0x7161d081eb1652 0x7140c8884f0611 0x7ae1d087f0838b)) (q (w 0x2e0410181b10421 0x4c402c81608363 0x934047405988aa 0x257a046c08d05b6) (w 0x7940fd88ff1466 0x5863af8184811f 0x257c56c8217155d 0x30cc47083930742)))) (q (q (q (w 0x2ffc4278ab7012a 0x371a108c50b16ca 0x23fc470895f15b2 0x8440f281ef03f6) (w 0x26a40b089ab03a2 0x23441e3826e8423 0x86e0ee8cb9112a 0x23dc44e80b1180d)) (q (w 0x7bc0fc81fb0436 0x1c8400481d903ca 0x1ac41f840b18ebe 0x23da10dce09054e) (w 0x7940fd81b5033a 0x542c482110766 0x8440da825e8423 0x3332108c58902c2))) (q (q (w 0x2c3420286b70726 0x204c4368c9f07ae 0x257c4c6885910a6 0x197c3af80b11996) (w 0x26a428580091346 0x6d4141895e843b 0x371a10fc50b01ee 0x23fc4af8ad903ba)) (q (w 0x26ac10f81e503f6 0x3bc407b89a9043a 0x8462c480150422 0x213c0da81911171) (w 0x540b088cf0c36 0x2c020c8c8cd0a16 0x6440da88b9033a 0x6462b682111d9a))))) (q (q (q (q (w 0x257466f806911f9 0x543af80b11996 0x3dc4cd899712de 0x64445f8589131e) (w 0x3c7c0da895c80d3 0x22fc4c78069133a 0x93a034c5890322 0x5844e081b5156a)) (q (w 0x15b403488c51342 0x1a62c78589002a 0x2c60c082e90429 0x26a4047895f131a) (w 0x12ca047c0671346 0x5864b289c703f6 0x7ec603821b11ed 0x2ea40478b7503ca))) (q (q (w 0x23e3af87210012 0x2eec0248e891601 0x2c3a0c8c50b0ebe 0x216435b881314f2) (w 0x30a20cec61b1b16 0x352c74c84f30552 0x327c58682a707e2 0x3e40ce81d91602)) (q (w 0xba40fe88910322 0x233476688b90a16 0x1d7c0ab808f118e 0x2ea42c785890ada) (w 0x7ec05841918012 0x19c4d1895f131a 0x79401988f68163 0x5840c08bff03b2)))) (q (q (q (w 0x142c03380b101ee 0x88c0bd40b184be 0x7640198b0082c3 0x58645c816103fb) (w 0x55c12f850b0162 0x245d485890322 0x6c3008cb68323 0x6742848cdf11fa)) (q (w 0x55c4ae81fb05d2 0x265c4b78ba90ebe 0x6e07b899b0012 0x267478f815712b9) (w 0x64445f898f0036 0x86c01341918b12 0x1263af8b750092 0x93c0248ab51381))) (q (q (w 0x23144c989a102ae 0x16242c780690322 0x2dc034c0150ada 0x53c2018bec8323) (w 0x301c47b82931c2e 0xb345d6414f83ca 0x502108c7c71046 0x55c04741418ebe)) (q (w 0x23e00481af0282 0x19c10882850b15 0x100c1a9858a8423 0x2c2108c21101c6) (w 0x23c0048ba902ae 0x55c4b540b18422 0x261c03381690192 0x25ac3b582fa8423)))))))) (q (q (q (q (q (q (w 0x240f281fb1216 0x85410889d2842b 0x11fc5f78cd68423 0x15ec2c5844b0256) (w 0x84407185670856 0x19c0048ba9042a 0x3dc10842158a7e 0x23c05882151352)) (q (w 0x9c174819c811f 0x1d7c73c8e8f005a 0x142c0048ba90c1a 0x582058c08f119a) (w 0x233428580b102ba 0x2400a8191011e 0x6c4c7408f80d2 0x2400a81af0282))) (q (q (w 0x64404788bf00d2 0x25740fd81ea8037 0x26744cd88bf02ae 0x5404781910036) (w 0x2fc71084568037 0x2ad44d1408f855a 0x7b40d640b192ca 0x3dc0f68b72817f)) (q (w 0x1240ab896282c3 0x240d781411342 0x6440478049918a 0x23e00d801500d2) (w 0x26840ab8ab512c5 0x23140248053011e 0x64400d8069002a 0x1da411282f48093)))) (q (q (q (w 0x1244c9408f8012 0x13c034801b011e 0x403a024c0710037 0x164c2bb835b01da) (w 0x22cc21d8be10d02 0x1c6c02b815e80d3 0x3cdc5348093171a 0x1742038c2db05c6)) (q (w 0x1a6437086db0a12 0x1984114822b0c82 0x6240388abd011f 0x2aac0d3818b031a) (w 0x213c43487cf04aa 0x23dc04a89fb0f86 0x284c07188d90636 0x53c5f0843b00d2))) (q (q (w 0x2564340871f0c1a 0x314514876b12ce 0x11cc10585931bc2 0xce65d803280e3) (w 0xc8401980b511ed 0x1c456c80f70ae6 0x1dac514895912ce 0x82c2c980091bc2)) (q (w 0xf1445c403388e6 0xf144b140718b26 0x1c40198593091a 0x62c0c6808e8067) (w 0x2a0443681a7064e 0xba4405880f0f9a 0x262c477890d0332 0x223c00489c913a6))))) (q (q (q (q (w 0x1e9402e8cf680e3 0x70c394815f0c2e 0x69c1d181f1037e 0x290c40589171556) (w 0x23b448587c90f9e 0x1c42d289fb1866 0x1a450980e3111e 0x1a043068be10876)) (q (w 0x164c6f084a70ebe 0x2bc486406983f6 0xc8447788ad03aa 0x262c4d580f7017e) (w 0x7ac1ff825f0c1a 0x1d7c253806904be 0xffc2c980091bc2 0x14a034c03303f6))) (q (q (w 0x1234146875f171e 0x1a401985931bc2 0x7f4607817a80d3 0x1a043af84750742) (w 0x1a400485931bc2 0x2312019c03307fe 0x1240348033091a 0x6c5df801b002a)) (q (w 0x2312019c0830037 0x5dc019404995da 0x3dc0f28b7280d3 0x93c026895f11ee) (w 0x19c2b68d3d0b12 0xcc034895d1172 0x2672019c01b002a 0x2722034c98f1e3e)))) (q (q (q (w 0x47a038c9a31e3e 0x30cc0b1884f025a 0x23e0fd80c90742 0x120c0f385050351) (w 0x216432080bd0856 0x8a43d888231022 0x2f943e387c90f96 0x2384033866302d2)) (q (w 0x263c4d1897311fe 0x1ffc6fa409383f6 0x5a403388df01e2 0x3e40498bb30f86) (w 0xc35182f70726 0x19ec00e81fb0012 0x15b40418039009a 0xc741cc8d0a8127))) (q (q (w 0x4c442c878d1026 0x3cc0738cd7023e 0x26ac47f808f0192 0x23e03381fb12e6) (w 0x3c7c0b4898b0201 0x19c331808f01ee 0xe4049806900e2 0x7ec004856d009a)) (q (w 0x6c0198083003a 0x9c5b94069802a 0x13c40418067009a 0x7457689a11326) (w 0x6c019801500d2 0x1c014840c80d3 0xac435486410892 0x22447b482a50556)))))) (q (q (q (q (q (w 0x2d1440587af017a 0x3e445782211766 0x1a8c17b83930286 0x183446087670006) (w 0x22c433d88bf003a 0xffc041804d1602 0xc0e288ce8007 0x41c02688b11602)) (q (w 0x7446088bf1192 0xcc03480490106 0x6c625801b002a 0x1392001c01b1cde) (w 0x3072003c0a50d66 0x114c22684ab2012 0x6e033802e802b 0x2ac200ec1f900a9))) (q (q (w 0x3240b440298256 0xbe0fd80ef0b96 0xce3e18a811411 0x1db41fd82450021) (w 0xce01981688023 0x2da2024c23d069d 0x1365c081b10376 0x2c2202ac7011d7d)) (q (w 0x19428684510cc6 0x45c522879680cb 0xd4221853280d3 0x33c04d81b71a7e) (w 0x43c14a40358366 0x492047c0350132 0x102c66a873305b2 0x204c40089e70732)))) (q (q (q (w 0x24e1d08859109e 0x279c4318cd5040d 0x6ac40587ed1502 0x2d9c2e3809300b6) (w 0x16e1d086050832 0x9e2049c00304c1 0x3f6a04cc3ad0a16 0x2428f80ef0f66)) (q (w 0x1c2c3af800300a2 0x1a5c00180510a16 0x26e00180510012 0x144052c009050d) (w 0x244b8809b0006 0x6204dc00300a2 0x1d7c04d80af8cd2 0x98400180510656))) (q (q (w 0x2644db409b8006 0xc4da80011186 0x172c1188b648133 0x2446389c901de) (w 0x2f60338d18816b 0x3fe205ac70b0169 0x2d600480b50e16 0x7bc07780670065)) (q (w 0x2fe00486968067 0x2d604d8099016a 0x216456a8e650425 0x7d46c9861b0032) (w 0x272412483ad0b96 0x1c2c285815b0012 0x1a5c04d8099016a 0x6604d80090132))))) (q (q (q (w 0x26600180a511c5 0x6404dc28711c5 0x25c200cc0090006 0xc4c880a58012) (w 0x9aa00cc0930032 0x11cc4b0815d044e 0x1444db80011186 0xb444cf40b58006)) (q (w 0x44618f1f0b4a 0x2d40018051136e 0x230c4db81ef075a 0x26d400086fb00a2) (w 0x9f205ac0190006 0x2244b640cf845a 0x28a46f040ed919e 0x3e65df88ce81e3))) (w 0x4bc4b48b8d01f5 0x231a07dcffb026a 0x205c6bc4101977e 0x83c25312da))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14362550358),(1,1761333),(2,207993875794555023565875363844),(3,8117504253867792375965),(4,231),(5,14631420108),(6,118209849221161),(7,9335137989765051621417),(8,132506251944093),(9,6789194543930004275240),(10,9683530061420486110305043533878771789551070552086),(12,1080987069294280757),(13,279800745708589962037226102809),(14,10330613544186575724551),(15,1012719580152844824450391343129),(16,9298167925025503092800),(17,4362502177),(19,1008893188150665249),(20,373889325706566921832274010120),(22,12415664152),(23,309514328707733704326712074248),(25,37782510860099373970464793),(26,326708294948631376454746205191676940558376),(28,876630),(29,1080987618580562077),(30,170159960956085299226614961939580748898329),(31,3925312291963820732886496538083335138504343577),(32,12987070831176628543513),(33,68010121106633660036661350),(34,864778000343506977),(35,4612122911576070422557),(36,69520245219347186190434345),(37,15101239489),(38,9445602261633114284072),(39,1761433),(40,16980295766),(41,16912449632),(42,8855473081711909396633),(44,2109625638609076273486720625967111),(45,1393949039022783080082935678998334118507577375),(47,121510330744989),(48,72543445239108800254869556),(50,255044968012293730546609291281),(52,29319919442339125835145233),(53,1260136399559269739350661612962205154983272473),(54,1080944184649654312),(55,7969925795479465107591),(56,623991300856338407472222347289),(57,106115557081140),(58,110510113611816),(59,1008889889078911009),(60,123709689569425),(62,8744801627218558124072),(63,8322211925),(64,110510113595432),(65,1974312),(66,110511590154385),(67,959353042561540209),(68,1581209),(70,34155991790795351010910216),(71,21925022533379590292305693411184837094980707196968),(73,15033172021),(74,1878069767647240212),(75,18777272484797311280757845317650685960),(76,10469416988),(77,126458199769116),(78,71334740884036637108084869),(79,7564070381167729320071),(81,16175079637),(82,13422485576),(83,37783101119880935657177108),(84,972894630990553235),(86,14020088499305101885472),(87,17181122644),(88,569516498223827232139013169177),(89,9798992004),(90,72543814020837646317035549),(91,1769512),(93,106390084321065883868045337),(94,257515709381291299040158490644),(95,16107044951),(96,3925312291963820732886496538083328540830539796),(97,210471871973069588414983249937),(98,17247813696),(99,671110017394835484),(100,695760084589329389408634708000),(102,16107970779),(103,2213848002167532888069),(105,1135024217777578132),(107,29319661219451688064376857),(108,106115624272032),(109,87421308928086),(110,12544222867120810532889),(111,8302025743848468373649),(112,968391030826483764),(114,144295842390971137499199812168315419279364),(116,8486461622547485261848),(117,871579306721355262474341589084),(118,138546787123224),(120,118760745697344),(122,15101255720),(124,138551954997272),(125,479136350120297423144406333217442051055620),(126,391859900852183065),(127,279805582297411222430007156758),(128,126457326911512),(129,2072628),(130,210471871973069588413909467153),(131,138546787188800),(132,86321663205428),(133,118206560108584),(134,117107988783156),(136,1153027619828244625),(138,3579091736499086163988),(140,118761551241268),(141,106115556081704),(143,3925101313739088707826740191277312349703446546),(144,118211795263540),(145,106692315703894354199748633),(147,34714767393885434938667962935482419152891448508460),(148,106390084249001693230407705),(155,279796514173050877211459133460),(156,25994340227052891329839108),(157,11073388584),(158,10268893316),(159,12013690932),(162,9298239993615932465245),(163,8117540287060240441492),(164,4612194978516762591264),(165,76171182108823142735511582),(168,9298194957618987671645),(174,1769665),(176,27808430090392116425596936),(178,1531277205459083284),(181,132505513148480),(182,29233155155864110894540176063082547909818365239321),(183,1153045214026973256),(184,583971066908357633179257087531747725533209),(185,117661972095060),(186,17614360255191490793514664174337335317),(188,1535796198114762781),(190,33853944744784538091667500),(191,1761473),(192,279805582297348167637781389332),(193,766332336755270813637879150343337116718851044698197581849),(194,2097192),(195,4169401061503622676497),(199,8560118009300698333224),(201,9445746396616224645265),(202,68010157743385838343037070),(203,2292184663456046260846266169851921),(205,7822122132365992763416),(207,279794096136858633875023380488),(208,11419163613187714893413382348960883793238262276121),(210,16175145000),(218,1581096),(220,111225344855152483705151561),(221,106114751782952),(227,5111761493001711203637071094784040),(228,2535558721303479603190447170854920),(229,15638011944),(230,37783101264007120459997213),(231,12616892456),(232,1515560),(233,828752501658509364),(235,2072796),(237,10330568523584068886553),(238,12953526312),(239,37781330178395118065844232),(240,14610384314609596538926),(251,12415565864),(260,18777455026484348793042802607000789000),(261,131948912115776),(262,11745419304),(263,1878069770600488980),(265,1908776),(268,1013398437380734992),(275,4612122914324513988633),(281,1135023664799686749),(283,11208286248),(284,8560118009300832780328),(285,126456722808896),(286,1035923583015108649),(287,774709854475821097),(288,7084346957107567919145),(289,12953575476),(291,8855234388183684874281),(292,6845628440),(296,12987070831177366765599),(297,138553028739144),(299,14496768040),(300,8560118003803140194344),(301,1085495067840979108),(302,119311306506312),(304,15034138720),(305,8560307171478016008233),(306,117108659953811),(308,126457260597391),(309,119302783664200),(311,869298094524858513),(312,7379409281793667956759),(313,14497021992),(317,101166613708840),(320,15101239348),(324,3910993502291873857566),(327,972864941223780500),(328,12953370774),(330,12483674284),(331,69521204328430284141543454),(335,12751790132),(343,2292174755704676234238833057022001),(347,315064314002607821380125430170275106600883566837833745),(349,15033172055),(350,101165002293288),(352,41875347296860095916383170774340517929),(354,14497095732),(355,529902414494705247877689942041),(357,65289927318509558187573380),(359,3925366737142528083040649903252762928315883545),(360,14295834664),(361,8117526769662610022441),(362,828749752677990440),(368,17181376552),(377,70124671235668553455927336),(383,57733181584610906826932264),(386,12987016787980898770969),(387,846779546632224820),(390,7859020120265487065128),(392,1466420),(395,500914421603254818385349629581941365145630),(398,8782540869556344792471200375939080),(400,34155733486817281222803473),(404,983009018693486852242999001106),(405,16979255381),(407,846777896961998900),(408,828760198978109492),(409,101165137297460),(413,1013428677709635731),(417,124257968726189),(425,131955824976004),(428,1515572),(429,1080981019094589574),(437,104465953792135),(439,117110941655092),(440,138546787024920),(449,1974425),(450,5111711971772292256281481385705525),(451,31133418915280303409061913),(454,12987070831177568067609),(471,14020088508101261893661),(475,103916399468596),(476,1080950232232017972),(504,12819202207),(506,689132665597231156),(520,117108525670452),(524,4612122919274396745760),(527,14227767320),(531,9445858998153123594415),(536,1974324),(537,1459212463857246212),(538,12751913012),(540,16174932158),(542,8117540287063193264261),(546,12617556020),(558,37782068079683264107937804),(560,12617809972),(563,828749752678121524),(565,11007066164),(566,17181769780),(567,2150098845719631791801134525636612),(568,1035945575865442438),(570,138554035372056),(571,12953239604),(579,139100905914420),(580,101166613708852),(581,101166815035444),(582,1843401),(583,828760197904244788),(587,1022420481855488052),(589,47834460495901),(592,8560172056894273388596),(597,15053020595190753755202),(604,11806479192864883712025),(606,101166680875060),(607,828760198508224564),(611,277323052425788736680382013444),(619,117108995498036),(620,15570837556),(624,10268745780),(636,5608481308422950846488),(649,132506319429833),(666,139104395894989),(668,3136216737647471829014),(670,279803768797938268057018507284),(677,959367887646138420),(686,101166211055668),(695,15571025972),(697,68725181423645),(698,869295895099056180),(699,1080985420899664029),(707,117660697698390),(720,1139537163924963430),(722,34154552751087973879250964),(744,279808000370424893023302664236),(763,1135030266232471708),(776,4612122919273994256444),(827,8560212598639050236040),(834,9298240004618700071108),(865,954846144130785364),(920,20771337609743357579739415999789916185),(924,1581206),(963,3394583733124747935764),(972,279796513545776008663348224020),(975,34154847921514998585786385),(980,279805884528888644087987830792),(994,19647258394216945212899348),(996,3514649),(997,3547417),(999,3514653),(1000,3547421),(1002,29319845655362830996938769),(1017,3449113),(1018,1843353),(1021,1153054009516957872),(1033,3547457),(1050,13023730101353877544982),(1057,89464679944432381115809817),(1066,14497161400),(1069,3383655),(1075,963850593599782998),(1078,3481969),(1087,17181663391),(1088,123709353615517),(1104,900799093062967305),(1129,8560307180278673342613),(1163,563003284097843229),(1165,4612194975767178092576),(1193,29319919527907518755242016),(1204,15089828501747556081668),(1208,126457259679816),(1212,140753059455177),(1216,9445872506201682968733),(1217,126458064986196),(1222,106389641527147772022104089),(1241,96718677692073663508422681),(1250,562996687027806228),(1253,864777999537676313),(1254,990910679572783237),(1258,19647332181193240051105812),(1259,2892057),(1262,10330568516987066195975),(1267,3416445),(1268,37783101264009320020279328),(1277,235299515310100),(1280,15101141176),(1283,26297272793355832021737497),(1285,12819341489),(1293,977386677893398592),(1295,119302649348120),(1303,16980443352),(1307,101167016435862),(1308,3416405),(1310,128103305773080),(1313,3514721),(1315,279803768797938281253037219872),(1316,106390084321065883868069917),(1323,1927576378803617824),(1337,1873550777474744352),(1344,3416373),(1351,1878069769794723860),(1353,1564844),(1357,3514709),(1359,16980443320),(1365,703187724824897537175839735820),(1368,257506036793989633953746829320),(1370,4612100396326712680473),(1388,141301471936576),(1393,16980312257),(1404,3449161),(1406,309514328670786163637647212552),(1410,257520848090832965900827885576),(1412,257520848090832965900962103304),(1421,3449129),(1429,6973432263148254756896),(1430,4612122918174146920480),(1439,126458870366295),(1450,17181917377),(1451,126454441107486),(1458,12987016787981905764384),(1462,257515709381291294091886379016),(1469,138553901154391),(1470,1035942826683719814),(1477,562996686692261913),(1478,1787965337157812228),(1491,12987070831176427577376),(1492,1080990367828746281),(1497,229254349103124),(1501,3579082728199984250900),(1503,1646745),(1506,14610298737421724516418),(1510,62870046294216368882516103),(1514,279807093712985204193264795680),(1517,17247993968),(1524,2292152471877090238220027570757657),(1528,279803768023161519357078741012),(1546,8597155632980245651604),(1552,10330568530181138620436),(1567,16980385985),(1571,8707908157214960156809),(1575,99139185693982980500168729),(1592,828758549442322582),(1600,17181843640),(1602,954848893111279751),(1610,9298059818841827450941),(1618,10330361346456203501573),(1620,11806425149670160670752),(1621,1657386792460812336),(1627,3579091739247865233428),(1637,2072769),(1643,10330505466592283009046),(1644,869283249304879120),(1657,17181917343),(1678,257515709381282286892631638024),(1687,118209849475231),(1690,472943571497199703477906046984),(1692,12987070831177568526368),(1697,11806425149670160539665),(1708,1974465),(1723,132506319429828),(1724,14497095864),(1725,15101255864),(1739,84627943648308485461057558),(1741,1974456),(1745,25691887514808089223266312),(1757,9445602261633114284177),(1759,14295834808),(1762,14430052536),(1763,1153027619828261021),(1764,140749837844652),(1767,15571099832),(1774,3578961113414436593686),(1775,12544222866020157857817),(1776,17181638857),(1791,7464206540028564911541265600159783),(1792,12544348980005004877844),(1799,17181614281),(1811,169334790389813),(1818,132504910110884),(1828,15435751491),(1833,12986944727638752878617),(1868,131957436235919),(1872,11946680473),(1873,1022438075987951764),(1875,990909030104375492),(1877,127557644656833),(1879,16174981321),(1880,15570837688),(1894,119302783664152),(1896,237502900961340),(1903,111225344864159682557190192),(1919,262470492295739760873408970758),(1920,574473699433001609407595872390),(1925,1843415),(1928,900804042945888286),(1935,4612122914324849532953),(1940,1085491220019667089),(1968,8597191663976556691608),(2012,126454038454296),(2018,119861063303365),(2033,17181712585),(2037,140753663336649),(2046,7674566190327676338225),(2052,15089733919008555704326),(2058,9445746396615687774353)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2613620 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x41c0788ccb1435 0x26aa078c07f08e6 0x72c0e882d1153e 0x32ac72480fa820f) (w 0x290c193816904ce 0x204454087f310da 0x1f14405880d101e 0x33c07782e91952)) (q (w 0x383c4d440fb873e 0x3c407d807f17b6 0x3c603f81070012 0x1d7c51780af1479) (w 0x3c42398a1f01f2 0x21444e40af80fe 0x2b8c022c0451172 0x7d40f98a1f01da))) (q (q (w 0x11cc03f80af03de 0x22e2042c0b50032 0x2be3408bbf1d56 0x372076cad90e31) (w 0xb4407640f182f2 0xfa076c1cb03a2 0x4ac39c895912ce 0x2543e1884f02c6)) (q (w 0x11cc10580f101da 0xb444d2403f81de 0x131c1be828901f6 0x2e414e80170c06) (w 0x10455581a70572 0x12e40ed81690c2a 0x202c3e1884f0f9e 0x3c7c04a89fb122e)))) (q (q (q (w 0x11cc00480ef007e 0x40200bc5cb075a 0x5c01fc0090e16 0x5e04280b50032) (w 0xb402283e901b1 0x7640f781f503e6 0xc04d8019002e 0x5e00182610012)) (q (w 0x1f0c6cb812b0e71 0x267c2e782e11766 0x25842c3877f0096 0xc0288991136e) (w 0x30fc11d401981de 0x116306800900a6 0x2160e8859704e5 0x2438585731345))) (q (q (w 0x2411d80450096 0x230a00cc0170032 0x25638580458002 0x64124809b8006) (w 0x2d638582488033 0x2e64e3870b1369 0x14c2cb8573133d 0x3b6306800300a2)) (q (w 0xe7c07685a5016d 0x268a076c1ed01de 0x126c3858009010a 0x3b4077839f026e) (w 0x2e400480ed12e2 0x6400b80090006 0x143c71382b68033 0x202c4f38a81101a))))) (q (q (q (q (w 0x243fa88c68173 0xc022870b01db 0x5c2468019002e 0x1444db40178132) (w 0x27242f781d68033 0x6400b870b0012 0x1c0c34240998006 0x166421d84a31d4e)) (q (w 0xe4c07187c481df 0x3e621e82d281e3 0x168207dc00916f5 0x1fc4d580090e16) (w 0x26604c80030032 0x40600181b512c1 0x1c2c00481b512c9 0x47401a41018202))) (q (q (w 0x20403a80b2806b 0x3c0422d85768103 0x2a404080ef093e 0x16640e580090876) (w 0x21b405683168153 0x350c405880f13ce 0xb52077c1fb05da 0x1b4186810781b6)) (q (w 0x240413280ef114a 0x27a432f89b112ee 0x26440e881fb0742 0x2640808009135e) (w 0x60a077c003002e 0x25dc2a680ef0c02 0x27a400489af1362 0x2641d080031322)))) (q (q (q (w 0x23a077c10103f6 0x41c036837b023a 0xb940e882650512 0x8044d9840b0572) (w 0x60c42c89011026 0x61c20c8619114a 0x264428589e901de 0x244bb89b1135e)) (q (w 0x2641d0854d002e 0x23e001810103f6 0x20344b487f30039 0x1e7c6a180f32012) (w 0xb540a980b2803b 0x74454806d061a 0x27a425581d104ca 0x25fc4e18995120a))) (q (q (w 0x2641d080170012 0x180c2ff810103f6 0x23c385808f0c0a 0x8040368034803b) (w 0x744132827b05aa 0x540958133120a 0x25fc4e189951152 0x52404780170012)) (q (w 0x7ec00e8419030e 0x1c2c04c81010742 0x5c00180a9011e 0x5604980990e5a) (w 0xc00ec0bf1369 0x65a00ac015006b 0x1adc452860102ea 0x371c3ad81111202)))))) (q (q (q (q (q (w 0x5c4f4876b07d2 0x26bc4c885870cc2 0x2644bb89b10012 0x10ac1a1406d8006) (w 0x1bf416482471a3a 0x1d6c08884150256 0x1dac1f4873916aa 0x198403380170726)) (q (w 0x26bc4c885870a16 0x122047c0030012 0x80c1f3803718e2 0x4ac03589010272) (w 0x1ea45b680e70b76 0x33c4f4806d017a 0x142c3308017011e 0x26bc4c8858700ce))) (q (q (w 0x2644bb89b10012 0x27a421940498006 0x40245c6881b03c2 0x2c2407980e708aa) (w 0x1534024853d160a 0x19c04689b112ee 0x26bc4c8850b0cc2 0x12604c80030012)) (q (w 0x2404452876b1b75 0x161c02481e503f2 0x2b2024c003002e 0x60401e831d111a) (w 0x25841d081fb05d2 0x2644c880670092 0x26bc33089b112ee 0x215201ec0030012)))) (q (q (q (w 0x12600185990b0e 0x34c07181fb014d 0x1244b080f90bda 0x5c001803d0b32) (w 0x371a01ec0990e5a 0x35c48280c506be 0x5c00489650a16 0x291a024c009132a)) (q (w 0xe840fd8be9012e 0x244ca80670092 0x80c06c40498132 0x1b61af806b87ce) (w 0x203425587f3003d 0xe840fd8ca90292 0xf43858048803f 0x3146f04049802a))) (q (q (w 0x180c00f808d8b32 0x244e1897f0bfe 0x254c2db80f8803f 0x2341d081fb05d2) (w 0x1243858599003e 0x5404c8017007a 0x22c200ac0350126 0x3ee200fc8b900d6)) (q (w 0x166c00180450012 0x95c463403d802a 0x54022870b0012 0x7a024c03d0006) (w 0x7e45c860506be 0x192035c06d1171 0x444448806583d2 0x22e400488c7005a))))) (q (q (q (q (w 0xb403588b0805b 0x22fc45c876b003e 0x541308045002e 0x23da00fc0490006) (w 0x2272016c089051e 0xb4302808700ca 0x7c044811312ba 0x98402280170492)) (q (w 0x12401e8003002a 0x231c3028296803f 0x21c454402d8012 0x3a44ca802d00d2) (w 0xe840d18009118e 0x7c04c80450136 0xf400a800304c2 0x2bc00fc0170092))) (q (q (w 0x1bc03b402d802a 0x34c071835b014e 0x10ec07c85770bda 0xb45df85990e5a) (w 0x26400b8049003e 0xc05f8044803f 0x21400ac015003e 0xb60258960803f)) (q (w 0xf6004804b12c9 0x23dc44e89cb0411 0x12c3b488810326 0x178c2cb806708a2) (w 0x12c4ae403d807a 0x5c001802d007a 0x2400f8ba9002a 0x21b46ff8842805b)))) (q (q (q (w 0x203440780b91636 0x64c452850f1a86 0xc4d789910ed2 0x5400b85970bc6) (w 0xba41d080091752 0xf600f8099005a 0x38c57c8c4f0ad5 0x143c6a1879f101a)) (q (w 0xfc4388836a8093 0x2840038263179a 0x2c7e287030c62 0x2ac0ca804300f2) (w 0x54c02488a901be 0x6c0598905040a 0xcec2f18995139a 0x2ea400a80170b2e))) (q (q (w 0x26401683a10012 0xf4385803d003e 0x231c0748146800f 0x11438581a30012) (w 0x178c2cb8003000e 0x2a2003c017002a 0x26439680170006 0x165c00380f9000e)) (q (w 0xd400b80150bc6 0x5602a8ea0800f 0x35e200fc0b50089 0x56c2d189610b0e) (w 0x2592016c0070006 0xb4385800902ba 0x1c001815b0b46 0x26b2016c003003e))))))) (q (q (q (q (q (q (w 0x1c44dc403d858e 0x24001803d0e16 0xb4021c0070e5a 0x7fc00a40498132) (w 0x18440048605120a 0x268c46389950a16 0xe8400380170012 0x1141308099005a)) (q (w 0x25200ac0030092 0x5600a80030092 0xc2c381cb1d61 0xe4c10b826e805b) (w 0xb41908227114a 0x258407b85c30b0e 0x5c00189ad133e 0xb600a80070132))) (q (q (w 0x134088884f01d5 0x3740ee80c51472 0x240a889a312ca 0x1c39680170e16) (w 0x260a024c02d0132 0xd7c137404b8012 0x244b288a919b2 0xe4c4278e530e16)) (q (w 0x170c1138a390642 0x12402580f701ba 0xb40038099002e 0x7c004802d167e) (w 0x7e04c80430006 0x5400f803f0089 0xea00ac0350006 0x5c00189610b0e)))) (q (q (q (w 0xd7c01d401f802a 0x7c385800912ca 0x373a00fc017002a 0xb600a821303a2) (w 0x16dc45280792029 0x2ad40618769019a 0x5c001899f1322 0x26400f83a1000e)) (q (w 0x18b201ac015005a 0x6c45480790432 0x30c2db8769019a 0x244d189950162) (w 0xd438583a107fe 0x26400a8007002e 0x52003c02d003e 0x114385800701da))) (q (q (w 0x5424680070006 0x20c003c003003a 0x1c001816a802b 0x19c0fd81de802f) (w 0x3f147518d76803b 0x21fc1fd84390016 0x16ec0d089010ece 0x7407185b70b8e)) (q (w 0x19c0e489771362 0x1d9c7f589910cc6 0x244d78007133e 0xc00c8015002e) (w 0x2743568384803f 0xdc29480a110ce 0x80409c800b00be 0x21fc1fd82650872))))) (q (q (q (q (w 0x1d9c0288977037a 0x48a016c003000e 0xb4480811f08de 0x3243ea8cd7114a) (w 0x38c07381c9003e 0x33c01988e3003a 0x3fac4c8866300ce 0x25dc00381fb0ece)) (q (w 0x267c00489af1362 0x5c1d083ff002a 0x26b200ec0030032 0x1c4cf801d0146) (w 0x3dc082401d8006 0x17ec26d8d76803f 0x21fc0088f290dfa 0x368a016c77b19e6))) (q (q (w 0x2294016890103c6 0x1440038067003e 0xf41d0801501ee 0x6400e854d002e) (w 0xf43bd816f0006 0x6400e854d002e 0x1a00bc0070006 0x1c2c00b401d9ab2)) (q (w 0x76004801d12ca 0x7e0058fc51aed 0x17bc4c083cf001d 0x3e00386a30ee6) (w 0x11c411f807b0939 0x27c71a84370602 0x10e443f800b0ff6 0x54004800307f6)))) (q (q (q (w 0x1c29787670d0e 0x38c02f8ea28067 0x8a40178afd11ce 0x3f1429a825b1392) (w 0x10e443f800b003e 0x1d9c4bf801d07f6 0x7e00480070cf6 0x239c007805b1391)) (q (w 0x7c48281331bba 0x19c00b80070da2 0x25fc00e81fb002a 0x244d180091386) (w 0x26e2007c0170e16 0x1c00489a30146 0x3e00b870b001e 0x281a00fc5cf02c1))) (q (q (w 0x239c008890503c6 0xe8400380091372 0x5c03f801f1e3e 0x5400e8067001e) (w 0x2652007c0170e16 0xbe00489a31d5e 0x90201ac5ff0831 0x1a9415186fd084e)) (q (w 0xcc3fd8e350a26 0x148400e83ff002a 0x21fc1fd84390016 0xba019c0070ece) (w 0x5c003800f0e16 0xb4450801e805f 0x1c4c9801111be 0xcac2a6800f002a)))))) (q (q (q (q (q (w 0x7400b807f1e3e 0xac2724011805e 0x10dc2fb82a3047e 0x1a9401987fb1c6a) (w 0x44343852112f2 0xfec43f84390016 0x5c195854d002a 0x2e0038767005e)) (q (w 0x23f413881e30a71 0x4603f83a102b6 0x56c0138a071205 0x3f8c03f8f1f0742) (w 0xbc3b3800b0022 0x7400b8007001e 0x241c188c68017 0x114385800b000e))) (q (q (w 0x3ff2001c0030016 0x1e36c86db09fa 0x2e001859b0231 0x484006c00d0595) (w 0x162405b831106b2 0x3ec00c400f8006 0x3e0018103001e 0xcc2008c4970c75)) (q (w 0x56001813f021a 0x32944ee80e50181 0x5e0f7838d060a 0x8e412c8a0b06d5) (w 0x76001823703ee 0xc4447180e111b1 0x734457401f8006 0x20d45244027919a)))) (q (q (q (w 0x5400e80b28057 0xc442a5813b039e 0x10c200ac00306b2 0x3405b402d8006) (w 0x152c2a68ecd008a 0xbe00183590622 0x264200ac2130029 0xd64188825d001a)) (q (w 0xa7c05940338006 0x30545498543006f 0x152c26b8411097a 0xc2b783590622) (w 0xd64188800c8077 0x734471403d8006 0x3c01d803d136a 0x540168dbf0066))) (q (q (w 0xc1ac83110a96 0xccc1148028807f 0x604071846b0053 0x16244d789b505d2) (w 0x245d48023007e 0xb46df803300ce 0x541ac83110a96 0x258201fc003005e)) (q (w 0x152c00a803d058a 0xc01f83590622 0x4ac0f7802a807b 0x25841b78477003e) (w 0xfc01e8589136a 0x152c007802f0066 0xb46df80150622 0x5a00fc00306b2))))) (q (q (q (q (w 0x203440887f31486 0x265c64a88df1952 0x1cb445f896f1336 0x28dc0a68036802f) (w 0xc1ac831107f6 0x271c1c3890a8057 0x35c02388d0805f 0xac01782e90a16)) (q (w 0x2401d8017004e 0x7c00a83110a96 0x2c1ac802d1b7e 0xce001800f0046) (w 0x1740ac80d10009 0x1f14558829f00ae 0x4ac1c9802b1526 0x12f41148333065e))) (q (q (w 0xba40d184d70822 0x287c4b7899b002e 0x2ea4188854b0a9a 0x7c2b68009002a) (w 0x2c1ac802d1b7e 0xc019800f0046 0x4ac07f88b0800b 0x9c20883330056)) (q (w 0x152c00488cd118e 0xb400f80150622 0x3c011800b06b2 0xa200bc003000a) (w 0xc1ac84d70822 0x9c01588d0804f 0xba428580d7008e 0x1400b8067017e)))) (q (q (q (w 0xc442a5800f0046 0x7c00480151752 0xc1ac802d1b7e 0xd646df80a4800b) (w 0xac47b40178006 0x9e0048965070e 0x290c06b80bb11a1 0x9b401787e90a16)) (q (w 0x11ac125814d0452 0xa7c03083490166 0x9c1b7824308ee 0x1400b80b500ce) (w 0x36fc5d4801f0ada 0x2c004800f005a 0x541ac83110a96 0x162400640058006))) (q (q (w 0x2e00183590622 0x2c002828104c1 0xd64188854b002a 0x1f400840058006) (w 0xc09d818f054a 0x7943e481708017 0xc1db8306801b 0x12541dc84a0801f)) (q (w 0x46001813b00ea 0x2c12c82c30529 0x4ec0078011031e 0x1fc00c400f8006) (w 0xb3c4eb816c8023 0x56c306800d1022 0x7ec2e1891b05d2 0x16dc0eb8020801b)))))))) (q (q (q (q (q (q (q (w 0x5e001832e802b 0x118200cc0030621 0xc21a401f8006 0x9e00184668043) (w 0x1ca014c0030889 0xc236402f8006 0xde00184868067 0x123a01dc0030915)) (q (w 0xc25e403d8006 0x10e00184be807f 0x1382023c00309b1 0xc78840498006) (w 0x14600184f8809b 0xcca02ac0030205 0xc2ae40578006 0x176001837080b7))) (q (q (w 0x42202fc003018d 0xc1fa40658006 0x1ae001857480d3 0xee2036c00306b1) (w 0xc09d406f8006 0x186001806080e3 0x1222011c0030045 0xc0e940738006)) (q (w 0x1de00181ce80eb 0x42a03cc0030579 0xc08d407b8006 0x1f63bd81848007) (w 0x21600285a3016d 0x230403481a50039 0x1dc03880051352 0xca034c1d100f2)))) (q (q (q (w 0x2ca019c21317b6 0x744038804900ea 0x1d44e2805080eb 0x1c40348213003a) (w 0x74403c80e300ee 0x20c4d440518066 0xca45e24069800a 0x242c2d481c10312)) (q (w 0x34bc5d384ff034e 0x266c3e880411a72 0x23b476887c3109e 0x1bc0a2820f1b8a) (w 0x1404189bf130e 0x38c03b83930032 0x1cb401181d100f2 0x1ec019806900a2))) (q (q (w 0x10607a856d0072 0x117426282a102f9 0x4a444588ed0e6e 0x213c54d800f0c06) (w 0x2dc1098085022a 0x5141078165006a 0x20c4df8987136a 0x38c03b8393000a)) (q (w 0x1cb401181d100f2 0xcc034805102b6 0x194059400f8082 0x74403c80190086) (w 0x1bc4e288ec806b 0x3c109807d003a 0x1dc038803300d2 0x3e0e8807901c6))))) (q (q (q (q (w 0x3c04181b512d5 0x191c22782ae801f 0x62c34d85d11dbe 0x69c1d78737031a) (w 0x1f444f3885b10da 0x213c426885311fe 0x8cc5248d2f10b2 0x92c10680371356)) (q (w 0x84c13582f30cbe 0x268c02f89a1016e 0x2400c800512e6 0x38c03b839300e2) (w 0x8c00781d100f2 0x1ec01a856d0072 0x10601282fe8067 0x3bfc32086990371))) (q (q (w 0x377c0c681890856 0x1f4451c886d034e 0x16442c884f10a6 0x1714285865f131a) (w 0x94c4e488ef0296 0xe4c004847500a6 0xe4011807901c6 0xcc03d80350ada)) (q (w 0xbcc1068037016e 0x1dc00c81d100e2 0x14600786d10426 0x22fc107850b14e5) (w 0x101a02cc8c50336 0x9440c581c3055e 0x25bc46f88fd034e 0x4a469c8b650a06)))) (q (q (q (w 0x3b44405884f0fa2 0x17e2e1820f0292 0x22c1348b7d0195 0x282c0058583004a) (w 0x1dc004802100e6 0x234c381807b00ea 0x140e880791b8a 0x1a032c0710426)) (q (w 0x1adc74c88a70d32 0x943ae80630c82 0xd4c1a381670062 0x2a3c43480650256) (w 0x197c76880910f96 0x26e44c985cf08ba 0x14402c805f11ca 0x234c37e8d2f0442))) (q (q (w 0xcc1098dc505e6 0x1c40048019000a 0x1e407180770726 0xffc00786d103a2) (w 0x1d42b680390046 0x1e07a807b006a 0x1c400582b3188d 0x19da005c07703a2)) (q (w 0xc3c0e384ad08e2 0x268a012c18f0062 0x1c004800502e6 0xc400380108063) (w 0x18404080248063 0x2c13d8a9301aa 0x1b4403c8009010a 0x1cb400383ff001e)))))) (q (q (q (q (q (w 0x7403a80b70062 0x1c410982f3041a 0x373c00c807703a2 0xd4a003c1d10426) (w 0x83401d83490082 0x25b2005c1d10032 0x236400580371716 0x1d401a88b912be)) (q (w 0x1c4002807b0006 0x1dc1c981d100f2 0x2e003800f0da2 0x83400986c30521) (w 0x144af802f0376 0x74403c807700e2 0x3f446c400f800e 0x258403a80351172))) (q (q (w 0x3c1098003003a 0x1dc1c980070016 0xd4c02b400380e2 0x2682003c019007a) (w 0x1c07181811af6 0x37144c7802d1352 0x144d1806d083e 0x2332005c0030012)) (q (w 0x3202007c02d009e 0x274a009c06d17b6 0x266a009c01300aa 0xb44c389bf0e62) (w 0x15b401c80030026 0x3c0368dc50016 0x8f401f8c848027 0x16c00ec03b07e2)))) (q (q (q (w 0x140aa80270042 0x9603680030012 0x4c0128d9b1215 0x3c2c036800f02b6) (w 0x2cb451c8e00801f 0x142c5ea861b109e 0x13c46288bf0b86 0x2c011805500ba)) (q (w 0x240018ba905d2 0x1b4400380e31b8a 0x2672009c06d001e 0x2402989c90302) (w 0x1c0718dc50006 0xb6036800f0da2 0x342108bf112dd 0x1f241eb8a56805f))) (q (q (w 0x19c12581690692 0xb401789930f32 0x8c00c801300aa 0x3714005856d0072) (w 0x1c071800305d2 0x2e036800f0da2 0x240c482818111f9 0x2c009815b004a)) (q (w 0x38c6e280030012 0x1b400786d1000e 0x5a005c06d1af6 0x170c65b80e31656) (w 0x1814036841f00fe 0x8c00c800504c2 0x3ee2007c00b008a 0x24022800f0fea))))) (q (q (q (q (w 0x21b4093400f8016 0xf6439783a513ce 0x1f143e187c707b6 0x4cc61089d50f0e) (w 0x1b46cd89b48027 0x271a012c00b0e16 0x1b400480251b36 0x2c025899e804b)) (q (w 0x8a400f402d800a 0xd3200fcab10726 0x8c00c80211a6a 0x244d7866105d2) (w 0x26b4500899100ce 0xe40088977001a 0x2c036802d004a 0x67a017c00f0006))) (q (q (w 0x19c017812b003e 0x19844d68a011322 0xe44bb89af001a 0x1b400780230012) (w 0x44001802505d2 0x1c2c00fc00b005a 0x38c1c98016805f 0x2ea44ca80130036)) (q (w 0x270c00689b91402 0x4400f802f12fe 0x9436882e9005a 0x2400c800f00da) (w 0x3600580230006 0x841a6801d004d 0xc0048019000a 0x10c160400f80da)))) (q (q (q (w 0x3c401e40118052 0x4ac06d80138052 0x1144808001001e 0x3400580230032) (w 0x1b4001802505d2 0x53400980b28003 0x2e007812b02a6 0x142c007c0e31775)) (q (w 0xaec02680570b86 0x1245df87f5027a 0x1b400680231162 0xb4000807f004a) (w 0xfec0a980108027 0x2400c8a370056 0xcac03683ff0006 0x460098001005a))) (q (q (w 0x4006800916ad 0x1b4008815b0016 0x64011802505d2 0x79400740018006) (w 0x25ac00388f70a16 0x34bc00a89631172 0x25746bd804f1b36 0x1b400c89611b8a)) (q (w 0x1c2c000800512be 0x6004800112ca 0x3d840ae400382fe 0x2240028003008e) (w 0x1dfc6e440038002 0x400c806d00d6 0x6 0x0))))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h44 h59 h64 h81 h91 h111 h114 h122 h124 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u60 := (R u124 Z3052 124)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2613620 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3570,(R u1 Z6 1),(R u1 Z6 1)⟩,Z805,(R Z1627 u28 28),Z2386⟩,⟨⟨Z183,Z3873,Z183,Z183⟩,(R u21 Z1044 21),(R Z1843 u44 44),(R u124 (R u114 Z2687 114) 124)⟩,⟨⟨Z484,Z3971,Z484,Z484⟩,Z1224,Z2017,(R u121 Z2941 121)⟩,⟨⟨Z614,Z4090,Z614,Z614⟩,(R u85 Z1475 85),(R (R Z2221 u111 111) u123 123),Z3317⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3654,(R u1 Z45 1),(R u1 Z45 1)⟩,Z826,(R u37 (R u1 Z1672 1) 37),Z2475⟩,⟨⟨Z288,Z3906,Z288,Z288⟩,(R u21 Z1086 21),Z1869,(R Z2778 u50 50)⟩,⟨⟨Z505,Z4006,Z505,Z505⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2049,(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨(R Z670 u69 69),Z4115,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1513,(R u124 Z2269 124),Z3342⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3715,(R u65 Z115 65),(R u65 Z115 65)⟩,Z926,(R u114 Z1755 114),(R (R u114 Z2593 114) u122 122)⟩,⟨⟨Z386,Z3929,Z386,Z386⟩,(R u21 Z1143 21),(R u37 Z1906 37),Z2839⟩,⟨⟨Z543,Z4035,Z543,Z543⟩,(R u91 Z1375 91),(R u121 Z2096 121),Z3194⟩,⟨⟨Z737,Z4139,Z737,Z737⟩,Z1539,Z2340,Z3432⟩⟩,⟨⟨⟨Z158,Z3813,Z158,Z158⟩,(R Z985 u81 81),Z1801,Z2654⟩,⟨⟨Z455,Z3950,Z455,Z455⟩,Z1193,(R u101 Z1939 101),(R Z2885 u64 64)⟩,⟨⟨(R Z587 u44 44),Z4069,(R Z587 u44 44),(R Z587 u44 44)⟩,(R u91 Z1428 91),Z2154,(R u127 Z3292 127)⟩,⟨Z782,Z1582,Z2367,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,(R u65 Z21 65),(R u65 Z21 65)⟩,Z809,(R (R Z1631 u28 28) u64 64),(R Z2403 u63 63)⟩,⟨⟨Z187,Z3877,Z187,Z187⟩,(R u21 (R Z1059 u5 5) 21),Z1848,(R u124 Z2691 124)⟩,⟨⟨Z491,Z3976,Z491,Z491⟩,Z1229,Z2025,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z619,Z4096,Z619,Z619⟩,(R u85 Z1484 85),(R u124 Z2252 124),Z3322⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3661,(R u65 Z65 65),(R u65 Z65 65)⟩,Z883,(R u101 (R u65 Z1704 65) 101),(R Z2483 u111 111)⟩,⟨⟨(R Z298 u69 69),Z3911,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1106 85),(R u37 Z1885 37),Z2793⟩,⟨⟨Z510,Z4019,Z510,Z510⟩,Z1325,Z2053,(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z697,Z4120,Z697,Z697⟩,Z1517,(R u37 Z2291 37),Z3376⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3755,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z930 u81 81),Z1760,Z2626⟩,⟨⟨Z402,Z3934,Z402,Z402⟩,(R u85 Z1159 85),(R u37 Z1910 37),(R u127 Z2850 127)⟩,⟨⟨Z547,Z4039,Z547,Z547⟩,(R (R u91 Z1389 91) u123 123),(R u121 Z2109 121),(R Z3207 u122 122)⟩,⟨⟨Z749,Z4152,Z749,Z749⟩,Z1543,Z2344,Z3437⟩⟩,⟨⟨⟨Z164,Z3827,Z164,Z164⟩,(R Z1010 u28 28),Z1811,(R u114 Z2674 114)⟩,⟨⟨Z463,Z3955,Z463,Z463⟩,Z1200,(R u37 Z1960 37),Z2894⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4074,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1432,(R Z2168 u122 122),(R u127 (R u124 Z3296 124) 127)⟩,⟨Z786,(R u127 (R u91 Z1586 91) 127),Z2371,Z3514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3618,(R u65 Z32 65),(R u65 Z32 65)⟩,Z814,Z1641,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z247,Z3895,Z247,Z247⟩,(R u85 Z1066 85),Z1854,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z497,Z3983,Z497,Z497⟩,(R u121 (R u91 Z1265 91) 121),Z2031,(R u124 Z3096 124)⟩,⟨⟨Z645,Z4104,Z645,Z645⟩,Z1496,Z2256,Z3327⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3668,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z906 u50 50),(R Z1735 u50 50),Z2487⟩,⟨⟨Z335,Z3919,Z335,Z335⟩,(R u85 Z1110 85),(R u101 Z1891 101),(R u114 Z2797 114)⟩,⟨⟨Z517,Z4023,Z517,Z517⟩,(R Z1338 u122 122),Z2057,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z718,Z4127,Z718,Z718⟩,Z1527,(R u101 Z2320 101),Z3395⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3760,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u91 Z967 91),Z1773,Z2639⟩,⟨⟨Z406,Z3940,Z406,Z406⟩,(R u85 Z1169 85),(R u37 Z1915 37),Z2859⟩,⟨⟨(R u91 Z554 91),Z4044,(R u91 Z554 91),(R u91 Z554 91)⟩,(R (R u91 Z1393 91) u123 123),(R (R (R Z2138 u41 41) u44 44) u58 58),(R u127 Z3246 127)⟩,⟨⟨(R Z773 u111 111),Z4159,(R Z773 u111 111),(R Z773 u111 111)⟩,Z1547,Z2354,Z3458⟩⟩,⟨⟨⟨Z175,Z3831,Z175,Z175⟩,(R Z1015 u28 28),Z1817,(R u124 Z2678 124)⟩,⟨⟨Z472,Z3961,Z472,Z472⟩,Z1214,(R u101 Z1985 101),Z2906⟩,⟨⟨Z598,Z4080,Z598,Z598⟩,(R u124 Z1436 124),(R (R Z2192 u41 41) u44 44),(R u127 Z3300 127)⟩,⟨Z791,(R u91 Z1591 91),Z2375,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3635,(R u1 Z37 1),(R u1 Z37 1)⟩,Z818,Z1657,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z284,Z3900,Z284,Z284⟩,(R u21 Z1077 21),Z1865,Z2753⟩,⟨⟨Z501,Z3995,Z501,Z501⟩,(R u121 (R u91 Z1277 91) 121),Z2045,(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩,⟨⟨Z654,Z4109,Z654,Z654⟩,Z1504,(R u124 Z2263 124),Z3337⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3708,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u114 Z922 114),Z1751,(R (R u114 Z2588 114) u122 122)⟩,⟨⟨Z365,Z3925,Z365,Z365⟩,(R u21 Z1131 21),(R u101 Z1896 101),Z2812⟩,⟨⟨(R Z538 u27 27),Z4028,(R Z538 u27 27),(R Z538 u27 27)⟩,(R u91 Z1369 91),Z2061,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z722,Z4134,Z722,Z722⟩,Z1533,Z2330,Z3415⟩⟩,⟨⟨⟨Z150,Z3764,Z150,Z150⟩,Z972,Z1797,(R Z2645 u123 123)⟩,⟨⟨(R u65 Z441 65),Z3946,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1187,(R u101 Z1935 101),(R Z2880 u64 64)⟩,⟨⟨Z560,Z4065,Z560,Z560⟩,(R u124 (R u91 Z1424 91) 124),(R (R Z2142 u41 41) u58 58),(R u127 (R (R Z3260 u111 111) u123 123) 127)⟩,⟨Z777,Z1556,Z2361,Z3496⟩⟩,⟨⟨⟨Z179,Z3856,Z179,Z179⟩,Z1038,(R Z1839 u44 44),Z2683⟩,⟨⟨Z478,Z3967,Z478,Z478⟩,Z1219,(R u101 Z1997 101),Z2910⟩,⟨⟨Z604,Z4084,Z604,Z604⟩,(R u124 Z1440 124),Z2211,Z3305⟩,⟨Z795,(R u127 (R u91 Z1597 91) 127),Z2379,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3591,(R u1 Z15 1),(R u1 Z15 1)⟩,Z806,(R (R Z1628 u28 28) u64 64),Z2387⟩,⟨⟨Z184,Z3874,Z184,Z184⟩,(R u21 Z1045 21),(R Z1844 u44 44),(R u124 (R u114 Z2688 114) 124)⟩,⟨⟨Z486,Z3972,Z486,Z486⟩,Z1225,Z2019,(R u121 Z2942 121)⟩,⟨⟨Z615,Z4092,Z615,Z615⟩,(R u85 Z1478 85),(R (R Z2222 u111 111) u123 123),Z3318⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3656,(R u65 Z62 65),(R u65 Z62 65)⟩,Z829,(R u101 (R u65 Z1692 65) 101),Z2477⟩,⟨⟨Z291,Z3907,Z291,Z291⟩,(R u85 Z1103 85),Z1870,(R u114 Z2790 114)⟩,⟨⟨Z506,Z4009,Z506,Z506⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2050,(R u121 Z3137 121)⟩,⟨⟨Z671,Z4117,Z671,Z671⟩,Z1514,Z2271,Z3351⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3716,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u114 Z927 114),Z1756,Z2594⟩,⟨⟨Z397,Z3930,Z397,Z397⟩,(R u85 Z1156 85),(R u37 Z1907 37),(R u127 Z2840 127)⟩,⟨⟨(R u91 Z544 91),Z4036,(R u91 Z544 91),(R u91 Z544 91)⟩,(R u91 Z1378 91),(R u121 Z2100 121),Z3198⟩,⟨⟨Z740,Z4148,Z740,Z740⟩,Z1540,Z2341,Z3433⟩⟩,⟨⟨⟨Z159,Z3816,Z159,Z159⟩,Z989,Z1808,Z2657⟩,⟨⟨Z459,Z3951,Z459,Z459⟩,Z1195,(R u101 Z1941 101),Z2886⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4070,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R u124 (R u91 Z1429 91) 124),(R Z2164 u122 122),(R u127 Z3293 127)⟩,⟨Z783,(R u127 Z1583 127),Z2368,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3615,(R u65 Z23 65),(R u65 Z23 65)⟩,Z811,(R (R Z1632 u28 28) u64 64),(R Z2408 u63 63)⟩,⟨⟨Z189,Z3878,Z189,Z189⟩,(R u85 Z1060 85),Z1849,(R u124 Z2693 124)⟩,⟨⟨Z492,Z3977,Z492,Z492⟩,Z1230,Z2028,(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z621,Z4099,Z621,Z621⟩,(R u85 Z1487 85),Z2253,Z3323⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3663,(R u65 Z67 65),(R u65 Z67 65)⟩,Z894,Z1712,(R Z2484 u111 111)⟩,⟨⟨Z331,Z3914,Z331,Z331⟩,(R u85 Z1107 85),(R u37 (R Z1888 u5 5) 37),Z2794⟩,⟨⟨Z512,Z4020,Z512,Z512⟩,Z1331,Z2054,(R u121 Z3150 121)⟩,⟨⟨Z701,Z4122,Z701,Z701⟩,Z1518,(R u101 Z2307 101),Z3378⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,(R u65 Z127 65),(R u65 Z127 65)⟩,Z936,Z1765,Z2627⟩,⟨⟨Z403,Z3935,Z403,Z403⟩,(R u85 Z1166 85),(R u37 Z1911 37),Z2851⟩,⟨⟨(R u91 Z548 91),Z4040,(R u91 Z548 91),(R u91 Z548 91)⟩,(R (R u91 Z1390 91) u123 123),Z2112,(R Z3210 u122 122)⟩,⟨⟨Z751,Z4154,Z751,Z751⟩,Z1544,Z2345,Z3439⟩⟩,⟨⟨⟨Z172,Z3828,Z172,Z172⟩,(R Z1011 u28 28),Z1813,(R u124 (R u114 Z2675 114) 124)⟩,⟨⟨Z469,Z3956,Z469,Z469⟩,Z1201,(R u37 Z1961 37),Z2899⟩,⟨⟨Z593,Z4075,Z593,Z593⟩,(R u124 Z1433 124),(R Z2169 u122 122),(R u127 (R u124 Z3297 124) 127)⟩,⟨Z787,Z1587,Z2372,Z3515⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3619,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z815,Z1642,(R Z2457 u44 44)⟩,⟨⟨Z265,Z3896,Z265,Z265⟩,(R u85 Z1068 85),Z1855,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z498,Z3987,Z498,Z498⟩,(R u121 Z1268 121),Z2034,(R u124 Z3097 124)⟩,⟨⟨Z647,Z4105,Z647,Z647⟩,Z1500,(R u124 Z2257 124),Z3328⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3670,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z908 u50 50),(R Z1737 u50 50),(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨Z336,Z3920,Z336,Z336⟩,(R u85 Z1111 85),(R u101 Z1892 101),(R u114 Z2798 114)⟩,⟨⟨Z519,Z4024,Z519,Z519⟩,(R Z1339 u122 122),Z2058,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z719,Z4128,Z719,Z719⟩,Z1529,(R u101 Z2322 101),Z3397⟩⟩,⟨⟨⟨Z141,Z3761,Z141,Z141⟩,Z969,Z1774,(R Z2641 u123 123)⟩,⟨⟨(R u1 Z408 1),Z3941,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1170 85),(R u101 Z1932 101),Z2871⟩,⟨⟨(R u91 Z555 91),Z4045,(R u91 Z555 91),(R u91 Z555 91)⟩,(R u91 Z1421 91),(R (R Z2139 u41 41) u44 44),(R u127 Z3252 127)⟩,⟨⟨(R Z774 u111 111),Z4163,(R Z774 u111 111),(R Z774 u111 111)⟩,Z1548,Z2356,Z3460⟩⟩,⟨⟨⟨Z176,Z3832,Z176,Z176⟩,Z1025,Z1818,Z2679⟩,⟨⟨Z473,Z3963,Z473,Z473⟩,Z1216,(R u101 Z1987 101),Z2907⟩,⟨⟨Z600,Z4081,Z600,Z600⟩,Z1437,Z2198,(R u124 Z3301 124)⟩,⟨Z792,(R u127 (R u91 Z1592 91) 127),Z2376,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3641,(R u1 Z39 1),(R u1 Z39 1)⟩,Z819,Z1658,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z285,Z3901,Z285,Z285⟩,(R u21 Z1078 21),Z1866,Z2767⟩,⟨⟨Z502,Z3997,Z502,Z502⟩,Z1288,Z2046,(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩,⟨⟨Z657,Z4110,Z657,Z657⟩,Z1507,(R u124 Z2265 124),Z3339⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3710,(R u1 Z102 1),(R u1 Z102 1)⟩,Z923,(R u114 Z1752 114),(R (R u114 Z2589 114) u122 122)⟩,⟨⟨Z372,Z3926,Z372,Z372⟩,(R u21 Z1132 21),(R u101 Z1898 101),Z2813⟩,⟨⟨Z539,Z4029,Z539,Z539⟩,(R u91 Z1370 91),Z2062,Z3186⟩,⟨⟨Z723,Z4135,Z723,Z723⟩,Z1536,Z2332,Z3417⟩⟩,⟨⟨⟨Z151,Z3784,Z151,Z151⟩,(R u91 Z979 91),Z1798,(R Z2646 u123 123)⟩,⟨⟨(R u65 Z443 65),Z3947,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1189,(R u101 Z1936 101),(R Z2881 u64 64)⟩,⟨⟨Z565,Z4066,Z565,Z565⟩,(R u91 Z1425 91),(R (R Z2143 u44 44) u58 58),(R u127 (R (R Z3262 u111 111) u123 123) 127)⟩,⟨Z778,Z1561,Z2362,Z3500⟩⟩,⟨⟨⟨Z180,Z3861,Z180,Z180⟩,Z1039,(R Z1840 u44 44),(R u124 (R u114 Z2684 114) 124)⟩,⟨⟨Z479,Z3968,Z479,Z479⟩,Z1220,(R u101 Z2000 101),Z2911⟩,⟨⟨Z610,Z4085,Z610,Z610⟩,Z1447,(R (R Z2217 u111 111) u123 123),(R u124 Z3307 124)⟩,⟨Z796,(R u127 (R u91 Z1598 91) 127),Z2380,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3610,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z807,(R (R Z1629 u28 28) u64 64),Z2389⟩,⟨⟨Z185,Z3875,Z185,Z185⟩,(R u21 Z1048 21),Z1845,(R u114 Z2689 114)⟩,⟨⟨Z488,Z3974,Z488,Z488⟩,Z1226,Z2022,(R u121 Z2943 121)⟩,⟨⟨Z616,Z4093,Z616,Z616⟩,(R u85 Z1481 85),Z2250,Z3319⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3658,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1698 65) 101),Z2478⟩,⟨⟨Z293,Z3908,Z293,Z293⟩,(R u85 Z1104 85),(R u37 Z1876 37),(R u114 Z2791 114)⟩,⟨⟨Z507,Z4013,Z507,Z507⟩,(R (R Z1313 u25 25) u58 58),Z2051,(R u121 Z3138 121)⟩,⟨⟨Z688,Z4118,Z688,Z688⟩,Z1515,Z2276,Z3372⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3746,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u114 Z928 114),(R u114 Z1757 114),Z2613⟩,⟨⟨Z400,Z3931,Z400,Z400⟩,(R u85 Z1157 85),(R u37 Z1908 37),(R u127 Z2841 127)⟩,⟨⟨Z545,Z4037,Z545,Z545⟩,(R u91 Z1381 91),(R u121 Z2102 121),(R Z3205 u122 122)⟩,⟨⟨Z743,Z4149,Z743,Z743⟩,Z1541,Z2342,Z3434⟩⟩,⟨⟨⟨Z160,Z3817,Z160,Z160⟩,Z1001,Z1809,Z2666⟩,⟨⟨Z460,Z3952,Z460,Z460⟩,Z1197,Z1957,Z2887⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4072,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u124 (R u91 Z1430 91) 124),(R Z2166 u122 122),(R u127 Z3294 127)⟩,⟨Z784,(R u91 Z1584 91),Z2369,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3616,(R u65 Z25 65),(R u65 Z25 65)⟩,Z812,Z1634,Z2435⟩,⟨⟨Z190,Z3879,Z190,Z190⟩,(R u85 Z1062 85),Z1850,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z495,Z3979,Z495,Z495⟩,Z1231,Z2029,(R (R (R u59 (R Z3024 u27 27) 59) u60 60) u63 63)⟩,⟨⟨Z622,Z4100,Z622,Z622⟩,(R u85 Z1488 85),Z2254,Z3325⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3665,(R u65 Z68 65),(R u65 Z68 65)⟩,Z897,Z1723,(R Z2485 u111 111)⟩,⟨⟨Z333,Z3916,Z333,Z333⟩,(R u85 Z1108 85),(R u101 Z1889 101),Z2795⟩,⟨⟨Z513,Z4021,Z513,Z513⟩,(R Z1336 u122 122),Z2055,Z3158⟩,⟨⟨Z702,Z4124,Z702,Z702⟩,Z1519,(R u101 Z2310 101),Z3380⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3758,(R u65 Z128 65),(R u65 Z128 65)⟩,Z943,Z1770,Z2630⟩,⟨⟨Z404,Z3936,Z404,Z404⟩,(R u85 Z1167 85),(R u37 Z1912 37),(R u127 Z2852 127)⟩,⟨⟨(R u91 Z550 91),Z4041,(R u91 Z550 91),(R u91 Z550 91)⟩,(R (R u91 Z1391 91) u123 123),Z2117,(R u127 Z3239 127)⟩,⟨⟨Z755,Z4155,Z755,Z755⟩,Z1545,Z2346,Z3452⟩⟩,⟨⟨⟨Z173,Z3829,Z173,Z173⟩,(R Z1013 u28 28),Z1814,(R u114 Z2676 114)⟩,⟨⟨Z470,Z3957,Z470,Z470⟩,Z1202,(R u37 Z1962 37),Z2900⟩,⟨⟨Z595,Z4077,Z595,Z595⟩,Z1434,Z2170,(R u127 Z3298 127)⟩,⟨Z789,(R u127 Z1588 127),Z2373,Z3517⟩⟩⟩,⟨⟨⟨⟨Z35,Z3620,Z35,Z35⟩,Z816,Z1654,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R Z270 u5 5),Z3897,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1859,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z499,Z3990,Z499,Z499⟩,(R u121 Z1271 121),Z2042,(R u124 Z3098 124)⟩,⟨⟨Z648,Z4107,Z648,Z648⟩,Z1501,(R u124 Z2259 124),Z3331⟩⟩,⟨⟨⟨Z87,Z3696,Z87,Z87⟩,Z920,Z1749,(R u114 Z2580 114)⟩,⟨⟨(R Z349 u69 69),Z3922,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1112 85),(R u101 Z1894 101),Z2803⟩,⟨⟨Z521,Z4025,Z521,Z521⟩,(R Z1340 u122 122),Z2059,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z720,Z4129,Z720,Z720⟩,Z1530,(R Z2325 u111 111),Z3399⟩⟩,⟨⟨⟨Z146,Z3762,Z146,Z146⟩,(R u91 Z970 91),Z1775,(R Z2642 u123 123)⟩,⟨⟨(R u65 Z434 65),Z3943,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1171 85),(R u101 Z1933 101),Z2872⟩,⟨⟨(R u91 Z557 91),Z4046,(R u91 Z557 91),(R u91 Z557 91)⟩,(R u91 Z1422 91),(R (R (R Z2140 u41 41) u44 44) u58 58),(R u127 (R (R Z3258 u111 111) u123 123) 127)⟩,⟨(R Z775 u111 111),Z1550,Z2358,Z3488⟩⟩,⟨⟨⟨Z177,Z3854,Z177,Z177⟩,Z1036,Z1819,(R u124 Z2681 124)⟩,⟨⟨Z474,Z3964,Z474,Z474⟩,Z1217,(R u101 Z1988 101),Z2908⟩,⟨⟨Z601,Z4082,Z601,Z601⟩,(R u124 Z1438 124),Z2200,(R u124 Z3302 124)⟩,⟨Z793,(R u127 Z1595 127),Z2377,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3652,(R u1 Z43 1),(R u1 Z43 1)⟩,Z820,Z1659,Z2472⟩,⟨⟨Z286,Z3903,Z286,Z286⟩,(R u21 Z1079 21),Z1867,Z2768⟩,⟨⟨Z503,Z3999,Z503,Z503⟩,Z1305,Z2047,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨⟨(R Z665 u69 69),Z4112,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1511,(R u124 Z2266 124),Z3340⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3712,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u114 Z924 114),Z1753,(R (R u114 Z2591 114) u122 122)⟩,⟨⟨Z378,Z3927,Z378,Z378⟩,(R u21 Z1140 21),(R u101 (R Z1904 u69 69) 101),(R u127 Z2837 127)⟩,⟨⟨(R u91 Z541 91),Z4030,(R u91 Z541 91),(R u91 Z541 91)⟩,(R u91 Z1372 91),Z2063,Z3187⟩,⟨⟨Z724,Z4136,Z724,Z724⟩,Z1537,Z2333,Z3420⟩⟩,⟨⟨⟨Z155,Z3795,Z155,Z155⟩,(R u91 Z980 91),Z1799,Z2647⟩,⟨⟨(R u65 Z447 65),Z3948,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1190,(R u101 Z1937 101),(R Z2883 u64 64)⟩,⟨⟨Z576,Z4067,Z576,Z576⟩,(R u91 Z1426 91),Z2145,(R u127 (R (R Z3263 u111 111) u123 123) 127)⟩,⟨Z780,(R (R Z1579 u27 27) u63 63),Z2365,Z3501⟩⟩,⟨⟨⟨Z181,Z3866,Z181,Z181⟩,Z1040,Z1841,(R u114 Z2685 114)⟩,⟨⟨Z480,Z3969,Z480,Z480⟩,Z1222,Z2011,(R u121 Z2939 121)⟩,⟨⟨Z612,Z4086,Z612,Z612⟩,(R u21 Z1461 21),(R (R Z2219 u111 111) u123 123),(R u124 Z3308 124)⟩,⟨Z797,(R u127 Z1599 127),Z2381,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3613,(R u65 Z19 65),(R u65 Z19 65)⟩,Z808,(R Z1630 u64 64),Z2391⟩,⟨⟨Z186,Z3876,Z186,Z186⟩,(R u21 Z1052 21),Z1846,(R u124 Z2690 124)⟩,⟨⟨Z489,Z3975,Z489,Z489⟩,Z1227,Z2023,(R u121 Z2944 121)⟩,⟨⟨Z617,Z4095,Z617,Z617⟩,(R u85 Z1482 85),Z2251,Z3321⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3660,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1703 65) 101),(R Z2482 u111 111)⟩,⟨⟨(R Z296 u69 69),Z3909,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1105 85),(R u37 Z1880 37),(R u114 Z2792 114)⟩,⟨⟨Z509,Z4017,Z509,Z509⟩,(R (R Z1314 u28 28) u58 58),Z2052,(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z694,Z4119,Z694,Z694⟩,Z1516,(R u37 Z2278 37),Z3375⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3752,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u114 Z929 114),(R u114 Z1758 114),(R Z2617 u49 49)⟩,⟨⟨Z401,Z3933,Z401,Z401⟩,(R u85 Z1158 85),(R u37 Z1909 37),(R u127 Z2849 127)⟩,⟨⟨(R u91 Z546 91),Z4038,(R u91 Z546 91),(R u91 Z546 91)⟩,(R u91 Z1384 91),(R u121 Z2106 121),(R Z3206 u122 122)⟩,⟨⟨Z744,Z4150,Z744,Z744⟩,Z1542,Z2343,Z3436⟩⟩,⟨⟨⟨Z161,Z3823,Z161,Z161⟩,Z1005,Z1810,(R (R Z2671 u50 50) u60 60)⟩,⟨⟨Z462,Z3954,Z462,Z462⟩,Z1199,Z1958,Z2891⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4073,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1431,(R Z2167 u122 122),(R u127 (R u124 Z3295 124) 127)⟩,⟨Z785,(R u91 Z1585 91),Z2370,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3617,(R u65 Z27 65),(R u65 Z27 65)⟩,Z813,Z1638,Z2437⟩,⟨⟨Z191,Z3881,Z191,Z191⟩,(R u85 Z1064 85),Z1853,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z496,Z3981,Z496,Z496⟩,Z1232,Z2030,(R u124 Z3095 124)⟩,⟨⟨Z630,Z4103,Z630,Z630⟩,(R u85 Z1493 85),(R u124 Z2255 124),Z3326⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3666,(R u65 Z69 65),(R u65 Z69 65)⟩,Z900,Z1727,(R Z2486 u111 111)⟩,⟨⟨Z334,Z3918,Z334,Z334⟩,(R u85 Z1109 85),(R u101 Z1890 101),(R u114 Z2796 114)⟩,⟨⟨Z516,Z4022,Z516,Z516⟩,(R Z1337 u122 122),Z2056,Z3178⟩,⟨⟨Z708,Z4126,Z708,Z708⟩,Z1520,(R u101 Z2311 101),Z3393⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3759,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z962 u27 27),Z1771,Z2636⟩,⟨⟨Z405,Z3938,Z405,Z405⟩,(R u85 Z1168 85),(R u37 Z1913 37),Z2855⟩,⟨⟨Z551,Z4043,Z551,Z551⟩,(R (R u91 Z1392 91) u123 123),Z2135,(R u127 Z3241 127)⟩,⟨⟨(R Z772 u111 111),Z4158,(R Z772 u111 111),(R Z772 u111 111)⟩,Z1546,Z2348,Z3456⟩⟩,⟨⟨⟨Z174,Z3830,Z174,Z174⟩,(R Z1014 u28 28),Z1815,(R u114 Z2677 114)⟩,⟨⟨Z471,Z3959,Z471,Z471⟩,Z1213,(R u37 Z1972 37),Z2902⟩,⟨⟨Z596,Z4079,Z596,Z596⟩,(R u124 Z1435 124),Z2188,(R u127 Z3299 127)⟩,⟨Z790,(R u127 Z1589 127),Z2374,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3632,(R u1 Z36 1),(R u1 Z36 1)⟩,Z817,Z1655,(R Z2459 u64 64)⟩,⟨⟨(R Z272 u5 5),Z3898,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1076,Z1862,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z500,Z3993,Z500,Z500⟩,(R u121 (R u91 Z1274 91) 121),Z2044,(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨⟨Z651,Z4108,Z651,Z651⟩,Z1503,(R u124 Z2261 124),Z3333⟩⟩,⟨⟨⟨Z88,Z3707,Z88,Z88⟩,Z921,(R u114 Z1750 114),(R u114 Z2583 114)⟩,⟨⟨(R Z352 u69 69),Z3923,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1130 21),(R u101 Z1895 101),Z2806⟩,⟨⟨Z530,Z4027,Z530,Z530⟩,(R u91 Z1368 91),Z2060,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z721,Z4131,Z721,Z721⟩,Z1532,Z2329,Z3412⟩⟩,⟨⟨⟨Z149,Z3763,Z149,Z149⟩,(R u91 Z971 91),Z1796,(R Z2644 u123 123)⟩,⟨⟨(R u65 Z437 65),Z3944,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1182,(R u101 Z1934 101),Z2875⟩,⟨⟨(R u91 Z558 91),Z4048,(R u91 Z558 91),(R u91 Z558 91)⟩,(R u91 Z1423 91),(R (R (R Z2141 u41 41) u44 44) u58 58),(R u127 (R Z3259 u123 123) 127)⟩,⟨(R Z776 u111 111),Z1553,Z2359,Z3495⟩⟩,⟨⟨⟨Z178,Z3855,Z178,Z178⟩,Z1037,Z1825,(R u124 Z2682 124)⟩,⟨⟨Z475,Z3966,Z475,Z475⟩,Z1218,(R u101 Z1996 101),Z2909⟩,⟨⟨Z602,Z4083,Z602,Z602⟩,(R u124 Z1439 124),Z2205,(R u124 Z3303 124)⟩,⟨Z794,(R u91 Z1596 91),Z2378,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3653,(R u1 Z44 1),(R u1 Z44 1)⟩,Z821,(R u37 (R u1 Z1666 1) 37),Z2474⟩,⟨⟨Z287,Z3905,Z287,Z287⟩,(R u21 Z1080 21),Z1868,(R Z2776 u50 50)⟩,⟨⟨Z504,Z4003,Z504,Z504⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2048,(R u124 (R Z3103 u123 123) 124)⟩,⟨⟨(R Z669 u69 69),Z4114,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1512,(R u124 Z2268 124),Z3341⟩⟩,⟨⟨⟨Z113,Z3713,Z113,Z113⟩,(R u114 Z925 114),(R u114 Z1754 114),(R (R u114 Z2592 114) u122 122)⟩,⟨⟨Z379,Z3928,Z379,Z379⟩,(R u21 Z1142 21),Z1905,Z2838⟩,⟨⟨Z542,Z4032,Z542,Z542⟩,(R u91 Z1373 91),(R u121 Z2093 121),Z3193⟩,⟨⟨Z736,Z4137,Z736,Z736⟩,Z1538,Z2335,Z3427⟩⟩,⟨⟨⟨Z156,Z3810,Z156,Z156⟩,(R u91 Z982 91),Z1800,Z2653⟩,⟨⟨(R u65 Z450 65),Z3949,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1191,(R u101 Z1938 101),(R Z2884 u64 64)⟩,⟨⟨(R Z586 u28 28),Z4068,(R Z586 u28 28),(R Z586 u28 28)⟩,(R u124 (R u91 Z1427 91) 124),Z2152,(R u127 (R u124 Z3291 124) 127)⟩,⟨Z781,(R u91 Z1580 91),Z2366,Z3503⟩⟩,⟨⟨⟨Z182,Z3868,Z182,Z182⟩,Z1041,(R Z1842 u44 44),(R u114 Z2686 114)⟩,⟨⟨Z481,Z3970,Z481,Z481⟩,Z1223,Z2016,(R u121 Z2940 121)⟩,⟨⟨Z613,Z4089,Z613,Z613⟩,(R (R Z1470 u25 25) u61 61),(R Z2220 u123 123),(R u124 Z3309 124)⟩,⟨Z804,Z1606,Z2383,Z3569⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
