import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2742999 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 15435874404) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11745419407) (lf 1720468) (lf 3359031)) (node (lf 918828891648401540) (lf 12953493673) (lf 1612349146718330950) (lf 123154966773776)) (node (lf 100615985488007) (lf 140200551866527) (lf 1135039063399415980) (lf 11274616867)) (node (lf 1466531) (lf 1679555) (lf 210015244632158) (lf 12214632502))) (node (node (node (lf 13221568645) (lf 16644923512) (lf 13221568645) (lf 13221568645)) (lf 132504104607919) (lf 14967070931) (lf 3342667)) (node (lf 10403094675) (lf 16845873339) (lf 62129454243941) (lf 10201096216)) (node (lf 87421711769747) (lf 1630403) (lf 8855513644349823500462) (lf 819235)) (node (lf 30239321546759) (lf 5436465223) (lf 141304359002337) (lf 131954281152576))) (node (node (lf 13356032135) (lf 12148170899) (lf 123710025162959) (lf 3309933)) (node (lf 12147925139) (lf 106115557138605) (lf 66528037642313) (lf 98966515908636)) (node (lf 87421577519247) (lf 118211393167559) (lf 8892402629997261095088) (lf 11274838056)) (node (lf 10920940892388331929636) (lf 1712209) (lf 141303956119745) (lf 16107724912))) (node (node (lf 92918464454789) (lf 1396149973036613654) (lf 9371954918371161129118) (lf 3473791)) (node (lf 47832447000599) (lf 35738356211743) (lf 1117020816129196200) (lf 10940039198)) (node (lf 6509813785) (lf 12101532526851584983048) (lf 25233924200) (lf 109963242962996)) (node (lf 12685025453) (lf 132505178579089) (lf 3514795) (lf 123159664394326)))) (node (node (node (node (lf 1597573) (lf 16643981412) (lf 1597573) (lf 1597573)) (lf 8781505959783715618958) (lf 1761367) (lf 3522871)) (node (lf 96217938927759) (lf 16711590057) (lf 128108608643271) (lf 131951059927056)) (node (lf 6715326495144419672198) (lf 140200551768223) (lf 69826572574823) (lf 12214255651)) (node (lf 55528357437477) (lf 1794243) (lf 1720444884026638398) (lf 136351656640566))) (node (node (node (lf 13221798021) (lf 138554572243056) (lf 13221798021) (lf 13221798021)) (lf 106114751766673) (lf 16846119067) (lf 3424599)) (node (lf 14161207443) (lf 16845856923) (lf 66528037642343) (lf 123155503644696)) (node (lf 102815008776339) (lf 55530505183301) (lf 62129856716849) (lf 1925283)) (node (lf 88859811120685952352403462) (lf 100949364644900102929432590) (lf 141304358969537) (lf 13422362691))) (node (node (lf 22541666164741) (lf 6863008549520194945170) (lf 123710025097375) (lf 3457393)) (node (lf 10268876933) (lf 139101174472877) (lf 136905372803303) (lf 13087506460)) (node (lf 122606218076303) (lf 118210990497927) (lf 2056403) (lf 123156577386536)) (node (lf 11879653543) (lf 53331750363153) (lf 9482761497348356702400) (lf 16913031292))) (node (node (lf 110511187435657) (lf 12819292311) (lf 1585320401457348688) (lf 85771570872336)) (node (lf 87421443301523) (lf 69823216705591) (lf 1941739) (lf 105563719991326)) (node (lf 4362313753) (lf 128106595147973) (lf 16980599003) (lf 126455917625396)) (node (lf 15906218149) (lf 132506252353681) (lf 3375385) (lf 131955757547606)))) (node (node (node (node (lf 1335443) (lf 15772467302) (lf 1335443) (lf 1335443)) (lf 62125695672361) (lf 1540282755446259734) (lf 3178821)) (node (lf 114910844559501) (lf 16711688345) (lf 127008828350631) (lf 85772107743256)) (node (lf 1253401) (lf 1581121) (lf 132507192058031) (lf 1335363)) (node (lf 88255274378863047984037892) (lf 6241755205) (lf 140203773386943) (lf 13087801408))) (node (node (node (lf 10134560903) (lf 139654889193596) (lf 10134560903) (lf 10134560903)) (lf 132504104607889) (lf 53332690001951) (lf 3318163)) (node (lf 29138736029715) (lf 35738221977645) (lf 66527500754985) (lf 15771828248)) (node (lf 1286173) (lf 13490495621) (lf 13577312604388730732592) (lf 16644333688)) (node (lf 100617059360903) (lf 14027448463) (lf 141304224751857) (lf 15033172035))) (node (node (lf 40134926016521) (lf 12685058197) (lf 140202699612319) (lf 3449251)) (node (lf 12147990677) (lf 139100905971869) (lf 136904835915945) (lf 10469802012)) (node (lf 999903581552459926) (lf 127007486173319) (lf 137454121795762) (lf 131952670539816)) (node (lf 1433773) (lf 114912858284177) (lf 3227907) (lf 123158724870216))) (node (node (lf 95117487743109) (lf 12953510069) (lf 17181712606) (lf 92368640737296)) (node (lf 100615985504407) (lf 140200686117051) (lf 1941613) (lf 117658348077086)) (node (lf 4362280977) (lf 128106595131529) (lf 9372081034554964132026) (lf 138550545711156)) (node (lf 1433647) (lf 8855446076609772716176) (lf 3211559) (lf 15033204832)))) (node (node (node (node (lf 2483200005) (lf 139653412798566) (lf 2483200005) (lf 2483200005)) (lf 62126769446929) (lf 122060220809366) (lf 3490121)) (node (lf 936845489248256140) (lf 1116998272785121432) (lf 1044962122311188646) (lf 92369177608216)) (node (lf 10268893333) (lf 1597507) (lf 140203773452495) (lf 14362001443)) (node (lf 810740302977712260) (lf 15906480325) (lf 1153061708313116862) (lf 12885721152))) (node (node (lf 11208351879) (lf 8855301943827497287824) (lf 69825364418591) (lf 3424615)) (node (lf 86321931657363) (lf 139101174472891) (lf 62129454227497) (lf 139648178307096)) (node (lf 103364630364308) (lf 47834058006599) (lf 132507057856721) (lf 17046986878)) (node (lf 6715398561535624495238) (lf 16040845519) (lf 141304224686273) (lf 15435874371))) (node (node (lf 110510650499207) (lf 170428463505446) (lf 140202699514015) (lf 3219847)) (node (lf 47830433718291) (lf 1564735) (lf 132506789159081) (lf 136349911810076)) (node (lf 4362330141) (lf 1646665) (lf 1024101) (lf 100067638165556)) (node (lf 1925295) (lf 123709085556937) (lf 3326211) (lf 131954818023496))) (node (node (lf 112711552868493) (lf 16711688375) (lf 1053968771877191842) (lf 9664225296)) (node (lf 118209782161559) (lf 140200686117039) (lf 110016824868412175078228012) (lf 131951999451166)) (node (lf 303139) (lf 1044949476249747592) (lf 140754468946108) (lf 13087719478)) (node (lf 12819243183) (lf 14698602707) (lf 3506473) (lf 131956428636256))))) (node (node (node (node (node (lf 1106053) (lf 876644) (lf 1106053) (lf 1106053)) (lf 16040452263) (lf 14094467220) (lf 3424567)) (node (lf 918828892453707908) (lf 12953493657) (lf 1612349146718330918) (lf 9664495632)) (node (lf 118208171532423) (lf 105015642808479) (lf 1080994218401956012) (lf 11275624488)) (node (lf 1859747) (lf 1794253) (lf 210015244632126) (lf 126456051843126))) (node (node (node (lf 11074117765) (lf 16913358972) (lf 11074117765) (lf 11074117765)) (lf 132503030849681) (lf 16846151899) (lf 3359055)) (node (lf 12013707411) (lf 12819325107) (lf 66527500755045) (lf 13087473688)) (node (lf 102815008792731) (lf 1728707) (lf 9372026984762365821102) (lf 1335396)) (node (lf 56628540153895) (lf 6376005711) (lf 141304359002305) (lf 136352327729216))) (node (node (lf 7305658333200028598407) (lf 12550856883) (lf 140202833862871) (lf 3285391)) (node (lf 86321931657349) (lf 106115557138589) (lf 66528037642281) (lf 100066027552796)) (node (lf 105014032031895) (lf 127007486189767) (lf 9445818464107209818288) (lf 13087604776)) (node (lf 10920940888539839889416) (lf 62127843434569) (lf 9482770506747171700928) (lf 16643981379))) (node (node (lf 110510650499205) (lf 12819292339) (lf 9371954918370892693662) (lf 3506559)) (node (lf 47832446984211) (lf 69823350956087) (lf 1117024664621220008) (lf 92369580261406)) (node (lf 4362330129) (lf 12101532530700077023240) (lf 17249018089) (lf 117659824472116)) (node (lf 11879686285) (lf 132506252353737) (lf 3547567) (lf 14362116182)))) (node (node (node (node (lf 1204359) (lf 16912449636) (lf 1204359) (lf 1204359)) (lf 1450033) (lf 188022797295686) (lf 3375425)) (node (lf 113810124972175) (lf 16711590041) (lf 131407277777095) (lf 136349106503696)) (node (lf 7895918115861830975622) (lf 7084410014100092207262) (lf 69826572574799) (lf 12215148598)) (node (lf 29139809902597) (lf 1053962173398220994) (lf 141304358985967) (lf 138550679928886))) (node (node (node (lf 7231862348606289805445) (lf 139654083887216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 132504104607917) (lf 1126021967331868826) (lf 3473751)) (node (lf 14161240211) (lf 9224227824150620029082) (lf 62129454243913) (lf 10201366552)) (node (lf 837756402579759250) (lf 55530236715013) (lf 13577312605488510992464) (lf 16107044899)) (node (lf 127005338443943) (lf 14027448519) (lf 141304358904033) (lf 13423370312))) (node (node (lf 40134925950981) (lf 1482805) (lf 140202833862815) (lf 3482023)) (node (lf 12147957909) (lf 139101174472861) (lf 132506789404873) (lf 109961632350236)) (node (lf 105014031999119) (lf 127007083520135) (lf 2056371) (lf 11275108392)) (node (lf 11342766217) (lf 62127843385361) (lf 3162371) (lf 17046683715))) (node (node (lf 7379454317793767399558) (lf 12282290327) (lf 141302345490641) (lf 86871082516496)) (node (lf 100615582834835) (lf 69823216672815) (lf 1958123) (lf 10603749406)) (node (lf 6509797401) (lf 110514274869385) (lf 16980598971) (lf 15772057652)) (node (lf 15906349229) (lf 8855446076609906966728) (lf 3473689) (lf 136353804124246)))) (node (node (node (node (lf 1597587) (lf 131956831289446) (lf 1597587) (lf 1597587)) (lf 35737416572945) (lf 1540282755446259734) (lf 3375433)) (node (lf 792713258540826760) (lf 16711491737) (lf 131407143297191) (lf 86871619387416)) (node (lf 1677910037) (lf 1441187619047702576) (lf 140203907735759) (lf 1597603)) (node (lf 99517413531813) (lf 14027432133) (lf 1153061709118554334) (lf 109964048269376))) (node (node (lf 11208302727) (lf 7084346957107568115856) (lf 69825498701855) (lf 3375457)) (node (lf 29139004497941) (lf 68723839311925) (lf 57731273269289) (lf 131951596797976)) (node (lf 103914386186381) (lf 13758931077) (lf 132507192107241) (lf 16912449571)) (node (lf 127005875364007) (lf 14966972615) (lf 141304224751841) (lf 15033983072))) (node (node (lf 40134926082057) (lf 12148056213) (lf 140202699579599) (lf 3473785)) (node (lf 12147925125) (lf 139100905906333) (lf 128108608430249) (lf 126454307012636)) (node (lf 999903581552459918) (lf 127008023044231) (lf 1024121) (lf 136350717116456)) (node (lf 1417379) (lf 132506252353743) (lf 3252619) (lf 13422592072))) (node (node (lf 112709673787525) (lf 12282405033) (lf 140752589668560) (lf 98965710602256)) (node (lf 118208171548823) (lf 106115691372703) (lf 68727060930661) (lf 123155906297886)) (node (lf 6509764625) (lf 1044949476249747652) (lf 2072701) (lf 139650057355316)) (node (lf 3288719399) (lf 1761491) (lf 3309863) (lf 126458870415456)))) (node (node (node (node (lf 4630814725) (lf 16107044971) (lf 4630814725) (lf 4630814725)) (lf 97318524493969) (lf 118211594469526) (lf 3539273)) (node (lf 936845489248256136) (lf 12819341499) (lf 1071984270166769830) (lf 98966247473176)) (node (lf 10268893321) (lf 565315) (lf 140203773452463) (lf 14362632278)) (node (lf 1368103) (lf 13758931085) (lf 1148555359906676926) (lf 126456722931776))) (node (node (lf 13355835527) (lf 8855301943827363070096) (lf 123710025195735) (lf 3457383)) (node (lf 10268876947) (lf 103916399665309) (lf 66527500738633) (lf 86871887822876)) (node (lf 103364630364300) (lf 56630687899719) (lf 141303419314385) (lf 98967321215016)) (node (lf 8486322024707362447522) (lf 14966972559) (lf 141304224555201) (lf 15436636262))) (node (node (lf 110511187370119) (lf 170428463505430) (lf 9371954918371161194702) (lf 3359103)) (node (lf 30238650343447) (lf 35738356244535) (lf 136904835670185) (lf 138548935098396)) (node (lf 6509813789) (lf 12101532530700077023300) (lf 1024053) (lf 105565196386356)) (node (lf 1532067) (lf 114912724066449) (lf 3350935) (lf 136352864600136))) (node (node (lf 95118293049477) (lf 12282306713) (lf 59930162274341) (lf 13087408144)) (node (lf 100615985488019) (lf 140200686117023) (lf 139104396091597) (lf 136350046027806)) (node (lf 319523) (lf 1044949476249731208) (lf 139105000063164) (lf 109963377180726)) (node (lf 11879702671) (lf 14430134419) (lf 3522857) (lf 136354475212896))))) (node (node (node (node (node (lf 1204357) (lf 1925220) (lf 1204357) (lf 1204357)) (lf 16040583343) (lf 14094467220) (lf 3473719)) (node (lf 87420906365063) (lf 16711688373) (lf 1612345848116068390) (lf 126453501706256)) (node (lf 118209782210711) (lf 140200551833775) (lf 1135037413930401964) (lf 12080021539)) (node (lf 1351717) (lf 1794255) (lf 210015244501054) (lf 15772074038))) (node (node (node (lf 13221601413) (lf 17047576702) (lf 13221601413) (lf 13221601413)) (lf 97318390276241) (lf 14967070875) (lf 3211601)) (node (lf 14161191059) (lf 12819325083) (lf 57731273498697) (lf 109961363914776)) (node (lf 120407194837147) (lf 1859779) (lf 1974385) (lf 15435874339)) (node (lf 56627600613383) (lf 7449747535) (lf 141304358969585) (lf 138551351017536))) (node (node (lf 1122313) (lf 12282388627) (lf 123710025162911) (lf 3375473)) (node (lf 99516339658901) (lf 139101174472885) (lf 62129453998121) (lf 105563585773596)) (node (lf 122606218076311) (lf 113812943986823) (lf 9445818464106941382832) (lf 109962437656616)) (node (lf 10920940892388331929608) (lf 62127843418185) (lf 9482770506746634698944) (lf 16644595832))) (node (node (lf 110511187370117) (lf 12282388647) (lf 9371950412022486253726) (lf 3539327)) (node (lf 47832447049751) (lf 69823350956079) (lf 893035) (lf 98966650126366)) (node (lf 6510092319) (lf 12101532530700077006856) (lf 17181909224) (lf 123157382692916)) (node (lf 15906250925) (lf 123709085524113) (lf 3383707) (lf 126458199326806)))) (node (node (node (node (lf 1335431) (lf 17046683748) (lf 1335431) (lf 1335431)) (lf 62125695688745) (lf 188022797295638) (lf 3522881)) (node (lf 113811198828687) (lf 12953395353) (lf 131407277777063) (lf 138548129792016)) (node (lf 7896026205551489900690) (lf 9371810785588751548590) (lf 140203907735783) (lf 12885426211)) (node (lf 55528894308389) (lf 5436448837) (lf 141304358887647) (lf 139650191573046))) (node (node (node (lf 1105927) (lf 138555109113976) (lf 1105927) (lf 1105927)) (lf 132503030833297) (lf 1826911) (lf 3490135)) (node (lf 7748434236364146507923) (lf 1548349) (lf 62129454243881) (lf 126454038577176)) (node (lf 981886983818403986) (lf 11953940561512599404548) (lf 13577312605488510992432) (lf 16107462768)) (node (lf 127005875314855) (lf 14966989007) (lf 141304358904001) (lf 14362001475))) (node (node (lf 22541666230281) (lf 12148170901) (lf 140202699612375) (lf 3252619)) (node (lf 99516339626117) (lf 103915996946589) (lf 132506789404841) (lf 117658213859356)) (node (lf 855771350710796430) (lf 127008023109831) (lf 1859795) (lf 126455112319016)) (node (lf 8560081976655523119240) (lf 101553310987325458780586000) (lf 3187075) (lf 17047249022))) (node (node (lf 7379454317793767399556) (lf 105015642742935) (lf 140752589668560) (lf 9663963152)) (node (lf 118207768879251) (lf 69823216672799) (lf 1925347) (lf 13087522846)) (node (lf 4362313745) (lf 128107132035269) (lf 17114816731) (lf 131953475846196)) (node (lf 15906218125) (lf 8855378520966094717072) (lf 3522841) (lf 138552827412566)))) (node (node (node (node (lf 873787397950718084) (lf 136354877866086) (lf 873787397950718084) (lf 873787397950718084)) (lf 62126769446953) (lf 122609976631447) (lf 3424585)) (node (lf 936828446616682632) (lf 864791196094234776) (lf 1071984270166999238) (lf 10200834072)) (node (lf 1677893641) (lf 12953575601) (lf 140203907735727) (lf 13422362659)) (node (lf 99517413499013) (lf 15906513101) (lf 1153061709118554302) (lf 117660629778496))) (node (node (lf 13355786375) (lf 8855301943827497320616) (lf 69825364451415) (lf 3514795)) (node (lf 29138736029701) (lf 106115557187765) (lf 66528037642341) (lf 136349643374616)) (node (lf 846763051944411276) (lf 918844288368394372) (lf 132507192074417) (lf 16912769148)) (node (lf 127005338427527) (lf 16040714439) (lf 141304224751809) (lf 819267))) (node (node (lf 84122371432583) (lf 846776247694688404) (lf 122609976598687) (lf 3506553)) (node (lf 6641530511650192507012) (lf 7084401006900703232156) (lf 136905372803273) (lf 10469859356)) (node (lf 999903581552427150) (lf 7896134315035445444742) (lf 991333) (lf 138549740404776)) (node (lf 1532077) (lf 123709085573265) (lf 3260675) (lf 126457259802696))) (node (node (lf 95118293082253) (lf 12282405017) (lf 140752589668560) (lf 100065222246416)) (node (lf 100615582834823) (lf 140200686117047) (lf 62129722662989) (lf 10604019742)) (node (lf 6510092313) (lf 936859236700815496) (lf 140754468946156) (lf 105565330604086)) (node (lf 7449468967) (lf 1794259) (lf 3375401) (lf 15033262176)))) (node (node (node (node (lf 9463472261) (lf 16108052592) (lf 9463472261) (lf 9463472261)) (lf 132503030849705) (lf 122060220711062) (lf 3195211)) (node (lf 936845489248239752) (lf 12685107379) (lf 1071983720075411622) (lf 100065759117336)) (node (lf 10268876937) (lf 581699) (lf 131407143362735) (lf 15033172003)) (node (lf 30239724216359) (lf 15906480269) (lf 141304359002361) (lf 12885778496))) (node (node (lf 11208417415) (lf 12282405043) (lf 140202833862875) (lf 3506535)) (node (lf 99516339626131) (lf 139100906021045) (lf 66527500738601) (lf 10940022812)) (node (lf 103364630315148) (lf 47833655336967) (lf 141303419314353) (lf 100066832859176)) (node (lf 8486285992611741450374) (lf 16040714383) (lf 141303956250849) (lf 1925187))) (node (node (lf 110512261111943) (lf 170427993604118) (lf 8265145767599913156766) (lf 3383707)) (node (lf 47830836387863) (lf 69823350956091) (lf 1117024664621465768) (lf 139648446742556)) (node (lf 2080579601) (lf 12101424440460528091144) (lf 827445) (lf 12080144436)) (node (lf 1053944579064430754) (lf 132506252353741) (lf 3449251) (lf 138551887888456))) (node (node (lf 112710479093893) (lf 16711606441) (lf 1892455) (lf 109960827043856)) (node (lf 118208171532435) (lf 105015911309471) (lf 139104396091565) (lf 138549069316126)) (node (lf 1351843) (lf 12175328519692063703106) (lf 140754468831420) (lf 117659958689846)) (node (lf 16040468655) (lf 14161584277) (lf 3244331) (lf 138553498501216))))) (node (node (node (node (node (lf 1335429) (lf 16107044964) (lf 1335429) (lf 1335429)) (lf 16040452239) (lf 1605780) (lf 3506487)) (node (lf 113809185431687) (lf 12148088985) (lf 13208364209916567142438) (lf 15771762704)) (node (lf 118209782145159) (lf 140200551833759) (lf 1957999) (lf 12080930868)) (node (lf 29140078370853) (lf 1925327) (lf 1720444884026638398) (lf 131953610063926))) (node (node (node (lf 13221666949) (lf 136355548954736) (lf 13221666949) (lf 13221666949)) (lf 132503030833321) (lf 14698569883) (lf 3359063)) (node (lf 10403111059) (lf 12550824091) (lf 57731273498665) (lf 117657945423896)) (node (lf 102814874558611) (lf 1613893) (lf 62129856913457) (lf 15436374118)) (node (lf 88859811084653856798556166) (lf 5302181903) (lf 141304358969569) (lf 139650862661696))) (node (node (lf 22541666164743) (lf 12550824083) (lf 140202833862863) (lf 3441009)) (node (lf 10537345173) (lf 106115557073053) (lf 66527500509225) (lf 10469531676)) (node (lf 105014032031887) (lf 127008023060679) (lf 2056419) (lf 117659019165736)) (node (lf 10920940892388331913224) (lf 62128917192777) (lf 9482770504547611443392) (lf 16912449603))) (node (node (lf 92919001391241) (lf 12819292327) (lf 1843297) (lf 83572547584016)) (node (lf 47832446984199) (lf 69823350956063) (lf 909419) (lf 100066161770526)) (node (lf 1946361873) (lf 114912455614661) (lf 17114833147) (lf 12080414772)) (node (lf 11611185293) (lf 132505178546321) (lf 3277077) (lf 15772336214)))) (node (node (node (node (lf 1597575) (lf 15435915366) (lf 1597575) (lf 1597575)) (lf 35737416605737) (lf 188022327394326) (lf 3547567)) (node (lf 5435957257) (lf 16711688361) (lf 128108608413863) (lf 139647641436176)) (node (lf 7896026205551489900678) (lf 9371806279240076607646) (lf 132507192058063) (lf 12886237248)) (node (lf 55528088969221) (lf 7315529805) (lf 141304358756543) (lf 12885450816))) (node (node (node (lf 9597689991) (lf 139654620758136) (lf 9597689991) (lf 9597689991)) (lf 132503030800529) (lf 69825498701911) (lf 3539287)) (node (lf 1220629) (lf 35738222026805) (lf 66527500755017) (lf 10201423896)) (node (lf 981886983952621714) (lf 13758963909) (lf 13577312605488242360368) (lf 16643981347)) (node (lf 127004935774343) (lf 16040730831) (lf 141304358772929) (lf 14362894422))) (node (node (lf 40133852274697) (lf 12685058213) (lf 122610245099679) (lf 3375481)) (node (lf 10537312389) (lf 139100905971885) (lf 136904835915977) (lf 123155772080156)) (node (lf 999886538786652302) (lf 118211393151111) (lf 1728691) (lf 15771959336)) (node (lf 10994736881380318609442) (lf 123709085573321) (lf 3195139) (lf 117661166649416))) (node (node (lf 86321394720901) (lf 855784546461073558) (lf 15101313232) (lf 10939924496)) (node (lf 87421443301511) (lf 106115691405471) (lf 2056427) (lf 109961766567966)) (node (lf 6510092317) (lf 114912455598217) (lf 17114816699) (lf 136351522422836)) (node (lf 8707709976289488437388) (lf 8855446076609906933904) (lf 3178789) (lf 139652339056726)))) (node (node (node (node (lf 1409359877) (lf 138553901154406) (lf 1409359877) (lf 1409359877)) (lf 62125695639569) (lf 122060220809414) (lf 3457353)) (node (lf 7674638247921714299016) (lf 1116998272919339160) (lf 1071984270166999206) (lf 10939990040)) (node (lf 1261021641035644936) (lf 1153027620231151792) (lf 132507191861423) (lf 13423108168)) (node (lf 774711505958748292) (lf 14027432077) (lf 1153061709118423230) (lf 123158187999296))) (node (node (lf 10134610055) (lf 8855234388183685070992) (lf 69825364418639) (lf 3359079)) (node (lf 10182836931262867980292) (lf 106115557187741) (lf 62129454227529) (lf 138548666662936)) (node (lf 86321998758028) (lf 1630279) (lf 141303419363505) (lf 17046683683)) (node (lf 127005875298439) (lf 13893165199) (lf 141304224686305) (lf 1597540))) (node (node (lf 92918464454791) (lf 1499191) (lf 140202699579551) (lf 3539321)) (node (lf 1237015) (lf 9298023808194401632412) (lf 136905372803241) (lf 131951865233436)) (node (lf 2080612377) (lf 8486430125394151096454) (lf 991285) (lf 139649252048936)) (node (lf 1532079) (lf 132505178595473) (lf 3293443) (lf 15772221512))) (node (node (lf 112710479126669) (lf 16711606453) (lf 17181712592) (lf 105562780467216)) (node (lf 118207768879239) (lf 106115691307167) (lf 62129722662957) (lf 126454441230366)) (node (lf 6510092305) (lf 1044945627757707400) (lf 1153060609606910140) (lf 12214362166)) (node (lf 11879702695) (lf 1728659) (lf 3457321) (lf 15772418144)))) (node (node (node (node (lf 11074084997) (lf 16643981419) (lf 11074084997) (lf 11074084997)) (lf 106114751783057) (lf 999917328870719638) (lf 3293515)) (node (lf 10134659219) (lf 12685107355) (lf 1908841) (lf 105563317338136)) (node (lf 84122707067016) (lf 1614019) (lf 140203773255855) (lf 15033720928)) (node (lf 56628003282983) (lf 1062963875027648652) (lf 141304359002353) (lf 15772155968))) (node (node (lf 13355901063) (lf 12550840499) (lf 123710025195679) (lf 3539303)) (node (lf 10537312403) (lf 139100906021021) (lf 57731139051561) (lf 92369446043676)) (node (lf 1302559) (lf 56630687883271) (lf 9445818464107210014928) (lf 105564391079976)) (node (lf 1384489) (lf 8781650092566125265038) (lf 141303956250817) (lf 16107044931))) (node (node (lf 84122371432581) (lf 1396149973036613654) (lf 9371954918371161194654) (lf 3441023)) (node (lf 47830433718279) (lf 35738356211759) (lf 1080992019110232232) (lf 10603487262)) (node (lf 4362330137) (lf 99135754491495030974873608) (lf 2039929) (lf 13087703092)) (node (lf 7315234853) (lf 123709085556881) (lf 3482023) (lf 139651399532616))) (node (node (lf 112711552966797) (lf 16711606425) (lf 61029808136231) (lf 117657408552976)) (node (lf 118209782145171) (lf 140200551866551) (lf 139104127393965) (lf 139648580960286)) (node (lf 1368227) (lf 1695949) (lf 2089087) (lf 123157516910646)) (node (lf 12819226791) (lf 1720516) (lf 3309867) (lf 139653010145376))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x52419c33b0815 0x117241ac05500be 0x153c210826f082a 0x10861768584882b) (w 0xbc617882f903b9 0x105a040c39b0101 0x1974313483788a6 0x121241dc6131073)) (q (w 0x177e31585df0c76 0xcec25981a30822 0x20fe32e8600907b 0x73c175819d04b1) (w 0x174c2f785fd0322 0x42e585d10b9a 0x67628485828323 0xcd2175c5490b25))) (q (q (w 0xfd41ff8401004e 0x4f414f812e8bdf 0x20e42f44841826e 0x177432f85849087) (w 0x2fc00a45dd8c52 0x21161ff8401004e 0x15d4423c5490801 0x212e072825a9093)) (q (w 0x1062426c5670ae9 0x197432d484f81e6 0x48405e813490a3 0x2156072840e90a7) (w 0x107242bc5dd0819 0x100a42cc4410682 0x1cfa42dc0d30662 0x213242ec7a30526)))) (q (q (q (w 0x1dc43b9885f8b3a 0x16cc3cb48618ede 0x17043d248638b6a 0x772432c8630ffa) (w 0x15e2433c2ef05ee 0x1002434c5670b46 0xa4442e486b8196 0x16a42ce87a490db)) (q (w 0x20c42da87a690df 0xa343a9486f90de 0x15e2146c85d10da 0xb14434485d8ace) (w 0xa1c145875290e3 0x159c167857890e7 0xc240ee48758b42 0x21e62ce856490ef))) (q (q (w 0x1e8a43dc4a90a5d 0x21bc416882f0b46 0x18ec325862a90fb 0x22060d6849890ff) (w 0x1ad2441c3470835 0xa3434c869f051e 0x221619783fe851b 0x21cc39d82930edd)) (q (w 0x15de2b3857690e7 0x1612443c3490839 0x168442e488985c6 0x223625187f09117) (w 0x101a447c0cb0d81 0xf8c23b4891865e 0x225632e86449127 0x1dca44bc0cb0edd))))) (q (q (q (q (w 0x30400a48998196 0xe9e1d3840a9137 0x15e244ec3490029 0xfcc200489f858a) (w 0x228e16885789143 0x213a452c56b03b9 0x31c447484f88ae 0x1cec13d8758911f)) (q (w 0xa1c13a873c84f7 0xe4c1bc427b84f6 0x1f1400a48a786ee 0x13ec2be47c58e62) (w 0x22ae1a4841a9153 0x227217fc2ff03b9 0x197431b489d8642 0x22be1498756915b))) (q (q (w 0x73a458c5690855 0x112c23a45ff8bfe 0x196e44a865a9167 0x22562f286270819) (w 0x1bb637086ed0029 0x22d61a683430f9d 0x97245bc5590fa5 0x1f4a45cc5e50c02)) (q (w 0x22f63b088bb8aba 0x1f8a44dc0d31135 0x23063b188bf8aba 0x230e1fa88910715) (w 0x231e44d88c58802 0x23063f3817f1182 0x230e06388c31089 0x166c28285410b89)))) (q (q (q (w 0x231619088c49193 0x232e06480bb0029 0x47a462c321118a 0x46c0aa406980d2) (w 0x59433f86f10136 0xfcc20c411b82ee 0x232e4658400919b 0x1aaa467c1211069)) (q (w 0x234e35b88d18ab2 0x1a72465c3f31195 0x235e34d88d584ee 0x235c13f828b0eb1) (w 0x232e0bf88ca91af 0x96246cc55b0d6d 0x2e400a48db85c6 0x5bc34840b98186))) (q (q (w 0x237e212845a91bb 0x23860aa814d0766 0x18ba461c3431185 0x238e30484130bc6) (w 0x1040bf83431189 0x23961fa838a918b 0xfdc20380cf0029 0x5fc46348e7908a)) (q (w 0x23a62ae86aa918f 0xd0c46388eb8d36 0x23b635880410642 0x16d4477c16f0d3d) (w 0x52478c56511b2 0x100420c8027013e 0x123c47848f387fe 0x59434948f18d36)))))) (q (q (q (q (q (w 0xc842a4884491eb 0x23c4348804102fe 0x23e646c869a91ef 0xc841aa83f31089) (w 0x236247dc04102fe 0x123c2b282950b6a 0xd6a47ec1bf0d36 0x17942038613064e)) (q (w 0x189c06783c7098a 0x10bc20580150d66 0x23e435c83f70b62 0x99c132859b0aa2) (w 0x5fc19b832111fa 0x1a9424884930082 0xecc47b848f0aca 0x1a4447d834d0d4e))) (q (q (w 0x102a47cc8ed11e2 0x96430385e10c5a 0x199a2f0c2e3085e 0x182c18982190136) (w 0xacc12c86010bca 0x166c35b86b305b2 0x178435c859d0b4a 0x72c0d681c90d3a)) (q (w 0x1a9c47c828d0d32 0xedc1d5834d0766 0x23c434888f711f6 0x66c19b855f0d36) (w 0x123c2b288ed0926 0x15942ce88d28397 0x237647d88dc8567 0x197c314c6510c51)))) (q (q (q (w 0x237247bc40b11e3 0x1ae42f086a7069a 0xa1446b869f0566 0x66c19b81cb0496) (w 0x102a0e5c8ed091e 0x159c2c942b38c4e 0x197c328860291bb 0x23b62c282590c07)) (q (w 0x42fe864d0ba1 0xace21782b28c9b 0xaf615e82cf03b9 0x10aa47cc42f0815) (w 0xb4c0ee48fd824a 0xa9418648ff857e 0x1762186c155029e 0x90405645d98bb6))) (q (q (w 0x90e12185508bb7 0x181c316c6350c59 0x240e031837a9203 0x241625c818d0381) (w 0x1542483c2e311d9 0x79429f49098ad2 0x123c2b2490b8a8a 0xa8e1518550921b)) (q (w 0x14fe29f890b0a09 0x7260fb81c90371 0x972485c56f03b9 0x384208890f9202) (w 0x58447086e89223 0x18d430c48e188ce 0x7141b185f90c33 0x131431ac3c70bf3))))) (q (q (q (q (w 0x24443ba4913842a 0x17b62f185ec9223 0x17462e985d10001 0x174e0ff81f7062d) (w 0xd8248ac0531225 0x48c0a84917897e 0x246e0ba87929233 0x17ea48bc053122d)) (q (w 0x178c30445fb8bc6 0x18260d581dc8bc7 0x24761e384c506c5 0x19340e7491f80a6) (w 0x24861e3835a8c9b 0xd820e7c5fd039d 0x12fc40345fd80a6 0x14c48e83611247))) (q (q (w 0xad615a81dc923b 0x249616682bb03b9 0x2032324c64b0c91 0x20a2493c80b0b3a) (w 0x20aa494c59d0b4a 0x24a649488310b62 0x23f2495c54b04a9 0x2412496c56d08a2)) (q (w 0x18641ad4905842a 0x185e3258616925f 0x36c12f45eb8bd6 0x5d40b586c49263) (w 0x17342e580009267 0x173617689308b97 0x103a2fbc64b0bed 0x24c6070890f921e)))) (q (q (q (w 0x166a485c4ef1215 0x19fa49ac56d08a2 0xb8412f4937809a 0x24ee2b385949273) (w 0x1bd20e4c17f0391 0x5d43ca493d8aba 0x23ca4a0c42f127f 0x1040bf832107e6)) (q (w 0x23ce21685b51282 0x245445a88c10f9d 0xc843ca87e90e8e 0x22d6020819b066e) (w 0x23060d6826b119a 0x1fa43a389150f9d 0x179415949418f2a 0xedc0ba88e08567))) (q (q (w 0x2386190840906aa 0x23041d988fb1265 0x16742da804111c2 0x9ac0e5890d0b62) (w 0x22141c5426784ce 0x1cfa460c5510ad2 0x239c49948e182ea 0x230647288c091cf)) (q (w 0x1dac40e89051009 0x239a460c8c10f3e 0xcbc46048e58b6a 0x16c42da85f511ca) (w 0xd0c45a88e10566 0x6b41328267068e 0x66c0bf83370642 0x16c42da84910082))))))) (q (q (q (q (q (q (w 0x1e02132c1cb121a 0xace3ac82678aba 0x1e62248c5b51265 0x23063ad88b58aba) (w 0x124442283f3127d 0x16d4020817f0642 0x12440ba89108923 0x994479819b066e)) (q (w 0x9960e5890d0b6a 0x72c132817510dd 0x231a132c90d0ae6 0x24543ef84918686) (w 0x24a441282890eae 0x15cc0cd833710de 0x231e19080410b3a 0x124602083210921))) (q (q (w 0x239619088a106a9 0x1794309891d1235 0x101c19388f90c4e 0xc840bf80411136) (w 0xcdc0cd81bf1282 0x16d424888e5069a 0x5fc020889b0b62 0x243413288c70642)) (q (w 0x9dc0dc45e58396 0x6fc2f281d90c4f 0x1796132804102fe 0x9942f2828911c1) (w 0x72e0e5890d0b6a 0x1592132c5590e95 0x166c28285410b8a 0x124c2478285108e)))) (q (q (q (w 0x119c0e5817f1136 0xdfc0fb81ff03a2 0xc841aa83b30756 0x179602081d90922) (w 0xfcc422828505ad 0x1040bf83210bca 0xb5e0eb81d10396 0x5fc020889b1141)) (q (w 0x152c46445e58642 0x15042cd85c4908b 0xa420185050a92 0x15944228255032e) (w 0x5fc44d8493091e 0x74423381cb0512 0xdfc16b81f703fe 0x17941aa83b30756))) (q (q (w 0x1040ec84910642 0x5fc1448627050a 0xc1c2cd42d78082 0x63425f81c28923) (w 0x179609081388a83 0x972313c0750131 0x1e92422c41901ae 0x8b404c48c78ab6)) (q (w 0x23962ae880a9193 0x10bc3ab48e78396 0x9142a848f38e8e 0x48405648fb87ee) (w 0x166a488c0bf121b 0x15643b349158602 0x25062ad82d7123b 0xb5c4a088e70ee1))))) (q (q (q (q (w 0x1dc1f541cb8396 0x184a16bc0930136 0x17c04a48e78cba 0x250e02889129283) (w 0x17d24a2c27f0395 0x180630089478cba 0x72c02083211195 0x1cf42f087469197)) (q (w 0x1fa42f087869293 0x253614981ca9297 0x114028809b0ce9 0x46c2f0877b1226) (w 0xeac1d983371296 0x16c42a2411b876e 0x7dc0ff811b1297 0x66c4a681b91292))) (q (q (w 0x124c247833702fe 0xd541d589450396 0x46e02083211196 0x20d44a4c3f70801) (w 0xeac190809b023a 0x85c31a411d876e 0x131408e867700a2 0x66c2da87930f42)) (q (w 0x7dc1908355066e 0x1040bf81bf0372 0x6e40fb894b0aca 0xd541d5817f037e) (w 0x46c43680410642 0x72c249848f0abe 0x1a3a08dc8cb128a 0x244c02280510136)))) (q (q (q (w 0x25340dc875703ee 0x167443789290fbe 0x251419b817f0336 0xc841aa83b70756) (w 0x232c08d85650082 0x49409c411b891e 0x6e40ec88c4823b 0x1040bf811b0526)) (q (w 0x47a08dc9450396 0x1a34079814d119e 0x2e40b281770dfa 0x1fb4020832102fe) (w 0x1b6c0cd83370bc2 0x6e410081ff02de 0x5fc14887a50526 0x1a3205cc78b0082))) (q (q (w 0x244c022805105ae 0x7240dc87550402 0xd1c1a687dd0526 0x10419b817f0336) (w 0x20c42d2892908ce 0x46c0e580b910de 0x208c46140f3928a 0x7660bf83210082)) (q (w 0xeac022809b0d19 0x1f741aa89131286 0x6e43aa820103b2 0x5fc0cd82930392) (w 0x24a40208321066e 0x25140e580b910de 0x1b6a079c11b01e6 0x21bc07981d982de)))))) (q (q (q (q (q (w 0x251408d81cb0172 0x2e62ad848f0aca 0x3ce15482a70aa1 0x245208dc06f1281) (w 0x240420742a78ade 0x11404d426184c2 0xeac4a189130ce6 0x66c46283550ec2)) (q (w 0x1dac0208321066e 0x1dcc2d2876d0eb6 0x6e43ad82010bc2 0xa4443981c90ec6) (w 0x9fc46b828b0526 0xcdc2af817f0336 0x2e40e581110082 0xb0415a40b99196))) (q (q (w 0x123c05c85648397 0xad6222846e8173 0x1612160c55b1061 0x71216bc43905ce) (w 0x57433a448f80a6 0x18d6044809a8927 0x14ba41ac5090b01 0x194432f465b8cb6)) (q (w 0x14001810a90db 0x231603a813c9187 0x106a465c51b03b9 0x106a467c0ff07f6) (w 0x13433e491387e6 0xb1c0ee491580a6 0x112c2cb42b7856e 0x250e1da8522858f)))) (q (q (q (w 0xd8244dc3211135 0x194432349459076 0x108621c84208c8f 0x18e4328865f0b11) (w 0x10e44a5c4830b13 0xf6423b494d85da 0x21b64368638929f 0x102a2c4c5890901)) (q (w 0x192c31d49518c56 0x192e1e984748c77 0x11d24a9c44508e9 0x11c24aac3d30882) (w 0x251c31b49578876 0x25660108406928f 0x14c430ac6470c29 0x191e02883cb06ca))) (q (q (w 0xaaa4adc0890411 0x48c09c42ab8246 0x131c25887d492bb 0x9b401e81b892bf) (w 0xcec3ec426d83fe 0xd424c49618fd2 0x100e065840292c7 0xe5423b496587e6)) (q (w 0x17662ec800092cf 0x25a626184bd100d 0x9824a6c5091299 0x2240aa42618676) (w 0x25b6042809a92d7 0xde217fc30505fd 0x18b4209496f8696 0x185429749718cc6))))) (q (q (q (q (w 0x25d6284852c92e7 0x25de16c85070b35 0x14c2306c60f0c19 0x8c09e460f8796) (w 0x25ee19d848492f3 0x10e416b88f10819 0x25fe485859492fb 0x260640382170d05)) (q (w 0x436087800b0219 0x43e31b88e706c1 0x77231bc6510c71 0x242a15cc2c90572) (w 0x18e62cc85970a2a 0x194626384c30fb1 0x165a43bc8770c71 0x239e48581dd0602))) (q (q (w 0x260e01181e7032d 0x9b2040c0250101 0x5f44c1426d82fe 0x6ee0bf81ba9307) (w 0x15c2124c1810491 0x13ac290457189de 0xd5e19083568a43 0xd5223cc32508f1)) (q (w 0xc7c19a43558642 0x6e60bf81b8866b 0x148a0dec17f0379 0x13a4281452389d6) (w 0x140627485008a07 0x65a282c4e90a09 0x5f40cc419782fa 0x250e27589428333)))) (q (q (q (w 0x6a227cc4e509f1 0x5ec0d341a982f6 0xcb618d832c834f 0x24e24bdc4a512f5) (w 0xe242f7498581ca 0xe9e21b83a68713 0x6422f7c2170c8d 0x175c000419182f2)) (q (w 0x173e2e780008baf 0xdf2000c5d50001 0x187c1be45d58c3a 0xdf6310837c8c3b) (w 0xea632e86230751 0x17522e7c6590b9d 0x190c00045d58cb2 0x175e31885d68003))) (q (q (w 0x5230ec6310c39 0xc7c00a43238646 0xc6618c8014863f 0x52190c3210029) (w 0xe0400a4325864a 0x187e3a180148703 0x52310c7b70029 0x1e4400a46238f56)) (q (w 0x190e3e480148c63 0x52323c7cd0029 0x1ebc00a46598f82 0x1d0e3bc80148cbb) (w 0x523bcc7bb0029 0x1ecc00a46a38d46 0x1d7e3af80148f23 0x5233dc67b0029)))))))) (q (q (q (q (q (q (q (w 0x4c1c540158d92 0x1b26389838a8027 0xe2a004c0090715 0x1ca4364400f801e) (w 0x11e60c184788717 0xc9218cc7110631 0x1c0c30f43258306 0x188639186208c3f)) (q (w 0x18c2311c7170c45 0x1cd432146318e1e 0x191e39c86468c87 0x197232cc72d0cb1) (w 0x1c2c3a1465d8e36 0x1c4e39387788d93 0x1e42351c6970d45 0x1c1c3af47278e3e))) (q (q (w 0x19be337867a8e53 0xe2200ac6bd0029 0x13142f743898706 0x3c00483228bdf) (w 0xfdc17585130cf7 0x1d0c223867a8e87 0xfdc1fa84e909f6 0xc8a33dc4011092)) (q (w 0x100420383f70662 0x131c25e87d28e87 0x3c00987c48ebf 0x96a3bcc8210012) (w 0x1eae33287918bc6 0x394210c2ed0842 0x10f4223800e8f5f 0x1ede0f585788f67)))) (q (q (q (w 0xe642a487bb8a06 0x1f064248401080e 0x187a3e4c2ed1095 0x183a3e6c0bb0192) (w 0x1da2307c21909e6 0xc2a4c3c7610676 0x159c46e8597040a 0x12d426087d29313)) (q (w 0x128c25a88129317 0x1eee3dd8574931b 0x263e2a985551015 0xc7a4c8c4470c95) (w 0x264e203886b07ee 0x15544cac5570ecd 0xffc1cc87ba932f 0x266e42685671333))) (q (q (w 0x3ae07a80eb0e51 0x151c24e85070b05 0x26764c1813c81eb 0x140a4cfc3c706c9) (w 0x79445249a183d2 0x1932452c57d0af2 0x165a0cfc19f034a 0x87c0ee464d8ace)) (q (w 0x68c24142298452 0x15ea4d2c5091347 0x1dc12a85030a96 0x269e09e898300ea) (w 0xaaa294c5290b05 0x10b42c949a9847e 0x139c29649ab8a0e 0x5e40e049ad89ca))))) (q (q (q (q (w 0xfe447e49af82f6 0x2b24d8c569089e 0x904056c3fb01fa 0x8a24d9c0bd0242) (w 0x26d633a87850e16 0x13e630e864109f1 0x19063c682fb0dcd 0x190417982f50dfd)) (q (w 0x1906226877885e7 0x2024dbc56b0af1 0x4f420289a703da 0x9524dcc0d10af6) (w 0x26ee068813d1306 0x1a0c36880d1134d 0x14940b581730aaa 0x152c4dc4683837e))) (q (q (w 0x42f349b99376 0x179e06884008003 0xe6c04149bb87e6 0x26fe2aa880c937b) (w 0x105a4e0c5550f01 0x15543cc4347868e 0x271628484829387 0x161a4e3c1a30909)) (q (w 0x1ed24e4c2ed0866 0x15543f149cb8aaa 0x5ac4dc86d8939b 0x20de1a088369373) (w 0x100230ac61506c9 0xfcc4dc49cf81a6 0x6fc29286830fd6 0x26e628484808d07)))) (q (q (q (w 0x2400780130c61 0xb14168893293a3 0x3c32346838d06 0x2724e9c8250012) (w 0x25b24eac06f00c6 0xbec18b496d80b2 0xfcc0bd884493af 0x276606d825a908b)) (q (w 0xcd2443c103110d 0x4f4202839b004a 0x179c36249db81a2 0x40c45549dd87e6) (w 0x277e341898e9157 0x25b64ea896d0f89 0x20b44f0c5591011 0x1a0e34189df13c7))) (q (q (w 0x277e12a823d052d 0x279627e8867062d 0x27760ba816b13b9 0x256a4ebc5ad13ad) (w 0x167c46e495b8606 0x27a6183864c93cf 0x2da4f5c59f0c99 0x115c3d340018002)) (q (w 0x6144ef40b78dd2 0x27be02981c293db 0x15f24f8c2bd04a9 0x152c2bc49e593ca) (w 0x27d616289f384aa 0x15824fbc2dd0b09 0xd8a4fcc5f70ca6 0xa418f49fb80a6)))))) (q (q (q (q (q (w 0x27fe1e4836493fb 0x9ba500c9bb0da1 0x3c3104a038366 0x2802502c0090026) (w 0x71a500c55502d6 0x220a024c18f0092 0x34c321418f87e6 0x281e30c86549107)) (q (w 0x2792504c99d13bd 0x19f437785b90462 0x1f743ec87170fae 0x27960be89fc8faf) (w 0x23724e8c79f13a1 0x13f42bb49fd8a26 0x154c3d24a0b859e 0x22c1eb8098941b))) (q (q (w 0x28462cf885c941f 0x1e62509c0130641 0xb444ef4a1582ea 0x167c50549df81a2) (w 0x24007865c942f 0x27323f3c7e70026 0x41c20d4a019402 0x3042004a198692)) (q (w 0x28761f9841e9437 0x96a50fc56b0af5 0xbc44bf4a21907e 0x25fe2d6822b0442) (w 0x15f2511c54907fd 0x15644164a2589fa 0xd1e1f98346944f 0x2212514c341082d)))) (q (q (q (w 0xfcc4ed4a2b87e6 0xf9c4b64a2d8586 0x1a2c4d98231145a 0x5cc36c87a30df6) (w 0x209c0b5817502c2 0x1a0e3418a010fd6 0x193446e820511cd 0x2419a496d9416)) (q (w 0x1e042ac878a9403 0x28b6171825a9417 0x14342c98547092d 0x1252517c4c90b4a) (w 0x143405c85930a8e 0x28be2d284c9145e 0x962518c5e30c7d 0x4c4e94a338bc6))) (q (q (w 0xfcc1ff49d3904a 0x28de2648564946b 0x16942b24a398b4a 0x1f2c22b86ea9477) (w 0x15de2ce8576947b 0x772491c4c51245 0x106a51fc22b0442 0x34c00a4a4186a6)) (q (w 0xa144ee401581a2 0xd041a48a1293bb 0x9544c181349427 0x291611180989487) (w 0x2074009800f0cb1 0x2926510860a948f 0x1e64525c5590f49 0x293e2ac8800949b))))) (q (q (q (q (w 0x1882528c3f310b5 0x115420b4a538ab2 0x1641bc4a558682 0x56060801494af) (w 0xe2a52cc5590c85 0xc9419081811212 0x28861718a2094b7 0x126424a82030371)) (q (w 0x1641f3837894bb 0x2986276847894bf 0x2032531c2050a41 0x28c412f4a658ab2) (w 0x29a61fd832294cf 0x1a0a535c5591061 0x144c29f49dd93ba 0x29b603b813c8a7f))) (q (q (w 0x262537c4fb1099 0x29ce1118a718112 0x29d628a83090b29 0x95253bc5590fc5) (w 0x159253cc9830a9e 0x277449f4a7b8b62 0x277606d86f0927f 0x1a0e3418285127d)) (q (w 0x27fa53ec3af0a45 0x9cc3c049ff809e 0xb8412d4a7f8e96 0xe6419a4a8181b6) (w 0xe941d084809507 0xc6c1ad87a8874b 0x7404c4a85863a 0x113420b401d8136)))) (q (q (q (w 0x24e606d8938950f 0x2a2624583b506ad 0x112423ac3cf08e9 0x2a3629085949517) (w 0x183a547c5b70ae9 0x25fa307c3cb0c2a 0x2a242c946158a1a 0x258e01989629513)) (q (w 0x2a463a584b50ea1 0xc8a549c5a31275 0xecc1ab4a9580b6 0xfec54bc41b0832) (w 0x2a66284858687f7 0x2a6e3a284af0e99 0x1202014c029032d 0x26ae19d88331356))) (q (q (w 0x101254ec0750139 0x13043a84a9f87ea 0x125405c84969543 0x34c060861e8173) (w 0x2a9643684829547 0x1032553c2cb10d1 0xe9c1d44aa981c2 0xce641c850b0672)) (q (w 0xe9e208887f0901 0x160a1d4c1f70379 0x51409b450b90da 0x2ab60bd82589557) (w 0x11c2557c0e1081d 0x9c2004ab18b82 0x4943754ab387fe 0x5840b586c78d8e))))))) (q (q (q (q (q (q (w 0x2ade2ac87b4956b 0x2acc20080a10631 0xb8c2ee4427884e 0x271c3a04ab9885e) (w 0x1efc26484d70f72 0xc7424f835b078e 0x2aee31d86170636 0x39416b843912e1)) (q (w 0x1e443174971863a 0x2afe28a8598957b 0x101a560c3e308d9 0x1b1a561c0cf0662) (w 0x11ca363c16502de 0x2b1e2db8ac587d2 0x166a42ac31d10a9 0xd0c24a4ac98ace))) (q (q (w 0x2b3628685929597 0xc7447c842f0bb9 0x213e1f9884e959f 0x2b46061805f023d) (w 0x1662569c07d1081 0xc6256ac513088e 0xf4c56bc0130012 0xc74263836095b3)) (q (w 0xb2c2be4adb8636 0x2b7e18e89c695bb 0x158256cc3dd15b1 0x14c2638adb140e) (w 0x2b6e2258598940f 0x2b8628984590b31 0x2b8e3278839155d 0x2b9605080cf0631)))) (q (q (q (w 0x1202573c5671145 0x15e2574c5090a16 0x159c2ce812d053e 0x2bb60ba87b095d7) (w 0x23fc0978309058e 0x159c5758579053e 0x2bae3de87110b3a 0x1eb4577c3f31565)) (q (w 0x1f2c1718319159e 0xe545004aeb95d6 0x11dc3a184070892 0x4bc0968ae508e2) (w 0x15242bc8575053e 0x1ef438885b31566 0x15743ae43198632 0x2bc63da828b15cb))) (q (q (w 0x1ec45758af38d42 0x159c53a43198632 0x109c18c877694eb 0xc663c789cb0f86) (w 0x109e3ae855d0f69 0x272c3e18319050a 0x10641d9841a8633 0x28ee26a8a3a95d7)) (q (w 0x2ae05080ab0801 0x104c31785e31095 0x2bde2ce864c95eb 0xc6257cc4cf0ac9) (w 0x2adc3e340ab8156 0x2bee2ad875c8633 0x1d02055c0ab0631 0x2b7a57ec7b915be))))) (q (q (q (q (w 0x1c4443b4aff8966 0x141c24047118f7a 0x2b663de8ad890ef 0x2c0615482a50b2d) (w 0x2c0e2ad828b0eb9 0x2bd617080e515e9 0x2ba2582c86d0901 0x2c1441a4ae9863a)) (q (w 0x2bea582c31d0a12 0x2c1e3c78afb850a 0x2c2631d86611112 0x104a57dcafb0f8d) (w 0x11143d6841381c2 0x197c314815f0dd6 0xc7457d878f1112 0x17042b24b0b885a))) (q (q (w 0x104e18e8412961b 0x1592587c2ed13b1 0xb8c0ce4b118b7a 0x2c562ad87c69627) (w 0x106258bc3f3082d 0x2b9258cc417007e 0x11e4079812d0bce 0x2c64212800b0f6a)) (q (w 0x3ce3de80ab07e6 0xffc23cc3990a05 0x75414f82a90af6 0x132420d8145025e) (w 0x2c6421280f306a6 0xc64055800b07e6 0x5161f98b1881e7 0x1ea2572c4ad15d1)))) (q (q (q (w 0x28f44558b0915fe 0x2c0c350815f0dd6 0x1d72581c42d07e6 0x1d04584c55b0512) (w 0x2c12581c1451606 0x16a43df87cb095a 0xa3c3a085650b7e 0x5142168b030f1e)) (q (w 0x142417185889607 0x16743df878f0f96 0xc742b285b10b6a 0x1efc25087b48b13) (w 0x10b42c485650b62 0xb8c57445898eee 0x2c0c2c487c695d3 0x3cc0558777028a))) (q (q (w 0x6d41dc85228b13 0x107a581c499092a 0xee42304b1b8206 0xf4212849b0b1a) (w 0x159420d8b190206 0x1a8258ec54d06a6 0x169c07b87cb1616 0x159420d8b190b66)) (q (w 0x2c2e1a9854d163a 0x2c2c24c803d1225 0x3cc2c487b906a6 0x106a079c0ab0eee) (w 0x169c2384589807a 0xc5c14782369617 0xf7c33c81630f1e 0xa942ca850d08ee)))))) (q (q (q (q (q (w 0x7540eb829f0552 0x112c3d986eb025e 0x169c00587bd084a 0x8de57b831882c7) (w 0x58c58541438286 0x25cc1b041638156 0x1ea40228215078e 0x134426780430e82)) (q (w 0x141c246848b093e 0xc6c18e88dd0aca 0x1e3c18c8a2f0f7e 0x50c11b814705f6) (w 0x8de2ce83188287 0x1b1c35082910f1d 0x2c040a1812f156a 0x1ec4055800b046e))) (q (q (w 0x2aec4a8414382c6 0xa7e18e84cf0f52 0x10b414f82370ac9 0x1ddc0b187b10286) (w 0x2bea0a1c0f30f5a 0x22243c741638b6a 0x10bc316866302c6 0x2aba0b1c31d11f2)) (q (w 0x14c14fc3611076 0xa2c3a086a1098a 0x123618d831d0512 0x1ec4363c5b30631) (w 0x109a0b1c7cb02c6 0x28dc3df448d891a 0x58c57c87a9091a 0x3cc3d687770286)))) (q (q (q (w 0x1e3c2558ae88287 0x16f42e087cb0f7e 0x10b423641638b4e 0xf74007448d8782) (w 0x11c423b8425075a 0x1f2c2558b049077 0x20ec216844b0f7e 0x2a324a8c7bd08e2)) (q (w 0x11940eb82a9054a 0x20ec21283ad025e 0x4be005847108ee 0x1ec43de816312a2) (w 0x298c2cb41638f72 0x1ef409742a58b26 0x25c43c7412f8f62 0x4bc2d385c10f96))) (q (q (w 0x4be3d887ad0dd6 0x1d7457282890e81 0x1efc3c7855b05c6 0x16f42e087cb0f8e) (w 0x2b92154c5a70b66 0xaa42b2446585c6 0x1ddc0a187b90f62 0x3c2128ab09077)) (q (w 0x1d02212ca8b129e 0x135426d87bf08ca 0x1ef4212878f1076 0x58c3d482a9025e) (w 0x3cc0a187b90f62 0xa92212c7770156 0x159c2b284d51516 0x10943e583190896))))) (q (q (q (q (w 0x58c3d4812f0552 0x1ddc07980ab0f62 0x2c1a097c1430f72 0x23b20b1cacf05c6) (w 0x24c2154c2e30346 0xa3c35087410346 0x2aba212c31d0522 0x24143ae4465863a)) (q (w 0x68c212828b0f1e 0x17ec31684650d42 0x1d0456f863f0c7a 0x135426d87b50f7e) (w 0x3cc3d68565093e 0x10960a187b90eee 0x26c58081e30e21 0x19e43df8085012a))) (q (q (w 0x11421686eb0f96 0x23e41e083c9078e 0xd6c1b0883310aa 0x2bfc31e86190c5a) (w 0x1c4618d831d0966 0x20ee23282930d41 0x19e43df822f0a89 0xf041e483c70a0e)) (q (w 0xc6c18e835b0902 0x8bc25287b4845f 0x18ac30b863b1576 0x1ea438887411076) (w 0x3cc3d680ab084a 0x4bc0a187b90eee 0x1e3c21788888157 0x23c42d285bf0f96)))) (q (q (q (w 0xc742d287cb11f2 0x10962178834845f 0x1674388cb090f8d 0x23e447884249077) (w 0x8bc3df883b0f96 0xf1c5424425863a 0x23e411b87ca9077 0x12b456f863d0c5a)) (q (w 0x10943a0822f0f7e 0x50c3dc812f0156 0x1ddc18e80f30f5a 0x3ce4e587c28157) (w 0xd3c20f40ab8156 0x15ac214812c825f 0x50e0638400825b 0x15242bc423787e6))) (q (q (w 0x10963278560869f 0x2b6242ac445110d 0x110c2364887801e 0x24c60078ad691e3) (w 0x221e1e987bd110d 0x11ba3dec7bd1261 0x16ec44f49318892 0x10ec22087bc92a3)) (q (w 0x10f42b6842a92e3 0xeb41d7859892e7 0x39447187c8945f 0xffc2a485748f93) (w 0x22c2471c393072a 0x22c647187bd07ea 0x1d7423b85b31629 0x57c3754a638516))))))))) (q (q (q (q (q (q (q (q (w 0x18a420987ad088a 0x1f2c3c788890cbe 0x10b423b85a70b82 0x1f0a209ca630d42) (w 0x1ee2314c9cb0d8e 0x135426487a915fe 0x104c314846c94c7 0x104e4e587c30eee)) (q (w 0x28b2314c289084d 0xf2c2974a8d81c2 0x1f243754ab58432 0xc7421e843f0f96) (w 0xfe458c46eb885a 0x12742a387ba8f93 0x71457f819b0f72 0x186c30985fb115a))) (q (q (w 0x19e410b805106be 0xebc1d587bf0f52 0x1ef444383cf07aa 0x16cc1e0831b063a) (w 0x85c1c288b0842f 0x2ac3bb8565093e 0x2adc3e385b30826 0x1ef2055c9cb0f86)) (q (w 0x25c41d687ad0dd6 0x2ae20987770156 0x1d044e586290f85 0x238c18c40ab8156) (w 0x1f0c36384130156 0xd6441d40ab9396 0x185c24f80ab0f62 0x136c2678afc842f)))) (q (q (q (w 0x1ddc31d82170f52 0x11943414217893e 0x1ec43bb828b0d42 0x15743ae835f8156) (w 0x18ac26d87410f6a 0x18ac1af4413842e 0x27621afc427042e 0x237449d8a3d05b2)) (q (w 0x26e424087cb0a0e 0x2a1430988ad0632 0x127c18e82930d42 0x1ea41e382170c0a) (w 0x1ee405587b10826 0x1ddc1af874109a2 0xc642b389aa884f 0x2a143e58613115a))) (q (q (w 0x1ee421387ad11f2 0xf1c1af874109a2 0x85c31584130f52 0x2ac3d8831d093e) (w 0x85429742178aca 0x1e3c0558aec8633 0x2adc3e382170b6a 0xb8c2c1421795e6)) (q (w 0x104e06b825a86bf 0x1a8414486830e81 0x102405587b10516 0x15942d88b14884f) (w 0x1efc26a84270eba 0x13542b24427842e 0x1efc33cc5b10c53 0x1efa363c7c7042e))))) (q (q (q (q (w 0x1dda375c2171476 0x1eb405587b102c6 0x1b1c37587cb084e 0x109e0d185e082c7) (w 0x17861f080770139 0x11943158abb0ac9 0x85c3df8777045e 0x58c3d48af10d42)) (q (w 0xa52117c0ab0f62 0x85c3df85bf15e2 0x1ec40df85650d06 0x2bc4350822f0156) (w 0x127c0878a628157 0xc6c18e80530156 0x1a8410b87bf0eee 0x2ae0b187a915e2))) (q (q (w 0x135c2b285b10e21 0x85c3df80ab0e82 0x43e2cf8a748157 0x3ca0b1c59f12d9) (w 0x15543e140ab8156 0x85e1ab841681e7 0x1062117c0cb1141 0x3e4466446587f2)) (q (w 0x1bae2d0884c8d8f 0x3ce3da8af101e5 0xc4a388c38308c1 0x111c4fe475d8416) (w 0x1eb6183826e8eef 0x1ec60798a070d41 0x14fa3dcc06306e9 0x14fe2d5837f07a6)))) (q (q (q (w 0x24943dec3011351 0x8b411181dd1216 0x10641a98a688f7f 0x1dc09b47cb883a) (w 0x221e0fe85229077 0x23d2458c2d10d89 0x16e42be48f582ea 0x23fc50f48f98596)) (q (w 0x13042b0496d83ba 0x3c00986a292e3 0x176a4d4c6b10012 0xb1a2edc3f70182) (w 0x3a4d5c5490b42 0x204a4e5c3cf07b2 0x24ea260c4af0982 0x38412d49fd85fe))) (q (q (w 0x77250fc83f140f 0x15e42ba81eb0536 0x20740048a46947b 0x298e1fc8a86948f) (w 0x81e10383bd0a41 0x12e446d8601135d 0x169c3958737042a 0x10321dec17b0b7a)) (q (w 0x15643994a69885e 0x18b453487370b3a 0x1a0c070825d0c0e 0x1c340bd83bd0e3a) (w 0x1c241458695050a 0xef6144870104ee 0x141c38c84570b31 0x1cdc36f82d901c2)))))) (q (q (q (q (q (w 0x24e4556825d0906 0x17d441f88ad11b6 0x1cac3928215135e 0x5ec24f84d5099e) (w 0x1c341de856514eb 0x1c241458695050a 0xef6144870104ee 0x1cce39985590e41)) (q (w 0xcec4bd887f0821 0x1c964e2872490ff 0x27160bc817b13dd 0x1cbc4f7c5550e41) (w 0x25f2543c277150b 0x10b420640dd81ba 0x2ade25e872092fb 0x236a4e2c9f91389))) (q (q (w 0x8544d746018c02 0x120a567c4c31577 0x1c82241c6050c76 0x18045674ad7896a) (w 0x16dc2d0872b0e6e 0x112c238460182f6 0x236c4c287370dbe 0x2b660bd85f5107e)) (q (w 0x19b456fc3e908ed 0x2b3c4d7872b0426 0x1c3455b860115b2 0xa1c141872f0e02) (w 0x1c2411787190516 0x20fc2124601950e 0x2b5c0bd866d91b6 0x1cbc395870d0e6e)))) (q (q (q (w 0x16cc2db85bb0b42 0x15924d7ca870e12 0x27bc39789af093e 0x1cbc4d78564956f) (w 0x29d43864ad993de 0x27bc39789af050a 0x1c24300869515b2 0xb6455649af950e)) (q (w 0x1b7c39b844b15ee 0x27bc397893911b6 0x14c0e185f5107e 0x5ec55b89af0e2a) (w 0x1c24300869502f2 0xa143864601950e 0x18064f7872f0c02 0x1cbc30082890e01))) (q (q (w 0xef4390460193de 0x17dc0e180530e2a 0x5ec070825d0c0a 0x127c144870102f2) (w 0x5e654387090aca 0x5e41dec28b0d29 0xa1449f869482f3 0xa2438081790516)) (q (w 0x5e654286010e3a 0x1cba49cc50d1275 0x2c0c52e493f95ae 0x2aec38049af8ac6) (w 0x16c4144870d0e56 0x193c2b0872f0b6a 0x5e4302883f0bee 0x6742848aa493df))))) (q (q (q (q (w 0x22b40c78724833b 0x271438c864f0e2a 0x1cbc38080e10ac2 0xa0c14282810d2a) (w 0x1c240bd82e30e1a 0x21120c7c0d7150e 0x1a54070871908ae 0x17ec5678701050e)) (q (w 0xb842b086df0cae 0x168c2ce870d0e5e 0x2ab412e818f0e6e 0x2a1c384817b13de) (w 0x19b439b418f82f2 0x16e42cf872f0e1a 0x5ec0c7872b0b62 0x5ee0bc8a870e12))) (q (q (w 0x1c7454281750779 0x24fc395418f8c02 0x5e60bc85b90b6a 0x5ec0bc818f0e19) (w 0xed41aa41798e66 0x141c295417b892e 0xef60bd8880831f 0x18060d7834b0931)) (q (w 0x19b61ce81ed0a05 0x101234ac5b30ac9 0x157438246df8a92 0x2ae4534417982f2) (w 0x1c82382c0e10e03 0x145415c417982f2 0x1c361d684768e13 0x1a8238ac86d1069)))) (q (q (q (w 0x167c49c40f381e6 0x1c662d589908d43 0x2692242c4a30909 0x12844dc471d895a) (w 0xfee00583fa8e43 0x19ea1c3c3870a7d 0x16844cd453f8b56 0x1c9606589928cf7)) (q (w 0x183a272c4e509f1 0x10dc19c44b7896e 0x1ac001806c8673 0x8e40e8823a80d7) (w 0xfc41bf83ee80db 0x117c1c284628473 0xfbe25389a28477 0x21721f8c3f71435))) (q (q (w 0xf0c19c445f8b3a 0x12c425e88008673 0x34442388a288c7 0x183e4af8a9a89f3) (w 0x15f4395c66d0279 0x1cce2d088dc8e5f 0x13e239bc5ab1589 0xe642be48458b62)) (q (w 0x34c128833510bb 0x1e541f9840107fe 0x11b41e083629103 0x20f431e842d0c32) (w 0xcec0d180e112f6 0x9dc3ba48a380a6 0x24cc3cb48a39146 0x1e6424f88451146))))))) (q (q (q (q (q (q (w 0x13243cd85b11102 0x135c39f84d50f26 0x16c42b2828b0d3e 0x210e4218aae908b) (w 0x103a440c3e508ed 0x1202451c33b01b2 0x38408b44818676 0x24fe4028a049273)) (q (w 0xb3e27e82cf0af9 0x14540f58a3d0c71 0x13ec49f843d11ba 0x20143bb888b0aea) (w 0x20ba4afc5670e46 0xcec20749938aaa 0x266e518825c881f 0x20b24d1c89b0801))) (q (q (w 0x263c40449a5931e 0xcd420249b98ab2 0x27be2ac8822938b 0x12ec3ec4a05900a) (w 0x1f1250dc98b100e 0x29d63108a318aaa 0x2082542c51b0b35 0x1fc2410c8050aaa)) (q (w 0x10e42064a878aaa 0x2a1c3fd4a9b81ca 0x2ab62a987fc954b 0x232a55bc5070411) (w 0x19ba465c49d09d6 0x1a1c00780090026 0x1c3638684708d0f 0x11ca55dc59d11b9)))) (q (q (q (w 0x29241894ac587ba 0x196c2c34a4985c6 0x1ee619887b88cb7 0x222c0c4350b01) (w 0x27a2567c3df07aa 0x153420249e98b42 0x67e0bc819e95af 0x173a2e5c1790b95)) (q (w 0x5e42ec45cf82f2 0x17460bc85d08bb3 0x17fa2ebc1790bad 0x5e40e745ff82f2) (w 0x60bc8000839f 0x69a0bcc0bf0c3d 0x252a0d3c5d70be6 0x14ba4a5c5090942))) (q (q (w 0x10bc2c34ad9878e 0x24007872695cb 0xdf2574c7f70026 0x155435a4aed8bb2) (w 0x1c263848a9295e3 0x4f22a5c54b0ae9 0x1822579c1ed03d6 0x79418b460982fe)) (q (w 0x75c16a41eb83d6 0xbfc2cd4afb83a2 0xcc4064840695fb 0x2c06069840495ff) (w 0x2c6a581c03506a9 0x68c12c4b0586a6 0x5141f98216960f 0x13bc27485749613))))) (q (q (q (q (w 0x13be2d4859489d3 0x1daa58ac1a30389 0x155449f4b1b8aba 0x22e60cd88b8963b) (w 0x28601380a10641 0x2c7e2178ab90821 0x20ca519ca330cad 0x15744024b219072)) (q (w 0x68c46d4b238ed6 0x2c6a592c6570bc6 0x1e163c2880504ee 0x2c6e402828b1635) (w 0x1582593c053038d 0x1042c44b29964a 0xa142ad876a8b13 0x1dae2b285b51046))) (q (q (w 0x38417187ab0b0d 0x14243c28823885e 0x13b427580b91022 0x167441285b1103a) (w 0x1dac3cf8b1b0d62 0x13ae2b285b30fee 0x1fdc14486830e9d 0x13ac58d86b10b66)) (q (w 0x13ae4f78b230aca 0x10bc58f847f11d9 0x13b607082e31046 0x2012358c42d1551) (w 0xcd41ff44eb89d6 0xf1c21784688e9f 0x1dae590864488d3 0xb8c07087ab1111)))) (q (q (q (w 0xcec47b88348f0b 0x13ac2b184e88f3f 0xec1ab44e9940a 0x62410781c689d7) (w 0x91407d89108313 0xcfc242424587ee 0x13a441041a5834a 0xe861d0840a867f)) (q (w 0x2332242c04d0799 0x17fa274c105088a 0x109216ec2e505ba 0x214441a42e5915a) (w 0x45a3fbc64f084b 0x27a2023c04701be 0x8040de40df8896 0x1eb418381550072))) (q (q (w 0x1b743d686ba900b 0x257c40648118d86 0x27da40ec7f11016 0x2012410c37d086a) (w 0x112c39b48058896 0xc1c2d585989047 0x23b61688a08904b 0x6a2458c2c51161)) (q (w 0x7ce0e181c703e6 0x11fe2c1847f04bd 0x2b9a47bc2190a61 0x1ae434886b70b42) (w 0x26b2488c69b0d52 0x21c435c495f842a 0x71a4d6c69b0d6e 0x64200bc0170032)))))) (q (q (q (q (q (w 0x10a00cc18d030e 0x37c37a4187810a 0x6463c087f1101a 0x27a636182cb0ee9) (w 0x24ec4fe82f50e1d 0x8340e742f5867e 0x21c43fe41cf8422 0x1e92106c7ff0eca)) (q (w 0xcfc3ad870f13e2 0x27be01c81bc8423 0x1e5a4f8c56913a5 0x1ffa4fbc5b70b72) (w 0x16843cb4a058b76 0x28143d34a098b46 0x68c2434a059412 0x282628d8732890f))) (q (q (w 0xbc212dc0e304b5 0xcfc0ee42f1867e 0x219e19f886683bb 0x249247fc33f11fd) (w 0xcfc0e54925867e 0xade19f82b68397 0xae217fc33f05fd 0xcfc15e42b9867e)) (q (w 0x239e19f88e6857b 0x2292004c33f0011 0xcfc11448a5867e 0x3e19f800e8453) (w 0x1eca009c33f0025 0xcfc0b147b3867e 0x25fe19f897e82c7 0x28fa500c33f1401)))) (q (q (q (w 0xcfc30a4a3f867e 0x284e19f8a128c2b 0x27f251ec33f1479 0xcfc3df49fd867e) (w 0x272e19f89ca8f7f 0x2b3a4b6c33f12d9 0xcfc57e4aa9867e 0x182619f8608959f)) (q (w 0x1a7219fc33f0e11 0x1ca2384c2710506 0x8542984ae78012 0xb7e16f85fe95fb) (w 0x140a106c20d0f2d 0x28442bd839d15e6 0x4c3644b1b827a 0x4c3214b238012))) (q (q (w 0xf3c4e580091657 0x159c58d4b2d87b2 0x3160628b1b85a2 0x2b9e009800f15cd) (w 0x2cbe00480130c3d 0x77255fc309157d 0x8fc4c44b318612 0x240078b2a9667)) (q (w 0xabc15885fe9657 0xac628a82bc855f 0x2a122ffc3090b31 0x86c0494a858612) (w 0x4dc09e814111fe 0x89c0ee4b3580de 0x48c0ee4227843a 0x23fc09e813900ea))))) (q (q (q (q (w 0xc0c17e81dc966f 0x2ce64d6869e85fb 0x193449d83b908b9 0x2f406686a29677) (w 0x13642a24b3d8d22 0x3c59744d987c6 0x2c8e0078b22965f 0x1c9a59fc2710efd)) (q (w 0x2b9a5a0c0fb0202 0x7725a1c43f0892 0x102a48cc2fd1232 0xc5a4a2c33b128a) (w 0x3ec3e24b45947e 0x5ec24c4b478202 0x125a5a4c4d102f7 0xc1451e49439286))) (q (q (w 0x2d3610381529697 0x1f12331c6631069 0x125a5a7c0e901de 0x242c3de4b518a22) (w 0x177c55747bd83ba 0x2d4e22487788bbf 0x1eec2ba839508e5 0x2d562b385a10896)) (q (w 0x5523bcc4510ef1 0x3a43644b5783f2 0x1eec4b3857496b3 0x1c9c01685d692cf) (w 0x2d76074872896b7 0x2d7e36082cb0eb5 0x1de25b0c51f0b35 0x2af4207477988b2)))) (q (q (q (w 0x2af6283849a881f 0x166a5b1c33b0e41 0x1f125b2c155040e 0xcf45764b678242) (w 0x2d660778b5895db 0x9ba5b4c42f0f3d 0xf7423b4b6b8606 0x2dbe4368a9896db)) (q (w 0x1fea55ec3371579 0x1e8c43e85bb085e 0xb6c16f4b718ae6 0x146c184893a85b7) (w 0xb9e1738a9885bf 0x1c2c5ac80c31669 0x9fc3c1406780ce 0x2cd647f85788187))) (q (q (w 0x126200cc18b0031 0xcdc487418b8686 0x2d6624b84950336 0x25fa5b9c4c91001) (w 0xee4326497f8a6a 0x1b9a5bac5670b2a 0x10fc5914b779516 0x253c3738b7708e2)) (q (w 0x253c5a18ab09647 0xa143b94ab18b6a 0xa1413c875896ef 0x24ae4c1892a96f3) (w 0x12624c1c8450eb5 0x25a45484b7b807a 0x2a46328874492d3 0x12625bec51b1525)))))))) (q (q (q (q (q (q (q (w 0xbc45be4b7f9286 0x9725bec2b90592 0x219c5a244838906 0x201c2548800968b) (w 0x143c1c581dc9703 0x15a42b580b90a22 0x2e0e27d84fd0a8e 0x2e16286850f13a5)) (q (w 0x7725c3c4fd03b9 0x88c31a4b898602 0x143e2878aca8c6b 0x23fc169851513f9) (w 0x2b2e51d876085a7 0x2af25c5c1690d9d 0xc045984abd8336 0x2cc619d84268603))) (q (q (w 0x27f25c6c569165d 0x148449d4b8f8a36 0x2e4e224846c9723 0x2a625c6cb8d0f75) (w 0x2c1e5838b958c06 0x2d0a480c9010819 0x23fa5cbc471129e 0x1eea5ccc57905be)) (q (w 0x2dd45c84b9b872a 0xb5614d82d49723 0x2daa5cdcb9b0ae9 0x944de4b9d8366) (w 0x1dde2d08776937b 0x143a261c4c312bd 0x115c0b1450f8996 0x25d6254897492bf)))) (q (q (q (w 0x1ef258ac4b11629 0x13245c147bd924a 0xb4e2cf82d29707 0xe82599c23d1665) (w 0x129424043a18746 0x19e07880668747 0x28f25cfc5b315f1 0x24e2326c64d1412)) (q (w 0x10fc2364a0980a6 0x2e8e59887f09743 0x2e9626284b31025 0x15e42be856b170d) (w 0x10e41734b8791fe 0x10e6171884b0c06 0xde25a9c43f16a5 0x25ac48c4ba780b6))) (q (q (w 0xac44fe496b85fa 0x112c0b142b19422 0x2ea609281509423 0x2eae0b781750d21) (w 0x299e0d18a670e39 0x1bb24d3c2d1134d 0x24009800f11ce 0x237428985150716)) (q (w 0xc245b048e78b3a 0x26744f94b6188b2 0x2eb61ea847293e7 0x27ca130c1a304c1) (w 0x24ac2bd49f385a2 0xb44495c72b027a 0xc324f9c9f30b6e 0x16c451b430d96ae))))) (q (q (q (q (w 0x25b6281896c96af 0x1d325d7c75f0e89 0x118e231874b0946 0x2ec625484b10ea1) (w 0x1d7c5d784bb0e95 0x19445508a90975f 0x28cc55e85868ca3 0x28ce5d0893e8b0f)) (q (w 0x24c2548c43f08e1 0x22343f94931879e 0xaf44db81dc911b 0x12ec25187d4936f) (w 0x1f4c25788008947 0x5a436e44a38946 0x2a8600986ec895f 0x60c39c850d092d))) (q (q (w 0x241924abd82fe 0x2e025d9c00f0026 0x151c2bc498d931a 0x1b4425a86d69703) (w 0x2d760778b5c976b 0x12a63ec84a90fa9 0x1dbc5dbc55d1011 0x1dca5ddc5651773)) (q (w 0x2efe4068bbd8aba 0x1c1a5e0c55d0fe1 0x1dba5e1c7230aba 0x15744064bc58aba) (w 0x24361fb890c978f 0x201a5e4c55d0e95 0x1a543f84bcb8aba 0x1d225e6c55d1012)))) (q (q (q (w 0x117a5e7c7530d2a 0x1bcc36782df11fe 0x24fa16fc59d0e3e 0x1c3437a88e31522) (w 0x16cc0af88ff88ee 0x5d45db855d0fe2 0x1b944718b4297a3 0x57c5a1c47708e2)) (q (w 0x2f443b787650b66 0x15a43dd4bd382ea 0x2f4e5e988ea97ab 0x296a5ebc3d508dd) (w 0x126447d8ab30696 0x27440d9856907ea 0x21e41d783db14fa 0x133c2b285b50b62))) (q (q (w 0x2f6605f894891f7 0xd2c0808059030d 0x9e41334bdb836e 0x1d6a5efc8b517bb) (w 0x2f7c5f0c75904f2 0x21942b24bd397a6 0x2df44344bdf8ae6 0x2f96288854497c7)) (q (w 0x22925e9cbd31771 0x213210fc317043e 0x2f4a3dbc5670f6e 0x157439148a5932e) (w 0x2f9e5e5876c97a7 0x2fa62db859f0ffd 0x2fae03780cf0279 0x4940a08aa90129)))))) (q (q (q (q (q (w 0x2fb604581548283 0xeb404d4bef8892 0x1fc25f8c08b02aa 0x155c3b24bf3831a) (w 0x2e0e5c1857897eb 0xef25fbc4671799 0xf1429541ad835a 0x151c0c18a3c877b)) (q (w 0x14ac4a180f48a57 0x50207ac2d9147a 0xd44007414180de 0xdf427a83bc8a57) (w 0x20e4534437d8b02 0x13d61c98334877b 0x13ec4428549151d 0x1684225864c9287))) (q (q (w 0x124c591464d8ace 0x1792249c5bb1102 0x13445db45e5817e 0x2f32547c99717ee) (w 0x2c8e0ba87fb09a2 0x22d25e6c0e11129 0x2a3e4cb8a8f1646 0x1fea4bec97d15ed)) (q (w 0x10bc5e64b2382ea 0x178c3328584979b 0x2fe61478bb697ef 0x2a3a5fdcbcd0bd1) (w 0x1d92547c99717f2 0x1a543ad8bf982ea 0x2a3c3b784d1051e 0x95c14a4a8f932e)))) (q (q (q (w 0x2eda5feca8f114a 0xf7c5c64bff932e 0x19c426484770e1a 0x45c504804f179e) (w 0x23fa5c6c46701c2 0x2ff454d85b50aba 0x22942f4883917fe 0x2f3e5f1875691ff)) (q (w 0x1c8c5f14c018e06 0x2ff447f855d101a 0x23fc5c688ba91ff 0x16d45478997114a) (w 0x23fe5ff8b9f17fa 0xb645c6cbf7140d 0x19c435f82cb043e 0x38408b804f02d6))) (q (q (w 0x16d45fd842f0e06 0x13e3818749179e 0x1fc4534897d1019 0x20e42ae8a0705b2) (w 0x13c50485e9107e 0x2ff44528a8f01c2 0x1d12027c8ff17fe 0x2be43e8483f95f2)) (q (w 0x7b60f6809292fb 0xc543118867010a 0x2b742f2821f17d6 0x245436586ef0596) (w 0x1142da8af90e2e 0x38408b816b02c2 0xc541de85e8862b 0x2f8c3ef431581c2))))) (q (q (q (q (w 0xc542da8af90e2e 0x2a3c027883f12fa 0x2ff45ff85b5114a 0x2a6c5a1404f91fe) (w 0x16d43838be316ee 0x1bbe0b586c0862b 0x1d945e68773154e 0x28242f48839062a)) (q (w 0x2ff42da8af90ec2 0x2a3c027876f0e76 0x13e47588a5132e 0xcd218ac3091479) (w 0xe4c1d583ed1552 0x22962ab87fa907f 0x23fe2ae85571011 0x281e05985570db1))) (q (q (w 0x4c547c3230809 0xe2c00780091402 0x2d0e5f981c69403 0x2b5a5bbc55d0da1) (w 0xca45764bcf864e 0x7ca194c36506c6 0x265c3b741f3831a 0xfd447e436391fe)) (q (w 0x38453448fd8ad2 0x5c0d0800091ff 0x1a5413e877e8003 0x5d43ba401789a2) (w 0xa3c00b827d0343 0x16cc3e0401786c6 0x2bb60578bc114d3 0x2d0e3a484c51685)))) (q (q (q (w 0x2d5c1b18aed009d 0x12e43e94aed86c6 0xef225cc9230fb2 0xe2c19049238226) (w 0xcc419783f707ea 0xdec20083430696 0xcb25f9c4cf06f2 0x173c30885f103e6)) (q (w 0x11a419e83910b96 0x14c262891f133e 0x7ce31986130bea 0xc8c47d896317e5) (w 0x2f642a683310172 0x1e4c2678401080e 0x1cfc0b9867703e6 0x1e3c38786c50f42))) (q (q (w 0x2cc057847d02ea 0xcb649180b1016a 0x12644b1817f0645 0x841b5854d07ee) (w 0x133c5f98401080e 0x13c196829486d7 0x2d5c576801706c6 0x9e43bf432d86c6)) (q (w 0xef4234ca690723 0x173e13c877a8b97 0x172a2f8c2790f0d 0x1cf2089c0af0226) (w 0x11f413c80ab03e6 0x11a408985cf0be2 0x2be405880b5015e 0x2e0c47c41138b6a))))))) (q (q (q (q (q (q (w 0x9e45ef86c313d2 0xc442da81130992 0x13c0598363065a 0xca43f84017802e) (w 0x149c2c141138fea 0x7cc294811283e7 0x2d6a089c437086a 0xab41578beb0bca)) (q (w 0x45408941f38fea 0x2cdc0f881f31492 0x2d405781710d02 0x1c7c12b80ab0162) (w 0x181430b80b30d9e 0x19942068a9b0de6 0x28b4303862d0bc6 0x384147879705c6))) (q (q (w 0x2d641d78ae88227 0x1004203854d065e 0x23f408987d106d6 0x2a6c379840d085a) (w 0x1e5c51686070c5a 0x38405784d1051e 0x2d0a089c0b30d9e 0x28b410a86050bee)) (q (w 0x2020f9c74900a6 0x4f45798867043e 0x1b3c165871f0de6 0x15e42a484050842) (w 0x1e5c43282cb15ba 0x384057857303e6 0x5c08980b30d9e 0xa52040c04f06c6)))) (q (q (q (w 0x44c040897d0b6a 0x29a400b82570ff2 0x20602780af06c6 0xcf45a48bcf06b9) (w 0x178c12e81a7005a 0x7c40d588ff0c5e 0x1c3c33b86e9166e 0x454499817502c2)) (q (w 0x3840578409078e 0x184c14782570156 0x6fc5e6817306b2 0x1c043d0402d88fa) (w 0x38405880b5005a 0x147453e402d851e 0xfd4197849513a2 0x100420383670a9a))) (q (q (w 0xb4089c79306d6 0x15fc05784d1051e 0x71a016c0e10e02 0x178c1748019039e) (w 0x10342e8862f0bba 0x131400cc91f067a 0x1cfc2fa861300a6 0x2d43ce87a1077a)) (q (w 0x10bc12b80ab0162 0x45601680e10e02 0x3842fa86130031 0x131421782570156) (w 0x10bc070889500a6 0x1cba00cc6bf0daa 0x2bc00c80ab8596 0xb405880b50166))))) (q (q (q (q (w 0x1be200cc1150b6a 0x58410f8af310ce 0xb2c56e81730d12 0x16d400c872d0dae) (w 0x6605980af022a 0xb608984cf0f25 0x16d457c80ab0d95 0x2043808019005a)) (q (w 0x2cc1b1857f015e 0x2d5c00b80e1009e 0x2d5c534401786c6 0x2cdc17b821e8033) (w 0x1b9433985b50596 0x5d40b081730eb6 0x643b287070d82 0x643b2816b015e))) (q (q (w 0xb60278363015e 0x37c35d4017802e 0x20636186dd0d9e 0x20ba058c64d0d75) (w 0x16843e040b58aae 0x45600b80b48227 0x2cd20d3c5671731 0x6ae2b387b7171e)) (q (w 0x5c45281130169 0x280205ac04f015e 0x2b343bb84fb087a 0x2bc08a85670dd6) (w 0x5c02780b517d2 0x224c3ef41cf86b2 0x28041c5874283e3 0x1ddc27d843d001e)))) (q (q (q (w 0x7c42b386eb159a 0x13c05788a5039e 0x2d600b80b517d2 0x1e8a0e7c2d31151) (w 0x2a9c2ab81f182ea 0x45402780b5140e 0x4560af86fa816b 0x1ffc0ba82790f4d)) (q (w 0x13c05a80af0032 0x5d43ff41f3802e 0xabe00c828f0f4e 0x15cc43780ab0f4d) (w 0x2ac18882948157 0x1b7405780b5055e 0x5c0f9804f0166 0x1b1200bc0b516ae))) (q (q (w 0x1af40ba845f16fa 0x5d438740ab8166 0xabe55381ab03e7 0x2cc09f82df0156) (w 0x2ae2ce80af0032 0x6ae367871f0355 0xabc16fc1610d75 0x2cc05581ab0166)) (q (w 0x2ae2ce80af0032 0x6ae367871f034d 0x24ca157c4591575 0xba605986bd17c6) (w 0xba455381f3034d 0x2bc00c859d0356 0xb7c36741a78166 0xdfc1c1845c8357)))))) (q (q (q (q (q (w 0x7cc5ab87ba83e7 0x2a9c2bc82bf1312 0x167405581a70356 0x102400c80170ace) (w 0x2d402780b3015e 0x8404a4017805a 0x5c475402d804a 0x13c41e08afc809f)) (q (w 0x11ba055c57508ee 0x2aa450089410776 0xfd42038333004a 0x86433840b38802) (w 0x21404a40b5842a 0xbb40728856834f 0xe4c1d7800e8357 0xafe316840c8433))) (q (q (w 0xb7e191831f07fd 0x3c00480130716 0x1c341c483dd05d3 0x16dc449832988ee) (w 0x15ac27e8b44865b 0x1d3a19ec5790afa 0x11dc4b388e30a92 0x642d98b9f0192)) (q (w 0x2f043b2435d96ae 0xd8e027836306ba 0xd9e148828b0eb5 0xffa1dec1f30f75) (w 0x394480442187ea 0xae443444359096 0x184a15cc6970a2a 0x10bc0d544379642)))) (q (q (q (w 0x53446f81548357 0x265a234c08917e2 0x1c8a293c869058a 0x155440045298aaa) (w 0x17462aa86f48b97 0x1b622eec3f510d5 0x1dbc37d84f902b6 0x7440ea830e82b7)) (q (w 0x29bc3bc8162861f 0xbc419f45f78e62 0xfd42a8433f8592 0x18160c081830716) (w 0x159c302833f10d1 0x13f42bb461194de 0xa8a19fc33f05e2 0x2400789890646))) (q (q (w 0x159c302845d0026 0x10d449e42a39676 0x19d40288944886b 0x15de3c1873d0ef6) (w 0x1da439d80e504c1 0x15dc21a8acb0dca 0x101c1938a830236 0x2bec0fc80c70a86)) (q (w 0x135c24f829b0616 0x2d5c13f856509aa 0x46e55d842d05b2 0x15e20fcc55d16e5) (w 0x2aec1dd83ad0236 0x298459d82a30a26 0x2d5c13f84d50712 0x159c23384090aca))))) (q (q (q (q (w 0xa742a8411b94de 0x10241de8af684c3 0x1a5a14dc56708ce 0xa7637086bd02ae) (w 0xa4414e85671479 0xa6e14d82f9154e 0xa7607280e10d25 0xa8e0e881d50615)) (q (w 0x98217cc2d508bd 0x2400781dd0646 0x1144530838b0026 0x159c57b86a115c2) (w 0x11644734261821e 0x98451e8605070a 0x4fc2b387b70af2 0xaba087c10f14de))) (q (q (w 0x5ac5bb413f8a26 0xa44553826191d2 0x10140518248855f 0xafc31e430b8aa2) (w 0xafe3ac80e107de 0x9e415f828f0e75 0x117c5be87690ece 0x141c1578707135a)) (q (w 0xa4457b84ef085a 0x159c2bf857305f6 0xafe2b38314855f 0x15d45598a8307fd) (w 0x20340d586f4862b 0x1b9a0d5cbdd0aba 0x157440043bd82c2 0x13be0b586d0886b)))) (q (q (q (w 0x9841658bd30679 0x15020d5c2910356 0x291a130c97b128e 0x68c48745418ad2) (w 0x21cc34c45778676 0x43c34946178abe 0x20f45ab86ac8c5f 0x1a94125861701ca)) (q (w 0xa2c31784310c52 0xa2c35c828b11aa 0xa1427c89328c2f 0xe64203462f8c2e) (w 0x18ce2b3884d0f76 0x2b32339c2851089 0x68c4bd46d5887a 0x1cbe22c8abe8dd7))) (q (q (w 0x10123bcc5550e95 0x227c2a489f50052 0x45c02687d68053 0xac23c7c0e11412) (w 0x159c16787770c0a 0x155440e42b194de 0x9d43c4479d8ae6 0x1ab41d186a48faf)) (q (w 0x212427d8a008feb 0x3044e2481d8712 0xfd44b9812b000a 0x13e45378a11163a) (w 0x26fc16789b703ae 0x136428a89be8257 0xb3c4db821d0256 0x59c56386768257)))))))))) (q (q (q (q (q (w 0x1dde3bb89be89b3 0x177a41ecab30e9d 0xcec2ef48458346 0x15043dd484b8346) (w 0x21362aa88068a83 0x177a42bc9f10f75 0x177e20481a312c2 0x14740da83510939)) (q (w 0x12a626084a88a3b 0x125a260c09f01a9 0x1d92433c317110e 0x227e13b88698aba) (w 0x1fc4434c28b10d1 0x227e44f877e914b 0x22a634f828511d5 0x11da46ac5491079))) (q (q (w 0x259c2a4883d11c6 0x288a473c32d11bf 0x34c2be85791506 0xf4c5c948eb84a2) (w 0x2076386881c91f3 0x1f5247dc38b0645 0x23fe5d287d9095a 0x1d443a284ab0e99)) (q (w 0xdb4511490191fe 0xdb64a784770f76 0x26da176c2ed14cd 0x12cc425490f859e) (w 0x2b843978b88923f 0xcf6165833c8e5f 0x248e369816b0d59 0xa0c49ec16b0d55)))) (q (q (q (w 0x25063b384f90da2 0x1b444a0816f0f31 0x15543f8876709f2 0xfdc54a49418aae) (w 0x251657f8401023e 0x101c07780e9063d 0x1bba4a2caff128a 0xcf6383869b067a)) (q (w 0x1b444b0c0c71289 0x5940b786ab0dea 0x7724bec72302ea 0x7ac28149898446) (w 0x22c64588b5e933f 0x15e24e2c1e10469 0x147400749e99446 0x17fe28f85fe940f))) (q (q (w 0x1424508c1a30905 0x24ae068892a9447 0x4f2524c0d11635 0x270a533c9db14f2) (w 0x29e623389410b72 0x1e642ab82830ecd 0x168c4064a7d8aaa 0x2a5621785550f32)) (q (w 0x24f255dc271132d 0x3444d3493d8aaa 0x24ae165892a934f 0x203402784251001) (w 0x1e6436885a31256 0x15843278555100e 0x29e453e893d12d2 0x250454a84671282))))) (q (q (q (q (w 0x130c40d45a388ce 0x206e06888ec8987 0x6140c689df0ee5 0x155c13a8766830b) (w 0x10bc2d188890f02 0x119c4a0859f101a 0x158432788510aaa 0x6344be875e831b)) (q (w 0x6362aa85a30ef2 0x168c0c681750d55 0x5bc2d1418d8aaa 0x1b4452489948ebf) (w 0x157c18885c70ebe 0x6342d184671282 0xf444e9418d8aaa 0x88c23445a387b6))) (q (q (w 0x1d7e141899688d3 0x9ee2ab81bf04f5 0x203a476c5550fa5 0x1b02273c4e70746) (w 0x1aaa407c707166a 0xa044e1493d8aaa 0x29e60c6897d932e 0x1aaa25ac4b50f31)) (q (w 0x1e8253ec555050e 0x29f44cb44b5896a 0x6360c68a7902ea 0x2f9253cc281132d) (w 0xc8a10ec90f043a 0xcb44a04a958012 0x2fa24fbc18d13ee 0x25043a4877f1652)))) (q (q (w 0x1aaa55fc18d0fe6 0x1a6434e86ad0dd6 0xcb455f4ac78d4a 0x2a1a231c9f708c6) (w 0x16dc44949f7831a 0x155447c8a32957f 0x28ce19689f691f3 0x1ac62db86b11581)) (q (w 0x2fd22fec33b0bf9 0x9c44e14acb831a 0x2bb6231899715c3 0x2bce4cb82751279) (w 0x17644104b1b88c6 0x62419583a5033e 0xe340d2897b09ce 0x313))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,402911603737111567610121651592037161672722),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,99515802632220),(11,9335092931777203462169),(12,1139547610426384532),(14,936845489248256133),(20,77380587377131809643233428),(22,936857034120347781),(35,10330568516986596392967),(36,89464348029139843910148101),(39,1139537711398584407),(51,626448742861052901885496926262),(52,905307647808536721),(53,900812294652559497),(54,1080969475564830864),(64,76470314042282625911210012),(80,7342691439533838475398),(85,7464560635917711306747532446015529),(86,7932901679850289528979),(88,631425893117043726534735806492),(89,8301935637217345151109),(90,756683909819277361),(91,8228216236355917185054),(92,9187550532977523703905),(97,1121522761320939574),(98,1148557005348380825),(110,572004985794191385),(111,1148557008301383839),(117,6752319063033396625460),(121,548888),(122,4259790824271196971102056600763205691773304959),(134,963870386419859607),(135,9445881522749202899103),(137,1148557009308360852),(138,1116979577060073497),(141,348491518001472827488246135736248281342039),(142,986391683158745236),(149,42540427911502140419319502796496027769),(150,1139548704904274066),(151,8191322758109539254407),(159,9408979025202968649887),(160,557121078272726585324201902213),(161,14094147737),(162,14899929223),(173,77380587624817141274648628),(177,77078356138423475055640735),(188,6198813155830516449320),(189,70126220951341722898841734),(194,345768926657553178304646421283426959433765),(195,59847953106111429574983815),(196,1287484740879910198473115738375775029584466883143255075248449410711560),(197,8560329705973861654694),(198,139096341880919),(199,13577880060690827116624),(200,9334620009832106082334),(203,94569275629700),(204,98967322140804),(206,4685981958661636341798),(208,864791190523265049),(211,7674561686727914750087),(212,10847144912193109417990),(213,5192925808548530256357767319838773),(214,574474002033391393988452622470),(220,819750800968704134),(221,1035927981531660455),(222,1035923583082487942),(228,100067437764742),(229,869298644079460514),(231,633902378470253114877692625053),(236,1134992876326625345),(238,102266259734690),(245,1153051809688305837),(246,8744549419590232424584),(248,1116998268758007833),(249,1008928926440464542),(252,1121528814003601461),(259,131957436235919),(262,8264708866751091703860),(264,475422778704764485921533329460),(267,69521425950599287018160262),(268,1076480171736342663),(270,5192923329041046992427079574036642),(271,77380587377136758519251089),(275,1085469776657326242),(276,869296994543485073),(279,14429888665),(283,14429692057),(284,1080987069898621072),(285,1144037465621446814),(289,1126024165750956215),(290,100615985537171),(292,837769598330101906),(301,1396163717401862163),(304,255046176679795866753950859272),(306,11275313192),(307,12214255669),(310,105014636109975),(317,92919001194550),(326,65974992961560),(333,5192928284428608822614721584439383),(334,711652309847171095),(335,257517825001475639486164705288),(337,864796144030818462),(338,77380661420845722727334094),(339,1148548761762881695),(340,4685936917165254303785),(341,75564874335441879278280861),(343,631425893780982407896010334295),(344,77380661434357071029395637),(345,12215287862),(346,123709488234655),(347,869298643609600157),(348,77078356138432821709701144),(350,1139514621721690274),(351,9445881522745309937823),(352,139654889193525),(355,9445881521098324426911),(359,1153060609002479789),(361,77078356138405333248000157),(362,7084410015749225414812),(363,1720444882482896927),(365,14905446628856175190060),(366,14905541226988472623148),(367,89070240841860),(370,24093073512),(371,115457101755155197461012511),(372,14631420108),(373,1153061708313116883),(374,38387564200826135596228630),(376,1148524020670759074),(377,869299739899117598),(378,77380661434355418943291456),(380,631425893780977910345106817180),(382,860288145685758111),(383,1148522920622260386),(384,1148522919883980959),(389,75566202600099326507532468),(390,628940642424331268322051145870),(391,1144019320927789214),(394,1153060609606697160),(396,111225344864159681416273961),(399,887298196832829572),(400,896305396087570564),(401,950348591616016516),(402,124804368744580),(404,140753663434952),(406,16980517089),(410,112163609419908),(412,15237582624165011775561),(414,5192923329039607916678809251487796),(415,77078356174462718240612514),(419,127008492937417),(423,140754468626620),(426,963883583378350214),(427,1035941177416278150),(430,1139547610426384537),(431,1720444884026400823),(433,1139537711398125655),(435,136899465838644),(437,1121523314768552084),(438,9445872508402048704713),(446,37272551695187691657453164375678201947836954255426),(448,923326993851793540),(451,9408974517204690936015),(452,1794248),(453,119860593524899),(456,1121519465470361654),(464,188022327484495),(465,13208364209366677250121),(467,33249297426092078395867158),(468,1035925232349929606),(478,819742000110026777),(503,13208364209366676987945),(504,1482899),(509,1035946125218201747),(513,115461875736729),(519,3800421132488084480022),(521,170434436251703),(522,554664542999747723825853546654),(528,1794244),(530,1860056472676524126),(531,314467903397401868480129982505),(538,15435874357),(539,1481740908562669641),(540,38387564200843729393082399),(559,140204713124028),(561,76473450457196804432666711),(562,122060489285782),(564,42207877481547381159018756632776679560),(570,1153045214564835529),(572,131957301747884),(575,945879886450987568304639893526),(576,13208364209916567281737),(577,4058752127205888016406),(578,6815127335798129937043953392230409),(579,108202919607636518030991401),(582,140752588628049),(583,89464347903039054343880729),(584,9408965508355497320607),(585,76472860030788104786198553),(593,126457259958377),(596,1080990367828877417),(599,1144000075715321881),(602,1080969471806218304),(603,309519165702320285048851537928),(604,131954817966121),(608,6641530511650326749316),(609,13577884568688433569833),(620,626470505961068938350718853145),(626,307042076661112988414421516332),(628,123709488029855),(629,1035941177416278159),(630,38387195238940657437827097),(631,85768618647577),(634,114912388489348),(636,140754468380829),(640,138554573168812),(641,131957301805228),(642,138554371571884),(645,197370860912702),(647,1085494518957596873),(654,1040455772629491847),(656,1080995317645164718),(657,1144046262788145326),(659,140204712665209),(660,1335417),(661,1040451374381850759),(671,9408979020803848028308),(672,9445872508400236593264),(677,140754468831411),(696,1144052860663316666),(699,3800421132487614603286),(704,1720444884026613847),(707,7748813945510779784094504364523575),(708,118211594215559),(721,9371927889075674161278),(741,15436030054),(742,11437553313091718209561),(743,1121506271330631734),(744,10604191774),(745,1153027620096827559),(746,14499618272979467206722),(747,1823994134176776196),(748,1842008532686258180),(749,99516138307731),(750,14698324121),(751,4868273514745875389752842503135257),(752,8892253978219175354504),(753,3547447),(754,103364764606611),(755,14094344349),(757,2695449),(758,3547417),(759,4169450589554852831249),(760,1121528261563514934),(763,633902378470284659866159276152),(764,257515709381291302889053274120),(765,3547433),(766,812120101642940573180854870041),(767,9445881505703953555615),(768,8560329705973458739335),(769,3137847),(770,137452779569315),(772,1040433780048076967),(774,3547457),(775,1035937876733272169),(776,9445881522748665741505),(778,9408924972108614082722),(779,42540427931314015828768271587085049880),(780,3514697),(782,14942340130748496445506),(783,756685010740740136),(784,80273342496868),(785,900800198816596040),(787,7674638263315883761806),(788,140754200436937),(790,3514711),(791,5192923331459230447847689402720343),(792,864771401797632064),(793,1153061709319897236),(794,8892267488468435869832),(795,3449191),(796,77380661380303427791585442),(797,3481959),(800,77078171589914098054824056),(801,1134987379439861884),(803,1143994578694602878),(804,3481969),(805,1153054010859307215),(806,9408979015306289889439),(808,1080973873006977129),(812,1080944183911415920),(813,314470926191642825358326612016),(814,963850593599782998),(817,1927610467087081566),(822,16108069005),(823,657604719426961424),(825,1139547611097112640),(828,139104932995273),(829,1148557009308360914),(833,815204864639705113),(835,981897982155816976),(842,139104932921569),(848,1148557009375518910),(849,684627416702812184),(856,846827460321634797277220888601),(867,122060220588185),(868,819735405523927094),(874,77380661420846272550281435),(879,16845930644),(885,108202661339699891323461673),(886,711649014467035166),(887,810733701343641625),(896,4685909891719199383574),(898,4685909891719199383577),(900,106115019227160),(902,17181712591),(904,9371954918370355814558),(905,1035908187637710950),(906,1616862092798517342),(908,140203907621071),(910,13208440776058034642985),(912,13208440776058035019846),(914,815240603264663684),(915,1008886589873487968),(916,810728206269186100),(917,1080994215314563220),(919,77380661380295180246335647),(921,1148557009174143198),(923,1148550411231936657),(929,110511791440006),(935,115462412763268),(942,1441249191900201020),(943,12953264249),(949,1661884893657489481),(955,9335137992516180099193),(956,11275280424),(962,4685896380920317272089),(967,3122376585759262788945336081405470576755286036),(968,238048428613654),(974,9445872508944623018080),(975,4685981958111276752969),(981,210560637919254),(982,9408663734191356371094),(983,69824827285535),(984,66525352976425),(985,1148541615004549255),(987,140754603188397),(988,936859236700397701),(989,1153060609606942924),(990,77075699505508196780597405),(991,631422264494694302494345109649),(992,140754468864148),(994,1116972980930379896),(996,122060489285767),(997,8523395679379461947524),(998,756688860038086696),(1003,1116992223658836022),(1011,981902380337037398),(1018,886434588742342355112417746968),(1019,1697926886091186270),(1026,631418941572030871145016451222),(1031,77380587633836438780805148),(1032,440756830163169145189180882972),(1037,76473708540476500770791576),(1038,9445872508951267442836),(1041,1148550411231420561),(1042,77077913403056559163367583),(1049,1540287703718486089),(1050,1720444884228038750),(1051,1148536116574019785),(1052,3383639),(1053,923324245609709713),(1054,14094532808),(1055,72543851193610550935871685),(1056,8043492071200085131404),(1057,1265559328744988697),(1058,31435871731111196889522201),(1059,2056340),(1060,140754468831380),(1061,31435871731112846156963865),(1062,16107118704),(1063,140202162249881),(1064,3383679),(1065,6936791010669057171596),(1066,1013428127148531847),(1067,77380624540868372579582078),(1068,1013428127551529110),(1069,115462211281029),(1070,1153060606586691772),(1071,140204713124076),(1072,8707673920001390084148),(1073,1157564209166024768),(1074,1157562001754161216),(1075,348491351584259936543894550992978470994086),(1076,1121519462786048096),(1077,14094344345),(1078,3137895),(1079,1157562001888608320),(1080,140204712665269),(1081,84120693014568),(1082,1148557008301367469),(1083,1612420065218322502),(1084,140204713124072),(1085,111225640025578959729721392),(1086,1157494381789249600),(1087,31133566520765789206003734),(1088,140752589496465),(1089,9297974246605583335548),(1090,14094541001),(1091,1144046262788145329),(1092,1720444882952658999),(1093,140204712927420),(1094,1035951067718557792),(1095,84122639171612),(1096,13758963860),(1097,140753663434953),(1098,227055460081686),(1099,1116976830227611700),(1100,1143998427991883828),(1101,896315842521899142),(1102,7933005284632488460420),(1103,1121519459296346166),(1104,1761428),(1105,12618036865012607426579),(1106,136904231297120),(1107,1044947826982305928),(1108,136899398729752),(1109,968389382095757447),(1110,3383655),(1111,1144051204818452520),(1112,1139514613868953628),(1113,1153061707440586911),(1114,12885426229),(1115,13422796872),(1116,227060358766614),(1117,13422362677),(1118,13423247432),(1119,14362001461),(1120,12886376512),(1121,963857191877664901),(1122,846771848238760081),(1123,138551350526005),(1124,8892267487367984693388),(1125,631419243840446821342454792354),(1126,14899929238),(1127,118210789040275),(1128,10201571352),(1129,16912678936),(1130,16845996232),(1131,136892821962776),(1132,138548666081304),(1133,1396185707835744294),(1134,1153061709319880926),(1135,1153060608935731400),(1136,864783493941755929),(1137,140754468610253),(1138,16912449589),(1139,140754468741320),(1140,10200981528),(1141,1153060606251016341),(1142,13422764104),(1143,864774697848643608),(1144,1153061707440644304),(1145,9371909852130196578344),(1146,86871619936321),(1147,111225344855152482161532945),(1148,77380144799404074244235385),(1149,65894242622850078675615876),(1150,1139532766213562525),(1151,1080990367828746281),(1152,1080990367829262441),(1153,8560226109437798129797),(1154,89464680070542517336350758),(1155,572008834085085222),(1156,1139534965237235890),(1157,1148555905367113890),(1158,6567757048903082606739),(1159,9445872508948314439842),(1160,45943830283361617287807000),(1161,14430027926),(1162,900799093062967305),(1163,99135643779503741924089881),(1164,549700692219197857197899096214),(1165,900825485100515353),(1166,12080619572),(1167,3800421132487614603289),(1168,99136086640987943144570948),(1169,1035913686403563617),(1170,851279847053607069),(1171,1157562001888608356),(1172,1157562001888608368),(1173,9335133471322622197917),(1174,1148538315596882077),(1175,15827774833589406449732),(1176,123708951306399),(1177,105563586043929),(1178,1148548761561579679),(1179,7895855029175781105673),(1180,10330568524683177787400),(1181,1153061709319880894),(1182,10201538584),(1183,119860593524836),(1184,140754468733049),(1185,1139543211977056457),(1186,905312596214882452),(1187,2941225),(1188,1212563),(1189,38387564200851427920691238),(1190,314470925970277389024216006687),(1191,140752589529289),(1192,1139548159779283125),(1193,1153045214095081631),(1194,1153054010859249871),(1195,140752589643991),(1196,9933234309),(1197,71937838568131166416920721),(1198,846779544954445972),(1199,77078356138419626764943519),(1200,905312596214915225),(1201,1044962122310688903),(1202,118210654806169),(1203,1153060609606942945),(1204,131952670613609),(1205,549700692145365843257385468049),(1206,76473413446610668924190877),(1207,8560329696077853819015),(1208,206716307120201),(1209,1148541614736162970),(1210,111225861422538290866479152),(1211,1148555358832025663),(1212,846767450192248965),(1214,11342389312),(1215,9408924973208125710498),(1216,1080943082117406761),(1217,9335174030108284944436),(1218,11437373174605322436639),(1219,8486403092793753395252),(1220,8892168410377017901201),(1221,109959283875945),(1222,131956831363177),(1223,2064505),(1224,1153061708514468047),(1225,139654620758117),(1226,12080586852),(1227,1474681),(1228,9445872513900076703954),(1229,197366028484630),(1230,846769099996635284),(1231,9445813959955679027390),(1232,131957301805221),(1233,945865335302799494),(1234,16913465468),(1235,9335133464724679925905),(1236,981897982155882520),(1237,9408979012006815711391),(1238,7121127828872801714200),(1239,42706601713196433578032437242013073576),(1240,1139531116677685405),(1241,968373436358566035),(1242,7121280982050014674960),(1243,9445872475962495828130),(1244,16913465469),(1245,14429888669),(1246,108313439338637),(1247,17046683769),(1248,12214804534),(1249,12885893184),(1250,8855301950424768430248),(1251,13208337187766832390185),(1252,14093884489946423025695),(1253,1013429776953188487),(1254,14362288214),(1255,14094344325),(1256,981897982156210240),(1257,1144034165945630846),(1258,7674750854955835465861),(1259,9408924951217557602463),(1260,1396149973036556313),(1261,945865885528531101),(1262,7895918079571503816727),(1263,626472620363583494314794393752),(1264,16644022392),(1265,16913465464),(1266,108312969494662),(1267,1148557009375576286),(1268,140754468503740),(1269,1148557009375445182),(1270,614076294861681134166875471909),(1271,1035923583082487951),(1272,9372085538152712339582),(1273,9335065910730269368468),(1274,9445872482560035291284),(1275,139103254290519),(1276,19932323944),(1277,99135754491495030974652441),(1278,77380661434355418943291554),(1279,99135754568056224505602065),(1280,981897982156275860),(1281,8523251546600273993878),(1282,1157564200911634496),(1283,8523413695430057648263),(1284,84628017435285879810891796),(1285,16912924726),(1286,138551350992960),(1287,8892262985418564313228),(1288,4058752127205888040982),(1289,65894390187793823386845316),(1290,105559827947545),(1291,1148557009375109293),(1292,968389382095954055),(1293,131954818097257),(1294,122060220711062),(1295,1860034479021023257),(1296,1860056469454905366),(1297,38387564205356124442271766),(1298,1153060609002537133),(1299,138555109081189),(1300,999917328870793417),(1301,14430085321),(1302,1396185707835744278),(1303,1153061706366836926),(1304,1116972980930379877),(1305,139104395141207),(1306,1761476),(1307,140754200436967),(1308,140204444623079),(1309,140204444623049),(1310,9445872513896787853474),(1311,1085473625552068770),(1312,1040449725516660871),(1313,56826192044975357254910100),(1314,8892267488467496321164),(1315,1080983771162443888),(1316,140204712566941),(1317,138551350829120),(1318,16913006656),(1319,15436062822),(1320,118210990350469),(1321,80273342496893),(1322,968389382498754719),(1323,8560226109437932347527),(1324,1134987379439861861),(1325,626461136084909589234153734276),(1326,70126220951332925597876358),(1327,8892375589155761168519),(1328,1884387),(1329,140202431144134),(1330,17046683773),(1331,7379544405730844188820),(1332,1139547611030364308),(1333,139654889193573),(1334,923341288241266833),(1335,1153061709319905485),(1336,7674638264415529607308),(1337,8892267488468435869836),(1338,136349240836228),(1339,14362320982),(1340,12953395321),(1341,139104932995304),(1342,99517144703000),(1343,99512513642536),(1344,1396151622303997977),(1345,130305551278212),(1346,9408965504507206557855),(1347,15033376864),(1348,633902378359536630985406341254),(1349,1153045213558153375),(1350,11437553330685716389913),(1351,7231853341407437701252),(1352,140752589643935),(1353,1148557009173881022),(1354,65894242622850079749456006),(1355,8486470663288422318214),(1356,14093884491596093440062),(1357,1540300897387995167),(1358,7674638263315883761800),(1359,14698446996),(1360,65894058146376852752597022),(1361,815243901531111464),(1362,16644833376),(1363,140204712665245),(1364,1013429776952729733),(1365,8227964015537009361036),(1366,138553498476640),(1367,1540278906014588953),(1368,626472923812613592574434992180),(1369,1720453),(1370,111225344864159680946511889),(1371,7010555477762455486575),(1372,12655038445049581412407),(1373,12953510009),(1374,1085495069048594558),(1375,139104395993289),(1376,1153054010859307209),(1377,13490167941),(1378,1153054010859307213),(1379,886434588742477494990498619416),(1380,1148557009174118590),(1381,1139533863107633239),(1382,9445881521099398504670),(1383,77078245444448234050519202),(1384,707149264204210309),(1385,65894021045722573658275973),(1386,9445881516150522241214),(1387,15235317908),(1388,111225344864159682557190192),(1389,9445881514501254660255),(1390,1153060608667033757),(1391,140753663434897),(1392,100617461637184),(1393,1697904892972556313),(1394,14093884489946423287870),(1395,981897982156111924),(1396,1008926177124515936),(1397,118211594543254),(1398,76473450457189104696877120),(1399,1761413),(1400,136349643218968),(1401,12281913368),(1402,3468379737512246435871),(1403,1148557009912316094),(1404,140754200355017),(1405,864795044384989340),(1406,111225344855152482161532969),(1407,13490135173),(1408,115461875736709),(1409,963883583378350217),(1410,8523395679382683246727),(1411,38387564200847577482453033),(1412,1035949974515990728),(1413,140204444491998),(1414,136904768757953),(1415,1396185707164459033),(1416,136905372795105),(1417,14093884491596093202487),(1418,89464975227449398050234376),(1419,14899929286),(1420,122060220809351),(1421,76473450457189104696877080),(1423,38386973832966430800666646),(1425,1117015860943790105),(1426,13909417045358889328681),(1427,89464347903039054343864345),(1429,1135026966690889852),(1430,9298172442926567202940),(1431,981897982156013608),(1432,314467903397401870129397424169),(1433,633902378470167539337812926622),(1434,9445872513895646904477),(1435,76470978287233507569860753),(1436,5608377720134768689176),(1438,6678405983748827086872),(1439,1008912431550562358),(1440,8264965591174996852832),(1443,9150409306713055330424),(1445,77380661434362016550019234),(1446,72544367756494956485927066),(1447,9150301217023463555192),(1448,8892375605650314879142),(1449,9150598493085333971064),(1450,1148557009308360863),(1451,139104932995303),(1452,71939646596776401702412310),(1454,6641544022998964535348),(1456,1148555357825917087),(1457,108203546837467422882717769),(1458,631424986754742959875395149974),(1459,74959267587872811111186552),(1460,4685981958111478079561),(1461,6752310067929776644246),(1462,140753663434957),(1463,13245334264205454065726),(1464,77682819079699906169593920),(1466,1153061709319626942),(1467,10469416988),(1468,136902150111284),(1469,8560329705973257265287),(1471,76775645027646455489609894),(1472,140754468757692),(1474,8892407130847169839230),(1475,9445872508947844579485),(1477,1008892084880941081),(1478,4685896380920115945497),(1480,77380661434356521609183406),(1482,11474446833129337110590),(1483,9445746386168448278580),(1485,1153060609606942929),(1486,8523220018653901873302),(1487,1139547610426384585),(1488,1153045214363517087),(1489,4543574219121482257298755942801449),(1491,8560226109437932413063),(1492,8191340761509711290518),(1493,85772108308545),(1494,1153045214564835473),(1495,109962438058089),(1496,1080956277666685031),(1497,124809201172684),(1498,1080949680596918300),(1499,16643981365),(1500,16644472952),(1501,140753059086456),(1502,139650057355365),(1503,17047126142),(1504,15033172021),(1505,1474723),(1506,136351522422885),(1507,17046683701),(1508,11274723368),(1509,16107044917),(1510,15237582615368918556697),(1512,1139476680784912409),(1513,1335349),(1514,1153060608935682252),(1515,123709957988497),(1516,1286291),(1517,8523301086194899755143),(1520,1121495267557163060),(1523,16107602032),(1525,103364630290565),(1526,8191286718314182787217),(1527,8301967182756440096913),(1532,1008905276939993113),(1536,9335092938925103104040)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742999,get4 s2742999 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742999 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6240cfc1690da1 0x14c45185fd13f6 0x195c2fd87b10676 0x193c42888ad1072) (w 0x6962b086550c32 0x2c6c3ce85cb11da 0x13e4576818d0ef2 0x183c4fb89970b6e)) (q (w 0x23e406e85d08657 0x9d44a1893d0f3a 0xcac1f18aed132e 0x63423189f70b6e) (w 0xcae456848081bb 0x2b2c59f82e5090d 0x250450287970a12 0x6343e8833b0e92))) (q (q (w 0x1bcc0af86a885cb 0x10b42488275071b 0xe8c3bf85071066 0x159c3f987f10dd6) (w 0x193c41c88ad1596 0xb9418885c70ac2 0x25043a487f90fa2 0x374328818d0fe6)) (q (w 0x2d8c3ab42e58abe 0x193c456874b0a4e 0xcaa1d2c75112e2 0x1e4c2b0864f0a12) (w 0x16ec502879b0f42 0xe961d287448657 0x212c0708a230fbd 0x2b1c1d289c10bbe)))) (q (q (q (w 0x193c456887104e2 0x25442a4886b0ac2 0x265c06e865105ca 0x21d417a43a58b96) (w 0xe8c3d387750a0e 0x22b43cc8b630dd6 0x1e843c985610c9e 0x19441d2873f0f36)) (q (w 0xcac4cb82e501ba 0xb9406e8651031a 0xcae06587c085eb 0x141c35c887513f9) (w 0x1a9456387f516c6 0xe8e35586b30d2e 0x212c0af85550321 0xe8c4768191834a))) (q (q (w 0xcac2b0864f115a 0x6344cb84f90ef2 0xbd417280dd0ca2 0xe8e2b380aa834b) (w 0x11dc05588e313e1 0x19241d180ab8e1a 0x1c843ab43a58ca6 0x27ea231c7510e96)) (q (w 0x228c02985fd0312 0x1bac3c382750d66 0x195c2fd88071056 0x195430c88511072) (w 0x193c45684630f62 0x71a0c4c33b0ac2 0x1ae40298191030a 0x2034375878d04ea))))) (q (q (q (q (w 0x17ec188818d0abe 0x265c0c482150cae 0x193c456846305ea 0x168419d86510ac2) (w 0x61606e82e5034a 0x9d40ef8b270d55 0x16043c0838f09ca 0x2d8c19c89750632)) (q (w 0x8540c28b250a12 0x192423187b10312 0x194c2fd88ad10a2 0xcec2b086570c9e) (w 0xbd406e86510ae6 0x265c17281a50b42 0x23c0e3418591da 0x139431281df079a))) (q (q (w 0xc641c783a10baa 0x2144324858112ea 0x193c32985fb1072 0x142410a85610cae) (w 0x6160c285ca811f 0x6262b385a112cd 0x6462d082bf1355 0x77c3128485038d)) (q (w 0xe3c1d084e50baa 0x195c2fd89750a5e 0x160432986491072 0x158432788510a12) (w 0x77e1fa892c834b 0x24fa15fc5bb1385 0x272c1978ba7068a 0x21ac392840707ea)))) (q (q (q (w 0x2bfc2ab87670196 0x27dc2aa87230d56 0x157c06e84dd030a 0x1fdc246852e85cb) (w 0xbd628486530c92 0x20340d288811301 0x1ed440187990a4e 0x6342b9884d0aaa)) (q (w 0xb943bc818506b2 0xafc06e8bb113ee 0xd41b941a593ee 0xf64197838106f6) (w 0x1db42a080c101a6 0x201c37c855d1516 0x2aa15fc7c10e5a 0xafc10a83a305ea))) (q (q (w 0x1584329864902be 0xafe06e884c8157 0x203217ac2d1095d 0xafc2aa87b5011e) (w 0x69426180ab0b42 0xb942b086530c92 0x6342af857309ba 0x3745d8818506b2)) (q (w 0x1be2047c9f70ef2 0x1ae2055ca471516 0x40413740dd9132 0x23e04785ca830b) (w 0x2c4c40641a592fa 0x15541968189100e 0x1584327885113ee 0x1ddc09542bf834a)))))) (q (q (q (q (q (w 0xb964cb812b8b6e 0xafc49e827b011d 0x9ec196898c84f7 0x11fc571427b93ee) (w 0x195c2f180e105c6 0xb9215fc64f10a2 0x23c4fb85550e46 0x1e04139899485cb)) (q (w 0x158417282bf0aaa 0xb960d2827b011e 0xb944468abf0945 0x5a404042e5831a) (w 0x1d9c27c819e8103 0x1fc440685a10aae 0x69413d818d0aaa 0x155c53f8766868b))) (q (q (w 0x15841a282bf0aaa 0x69413d82e5131a 0x23e2e5808f037e 0x18020d2c2e3143d) (w 0x47a13dc54d09a6 0x25444e142bf92c6 0x27dc4cb886b0a92 0xcac2d089be85cb)) (q (w 0xcae4fb89971466 0x280441f83b308dd 0x32c001833314ba 0x138c43583f50a9a) (w 0x161c20543458abe 0x20e4428846f085a 0xe4c17185610c9e 0x23c1958345066a)))) (q (q (q (w 0x265c065840704ea 0x28cc27182e513ee 0x265c13a89c10abe 0x15ec4d0825485cb) (w 0x1d0c50382bc8657 0xcb41958529068b 0x15341fa82e5065e 0x21ac20385490a9e)) (q (w 0x27dc4cb808f0196 0x225421684d885cb 0x193c07080290d8a 0x16dc16784f90ac2) (w 0x265c4fb82e5127a 0xe0657089c08053 0x1e72014c9970052 0xe3e4fb85b7031a))) (q (q (w 0xe86188855f052d 0x67a1d1c2e51279 0x5a436543cd8aaa 0xa41e683a28817) (w 0x265c4fb85b709f2 0x118e0b486bc8053 0xb142aa878f0e95 0x1e4a23fc5250ae6)) (q (w 0x11fc240c73f1412 0x24f41c0838f1536 0x193c41c86570bda 0xe3e4cb82e50ac2) (w 0x15a427d851d1351 0x9442bc857d1702 0x16dc34b86a3121e 0x1274295832088ff))))) (q (q (q (q (w 0x15f45c0856909f6 0x14440d982510af2 0xe8423f8463121e 0x2bc06080d3071e) (w 0x23c2db84f90052 0xa64fb82e5132e 0x1524281885d0809 0x27d44a8857d03d2)) (q (w 0x7a614b85bb058a 0xa44fb82e5132e 0x1f7a1d0c2570abe 0x2bc06e8c011412) (w 0x147417b886688ff 0x11240a742f78ba6 0x3d44d4826d0072 0xbdc4db81eb09fe))) (q (q (w 0x21c434b86a30d26 0x16ec1628b810afa 0x125a07ac9510ad2 0x267c1bf88871172) (w 0x38450f82d9062e 0x4b423f8a9b01ea 0x21c44a8857d1702 0x92c04785bb058a)) (q (w 0x214441c86570bda 0x27dc17285610c9e 0x34c060855f09c6 0x1a7a07ac99701a2) (w 0xe8405780f50902 0xb942b086570bda 0x7b44db40f58052 0x19d44da82f7010a)))) (q (q (q (w 0x55c4b181670dce 0x1c2438586c30d92 0x15f45c0856b04e2 0x16ec162887112a2) (w 0x1d5a096c55f09c6 0x1b720f6c6e30c9a 0x16841d240b18162 0x27b40e3426d8d72)) (q (w 0x71e10a805305ea 0xf3217ac1690d7d 0x9b435942f785a2 0x1c0c0f6426d8d32) (w 0x204504840a83db 0x634136815f03da 0x158432b85ed011e 0x7b606882f48103))) (q (q (w 0x17cc1be81f50351 0x12424785d70bb2 0x1b4436b82150672 0x14c08b816901b2) (w 0x130c32788510bf6 0x17b402386530c92 0x842023c5610cae 0x12640d981b713ca)) (q (w 0x245c2718775066e 0x1e643c9802901ea 0xc9c4a8869f0e7e 0x101c2a4854f0a9a) (w 0x23c2af85730802 0x158432a86190496 0x265c1f889f705ca 0x23c09689c28093))))))) (q (q (q (q (q (q (w 0x34406983f113ee 0x124057838f132e 0xe642bd404981ea 0x71c3ab40d98656) (w 0x1f042d0882b0fbe 0x34404040f58622 0x265c2af80f5015e 0xb942b086570bf6)) (q (w 0x206014804913ee 0x15242a782f701b1 0xe8c4cb8401080e 0x102a07ac0490052) (w 0x2bc06881ed008e 0xe8c04081a501ea 0x1584327808f08fa 0xa60148049132e))) (q (q (w 0x1d043da89170f51 0xa4079831d0636 0xa62b086550c32 0x193c41c86b10701) (w 0xb94014893d0ac2 0x215a023c9f7132e 0x253c38687bb0ace 0x1264fb818d140a)) (q (w 0x59c4a788810d0d 0x1afc2dd89311522 0x19ba040c73f0dc6 0x220423b85691396) (w 0x26f207ac5bb12a2 0x26c04a837503c6 0x19dc1a583e5010a 0x13407a86310dd2)))) (q (q (q (w 0x34449c80450102 0x7a405780c101a6 0x23c2af82571536 0xcaa024c04913ee) (w 0x9c4249404d868a 0x20e402380491386 0x158432b864f0bda 0xa41728997127a)) (q (w 0x1554310404793ee 0x27dc55f80288093 0xfd4197804c8103 0x101c2a4854f0a9a) (w 0x6dc0c2404d8802 0x5f44ef846281eb 0x2c2026c311009a 0x3840b486bd1442))) (q (q (w 0x2f6c33440b182be 0x5c400a86c30d76 0x3440af80b102d2 0x24f42b0864f009a) (w 0x265c047855f0102 0x11c4fb802905ca 0x76c0eb890e8053 0x133455e812a808f)) (q (w 0x27dc4cb808f0052 0x2064be8028809b 0x134c2db83e30439 0x2c0c12781cc822f) (w 0x89c28883d30936 0x1a5c095c90f043a 0x18242668579050e 0x4b62db82cf008e))))) (q (q (q (q (w 0x2d444358697136d 0x133409685470a92 0x16dc16780470c12 0x1824266812a825b) (w 0x4ae2db82cf008e 0x340c181ad0e15 0x14445c0849682cf 0x59c095c90f0256)) (q (w 0x4b42b0864f034a 0xb3c02680470c12 0x23c20484cd0b6e 0x204014899713ee) (w 0x265c53e8028809b 0xb440b486ba82cf 0x5a45aa86dc82fb 0x5f6168815f02fa))) (q (q (w 0x27dc0be888b137d 0x59c040804d132e 0x2042b0864f034a 0x9cc4e0404d82ce) (w 0x1360148997009a 0x9ec19882870d45 0x59e200840707ee 0x19ec44382530399)) (q (w 0x9ec1bc849b079e 0x45c1a581af00ba 0x30406986970d46 0x45e26981670196) (w 0x1d0c0bf818b0c09 0x15242a6827b065e 0x59e2698401080e 0x2c413981690d85)))) (q (q (q (w 0x1584327816701a2 0xa4040804d022e 0xa64fb808f132e 0x4b4047818d06c5) (w 0x286c4fb808f0812 0x1c5a026c029175e 0x182409587230976 0x44400b82cf008e)) (q (w 0x286c2db8baf009a 0x127c4fb808f0812 0x2afc4b440178052 0xa040b484b4808f) (w 0x59c0688a33176a 0x5c0148047022e 0x5e04789f7132e 0xa62d885b90f45))) (q (q (w 0x5c5dc82911181 0x1363cf87a0808f 0x1e7a040c0171771 0x1f6c40a882716e2) (w 0x23e014857310fa 0x10bc3cd804d0f25 0x23c43185b5009b 0x23e014857310fa)) (q (w 0x10d4058c55d1745 0x2cc43b94117978e 0x4b600b8bba8257 0x167c2fd8905104d) (w 0x1bac0d1882f0c7e 0x1d4c40a876f1662 0x59e3fd87db1012 0x23cc3a8879f0ead)))))) (q (q (q (q (q (w 0x5f620487490e9a 0x24a437589471209 0x10d405881a3101a 0x1da409587648163) (w 0x2c1a058c17d0162 0x1f7c3ec842f05c6 0x2c43ea87d10e8a 0x4b40b3859d0b62)) (q (w 0x11e02380170ae6 0xaca058c017176d 0x11e023808104fe 0xa44095c8b506cd) (w 0x59e0d588b4825b 0x616023812d09c1 0x46a0c5c13f0235 0x46e5e085b1021e))) (q (q (w 0x46c3b2818b15cd 0x137c1c485b114de 0x614188804709c2 0x45e08b8bc88237) (w 0x1cec4c384270ee5 0x61408b87690eca 0x9fc15988bd0236 0x23a2023c04709c2)) (q (w 0x22f421a84b31096 0x1cea08bc0471792 0x1da434d8761123e 0x24ea08bc047022e) (w 0x46e34b82b9067e 0x5841798b750c21 0x1ba208dc57f0236 0x46c34f810f02c2)))) (q (q (q (w 0x22d4157829a8237 0x23c02380b10236 0x1e5a08dc117002e 0x1e0a0c2c7fb0722) (w 0x62e40a879b04f2 0x45c00b811b0309 0x1e1c5b4878c8237 0x1e9c5b487a0830b)) (q (w 0x2c40b3818504f2 0x46c08b8017011e 0x45c00b818b1782 0x1f6c2e787928237) (w 0x46e08b80170236 0x45c08d8be10edd 0x5d4474411b802e 0x62e0ba86ac82cf))) (q (q (w 0x59e02381670235 0x59c3f8889f0ff5 0x1aca08bc117002e 0x16742d886b916d2) (w 0x16c408741678d6a 0x45c5fc869a821f 0x2eda023c0470236 0xcb400b88df0b66)) (q (w 0xcb426f4117808e 0x11c08b876f0d2a 0xa2c34c4117802e 0x17dc0ad411b8ea6) (w 0x1f5a0adc24b002e 0x1e8c0ad882f084e 0xcec3fd86b50506 0x56e00b81170236))))) (q (q (q (q (w 0x1aa430b842711ad 0x46c0ad828b0ce6 0x45c19d824b002e 0x56e0b586d88237) (w 0x45c27c80170ff6 0x38458f418d8236 0x69413b873c834b 0x19cc19d87490c5e)) (q (w 0x6a613b877e834b 0xcec259884502ea 0x634339811b034a 0x5bc3d1411b822e) (w 0x13e400b86d90506 0x6960b586b4831b 0x1fec0c6c6d9031a 0x1a420d5c4f9002e))) (q (q (w 0x13e435481ad91de 0x71e08b82850516 0x1dfa0f4c9330e91 0x21143ba81ed82ea) (w 0xa1413b81c703d2 0x13e408d89010356 0x1ad208dc33b022e 0x1e240d5c27502ea)) (q (w 0x1fec3a9882f084e 0xcec08b85b10b3e 0x71e00b811b011e 0x7041ad847b15f9) (w 0x22b42fd86190c8a 0x68c375863f0c7a 0x6ac3c482150676 0x20243a98827078e)))) (q (q (q (w 0x46c04781170ff6 0x6ae0e38901002e 0x6120b3c1670d51 0x6a419d884504ee) (w 0x5f41458167108a 0x71c48081ab0b3a 0x45c00b833b0236 0x13e414589228237)) (q (w 0x1fcc00b8815022e 0xa2c0c541678236 0x20543f98167011e 0x23e08b80170236) (w 0xa2c35282851235 0x1f4400b87db022e 0x20743e0408f811e 0x45e047811711d6))) (q (q (w 0x13dc30e82dd0b05 0x14b42c083c50786 0x18ec32286610632 0x8542848b63115a) (w 0x1e8c4808827105e 0x1f6c4048753102a 0x16dc2d087c3103e 0x23c08b85b30b76)) (q (w 0xa0c0d2408f802e 0x13e40c641178db2 0x2f12040c081002e 0x20240b786d909f2) (w 0x2043fd411b802e 0x5bc36c4081802e 0x21f44178a4902cf 0x5f600b87fb0ae6)))))))) (q (q (q (q (q (q (q (w 0x15fc2e3892b022d 0x45e00b87fb02fa 0x5c08b80b10edd 0xb4453341178102) (w 0x1dbc00b816701a2 0x20408b80290162 0x23a014c0170ff6 0x20601485b1146e)) (q (w 0x2c60b781770cd1 0x13c08bc0c70f81 0x5bc360417d89f2 0x1b420c5c55d030b) (w 0x62e0c5818d82de 0x62a0d2c16f0d7d 0x6a6047808102fa 0x5f40d4828b1755))) (q (q (w 0x6a604780290102 0x6ae36781690d51 0x6a43f8886902fa 0x6a6040808f0052) (w 0x1b3a0e0c8a50051 0x5c40b48681134e 0x23c0e0804f0d52 0xb8c39e41c18102)) (q (w 0x153c06c41c78eae 0xb442f384070a92 0x7a65d580d981a2 0x235a0fac08f009e) (w 0x141c32d82e30aba 0x10bc08885630172 0xb8c32d4211878e 0x9fc05c87810a0e)))) (q (q (q (w 0x15341e382110ac6 0x50c06c8be7085e 0x84410a8be68423 0x2ef4493421181b2) (w 0x16742b980d90422 0x8762ae818c8423 0x62e25c82110315 0x62c108cbc90e75)) (q (w 0x7040fa828b011e 0x22f401481a90102 0x2040e081f50516 0x16d409540818052) (w 0x24ca095c0810052 0x4ac027869f01b2 0x204014808f0b6a 0x1b140b5869e8257))) (q (q (w 0x5f4040804f050a 0x4b404780290256 0x13a095c0810052 0x4ac3cb82850522) (w 0x23c014808116ae 0x23ac1ae804e8053 0xa404785b30032 0x20642e85028033)) (q (w 0xa2095c8df0051 0x1b62095c12b065a 0x13c35a81691036 0x4ac2dd87a3011e) (w 0x5f600b80190052 0x2cc3928b4f057d 0x5640b686fb0d16 0x32c39889f30db2))))) (q (q (q (q (w 0x138c047886b0a9a 0x4ac2db85bb0f46 0xa40be80170032 0x23c014846706c6) (w 0x2ce22188cc811f 0x1574095c55b1015 0x1ff42de882882db 0x62e21f846e82fb)) (q (w 0x2e6a0d4c44917ad 0x11b42b4838907c6 0x7d600b87948383 0x6060c081830aa1) (w 0x89e0b8815f0cd5 0x89c374815d0ced 0x9b6020826e84a7 0x9ee27e82c90af9))) (q (q (w 0x1c6a0e0c43b0381 0x15543f5429b802e 0xace2448a60855f 0x1f8a15cc4411451) (w 0xafe3a387eb097a 0x171a164c54d0939 0xb3e2be857b0ace 0xb761908323082d)) (q (w 0x1d1a085c09f0215 0x16f451b42e58d06 0xbd65e9872885e7 0x34003801114a5) (w 0x159c1f9818085ef 0xa2c2ae87288633 0x1cc4008800d000e 0x16745c8431b8e46)))) (q (q (q (w 0xc6e18d8696863b 0x60c0bf800d02f5 0x60e2a9873482f7 0xcfe38d8339802e) (w 0x1c1a19cc3390635 0x4432e8557045e 0xc6c19c800d000e 0xeac1ab431b8d2e)) (q (w 0x1c13e86c88673 0x17221a2c011001a 0xc6a1adc5991592 0x63c24e435d82ea) (w 0xd8e2a987c4831f 0xdd62da82cb10b9 0x15c217bc2f70e69 0x76c5848181070a))) (q (q (w 0xa1417a437d87e6 0x1c00885290e62 0xbd61ae870f001a 0x15c21aec1750c61) (w 0x6040ed837d0876 0x2044f4418187e6 0x9445e140818afa 0x74c29287c10102)) (q (w 0xbd438f82f70b66 0x1c008800d14ea 0x74e082896a8103 0x28d20edc4db10f1) (w 0x2a6217ac081063e 0x80c29142f78f56 0x20d21bec499092a 0x16121c0c5e30cca)))))) (q (q (q (q (q (w 0x110c20b438f8f56 0x4d603a81348743 0x13a16fc08105bd 0x110458c43a38526) (w 0xf0e21d8b18874b 0x5c1e2c5530d6d 0x291c00482de879b 0xf644e580130817)) (q (w 0x1c3423b843d084f 0x69a220c5a708e2 0xf7c4e9446380b2 0xa2c3b9447b87aa) (w 0x20bc144877288ff 0x121648f87de8903 0x5a436e80d11339 0x93c35c82850f4e))) (q (q (w 0x20bc3b9847f0902 0x22c1eb809488ff 0x2741d880928903 0x12262ad89288763) (w 0x11fa0ccc24b0331 0x2dec52e447f978e 0x11fe4df847e891b 0x16cc2b284d711bd)) (q (w 0x12462dd88e6891f 0x28d441e839308ed 0x10ec232449387e6 0x128e063840688cb) (w 0x2225ac55d0ee1 0x2b4a1a0ca130682 0x15643b844bb8706 0x130e28583ee897b)))) (q (q (q (w 0x134e3b18aff011d 0x136648e832d0ee1 0x2e6c471856915cd 0x1dc42d984770e1a) (w 0x1ca226cc4d9123a 0x1ca226ec0f701da 0x15341fb848d007e 0x3ae07582930802)) (q (w 0xfc01e8649031d 0x103427987290c56 0xf1c3b8854d07ee 0x1db43b080190802) (w 0x3ac24f84c9099e 0x10c414980d70ece 0x2d7437284dd0ec6 0x12f201ec4d90eca))) (q (q (w 0xf43b388a109a6 0xb8c4a5403d8526 0x63e2ce87c081d7 0x63c3b9842f01d5) (w 0x21cc1b388d70346 0x13643b2855f0222 0x2c2075c7710a4a 0x594372896100d2)) (q (w 0xf414880290eb6 0x1c1c07587690526 0xa63b884d90eca 0xf628482e30985) (w 0xd9c014816f111d 0x1db2014c4d90eca 0xa4c02380290cf2 0xa63b8847d09b2))))) (q (q (q (q (w 0xb843b9810f0dc9 0x18a4047404785c6 0x16c4023875b051e 0x68c4cd871c808f) (w 0x141c4cd83ee80d3 0x68c03487731526 0xb64070828f0e76 0xa434d80470eda)) (q (w 0x2d545fc40698ee2 0xb8c17087730dca 0x1dc402380690eb6 0x1d92023c0290d36) (w 0xc2c0ba86e50322 0x75c430847902be 0x1a6c0b4880f03a2 0x95c383855f0052))) (q (q (w 0x16742b3857f0a4a 0xa623e8a610ee2 0x1da41d18af9011d 0x1d9c3b8859d0052) (w 0x8dc15182f88053 0x1a63b8827f109e 0x159c14a81db0629 0x1a41f987710b3a)) (q (w 0x1544159841a80d3 0xbc2058c26304d2 0x1c1c05880690f6e 0x1dc42ce85650ace) (w 0x28ac18a406987e6 0x2bdc5ba844d15ce 0x16742b383f300d2 0x14cc23c40698ee2)))) (q (q (q (w 0x157c43087b707fe 0x1dc443c859d0afe 0x1a6c0b587648163 0xc4414889671162) (w 0x1dc42b3859d0af2 0x9bc080841481d7 0x33c3ac836d0e52 0x3ac3ad8afb0052)) (q (w 0x1d8c26785210406 0x159c2bc8af700d2 0x1db405883f70a9e 0x157c43085330c66) (w 0x2dd443c893b0afe 0x103a058c7710b3a 0x1a6c3ac80e1008e 0xe8c149827d0ed2))) (q (q (w 0x1d8c05887610032 0x11e3b8876700d2 0x1db451d84d70031 0xbc43ac875b0052) (w 0x11c43c87b705fe 0x1d8c3b8859d0e0e 0xbb43b4401980d2 0x2de4267873b01b6)) (q (w 0xa442b2869b051e 0x1db400c87730b6a 0x2e5a014c7710cf2 0x11e3b087710b66) (w 0x233422783410835 0x2fe2034c3f31456 0x11e3ad869b008e 0x1a6c023815f0dc9))))))) (q (q (q (q (q (q (w 0x25840c240478eb6 0x1d9438381650dca 0x1d6c023876109b2 0x3f455982f4808f) (w 0x1db437280691156 0x1c1c1f986790052 0x972014c7610ee2 0x1db2034c1a30702)) (q (w 0x1d942178069067a 0x1da400c87731562 0x1cec3b085b515f2 0xa43b180e10ee2) (w 0x11c148869b16f2 0x2c43d786e48163 0x11c5bc80290ec6 0x1c72058c0190ee6))) (q (q (w 0xa402340db8e2a 0x136c34a87708053 0x1d6a023c7610162 0xa4c147869b09da) (w 0x1d6400c877301d7 0x1d8c1d1876904fa 0x1d9405887710052 0xd640474029808e)) (q (w 0x1da2023c7710052 0x9f41d1875901d6 0x643b98771008e 0x11e26b8a7a8033) (w 0x1d6a058c00301a9 0x1bbc34d829102de 0x8dc34d40eb8d82 0x3ac00c876302ea)))) (q (q (q (w 0x2acc5418adc821f 0x6162da83f307fe 0x43c3ad80eb06b2 0xa400c87630ee2) (w 0xa62d984928033 0x6600c84d90ec9 0x722075c76f123a 0x43e24a84970082)) (q (w 0x28c20c84230aa1 0x1f241ab40a3813e 0x2d342cd419194c6 0x3ae4cb80ea8393) (w 0x76e1c2843b1611 0x279a12ec37f0e21 0x69a131c51308a6 0x167c53742b380aa))) (q (q (w 0xbb629d809c85c3 0xc8217ac0c912b1 0x2c5c0a288cd013e 0x2b609480ac85f3) (w 0x10aa058c00b0161 0xa92050c3ff0142 0x1e4432b430b8ada 0x81446e43158ac2)) (q (w 0x8162b38597147a 0xfcc55982f91141 0xcf62cf820485f3 0x1c820cec2e30339) (w 0x1ada173c2e710da 0x118a1b3c7550526 0x131c2b0436d87b6 0xe8e1e686b48703))))) (q (q (q (q (w 0xfbe2aa80171015 0x196220ac0c104a9 0x204396441985be 0x10ae1fc89088103) (w 0x20a2231c3df0135 0x209c23ec0170aa6 0x1e840b88688891b 0xf361e686a68927)) (q (w 0x1bf225ec56f1195 0x57c35d44c38aa6 0x2f4066841889a7 0x13762ad882c89b3) (w 0xc7c20c84cb06ed 0xe0c22d43778642 0xc640c1445b86fe 0x20218cc2f1067e))) (q (q (w 0x91c056433f957a 0x91e1fc83c2815b 0x12ea158c59f0561 0x151c25e4005800a) (w 0xfe60688a668787 0x1b5225dc0e116b1 0x18e225ec5ab0ada 0x48420544cb85fe)) (q (w 0x16ac45944e1824a 0x13962de8ade89c7 0xdb2273c55b102d 0x110c58c436d80ee) (w 0x140e2ac878089ef 0x62285c3e91489 0x23943b845118516 0x1b6a290c28b0a3b)))) (q (q (q (w 0xe4c251852782b2 0x100406385268947 0x1e943868b2b07ea 0x1bf425186fd0522) (w 0x2c42251c2910f4a 0x1cd417c452789aa 0xb8c20745298886 0x1d54144851c881f)) (q (w 0x1adc25184768a3b 0x169c22586fd02be 0xab43ae80988947 0x1dc41d813d0292) (w 0x2cac34686db07be 0x1124057817102d2 0x17a437e8a09087e 0x1adc50f815f0c16))) (q (q (w 0x128c41882e30a42 0xf0423744a38a3a 0x344203452b8946 0x44414a81690db6) (w 0xc4412b851d037e 0x1adc14584b48a5b 0x2822296c3270a5a 0x17ec12d825f0002)) (q (w 0x5a430d85e30bda 0x602980e106ca 0x14ac000852d1015 0xbcc41484c5042a) (w 0xa5448f824b102e 0x6fc3e385210d6e 0xb8c18882570a3a 0x12b40d1819c8003)))))) (q (q (q (q (q (w 0x10041fa8b2c833b 0x5a436d425b86d6 0xa5412d80d106cb 0x14740df82570622) (w 0x43ee85210d6e 0x96c0ce881684b7 0x26ec1b2425b8a3a 0xa5435b825b0fda)) (q (w 0x6fc29082570622 0x76c595425b8a3a 0x28dc5b689550a4e 0x76e233817d1052) (w 0x1fb400088930fb9 0x96c414817d03b6 0x247c3ee400188ce 0x5f651c8a3b102e))) (q (q (w 0x1fb42d384a308e1 0x76e00088310a52 0x5f40ed84410fb9 0x441885290fda) (w 0x629086b70a3a 0x15740bec2850031 0x76e00087a51016 0x12d40ed82770f15)) (q (w 0x9dc00c41db9016 0x96e045802c8033 0x1e2c00cc8e50031 0x38421780688883) (w 0x15b409281c880d3 0x15b422885968393 0x12d614589a48947 0x22442a4854f0655)))) (q (q (q (w 0xcae06882d10802 0x295a271c3e309c5 0x10b43c2451d8696 0x14a619984068a43) (w 0x2a22295c22d1311 0x1d4464452d8ac6 0x14ce03b80988a5f 0x13aa185c3850615)) (q (w 0xe2c1a043b7876e 0xbec4ec86f089d7 0x24dc58a453b85b2 0x3aa118c20b0462) (w 0xb1407541cb8396 0x15062ad80ea858b 0x151e21e84470fcd 0x263a2b7c55d01d5))) (q (q (w 0x3044414581802e 0x91c1d2800e8b07 0x16162048682874b 0x2240a9813314e5) (w 0x161e28688248267 0x1f3a2e5c3f31079 0x114c32045cf802e 0x174e2ac87988ba3)) (q (w 0x224420083f513a1 0xa2c07545d581a2 0x20a22efc55d0bb3 0x156440345ed8ab6) (w 0x17de14280ea8be7 0x10622fec44d0615 0x17da300c0cf017e 0x16fc31446059796))))) (q (q (q (q (w 0x18162fb88bb0c0a 0x209a304c0cb1121 0x183e302860b909a 0x3aa308c0171051) (w 0x3fc20c427184e2 0x11941a04617820e 0x3a30dc0ff119e 0x2b02123c24710b2)) (q (w 0xfcc15c838b0876 0x10ee2a987dc8717 0x88451f82b712b9 0x187625a86b68443) (w 0x1f8a312c0170fc1 0xa242a0462f802e 0x18e61d783ea8c67 0x1a7a31ec4511751))) (q (q (w 0x16cc0e0464184fe 0x19360ed87fc8383 0xa242b746518ab6 0x196e13e87810cb3) (w 0xb7a1cbc3970c71 0x68231ccac317b2 0x2e7c57c877f0b6a 0x21720d0c5030f16)) (q (w 0x29a42e58a3504a2 0x1df4341877f0b66 0x1cf40d0808f0ade 0x140c3c587810cb6) (w 0x68413388d68343 0x172e0818a408343 0x156c330c27701d5 0x2e7c014466b8342)))) (q (q (q (w 0x23c13b80eb117e 0x68433581db173e 0x9dc2b7465b8cb6 0x9e40ba88b48cd7) (w 0x19ce0d0827701d6 0x68413f866b0d55 0x185e55986168cf7 0x1d52339c6730cf5)) (q (w 0x3aa33dc74b0ab2 0x156c3f646878d06 0x1a6e2ac87f08d2f 0x19cc358c66b0fe1) (w 0x240a0d0c1a10cb6 0x196e28e87270662 0x4f2339c6b10efd 0x2d5c3c546b1924a))) (q (q (w 0x68235ec1a10a06 0x6435e46c1946e 0x15040d086c10b62 0x9dc35e40198496) (w 0x1b4200cc01901d6 0x196440641a18ab2 0x19662a0883084ef 0x21f235ec3f10add)) (q (w 0x157c18882850a82 0x1af440646c195f2 0x105612084148d7b 0x18e03180590c8d) (w 0x37406c816b0db9 0x1714200855d01d6 0x168c1f283f50ffe 0x2be41a5851d14be))))))))) (q (q (q (q (q (q (q (q (w 0x1b26360880d099e 0xcc41bd84210b45 0x133c39c86c906ee 0x34c14a43778d7a) (w 0x1ffa1bdcaff080e 0x1e9c1bb868f02ee 0x156400043778d82 0x203400c8377173e)) (q (w 0xc8a000c6c10f4e 0xffc1bd854d12c6 0xdbc267801904ae 0x9dc35e80010e72) (w 0x5c435c436f8d82 0xd2c323806506ef 0x1b043d384cf06e6 0x1af400080630d1e))) (q (q (w 0x16c1bb406586de 0x1a3c03283310c8e 0x1b043d3800100c6 0x24cc06e40018d7a) (w 0x2efc3ff824b01a2 0x18e0ba86b880b7 0xc8c0d789630399 0x171429b8b850666)) (q (w 0xfdc1fa804f0976 0x100414485650a9a 0x22843f7847f0e72 0x134414986b900b6) (w 0xc8a032c7570032 0x6be08f8ad100aa 0x22843f7808f0cb1 0x1940df800100b6)))) (q (q (q (w 0x16c145806280b7 0x11ba02dc7a70ffe 0x1a3c23d8477135e 0x14c14f8171066e) (w 0x1fbc2a683f50d72 0x95c45084010516 0x43ef84c50032 0xbcc41582890eae)) (q (w 0x34425780dc80c7 0x1e9c193824b00c6 0xa4418406380b6 0x3ac02d80010ab6) (w 0x23c160406580c6 0x1943f781cd837e 0x19603180eb0002 0x1d5c26886950581))) (q (q (w 0x18c075805b00ca 0x16c1428bbe80b7 0x18e341856e80b7 0x29aa032c28301d5) (w 0x15742884283811e 0xd2e45786b88583 0xa0e40681bf0505 0x1d5a02dc05b1469)) (q (w 0x16c3f782770506 0x14a400440018002 0x18cc5ab836680b7 0x33c16f4277837e) (w 0x172c5d588a117b2 0xfcc0b286930507 0xd9a027c04f0d4e 0x9dc359804f0ab6))))) (q (q (q (q (w 0xa3414480eb0526 0x1942027c1bf0abe 0x13c35485650b66 0x1344149828901d6) (w 0x9de428835e809f 0x23421b7c0f70831 0x2e7c24843738522 0xdcc32682910d52)) (q (w 0x29a4475829486e7 0x6412b85b3173e 0x13c469837785e6 0x19321b9c3730d52) (w 0x11ee3f884218ab2 0xdca145c28b0a81 0x2d4189447f914a 0x2d5c5cf88de816b))) (q (q (w 0xc4e23f86510b66 0x17621b7c36f0f95 0xc7a189c3730626 0x2acc08c80bb1482) (w 0x4661f988a1146a 0x3b61b780ed0f95 0x22a2164c0330591 0xfd4200412d825a)) (q (w 0xa2e14588d086df 0x25ba1b9c5db01d5 0x32c075447f92c6 0x23c08c87e28197) (w 0xa2c18d804f1016 0x25840c641198d56 0xc4c18d81650dea 0x46608c86ab025a)))) (q (q (q (w 0x232a0c6c4b50add 0x167410244af836a 0x46414582c0896b 0xa5412888a08583) (w 0x4b4188801904ae 0xa2c35b808f0d4e 0x97225dc2c1009e 0x28d455983350506)) (q (w 0xc6c189846705f2 0x1acc35383f3025a 0x1adc027808f16ae 0x12ec22f82c10516) (w 0xa0e14582c10d6e 0xc4c12b81e90529 0x64027812d0622 0x4642ef82830cf2))) (q (q (w 0x13c0c686b6809f 0x4d2027c1190516 0x49454287bd124a 0x3844ee41198ada) (w 0x3c0c58252825b 0x11ac1f884190a3a 0x19a209ac85b110a 0x174c0c5c17102d2)) (q (w 0x1004068846f07ca 0xbcc5cf81db026a 0x3ac2678af9050a 0xfc420c4135809e) (w 0xee4237418d85e6 0xde40c680330936 0x216c09a83cf0686 0xc8a09ac0eb099e)))))) (q (q (q (q (q (w 0x133c23f836b01a6 0x2a520c6c3f70a9a 0x6341ec83cf1396 0x20409a83f507ee) (w 0x23ea09ac0eb05e6 0xcc41bd418d8012 0x94e1b7800e83d3 0x344448865b07a2)) (q (w 0x5a40b886cf0d02 0xfc402787970e4e 0xa24267828503d2 0xdaa0f4c01904ae) (w 0x3442ea867707a2 0x13c0ba893302e6 0x86424a4283850a 0x1004203854d07ea))) (q (q (w 0x4d414181e88433 0x16140bd413581d6 0x187c20c83210992 0x5ee144804f0e4e) (w 0x1fc402984bf053d 0x7a63a487d10fc2 0xb940708b1f1499 0x158c29687c10002)) (q (w 0xed40f480b90992 0xd5419382850766 0x15242a683f3080e 0xcdc0bd89cf01a6) (w 0xfc4144804f0032 0x12740ff81b88173 0x29320bdc5190b2a 0x384217840d1572)))) (q (q (q (w 0x11ec33d868303ff 0x243e0817b0002 0xccc14284c90ac6 0x15341fa840714ba) (w 0x95c4e780d30a92 0x2e4144804f0032 0x10642648a5c82f7 0x95c05c817b064a)) (q (w 0x2e61f882890032 0x10820bdcb8b0f2d 0xa0e3f087f1011e 0x7fe341808f03fd) (w 0x1d1c0e388f31719 0xfcc14181ff0e7e 0xa14144804f04ae 0xa0a0ffc0190002))) (q (q (w 0x148c24e85891266 0xe0c42e857103ae 0x34419a855106fe 0x10041ff824d04a2) (w 0xc144804f03fe 0x93614284c90172 0x3440bdc93302f5 0xa0e142804f0802)) (q (w 0xcc09181e11195 0x69c09b809907f2 0xe6c25b8681010a 0x101c19383350726) (w 0x57c36786f301a2 0x14c047864d02d2 0x1f443f087f10ff2 0xa2402787970e92))))) (q (q (q (q (w 0x132405c8003001a 0xa0c1f9824d050a 0xb3415d84ae80a7 0xe6c09e800d124a) (w 0x3442038123866a 0x93402989330006 0x14e05c804f050a 0x78619a858d04b9)) (q (w 0x5ea029c56300a5 0x153420080d1050a 0x48a029c04f00a6 0x34420084070a9a) (w 0xc2e281690d9e 0x258c0d341238f2e 0x8642a683350736 0xc0688401080e))) (q (q (w 0x1bcc0b886811716 0x48c2d280010f5e 0x643f08797011e 0xa1405c8289009e) (w 0x24ca091c0530aca 0x1ac20bdc04f050a 0xcd41cd8499036a 0x34420084070a9a)) (q (w 0xc006812302f6 0x126a091c0530172 0x16242e58a3503c2 0xc09183f3162e) (w 0x14e02985650172 0x24945a8851b0b89 0x159424b817b027a 0xe6c2a68041001a)))) (q (q (q (w 0x23c1fe8285001e 0xfd419381e905ca 0xcdc05c835306a2 0x13c00c828900a6) (w 0xb34180845c8247 0x7fc09e859505d6 0x48c24585631266 0xff41cd81e9050a)) (q (w 0xa240278019064e 0x15241a98337001a 0x14c1a883f5001e 0x210c50441238172) (w 0x5ec3a487d10fc2 0x48c20380af01a2 0xcdc144804f0032 0x48e05c805306a6))) (q (q (w 0x1fc450485eb122d 0x5ec3a487d10fc2 0xcdc144804f0032 0xc9c05c805306a6) (w 0x100406880af07fe 0x245414f40538246 0x2e639f87930972 0x199430680b50925)) (q (w 0x1e5205ac35f05c6 0x95415680b50172 0x221c0e88097032e 0x10424b8b7f0a0e) (w 0x258c1be83370076 0xa1402780190ac6 0xe6c23b80030002 0xc9c19a837f0726))))))) (q (q (q (q (q (q (w 0x1004203854f0a9a 0xa2417980d11376 0x108201dc00300a6 0x119c027811106ee) (w 0x5a40d040418f32 0x4441bb864d0082 0xa241428467009e 0x3ac09a803b00a6)) (q (w 0x12542b184708077 0x1061d583ad075e 0x13c00c852108dd 0x4233864d14ee) (w 0x1ba412d8676816b 0x1e5427987af0bde 0x1cfc3cc87930f42 0xc9c0c68041016a))) (q (q (w 0xfd41f984070a52 0x10644e780d30a9a 0xfc400c80010076 0xa141bb864d05e6) (w 0x119c144804f0222 0x6075813500a6 0x4441bb85d30c99 0x14c2338289009e)) (q (w 0x112c0af86f08077 0x15640af86f48083 0x2c2c02940b58896 0x119c05a864c8173) (w 0xddc05c8053009e 0x14c144804f0222 0x4d400082850076 0x78c041400181d6)))) (q (q (q (w 0x102a01dc09b012a 0xb943f04053801e 0x14e00980528107 0x138409b806f07d9) (w 0x34407540b58006 0x48e007818c8173 0xa5209ac55d0001 0x6412b856509a2)) (q (w 0x4125804f0222 0x27a40678a828033 0xb2c57c87c115ba 0x2c3a0bdcb570b6a) (w 0x1fc20c6c6650bc6 0x1fc200cc0190b66 0x642da8af90922 0x13c0bd84ee8033))) (q (q (w 0x2854027417b8032 0x6609a817b0032 0x202a000c55b0001 0x600c8001026a) (w 0x3aa00cc6050f25 0x2e54546404f8512 0x15640ed413585c6 0x3f4081863082f7)) (q (w 0x2244e2813c8343 0x9c010802d013a 0x284200402780de 0x14ac00e402d8ad2) (w 0x6d616180ea8143 0x15c20f0c44d165d 0x2acc30f41e38542 0x7fe1c18bd483d3))))) (q (q (q (q (w 0x866000843d0615 0xb0c11f82ef0555 0x6360c689c8847f 0x2fb2108c2850421) (w 0x1de43a9424d88b2 0xd419c425b8422 0xedc03a86270126 0x5e606781788507)) (q (w 0x98c19e82e103c1 0x221459741e18e06 0xa1653183f3106e 0x149448983f30c2d) (w 0x1cf40e382f68513 0x35c14287570512 0x2c5c3a68913085a 0xcdc3bc87530002))) (q (q (w 0x193a0e3c25b0e7e 0x26ec075425b84ee 0x25545b68b2e84ef 0xe1422681908513) (w 0xa7e22a8b2e8323 0x1ac2120c24101d5 0x16e413d40d181a2 0xa86072857684f7)) (q (w 0x3aa155c2cd01d5 0x64c0754195832a 0x92612582488327 0x3aa12ac25501d5) (w 0x92c06a42ad90a6 0x33606680ea81ab 0x3aa05ec0bd01d5 0x94407540c18182)))) (q (q (q (w 0x34e06980ea84a3 0x3aa140c28101d5 0x9cc0754287850e 0x9d613a80ea84e7) (w 0xa6211ec23d01d5 0x92c14a42998496 0x93e12780ea852b 0x3aa15dc2d101d5)) (q (w 0x249407542c190d6 0xb3620180ea8587 0x3aa168c96501d5 0x179c07542bd857a) (w 0xbbe4d980ea85cb 0x3aa179ca1701d5 0x276c07542f792be 0xc4e43880ea8617))) (q (q (w 0x3aa198caa301d5 0x290c0754015802a 0x8be11780ea8673 0x3aa1a1ca5101d5) (w 0x268c07543518f7e 0xd7e27c80ea86a7 0x3aa1b5c89b01d5 0x92c57d436f9602)) (q (w 0xdee59980ea86ef 0x3aa0b1c16301d5 0x1ef4075437d967a 0x31606280ea8707) (w 0xb52158c2b101d5 0x292407542d58496 0xeae1fc80ea870b 0x3aa1d9c24b0981)))))) (q (q (q (q (q (w 0x136407540d981b2 0x2c612580b08773 0x3aa125c5dd01d5 0x1874075432b8656) (w 0xfc620a80ea87b3 0x3aa1fcc58301d5 0x46407543fd8c12 0x20e04180ea8233)) (q (w 0x3aa11fc23f01d5 0x22fc2fb40d181a2 0x3c0048aa081d7 0x102e22384748807) (w 0x20b2206ca6903b5 0x44e4f0840d0226 0x169c10c840b00a5 0x109a089c1131122))) (q (q (w 0x23141c14219879e 0x22b44e343cf8586 0x27c58c82dc8817 0x110c1f98aef0802) (w 0xfcc41b40b38166 0x44515861a85bb 0x28d41c5831e881b 0x10642ac86430b6e)) (q (w 0xfcc50c8aef0c42 0x96a1c5ca2b081a 0x13ac20d425b8a12 0xae41d2810908ca) (w 0x28ac1c583f30213 0x21642328012881b 0xfe204fca2b013e 0xd0c52d86210ab2)))) (q (q (q (w 0xfcc15c88551456 0x35215cc445162e 0x27c20682b91566 0x3dc123409f87e6) (w 0x2ec18d83ff063e 0x28ac1f9811115fe 0x91e49e86b481ef 0x42420c83e30569)) (q (w 0x27c56180bf074a 0x28ac1c583f301ee 0x1e8204fc3f30802 0x11342c940bf8c1e) (w 0x10c443f40f78ada 0x22fc2ec40e581ca 0x5bc36641098fd6 0xae62af82be856b))) (q (q (w 0x243215fc9cd0211 0x1144378438b8482 0xf8451787e702c2 0xfe653c8794874b) (w 0x1a9c2ab84670105 0x151c27d898e8107 0x1f842d685430b32 0x195c2f1853b0106)) (q (w 0x127c353877d0ac2 0x19fa041c5ad0a8a 0x151a1d2c3a502e6 0x16641d287e107ba) (w 0x4b415c8314874b 0x16b41d282d905f6 0x8c218ac6a70efa 0x185415c87e513f2))))) (q (q (q (q (w 0x8c63a3877d0e36 0x1a9c11883150105 0x155c0e583168107 0x68c241812d05f6) (w 0x143428a87e50572 0x1d1c11880830a0e 0x16b438d877d07f2 0xafc35387e90f2a)) (q (w 0x20c55d87948107 0x20c07587ea8107 0x27343f540838f2a 0x72e2a9868c825b) (w 0x48e1fb83f50245 0x9b2118c6251559 0x9042a8426d807e 0x159c2c78b4a8483))) (q (q (w 0x100414c80b88573 0x16ac56a42998a92 0xe960ca8254862b 0xfe61a8806f141d) (w 0x105a14fc44f053d 0x22ac14f8053005a 0x1c0c33c888514aa 0x10363bc875307e6)) (q (w 0x106c08180fd03d1 0x82c04b41e987e6 0x191455a8ad90ce2 0x1cfc2848721115a) (w 0x43a684a50422 0x10562ae8250812f 0x25c3a885b10afa 0xe6c1c983990e96)))) (q (q (q (w 0xd5c20083ff006a 0x115414f87490eae 0x1d141f9844508ae 0x40f483b7066e) (w 0xbe420687790ea6 0xecc1fd40978e06 0x5e419887cd0c3e 0xfcc000840115de)) (q (w 0x21e20bcc7790ea6 0x7863ab81e109be 0xa142ce81ff0681 0x1d4c44286790e06) (w 0x1d2a0f4c3f30ef2 0x1d5c219828585ce 0x1d443a481c703d2 0x1d340bc8679013e))) (q (q (w 0x1d4c108873f0002 0x5e604b86e30ef2 0x1d443ab81c70509 0x43a6867903d2) (w 0x25c37182110e7e 0x1d4c0bc8b19085a 0x1d220e3c3f30ef2 0x426f869502ca)) (q (w 0x25c37182110e7e 0x7a60e387790ea6 0xc233825d0e9d 0x15fc1f981791632) (w 0x1d2204bc1c7012e 0x16c41c480970512 0x71c3bc875303d2 0x1d4c00081c703c2)))))))) (q (q (q (q (q (q (w 0x11c204bc67b0ef2 0x1d4c13281db0b66 0x19e404741798ef2 0x8440b7873e838f) (w 0x5e43a487790ea6 0x1d144b086e283c3 0x16743ab8b690872 0x1d3438180c70f82)) (q (w 0x1d4439e873f0002 0x19ec0f086bf038e 0x25c3a381790e92 0x7863bc87530422) (w 0x1cf40f084ed0d31 0x84439f80010e9a 0x12d43ab80970e8e 0x1d4c0bc87490cf6))) (q (q (w 0x23820f0c7030ef2 0x78413f86990422 0x5e43a487790ea6 0x71e0e3875082f3) (w 0x7860ff821908ed 0x1d4c29281e98b66 0x25840d242658ef2 0x15fc276823b0d32)) (q (w 0x1cfc000874d0e06 0x5e404b87470422 0x1d2439e87790ea6 0xd7c5d5417984ca) (w 0x84439f85d9034b 0x1d5c2ce82650e92 0x8ee3bc875302f2 0x31c1bb82d50639)))) (q (q (q (w 0xa5422f87b70f82 0x5e43ab859d0476 0x1d4c29282110002 0x2f2433041798ef2) (w 0x23c3bc875302f2 0x1d1c0e380970e8e 0x19ec3bc8753012e 0x1bc066813c812f)) (q (w 0x71e2b5823e82f3 0x1c3419681ff00a5 0x2732108c5bb129e 0x11245d6423b802e) (w 0x8461088490847f 0xb0435380170d69 0x99602785790a92 0x1e8c142c1690db1))) (q (q (w 0x844096835f002e 0xa12132c265009e 0x5c35a87a301b2 0x16dc2d98287025a) (w 0x1ad2096c21104ca 0x13c36c4265809e 0xa140b48264850b 0x4b609682bb002e)) (q (w 0x5c096804f0f45 0x13c157412d8422 0x4b6143812d0fc6 0x4b45db8359091d) (w 0x2352096c12d0aae 0x9964f4857910ba 0x944424853908ed 0x1594132829509be))))) (q (q (q (q (w 0x23c3f580010b66 0x4b41ac821104ae 0xa140478108850b 0x8ec096c12d06b2) (w 0xa16070840e8477 0x15e2144cbb7112d 0xa7e2b38b9106ee 0x6c608381b116d5)) (q (w 0x1fa2173c5530d69 0xc7600087e5033a 0x157c26a812d0f9d 0x19ac3f1433194f6) (w 0xcc6198877d06ef 0x1f84031c0630fc5 0x157c08486a70662 0xede02380968663))) (q (q (w 0x18c04b43318662 0xfee2af81090d4e 0x1a9c38d80410969 0xc743f7855f0212) (w 0x3ac3ca80970662 0x1a9a020c3770efa 0x18e2af810900c6 0x13c02083fb0fc1)) (q (w 0xf2c47b4041917e 0xf3c2e485fe81d7 0xd4489431d87f2 0xd4454e83828663) (w 0x452743778c6a 0xfee0d1894c8797 0xfea206c5530db1 0x68c2fc43fb895a)))) (q (q (q (w 0x20d44368486881f 0x15d2210c509095a 0x1d7c5db44279332 0xc62218c29100ca) (w 0x43fd8a9304f6 0x43fd8aad0a1a 0x28ac016834084f7 0x2d9a016c34907e6)) (q (w 0xc660aa8151010a 0xc5a0f7c22b03dd 0x6f2115c5ad05e2 0x74c0aa81d1010a) (w 0x17220e9c30708ae 0x7dc04c859507c2 0xa6406880890406 0x74c35380170533))) (q (q (w 0x18f412689a900ee 0xc1c18d823d04de 0x147c02d42f18d6a 0x16a18bc1df12b6) (w 0x5c0ef8aab063a 0x1a9c1be86a300de 0xbc4082810101f6 0x2eac33086b504e6)) (q (w 0x5dc13a88f50cce 0xc4418d846702de 0xb9e33082e680b7 0x16c35480df07b2) (w 0xc761ef853285e3 0x118c04d83d504a5 0x7f42148ace84a7 0x4dc42087b303a2)))))) (q (q (q (q (q (w 0x2c04883df01a2 0x15b4007400b8172 0x8d40fe83bf159e 0x1d403b87b30e6e) (w 0x2e4129800b012a 0xdc01f80310017 0x15fc1738910806f 0x16c178869302b2)) (q (w 0x16e15588c4807f 0x27ba01fc275007d 0xc1c0aa82730112 0x62c35d88110896) (w 0x57c2bf823d04ae 0x130a048c03f02d2 0xc7420140958e66 0x1bec04a843d088e))) (q (q (w 0xea410082030cc2 0x25611e8805037a 0xbfc03a830501a1 0x57c0c5c6e1026f) (w 0x25413781bd844e 0x8f40488805044e 0x62a04ac03f02be 0x2a0c5c23d100a)) (q (w 0x9bc13680330072 0x89c37080950316 0x57c188823d100a 0x2e1398091007e) (w 0x2ba431280770531 0x93413981d30ff6 0xc1c3d6863d0cc2 0x1b3c38f86810de6)))) (q (q (q (w 0x444188823d0016 0x5a40af817502e2 0x17242cc400b807e 0x33418b835103fa) (w 0xe9201cc3070cc2 0xe4048c3830586 0x19843fd86251556 0x33438f823d04d6)) (q (w 0x1bcc0828b4100de 0x106201cc6cf0d02 0x2204ac66f1046 0x16ac18a8ac50946) (w 0xe4c1b741058896 0x2420c5c00908e6 0x2b6c2a4818b0a3e 0x334003844b058e))) (q (q (w 0x8240a0806c8123 0x7c1c18339011a 0x3340038255032a 0x8240d4806c8283) (w 0x162c0a082c3011a 0x1ec09e406d800e 0x1b45b083830586 0x24418880cd000e)) (q (w 0x1b622581050392 0x1f41998501073d 0xe4c035802a80f7 0x1f4066807b07be) (w 0x1ac10c846e80d7 0x1f409e82ab049e 0x8f4135806d0012 0x724066827301be))))) (q (q (q (q (w 0x40407d8095020a 0x5a400580390896 0x4440b8817502be 0x261838311007e) (w 0x25cc201844717ad 0x42c05380a91076 0x1b8401b88c30dda 0x89c13b831104e6)) (q (w 0x5a400580390012 0x4440b8817502be 0x1032004c311007e 0x1aec06f86db0cc2) (w 0x5a400580390012 0xfc0b8817502be 0x154c36d40098622 0x406f81690db2))) (q (q (w 0x154c1ec400b8012 0x2c01cc6b5006f 0x2e004800101be 0x9c06886df1509) (w 0x9e08c806f1552 0xfe06f80011371 0x20422580270d19 0x8f407a83b9007e)) (q (w 0x112c2c3830704e6 0xe40b8831101be 0x3ec2c384190016 0x112c18380f501be) (w 0x24000823d01e2 0x1bec2c086f0804f 0x9c004800102be 0x1ad42a989108073)))) (q (q (q (w 0x42bf8039007f 0x9d409884670012 0x5a40ac86928073 0x1ac269869080d7) (w 0x9c01c827500db 0x16ac1a680528073 0x166c2cc856d0786 0x9ac0bc82c30a36)) (q (w 0x15fc0af803e80f7 0x1ac23380090002 0x1ae013803901f2 0x1402d82ff00f5) (w 0x1b843768227019a 0x41c036806b0d26 0xe407c844301fe 0xe32002c009004e))) (q (q (w 0x5d4552402791ea 0x91c00480050002 0x1613a80090002 0xe60b781650d75) (w 0x2c02dcbab0355 0xe9420c400b80da 0x246416183b90242 0x112c0bf858702a2)) (w 0xc1c07a8b9d0f5a 0x6b847a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2040039),(2,1148518520427388980),(4,1148544361098125364),(5,9408663722095788171316),(7,119860593524871),(9,119860593524883),(10,81922609283100),(11,16979533911),(12,1121506265894813760),(14,936845489248256133),(19,123155906756673),(20,1139547610023649480),(22,9335052418625299865762),(27,138546585698328),(28,86871888371777),(29,62871669594184056575164548),(30,38387564200851425974476841),(31,74959009193811749632180248),(32,139104932773974),(35,139104932995241),(36,80273342496889),(38,594280739471172763566899650624),(39,16711491636),(41,131956026753228),(45,123155772538945),(49,1121513961469689897),(50,12953264180),(51,626448742861052901885496926262),(52,314470925933356879279032705049),(53,631419243803485764356211392564),(54,86871888822337),(64,1966243),(65,1148535560240545856),(71,139101644062807),(75,1376296),(79,15101255881),(80,72845455315074671814230149),(81,8338914727846705537171),(85,633897843965308308550574800926),(86,968376734893375635),(88,702645114753835061),(89,140202833797282),(90,4868295826080029073245071322808453),(91,8228216236355917185054),(92,10537312308),(94,86321663205428),(95,131948912115776),(96,10000425012),(97,1121522761320939574),(98,1148557003737735220),(101,10268876852),(102,86321663090740),(104,783715406141554740),(105,10000310324),(106,5756068780064155664437),(108,139104328327220),(109,4685981958111276490793),(110,1143996227424518168),(114,255046177048793809618980880415),(117,111225344855152481691770897),(118,72544072572557129944342660),(121,548888),(122,8523251546600273862791),(123,1153061708313092311),(132,117658012811350),(134,963870386419859607),(135,8781695141208057626801),(137,9408920465210988462200),(138,1116979577060073497),(139,1153060608935174297),(141,9445872512790967279681),(142,986391683158745236),(145,14161658060),(149,16912252981),(150,9335065928868989313079),(151,8191322758109539254407),(153,4888610422728648514998616997470353),(154,314470925933343368480821796889),(155,77076068480916569724166196),(159,9408979025202968649887),(161,14094147737),(162,14899929223),(173,1116978477548707865),(177,77078356138423473780547636),(179,1116978477548707905),(182,2064437),(188,846763051340308532),(189,138555177050213),(190,136902150684724),(192,76776087740493725991239843),(193,16912769145),(194,9335174015815171711133),(195,59847953106111429574983815),(196,140204713050337),(198,4685968444011242053657),(199,1148557009912463508),(200,1148544363515273416),(201,95119098552372),(202,95118829854772),(203,94569275629700),(204,92370050777141),(206,4685981958109330333737),(207,85768618385433),(208,7932964730244871258176),(210,9445872460014408966196),(211,7674561686727914750087),(214,864776900563443736),(215,522459663867091640850098307217),(216,7932924208295196221575),(218,106115556941876),(220,819750800968704134),(221,1035927981531660455),(222,631407152995650524776491286553),(224,1139547610023682263),(227,9334921798840124416052),(229,138548129767440),(230,9371846778644997775401),(231,633902378470253114877692625053),(236,1134992876326625345),(237,138555177050236),(238,102266259734690),(239,140202430685341),(240,1153060608935731401),(241,1144052860663316669),(244,1139547611030364361),(245,1153051809688305837),(246,1008906376451637273),(247,72846488364282292471103628),(248,1116998268758007833),(249,1008928926440464542),(250,1139528366354800704),(252,1121528814003601461),(255,140754468864219),(258,1153061709319749794),(259,131957436235919),(262,8264708866751091703860),(264,16980385985),(267,69521425950599287018160262),(268,1080987620258488521),(270,85768417058869),(271,77380587377136758519251089),(272,72844901872220064820994196),(275,86871082803225),(276,869296994543485073),(277,77077913200374231879483554),(279,14429659188),(280,123159664599136),(283,14429692057),(284,1080987069898621072),(285,1139534415144755255),(286,12282388532),(287,1153045213557809297),(288,1126024165750628404),(289,1126024165750956215),(290,100615985537171),(291,16644243480),(292,837769598262722613),(293,14698094644),(294,9408771827179013193873),(296,12684795956),(298,846774597487591476),(301,13909417050858997686327),(302,1144037465621373086),(304,255046176679795866753950859272),(305,1148557009375387855),(306,140754468536508),(307,12214255669),(312,12953509940),(313,12282306612),(314,12282175540),(315,14429691956),(317,9408924972110694588512),(320,12953395252),(321,69520614221783755847344273),(322,38387195193896964582727705),(323,11342651444),(324,136349710721144),(325,16711131160),(326,65974992961560),(330,864791195288797237),(333,139102583545977),(334,711652309847171095),(335,5192928284428276736184850930958389),(336,3800421132487614603295),(337,864796144030818462),(338,77380661420845722727334094),(339,1148548761762881695),(340,4685936917165254303785),(341,103915459944500),(342,6936691930377072246836),(343,136353803968598),(344,9408979020803848200244),(345,7674561691126296838279),(346,963856088674517057),(347,869298643609600157),(348,9408979010905961848994),(349,139100905775156),(350,1139514621251829812),(351,14362550358),(352,14094114868),(353,851275997957562420),(354,139101174472756),(356,8781690626611434561671),(358,115461875507252),(359,76473708756679523212722364),(360,118210654576692),(361,77078356138405333248000157),(362,7084410015748688412725),(363,1720444882482896927),(365,14905446628856175190060),(366,140202162643145),(367,80273342496881),(368,140204713058509),(370,14094147636),(372,14631420108),(373,1153061708313116883),(374,77682376290318932411252872),(375,968361341596360756),(377,1148557009375043636),(378,10268778629),(379,77078356138419625489850420),(380,14899929250),(382,860288145685758111),(384,1148522919883980959),(389,945865885528334388),(390,628940642424331268322051145870),(391,1144019320927789214),(393,140204712665140),(394,1148550411231813822),(396,5030587284512900177438913567162488),(397,1335320),(399,887298196832829572),(400,896305396087570564),(401,950348591616016516),(402,124804368744580),(404,140753663434952),(405,1139542660610236468),(406,16980517089),(408,118207567437959),(410,112163609419908),(414,1148557009375445154),(415,127558852305022),(417,118210989957172),(418,136900540391478),(419,127008492937417),(421,1144051203005808664),(423,140754468626620),(424,631422264347052794260856381492),(425,945865334027501620),(426,963883583378350214),(427,1035941177416278150),(429,631424382291869182459486142654),(430,7084207323526202138649),(431,140754468184116),(433,1116972980930379901),(434,1134992876326363161),(435,1135044003616849944),(437,896305396288897076),(438,7564070381167729320071),(439,115461875343412),(441,84672462872628),(442,9335174010317412245661),(443,5172611198900231592598311581843508),(445,633902378470167539337678536756),(446,5608481308422950846488),(448,206716306792489),(449,77075441242078467832651828),(450,140204712370228),(451,9408974517204690936015),(452,1794248),(453,5866771763054439981108),(455,572008833883758614),(456,1121519465470361654),(459,8855513638850856026253),(464,1148541614467727558),(465,136349643104280),(467,33249297426092078395867158),(469,900823290842685492),(472,932341889620869256),(473,5756068781163868618805),(475,139104932995112),(476,1080950232232017972),(478,819742000110026777),(482,138548666638360),(485,16711131238),(486,117657945710616),(487,631402014286158415111895785524),(492,138546787024920),(503,8322490455),(504,103365100068916),(508,5172611198598000137694654288142388),(509,38387564200843728721879071),(510,112713431982132),(517,15237479035874883067945),(519,2109625638609076444636702149255176),(521,170434436251703),(522,12684796005),(524,131951194325124),(528,38387564200847578019323945),(530,1860056472676524126),(531,1153060609606942930),(533,1139534965237276850),(536,1581209),(538,15435874357),(539,1481740908562669641),(540,38387564200843729393082399),(541,138551887863880),(544,138555176222774),(557,1144037465621446861),(559,140204713124028),(564,42207877481547381159018756632776679560),(572,131957301747884),(574,131949516423255),(576,8892262976071775912072),(578,628933990896997336276363714585),(580,1157562001888510005),(582,136355548889175),(584,139103322046657),(596,1080990367828877417),(602,1148557009912316066),(606,1148550411634614491),(609,138549069291550),(613,77380661380303427321823394),(622,138555109081141),(625,1148550411231764639),(626,136905372737681),(627,138553900974133),(628,123709488029855),(630,38387195238940657437827097),(634,114912388489348),(635,1148541614467727495),(641,12214837302),(642,138554371571884),(645,8892344049661161619596),(647,1085494518957596873),(659,136905372737737),(661,1085469776657268881),(663,8892267487368790024334),(671,9408979020803848028308),(677,140754468831411),(699,3800421132487614603286),(704,991319),(741,1040449725516734599),(742,11437553313091718209561),(743,1139528366891671624),(744,9408956492909435781240),(745,12885925952),(747,1823994134176776196),(748,16711360564),(752,8892253978219175354504),(753,3547447),(754,103364764606611),(758,138554572144693),(760,1121528261563514934),(761,16107151472),(763,16711688244),(765,3547433),(766,9445881515601102069975),(768,131951932645510),(769,3137847),(770,136902150586440),(773,16644964464),(776,1080932088410931287),(780,3514697),(784,80273342496868),(785,900800198816596040),(787,7674638263315883761806),(788,140754200436937),(790,3514711),(791,139102583201892),(794,8892267488468435869832),(795,3449191),(796,110511455780977),(797,3481959),(798,9408825870374541697174),(800,1121501872612966424),(801,1134987379439861884),(803,1143994578694602878),(804,3481969),(805,1153054010859307215),(806,138555176222816),(808,138555175993397),(814,963850593599782998),(816,16711606324),(817,1927610467087081566),(821,16711606373),(822,16108069005),(825,136904230830134),(828,139104932995273),(835,436896446344929305),(842,139104932921569),(843,138552827101237),(845,15033409632),(848,1148557009375518910),(867,122060220588185),(879,16845930644),(885,108202661339699891323461673),(886,711649014467035166),(896,4685909891719199383574),(898,4685909891719199383577),(902,17181712591),(905,1035908187637710950),(908,140203907621071),(910,13208440776058034642985),(912,13208440776058035019846),(915,1008886589873487968),(917,1080994215314563220),(919,77380661380295180246335647),(921,1148557009174143198),(949,1661884893657489481),(982,9408663734191356371094),(983,69824827285535),(985,1148541615004549255),(987,140754603188397),(988,936859236700397701),(989,1153060609606942924),(992,140754468864148),(994,1116972980930379896),(1053,923324245609709713),(1059,2056340),(1060,140754468831380),(1062,16107118704),(1063,140202162249881),(1070,1153060606586691772),(1071,140204713124076),(1073,1157564209166024768),(1074,1157562001754161216),(1079,1157562001888608320),(1083,1612420065218322502),(1084,140204713124072),(1085,111225640025578959729721392),(1087,31133566520765789206003734),(1088,140752589496465),(1092,1720444882952658999),(1093,140204712927420),(1097,140753663434953),(1102,7933005284632488460420),(1104,1761428),(1106,136904231297120),(1107,1044947826982305928),(1108,136899398729752),(1109,968389382095757447),(1110,3383655),(1114,12885426229),(1115,13422796872),(1117,13422362677),(1123,138551350526005),(1126,14899929238),(1128,10201571352),(1131,136892821962776),(1132,138548666081304),(1133,1396185707835744294),(1135,1153060608935731400),(1137,140754468610253),(1138,16912449589),(1140,10200981528),(1144,1153061707440644304),(1150,1139532766213562525),(1151,1080990367828746281),(1155,572008834085085222),(1157,1148555905367113890),(1161,14430027926),(1167,3800421132487614603289),(1168,99136086640987943144570948),(1175,15827774833589406449732),(1177,105563586043929),(1178,1148548761561579679),(1181,1153061709319880894),(1186,905312596214882452),(1188,1212563),(1191,140752589529289),(1193,1153045214095081631),(1194,1153054010859249871),(1195,140752589643991),(1197,71937838568131166416920721),(1200,905312596214915225),(1205,549700692145365843257385468049),(1206,76473413446610668924190877),(1211,1148555358832025663),(1212,846767450192248965),(1215,9408924973208125710498),(1217,9335174030108284944436),(1218,11437373174605322436639),(1221,109959283875945),(1223,2064505),(1224,1153061708514468047),(1225,139654620758117),(1234,16913465468),(1238,7121127828872801714200),(1240,1139531116677685405),(1247,17046683769),(1249,12885893184),(1251,13208337187766832390185),(1254,14362288214),(1258,7674750854955835465861),(1259,9408924951217557602463),(1264,16644022392),(1265,16913465464),(1268,140754468503740),(1269,1148557009375445182),(1277,99135754491495030974652441),(1279,99135754568056224505602065),(1281,8523251546600273993878),(1284,84628017435285879810891796),(1285,16912924726),(1286,138551350992960),(1288,4058752127205888040982),(1292,968389382095954055),(1293,131954818097257),(1294,122060220711062),(1298,1153060609002537133),(1299,138555109081189),(1301,14430085321),(1302,1396185707835744278),(1304,1116972980930379877),(1306,1761476),(1309,140204444623049),(1317,138551350829120),(1319,15436062822),(1321,80273342496893),(1324,1134987379439861861),(1327,8892375589155761168519),(1328,1884387),(1330,17046683773),(1332,1139547611030364308),(1334,923341288241266833),(1335,1153061709319905485),(1336,7674638264415529607308),(1337,8892267488468435869836),(1341,139104932995304),(1344,1396151622303997977),(1345,130305551278212),(1346,9408965504507206557855),(1347,15033376864),(1349,1153045213558153375),(1350,11437553330685716389913),(1351,7231853341407437701252),(1352,140752589643935),(1355,8486470663288422318214),(1359,14698446996),(1362,16644833376),(1363,140204712665245),(1365,8227964015537009361036),(1366,138553498476640),(1367,1540278906014588953),(1369,1720453),(1371,7010555477762455486575),(1382,9445881521099398504670),(1387,15235317908),(1389,9445881514501254660255),(1390,1153060608667033757),(1394,14093884489946423287870),(1396,1008926177124515936),(1397,118211594543254),(1400,136349643218968),(1401,12281913368),(1402,3468379737512246435871),(1406,111225344855152482161532969),(1410,8523395679382683246727),(1414,136904768757953),(1419,14899929286),(1425,1117015860943790105),(1432,314467903397401870129397424169),(1434,9445872513895646904477),(1435,76470978287233507569860753),(1436,5608377720134768689176),(1443,9150409306713055330424),(1449,9150598493085333971064),(1458,631424986754742959875395149974),(1460,4685981958111478079561),(1462,140753663434957),(1463,13245334264205454065726),(1466,1153061709319626942),(1467,10469416988),(1475,9445872508947844579485),(1486,8523220018653901873302),(1488,1153045214363517087),(1497,124809201172684),(1499,16643981365),(1504,15033172021),(1507,17046683701),(1509,16107044917),(1510,15237582615368918556697),(1512,1139476680784912409),(1516,1286291),(1525,103364630290565),(1527,8301967182756440096913)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2742999 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7740bc81270dd9 0xb0c09c813d00ea 0x1b840db81b30772 0x1ec09b826e80f7) (w 0x1ac3708227047a 0x1ee004815f000a 0xeac0de8a030585 0x1b8403d85ab1102)) (q (w 0x9cc11e815f044e 0xfc004800500d6 0x24000857f08ce 0x199a01fc00b0262) (w 0x1aa41be8177079e 0x29b2035c0270262 0x2ba41568727019a 0x5d4340824d00ea))) (q (q (w 0xe0c161806b02e2 0x2e743d6863d02fe 0xfc013830701ea 0x24002823d0016) (w 0xcc0d3400584ea 0x199c0ba86808013 0x5c40bb86a88017 0xf7c1f280b48067)) (q (w 0x1bc00e850b07aa 0x1ad200ec089019a 0x1ad201fc6fb02be 0xf32035c6d902d2) (w 0x5c366406f89d2 0x19842a9806a80f7 0x13a403d407d84ea 0x16c0b4807d0db6)))) (q (q (q (w 0x1bc13a866100d6 0x198413a805b00d6 0x198413a824680df 0x3642db835e80f7) (w 0xaac0bc407d80de 0x1f12046c31912d6 0x29cc16181790012 0x9bc0468b5300ee)) (q (w 0x4ea004c3e9047a 0xb0c03a852f028e 0x2361f4830305fa 0x2340bc8b470011) (w 0x142c03b8b528013 0xfa416181330112 0x48405e81388123 0x2340488009012b))) (q (q (w 0x2e409c40098d16 0x4045f7800e811b 0x24418f8a8e8123 0x49405c813d00ee) (w 0x23604a8179011a 0xbf403a80b90279 0xc8c2a84075811a 0x3c5d981e30026)) (q (w 0x74224843f00ee 0x88c09980890a16 0x8f415582c305fa 0x9a40a7400f87d2) (w 0x3c03a401382a6 0x3e002806f00fa 0xc0c17e807f01a1 0x2400781ca803b))))) (q (q (q (q (w 0x1ec0b8806f0cc2 0x60c398400980fa 0x2603e86610012 0x52404c81f704dd) (w 0x20ec00e80d11556 0x11cc5d0805300ee 0x8fc05c8081047a 0x1403e85c300de)) (q (w 0x3e00486610622 0x49421f80850025 0xf7c05a80530832 0x914440823f001e) (w 0x242e1806f0172 0xc44002807d0cc2 0x140e5868a800b 0x1ec0b8866100fa))) (q (q (w 0x143308aa4800b 0xfa002c07b02ea 0x9d433080050aa6 0x5c13b86f08013) (w 0x1ec0af80090dfa 0x1984002806d007e 0x9cc04b400584ea 0x3e20486868013)) (q (w 0x14a009c0170ef9 0x23a00ec44d08a6 0x50c5ec81af00ce 0x1c2c3be8961018e) (w 0xd5c1d0403f846e 0xcd40c083f306fe 0x16ac47840678002 0x15cc033836280db)))) (q (q (q (w 0x2db2033c09f063e 0xcd403387350b6e 0x19e18f8419013e 0x23c09683450e61) (w 0xcbc3118a59002e 0x188418f80670cba 0x1d63028a3080df 0x5c03dc6790e61)) (q (w 0x106419a8a530e6a 0xc7c03780670cba 0x100420a885c80cf 0x1cd433c85b1066a) (w 0xfcc310841914a6 0x197418f80490e62 0x1f618d831e80df 0xd6431082df00e9))) (q (q (w 0x1fe335870a80eb 0x28ec389864709da 0x1c3c02487310002 0x188418f841900ea) (w 0x1bc033872700fa 0x1c4c48f807e80eb 0x1bc310831f0002 0x23c321836300fa)) (q (w 0x1bc0df80750c46 0x1cc4147835c80df 0xc7c03780970092 0x19e03e80670e4e) (w 0x1ec047406f946a 0x1bc20c865d0536 0x11c398406f8c86 0x1bc32184190092)))))) (q (q (q (q (q (w 0x11c19183fe808f 0xf8c10c404780ce 0x19e03289ac8093 0x3b2005c0330015) (w 0x1c05040338102 0x1d605280a280df 0xfe203dc00106b5 0x27c014407d800e)) (q (w 0x1fe14980968053 0x25a046c4d7012d 0x64c04b408f844a 0x25626d80968123) (w 0x25a050c4cd012d 0xa3c04b40a384fa 0x29e1408096814b 0x25a054c21b012d))) (q (q (w 0x15c04b406180c2 0x17602e809680af 0x25a05ac287012d 0x6fc0dd404f809e) (w 0x2f60df81b8812f 0x662068c1bf032d 0x6fc11940df837e 0x3c60df829681db)) (q (w 0xa5207ac1bf09bd 0x294c02340f9837e 0xcfc1908494808f 0x191c19284190a1a) (w 0x272050c4190142 0x3ee038808f00c2 0x3fe184851b00f5 0x18143d286790f25)))) (q (q (q (w 0xb2c2bc4101817e 0xa443cd41058ad2 0x73a085c0010d5a 0x5c21d41198b3e) (w 0x2a453841218f9e 0x27401780988153 0x26600b86b6805f 0x11a093c27b0f2d)) (q (w 0x17da074c0ef01d2 0x2f041af40ef9782 0x1082096c64d0b3a 0x40c216841b066e) (w 0x1c82099c3f3028a 0x233419b842d16de 0x3e404641379226 0x152c0d8413994f6))) (q (q (w 0xe640588461170e 0xffc2008aeb066a 0xfcc0018107028a 0x11a083c5b10712) (w 0x33e4508bd9019e 0xcc209dc3f3152d 0x102411840318062 0x16520a0c8a50ff6)) (q (w 0x9620a2c5350a7a 0x132a0a3c20f05b6 0x13dc10b4149944a 0x7ec076414f8886) (w 0x205c48f878a81db 0x54e21e847282a3 0xba20bcc3d305d1 0x5fe4aa895716da))))) (q (q (q (q (w 0x606548844905d1 0x11c4223843d05d1 0xe5c0494183929e 0x81c43d820b0136) (w 0x5043f0418b8a0e 0x65e03081a08327 0x1e6c2cd8b650316 0x178417441998f42)) (q (w 0x1dc0438052834f 0xba2017c02f0136 0x34023407789f6 0x522003c011000e) (w 0x46416982e9089a 0xba2006c59f04c6 0x64c3544011889a 0x29bc07b82e8810f))) (q (q (w 0x2cda07bc2630b3e 0xcdc20541198772 0x28420a4c0d7083a 0x195c2f1825f12ee) (w 0x1a7a0d4c1a30ac2 0x95205bc0b702c2 0x6a2066c0cd12f2 0xba20a4c4b10292)) (q (w 0x29bc00841a988a2 0x462cf89eb04c6 0x1aaa0d5c309079d 0x3436841b180ca) (w 0x6c43cc400d9016 0x1f402f81a68363 0x69e2ab80b480fb 0x28ac00e802d162d)))) (q (q (q (w 0x40c09741b38102 0x6de1c2805a825f 0x69c2af85c90aae 0x1ba40d581988373) (w 0x58405b86770172 0x194c32481731266 0x1e4c34f83c70ac2 0x155c0dc87a10f2e)) (q (w 0x15fc2af85c90ace 0x66625481a70102 0x69c0cc85570349 0xc040478626834b) (w 0x165c2c9808b075e 0x10620d5c081054a 0xf1202bc05700c2 0x6960ba81a7034a))) (q (q (w 0x2ab20dcc4131439 0x16c00581ab0ace 0x1aa454086f308ae 0x195c2f181a50efe) (w 0x66425481a70ac2 0x62c0cb8154834b 0xf1c3cd8599040e 0x5563cb87930f42)) (q (w 0xc0404782830371 0x19dc374815505b2 0x5cc4998161016e 0x195c32985e30c92) (w 0x1e5c3ba869f0ac2 0x15fc2548199034a 0x14a040c1a70102 0x17242fe81559456))))))) (q (q (q (q (q (q (w 0x157c04082dd0366 0x2042ab80088103 0x62e2ab80368103 0x53c58b83b50e66) (w 0x19a0cbc3f30102 0x65c2ab81998aa6 0xd943d241978afe 0x1ccc2ab82770aa6)) (q (w 0x2040a78b17076a 0x29a040c19707e6 0x206040814f8aae 0x22742b68a610481) (w 0x105c2ab834302aa 0x1c1f9808105ba 0xfcc55980328103 0x556013869e8067))) (q (q (w 0x3fc582811900b5 0x1a7c0bb866702aa 0x2041f980330d52 0x155c01b80070aae) (w 0xde2ab857f0332 0xdc08cc111004d 0xfc404881dc82ab 0x24600380c1015a)) (q (w 0x5d43e880eb0d01 0x2b62b086530c92 0x1a243fc89ff0fb1 0x11e41f580fb015a) (w 0x2841b78333064e 0xaf416784f10122 0x157c0aa80ff160a 0x2041a383f30afe)))) (q (q (q (w 0x158432a86190aae 0x19da056c007006e 0x5cc10583eb013a 0xdbc19980250042) (w 0x24427880a10a62 0x3fc58282bd059e 0x1e5c1e381610dd2 0x157c05687930f42)) (q (w 0x2041a383f30afe 0x158432986490aae 0x2ab2010c007006e 0x84506803702ea) (w 0x1c404780928043 0xefc050823900c2 0x4bc0a5830101fa 0xd3420f85190afe))) (q (q (w 0x1ec0aa8025800e 0x2041a380210a32 0x5843cb406187e6 0x1ec01280610dd2) (w 0xd1c1f980210a32 0x860a780370102 0xfcc27b8353162d 0x286c0104025800e)) (q (w 0x2041a38557004a 0x8419e898e8043 0x5244094021800e 0xcdc19389210f0e) (w 0x193c2638b1705a2 0x841c086550c32 0x940db8b38804b 0x155c2bf83d90ace))))) (q (q (q (q (w 0x940078020804b 0xcc078400f8aae 0x3c2012c55f0042 0x9400740338222) (w 0xf640ba87a4801f 0x1c2ab800f067a 0x213c11b8038801f 0x9434386a4804b)) (q (w 0x84204800f0f26 0x1459c400f8aae 0x1b1c20486870afe 0x1a1c1ec40258042) (w 0x155c012800e806f 0x3c3438066801f 0x155c010857f0812 0x105c0168036801f))) (q (q (w 0x841f98409001e 0x2a1c2a980070aae 0x155c1b588a0801f 0x3c1f98b1709ee) (w 0x1c059400f800e 0x9606480468043 0x3c22b8443004d 0xb405b820c805b)) (q (w 0x110c2bf8313045e 0x154c2ab898f001e 0xb61eb82e8801f 0xde3c5803f0ce9) (w 0x12d422b807f0d25 0x1fc3524039800e 0x18603f869c807f 0x1c19e82e10ba1)))) (q (q (q (w 0x206046856480f7 0x1ae2046c3b7176d 0xe60ba81650072 0xb8c047c0a30d39) (w 0x9743558103026e 0xcd400086ad0afe 0x24611b817508ce 0x9240ea81d712d9)) (q (w 0xde41d680530856 0x28c04a834914c2 0x2f2c01c80911456 0x2acc0678bd90062) (w 0xfcc11b82f9146a 0x1c5db808d0002 0x12d422680768063 0xe6003826310be))) (q (q (w 0x7414f84ff05a9 0x217c25a845f0b3a 0x1de01c80070002 0x28ac1748a6100e9) (w 0x2c406a813b15d6 0x1fc03ac3f30766 0x41f988a11566 0xc60b68031176e)) (q (w 0x23636980c70d59 0x24635580c70da1 0x24e5db80010869 0x109a050c1f90ac9) (w 0x2b61f985670b3a 0x22842ae81750121 0x2c60ec80918262 0x1e02059c16f0db9)))))) (q (q (q (q (q (w 0x67405bc55d04fe 0x228455980751796 0x1dc059800107e6 0xc404880b10622) (w 0x1de0498bb70ab6 0x3e42ae800d1019 0x1c09888a1018e 0x19e408380ce801b)) (q (w 0x202c048c139000e 0x1dc006857f08ce 0xc44018855b176e 0x1d2006c2370aba) (w 0x41f988a11566 0x36006821c8063 0x1fc203ac0f50ac9 0x1944006855d0052))) (q (q (w 0xf7c174400d801a 0x16dc0bf402987aa 0x360068bb680ef 0xf7417484bd0321) (w 0x1b6036871907c6 0xc433c81850121 0x198a048c16d0afe 0x6844898337125e)) (q (w 0xd641e3833504ba 0x1e5c193842d0afe 0x1ba2058c7990942 0x28644558775031a) (w 0x1e6c28480b10f26 0x43cb869f0f42 0xfcc5598a3505f2 0xc3c0f540b1800e)))) (q (q (q (w 0x414174847908aa 0x9e42da8add06ea 0x28d401880cf0162 0x2442bf800d05f2) (w 0x3446340b1800e 0x157409986f48167 0x10d42848a0b031a 0x180400082790bda)) (q (w 0x2cc46c80311142 0x2c432880910162 0x24605880b3014a 0x1e9a01cc039178d) (w 0x2a9c5e340ad815a 0x2a9c36140b18062 0x2c405640b38f1a 0x8aa01cc00d0072))) (q (q (w 0x150c28a82b703de 0x13d41cd8bc712fe 0x15943148a83066a 0x2acc51a85bf01be) (w 0xc600383f30062 0x742b2832f01e9 0x28d40188bc70b52 0x294003800105f2)) (q (w 0x2440068039118e 0x84426e401d976e 0xc600e800d0f46 0x255c17483931469) (w 0xc42e0870d08ee 0x1c17c401d803a 0x3400e88b48063 0x343d18431003b))))) (q (q (q (q (w 0xe414888b48073 0x772006c00d003a 0x1c485401d800e 0x246003853e8073) (w 0xbda056c0070451 0x1c1a840b1800e 0x33e00381628193 0x25aa06ac007170d)) (q (w 0x1c59a40df800e 0x3ee003821e81d7 0x251207ec00712c1 0x1c18040ff800e) (w 0x4be003833c820f 0x14aa099c0070409 0x1c1104137800e 0x4ee00381ae8273))) (q (q (w 0x12d20a4c0070571 0x1c1bb414b800e 0x1e003872e829f 0x1dea0aac19d178d) (w 0x67421a416384fe 0x1e5a0b6cbc71796 0x156c08040ef81de 0x6160b286f68203)) (q (w 0xea0c6c211144d 0x4e44eb403b8116 0x9605d80248273 0x27205dc30308d1) (w 0x90c00e407980f2 0x48c28a87b714c2 0x159c3508b751276 0x4bc0a482e10b3e)))) (q (q (q (w 0x12cc19d840e803b 0x20b410887a28247 0x42c0708782825f 0x2da433e41498002) (w 0x1a24342868f0d02 0xa143bf41918cfe 0x6660ba87a6832f 0x686052891f0721)) (q (w 0x1a5a0d2c04d0f4d 0x69e5db800d0082 0x1ae20d5c42f178d 0x1e920d7c7a70522) (w 0x2520d9c6b70522 0x6de2ce856501f2 0x1e620dcc0950ac9 0x6ee2ae86ab0522))) (q (q (w 0x6f604a887906cd 0x2edc0b5816f0375 0x1dd20dfcbc116ee 0x3405287930476) (w 0x2edc0df84670c9a 0x72424880f88393 0x6fc233864d0222 0x28a0e4c55b176e)) (q (w 0x21940e5c56501ea 0x2edc2ad84670002 0x19320e4c1bf0392 0x1e820e7c4670422) (w 0x238c3d981af01b6 0x942388477085a 0xa340e787750d3e 0x119c326886514d2)))))))) (q (q (q (q (q (q (q (w 0x1a9a06dcbb70216 0x156c06d41098212 0x1aca06dc1bf0392 0x2eda0e7c7a10522) (w 0x72406d82790c82 0x7260b480db976e 0x119c32685b30395 0x72e2ad8bb70002)) (q (w 0x74e03f823b0d39 0x1c34471802907d9 0x1bdc0eaca9108ee 0x2edc2d9800102b2) (w 0x191421286fe83af 0x15d42788afd02b2 0x6043d982e90846 0x1c341e088e3085a))) (q (q (w 0x3e4012847708e2 0x962d9831114d2 0x19340e988ff03ae 0x342338bb70002) (w 0x72406d81bf0ab6 0x1fc47f802483a7 0x43ea84670c9a 0x74c352855b176e)) (q (w 0x72c0e480db037e 0x75437c4025837e 0x119c32685b302b2 0x36c012855b176e) (w 0x7a43264025837e 0x6fc5db80db88ce 0x965bb855b004a 0x22d20dfc0410fd9)))) (q (q (q (w 0x6420e4cbb7014a 0xe3c0b982d901f6 0x10bc13c87830292 0xb2c2da8aa71032) (w 0x43f988170216 0x2edc00681bf004a 0x1dfc5b480b281f7 0x1a43bd40b3923e)) (q (w 0x9e405987d10fbe 0x542059c131154e 0x9405987dd04f2 0x40e4800d037e) (w 0x6ba059c0fb176e 0x1a940d98b69154e 0xa4407d80b3010e 0x345db81bf004a))) (q (q (w 0xcec21b89fa8167 0x3ec08b869e81f7 0xf1c437814b085a 0x1343cd87a5034a) (w 0x23fc05987970f26 0x2edc0df80250002 0x19d2026c1c9001a 0xec45e0817300d2)) (q (w 0x19b417481e5178e 0x15941ba837108f2 0x2a9c13c857d13d2 0x9416585b5020a) (w 0x13404988e5176e 0x345db81bf0392 0x22d45db829111d2 0x29448f85f0809b))))) (q (q (q (q (w 0x204c05f87a1039e 0x2edc0df8001009a 0x1fc356404d801a 0x43f98175014b) (w 0x3ee5b488ba8167 0x3ec3e880a3032d 0x5d402640fb8166 0x18ec43b893a820b)) (q (w 0x1044379862b020e 0x1dfc21680e102be 0x12ac2ce814b0f6e 0x1f443ff80a30676) (w 0x13405980fb020a 0x23940068bb7037e 0x2f1c276826681f7 0x42e04a88790146))) (q (q (w 0x229c08bc3d105d1 0x5c419b868106f2 0x181c47e862d155e 0x4d454686f3085a) (w 0x42c3ff877f0872 0x6fc43c863900ba 0x2edc0518095001a 0x13405980fb11ca)) (q (w 0xd2a04acbb7004a 0xfc5db40fb8296 0x1fc005403f812a 0xba41ca839d0152) (w 0x3ac42f81df08b2 0x9a054c5670b3a 0x3ec1a580a900fe 0x180c572402796d2)))) (q (q (q (w 0x2a628482e3145a 0x61c19b87210d55 0x5dc46d86670336 0x199432f85e30c6e) (w 0x2a43498ae501ae 0x1ae4284843905c6 0x18e402e806100fe 0x9c01f81bd0146)) (q (w 0x2edc01281bf0166 0x1340068095010e 0x9e5db809506ce 0x412b81b702d9) (w 0x4145e0403f8622 0x438080c280bb 0x407e818480c3 0x4ec0bb8190812b))) (q (q (w 0x206404a806101ae 0x50c3e08bd90b3a 0x2edc00086ad011a 0x9400680870262) (w 0x2560b186a480c3 0x67404a80fd11d1 0x1b9a04acbb7004a 0x59404a869304fe)) (q (w 0x9c0308087033a 0x345db81bf009a 0x31c0c7409580ba 0x2ce35287df0153) (w 0xfe0aa80a9007d 0x2a635c827f0f19 0x31c0f9836d0015 0x16740a587c10f76)))))) (q (q (q (q (q (w 0x18e401f80a90ace 0x18401280950166 0x6fc026802700ba 0x14c2005c00d176e) (w 0x217c21684f10ed6 0x2da41e381cd0296 0x184256800b06b2 0x9c10a8bb7037e)) (q (w 0x134006805d010e 0x237a005cbcb11ca 0x3d2012c5b30372 0x16cc000869503c2) (w 0x2edc00581db004a 0x121440c400b8ab6 0x2edc040800a804b 0x1e2c382864c804f))) (q (q (w 0x2c01385b10ab6 0x12245db81a70392 0x2c5db80270a4a 0x99a01fcbb70146) (w 0x192c174404d923e 0x1765b68a910302 0x1b9c0ae84e50ce9 0x134049406180ba)) (q (w 0x3e2026c03f034e 0x2c292804d0c0a 0x9e4088803f176e 0x2f4401fc8b5176e) (w 0xfc0ba8bb70ca2 0x1ee452f8046807f 0x149c3f8404d87ce 0xcdc02640958fa6)))) (q (q (q (w 0x1ffc29387de809b 0x16c401f83668147 0x9c2ad800b176e 0x23e03f808e804f) (w 0x2a601f81bb176d 0x21fc1d3819b156d 0x66c4ad40b38676 0x49417482610a2e)) (q (w 0x2ec0a6845b008a 0x22405980d701be 0x3540e883030446 0x16c4355816f0d22) (w 0x1a7425984670016 0x1ab40bb86671662 0x4242178bb70002 0x9c46c803f001a))) (q (q (w 0x2a0a044c03f0152 0x47c424840705ea 0x1c040b780d7011a 0x2c2d8827f0f06) (w 0xfc08480a906b2 0x2edc0008089001a 0x2365db800109ce 0x2cc401b816f0d85)) (q (w 0x3401f810902ee 0x2342ad8bb704fe 0xde04480a9004e 0x2265db80010309) (w 0x1b9a046c03f11d1 0x2345db827f02ca 0x9c01b80891662 0x3401f81090152))))) (q (q (q (q (w 0x40524037978e 0x1a4c09f81a88113 0xb84099842d15ea 0x1694006803f0212) (w 0x23c46c8bb70016 0x3408480890676 0xfc01b828d00fe 0x1694050407f976e)) (q (w 0x2265db800b006e 0xba2047c949008d 0x4ac1708389027e 0xd643c082a10dea) (w 0x9fc006803f0212 0x2edc03f8089011a 0xde2ae800b006e 0x3401f81ab0211))) (q (q (w 0x1a9433c86b680ff 0x2265db800b007e 0x2edc00585250201 0x68c483880c811b) (w 0x234049855d004e 0x222013c03700fe 0x2edc01b8027016e 0x28ec45d40278ab6)) (q (w 0xdc5db800b004e 0x2c196864c804f 0x3401f8087176e 0x1a92005c0270ab6) (w 0x8443ca400d8c52 0xbec56d40278fda 0x20c3f740378b5e 0x1f8400787fe807f)))) (q (q (q (w 0x20e1ee817880ff 0x1e2a044c0170ff9 0x7d43d240138026 0x203400787e2811b) (w 0x1fa4007882a8127 0x29604f87d88143 0x602054c3db022d 0xba059c471129e)) (q (w 0x2b44ea804700b2 0x155c00540598152 0x2a62d581828017 0x26445b6815305d1) (w 0x2de1f480ad8b56 0xad205dc00b0bb1 0x119c2bf85c706be 0xaec2bd40c38016))) (q (q (w 0x159c15a80c78016 0x2bf427880c30fde 0xf1c2b086530c92 0x1fa42e784c70abe) (w 0x1f6a061c1f5002e 0x1b4a06ac00b0bb2 0x1b5c35d85cb04b6 0x2a044508277002a)) (q (w 0x158432b85e302d2 0x31a00ac00b07e6 0x37e00580b9108e 0xe2a027c00b009d) (w 0x178401640eb8016 0x11c02a814f005b 0x32403e80e901d6 0x15600581df0196))))))) (q (q (q (q (q (q (w 0x1f620481650325 0xf2402882130245 0x1a2c02a816680a3 0x1943d1882f00a2) (w 0x2943f440658016 0x3e60058274814b 0x1a9207dc00b04ed 0x4060058b310bb2)) (q (w 0x408085d90d59 0x2c17241018016 0x42e48f87f2820b 0x12c0e1801b06c1) (w 0x198200dc6130bea 0xafc353404b8016 0x47e00581c6822f 0x652091c00b029d))) (q (q (w 0x2c2fb41258016 0x4c600582708257 0x2e2099c00b04a9 0x2c06040b98016) (w 0x4d600582508183 0xb12069c00b01a5 0x2c15d413b8016 0x50e00582c0827f)) (q (w 0xb320a4c00b11ad 0x2c177414b8016 0x53e00582f2829b 0xc2a058c00b0161) (w 0x2c18941538016 0x576005868682ab 0x8ba0b1c00b06e5 0x2c064416d8016)))) (q (q (q (w 0x5be005835e8193 0x19a0bcc00b1305 0x2c1bd40678016 0x33e00580ce8303) (w 0xac2062c00b0189 0x2c06e41858016 0x36600580d881bb 0x5f20c3c00b0655)) (q (w 0x2c1ec417d8016 0x64600583fc831f 0x32a0c9c00b0495 0x2c0da40cb8016) (w 0x2d600580b4832b 0x12053c00b014d 0x2c00440058016 0x65e00581b08013))) (q (q (w 0x1ba2005c00b0199 0x1f6a066c6fd0422 0xc320cdc7eb123e 0x35435241a5810a) (w 0x69e326882c81ab 0x20520d4c8a90d69 0x1fea0d5c79b0256 0x1aa40a081af80fe)) (q (w 0x40c0d2802e8363 0x4fc0148beb008e 0x11140a680571362 0x1e042aa87888053) (w 0x1e642aa87a2805f 0x40e0b6824680af 0x45a0a6c50f05d1 0x154c4f041038206))))) (q (q (q (q (w 0x15c0ba8102834b 0x40e09f815280af 0x11a02bc0571549 0x1ad2060c0c101a6) (w 0x15540cb40d3816a 0x6ce053805682a7 0x15c188815d02a5 0x6ca0daca870366)) (q (w 0x6d43fd86b502ba 0x13c02bc0570862 0x6d605d86a48367 0x6cc05d815d0359) (w 0x15c09580fb00ae 0x6e605d8056836f 0x1e5c0dc80fb00b5 0x6de02b812b036e))) (q (q (w 0x1a7c355803d0d59 0x40ddc0bb0373 0x15640c741bd8292 0x1f8403181b28387) (w 0x62a02bc057036e 0x2d41d14063802e 0x1c14046418b80ae 0x62c0f885530812)) (q (w 0x3e43c4408d80ae 0xfbc00487888317 0x154c046c057011a 0x236027808d13c2) (w 0x3420d9c0bb0d65 0xcbc0a641b789fa 0x50c203854d07ea 0x6da0a1c2a9102a)))) (q (q (q (w 0x153c06381330016 0x59c09f81030a92 0xa24413842f0286 0x1ad40c58057002e) (w 0x2340c780170f46 0x5c3d240c780ae 0x31c0ba81038f46 0x1aaa063c1a500ae)) (q (w 0x16c4006413f8176 0xd64006c0bb0d66 0x1ab459881488287 0x63c0a181b50176) (w 0x31c000808d00ae 0x5e43d2414382ea 0x50e06381430f42 0x2e4075804d138d))) (q (q (w 0x6b4333829d094e 0x135405d86ab0d5a 0x18dc0d980d70002 0x2224171865f071e) (w 0x15c217814902ee 0x15a026c0c7011a 0x23402681490202 0x1c14281404d818e)) (q (w 0x13406bc0570096 0x50c2e98143018e 0x26604c86b4809b 0x5c0ad85b902dd) (w 0x4e0098788818f 0x31c4d240eb8262 0x209a063c4310132 0x13406381018c22)))))) (q (q (q (q (q (w 0x13409581a500ae 0x5d408d818e809b 0x14942e380570206 0x202a063c57f009a) (w 0x202208dc8090c5e 0x69406341438aa6 0x40dd804c818f 0x1e6a0a6c08d018e)) (q (w 0x2340a6817500d2 0x31c000804d00ae 0x236025878080d3 0x52429280d91265) (w 0x31c02680690882 0x52406b8774829b 0x12c063814d00d2 0x31e0538069818e))) (q (q (w 0x47c2f2811d00b1 0x14940b586d90172 0x1a2c3d786fb0276 0x37a02cc173002e) (w 0x282436c80af0e56 0x1f6c5e685e902d6 0x269409d801700b2 0x264063804d0a4a)) (q (w 0x3ac02b80690862 0x4ac03480570812 0x1a409581a500d2 0x5bc0a0805a809b) (w 0x15c04487fb0b62 0x181202cc04d0ffa 0x1fe402c87970342 0x43f98409010e)))) (q (q (q (w 0x13402b80890ff6 0x1fc401e804e80b3 0x1fec02c80010fe6 0x19cc02680570112) (w 0x13402b80890ff6 0xf40be8796807b 0x13402b80890ff6 0xf602687f10ab2)) (q (w 0xf43f18077100d 0x247c04a404d9016 0x13c3c086ab00af 0x4400804b0176) (w 0x119c02684090236 0x1362a98807007a 0x16635580bb1012 0x1e640b480fb0da1))) (q (q (w 0x16402688090256 0x27c01e40598fc6 0x119c02b808080d3 0x4400803d0b7a) (w 0x1640268809027e 0x134404808d100e 0x13202bc555009b 0x27c07a40598ab2)) (q (w 0x10c405d87a28103 0xd6405240898352 0x119c03b81a6811b 0x1faa03bc057007a) (w 0x119c0d380770082 0x1342ac8057007a 0x15c02788268083 0x23407a40778082))))) (q (q (q (q (w 0x1dc0bd80010d2a 0x15c413803d009a 0x224c3ed40418082 0x243c485b70476) (w 0x1dc02c882c80ef 0x15c01e80410812 0x4cc0f380d0811b 0x2e05c813d0016)) (q (w 0x1340e1832d0079 0x29618880f0812b 0x23604a8111011a 0x2343d1818d0099) (w 0x1e8a026c03d00ae 0x15c0268131000a 0x23601e8527009b 0x23404ac5bd0651))) (q (q (w 0x1dd2026c03d009a 0x10c435a408d8256 0x15c41340af8f46 0x31e05d8057809a) (w 0x2ac2f1866505ad 0x99407082e304be 0xffc3c381a310ba 0x12c0278135069e)) (q (w 0x1042d98a6903fe 0xf402b80011026 0x10602680c70d66 0xf4020805903b5) (w 0x4ac3d0404180ae 0x10602b804d0082 0x13601e809f022d 0x5b402bc23b0f9d)))) (q (q (q (w 0x1340178247007a 0x32c07f402f831e 0x1662b9898e809b 0x91c07c81a5005d) (w 0x13a055c0bb005f 0xc44055869d0372 0x12c01780010082 0x262c00a402f805e)) (q (w 0x104292878100d2 0x1aa00ac02f0aaa 0x1a2c0af86fb0052 0xc44292857f02e2) (w 0xf423381a70222 0x3c400a802f0082 0x5601781110622 0x1400a89e10aa6))) (q (q (w 0x13c0408694802b 0x4020852503b6 0x67c0174029807a 0x54014855901f6) (w 0x1e040ce8800802b 0x6fc15740298082 0x1f8c2ac80150fc6 0x8443cc4015802a)) (q (w 0x1554097402f9016 0x13c00a803d005e 0x542aa802e80d3 0x254c066402f807a) (w 0x12431f85e30b9a 0x1a7c07a871d0346 0x7042b287750356 0x218c09580010176))))))))) (q (q (q (q (q (q (q (w 0x119c01781a7025e 0x10403480270a4a 0x4ba013c03d002a 0xf4013802f0096) (w 0xbe2a98027802a 0x1564404812b0f31 0x56013802f002a 0x2e005854f0209)) (q (w 0x1024013c5550235 0x154c2af8015005f 0x2024000802880d3 0x13c404402980d2) (w 0x34a014c02900d2 0x2ae0348081809e 0x8ec3ed818700d5 0x1024292804f0f12))) (q (q (w 0xf40208069002a 0xa2035c0ab0222 0x1ac055c1a70ab2 0x1ae034803d08ce) (w 0x1bea063c559034d 0x134066c6d902b2 0x1ad411d80d5030e 0x5420485250f12)) (q (w 0x136020803d00d2 0x31a068c1bd0081 0xa40348467009a 0x1ac18880d1007a) (w 0x25c08680428053 0xdc40e883bb1516 0x11e4236805306d2 0x27a4024832f0aca)))) (q (q (q (w 0x3040ff82650afa 0x453485b3026a 0x1024020852501e2 0xc44021c03d002a) (w 0x2ac014811100d6 0xa601e846700d2 0x1a401e804f025d 0x14e03489e0809b)) (q (w 0x1360278029009a 0x29a410880cb0085 0xf423381a7025e 0xa403480410a4a) (w 0x6540054043809a 0x1a44f080428017 0x10c01485d280d7 0x20041fd86f4812f))) (q (q (w 0x2cc2ac80150082 0x1042928b0d01ea 0x401e80970b82 0x56026804300d6) (w 0xa400a808d0f11 0x4bc002801580d2 0x12c029803d00d2 0x16040494015802a)) (q (w 0x1ae2014c0151012 0x20401ec6a7001e 0x20ba020c015016a 0x54084882700f6) (w 0x13605a80988087 0x14e3f780dd1141 0x102034c5550051 0x5401e4041809a))))) (q (q (q (q (w 0xba40c0842a807b 0x167c1318a6f0b22 0x33a008c0f70022 0x53c00382e908a2) (w 0x6ba003c2e10b3e 0x1fac020802102ea 0x13600a8069105e 0x1fea008c0b10021)) (q (w 0x1c37d816100ee 0x1ae00a8409105e 0x44a03bc1750081 0x1fec03dc88b026a) (w 0x20bc020806b00ee 0x54034882d009a 0x1f6c11d8b2280d7 0x20b4026840900d6))) (q (q (w 0x156402080690f12 0x26fa004c0090052 0x15540494029802a 0x1362c08041802a) (w 0x22035c01514c9 0x26fc4174009809e 0x29c3d14077802a 0x29c00489c28103)) (q (w 0x2340048080811b 0x2ec4c94009809e 0x13e00a880d0d72 0x4fc404800f0235) (w 0x5b408087e88103 0x240b780f10b3e 0x10240078042811b 0x5c0b381028087)))) (q (q (q (w 0x10c0d88067055e 0x19c0468015031e 0x540278081031e 0x10c006818e8087) (w 0x10e01e86b4801b 0x4e2033c1a50019 0x17ca040c1950172 0x3403381b51476)) (q (w 0x3e4021400d809e 0xe8c07c800c8087 0x34025800d0086 0x10e0078116801b) (w 0xda42a180ed077d 0xbac151814b0a0a 0x138c18a8513070e 0x12421885ab016e))) (q (q (w 0x64c0c882e9088e 0x160402140498012 0x2440244043809e 0x2ec41380f90196) (w 0x13c006804301aa 0x1acc51d8af0801b 0x13c00686a50d56 0x20bc3028198801b)) (q (w 0x10e00a800d0052 0x126014804b105d 0x20ac01480a3105d 0x572021c0150086) (w 0x2400680678b02 0x574004408d950e 0x24e0ba800c8123 0x1e8c04bc1551059)))))) (q (q (q (q (q (w 0x24c0218a3b13c2 0x24c0ba80be8127 0x1fe2049c08d001a 0x23404987fb1476) (w 0x12c41340938086 0x29e09887a28147 0x77c064802d0245 0x340ba8018805b)) (q (w 0x24c04687db0fa2 0x44451d80f08033 0x241888043001a 0x2362d38182801b) (w 0x10c006884d104e 0x2a405f400d8032 0x3600c8043001a 0x10a049c185131d))) (q (q (w 0x12c30580190152 0x3c090400d801a 0x2a404a87da8153 0x3400c80430fb2) (w 0x940008992801b 0x20341ac804f02ba 0x2400a878d0ffe 0x6400a80488033)) (q (w 0x3c4e64019801a 0x100401a82c88087 0x5140874035811e 0xe6c04d86df15ae) (w 0x143406582b3010a 0xe6c04e408587c2 0x58c0948405026e 0x3a4042804707ee)))) (q (q (q (w 0x24d417483e10196 0xf8403c40478a1a 0x2a7c1744079845a 0x11c0838079066a) (w 0xf5c01d40478196 0x32c01a804706fe 0x1cc01540358a1a 0xbb424d402b8666)) (q (w 0x41c09b80bd00e2 0x24d41538a85159a 0xd5417484510ada 0xee00480030a1a) (w 0x116404582a700dd 0x17c015803b07ae 0xae28680cb006a 0x2f401c81450935))) (q (q (w 0xec1f08635013a 0x41c001850d06aa 0x8c09284810012 0xe0158035003e) (w 0x7e00c85810085 0x422011c59f02dd 0x2ec37d807d1142 0x8c0c788d10172)) (q (w 0x8c05d80cc8047 0x42400881c28047 0x298435681a301ca 0x1a7434986b50002) (w 0xc4401186ab0d52 0x5dc0d840118012 0x5402a80bb0d16 0xae07d81088047))))) (q (q (q (q (w 0x175c02281470389 0xb42f185fb0036 0x18fc45680e701c6 0x1bac19d85770cce) (w 0x1ab40d1802b00a2 0x1a7435a84bf0002 0x8c35586af0d52 0x1a2a00dc00901e6)) (q (w 0x1940bb88150006 0x213c0d887890212 0x5400483590176 0x8e22b80308007) (w 0x63c00d800311a1 0x3400f8011000e 0x12c35a40038032 0xe0018af301f2))) (q (q (w 0x464003c007131d 0x6e07880088023 0x1f82015c1190005 0x401187f3123e) (w 0xac0ba877f0ff6 0xc00c800d0022 0x57c37940118012 0x1c004800300ce)) (q (w 0x744f140038032 0x6400880030096 0x1e0a980888007 0x20400d40118006) (w 0x5ac36d401b8abe 0x584261801b0aa6 0x42a00dc0170222 0x2400d877f024e)))) (q (q (q (w 0x6e00a800f007e 0x293a00ec1610df5 0x41de8009123e 0x4ac0bc4023803a) (w 0x74000802302a2 0x2040ad401d8012 0x247c3cd40238f46 0x4ac015c0090eea)) (q (w 0x24400e80230002 0x3bc3fd401d8036 0x34008801b003a 0x40a008c0030032) (w 0xfc2af81310aa6 0x1e8a00dc015001e 0x4400d81310096 0x572001c0190006))) (q (q (w 0x209a008c009123e 0x1acc05080198176 0x64001847d002a 0x123200cc0030d66) (w 0x57400888130002 0xc3fc800d0032 0x7c05140198012 0xe00180190f0e)) (q (w 0x66020806d0211 0x20c056401b80c6 0x174349401d8326 0x1bac31f85e3130a) (w 0x1ad400086ad0346 0x6c00e86ab0d3a 0x3402785ab0032 0x1ae200cc0090006))))))) (q (q (q (q (q (w 0x234200dc01501f2 0x6c0c2818f01f2 0x2ba00cc0030032 0x64003401b8aaa) (w 0x940bf87ee800f 0xa441780010b7a 0x5400483590f1a 0x1c001800d0092)) (q (w 0x1743784019802a 0x7603685ab02be 0x2448f83cb0229 0x119c11d81a700ba) (w 0x1843c4401f8b56 0x134036801d003e 0x64003800d0b56 0x205200ec0050006))) (q (q (w 0xac09587890336 0x1b6200fc00906b2 0xdc00586fb02ae 0x7c000850d0f46) (w 0x24036803f0b02 0xc0068019002a 0x29a003c01d000e 0x1c00c804b0126)) (q (w 0x1d2003c003003a 0x2e00480010b4e 0x2c41385810141 0x3400383591056) (w 0x1ae2001c0150006 0x5d4003c0150176 0x543ff8029105e 0x3ec0b6805a801b)))) (q (q (q (w 0x1bec07e81668033 0x7605d808702ca 0x23440c780d900b5 0x35400c8525003a) (w 0x29200cc003009a 0x6200ec0090222 0x32c01e401f82ea 0x263c2d080170f82)) (q (w 0xa400c80030a4a 0x20bc53481c28047 0xc292880d01ba 0x6240c74025802a) (w 0x234405d89e08053 0x6401180250052 0x1fa00cc0030a4a 0x160400a800902ba))) (q (q (w 0x4b402d40238032 0x8c088801f0ff6 0x1a6a006c019001a 0x9a006c00d003e) (w 0x16840c14019813e 0x54233882f034e 0x7e29280db0032 0x1f6c010801700ad)) (q (w 0x1f7c00587dd0ef6 0x7e00a8525003e 0x69a00cc0190019 0x54233882f00f6) (w 0xc00685250032 0x1f6c01085ce8033 0x12c00c87df0fba 0x540068003003e))))) (q (q (q (q (w 0x1aa00fc1a50033 0x64006801f011a 0x30a006c019116e 0x1faa007c009001e) (w 0xc4400786b502da 0x59a007c525031e 0x3c00b8099018a 0xd6400181b100ee)) (q (w 0x3e00a818f001a 0x407a8879000d 0xc292818f001e 0x1e004800d06b2) (w 0x1ffc3c680111031 0x21e43fe400f802a 0x1fca008c00902ba 0x7b4004891f02ea))) (q (q (w 0x407a800f0022 0xc2928007003a 0x1e004800d06b2 0x2400a815d035d) (w 0x1e0028006801f 0x46003828b034a 0x1c00881750d35 0x4600a8052800f)) (q (w 0x42009c23b0025 0x63c00984090042 0x3400381430023 0x1c00680110ab2) (w 0x1400483110066 0x119c34a864c800b 0x440058a648023 0x54292800101ea)))) (q (q (q (w 0x341ac80030012 0x65a000c005000e 0x3a002c0010036 0x20ba003c005005e) (w 0x3c0818007012e 0x1600a80050002 0x1600289e100b2 0x1400089e1025d)) (q (w 0x1e05d800580d2 0x1e6436280d91495 0x5ac00080030a4a 0x43cb80070d3e) (w 0x14046800a800f 0x149400380010f4e 0x12000c0150006 0x10256))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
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
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h44 h58 h59 h64 h92 h106 h108 h110 h114 h123
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2742999 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4141 u114 114),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1167 85),(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z3572⟩,⟨(R Z296 u69 69),(R u92 Z1431 92),(R (R Z2615 u49 49) u59 59),Z3909⟩,⟨Z555,Z1595,(R Z2801 u114 114),Z3981⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1890 101),(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z4057 u114 114)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4157,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1217,(R u101 Z2313 101),Z3670⟩,⟨(R u65 Z437 65),(R u85 Z1482 85),Z2648,Z3926⟩,⟨Z645,(R u101 (R u65 Z1698 65) 101),Z2855,(R Z4001 u114 114)⟩,⟨Z944,(R u37 Z1959 37),Z3293,Z4075⟩⟩,⟨⟨(R u65 Z130 65),(R u121 Z1271 121),Z2413,Z3816⟩,⟨(R u106 Z495 106),Z1537,Z2664,Z3944⟩,⟨Z761,Z1796,Z2908,Z4020⟩,⟨(R Z1011 u28 28),Z2011,Z3309,Z4096⟩⟩,⟨⟨Z179,(R (R Z1367 u25 25) u59 59),Z2432,Z3884⟩,⟨Z522,Z1559,(R Z2697 u114 114),Z3962⟩,⟨(R u16 Z784 16),(R Z1842 u44 44),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z4038⟩,⟨(R u85 Z1104 85),Z2053,Z3337,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4145 u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1180,Z2170,Z3579⟩,⟨Z334,(R u92 Z1435 92),Z2623,Z3914⟩,⟨Z559,Z1599,Z2811,Z3985⟩,⟨Z896,(R u101 Z1898 101),(R (R Z3237 u59 59) u61 61),Z4062⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4163,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1222,(R u101 Z2322 101),Z3719⟩,⟨(R u65 Z447 65),(R u85 Z1493 85),Z2652,Z3931⟩,⟨Z656,Z1724,Z2869,Z4008⟩,⟨Z962,Z1983,Z3297,Z4079⟩⟩,⟨⟨Z155,Z1282,Z2417,Z3829⟩,⟨(R u106 Z500 106),Z1541,Z2678,Z3948⟩,⟨Z765,Z1800,(R u121 Z2940 121),Z4025⟩,⟨(R u92 Z1020 92),Z2029,Z3316,Z4100⟩⟩,⟨⟨Z185,(R u92 Z1373 92),(R (R Z2456 u44 44) u64 64),Z3896⟩,⟨Z539,Z1566,(R u101 (R u85 Z2736 85) 101),Z3966⟩,⟨(R u16 Z789 16),Z1847,(R u121 Z3137 121),Z4043⟩,⟨(R u85 Z1109 85),Z2057,Z3432,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4149,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1195,(R (R Z2195 u44 44) u59 59),Z3632⟩,⟨Z395,(R u92 Z1439 92),Z2636,Z3918⟩,⟨Z565,Z1606,Z2839,Z3991⟩,⟨Z906,(R u37 Z1910 37),Z3257,Z4066⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4167,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1228,Z2389,Z3756⟩,⟨Z462,Z1511,Z2656,Z3935⟩,⟨Z671,(R u106 Z1753 106),(R Z2885 u64 64),Z4012⟩,⟨Z979,(R u101 Z1988 101),Z3301,Z4085⟩⟩,⟨⟨Z160,(R u92 Z1326 92),Z2424,Z3861⟩,⟨(R u106 Z504 106),Z1545,Z2682,(R Z3953 u114 114)⟩,⟨(R Z773 u80 80),Z1810,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4030⟩,⟨(R u85 Z1060 85),Z2044,Z3321,Z4105⟩⟩,⟨⟨Z285,(R u92 Z1421 92),(R (R (R Z2484 u80 80) u108 108) u110 110),Z3900⟩,⟨Z544,Z1583,Z2753,Z3971⟩,⟨(R u16 Z794 16),Z1860,Z3155,Z4048⟩,⟨Z1129,Z2063,Z3500,(R Z4133 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4153,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1202,(R (R Z2219 u108 108) u123 123),Z3658⟩,⟨(R Z403 u80 80),(R u92 Z1446 92),(R Z2644 u123 123),Z3922⟩,⟨(R u92 Z594 92),Z1659,Z2849,Z3997⟩,⟨(R Z933 u114 114),(R u101 Z1937 101),(R Z3262 u123 123),(R Z4071 u114 114)⟩⟩,⟨⟨(R u65 Z126 65),Z1233,Z2401,Z3787⟩,⟨Z486,Z1530,Z2660,Z3939⟩,⟨(R (R Z720 u80 80) u110 110),Z1770,Z2897,Z4016⟩,⟨Z983,(R u101 Z1998 101),Z3305,Z4089⟩⟩,⟨⟨Z174,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2428,Z3868⟩,⟨Z516,Z1553,Z2692,Z3958⟩,⟨(R u16 Z780 16),Z1818,(R u58 (R u57 Z2951 57) 58),Z4034⟩,⟨(R u85 Z1068 85),Z2048,Z3327,Z4110⟩⟩,⟨⟨Z289,(R u92 Z1427 92),(R Z2537 u114 114),Z3904⟩,⟨Z548,Z1588,Z2778,Z3977⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1869 u108 108),(R (R Z3207 u110 110) u122 122),Z4052⟩,⟨(R u85 Z1157 85),(R u121 Z2102 121),Z3514,Z4137⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4142 u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1168 85),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3575⟩,⟨(R Z298 u69 69),(R u92 Z1432 92),(R (R Z2616 u49 49) u59 59),(R Z3910 u114 114)⟩,⟨Z556,Z1596,(R Z2802 u114 114),Z3982⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1891 101),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4058⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4159,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1218,(R u101 Z2316 101),Z3680⟩,⟨(R u65 Z440 65),(R u85 Z1484 85),Z2649,Z3927⟩,⟨Z647,(R u101 (R u65 Z1703 65) 101),Z2856,(R Z4002 u114 114)⟩,⟨Z945,(R u37 Z1960 37),Z3294,Z4076⟩⟩,⟨⟨Z139,(R u121 Z1274 121),Z2414,Z3823⟩,⟨Z496,Z1538,Z2665,Z3945⟩,⟨Z762,Z1797,Z2909,Z4021⟩,⟨(R Z1013 u28 28),Z2017,Z3312,Z4097⟩⟩,⟨⟨Z180,(R u92 Z1368 92),Z2433,Z3885⟩,⟨Z528,Z1560,(R Z2699 u114 114),Z3963⟩,⟨(R u16 Z785 16),(R Z1843 u44 44),(R u92 Z3096 92),Z4040⟩,⟨(R u85 Z1105 85),Z2054,Z3339,(R Z4125 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4146 u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1182,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3614⟩,⟨Z335,(R u92 Z1436 92),Z2626,Z3915⟩,⟨Z560,Z1600,Z2814,Z3986⟩,⟨Z897,(R u101 (R Z1904 u69 69) 101),Z3239,Z4063⟩⟩,⟨⟨⟨Z87,Z4164,Z87,Z87⟩,Z1223,(R Z2325 u110 110),Z3721⟩,⟨(R u65 Z450 65),Z1496,Z2653,(R Z3932 u114 114)⟩,⟨(R Z665 u69 69),Z1728,(R Z2880 u64 64),Z4009⟩,⟨Z969,(R u101 Z1985 101),Z3298,Z4080⟩⟩,⟨⟨Z157,Z1288,Z2418,Z3830⟩,⟨(R u106 Z501 106),Z1542,Z2679,Z3949⟩,⟨Z767,Z1801,(R u121 Z2941 121),(R Z4026 u114 114)⟩,⟨(R u92 Z1023 92),Z2030,Z3317,Z4101⟩⟩,⟨⟨Z192,(R u92 Z1375 92),Z2469,Z3897⟩,⟨Z541,Z1571,(R u101 (R u85 Z2742 85) 101),Z3967⟩,⟨(R u16 Z790 16),Z1848,(R u121 Z3138 121),Z4045⟩,⟨(R u85 Z1111 85),Z2058,Z3436,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4150,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1199,(R (R Z2196 u41 41) u59 59),Z3652⟩,⟨(R Z400 u80 80),(R u92 Z1440 92),Z2639,Z3919⟩,⟨(R u16 Z566 16),(R (R Z1628 u28 28) u64 64),Z2840,Z3992⟩,⟨Z920,(R u101 Z1932 101),(R Z3258 u123 123),Z4067⟩⟩,⟨⟨(R u65 Z117 65),Z1229,Z2392,Z3758⟩,⟨Z471,Z1513,Z2657,Z3936⟩,⟨Z705,(R u106 Z1756 106),Z2886,Z4013⟩,⟨Z980,(R u101 Z1995 101),Z3302,Z4086⟩⟩,⟨⟨Z161,(R u92 Z1328 92),Z2425,Z3862⟩,⟨(R u106 Z505 106),Z1546,Z2683,Z3954⟩,⟨(R Z774 u80 80),Z1811,(R u58 (R u57 Z2947 57) 58),Z4031⟩,⟨(R u85 Z1061 85),Z2045,Z3322,(R Z4106 u114 114)⟩⟩,⟨⟨Z286,(R u92 Z1422 92),(R (R Z2485 u80 80) u110 110),Z3901⟩,⟨Z545,Z1585,Z2764,Z3972⟩,⟨(R u16 Z795 16),(R Z1865 u108 108),Z3158,Z4049⟩,⟨(R u21 Z1130 21),(R u121 (R u106 Z2093 106) 121),Z3505,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4154,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1214,(R (R Z2220 u108 108) u123 123),Z3660⟩,⟨(R Z404 u80 80),(R u85 Z1475 85),(R Z2645 u123 123),Z3923⟩,⟨(R u92 Z599 92),(R u37 (R u1 Z1666 1) 37),Z2850,Z3998⟩,⟨Z936,(R u101 Z1938 101),(R Z3263 u123 123),Z4072⟩⟩,⟨⟨(R u65 Z127 65),Z1234,Z2409,Z3789⟩,⟨(R u106 Z489 106),Z1532,Z2661,Z3940⟩,⟨(R (R Z721 u80 80) u110 110),Z1773,Z2902,Z4017⟩,⟨Z984,(R u101 Z1999 101),Z3306,Z4090⟩⟩,⟨⟨Z176,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2429,Z3880⟩,⟨Z518,Z1554,Z2693,Z3959⟩,⟨(R u16 Z781 16),(R Z1839 u44 44),(R u58 (R u57 Z2953 57) 58),Z4035⟩,⟨(R u85 Z1069 85),Z2050,Z3328,Z4111⟩⟩,⟨⟨Z290,(R u92 Z1428 92),Z2560,Z3905⟩,⟨Z550,Z1589,Z2793,Z3978⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1870 u108 108),(R (R Z3209 u110 110) u122 122),Z4053⟩,⟨(R u85 Z1158 85),(R u121 Z2106 121),Z3515,Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4143 u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1170 85),(R (R (R u106 Z2168 106) u110 110) u122 122),Z3577⟩,⟨Z331,(R u92 Z1433 92),(R (R Z2618 u49 49) u59 59),Z3911⟩,⟨Z557,Z1597,(R Z2804 u114 114),Z3983⟩,⟨Z883,(R u101 Z1895 101),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4060⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4161,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1220,(R u101 Z2317 101),Z3690⟩,⟨(R u65 Z441 65),(R u85 Z1487 85),Z2650,Z3928⟩,⟨Z648,(R u101 (R u65 Z1704 65) 101),Z2859,Z4003⟩,⟨Z946,(R u37 Z1961 37),Z3295,Z4077⟩⟩,⟨⟨Z141,(R u121 Z1277 121),Z2415,Z3826⟩,⟨Z497,Z1539,Z2666,Z3946⟩,⟨Z763,Z1798,Z2910,Z4022⟩,⟨(R Z1014 u28 28),Z2023,Z3314,Z4098⟩⟩,⟨⟨Z182,(R u92 Z1369 92),Z2434,Z3886⟩,⟨Z531,Z1562,(R u37 (R u21 Z2710 21) 37),Z3964⟩,⟨(R u16 Z787 16),(R Z1844 u44 44),(R (R (R Z3099 u108 108) u122 122) u123 123),Z4041⟩,⟨(R u85 Z1106 85),Z2055,Z3341,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4147 u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1189,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3619⟩,⟨Z346,(R u92 Z1437 92),Z2627,Z3916⟩,⟨Z561,Z1601,Z2837,Z3987⟩,⟨Z898,(R u37 Z1906 37),Z3245,Z4064⟩⟩,⟨⟨⟨Z88,Z4165,Z88,Z88⟩,Z1224,Z2382,Z3722⟩,⟨Z455,Z1500,Z2654,Z3933⟩,⟨(R Z669 u69 69),(R Z1737 u42 42),(R Z2881 u64 64),Z4010⟩,⟨Z971,(R u101 Z1986 101),Z3299,Z4083⟩⟩,⟨⟨Z158,(R u92 Z1317 92),Z2420,Z3854⟩,⟨Z502,Z1543,Z2680,Z3951⟩,⟨(R Z771 u80 80),Z1808,(R u121 Z2942 121),Z4027⟩,⟨Z1038,Z2033,Z3318,Z4102⟩⟩,⟨⟨Z193,Z1384,(R (R Z2482 u108 108) u110 110),Z3898⟩,⟨Z542,Z1572,(R u101 (R u85 Z2745 85) 101),Z3968⟩,⟨(R u16 Z791 16),Z1856,(R u121 Z3143 121),Z4046⟩,⟨(R u85 Z1112 85),Z2060,Z3439,Z4131⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4151,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1200,Z2209,Z3654⟩,⟨(R Z401 u80 80),(R u92 Z1441 92),(R Z2641 u123 123),Z3920⟩,⟨(R u16 Z576 16),(R u92 Z1637 92),Z2841,Z3993⟩,⟨Z926,(R u101 Z1934 101),(R Z3259 u123 123),Z4069⟩⟩,⟨⟨(R u65 Z118 65),Z1230,Z2394,Z3763⟩,⟨Z473,Z1527,Z2658,Z3937⟩,⟨(R Z718 u80 80),(R Z1761 u114 114),Z2892,Z4014⟩,⟨Z981,(R u101 Z1996 101),Z3303,(R Z4087 u114 114)⟩⟩,⟨⟨Z172,(R Z1339 u122 122),Z2426,Z3863⟩,⟨Z506,Z1547,Z2690,Z3955⟩,⟨(R Z775 u80 80),Z1813,(R u58 (R u57 Z2948 57) 58),Z4032⟩,⟨(R u85 Z1062 85),Z2046,Z3323,Z4107⟩⟩,⟨⟨Z287,(R u92 Z1423 92),(R (R Z2486 u80 80) u108 108),Z3902⟩,⟨Z546,Z1586,Z2765,(R Z3973 u114 114)⟩,⟨(R u16 Z796 16),(R Z1866 u108 108),(R (R Z3205 u110 110) u122 122),Z4050⟩,⟨(R u21 Z1142 21),(R u121 (R u106 Z2096 106) 121),Z3508,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4155,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1215,(R (R Z2221 u108 108) u123 123),Z3663⟩,⟨(R Z405 u80 80),(R u85 Z1478 85),(R Z2646 u123 123),Z3924⟩,⟨(R u92 Z605 92),(R u37 (R u1 Z1672 1) 37),Z2851,Z3999⟩,⟨Z941,(R u101 Z1941 101),Z3291,Z4073⟩⟩,⟨⟨(R u65 Z128 65),(R u121 Z1265 121),Z2411,Z3791⟩,⟨Z491,Z1533,Z2662,Z3942⟩,⟨(R (R Z723 u80 80) u110 110),Z1774,Z2903,Z4018⟩,⟨Z985,(R u101 Z2000 101),Z3307,Z4092⟩⟩,⟨⟨Z177,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2430,Z3881⟩,⟨Z519,Z1557,(R Z2695 u114 114),Z3960⟩,⟨(R u16 Z782 16),(R Z1840 u44 44),(R u58 (R u57 Z2955 57) 58),Z4036⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2051,Z3333,Z4112⟩⟩,⟨⟨Z291,(R u92 Z1429 92),Z2594,Z3906⟩,⟨Z551,Z1591,Z2794,Z3979⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 (R Z1888 u5 5) 37),(R (R Z3210 u110 110) u122 122),Z4055⟩,⟨(R u85 Z1159 85),(R u106 Z2152 106),Z3521,Z4139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4144 u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1171 85),(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),Z3578⟩,⟨Z333,(R u92 Z1434 92),(R Z2619 u59 59),Z3913⟩,⟨Z558,Z1598,Z2806,Z3984⟩,⟨Z894,(R u101 Z1896 101),(R (R Z3236 u59 59) u64 64),Z4061⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4162,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1221,(R u101 Z2320 101),Z3716⟩,⟨(R u65 Z443 65),(R u85 Z1490 85),Z2651,Z3930⟩,⟨Z650,Z1712,Z2866,Z4004⟩,⟨Z959,(R u37 Z1971 37),Z3296,Z4078⟩⟩,⟨⟨Z149,(R u121 Z1280 121),Z2416,Z3828⟩,⟨(R u106 Z498 106),Z1540,Z2667,Z3947⟩,⟨Z764,Z1799,(R u121 Z2939 121),Z4024⟩,⟨(R Z1015 u28 28),Z2028,Z3315,Z4099⟩⟩,⟨⟨Z184,(R u92 Z1372 92),Z2435,Z3895⟩,⟨Z532,Z1563,(R u37 (R u21 Z2716 21) 37),Z3965⟩,⟨(R u16 Z788 16),Z1845,(R u121 Z3132 121),(R Z4042 u114 114)⟩,⟨(R u85 Z1108 85),Z2056,Z3417,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4148,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1193,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3620⟩,⟨(R u16 Z371 16),(R u92 Z1438 92),Z2630,Z3917⟩,⟨Z563,Z1605,Z2838,Z3988⟩,⟨Z899,(R u37 Z1908 37),Z3247,Z4065⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4166,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1227,Z2388,Z3724⟩,⟨Z459,Z1501,Z2655,Z3934⟩,⟨(R Z670 u69 69),(R u106 Z1749 106),(R Z2884 u64 64),Z4011⟩,⟨Z972,(R u101 Z1987 101),Z3300,Z4084⟩⟩,⟨⟨Z159,(R u92 Z1325 92),Z2421,Z3858⟩,⟨(R u106 Z503 106),Z1544,Z2681,Z3952⟩,⟨(R Z772 u80 80),Z1809,(R u121 Z2944 121),Z4029⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2042,Z3319,Z4104⟩⟩,⟨⟨Z284,(R Z1393 u123 123),(R (R (R Z2483 u80 80) u108 108) u110 110),Z3899⟩,⟨Z543,Z1582,(R u101 (R u85 Z2746 85) 101),Z3969⟩,⟨(R u16 Z793 16),Z1857,(R u121 Z3144 121),Z4047⟩,⟨Z1128,Z2062,Z3488,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4152,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1201,(R (R Z2217 u108 108) u123 123),Z3656⟩,⟨Z402,(R u92 Z1445 92),(R Z2642 u123 123),Z3921⟩,⟨(R (R Z589 u28 28) u44 44),(R Z1656 u80 80),Z2842,Z3994⟩,⟨(R Z932 u114 114),(R u101 Z1935 101),(R Z3260 u123 123),Z4070⟩⟩,⟨⟨(R u65 Z125 65),Z1231,Z2399,Z3784⟩,⟨(R Z484 u42 42),Z1529,Z2659,Z3938⟩,⟨(R (R Z719 u80 80) u110 110),Z1765,Z2894,Z4015⟩,⟨Z982,(R u101 Z1997 101),Z3304,(R Z4088 u114 114)⟩⟩,⟨⟨Z173,Z1341,Z2427,Z3864⟩,⟨Z512,Z1550,Z2691,Z3957⟩,⟨(R u16 Z778 16),Z1814,(R u58 (R u57 Z2950 57) 58),Z4033⟩,⟨(R u85 Z1066 85),Z2047,Z3325,Z4109⟩⟩,⟨⟨Z288,(R u92 Z1424 92),(R (R (R Z2487 u80 80) u108 108) u110 110),Z3903⟩,⟨Z547,Z1587,Z2766,Z3974⟩,⟨(R u16 Z797 16),(R Z1868 u108 108),(R Z3206 u122 122),Z4051⟩,⟨(R u85 Z1156 85),(R u121 (R u106 Z2100 106) 121),Z3512,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4156,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1216,(R Z2222 u123 123),Z3668⟩,⟨(R u65 Z434 65),(R u85 Z1481 85),Z2647,Z3925⟩,⟨(R (R Z613 u80 80) u108 108),(R u101 (R u65 Z1692 65) 101),Z2852,Z4000⟩,⟨Z943,(R Z1957 u110 110),Z3292,Z4074⟩⟩,⟨⟨(R u65 Z129 65),(R u121 Z1268 121),Z2412,Z3792⟩,⟨(R u106 Z492 106),Z1536,Z2663,Z3943⟩,⟨Z724,Z1785,Z2906,Z4019⟩,⟨Z989,Z2009,Z3308,Z4095⟩⟩,⟨⟨Z178,(R (R Z1366 u28 28) u59 59),Z2431,Z3883⟩,⟨Z521,Z1558,(R Z2696 u114 114),Z3961⟩,⟨(R u16 Z783 16),Z1841,Z3052,Z4037⟩,⟨(R u21 Z1083 21),Z2052,Z3335,Z4113⟩⟩,⟨⟨Z293,(R u92 Z1430 92),Z2613,Z3908⟩,⟨Z554,Z1592,Z2799,Z3980⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1889 101),Z3211,Z4056⟩,⟨(R u85 Z1166 85),(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),Z3524,Z4140⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
