import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2743073 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441023) (lf 57349) (lf 57349)) (lf 1035927981531660455) (lf 14027399365) (lf 62129722662989)) (node (node (lf 110512261177481) (lf 117658348077086) (lf 110512261177481) (lf 110512261177481)) (lf 16040583343) (lf 132505178595473) (lf 137454121795762)) (node (node (lf 30238247673875) (lf 125356540198966) (lf 30238247673875) (lf 30238247673875)) (lf 106115288719541) (lf 68725987057693) (lf 9482761497348356702400)) (node (node (lf 7010483411371519295630) (lf 136354475212896) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 140200686117047) (lf 1062977070778040484) (lf 3408193))) (node (node (node (lf 2483101701) (lf 15771762704) (lf 2483101701) (lf 2483101701)) (lf 128104984289447) (lf 1794255) (lf 9298226494919463764140)) (node (node (lf 96217938927759) (lf 1638435) (lf 96217938927759) (lf 96217938927759)) (lf 132503030849705) (lf 1728709) (lf 17114816699)) (node (node (lf 118209782145171) (lf 15772155968) (lf 118209782145171) (lf 118209782145171)) (lf 136902151184553) (lf 69825498701915) (lf 3211529)) (node (node (lf 123708011454621) (lf 16107044971) (lf 123708011454621) (lf 123708011454621)) (lf 175926223028272) (lf 127008828350631) (lf 3359063))) (node (node (node (lf 4764803079) (lf 123155503644696) (lf 4764803079) (lf 4764803079)) (lf 1925307) (lf 13758931085) (lf 8855513644349823500462)) (node (node (lf 7674638256168252850316) (lf 13423149096) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8855301943827497320592) (lf 999917328870719638) (lf 210015244501054)) (node (node (lf 10268893321) (lf 16107044931) (lf 10268893321) (lf 10268893321)) (lf 16980123835) (lf 140202833862863) (lf 3293467)) (node (lf 99517413531813) (lf 1614019) (lf 66527500738601) (lf 3359079))) (node (node (node (lf 22541666164743) (lf 13423050780) (lf 22541666164743) (lf 22541666164743)) (lf 15906218125) (lf 13893165199) (lf 141303419347153)) (node (node (lf 29138736029701) (lf 117659824472116) (lf 29138736029701) (lf 29138736029701)) (lf 1499191) (lf 1794139) (lf 141304358969569)) (node (node (lf 51129237020685) (lf 16913072252) (lf 51129237020685) (lf 51129237020685)) (lf 1564735) (lf 1585320401457348688) (lf 3162411)) (node (lf 56628540203047) (lf 12027664488512300269574) (lf 136904835899561) (lf 3408249)))) (node (node (node (node (lf 286727) (lf 85771570872336) (lf 286727) (lf 286727)) (lf 1384489) (lf 14027399305) (lf 62129722466349)) (node (node (lf 7379454317793297612932) (lf 10604077086) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 35737416622121) (lf 123709085556881) (lf 1024101)) (node (node (lf 47830836387863) (lf 131953610063926) (lf 47830836387863) (lf 47830836387863)) (lf 106115288719529) (lf 14832853149) (lf 3227907)) (node (node (lf 8191210140077751713934) (lf 15301697636) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 105015911309471) (lf 1892455) (lf 3522881))) (node (node (node (lf 9463472261) (lf 139647641436176) (lf 9463472261) (lf 9463472261)) (lf 8560081976655523119240) (lf 1053962173398220994) (lf 110620845065368920025317422)) (node (node (lf 113810124955783) (lf 15435874339) (lf 113810124955783) (lf 113810124955783)) (lf 106114751766697) (lf 120960373522580) (lf 208915598770268)) (node (node (lf 118209782145159) (lf 139650862661696) (lf 118209782145159) (lf 118209782145159)) (lf 9150449853405299277976) (lf 53332690001951) (lf 3326221)) (node (node (lf 8264866511433774596240) (lf 16912449643) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 141300197744817) (lf 1044962122311188646) (lf 3539287))) (node (node (node (lf 9597689991) (lf 15771828248) (lf 9597689991) (lf 9597689991)) (lf 3288702989) (lf 8707854109071898083468) (lf 62129856913457)) (node (node (lf 1812111379) (lf 126455112319016) (lf 1812111379) (lf 1812111379)) (lf 12550856883) (lf 1761433) (lf 141304358756543)) (node (node (lf 50029859676187) (lf 16912449603) (lf 50029859676187) (lf 50029859676187)) (lf 12953493677) (lf 122610245099679) (lf 3522845)) (node (lf 125906229469349) (lf 13758963909) (lf 128108608659657) (lf 3178861))) (node (node (node (lf 9739988966106397196292) (lf 10469859356) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 4228243495) (lf 8781650092566125265038) (lf 9445818464107210014928)) (node (node (lf 99516339626131) (lf 12080472116) (lf 99516339626131) (lf 99516339626131)) (lf 170427993604118) (lf 16846135515) (lf 141304224751841)) (node (node (lf 1279072873654419468) (lf 126458199326806) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 35738356211759) (lf 123709890896033) (lf 3178801)) (node (lf 88859811120685952352403462) (lf 127008023060679) (lf 132506789159081) (lf 3506553)))) (node (node (node (node (lf 1597573) (lf 100065222246416) (lf 1597573) (lf 1597573)) (lf 10920688686960707141640) (lf 745549) (lf 132507057823917)) (node (node (lf 95118293082253) (lf 138549069316126) (lf 95118293082253) (lf 95118293082253)) (lf 62126769446957) (lf 8265082710607389065360) (lf 25233924200)) (node (node (lf 47832446984211) (lf 12885450816) (lf 47832446984211) (lf 47832446984211)) (lf 136901614297257) (lf 123709890863261) (lf 3326211)) (node (node (lf 88521357598865) (lf 138553766936676) (lf 88521357598865) (lf 88521357598865)) (lf 140200551833775) (lf 61029808136231) (lf 3342663))) (node (node (node (lf 11074117765) (lf 92369177608216) (lf 11074117765) (lf 11074117765)) (lf 876589) (lf 7315628109) (lf 132507192058031)) (node (node (lf 1187857) (lf 16643981347) (lf 1187857) (lf 1187857)) (lf 132504104607917) (lf 188022797295638) (lf 141304224653533)) (node (node (lf 7896026205551489900678) (lf 14362894422) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1532083) (lf 69825364451415) (lf 3391763)) (node (node (lf 303139) (lf 136355548954736) (lf 303139) (lf 303139)) (lf 17248559289) (lf 62129454243941) (lf 3318163))) (node (node (node (lf 10134610055) (lf 139648178307096) (lf 10134610055) (lf 10134610055)) (lf 1450157) (lf 6375989319) (lf 13577312605488510992464)) (node (node (lf 10403111059) (lf 136350717116456) (lf 10403111059) (lf 10403111059)) (lf 169328347742228) (lf 1843401) (lf 1153061709118423230)) (node (node (lf 102815008792731) (lf 14362935382) (lf 102815008792731) (lf 102815008792731)) (lf 16980123821) (lf 140202699579551) (lf 3227941)) (node (lf 810742502202318980) (lf 125907571875973) (lf 132506789404841) (lf 3342703))) (node (node (node (lf 92919001325703) (lf 139648446742556) (lf 92919001325703) (lf 92919001325703)) (lf 7449600047) (lf 53331750395921) (lf 9445818464106941382832)) (node (node (lf 10268876933) (lf 138550545711156) (lf 10268876933) (lf 10268876933)) (lf 105015777091735) (lf 14967070875) (lf 141304224555201)) (node (node (lf 10805813397) (lf 136353804124246) (lf 10805813397) (lf 10805813397)) (lf 69823350956079) (lf 15504023779) (lf 3522869)) (node (lf 100616656707719) (lf 127008023044231) (lf 1925227) (lf 3375485)))) (node (node (node (node (lf 106662426886276) (lf 117657408552976) (lf 106662426886276) (lf 106662426886276)) (lf 10920940892388331913224) (lf 1679555) (lf 139104127590573)) (node (node (lf 918828892453707908) (lf 12214255651) (lf 918828892453707908) (lf 918828892453707908)) (lf 62126769446929) (lf 1728659) (lf 17114833147)) (node (node (lf 100615985504407) (lf 123158187999296) (lf 100615985504407) (lf 100615985504407)) (lf 136902151184565) (lf 139103053652125) (lf 3514795)) (node (node (lf 123708011454623) (lf 131956831289446) (lf 123708011454623) (lf 123708011454623)) (lf 9371810785588751483038) (lf 13208364209916567142438) (lf 3260747))) (node (node (node (lf 7231862348606289805445) (lf 10201096216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1532077) (lf 14832771277) (lf 140203773452495)) (node (node (lf 10035389090457605734408) (lf 100066832859176) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 132503030800529) (lf 14967038151) (lf 1153060609606910172)) (node (node (lf 1261021641035644936) (lf 15302418532) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12550824091) (lf 105785658223678075989245982) (lf 3424537)) (node (node (lf 55528357437477) (lf 139654620758136) (lf 55528357437477) (lf 55528357437477)) (lf 141300197695649) (lf 62129454243881) (lf 3473761))) (node (node (node (lf 13355901063) (lf 98966515908636) (lf 13355901063) (lf 13355901063)) (lf 11611185293) (lf 14966989007) (lf 13577312604388730732592)) (node (node (lf 15944596496403) (lf 105565196386356) (lf 15944596496403) (lf 15944596496403)) (lf 12416622741) (lf 1646745) (lf 141304359002353)) (node (node (lf 981886983952629915) (lf 1638507) (lf 981886983952629915) (lf 981886983952629915)) (lf 16980025501) (lf 9371954918371161194654) (lf 3408169)) (node (lf 56628003282983) (lf 8412634141899923931268) (lf 136905372803301) (lf 3482023))) (node (node (node (lf 110510650499205) (lf 100066161770526) (lf 110510650499205) (lf 110510650499205)) (lf 12819226791) (lf 132505178595529) (lf 2056371)) (node (node (lf 12147925125) (lf 13087719478) (lf 12147925125) (lf 12147925125)) (lf 855785096552530070) (lf 68725987057755) (lf 9482770506747171700928)) (node (node (lf 10551960982613777399830) (lf 126458870415456) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 106115691405471) (lf 130307497681093) (lf 3506487)) (node (lf 127005875364007) (lf 114912455614661) (lf 1958123) (lf 3539325))))) (node (node (node (node (node (lf 155653) (lf 3506559) (lf 155653) (lf 155653)) (lf 1035923583082487942) (lf 15638012101) (lf 62129722662957)) (node (node (lf 110512261243017) (lf 123155906297886) (lf 110512261243017) (lf 110512261243017)) (lf 16040452239) (lf 132505178579145) (lf 1024121)) (node (node (lf 47830433718291) (lf 126456051843126) (lf 47830433718291) (lf 47830433718291)) (lf 101717107974313) (lf 12839492372788972978204) (lf 3162371)) (node (node (lf 8191210140627843104918) (lf 138553498501216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115691307167) (lf 1044961022799544484) (lf 3440961))) (node (node (node (lf 1409392645) (lf 131951059927056) (lf 1409392645) (lf 1409392645)) (lf 128105521225897) (lf 1925327) (lf 1957999)) (node (node (lf 113810124972175) (lf 14362001443) (lf 113810124972175) (lf 113810124972175)) (lf 106114751783057) (lf 1728661) (lf 16846119099)) (node (node (lf 100615985488007) (lf 131954281152576) (lf 100615985488007) (lf 100615985488007)) (lf 7084382990303170461848) (lf 53332690034719) (lf 3326217)) (node (node (lf 106113677861009) (lf 16108052592) (lf 106113677861009) (lf 106113677861009)) (lf 21475369008) (lf 131407143297191) (lf 3424599))) (node (node (node (lf 2617368583) (lf 125354526933016) (lf 2617368583) (lf 2617368583)) (lf 128655344124076) (lf 15906611405) (lf 9372026984762365821102)) (node (node (lf 7674638256168252850312) (lf 117659019165736) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12282405043) (lf 1843415) (lf 1720444884026638398)) (node (node (lf 6789122479188201341064) (lf 16107724912) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12550840477) (lf 123710025097375) (lf 3326235)) (node (lf 95119098552453) (lf 1630403) (lf 66528037642281) (lf 3424615))) (node (node (node (lf 13745036271621) (lf 123155772080156) (lf 13745036271621) (lf 13745036271621)) (lf 1433647) (lf 16040845519) (lf 141303419347121)) (node (node (lf 10182836931262867980292) (lf 123157382692916) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1396149973036613654) (lf 6376104027) (lf 141304358969537)) (node (node (lf 1279038238836817932) (lf 17047289982) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 35738356244535) (lf 193520556818524) (lf 3244331)) (node (lf 56628540137479) (lf 12027736546106338197510) (lf 128108474212521) (lf 3424633)))) (node (node (node (node (lf 9518817198302440767492) (lf 9663963152) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26940786663433) (lf 15638012041) (lf 110016824868412175078228012)) (node (node (lf 9887797121270329483268) (lf 15771877406) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 62126769446959) (lf 132506252353737) (lf 1024053)) (node (node (lf 30238247673863) (lf 136351656640566) (lf 30238247673863) (lf 30238247673863)) (lf 106115288719513) (lf 16980386013) (lf 3252619)) (node (node (lf 88521357631633) (lf 15772450916) (lf 88521357631633) (lf 88521357631633)) (lf 140200551866551) (lf 61029942616135) (lf 3547567))) (node (node (node (lf 10000343173) (lf 85772107743256) (lf 10000343173) (lf 10000343173)) (lf 8560118005452542083208) (lf 1679437) (lf 110621361578709332567638062)) (node (node (lf 113811198828687) (lf 876579) (lf 113811198828687) (lf 113811198828687)) (lf 97318390276241) (lf 1761367) (lf 141304224768237)) (node (node (lf 7895918115861830975622) (lf 1638467) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1531963) (lf 69825498701903) (lf 3293455)) (node (node (lf 8265006124671624773784) (lf 16913358972) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 141300197744801) (lf 1071984270166769830) (lf 3178845))) (node (node (node (lf 10134560903) (lf 131951596797976) (lf 10134560903) (lf 10134560903)) (lf 7315267629) (lf 1695823) (lf 62129856716849)) (node (node (lf 1234000593027235859) (lf 11275165736) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 12282388627) (lf 15101255881) (lf 140204578824415)) (node (node (lf 10404369013426501156891) (lf 16913031292) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 12953493661) (lf 140202699612319) (lf 3359007)) (node (lf 125905424130181) (lf 125907840344261) (lf 128108608659625) (lf 3309933))) (node (node (node (lf 9740061023700435124228) (lf 131951865233436) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 3154436111) (lf 1712209) (lf 9445818464107210014896)) (node (node (lf 10537312403) (lf 15772057652) (lf 10537312403) (lf 10537312403)) (lf 1396149973036613654) (lf 14832853147) (lf 141304224751809)) (node (node (lf 88521223397525) (lf 14362173526) (lf 88521223397525) (lf 88521223397525)) (lf 35738356211743) (lf 17248821457) (lf 3375413)) (node (lf 100617059377319) (lf 127007083520135) (lf 136904835670185) (lf 3539321)))) (node (node (node (node (lf 1204359) (lf 105562780467216) (lf 1204359) (lf 1204359)) (lf 10920940892388331929636) (lf 745551) (lf 139104396091597)) (node (node (lf 112710479126669) (lf 139648580960286) (lf 112710479126669) (lf 112710479126669)) (lf 35737416572945) (lf 8855378520966094717072) (lf 17249018041)) (node (node (lf 47832447049751) (lf 13087801408) (lf 47832447049751) (lf 47832447049751)) (lf 136901614297241) (lf 16980353229) (lf 3350935)) (node (node (lf 106113677910169) (lf 139653278580836) (lf 106113677910169) (lf 106113677910169)) (lf 140200551833759) (lf 1612349146718330950) (lf 3162443))) (node (node (node (lf 13221601413) (lf 98966247473176) (lf 13221601413) (lf 13221601413)) (lf 385059) (lf 6241755149) (lf 140203907735759)) (node (node (lf 44533509398537) (lf 16912449571) (lf 44533509398537) (lf 44533509398537)) (lf 132503030833297) (lf 188022327394326) (lf 17249050861)) (node (node (lf 1253401) (lf 15033172035) (lf 1253401) (lf 1253401)) (lf 1532059) (lf 52232909938719) (lf 3277077)) (node (node (lf 319523) (lf 138554572243056) (lf 319523) (lf 319523)) (lf 12953460897) (lf 66527500755045) (lf 3375457))) (node (node (node (lf 11208351879) (lf 86871887822876) (lf 11208351879) (lf 11208351879)) (lf 11879686285) (lf 7449731143) (lf 13577312605488510992432)) (node (node (lf 14161207443) (lf 138549740404776) (lf 14161207443) (lf 14161207443)) (lf 12148170917) (lf 2040033) (lf 1153061708313116862)) (node (node (lf 120407194837147) (lf 15034024032) (lf 120407194837147) (lf 120407194837147)) (lf 16980123805) (lf 140202699514015) (lf 3227943)) (node (lf 1026915284316102788) (lf 15369609413) (lf 136904835915977) (lf 3375473))) (node (node (node (lf 110512261111943) (lf 10603487262) (lf 110512261111943) (lf 110512261111943)) (lf 11879702695) (lf 62128917192721) (lf 9445818463007429755056)) (node (node (lf 12147957909) (lf 139650057355316) (lf 12147957909) (lf 12147957909)) (lf 101717107859607) (lf 16846119067) (lf 141303956250849)) (node (node (lf 14832378013) (lf 138552827412566) (lf 14832378013) (lf 14832378013)) (lf 69823350956063) (lf 1053968771944571074) (lf 3359031)) (node (lf 127005875314855) (lf 7896134315035445444742) (lf 893035) (lf 3391869)))) (node (node (node (node (lf 1089541) (lf 123154966773776) (lf 1089541) (lf 1089541)) (lf 101716168335525) (lf 1794253) (lf 130307497500845)) (node (node (lf 1171471) (lf 12885426211) (lf 1171471) (lf 1171471)) (lf 91882494582086001678942224) (lf 14698602707) (lf 16980599003)) (node (node (lf 100615582834823) (lf 125357211287616) (lf 100615582834823) (lf 100615582834823)) (lf 101716973658265) (lf 9298167940976811278492) (lf 3547567)) (node (node (lf 88521223381137) (lf 136354877866086) (lf 88521223381137) (lf 88521223381137)) (lf 1581121) (lf 1612349146650951718) (lf 3293515))) (node (node (node (lf 1105927) (lf 13087473688) (lf 1105927) (lf 1105927)) (lf 1925293) (lf 15906513101) (lf 140203773452463)) (node (node (lf 6493974569610265067656) (lf 105564391079976) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132504104607889) (lf 14430036119) (lf 2089087)) (node (node (lf 153933305790472) (lf 15435874371) (lf 153933305790472) (lf 153933305790472)) (lf 16845856923) (lf 140202833862875) (lf 3473689)) (node (node (lf 29139809902597) (lf 139654889193596) (lf 29139809902597) (lf 29139809902597)) (lf 9445602264933327044768) (lf 66527500754985) (lf 3490145))) (node (node (node (lf 13356032135) (lf 100066027552796) (lf 13356032135) (lf 13356032135)) (lf 15906218149) (lf 16040730831) (lf 141303419363565)) (node (node (lf 29138736029715) (lf 12080144436) (lf 29138736029715) (lf 29138736029715)) (lf 101716973625493) (lf 2039961) (lf 141304359002337)) (node (node (lf 981886983818403986) (lf 1925320) (lf 981886983818403986) (lf 981886983818403986)) (lf 16979959965) (lf 9371954918370892693662) (lf 3424553)) (node (lf 56628540153895) (lf 1630279) (lf 132506789388489) (lf 3539313))) (node (node (node (lf 92919001325701) (lf 105563719991326) (lf 92919001325701) (lf 92919001325701)) (lf 11745419407) (lf 114912858284177) (lf 1859795)) (node (node (lf 6641530511650192507012) (lf 13423263798) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 828762948696850582) (lf 53332555816989) (lf 9482770506747171569856)) (node (node (lf 10551960982613777367054) (lf 15033262176) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 140200686117051) (lf 130307497681061) (lf 3522871)) (node (lf 127005338427527) (lf 13490512069) (lf 1925347) (lf 3359103))))) (node (node (node (node (node (lf 286725) (lf 3539327) (lf 286725) (lf 286725)) (lf 1035927981128999046) (lf 13490495625) (lf 68727060930637)) (node (node (lf 6198790635083801870468) (lf 125354929586206) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8781505959783715618958) (lf 114912724066449) (lf 991333)) (node (node (lf 17044108140551) (lf 12214689846) (lf 17044108140551) (lf 17044108140551)) (lf 101717107974297) (lf 139103322218715) (lf 3187075)) (node (node (lf 8191210140627843104910) (lf 139653010145376) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 140200686117039) (lf 1062975421309026468) (lf 3473729))) (node (node (node (lf 2483134469) (lf 136349106503696) (lf 2483134469) (lf 2483134469)) (lf 6789194545579406164104) (lf 1794243) (lf 69826572574823)) (node (node (lf 113811198713999) (lf 15033172003) (lf 113811198713999) (lf 113811198713999)) (lf 132504104607919) (lf 1810629) (lf 9372081034554964132026)) (node (node (lf 118208171532423) (lf 136352327729216) (lf 118208171532423) (lf 118208171532423)) (lf 9150449853405433594008) (lf 53332690001999) (lf 3178765)) (node (node (lf 123708011454617) (lf 16643981419) (lf 123708011454617) (lf 123708011454617)) (lf 12953575609) (lf 1071984270166999238) (lf 3473751))) (node (node (node (lf 4764917767) (lf 126454038577176) (lf 4764917767) (lf 4764917767)) (lf 1417261) (lf 14832738445) (lf 1974385)) (node (node (lf 7674638256168252833928) (lf 123156577386536) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12550840499) (lf 1761481) (lf 1720444884026638398)) (node (node (lf 1269787) (lf 16643981379) (lf 1269787) (lf 1269787)) (lf 16980074677) (lf 140202833862815) (lf 3391773)) (node (lf 125905692598437) (lf 1728707) (lf 132506789404901) (lf 3457383))) (node (node (node (lf 22541666164741) (lf 125354795368476) (lf 22541666164741) (lf 22541666164741)) (lf 4228259887) (lf 14966972559) (lf 132507057660081)) (node (node (lf 99516071190675) (lf 125356405981236) (lf 99516071190675) (lf 99516071190675)) (lf 170428463505446) (lf 6241869851) (lf 141304358904001)) (node (node (lf 1279072873654468628) (lf 123159664394326) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 35738356244511) (lf 193520556818512) (lf 3309867)) (node (lf 88858040197222780681601030) (lf 127007486189767) (lf 136905372803273) (lf 3449251)))) (node (node (node (node (lf 1106053) (lf 92368640737296) (lf 1106053) (lf 1106053)) (lf 57727649128487) (lf 8560226109437932765320) (lf 139104396091621)) (node (node (lf 86321394720901) (lf 131951999451166) (lf 86321394720901) (lf 86321394720901)) (lf 35737416605737) (lf 132505178546321) (lf 827445)) (node (node (lf 47830433718279) (lf 138550679928886) (lf 47830433718279) (lf 47830433718279)) (lf 136902151184567) (lf 15101304989) (lf 3260675)) (node (node (lf 106113677910173) (lf 131956697071716) (lf 106113677910173) (lf 106113677910173)) (lf 140200551866527) (lf 61029942616103) (lf 3227975))) (node (node (node (lf 11074084997) (lf 86871619387416) (lf 11074084997) (lf 11074084997)) (lf 8560118009301034123400) (lf 6241787981) (lf 140203907735783)) (node (node (lf 783713206245908614) (lf 1925155) (lf 783713206245908614) (lf 783713206245908614)) (lf 132503030833321) (lf 52232641372183) (lf 139105067180253)) (node (node (lf 7896026205551489900690) (lf 1638595) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 4228341787) (lf 53332689936415) (lf 3457297)) (node (node (lf 8265006124671624741008) (lf 17046683755) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 12953526449) (lf 1071983720075411622) (lf 3277149))) (node (node (node (lf 11208302727) (lf 136349643374616) (lf 11208302727) (lf 11208302727)) (lf 7315234829) (lf 5436465223) (lf 62129722499121)) (node (node (lf 10134659219) (lf 15771959336) (lf 10134659219) (lf 10134659219)) (lf 837769598330101906) (lf 16711950551) (lf 1153061709118554334)) (node (node (lf 10404369013426501148690) (lf 17046683715) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 16980123829) (lf 140202699579599) (lf 3490079)) (node (lf 125906229502117) (lf 15369576645) (lf 136905372803303) (lf 3244399))) (node (node (node (lf 92918464454791) (lf 136349911810076) (lf 92918464454791) (lf 92918464454791)) (lf 7449468967) (lf 62128917192783) (lf 8892402629997261095088)) (node (node (lf 12147925139) (lf 131953475846196) (lf 12147925139) (lf 12147925139)) (lf 101717107957927) (lf 14967070931) (lf 141304224686305)) (node (node (lf 10537361557) (lf 15772336214) (lf 10537361557) (lf 10537361557)) (lf 69823350956087) (lf 17248821409) (lf 3391797)) (node (lf 96218610196615) (lf 127008023109831) (lf 9150666052579048063144) (lf 3187075)))) (node (node (node (node (lf 1597575) (lf 13087408144) (lf 1597575) (lf 1597575)) (lf 10920940888539839889416) (lf 12175328519692063703106) (lf 139104396091565)) (node (node (lf 918828891648401540) (lf 11274616867) (lf 918828891648401540) (lf 918828891648401540)) (lf 62126769446953) (lf 1761491) (lf 16712016057)) (node (node (lf 47832446984199) (lf 13423345728) (lf 47832446984199) (lf 47832446984199)) (lf 106115288703145) (lf 14832738461) (lf 3449251)) (node (node (lf 106113677910161) (lf 15435915366) (lf 106113677910161) (lf 106113677910161)) (lf 140200551768223) (lf 1612349146718330918) (lf 3195211))) (node (node (node (lf 11074183301) (lf 100065759117336) (lf 11074183301) (lf 11074183301)) (lf 10994736881380318609442) (lf 7315496973) (lf 140203907735727)) (node (node (lf 10035389090457605750796) (lf 17046683683) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 106114751733905) (lf 1540282755446259734) (lf 17249050845)) (node (node (lf 13745439023113) (lf 15033983072) (lf 13745439023113) (lf 13745439023113)) (lf 2056379) (lf 69825364418639) (lf 3375385)) (node (node (lf 1351717) (lf 139654083887216) (lf 1351717) (lf 1351717)) (lf 17248559265) (lf 57731273498665) (lf 3408225))) (node (node (node (lf 13355835527) (lf 10469269532) (lf 13355835527) (lf 13355835527)) (lf 15906250925) (lf 7449862223) (lf 13577312605488510795824)) (node (node (lf 7748434236364146507923) (lf 139649252048936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 99517816152213) (lf 1843353) (lf 1148555359906676926)) (node (node (lf 120407194820755) (lf 15302459492) (lf 120407194820755) (lf 120407194820755)) (lf 12148121757) (lf 9371954918371161194702) (lf 3309863)) (node (lf 1026919682631049348) (lf 125907840311429) (lf 136904835915945) (lf 3441009))) (node (node (node (lf 84122371432581) (lf 92369580261406) (lf 84122371432581) (lf 84122371432581)) (lf 12819243183) (lf 12396644407632502292496) (lf 2056419)) (node (node (lf 10537312389) (lf 105565330604086) (lf 10537312389) (lf 10537312389)) (lf 105015642742935) (lf 9224371956933029675162) (lf 141303956250817)) (node (node (lf 8117288054694580748428) (lf 139652339056726) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 69823216672799) (lf 1876069) (lf 3424567)) (node (lf 127004935774343) (lf 8486430125394151096454) (lf 909419) (lf 3416479)))) (node (node (node (node (lf 872488965) (lf 125353990062096) (lf 872488965) (lf 872488965)) (lf 101716705222823) (lf 1925325) (lf 8855504637150434525356)) (node (node (lf 9961593105864873598982) (lf 548899) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 106114751783081) (lf 14430134419) (lf 16980598971)) (node (node (lf 100615985488019) (lf 126456722931776) (lf 100615985488019) (lf 100615985488019)) (lf 136901614280873) (lf 1826911) (lf 3383707)) (node (node (lf 106113677893777) (lf 138553901154406) (lf 106113677893777) (lf 106113677893777)) (lf 175926223028272) (lf 131407277777063) (lf 3342667))) (node (node (node (lf 1006706695) (lf 13423018008) (lf 1006706695) (lf 1006706695)) (lf 1532079) (lf 14027432077) (lf 131407143362735)) (node (node (lf 7674566190327676371080) (lf 11274838056) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7084346957107568115856) (lf 122609976631447) (lf 210015244632158)) (node (node (lf 153933305774088) (lf 15436636262) (lf 153933305774088) (lf 153933305774088)) (lf 12953542837) (lf 123710025195679) (lf 3490073)) (node (lf 55528894308389) (lf 1597507) (lf 66528037642341) (lf 3514795))) (node (node (node (lf 7305658333200028598407) (lf 105563585773596) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1417357) (lf 14966972615) (lf 132507192107217)) (node (node (lf 15944596496389) (lf 13087703092) (lf 15944596496389) (lf 15944596496389)) (lf 12148056213) (lf 16711950537) (lf 141304359002305)) (node (node (lf 981886983952621714) (lf 16107765872) (lf 981886983952621714) (lf 981886983952621714)) (lf 864793395117523100) (lf 1843297) (lf 3457321)) (node (lf 56627600613383) (lf 56630687948871) (lf 132506789388457) (lf 3252619))) (node (node (node (lf 110512261111941) (lf 10603749406) (lf 110512261111941) (lf 110512261111941)) (lf 16040452263) (lf 132506252353743) (lf 1859763)) (node (node (lf 1237015) (lf 117659958689846) (lf 1237015) (lf 1237015)) (lf 855785096552431766) (lf 68725987057741) (lf 9482770506746634698944)) (node (node (lf 122606352326807) (lf 15772418144) (lf 122606352326807) (lf 122606352326807)) (lf 106115691372719) (lf 130307497435301) (lf 3350935)) (node (lf 127005875298439) (lf 15638012103) (lf 2056427) (lf 3383707))))) (node (node (node (node (node (lf 155655) (lf 83572547584016) (lf 155655) (lf 155655)) (lf 1035927981531652230) (lf 15638077641) (lf 68727060930605)) (node (node (lf 7379382255801213173892) (lf 126454441230366) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1450033) (lf 132506252353741) (lf 991285)) (node (node (lf 30238650343447) (lf 15772074038) (lf 30238650343447) (lf 30238650343447)) (lf 136901614297269) (lf 16980353243) (lf 3195139)) (node (node (lf 8191210140627843072142) (lf 126459138850916) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 140200686117023) (lf 1062977070777794724) (lf 3506497))) (node (node (node (lf 2483200005) (lf 138548129792016) (lf 2483200005) (lf 2483200005)) (lf 8560118009301034123428) (lf 1925339) (lf 69826572574799)) (node (node (lf 96217938911367) (lf 15301640227) (lf 96217938911367) (lf 96217938911367)) (lf 132503030849681) (lf 1810581) (lf 2072701)) (node (node (lf 118209782210711) (lf 138551351017536) (lf 118209782210711) (lf 118209782210711)) (lf 9150449853405433495704) (lf 69825498701911) (lf 3244301)) (node (node (lf 123708011454609) (lf 16644923512) (lf 123708011454609) (lf 123708011454609)) (lf 12953575585) (lf 1071984270166999206) (lf 3490135))) (node (node (node (lf 4765048839) (lf 10201423896) (lf 4765048839) (lf 4765048839)) (lf 3288703013) (lf 15906480269) (lf 62129856913489)) (node (node (lf 1204243) (lf 125355600674856) (lf 1204243) (lf 1204243)) (lf 12148170899) (lf 2040023) (lf 141304358887615)) (node (node (lf 32437673631771) (lf 16644595832) (lf 32437673631771) (lf 32437673631771)) (lf 16980074653) (lf 140202699612375) (lf 3490077)) (node (lf 99517145063557) (lf 1859779) (lf 136904835916005) (lf 3539303))) (node (node (node (lf 22541666230281) (lf 126454307012636) (lf 22541666230281) (lf 22541666230281)) (lf 7449485359) (lf 16040714383) (lf 141303419314353)) (node (node (lf 10268876947) (lf 126455917625396) (lf 10268876947) (lf 10268876947)) (lf 170428463505430) (lf 14967087323) (lf 141304224751857)) (node (node (lf 1279072873654468620) (lf 125358687682646) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 69823350956091) (lf 193520556802128) (lf 3326251)) (node (lf 88859811084653856798556166) (lf 113812943986823) (lf 136905372803241) (lf 3473785)))) (node (node (node (node (lf 1204357) (lf 98965710602256) (lf 1204357) (lf 1204357)) (lf 57727649128457) (lf 647245) (lf 132507057823949)) (node (node (lf 95117487743109) (lf 136350046027806) (lf 95117487743109) (lf 95117487743109)) (lf 35737416605713) (lf 132506252353681) (lf 2039929)) (node (node (lf 47832447000599) (lf 139650191573046) (lf 47832447000599) (lf 47832447000599)) (lf 101717107875993) (lf 139103322218701) (lf 3293443)) (node (node (lf 123705863954589) (lf 136354743648356) (lf 123705863954589) (lf 123705863954589)) (lf 105015642808479) (lf 57731273252903) (lf 3293511))) (node (node (node (lf 13221568645) (lf 10200834072) (lf 13221568645) (lf 13221568645)) (lf 8560118009301034107016) (lf 7315529805) (lf 132507192058063)) (node (node (lf 927837191354310790) (lf 16107044899) (lf 927837191354310790) (lf 927837191354310790)) (lf 106114751766673) (lf 188022797295686) (lf 16980599021)) (node (node (lf 7896026202252887867526) (lf 14362001475) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1564859) (lf 69825498701855) (lf 3522833)) (node (node (lf 8265006124671490523280) (lf 17047576702) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 12953526433) (lf 1908841) (lf 3211615))) (node (node (node (lf 13355786375) (lf 138548666662936) (lf 13355786375) (lf 13355786375)) (lf 11879686309) (lf 7449747535) (lf 62129454063665)) (node (node (lf 10403094675) (lf 131952670539816) (lf 10403094675) (lf 10403094675)) (lf 1482805) (lf 14430052505) (lf 1153061709118554302)) (node (node (lf 87421711769747) (lf 17047249022) (lf 87421711769747) (lf 87421711769747)) (lf 12953428125) (lf 122609976598687) (lf 3522847)) (node (lf 125906229436549) (lf 13490495621) (lf 132506789404873) (lf 3285391))) (node (node (node (lf 110510650499207) (lf 138548935098396) (lf 110510650499207) (lf 110510650499207)) (lf 4228243471) (lf 62128917192781) (lf 9445818464107209818288)) (node (node (lf 99516071190661) (lf 136351522422836) (lf 99516071190661) (lf 99516071190661)) (lf 105015777091751) (lf 16846151899) (lf 141304224686273)) (node (node (lf 14832345243) (lf 131955757547606) (lf 14832345243) (lf 14832345243)) (lf 35738356146207) (lf 9445746397716005126304) (lf 3506485)) (node (lf 127005338443943) (lf 127007486173319) (lf 8855486620552901755048) (lf 3219847)))) (node (node (node (node (lf 1597587) (lf 13422952464) (lf 1597587) (lf 1597587)) (lf 10920940892388331929608) (lf 1695949) (lf 139104127590605)) (node (node (lf 918828892453732493) (lf 12080021539) (lf 918828892453732493) (lf 918828892453732493)) (lf 62125695639569) (lf 1794259) (lf 140754200363192)) (node (node (lf 100615582834835) (lf 117660629778496) (lf 100615582834835) (lf 100615582834835)) (lf 106115288703129) (lf 16980353181) (lf 3482023)) (node (node (lf 123705863954577) (lf 15772467302) (lf 123705863954577) (lf 123705863954577)) (lf 7084410014100092207262) (lf 1612345848116068390) (lf 3244363))) (node (node (node (lf 13221798021) (lf 105563317338136) (lf 13221798021) (lf 13221798021)) (lf 1433773) (lf 14027432133) (lf 132507191861423)) (node (node (lf 10035389090457605750792) (lf 98967321215016) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 132504104607913) (lf 1540282755446259734) (lf 16980484317)) (node (node (lf 153933305790484) (lf 15301640259) (lf 153933305790484) (lf 153933305790484)) (lf 16845889723) (lf 69825364418591) (lf 3408153)) (node (node (lf 29140078370853) (lf 138555109113976) (lf 29140078370853) (lf 29140078370853)) (lf 141300197695665) (lf 66528037642343) (lf 3440993))) (node (node (node (lf 11208417415) (lf 92369446043676) (lf 11208417415) (lf 11208417415)) (lf 1417381) (lf 14027448519) (lf 13577312605488242360368)) (node (node (lf 1220629) (lf 100067638165556) (lf 1220629) (lf 1220629)) (lf 12416622757) (lf 2040009) (lf 141304359002361)) (node (node (lf 120409073901723) (lf 15436677222) (lf 120409073901723) (lf 120409073901723)) (lf 16980025517) (lf 8265145767599913156766) (lf 3326247)) (node (lf 1368103) (lf 15369543813) (lf 128108608430249) (lf 3457393))) (node (node (node (lf 92918464454789) (lf 98966650126366) (lf 92918464454789) (lf 92918464454789)) (lf 16040468655) (lf 12396716465226540220432) (lf 2056403)) (node (node (lf 12147990677) (lf 12214362166) (lf 12147990677) (lf 12147990677)) (lf 855785096552530086) (lf 1810525) (lf 141303956119745)) (node (node (lf 1302559) (lf 125359358771296) (lf 1302559) (lf 1302559)) (lf 106115691405495) (lf 128108474425509) (lf 3473719)) (node (lf 100617059360903) (lf 8486466157489704943750) (lf 1941739) (lf 3506557)))) (node (node (node (node (lf 1409359877) (lf 9664552976) (lf 1409359877) (lf 1409359877)) (lf 97318121824393) (lf 1695939) (lf 9298240007368015970476)) (node (node (lf 87420906365063) (lf 1597475) (lf 87420906365063) (lf 87420906365063)) (lf 97318524493969) (lf 1810643) (lf 17114816731)) (node (node (lf 118208171532435) (lf 12885778496) (lf 118208171532435) (lf 118208171532435)) (lf 106115288604825) (lf 53332690034775) (lf 3178761)) (node (node (lf 123705863938193) (lf 139653412798566) (lf 123705863938193) (lf 123705863938193)) (lf 21475369022) (lf 128108608413863) (lf 3178833))) (node (node (node (lf 2617319431) (lf 117657945423896) (lf 2617319431) (lf 2617319431)) (lf 1925295) (lf 15906480325) (lf 140203773255855)) (node (node (lf 7674638247921714299016) (lf 13087604776) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8855301943827497320616) (lf 122609976533143) (lf 210015244632126)) (node (node (lf 10805780631) (lf 1925187) (lf 10805780631) (lf 10805780631)) (lf 12953542813) (lf 140202833862871) (lf 3522841)) (node (lf 88255274378863047984037892) (lf 581699) (lf 62129454227497) (lf 3539297))) (node (node (node (lf 1122313) (lf 13087506460) (lf 1122313) (lf 1122313)) (lf 1941677) (lf 16040714439) (lf 141303419363537)) (node (node (lf 29139004497941) (lf 13423247412) (lf 29139004497941) (lf 29139004497941)) (lf 828761849185206420) (lf 1117015867253129368) (lf 141304358969585)) (node (node (lf 1286173) (lf 16644636792) (lf 1286173) (lf 1286173)) (lf 1135012671697289372) (lf 53332690051153) (lf 3522857)) (node (lf 30239724199943) (lf 56630687883271) (lf 136904835899593) (lf 3375481))) (node (node (node (lf 92919001391241) (lf 13423067166) (lf 92919001391241) (lf 92919001391241)) (lf 12819226767) (lf 123709085573265) (lf 1728691)) (node (node (lf 17044108140563) (lf 123157516910646) (lf 17044108140563) (lf 17044108140563)) (lf 855784546461073558) (lf 53332555702301) (lf 9482770504547611443392)) (node (node (lf 122606218076311) (lf 131956428636256) (lf 122606218076311) (lf 122606218076311)) (lf 106115691372703) (lf 1062977070778040516) (lf 3375425)) (node (lf 819750800968704134) (lf 13490512009) (lf 1941613) (lf 3408255))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12ba4dec36b073d 0x24224dfc3dd0a4a 0x155a4e0c9030b6e 0x19fc27682ff097a) (w 0x1ce43f287b6897b 0x270e16182f889db 0x90a4e2c3750d81 0x12d21bdc37b070a)) (q (w 0x4ec39a871d0f42 0x12d24e3c529070b 0x1ff43d049c98a52 0x1c5c3e285969397) (w 0x1ff43b947178f4a 0xb9c4e7c735139b 0x27124e9c13713a3 0x1fd43f949d58a5e))) (q (q (w 0x276633e85a693af 0x5724edc6250d7d 0x1cd24eec1750666 0x278625889df9396) (w 0x200436049e38276 0x10a238ac7a30e2a 0xb9a4f2c5430a7a 0x1a6435c49e78226)) (q (w 0x27ae3fe87fa93d3 0x56a4f6c7150961 0x27224f7c2cb0592 0x1b5c4f449c98212) (w 0x23c430688e493e3 0x1ba448c49f391da 0x1bdc49349f58dd6 0x22ea37bc9f51306)))) (q (q (q (w 0x90a4fac31b062e 0x237a1bcc3790706 0x27de477838389ae 0x24944fcc4d71229) (w 0x27f626c895e93f7 0x135c41e49ff89b6 0x27fc501c84d1403 0xf340e48586940b)) (q (w 0x1d163fa8744940f 0x136446f4a098f6a 0x28363fa87809417 0x283e37186d7124d) (w 0x283c4dd86eb1251 0x246c30689e8941f 0x1fbc3ca4a119246 0x284e1a6884e8f2b))) (q (q (w 0x1ff43d94a15906e 0x159450cc7fb142f 0x28761c386d09437 0x26dc4dc86dd1249) (w 0x1f643d24a0f941e 0xe4c17c4a1f8f8a 0x288e306857e9443 0x136448a4a25879a)) (q (w 0x22ec18788f4944f 0xc2c18f88b89453 0xc2441b4a299452 0x28a651488351062) (w 0x12bc50bca170f41 0x28b60f985a89457 0x1e1c3ddc7bd0f75 0x1db2518c565145f))))) (q (q (q (q (w 0xe76168839d141a 0x20da519c7191005 0x27d64fa8831062a 0x7040e4898b0485) (w 0x28de26c88fa946b 0x1dfa51cc36d0d81 0x27343bf4a3b8ffa 0x28fe0e08242947b)) (q (w 0x237a154c2a90485 0x1ff43e94a4181e6 0x1d1e38c87468fa7 0x1e6a521c7b30ac9) (w 0x8d420a87650f62 0x291e31a8242948b 0xeea524c0ed0031 0x1d9a525c193070e))) (q (q (w 0xbf23b3c2350e26 0x293e1bf8a4d83e2 0x1db2528c3610741 0x251c00c4a538fea) (w 0x212c2de8842928f 0x295e0f985aa94ab 0x90a52cc1eb05f9 0x28ec3fd438b8716)) (q (w 0x1a5a52dc3a11477 0xc7434b4a5d8dae 0x1f8e3f287e294bf 0x1ff43e04a618f06) (w 0x298e30686688f83 0x58a532c67f05f5 0x299e168876f0e8e 0x1fea3b2c7650469)))) (q (q (q (w 0x7d411647d38fa6 0xab433947fb8bae 0xe4c0c34a698c2a 0x1c743d084b094d7) (w 0x1594537c7b314db 0x29ce280816894e3 0x8b2538c52714e1 0x254253ac5e9056e)) (q (w 0xe7a53bc3ed07ca 0x1a244aa4a79947a 0x1c743b982e894f7 0x29f634689548ee7) (w 0xe8a524c0f91491 0x28f41714a7f850e 0x2a061b682e485c7 0xb92541c77f073d))) (q (q (w 0x1fca542c36d14f2 0x1fd43ac47f3941a 0x1f943c147598eda 0x13c42aa4a0d8eb6) (w 0x61c0c0845d09e3 0x2a261e68582950f 0x12ba545c6a30d01 0xb943bc87190f4e)) (q (w 0x1e8a38cc36d0a4e 0x2a3640087a38fca 0xdcc1d04a8f895e 0x2a4e3d084ae9523) (w 0x1a643664a958e3a 0x20043f28774952f 0x2a6636082e50eeb 0x2a4a54dc1131059)))))) (q (q (q (q (q (w 0x96c30f4a938a4e 0x8ba54ec57f0b06 0x2a7e30f825504b6 0x1d6a550c3570485) (w 0x1f563ea875b8fca 0x2a82551c4f70951 0x1eec2b24aa1868a 0x28fe51f82de954b)) (q (w 0x12ba553c2c305bd 0xb141214aa98a4e 0x2ab630b857e9557 0x90a557c6170b01) (w 0x1b02558c34706b6 0x1c4c3884ab39432 0x1c4e16380d48e23 0xb7c1c482570485))) (q (q (w 0x1a0255ac2c31386 0x1ef43d34ab78592 0x1b0255dc7791573 0xb241214abd86c2) (w 0x2b0634d8680957f 0x2b0e29783751531 0x2b162b18a2f073d 0x19a2515ca2b0ac5)) (q (w 0x158a12ac67104aa 0x12e43694ac7942e 0x2b2635082428973 0x12d455dcabb05d1) (w 0x135c47d4acb821e 0xf6c2938acb159b 0x2b4626b8962959f 0x149c5654acf959e)))) (q (q (q (w 0x27ec38c8acc95a7 0x2b560eb83db0d1e 0x271a56bc4d71181 0x135c1f949c78212) (w 0x2b2e56588f495b3 0x4ea39fc71b0e7d 0x11cc2b24adb81fa 0x2b7e235856695bb)) (q (w 0x1c2638587090015 0x4ea0a8c1510305 0x126c545470b80ce 0x2a2e3b387d08937) (w 0xbe2570c0fd026d 0x1d7a55fc1f9157e 0x1c6c3bd475f8e36 0x2b8e0f782428ef7))) (q (q (w 0x2a9a3b8c71b0ee1 0x1d8c11a4ae5860e 0x1e5e3cb84148ec7 0x21fa573c33d0485) (w 0x90a561c8fb1586 0x28fa1a1c3550686 0x28fe2fe8679066a 0x1ee43ebc7d90fad)) (q (w 0x1b5c36f89b28f73 0x26ec37389b495d3 0x1a7455b4ae995d2 0x9cc10e824303fe) (w 0x13d210ec67104aa 0x1a7c2a5825582a6 0x1db43fa873695d7 0x196438d87da8edb))))) (q (q (q (q (w 0xc8434b471b8f12 0x11cc40b4aed8dd6 0x2bc6276856695df 0x1602579c3071385) (w 0x273c09d4af58c32 0x1c14381800a95ef 0x1c163ec875c8e07 0x28cc35e475d8e76)) (q (w 0x2aec25947a78f4e 0x12d257cc10f1467 0x17f45644afb81fa 0x2bf62a586d49593) (w 0x10a257fc10b0275 0x1f9439c415382a6 0x4dc580c7830e73 0xbaa582c3a11607))) (q (q (w 0x2b1c5544b0786d6 0x1a643674b098a4e 0x2c361e18ad89617 0x16c53b8b0f898e) (w 0x2b5656a896294ef 0x7e45858a7709ae 0xd7253bc5a304f2 0x1ae4558833304be)) (q (w 0x2a2a588c681093e 0x1b04138862906ce 0x19c44ae4a8b8d7a 0xf0c26b83f308ae) (w 0x168c2cf805b0956 0x2c5614a83a29627 0x2b6458bc3e51182 0x2a5402d83c30efe)))) (q (q (q (w 0x2b6625583db0a4e 0xbbc5858b1315a2 0x1a5c02d8a7703fe 0x1a3c4fd85a30b3e) (w 0x2c341f289629627 0x2c2c25589f915b2 0x16c53b81ff05de 0x2b662d1859f0d2e)) (q (w 0xe72586c68d1109 0x21841b981bd01be 0x27dc4b1887f12aa 0x19dc58881891562) (w 0x2574334821d0c1a 0xbbc58582ed05e6 0xe8a10ec28703fe 0x1e8438e839d8efe))) (q (q (w 0x117410e88d51552 0xfcc211846108ae 0x2c2c25583db0786 0xa1c02d81ff05de) (w 0x28042d0868f09ae 0x16c53b81ff060e 0x2c4c2d1859f0d2e 0x87634789fb15b2)) (q (w 0x23ea53bcaf9121d 0x29dc2938acb0e32 0xf0c1f9845d152e 0x7cc26b84ab07b6) (w 0x168c02d81d7043a 0x131c4a8421d9402 0x874565c4d714ef 0x135c5678950843b))))))) (q (q (q (q (q (q (w 0x7fc13c8b0b098e 0x1a5c10e8aed061a 0x168c2cf805b03ae 0x1c74549421d9402) (w 0x2b3c3bf8b16959f 0xf0c1f981f307b6 0x1bac4fc4acf80b6 0x2b64567895c95b3)) (q (w 0x1b9c26384d712a2 0x192c2b24acf843a 0x2bb6346890095b3 0x254257cc68d1235) (w 0x1c661ed88fb0e32 0x1c6447a8ad3122d 0xf6c56784c709ae 0x8743758a0103ae))) (q (q (w 0x87610e86d715a2 0x256a38cc1ef1541 0xbc00c4acf89ae 0x8bc33f82c70952) (w 0x29240e0825105be 0x71c24c801895a7 0x2aac52482df0d02 0x108c1a1851b15a6)) (q (w 0x135c1f984170842 0x7bc18e8a3f098e 0x16c52485a10b3e 0x1ecc2b14a3f8786) (w 0x157451f8ad69557 0x1a4c3694ad3843a 0x108410e85a30d4a 0x16c1e183f308ba)))) (q (q (q (w 0x2c461eb85828d27 0x1a4c36a8ad512a1 0x9e411e85a30632 0xf0c1f9845d03f2) (w 0x1a4e02d823f09ae 0x56c0c28ac312c5 0x19b437e834b076a 0x1b5400c8b110c42)) (q (w 0x157416f8679058e 0x115c21084171492 0x1a5c1e183f308ba 0x2b0e53d8960876b) (w 0x1a0424c8019039e 0x1a4c1da82d30786 0x9e413981f909ae 0x8dc11e823f04f6))) (q (q (w 0x167c2d185a1043a 0x12ca1dac1d700b6 0xa544ae47a18f42 0x1e8438e877f0746) (w 0x1b7c48a8951021e 0x1a5c1da86a50dc6 0x28042cf83db0d26 0x108411e8ad3043a)) (q (w 0x8fc26b83c307e6 0x135c0fc88fb00b6 0x2c0409d43b5898e 0x27ea3d0c3a30d27) (w 0x2a4c38e877f0746 0x19b4143895112c6 0x126400c81cf0c42 0xcbc36a86810dfa))))) (q (q (q (q (w 0x1174121833d066a 0xfcc20b842308ae 0x1a5c12b84c709ae 0x7fc18382c315ca) (w 0x1a3c5248a3f076a 0x16c2ae83db0786 0x8742d085a30b3e 0x97c19a835e876b)) (q (w 0x1c761c986d48b43 0x30251fc0e10279 0x285c2b240918122 0x42443f4a93896a) (w 0x2b5626b896095a7 0x264210ec21d0d16 0x3f40c34b138d1a 0x149c46a4b178276))) (q (q (w 0xb2c3404b199186 0x53c06a4b1b8932 0x12641658b1d81d6 0xed410e88de963f) (w 0xe3436a421d87ca 0x16c10e8b0e876b 0x28bc2b3421d89b6 0x1d603a80bc9643)) (q (w 0x1a02591c6e70ce1 0x1eba19cc33b0672 0xcee29c84150f2a 0x12ca1dac6a10769) (w 0xa4c1d1453981fa 0x1ebe1a48ae68f2b 0x1b4c573c45d161d 0x2c9602d81ff04f2)))) (q (q (q (w 0x2c9e269868b11c5 0x2c9c594c4d31305 0xb8c1d04b278d32 0x2c9c57386cc85c7) (w 0x8745928a5f00b6 0x260a573c59f0b46 0xfcc26e88e30d16 0x2c2c25c86d308ba)) (q (w 0xf0c57382ef060e 0x1a5c10e85a300b6 0x134c4c242ef8b3e 0xbbe10e82ef0973) (w 0x54a573c3070d2d 0x27940c3818308c2 0x87425c41538786 0x1b841f289528973))) (q (q (w 0xbbe10e82ef0972 0x2c3a25ccb030745 0x1b02177c05b05de 0x2ba370c53706e6) (w 0xa8c3d749e584f6 0x2840614b038776 0x2c9e31286bc964b 0xe62595c7e51001)) (q (w 0x4aa596c2370472 0x90a597c00f001a 0x19c40b4b318c76 0xd344d587ae9667) (w 0xcfc1a78242966b 0x16402d82fa867f 0x2cde22f8642869f 0x169a524c3c31491)))))) (q (q (q (q (q (w 0x14dc4e24b398ae2 0x1f9440086c4938b 0xa941dd46c58f86 0x2cee07982de8fcb) (w 0x268a362c6c50b29 0x1f0a59ec95b0bca 0x1f643e247c39656 0x2cae1ed85ac8f8b)) (q (w 0x1ebc1bc82730775 0x2841424b3f8692 0x2cfc1bc82a31683 0x16a259fc3490f5e) (w 0xbda5a1c1d707b6 0x272c3ef4b4583f2 0x2d261ed8596968f 0xbda5a3cb470961))) (q (q (w 0x16ec4ab4b4b8702 0x2d3e02785a8969b 0x2625a8c67d05bd 0x1c440054b53888e) (w 0x15c42e285a88e23 0x170c2e0898c96ab 0x2d660fe82fa96af 0x30a5adc0a1030d)) (q (w 0xcbc1cc4b5d813e 0xe2e1c8838a8733 0xb7a5afc23d06bd 0x9f417b4b61839e) (w 0x1a641c886cf16c7 0x270c13c82fa96cb 0x28ec3614b678586 0x270c5b383989477)))) (q (q (q (w 0x2da612b82de8733 0x1b525b5c6250ca5 0xa4c4114b6d8c46 0x1e2c3c44b6f852a) (w 0x2dc61c589c28f13 0x14dc3708a8d0961 0x2d9c55a839896e7 0x2ad61c089c28733)) (q (w 0x2a825bac0a308d1 0x1b3a5bbc2c316ca 0x4c0964b799592 0xde41dd412d8262) (w 0x15c17b41318332 0xd441a0824296f7 0x2dfe2dc899a96fb 0xbf25c0c5710b49))) (q (q (w 0x1e2c3a74b8386fe 0x2e1653083a08e9f 0x1b4c36886351591 0x1b841b98a5a970f) (w 0x2e2e2e1895c9713 0x2e3616181191441 0x1ae45c7c6750b09 0x90c1c686d09723)) (q (w 0x14dc3604b939592 0xc412c81d2972b 0x279602989e4972f 0xfda352c5fd0d49) (w 0x17e432043f78786 0xfd61e183f48c83 0xfca2b9c3c70ae5 0xf041ec43f38786))))) (q (q (q (q (w 0x190e2fc864287b3 0x187a30ec5f70c39 0x17dc310461f8bee 0x168635785a08c43) (w 0x2e3255ac3011569 0x17e459b4b8d860a 0x182e2f9860a966f 0x7a20f2c1b303c9)) (q (w 0x6cc0f341e98366 0xf861df83e083cf 0x18aa1f1c3bf07c5 0x17d4314462b8bea) (w 0x6fe0d881be8c53 0x1fea527c123149d 0x44c58347fb80e6 0x2a7e2fb8a9e9733))) (q (q (w 0x2cfa0a9c18f02a5 0x1c3c0054b3f832a 0x1c1e383800a8e1f 0x32a005c70d0015) (w 0x1d8411a40cb8e62 0x1c363c98414846b 0x1052398c7990829 0x1e7420a47618f36)) (q (w 0x1d2e3fe874a882b 0x1cb2065c7f50195 0x1ef439e472d8fb2 0x1d363de874c8e7b) (w 0x1cba3a4c78b0e91 0x1fb411a472f8f16 0x1c363f6870c846b 0x1d42383c7ef0e0d)))) (q (q (q (w 0x1f743a947518fba 0x1e2e3ee878c8ea7 0x1cc2005c7cf0015 0x1ec439547318f9e) (w 0x1d063d887408e57 0x1c3a3c6c7b10f1d 0x1ec43b0470f8f62 0x1d0e3be87428ec3)) (q (w 0x1c8a3abc77d0ead 0x1df439447238efa 0x107e20f80188e53 0x621e2c3c50031) (w 0x227c00c43c18782 0xef61de80188efb 0x621e1c3c30031 0x106400c43c7878e))) (q (q (w 0x109621280188833 0x623c7c8bf0031 0x24b400c47939272 0x1e6e48980188f33) (w 0x623cec94b0031 0x250c00c47b1929e 0x1f3e49880188f7b 0x623ecc8f90031)) (q (w 0x20ec00c47dd927a 0x1fbe49a80188fdb 0x623fac8dd0031 0x217c00c47fd902a) (w 0x5e00b84288033 0x10a2008c0110851 0xc245274015802a 0x205655f82fc8853)))))))) (q (q (q (q (q (q (q (w 0x251a41dc5c112a9 0x269c0088015002e 0x46c08b83c090bf 0x22fe1b589e6913f) (w 0x201446ec77b05cd 0x44c1ba89c511f3 0x1a74156835c9227 0x177430686b90ce6)) (q (w 0x24c612f861c925b 0x75249ac2750581 0x175c3fd822b049e 0x2da41af424f83ea) (w 0xb7a49cc6790d42 0xbe249ec1c9058e 0x29841cf49438716 0x1b4414083969297))) (q (q (w 0xb7a1cbc699152e 0x2716161894f838e 0x279e47685bd11c9 0x293e4c985bd1369) (w 0x2afe48085bd1211 0x26625cdc5bd12a9 0x1ae25cec5b30b7a 0x1a144c849319262)) (q (w 0x23ea5d0c683173f 0x23925d1c87f06d6 0x2e9e3428ba58d0e 0x11cc10c87d50cb1) (w 0xeea3eac29700ce 0x2df41518ba986fa 0x2eb634c86d09757 0xabe15782a30485)))) (q (q (q (w 0x16525d7c1010e11 0x14843604bb183b6 0x11b423784149767 0x2ede06e813c976b) (w 0x194a291c5230ac5 0x84a5dcc5f30bea 0x3525ddc1b30362 0x53c163849d023e)) (q (w 0x1bc4a340d581d2 0x1f2c30540e980f2 0x28642b1411f8ec2 0x40608082e68f97) (w 0x2ef62e185bf131d 0x2eb2290c5210ac5 0xe1c43c4bbf8aa2 0xe044494bc1921e))) (q (q (w 0x8625e0cbc106fe 0xe1c5d64bc380be 0x2e0058732978b 0x258a290c4fb0a41) (w 0x110404c4733898a 0x2f262628954978f 0x24025e5c6851325 0x62c42e4bcd8d0a)) (q (w 0x2f46342891a979f 0x16525e7cbcf1025 0x1a1449b4bd38c4a 0x2f5e342896697ab) (w 0x1c3a5ecc4c512bd 0x18942c94bdb81b2 0x5400b879a97bb 0x543d84bdf8022))))) (q (q (q (q (w 0x3125f0c9af0022 0x2eb2046c08d00f2 0x1bc5ae4be38dba 0x2f9618082f896bb) (w 0x2a8a085c10b175d 0x13144504aa381ae 0x2f1636e8bc4975f 0xb9a5e4c6851791)) (q (w 0x82c09d4be7820e 0x2fae4f586c097d3 0x2fb60468b5d128d 0x1b0a5f7c689131d) (w 0x1e7a133c26504ce 0x2fce23b8bf18e1a 0x2d025fac9a11282 0x1b6454b4b41871e))) (q (q (w 0x2fe61c98bac97ef 0x2a825fdc6d91759 0x1e725fec5f904fa 0x38a5ffc1290242) (w 0x11542c9400b8016 0x1cfc3f540e388a2 0x104c208847688ab 0x1eb406c85028823)) (q (w 0x104e3cb87310e12 0x25244a086ef1221 0x17d62fa86bc9803 0x247a601c3670d81) (w 0x248a602c9a9069a 0x26d2603c6d90dba 0x302660389290dde 0x26cc49386e51375)))) (q (q (q (w 0x11543484c099812 0x1c143f3869088ab 0xfa42d24c0b842a 0x12a2606c62d0b9e) (w 0x113c35e4c0f892a 0x2f92608c52b0aca 0xdc1e04be58586 0x30561b2839e9827)) (q (w 0x1e4a57fc06115fd 0x305e0088017002a 0x1e7260cc62d0da9 0x115409b4c1b81f2) (w 0x125407b84a8983b 0xe8c5308690983f 0x308609382fe94c3 0x24aa5efc92117bd))) (q (q (w 0x41c1744c23898a 0x309e3198a96984b 0x4ea614c683124d 0xa343b24c2b89da) (w 0x7e42d34c2d8512 0x543e74c2f8c62 0x30c64b680170022 0x1dfa5e4cbc917ad)) (q (w 0x62c5f64bd797d6 0xe84506821697d7 0x30ce33a86d497db 0x1b641ab838b0da1) (w 0x12542604c358d32 0x30e65eb839e986f 0xe7a61dcc031489 0x257a61ec7390f06)))))) (q (q (q (q (q (w 0x27ac3614c3f9792 0x28ee51d83a09883 0x2f24621c4c512e1 0x27341734c3f987e) (w 0x1b941bd8b86988b 0xa941bd8b78988f 0x1b4a5bcc6e50562 0x144c42f4c49870e)) (q (w 0x313634489b69897 0x1af257bcaf705d5 0x120c42f4c4f8c46 0x1dd44ea4c5188f2) (w 0x1f2e3e586c08eeb 0x2eb454b82811725 0x131c61f49d586ae 0x315631885aa98a7))) (q (q (w 0xb9a62bc01107b1 0x19d42d34c5986da 0x1b7c31686cd18b7 0x19d42d24c5d8b9a) (w 0x3174316821d0d9a 0x1f1a62ec6df0b9a 0x273c1754c5f8ef6 0x31863bd82e4939f)) (q (w 0x2f864d7801717c1 0x21fa620cc410f65 0x2582631c9630aa2 0x28bc2b14c658d12) (w 0x1d763ae813a98cf 0x2b6c17d4c69842e 0x2fb43c181d70e72 0x13dc2b14bed8742)))) (q (q (q (w 0x31b622f86d498d7 0x2cfc58182810f5d 0x14042b14b03832a 0xac41528242967f) (w 0x31be1ab837a8563 0x4f4638c4ed0ac9 0x3dc07c801898e7 0x21fc581881698eb)) (q (w 0x543de4b0392b6 0x1dfa63bc9a3002e 0x1a244934c79988a 0x31f6344879298f7) (w 0x311263ac0ed18e9 0x9f40ff4c4586da 0x15ca0ffc5a90b4a 0x1dfc1d045738bf6))) (q (q (w 0x32061b68c4518ff 0xb8a5ebcbd70741 0xa043204c8383b6 0x321e5d68a97190b) (w 0x1a92644c6891325 0x286435e4c8b89d2 0x1894646c5631433 0x184c28989e8991f)) (q (w 0x324e05080c09923 0x325631a83950d9d 0x25425a2c38f1689 0x1b5c5bb4c5398a6) (w 0x135c6294c97860e 0x41c4404c53987e 0x326e22d86429933 0x3276083836b05cd))))) (q (q (q (q (w 0xf82071c0e30ac9 0xdac0bd43e1808e 0x7841724c9f820e 0x78c17441e186d2) (w 0x1d8c387810b1943 0x11342c9410b8eca 0x38e0718ca3889e 0x329606180290181)) (q (w 0x1592147c28f0745 0x7ac17b452d8a5a 0x32a624a8680994f 0x1652583c107160d) (w 0xbbc2d34cab8c46 0xfca177c6bb0b4a 0x12fe02c845d097e 0x1fa20aec0d102b9))) (q (q (w 0x15f42544cad8f76 0x30c0148098995f 0x3f417e40298182 0x32ce22e83f69963) (w 0x1ae265ac6ed0d71 0xac45d44cb78c1a 0xfca65cc34116fa 0x1345a74cbb88ae)) (q (w 0x32f65378562969f 0x32fe46385bd119d 0x2c2c660c63516f9 0x331636e8b0a9987) (w 0x196265cc6ef1971 0x18943614cc788e6 0x332e5a885829993 0x74a666c46b0819)))) (q (q (q (w 0x12a2667c2df16d2 0x1a1c45b4cd1892e 0x335628e86d099a7 0x335e30881cd0b01) (w 0x169a66cc5cd0d2d 0x159210ec5a5043a 0x15c42c04cdb8a52 0x337e2ec869699bb)) (q (w 0x15c42bf4ce18dbe 0x2d8a672c5c719c7 0x48c3c74b638502 0x2dec5794ce7823a) (w 0x1b9c66f4b7b8586 0x1674231864099d3 0x33146618bad16ca 0x2fa675cb4b0702))) (q (q (w 0x31bc6614ced8096 0x330e02b820298df 0x33be2e385710439 0x287e25a8a1f0b25) (w 0x2b22678c7510f2d 0xe2c36986d116c6 0x33d601880ba99e7 0x2c9a67bc2730405)) (q (w 0x69c5d54a8d951a 0x5f40bf8174834f 0x13e428f8cbc82ff 0x33e60d982e49757) (w 0x1f7a67dc10f0965 0x15c43404cfd939a 0x340606f813699ff 0x340e293836d0e29))))))) (q (q (q (q (q (q (w 0x1b4a682c4d71255 0xa0c0c34d078c6a 0x342e2948cbc9a13 0x236a686c4d11255) (w 0x33ec41c4d0f8d0e 0x344626284d9125e 0xefc3ef89cb1256 0x24dc1e6892a9a27)) (q (w 0x344268ac4a90d0a 0x34344994d11877e 0x122e245892a9a2f 0x169268cc6990da9) (w 0x347631c8d1b87ca 0x1c5268fc62d0d99 0x1c561df8aa90a4e 0xef2690c6831291))) (q (q (w 0x7421dec0170022 0x154c3694d2384b6 0x272c67d4d258c66 0x1d440df4d278fbe) (w 0x34a62b88a888ea3 0xf342c34d2b8392 0x3252697c92b1a5b 0x1a3449b4d318d32)) (q (w 0x277e4ef81369a67 0x277c25b4d3599f6 0x64403f8142896f 0x34de36b8bac93bf) (w 0x34d608783bf1a69 0x2f9a69ccc79073d 0x1d343bc4be786ea 0x32741b581791a77)))) (q (q (q (w 0x4942604d3d820e 0x34fe3068580824b 0x1b426a0c2d70b01 0x15fa642c6cd190a) (w 0xefc67d4d43879a 0x351e087813a9a8b 0x2c9a51cc5271471 0x72445e4d498a4e)) (q (w 0x3536262892e9a97 0x1a426a7c4d91255 0x28f445f4d518fbe 0x14342b74d53937a) (w 0x355e15b86729aab 0xef649f80150779 0x160a6acc2610c3d 0x1a7c27a4d5b8ae2))) (q (q (w 0x116c3694d5d8a76 0x43c62c4d5f88b2 0x358e12f861e9ac3 0x1afa6b2c2950cad) (w 0x3f41734d6786da 0x35ae50d86c29ad3 0x24aa6b6c3190d2d 0x344447b4d6f8bb6)) (q (w 0x341434189449a23 0x34c636c8d309ae3 0x24aa4eac6d913a9 0x34ba688c9cb1a22) (w 0x338a697c5af0392 0x24ac49d8ce3879a 0x183469788bd0b76 0x1a142d78949126e))))) (q (q (q (q (w 0x34443ef86910d06 0x25146878d05128a 0xf9449d4d119a0a 0x11ac2d785b7081a) (w 0x4ec2b3869100be 0x272c39f87b30fbe 0x24bc6a2810f0f52 0x141c28983bd098a)) (q (w 0xf346b8894909ee 0x23dc68889411256 0x34144a28d0d1266 0x170c6a58582877b) (w 0x19ec68986910b5e 0xf3434388db1a2a 0x23dc68889411256 0xef61de8d05128a))) (q (q (w 0xef406b8d351a99 0x25145ea88f71256 0x18dc33543bd9a0a 0x2f566a7883891ef) (w 0x117c36643bd877a 0x14a42b14d0588ba 0x34466af866e9a1b 0x344e2c18d230afd)) (q (w 0xe8a68ac1f30455 0x34be14a8d238f12 0x1ae269aca5105fd 0x351634c860d0db2) (w 0xbea6a5c6e70d2d 0x14a42574d4d83e6 0x17346a54d71877e 0x72407282de9ae7)))) (q (q (q (w 0x15062a08c269aeb 0x7a2613c3bf17b9 0x9640e84d778ea6 0x22f43068a069af3) (w 0x16dc2dd89411256 0xe4c17f4d7b8b5e 0x1bb46b78a629afb 0x309c49989410916)) (q (w 0x21f46be894d0a4e 0x3f4084862303ae 0x12cc25785930b2e 0x1a443ef89cb0f82) (w 0x1a144a489371af6 0x353c41c83bf0d06 0x1a1c46d82c3125e 0x1c5468b448b877a))) (q (q (w 0xb0c49782ff06c2 0x3f41de868711b6 0x25242b88a248e2b 0x170c34189371282) (w 0x1f7c34885af0b82 0x13444998aa91396 0x1c540f988bd1256 0x24ec49783bd077e)) (q (w 0x2a844a447158916 0x35f40fc893f0d06 0xb0c07e8715129a 0x24ec1de868711b6) (w 0x7e455047158916 0x2502531c3bd127e 0x16bc2e1892b144a 0xc0c5a28aa0984f)))))) (q (q (q (q (q (w 0x24dc2b88c27117a 0x1a4434186851292 0x1c5425989cb0fbe 0xb0c497893f077e) (w 0x122c49d868711b6 0x18ec5504715877a 0x298c4a685710b4e 0x1a143708949126e)) (q (w 0x200c34885af0d06 0x12cc4e58ab90fbe 0x24ec38a887d0212 0x24bc34388db0916) (w 0x353c41c893f077e 0x724553448b9846 0xd3448847158606 0x122e6908d0f0916))) (q (q (w 0x5d6288809302e9 0xaa2288c2770c85 0xa8433542a9853a 0x8b241ccab10c62) (w 0x742497c1ef0542 0x15fc12b8a63806e 0x19d4613c5811847 0x343e373860d0d72)) (q (w 0x8aa68bc35910b9 0x2a8416e822f04e6 0x353e2b88a2c9a43 0xb7a5bac47b16e9) (w 0x35be161830701ee 0x4400a80170fd9 0x3b43894d7b9092 0xe2c58547138932)))) (q (q (q (w 0x360608782e69aff 0xcbc1214d83939a 0x31da6c2c6b904be 0x2d5a63bc9a30022) (w 0x8a26c3c5af1512 0x1de03b81c30556 0x353a6c4c61b0b09 0x119c3204d4f8b96)) (q (w 0x11341f14d8b8506 0x363e29384b09b1b 0xa54405807f1129 0x27ac3704d918532) (w 0x229a6cac77f1b27 0x16ec2d988950e2a 0x36660f982f69b2f 0x2d826cdc4d71141))) (q (q (w 0x46c08b877d01de 0x3e43be4d9d8586 0x30f661e81369b3f 0x228a6d0c37d194d) (w 0x2f4c4544da3898e 0x6cc2ed85c9115e 0x1f044508bd38b5e 0x3e44a74da58fbe)) (q (w 0x366c34188b0929f 0x36a634288a69b4f 0x36ae6d3834d1165 0x366c45885dd1b51) (w 0x894036880a9b5b 0x29840f682870532 0x1c540768aa10efa 0x253c34288a70392))))) (q (q (q (q (w 0x366c45882c3115a 0xc0c6d388b30b5e 0x36b44578dab1136 0x22b436c8b769b57) (w 0x226c36e8cea9b5b 0x1fac3af8bbb052a 0x22b46d688af0d22 0x369c45985af0586)) (q (w 0x366c4588dab112a 0x35fc65588a899d7 0x22bc36c85cf06ae 0x1f045dd88a1052a) (w 0x1a443f587df0ebe 0x6cc67583011136 0x369c45985af115a 0x366c4588dab112a))) (q (q (w 0x1a446d28da89957 0x366c4588cab116a 0xa5c5dd4cab8b5e 0x32e40d2882e99d7) (w 0x33ac10a88af00ce 0x69c40581b10366 0x36a20d2c8ad0de2 0x3bc3be41a78e2a)) (q (w 0x253c3be40e581ca 0xbec0f880ed01df 0x8aa675c3030586 0x8aa6d2c1c70056) (w 0x36943be804b05ba 0x3341818cab05ea 0xbdc02b80ee9b4b 0xb0c67580cd1b4a)))) (q (q (q (w 0x1a0c45940ef8606 0x369613a822699d7 0x69a5b9c10916e5 0x3be6cd88b101de) (w 0x69e18182c3129d 0x2e5a4a7cd9d1b51 0x2fc336840d0afa 0xf6c457880b091a)) (q (w 0xa54149805f1142 0x1f045dd82150b2e 0x1a443f587df0ebe 0x15f644a81b10366) (w 0x2ce25cbc51d0961 0x9fc2be4b3983f2 0x9cc2be4dab84ea 0x22a46d582f704f6))) (q (q (w 0x229c1a6889b1672 0x1a0c34282df1166 0x32ac07782c316c6 0x229a2becd9b1162) (w 0x16ec2e088a91672 0x22c41618b630afa 0x3bc44a8cab1b36 0x36ae59c8da88afb)) (q (w 0x22c26cfc1f71b3d 0x367a6d6cd9b0d0a 0x367e5b3857d019a 0xd841be8c3d1135) (w 0x36744178d9f05ee 0x2d9c07e8dad114e 0x15f62be80d70586 0x165c02f83db00b9))))))))) (q (q (q (q (q (q (q (q (w 0x29c39f87c1027a 0x21cc07e87eb0fbe 0x6cc5b98c1d0d22 0xbfc07e8c1c987b) (w 0x7dc61e88b50722 0xb0c07c80ed0efa 0x20bc06b83011136 0x22c42dd857d060a)) (q (w 0x1df607788951b36 0xa5445786311b55 0x1a443f5875f1776 0x229c3188b38987b) (w 0x30f42e185c1115e 0x22c43be8c3d9152 0x3bc44a8cab1b36 0x1df62be83011136))) (q (q (w 0x228a3e6c78b0f99 0x1df63be8baf975e 0x103434283cd114d 0xf6c457880b091a) (w 0x165c14a829300be 0x1d7c3e08bbb042a 0x6c40d987eb0fbe 0x1a444508d9d9162)) (q (w 0x3bc44a8cab1b2e 0x15f4180889b0efa 0x226c61e8d9b1162 0x366c458857d0602) (w 0x15f607788951956 0x1df63418a251165 0xf2c24e8ac1002d 0x18342c0857f1826)))) (q (q (q (w 0x15c4655877c893b 0x16ec45485c1114e 0x22542e188af1142 0x28966cd88b101de) (w 0x2b060d1839f1135 0x22d44398b951145 0x228455a837f099e 0x2b0440582931136)) (q (w 0x270c1b080f30286 0x2eec3ef89eb0f12 0x1fac3af821500be 0x6cc6cd88b10d22) (w 0x3bc44a8a250362 0x183445344cf860a 0xc144a784ce9583 0x4da267cd9b1162))) (q (q (w 0x22b43d7494f81ae 0x1bb46754b958afa 0x12c429388a5187b 0x19b4339862d116a) (w 0x367445788a9091a 0x3f45ca889b052a 0xa1c3ef89cb1956 0x19c40588a11776)) (q (w 0x1d7c10a84cf105e 0x6c40d986910fd6 0x22c40778895144a 0x149c35e4d979b36) (w 0x188c3ef89eb114a 0x1234336862d116a 0x6cc10a80671016 0xa5445782870362))))) (q (q (q (q (w 0x22a43f5875f1776 0x2284348889b1b3a 0x133c4588a25105e 0x366c65580ef112a) (w 0x22bc2468673187a 0xa1c655889b052a 0x19c40588a11776 0x1d7c10a84cf105e)) (q (w 0x6c40d986910fd6 0x22c40778895144a 0x6946754c3d9b36 0x1b041b089c2834b) (w 0x22c434887df13d6 0x22d41808a251b36 0x6944528527156a 0x30f41808ab5116a))) (q (q (w 0x1a443f5875f1b2e 0x22c40778895144a 0x2b0445941a59b36 0x22bc560c6830d0a) (w 0x2e565ca889b052a 0x1fac3af8bbb034a 0x28946cd88b10d22 0x2eea0d2c0ef112a)) (q (w 0x1a443f5875f172a 0x22545128d9b1162 0x127437d4b9581de 0x18bc5aa84cb03fa) (w 0x12761f48571181a 0x1274265c5951151 0x1234339866d0c46 0x6cc44d8295115e)))) (q (q (q (w 0x22b43d78287115a 0x22546558d9b0586 0x36a4512857d01de 0x202c0d288a3172a) (w 0x133c41780671142 0x1d7c3e08bbb042a 0x6cc34887eb0fbe 0x22546cd88b10362)) (q (w 0x4f2077ca2501de 0xa545dd41a580ce 0x1f142ca449d8b86 0x142c35c44cf8eee) (w 0x289633f82de8afb 0x22845a880831a41 0x724456860d0b02 0x1c6638c822a96ab))) (q (q (w 0x2a045cac9cd1aa1 0x22a469588a6981b 0x16dc2de88a1187b 0x30f444a4cab8b5e) (w 0x33ae26888a0987b 0x2bd2690c5e10d2d 0x2e541744d2b839a 0x365e2d781b3172b)) (q (w 0x2efc45a8bd318a5 0x1dec3e08cf906c2 0x21cc34887eb0fbe 0x365c08781071146) (w 0x3bc44c85af1142 0x2f4e6cd88b1105e 0x33e44398361177d 0x2a22612c1b3184a)))))) (q (q (q (q (q (w 0x13dc25482d70cf6 0x17c206846b0ace 0xf3409b813b01ae 0x228467d88a707b6) (w 0x2f4c67588a50d0a 0x1de43dd8ab90e7a 0x20bc5d7810f05d2 0x3bc44c8d9b1162)) (q (w 0x15c43be4baf8366 0x2284454877d914e 0x1a442d785bb0b82 0x1f7c24e88af17a7) (w 0x1dde3bb89cd0e0a 0x1a445e985c3115d 0x365e3168b0a97a7 0xa4c3e8872300d1))) (q (q (w 0xf7410a8bbb0c56 0x1a62dd85950b2e 0x12744578d971152 0x1fac3ef875f0f82) (w 0x21cc5df88a317a6 0x2a041b0836b116a 0x225444d877719f2 0x2ebc099831b062e)) (q (w 0x6c400480050366 0x22646cd88b10466 0x6cc034477781de 0x8cc0d88009000a) (w 0x1f7c3e087eb0ebe 0x262358564800b 0x17a40048ac10cd1 0x165c31184ad1142)))) (q (q (q (w 0x1f7c3e081b30b2a 0x229a034c7e90f76 0x1a42d785b316aa 0x43c4178005112a) (w 0xdac4398bbf1146 0x19143bb8ceb114a 0x1dec1748361116a 0x22646cd88b10fd6)) (q (w 0x229a002c1b301de 0x2b0444a88a1140e 0x1a445e985af0b66 0xd3444d800500d3) (w 0x33e2002cd9b1162 0x22c4002806919fa 0x1607788991b36 0x16bc342877d1141))) (q (q (w 0x27343ef81b18d22 0x22a46cb836119f2 0x366c45888b5000a 0x22c2002c0ef1132) (w 0x2a02119cd9b0362 0xd3444d477d8366 0x1fac3bd877d140f 0x1407788990466)) (q (w 0x27343ef80688467 0x22a41a6889b0efa 0x3bc44c80050466 0x2282002cd9b1162) (w 0x170c2db85bd187a 0x22bc34885af0467 0x1df66cd88b1000a 0x229c04181c90e31))))) (q (q (q (q (w 0x16f445088951152 0x22b42d785c30b6e 0x22bc3bb8d9b1162 0x12745034719800a) (w 0x1fac3af8005115e 0x12766cd88b10efa 0x202c0f680e513bd 0xa1c6c88299044a)) (q (w 0x1ddc4568aa114c2 0xba407e8005115e 0x229c0e487190366 0x21cc24e88951b5a) (w 0x1fac3bd8cf906d6 0x22646cd88b10efa 0x228a072ca0701de 0xba445a810f184a))) (q (q (w 0x1a4238cc1b31502 0x1c644e687df1956 0xd3444d849d112a 0x3bc44c80e5105e) (w 0x366c4588005115e 0x39614c8a60800b 0x6cc54c85271b45 0x33ac45280ef1132)) (q (w 0x18ec265449d86da 0xcea265c1b30c46 0x159c25684e309fe 0x165c071864b0aca) (w 0xa140f788a90b2a 0x21cc1b080a10996 0x202c4de839f05d2 0x1dec3e087bb112a)))) (q (q (q (w 0xa1c14a82990f12 0x29843f587df0fd2 0x1aec36b88b10d22 0xcee455889d0366) (w 0x215419d8a851169 0xd3444d8aa106b2 0x3bc44c88ad0366 0xcee0028ceb114a)) (q (w 0x22c444d8c0d1169 0x22bc37386ef0db2 0x3bc44c81b30676 0x6c4454433b800a) (w 0x33ac45886ff00d2 0x127444c4069800a 0x27343ef806901de 0x22641cd81b31502))) (q (q (w 0x22c2034c8b501de 0x1b6436b88af0466 0x16bc1a6889b00d2 0x1b4a002c0050676) (w 0x1b7c34b40698a3a 0x6c63718d6c81df 0x1f920d9c1ef18a9 0x8ce1a487af06f6)) (q (w 0x160028da71165 0xcee2d3845f07e5 0x28b224ec3cd0951 0xfac2d444cb8676) (w 0x1dde34388b08e33 0xbba29cc3db0a71 0xb2417b477d8c5a 0x111c130861c8fcb))))))) (q (q (q (q (q (q (w 0x1ac3918bb49017 0x20be2528ce48e47 0x43c42acd031b1d 0x225614f8b2490e7) (w 0xdcc1cf489980fe 0x227621685029137 0x1dda450c5270ac5 0x1600288971b36)) (q (w 0x12c23bbc3811989 0x149c17e889781fa 0x229636f8cd89147 0x19ca3bec5cd0ef9) (w 0x2c9a243c613090e 0x111c6ac47c38f86 0x22a61838b7a914f 0x2712455c6d91b2d))) (q (q (w 0x16cc2cb48ad8606 0x22c62d98594915f 0x5d2459c5d1125d 0xc6c6ba4175833e) (w 0x6ce2e881b2916b 0x24e2497c5b117b9 0x361c5c549398d32 0x93e006824e938b)) (q (w 0x8ca08fc5f3023d 0x1b9463742338dca 0x20e62e8883893bf 0x15662ac84210ab5) (w 0x2ec22adc2c71169 0x1cc12748b58b6a 0x281e2ec8d0e849f 0x2a162dd85c1130d)))) (q (q (q (w 0x2b0646880811049 0x2c964688073128d 0x2d5600280dd17b5 0x8525bdcb4d1181) (w 0x2a5a5d7c1dd00c2 0xc4434b4bb18db6 0x185415986729777 0x2efe0ed82e88567)) (q (w 0x12ca5e9c5e71a95 0x179c5dd4bdb8206 0x30364c58c1697bb 0x303260bc6990d01) (w 0x2e1a282c5050a1e 0x2a5c31a825f1b0a 0x1ae43098c0d0a76 0x1a644c585410a0a))) (q (q (w 0x143e08184b08a0b 0x14ee03881f10455 0x29242a0c3fb0951 0x30f608882e8984b) (w 0x129401c8445012d 0x31565d089b6812f 0x31543448ba1131d 0x1a0c4d34c6f869a)) (q (w 0xe42ee88a69957 0x31bc1eb8b110b0a 0x71c5a8834d09b6 0xe618b80f300f6) (w 0x10941e0851b0951 0xf642544ceb8832 0x14bc294897499f3 0x220429388928a5f))))) (q (q (q (q (w 0x136c637452f8a5e 0x2e6e5cd895c98df 0xaa467eccab1669 0x33ac02b8225053a) (w 0x156c0e482df0cfe 0xc5c079814118de 0xcf41a684db0072 0x33f43d74d0f8696)) (q (w 0x50c1d9822503da 0xb7c33f8ceb00e2 0xc5c079855b0392 0xd2c1a684db0072) (w 0x16aa01ccc6f1a1e 0x140441343178c76 0x18ec36a4c6f9012 0x33f608984b099d7))) (q (q (w 0x262c687c685134d 0x285e50b84b49ab3 0x12c26b6c68512ed 0x361e0898d758a6e) (w 0x25ca6c8c6831305 0x17e45984d978d06 0x11cc4ae4b318b5a 0x4400b87fc9b37)) (q (w 0x2a5a3fec821002a 0xc2417e4d9d8dae 0x92c08f4d9f86fe 0x2c9a6d1c6510cae) (w 0x14c435e4a1b9436 0x35d60848d748a63 0x14ce08485330961 0x426d3c79107c5)))) (q (q (q (w 0x2fe223fc48908fe 0x19ec25444898db6 0x36ae084813a9b53 0x36b62b2842d0ac5) (w 0x1c0a545c0051515 0x143834703800a 0x1c4600287108e0f 0x1c3a384c0050e11)) (q (w 0x143b2470f800a 0x1d9e00287668ecb 0x8d23b1c0050ec5 0x1461d4235800a) (w 0x29160028a449877 0x104a616c0051859 0x140054413800a 0x16002810a8017))) (q (q (w 0x19ca085c4e70aad 0x36c61438daf88d6 0x2f726d9cb2d03a9 0x16cc4814db58dce) (w 0x1cc43d64db79202 0x25a23d6c89d0e63 0x34a64a889671a52 0x169a6dcc9d905f5)) (q (w 0x36ee2b881f30b96 0x1b1631285b10d89 0x36f603587030e3d 0x5c00880150fdd) (w 0x1c4420a4dbf92fa 0xe8c1b18c2c9b83 0x141c6bd4dc3873e 0x33066608cc49b8b)))))) (q (q (q (q (q (w 0x371e116802d044d 0x16aa6e4c6790d71 0xc145b34dcb95c6 0x8dc11e835c9b9b) (w 0x7d41f885a89b9f 0x149428f87969ba3 0x37561c586d49ba7 0xdac1738a3d1379)) (q (w 0x375e07c84a8947b 0x269a6ecc52f0d81 0x13c1f94ddb8d0e 0x377e2e285a69bbb) (w 0x26aa6f0c5cb0b01 0x16c2d24de38d06 0x17ec2fc8de58b4e 0x1e5c3c583e29bcf))) (q (q (w 0x4961f881248f17 0x350a6f4c68711d5 0x23aa6f5c5fb0bee 0x1a0c34389ab069a) (w 0x10bc5f884749bdb 0x195c29885270a6a 0x17c43128b6b0962 0xf6c6664475927e)) (q (w 0xbdc66182f896d7 0x2f9466182f697e3 0x178c6f54cc38586 0x37be56789a6999b) (w 0x17f46544df19bda 0x32aa654c2c30bf6 0x43c3b94cab959e 0x369e3888da69be7)))) (q (q (q (w 0x16b417f83db15f5 0x37d61618de895f7 0x10746f586851819 0x1ae220ec4270846) (w 0x15fa6f5c5f70bfa 0x16126fbc58114c6 0x4442584df987ae 0x1bcc24786689bf7)) (q (w 0x17dc2fc821d12fa 0xfa44ad46f38bf6 0x1a142bf898a87d3 0x17dc21183f307f6) (w 0x1bcc4d383e90bf6 0x37c411d82bd057e 0x222a1f4c23f1bce 0x147429486d50726))) (q (q (w 0x56a379c5f90bfa 0x56e0c381890316 0x37f62fd85f90b49 0x12d2640c10f1901) (w 0x37f2681c5271a06 0x2e1434843e987d2 0xb0c1828b3a9bfb 0x37fe342898a9677)) (q (w 0xfa42e685c51ab1 0x37c411f823b057e 0x17542e58d5887d3 0x28d42c04e0187d2) (w 0x17dc120823f1316 0x31843f54a358bf6 0x1a1451a88ea98c3 0x269c701c3e90d0e))))) (q (q (q (q (w 0x25f42fc8e01043a 0x172c6ff421d8bf6 0xfca700c3e91c06 0x379c2d284cd09ba) (w 0x17e470089a70baa 0x8741f485fb0846 0xae44ed89a2843b 0x27ac10e89971042)) (q (w 0x272c14384748573 0x8744cb85b713d6 0x11d61b48a4487d3 0x1fac3bd81db1501) (w 0x137607e8d8e899b 0x17ee567841d134d 0x256a0adc36102b5 0xa1c52845fb8bf6))) (q (q (w 0x12ca528cdf11242 0x2fca540c3df022a 0x158c6d684f91946 0x265c49f85f10aca) (w 0x1e245284ca3843a 0x1b3a6f3c6910fd6 0x379e6f385f90bfa 0x256c59e85db1ab1)) (q (w 0x8ec10482bf0c8a 0x38062fd8df1047e 0x379e2fd85af1bcd 0x269c701c5eb12b5) (w 0x17ec70088cd1bce 0x17ac2f18d589bcf 0x379c33382bf12b6 0x17ec6f8823f0476)))) (q (q (q (w 0xafc3228b3c8bd7 0x17ec11f8df10476 0x37f2333c5fb1c06 0xdb42fd85af050e) (w 0x199c4d385eb135e 0x37fa59ecdf11242 0x32a44754d598bb6 0x269c59e89070d0e)) (q (w 0x13444be4b3d8cce 0x3f4258895b0a4e 0x1fac3c482871a6a 0x25b434887df1396) (w 0x269c2fd85af167a 0x26bc6f889210cce 0xae43ef4ca98bd6 0xb0405882bf0d22))) (q (q (w 0x17ec2d7823b047e 0x26bc33389a71be2 0x241c1b682b98bd6 0x24842f589af1952) (w 0x17746ff4de79be2 0x199c4d385fb1c03 0x13343484de79bce 0x241c6f388cd1c07)) (q (w 0x265c2fd85af1952 0x248433389a7043a 0x32a62f589af1be2 0x1a442668df5120d) (w 0x265c2fd85af119a 0x248433389a7043a 0x32a42f589af1be2 0x269c2fd8e01099b)))))))) (q (q (q (q (q (q (q (w 0x32c44834ca98cce 0x2c41b0836d07d2 0x32a44d182c10572 0x1a443ef87e70fae) (w 0x269c2d7823f0476 0x26bc6f889210cce 0x88c59e896d0bd6 0x80a111c5fb099a)) (q (w 0x2f5a10fc04d043e 0x149c548888b02b6 0x1aec268897d0aaa 0xa1c21384230482) (w 0x37c4490823b057a 0x80c02980570026 0x88c4ad84c512da 0x1a443f58789047e))) (q (q (w 0x8744cb88cd0b76 0x1b6465189aa80af 0x17f43798a510d9e 0x1fac3c486450bf2) (w 0x1fa43dd87df0f82 0x13444ad415b8d22 0x9040ad897c8483 0x80415f8057135e)) (q (w 0x2c44cb88cd0b76 0x25b411d8df1057a 0x874111895b098a 0x10744ad4057847e) (w 0x37bc11180570442 0x56e53c8d8080af 0x43c1b688f90d85 0x164454c42018a4e)))) (q (q (q (w 0xdb410085271a06 0x319c1d1421d821e 0x88e2938c8e8443 0x8ee30186011489) (w 0x276a120ca8f164d 0x1541fa42b994b6 0xb065678dda857b 0x7421f4cdf11241)) (q (w 0xc046614423806a 0x13363878c2c884f 0x6e60dc828d0431 0x1264165811d1639) (w 0x7741ef88ae8aab 0x15c6ac866c83bb 0x268c4ad85f70bf2 0x104a2f5cacf134e))) (q (q (w 0x4f402180230866 0x19c05b80b9042e 0x2084271852b0526 0x11ac24685670aca) (w 0x1d7c39787bb0bd6 0x1a443f587e90e7e 0x26bc466893f0be2 0x1bb44be83e90db2)) (q (w 0x269c4d18cab1356 0x8e4ad8849159e 0x256c01185af0839 0x269a011cacf134e) (w 0x20841498acf14c2 0x19ac2d788cd091e 0x17e4011866f07d2 0x10e4d180570bee))))) (q (q (q (q (w 0x1eec2b384f71bd5 0x10c4be86910fd2 0x19ac33785af08d6 0x15c2fb85f90046) (w 0x26ac56789a71346 0x2b3c68740239956 0x177451a8de88087 0x10c56789a71316)) (q (w 0x12ba011c0231346 0x170c5304043889a 0xa5456789a700af 0x15f21f4c023119a) (w 0x10762fb85fd0de2 0x378a247c0650e1d 0x269c1f48921083a 0x2ed21f4c97d159e))) (q (q (w 0x13144ad441d8ece 0x23aa295c52712da 0x37ac37f8b350582 0x191411f856309ee) (w 0x1fa43dd855d0d76 0x269c01185c30d22 0xfa429589ab159e 0x2b3c4d38683119a)) (q (w 0xb060878bbe847f 0x2b3c4d380571199 0x331449040578046 0x8fc4d785f900ae) (w 0x2b3c4d38de306c2 0x159427c8bb480af 0x434388423f8ac6 0x37b449043e98206)))) (q (q (q (w 0x1fac3c483a10a57 0x233401185c30d22 0x15e56789a700ae 0x233402b82950a55) (w 0x8e56789a70046 0x12ba02bc42f0c15 0xc0c4e1452b87b6 0x17ae02c83f28afb)) (q (w 0x19422f8cbb50ac9 0x37fa2fbc6570496 0x269c4ad8023199a 0x2d1c3484023959e) (w 0x17ee18483ba8bf3 0x17f6087803f05d1 0x1d92300c361073d 0x17ea301c37106ce))) (q (q (w 0x136401145fb86fe 0x27ac593402392b6 0x1a44333c7df0c17 0x1a61b080688de7) (w 0x1a42410c1150e11 0x43409c48499296 0x1514244413980c2 0x1c441ef84b28913)) (q (w 0x14144c9488b87d2 0x1af2282c9771322 0xfda457c4af08a6 0x10340618461013e) (w 0x23ae6c684ae919b 0x345a483c3931155 0x19c10c4921869a 0x252e1468762927f)))))) (q (q (q (q (q (w 0x2e0a4adc2c31af9 0x25b648688910602 0xbaa4bec34d1321 0x258a4c5c6bf0b22) (w 0x122647d887f0912 0x265e47d8b8d10fd 0x24324d1ca131065 0x16a24d3c9bb156a)) (q (w 0x2af417c49ab83fa 0xddc1be8242935f 0x862509c02305f2 0xb42013c01f004e) (w 0x27c02e41b7836e 0x17143168b80813f 0x29460118d7e946b 0x161a1c5c0230715))) (q (q (w 0x1d8a547c60d0bb6 0x1612548c36506de 0x9bc04e4acf8d6e 0x9be60288e8813b) (w 0x249a58ec32d02cd 0x35144764a119422 0x2cd647988e511e2 0x2e1c54b832f148d)) (q (w 0x291e0118a8f04ae 0x246259ecbf91119 0x35e25a3c6ed0dde 0x2f8a5c1c5850062) (w 0x1c7443d4b8d8702 0x2efe34c86dd11ea 0x319e47a8bf910f5 0x323e2b8862d1bbd)))) (q (q (q (w 0x1662651c3810da1 0x1a646514ca983b6 0x32ae47988d711b2 0x32aa658c6750afd) (w 0x32ae47988d90dba 0x15fa5d8c63b1761 0x4441734cc38b8a 0x340e30c81d0999b)) (q (w 0x23b4661c5711985 0x343e47288e713e6 0x90a1bdc02306f5 0x8c1bc42438046) (w 0x2056011881486f3 0xd0a558c0231561 0x8c54e43438046 0x1ebe01187ae953b))) (q (q (w 0x54a19fc023067d 0x8c09841538046 0x2df60118b7c8263 0x2e4a550c0231541) (w 0x8c1cc4b938046 0x2dde0118b768733 0x250a5b8c02316e1 0x8c00849438046)) (q (w 0xabe01182ae8023 0x5a00ac0230029 0x8c61a40178046 0x275601189d4986b) (w 0x311a5bcc02316f1 0x8c62b4c478046 0x277e01189de98af 0x325a158c0230561))))) (q (q (q (q (w 0x8c1194c978046 0x32e60118cb88467 0x3612679c02319e5 0x8c1544d178046) (w 0x20e601188388553 0x375223fc02308fd 0x8c6e54d598046 0x2b8e0118ae29af3)) (q (w 0x23ca011c0231981 0x2f1643b88d9178a 0xbf2660c0110fe9 0xa5432c4d7f8246) (w 0x372e1b487649b0b 0x375600880170fb1 0x7e415386311681 0x376e00b879c9683))) (q (q (w 0x4400b80150fb9 0x6540c688088fbb 0x17746654809979e 0x546604bcf8392) (w 0x17741134cc1802e 0x71430885869bbf 0xd041544de38bba 0x1b7443b8a4b1bcf)) (q (w 0x5c3c74a4b863e 0xaa41dd4de98022 0x2df41548ba89bd7 0x32545c94ba98682) (w 0x37be1ca8d069bdb 0xe541214df19542 0x37fe1c586d09beb 0x356a665c5e31995)))) (q (q (q (w 0x546ed4d5b8b96 0x4743c94ddb8022 0x18342c34e018246 0xe543694e058bba) (w 0x291e36c8a469c0f 0x356a675c39519d5 0xe2c6534e098392 0x293608d8a4c994f)) (q (w 0x382e15082ad0485 0x5a706c1091a01 0xe241214d5d9aba 0x379c2fd4389871e) (w 0x268e4d188368bf7 0xfda6f3c9a711e1 0x118c2ab4d059a0a 0x2f7a707cbad1616))) (q (q (w 0x19ba708c54b0aa6 0xd145508e0b0c6a 0x1a6430986b90872 0x7b4053805c9c27) (w 0x5c00a801880bb 0x152c2a980198022 0x384e36c8e1313aa 0x24c062829f1561)) (q (w 0x7246654e15890a 0x385e21d840c9997 0x353270cc2cb0fe9 0xab43354e1b8596) (w 0x37a270ec5d10c5a 0x546ea4de9802a 0x387e1bb82429bab 0x28b2710c2c31a99))))))) (q (q (q (q (q (q (w 0x175c711cd4d0cfa 0x333413481e69c4b 0x4743cd4269987a 0x7ac1c782fd0246) (w 0x35fa666c8ad1542 0xe2452c4d7f83e2 0x8b2713c3571542 0x6642fd4e299c16)) (q (w 0xaa411745fb8de2 0x38ae0e4833d0bc6 0xd441a082a90261 0x387e1be8e1e8263) (w 0x38b608e81230fdd 0x35fc52c811d0fd9 0x22b45b48aa10712 0x38be41682c3109e))) (q (q (w 0x36ea718c38f14b1 0x16aa719cd4f166e 0xb247144e358cba 0x7cc7128d4d07fe) (w 0x11f42b74e258bd2 0x5441214e298dda 0xe3c68441518712 0x342651685a7166e)) (q (w 0x32c2711c5d11c45 0x38de65b85dd0c1a 0x38e6427884b1086 0x38ee6e381d5044d) (w 0x251a71ec0710f31 0x16a271fc123023a 0x345a19dc5d50676 0x1ee432b4e418722)))) (q (q (q (w 0x390e294888e8caf 0xe62722c10d0e1d 0x284e1618b691426 0x36861618da10f5d) (w 0x3894723cddd0459 0x2cdc22f8243055a 0x17544ec8a2d0502 0xbec164867d05fa)) (q (w 0x38961228a44855b 0x2bd2724c5d50d2d 0x18c42d34e4b838a 0x33ac31d8c5a9c9b) (w 0x33ea62dc1ef0bae 0x43c09b47178e2e 0x39462a18e289c9f 0xa84729c6370cdd))) (q (q (w 0x217a72acaa10d6e 0x2b044af4e578a96 0x396e3768cb69cb3 0x397630685dd0b01) (w 0x8ac11782731541 0x72404185e31cbf 0x175431d82ee9cc3 0x39963848dd29cc7)) (q (w 0x397a733c7890fb5 0x1b5c52f4e5f8392 0x22cc1ff81b294bf 0x11b41ee8a929cd3) (w 0x1bac34b4a938a4a 0x332c49e83c09cd7 0x332e00681d4927b 0x39b642c835311b1))))) (q (q (q (q (w 0x1b526d5c73f1b55 0x217c2a98e6f8c7e 0xf1a738c67f15d6 0x397c72e807b00e2) (w 0x1c60e4855b0bba 0x39ce30783cb0b0d 0x395a73ac5711cb9 0x9e43694e578aa6)) (q (w 0x2a847058635045a 0x391a73bc31b068a 0xb244ec845f1c16 0x388e0f98d4d1c46) (w 0x287a73cc6230b55 0x1b5229ac53507ba 0x161a50fc1871b16 0x39ee2f181cb07a2))) (q (q (w 0x276273ec1f30675 0x7cc6a682fd0d8e 0x28be51783a29cff 0xd3c1e14e818ace) (w 0x3a0e2ea8e7e869f 0xba223ac36308e9 0x48c3ce4e8583ae 0xb2c4a34e87823a)) (q (w 0x3a2e23985669d13 0xea615483a90fc9 0x1032746c38f05fd 0x374a747c05f07b6) (w 0xf746e04e918ea6 0x19f42d64dc187be 0x39e61ed8e789d27 0x90a74ac2990741)))) (q (q (q (w 0x2602155c2ab053e 0x249450786f10a4e 0xa646634e978d4e 0x372e1b18dca998f) (w 0x3a6631d83951615 0xd441a083791bd5 0x393412141938326 0xe2417f867d0592)) (q (w 0xf2c65886b89bd7 0x2fe44dc4cb18c2e 0x14a4447851d0a4e 0xa6432b8adc9d37) (w 0x6cc5584e9d88e6 0x3a8608481369d3f 0x3a8e2a585531ba9 0x1ee632887b90ac9))) (q (q (w 0x86255dcabb0961 0xf6c5194ea5850e 0x28ce2d385a503ae 0x2eb2753c35106f5) (w 0x3aa634c86cf08c6 0x2b74755c4ed0349 0xeec1a082ae9d5b 0x1032757c37f032a)) (q (w 0xe545504eb188f6 0x11b42094eb3975a 0x3ade13e86409d6b 0x225275cc1f91bd5) (w 0xd345314ebb8102 0x3af62bf858106a2 0x298a75fc25703a1 0x18342bf858106a2)))))) (q (q (q (q (q (w 0x2df2531c5c90ae2 0xdec760ccc50c76 0xa0c5434ec386a2 0x3b1e13985aa9d8b) (w 0x340e2bf8d030b05 0x3b261e881cf0b05 0x1584323c6470d79 0x272c55c87b31006)) (q (w 0x3b2e311866a8ac3 0x23025abcb57197d 0xaa41164cbf9716 0x3b3e31d85a69d9b) (w 0x3b4647685c3116d 0x89a73ac1c91ce9 0x72472582a915c6 0x2662769c571067a))) (q (q (w 0x356a76ac8c90b86 0x223a1e8c3d10396 0x387c17b4d5b8212 0x90c76285a89daf) (w 0x3b1616482ed13b2 0x1e62267c4cf05d1 0x3b6600b8011002a 0x38ee18481eb1c75)) (q (w 0x21da3b6c76d05a1 0x16dc4c345fb8bf6 0x15c46134edb931a 0x246c491891d0c1a) (w 0x8242e085c30b76 0x185470e4c278b5e 0x90c5718ece9c3b 0x2ab61e58aac9d9f)))) (q (q (q (w 0x19a433583f91d8d 0x15c42bf8aa10c62 0x16bc2dd8915123a 0x27d473043f98c1a) (w 0x19b24fac8bb106e 0xe341214ec78542 0x17342e7895e9dbb 0x346e3178d1a9dbf)) (q (w 0x3934770c2730cd5 0x159475587fc9dc7 0x1ff62358479091a 0x2ac41ad863514a1) (w 0x3b9631b86689d57 0x2fe2770c27d1dc1 0x75c73c4ee79cae 0xe361c68df49cf3))) (q (q (w 0x19d434e8c2f0485 0x33762e28cdc9beb 0x2c2a774c63b14a1 0xe2440a46418c82) (w 0xe2433e8ec49dd7 0x14a459e4ec59dd6 0x154c63b4b3d8a3a 0x1ae2776cbf90a96)) (q (w 0x3b62777c6170a32 0x37a2778c54b0aa6 0x19d46fb4ef38a96 0x1d9c2f84df78d72) (w 0x3bd6030813a8be3 0x190277bc43b1261 0xcbc1ae46419d52 0x3bde77b86b89df3))))) (q (q (q (q (w 0x2bd277dc1f91d19 0x95c2c24af584ae 0x17d43e98bb89dfb 0x3bfe6c187348fa7) (w 0x2a42780c63b1671 0xdbe1b5836f1aee 0x146424280930891 0xe8a28cc6170796)) (q (w 0xcc5e34a319462 0x87e139821e8067 0x3882526c30f1499 0x176c7394a918606) (w 0x14ee187853a978f 0x39aa243c6ed090d 0x173c68d4d778632 0x343e3538d0e9a37))) (q (q (w 0x36826d3c3bf1b4d 0xc547154da1862a 0x38ae1888e829c43 0x64a730c31b1cc1) (w 0xc245d44193863e 0x1c618d80709753 0x1e2a735c6d91d55 0xd34666478b877e)) (q (w 0x38be1818e2e999b 0x8ea1d4c3b70751 0xefc6e0423b8be6 0x17ce2e58ed2876f) (w 0x26ba04bc4a7012d 0x1c13449af8cf2 0x9a60408e14800f 0x309a6e0c5d11c45)))) (q (q (q (w 0x19e473843f987f2 0x2a2e2fa8a8a984f 0x4c2666c3031999 0xc542f941318de2) (w 0x342e0848d0a8be7 0x2972613c395184d 0x35cc4da895d0ba6 0x2eb45d88d169c2b)) (q (w 0x17962f28d4a9763 0x10326bdc54b1af5 0x7cc6844e2387ce 0x39c633c82fe9a13) (w 0x353c6e0845f0bd5 0x176c51145eb9b76 0x189c3128da69ce7 0xe245ad81508c4f))) (q (q (w 0x2d6e3e6862882a3 0x32e2741c7730e69 0x17c2064cb98616 0x34c45504eab8276) (w 0x395c7034d3190fe 0x2c8474a4e078686 0xe547374b2188e6 0x374c5154e6f8aa6)) (q (w 0x1c2438887911b1a 0x171c31c82ee9b1b 0x273463f42ef8ae2 0xe846c1877e98ff) (w 0x3b4e2fe813a9d2b 0x1dfc3c189cd0e72 0x3aee2468eba9e07 0x2a8470581eb0459)))))))))) (q (q (q (q (q (q (w 0xa2c3b34f05868a 0x16cc4644f078522 0x25e2542ca85118e 0x233a784c8c50b76) (w 0x25fa785c5b70b76 0x267a786c8c50b86 0x21d2787c8d50b76 0x1b0a788c88d0b86)) (q (w 0x149c5548c611cf2 0x31863ef89eb1396 0xbe273cc52b0b51 0x308c66e4f138cfa) (w 0x38741c54c238ae2 0x13d270ec6d91156 0x16cc4cf4f1582ae 0x16cc4734f179326))) (q (q (w 0xd843614f1991ca 0x16ac33e862305fe 0x12c41ed80fd0b52 0x149c4e589eb1552) (w 0x1bb430688389e37 0x3c7e09187b09e3b 0x3c8642185b31089 0x3c8e04188b31541)) (q (w 0x3c964aa85b312ad 0x18c44598ddd1af1 0x441e348b3847a 0x3b6a6bcc015002e) (w 0xb247674b9d973a 0x7cc1c582f70cfa 0x3c9e1408e329db7 0x3ca647685b711cd)))) (q (q (q (w 0x2a840f58da505ed 0x369618182c30392 0x3cae4ae85b712ad 0x23bc796c68d131d) (w 0x3a8408489e09e5f 0x3cbe26b8f2e9e63 0x254a53eca7d11bd 0x3cd64af8f3389a6)) (q (w 0x2ac279bc68d12ed 0x220c40d88631682 0x3cbe7978a7c9683 0x2a924f0c9e1026d) (w 0x1a344c94aa5976a 0x3cee08189e09e73 0x12c2475c78d11d5 0x2a5279ec8eb021a))) (q (q (w 0xe8451d877f0c4e 0x4743fa46278a4e 0x1dc40db4f3f8246 0x1c3c35e8603100a) (w 0xa542938f3b1476 0x17c27a0c06500c2 0x27ac3df81b70a62 0x1cdc39a873f14a6)) (q (w 0x28ec09e836706e2 0x281a2f8c5271e82 0x17c2417c60d105e 0x6d455745f1852a) (w 0x294c5fc82d11de2 0xe8c084878110fe 0x17c44b186d70972 0xa5447d892b12b2))))) (q (q (q (q (w 0x188c26b882f12ba 0x20be2e3857119de 0x20bc557c4d71e69 0x125c42f482f9e5e) (w 0xf9434e8f35956e 0x2ab459c85a50486 0xf342bf8a8904b6 0x90a7a0c5c90ae2)) (q (w 0x1a647808d1d1e6a 0x3d0431185f11372 0x15fc12d860d1362 0x172455683cd1512) (w 0x257c4a289a50ae2 0x13444af45f19216 0x17c47a1c9811e6b 0x37a22f8cf2f105e))) (q (q (w 0x2342417c5070a26 0x27dc2f88f2f95ae 0x195c2b245f19406 0x27e037809e8caf) (w 0x2f12501c3811d51 0x3d1628e85270a52 0x24627a3c4d714f9 0x1a5c26988ff061a)) (q (w 0x4da37bc6a70dee 0x3d2e2b28f4989da 0x31ca7a6c5290212 0xc3447d4f4f8a4e) (w 0x135c4fc86eb0d2e 0x3d1e2f88f470b8e 0x26c47968a6309bd 0x298e2ae88ef0956)))) (q (q (q (w 0x103405e8283166d 0xc450c856508d6 0x2a246818623005a 0x15c42e483cd1e82) (w 0xebc40a4a199372 0x96c0ca8b2f1c3e 0x2a2450c8d030afe 0x20944af85c9079a)) (q (w 0x3cb42b88ec31d5a 0x213446888ef0956 0x298e53186451d36 0x15fc12d8b2f1029) (w 0xee40ca83ab1a06 0x28642e483cd1512 0x12ac4af8f2d0ae2 0x3ab441286dd11de))) (q (q (w 0x1bbc4d888d11d2e 0x17c4492890b14c6 0x26021dccf47109a 0xee47a145f189a2) (w 0x2cf44da43b99e8e 0x26be29389ae9433 0x3f4159c2b31dd5 0x1cfc0d28137101e)) (q (w 0x149c45087fd0f7e 0x141c27b890711e6 0x1a1c47685cf0a26 0x3a842768d0c8ffb) (w 0x21dc3fe88de94c7 0x1ff634384f714c6 0x203c07e848d0565 0xace2e781a5026e)))))) (q (q (q (w 0x159414389f31b5d 0x1e1c3df83a30d0a 0x149c159873d0e7e 0x173c353890711e6) (w 0x2cd2159c68711da 0x4f2531cb730d0a 0xacc43b445588aa 0x1a1c3fe88df14c6)) (q (w 0x18645d342b38d4e 0x298e14a8a608ffb 0xace1598b3d8b86 0xacc6d7c68711ad) (w 0x3a5e12f89e88567 0xe6c19482b319a5 0x2362159c3b90d1e 0xf3446f4ead8d0e))) (q (q (w 0x1a143438ba71a1e 0x23ca7a0c5891a1f 0x2aa27a3c6871d86 0x149c2b2846d1b4e) (w 0x1940818f471ea3 0x1eec09c813d026e 0x1f7c3f4873f1396 0x3d042e186910fd6)) (w 0xf418b12 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,421967749342159459622661945971799740268548),(3,93702598165064096694992915),(4,193528073035870),(5,19949194611137382822494212),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,981897982155915292),(17,1148557009375207614),(19,10920940892388331790341),(20,515044718053547161499015979150),(25,108313439338637),(28,1008912431551160473),(33,1540282755446349903),(43,13429788191944442781740),(46,59848285192545700758487175),(52,1153061708312076351),(56,9335137994713458876569),(58,62870046267194771252543621),(59,8560068465856640852101),(70,62871559003799854209179781),(72,62870636653085369849487502),(75,66799497952345728448790661),(78,9961593115210722435078),(79,60755828093973264396853383),(101,1878015339741216787),(106,968373436358566035),(113,13209454081026391023695),(114,544997684298653713),(116,9150490364359119806584),(119,1148554810352271544),(128,1396149973036507155),(133,8265145769249180598430),(143,307042076661112988414421516332),(146,8523395679382683246727),(150,963870386419859607),(152,9335065917328412975263),(156,10330568516986596392967),(168,549700692145356836058130727057),(169,68009604521225754697244822),(173,391848905870336025),(174,981886983952621719),(186,8301958157414907936913),(191,67405731727066671241920652),(201,9445872482559229943961),(210,1261030437329993745),(211,100617462030469),(216,1148554809747972277),(217,1085494517078286505),(219,1387137825308483604),(220,89464348029149190027550728),(223,10773348923201055662084),(238,108203325431501441642864647),(240,1396172513696210991),(242,10846928735012546469894),(243,10847144907794660253702),(244,10847144912193109417990),(255,70126220951332925597876358),(256,38387453493357689371549721),(270,38387195238940657437827097),(271,126455716831369),(272,436900847075991600),(273,4685981958111478120535),(281,9408924951217289207968),(282,1751958533056086060),(285,279807395833728110513388732462),(287,1010265462141191375150966882370),(288,4685981958111276752966),(289,12483674284),(295,69823878703367138647023751),(298,75566055071195379098968221),(307,1720444882952527919),(308,76472122161011960789049489),(311,68176902094900),(327,175926222888977),(340,106115355779241),(341,102266461036689),(342,5152348603290450525030832210755734),(343,106115355779217),(344,132504104681649),(345,2854839789552353379853495964868778072752726036),(348,4685981958109330391088),(350,1035941177416278159),(352,11437445244293988294681),(369,2398355982998929981462),(375,1148554809681158351),(395,9408884439712303276198),(412,124258908332187),(413,616563963369094323334083297414),(415,12953436317),(417,12148129949),(423,7342632904285098229892),(439,262474118335261271873208705030),(444,106115691282591),(445,140200686117036),(449,16711581748),(450,3468379737509561810952),(452,105015642783903),(453,140200551833772),(454,140200551743647),(459,633902378470167539338148495518),(460,76773873924016205959708820),(462,27649384496),(468,9482495749231985631398),(474,1148548761762881695),(475,262474421489161483201370275844),(476,5132021612429883136225857138769940),(478,1491011),(480,108311694327940),(481,109411205955716),(482,116008275722372),(483,124804368744580),(488,1040457421494231173),(492,1026932878649892996),(496,1468220762757849127),(497,1468229558850871302),(500,15089828501747556081668),(505,963883583378350214),(506,1035941177416278150),(507,1035945575865442438),(508,5192923329040936136274417992335401),(520,1513271053555212304),(521,168797668150216573936684183442075429158916),(522,15053020595190753755202),(524,112709740839044),(526,2292174757820739162940200808988716),(527,113809252466820),(529,810742502202318997),(530,120406322233476),(531,69520355926838176094994600),(532,869295344739147911),(554,544992731194359816),(570,2150158270771006118245676999958572),(575,1013429776952729733),(579,9335137996365679403184),(580,9335065921172810416158),(581,991299),(583,122406174390860263425384454),(589,1017933926738911410),(590,1031445275041407124),(603,3468379737509561810964),(604,292760365736050708),(606,554664542999747723825853546654),(607,122608969900183),(613,4706091024657542299553403883536518),(614,2150098845719447346883892655210500),(615,4058752127205888016406),(622,1540314094212227159),(630,2892057),(632,9371954918370892693659),(642,77380144812869787780415584),(647,1540282755445891091),(648,1144046262788145329),(652,9335083938325132976273),(656,1585336894333083677),(657,1585320401323122719),(661,188029843783767),(662,1585320400517718047),(663,1144031963700273247),(664,1720444884026613847),(665,1540281106178498585),(666,38387453524891684332757014),(668,188029844250711),(669,8560113501852780404871),(672,990907380232937620),(682,100615985537171),(684,1144037465621446814),(685,1031423831812808851),(688,103670075013913662720819292),(697,15436906723),(702,855784546662424726),(720,138004615659676),(754,1139547611097276600),(757,596756922851208703378961391785),(760,136352931709024),(761,9335092958717990576297),(762,210015244607582),(763,13577312605488242360365),(764,544992735825420310),(765,626465669077023212141118128158),(766,11437373169105750794247),(768,21476401217),(769,14905541226988472623148),(773,1860056472676524126),(782,1080994217999302828),(783,1135039063399170220),(784,1135037413527748780),(787,21103786585557416277402213784951504900),(788,13503521126143398363182),(789,13503584177088541343790),(800,77380661434356521609183406),(801,1144046262788145326),(803,14093884491596227657809),(811,34156213156237184156172336),(819,1697926886091186270),(841,176473294159880),(850,1144052860663316666),(866,38387564200851427920691238),(880,1720444882482896927),(889,4686017992406525075550),(891,9335174025154040168502),(897,1751936540138848260),(898,3481897),(899,1769950938648330244),(900,1787965337157812228),(901,1261030437330010129),(902,14352044320389790793794),(903,1823994134176776196),(904,1842008532686258180),(905,99516138307731),(906,1031424932129874068),(907,31435871731111196889497625),(908,8560329705973458714759),(909,11843318661460032880688),(910,9408965508355497320607),(913,153825244086824920865227695141825403731972),(916,3350797),(917,3318031),(918,3481873),(919,3547409),(920,12876304794493026664514),(921,17047412862),(924,3449113),(926,3514649),(927,3547417),(928,3318043),(929,3350811),(930,3416349),(931,3514653),(932,3547421),(933,3383583),(934,3514655),(935,3547423),(936,14647165178680061501444),(937,3252519),(939,3350823),(940,2531625),(941,3449129),(942,163279154626568),(943,3547433),(944,14942340130748496445506),(945,1783483730447679532),(946,1819512527466643500),(947,1842030525603495980),(950,154484940767252),(952,3547445),(953,227052842434582),(954,1400689309610598431),(955,1148557009173881015),(957,3547447),(958,1148554810352263394),(964,3547457),(965,32040297760945562395926534),(966,3318087),(967,756685010740740136),(969,1026900988382969956),(970,175926222856209),(971,14610298737421724516418),(972,109960961769604),(973,864771401797632064),(974,1134987379439861884),(976,292760365736050696),(977,3449175),(979,188574767890526),(982,2515281262251981717995589676318748),(983,12953493678),(984,1143994578694602878),(988,34156213174255431157792848),(989,3514721),(990,1080944183911415920),(992,3383655),(993,1616862092798517342),(994,3481959),(997,572010485298987070),(998,3006791),(999,963850593599782998),(1001,4685981960310971154480),(1002,279807093712985176152765308945),(1003,3481969),(1004,819735405523927094),(1006,1035947774888738918),(1009,3449209),(1010,855786745887121574),(1014,684627416702812184),(1015,1008886589873487968),(1017,3121473),(1018,810728206269186100),(1021,8523301086745796616327),(1022,1139541009933639801),(1028,725166955476254736),(1029,131957302001805),(1034,8523251547150365327510),(1040,119989097627488584571437060),(1047,1139532215585407016),(1052,77380587593334832286212253),(1053,1026930674324283433),(1060,66527433334846),(1066,4685909891719199383574),(1071,1117012568181407864),(1081,4685909891719199383577),(1093,1012738319093439244299231444996),(1098,62870599741582824055120008),(1099,188026622558295),(1100,62870599741582824055185553),(1101,175930383802399),(1102,12839492372788973019164),(1103,887309742174822532),(1104,1585336894333091927),(1105,846808417636857872041712033879),(1106,1148554810352263352),(1107,138554573168781),(1108,1121500773102297223),(1109,1148557009375518910),(1110,824258248953725061),(1111,14094852773211955454031),(1112,13208413752811003355174),(1113,40047699464041621140919992578110488745),(1114,13208364209366676987945),(1119,1396163717603188767),(1126,315820256148460409418912161102249963167880),(1134,238048428613654),(1141,122416357268346466149736454),(1147,77380144848956864486310063),(1148,210560637919254),(1155,9408979020804250853535),(1161,69824827285535),(1168,139100368142364),(1174,42540427911503349861769561325069213852),(1175,13208440776058035019846),(1176,77380587633869427754893516),(1178,8855301951524280041616),(1180,77078282130749907755303060),(1182,567037293304356864596162691204),(1183,89464347790445215033270289),(1185,9408668240540568223894),(1187,1116972980930379896),(1189,119687567144357779625852969),(1191,153941627314198),(1197,9408663735840623812758),(1206,623980117149097099099533393950),(1214,1026926830060273764),(1221,945879886450987568304639893526),(1227,9408740297033415835678),(1233,684615317376630808),(1235,76169447894168094276288566),(1237,8560329705973257527431),(1239,945862056898437408332463218775),(1246,175926222970911),(1247,1540287703919812687),(1248,8855473083358559150134),(1249,855785096552554646),(1250,8855455059064445018153),(1251,3579060201952221798408),(1252,12618009843414641926169),(1253,3383639),(1254,3383607),(1255,1265545583842869270),(1256,154485544902678),(1257,279253415144636436),(1258,9408979020803646857375),(1259,3416445),(1260,1071984270166614182),(1261,1720444884228038718),(1262,544759509646406076895413289100),(1263,1148557009375207605),(1264,423386195406536724),(1265,423386195406536712),(1266,113260906135695),(1267,8855464075059792781364),(1268,1153061709319864540),(1269,3383679),(1270,572008835561537558),(1271,981885336094474395),(1272,1148557009912430812),(1273,8744567407048492089396),(1274,626466878298031264889001279512),(1275,12080578612),(1276,16711680064),(1277,12885884992),(1278,16644251768),(1279,1253496),(1280,16711352344),(1281,9445881522746383933623),(1282,983064),(1283,76473745654667421699965096),(1284,2892061),(1285,12080848948),(1286,2629929),(1287,1157494381789249600),(1288,633902377252547285096134901824),(1289,9371774752393350267028),(1290,815235103759794200),(1291,1589822351347335190),(1292,5192923328737007283673455674515543),(1293,4685981958111478136912),(1294,9445881521098123124895),(1295,5172633491494854327299237135769750),(1296,9408668240540568117398),(1297,9335137996365948010692),(1298,950360688592978068),(1299,12886155328),(1300,833201119059836952),(1301,436900847076171846),(1302,8560329705973257527465),(1303,23689961520),(1304,436900846270685232),(1305,71939646596776401702412310),(1306,1148550411634647238),(1307,12215066678),(1308,14093884482798926438455),(1309,4685968442362645954608),(1310,35737819144214),(1311,1261037034399662085),(1312,109961431654452),(1313,226505905651792),(1314,262470492037476332793191841836),(1315,77078356138427326098120900),(1316,109413554888838),(1317,631425891714888518797667762206),(1318,855784545856987271),(1319,9372026978707803414633),(1320,9445881522748464226476),(1321,3416373),(1322,8855464059666629992472),(1323,8781695141206178586793),(1324,7010591510958125162646),(1325,210560839303216),(1326,1148557009912398008),(1327,9408979025202364457129),(1328,66527433334832),(1329,544997684298653737),(1330,950360688727212182),(1331,1955517017344461406220),(1332,77380587593332631719485609),(1333,77077212179048040338997390),(1334,227055460081686),(1335,194070111248406),(1336,572010484829126678),(1337,10478313637148706897932),(1338,72845197092194933510815880),(1339,16711745622),(1340,20871389246),(1341,15302459517),(1342,15302459572),(1343,21476286529),(1344,1540287703248461831),(1345,27649384510),(1346,1035953269896061033),(1347,5152286701149998147341654684778638),(1348,1044961022799585444),(1349,945824577541333385854440710188),(1350,1544804498760589406),(1351,9335137994714801275044),(1352,1040432131384615062),(1353,4169428084752130891798),(1354,227055460081734),(1355,1153061709319880926),(1356,572008833883758630),(1357,5829855722268025618455),(1358,76171182117838041390874820),(1359,623994324093810174514053849224),(1360,16980025518),(1361,115461875015701),(1362,1062275868309898563590751469634),(1363,828762948898160788),(1364,1540300898059345990),(1365,226505905651804),(1366,9335097462319832735945),(1367,16711090272),(1368,16979968157),(1369,194072325898302),(1370,1148524020133961878),(1371,1126024165750956215),(1372,3514711),(1373,423386197419933718),(1374,210019539738718),(1375,8855464076159304409142),(1376,9150490359409638965264),(1377,16913301704),(1378,436900847075991614),(1379,188572754493532),(1380,140204578291884),(1381,2039894),(1382,16711598134),(1383,9335083949871347564708),(1384,17047691390),(1385,900806792731369495),(1386,16913473660),(1387,16711483432),(1388,12987016795678822875185),(1389,153941761531912),(1390,1585329197751713809),(1391,193528073035868),(1392,153941761531924),(1393,1040433780048076967),(1394,1121496924677243028),(1395,1153058409375260853),(1396,1157562001888608368),(1397,9408830389920510238877),(1398,125356539822133),(1399,900799097895395409),(1400,154487894016080),(1401,1121500773102297238),(1402,1139538264443338925),(1403,2287643984011888607240),(1404,125357210992693),(1405,56829324605287432133439569433671221335),(1406,9408965508355296051359),(1407,1261038134985170951),(1408,2629913),(1409,77378632022261646301052944),(1410,2398355979149095649300),(1411,11437274089914821238809),(1412,572010485164728390),(1413,1153061709319880894),(1414,125354929201182),(1415,136903023714438),(1416,1044961022799282309),(1417,138553766936629),(1418,175929444278313),(1419,693313524393284977233418723336),(1420,9371909852130196578344),(1421,137454121574547),(1422,10478164999671319339020),(1423,824246153520529555),(1424,4169401060404111065105),(1425,76473745654672370307825840),(1426,74960817064825511073480744),(1427,1720444884228038750),(1428,138555176222816),(1429,1071983720075149383),(1430,1144019871287582878),(1431,963857191877664901),(1432,77077544414117043620905126),(1433,900799093062967305),(1434,66497561474192870334038068),(1435,1144046262788087982),(1436,8781695141208258961583),(1437,100617461989529),(1438,66528037314601),(1439,1585335794821480477),(1440,5132046386646539218852523052072976),(1441,1044962122310148135),(1442,8523224525002509770911),(1443,1157564208629153856),(1444,1612398074985766950),(1445,9408708773487305965734),(1446,1035937873579024425),(1447,1044962122310688903),(1448,1022418282630906004),(1449,1067447680156934276),(1450,14942159953224739758086),(1451,1080989266169765993),(1452,8523224525002509566087),(1453,12064675088394053337134),(1454,62871559003799854343397511),(1455,1135012670959091868),(1456,8449437547608159715461),(1457,1076461478293684399),(1458,77380661434325732129390767),(1459,828762948898250902),(1460,828761849185280148),(1461,8560194581487600410695),(1462,1148555358832672879),(1463,1080943079768596521),(1464,9408668240540769550486),(1465,572004985794191385),(1466,71939277553794800009076881),(1467,9445881522744840347829),(1468,1148550412104114353),(1469,1035937876733272169),(1470,16980123822),(1471,9150620954452514644009),(1472,1071984270167023814),(1473,71335072983970160288530573),(1474,207262304419888),(1475,9445881516150320775340),(1476,572004985794330655),(1477,1080973869852729385),(1478,1148557008100139191),(1479,1130533264211607716),(1480,77380587570812985120686244),(1481,9445881505701738938527),(1482,544992733207773206),(1483,188031454339094),(1484,11437373174605322436639),(1485,1080989268317249641),(1486,1080990369707925609),(1487,138553766936697),(1488,16913301625),(1489,900819991635959871),(1490,125356406153316),(1491,15302295673),(1492,9445872482560169549984),(1493,563003285842878486),(1494,1153061709319749822),(1495,89464348038143194538647559),(1496,633902378470293661570809184476),(1497,1720444883154198590),(1498,123314603042287727034376258),(1499,1261023840260128773),(1500,1657386792460812336),(1501,1153058409375260841),(1502,1117018059497611305),(1503,636378258548810373966470758430),(1504,869299739899117598),(1505,10921089541962830520356),(1506,76472749255711228795715614),(1507,1085493418036633764),(1508,15301812310),(1509,139653278580857),(1510,125356540370998),(1511,72846230123373860933148820),(1512,125357211459648),(1513,1139547611097137321),(1514,548888),(1515,572008834085142576),(1516,16644759672),(1517,1540278906014343187),(1518,1153058409979240617),(1519,981897982156210240),(1520,1144034165945630846),(1521,1148557008100139198),(1522,869299193969549462),(1523,1396185707164459033),(1524,10330397380201695879190),(1525,5030552625516973389041000359534712),(1526,30575956024748621787736482106233266184),(1527,136354743689336),(1528,69520245219352135872135336),(1529,277330608654923736974124138512),(1530,72539681652918763341316112),(1531,1148557009375576286),(1532,9445881522747390484639),(1533,1148557009375445182),(1534,139104261415079),(1535,9298127387684947132540),(1536,1157493281471881280),(1537,1720444882952659003),(1538,99514124689472),(1539,1157565308946219072),(1540,1157494381789184064),(1541,4464580462741496823816),(1542,1026940575633997924),(1543,120960709066900),(1544,1720568580225638479),(1545,108312969494662),(1546,175926223003679),(1547,1148557008368713906),(1548,9408965510005369061566),(1549,9297974246605583335548),(1550,544992731194376212),(1551,990910128676315293),(1552,7932955736241568268447),(1553,72846488539946321196777640),(1554,8117513258868225253510),(1555,5172628533689108663350128387793016),(1556,138551350992960),(1557,194065480204296),(1558,14905446628855839596585),(1559,8892375605650314944687),(1560,981902380337037398),(1561,1148548762098712766),(1562,9408979020803646873781),(1563,122060220711062),(1564,69825297129534),(1565,519972560299795235629690440237428496515116),(1566,1396163716931960851),(1567,16644866134),(1568,1589840494832894014),(1569,136352931709014),(1570,1860056469454905366),(1571,1148550411030372524),(1572,9445881514501053358239),(1573,9335169515515287289976),(1574,138555109081189),(1575,210022760964190),(1576,9150670547930928717944),(1577,1867862),(1578,138555109965948),(1579,8412697195593711812805),(1580,1396185707835744278),(1581,77077544396104293640642719),(1582,9408961006405741690977),(1583,2941239),(1584,933476915841682148304714448951),(1585,1004420927826411550),(1586,16913072229),(1587,633902378470167539329960165406),(1588,31433842382079911780335624),(1589,193528878342238),(1590,9408965499558397796542),(1591,9297861653862831333392),(1592,154487894032464),(1593,3579091732646768836616),(1594,99515802632220),(1595,1080983771162443888),(1596,176475777458198),(1597,138551350829120),(1598,1026900988382969981),(1599,170978420703280),(1600,4685864843627626627097),(1601,31132238211059700178690070),(1602,77380661420845722727334094),(1603,77380661434356521609445582),(1604,139653278580861),(1605,1144052860663341242),(1606,572017632325910620),(1607,1148550411634647206),(1608,1153061709319905485),(1609,62870636662092569238446220),(1610,9445881521099398045855),(1611,1148557009911996597),(1612,7895918079571503816727),(1613,1144046262788169902),(1614,1396151622303997977),(1615,86441664383096057816621070),(1616,1396172513024851975),(1617,9445881521098123124919),(1618,7674638256168252850309),(1619,77075810226508335091646633),(1620,108202919607636518030991401),(1621,76472749255711228795732020),(1622,3088737),(1623,8744788136213368578196),(1624,77380587552798586611278025),(1625,1035950524204638342),(1626,9335178533710866424028),(1627,9445872513900143747292),(1628,9335137974922383720601),(1629,963885232645791878),(1630,436900847076171798),(1631,1080973873006977129),(1632,981897982156111924),(1633,1085497268072390852),(1634,1148557009173881022),(1635,111225344855152483302383633),(1636,14093884491596093440062),(1637,1026919682631049351),(1638,76471310414200724954185792),(1639,68915560935102388437680260),(1640,120960977502356),(1641,98967321780264),(1642,1153061709118160991),(1643,8892375604550803300525),(1644,1153058409979633848),(1645,1585320400987488287),(1646,1085497268072390820),(1647,1153058409979617464),(1648,1148554810352246968),(1649,1062977070912282825),(1650,1121526065091354820),(1651,6752265023136403062824),(1652,1139547611097505976),(1653,9408965504507206557855),(1654,62870636553997930703454343),(1655,1121527164602982497),(1656,10810269458237556883522),(1657,77380661294714143680905388),(1658,53198824209243672341971077),(1659,1035925232349929606),(1660,68916889231294380517785732),(1661,1540278906014588953),(1662,1540282755446136863),(1663,1126026915805282482),(1664,1261037034668236822),(1665,626467786025566774630070681732),(1666,77380661420840224095264902),(1667,9445881516150320775343),(1668,345766766337638051012813086252177298808982),(1669,436899747228540953),(1670,1585320401323089951),(1671,1139509669892325478),(1672,633902378027517763353822347440),(1673,70126147164355531113824388),(1674,70126220762173494038659208),(1675,9445872513898734149806),(1676,1148557009174118590),(1677,1085494518957596873),(1678,9408884439714182586569),(1679,9445881521099398504670),(1680,1153058409173942441),(1681,29058670640),(1682,9445881516149314142367),(1683,1697904892972556313),(1684,8560253110688288637014),(1685,9335097462319832539309),(1686,1062977070777835684),(1687,238051851247657),(1688,9408979020802170462238),(1689,15301369909),(1690,96720817879233314876301360),(1691,1148557009912316094),(1692,35738289102870),(1693,2547999),(1694,3468280650071825137689),(1695,9335137996365948010660),(1696,8707908163813707817141),(1697,1062977070778040521),(1698,1148557009375502556),(1699,1261055728110739464),(1700,14093884491596093464663),(1701,1139547611097530552),(1702,8523224525002509721750),(1703,1040457421293019305),(1704,27649843304),(1705,47833118335007),(1706,9445746397715199426717),(1707,77380144848956864553558185),(1708,9408965508355497320620),(1709,9150296695277598482455),(1710,631417430230410524706970222739),(1711,1153061706366836926),(1712,11437553330685716389913),(1713,138554573168844),(1714,111225344864159681416273961),(1715,1720444884026400823),(1716,170434436251703),(1717,4685968444013859700798),(1718,125359358943328),(1719,1121496924677243037),(1720,1540284404713676831),(1721,1139547611097522360),(1722,1540300897387798553),(1723,1139547610493231285),(1724,124809201172684),(1725,77077249176143168443449368),(1726,9408663734191356371094),(1727,7010591510957722427527),(1728,1396163717401862169),(1729,1860034479021023257),(1730,111225344855152482161532969),(1731,1540300897387995167),(1732,8449626711987856973988),(1733,131957436235919),(1734,144296673199045705004416189652535378755588),(1735,1540300898059345942),(1736,138553498476640),(1737,1860056470931382303),(1738,1445725305213296671),(1739,138552827387990),(1740,8523251547150365376681),(1741,1080973868241920017),(1742,1148557009912447198),(1743,7121267464103569645718),(1744,106115154485417),(1745,500916249433740747871160036878566971506754),(1746,9335097462316946858153),(1747,3763487110841554223108),(1748,124809335308436),(1749,1950106469487812616),(1750,193520556818509),(1751,100067638714422),(1752,9445818463007428714545),(1753,628942455813101224312129699972),(1754,1139547611097129129),(1755,8486529194685113376822),(1756,71939646596753318401589398),(1757,1071983720276615337),(1758,19948751844240868136501252),(1759,1008926177124515936),(1760,596756922297743321976731410582),(1761,14906410421716555063337),(1762,9335047910078071111704),(1763,8560118009301034123397),(1764,1153060608667254963),(1765,14905446628856175190060),(1766,824258249356419222),(1767,105565197295772),(1768,8560329705974398263431),(1769,119687567288493311217205314),(1770,981897982156128310),(1771,990907379897245829),(1772,115461787683043720836161598),(1773,1135026966690889852),(1774,963883583378350217),(1775,72846230069326266552860836),(1776,8707903660214080315556),(1777,1085493417432424617),(1778,1071984270166999175),(1779,76169447754543311553478708),(1780,981897982156013608),(1781,596757225156310956348273844374),(1782,77380661420846271945867423),(1783,9445881516150320652447),(1784,77380661434357070828052639),(1785,1860034478551121945),(1786,76473819441645366543835308),(1787,5192923327529889708908190853595304),(1788,1062975421308764293),(1789,1540282755446136851),(1790,544992733879058480),(1791,9445881521098123042988),(1792,8412539543764673265764),(1793,38387859353261304466300969),(1794,9335137994714465509540),(1795,5192928282917045557590629918417016),(1796,1040457421158785193),(1797,132503634845865),(1798,10330568523584068886553),(1799,633902378470176560832933511326),(1800,9408843892471847182400),(1801,631425893485780453473815592988),(1802,9335174024610190442608),(1803,71637415024765417651994760),(1804,6752319077325906935860),(1805,8523224525001905586323),(1806,9408979020804250853545),(1807,106115691372716),(1808,8449514115399096279176),(1809,70125372315538792245166215),(1810,428359293447726618612752400430),(1811,76471347316702669368975510),(1812,76473450434700800018735264),(1813,77682892871240829436764310),(1814,8264965591174996852832),(1815,453140764507470868012605882392),(1816,6789226074075533926550),(1817,76775645023141753464930473),(1818,72846525433434467273851046),(1819,77380587593330983257538729),(1820,5192841611395714041080515931176984),(1821,4706083587042524787242653369860265),(1822,7379458821943284801668),(1823,9150409306713055330424),(1824,77380661434362018496241847),(1825,9150296695278270144599),(1826,122406949266701350246432772),(1827,4706048928651060985213798170566822),(1828,1153058409308160169),(1829,9335097462319832473769),(1830,8892375605650314879142),(1831,1261055728110739476),(1832,76473450434699699634307231),(1833,77380144848943670346776751),(1834,633901773564531379452406833321),(1835,9408956492908697215096),(1836,1116968032187777040),(1837,9335178533710396661980),(1838,9335137994716478775460),(1839,76473118411300978417803400),(1840,9335083936124767641753),(1841,9408961000907847622825),(1842,2150175607069896720337864199553028),(1843,3023169),(1844,8892371085555194519721),(1845,1148557009375125661),(1846,1139509666066628636),(1847,1148555357825917087),(1848,1130507972356915350),(1849,9335137994716479037636),(1850,9335137995816191828137),(1851,42540468506036745328203281820435030152),(1852,103371717906756765546692695),(1853,1062975419631083653),(1854,616563963369094323335022846086),(1855,636378257774015576790543966358),(1856,436899746759057456),(1857,154485075001366),(1858,170435509936150),(1859,9297983259302731743356),(1860,9150409317707030757496),(1861,1585329197751697425),(1862,6752310067929776644246),(1863,8560226109437797523465),(1864,89162190343223924555874370),(1865,1071983718196207782),(1866,3210026236889792905241),(1867,1153061709319733421),(1868,9445881522747994398879),(1869,633901773822614611312606175319),(1870,34156213156237184156049425),(1871,9335137995814111355037),(1872,1261055726500126740),(1873,9408843892471176093750),(1874,10921269685947455537160),(1875,140204712665279),(1876,1153061709319626942),(1877,693316547372101469488722157590),(1878,105565196853312),(1879,77380587377133459648798865),(1880,70125335395027397794472072),(1881,9445881522747390468255),(1882,11327897825714056946699801665292157669775748677636),(1883,1080995317645164711),(1884,596757225156310957997943939222),(1885,72845197011121893276901521),(1886,76473265998789109008048296),(1887,98967322140804),(1888,1148557008704118974),(1889,140204712976577),(1890,345765437089342521704522193802935068254358),(1891,72846562344937562890952873),(1892,8560320698774204096645),(1893,9445818463007429492847),(1894,70124818818631641123307656),(1895,77077581330138582339649705),(1896,8855247895680609230900),(1897,93702081588658444217532423),(1898,8855473075661977755750),(1899,7121271975400583823526),(1900,119860593524936),(1901,77077581330115492394139817),(1902,1148522920018280607),(1903,132506789404792),(1904,9445818463007429484711),(1905,633898146676459638312786477231),(1906,77380144848956864553672879),(1907,633902378470284639525328380024),(1908,77380661434351570652618924),(1909,8523224525002106986646),(1910,633902378470248610728309416048),(1911,9445872513899338244253),(1912,1148540514217820319),(1913,77077249176143169047486504),(1914,1261030437330010119),(1915,77380587633869427754893521),(1916,864796143896592540),(1917,8523220018653901873302),(1918,1062975421309026477),(1919,1265559328208117785),(1920,9408884439714383716527),(1921,11843201538727361036295),(1922,626470506219152213656863056008),(1923,15089945617330784911409),(1924,8486511172590022500448),(1925,1080956277666685031),(1926,8855446054064213532768),(1927,9371981909726180876393),(1928,8855193846987522646046),(1929,1022421581367271574),(1930,75566055071195379099197599),(1931,9371981942711529709673),(1932,8486529193585601749044),(1933,1022608598670481767612419940439),(1934,76473450461726246408888477),(1935,76773541770015293968515198),(1936,8486529178192438960152),(1937,626470506182335287252865065113),(1938,1035953272043544681),(1939,628946084324734182053226406057),(1940,8855473082259047522356),(1941,1080990367828877417),(1942,136354743648309),(1943,11275272232),(1944,423386195809214484),(1945,16711745632),(1946,16644841592),(1947,125359358738485),(1948,139653278580789),(1949,423386195406520339),(1950,122416357268346466149736473),(1951,6752319066331931508788),(1952,42041521081215669307039237353410600980),(1953,16643981408),(1954,76471199355393227235000372),(1956,194065480204308),(1957,3579091732646768853012),(1958,3579060207449779937300),(1959,38386973832971925674164232),(1960,58492968713091673175515891741405265924)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743073,get4 s2743073 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743073 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ab27a3c5291e61 0xace1dc82b31e82 0x173c1a88eb916f9 0xee41598cd29d73) (w 0x3d0634388768567 0x3d4e34885c31a1d 0x2e9a3c9c68d0f25 0x2c544764f5599ba)) (q (w 0x95c7aa868711b2 0x3f43c48eeb0ffa 0x3d4c3f5873f026e 0xee434783290b12) (w 0x334c1dc8f471e82 0x11bc6c647fd8772 0x149c4d6894d1812 0x23ca6c6c5630ace))) (q (q (w 0x3d567a88f418d0e 0x13fc3888c110829 0x25044d08c0909f6 0x36341a98f5510d6) (w 0x4f409b80650206 0x272c4f587bb0272 0x1fac3ef87e90e7e 0xe6c2c486a71ea6)) (q (w 0x1ff466986dd0dde 0xee46d783b90566 0xace1df8aa88273 0x27e0fe83eb013d) (w 0x12c23fec68711d9 0x7e41214d8d9e8a 0x3d5e34388329eab 0x261209cc3b90272)))) (q (q (q (w 0xee27acc6ed0db2 0x134446f43b98d0e 0xee47aec8e31eb7 0x3d4c66941398272) (w 0x15c42e48a888773 0x3d7e22c80c29ea7 0x16127b0c0a3030e 0x25da7b1c61707a6)) (q (w 0x6f60da81bd1ea6 0x2eea7b2c68711c5 0x38ac1564f678baa 0x3a6a156c1f30622) (w 0x1645164e2b9ece 0x75273ec5d51cfa 0x3a6e1138dc704b6 0x32f27b4cd8f1371))) (q (q (w 0x141c6254f6b8a4e 0x3b9c28882289897 0x3d4c7b1845f1bba 0x172c6a78dbb1cba) (w 0x3cc44c7888f0ae2 0x12ac7158f670d1a 0x144616881b503e6 0xcbc72ec2750485)) (q (w 0x39f4128867d05ee 0xc4415684d7044e 0x3782773c1f30baa 0x3b9c346898f0ae2) (w 0xb440da85110d66 0x2252288c1390956 0x97c121835d0316 0x209417f82c91b92))))) (q (q (q (q (w 0xe8c1cf80b306c2 0x17c07e84f708d6 0x4dc2b18565111e 0x3d9c4928ea1027a) (w 0xab26f0c1f31c56 0x3c6a570c4ab15c2 0x7cc4dc86ff0ba2 0x3b3c03b89469c57)) (q (w 0x20944af85d7013e 0x19f416482cb08e6 0x38ac70e8d7d1362 0x137a03bc1f30aca) (w 0x95c114809f8bae 0x33ac164824304a2 0x149c4dc86991afa 0x17c07e80770a3a))) (q (q (w 0x3a8409e8137111e 0x1eec3c08de115c2 0x1dac3b78a530e7a 0x4e40f984ab0a22) (w 0x95e557898080ef 0x242a03bc9f700ee 0x3d9a03bc077159a 0x3cb2288cf350dd2)) (q (w 0x7cc26546e98b96 0x387444d89b88997 0x2b866ca889a955f 0x1dc28884d31215) (w 0x1bac7b340778272 0xaa404f8dc68a23 0x367c17b8e3f0592 0x27e0f9830906fe)))) (q (q (q (w 0x20403685710995 0xecc0d48ecd1c76 0xd4c1a8834116fa 0x27c0f983091752) (w 0x3962036c4ab0a22 0x26c4538822d08e6 0x1b43778a0f0752 0xc241cd82090d4e)) (q (w 0x1ba4288898103e6 0x12ac04f888f0212 0x2df2036c51111de 0xadc2f583511c76) (w 0x3a2204fc30909a2 0x296417b8dc70096 0x2df41d383b31d9a 0x2ea40f983090682))) (q (q (w 0x257a1d4c5110de2 0x144403683a90bae 0xc843758e4880db 0x1dc036890b0753) (w 0x2284438406d8272 0x1de27b851710c6 0x23921d9cf1b0f65 0x37d465b85118d0a)) (q (w 0x159427b846b14d2 0x23cc29383b31142 0x38740f9868711c6 0x154c2a58cc08bd7) (w 0x193c78d839c8dd3 0xecc29385650d22 0x283e1488602873b 0x272c1d1839f1e7a)))))) (q (q (q (q (q (w 0xe743f587df0f12 0x162429383b30aca 0xece30b8510873b 0x152c660851313d2) (w 0xe744798bf90aa6 0x238c4768f4710ee 0x17ac0f9868711d2 0x191468745eb9d5a)) (q (w 0x72c5884a698b12 0x1fd44728d0f8ae2 0x3656091811d0d0a 0xb247678e4b174d) (w 0x21dc6ca8d7d0cfa 0x1bfc34388e31e8e 0x17ac0f9868f14d2 0x28b22f5c13900da))) (q (q (w 0x34526cac3c70786 0x365417883890386 0x36ea178c123023a 0x5b42544d9f9e4e) (w 0xa0c0a98181087e 0x19fc4ec8dc9145a 0x2ac41c48efb0cfa 0x142c0f9818f06b6)) (q (w 0x1b43438f5a82a7 0x283c1d1416d8bd6 0x272c6c745eb873e 0x5b42e58ba6941f) (w 0x29b20b6c06d0272 0x4dc47987350a6e 0x1a1c43b81091d86 0x2aa2098c3090262)))) (q (q (q (w 0x36ec1ed86230f4e 0x3d144798ba71a9e 0x4c41cd868711c6 0xbdc02c8e188263) (w 0x392c6878e1f05fa 0xc240f985711a9e 0x5b476181308f4f 0x2ec2098c06d0272)) (q (w 0x4e634c86db0a8a 0x36ba0b6c70f0bd5 0x12ba036c06d0262 0x4c636186231656) (w 0x1b4502806d1ead 0x4e6285813880db 0x2d0a2a2c4d111c5 0x2e9c17484b30ae2))) (q (q (w 0x175c39a89cd1396 0x43c34388df1c9e 0x1cfc09b46db80da 0x1b6c1dc810f0fd6) (w 0x1b236dc06d0b12 0x43c5364b2b9c9e 0x2e5e5cb8d369763 0x91e16882470745)) (q (w 0x1d4c0f3804719f5 0x26941238dc98ec6 0x1cdc52982090b12 0xd8c39e87871396) (w 0x27341748d8106d2 0x1b6c0878b2b0e6a 0x26b46e44de180da 0xd8c0878c5905d2))))) (q (q (q (q (w 0x91c5cb8d8106d2 0x1e1c6c083611bc2 0x1cf452989cd1396 0x162459587370e6a) (w 0x2cae0368209021e 0x27ea5cbc5271761 0x1b02595c6db1656 0x39226e4c77b100a)) (q (w 0x1bc479a8de18642 0x38665cb87348de3 0x1bc44c08e2b9c9e 0x1bc476189b88de3) (w 0x1b436d8b2b0752 0x2cae1b5815a8de3 0x1bc636d86f113ed 0x26e44558b151361))) (q (q (w 0x1e1c6c08c5906c2 0x4dc39a873d139a 0x27de08788d1124a 0x2b4271dc4d712a5) (w 0x2c5456b4e4994ba 0x27343c38c591c2a 0x43c09b87350e7a 0x1b4170832313ee)) (q (w 0x1b6c4fd86db0de2 0x363c76089b88de3 0x27344e58d8106c2 0x260409b810f0e6a) (w 0x1b436d810f1e6a 0x27de26986db8de2 0x1cd26e4cdc91b01 0x3b0c4b14e15941e)))) (q (q (q (w 0x1b471d8e2b09ae 0x1b64fb86f10db6 0x1a36dca3910a1 0x1bc63b1870f0ea6) (w 0x27de41986871099 0x1b60368a0100da 0x115c249847f07b1 0x2ac442d447f886e)) (q (w 0x16aa249c1f303de 0x199432e82291bba 0x28e62e8856f1c52 0x18bc62b8e0b090d) (w 0x1a7434d85a70952 0x174428586750cee 0x315c22d85ac890f 0xd6c21b847f15c6))) (q (q (w 0x332c1f944378ade 0x15bc71a8e291472 0x10dc254447f8ba2 0xd1c33a86770d36) (w 0x63c285856f1dee 0x10de268886110fe 0x38ca2b7c01507e5 0x342251cc85b1b9e)) (q (w 0x15c46a784cb00b2 0x117c2b74c578b96 0x2b8c1e985a90b4e 0x19dc34e869b0952) (w 0x315a2b7c5cb0ae2 0x23ec430887f031e 0x28b221bc43709a2 0xfec65d45418a82))))))) (q (q (q (q (q (q (w 0x37ac6d486710246 0xd6c61782a10c62 0x7cc2e88e9f1562 0x1a1c4c04c578a2e) (w 0x19e46278afa9977 0x272c4f58abd0cea 0x2bee343898e957b 0x15be28584d10add)) (q (w 0x21fc6a784bf02a5 0x28e421b85cb11f6 0x134425586bb01be 0x1b406b868d15f6) (w 0x8a424b8cae82a7 0x117c13b8b4f002a 0x353c6dd8e330996 0x23d221bc5cb0ae2))) (q (q (w 0x13440a9843716e6 0x1ae4777834715c6 0x172c57a8a390ade 0x12ac3468afb0ae2) (w 0x1b406f86bb01ae 0x1a1c43641538a16 0x121e2688486886f 0x11fc29e8c571ba9)) (q (w 0x184c1ad818f1ca2 0x2c3428584870d72 0x2dcc492447f8956 0x3c74268847f0d0e) (w 0x35c0a98493086e 0x39e20a9c06d01be 0x10fc26f8da90bae 0x145c35c84ab1262)))) (q (q (q (w 0x54e0a98cba887f 0x29b223fc0df086d 0x5c1e0448781fa 0x132e1eb83d3002a) (w 0x14f6268868712bd 0x5b251cc1f91561 0x2b8e06d80e100c2 0x137c57181bd0431)) (q (w 0x26044bf8f0d052a 0x6f64bd8933118a 0x8dc0338adb1dd5 0x1d7c0de8ab11682) (w 0x1fac44187890e7e 0x218c48c83b916e6 0x14f447f8981118a 0x162425581530652))) (q (q (w 0x10fa0a9c06d01be 0x7cc55e8f1b0b96 0x6f64e585270aba 0x10fe0c588951561) (w 0x257c5608b73111e 0x2b742b2882508d6 0x24944d881bd0f66 0x149c343890b10da)) (q (w 0x7cc78d41bd8412 0x18341508e9a957b 0xc9441c8ab10926 0x223a56dc5d110b6) (w 0x21b44928c57155e 0x2b6c55e877f0d0e 0x35c25581bd0ba2 0x6f60a9806d01be))))) (q (q (q (q (w 0x272c451838f1561 0x137c1e783c09147 0x228e51c88a2955f 0x3f456dc35b1dd5) (w 0x391409d4af594da 0x1dfc39a8ae30bd6 0x223a57dc0db01c2 0x27ac4518b0d8dc2)) (q (w 0x24944d888d115f6 0x1a1c48589a5128a 0x356a21bc0df086e 0x137a57aca6d15ea) (w 0x19c257dc9d90b9e 0x2bec17b82751dbe 0x2bd43d9856508d6 0x21b451c8ab10c62))) (q (q (w 0xca421b86871216 0x1b406f84ab037a 0x54e0a985270aba 0x5b20dec5d11579) (w 0x5b606d80e1021a 0x12ba21bc11d1b29 0x14f437f4af5877e 0x37aa5a0c1530d76)) (q (w 0x1bb465d4c4f86b6 0x2ac25a0c1531682 0x3a7a657c67b1c9a 0x32bc25484df07f6) (w 0x7cc343886d0a2e 0x32be2e8855d0956 0x242a665c0411b4d 0x35c6578d098d0e)))) (q (q (q (w 0x1aec2ae86ff01be 0x157425584de995f 0x1aec4e58f689bab 0x1eac208889c9bbb) (w 0x159403087030f3e 0x1ecc09d870b0ac6 0x149c3538ddd0e6a 0x1aec2ae86ff0c8a)) (q (w 0x2b6c6ad4411928a 0x21b4468841101fa 0x36c07080df0d0e 0x32bc1948caf1a12) (w 0x54e03681531682 0x1a1c208c35310d9 0x54c03680df0f57 0xe7244ecf5b02a7))) (q (q (w 0x298a56dc1f30bae 0x2b6c5a0c8b71da2 0x32be47488ed11be 0x11ac27b892d174d) (w 0x6f43d985651142 0x185435c492d8a4e 0x3f427b8eeb135e 0x27ac3dd84b11142)) (q (w 0xee43ef87e91396 0x1624657892d0652 0x23bc5b9887711ae 0x236444e88e30a4e) (w 0x23a456d492d82a6 0x23bc47688df11ae 0x228c3ef49af82a6 0x16244d783290772)))))) (q (q (q (q (q (w 0x23645b9887711ae 0x54c44e88e311de 0x2bec17b48a3925a 0x315c318838f0652) (w 0x24b44518ab11472 0x1b406b84ab113a 0x23645b9887711ae 0x43477a489d82a6)) (q (w 0x1aec7ad86fe9147 0x23bc534889d02a6 0x17ec471489d82a6 0x17ee1cd8f450a6e) (w 0x237c2eb87a70a21 0x26be24b8cc0925b 0x3d14258810d1ea1 0x272c3dd8f5b11c6))) (q (q (w 0x24b41dc87df0fd2 0x1b42c480d901ba 0x22741cd88ef11ae 0x2162496c15311da) (w 0x22740a9892d06a6 0x19cc3d98008925b 0x1e9c4718e9b037a 0x174415b85fb013e)) (q (w 0x1bbc25581f30612 0x21dc75c88de813f 0x3d1425880fd0212 0x272c7ad88e30736) (w 0x24b404f83b90fbe 0x54c47788d7113a 0x125c12a409f8b12 0x3d0a0a9c5170d36)))) (q (q (q (w 0x31643bc8ab91b1e 0x6f60878687124a 0x1f7a12ac10f1b1d 0x192434845fb988a) (w 0xdb463082011902 0x151646f85d70a8a 0x22dc1dc82951709 0xdb42c488ed0a8a)) (q (w 0x142c2b78e5a8a8b 0x1de455c825511c6 0x2e9c17385711c96 0xdb408784ab0ba2) (w 0x15bc2fd83b88adf 0x6f447788d90a8a 0x43c03680d70b12 0x37c3d581bd813e))) (q (q (w 0x360c3ef454580da 0x126438c87f48adf 0x15c424e83d103ae 0x237c5d385af1576) (w 0x2e5c3ef45fb8d22 0x13dc2b084b08c93 0x3d1432486910bf6 0x35c4768f5b11c6)) (q (w 0x1586534839b021e 0x272c1cd810f1b19 0x15841dc87df1eba 0x27c0de854511de) (w 0x218a04fc06d0b12 0xbc20dec85b157a 0x19f46d482f7005e 0x38b409184d70676))))) (q (q (q (q (w 0xab418881f31106 0x1bdc47f86e11776 0x27ac2ea84d30956 0x2eea017c9cb1b1e) (w 0x23ea156c5d5055a 0x62c55888950102 0x2b742b2881108d6 0x5b429387870f76)) (q (w 0x23d447f890910f2 0x42415683bd120a 0x12ac0de802f01fa 0x134c1d480df01ae) (w 0x2cbc6d9402f8baa 0x17c17b82f11a2a 0x39f409d867d0ae2 0xc440f982ad09ae))) (q (q (w 0xea42ea86bb0956 0x2b3415680fd013e 0x1b4255802f0e6a 0x149c555402f813e) (w 0x145c43181bd05e3 0x3458741bd89ee 0x2c8c6d4845707b2 0xa8472686130c1a)) (q (w 0x20e474f86310677 0x135c249885b1562 0x6f401786e717ba 0x1b406f80d709a6) (w 0x3cca017c09f0baa 0xea604f81bd89ae 0x124e4ae85bf12a9 0x180c3c1875b0371)))) (q (q (q (w 0x189c4aa816d0e1e 0x3842d785c71256 0xa5409a810d01b6 0x7e455888608a8b) (w 0x37c2a285619e36 0x257429389eb0bea 0x135c50788c1122a 0x25644958ae28a8b)) (q (w 0x4ec26b895d1182 0x1a3c4fd87350efe 0x24ac0b646138a8a 0x1a54762416d92b2) (w 0x2ac411b8efb1dd6 0x21ac44688230316 0x189c0b689148c4f 0x4242b284d71b36))) (q (q (w 0x1dfc3d9861301fa 0x37c35d84ab0a8a 0x1b456685270aba 0x5b61d4802f013e) (w 0x19c22a2c0df0ac1 0x2ccc5588631054e 0x4ec23588c110c2 0xa9e29380df0aca)) (q (w 0x218443f8a39189d 0x1ecc15380fd0212 0x135c19185450e6a 0x5b46b986e70b9a) (w 0x1b406f809f0752 0xd4c430402f805e 0xbc06f816d89ae 0x4ea017c06d013e)))))))) (q (q (q (q (q (q (q (w 0x5b44fc42a78e6a 0x37c04f83a910aa 0xbe017810f00da 0x20e474f81ef0675) (w 0x2ac431884d70b9a 0xc8a0b6c6e70a2e 0x30b20b6c16d06a6 0xe8c1cf832386ce)) (q (w 0xbc1c1809e8677 0xbc34389b8805f 0xea674c8ab0813f 0x145c74b8ee91561) (w 0x19f433f85408a8b 0x15060f985d71afa 0x369a29ec53d1975 0x14a4258456188da))) (q (q (w 0xe5414246138212 0x18ec0f7829f0142 0x18e426546279562 0x12cc2928cca8c93) (w 0x2abc25446958962 0xbe417e867f03fa 0x1bde1c98517163e 0x12a41fd83171561)) (q (w 0x158238cc5d70a2e 0x272c66d89c90082 0x15863f487bb0fbe 0x1e9e38c81ef1561) (w 0xef445c85fd1b79 0x20e631d8ab08f57 0x175c38c867b0b4e 0x2d14558489d83e6)))) (q (q (q (w 0x38fc1e784a90cfe 0x1bde28b855d0dee 0x15863f585611b55 0x11b46d380610f41) (w 0x1ea43df89c919b6 0x1bdc44781091a46 0x227419488d1052a 0x38406b85890956)) (q (w 0x24944af89b101b6 0x1b423f83530d0e 0x28ca37bc53d013e 0x175c3d3867b1072) (w 0x1e842c486948f4f 0x234414a8d230f52 0x36c07080d70f4e 0xd4c492895f1362))) (q (q (w 0x1a1c37b890b021e 0x14f4036809f08fe 0xf9423d8468813f 0x10475a447f8146) (w 0x343409d85651b5a 0x42429489c90a66 0x360c3bf89bc8a7b 0xd84492890b111e)) (q (w 0x22ac1a985450752 0x1a1c4dc886d0db2 0x27c03680df005e 0x1a560178ad1013f) (w 0x21820b6c16d1ae5 0x135c2a286f781be 0x31c409d47a78dae 0x135c1d486f6913b))))) (q (q (q (q (w 0x2cac48c43a98dae 0x155a37bc88311fe 0x33ba496c4170836 0x5b449848399072) (w 0xe5c37b892d1072 0x218428b8353068e 0x1b5c26b87a70752 0x12ac26986950d32)) (q (w 0x27c03680df01ae 0x2ae43dd853c813f 0x185c5d3416d8e7a 0x152c66085130d72) (w 0x23bc34c8bf91d52 0x27c01788f30726 0x1fd41e88510868f 0x2d042a0811d0246))) (q (q (w 0x23b403680d711be 0xd1c36e88d9120e 0x27c477802f11e6 0x18e42a9871c868f) (w 0xd1c28385131982 0xbc04f88f30d32 0x34742b88ba6868f 0xf3c0aa87f48753)) (q (w 0x127425484f5049e 0x175c1d48cc1092e 0x15fc5d341558dd2 0x5541e483b31b52) (w 0x2d0446f86990bae 0x35c76188d9064a 0xd1c01788f300da 0x55604f88ed11de)))) (q (q (q (w 0x2c84407847f11bd 0x154c36a8bc506c2 0x141c2898cc10c72 0x1a64476815509ee) (w 0x23cc09c88e302ee 0x330209cc09f005e 0x345c2a585530a26 0x1b644558d1f192a)) (q (w 0xbc47981390d32 0x27c7ad4139813e 0x1b1c09582fe82ab 0x126451685a707d6) (w 0x175c38c867f0cf6 0x5b2127c54503e6 0x1fac3f4875f004e 0x22dc1dc8ed1052a))) (q (q (w 0x23b446d88e90d4e 0xdac2b785fa82db 0x34744d743478212 0x279c2b8849d155a) (w 0x36406e85610d22 0xd1c46b824f10b2 0x236446f816d0bae 0x35c2c484ab1d86)) (q (w 0x23bc01788f300da 0x21dc0aa88e30a52 0x1b604f88ed0272 0x1b40b6c4f71a15) (w 0x4e443b815511c6 0x56c46b406d813e 0x3b0c74b88d914a2 0x22ac1b0862d0db2)))))) (q (q (q (q (q (w 0xbc04f88f300da 0x21dc0aa88e302da 0x27c1c1809f0272 0x2812036c9f7005f) (w 0xbc03681398d1e 0x556496839680db 0x5b614a82991019 0x93e18781171c35)) (q (w 0xd1e4b186e110fd 0x27b21cbcb2d1269 0x238a1bac3750226 0x1d6416843a99976) (w 0x141c49843b38432 0x2e341c0892d1c1e 0x5f452c43b98d32 0x2ea45c683090c82))) (q (q (w 0x3a0c09b43d1870e 0x1adc688855688ff 0x2782288c6d30a0e 0x1516087854181be) (w 0x155e30685c51845 0x61a2b0c67f05ed 0x2847b0818109e2 0xd741988c168303)) (q (w 0x125c6a28e970ae6 0x35145d344f18a0e 0xac412186350a22 0xd341a8834106f6) (w 0x261a288c4ab0aba 0xd34479456f8d0a 0x1a562ed89148bf7 0x18d46af86b98cd2)))) (q (q (q (w 0x32442838bdf0c1a 0x9d434a866a8dd3 0x246c508860d0dd2 0x2a8431a86a70d0a) (w 0x37ba34ac92311b2 0xd0466082430a96 0xe1c692834d06a2 0xd3447646e99922)) (q (w 0x43c38546e98dd2 0x1c664e688be8def 0x8e1a8837b0045 0x383a3acc4970d01) (w 0x19ba278c8ab09e2 0x13c230ac61504a2 0x13c658586351562 0x34f230ac4590c29))) (q (q (w 0x3ec25440c98192 0x5c0088015078a 0x4da3d3c6170996 0x1db409e47f59c2a) (w 0x38dc34d84ca8edb 0x1a6c65b4839996e 0x339431784a50996 0x2a8246dc60d19de)) (q (w 0x51c616490784f2 0x1d345aa8c7f02f2 0x1cd43bc8061026e 0xdac38c8b0715ee) (w 0x21840ed8d310a52 0xd6426b88c112b2 0x277c1de810f13f2 0x161a0a3c2e10272))))) (q (q (q (q (w 0x18342ec82d7094a 0x141c67c44a59a8a 0x11741f98ed9001a 0x241c09b85ab01ae) (w 0x18b438c867b0e6a 0x31742e6877d1156 0x324425589571a62 0x277c08789f909ae)) (q (w 0x12962528ce08e9b 0x129409c81470e99 0x51c64b88fa828f 0x317c45a414789ae) (w 0x36741b0862305d6 0x27e2252c1db1a6e 0x108c254474d869a 0xac4729477d8b0a))) (q (q (w 0x2a5a45ac34116fa 0x18563198a510c2a 0x241e2858d451e81 0x206a49ac5531bdd) (w 0xa1c149866f0902 0x26be34288c68903 0x141635386850a09 0x142c2688d4512c5)) (q (w 0x141c2898dbe937b 0x382c47b824293c3 0x183433a869d1c96 0x23dc5be49e78bba) (w 0x35fc3cd48f7856e 0x279e4f3883893ef 0x237a508c1db0e2d 0x1a144c64a398d0e)))) (q (q (q (w 0x7ec1f785ac94d3 0x13444ae41fb8c7a 0x2aae1a68f4087df 0x3ea557c6871955) (w 0x7ac5be4abb819a 0x281c33a8d4095b7 0x17643068cb719d2 0xdac77f8ea0940f)) (q (w 0x25742dc895695c7 0x1446374851095f7 0x1ba669289351db9 0x2752583c54b1819) (w 0x1a144aa4b0f8a96 0x29447518df09643 0x18d45504b2386ae 0x68c65c4b239646))) (q (q (w 0x2cce27f85669657 0xfa25a0c2890741 0x19142884b8581ba 0x144432286948a23) (w 0x2e140d24695859e 0x2ea63438510970b 0x1a1c47286a712f9 0x2a824bec6851236)) (q (w 0x2c3c6f44935926a 0x22dc43a8c91126a 0x1d647074b0f91aa 0x29825e2c6990586) (w 0xf8a627cbf30526 0x1644136845316b6 0x45436182e51552 0x4562938d8f06da))))))) (q (q (q (q (q (q (w 0x9b65f9828f1489 0x2c1c4ea44539822 0x354c4424591926a 0x18d452889010b22) (w 0x34322c8c3571542 0x2c1e38c86c38f66 0x3244343859111c9 0x4525adc97d0d0a)) (q (w 0x315e4e689cb13d6 0x1f7c348820d1531 0x149c1b68bd718ae 0x36b42908452841b) (w 0x1fa43c487bb0aca 0x149c4f58c030fd6 0x2a140fc8f1a88a7 0x98c22986910b5e))) (q (q (w 0x48c61285aa9533 0x3bec31881f90cf6 0x1a442d78a85185e 0x2dcc4428a990fbe) (w 0x262455084d91086 0xb0c1ac8865126e 0x1914463820d1202 0xf8a54cc68711ca)) (q (w 0x9c431480450f9a 0x32343608b09197a 0x27ac3f186910b76 0x30343d987b70896) (w 0x13dc28385130ac6 0x2d6c4c985271532 0x2c843228685118e 0xf3c6eb444b92fa)))) (q (q (q (w 0x1f361b88b40879f 0x334a225c44b1ad9 0x23ca463c8bb069a 0x144634388d90a22) (w 0xb3c34a85fb1251 0x176c46f45118a22 0x18341a683511bee 0x159423586b88bf7)) (q (w 0x1af431186870bf6 0x27ac28885270c1a 0x1a443f487bb0fbe 0x30412e80288bf7) (w 0xd3445a8cc08d2b 0x1eec63585fa8d73 0x144429386910fd2 0x32dc33a8ebc8a23))) (q (q (w 0x308c47345fb8c1a 0xfe4343860d069a 0x231c28885af0b76 0xb7425443f98896) (w 0xf344b145119722 0x351430688f30a22 0x19ba45accb70cee 0x1fa414387bb0012)) (q (w 0x2dea54cc69114c2 0x18dc54c85af1dc6 0x2a8428883cd0996 0x19dc33a860d116e) (w 0x22d42938cb70d36 0x188c54c4b098d0e 0x1a443ef89eb0d7a 0x155c47385bb1683))))) (q (q (q (q (w 0x1a1c45a85270c1a 0x149c5a04b099612 0x2a843178ee29683 0x132c5a085af16f6) (w 0x22d45848511079a 0x19d433b869b0d0e 0x1eca45ac60d196e 0x185468688b90e32)) (q (w 0x13dc46a8b0f105e 0xa1c1b08d10905f 0x239c2dd8a611092 0x23cc66085570c66) (w 0x1a454c45578c1a 0x15fc31a85af1092 0x4400b83c71542 0x18342658be1002a))) (q (q (w 0x2a6631b8aa080d3 0xa1c3dd8adf0cdd 0x2c263488a610fd2 0x115c6af85ab1e1d) (w 0x19a4550827504e6 0x2a6458485af0cd6 0x13dc306855700d2 0x1a1c41785130a0e)) (q (w 0x3b2c35e4069916a 0x27ac3f186910b5e 0x8843d987b7050e 0x1a427b85270ac6) (w 0x112c30683f9116a 0x1a3c1a683a880d3 0x254a1fcc0690753 0x1a1c4718511079a)))) (q (q (q (w 0x112c3068cb70cee 0x11e44a9455780d2 0x120453085af0cd2 0x27847b28aa10c6e) (w 0x2314225860d0aae 0x1a603483f91232 0x4dc1fcc0dd0825 0x21ea225c10f15fe)) (q (w 0x147429486d3072a 0x155e1a68bd08903 0xdec2d5c63f0da5 0x158a417c35116fa) (w 0x1ff245ac63f0902 0x5f46be49e1852a 0x2fe40508bfd0182 0x22e443a82c314a2))) (q (q (w 0x29142238dcb06ca 0x27a427d89310ec2 0xa440b6846d0d32 0x233c46a88571542) (w 0x99414388bd1196 0xd96235835706b2 0xd9454cc29514d1 0x1eec2b185651b5a)) (q (w 0x1e241d1839f0fd2 0x2e9c5ab86910fd6 0x11d21b2c06912fa 0x2fe449888b90856) (w 0x235443a82910d32 0x2a6445e88cb119e 0x1474292851f0a52 0x1e241d1839f06ca)))))) (q (q (q (q (q (w 0x2d5c4be86910fd6 0xd8c45c436580d2 0xa442378bf9148a 0x232c46788d510ea) (w 0x2a8223ac265117a 0x27844da8c770b56 0x149428f8475052a 0x158c2b383610a3a)) (q (w 0x1fac3c483a3073e 0x1a443f487bb1a1a 0xd8475445ab96ae 0x141c28985aa93c3) (w 0x1a44be836509ee 0x192c298876086cb 0x304453483a30bd6 0x1fac3c485651b5a))) (q (q (w 0x272c15987e90f76 0x1f7c4f585270bea 0x25f41b28b570d22 0x14843b0436580d2) (w 0x2a666d685ab8bd6 0x1a4491834d0ff9 0x268c06b8f469613 0x6540d1849d10ee)) (q (w 0x362c6608695092e 0x2df41578b0b0c7e 0x203c1a08ea71d86 0x57c34388d911be) (w 0x1594239846b0d4e 0x170c34887e90f76 0x2f7a587c9e90c2e 0x3aa200cc01906a6)))) (q (q (q (w 0x1a1c7364b418716 0x12f424e4b0f961e 0x2d0470882d917fa 0x37fc1c58b7714a2) (w 0x136450a844b11ea 0x2484602891509f6 0x27a430b8b0f069a 0x1cfc35386991d2e)) (q (w 0x11b46d685630fd6 0x2bd43f487bb0aca 0x170c34887df1396 0x28565558928897b) (w 0x65434a44bd897a 0x12b426742af855e 0x1a1c7a24a519952 0x188c0ed8a509557))) (q (q (w 0x90c74c8481123a 0xd341a28c6710f6 0x1f7c3e08e971556 0x14a428e85c30d22) (w 0x24847364481942a 0x2c2424084bc9243 0x12060348365118e 0x12f61a6882f1981)) (q (w 0x23645ef88b51541 0x158c28e8687097a 0x170c34887e90f76 0xd0405182ae897b) (w 0x24a42978be11052 0x159c2358473097a 0x1a443f487bb0ac6 0x141c28985c30956))))) (q (q (q (q (w 0x2c2424084f70a2e 0xf1c56742af918e 0x5400884cb002e 0x2e421a0c5130a0e) (w 0x1a54652861703a2 0xeea240c0a1032a 0x20ca185c1a30616 0x235c1be830b1aea)) (q (w 0x21da185c2a306ea 0x203c151830b0902 0x159456e84f708d6 0xf344e587bb0ac6) (w 0x1a4446f87df0fd2 0x1a1c4768ed116fa 0xd341a883530a4e 0xc2e0348365055e))) (q (q (w 0x12067a380dd0a79 0x24740fc85c91e35 0x112c55088f5164e 0x1a1c49088d90a42) (w 0x36b42368a27106e 0x27ac3dd85630aca 0x1f7c3f489150e7e 0x149c35386910fd6)) (q (w 0x248c2e1891f1222 0xabc03488c70616 0x7c3d542af86ca 0x4ec7278dfb15ba) (w 0x1dec39f89cb0f76 0x149c3f587df0fd2 0x29c2185c10f05c2 0x12c455c88030c8e)))) (q (q (q (w 0x233c087830b0d22 0x136465f430b8a4e 0x12f634784de8897 0x257229ec05f1d49) (w 0x1eae034864789b2 0x144c56289e118ed 0xe8a414c4f70a0e 0x1e2439f877317d2)) (q (w 0x20be08787eb0fbe 0x3b542b8863b1465 0x20bc34885af1e16 0x15e4254482f821e) (w 0x383c16c8bc5092e 0x24241c58b771dda 0x185c3fe8aa1105e 0x233c2558e9713d2))) (q (q (w 0xabc4da87ab1096 0x26d4414806906ca 0x133a2bcc069055e 0x26643118f0b03b6) (w 0x2a841ca8e990da6 0x2234484810f0ffa 0x15e428e85291432 0x233c4da87ab1096)) (q (w 0x30443b044cf80d2 0x27ac3dd8dad0a42 0xa3430187df0fd2 0x149c53088490d22) (w 0x271416b8b628af3 0x3c2c76a85711672 0xb0c43585790b5e 0x1a1c47683591542))))))))) (q (q (q (q (q (q (q (q (w 0x26844a0820d1212 0xd9403484cf119e 0x136446044cf855e 0x12d40238b548f57) (w 0x1cfc4e587731c9e 0xa446e587eb0fbe 0x43c53088490d22 0x1b3c13c85a69053)) (q (w 0x3c2c76a85710c76 0x3d8c6f4482f8b5e 0x21d42a584f71b52 0x3aa45d682d905ae) (w 0x1eec5bb85630902 0x1fa445c873f1396 0x20a41b087eb0fbe 0x215c41788490d22))) (q (q (w 0xf3466983591542 0x232c45e86a71182 0x2cca240c8310d32 0xd8c3f48a450f76) (w 0x2124348829108ea 0x215c131882f14c2 0x22e466983591542 0x147c294887517f2)) (q (w 0x1eac240851d0a4a 0x22f446588d50d32 0x133c157836500d2 0x11d659e87aa86cb) (w 0x1072240cb3d19a5 0x300c2b285210522 0x1e244f587bb0746 0x10763f587df0fd2)))) (q (q (q (w 0x3c2c76a81f90739 0x22e420e86910b5e 0x2a8442b82630616 0x11d4418848106b2) (w 0x22f446583650a4e 0x133c1578069167a 0xc2e26c8962855f 0x29821b2c2af0751)) (q (w 0xd9448c82951e1a 0xabc462806912fe 0xc1408c8a1280d3 0xa446e542af81e6) (w 0xe821b2c3a3073e 0x2c64229837104ce 0x12ac32286d911aa 0x1fac3c488cb117a))) (q (q (w 0x58a1cec7df13d6 0x1cfc06e813d003a 0x59c045841d8e92 0x11bc5994167865a) (w 0x2345ae878e88eb 0xa1c530408d8316 0x43c45c8b1f011a 0x14cc258887501fa)) (q (w 0x2304235846d0f5a 0x1a9c6d685630aca 0x233c42b88cb117a 0x12063988502811b) (w 0x10546c78b8517e5 0x14846d685651822 0x1b7418544cf8a4e 0xc5a398c5270a07))))) (q (q (q (q (w 0x133c425478f83f2 0x1941f448299812 0x20a64d08828905f 0x28fa45ac065176d) (w 0xd345d348c780ca 0x27864f58c10938b 0x284e3f487bb0fbe 0x12ca50ac5f51359)) (q (w 0x136441d4a1987d2 0x26244be89af0af2 0x1a436c8993126e 0x2e92519c6850aba) (w 0x28cc51fc86506b2 0x1ce42674a338d0a 0x1dfc3c189cb13d6 0x2f5c1b3837104da))) (q (q (w 0x14842b28bf30526 0xfa43e8426d8a4e 0x22d435e84b10c52 0x1cfc4e589eb0f9a) (w 0x9b43df87b30f12 0x9b62bc85bb0a4e 0x113440087a31551 0xdc629385651822)) (q (w 0x1ecc4e589eb115d 0x9b41b8c52706e2 0x28cc4218a3f04db 0x157403486d91326) (w 0x25f44c489370c8a 0xe8a314c685135e 0x16ec54588af851a 0x1e244f587e30d22)))) (q (q (q (w 0x36b43df87b30f6e 0x18a4207c40f0a4e 0x1a432286d91326 0x1a144be89af0aba) (w 0x1a1459e898c8c53 0x18a631489af12fa 0x23243dbc34d00d9 0x1a443ef87ab0c16)) (q (w 0x12ac36e8b1911aa 0x1a445d86ef119e 0x13643db47e38aba 0x23043f18f0b1daa) (w 0x157403488bb0dde 0x1a43778a268fc7 0x6d429e48bb8aba 0x176c547866d081a))) (q (q (w 0x188c1ed8915079a 0x133c3d68531095e 0x159423588bb106e 0x247c2938a130ac6) (w 0x1bbc3068c011812 0x157403486a70c8a 0x1d7c39f87e30c52 0x1f7c4f589cb0fd6)) (q (w 0x133e34887e90f76 0x12bc25880450f15 0x285418586f30a7b 0x191c2368a270dba) (w 0x272c2b1856509f6 0x1fa43dd87df13d6 0x1cc451346f38d22 0x289a379c6f30e63)))))) (q (q (q (q (q (w 0x1b744d645038a06 0xedc29e48bb923e 0x268c1378103116a 0x1a9c34384af0962) (w 0x1f7c4e587eb0e7e 0x1fa43dd856309f6 0x1594414846d0d22 0x1fac39f86a715ea)) (q (w 0x1eec3ef89eb1396 0x9be37986910fd2 0x364030888b1b4d 0xfa425981370276) (w 0x1cfc45a87df1396 0x20a620a853d8fd6 0xef44a68b8d1221 0x1a1c4d188bb1052))) (q (q (w 0x147429385250a3e 0x1a4435386f304de 0x1b741a9887084df 0x28c4048a6a8de7) (w 0x2f7c43d88f50aa6 0x217428c8109021e 0x1bfc48a8813106e 0x12c407e85030de6)) (q (w 0x11b423987ad09c2 0x1a3c3538c091176 0x1ff2281caf50aba 0x28e249bc86b0696) (w 0x13644bec86106b2 0x255c1a5806c931b 0x2f0c20649af90c2 0xf347a985c9036a)))) (q (q (q (w 0x7a403282169467 0x28cc422810f07d2 0x1d543c8898d135e 0x2c9c32588eb07c6) (w 0x9c41ed8045126e 0x2ecc29884af0962 0x17d450986ff0f5a 0x159423585030d76)) (q (w 0x1a3c3538af50ac6 0x27ac4e587eb0ebe 0x1a443f487bb0fbe 0x18a43f184cf04de) (w 0x1bca022c55d00d2 0x9dc5ba41e98a4e 0x17c1ed8ab10186 0x1fac39f813b0966))) (q (q (w 0x9c605187df1396 0x43c0c386c7177d 0x2f7c051827101fa 0x204c404846b0a32) (w 0x12040a98e8b0ace 0x245441b885d10f6 0x1cc40f489110dfe 0x147c2948c091176)) (q (w 0x11428e85270a4a 0x1a3c35384cf04de 0x1f8c314855d00d2 0x11634887e90f76) (w 0x64137c47b04e1 0x2efc0a98809021e 0x20dc42e887b1026 0x1cc40f486ff122a))))) (q (q (q (q (w 0x196432882970c46 0x11bc23a85670862 0x149c2948c090c8a 0x1142158dad0a3a) (w 0x1fa43f387bb0fae 0x1a434786a70d22 0x247200cc7e30aba 0x1bbc306891519c6)) (q (w 0x3b5422587b6808b 0x170c2dd80451246 0x1a43f180190b5e 0x12f200cc6290aba) (w 0x7a62ae80458956 0x18aa138c68711cd 0x13ec2b141d983b2 0x1b644b143e38a3e))) (q (q (w 0x2cf44ae8579099f 0x298c4ae450392b2 0x1a428188c08beb 0x640998bd50aba) (w 0x18ae26c897d09b2 0x2bd44ae85030739 0x140e34887df1396 0x10545fa83e90e15)) (q (w 0x22d402186f39342 0x1fac39f88cf1096 0x2bd46d6856507c6 0x1fa43dd87df1396) (w 0x38c62747318d22 0x15fc2bc8571133e 0x18342ed839d142a 0x140c1e687310db2)))) (q (q (q (w 0x1a42b28dad15ea 0x1f044e586290aba 0xf8c31587df13d6 0x6434887e90f76) (w 0x257429384ce8a07 0x15e62928828899f 0x1cc61ed84ad1d55 0x1cc42c981d90b2d)) (q (w 0x159c235853d0fa2 0x15c44cf857909fe 0x253442889ad0afe 0x1b6430685db073a) (w 0x1f7c3e087eb0e7e 0x149c3f487bb07c6 0x76634884cf0a4a 0x1a444d089411051))) (q (q (w 0x31dc7378aa0873b 0x1a1c24e88ed092e 0x18a4256813701ae 0x1a64294888d1096) (w 0x1a3c00c839b0dfe 0x256a29ec55d00d2 0x1a1c2cc88ed03ae 0x242407e871d0c46)) (q (w 0x272c29e8cfb0966 0x223428e87df0f82 0xe6c37f86990a52 0x10ac3f5873f0d1e) (w 0x764467884b073a 0x18ac2678629079a 0x140c292855d00d2 0x1fa43dd801907c6))))))) (q (q (q (q (q (q (w 0xb0c60b453d8d22 0x157435a80688af3 0x125c78a453d8a7a 0x15fc63b82430d62) (w 0x1b46758d1d039a 0x26642b88f530b92 0x1a641ce842b0a7a 0x1bfc467884b111a)) (q (w 0x14a426783cd03b2 0x1a3c281851d0a4a 0xe6c314855d00d2 0x1fa43dd83e30c56) (w 0x104a0ecc0190d22 0x4dc09d84b50082 0x2124196841d07d2 0x29841458291148a))) (q (q (w 0x1a9c4658831176a 0x11d41f187eb0e7e 0x158c3ef89cb15ea 0x1fa43dd856508da) (w 0x22e2020cb3d0d22 0x368c311871d06ca 0x1f5c3f587890d4e 0x232c3b086990fce)) (q (w 0x1fa43dd8475117a 0x59c424439d8d22 0x1d241458291148a 0x11d438687250fd6) (w 0x59e34887e90f76 0xe742af841d94c2 0x22f4465883110ea 0x14a459e851d01ca)))) (q (q (q (w 0x191437f80410a4a 0x1a434783e303b2 0xe6c31485750aba 0x1a443f487bb0032) (w 0x87c17f40418c56 0x19b4206867d0ae2 0x37541e685db0afe 0xd8431180fd07b6)) (q (w 0x2ecc29884b1095e 0xdc412a87ad1172 0x233c36c860d11aa 0x1a3c35388cb1062) (w 0x27ac314855d00d2 0x76623589cb15ea 0xb7409e82d11065 0x6d46d4805f01ae))) (q (q (w 0x176c547857f081a 0x12bc1ed81e9079a 0x1fac3b8873f0c1a 0x158c27b87df1396) (w 0x1fa43dd856508d6 0x2dbc1d1421f8d22 0x132c30b84490126 0x22345588e6f18ee)) (q (w 0x10c3d684e10a66 0x21ac4d0884b0d32 0x1a9c0ec821f0dfe 0x18a42ae80690d1e) (w 0x18ac3f587890736 0x272c57a8dad0082 0x642b184f70fbe 0x1fa43dd856508d6))))) (q (q (q (q (w 0x23440640438d22 0x1f7c4e580191062 0x11cc32280410c56 0x1fa43dd85650086) (w 0x640218b3d0d22 0x61c1c988b88087 0x28c13780fd021e 0x54c34885191bd2)) (q (w 0x203426f818b0a3a 0x21d436c88cf01ca 0x12ac4188b1910ae 0x18a42ae80690d1e) (w 0x14a4020862b0032 0xb4459a408d8086 0x6d46d480d701ee 0xf342ed8a8f0afe))) (q (q (w 0x1834438851703d2 0x1dc42ba86a70db2 0x24e29386910fd6 0x1bcc14980270349) (w 0x12043cf856708ee 0x7664d089410e1a 0x31dc0f4ce6f1561 0x1a640a981d90856)) (q (w 0x1bfc435884b111a 0x157434786a70126 0x1fac3af873f0736 0x147434887e90f76) (w 0x2cf4294851f0a4a 0x18ac0208043011a 0x64314855d00d2 0x227c18283988083)))) (q (q (q (w 0x290446f88fb07ae 0x15c4343820d0afe 0x16bc1cd8b7b12c6 0x1b64322801909b2) (w 0x18a4306855d00d2 0x10422580410f56 0x32342c58a2a8087 0x3c4c16d849d09ee)) (q (w 0x87445c8ce70712 0x73433d85711192 0xf34547857f039e 0x1a1c43a88b71182) (w 0x6441888d516e6 0x1b6402180410b5e 0x18a4306855d00d2 0x24e207826c811b))) (q (q (w 0x20f4430895912c6 0x265404941d99256 0x3c3c49d884510ce 0x7641e6857f0ae2) (w 0x6404685bb0b5e 0x1b6432280430082 0x18a4306855d00d2 0x3dc1ad81d0811b)) (q (w 0x2a3c2bf8da901ea 0x23428b8045079a 0x16bc314855d0c1a 0x1272022c0430082) (w 0xf12046c68105aa 0x126424b8093802a 0x347476486b1011a 0x3d4c0368aad0afe)))))) (q (q (q (q (q (w 0x3b541e686990ae2 0x1147858cbf0dfe 0x1574034868f0086 0x16bc00c839b0c52) (w 0x350c4b140438082 0x1b643068f0f0ae2 0x2a8403640458b5e 0x3c4476a869919d6)) (q (w 0x11478586ff0896 0x10c28e85270a52 0x18a400c839b0082 0x662ae80690d1e) (w 0x15942b184fb1769 0x10e31285308083 0x237a022c8991561 0x11443041d9932e))) (q (q (w 0x1d841b24045902e 0x2234444846d041b 0x2a8210fc13317aa 0x205c46f807f112a) (w 0x11ac323847309b2 0x11cc40f820c84db 0x9b40c8864708da 0x2f5400c83e3043e)) (q (w 0x6466d685650266 0x2c820a1c8970285 0x1bbc6ab421f89b2 0x17743068a2704db) (w 0x157401c8a3885ab 0xe7626c8019144e 0x19146a2811512c5 0x4543438190822b)))) (q (q (q (w 0x13dc26c839d0e32 0x1fac3bd87890ac6 0x1eec3ef89eb1396 0x64610f86910fd2) (w 0xb52207c6871415 0x45600c84d9022a 0x66c0228cfd10fd 0x218408a8d9b102e)) (q (w 0x158c23584f709b2 0x1dec0c880190aca 0x1f7c4f589cb0fd6 0x87c34887e90f76) (w 0x8940e28e1e808b 0x39c3cc81f1149a 0x68c15a814301e2 0x24546cd881700fe))) (q (q (w 0xc3c23584d905aa 0x1e643008a4c80ff 0x28e2073c0f101ce 0x1fac3c480e70e2a) (w 0x11426c88fb00fe 0x87c3f487bb0aca 0x6434887df1396 0x1fe7188ab0808b)) (q (w 0x2e9c34280391235 0x144c3438cc081cf 0x19ac22d88390a0e 0x177437782b704da) (w 0xe448a40f18c1a 0x1c5447d411591be 0x44608888208287 0xe601c8a4b11e5))))) (q (q (q (q (w 0x13dc2b38db114c1 0x6463068d450db2 0x1a420cdc6dd1891 0x6460c881a3995a) (w 0x87e43c8b8d10f5 0x39a0c8c5dd0321 0x45401c88d913ea 0x64104855d0d0e)) (q (w 0x11429485270266 0x20c2f48e768073 0x39e36c887f10ee 0x39c26c89d511bd) (w 0x45623a820c81cf 0x257446f835910c2 0x13640998bd512b2 0x149428e801901ce))) (q (q (w 0x1e2402285290a3e 0x1a443f487bb0fd6 0x149c18586870072 0x13640ec4039808a) (w 0xe402285290d0e 0xe602285270616 0x1202022c10f1a01 0x1c42073c6510862)) (q (w 0x23a20ecc0e101b6 0x104a15ac91f069a 0x36b425a844d09f6 0x2cca16ac5650ac6) (w 0x1ac16a8dd308e2 0x36438487070e42 0xad449082d5803e 0x1a9c09b813b0bfa)))) (q (q (q (w 0x43c17083bd0412 0x1dec39f89cb0f76 0x1a443f587df0fd2 0x6435386871346) (w 0x24d46bd42b58072 0xc2e36c8c9113aa 0xb841de83e30229 0xf8c1ac882a87c7)) (q (w 0xc2c425846d0827 0x1eec3f587890aca 0x1c6441688470fd2 0x20cc15a86910fbe) (w 0x212a185c6870072 0x147429289d50826 0x211c41688330616 0x1f7c38c87eb0f12))) (q (q (w 0xad434887e90f76 0x2982185c6870072 0x37ec2b28dbd0166 0x1f7c4e582e1077a) (w 0x7c34887e90f76 0x64434289888167 0x82435382d51342 0x1eec3ef89cb0032)) (q (w 0x1fac39f813b0fd2 0xd6442944138d22 0x2ac442c444b90ee 0x11341ac8e12889b) (w 0x21aa226c6d91bde 0x112c22688ed06b2 0x147438c83bd0826 0x1f7c3bd85fd0166)))))))) (q (q (q (q (q (w 0x1fac39f81370276 0x1a1c185810f0d22 0x6410482b505c2 0x7c06c8dbc8827) (w 0x9bc1348cc0889b 0x237c40781530316 0x39c2b3426990b2 0x1f9c3eb87e90f76)) (q (w 0x21a45b6872301cf 0xd84225826906b2 0x394226800b0202 0x1474292851f0826) (w 0x4ec2fe801f0166 0x1a9c185810f026e 0x1a641de80190412 0x1c643f5873f0ef6))) (q (q (w 0xb8415a86910fbe 0xd3441940b38d0e 0x9a601c88370d0e 0x9be3488bb10fbd) (w 0x1f7c4f580b30db5 0xad601c82b50d22 0x21c4343835911e5 0x4ec4d685fd05aa)) (q (w 0xad4087813704aa 0x1dec39f89cb0f76 0x1a443f587df0fd2 0x1a9c17083bd0166) (w 0x1272059c0190412 0x1a1442142b581f6 0x178c1e6840c85ab 0x104e2f18e5e8617)))) (q (q (q (w 0xc0c1ab8ca71541 0x20d400c844b8586 0x1fb2226c0b30072 0xf3441e447181da) (w 0x210c23bc1c91c0a 0x6434388330d0a 0x27b2267c0391096 0x104c16a450386c2)) (q (w 0x20f474e88070102 0xb5229ec3030c4a 0x21140f982f71b3e 0x214426786450a7a) (w 0x20cc18182c3089a 0xe441a80190d0e 0x3d5a134c2690166 0x35fc238444d8072))) (q (q (w 0x113418181a71c5e 0x14a4428882d0726 0x6435382690a4e 0x9a60598039106a) (w 0x2cbc16582b511bd 0xee452c8b63092e 0xf443208e0f0216 0xe045018023198a)) (q (w 0x32ac18486dd06a6 0x1aec34388d711b2 0x2cc00c855d0956 0x2e9a011c03900da) (w 0xc2a078c01901e2 0x2e9c040824107b6 0x159456e846b101e 0x23b446f860b0f66))))) (q (q (q (w 0x1a1c47988d901e2 0x1b413880190046 0x4404940238072 0xcc42a5868101e3) (w 0x3aa431a824309e2 0x2c6c1b08bad0d9e 0x351474b85731092 0x157425586d91922)) (q (w 0x1a641cd803900da 0x906295830a8217 0xa2c3ab81e51161 0x1f0453080410c96) (w 0x1fa43dd85650fbe 0x10fc42c42b58d22 0x2bd447282b50663 0x203c040856508d6))) (q (q (w 0x43447688df01ca 0x23a4258810910ee 0x1f7c4e587e90f76 0x20412082090d22) (w 0x23b4072880f11be 0x6434388d70216 0x11ac3ef89cb0166 0x1eec2b184f70aca)) (w 0x9a401186910fd2 0x217 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,421967749342159459622661945971799740268548),(3,93702598165064096694992915),(4,193528073035870),(5,19949194611137382822494212),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,1139503072822435927),(17,626452066004865570943399551040),(19,10920940892388331790341),(20,515044718053547161499015979150),(23,9335092931777203462169),(25,108313439338637),(28,9334741618567454400599),(32,1010265461698437987236542169117),(33,14093884491596093415511),(34,10330568524685056909337),(43,13429788191944442781740),(46,59848285192545700758487175),(52,9445872499601592754263),(54,1139537711398584407),(56,9335137994713458876569),(58,62870046267194771252543621),(59,106394844211610677685182492),(63,76471347316696071628103830),(70,619039238984782303666764161189),(72,62870636653085369849487502),(73,8043730788922128744580),(75,66799497952345728448790661),(78,9961593115210722435078),(79,76473081297118850762317849),(89,9334597494033059864631),(100,28412155085388391460806675),(101,1878015339741216787),(106,968373436358566035),(113,13209454081026391023695),(114,544997684298653713),(115,4203859268754592015650423095596728113984716828),(116,9150490364359119806584),(119,1148554810352271544),(120,981900731069595794),(128,1396149973036507155),(133,5172640900997180823680791213752407),(136,14647106643980540108804),(138,479170744036687511012086748975743252226077),(143,307042076661112988414421516332),(146,8523395679382683246727),(150,963870386419859607),(152,7748727289405614060789395989651518),(156,2039832),(161,8449509605201593663542),(163,5192928284428608827111724813131863),(168,549700692145356836058130727057),(169,1139532766213562525),(170,42540468506031606729310577847688413342),(173,391848905870336025),(174,981886983952621719),(179,90553272473318816195932286611188529421182577506721808),(182,756683909819277361),(186,8301958157414907936913),(191,67405731727066671241920652),(192,345764107516461582118808967110381446242440),(200,5172640919437284362267679244689473),(201,9445872482559229943961),(205,9408979019154379514015),(209,23690420328),(210,1261030437329993745),(211,100617462030469),(216,1148554809747972277),(217,1085494517078286505),(219,1387137825308483604),(220,89464348029149190027550728),(222,2039904),(223,10773348923201055662084),(236,15089733919008555704326),(238,108203325431501441642864647),(240,1396172513696210991),(242,10846928735012546469894),(243,10847144907794660253702),(244,9408979025750442369181),(253,1040455772629491847),(255,70126220951332925597876358),(256,38387453493357689371549721),(262,6490650879657268016648745269076023),(270,38387195238940657437827097),(271,77078356052819889910890526),(272,436900847075991600),(273,4685981958111478120535),(281,9408924951217289207968),(282,1751958533056086060),(285,279807395833728110513388732462),(287,1010265462141191375150966882370),(288,846820205549123896657387962455),(289,12483674284),(291,11807303351597028188180),(295,1040432130579177619),(298,12618144956902162227225),(299,15033368672),(307,1720444882952527919),(308,9334597494033059864600),(310,76473450484245892672528553),(311,4464580491881843449881),(312,126455917781094),(327,175926222888977),(339,226501073223688),(340,106115355779241),(341,102266461036689),(342,9187518997881305768086),(343,1144014922814054553),(344,132504104681649),(345,1540300898059345987),(346,90553272473318817193035842472304552406638512782417926),(348,4685981958109330391088),(350,1035941177416278159),(352,11437445244293988294681),(362,125354527105048),(369,2398355982998929981462),(375,1148554809681158351),(376,1855552871975321687),(389,8449545644995675234440),(395,9408884439712303276198),(401,122106193731489567728869417),(408,5131964667188112933760303773417500),(412,124258908332187),(413,14906410433264178700329),(415,12953436317),(416,1139536614638862500),(417,12148129949),(419,14094456496581216231489),(423,7342632904285098229892),(434,14906410425567597305911),(439,262474118335261271873208705030),(440,69825498636367),(442,572008835561480223),(444,106115691282591),(445,140200686117036),(449,16711581748),(450,3468379737509561810952),(452,105015642783903),(453,140200551833772),(454,140200551743647),(459,76775644847480476873769104),(460,76773873924016205959708820),(462,9334741618566984556608),(468,1139533863980048480),(473,31434026881047496273068040),(474,1148548761762881695),(475,262474421489161483201370275844),(478,1491011),(480,108311694327940),(481,109411205955716),(482,116008275722372),(483,124804368744580),(487,990907380232790149),(492,1026932878649892996),(496,1468220762757849127),(497,58492522465415955934079109925628731421),(500,15089828501747556081668),(503,16107970672),(505,963883583378350214),(506,1035941177416278150),(507,1035945575865442438),(508,168797668150216573936684183444274720972806),(519,12080849017),(520,1139547058119573532),(521,76473007604735746594119816),(522,15053020595190753755202),(524,112709740839044),(526,11053866268715675805167515455467349782857859145744),(527,113809252466820),(529,810742502202318997),(530,120406322233476),(531,69520355926838176094994600),(532,869295344739147911),(539,574474000446768719124063371396),(549,1148557005482795177),(553,562209112598835056074680792395303723843613),(554,544992731194359816),(570,1585329197751574557),(571,76473450452692655116845080),(575,247718871904206868),(576,307041169708493860410606764060),(579,227059285344343),(580,9335065921172810416158),(581,991299),(583,122406174390860263425384454),(585,1080989268317118505),(589,1017933926738911410),(590,1031445275041407124),(594,5172640921854877449831331848855574),(603,3468379737509561810964),(604,292760365736050708),(606,1008923977698181241),(607,122608969900183),(613,125908712800453),(614,2150098845719447346883892655210500),(622,1540314094212227159),(630,2892057),(641,860257354125074454),(642,77380587593330427192877152),(647,1540282755445891091),(648,633901773380099974109601497269),(652,9335083938325132976273),(656,1585336894333083677),(657,1585320401323122719),(662,1585320400517718047),(663,1144031963700273247),(664,1720444884026613847),(665,1540281106178498585),(666,38387453524891684332757014),(668,188029844250711),(669,8560113501852780404871),(672,3468379728163981434902),(674,3468379729265103708185),(682,100615985537171),(683,1139536062197997632),(684,1144037465621446814),(685,1031423831812808851),(688,950363987329343654),(695,126459139006566),(697,15436906723),(700,9408979012556504359093),(702,855784546662424726),(712,42540468506036745180548264432834895937),(720,138004615659676),(725,479170744320658579344101478790298560110621),(754,1139547611097276600),(757,14906410433264648798273),(760,136352931709024),(761,9335092958717990576297),(762,8855337941833492209705),(763,13577312605488242360365),(764,544992735825420310),(765,633901773564580930594052513960),(766,11437373169105750794247),(769,14905541226988472623148),(773,1860056472676524126),(777,1540284404713381913),(778,9445881522748665749687),(782,1080994217999302828),(783,1135039063399170220),(784,1135037413527748780),(787,77078356093358340247363729),(800,77380661434356521609183406),(801,1144046262788145326),(804,9408915964911775596741),(811,34156213156237184156172336),(819,1697926886091186270),(841,176473294159880),(842,62871669684264296399380622),(850,1144052860663316666),(860,5192923329041194507832875638333492),(865,1855536378965319711),(866,38387564200851427920691238),(880,1720444882482896927),(884,9445881516149313994911),(888,36997716954740925359774937684648262051865944965124),(891,10330568524684251570193),(897,1751936540138848260),(898,3481897),(900,1787965337157812228),(901,1261030437330010129),(903,1823994134176776196),(904,1842008532686258180),(905,99516138307731),(906,1031424932129874068),(907,31435871731111196889497625),(908,1860034479222349855),(909,11843318661460032880688),(910,9408965508355497320607),(916,3350797),(917,3318031),(918,3481873),(919,3547409),(920,5679649156072255228988891484184601),(921,17047412862),(924,3449113),(926,3514649),(927,3547417),(928,3318043),(929,3350811),(930,3416349),(931,3514653),(932,3547421),(933,3383583),(934,139104932503616),(935,3547423),(936,14647165178680061501444),(937,3252519),(939,3350823),(940,137454121869490),(941,3449129),(942,163279154626568),(943,3547433),(944,14942340130748496445506),(945,1783483730447679532),(946,1819512527466643500),(947,1842030525603495980),(950,238710573137821704),(952,3547445),(953,227052842434582),(954,1400689309610598431),(955,1148557009173881015),(957,3547447),(958,4787215711312213245700121644335272),(964,3547457),(965,32040297760945562395926534),(966,3318087),(967,9408884439712303341743),(969,1026900988382969909),(970,175926222856209),(971,14610298737421724516418),(972,109960961769604),(973,864771401797632064),(974,1134987379439861884),(976,292760365736050696),(977,3449175),(979,5132036482521614609736889760186520),(982,2515281262251981717995589676318748),(983,12953493678),(984,1143994578694602878),(988,34156213174255431157792848),(989,3514721),(990,1080944183911415920),(992,3383655),(993,1616862092798517342),(994,3481959),(997,572010485298987070),(998,1441221704109383721),(999,963850593599782998),(1001,4685981960310971154480),(1002,279807093712985176152765308945),(1003,3481969),(1004,819735405523927094),(1006,1035947774888738918),(1010,855786745887121574),(1014,684627416702812184),(1015,1008886589873487968),(1017,3121473),(1018,4685909891716514758676),(1021,8523301086745796616327),(1022,131953475919984),(1029,131957302001805),(1034,8523251547150365327510),(1047,123615875086324775648419849),(1052,77380587593330983257620649),(1053,1026930674324283433),(1060,66527433334846),(1066,4685909891719199383574),(1071,1117012568181407864),(1081,4685909891719199383577),(1093,1012738319093439244299231444996),(1101,175930383802399),(1102,3579091732646768853000),(1104,1585336894333091927),(1105,1261055727171215367),(1106,1148554810352263352),(1107,138554573168781),(1108,1121500773102297223),(1109,1148557009375518910),(1110,824258248953725061),(1111,175926222889001),(1113,40047699464041621140919992578110488745),(1114,1261030437598470149),(1119,1396163717603188767),(1123,1261037035473543173),(1126,315820256148460409418912161102249963167880),(1133,77380587629366378084737121),(1134,238048428613654),(1147,633901773564598946640957022377),(1148,210560637919254),(1155,76473450452716845110640761),(1161,69824827285535),(1174,1008928926440464542),(1175,13208440776058035019846),(1176,77380587633869427754893516),(1180,77078282130749907755303060),(1182,567037293304356864596162691204),(1183,89464347790445215033270289),(1185,9408668240540568223894),(1187,1116972980930379896),(1189,119687567144357779625852969),(1191,153941627314198),(1206,623980117149097099099533393950),(1221,945879886450987568304639893526),(1235,76169447894168094276288566),(1237,8560329705973257527431),(1246,1139543212245655678),(1247,1540287703919812687),(1248,8855473083358559150134),(1249,855785096552554646),(1250,139103523315833),(1251,3579060201952221798408),(1252,12618009843414641926169),(1253,3383639),(1254,3383607),(1255,1265545583842869270),(1256,154485544902678),(1257,279253415144636436),(1258,9408979020803646857375),(1259,3416445),(1260,1071984270166614182),(1261,1720444884228038718),(1262,544759509646406076895413289100),(1263,1148557009375207605),(1264,1860180168674123855),(1265,423386195406536712),(1266,113260906135695),(1267,77380587638373577205186729),(1268,1153061709319864540),(1269,3383679),(1271,981885336094474395),(1272,1148557009912430812),(1273,8744567407048492089396),(1275,3894693116733389137702011645493312),(1276,16711680064),(1277,12885884992),(1278,16644251768),(1279,1253496),(1280,16711352344),(1281,9445881522746383933623),(1282,983064),(1283,77380587629366377950445736),(1284,2892061),(1286,2629929),(1287,1860056471602651158),(1288,31435871731111196889522201),(1290,210023767433310),(1291,1589822351347335190),(1292,123625283020393905364606980),(1293,4685981958111478136912),(1294,9445881521098123124895),(1295,5172633491494854327299237135769750),(1296,9408668240540568117398),(1297,9335137996365948010692),(1298,950360688592978068),(1299,12886155328),(1300,833201119059836952),(1302,8560329705973257527465),(1303,23689961520),(1304,436900846270685232),(1306,1148550411634647238),(1307,12215066678),(1308,13423247481),(1309,4685968442362645954608),(1310,35737819144214),(1313,226505905651792),(1314,262470492037476332793191841836),(1315,77078356138427326098120900),(1316,109413554888838),(1318,855784545856987271),(1319,9372026978707803414633),(1321,3416373),(1322,8855464059666629992472),(1323,8781695141206178586793),(1324,7010591510958125162646),(1325,210560839303216),(1326,1148557009912398008),(1327,9408979025202364457129),(1328,66527433334832),(1329,544997684298653737),(1330,950360688727212182),(1331,1955517017344461406220),(1332,131956697145456),(1334,227055460081686),(1335,194070111248406),(1336,572010484829126678),(1337,10478313637148706897932),(1338,72845197092194933510815880),(1339,16711745622),(1340,20871389246),(1341,15302459517),(1342,15302459572),(1343,21476286529),(1344,1540287703248461831),(1345,27649384510),(1346,1035953269896061033),(1347,5152286701149998147341654684778638),(1348,1044961022799585444),(1350,1544804498760589406),(1351,9335137994714801275044),(1352,1040432131384615062),(1353,4169428084752130891798),(1354,227055460081734),(1355,1153061709319880926),(1356,479170744320658579344101550848992109666333),(1357,5829855722268025618455),(1358,76171182117838041390874820),(1359,623994324093810174514053849224),(1360,16980025518),(1361,115461875015701),(1362,1062275868309898563590751469634),(1363,828762948898160788),(1366,9335097462319832735945),(1367,76472749255711232621019190),(1368,16979968157),(1369,194072325898302),(1370,1148524020133961878),(1371,1126024165750956215),(1372,3514711),(1373,6641530511650326749316),(1374,1022608598670481769261687382103),(1375,8855464076159304409142),(1376,9150490359409638965264),(1377,16913301704),(1378,436900847075991614),(1379,188572754493532),(1380,140204578291884),(1381,2039894),(1382,16711598134),(1384,17047691390),(1385,900806792731369495),(1386,16913473660),(1387,16711483432),(1388,12987016795678822875185),(1389,1139516820879122599),(1390,1585329197751713809),(1391,193528073035868),(1392,69824827367455),(1393,3210026233039891406868),(1394,1121496924677243028),(1395,1153058409375260853),(1396,1157562001888608368),(1397,9408830389920510238877),(1398,125356539822133),(1399,900799097895395409),(1400,154487894016080),(1401,1121500773102297238),(1402,188022797295683),(1403,2287643984011888607240),(1404,125357210992693),(1405,1080990367828746281),(1406,9408965508355296051359),(1407,1261038134985170951),(1408,2629913),(1409,77378632022261646301052944),(1410,2398355979149095649300),(1411,3579082729298489434143),(1413,1153061709319880894),(1414,115461566069896214288719937),(1416,1044961022799282309),(1417,138553766936629),(1418,175929444278313),(1419,693313524393284977233418723336),(1421,137454121574547),(1422,10478164999671319339020),(1424,15302459513),(1425,633902378470253114327802568758),(1426,74960817064825511073480744),(1427,1720444884228038750),(1428,138555176222816),(1429,9335137974922383663249),(1430,1144019871287582878),(1431,963857191877664901),(1432,77077544414117043620905126),(1434,66497561474192870334038068),(1435,1144046262788087982),(1436,8781695141208258961583),(1437,100617461989529),(1438,66528037314601),(1439,1585335794821480477),(1441,1044962122310148135),(1442,8523224525002509770911),(1443,1157564208629153856),(1444,1612398074985766950),(1445,9408708773487305965734),(1446,1035937873579024425),(1447,1044962122310688903),(1448,1022418282630906004),(1449,1067447680156934276),(1450,14942159953224739758086),(1452,8523224525002509566087),(1455,1135012670959091868),(1456,8449437547608159715461),(1457,1076461478293684399),(1458,77380661434325732129390767),(1459,828762948898250902),(1460,828761849185280148),(1461,8560194581487600410695),(1462,1148555358832672879),(1463,1080943079768596521),(1464,9408668240540769550486),(1465,572004985794191385),(1467,9445881522744840347829),(1468,1148550412104114353),(1469,1035937876733272169),(1470,16980123822),(1471,9150620954452514644009),(1472,1071984270167023814),(1473,71335072983970160288530573),(1475,9445881516150320775340),(1476,572004985794330655),(1477,1080973869852729385),(1478,1148557008100139191),(1479,1130533264211607716),(1481,9445881505701738938527),(1482,544992733207773206),(1483,15237582615368918556697),(1484,11437373174605322436639),(1485,1080989268317249641),(1486,1080990369707925609),(1487,138553766936697),(1488,16913301625),(1489,900819991635959871),(1491,15302295673),(1492,633902378470253108276461576279),(1493,563003285842878486),(1494,1153061709319749822),(1495,89464348038143194538647559),(1496,1860038328989442073),(1498,123314603042287727034376258),(1500,1657386792460812336),(1501,1153058409375260841),(1502,1117018059497611305),(1504,869299739899117598),(1507,1085493418036633764),(1508,15301812310),(1509,139653278580857),(1510,125356540370998),(1511,72846230123373860933148820),(1512,125357211459648),(1513,1139547611097137321),(1515,572008834085142576),(1516,16644759672),(1517,1540278906014343187),(1518,1153058409979240617),(1521,1148557008100139198),(1522,869299193969549462),(1523,1396185707164459033),(1525,5030552625516973389041000359534712),(1526,30575956024748621787736482106233266184),(1527,136354743689336),(1528,69520245219352135872135336),(1529,277330608654923736974124138512),(1531,1148557009375576286),(1532,9445881522747390484639),(1533,1148557009375445182),(1535,9298127387684947132540),(1539,1157565308946219072),(1541,4464580462741496823816),(1543,120960709066900),(1545,108312969494662),(1546,175926223003679),(1548,9408965510005369061566),(1549,9297974246605583335548),(1550,544992731194376212),(1551,990910128676315293),(1552,7932955736241568268447),(1554,8117513258868225253510),(1555,5172628533689108663350128387793016),(1556,138551350992960),(1557,194065480204296),(1558,14905446628855839596585),(1559,8892375605650314944687),(1560,981902380337037398),(1561,1148548762098712766),(1562,9408979020803646873781),(1563,122060220711062),(1564,69825297129534),(1565,519972560299795235629690440237428496515116),(1566,1396163716931960851),(1567,16644866134),(1568,1589840494832894014),(1569,136352931709014),(1570,1860056469454905366),(1571,1148550411030372524),(1573,1139547059999326328),(1574,138555109081189),(1576,9150670547930928717944),(1577,1867862),(1578,138555109965948),(1581,77077544396104293640642719),(1585,1004420927826411550),(1586,16913072229),(1588,31433842382079911780335624),(1590,9408965499558397796542),(1591,9297861653862831333392),(1592,154487894032464),(1593,3579091732646768836616),(1594,99515802632220),(1596,176475777458198),(1597,138551350829120),(1598,1026900988382969981),(1600,4685864843627626627097),(1601,31132238211059700178690070),(1602,77380661420845722727334094),(1603,77380661434356521609445582),(1604,139653278580861),(1605,1144052860663341242),(1606,572017632325910620),(1607,1148550411634647206),(1608,1153061709319905485),(1609,62870636662092569238446220),(1610,9445881521099398045855),(1611,1148557009911996597),(1612,7895918079571503816727),(1613,1144046262788169902),(1614,1396151622303997977),(1615,86441664383096057816621070),(1616,1396172513024851975),(1617,9445881521098123124919),(1618,7674638256168252850309),(1622,3088737),(1624,77380587552798586611278025),(1625,1035950524204638342),(1626,9335178533710866424028),(1627,9445872513900143747292),(1630,436900847076171798),(1631,1080973873006977129),(1632,981897982156111924),(1633,1085497268072390852),(1635,111225344855152483302383633),(1636,14093884491596093440062),(1638,76471310414200724954185792),(1639,68915560935102388437680260),(1640,120960977502356),(1642,1153061709118160991),(1643,8892375604550803300525),(1644,1153058409979633848),(1645,1585320400987488287),(1646,1085497268072390820),(1647,1153058409979617464),(1648,1148554810352246968),(1651,6752265023136403062824),(1652,1139547611097505976),(1654,62870636553997930703454343),(1655,1121527164602982497),(1656,10810269458237556883522),(1657,77380661294714143680905388),(1658,53198824209243672341971077),(1659,1035925232349929606),(1661,1540278906014588953),(1663,1126026915805282482),(1665,626467786025566774630070681732),(1666,77380661420840224095264902),(1667,9445881516150320775343),(1669,436899747228540953),(1670,1585320401323089951),(1671,1044962122512277637),(1673,70126147164355531113824388),(1675,9445872513898734149806),(1676,1148557009174118590),(1677,1085494518957596873),(1678,9408884439714182586569),(1680,1153058409173942441),(1681,29058670640),(1682,9445881516149314142367),(1683,1697904892972556313),(1684,8560253110688288637014),(1685,9335097462319832539309),(1686,1062977070777835684),(1687,238051851247657),(1689,15301369909),(1690,96720817879233314876301360),(1691,1148557009912316094),(1692,35738289102870),(1693,2547999),(1695,9335137996365948010660),(1698,1148557009375502556),(1699,1261055728110739464),(1700,14093884491596093464663),(1701,1139547611097530552),(1702,8523224525002509721750),(1703,1040457421293019305),(1704,27649843304),(1705,47833118335007),(1706,9445746397715199426717),(1708,9408965508355497320620),(1710,631417430230410524706970222739),(1712,11437553330685716389913),(1713,138554573168844),(1714,111225344864159681416273961),(1715,1720444884026400823),(1716,170434436251703),(1717,4685968444013859700798),(1718,125359358943328),(1719,1121496924677243037),(1720,1540284404713676831),(1722,1540300897387798553),(1723,1139547610493231285),(1724,124809201172684),(1726,9408663734191356371094),(1727,7010591510957722427527),(1728,1396163717401862169),(1729,1860034479021023257),(1730,111225344855152482161532969),(1731,1540300897387995167),(1732,8449626711987856973988),(1733,131957436235919),(1735,1540300898059345942),(1736,138553498476640),(1737,1860056470931382303),(1738,70126220757662196286144644),(1739,138552827387990),(1740,8523251547150365376681),(1741,1080973868241920017),(1742,1148557009912447198),(1743,76775645023141754001875113),(1744,106115154485417),(1745,500916249433740747871160036878566971506754),(1746,9335097462316946858153),(1748,124809335308436),(1750,193520556818509),(1751,100067638714422),(1754,1139547611097129129),(1755,8486529194685113376822),(1756,71939646596753318401589398),(1757,1071983720276615337),(1758,19948751844240868136501252),(1759,1008926177124515936),(1760,596756922297743321976731410582),(1761,14906410421716555063337),(1762,9335047910078071111704),(1763,8560118009301034123397),(1764,4685896380920115945497),(1765,14905446628856175190060),(1766,824258249356419222),(1767,105565197295772),(1768,8560329705974398263431),(1769,119687567288493311217205314),(1772,115461787683043720836161598),(1773,1135026966690889852),(1775,72846230069326266552860836),(1776,1153058409308233897),(1777,1085493417432424617),(1778,1071984270166999175),(1779,76169447754543311553478708),(1781,596757225156310956348273844374),(1782,77380661420846271945867423),(1785,1860034478551121945),(1786,76473819441645366543835308),(1788,1062975421308764293),(1789,1540282755446136851),(1790,544992733879058480),(1792,8412539543764673265764),(1793,38387859353261304466300969),(1794,9335137994714465509540),(1795,5192928282917045557590629918417016),(1796,1040457421158785193),(1797,132503634845865),(1798,10330568523584068886553),(1803,71637415024765417651994760),(1804,10367642179909596930073),(1806,9408979020804250853545),(1807,106115691372716),(1808,8449514115399096279176),(1809,70125372315538792245166215),(1810,428359293447726618612752400430),(1811,76471347316702669368975510),(1814,8264965591174996852832),(1819,77380587593330983257538729),(1820,5192841611395714041080515931176984),(1821,16711942240),(1822,7379458821943284801668),(1823,9150409306713055330424),(1824,77380661434362018496241847),(1825,9150296695278270144599),(1827,4706048928651060985213798170566822),(1828,1139547610493157502),(1829,9335097462319832473769),(1830,8892375605650314879142),(1831,1261055728110739476),(1832,76473450434699699634307231),(1834,633901773564531379452406833321),(1835,9408956492908697215096),(1837,9335178533710396661980),(1838,105015844151468),(1839,76473118411300978417803400),(1840,9335083936124767641753),(1841,9408961000907847622825),(1842,2150175607069896720337864199553028),(1843,3023169),(1844,8892371085555194519721),(1845,1148557009375125661),(1847,1148555357825917087),(1848,1130507972356915350),(1849,9335137994716479037636),(1850,9335137995816191828137),(1853,1062975419631083653),(1854,616563963369094323335022846103),(1855,636378257774015576790543966358),(1856,436899746759057456),(1858,170435509936150),(1859,9297983259302731743356),(1861,1585329197751697425),(1862,6752310067929776644246),(1863,8560226109437797523465),(1864,89162190343223924555874370),(1865,1071983718196207782),(1866,3210026236889792905241),(1867,1153061709319733421),(1868,9445881522747994398879),(1872,1261055726500126740),(1875,140204712665279),(1876,1153061709319626942),(1877,693316547372101469488722157590),(1878,105565196853312),(1879,77380587377133459648798865),(1880,70125335395027397794472072),(1881,9445881522747390468255),(1883,1080995317645164711),(1885,72845197011121893276901521),(1887,98967322140804),(1889,140204712976577),(1891,72846562344937562890952873),(1892,8560320698774204096645),(1894,70124818818631641123307656),(1895,77077581330138582339649705),(1897,93702081588658444217532423),(1899,7121271975400583823526),(1900,119860593524936),(1901,77077581330115492394139817),(1904,9445818463007429484711),(1906,77380144848956864553672879),(1911,9445872513899338244253),(1912,1148540514217820319),(1913,77077249176143169047486504),(1915,77380587633869427754893521),(1916,864796143896592540),(1917,8523220018653901873302),(1918,1062975421309026477),(1920,9408884439714383716527),(1921,11843201538727361036295),(1922,626470506219152213656863056008),(1923,15089945617330784911409),(1924,8486511172590022500448),(1925,1080956277666685031),(1926,8855446054064213532768),(1929,1022421581367271574),(1931,9371981942711529709673),(1932,8486529193585601749044),(1935,76773541770015293968515198),(1936,8486529178192438960152),(1937,626470506182335287252865065113),(1938,1035953272043544681),(1940,8855473082259047522356),(1941,1080990367828877417),(1942,136354743648309),(1943,11275272232),(1945,16711745632),(1946,16644841592),(1947,125359358738485),(1948,139653278580789),(1949,423386195406520339),(1951,6752319066331931508788),(1952,139650057355385),(1956,194065480204308),(1957,3579091732646768853012),(1958,3579060207449779937300),(1959,38386973832971925674164232),(1961,127008962584740),(1962,1040433780786299047),(1963,98966248038424),(1964,1157564208629399648),(1965,15100969012),(1967,67405252188283597323616392),(1969,1139536614974398628),(1970,123157382897760),(1973,572010485164728342)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743073 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27ac229826714c1 0x1a443ef89cb15ea 0x27cc7638ab084cf 0x188c34288ed0d4e) (w 0x99c42c87ad0a62 0x159423588ed0bd2 0x1a9c4f583710ac6 0x1fa43dd8dad11be)) (q (w 0x1a443ef89cb15ea 0x285434388f30cce 0x1f7c4f580190216 0x1b413880230d22) (w 0x2cc55740238072 0x42e01185270a3a 0xe4c2c9869916d9 0xefc1de894d10fa))) (q (q (w 0x11d43428da286e3 0x1eec28f852501ce 0x1a443f387d70fd2 0x20420e833081cf) (w 0x39c235855f11be 0x188c47680e5101e 0x2fe434c86d50db2 0x23cc47488770726)) (q (w 0x1f041b8868711ae 0x1a9c08586910fbe 0x147413480b30032 0x14a428f85250a4e) (w 0xe403682710046 0xe61a688f48047 0x1a142c8410b8896 0x1b6464881910db2)))) (q (q (q (w 0x6405980230216 0x24241c9857c8217 0x3f4084810b111a 0x1a443ef89cb0962) (w 0x9a400c80b30046 0x64622588f48217 0xcc63428e211201 0x16621dcc34d0045)) (q (w 0xa2c18581e507b6 0x29843ab89010c96 0x1f041048041056a 0x2042b2846b0fbe) (w 0x1fa43dd80e51022 0x216a15ac8fb0d22 0x42c15a83d186b2 0x1f7c4e584b1021a))) (q (q (w 0x2cc1dc81910d22 0x42e13480190046 0xc0c0c8cb671541 0x272c25880fd0216) (w 0x6401186910fbe 0x42c22589048217 0x42e01180b30032 0xe601180b30071)) (q (w 0x3f40848e2710f5 0x7246ef42b58606 0x382c0f586851236 0xd3418183451542) (w 0x248a20ec0190046 0xe420e843f869a 0x20419840398046 0x23ec47a8add1022))))) (q (q (q (q (w 0xcc430587b28663 0x8c0598019121e 0x2f42198c10b0072 0x245440980810826) (w 0xe42b284730772 0x8c19880190606 0x182c1a689288663 0x8c01c83310f66)) (q (w 0x99c1e840398216 0x27ac50a80b3121e 0x42c01c86910fbe 0x296455042678046) (w 0xc0c42483610663 0x243c59382668773 0x27ac2fc80fd0772 0x42c01c86910fbe))) (q (q (w 0xe601180b30032 0x42e36e8bc11759 0x33341c980ed13ed 0x42c47a8303034e) (w 0x3b43d8410b843e 0x24a40d38ccd0852 0x1474085852f121e 0x1b646488b228217)) (q (w 0x2cc29488790046 0x157c5b680e6843f 0x298442d839502ce 0x147435383591542) (w 0x21e4482851f0a4a 0x149c294810b01ca 0x87c48482690956 0x8c05986990072)))) (q (q (q (w 0x178c54440e58032 0x8c22580e481cf 0x47478f40e58032 0x243c0d383b902cf) (w 0x14a408580e50a5e 0x6425580390a4e 0xdc201cc0230166 0x2bd46b882b30a3a)) (q (w 0x1a443ef89cb0f82 0x7247a940398072 0x240c47d86851202 0xe401180b30032) (w 0x3961a682b48167 0x24a2085c34d1239 0x7cc1a682f70a06 0x9a422580e50216))) (q (q (w 0xb0c00c83030072 0x3f41dc40e58046 0x8c05980e50bf2 0x59c54840e58032) (w 0x149c225852f133e 0x12ac05981a701ca 0x8e01c80230032 0x16dc6038ba90ff9)) (q (w 0x3b8453a40398046 0x21fc3068b7d0106 0x64c51b8375110a 0x16cc2d78019063e) (w 0x3712059c6ef0046 0x9b447b8e390906 0x3c8441e860d079a 0x162435386ef0166)))))) (q (q (q (q (q (w 0x8c2d785b30b6e 0x2ce01c8f410032 0x20da072c5b70ff9 0x8c07280b3144e) (w 0x3ab401c8f408167 0x211201cc0b30a4e 0x13645cd40b380da 0xe41ce80b281cb)) (q (w 0x2ce3438f288073 0x120c41c85071981 0x27cc46f826d11ee 0x16dc2d786a71e32) (w 0x6434386ef0b66 0x2cc0118133005e 0xe4099802f0046 0xe4099802f04e2))) (q (q (w 0x103c7ab40399d5a 0x330477c8ea882cf 0xf3428b85071bc6 0x1a1c78c88df166a) (w 0x1a9c35d86d91922 0xbc01c839b0032 0x16cc32281670266 0x36a42bf41938046)) (q (w 0x235c10e88f2843f 0x59c01c81930d0e 0xbc13885b70ffa 0xe601181670266) (w 0x11da0b3c3cd151d 0x1364792419380e2 0x162400c81931086 0x246a0c9c0230b66)))) (q (q (q (w 0xd3448a4267869a 0x72470283cd04d3 0x16cc133c01904ce 0x32442c842718046) (w 0x116454b42b58db2 0x35141a08e550c66 0xad418fc6d90392 0x9c401185b30032)) (q (w 0x16cc42a8992856b 0x8744b14341821e 0xd040e48e05079a 0x64c13880230032) (w 0x38120c9c039056a 0x36dc47d81c9079a 0x8c00c85890326 0x1a1413341938072))) (q (q (w 0xc6c79142678072 0x2114038856e84e3 0x2c8413882d480e3 0x640388e750032) (w 0x15ba038c1930072 0x267a138c019063e 0x9c6087827110aa 0xad6455836102b5)) (q (w 0x21cc3428e751325 0x9c600c8271056a 0x240c3428e751201 0x64c133807104e2) (w 0x10fa038c0390032 0x2452085c10b0b6e 0x42c0e48f530be6 0xe401180190aae))))) (q (q (q (q (w 0x189c442410b80e2 0x20741f1836b10ca 0x193c239846d1d2a 0x2ec43bf87b30aca) (w 0x8c2de89890032 0x221462d8aa08327 0x16f40c9851d0a52 0x29544398a4f14d2)) (q (w 0x645ce8b9b09b2 0x16dc42541938046 0x163c25a4267908a 0x158a138c9cb0ee6) (w 0x1cd43d981371546 0xb560878271056b 0x26d41a0c6b31d65 0x1474294888d0a4e))) (q (q (w 0xf342c385b705aa 0x3984133867b0b5e 0x6479581c901ce 0x2ec415a42d58046) (w 0xd044cf42b5821e 0x147429488870a4e 0x398413382d5056a 0xf3407385870cf6)) (q (w 0x72401185af1e56 0x397a133c0190326 0x20f418d855b1c7a 0xd1476742b58b5e) (w 0xad4439896305ab 0x15c46878f531a56 0x640c981c904ce 0x23ea0c9c0230b5e)))) (q (q (q (w 0x270455f8e09079a 0xe4038810b0326 0x246a01cc0230032 0x29d2038c91d0b66) (w 0x3c94038808315b6 0xe400c830f0046 0x20e428984908217 0x9b4595866b08b6)) (q (w 0x245430682b70dde 0x642ae810b09b2 0x42e01c80230b5e 0x1c601189c500e1) (w 0xc2470f8adb05ed 0x36942bf867d1d5a 0x183425e83cd1bc6 0x1574255810b00e2))) (q (q (w 0xe401185af0032 0x371c15b891480e3 0x16bc6e0811b1b2a 0x1364187824f03e6) (w 0x2c6c2028da88217 0x1fec116812b01da 0x64e548830303e6 0x37d40c982a11541)) (q (w 0xbdc1a68e1d165a 0x64e18181f30586 0x13dc0c98123086d 0x2af43d989150ac6) (w 0xd3454889290a4e 0x12ac085806d034e 0x1c470e80230b5e 0x2e9a038c0190072))))))) (q (q (q (q (q (q (w 0x6418780831e0a 0x8c79280390b5e 0x64e0f58aa08217 0x22140c98e0105f5) (w 0x1a1416181a70606 0x2e9c2258f1716e6 0x8c00c810b1e42 0xf1a085c0710072)) (q (w 0x141c30a8017002a 0x64e36c8d451922 0x19f4789821b05fd 0x21dc1c48f3f04cf) (w 0x3d04343883316e6 0x36a406b82d084db 0x15fc0c9826c856b 0x136473d8de3151e))) (q (q (w 0x8c2d78a39079a 0x42c30680710072 0x7ac11340718032 0x7241a28aa11c16) (w 0x6408580710606 0x1c601c80230b5e 0x1c4085c40f00d9 0x93c08d8d948327)) (q (w 0x39a4550426d8b5e 0x2a4413684df0606 0x1a3c2558193034e 0xe403880230aba) (w 0x14bc25840718032 0x2e746d280b28327 0xe401185af0032 0xddc3f240b380e2)))) (q (q (q (w 0x289c041826d9d9a 0x16bc1048a2914aa 0xade5cd81f305c2 0xd3449185bd1235) (w 0x6415b8133005e 0x1c401180b30072 0x1c40728022805f 0x89c13a8aa081cb)) (q (w 0x193c44642b78606 0x14bc5388b7317ae 0x70476d8389149e 0xbdc07e8361056e) (w 0x295418182c31522 0x12ac01780e500da 0x7cc03880230b5e 0xbe00c80390166))) (q (q (w 0x1b2072c38b1b3d 0xade7a984d90392 0x2a4403680e51499 0x392c15b83f300b2) (w 0x36ec6a7857108be 0xe403880b3005e 0x12ac00c80230b5e 0x8e1348ba68033)) (q (w 0x23fc017ce031eb1 0x644bc8069118a 0x1c61b688488073 0x1bb400c8505179a) (w 0x8e0118a850072 0xe626880191ad9 0xbc5a340238046 0x1a44628f0911fe))))) (q (q (q (q (w 0x132a017c01912f2 0xd440cc877d1ca2 0x272c6c3887f1d5a 0x1a6c33a86910fbe) (w 0x32d433b84d116f6 0x8c483850b0c1a 0x13441348daf005e 0x1c447d40b3805e)) (q (w 0x13445bd80b3137a 0x3d92011c023005e 0x1b64157402f8032 0x364c44184df00d2) (w 0x1a3c25586910fbe 0x640348b471eb2 0x2d5419140b3805e 0x1e2409e88490746))) (q (q (w 0x39634887eb0e7e 0x18341e685db043d 0x39443180f71ada 0x3d64462897b1266) (w 0x640348b471082 0x1c3c081813681cb 0xe8c1b38c2d16aa 0x1fac39f87891092)) (q (w 0xd6443141998d22 0x24cc07280650332 0x2d1c42088c512f6 0x39600c80691eb2) (w 0x2ebc4bb81b502cd 0x1fac3af801903ba 0x59e34887df0f82 0x64462884101ca)))) (q (q (q (w 0x1dc45a819881cb 0x1cfc3dd816701ca 0x210434887eb0fd2 0x3d6401780b309b2) (w 0x231478486d9168e 0x24cc4bd897900d2 0x1ae2017c0230032 0xf4c265847d0d0e)) (q (w 0x183437683510efa 0x396c34d86770cea 0xbc5d389150a16 0xa4c40b407784d2) (w 0x21fc72881970746 0x142c72d869b0996 0x2cc77e877c8167 0x19d433b86e11182))) (q (q (w 0x2e9c3068e5b120e 0x1fac3ef878913d6 0x2dec017850b0d22 0x9cc33740e580ee) (w 0x2a841c48e710c6e 0x2cc1ab887519ce 0x1b841eb84cb08fa 0x26f433b869b0a22)) (q (w 0x27ac590860d1cb6 0x1a443f587df0f12 0x8c5bd807701ca 0x134401786ed0a16) (w 0x644a94023805e 0x24541a68a38805f 0x32fc2fa88c080ef 0x231203bc0770046)))))) (q (q (q (q (q (w 0x2ce03b801909a2 0x2462072c4d91081 0x2baa0b3c0190752 0x298c0b34197892e) (w 0x8c785801912fe 0x48c17f40238166 0x1dc26880228167 0x8c26889788047)) (q (w 0x2c82011c01900ee 0x44465040398072 0xd8c6e587630e1e 0xdb44c58d2680ef) (w 0x27ac3f5877b021e 0x38b419841118fbe 0x420ccc303034e 0x2a820eec4790906))) (q (q (w 0x1e620ccc199071e 0x2a846bf8a59023a 0x23ec43f8303034e 0x87e47d887f0712) (w 0xabe08683df0969 0xc8e09b8b5506c9 0x396a198c10f1502 0xd06376850b13ce)) (q (w 0x39600c80e512a5 0x134441e435189aa 0x36a2072c0e506a2 0xc8c431851701ee) (w 0x2a044a983cd01ce 0x25fc22588ff021e 0x1e244bd8933063e 0x1f7c4e587eb0e7e)))) (q (q (q (w 0x238c0e481670d22 0x23fa18fc0190d0e 0x2dcc08888830332 0x1a1c471831f130a) (w 0x59e00c81670d22 0xf3470281c91ec9 0x59c2db897f12a6 0x134448a41678032)) (q (w 0x6641a68f5a8333 0xe407281670d0e 0x1344795431f8046 0x36414c8dbc86a3) (w 0x4dc06e813b1772 0xef4540810f0662 0xd64430437185c2 0x8241b884d111be))) (q (q (w 0x1f7c4e5873f0f12 0xd041f787e70fae 0xdc60b386910fd6 0x50e268814311bd) (w 0x35c75084d10911 0x1cfc0b383710286 0x1ef21b8c6910fd6 0xc0c38a80ed1afe)) (q (w 0x22344768361034e 0x182a1bac8491212 0x50c4a78593095a 0x2dcc08883750c4a) (w 0x1cfc3e0868706e2 0xd0434887eb0fbe 0xc7c011803902ce 0x59c1a0835101ca))))) (q (q (q (q (w 0x8e011803901ca 0x255a072ced30645 0x64011897909a2 0x44614b893e8047) (w 0x3bea0b3c36d1b05 0x2ca18fc87519ce 0x42c01140b383fa 0x39321a0c2690217)) (q (w 0x15c42e2860d1dc2 0x73c6fc43518dda 0xd4465f85f486e3 0xd0408588c11542) (w 0xd0601780390046 0x59e1b681671505 0x66426a883d0286 0xb544b1834d059e))) (q (q (w 0x42c2e58e4b005e 0x8c01c85710682 0x43c14384b88287 0x35c16c821f044e) (w 0x50c076879903ea 0x66416a896316e6 0x7241a684d5107a 0x172c6878e4b0216)) (q (w 0xe42b8802f0682 0x50e26c802f8046 0x2d3c6df83eb1d61 0x23424c8497078a) (w 0x1fac3af81111036 0x210435886ab0d22 0x1a44628f0d12fe 0x2ab415b81b50032)))) (q (q (q (w 0x17241e6857f0c1a 0x3d4c08581cf0ae2 0x50c01c8023005e 0x245200cc02f09a2) (w 0xe12011c95f0dd6 0xbe086806107be 0x278a01cc7870419 0x113c29a40698a4e)) (q (w 0x14842b28dad17e6 0x3f4034806714de 0x87447d83070322 0x1d340a389630a4e) (w 0x16d449589590c8a 0xd6443088c112aa 0x644af84db107a 0x1cd4191406992a6))) (q (q (w 0x28441ef87730efe 0x245447d81db021e 0x17bc4ae834d15ce 0x136c430883d00d2) (w 0x644af8a7d06b2 0x25542da892b12b2 0x2a62034c8c112ae 0x2184046c77f0f66)) (q (w 0x195c23683590c16 0x25742938625052a 0x8c36b86e712c6 0x24ac46085b500d2) (w 0x255c4a9895512b2 0x8e53e801912be 0x257a034c1f7128d 0x8c269810b8032)))))))) (q (q (q (q (q (q (q (w 0x20f443988fa8047 0x173426d806d15ce 0x42c71d86e70046 0x38ec0a389628287) (w 0x1b9c26d806d0286 0x2a820a1c0230216 0xd140aa81479d32 0x3a520aac6991262)) (q (w 0x144c76c8ea906c2 0xa5447d81550a0e 0x20f44b1895d192e 0xe6c08584ab1182) (w 0x556011806d0286 0x5560aa84db0215 0x8c08584db00d9 0x2a842438b668323))) (q (q (w 0xa5429383a30efe 0x20f464088fa8333 0x2b5c0fac95d052a 0x257215bc4db043f) (w 0x66615b8ad70332 0x136c0cc8307043d 0x42c0a181550322 0x2a820aac10b1c76)) (q (w 0xc1c16182f703f2 0xdb445c419180da 0x7d44b1419991aa 0xd840c8819903eb) (w 0x7d446041918046 0x7d638880408333 0x1e1c4e587bb0a1e 0xe8403280610efe)))) (q (q (q (w 0x124c293829517da 0x218441e896312ba 0xc1c4ac892b1182 0xd640c881990586) (w 0x136c36b802300da 0x42c0aa814312a6 0x50c134806c8287 0x134c08584db0046)) (q (w 0x3e45b040238216 0x50e3178b808217 0x5564b584c512b1 0x22a0c8c6e711b5) (w 0x13444b04199886a 0xcf4158421f9306 0xac6733865484d3 0xbfa15bc019122d))) (q (q (w 0x1a344b342d580b6 0xe9c52c8b7c8647 0x21c11643418612 0x3d542d643519b8e) (w 0x14240cb43758ae2 0xf342f18586832f 0x18e41f685a486ef 0x4ec00f8136870b)) (q (w 0x78c1ef8716873b 0xea61b68d38874f 0x1ce4080839d0e21 0x4063bf8783139a) (w 0xfc64f8d3b1731 0xe7409d800b007a 0x1c6457187350192 0x323a01ec10f0a52))))) (q (q (q (q (w 0x2c4201fca3500b6 0xd7a02dc1cf16a2 0x160a0b7c16f0666 0x33409543338b8e) (w 0x14ec03d8d948773 0x93c18781f30456 0xf46310866c861f 0x344a1efc01911c1)) (q (w 0x1b5c32043e38bb2 0x103e3068cdc87df 0xfd220ec6170b09 0x346438043f588ae) (w 0x1a0c4a344298da6 0x16541f08592886b 0x10de14c83a287c3 0x3b6221fc4c50f31))) (q (q (w 0x2014593444d898a 0x23e4360444f8ef6 0x11662ef8a9c88a7 0x36f2238c019128d) (w 0x149452244778206 0x12a223ec4fd09f2 0x121e27b850118ea 0x31f2244c2c30d01)) (q (w 0x1914341885f08b2 0x109476c83c1078e 0x11663538419083e 0x1e7400c84d710bd) (w 0x3b6421f8c3108b2 0x116620c841f084a 0x3352248c25f1df9 0x13cc00b449386c2)))) (q (q (q (w 0x12b62b883ed0d02 0xdc42c185c51ac5 0x12f62b883d7039e 0x133e16b85a10b09) (w 0xce638984990671 0x1d6226ac5c912bd 0x7c411244f18d3e 0xb420645038606)) (q (w 0x15fc12d843b03a2 0x1a0c4274505953a 0x1aa2288c0190a17 0x1fcc58a452b93ae) (w 0xd8c23e45358d52 0xe7c2b3856504ca 0x3a446fd42658746 0x16d40714007800e))) (q (q (w 0x11f656889b881c7 0x159a29dc75d0431 0xfb40a1453d89fa 0xc3437a8cde8287) (w 0x156e307857e8aaf 0x1a0c4dd456f8bb2 0x145428480108b17 0xfac037840c8b1f)) (q (w 0x11443c54591891a 0x25d400c858a8b33 0xcca23ec47d0e66 0x152426543338ae2) (w 0x16861a68d628a93 0x16d620b84210a35 0x12d22f9c5271919 0x43c4e58df31686)))))) (q (q (q (q (q (w 0x180614180ae8beb 0x1b0a310c4d70045 0xa0412146279b06 0x2c5473386528c53) (w 0x76c22782e88c57 0x18de00680fa889f 0x19cc338825f0c51 0x1a0c4784629865e)) (q (w 0x1c2c2398c708c8f 0x193e2938dc88c97 0x330a32ac2a516f9 0x1aae265866f8c1e) (w 0x19b2358cf490acd 0x49c26046b3850e 0x180623386008d73 0x39a0d1c1a30acd))) (q (q (w 0xfc1f946c38396 0x184466146db946a 0x1bb64f589da8dd7 0xe0c47784c507bd) (w 0x654050869487bf 0x15345fb46958546 0x17140a146f38c66 0x1c1e36c8c908287)) (q (w 0x1c36165812105f5 0xf3424c80eb0951 0x237c1ef86468e2f 0x18de009863687bf) (w 0x1faa323c3d7181d 0x2a5a390c69111ba 0x1a643688d170502 0x190a392c6d90e47)))) (q (q (q (w 0x94472e47338502 0x1d56112874d865e 0x21323accb830891 0x115c1e845118a22) (w 0xa840d988b3082e 0x135c2f384c70686 0x41438441b3863a 0xfac4d540ff81fe)) (q (w 0x13a468d8dda820b 0x73425484430c3e 0x12640768b1b0afe 0x3b243ce83cd1ea6) (w 0xf462e48571020a 0x2ce430fc28105fd 0xcd4340475d83f2 0x1df616185710932))) (q (q (w 0x1e460e6825f0b01 0x1df42b881f90486 0x2ab434d80168f3f 0x1eac6458c248f57) (w 0x48406983f30d02 0x1e441218f010eba 0x1e7c2d485a708be 0xb0c2b880130efa)) (q (w 0x132c2ad801481a7 0xbfc19b8681092e 0xb0c2d183f300b2 0x15c46178cd70486) (w 0x10d43ce455b8c5e 0xf022d1c1fd039e 0x168a317c5831622 0x18bc306865b15ce))))) (q (q (q (q (w 0x34c2ad85a903fa 0x18bc609857f0ae2 0x15c42ad85a903fa 0x73c317455b81a6) (w 0x169c2d281fd0786 0x1ef22d1c0d30ae2 0x18bc0e7877d88b2 0x2cdc3c8838a8f3f)) (q (w 0x16a402c875d05fe 0xb0c2b8879f03fa 0x10d23aec5a301a6 0x183432d83d115ce) (w 0x41476483cd0afe 0x15c42d1875d0ab6 0xf46262810581a6 0x34c31781cf0f31))) (q (q (w 0x26aa069c3d10ae2 0x15c408280d307e2 0x185c1c586a481a7 0x41620d83370c36) (w 0x73c00883d50839 0xf463498b14866f 0xf0a1eac5c709a9 0xe2417f8059023a)) (q (w 0x107616181cf039a 0x6421ac6831365 0x17142e389b109ab 0xdf43d7455b81a6) (w 0xb0c18082f70b47 0x17142ad896e8c37 0x1a0c469455b81a6 0x1a4e468862f8032)))) (q (q (q (w 0x34c2e585c7052a 0x272c29c455b8ab6 0x34c2d786910fbe 0x1a443f587891a6a) (w 0x34c2cf85af0586 0x171c2e4895f0ab6 0x34c2e4895101a6 0x156e15b8c288a73)) (q (w 0x186c29c875d924a 0x14e6069859f0b8e 0xdc427484430021 0x10740ac461b8c8e) (w 0x41425485850a2a 0xbfc25684f307a6 0xf0c09087130672 0x125452486810c36))) (q (q (w 0x167c29c83f107da 0x41606982c30ae2 0x1454352855102b1 0x12541e984a90a26) (w 0xd6c0ac43ed89e6 0x15342a783750d4a 0x13cc1f6801708c6 0x48438983390982)) (q (w 0xb0c24a8681020a 0x110c6b143ed8ae2 0x191c1b886ad07e3 0x118c3658732883b) (w 0x7f426085ad05fe 0x3e420e44ad8252 0x10fc07683ec883b 0x125434084ad083a))))))) (q (q (q (q (q (q (w 0x34c2e282c30ae2 0x7e430f43ed820a 0x414161824306ea 0x257c0b68a60883b) (w 0x248c3ca882282db 0x5b448a443f919e 0x10fe3f58789087e 0x1a444d8816d1249)) (q (w 0x15b4062816d887e 0x154c36987010ad6 0x56426583930c72 0x94412e80890b0a) (w 0xc14352825f06aa 0x7345b483570602 0x1c4c19c84f3083a 0x17142e485af0586))) (q (q (w 0x3c06985cb0b8e 0x15c458d80ed0026 0x566348895e818b 0x1ebc19ccb6306e9) (w 0xb0c1808b69067a 0xce4121443f820a 0xb0c19ccb69066a 0x15c458d80ed020a)) (q (w 0xa541b98dfc895b 0x212c41b882d10a2 0x2572260c84d1062 0x67c6aa846b1aca) (w 0x1a9437c84ef09be 0x1f9c3eb833506be 0x1a6c7b18016833f 0xc7c37088d489df)))) (q (q (q (w 0x3c161819f1186 0x1f7c4f583350486 0x21ec6ba8928833f 0x1f7c4e5819f122e) (w 0x18f426084ef02b2 0x16b431182431662 0x10fc0b6810505e6 0x31408b811d01da)) (q (w 0x17142e385cb07da 0xcd406985af0b92 0x12b416b85711636 0x6ac2b48d5c82b3) (w 0x2ec1e98c9b08b6 0x94412e84cf017e 0x12640ac823706aa 0x3c04480d11636))) (q (q (w 0x12b417985ad0c02 0x5b400981050ae2 0x45c08e80ed087e 0x17142e385cb018a) (w 0x2ee06985af0b92 0x190a062c6a11661 0x1922068c6a50842 0x7f42d680d10d3e)) (q (w 0x97c26783710782 0x15c411b823906aa 0x2ec08280d30b8a 0x27ac1a3895081a3) (w 0xf0434881230fbe 0x322c20d84a9097a 0x17242d7841d0d4a 0xb0c34080bb07da))))) (q (q (q (q (w 0xcd40698c290ae2 0xb0c3408105018a 0xcd41ba40c58ae2 0x34c06880c50b3a) (w 0x15c41618681020a 0x30c428984a8818b 0xdd4121863d0996 0x1a6c34e83570032)) (q (w 0x1a041f68105018a 0x34c1ea85710586 0xb0c2b886810672 0x63c6aa40c5820a) (w 0x5d40b640d182fe 0x10ec26f80d102ba 0x1be46b188a70a2a 0x3d8c04940d186be))) (q (q (w 0xb5c2c280d1066e 0x213a049c4970996 0x346341897316e6 0x34448b8d75106d) (w 0x56634887df1396 0x2d8c31e83050125 0xdd420e82430c76 0x17242d782c30ae2)) (q (w 0x34c2e285cb0b8e 0x31405d83ed020a 0x31634188908127 0x230a0aec8810032) (w 0x257458a816d8c5e 0x16bc34887eb0f12 0x34c2e285cb0b92 0xf541f6855b07da)))) (q (q (q (w 0x1a0c4b0417581a6 0x63e0e68d8882ff 0xbda0bac43f02e9 0x8f4321838b05b2) (w 0x20da0cfc1fd0586 0x3074416885101a2 0x223c5b989b881a3 0x2134128c9250473)) (q (w 0xb6c7b180d112e2 0x3f40918b630602 0x67c598841d0486 0x3cc20c81fd0b5a) (w 0xb0c0ba80d701f2 0x34c2e285c70b5e 0x105c05d83ed020a 0x3462b883d3031e))) (q (q (w 0x3ce00a84f10e65 0x1f7c4f586bf12c5 0x296c35f41758d22 0x23444d889b9052a) (w 0x1d74079863902ea 0xb0c1b082810f5e 0x3442e285cb0b5e 0x15c40fe85ad0c46)) (q (w 0x17242e383ed020a 0x14dc51d40f381a6 0x26e4447829506e6 0x63e4b888d11362) (w 0x258c0ba837302b9 0x17142d78623031e 0x4142b885ad0b96 0x34c2e485c707da)))))) (q (q (q (q (q (w 0xb0c0fe80f30166 0x21ec0ac892882bb 0x16bc0ae8925056e 0x2cc06985c707da) (w 0xb0c07982f70602 0x13c400a40f383fa 0x7f42d680f30c72 0x15c416180d1020a)) (q (w 0xc1408d8b5881e7 0x24a079c2c301e6 0x12f421f8619068a 0x3cc3be80f906e2) (w 0x34c2e2857101a2 0x250c1cc40938176 0x26da05dc2c316d2 0x132c2bf40d18d16))) (q (q (w 0x110421e875881a7 0xca2079c445088e 0x41617f82fd0586 0x1c220acc3cd0dd5) (w 0x3b3a0aec8b51146 0x280a0bac6750d42 0x9340cc418f8dba 0x16e07c805a8333)) (q (w 0x18520cfc5cf0b21 0x1b5c5bb424d8db2 0x97e3a6862884bb 0x17ea0a8c18b02a1) (w 0x43c23f42f38dde 0xc7e21687ac860b 0xcd64ce85b31321 0xcde46985c31365)))) (q (q (q (w 0xce64d985b71339 0xd1670f83091b31 0x2e1a1a3c3cb0cdd 0x1704469435f8716) (w 0x443be43719322 0x23ec04988de86e7 0xe6611b8b5e86eb 0x3b5a1eac10f1979)) (q (w 0x166425843ed8602 0x240220dc10f19f6 0xd1c6ed441d8d12 0x1a1c478443d8d3e) (w 0x11060338c68887f 0x89a223cb1311e1 0xcf418a82a98552 0x1b4436a865b0e02))) (q (q (w 0xd8428e85271376 0x1dec4e582e70962 0x19d434887eb0fbe 0x7242f1837701ce) (w 0x2e540eb81db11a6 0x260c3438ba111e2 0xcf415443778d1e 0x23c2154c3150392)) (q (w 0xcf63438ba10392 0x82c0f3837712c1 0x1d8c3878753187a 0xe8c1b183690eca) (w 0xe7409d877b0bfa 0x252408787210e7e 0x1fac3c4855d1352 0x25820f3c9270d22))))) (q (q (q (q (w 0x23c41a1818b1d76 0x36f406c80db10de 0xa4446988271366 0xe8c0f3828d051e) (w 0x224409d839d0bfa 0xdac3c4877b0e7e 0x1a443908c1d0fd6 0x79e0878949124e)) (q (w 0x1cd439f87bf13c1 0x3f40878de68417 0x11fe0e5822e851b 0x113a03bc1e100ed) (w 0x1b42227c10f0a4e 0x2582256c69f0a96 0x111406044bd89b2 0x26ec5cb82a6888b))) (q (q (w 0x25cc4c18a35021e 0x131426883ff121a 0x17c03c81d10126 0x25841b881591ea6) (w 0x234c2dd899d066e 0x13a41638cfe854f 0x3b245248cd10f3a 0x130624b83cd0ae2)) (q (w 0x22444dd838d1831 0x33fa267c5290a4e 0xe246f5881505da 0x43c084890d1122) (w 0x37c26784b701fa 0x142427484e710de 0x23c40e88035093a 0x25cc6ed84970982)))) (q (q (q (w 0x103426283db07ca 0xd1c0cf82a7043e 0x16bc7a983cd02b2 0x12342dd899d06e2) (w 0x213c469833712c2 0xb320cfc96109b2 0x3c2a583b50e3a 0x271c0e88cff1122)) (q (w 0x376c1ed84c1092e 0xfc51a862d087a 0x5647a985711a3a 0x67c4138067068e) (w 0x16ec4ce84d9109e 0xcdc1b8896111a6 0x386437b403f8b5e 0x1a8c24b8cfe854f))) (q (q (w 0x346c1218ddb0592 0xd1c0ac8571185e 0xfc15389ba82b3 0x1364427819f104e) (w 0x16ec4ce8159121a 0xcdc1b8896111a6 0x13444c1403f8b5e 0x25ca01fc961007e)) (q (w 0xfe4b0803f098a 0x13444c18b971aa1 0x13144b984d9109e 0x28d44dd8159121a) (w 0x130421f4159807e 0xf941f583471bb6 0x3094211415982b2 0x1e7c21f419f893a))))))))) (q (q (q (q (q (q (q (q (w 0x96c221819f0932 0x3d4c1e6857f153a 0x67e0ac857107d6 0x15c47a983cd0a09) (w 0x15fa153c19f02b2 0x7fa166c3cb1c2e 0x260c3ea882700de 0xb3426c84d1109e)) (q (w 0x6d42bf8a9d0bfe 0xa9c0498f53079a 0x15c40ac89b3033e 0x1020cfc03f11a6) (w 0x1c2438882a79ba6 0xb0c17d42ed8016 0xcf619e8a88866f 0x4f2136c1f304d9))) (q (q (w 0x14f21a3c137105e 0x149428f8415176a 0x1eec080823f847e 0xe84171878703be) (w 0x3c0a080c10f0516 0x2d8c5f841df821e 0x1e1c3dd89e08517 0x140474042e38efe)) (q (w 0x14a450b8d0c86e3 0x108e1b6839e87cb 0x1b52177c2ef0db5 0xf7c477443d9ce2) (w 0x110c54e43838706 0x188c0eb843c87bf 0xeda21ec5930b2e 0x2724084850f073a)))) (q (q (q (w 0x126424e443f8a52 0x1234040830a8983 0x11fe03e847e899f 0x2d4a277c3690469) (w 0x134103426184c2 0x13ce6f987de89e3 0xeea15ec4610579 0x226a134c6f504d2)) (q (w 0xe0a1ddc7eb0f12 0xd341c145398f5e 0x154634583828a7b 0x645d085e30551) (w 0x2e82154c01912c2 0x3b41e3455b8032 0x178c19e847f127a 0xa740f6855b12c2))) (q (q (w 0x1ebc15483150032 0x2244743896c83db 0x14dc2fc429d921a 0x3f45d0810b053a) (w 0xc045a582fd1376 0x87a14ec90d0586 0x1a443ef89cb1b1e 0xaa409a8c0a8553)) (q (w 0x14a410f4135836a 0x1a443ef89cb0962 0xa344d38e871122 0xb3c5d0810b026a) (w 0x12f4427829d03ae 0xc0416180d705be 0x65467a4135921a 0x4d2154ce87051b))))) (q (q (q (q (w 0x234c01f890d06fa 0x13440c041358f5e 0x19c4b08827032a 0x60625e884f11a6) (w 0x60219ec1d71815 0x60602f837d1d0e 0x19c0c0828d104d 0x234c0da833d00be)) (q (w 0x9ec01f84bd109e 0x3b460d418184e6 0x6041548ab4851b 0x209c02f827304f6) (w 0xb7c0da833d00ce 0xfc16181f7051a 0x234c25e884f0602 0x213c01f8c1c8303))) (q (q (w 0x6044488109097a 0x1ebc1be829d026a 0x243425e884f007e 0x189432b41358956) (w 0xa7656a89b68303 0x42c6294135826a 0xaa64b982c317fe 0x4d415485a317c9)) (q (w 0x258209ac90d0602 0x17240cf42a9898a 0x67c1bb899c833f 0x13442628973021e) (w 0x258401f84bd109e 0x25ca0cfcba1026a 0x171466b42a98552 0x67c14e433d8ae2)))) (q (q (q (w 0xe342a98184853b 0xdf600c895086ef 0xe0a23fc48b1289 0xd2c430448b9272) (w 0x25843e585010a6f 0x131c1a689530a5e 0x8cc4b1836109a6 0xc641a4826906f2)) (q (w 0x135c4ae426989ae 0x9a61c182690ad3 0x1bda2b5c68b12c1 0x164608787730e6a) (w 0x2f4a134c68b04d1 0x116c76c45998642 0x141c289866b0ce6 0x176417986550c1a))) (q (q (w 0x167653b86f50046 0x135c13489610b32 0x9e410342698ad2 0x1a346908954840f) (w 0x2f9a2ccc6f50642 0x16642ce459f8eea 0x166626b868b12c2 0x16760c6891310fd)) (q (w 0x21842d6c5011979 0x43c1a689610b3a 0x167626989530a4e 0x16ce4aa802318c9) (w 0x167447d855717ba 0x2b0a2ceca010dea 0x16744b189df19c2 0xc6426d826909ae)))))) (q (q (q (q (q (w 0x15a456585990706 0x1666033845484d3 0x25ba2cec0191361 0x135613489b109aa) (w 0x25722e0c0d91cc9 0xe0a26ac4d5098a 0x644d941a7834e 0x173e2a786b88b87)) (q (w 0x1df2180c3010705 0xbf22fcc1290242 0xe0a2fdc04d0096 0x7b40cf434b8696) (w 0x368409a419f92e6 0x4d61c1868305c2 0x4d20f6c4bd109d 0x120209ac383069a))) (q (q (w 0x644b4434d9b5a 0x185600c89648c03 0x4d230dc01912cd 0xac41d1461f8d0e) (w 0x18a626388fc8563 0xe0a156ce7d0559 0x18be26b80930ad6 0x24c317806d12a1)) (q (w 0x2b3426d84d7098e 0x18f63458b288c5f 0x19f451684bb0559 0x39fc36382f7055b) (w 0x17545dd81f30622 0xbdc15682fc8c87 0xab62ea81f30622 0x302323c4d70e9a)))) (q (q (q (w 0x96659682590756 0x47412c832f0485 0x8b402580871b2a 0x7cc3238dc7044e) (w 0x1ccc2338c9b1776 0x2cdc516867d1a9a 0x135c32182ad0502 0x1d2043c3110baa)) (q (w 0x8b46ca83970062 0x4fc0a0811b04da 0x21c187824f0232 0x119c516867d1a9a) (w 0xa043998b371936 0x17540f983110c86 0xe5a03ac4d7055a 0x9b41168031017a))) (q (q (w 0x46409f8141069e 0x21e0f9830f049e 0xa41ac84d30df9 0x6ac1ac86fc8053) (w 0xd140ea80290ada 0xd441e1811d04b2 0x21c3238dc7044e 0xab45dd81f30622)) (q (w 0xfcc2308457082e 0x16426b85d50976 0x25441f2887e8053 0xf6425484f70c7a) (w 0x135c1f9841707b6 0x2cbc0e1830e810f 0x2da404383828233 0xe4c08c83c3019a))))) (q (q (q (q (w 0x3f40148d5914ba 0x16425d86750cf6 0x169c6dc89d9097e 0x135c156807514ae) (w 0x1754317831103e6 0x1d656384b48053 0x1072043c1ef062d 0x1b8c6f040cd8c5e)) (q (w 0xa60148acc8233 0x8fa09fc50f02b9 0x11c1b74141868e 0x314c26b85b2808f) (w 0x75628085348387 0x70a127c4d714f5 0x6ca014c0290c5e 0xc7403641b38c62))) (q (q (w 0x352c317802309b6 0x243401484d70b9a 0xc8a066c629019a 0x2b9c1c1862f00da) (w 0xa466c83130b9a 0x18bc223406d819a 0x131c2e68ae700da 0xe0c34580cd0052)) (q (w 0xa42e680cd15ce 0x333c5a28b2e80db 0xb0c07b83430176 0x9663178c528387) (w 0xa403686e712c1 0xa06167855104db 0x35bc1a181c10365 0x1bd4373862f0386)))) (q (q (q (w 0xa4066830700da 0x70e34488648367 0xd8465e80fd15e5 0x6cc0e185010f96) (w 0x9b4140838309b6 0x18bc12c84ab0a4e 0x33626b80cd037a 0x1914574862f1911)) (q (w 0xa403686df019a 0x1b628f84b08053 0x3dc1a18b511cc5 0xccc1e98d62819b) (w 0x391a0d9c5710b02 0x7bc0438e6f053e 0x3340e0834302ea 0x2b52043c31d0baa))) (q (q (w 0x1a2c09982cf013e 0x8fc6cd829a819b 0x8d43b382650ed2 0x1cfc3df82e1077a) (w 0x1e1c1cf836306d2 0x7240d941758e7a 0x5d434489890367 0x1754104802909ae)) (q (w 0xa408781370972 0x1d9c1b4810082eb 0x40617083bd047e 0x297c18e88a502e9) (w 0x21c43541758baa 0x22344118a7309ae 0xa3c25c82910492 0x1d1438c878702ea))))))) (q (q (q (q (q (q (w 0x4dc39b87350e7a 0x2294014810f0956 0x92c1d14087863a 0x1cf44eb87870d52) (w 0x22942b441758e6e 0x1c420e1c383063a 0x1aa411f84fd000e 0x27344e589d70f76)) (q (w 0x1e043c381df003e 0x181c1d187a10efe 0x162411881c30522 0x43c10482e1077a) (w 0xd8c69c40078052 0xda43788dca803f 0x4ec1ce85fd02b6 0x4043df877b0e7e))) (q (q (w 0x43c00f82e1077a 0x8c626b89588387 0xa410480070386 0x229404385690b12) (w 0x297c56a8383063a 0x17544fc80cd0706 0x1e568811915a2 0x8a043c2991461)) (q (w 0xe0a066c5d30b8e 0xb4c67f41198e26 0x1c8a0e1c69b092e 0x2acc56c42358dae) (w 0x2841ca8184847f 0x13f44e5841a8493 0x181c58a85350efe 0x43c5d5801f0202)))) (q (q (q (w 0xf4414a8a2f00c2 0x92e0878c988203 0x245212ccb9705e1 0x94c04c426590e6) (w 0xdca04cc0c3017a 0x3daa129c017002a 0x366c411426d8a02 0xa3e1ac83828503)) (q (w 0x32f207bc0f70705 0xe0a14dc51f09f6 0x25420d9c5d50366 0xa426b84c710e6) (w 0x229456881bd0272 0x8a156c383063a 0xbbc53d41918322 0x644132896115a2))) (q (q (w 0xa426b84c712a2 0x15a41568139037a 0x646347826913f6 0x27ec4ac81011181) (w 0x162434781b109ae 0x43c0de81910706 0x40656880290272 0x4042e985c714f5)) (q (w 0xe0c29b89148203 0x2e5c3d98b3f09ae 0x6f4080852710e6 0x93a080c0290272) (w 0x1a9c32281010366 0x158a080cacb0322 0x51c43f41b39882 0x2c1c568838309ae))))) (q (q (q (q (w 0x2b2c0de868f13f6 0x3340d841478052 0x2b4400386d7028e 0x2b2c0de83830272) (w 0x2b2c12c810115aa 0x1e0de81390052 0x2b62066c20113f5 0x27ec6228c810f66)) (q (w 0x2b2c0878527019a 0x4e4014868f0a7a 0x24b2014c191037a 0x33bc62989310956) (w 0x1c8c5508e990c76 0xa456886d70d32 0x40400384f715aa 0x6f42ae81910c8a))) (q (q (w 0x27c56540078706 0x4e40998007059e 0x141c28982528053 0x1e3458006819b) (w 0x3a2a080c2691229 0x25820a3c1a509da 0x1e01484d7000e 0x20f2014c31d0705)) (q (w 0xd8c277419189b6 0x99618c838284b3 0x1a4a156c51d0a89 0x121c1c142d395ae) (w 0xbc62a98ef285df 0xb4e16984c51185 0x3a4a0b6c4c502d9 0x2ce1f580b303fa)))) (q (q (q (w 0x61a0fecaf30705 0xe0a187c18902d6 0x1b7c69242c7858e 0xc5e1c984ac8627) (w 0xe0a18cc3550705 0xb7c1c141c18382 0xc764e1838285bf 0xe0a183c3070705)) (q (w 0xb3c07d43238692 0x3b6076838281f7 0xe0a16cc2d90705 0xb6c1c140f981f2) (w 0xc5618a838285b7 0xe0a18dc31b0705 0xc0c1c141c7838e 0xb0e16183828607))) (q (q (w 0xe0a197c2cf06b9 0x7241c142c5858a 0x7360e683828393 0xca20e7c1cf0705) (w 0xb3c1924329859e 0x74616781d0864b 0xe0a16bc2d70705 0xd5c1c142dd85ba)) (q (w 0xd0e1a183828667 0xe0a1a2cae50705 0x2ad41c1434995ce 0xd565b4838286a3) (w 0xe0a1abcaa10705 0x2d9c1c1435996e2 0xdbe5a8838286bb 0xe0a06ac0d50705)))))) (q (q (q (q (q (w 0x2f941c14373915a 0xeae61a8382872f 0xe0a1eccc1f0705 0x2c0c1c143f39152) (w 0x8ce11983828837 0xe0a20ec7150705 0x35bc1c14447954e 0x1186612838288af)) (q (w 0xe0a243ca490705 0x109c1c141b18362 0x12d66e68382884f 0xe0a25dc2cf1b9d) (w 0x27541c144bf8afa 0x13be710838289db 0xe0a27ece090705 0x35dc1c14537979e))) (q (q (w 0x15b652f83828aa3 0xe0a2bec2cf1a05 0x3b241c145a79c0e 0x27e167809e8b67) (w 0xe0a2e3c2cf0f4d 0x104c1c1444b8896 0x16e02d83828827 0xf8a12ec25d0705)) (q (w 0xb3c55d43e3859e 0x141616785048b9b 0xe0a244c4890705 0xb3c75f45a18b42) (w 0x140e28183828ba7 0xe0a2bcc5790705 0x168c1c140938126 0x2ee05d83828b47)))) (q (q (q (w 0x3ca2eac79f0705 0xb3c31b40f3859e 0x42e0858382859f 0xe0a1f6c3ed0705) (w 0x28941c14337866e 0x181e59d83828bfb 0xe0a0cfc19f0705 0xa341c143cf879e)) (q (w 0xa7614e8382851b 0xe0a19ec33d0705 0xa8c19f41c38386 0x48c08e87ce867f) (w 0x142428a82528707 0x18be6d485848c53 0xac2318c1db1215 0xb1434042b18c46))) (q (q (w 0x1a5429c46378d42 0x190e1b785828c7b 0xd0a323c3871371 0x10e442f42498492) (w 0x1d34113443989ce 0xc0c0e481f11afe 0x1ce409f46498bba 0x4fe3bf87831396)) (q (w 0x149c3b087970676 0x3cea32ac4ff09f6 0x1d8c451870916aa 0x1f3445a83670c06) (w 0xb8c105839f115e 0x30ea171c5270caa 0x27ac3df85211b5a 0x22bc39a873f0416))))) (q (q (q (q (w 0x36479d420b8f9a 0x38c455899a8a43 0x1e541cf8bf306c2 0x26944d88d45131e) (w 0x13dc27d8b15128a 0x26dc2b185651b5a 0x1f043df89b9167e 0x57439a873f0416)) (q (w 0x14844a289a5027e 0x66458e876281c7 0x1e5445a82890e4e 0x88456280e3115e) (w 0x1e244d284bf11a2 0x1aa43df87490e7e 0x12c407e87b513ae 0xe4c59f87b31396))) (q (q (w 0x4fe34583d51216 0x1cfc485804509d9 0x158c72b87bf17f2 0x4fc4db87070db2) (w 0x2c320cccd0b111e 0xa32105c9eb1c7e 0x135449142898d06 0xa76343829c897f)) (q (w 0x314a26ac687033d 0x176c2bf46558126 0x2521e5c3cb0c1e 0x7242c340318062) (w 0x13644a8466f8bc6 0x2c2c3a6866a8d03 0x1a1c29e8d968cd7 0x2b2c4b84693922e)))) (q (q (q (w 0x183406946938d26 0x34234ac51b1af2 0x1a0c01f469b951e 0x2432350c1a30d3b) (w 0x1a7422a46a38d06 0x213457881a48d4b 0x1ab64c0882511a2 0x5c6ed83c505dd)) (q (w 0x11e424181dd002a 0x215c03386a483bb 0x166446946a59056 0x1a9428081ed007e) (w 0x334406b80f718de 0x1a8427b868703ba 0x123423584d9079a 0x127406b845483bb))) (q (q (w 0x16ec33d80670a0e 0x20fc4618c311032 0x183400c86010afe 0x176c26c83cd03ba) (w 0x11e4241848d098a 0x1834341815883bb 0x176c1e681dd1986 0x145c283869482b3)) (q (w 0x1156343866e83bb 0x19ba2ccc3cd0c1a 0x90c3438d070cc2 0x1a7c1c684f502ae) (w 0x149c29489bb1122 0x14742cc89731bb6 0x11ac2b3856509ee 0x5646f184790906)))))))) (q (q (q (q (q (q (w 0x55e2628683079a 0x213c114810f1d09 0x2a3c332890d12e6 0x1a1c0e4866f0606) (w 0xf340ab87bf0ef6 0x56420485db09b2 0x1cd227ac683098a 0x5c424e427184e2)) (q (w 0x2434324828c82e3 0x35c7a688911c9e 0x1efc39f86870a6e 0xf344b9884f02ae) (w 0x1314341815908d6 0x5642cc84f509b2 0x126424b80f082af 0x131430a8d9082b3))) (q (q (w 0x11e40ac815709eb 0x13d20abc4d10906 0x1cc71144f589a2 0x2bf22ccc41f0a6f) (w 0xbfa30ac4ad0cb6 0x1926206804d0096 0x11a41da80ab0485 0xb521dac6330aa6)) (q (w 0x7342c3405980b2 0xfc13742d58c22 0x142c293860d0d06 0x9be26c860d09ea) (w 0x1846262860d1b2d 0x1834262826f1b2d 0x8740cf892684df 0x213c34384fd133a)))) (q (q (q (w 0x183413786110d06 0x13d426284d9079a 0x11561e6845504df 0x1f0410a8e8f0b2d) (w 0x1a443f587df0ebe 0x230c4b485bb03b6 0x76c2798690842b 0x1a0c4ce44f38b76)) (q (w 0x13ce00c82d309e6 0x142a27ec0f71b51 0x115410a801909e6 0x9bc6618587036a) (w 0x13142ed84d9079a 0x196c36a421582ae 0x21d4178838d1bda 0xa740f3426f91aa))) (q (q (w 0x13642858683007e 0x7720f3c01909ea 0x1b646a2866908c6 0xf343068707148e) (w 0x365c0eec4d10bb6 0x131410a897502ae 0x30ca0f3c1e7053b 0x5bc6d442f18aa6)) (q (w 0x107c34380ed0232 0x1b94096840d00fa 0x30cc36785531966 0x378c17084c509b2) (w 0x15c433a829d0032 0x176c0ab81e70a6e 0x97a22ac633079a 0x97e2ed81570d92))))) (q (q (q (q (w 0x133c234827f0159 0x97c1e685db0a6e 0xe34319815707fe 0x2b61e681e71bc6) (w 0x103411486631a09 0x14dc22a8207015a 0x79c1708157098a 0xf342c385710cea)) (q (w 0x92c54d40ad8bb6 0x35c27b8da8840f 0x142c114c1370c4e 0xe3410389d1018a) (w 0x142a125c01906c2 0x97e14e801909b2 0x9c609b82711839 0x139c5838c47124d))) (q (q (w 0x9c406b8da909ee 0x6412f8683133a 0x92c30a82070ae2 0x161c33a81e71bc6) (w 0x2b46bc85db079a 0x14a426c84c5178e 0x185406284f5053a 0x2f1c2c380ad1af2)) (q (w 0x92c33a80190bb6 0x13d40f38de3053a 0x2b61e684d9098a 0x2b4062c6870391) (w 0x6410a858b03ce 0x31454440ad853a 0x2b605681e70bb6 0x131447e80190d45)))) (q (q (q (w 0x32b445040c5815a 0x1a0c4b9803f0d22 0x1aca0f3c58b09ee 0x75c2ca82130c46) (w 0x22041c18389020a 0x1f7c1dd875f0f82 0x230c2dd86910fd6 0x18040da81cf08fa)) (q (w 0x18345478019056e 0x24c09a841d03ce 0x135c26284d9018a 0xb5425384f502ae) (w 0x4161e685db0d0e 0x15541da80590f39 0x146c34188911bb6 0x134424485b309d2))) (q (q (w 0xb541c582c3093e 0x77434383cd0bb6 0x79e3078157020a 0x146c28e81730491) (w 0x224441386150ac6 0x9bc0b786a90f2a 0x134468681e70cea 0x275c3f587890d76)) (q (w 0x365c3f487bb0fc2 0x107416a838b026a 0x4140ab81dd094e 0x131427a84f70d0e) (w 0x183c2ff83cd0bb6 0x55c0ee81351852 0x35e20b9c687020a 0xd0c28a85091cde)))))) (q (q (q (q (q (w 0x1cc421e41e78cea 0x22442b18e870a3a 0x213c01f899d1a1a 0x5cc2c381cf0d06) (w 0x1cfc3e087bb1b2e 0x13dc3f587df0fd2 0xf342ed82d50716 0x129c20e84c50126)) (q (w 0x77427a868709b2 0x1a4201fc157020a 0x129c20e803f0d3a 0x55c08281dd0d0e) (w 0x55c0ee86a2807f 0xfe08280ad007e 0x2b665986331865 0xfda082c0590c91))) (q (q (w 0xb8c43740ad815a 0x25cc4d488d3124e 0x188c34181b3109e 0x2540d6846913ba) (w 0x14bc2ac806f0092 0xe2c1c4840d08fa 0x4141f3847f06c2 0x12640ac860d078a)) (q (w 0x10742bf83cb0b66 0x13646d4849d19a2 0x13d40ab84d109ae 0xf342ed82d5007e) (w 0x31434382c3026a 0xe24082403f898a 0x176c16a81570093 0x1a1c06282c3079a)))) (q (q (q (w 0x26ec1c58104812b 0x249c04a889116e6 0x13644278973051a 0x176c16a8157098a) (w 0x1a1c1618135079a 0x2a3a04ac03f018a 0xfc34383cd05ba 0xe246ec847c807f)) (q (w 0x252062c3610716 0x94201fc03f0d06 0x4141c58e1f0712 0x25c41e682d5140a) (w 0x19f426b84c5007e 0x8a204ac5db1512 0xe3444787190e6a 0xd8408788731372))) (q (q (w 0x26e42978452826b 0x4d4492837b06f2 0xb54268898106c2 0x242c08783cd0bb6) (w 0x281426284d712e2 0x1cc2774157807e 0x30c0ce826082e7 0x1bc2068055017e)) (q (w 0x76c2c888250576 0x25c4502817311a2 0x176c1e68587098a 0x242c0068f531336) (w 0x14aa02ac03f09ae 0x4dc43687370a02 0x17fc32180d701ee 0x140401e41ad8b0e))))) (q (q (q (w 0xf6c44783e5007b 0x1cc00a840d0c2a 0x26e40d683270b32 0x55c02a89fb10e6) (w 0x3404a890b021e 0x251450284d90026 0xfc4b884d11302 0x161c5e384c509ae)) (q (w 0x176c5448675079a 0x18541da885e80ab 0x342c4dc888f015a 0x19d44b88873026a) (w 0x251a04ac67b05de 0x2b620e81a701da 0x1eec71f8d0d111d 0x1aa40b787f70232))) (w 0x1a9c4a380ed1b52 0x9ac67b05de 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,421967749342159459622661945971799740268548),(3,2040039),(4,193528073035870),(5,19949194611137382822494212),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,16979533911),(15,35738087776278),(17,1139536063473451095),(19,10920940892388331790341),(20,136901614182452),(23,3800452665380647936007),(24,918828893057712269),(25,108313439338637),(28,8681151116851648422435048407965751),(30,20771155058154008605073439461541666841),(31,132506520723577),(32,1010265461698437987236542169117),(33,14093884491596093415511),(34,10330568524685056909337),(35,262474118556631218402674139167),(36,4706034071859284640118730394951815),(42,596756317613477078378918944820),(43,13429788191944442781740),(44,896320791733747847),(45,1044961019980455988),(46,59848285192545700758487175),(52,74960153112659740337406072),(54,1540284404982276118),(56,572023680109387831),(58,3579091739247999762454),(59,421967749342211455522532582621320298250244),(63,76471347316696071628103830),(67,4169401061504629350417),(70,68457817928749320208497366255691898909),(72,62870636653085369849487502),(73,127008962437172),(74,835857500234043392370576851674569276920526272450190786295449208127513),(75,66799497952345728448790661),(76,515044717463179285298995593348),(78,9961593115210722435078),(79,9335092916379678318617),(86,74961850249144417341341748),(89,71939609568160480696197255),(93,7084378487251285475380),(98,14094276347649997504609),(100,28412155085388391460806675),(101,1878015339741216787),(102,139104328851662),(104,138555109081141),(105,8707908163813708087502),(106,968361341596360756),(113,65967969625543085155113219779864010777),(114,3568541228425153693567262598868324789866668054),(115,1031448572972048548),(116,9150490364359119806584),(118,10000425012),(119,1148554810352271544),(120,981900731069595794),(121,8449626711985977663541),(123,10537312308),(124,10000310324),(125,5756068780064155664437),(127,14647012049144898576388),(128,136902620348480),(130,574467049787510335894369747079),(133,1031425481684066356),(136,89464680084040120937947153),(138,479170744036687511012086748975743252226077),(140,84672462872628),(143,307042076661112988414421516332),(146,8523395679382683246727),(150,963870386419859607),(152,7748727289405614060789395989651518),(154,185596369141942757850358758547595550130431714367561780),(156,2039832),(159,2843682599341582036062148528158582725069217817),(160,479164098140114835557433659434000065962004),(161,1085494519158989007),(163,34155733486817281222803473),(168,67102135271649454511538321),(169,1139532766213562525),(170,876630),(171,72846230262994795901665332),(172,14161658060),(173,391848905870336025),(174,983009019209995691254937231378),(179,572004985794387993),(182,110512193871912),(184,8449599693139207266461),(185,8449514115398290694196),(186,1265580220942393389),(191,16913072249),(192,314470925970277394524391735344),(199,1148557007093506231),(200,16711745560),(201,103372529486897427075751958),(203,140202430685341),(204,347129225215584414534102708956149334646809),(205,9408979019154379514015),(207,9298122889581065871412),(209,544992736026787920),(210,1261030437329993745),(216,1148554809747972148),(219,1387137825308483604),(220,89464348029149190027550728),(222,2039904),(223,10773348923201055662084),(224,95119098552372),(225,9335092958719735275572),(227,92919806599220),(228,125905424130100),(230,125905692565556),(231,125905155432500),(232,774711505958502453),(234,37783101313559910500605981),(236,15089733919008555704326),(238,9408979020804116840649),(239,1445703312832929799),(240,1396172513696210991),(242,10846928735012546469894),(243,9408861916213990891572),(244,9408979025750442369181),(246,16912449560),(250,58488323989294119294436829104760209412),(253,1040455772629491847),(254,1121500773102043188),(255,70126220951332925597876358),(256,38387453493357689371549721),(261,8377249239881553192331087629180993),(262,6490650879657268016648745269076023),(270,38387195238940657437827097),(271,16912449632),(272,436900847075991600),(273,4685981958111478120535),(280,2039915),(281,9408924951217289035828),(282,1148557009912316124),(284,76775939842224230192652313),(285,279807395833728110513388732462),(287,38387564236878025916399665),(288,846820205549123896657387962455),(289,12483674284),(291,11807303351597028188180),(294,1148557009375322295),(295,16711975037),(297,131956026753228),(298,12618144956902162227225),(299,15033368672),(300,14352044306644888641580),(302,9408979025199143247924),(304,130302598029444),(306,136902151184436),(307,8375677594009993519254),(308,16711688304),(310,4686035998007800078358),(320,8855337954478413062225),(324,1134989028707213364),(325,72241804080033096134967464),(327,16979828788),(333,436899197472710678),(339,67798660490777699302040510613112242205),(340,16912449622),(341,102266461036689),(342,8227639700282168025113),(343,12618036868861837647879),(344,8818052633370055680048),(345,1540300898059345987),(346,11364216787479929724964),(347,1139528366354800704),(348,4685981958109330391088),(350,126457260597391),(352,11437445244293988294681),(353,12282388532),(354,12550823988),(355,12013690932),(358,70126147164360480325681288),(359,702645114753835061),(361,13490257960),(362,8892375604548789968948),(363,12416491572),(364,12416360500),(365,101715899752500),(366,11074183220),(367,828760198978109492),(369,21103644608692004916113431087076843545),(374,3925084980185476490402000250748499459504652292),(375,63475837256996001871011892),(376,9408911459111648346271),(377,76473450466229845700911272),(384,106115288719412),(385,101717107875892),(386,391843406701338644),(387,136901614297140),(389,8449545644995675234440),(391,67102393467518591308046478),(393,9408961006404130816159),(394,106115288604724),(395,1153061707037728927),(396,11611119668),(397,101716168220724),(398,855785096552300596),(399,307041169708493862060008423452),(401,12953428020),(402,9150449853405433364533),(404,9150449853404493840437),(407,864793394580521013),(408,3813863036903667385667530512897972748591276057),(409,16979959860),(410,9298194966416557285481),(411,828762947891413044),(412,9298240003512342618217),(413,14906410433264178700329),(414,1085494519158644788),(415,106114751635601),(416,9334921796641772282006),(417,11678228532),(418,1121496923536261172),(419,123622995624126564679229460),(420,1153058409375260724),(421,12953296948),(422,58488547095799759462933123253595029532),(423,7342632904285098229892),(424,1148524020133707828),(426,828760199582089268),(427,16979968052),(428,9408668240540165390388),(430,828762948495392820),(431,9445881516150320717996),(434,14906410425567597305911),(439,1022418281489924148),(440,4612122911576070422557),(441,824251650474549300),(442,1040457421426180148),(443,77076658727186233151406222),(445,140200686117036),(446,139102583849081),(450,9408884439714182652111),(452,105015642783903),(453,140200551833772),(454,140200551743647),(459,869299193969295412),(460,138551351435420),(462,153933305790469),(467,3837386685925652897799),(468,69823350890518),(469,9408979020803646873652),(473,31434026881047496273068040),(475,262474421489161483201370275844),(476,7895918115861831000198),(477,207266465194015),(478,1491011),(480,108311694327940),(481,109411205955716),(483,124804368744580),(485,1085493419445952713),(487,990907380232396852),(488,4169256917175804018696),(490,3579091739247999639577),(492,990910128676118580),(495,623994324093810188260768194756),(496,108210888628098510292172878),(497,616566985794377865345715175477),(500,15089828501747556081668),(502,7121267469051774681140),(503,77078356174462170967818414),(504,138554573168861),(505,1121500773101920308),(506,1035942826683719814),(507,1035945575865442438),(508,168797668150216573936684183444274720972806),(519,1139543212379906212),(520,1139547058119573532),(521,76473007604735745788543028),(522,15053020595190753755202),(524,112709740839044),(525,77378632022261637644009488),(527,113809252466820),(529,175930383802423),(530,120406322233476),(531,69520355926838175625183284),(532,631424382291869182459486142654),(538,138554572218480),(539,175929444278289),(540,9150589484786903531640),(543,56830176156968597781785874137180528665),(544,31433842382079911780335633),(546,66800826302577616448790670),(547,828762947757178932),(549,1148557005482696756),(550,119861197521100),(551,314470925933356879279032705049),(555,1121496923536334900),(556,80273342496881),(560,8117513258868224868404),(568,9335169474277963497559),(570,1585329197751574557),(571,1764733055693061634021262897496068),(574,2080894),(576,307041169708493860410606764060),(579,109411407282228),(580,1126024165750923316),(581,77078282130749906077515828),(583,122406174390860263425384454),(584,125909249589421),(585,1153061709117382719),(589,1017933926738911410),(590,1031445275041407124),(594,5172640921854877449831331848855574),(598,1153061707037786271),(602,824254949345116212),(603,3468379737509561810964),(604,292760365736050708),(605,105564861595701),(606,16912687228),(607,16107044928),(608,1031445274436993171),(613,125908712800453),(614,2150098845719447346883892655210500),(618,1135024766794563705),(622,1540314094212227159),(630,9408979020803646677044),(631,8449514115398290702388),(632,1035927981531652233),(638,1022438074846781492),(641,55314850262481736611979316),(642,343044507402265591544174252189366109904949),(647,1540282755445891091),(648,136349643104280),(652,9335083938325132976273),(656,423386195674996755),(657,1585320401323122719),(661,229256563884124),(662,1585320400517718047),(664,1720444884026613847),(665,1540281106178498585),(666,4612194984565083217961),(668,12953436212),(669,31433842382078812268707848),(670,16980123700),(672,3468379728163981434902),(674,3468379729265103708185),(676,8449613206687204286623),(680,1139547610493231156),(682,100615985537171),(683,1121528813735911607),(685,15301812311),(688,950363987329343654),(692,16712073328),(693,16913072181),(694,9408979025202364358708),(695,9187564042126802657476),(697,15436906723),(700,9408979012556504358964),(702,626467786025566774629265080373),(711,121509860581509),(712,3209981189347506069521),(716,574467050008893786074616316036),(718,1139547061273624663),(719,572010482681241625),(720,1080994216388599860),(721,106115691372596),(723,5192928282917045557578535155990580),(725,479170744320658579344101478790298560110621),(726,4612122919274128056342),(729,8560320698774203703348),(730,1135030266232430748),(736,144295842390971137499199812168315419279364),(737,1080932088410931287),(739,5132036482521614609736888149540917),(742,5756068781163868618805),(743,7933045821429597528223),(745,92370050777141),(746,72544109497576520995094580),(754,1139547611097276600),(757,14906410433264648798273),(760,136352931709024),(761,572017632325894231),(762,1022608598670675382811293573145),(763,13577312605488242360365),(764,1080982120351064196),(765,855785096552194183),(766,950360687451996212),(768,1139537163924217958),(769,14905541226988472623148),(771,100616321048628),(773,1860056472676524126),(777,1540284404713381913),(778,77078245457967281685905567),(781,1139536064412590180),(782,1080994217999302828),(783,12953510009),(784,1139547610224590935),(788,131956228079773),(789,34156213174255429009932329),(791,8707894648065009942676),(792,9150404781669729247271),(795,1148542163887808564),(798,62871669760824940308865076),(800,77380661434356521609183406),(801,70126147029240944149037108),(803,9150454360302051901560),(805,34155733495824480477560849),(807,4685909891718998056985),(810,127005874634804),(811,34156213156237184156172336),(819,1697926886091186270),(821,77380661434357071902245096),(823,8707894637619649519668),(832,14362550358),(841,14362001472),(842,4888635187877549298316761127026844),(845,614091105715694514804964130869),(853,8892371100950639263949),(854,5030592229623706998099229381623828),(856,3579082725447514112020),(860,8191322758108935544991),(865,1031448572972048517),(866,38387564200851427920691238),(884,9445881516149313994911),(886,1860056472676524094),(889,1148557009375387855),(891,10330568524684251570193),(897,1751936540138848260),(898,3481897),(899,140204713058509),(900,1787965337157812228),(901,1261030437330010129),(902,968375087236694163),(903,1823994134176776196),(904,1842008532686258180),(907,1031445274437066899),(909,11843318661460032880688),(910,9408965508355497320607),(913,1153061709319749852),(914,1148557009375445212),(916,3350797),(917,3318031),(918,3481873),(919,3547409),(920,5679649156072255228988891484184601),(924,3449113),(926,3514649),(927,3547417),(928,3318043),(929,3350811),(930,3416349),(931,3514653),(933,3383583),(934,1564849),(935,3547423),(936,14647165178680061501444),(938,7047484991408358850696),(939,3350823),(941,3449129),(943,3547433),(950,238710573137821704),(952,3547445),(953,227052842434582),(955,1148557009173881015),(957,3547447),(958,131951194325124),(964,3547457),(965,32040297760945562395926534),(966,3318087),(967,9408884439712303341743),(969,1026900988382969909),(970,175926222856209),(971,14610298737421724516418),(972,109960961769604),(973,864771401797632064),(974,1134987379439861884),(976,292760365736050696),(977,3449175),(984,1143994578694602878),(988,34156213174255431157792848),(989,3514721),(992,3383655),(993,1616862092798517342),(994,3481959),(999,963850593599782998),(1001,4685981960310971154480),(1002,279807093712985176152765308945),(1003,3481969),(1004,819735405523927094),(1006,1035947774888738918),(1014,684627416702812184),(1015,1008886589873487968),(1018,4685909891716514758676),(1029,131957302001805),(1053,1026930674324283433),(1060,66527433334846),(1071,1117012568181407864),(1081,4685909891719199383577),(1093,1012738319093439244299231444996),(1102,3579091732646768853000),(1105,1261055727171215367),(1109,1148557009375518910),(1111,175926222889001),(1114,1261030437598470149),(1119,1396163717603188767),(1123,1261037035473543173),(1126,315820256148460409418912161102249963167880),(1174,1008928926440464542),(1175,13208440776058035019846),(1185,9408668240540568223894),(1187,1116972980930379896),(1189,119687567144357779625852969),(1247,1540287703919812687),(1251,3579060201952221798408),(1253,3383639),(1254,3383607),(1255,1265545583842869270),(1256,154485544902678),(1257,279253415144636436),(1259,3416445),(1262,544759509646406076895413289100),(1266,113260906135695),(1268,1153061709319864540),(1269,3383679),(1271,981885336094474395),(1272,1148557009912430812),(1276,16711680064),(1277,12885884992),(1278,16644251768),(1279,1253496),(1280,16711352344),(1282,983064),(1283,77380587629366377950445736),(1284,2892061),(1286,2629929),(1287,1860056471602651158),(1288,31435871731111196889522201),(1292,123625283020393905364606980),(1293,4685981958111478136912),(1294,9445881521098123124895),(1295,5172633491494854327299237135769750),(1296,9408668240540568117398),(1297,9335137996365948010692),(1309,4685968442362645954608),(1310,35737819144214),(1313,226505905651792),(1314,262470492037476332793191841836),(1321,3416373),(1330,950360688727212182),(1331,1955517017344461406220),(1334,227055460081686),(1340,20871389246),(1341,15302459517),(1343,21476286529),(1347,5152286701149998147341654684778638),(1348,1044961022799585444),(1350,1544804498760589406),(1351,9335137994714801275044),(1353,4169428084752130891798),(1354,227055460081734),(1355,1153061709319880926),(1358,76171182117838041390874820),(1359,623994324093810174514053849224),(1362,1062275868309898563590751469634),(1366,9335097462319832735945),(1368,16979968157),(1371,1126024165750956215),(1372,3514711),(1376,9150490359409638965264),(1378,436900847075991614),(1380,140204578291884),(1381,2039894),(1382,16711598134),(1384,17047691390),(1385,900806792731369495),(1386,16913473660),(1390,1585329197751713809),(1391,193528073035868),(1392,69824827367455),(1398,125356539822133),(1399,900799097895395409),(1403,2287643984011888607240),(1404,125357210992693),(1405,1080990367828746281),(1406,9408965508355296051359),(1407,1261038134985170951),(1408,2629913),(1410,2398355979149095649300),(1411,3579082729298489434143),(1413,1153061709319880894),(1416,1044961022799282309),(1417,138553766936629),(1418,175929444278313),(1419,693313524393284977233418723336),(1421,137454121574547),(1426,74960817064825511073480744),(1427,1720444884228038750),(1431,963857191877664901),(1438,66528037314601),(1439,1585335794821480477),(1444,1612398074985766950),(1446,1035937873579024425),(1447,1044962122310688903),(1450,14942159953224739758086),(1458,77380661434325732129390767),(1461,8560194581487600410695),(1463,1080943079768596521),(1465,572004985794191385),(1468,1148550412104114353),(1471,9150620954452514644009),(1475,9445881516150320775340),(1476,572004985794330655),(1477,1080973869852729385),(1478,1148557008100139191),(1479,1130533264211607716),(1481,9445881505701738938527),(1485,1080989268317249641),(1487,138553766936697),(1488,16913301625),(1489,900819991635959871),(1493,563003285842878486),(1498,123314603042287727034376258),(1502,1117018059497611305),(1507,1085493418036633764),(1508,15301812310),(1509,139653278580857),(1516,16644759672),(1517,1540278906014343187),(1521,1148557008100139198),(1525,5030552625516973389041000359534712),(1527,136354743689336),(1532,9445881522747390484639),(1533,1148557009375445182),(1543,120960709066900),(1546,175926223003679),(1550,544992731194376212),(1552,7932955736241568268447),(1555,5172628533689108663350128387793016),(1556,138551350992960),(1557,194065480204296),(1558,14905446628855839596585),(1560,981902380337037398),(1561,1148548762098712766),(1563,122060220711062),(1564,69825297129534),(1566,1396163716931960851),(1567,16644866134),(1569,136352931709014),(1571,1148550411030372524),(1573,1139547059999326328),(1574,138555109081189),(1576,9150670547930928717944),(1577,1867862),(1578,138555109965948),(1585,1004420927826411550),(1586,16913072229),(1588,31433842382079911780335624),(1590,9408965499558397796542),(1593,3579091732646768836616),(1596,176475777458198),(1597,138551350829120),(1600,4685864843627626627097),(1601,31132238211059700178690070),(1602,77380661420845722727334094),(1603,77380661434356521609445582),(1607,1148550411634647206),(1609,62870636662092569238446220),(1610,9445881521099398045855),(1614,1396151622303997977),(1617,9445881521098123124919),(1618,7674638256168252850309),(1624,77380587552798586611278025),(1625,1035950524204638342),(1627,9445872513900143747292),(1630,436900847076171798),(1635,111225344855152483302383633),(1636,14093884491596093440062),(1640,120960977502356),(1645,1585320400987488287),(1647,1153058409979617464),(1648,1148554810352246968),(1652,1139547611097505976),(1654,62870636553997930703454343),(1656,10810269458237556883522),(1657,77380661294714143680905388),(1659,1035925232349929606),(1661,1540278906014588953),(1663,1126026915805282482),(1669,436899747228540953),(1670,1585320401323089951),(1678,9408884439714182586569),(1681,29058670640),(1684,8560253110688288637014),(1686,1062977070777835684),(1687,238051851247657),(1689,15301369909),(1691,1148557009912316094),(1692,35738289102870),(1695,9335137996365948010660),(1698,1148557009375502556),(1699,1261055728110739464),(1700,14093884491596093464663),(1701,1139547611097530552),(1705,47833118335007),(1708,9408965508355497320620),(1712,11437553330685716389913),(1713,138554573168844),(1714,111225344864159681416273961),(1715,1720444884026400823),(1716,170434436251703),(1717,4685968444013859700798),(1726,9408663734191356371094),(1728,1396163717401862169),(1730,111225344855152482161532969),(1733,131957436235919),(1735,1540300898059345942),(1736,138553498476640),(1742,1148557009912447198),(1748,124809335308436),(1750,193520556818509),(1754,1139547611097129129),(1761,14906410421716555063337),(1765,14905446628856175190060),(1768,8560329705974398263431),(1769,119687567288493311217205314),(1778,1071984270166999175),(1785,1860034478551121945),(1798,10330568523584068886553),(1810,428359293447726618612752400430),(1819,77380587593330983257538729),(1821,16711942240),(1823,9150409306713055330424),(1824,77380661434362018496241847),(1825,9150296695278270144599),(1828,1139547610493157502),(1830,8892375605650314879142),(1831,1261055728110739476),(1835,9408956492908697215096),(1843,3023169),(1845,1148557009375125661),(1849,9335137994716479037636),(1859,9297983259302731743356),(1861,1585329197751697425),(1862,6752310067929776644246),(1867,1153061709319733421),(1872,1261055726500126740),(1875,140204712665279),(1876,1153061709319626942),(1877,693316547372101469488722157590),(1879,77380587377133459648798865),(1883,1080995317645164711),(1889,140204712976577),(1906,77380144848956864553672879),(1911,9445872513899338244253),(1912,1148540514217820319),(1915,77380587633869427754893521),(1917,8523220018653901873302),(1923,15089945617330784911409),(1929,1022421581367271574),(1941,1080990367828877417),(1942,136354743648309),(1943,11275272232),(1945,16711745632),(1946,16644841592),(1947,125359358738485),(1948,139653278580789),(1949,423386195406520339),(1957,3579091732646768853012),(1958,3579060207449779937300),(1959,38386973832971925674164232),(1961,127008962584740),(1967,67405252188283597323616392),(1973,572010485164728342)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743073 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fac4dc86150a35 0xa1c4128527111e 0x1e542b18d0d06c2 0x1e243dd839f0746) (w 0xf3c35487f90fee 0x2b44688135001e 0x28144fd80951216 0x1a9c16a84c512e2)) (q (w 0x17fc33a8bc71ea6 0x260402a82ef0b0e 0xf3426884d7007e 0x2562ed8a890cf6) (w 0x111c02d8e3f0771 0x5be2d18301072e 0x19c44dc86230be5 0xe941d884e7170e))) (q (q (w 0x36a416f82a50a36 0x260407685390696 0x329441241a78cfa 0x76c33885910506) (w 0x14e41d883af075a 0x251c02d831511a2 0x2540b7890b034e 0x281426c805505de)) (q (w 0x1a9c16a84d11302 0x3d4c4cd8bc7079a 0x135c262803f12e2 0x1562ed8a890cf6) (w 0x2561e7858f012d 0x10e43668f6b1371 0xbbc4a380ed1b52 0x234204bc67b0cea)))) (q (q (q (w 0x1efc0b9873f0dee 0x149c4398565124a 0x25c0ab86cf1372 0x13144b8890b021e) (w 0x198432e846b0cea 0x260450288250b0e 0x25426884d7007e 0x15424684790812)) (q (w 0x176c16a8a890cf6 0x1e544fd4097879a 0xd8409d80fd072e 0x1e2439f89eb0d82) (w 0x149c2b287bf0f66 0x1b3a0abca0500ce 0x55c46841a78716 0x5bc09a41578a06))) (q (q (w 0x25c0d389b902ae 0x19743308825012a 0x123423c84090cca 0x19ec2ff805508d6) (w 0x136454485870cea 0xfc4b884d11302 0x176c16a84c509ae 0x137408c4055879a)) (q (w 0x251c0768da909d6 0x314402a81cf079a 0x11ac2b287b31396 0x25c426889810a4e) (w 0x25601f84d7098a 0xb0c21381f707d9 0x8642c68210812f 0x25404b89fb0526))))) (q (q (q (q (w 0x1d7c4f580c50d7a 0x149c2b287bf0f66 0x6d41e685db05aa 0x13144b880931336) (w 0x19c268898108d6 0x724468848d104a 0xfc50284d700aa 0x25628484fc80cf)) (q (w 0x25e6ac865f06bd 0x6a449282db0465 0x10e472b81991b52 0x21b428080970a3a) (w 0x19d403389b9012a 0x13444c08a0509b2 0x1541e685db05aa 0x120c24684c512e2))) (q (q (w 0x135c01f8c5108f2 0x21b428086ac80cf 0x2564c080d701ee 0x159c04bc52b0f69) (w 0x17fc04a849d09ee 0x11e40ac80670afe 0x1364235848d0906 0x135c01f84d11302)) (q (w 0x1540e483cd0bb6 0x256274848880cf 0x155409acd0b111d 0x27ac0628105128e) (w 0x31616189710f66 0x15541a1806905fd 0x343444783891c7e 0x127c04a851b018a)))) (q (q (q (w 0x13444c08a0509ee 0x1a9c26284d712e2 0x13044a340698586 0x38fc1ac810505b6) (w 0x149c44789b90712 0x13144b885631a1a 0x73c1e685db05aa 0x135c01f89810586)) (q (w 0x17fc034809709a2 0x73c03383cb0afe 0xf342ed82d500aa 0xe2411c4095807e) (w 0x12644a381050716 0x140443680f7093a 0x13444c08a05012a 0x19c1e580690586))) (q (q (w 0x73c26b84c512e2 0x176c01f82d500aa 0x25c59f4069879a 0x19c204ac5010a4e) (w 0x26e4372828b16f2 0x168c180886d012a 0x17fc03489250696 0x26042ed83cd0afe)) (q (w 0xb0c02a81c909a2 0x131401f89710126 0x19b2034c06709ae 0xc04213828b054a) (w 0x25616180930b46 0xa2c17b8cf70cd9 0x24c1e6810505ae 0x19c034857b0586)))))) (q (q (q (q (q (w 0x25e2ed80550392 0x223c33982871711 0xe2c1c489b90df6 0x15ec04a89fb012e) (w 0x25c4268806700d2 0xf342ed82d5098a 0x135c02a81c90d4e 0xf45834067807e)) (q (w 0xe344fd888f007b 0xd8432789b906f6 0x1b52034c945140a 0x18d41e586771cae) (w 0x3dc1a18da9093a 0x1a427b850110da 0x26e41e685db05aa 0x242c01e888f10e6))) (q (q (w 0x2604262897100ce 0x135c502894509a2 0xf9c1024095807e 0x2ac331828508d2) (w 0x395c42f85a71a3a 0x65c034857f0796 0xf444783430c6a 0xb544a280550392)) (q (w 0x21cc4dc83cd0bb6 0x13144b880671216 0x135c2688981140a 0x79c6d44097807e) (w 0x26e41e680f7012e 0x242c01e888f10e6 0x2604262897100ce 0x135c502894509a2)))) (q (q (q (w 0x10bc2b34097807e 0x275c3df8a450d52 0x1cdc39f817506d2 0x1f1a062c13b15ee) (w 0x28442cd820f1a46 0x31402f840d07b6 0x30cc4cd862303b6 0x7c4d289450ae2)) (q (w 0x21cc4dc810f1756 0x1cc45ed870e818b 0x272c6e18aff073a 0x1fe43f887890e7e) (w 0x3142bf85ff0d52 0x21b409f851d0a4a 0xf44478095012e 0x26944a288731372))) (q (q (w 0x23440348a05021e 0x19c48580550392 0x25c41e685db05aa 0xfc2688981098a) (w 0x311c4dc403d89ae 0x176c16a851d0a4e 0x26042628971079a 0x1a626b803f09a2)) (q (w 0xf6c04ac73f1d55 0x25e2b180750f7e 0x25c408785db0a02 0x1ea41f38094818b) (w 0xf2c258894701e2 0x12746d48cd10932 0x3dc087809709ee 0x1a40e780c510da))))) (q (q (q (q (w 0xf342ed803d124a 0x25c402a80671216 0x28142688981098a 0x2b7a01ec4d7007e) (w 0x2094385873f0f7e 0x724468803d091a 0x19c485810f00aa 0x135c4c084c512e2)) (q (w 0x15601f8a0509a2 0x140424e80f710d9 0x11e40ac805509ee 0xfc4c0803d0906) (w 0x127201ec4d109ae 0x3b941ab405585ba 0x15462584790d6a 0x1834547857f0cf6))) (q (q (w 0x176c1e6803d136e 0xb4201ec4d7007e 0x149c2b187bf0ee2 0x21b40ee80df1372) (w 0x312c28b81b508f2 0x260450283cd151e 0x135c01f897109a2 0x15627b803d098a)) (q (w 0x342033c109012d 0xf426b803f00aa 0x1a6345803c80ab 0x82c1cf836104cd) (w 0xd43c0890b0ba6 0x36a43b58a53043a 0x15fc15a899b1372 0x26dc306809f1a8a)))) (q (q (q (w 0x13641e689fb00d2 0x13444c08a050bb6 0x131426b803f12e2 0xd60da8055007a) (w 0x34417986ef1c6d 0xfc2ed83cd006a 0x1a6c02a803d09ae 0xfc26b803d079a)) (q (w 0x113c1bb89b8806b 0x53c051890b0122 0x14a4033403d8aaa 0x15c44cd803d111e) (w 0x10244b88981153a 0x18a428a85170816 0xcfc26284f70a1a 0x1bc560877d0e2e))) (q (q (w 0x26c41e680b100f2 0xf626c884d006a 0x25c40848c2b1a19 0x13dc26c884d098a) (w 0xfe02f850d1302 0x17c402ac4731e99 0x209401a89b101ae 0x213401e84c512e2)) (q (w 0xc4544406789b2 0x36a44ee840b0922 0xf3401f871700ce 0x223c2108417007a) (w 0xe1c72b830e8063 0x26042398f4f1372 0x12c26284d112e2 0x3ac07a89470152))))))) (q (q (q (q (q (q (w 0x213401a89b101ae 0xf4412805f09b2 0x35aa01fc031082e 0xe1c23989b90a4e) (w 0x61c4c0862306c2 0x19e4d884d108d2 0x1a64cd85b90301 0x1bdc485837f0166)) (q (w 0x11cc2b287bf0e7e 0x395c23189811372 0xa5c033851d0a86 0x2a41f3804b164a) (w 0x105c4d88013001a 0x3d4c14b806880cf 0x11cc03e802d11a2 0x242a034c0351362))) (q (q (w 0x1a44a385551a8e 0x11cc2b287bf0e7e 0x395c4c089b900d3 0xd44d8851d0a86) (w 0x209402f84d9109a 0x2462628971082e 0x26c44dc852700d1 0x25c4412805f006a)) (q (w 0x1a626c884d098a 0x61454e84671865 0x251c042814f0bc6 0x105c01a84d9079a) (w 0x2dc04d8b16812b 0x25e426873f0e5e 0x196427b85ff0c5d 0x25c3df87db1d16)))) (q (q (q (w 0x3d4c14b899b0b72 0x25403e802d11a2 0x11cc034838706a6 0x19c04884d11302) (w 0x213401a89b1079a 0xf4412805f09b2 0xfc26289710062 0x174c1a540318812)) (q (w 0x2a24016894700e6 0x1c5c1e68da90816 0xfe01a80310c52 0xf3455685051511) (w 0x1cc027840b006a 0x18a438b80f5128e 0xfc07b80350062 0x102c2be8a9c809f))) (q (q (w 0x1cc07b83cd009e 0x1c5c01f80f5128e 0x13e01a80310c52 0x26e410b8d7d0c61) (w 0x1cec7a7888f0e0a 0x16e40d2847300aa 0x15c4268899b1302 0x13414b804f0cfa)) (q (w 0x3d44a38b250096 0x1c5c4b8803f01ae 0x20940188629098a 0x213401a89b1007a) (w 0x31a2018c05f09b2 0xbec485810f03b6 0x2c945b783290b72 0x1bc0258073009a))))) (q (q (q (q (w 0x249402f89b10026 0x145c068403d909a 0x3d401e8946807f 0x25c401f87171b52) (w 0xd426c83cd098a 0xf62b8899b0cfa 0x1c5c28a85171539 0x96c0e88209164a)) (q (w 0x102c544857f005a 0xf601a83cd007a 0xd41e68d630cdd 0x4640a7888e807f) (w 0x6d429d80fd0212 0xa542dc8d630b0e 0x15c44cd803f11a2 0x1c5c28a8517153a))) (q (q (w 0x213401a89b1079a 0x25c4492805f09b2 0x13e205803d098a 0x4244858049111d) (w 0xb429d8947021e 0x16e42c381b5039a 0x266c4688d63052a 0x2a7433e8571007e)) (q (w 0x26c41e685150a2e 0x17c26c884d006a 0xf42628971124a 0xb602784090816) (w 0x20944cd85b90fa9 0x6d42ff8b250b52 0x15fc2d9806f009a 0xb46d485d51512)))) (q (q (q (w 0x102c1ff8981009e 0x21344d883cd09a2 0xd401e80f709b2 0x424294889c805b) (w 0x136442684c512e2 0x26c4239888f00be 0x26040ce8825006a 0xb4018818d0342)) (q (w 0x149c3238182805b 0x6ec16840318a3a 0xc402082af0e22 0x25141048085032a) (w 0x1cd44e58a53134a 0x27c4cd873f0f7e 0x4f439b868b136e 0xc642680df00be))) (q (q (w 0x66c7538d8b0311 0x2b747a7851d1372 0x223c0188ac108e6 0x173406380cf0c26) (w 0x272c01582cf01f6 0x27c39f87bf0e6a 0x17c09e868b136e 0x26c4016886d01be)) (q (w 0xc626c884d006a 0x3a2c3be84f70981 0xb4c560807300fa 0x2f8a01ec0351362) (w 0x149c4dc803f9d4e 0x127427b85630a3a 0x47c32c40498932 0x2b7414b84fb0a4a)))))) (q (q (q (q (q (w 0x2092026c4731d16 0x16e4024804d01d2 0x15d4018803d036e 0x1cec3eb8a53128a) (w 0x266c39f87bf08ea 0x1cdc34589b7013e 0x21b406f805f027a 0x213401a89b1005a)) (q (w 0x10dc560403189b2 0x1e1c0188925162a 0x17c06f813d0e7a 0x1364426802d10da) (w 0x1e82018c0351362 0x2b414c890b021e 0x26c44688ac100e6 0x17c26c884d006a))) (q (q (w 0x2e40b08e8a807b 0x1cb43dd81a50093 0x1e0c3c287870e72 0x13621b8473052a) (w 0x4f4451847505d9 0x1e1c39c87bb116a 0x251c0638b150f06 0x134412807900de)) (q (w 0x26944a28925007a 0x2134016886d00be 0xc401a89b109b2 0xa8c0508444807b) (w 0x223c0ca85390c7a 0x127420484f71a1a 0xb40078499010a 0xec104803d0062)))) (q (q (q (w 0xa5c024400f89b2 0x1df403c882508e6 0x228c39d872d001e 0x251423a82ed0076) (w 0xd44d8805f134a 0x37406c80d70062 0x1364426802d10da 0x1266a489b8801f)) (q (w 0x242c04983511336 0x27ac09d80fd021e 0x3c3df87b30e7e 0x213402f80351362) (w 0x3e01e803109b2 0x159c354864d0431 0x111c28085b9036a 0x24c18089b71336))) (q (q (w 0xffc0ff404d8a7a 0x266c2b885c9169e 0x2734104890b0582 0x17c007813d0e6a) (w 0x132027c4d9109a 0x42c2fd894701da 0x13c2d182c30602 0x1cfc4eb87050f7e)) (q (w 0x3c09e87370e76 0x2134016886d00be 0xc401a89b109b2 0x3b4321400f807a) (w 0x1f40e48315128e 0x3c16985e302e6 0x310c1e68031007a 0x16b44db400f8be2))))) (q (q (q (q (w 0xb629481090a7a 0x7d2018c5f9072d 0x1cd43d982af116a 0x149c3058a8d0a42) (w 0x26e42f889a5128a 0xd2c43688d11286 0x25c404983231336 0x168c161810b0062)) (q (w 0x1364426800f09de 0x260201ec0351362 0x38fc44784d1005a 0x42c0188971007a) (w 0xd2c16185a310da 0xb626c884d006a 0x11d4018c0d905d9 0x1cd43d98e4f116a))) (q (q (w 0xe9c0ed803d8ee6 0x110c2d0404d8b72 0xd424c80ed093a 0xb3429e8a9c809f) (w 0x15fc027894707d6 0xf342b885c90b66 0x21b2027c035001e 0x13c4cd834b009a)) (q (w 0x251401a89b1021e 0xb448589a5109a 0x3c27788d109b2 0x2342016c5f11886) (w 0x33ec0e487a91a5e 0x452026c4a30bfa 0x147c027c7870f7e 0x12dc436873d0e7e)))) (q (q (q (w 0x127406b80f7026e 0x25140878a93009a 0x249401a89b1134a 0x26042628971005a) (w 0x13626c884d09a2 0x13448582c3069d 0x4c00683eb1336 0xff42ea400d87b6)) (q (w 0x121c2308da90932 0x3601a83cd001a 0x36141ab81fb16fd 0x11ac54e82530bfe) (w 0xf3420682cd0afe 0x2c543c287d7001e 0xb449280351362 0x3f41c581928027))) (q (q (w 0x242c53285610246 0x84c4cd81d703b6 0x1d6c00985af0b92 0x2c543bf87831396) (w 0x7244a388d1052a 0x17f40858355036a 0x19ec24c84970946 0x249401a89b10cfe)) (q (w 0x26042628971005a 0xa9a009c00d09a2 0x1eec0ae834708ea 0x1e0c3c381030e72) (w 0x234414a8b150972 0x26c44d289450bc6 0x25c40168925006a 0x21342688981098a)))))))) (q (q (q (q (q (q (q (w 0x3dc43680d709b2 0xd74485404d893a 0xd5c25c80fd021e 0xa541b889b701ae) (w 0x21b44c089251362 0x10ec54f405581ee 0xd41e6866f0826 0x19c02a88d080cf)) (q (w 0x1274026840d08d6 0x213401a83cd0026 0x1344016800f09b2 0x3600684c512e2) (w 0x223c4dc8e3f1441 0x42c11085290a4e 0x11bc1db40138586 0x27343dd8c3d0ace))) (q (q (w 0x8843bf87870a3e 0x1940ed8295162a 0x16e450881db18d2 0xf7a026c10f052a) (w 0x172468e857f019a 0x32044cd89b90ae2 0xf34009890b009a 0xa5400684f7134a)) (q (w 0xd44d8802d124a 0x136442684d11302 0x110c54f40139886 0x23442f1866f0826) (w 0xd41e6800d0026 0x1adc1f8400d801e 0xd41e6866f0027 0xd435b8d62805b)))) (q (q (q (w 0x356437f404d8886 0x117c508890b0602 0x26c42dc83db08ba 0x13416b858680ab) (w 0x242a026c00d079a 0x127c24480678582 0x13dc2b187bf0ef6 0x1b4c02a846880d3)) (q (w 0xe341a1863f0156 0x1a428e8529111e 0x2ac44740559302 0x1a628e852908d2) (w 0x29423485530269 0x1efc3af8111104a 0xff431f80690ac6 0x26e42d780551592))) (q (q (w 0x26c427b89810446 0x43c01e40558b6a 0x251448581db074e 0xf642688d1134a) (w 0x1ce40ae80d9068d 0x1e0c28f8dd3082a 0xe8c302822108da 0x249414a81d506e2)) (q (w 0x18a4436803d0602 0x25144db840700aa 0xb446884f7134a 0x7340da899b0b5e) (w 0x260426c884d0aee 0x25c401a89b109a2 0x1342e4800d098a 0x26e424f857880ab))))) (q (q (q (q (w 0xa5411089810a4e 0x21b401e8301124a 0x13144b880550a2e 0x136401a89b10aee) (w 0x13444c084f7001a 0x266c2d7802d11a2 0x88202ac04d0b92 0x13dc2da8c850a3a)) (q (w 0x18fc0d340859302 0x21431483430632 0x13dc38082231372 0x249414a89811336) (w 0x26e2042c9b111a2 0x88403485270c7e 0x13dc1ab83fd080e 0x21462589b1052a))) (q (q (w 0x23444928013171e 0x15418083cd1302 0x1344016804d0b92 0x21b2009c035001a) (w 0xc9c01e80558696 0x136401a89b10026 0xb42688981001a 0x1342e4899b0b5e)) (q (w 0xb6400640139886 0xfa40ae82a6805b 0x13623a88b50206 0x11d40268031026d) (w 0x1efa018c8b51146 0x3418089251a5e 0x2c52026c0351362 0x134018873d0f0e)))) (q (q (q (w 0x251401e8301124a 0x344d284d9109a 0x266c2dc84c512e2 0xc646880351362) (w 0x249201ece430961 0x1e1c468804d962a 0xc0403340698e7a 0x213439a89cd00d2)) (q (w 0xbb2033c8d11336 0x5042af80270a1e 0x1eec6c285350856 0x358c4e5875b0fae) (w 0x1e0c3c287870bfe 0x2c542c289b70efe 0x249414a82d7051e 0x21b403388a300aa))) (q (q (w 0x25144cd85b90062 0x1364426800d134a 0xd44d884c512e2 0x4c01683cd1b52) (w 0x116c0ac400d91a2 0xfac6f2840d059a 0xd41e685c90baa 0x72407340278932)) (q (w 0x12746d48027001a 0x4c00783cd005a 0x14cc21f400d8be2 0x9e068800c8027) (w 0xb629283dd1529 0x3d2a018c0e1096d 0xc41ed830b08d6 0x342f880e1001e)))))) (q (q (q (q (q (w 0x223a018c4d9109a 0x43c084890b00fe 0x1364426803101fa 0x5640b84031804e) (w 0x29c1c783e7150e 0x1bfc6588ab100ba 0x17c42ae800f006a 0x1562f180270a2e)) (q (w 0x2ac433e8aad184d 0x7c418480551afa 0x43c084890b111e 0x12ac26c884d01fa) (w 0x1562f180270a2e 0xf6c3df80090615 0x1541ce84b70e7e 0x34070800f0062))) (q (q (w 0x251c2f884d9109a 0x6c01385170e2e 0x1940dd876c8013 0x384004803191a2) (w 0x2626c884d001a 0xc642680e10061 0x1efc2b2846b0481 0x3c39a873f1396)) (q (w 0xd0449240558be2 0xcb4155839f119a 0x1d0c235814d0656 0x5a4020856509ca) (w 0x1d1c3dd878102c6 0x2094168876f14a6 0x242c010801d00c6 0x11409e888f01fa)))) (q (q (q (w 0xf3402a8e0d026e 0xc00789a5128a 0xc42f184ab01c2 0x9c04f800910da) (w 0x26c400685f1109a 0x592001c4d9006a 0xc62b180099412 0x1a6444786dd1439)) (q (w 0x1cfc02740559372 0xb42027ce4f0e7a 0x1d145298163004a 0x8400e8a66804b) (w 0x5140128737027a 0x1c741c98d8b0312 0x2494027890b1c7e 0x38400d89a5128a))) (q (q (w 0x27c01a80551362 0x147426c884d001a 0x14a4447851f0a4a 0xc29389b90d32) (w 0x209200ec0270be2 0x10cc143847b016a 0x159c2f1822d0b32 0x11bc468809d04a6)) (q (w 0x75c0ed872b0856 0x274c1748dcb041a 0xf344858325021e 0x6c00789a5128a) (w 0x149404f899b0002 0x54c28b87170a3e 0x2734294888f0a3a 0x1efc39d872d0e6a))))) (q (q (q (q (w 0x1cdc52982470e7e 0xd4c492873d0f0e 0x9c001801d10da 0x38401a89b10be2) (w 0x600684d9109a 0x966be867f0939 0x2ac46c581f7061e 0xd471f871d0726)) (q (w 0x145c38b89470d32 0x4727405d804e 0x74436805d1216 0x14a4293888f1372) (w 0x17c404f80030a3a 0x2134070801b004e 0x6621800d09b2 0x1c74492804f1215))) (q (q (w 0x223c4dc86990336 0x117c03a85290a4e 0x37c4d2894507b6 0x1ca404581688007) (w 0x1efc0db8475082a 0x1cdc39f874514a6 0xc2c4688147026e 0x400789a5128a)) (q (w 0x21b414d800301be 0x2a4c27b8c4b0a2e 0x13144b8809f1336 0x213400685f1004e) (w 0xe01a89b109b2 0x37c001846b0d61 0x17c427b851710da 0x13644268027001a)))) (q (q (q (w 0x4b40bb80548007 0x13642628027171a 0x1d040a5401d9372 0xd8c03b8dcb0196) (w 0x2a4c4e9804f117e 0x1cd44e5806d139a 0x294c39e8787048e 0xca2027c1370e6e)) (q (w 0x12746d485610d86 0xe4c38e80f504fa 0x13641e68e3f1562 0x1a6407e8003001a) (w 0xc7c6864063804e 0x21b4031888f1e9a 0x1cfc3df8a930d4e 0x4dc39a89cb00da))) (q (q (w 0x2494027890b1372 0x27c4cd80fd003a 0x42628971004e 0x21344d2800d0be2) (w 0xd44d8894509b2 0xb4458a875080cf 0x91c03384750f2e 0x25142ba801d124a)) (q (w 0x26c45498001134a 0x1cdc529899b006a 0x1cfc3df873d0f0e 0x4dc39a89cb00da) (w 0x3404f80fd0be2 0x25c426c884d004e 0x1cd44e58d8f098a 0x13144b885f1026e))))))) (q (q (q (q (q (q (w 0x7607e84d9109a 0x36b440185310901 0x12c465e87b31572 0x2a4c293862514da) (w 0x178c361859880cf 0x2c544684069879a 0x11ac28c825300d2 0x17c456e8565104a)) (q (w 0x1dfc01380351362 0x1c3c1b240698f66 0x18c485812f0076 0x1dfc0348529111e) (w 0xf346d480db0002 0xd4c49284970932 0x35c24e80671372 0x27c4cd80fd0006))) (q (q (w 0x17c435384c512e2 0xd44d88945134a 0x213400e80df10da 0xee013800d09b2) (w 0x10ac44781e904a5 0x12cc25883b70a52 0x401d89cb00da 0x26e424b867701b6)) (q (w 0xc06b849d00ce 0x25c404f899b01fa 0x26942f886a7098a 0x21b401a89b1128a) (w 0x1364426801d01be 0x249200ec027001a 0x10dc412403b873e 0xec1b08a1f0316)))) (q (q (q (w 0x27c01a89b10d32 0x1dfc00e84c512e2 0x1364426800d124a 0x544412403b804e) (w 0x2ac456e890b046e 0xec4dc8527043a 0x266c01a89b10be2 0x342628971013e)) (q (w 0x1ecc00e84d9109a 0x1a201dc027124a 0x35c18f8da909c2 0x3a846868cdb1526) (w 0xec44781090a52 0xf340af85170e2e 0x17c435389a5128a 0x27c4cd80351362))) (q (q (w 0x1cd42628971004e 0x213400689250f66 0x43423b403b89b2 0x4dc09e8b15086e) (w 0x249401d886d01be 0x2134000800d128a 0x26c4262897109b2 0xee39a877f006a)) (q (w 0x18e02083e9026d 0x242c5c689b90a4e 0x26944a280df008a 0x21340008027001a) (w 0x17c4262897109b2 0x1ecc39a80351362 0x9c01d84110076 0x242c5c680488077))))) (q (q (q (q (w 0x14a402a4049821e 0x26e45c6890b0a8a 0xd4c4368049141e 0x266c01a89b10be2) (w 0x2134013800d013e 0x27ac262897109b2 0x33c40df40498076 0x294c3df82d108ea)) (q (w 0x1cdc39f82950522 0x15606f81370972 0x2ac407a827d0049 0xc00e871d00ba) (w 0x21b450789b90d32 0xec4e5806d00aa 0x9c04f899b1526 0x13144b88049124a))) (q (q (w 0x269400685f10002 0x26c44a284d9109a 0x1b52001c575006a 0x2ed414886090562) (w 0x78c3888005082a 0x7841b180db06c2 0x2a4c02782e705d2 0x242c001803c800b)) (q (w 0x283c4dc8699000a 0x44d2894500da 0x266c01a89b10be2 0x13144b88027013e) (w 0x249401d89cb139a 0x1364426800d0092 0x13fc00484748007 0x13ec0168414800b)))) (q (q (q (w 0x21b40028dd30062 0x26944a280d702d6 0x86c0734005828a 0x19fc6be82f90652) (w 0x13641e6849d1b52 0xca417c40098726 0x116c22f89ef0616 0x2462585070a2e)) (q (w 0x362c50f8189000a 0x26c434c871d0726 0x266c2f8800f006a 0x74013800d013e) (w 0x1c241f480490076 0x424447810f1216 0x4344a280010206 0x213426289710006))) (q (q (w 0x2a943c3400589b2 0x7631285eb0a62 0x1c3c00289b90a4e 0xc086810307d2) (w 0xec4f58049124a 0x17c400089a5128a 0x27c4cd80351362 0x9c00684c512e2)) (q (w 0x1052001c4d9109a 0x223c72b842b137e 0x428787110212 0x3404f899b055e) (w 0x21344d28945004e 0x17c4262897109b2 0x147425880030a3a 0x1626289710006)))))) (q (q (q (q (q (w 0x31cc3df8d2f00d5 0x3ca012c565010e 0x112418583291e26 0x2406b802508d6) (w 0x395c1c985130c2e 0x43c44783db1216 0x1b429984af01fa 0x249400e89b9000a)) (q (w 0x26c400789a5079a 0x1c3c38889eb006a 0x428787030e3e 0x266c4e582af128a) (w 0x1474013800d013e 0x17c426289710006 0x27a2002c4d9109a 0x63c2a580cd0b8e))) (q (q (w 0x26e2004c3530dba 0x27ac28e89b1164e 0x24706888e803b 0x1efc39f80451216) (w 0x741a9886d0082 0xabc2878711000a 0x44d289451396 0x266c01a89b10be2)) (q (w 0x2134013800d013e 0x1474262897109b2 0x37c03140058006 0x25141a9800990da) (w 0x4013800d134a 0x26c400287b30e6a 0x21342628971006a 0x17c4001851d09b2)))) (q (q (q (w 0x1a643648e40803b 0x12042708252804b 0x1a9c01a815f0a32 0x2344185845d0012) (w 0x26944a2801d009a 0x9c0068001001e 0x36b42b187350efe 0x11b42358add104a)) (q (w 0x213400287b30aca 0x1474262897109b2 0x17c401a89b10006 0xe183825c8003) (w 0x16797816d1181 0x2542004c6e7140d 0x1f72007c0190986 0x254200ec85f000e))) (q (q (w 0x12ec320403189a2 0xf63e1892e8077 0xcea022cdd10009 0xbda024c8c70e1e) (w 0x7dc746404d8eaa 0x1943b6404f8252 0x3bbc197405581c2 0x12b411b823d04a6)) (q (w 0x1a6400383ef1d52 0x17fc3dc405d8dae 0x4741dc406393e2 0x1a61f981fd0efa) (w 0x2bf436a85531861 0x1d6264868080d7 0x1203bc22f0009 0x2bbc140407f8392))))) (q (q (q (q (w 0x22e2d18396810b 0x1a244c7802712bd 0x1a0c4ff4027936e 0x27fc03a8019097a) (w 0x27fc00c80748123 0x5243cb4075897a 0x25e1158004812b 0x13204dc1130ee5)) (q (w 0xdcc015835703d6 0xae0e383030586 0x2212026c68303d9 0x16dc2de88870126) (w 0x27e2558654813b 0x17e418e83610dd9 0x1914225802b1126 0xac59e80048057))) (q (q (w 0x1a443ef809f110e 0x131c447402b813a 0x2cf4447402b8056 0xac1818307000a) (w 0x135c43f402b9122 0xac4408019111e 0x8c629402b9122 0xc1c2f28db519d2)) (q (w 0x314c01a887e813b 0x223404e888f0032 0x23f2015c8910056 0x1774511409d8032) (w 0x28e26b8798813f 0xf1c6298e730f31 0x643ce877d0782 0x9a442f40a58f3a)))) (q (q (q (w 0x109420f8459014a 0x11c43e740a58832 0x29e3ce84c909b6 0x15b43ec821d0f61) (w 0x2a63be85e71b6a 0x8c00485d90d29 0x134c26b87ef0152 0x29c3f680a50f36)) (q (w 0x6442f828f003a 0x1df420c841f084a 0xf8c31040098f3a 0x7404f8792803b) (w 0x1df400c885f0012 0x109420f83c1078e 0x1f3a004c79d0832 0x109420f8009089a))) (q (q (w 0x17a400240098832 0x8e00383ee803b 0x10a204fc4170d55 0x11cc04340a5800e) (w 0x29e36c866a810f 0x12054c5e70009 0x178400240ab8382 0x2c62ee8004815b)) (q (w 0x12059c5cb0009 0x174400240b58bc6 0x2e62eb8004816f 0x12062c3110009) (w 0xa8400240cb8642 0x34614f8004819f 0x12040c0810009 0x1ec00240838106))))))))) (q (q (q (q (q (q (q (q (w 0x1ce039800480f7 0x1206dc1c70009 0x7ac00240e18606 0x3a60f7800481cf) (w 0x12075c1f30009 0x72c00240f1838a 0x1f603e800481e7 0x1207ac1f10009)) (q (w 0xa400240fb8636 0x44611380048053 0x12089c2250009 0x8241014005845a) (w 0x46610481d2822b 0xafa08fc20903a1 0x8242f7412d8412 0x4d610485ec825f))) (q (q (w 0x148a044c2090111 0x1a0c004413b89f2 0x2c403f85828013 0x18b41e185a4827f) (w 0x2dc3d883c70efa 0x28c4a341458efa 0xeda004c0090147 0xd458941479b5a)) (q (w 0xe5431d80a48293 0x5360688c928297 0x213a0a7cad31079 0x19f409841518032) (w 0x3f417e82fb06c2 0x27ac4e580eb14da 0x46c08b80088263 0x55e06d860682a7)))) (q (q (q (w 0x2cc2b880f31621 0x58614a8c8281e7 0xb2417e80e70485 0x28a0b1c9430716) (w 0x111a051c11b022e 0x3b4004411780fe 0x5960548d4a8237 0x442077c0a901dd)) (q (w 0xeca0b4c2f70e9a 0xae20b5c0650376 0x1220b6c2950c06 0x1dbc529873d0f02) (w 0x5ac387816d036e 0x34a024c2950b72 0x15c42e281430386 0x2e82069c60d081e))) (q (q (w 0xd44b0416b806a 0x39320b7c33502db 0x220b8c0b701d2 0x460088015002e) (w 0x161a00ac037023d 0x132c30780b100fe 0x18640788580802f 0x2c606d82de806f)) (q (w 0x38407a8129066d 0x47e783841481e3 0x11442c941298746 0x19442fb8431148a) (w 0xd8c1b486d50c46 0x147417083bd06c2 0x11b4296417389c6 0x3434216801282eb))))) (q (q (q (q (w 0x272c3f5873f19b6 0x4e3f487bb0fbe 0xe2c17b80e706ad 0x60616180e10666) (w 0x44e17a874d0225 0x2dc06780e90009 0x2840688284816f 0x60e31d80e9072a)) (q (w 0x4520c2c51d143d 0x15c329418984f6 0x1b5431187c91aca 0xe84457836104b2) (w 0x18dc1214057852a 0x64e162849a831b 0x11bc5da878b1431 0x14c0c4419588da))) (q (q (w 0x15940b981a280a7 0x1fa43dd87df0f82 0x5ce34887e70fae 0x1e340b9846d07c1) (w 0xd8436a862306ca 0x1a643ef87c10956 0x1fac3c4895912ba 0x255c42481738d22)) (q (w 0x3cac347870111f6 0x318c64e883c8313 0x1dec47d86bb0312 0x3cac26486910fd6) (w 0x30da0c4c91512a6 0x2a5c0b9845f1ad2 0x32746318957190e 0x1a443f5877b11f6)))) (q (q (q (w 0x20f40bf86bb1e56 0x24544a984c90312 0x305409d812882e7 0x4ee26281728253) (w 0x4ec0b9c6870301 0x33cc14483548303 0x1a1c16180e101e2 0x4ec34781810e02)) (q (w 0x318c09489608313 0x15946d6846d1256 0x6240b984350a3a 0x1e2425581550d76) (w 0x1a443f487bb0fd6 0x3642094cf2b0276 0x4a6094813b02e6 0x131409481811851))) (q (q (w 0x4ee28380108253 0x55638386f30e4a 0x5ce341812912c2 0x17e416180e10161) (w 0x60626181288163 0x1a1c0c4c53d02fd 0x20f20c0c4c50302 0x21fa0ccc4c50992)) (q (w 0x1fac3bd88fb193a 0x66e26281990d22 0x6040cd814b06ad 0x66e26289150d0e) (w 0x66c0cec4c502fd 0x604761819c8337 0x3e4058419b8336 0x3c438683370012)))))) (q (q (q (q (q (w 0x512058c0eb01c2 0x1a7c67f82c7008a 0x15c41c285830996 0x16bc5cd80f300fe) (w 0x1a1c05884c30336 0x125435d8181098a 0x5540b58172808b 0xc8c6234145808a)) (q (w 0x5163438045028a 0x15c419e80e90319 0x5143438ba1191e 0x130c0228155092a) (w 0x1e243eb8056808b 0x314c3f587e70aea 0x5545c5895d0d22 0x23ec4b089150d32))) (q (q (w 0x15e02284ab12b2 0x24541d58b3d12b9 0x1a1c022805712c2 0x11401f8960808b) (w 0x254a01fc683098a 0x132c6074045898a 0x15c5cd884880af 0xdac4e8813701ae)) (q (w 0x442898707020e 0x3a601f854d0a8e 0x4a200bc0171741 0x2c601f853f0162) (w 0x20ea094c4c51079 0x5fa04fcb4d013e 0x2e2a074c8fb01d2 0x2c4074409f813e)))) (q (q (q (w 0x318c0cc8687122a 0x1a1c0c4803f0d76 0x2c438380168163 0x1a1c2a685470022) (w 0x11b44ae4017807e 0x3fc4b087970e0e 0x307459f88b509f6 0x15c1ec80d710c2)) (q (w 0x1eec2b1856509ee 0x1a443f587e90e7e 0x318c008842b0a3a 0x132c4ac892b0d76) (w 0x1a1c255801718a6 0xfc2a685470332 0x151c0088017013e 0x114262803f0a9a))) (q (q (w 0x4da00bc03f0a7e 0x4796403f939e 0x131c5ec400192be 0x15e0838a3c808b) (w 0x1a5a04fc0b30b01 0xb2417c40b1815a 0x1522059c3890486 0x542bf40e98a9e)) (q (w 0x183465b86751a7e 0x2c9a00ac6e70bb2 0x39c05940ff8ffe 0xde78982fd006e) (w 0xbf433c8eb70d9d 0x131c00040b385f2 0x4940798008820f 0x11947af40f3892a))))) (q (q (q (q (w 0x14542848010824b 0x19fc02982fe828b 0x61c029c2bd0d72 0xde1c4803682ab) (w 0x2c20aac12702a9 0x1da065c0cb0dc6 0xf203bc11109e2 0x2e4a0b5c52707ba)) (q (w 0x14940a58a45048a 0x27a0a5c55d0a3a 0x11b4521409f8ae2 0x1c6c1d1402d805a) (w 0x5fe1b384cc82e7 0x6063ca8b010e15 0x1c9436686331895 0x90a0c3c6d90d32))) (q (q (w 0x351474b8573156e 0x2c2c62581590c6a 0x1b6434c88ab1d52 0x93462541898e0e) (w 0x960c38189004a 0x4f402080211115 0x294c39a87b305a2 0x37c07f8a8d0c16)) (q (w 0x257429385410206 0x1c495895912ae 0x136c0004021907a 0x2b2c010886081ff) (w 0x3fc4a989630002 0x188c2d780628043 0x1ddc28e8697019a 0x1b5c651830d031e)))) (q (q (q (w 0xe4c01d40638d32 0xd841568d368077 0x37e06f810f13a6 0x2cbc095826119d9) (w 0x9dc75782cb13e2 0x2d9406680b31b16 0x1ddc23580850046 0x18c1c0830d031e)) (q (w 0x21fa011c6d7000e 0x18e28e852917f2 0x18c2a0803b029d 0x218406f88fb0046) (w 0x1b5c003895d107a 0x40838acb0042 0x862b5895301fe 0x152011cacb0001))) (q (q (w 0x135c000403b8376 0x4340bf40218042 0x12202acac50442 0x149c3fa8f3b021a) (w 0x426980208093 0x21626980008043 0x8448a835312c1 0x255a059c00109ae)) (q (w 0x3fe00380df89ae 0x19c43f80fd006d 0x23ec0af835b16e6 0x2b44ac892b043a) (w 0x23ec062868d12aa 0xde07f8953043a 0x302033c0d11561 0x19c050880b1dee))))))) (q (q (q (q (q (q (w 0x205c1b0805d0316 0x15c0438d3910fe 0x27c40878ab10a3a 0x23ec34c86d7046a) (w 0xdc28b839b12c6 0x2cc0008acb0042 0x5f40a6881680af 0x58c77b8087125a)) (q (w 0x2c4031880b0c3a 0x8d44f88e971562 0x3144b186990dae 0x2cc01b851700ae) (w 0x401081071596 0x4201bc96112a6 0x135c01b405788f6 0x2c5201bca050002))) (q (q (w 0x18e507805d8efe 0x1dfc18f89cb00d9 0x17fc58a822102e6 0x258c11a89f10a3a) (w 0x135c14a89591256 0x145c0af8a9300c6 0x10a031c0ff0b72 0x7646918bb5100a)) (q (w 0x189432b810d0092 0x10e14a85b90a4e 0x1f4c0218a8d0565 0x10e2dc82950a4e) (w 0x2c2c2ff86230c55 0x23ec36b89f10726 0x135c14a8963029e 0x16e4031810f0086)))) (q (q (q (w 0x2b2c010851701fe 0x2cc09980370002 0x2010c00115aa 0x8650280211c76) (w 0x15a201bc34d0ac5 0x426980010042 0x1f403980088043 0x12609180088087)) (q (w 0x1a5a010c68b0041 0xd457c4063818a 0x843228269122a 0xd479b40678002) (w 0x1de455c825512a6 0x8c03380211ac2 0x258c01a8f3880fb 0x2fea058c0210143))) (q (q (w 0x56c1b08ba31de2 0x2c426b8ad50e0e 0x8c00080670042 0x38945c3407d80fa) (w 0x1f2058c51d0a4a 0xd4576407d8d16 0x4ea059c02111f6 0x1c1c6ce87230c66)) (q (w 0x21403e80b28183 0x84054806300fb 0x1b9c56a40638002 0x1a2c000802100c6) (w 0x44265856e80c7 0x258c01a8992810b 0x2ce26b89548153 0x52062c0a919c2))))) (q (q (q (q (w 0x84000851706b6 0xb8c01d8054802b 0xee29385410a42 0x135c4aa801510c1) (w 0xec346800100c6 0x56011806300ce 0x1a2c00a81490ad5 0xd469940158042)) (q (w 0x8c400a403b9256 0x5600080210076 0x5401dc1bd0001 0x15601a8f32802b) (w 0x5601080150141 0xc4c00887070ad5 0x1b7c26b83170726 0x84000807d002a))) (q (q (w 0x2184735856a80c7 0x21fc0a785290a82 0x1f409984d700c6 0x401080150046) (w 0x2672000ca050076 0x39c17b40158c02 0x8e00c89828043 0x249a01dc09d1219)) (q (w 0x144c09d4063856e 0x264c00b896680cf 0x347431c82f080fb 0x2861c48c20813b) (w 0x23ea02bc48500ad 0xce2068c9150c3e 0x5c4b1410382de 0x65c008410792a2)))) (q (q (q (w 0x2d4696410d813a 0x634380008247 0xa3a09dc58d1acd 0x40c9413d8002) (w 0x5c409f84cb0486 0x42b8833d0286 0x1a4433389b2827f 0x544b08103006a)) (q (w 0x149c439803b0126 0xaa42558075109e 0x42c74341438002 0x52600082c31442) (w 0x360401b86750925 0xcc403680b51512 0x1cfc4e587bb12c2 0x1f7c3f487890ef6))) (q (q (w 0x16dc54986910fd6 0x50c4dd89a91292 0x1a3c0b687011366 0xaa4087855d0736) (w 0x403f8075109e 0x547a984de80db 0x1574347807f00da 0x403a82a90956)) (q (w 0x1b60b689b3167a 0x22440a48b3d01c1 0x5408186910026 0x26cc036803b0126) (w 0x12ac0a189bb02da 0x1d44d4884f0552 0x67a009c21f0002 0xaa400989270956)))))) (q (q (q (q (q (w 0x4a441f40138002 0x5603a80130032 0x27344f5813b05c9 0xdb403884230efe) (w 0x24e29e891480db 0x41c09f895700da 0x426280130032 0xb1c3578cfe80db)) (q (w 0x27c2c180e901e6 0x1c42d78f2b0ae2 0x1fc4a9859f10fe 0x131400c8107092a) (w 0x1b404984c30002 0x426280150026 0x45c085811a80db 0x416180e101e2))) (q (q (w 0x1b6262806d11f6 0x188c2c98b6b0ca1 0x20641c6808100d6 0x25d464e8cc71102) (w 0x1f043f5877b00e2 0x1a443f387d70fbe 0x1ae00c896f0b6e 0x1ac040c53d056d)) (q (w 0x185c33a84d112ca 0x34a454485ff0c32 0xd41e680b50246 0x5403f857506fa) (w 0x4009801900da 0x1fc05a8168802b 0xdf400080e10586 0x5401d835701ce)))) (q (q (q (w 0x56000801300da 0x24a035c00101a5 0x2a40358b4d00e2 0x400b8575006a) (w 0x1314038810680d7 0x13145c5406d8032 0x1b4262809280e3 0x4c000806b00e2)) (q (w 0x2fc0d7406b802a 0x45406a82730066 0x1641fa80090112 0x3a435c815500a6) (w 0xe24093849507ae 0xce00082c30142 0x303c0338b490b9d 0xccc05081d70066))) (q (q (w 0x1f7c3e082c3092a 0xce0008b4d0d22 0x3e4004804f06ad 0xeec015803301da) (w 0x6408380d10c3e 0x1a4447d82c312ae 0x13141ba8b4d0986 0x4c00a806b00ea)) (q (w 0xd426f40338002 0x157403a868f0066 0x25bc59e8080809f 0x640198015009e) (w 0x259200ac0010026 0x6401980150062 0x5602280138026 0x4c006c00d12bd))))) (q (q (q (q (w 0x1cf427f80388063 0xce0878e4f0d62 0x2b54018c0010061 0x40148ce88073) (w 0x13e0098a04808b 0x304053846300cd 0x1b5c30685d91a8a 0xd5c13c816880a7)) (q (w 0x1fc161811700d2 0x16600080ad0052 0x23ec10e85511229 0x4003895712a6) (w 0x11402d84d700b2 0x13c03a8029015a 0xc426980151596 0x23ea00ac0010072))) (q (q (w 0x1164ab8953043a 0x337c1a4826513f2 0x1c01a86e70bb2 0x12fa02cc00109a6) (w 0x23202dc21d089e 0x24ac4ac802d0c16 0x135c4fd886112ba 0x42938551051e)) (q (w 0x22d445181f4805b 0x218439a87b30a42 0x24ac4ac828f0c16 0x149c01685df12ba) (w 0xb600380df0002 0x38ea035c2970881 0x5402c84d3005a 0xc4565804f0026)))) (q (q (q (w 0x14c4b140138072 0x2b47244015806a 0x27c2016c0010052 0x3aa477880670c2e) (w 0x5841b08ba31a6e 0x257404986d705c2 0x5408784d712c6 0x23ea00ac001005a)) (q (w 0x426b89630006 0xb400a80de805b 0xe40278013000e 0x1a0c009c0311596) (w 0xb1c07682de802b 0xc6000834a805b 0x3600080150019 0x50200ac0010059))) (q (q (w 0x11d445a88a30b82 0x1d342fd402d967e 0x3d40708111012e 0x418c40398002) (w 0xf4c6b18580809f 0x4c353864306de 0x19d404240538002 0x13c1a186e9192a)) (q (w 0x400686df032e 0x166565800c809f 0x312033c1390019 0x400680290aea) (w 0x1dc3c38a7e80db 0x3dc09b83990e7a 0x59c036805301ae 0x1c00986a7021e)))))))) (q (q (q (q (w 0xe6c03f806700b2 0x40068029015a 0x14e00684d711f6 0x43c0ed8a7905d5) (w 0x134c26b804480db 0x164006800700ce 0x324030848e80e3 0xfc57b8529185a)) (q (w 0xef45d1887f1906 0xfe4ac81db021e 0x4421580b107a9 0xda42808313095a) (w 0x13c036886106c2 0x25645d5801f007e 0x43c1de801300aa 0x19c01a89630dbe))) (q (q (w 0x3402c805300e2 0x17201fc00d01fe 0x135c4ae81db1be6 0x1640338053001a) (w 0x3400380df007e 0x13e566800c807f 0xd4080403f807e 0x14e01f800d0c8a)) (q (w 0xd2c4b1826d10c1 0xfc00989150196 0x135c02c8067021e 0x3202ac001001a) (w 0x26c3d9405d89ae 0x1ac20d406d9a1a 0xc4430850100da 0x24544b182650dc6)))) (w 0x12fc02d85b900ba 0xfc006801303b6 0x14c02c8067021e 0x18c00100aa))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,53),(1,1148557009911996468),(2,8560118009300832550952),(3,2040039),(4,9798992004),(5,19949194611137382822494212),(6,2031845),(7,139103322046585),(8,14631420108),(9,1876092),(10,12349374611),(11,17114521721),(12,16979533911),(14,132506789158952),(15,35738087776278),(16,7010591510958326538280),(17,1008874494372872279),(18,9408979024653212639352),(19,16913465464),(20,136901613223976),(21,6752219967892903854110),(22,479164098140114835557433659434000065994777),(23,3800452665380647936007),(24,1031424377138978871),(25,10323037385189537927884459151956447897041645019156),(26,16175112393),(27,7139715221655244075063428449320988),(28,1044935729870856232),(29,963870384137904182),(30,4685981958111746572358),(32,1010265461698437987236542169117),(33,110510717607976),(34,569520125296690700128210133017),(35,262474118556631218402674139167),(36,824246153117843588),(38,16912424984),(39,15369420854),(43,119860794826897),(44,1876054),(46,1876169),(49,963875881696043072),(52,5050914267212664854467792319053876),(57,110510113611816),(61,84121834528808),(62,1026889992394014806),(63,125905154768936),(65,110511187370024),(67,508960090515578897),(69,106115154231348),(72,153),(74,980480550526275350749570637851),(76,515044717463179285298995593348),(78,77077581330128137985966239),(81,824242854582845560),(82,631421964366411451708906930366),(85,95118829191208),(86,136904835899432),(89,16711975012),(91,8892371076208741384232),(92,128108608430120),(93,7084378487251285475380),(98,1121528810715463780),(102,139104328851662),(103,132503030849576),(109,90718635196456),(112,101717106917416),(113,65967969625543085155113219779864010777),(114,3568541228425153693567262598868324789866668054),(115,100617059360808),(117,127005875298344),(118,10000425012),(119,1148554810351878184),(120,968374534258720808),(122,100616522227752),(123,10537312308),(124,10000310324),(125,101715093651496),(127,2039910),(128,136902620348480),(130,574467049787510335894369747079),(133,1031425481684066356),(134,631419546256396195582153318557),(137,57732997112666570104045608),(140,1026915284114505769),(143,2292174755704676234238833057022001),(146,8228180198765087563912),(150,8855301943827497320489),(151,8855486620552901754921),(152,1022608294705032899583736995880),(154,9150666052579048063017),(156,2039832),(158,2072733),(162,14832746653),(163,58488182004999253497139698105057427460),(165,1569466269425540671041200440794368120994483340585944432686),(168,684615321202122776),(169,100615582834820),(171,824242853374230568),(172,14161658060),(173,391848905870336025),(174,983009019209995691254937231378),(178,1139547611097137192),(181,38387564200851428122222671),(186,1585329197751590943),(192,292756517445353489),(193,9408879905323732836392),(194,5172633491494854183167556318314591),(200,16711745560),(202,3813581254192924811505372718707514312801435652),(216,1148554809747972148),(220,89464348029149190027550728),(239,1445703312832929799),(242,10846928735012546469894),(246,16912449560),(254,1121500773102043188),(256,38387453493357689371549721),(262,6490650879657268016648745269076023),(270,38387195238940657437827097),(272,436900847075991600),(285,279807395833728110513388732462),(287,38387564236878025916399665),(295,16711975037),(299,15033368672),(308,16711688304),(333,436899197472710678),(343,12618036868861837647879),(353,12282388532),(367,828760198978109492),(369,21103644608692004916113431087076843545),(374,3925084980185476490402000250748499459504652292),(386,391843406701338644),(387,136901614297140),(396,11611119668),(409,16979959860),(417,11678228532),(418,1121496923536261172),(421,12953296948),(426,828760199582089268),(427,16979968052),(434,14906410425567597305911),(452,105015642783903),(453,140200551833772),(462,153933305790469),(467,3837386685925652897799),(468,69823350890518),(478,1491011),(487,990907380232396852),(488,4169256917175804018696),(505,1121500773101920308),(507,1035945575865442438),(508,168797668150216573936684183444274720972806),(555,1121496923536334900),(570,1585329197751574557),(574,2080894),(581,77078282130749906077515828),(594,5172640921854877449831331848855574),(602,824254949345116212),(604,292760365736050708),(618,1135024766794563705),(630,9408979020803646677044),(648,136349643104280),(656,423386195674996755),(669,31433842382078812268707848),(670,16980123700),(682,100615985537171),(683,1121528813735911607),(685,15301812311),(692,16712073328),(697,15436906723),(700,9408979012556504358964),(718,1139547061273624663),(721,106115691372596),(725,479170744320658579344101478790298560110621),(737,1080932088410931287),(760,136352931709024),(762,1022608598670675382811293573145),(773,1860056472676524126),(781,1139536064412590180),(805,34155733495824480477560849),(841,14362001472),(866,38387564200851427920691238),(884,9445881516149313994911),(899,140204713058509),(900,1787965337157812228),(924,3449113),(927,3547417),(933,3383583),(935,3547423),(939,3350823),(957,3547447),(964,3547457),(967,9408884439712303341743),(977,3449175),(989,3514721),(994,3481959),(1081,4685909891719199383577),(1111,175926222889001),(1174,1008928926440464542),(1189,119687567144357779625852969),(1251,3579060201952221798408),(1253,3383639),(1266,113260906135695),(1276,16711680064),(1278,16644251768),(1280,16711352344),(1282,983064),(1286,2629929),(1288,31435871731111196889522201),(1293,4685981958111478136912),(1296,9408668240540568117398),(1309,4685968442362645954608),(1341,15302459517),(1353,4169428084752130891798),(1376,9150490359409638965264),(1378,436900847075991614),(1381,2039894),(1384,17047691390),(1386,16913473660),(1390,1585329197751713809),(1392,69824827367455),(1405,1080990367828746281),(1410,2398355979149095649300),(1418,175929444278313),(1421,137454121574547),(1431,963857191877664901),(1438,66528037314601),(1450,14942159953224739758086),(1487,138553766936697),(1493,563003285842878486),(1502,1117018059497611305),(1508,15301812310),(1509,139653278580857),(1527,136354743689336),(1564,69825297129534),(1567,16644866134),(1574,138555109081189),(1577,1867862),(1578,138555109965948),(1586,16913072229),(1588,31433842382079911780335624),(1590,9408965499558397796542),(1596,176475777458198),(1597,138551350829120),(1600,4685864843627626627097),(1625,1035950524204638342),(1630,436900847076171798),(1636,14093884491596093440062),(1640,120960977502356),(1669,436899747228540953),(1670,1585320401323089951),(1691,1148557009912316094),(1705,47833118335007),(1748,124809335308436),(1750,193520556818509),(1785,1860034478551121945),(1843,3023169),(1917,8523220018653901873302),(1945,16711745632),(1946,16644841592),(1973,572010485164728342)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2743073 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1c018805d12ad 0x1747994031801a 0xc60278031001a 0x1fc00a80390011) (w 0x3418382c30216 0x155402440398002 0x3dc05d8ae110fe 0x3f40fe403f8002)) (q (w 0x30e42808361197a 0x314293803f10c2 0x155c26389510aea 0xc1c161810b006a) (w 0x4009800d0062 0x3432280350202 0x340568038806b 0x1261f980088073))) (q (q (w 0x1e1c39c87bb0059 0x25644308b150f06 0xb641e892b12ba 0xe4c510811d0091) (w 0x12600083070586 0x19409580c70015 0x12e429d83f300c2 0x258c07e80490716)) (q (w 0xc6401f81b50176 0xa540af845701ee 0x2814495895d005a 0xe457d82c30216) (w 0x17402c84ab000e 0x1a3c26d8307006a 0x4c018839b001a 0x342c43f400b8002)))) (q (q (q (w 0xfcc2808009023a 0xd2c2d1808b10c2 0x42c0098191122a 0x34183805d0586) (w 0xc402c800b0002 0x2e006805d1e66 0x3603780790011 0x3da009c00105bd)) (q (w 0x4076402d8002 0xd600080f88063 0x14f201cc0010585 0x41a2403f8002) (w 0x13e00083548093 0x122a029c00106ad 0x419940558002 0x16e000834280b3))) (q (q (w 0x6c202ec00107e5 0x427640678002 0x1b600084b480d7 0x15e2001c0010005) (w 0x405d406f8002 0x1d600082ec80e3 0xc1a03bc001079d 0x401440798002)) (q (w 0x1fe00080fa8053 0xaa034c00100d1 0x406d402b8002 0x21600080e08103) (w 0x3c2044c0010155 0x40ab408b8002 0x2363418bee8003 0x2c4aa40938016))))) (q (q (q (q (w 0x26e0058c3e812f 0x2204fc00b18a5 0x4a050c031006a 0x1c2040c0350102) (w 0x20400480310242 0xc601c80850116 0x2c4c780190099 0x1c603f8510809b)) (q (w 0x213404f801913f9 0x27c03fc1ed0032 0x27c02686890117 0x24943448062814f) (w 0x12ac053821d1236 0x14a054c00b013e 0x20c4af40ab816e 0x2a400c899b0156))) (q (q (w 0x64426809f00e2 0x7b42ce809f03da 0x27c0268689013e 0x12ac4398062809b) (w 0x43c1d4892480c7 0x1c4341806280e3 0x7b2026c09f009a 0x1b402940638032)) (q (w 0x242c000806d8146 0x27c0f68063109a 0x2e7a000c093009a 0x14a031c0190016) (w 0x1014254407181ce 0x1cc02180a10932 0x7402980cf000a 0x3f47b584f709be)))) (q (q (q (w 0xe4042807105f6 0x18c4d889b71216 0x4099804d0956 0x2fbc3418001813e) (w 0x2b52000c00b0002 0x42b4802902ca 0x135c3448096800b 0x60028001003b)) (q (w 0x252a002c00b18a9 0x98c562822106ce 0x10e293805305c6 0x149c09e886d01c6) (w 0x13600c89a5128a 0x27a031c13d10d9 0x249a039c005009a 0x1cc041c9250032))) (q (q (w 0x24c000809f0116 0x25e00580b280e7 0x112051c13900e5 0x10a022c09f05c2) (w 0x218401785210e12 0x149c495895712b2 0x12402781190036 0x2c03c8039000e)) (q (w 0x1741b08c388037 0x4f447d801b0142 0x135c02289610a4e 0x1c000809f0146) (w 0x603989f900e6 0x6000801d00e5 0x26da017c1511099 0x27c255803f09aa)))))) (q (q (q (q (q (w 0xc1406e81468087 0x1ecc08785210536 0xee01d890a808b 0x26c2024c0430001) (w 0x234024404f8b86 0x600082690016 0x27c0f680191409 0x320411f82008093)) (q (w 0xdb4000809f0a4e 0x27c041804900bb 0x7b400c806c8093 0x21401c8081005e) (w 0x27c25580490076 0x263c30d8990805f 0x1e8c157406d8016 0x1b1466481e51002))) (q (q (w 0x1dfc3d985aa80e7 0x286c305816b08de 0x2b0406140798a4e 0x14c13a827f12be) (w 0x15940d5882508d6 0xbdc3d9838915ba 0x21b403c899b0262 0x1c402c8945134a)) (q (w 0x4cc0028019027a 0x42938085005e 0xec041806d0072 0x6604f84ab0092) (w 0x6403f804d0009 0x16049809f0106 0x1744fc40198272 0x5ea00cc0050032)))) (q (q (q (w 0x2014039874f04d6 0x1b14664802b0eae 0xd841c480fd0082 0x182c17b82fb0f66) (w 0x218401c807100b2 0xefc26b88fb12b2 0x25c4fc80ff007a 0x2b5409e85270052)) (q (w 0x400280190272 0xd8451d402b813e 0x255c01a862500d2 0x245414a88fb0036) (w 0x2b5409e802b09ae 0x12ac00c81390266 0x4322809f0a4e 0x1400e8005000e))) (q (q (w 0x1626b812e8003 0x2b5200cc0430001 0x60008019007e 0x400e800b011a) (w 0x27c01182568003 0x44bb86890002 0x259c26180018016 0x134c03640198016)) (q (w 0x1a0c00080190956 0x263c26980008033 0x66342800b0032 0x6600c8f350001) (w 0x6e0dc8a0d115d 0x600084d30031 0x1f200cc68500d9 0x4005898f0ab6))))) (q (q (q (q (w 0x1aa011c685003b 0x16437480110a96 0x223a015c7070db2 0x44dc802b1aa6) (w 0x8c03189b6805f 0x2d542378032806b 0x1d201ec365041a 0x4dc1ce847501b2)) (q (w 0x1e0c3c387390f76 0xe9c01a829b007a 0x43c4d283bd1526 0x26dc017804f0b62) (w 0x26c04580231216 0x257c01185f1003a 0x7600e86890046 0x8e00480551635))) (q (q (w 0x741cd80310031 0xe41c880208033 0x2840114021810a 0x6634180188047) (w 0x12c1c580890225 0x8c07a82fb05ee 0x21401c808100b6 0x644dc80218042)) (q (w 0xe6c2c48573003a 0x2f2a00cc00b0002 0x2f2200ec00b0002 0x60c02d40238016) (w 0x2c2ad8022805f 0x223c0158c4c8047 0x26e401ac98f1aa6 0x404d80231216)))) (q (q (q (w 0x17d43d9403d8016 0xf240a58da915ba 0x27408681450856 0x2eac0ad836106d2) (w 0xe6c4db8701003e 0x43c2ae89b9134a 0xb46a9888f1362 0xbc412813d0002)) (q (w 0x354c447803d1372 0xef4485809b014e 0x64011899b0172 0x1cfc072401f8002) (w 0x43c3df87890ef6 0xbe0ef83f8805b 0x11b408f820d0972 0x56c1b1802d0aca))) (q (q (w 0x10627f810f0536 0x1494106802f0065 0xa6c27f80410abe 0xb42b1402f821e) (w 0x10601685668067 0x1042378c790419 0xcc292810f0536 0x272c06e81948083)) (q (w 0x47c3bf81df0972 0xb423a8567041a 0xcc292804106c6 0xa6c01386a7005e) (w 0x26944af801f10da 0xf44d8810f0032 0xef4485809b014e 0x257c01185f10046))))))) (q (q (q (q (q (q (w 0x844cf401f8046 0xf600580010ae6 0x4c089804b0141 0xbdc00e838b0112) (w 0xe6c01e80eb05f6 0x7c04280390032 0x54c03d81128027 0x12c089401d810a)) (q (w 0x2cbc04280150012 0xe4c044801d0062 0x3ac17d82f70716 0x21400989b91336) (w 0xe6c00c801f0072 0x4e26d80098002 0x4e0098a010011 0x560008ad10011))) (q (q (w 0x147469b839500a5 0xbc6a9803310fe 0x4f44a988611596 0x25644ae896109a6) (w 0x3bc00983bd11f6 0x2400a802909ae 0x4c12780088027 0x423e40138016)) (q (w 0x15cc1cd8021002b 0x2c0098009000e 0x45e589b88013 0x156c34940138016) (w 0x2c0048013002e 0x249401f80268027 0x135c0048013002f 0x4c00489148027)))) (q (q (q (w 0x4c4aa4009807e 0x4c63240198016 0xd2004c0190012 0x2c00a809f09ae) (w 0x4c26b80168027 0x26c2009c4d71216 0x4e011801309ae 0x26da00bc4d71301)) (q (w 0x26ca00cc4d7004a 0x6600c89b10006 0x5400c84d717dd 0x4e00980230016) (w 0x314c0158d5310fd 0x255447d8c650016 0x54011895f0202 0x66005801312ba))) (q (q (w 0x257c00c800318c9 0x5400989550046 0x8c50240138016 0x7659e80088033) (w 0x11d43298e670419 0x1b54016823b0c46 0x1041b0836906c6 0x43c14d898f052a)) (q (w 0x269401985250a3a 0xbc004800b18a6 0x26dc34c813d10da 0x2c62983bd134a) (w 0x745f7401f89ae 0x7c26b800b0026 0x640098015003a 0x14740178032803f))))) (q (q (q (q (w 0x258409e84a510c2 0x25644aa8c53021e 0x2c004800712ae 0x25544af86890043) (w 0x5400e83bd003e 0x7600580190026 0x16fc2dc8007130d 0x7e0058009177a)) (q (w 0x9601184d7136d 0x7c00e84d70075 0x5c009809f0956 0x36b404a40178046) (w 0x1eec0ae817902ea 0x1e1c06c874b0e72 0xe84582877f0f06 0x240848529052a))) (q (q (w 0x31a402389c6803b 0x6e00481090036 0x612013c0d70971 0xa60c0808701fa) (w 0xd8417f81050255 0x1f142cb83a103ae 0x1ea43d283db0f12 0x342588057081a)) (q (w 0x1bc58d84970942 0x19142c48573026a 0x12ac0998295003e 0x2400180390d32) (w 0x139401b402b8016 0x1eec0bc8d0d02ea 0x743bf87870e96 0x14a400982950742)))) (q (q (q (w 0xbfa00ec0090212 0x1e3c4f280af00a2 0x100c1fd84010132 0x440ac8cd100ee) (w 0x18ec02940118072 0x334008892d014a 0x4b2008c13d0356 0x2cbc04782ff03f2)) (q (w 0x11940928099017a 0x105c31c847b014a 0xb600481ab0072 0x17c01680270021) (w 0x741b0813d0036 0x192c412802b1336 0x7c0bb85290212 0x12ac09982950736))) (q (q (w 0x25144c789a51302 0x27c01280170006 0x6400a80230c8a 0x4600580090026) (w 0x191441281af0051 0x223c4c081330736 0xfda00dc0090b12 0x4142068cb318da)) (q (w 0x128400d800d00ae 0x4d40378b1b092e 0x12ac32285890ae6 0x223c09e83930d32) (w 0x2c00480390006 0x3f477d8052801b 0xf44004401b8072 0x1eec23a8074803b)))))) (q (q (q (q (w 0x2c5425c878701b2 0x6c00e806100ca 0x4f4436800d1336 0x26944a28011111e) (w 0x9400b80031302 0x5404f8023052a 0x3600480190026 0x2584010800311f5)) (q (w 0x34495895312be 0x8c00a80190026 0x135c005808d001b 0x36005800d14f6) (w 0x3c4af401189a2 0x34269801112c2 0x340088a7a801b 0x10c041400d8016))) (q (q (w 0x2c046800d013e 0x217409e8c7a801f 0x46005800d1236 0x240ed8df30089) (w 0x14742528c7a802f 0x43c5088011002e 0x7c47a8091106e 0x247448f891b1252)) (q (w 0x4c0068919000e 0x2c004809f001e 0xc63d40118002 0x3c48d89290022) (w 0x6000800b001a 0x600084d3001d 0x4c322800500cd 0x2c0078001000e)))) (w 0x150012 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h16 h28 h36 h44 h58 h59 h64 h81 h94 h106 h108 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u30 := (R u94 Z1500 94)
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
  have good : Claims4 f s2743073 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3883,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z984 u81 81),(R u108 Z1855 108),Z2765⟩,⟨⟨Z186,Z3971,Z186,Z186⟩,(R u85 Z1170 85),Z2047,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z515,Z4057,Z515,Z515⟩,Z1421,Z2345,Z3316⟩,⟨⟨Z771,Z4138,Z771,Z771⟩,Z1586,(R Z2589 u122 122),Z3615⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3913,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1022,(R u101 Z1895 101),Z2804⟩,⟨⟨Z334,(R Z3993 u36 36),Z334,Z334⟩,Z1215,(R u108 (R u106 Z2145 106) 108),(R u121 Z3144 121)⟩,⟨⟨Z554,Z4074,Z554,Z554⟩,Z1438,Z2385,Z3352⟩,⟨⟨Z819,Z4154,Z819,Z819⟩,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2636,Z3716⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3931,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1073 85),(R u101 Z1938 101),Z2855⟩,⟨⟨Z403,(R Z4022 u36 36),Z403,Z403⟩,Z1232,(R Z2222 u123 123),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u108 Z600 108),Z4095,(R u108 Z600 108),(R u108 Z600 108)⟩,(R u94 Z1530 94),Z2416,Z3447⟩,⟨Z920,(R u101 (R u65 Z1692 65) 101),Z2662,Z3784⟩⟩,⟨⟨⟨Z149,(R Z3949 u36 36),Z149,Z149⟩,(R u85 Z1112 85),(R u101 Z1997 101),Z2899⟩,⟨⟨Z473,Z4040,Z473,Z473⟩,Z1341,Z2276,Z3296⟩,⟨⟨Z689,(R Z4112 u36 36),Z689,Z689⟩,Z1553,(R (R Z2456 u44 44) u64 64),Z3517⟩,⟨Z954,(R Z1787 u36 36),Z2688,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3896,(R u1 Z10 1),(R u1 Z10 1)⟩,Z989,(R u108 Z1862 108),Z2769⟩,⟨⟨Z191,Z3975,Z191,Z191⟩,Z1187,Z2052,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z519,Z4061,Z519,Z519⟩,Z1425,(R u106 Z2362 106),Z3321⟩,⟨⟨Z776,Z4142,Z776,Z776⟩,Z1591,Z2594,Z3619⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3917,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1038,(R u101 (R Z1904 u69 69) 101),Z2829⟩,⟨⟨Z344,Z4003,Z344,Z344⟩,Z1219,(R (R u106 Z2168 106) u122 122),(R (R (R Z3182 u30 30) u61 61) u64 64)⟩,⟨⟨Z558,Z4078,Z558,Z558⟩,Z1446,Z2389,Z3380⟩,⟨⟨Z825,Z4158,Z825,Z825⟩,Z1641,(R Z2644 u123 123),Z3724⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3935,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1079 21),Z1957,Z2866⟩,⟨⟨(R u1 Z411 1),Z4027,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u121 Z1274 121),(R u108 (R u106 Z2253 106) 108),Z3247⟩,⟨⟨Z622,Z4099,Z622,Z622⟩,(R u94 Z1537 94),Z2421,Z3458⟩,⟨Z924,(R u106 Z1749 106),Z2676,Z3810⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3955,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u21 Z1140 21),Z2009,Z2906⟩,⟨⟨Z491,Z4044,Z491,Z491⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),(R u101 Z2310 101),Z3302⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4126,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,Z1558,Z2476,Z3545⟩,⟨Z962,Z1799,Z2692,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3902,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1010 u28 28),(R u37 Z1875 37),Z2792⟩,⟨⟨Z287,Z3979,Z287,Z287⟩,Z1197,Z2059,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨Z528,Z4065,Z528,Z528⟩,Z1429,Z2370,Z3327⟩,⟨⟨Z808,Z4146,Z808,Z808⟩,Z1597,Z2613,Z3651⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3922,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1048 21),(R u37 Z1913 37),Z2839⟩,⟨⟨Z353,Z4011,Z353,Z353⟩,Z1223,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3198⟩,⟨⟨Z563,Z4084,Z563,Z563⟩,(R u94 (R u85 Z1478 85) 94),Z2394,Z3403⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4162,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u94 Z1645 94),Z2648,Z3756⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3939,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u94 (R u85 Z1104 85) 94),(R u37 Z1969 37),(R Z2880 u64 64)⟩,⟨⟨(R u65 Z443 65),Z4031,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R (R Z1309 u25 25) u28 28) u30 30),(R u108 (R u106 Z2260 106) 108),(R Z3260 u123 123)⟩,⟨⟨Z647,(R Z4104 u36 36),Z647,Z647⟩,(R u94 Z1541 94),Z2427,Z3491⟩,⟨(R Z930 u81 81),Z1754,Z2680,Z3825⟩⟩,⟨⟨⟨Z175,Z3960,Z175,Z175⟩,(R u21 Z1144 21),Z2026,Z2910⟩,⟨⟨(R u106 Z500 106),Z4048,(R u106 Z500 106),(R u106 Z500 106)⟩,Z1373,(R u101 Z2317 101),Z3306⟩,⟨⟨(R u94 Z709 94),Z4130,(R u94 Z709 94),(R u94 Z709 94)⟩,Z1562,(R u121 Z2516 121),Z3570⟩,⟨Z970,Z1811,Z2700,Z3873⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3908,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R Z1015 u28 28),(R u101 Z1890 101),Z2797⟩,⟨⟨(R Z298 u69 69),Z3985,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1202,(R u121 (R u106 Z2100 106) 121),(R u121 Z3132 121)⟩,⟨⟨Z544,Z4070,Z544,Z544⟩,Z1433,Z2375,Z3337⟩,⟨⟨Z813,Z4150,Z813,Z813⟩,Z1603,(R Z2619 u59 59),Z3666⟩⟩,⟨⟨⟨Z87,Z3926,Z87,Z87⟩,(R u85 Z1062 85),(R u101 Z1933 101),Z2849⟩,⟨⟨(R Z379 u16 16),Z4018,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1227,(R u108 Z2201 108),(R Z3205 u122 122)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4088,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u85 Z1490 85),Z2408,Z3434⟩,⟨⟨Z896,Z4166,Z896,Z896⟩,Z1651,Z2654,Z3761⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3944,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1108 85),(R u101 Z1986 101),(R Z2885 u64 64)⟩,⟨⟨Z460,Z4035,Z460,Z460⟩,(R u94 Z1326 94),(R u108 (R u106 Z2264 106) 108),Z3292⟩,⟨⟨(R Z668 u69 69),(R Z4108 u36 36),(R Z668 u69 69),(R Z668 u69 69)⟩,(R u94 Z1545 94),Z2431,Z3509⟩,⟨Z943,Z1761,Z2684,Z3830⟩⟩,⟨⟨⟨Z180,Z3965,Z180,Z180⟩,(R u85 Z1166 85),Z2043,(R u121 Z2941 121)⟩,⟨⟨(R u106 Z505 106),Z4052,(R u106 Z505 106),(R u106 Z505 106)⟩,(R Z1390 u123 123),Z2332,Z3312⟩,⟨⟨(R Z747 u16 16),Z4134,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1582,Z2573,Z3578⟩,⟨Z980,Z1845,(R u101 (R u85 Z2742 85) 101),Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3885,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z985 u81 81),(R u108 Z1858 108),Z2766⟩,⟨⟨Z187,Z3972,Z187,Z187⟩,(R u85 Z1171 85),Z2049,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z516,Z4058,Z516,Z516⟩,Z1422,(R Z2354 u42 42),Z3317⟩,⟨⟨Z773,Z4139,Z773,Z773⟩,Z1587,(R Z2591 u122 122),Z3616⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3914,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1033,(R u101 Z1896 101),Z2806⟩,⟨⟨Z335,Z3997,Z335,Z335⟩,Z1216,(R u108 (R u106 Z2147 106) 108),(R u121 Z3150 121)⟩,⟨⟨Z555,Z4075,Z555,Z555⟩,Z1441,Z2386,Z3359⟩,⟨⟨Z820,Z4155,Z820,Z820⟩,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z2639,Z3719⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3932,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1939 101),Z2856⟩,⟨⟨Z404,Z4024,Z404,Z404⟩,(R u121 Z1265 121),(R u108 (R u106 Z2250 106) 108),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z612,Z4096,Z612,Z612⟩,(R u94 Z1532 94),Z2417,Z3449⟩,⟨Z921,(R u101 (R u65 Z1698 65) 101),Z2665,Z3787⟩⟩,⟨⟨⟨Z152,Z3952,Z152,Z152⟩,Z1129,(R u101 Z1998 101),Z2900⟩,⟨⟨(R Z484 u42 42),Z4041,(R Z484 u42 42),(R Z484 u42 42)⟩,(R (R Z1362 u25 25) u28 28),(R u37 Z2278 37),Z3297⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4113 u36 36),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,Z1554,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3521⟩,⟨Z956,(R Z1788 u36 36),Z2689,Z3860⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3898,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z995,(R u108 Z1864 108),Z2778⟩,⟨⟨(R Z270 u5 5),Z3976,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1191,Z2054,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z520,Z4062,Z520,Z520⟩,Z1426,(R u106 Z2367 106),Z3322⟩,⟨⟨Z805,Z4143,Z805,Z805⟩,Z1592,Z2600,Z3620⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3918,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1039,Z1905,Z2830⟩,⟨⟨Z346,Z4005,Z346,Z346⟩,Z1220,Z2170,Z3186⟩,⟨⟨Z560,(R Z4079 u36 36),Z560,Z560⟩,Z1447,Z2390,Z3388⟩,⟨⟨Z826,Z4159,Z826,Z826⟩,Z1642,(R Z2645 u123 123),Z3742⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3936,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1080 21),Z1958,Z2869⟩,⟨⟨(R (R Z429 u25 25) u41 41),Z4028,(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,(R u121 Z1277 121),(R u108 Z2254 108),Z3251⟩,⟨⟨(R Z642 u5 5),Z4100,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u94 Z1538 94),Z2424,Z3460⟩,⟨Z925,Z1750,Z2677,Z3816⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3957,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u21 Z1141 21),Z2011,Z2907⟩,⟨⟨(R u106 Z492 106),Z4045,(R u106 Z492 106),(R u106 Z492 106)⟩,(R (R Z1366 u28 28) u59 59),(R u101 Z2311 101),Z3303⟩,⟨⟨Z698,Z4127,Z698,Z698⟩,Z1559,(R u108 Z2478 108),Z3563⟩,⟨Z967,Z1801,Z2693,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3903,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1011 u28 28),(R u37 Z1879 37),Z2793⟩,⟨⟨Z288,Z3980,Z288,Z288⟩,Z1199,Z2060,(R u108 Z3097 108)⟩,⟨⟨Z531,Z4066,Z531,Z531⟩,Z1430,(R u106 Z2372 106),Z3328⟩,⟨⟨Z809,Z4147,Z809,Z809⟩,Z1598,(R (R Z2615 u49 49) u59 59),Z3661⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3923,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1049 21),(R u37 Z1914 37),Z2840⟩,⟨⟨Z372,Z4013,Z372,Z372⟩,Z1224,(R (R (R Z2194 u41 41) u44 44) u59 59),(R u94 Z3199 94)⟩,⟨⟨Z565,Z4085,Z565,Z565⟩,(R u94 (R u85 Z1481 85) 94),Z2395,Z3417⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4163,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u94 Z1646 94),Z2649,Z3758⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3940,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1105 85),(R u37 Z1970 37),(R Z2881 u64 64)⟩,⟨⟨(R u65 Z447 65),Z4032,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u94 Z1319 94),(R u108 (R u106 Z2261 106) 108),(R Z3262 u123 123)⟩,⟨⟨Z648,(R Z4105 u36 36),Z648,Z648⟩,(R u94 Z1542 94),Z2428,Z3501⟩,⟨(R Z932 u81 81),(R u106 Z1755 106),Z2681,Z3826⟩⟩,⟨⟨⟨Z177,Z3961,Z177,Z177⟩,(R u85 Z1156 85),Z2031,Z2911⟩,⟨⟨(R u106 Z501 106),Z4049,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1375,(R u101 Z2322 101),Z3307⟩,⟨⟨(R u94 Z713 94),Z4131,(R u94 Z713 94),(R u94 Z713 94)⟩,Z1563,(R Z2537 u81 81),Z3572⟩,⟨Z971,Z1813,(R u37 (R u21 Z2710 21) 37),Z3874⟩⟩⟩,⟨⟨⟨⟨Z35,Z3909,Z35,Z35⟩,Z1017,(R u101 Z1891 101),Z2798⟩,⟨⟨Z300,Z3987,Z300,Z300⟩,Z1205,(R u121 Z2102 121),(R u121 Z3137 121)⟩,⟨⟨Z546,Z4071,Z546,Z546⟩,Z1434,Z2379,Z3339⟩,⟨⟨Z814,Z4151,Z814,Z814⟩,Z1606,(R (R Z2620 u49 49) u59 59),Z3668⟩⟩,⟨⟨⟨Z88,Z3927,Z88,Z88⟩,(R u85 Z1064 85),(R u101 Z1934 101),Z2850⟩,⟨⟨Z400,Z4019,Z400,Z400⟩,Z1228,(R u108 Z2205 108),Z3211⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4089,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,(R u85 Z1493 85),Z2411,Z3436⟩,⟨⟨Z897,Z4167,Z897,Z897⟩,Z1657,Z2656,Z3762⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3945,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1109 85),(R u101 Z1987 101),Z2887⟩,⟨⟨Z462,Z4036,Z462,Z462⟩,Z1328,(R u108 (R u106 Z2265 106) 108),Z3293⟩,⟨⟨(R Z669 u69 69),(R Z4109 u36 36),(R Z669 u69 69),(R Z669 u69 69)⟩,(R u94 Z1546 94),Z2433,Z3510⟩,⟨Z945,Z1765,Z2685,Z3832⟩⟩,⟨⟨⟨Z181,Z3966,Z181,Z181⟩,(R u85 Z1167 85),Z2044,(R u121 Z2942 121)⟩,⟨⟨Z506,(R Z4053 u36 36),Z506,Z506⟩,(R Z1391 u123 123),Z2333,Z3313⟩,⟨⟨(R Z749 u16 16),Z4135,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1583,Z2574,Z3579⟩,⟨Z981,(R u108 Z1846 108),(R u101 (R u85 Z2745 85) 101),Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3886,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z986 u81 81),(R u108 Z1859 108),Z2767⟩,⟨⟨Z188,Z3973,Z188,Z188⟩,Z1180,Z2050,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z517,Z4059,Z517,Z517⟩,Z1423,Z2358,Z3318⟩,⟨⟨Z774,Z4140,Z774,Z774⟩,Z1588,(R Z2592 u122 122),Z3617⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3915,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1036,(R u101 Z1898 101),Z2811⟩,⟨⟨Z336,Z3999,Z336,Z336⟩,Z1217,(R u108 (R u106 Z2154 106) 108),Z3155⟩,⟨⟨Z556,Z4076,Z556,Z556⟩,Z1443,Z2387,Z3372⟩,⟨⟨Z822,Z4156,Z822,Z822⟩,(R u94 Z1633 94),(R Z2641 u123 123),Z3721⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3933,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1076,(R u101 Z1940 101),Z2859⟩,⟨⟨Z405,Z4025,Z405,Z405⟩,(R u121 Z1268 121),(R u108 (R u106 Z2251 106) 108),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z618,Z4097,Z618,Z618⟩,(R u94 Z1533 94),Z2418,Z3452⟩,⟨Z922,(R u101 (R u65 Z1703 65) 101),Z2674,Z3789⟩⟩,⟨⟨⟨Z155,Z3953,Z155,Z155⟩,(R u21 Z1131 21),(R u101 Z1999 101),Z2901⟩,⟨⟨Z488,Z4042,Z488,Z488⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),(R u37 Z2285 37),Z3299⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4124,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,Z1556,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3524⟩,⟨Z957,Z1797,Z2690,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3900,(R u65 Z19 65),(R u65 Z19 65)⟩,Z996,Z1867,Z2790⟩,⟨⟨Z284,Z3977,Z284,Z284⟩,Z1193,Z2056,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z521,Z4063,Z521,Z521⟩,Z1427,(R u106 Z2368 106),Z3323⟩,⟨⟨Z806,Z4144,Z806,Z806⟩,Z1595,Z2601,Z3645⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3919,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1040,(R u37 Z1907 37),Z2837⟩,⟨⟨(R Z347 u69 69),Z4006,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1221,Z2188,Z3192⟩,⟨⟨Z561,(R Z4080 u36 36),Z561,Z561⟩,(R u21 Z1461 21),Z2391,Z3395⟩,⟨⟨Z828,Z4160,Z828,Z828⟩,(R u94 Z1643 94),(R Z2646 u123 123),Z3746⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3937,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1086 21),(R u37 Z1959 37),Z2875⟩,⟨⟨(R u65 Z434 65),Z4029,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1282 u81 81),(R u108 Z2255 108),(R Z3258 u123 123)⟩,⟨⟨(R Z644 u5 5),Z4101,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u94 Z1539 94),Z2425,Z3465⟩,⟨Z927,(R u106 Z1752 106),Z2678,Z3821⟩⟩,⟨⟨⟨Z173,Z3958,Z173,Z173⟩,(R u21 Z1142 21),Z2019,Z2908⟩,⟨⟨(R u106 Z495 106),Z4046,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1369,(R u101 Z2313 101),Z3304⟩,⟨⟨(R u94 Z703 94),Z4128,(R u94 Z703 94),(R u94 Z703 94)⟩,Z1560,(R u108 Z2480 108),Z3564⟩,⟨Z968,Z1808,Z2695,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3905,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1013 u28 28),(R u37 (R Z1888 u5 5) 37),Z2794⟩,⟨⟨(R Z296 u69 69),Z3981,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1200,(R u121 (R u106 Z2093 106) 121),(R u108 Z3098 108)⟩,⟨⟨Z532,(R Z4067 u36 36),Z532,Z532⟩,Z1431,(R u106 Z2373 106),Z3333⟩,⟨⟨Z811,Z4148,Z811,Z811⟩,Z1599,(R (R Z2616 u49 49) u59 59),Z3663⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3924,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1915 37),Z2841⟩,⟨⟨(R Z377 u16 16),Z4015,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1225,(R (R Z2195 u44 44) u59 59),(R u94 Z3200 94)⟩,⟨⟨Z567,Z4086,Z567,Z567⟩,(R u94 (R u85 Z1482 85) 94),Z2399,Z3432⟩,⟨⟨Z883,Z4164,Z883,Z883⟩,(R u94 Z1648 94),Z2651,Z3759⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3941,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1106 85),(R u37 Z1972 37),(R Z2883 u64 64)⟩,⟨⟨Z455,Z4033,Z455,Z455⟩,Z1322,(R u108 (R u106 Z2262 106) 108),(R Z3263 u123 123)⟩,⟨⟨Z657,(R Z4106 u36 36),Z657,Z657⟩,(R u94 Z1543 94),Z2429,Z3505⟩,⟨(R Z934 u81 81),Z1757,Z2682,Z3828⟩⟩,⟨⟨⟨Z178,Z3963,Z178,Z178⟩,(R u85 Z1157 85),(R Z2033 u36 36),(R u121 Z2939 121)⟩,⟨⟨(R u106 Z503 106),Z4050,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1384,Z2325,Z3308⟩,⟨⟨Z719,Z4132,Z719,Z719⟩,Z1572,Z2541,Z3575⟩,⟨Z972,Z1814,(R u37 (R u21 Z2716 21) 37),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3910,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1020,(R u101 Z1892 101),Z2802⟩,⟨⟨(R Z326 u5 5),Z3989,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1213,(R u121 Z2106 121),(R u121 Z3138 121)⟩,⟨⟨Z550,Z4072,Z550,Z550⟩,Z1435,Z2382,Z3341⟩,⟨⟨Z817,Z4152,Z817,Z817⟩,(R (R (R Z1627 u16 16) u28 28) u30 30),Z2627,Z3670⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3928 u36 36),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1066 85),(R u101 Z1935 101),Z2851⟩,⟨⟨Z401,Z4020,Z401,Z401⟩,Z1229,Z2209,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4090,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,(R u94 Z1527 94),Z2412,Z3437⟩,⟨Z898,Z1659,Z2658,Z3763⟩⟩,⟨⟨⟨Z139,Z3946,Z139,Z139⟩,(R u94 (R u85 Z1110 85) 94),(R u101 Z1995 101),Z2888⟩,⟨⟨Z470,Z4037,Z470,Z470⟩,(R u94 Z1331 94),(R u108 Z2266 108),Z3294⟩,⟨⟨(R Z670 u69 69),(R Z4110 u36 36),(R Z670 u69 69),(R Z670 u69 69)⟩,(R u94 Z1547 94),Z2435,Z3512⟩,⟨Z946,Z1782,Z2686,Z3854⟩⟩,⟨⟨⟨Z183,Z3967,Z183,Z183⟩,(R u85 Z1168 85),Z2045,(R u121 Z2943 121)⟩,⟨⟨Z512,Z4055,Z512,Z512⟩,(R Z1392 u123 123),Z2343,Z3314⟩,⟨⟨Z757,Z4136,Z757,Z757⟩,Z1584,Z2586,Z3613⟩,⟨Z982,(R u108 Z1852 108),(R u101 (R u85 Z2746 85) 101),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3895,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z988 u81 81),(R u108 Z1861 108),Z2768⟩,⟨⟨Z189,Z3974,Z189,Z189⟩,Z1182,Z2051,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z518,Z4060,Z518,Z518⟩,Z1424,(R u106 Z2361 106),Z3319⟩,⟨⟨Z775,Z4141,Z775,Z775⟩,Z1589,(R Z2593 u122 122),Z3618⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3916,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1037,(R u101 Z1901 101),Z2814⟩,⟨⟨Z343,Z4001,Z343,Z343⟩,Z1218,(R u108 (R u106 Z2156 106) 108),Z3158⟩,⟨⟨Z557,Z4077,Z557,Z557⟩,Z1445,Z2388,Z3375⟩,⟨⟨Z823,Z4157,Z823,Z823⟩,(R u94 Z1635 94),(R Z2642 u123 123),Z3722⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3934,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1077 21),(R u101 Z1941 101),Z2865⟩,⟨⟨Z406,Z4026,Z406,Z406⟩,(R u121 Z1271 121),(R u108 (R u106 Z2252 106) 108),Z3246⟩,⟨⟨Z621,Z4098,Z621,Z621⟩,(R u94 Z1536 94),Z2420,Z3456⟩,⟨Z923,(R u101 (R u65 Z1704 65) 101),Z2675,Z3792⟩⟩,⟨⟨⟨Z158,Z3954,Z158,Z158⟩,(R u21 Z1133 21),(R u101 Z2000 101),Z2903⟩,⟨⟨(R u106 Z489 106),Z4043,(R u106 Z489 106),(R u106 Z489 106)⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),(R u101 Z2304 101),Z3301⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4125,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,Z1557,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3525⟩,⟨Z959,Z1798,Z2691,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3901,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1008,(R u37 Z1873 37),Z2791⟩,⟨⟨Z285,Z3978,Z285,Z285⟩,Z1196,Z2057,Z3052⟩,⟨⟨Z522,Z4064,Z522,Z522⟩,Z1428,Z2369,Z3325⟩,⟨⟨Z807,Z4145,Z807,Z807⟩,Z1596,Z2604,Z3649⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3920,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1041,(R u37 Z1908 37),Z2838⟩,⟨⟨(R Z352 u69 69),Z4009,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1222,(R (R (R Z2191 u41 41) u44 44) u59 59),(R u94 Z3193 94)⟩,⟨⟨Z562,Z4083,Z562,Z562⟩,(R u94 (R u85 Z1475 85) 94),Z2392,Z3399⟩,⟨⟨Z829,Z4161,Z829,Z829⟩,(R u94 Z1644 94),Z2647,Z3752⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3938,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1103 85),(R u37 Z1961 37),Z2878⟩,⟨⟨(R u65 Z437 65),Z4030,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1288,(R u108 Z2258 108),(R Z3259 u123 123)⟩,⟨⟨Z645,Z4102,Z645,Z645⟩,(R u94 Z1540 94),Z2426,Z3467⟩,⟨Z929,(R u106 Z1753 106),Z2679,Z3823⟩⟩,⟨⟨⟨Z174,Z3959,Z174,Z174⟩,(R u21 Z1143 21),Z2025,Z2909⟩,⟨⟨Z499,Z4047,Z499,Z499⟩,Z1372,(R u101 Z2316 101),Z3305⟩,⟨⟨(R u94 Z707 94),Z4129,(R u94 Z707 94),(R u94 Z707 94)⟩,Z1561,Z2485,Z3569⟩,⟨Z969,Z1810,Z2696,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3906 u36 36),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1014 u28 28),(R u101 Z1889 101),Z2796⟩,⟨⟨(R Z297 u69 69),Z3983,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1201,(R u121 (R u106 Z2096 106) 121),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z541,Z4069,Z541,Z541⟩,Z1432,(R u106 Z2374 106),Z3335⟩,⟨⟨Z812,Z4149,Z812,Z812⟩,Z1600,(R (R Z2618 u49 49) u59 59),Z3665⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3925,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1060 85),(R u101 Z1932 101),Z2842⟩,⟨⟨(R Z378 u16 16),Z4017,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1226,(R (R Z2196 u41 41) u59 59),(R u94 Z3204 94)⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4087,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,(R u85 Z1488 85),Z2401,Z3433⟩,⟨⟨Z894,Z4165,Z894,Z894⟩,Z1650,Z2652,Z3760⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3943,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u94 (R u85 Z1107 85) 94),(R u101 Z1985 101),(R Z2884 u64 64)⟩,⟨⟨Z459,Z4034,Z459,Z459⟩,(R u94 Z1325 94),(R u108 (R u106 Z2263 106) 108),Z3291⟩,⟨⟨Z660,(R Z4107 u36 36),Z660,Z660⟩,(R u94 Z1544 94),Z2430,Z3506⟩,⟨Z936,(R u106 Z1758 106),Z2683,Z3829⟩⟩,⟨⟨⟨Z179,Z3964,Z179,Z179⟩,(R u85 Z1159 85),(R Z2034 u36 36),(R u121 Z2940 121)⟩,⟨⟨(R u106 Z504 106),Z4051,(R u106 Z504 106),(R u106 Z504 106)⟩,(R Z1389 u123 123),Z2329,Z3309⟩,⟨⟨Z724,Z4133,Z724,Z724⟩,Z1580,Z2571,Z3577⟩,⟨Z979,Z1817,(R u101 (R u85 Z2736 85) 101),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3912,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1021,(R u101 Z1894 101),Z2803⟩,⟨⟨Z331,Z3990,Z331,Z331⟩,Z1214,(R u108 (R u106 Z2144 106) 108),(R u121 Z3143 121)⟩,⟨⟨Z551,Z4073,Z551,Z551⟩,Z1437,Z2383,Z3351⟩,⟨⟨Z818,Z4153,Z818,Z818⟩,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z2630,Z3689⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3930,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1068 85),(R u101 Z1937 101),Z2852⟩,⟨⟨Z402,Z4021,Z402,Z402⟩,Z1230,Z2214,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u108 Z598 108),Z4092,(R u108 Z598 108),(R u108 Z598 108)⟩,(R u94 Z1529 94),Z2414,Z3439⟩,⟨Z906,(R u37 (R u1 Z1672 1) 37),Z2660,Z3764⟩⟩,⟨⟨⟨Z141,Z3948,Z141,Z141⟩,(R u94 (R u85 Z1111 85) 94),(R u101 Z1996 101),Z2893⟩,⟨⟨Z471,(R Z4038 u36 36),Z471,Z471⟩,(R Z1338 u122 122),(R u108 Z2274 108),Z3295⟩,⟨⟨Z671,(R Z4111 u36 36),Z671,Z671⟩,(R u94 Z1550 94),Z2437,Z3515⟩,⟨Z953,Z1785,Z2687,Z3858⟩⟩,⟨⟨⟨Z184,(R Z3969 u36 36),Z184,Z184⟩,(R u85 Z1169 85),Z2046,(R u121 Z2944 121)⟩,⟨⟨Z513,Z4056,Z513,Z513⟩,(R Z1393 u123 123),Z2344,Z3315⟩,⟨⟨Z763,Z4137,Z763,Z763⟩,Z1585,(R Z2588 u122 122),Z3614⟩,⟨(R Z983 u81 81),(R u108 Z1853 108),Z2753,Z3882⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
