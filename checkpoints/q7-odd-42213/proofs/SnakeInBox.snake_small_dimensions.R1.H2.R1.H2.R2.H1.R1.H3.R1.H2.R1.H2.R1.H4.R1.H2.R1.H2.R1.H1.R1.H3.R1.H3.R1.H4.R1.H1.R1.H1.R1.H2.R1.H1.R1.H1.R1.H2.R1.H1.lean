import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2739506 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 57349) (lf 57349)) (node (lf 56628540153895) (lf 15302418532) (lf 56628540153895) (lf 56628540153895)) (lf 140200686117023) (lf 1071983720075411622)) (node (node (lf 15944059559941) (lf 3342701) (lf 15944059559941) (lf 15944059559941)) (node (lf 8707709976289488437388) (lf 138555109113976) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 40136939708425) (lf 130307497500845)) (node (node (lf 84023517546408279781031942) (lf 10469531676) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12148170899) (lf 1080987069898670284) (lf 1728691)) (node (node (lf 8191210140627843072142) (lf 100066832859176) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 35738222026805) (lf 105784551419033653416149022) (lf 140204511707326))) (node (node (node (lf 2483101701) (lf 3522881) (lf 2483101701) (lf 2483101701)) (node (lf 127005875298439) (lf 15435874376) (lf 127005875298439) (lf 127005875298439)) (lf 1441187619047702576) (lf 66527500738601)) (node (node (lf 113810124972175) (lf 3252619) (lf 113810124972175) (lf 113810124972175)) (lf 11745419407) (lf 5436448837) (lf 140203907735783)) (node (node (lf 172041) (lf 98966650126366) (lf 172041) (lf 172041)) (lf 846777897163571348) (lf 1605780) (lf 7986798647)) (node (node (lf 6510092321) (lf 105565196386356) (lf 6510092321) (lf 6510092321)) (lf 95507501207548606221221916) (lf 140202699579551) (lf 3514795))) (node (node (node (lf 1105927) (lf 3195211) (lf 1105927) (lf 1105927)) (node (lf 8560118009301034123428) (lf 125359358771296) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 869298094524989600) (lf 1080992019110461608)) (node (node (lf 10403094675) (lf 3359103) (lf 10403094675) (lf 10403094675)) (lf 62126769446953) (lf 6376005711) (lf 13577312605488510992464)) (node (node (lf 33537319477275) (lf 11274616867) (lf 33537319477275) (lf 33537319477275)) (lf 855785096552530070) (lf 991329) (lf 17114833147)) (node (node (lf 417827) (lf 13087719478) (lf 417827) (lf 417827)) (lf 139100905971869) (lf 6913040483) (lf 3391773))) (node (node (node (lf 13356032135) (lf 3408225) (lf 13356032135) (lf 13356032135)) (node (lf 1417261) (lf 15772467302) (lf 1417261) (lf 1417261)) (lf 125907840311429) (lf 62129722662957)) (node (node (lf 10537312403) (lf 117657408552976) (lf 10537312403) (lf 10537312403)) (lf 132504104607913) (lf 8781650092566125265038) (lf 958563)) (node (node (lf 17044242358287) (lf 15301640227) (lf 17044242358287) (lf 17044242358287)) (lf 1116994424628740264) (lf 68725987057693) (lf 139105000063164)) (node (node (lf 99517413531813) (lf 123158187999296) (lf 99517413531813) (lf 99517413531813)) (lf 69823350956063) (lf 1062975421309026468) (lf 3162411)))) (node (node (node (node (lf 1106053) (lf 3506487) (lf 1106053) (lf 1106053)) (node (lf 88858040197222780681601030) (lf 1597547) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 105015642808479) (lf 57731273498697)) (node (node (lf 95118293082253) (lf 3342703) (lf 95118293082253) (lf 95118293082253)) (lf 3288719375) (lf 99135754491495030974873608) (lf 9298226494919463764140)) (node (node (lf 100615985488007) (lf 123155772080156) (lf 100615985488007) (lf 100615985488007)) (lf 1482805) (lf 6107586579) (lf 8121131061)) (node (node (lf 35736342749213) (lf 11274879016) (lf 35736342749213) (lf 35736342749213)) (lf 68723570860085) (lf 123710025195679) (lf 3162371))) (node (node (node (lf 4630683653) (lf 3293509) (lf 4630683653) (lf 4630683653)) (node (lf 1384489) (lf 16643981384) (lf 1384489) (lf 1384489)) (lf 1441187618913386528) (lf 62129453998121)) (node (node (lf 44533509398541) (lf 3449251) (lf 44533509398541) (lf 44533509398541)) (lf 16040452239) (lf 7315497029) (lf 140203907735727)) (node (node (lf 32437673631771) (lf 13087522846) (lf 32437673631771) (lf 32437673631771)) (lf 1499191) (lf 103367511432038389123694614) (lf 2040040)) (node (node (lf 106113677910161) (lf 117659824472116) (lf 106113677910161) (lf 106113677910161)) (lf 139101174472891) (lf 1843297) (lf 3326223))) (node (node (node (lf 4764917767) (lf 3227987) (lf 4764917767) (lf 4764917767)) (node (lf 385069) (lf 131956428636256) (lf 385069) (lf 385069)) (lf 680003) (lf 1925227)) (node (node (lf 12013723795) (lf 3473791) (lf 12013723795) (lf 12013723795)) (lf 91882494649641645491191824) (lf 7449862223) (lf 13577312604388730732592)) (node (node (lf 85837127663781805736230924) (lf 12214255651) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 106115288719541) (lf 6241869851) (lf 17114816699)) (node (node (lf 1466531) (lf 125356540198966) (lf 1466531) (lf 1466531)) (lf 9298023808194401632412) (lf 1876069) (lf 3490079))) (node (node (node (lf 4899020807) (lf 3391845) (lf 4899020807) (lf 4899020807)) (node (lf 4094009381) (lf 139653412798566) (lf 4094009381) (lf 4094009381)) (lf 56630151028807) (lf 68726792429613)) (node (node (lf 12147990677) (lf 9664552976) (lf 12147990677) (lf 12147990677)) (lf 8855234388183685070992) (lf 62128917192781) (lf 974899)) (node (node (lf 86441664369572614550798358) (lf 1925155) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4094124083) (lf 12839492374438441746460) (lf 2089087)) (node (node (lf 125905424130181) (lf 15772155968) (lf 125905424130181) (lf 125905424130181)) (lf 34638307647519) (lf 61029808136231) (lf 3309867)))) (node (node (node (node (lf 1204359) (lf 3178813) (lf 1204359) (lf 1204359)) (node (lf 96218610196615) (lf 16644595832) (lf 96218610196615) (lf 96218610196615)) (lf 7084410014100092207262) (lf 62129454243881)) (node (node (lf 1171471) (lf 3457393) (lf 1171471) (lf 1171471)) (lf 7449468967) (lf 1794253) (lf 62129856897071)) (node (node (lf 819742003734659206) (lf 15771861020) (lf 819742003734659206) (lf 819742003734659206)) (lf 11363716799950764785684) (lf 1728659) (lf 8523817079)) (node (node (lf 35736342749201) (lf 126455112319016) (lf 35736342749201) (lf 35736342749201)) (lf 68723839311925) (lf 140202833862863) (lf 3252619))) (node (node (node (lf 10000343173) (lf 3293511) (lf 10000343173) (lf 10000343173)) (node (lf 10920940892388331929608) (lf 125358687682646) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 106115691389089) (lf 128108608659625)) (node (node (lf 7674566190327676371080) (lf 3219847) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62125695688745) (lf 14027432133) (lf 131407143362735)) (node (node (lf 102815008792731) (lf 125354929586206) (lf 102815008792731) (lf 102815008792731)) (lf 11437512784544503578662) (lf 122060220711062) (lf 16712007864)) (node (node (lf 123705863938193) (lf 12080472116) (lf 123705863938193) (lf 123705863938193)) (lf 106115557138605) (lf 123710025113761) (lf 3293463))) (node (node (node (lf 10134560903) (lf 3539287) (lf 10134560903) (lf 10134560903)) (node (lf 1532077) (lf 126459138850916) (lf 1532077) (lf 1532077)) (lf 1728707) (lf 1007723)) (node (node (lf 7748434236364146507923) (lf 10939924496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132504104607919) (lf 16040730831) (lf 132506789224625)) (node (node (lf 103914386137229) (lf 1335363) (lf 103914386137229) (lf 103914386137229)) (lf 136902151184567) (lf 16846151899) (lf 68726792364093)) (node (node (lf 55528357437477) (lf 131953610063926) (lf 55528357437477) (lf 55528357437477)) (lf 35738356244535) (lf 107598678058756990325784612) (lf 3309861))) (node (node (node (lf 2751602697) (lf 3539301) (lf 2751602697) (lf 2751602697)) (node (lf 90673421238059478307602444) (lf 16644923512) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 98530627489893313900199942) (lf 139104396091621)) (node (node (lf 2080563219) (lf 138548129792016) (lf 2080563219) (lf 2080563219)) (lf 3691421747) (lf 62128917192721) (lf 811091)) (node (node (lf 105014166282391) (lf 16107462768) (lf 105014166282391) (lf 105014166282391)) (lf 12685107355) (lf 69825498701903) (lf 14093884496544902398014)) (node (node (lf 125906229436549) (lf 139650862661696) (lf 125906229436549) (lf 125906229436549)) (lf 106115691405495) (lf 108203214782563847118569510) (lf 3178801)))) (node (node (node (node (lf 1597587) (lf 3408193) (lf 1597587) (lf 1597587)) (node (lf 127004935774343) (lf 17047249022) (lf 127004935774343) (lf 127004935774343)) (lf 1581121) (lf 66528037642341)) (node (node (lf 87420906365063) (lf 3391859) (lf 87420906365063) (lf 87420906365063)) (lf 11879702695) (lf 1794243) (lf 69826438291503)) (node (node (lf 188437) (lf 139648446742556) (lf 188437) (lf 188437)) (lf 103916265447589) (lf 1720516) (lf 8523800679)) (node (node (lf 6509830173) (lf 136350717116456) (lf 6509830173) (lf 6509830173)) (lf 33538661785629) (lf 122610245099679) (lf 3350935))) (node (node (node (lf 13221601413) (lf 3424585) (lf 13221601413) (lf 13221601413)) (node (lf 101716168335497) (lf 131955757547606) (lf 101716168335497) (lf 101716168335497)) (lf 869299194305118384) (lf 136905372803301)) (node (node (lf 7674638256168252833928) (lf 3441021) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 26941055115281) (lf 13758931085) (lf 9372022478413690945710)) (node (node (lf 981886983952629915) (lf 131951999451166) (lf 981886983952629915) (lf 981886983952629915)) (lf 105015777091735) (lf 8120885321) (lf 8389615675)) (node (node (lf 1008911880453079196) (lf 138550545711156) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 139101174472877) (lf 123709957996704) (lf 3473689))) (node (node (node (lf 11208351879) (lf 3293533) (lf 11208351879) (lf 11208351879)) (node (lf 1925295) (lf 136354743648356) (lf 1925295) (lf 1925295)) (lf 55530236715013) (lf 2056427)) (node (node (lf 1946329093) (lf 105562780467216) (lf 1946329093) (lf 1946329093)) (lf 106114751766673) (lf 13893165199) (lf 1085498367650955440)) (node (node (lf 846763051944411276) (lf 14362001443) (lf 846763051944411276) (lf 846763051944411276)) (lf 136901614280873) (lf 1126021967331868826) (lf 14020088513050138345532)) (node (node (lf 55528894341157) (lf 12885450816) (lf 55528894341157) (lf 55528894341157)) (lf 35738356211743) (lf 128108474179749) (lf 3408169))) (node (node (node (lf 92918464454791) (lf 3457383) (lf 92918464454791) (lf 92918464454791)) (node (lf 12684992677) (lf 17047576702) (lf 12684992677) (lf 12684992677)) (lf 963883583311200390) (lf 139104396091565)) (node (node (lf 5838725143) (lf 92369446043676) (lf 5838725143) (lf 5838725143)) (lf 3691405331) (lf 132506252353741) (lf 2056403)) (node (node (lf 7010483411371519295630) (lf 16912769148) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 12550824091) (lf 69825364451359) (lf 140204578824415)) (node (node (lf 1368103) (lf 14362894422) (lf 1368103) (lf 1368103)) (lf 106115691372703) (lf 131407143297191) (lf 3424565))))) (node (node (node (node (node (lf 155653) (lf 3408183) (lf 155653) (lf 155653)) (node (lf 56627600613383) (lf 15435874371) (lf 56627600613383) (lf 56627600613383)) (lf 105015911309471) (lf 1908841)) (node (node (lf 24740957921293) (lf 3211631) (lf 24740957921293) (lf 24740957921293)) (node (lf 1433647) (lf 139654620758136) (lf 1433647) (lf 1433647)) (lf 4899528713) (lf 139104127393965)) (node (node (lf 100615985488019) (lf 13087506460) (lf 100615985488019) (lf 100615985488019)) (lf 12550856883) (lf 1080978823360118928) (lf 137454121795762)) (node (node (lf 1318945) (lf 105564391079976) (lf 1318945) (lf 1318945)) (lf 35738222026781) (lf 105785658228184424664121374) (lf 140204511576254))) (node (node (node (lf 4630585349) (lf 3547567) (lf 4630585349) (lf 4630585349)) (node (lf 6715398561535624495238) (lf 876616) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1441187619047702560) (lf 57731139051561)) (node (node (lf 113811198828687) (lf 3375481) (lf 113811198828687) (lf 113811198828687)) (lf 16040452263) (lf 6241787981) (lf 132507192058063)) (node (node (lf 270345) (lf 100066161770526) (lf 270345) (lf 270345)) (lf 828761849185206420) (lf 1761367) (lf 7986667575)) (node (node (lf 88521357631633) (lf 12080144436) (lf 88521357631633) (lf 88521357631633)) (lf 95509714830349899919622172) (lf 140202699514015) (lf 3547567))) (node (node (node (lf 2617319431) (lf 3244363) (lf 2617319431) (lf 2617319431)) (node (lf 8560081976655523119240) (lf 126458870415456) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1597507) (lf 1117020816129425576)) (node (node (lf 12013707411) (lf 3383707) (lf 12013707411) (lf 12013707411)) (lf 62125695639569) (lf 7449747535) (lf 13577312605488510992432)) (node (node (lf 51131384569883) (lf 11275624488) (lf 51131384569883) (lf 51131384569883)) (lf 828762948696850582) (lf 991305) (lf 16980599003)) (node (node (lf 811043) (lf 12214403126) (lf 811043) (lf 811043)) (lf 139100905906333) (lf 106993846205060452603936802) (lf 3490077))) (node (node (node (lf 1122313) (lf 3514795) (lf 1122313) (lf 1122313)) (node (lf 3288703013) (lf 131956831289446) (lf 3288703013) (lf 3288703013)) (lf 15369543813) (lf 68727060930637)) (node (node (lf 12147925139) (lf 123154966773776) (lf 12147925139) (lf 12147925139)) (lf 132503030800529) (lf 1712209) (lf 958515)) (node (node (lf 34636696870935) (lf 15302156388) (lf 34636696870935) (lf 34636696870935)) (lf 1116998273120780456) (lf 68725718491165) (lf 16980590780)) (node (node (lf 125905692598437) (lf 125357211287616) (lf 125905692598437) (lf 125905692598437)) (lf 34638576148511) (lf 1062977070777794724) (lf 3195179)))) (node (node (node (node (lf 1204357) (lf 3522871) (lf 1204357) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 16107044931) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 140200551833775) (lf 57731273498665)) (node (node (lf 112710479126669) (lf 3375473) (lf 112710479126669) (lf 112710479126669)) (lf 7449485359) (lf 745549) (lf 1957999)) (node (node (lf 118208171532423) (lf 125354795368476) (lf 118208171532423) (lf 118208171532423)) (lf 29140480991253) (lf 12470404365078690807826) (lf 8389566565)) (node (node (lf 53328528793629) (lf 117659019165736) (lf 53328528793629) (lf 53328528793629)) (lf 68723570860061) (lf 123710025162959) (lf 3187075))) (node (node (node (lf 4630814725) (lf 3342661) (lf 4630814725) (lf 4630814725)) (node (lf 26940786663461) (lf 16912449608) (lf 26940786663461) (lf 26940786663461)) (lf 106115691421881) (lf 66527500509225)) (node (node (lf 82209907429036952849072136) (lf 3473785) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1450033) (lf 5167947789) (lf 132507191861423)) (node (node (lf 50029859676187) (lf 10603790366) (lf 50029859676187) (lf 50029859676187)) (lf 34638307680295) (lf 122060220809414) (lf 16712007864)) (node (node (lf 123705863954577) (lf 123157382692916) (lf 123705863954577) (lf 123705863954577)) (lf 103916399665309) (lf 53332690051153) (lf 3457297))) (node (node (node (lf 4765048839) (lf 3359063) (lf 4765048839) (lf 4765048839)) (node (lf 10994736881380318609442) (lf 136354475212896) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 811075) (lf 893035)) (node (node (lf 14161207443) (lf 3539327) (lf 14161207443) (lf 14161207443)) (lf 106114751783081) (lf 7449731087) (lf 132507192107241)) (node (node (lf 88521223397525) (lf 12215148598) (lf 88521223397525) (lf 88521223397525)) (lf 101717107974313) (lf 6376087579) (lf 16846119099)) (node (node (lf 1859747) (lf 126456051843126) (lf 1859747) (lf 1859747)) (lf 9298010295745849426076) (lf 59930430971941) (lf 3522847))) (node (node (node (lf 1140924421) (lf 3424613) (lf 1140924421) (lf 1140924421)) (node (lf 7315234853) (lf 16107044971) (lf 7315234853) (lf 7315234853)) (lf 56630687899719) (lf 110016382146554406048989228)) (node (node (lf 12147925125) (lf 15771762704) (lf 12147925125) (lf 12147925125)) (lf 8855301943827497287824) (lf 62128917192777) (lf 1007715)) (node (node (lf 86441664369572614550765582) (lf 1335403) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 8254906427) (lf 1826911) (lf 69826438225983)) (node (node (lf 99517413499013) (lf 131954281152576) (lf 99517413499013) (lf 99517413499013)) (lf 69823216672815) (lf 108203214782563847118798918) (lf 3326251)))) (node (node (node (node (lf 1335431) (lf 3277117) (lf 1335431) (lf 1335431)) (node (lf 127005338443943) (lf 16912449603) (lf 127005338443943) (lf 127005338443943)) (lf 9371810785588751548590) (lf 66527500755017)) (node (node (lf 17043571204103) (lf 3482023) (lf 17043571204103) (lf 17043571204103)) (lf 4228243471) (lf 1925325) (lf 69826572574799)) (node (node (lf 963857191810515078) (lf 131951865233436) (lf 963857191810515078) (lf 963857191810515078)) (lf 11363716796102272647188) (lf 14698602707) (lf 8121147495)) (node (node (lf 53330676293663) (lf 11275165736) (lf 53330676293663) (lf 53330676293663)) (lf 35738221912093) (lf 123710025097375) (lf 3293443))) (node (node (node (lf 11074084997) (lf 3342663) (lf 11074084997) (lf 11074084997)) (node (lf 10920940892388331913224) (lf 126458199326806) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 106115557171377) (lf 136905372803303)) (node (node (lf 7674638247921714299016) (lf 3375485) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737416622097) (lf 15906513101) (lf 140203773255855)) (node (node (lf 120407194837147) (lf 126454441230366) (lf 120407194837147) (lf 120407194837147)) (lf 11437512784544503578646) (lf 999917328870719638) (lf 2056315)) (node (node (lf 123708011454621) (lf 15772057652) (lf 123708011454621) (lf 123708011454621)) (lf 106115557138589) (lf 15101313232) (lf 3375385))) (node (node (node (lf 11208302727) (lf 3391835) (lf 11208302727) (lf 11208302727)) (node (lf 1925293) (lf 15301697636) (lf 1925293) (lf 1925293)) (lf 1859779) (lf 1941739)) (node (node (lf 1220629) (lf 92368640737296) (lf 1220629) (lf 1220629)) (lf 132503030849681) (lf 14027448463) (lf 1085498367919587536)) (node (node (lf 6936696433977169445004) (lf 1597603) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 136901614297257) (lf 14967070875) (lf 14020088513050675347548)) (node (node (lf 29139809902597) (lf 136351656640566) (lf 29139809902597) (lf 29139809902597)) (lf 35738356244511) (lf 107598678076773038304034852) (lf 3211559))) (node (node (node (lf 4899086345) (lf 3359079) (lf 4899086345) (lf 4899086345)) (node (lf 11879686309) (lf 16912449643) (lf 11879686309) (lf 11879686309)) (lf 127008023109831) (lf 132507057823949)) (node (node (lf 3691175955) (lf 139647641436176) (lf 3691175955) (lf 3691175955)) (lf 3959857203) (lf 132506252353743) (lf 811059)) (node (node (lf 122606352326799) (lf 16643981347) (lf 122606352326799) (lf 122606352326799)) (lf 16845873339) (lf 69825498701855) (lf 14093884496544365527102)) (node (node (lf 6641602578041397330052) (lf 589891) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691405471) (lf 131407277777123) (lf 3227955)))) (node (node (node (node (lf 873787397950718084) (lf 3440961) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 100617059360903) (lf 14362001480) (lf 100617059360903) (lf 100617059360903)) (lf 35738356260913) (lf 62129454227529)) (node (node (lf 96216999387271) (lf 3473779) (lf 96216999387271) (lf 96216999387271)) (lf 12819243183) (lf 1925339) (lf 110620845065368920025317422)) (node (node (lf 2214780937) (lf 10603487262) (lf 2214780937) (lf 2214780937)) (lf 103916265447573) (lf 1720468) (lf 8523800663)) (node (node (lf 35736342732817) (lf 138549740404776) (lf 35736342732817) (lf 35736342732817)) (lf 68723570810925) (lf 140202699612319) (lf 3416479))) (node (node (node (lf 11074183301) (lf 3490121) (lf 11074183301) (lf 11074183301)) (node (lf 101716168319113) (lf 136353804124246) (lf 101716168319113) (lf 101716168319113)) (lf 869299194305118368) (lf 132506789388457)) (node (node (lf 1543675923) (lf 3473789) (lf 1543675923) (lf 1543675923)) (lf 62125695672361) (lf 1062963875027648652) (lf 1974385)) (node (node (lf 981886983818403986) (lf 136350046027806) (lf 981886983818403986) (lf 981886983818403986)) (lf 101717107859607) (lf 712777) (lf 8523833435)) (node (node (lf 1335331) (lf 139650057355316) (lf 1335331) (lf 1335331)) (lf 139101174472861) (lf 123709957996704) (lf 3490073))) (node (node (node (lf 13355835527) (lf 3211615) (lf 13355835527) (lf 13355835527)) (node (lf 1532067) (lf 138553766936676) (lf 1532067) (lf 1532067)) (lf 11953832472922519257092) (lf 1941613)) (node (node (lf 3557007381) (lf 9664225296) (lf 3557007381) (lf 3557007381)) (lf 132504104607917) (lf 16040845519) (lf 1085497268139327664)) (node (node (lf 846764701413179532) (lf 14362632278) (lf 846764701413179532) (lf 846764701413179532)) (lf 136902151184553) (lf 68725987057755) (lf 114852565098911132447113276)) (node (node (lf 55528894275589) (lf 13087801408) (lf 55528894275589) (lf 55528894275589)) (lf 69823350956087) (lf 1062977070778040516) (lf 3424553))) (node (node (node (lf 92918464454789) (lf 3539303) (lf 92918464454789) (lf 92918464454789)) (node (lf 11611185293) (lf 136355548954736) (lf 11611185293) (lf 11611185293)) (lf 1035941177349128326) (lf 132507057627309)) (node (node (lf 3691175943) (lf 98966515908636) (lf 3691175943) (lf 3691175943)) (lf 92484965266054652776169490) (lf 123709085556881) (lf 2056371)) (node (node (lf 8191075032088930599054) (lf 17046683683) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 16845856923) (lf 69825364418639) (lf 140204578824383)) (node (node (lf 30239724216359) (lf 15033172035) (lf 30239724216359) (lf 30239724216359)) (lf 140200686117047) (lf 1071984270166999238) (lf 3473717))))) (node (node (node (node (node (lf 548883) (lf 3424567) (lf 548883) (lf 548883)) (node (lf 56628540203047) (lf 15436636262) (lf 56628540203047) (lf 56628540203047)) (lf 140200551866551) (lf 62129454243941)) (node (node (lf 42333143965709) (lf 3285391) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288719399) (lf 139654889193596) (lf 3288719399) (lf 3288719399)) (lf 4899512329) (lf 8855504637150434525356)) (node (node (lf 118208171532435) (lf 10469572636) (lf 118208171532435) (lf 118208171532435)) (lf 12282388627) (lf 1728595) (lf 8389599349)) (node (node (lf 2214846493) (lf 11274838056) (lf 2214846493) (lf 2214846493)) (lf 68723839311931) (lf 123710025195735) (lf 140203706269886))) (node (node (node (lf 4630618117) (lf 3178821) (lf 4630618117) (lf 4630618117)) (node (lf 8486285992611741450374) (lf 1925192) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 11806208975238779502624) (lf 66528037642313)) (node (node (lf 927837190414786694) (lf 3408249) (lf 927837190414786694) (lf 927837190414786694)) (lf 12819226767) (lf 7315529805) (lf 132507192058031)) (node (node (lf 1261025489326342152) (lf 105563719991326) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 846776247694688404) (lf 5839151175) (lf 2039929)) (node (node (lf 106113677910173) (lf 13087703092) (lf 106113677910173) (lf 106113677910173)) (lf 106115557187765) (lf 9371954918371161129118) (lf 3383707))) (node (node (node (lf 4764803079) (lf 3293515) (lf 4764803079) (lf 4764803079)) (node (lf 8560118009301034123400) (lf 15033262176) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 565315) (lf 1117024664621465768)) (node (node (lf 14161191059) (lf 3408255) (lf 14161191059) (lf 14161191059)) (lf 62126769446929) (lf 6375989319) (lf 13577312605488510795824)) (node (node (lf 85835946946058649289785356) (lf 12080021539) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 855785096552431766) (lf 1794139) (lf 16980598971)) (node (node (lf 1351843) (lf 117659958689846) (lf 1351843) (lf 1351843)) (lf 7084401006900703232156) (lf 15504023779) (lf 3522845))) (node (node (node (lf 1140924423) (lf 3342691) (lf 1140924423) (lf 1140924423)) (node (lf 4094042157) (lf 136354877866086) (lf 4094042157) (lf 4094042157)) (lf 1026932878448541828) (lf 68727060930605)) (node (node (lf 99516339626117) (lf 125353990062096) (lf 99516339626117) (lf 99516339626117)) (lf 7084346957107568115856) (lf 62127843434569) (lf 1007735)) (node (node (lf 52228882915351) (lf 15435874339) (lf 52228882915351) (lf 52228882915351)) (lf 1116998273120764072) (lf 12839366271999406604316) (lf 139105000063164)) (node (node (lf 99517145063557) (lf 126456722931776) (lf 99517145063557) (lf 99517145063557)) (lf 69823216705591) (lf 1892455) (lf 3244331)))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 16107724912) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 140200551833759) (lf 66528037642343)) (node (node (lf 112711552966797) (lf 3408241) (lf 112711552966797) (lf 112711552966797)) (lf 4228243495) (lf 12175328519692063703106) (lf 69826572574823)) (node (node (lf 118209782210711) (lf 126454307012636) (lf 118209782210711) (lf 118209782210711)) (lf 11363464594523139899412) (lf 1761491) (lf 8389566517)) (node (node (lf 2214846481) (lf 123156577386536) (lf 2214846481) (lf 2214846481)) (lf 35738221977645) (lf 140202833862871) (lf 3195139))) (node (node (node (lf 78582687194285503361908741) (lf 3211591) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 10920940892388331929636) (lf 17046683720) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 106115691421857) (lf 132506789404901)) (node (node (lf 114910844559501) (lf 3539321) (lf 114910844559501) (lf 114910844559501)) (lf 35737416622121) (lf 7315628109) (lf 140203773452495)) (node (node (lf 10404369013426501148690) (lf 117658348077086) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 34638307581975) (lf 122060220809366) (lf 2039992)) (node (node (lf 123708011454623) (lf 125356405981236) (lf 123708011454623) (lf 123708011454623)) (lf 139100906021045) (lf 6510338129) (lf 3522833))) (node (node (node (lf 79187223900077411688054791) (lf 3424599) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1433773) (lf 138553498501216) (lf 1433773) (lf 1433773)) (lf 1614019) (lf 909419)) (node (node (lf 12013756563) (lf 85771570872336) (lf 12013756563) (lf 12013756563)) (lf 132503030849705) (lf 14027448519) (lf 132507057856721)) (node (node (lf 88521223348365) (lf 12885426211) (lf 88521223348365) (lf 88521223348365)) (lf 136901614297269) (lf 104576584825608357357961242) (lf 9372081034554964132026)) (node (node (lf 1351717) (lf 12214689846) (lf 1351717) (lf 1351717)) (lf 9298023808193998979228) (lf 107598678076773038304280644) (lf 3178789))) (node (node (node (lf 2751537157) (lf 3457381) (lf 2751537157) (lf 2751537157)) (node (lf 7315365933) (lf 16108052592) (lf 7315365933) (lf 7315365933)) (lf 56629748359175) (lf 110016824881924623630434348)) (node (node (lf 810733704834072708) (lf 131951059927056) (lf 810733704834072708) (lf 810733704834072708)) (lf 8855301943827363070096) (lf 53331750363153) (lf 1007699)) (node (node (lf 105014166282395) (lf 1925283) (lf 105014166282395) (lf 105014166282395)) (lf 94905178124558541550665754) (lf 69825498701915) (lf 14093884496544902529118)) (node (node (lf 125906229502117) (lf 136352327729216) (lf 125906229502117) (lf 125906229502117)) (lf 69823216672799) (lf 108203214782563847118798886) (lf 3391789)))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 1597575) (lf 1597575)) (node (lf 100616656707719) (lf 16913031292) (lf 100616656707719) (lf 100616656707719)) (lf 9371810785588751483038) (lf 66527500754985)) (node (node (lf 25840603766799) (lf 3539313) (lf 25840603766799) (lf 25840603766799)) (lf 7449600047) (lf 1794255) (lf 69826572574767)) (node (node (lf 963870385950048390) (lf 136349911810076) (lf 963870385950048390) (lf 963870385950048390)) (lf 11363716799950764670996) (lf 14430134419) (lf 8121147479)) (node (node (lf 2214830097) (lf 15771959336) (lf 2214830097) (lf 2214830097)) (lf 68723839311917) (lf 140202833862815) (lf 3318163))) (node (node (node (lf 13221568645) (lf 3375433) (lf 13221568645) (lf 13221568645)) (node (lf 101716705222823) (lf 14362173526) (lf 101716705222823) (lf 101716705222823)) (lf 106115557171361) (lf 132506789404841)) (node (node (lf 7674638256168252850316) (lf 3391869) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62126769446959) (lf 14027432077) (lf 8855513644349823500462)) (node (node (lf 837756402579759250) (lf 10604077086) (lf 837756402579759250) (lf 837756402579759250)) (lf 11437512780695877238806) (lf 6510272585) (lf 8523849851)) (node (node (lf 123708011454609) (lf 131953475846196) (lf 123708011454609) (lf 123708011454609)) (lf 139101174472885) (lf 123709957996704) (lf 3408153))) (node (node (node (lf 13355786375) (lf 3178845) (lf 13355786375) (lf 13355786375)) (node (lf 1433763) (lf 15772450916) (lf 1433763) (lf 1433763)) (lf 1613893) (lf 1958123)) (node (node (lf 1946329107) (lf 98965710602256) (lf 1946329107) (lf 1946329107)) (lf 106114751766697) (lf 14966972615) (lf 1085498367919587504)) (node (node (lf 720662262378037388) (lf 589859) (lf 720662262378037388) (lf 720662262378037388)) (lf 106115288703145) (lf 14698569883) (lf 14020088513050675347516)) (node (node (lf 55528894308389) (lf 138550679928886) (lf 55528894308389) (lf 55528894308389)) (lf 69823350956091) (lf 130307766132933) (lf 3227943))) (node (node (node (lf 40134926016521) (lf 3408231) (lf 40134926016521) (lf 40134926016521)) (node (lf 12685025453) (lf 16913358972) (lf 12685025453) (lf 12685025453)) (lf 127007486173319) (lf 132507057823917)) (node (node (lf 2080563207) (lf 86871887822876) (lf 2080563207) (lf 2080563207)) (lf 3557187603) (lf 123709085573265) (lf 111830139851395718072385586)) (node (node (lf 122606218076311) (lf 16644333688) (lf 122606218076311) (lf 122606218076311)) (lf 12819325083) (lf 69825364451415) (lf 14093884494345342271550)) (node (node (lf 8412490009117514285188) (lf 1597512) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 140200686117051) (lf 131407277777095) (lf 3375413)))) (node (node (node (node (lf 1089541) (lf 3473729) (lf 1089541) (lf 1089541)) (node (lf 127005875364007) (lf 15033172040) (lf 127005875364007) (lf 127005875364007)) (lf 35738356260897) (lf 62129454227497)) (node (node (lf 113809185431687) (lf 3506547) (lf 113809185431687) (lf 113809185431687)) (lf 16040468655) (lf 1053962173398220994) (lf 110621361578709332567638062)) (node (node (lf 188425) (lf 10940039198) (lf 188425) (lf 188425)) (lf 101716973625493) (lf 14094467220) (lf 8523800631)) (node (node (lf 53330676293661) (lf 139649252048936) (lf 53330676293661) (lf 53330676293661)) (lf 68723570810909) (lf 140202699579599) (lf 3449251))) (node (node (node (lf 13221666949) (lf 3539273) (lf 13221666949) (lf 13221666949)) (node (lf 128105521225897) (lf 138552827412566) (lf 128105521225897) (lf 128105521225897)) (lf 869299194305052832) (lf 136904835899561)) (node (node (lf 82814444134824463330082835) (lf 3506557) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 62126769446957) (lf 1695823) (lf 62129856946281)) (node (node (lf 981886983952621714) (lf 138549069316126) (lf 981886983952621714) (lf 981886983952621714)) (lf 105015642742935) (lf 991319) (lf 8523833403)) (node (node (lf 303139) (lf 105565330604086) (lf 303139) (lf 303139)) (lf 103915996946589) (lf 15101198496) (lf 3522841))) (node (node (node (lf 11208417415) (lf 3244383) (lf 11208417415) (lf 11208417415)) (node (lf 1925307) (lf 139653278580836) (lf 1925307) (lf 1925307)) (lf 15369609413) (lf 68727060930661)) (node (node (lf 3556941829) (lf 13087408144) (lf 3556941829) (lf 3556941829)) (lf 132503030833297) (lf 14966972559) (lf 974965)) (node (node (lf 1302559) (lf 15033172003) (lf 1302559) (lf 1302559)) (lf 864792845495992488) (lf 68725718605853) (lf 14020088509751603462204)) (node (node (lf 88255274378863047984037892) (lf 12885491776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738356146207) (lf 1062977070778040484) (lf 3457321))) (node (node (node (lf 79174032212100) (lf 3178861) (lf 79174032212100) (lf 79174032212100)) (node (lf 15906218149) (lf 138554572243056) (lf 15906218149) (lf 15906218149)) (lf 44535120453701) (lf 139104127590605)) (node (node (lf 5838921751) (lf 100066027552796) (lf 5838921751) (lf 5838921751)) (lf 12282405043) (lf 132505178579089) (lf 1859795)) (node (node (lf 8191210140627843104918) (lf 17046986878) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9224227824150620029082) (lf 69825364418591) (lf 140204578693311)) (node (node (lf 56628003282983) (lf 15033983072) (lf 56628003282983) (lf 56628003282983)) (lf 106115691307167) (lf 1071984270166999206) (lf 3506485))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3473719) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628540137479) (lf 1925187) (lf 56628540137479) (lf 56628540137479)) (lf 140200551866527) (lf 66527500755045)) (node (node (lf 86321394720901) (lf 3309935) (lf 86321394720901) (lf 86321394720901)) (lf 4228259887) (lf 5436416009) (lf 9298240007368015970476)) (node (node (lf 118209782145171) (lf 117658213859356) (lf 118209782145171) (lf 118209782145171)) (lf 6863008549520194945170) (lf 6107619411) (lf 8121131109)) (node (node (lf 18144022470673) (lf 13087604776) (lf 18144022470673) (lf 18144022470673)) (lf 33539064504349) (lf 140202833862875) (lf 1148555359906676926))) (node (node (node (lf 2483200005) (lf 3227973) (lf 2483200005) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 16107044936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1441187619047604256) (lf 66528037642281)) (node (node (lf 927837191354310790) (lf 3424633) (lf 927837191354310790) (lf 927837191354310790)) (lf 16040583343) (lf 6241755205) (lf 140203907735759)) (node (node (lf 17044376608787) (lf 10603749406) (lf 17044376608787) (lf 17044376608787)) (lf 846777897163456660) (lf 6376054855) (lf 1693419988264583272)) (node (node (lf 123705863954589) (lf 12080185396) (lf 123705863954589) (lf 123705863954589)) (lf 106115557187741) (lf 9371950412022486253726) (lf 3490055))) (node (node (node (lf 2617434119) (lf 3342667) (lf 2617434119) (lf 2617434119)) (node (lf 8560118009301034107016) (lf 15772418144) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 581699) (lf 1117024664621449384)) (node (node (lf 10403111059) (lf 3441023) (lf 10403111059) (lf 10403111059)) (lf 91882494582086001678942224) (lf 7449731143) (lf 13577312605488242360368)) (node (node (lf 85837127663781805736280084) (lf 12080930868) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 855784546461073558) (lf 6376104027) (lf 17114816731)) (node (node (lf 1368227) (lf 123157516910646) (lf 1368227) (lf 1368227)) (lf 9298023808194401697948) (lf 8634112179769926238370) (lf 3359007))) (node (node (node (lf 2751537159) (lf 3375461) (lf 2751537159) (lf 2751537159)) (node (lf 7315267629) (lf 138553901154406) (lf 7315267629) (lf 7315267629)) (lf 1630279) (lf 68726792429645)) (node (node (lf 10537312389) (lf 126453501706256) (lf 10537312389) (lf 10537312389)) (lf 8855301943827497320616) (lf 62128917192783) (lf 974931)) (node (node (lf 52231030431771) (lf 15436374118) (lf 52231030431771) (lf 52231030431771)) (lf 4228358203) (lf 12839492374438441861148) (lf 16980476092)) (node (node (lf 125906229469349) (lf 12885778496) (lf 125906229469349) (lf 125906229469349)) (lf 69823216705567) (lf 61029942616103) (lf 3260715)))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 1597573) (lf 1597573)) (node (lf 100617059377319) (lf 16643981379) (lf 100617059377319) (lf 100617059377319)) (lf 140200551768223) (lf 62129454243913)) (node (node (lf 918828892453707908) (lf 3441009) (lf 918828892453707908) (lf 918828892453707908)) (lf 3154436111) (lf 1695949) (lf 62129856897103)) (node (node (lf 118209782145159) (lf 10469859356) (lf 118209782145159) (lf 118209782145159)) (lf 11363716799950764785700) (lf 1794259) (lf 7852564533)) (node (node (lf 4362346527) (lf 125355600674856) (lf 4362346527) (lf 4362346527)) (lf 35738221977629) (lf 123710025162911) (lf 3227907))) (node (node (node (lf 9463472261) (lf 3227975) (lf 9463472261) (lf 9463472261)) (node (lf 10920940888539839889416) (lf 123159664394326) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 106115691389105) (lf 136904835916005)) (node (node (lf 6493974569610265067656) (lf 3187075) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 26941189333009) (lf 7315496973) (lf 140203773452463)) (node (node (lf 87421711769747) (lf 123155906297886) (lf 87421711769747) (lf 87421711769747)) (lf 11437260579116744491030) (lf 118211594469526) (lf 16712007864)) (node (node (lf 106113677893777) (lf 126455917625396) (lf 106113677893777) (lf 106113677893777)) (lf 139100906021021) (lf 12986944728738600452128) (lf 3391763))) (node (node (node (lf 9597689991) (lf 3490135) (lf 9597689991) (lf 9597689991)) (node (lf 1417379) (lf 139653010145376) (lf 1417379) (lf 1417379)) (lf 1630403) (lf 876643)) (node (node (lf 14161240211) (lf 86871082516496) (lf 14161240211) (lf 14161240211)) (lf 106114751783057) (lf 14966989007) (lf 132507057856689)) (node (node (lf 103914654638229) (lf 12886237248) (lf 103914654638229) (lf 103914654638229)) (lf 106115288719529) (lf 14967070931) (lf 2072701)) (node (node (lf 29140078370853) (lf 15772074038) (lf 29140078370853) (lf 29140078370853)) (lf 1564735) (lf 107598678076773038304280612) (lf 3227941))) (node (node (node (lf 4899020805) (lf 3506533) (lf 4899020805) (lf 4899020805)) (node (lf 7315234829) (lf 16643981419) (lf 7315234829) (lf 7315234829)) (lf 56630687883271) (lf 110016824868412175078228012)) (node (node (lf 1237015) (lf 136349106503696) (lf 1237015) (lf 1237015)) (lf 1466419) (lf 62127843385361) (lf 1007667)) (node (node (lf 122606352326811) (lf 16107044899) (lf 122606352326811) (lf 122606352326811)) (lf 12819341499) (lf 69825498701911) (lf 14093884496544902529086)) (node (node (lf 125905692565637) (lf 138551351017536) (lf 125905692565637) (lf 125905692565637)) (lf 69823216607263) (lf 108203214755541699262988326) (lf 3457327)))) (node (node (node (node (lf 1335443) (lf 3375425) (lf 1335443) (lf 1335443)) (node (lf 127005875314855) (lf 17046683715) (lf 127005875314855) (lf 127005875314855)) (lf 9371806279240076607646) (lf 57731273269289)) (node (node (lf 9961593105863934074886) (lf 3359091) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 91277957943850287122137102) (lf 1925327) (lf 69826438291535)) (node (node (lf 2214780949) (lf 138548935098396) (lf 2214780949) (lf 2214780949)) (lf 101716973740181) (lf 14161584277) (lf 8121147447)) (node (node (lf 4362346525) (lf 131952670539816) (lf 4362346525) (lf 4362346525)) (lf 68723839311901) (lf 140202699612375) (lf 3326211))) (node (node (node (lf 11074117765) (lf 3408201) (lf 11074117765) (lf 11074117765)) (node (lf 97318121824393) (lf 15772336214) (lf 97318121824393) (lf 97318121824393)) (lf 106115557105825) (lf 136904835915945)) (node (node (lf 7674638256168252850312) (lf 3416479) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35737416605737) (lf 15906480325) (lf 9372026984762365821102)) (node (node (lf 981871590655615122) (lf 15771877406) (lf 981871590655615122) (lf 981871590655615122)) (lf 11437512784544503480342) (lf 794711) (lf 8389615707)) (node (node (lf 864779649745649808) (lf 136351522422836) (lf 864779649745649808) (lf 864779649745649808)) (lf 106115557073053) (lf 15101313184) (lf 3424537))) (node (node (node (lf 10134610055) (lf 3277149) (lf 10134610055) (lf 10134610055)) (node (lf 1532079) (lf 131956697071716) (lf 1532079) (lf 1532079)) (lf 55530505183301) (lf 1925347)) (node (node (lf 3556941843) (lf 100065222246416) (lf 3556941843) (lf 3556941843)) (lf 132503030833321) (lf 16040714439) (lf 1085498367919390896)) (node (node (lf 846764701413228692) (lf 1335368) (lf 846764701413228692) (lf 846764701413228692)) (lf 136902151184565) (lf 16846119067) (lf 14020088513050675216444)) (node (node (lf 55528088969221) (lf 139650191573046) (lf 55528088969221) (lf 55528088969221)) (lf 35738356211759) (lf 130307766132901) (lf 3375401))) (node (node (node (lf 4899282953) (lf 3424615) (lf 4899282953) (lf 4899282953)) (node (lf 15906250925) (lf 17046683755) (lf 15906250925) (lf 15906250925)) (lf 127008023044231) (lf 139104396091597)) (node (node (lf 3691241495) (lf 10940022812) (lf 3691241495) (lf 3691241495)) (lf 3959873587) (lf 132505178595473) (lf 2056419)) (node (node (lf 105014031999119) (lf 16912449571) (lf 105014031999119) (lf 105014031999119)) (lf 16845889723) (lf 52232909938719) (lf 115457101795695841518534718)) (node (node (lf 8412526040113556504708) (lf 14362001475) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115691372719) (lf 128108608413863) (lf 3391797)))) (node (node (node (node (lf 1409359877) (lf 3506497) (lf 1409359877) (lf 1409359877)) (node (lf 127005338427527) (lf 15301640264) (lf 127005338427527) (lf 127005338427527)) (lf 11806208975238779502624) (lf 66527500738633)) (node (node (lf 96217938927759) (lf 3539315) (lf 96217938927759) (lf 96217938927759)) (lf 12819226791) (lf 1679437) (lf 110621361574202983892762670)) (node (node (lf 270357) (lf 92369580261406) (lf 270357) (lf 270357)) (lf 846777897163571364) (lf 14094467220) (lf 7986798679)) (node (node (lf 4362346513) (lf 100067638165556) (lf 4362346513) (lf 4362346513)) (lf 68723570745373) (lf 122609976598687) (lf 3457285))) (node (node (node (lf 13221798021) (lf 3162443) (lf 13221798021) (lf 13221798021)) (node (lf 6789194545579406164104) (lf 139652339056726) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 869299194036617376) (lf 136905372803241)) (node (node (lf 10134659219) (lf 3539325) (lf 10134659219) (lf 10134659219)) (lf 35737416572945) (lf 5436465223) (lf 62129856946225)) (node (node (lf 1286173) (lf 139648580960286) (lf 1286173) (lf 1286173)) (lf 855785096552530086) (lf 794697) (lf 8255135803)) (node (node (lf 319523) (lf 12214362166) (lf 319523) (lf 319523)) (lf 139100905971885) (lf 1859683) (lf 3326235))) (node (node (node (lf 13355901063) (lf 3318163) (lf 13355901063) (lf 13355901063)) (node (lf 1053944579064430754) (lf 15435915366) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 13758931077) (lf 62129722662989)) (node (node (lf 99516339626131) (lf 9664266256) (lf 99516339626131) (lf 99516339626131)) (lf 106114751733905) (lf 16040714383) (lf 1007733)) (node (node (lf 52229017165847) (lf 15033720928) (lf 52229017165847) (lf 52229017165847)) (lf 1116998273120780468) (lf 68725987057741) (lf 16980590828)) (node (node (lf 88255274414894044026257412) (lf 117660629778496) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 69823350956079) (lf 1044961022799544484) (lf 3522857))) (node (node (node (lf 92368171745412) (lf 3309933) (lf 92368171745412) (lf 92368171745412)) (node (lf 15906349229) (lf 139654083887216) (lf 15906349229) (lf 15906349229)) (lf 4899528773) (lf 139104127590573)) (node (node (lf 47832447049751) (lf 105563585773596) (lf 47832447049751) (lf 47832447049751)) (lf 12550840499) (lf 132506252353681) (lf 1859763)) (node (node (lf 8191210140627843104910) (lf 98967321215016) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1548349) (lf 69825364353055) (lf 140204511707358)) (node (node (lf 30239321546759) (lf 15301640259) (lf 30239321546759) (lf 30239321546759)) (lf 140200686117039) (lf 1044962122311188646) (lf 3522869))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2a1e0c483d90845 0xc9a544c37f0ec9 0x2a2e07281eb077a 0xc9a546c2fd0681) (w 0x1dc2547c0e503ca 0x1c741f68a918e6a 0xfd41ff825e9527 0x21a645b886887eb)) (q (w 0x16742954a95911a 0x2a66461884a952f 0x2a4a54dc8c31001 0x22dc45a4a9d8ae6) (w 0xfac0fd8330953f 0x1f343f281dd0496 0x1e243c7878b0f22 0x1dba550c71d000e))) (q (q (w 0x1be43bf4aa38d1a 0x19c401e8464954b 0x1d0c3af85190a36 0x30409a4aa78a1e) (w 0xdc409e41358296 0xcca0a5c15502b6 0x2aae3b88aa98dde 0x1e743d088c71012)) (q (w 0x146a3cec84d109e 0x2abe3af8aad8df2 0x3fc558c2f10665 0x2ad63a0875e9567) (w 0x22cc55bc8c31181 0x4bc06f81529573 0x2af654f888c9577 0xc4255fc6c10ea6)))) (q (q (q (w 0x6b449e4ac181b6 0x97a561ca4d13de 0x17aa1f9c3f307fa 0x22dc3e043fd8b82) (w 0x230446188a28f83 0x2b1e3a08762958b 0x292c49d81ad13d9 0x2b2e45b88189593)) (q (w 0x1bd2566c8b11081 0x16da44bc7a5112e 0x1fe2567c1ad0b2a 0x168429647f99152) (w 0x26a449089bb0a1a 0x2b4e30686c695a3 0xd0256aca9b0fe9 0x18f44f14ad7881a))) (q (q (w 0x1fd256cc98313da 0x2b2c3fb4adb8f4a 0x2b7e2c7852c95bb 0x1dc2570c7410ec1) (w 0x230c40b4ae387b6 0x2b9e46188b295cb 0x97a574ca9b102d 0xa3c1984aeb85aa)) (q (w 0x200419842938526 0x2bbe178831295db 0xc3618a86e30619 0x21cc18ac8c31115) (w 0x2bce338876695e3 0x1f0a3cac7950f61 0x217c42247a18f42 0x1ec6125848d0fd2))))) (q (q (q (q (w 0xc823e1c72d1451 0x6a57ac0e30602 0x7841934af781c6 0x2bee1da876295f3) (w 0x1fae12587990fd5 0x2bf63fb88b71149 0x174257fc50d0a35 0xf043b14b018de6)) (q (w 0x2c163a2825e9607 0x1fda583c27304bd 0x284400d4b09916e 0x19dc3b34a1192ea) (w 0x1016202825e9617 0x10a2586cae51181 0x196c3b34b0f95ba 0x2c4e45488a69623))) (q (q (w 0x2c5e3938b159036 0x163c2984b19884e 0x2c7646188729637 0x1c041a14b1f90ce) (w 0x2c8e58f85ee9643 0x92a592c7430ab1 0xc5446047e98fd2 0x2a8a593c76f062b)) (q (w 0x6a594c719161a 0x108a494c91d1252 0x1fe445c4b2b95d2 0xe743ab83110ff3) (w 0x2cb638680db0ac2 0x1d5a597c8a91171 0x2cc618687f98ff2 0xc3257bc0eb15ed)))) (q (q (q (w 0x2c3e0ea82c1161e 0x14b2599c5f70e51 0xf6c1984b358a1a 0xf6c5958330966f) (w 0x2b2c45a4b398e3a 0x1f6259dc4231597 0x206a59ec7f7116e 0x214259fc7db1152)) (q (w 0x2d0640585290f46 0x6a3a5c74b0e05 0x146c296803d017e 0x2d0e28685510a32) (w 0x2d162468acd1105 0x22a44264b478d36 0x20e64548838909b 0x20125a4c7410efd))) (q (q (w 0xcc4402c8c71152 0x22843c74b4b8ee2 0x97a5a6c0070fca 0x22a43ed4b4f877e) (w 0x2d3a5a8c88f0fb7 0xbc418743ad875a 0x2d4e45a8754969f 0xc8a5aac6eb0b9d)) (q (w 0x4cc2ac4b5785fa 0x2d6e1ed842696b3 0x2c25aec2f10661 0x1c745ae4b5f8116) (w 0xebc1e1825e96c3 0x2d8e0ea85d0875f 0x6040bd83750825 0x1e5e3cc87968827)))))) (q (q (q (q (q (w 0x97a3ccc30101a1 0xc8c190840304f2 0x1c0a5b2c2fd151a 0x218c4274b678606) (w 0x2da60ea822c909f 0xc0c12f4b6b8c3a 0x2d861ed8b6096db 0x1d5a5b7c7430e05)) (q (w 0x188c2e84b718e6a 0xfc421d4b7383aa 0x272432e89d096eb 0x2de659d875696ef) (w 0xc445bdcadd0845 0x133433d849c96fb 0x2dfe22786d90daa 0x2e0636c82770da5))) (q (q (w 0x109a559c7231565 0x1d2412f4b838582 0x2e1e5658754970b 0x2e261c8870d0852) (w 0x2d4a5c5c6650ea9 0x218c41d4b538f36 0x2e3635f87549077 0x2e223dec7a30f79)) (q (w 0x1a5c7c2c10cba 0x2bb23c7c7910f1e 0x197451847918f4a 0xa7c14c84388f4b) (w 0x1b64259868895db 0x4c40be46898daa 0x287c32e8a269723 0x6841ed8b829727)))) (q (q (q (w 0x26244ee89c3144e 0x1d2e289874a9707 0x24125cac4a90ea5 0xc7a5cbc8f900ee) (w 0x1e8c3ef4b9985fa 0x202e3d1880a8fbf 0x84c12f4b9b8662 0x1e8e3d187fe973b)) (q (w 0x2d5a5a6cb4d0495 0x1f941254b9f869a 0x2e8637983308fcb 0x2e8e4c482171385) (w 0x295a5d2c6eb0b99 0x210c2464ba78c46 0x2ea61d2825e9087 0x2eae1de83ab04bd))) (q (q (w 0x2daa448c8931121 0x21a43ec4b6b8582 0x2ebe01d8320975b 0x2cda5d8c2790641) (w 0x3341834bb38e3a 0x13ac27888de819b 0x2ede1a68b98976b 0x17725dcc34d1519)) (q (w 0x3dc19b4bbb8cfe 0x66447f4bbd8e3a 0x1bbc3b84bbf8342 0x1a59bcb371783) (w 0x2ef23c4c78b0f12 0x2064214478b87da 0x1f7644987dc977b 0x1eda5c2c6591709))))) (q (q (q (q (w 0xf6419b47b79152 0x1d043c04bc38e46 0xcdc374832e978b 0x277c1a889c4865f) (w 0x2f1e07c8922866f 0x212a5e4c27f0789 0xbc419a484b95ca 0x2f2e069851a95cb)) (q (w 0x2de25e6c4630bbd 0x1cd459c83db0dc6 0x2f3e206878696f3 0x2f460ea8623045d) (w 0x55a23cc44f08f1 0x22405a4157825e 0x2f56377875697a7 0x1fdc45a8bd78622))) (q (q (w 0x3e4495479b8f36 0x22d623185208fef 0x2f664958077123d 0x2f425edc0d30a3d) (w 0xc143814bdd80ee 0x101c3c34bdf8a22 0x22f43fe8bd697c3 0x230c3eb48bd8e1a)) (q (w 0xc3a400c80117af 0x19743a94b7b96f6 0xdec1bc870297c7 0x19941cd875497cb) (w 0x1234566885a97cf 0x2f863a48be0959b 0x10a2052c2a10149 0xec45d44be9857e)))) (q (q (q (w 0xf1c12883cc9753 0x1db418a86c2878f 0x2fae56a8310879b 0x2fb62138ae9065d) (w 0x16d25f7c34d0e55 0x14ec51f4bf18b1e 0x2fd62c78b3497e7 0x2fde2ef84b70bb9)) (q (w 0x16d25fcc4550a41 0x1f7c1164bfb899a 0x2ffe29d8a1c97fb 0x143428e4c01945e) (w 0xe5c0cb84289807 0x301e4618866980b 0x1dc2604c1830845 0x173a605c57d07c2))) (q (q (w 0x303e1898c0d8de6 0x208c45487ff10d6 0x8c23ffc8bf1172 0x304e3148c1180ee) (w 0x1db2593cb270d85 0x4ac3d84c158d1a 0x301c4604c178252 0x306618a86c6980f)) (q (w 0x22a44634c1b8eda 0x9341288414983b 0x18bc2e285fe983f 0x2c00481129843) (w 0x3096044815a9847 0x21aa613c6af04bd 0x30ae3aa8c29965e 0x2eda616c58b0a55))))))) (q (q (q (q (q (q (w 0x14ba5d7c2fd175e 0x14ba617c1070a2a 0x41c5084c318a1a 0xfec2c687829867) (w 0x30de39a8a82986b 0x237a61cc50f0275 0x97a61dc07700e2 0x1e0a1d3c3a7076e)) (q (w 0x2b9c43943b78b2a 0x170432e85ed0eaa 0x6cc2204ae78e16 0x17c0308342987b) (w 0x310626b86b6987f 0x310e34b86990f61 0x17f257bc44f15ed 0x22a44474c458b8a))) (q (q (w 0x223e2f688770d86 0x311e2e0868d0cba 0xe9a624ca950d85 0x312e21f844107ee) (w 0xb4412f83a716e9 0x17aa5bacc4b05b6 0x22a44354c4d8dd6 0x230656d88c090d7)) (q (w 0x306a56dcc1d10ed 0xb6c1f94c1b8e6a 0x21e260ec43b0882 0x59c0a348799126) (w 0x313e27985ba82cf 0x3146279858b0b75 0x21ca629c5850b6d 0x2545a6487397ae)))) (q (q (q (w 0x5ac09481270126 0x1d5204ac18702d2 0x1a2c3bf41878cba 0x14bc2fb834297af) (w 0x21b6449886c8bef 0x1cc262ac62f0e5d 0x87419f4c578c66 0x229e59788a698b3)) (q (w 0xfc412f4b2f8eae 0x4c6098837c98b7 0x28821bec3fb067d 0x1d8262ec62b0c2a) (w 0xa6c5834c5f8ce2 0x318602a85fe960f 0x318e3a98abd0d91 0x1a632c6ff0645))) (q (q (w 0x1cd463147978f2e 0x319e2c6853098c7 0x31a61bf83cf0875 0x602635c2210685) (w 0x1c6c6054c6d813e 0x31c61b7841498df 0xf22202c40b0809 0x7c41914c7384ae)) (q (w 0x31de27185ba98eb 0xd0a63cc2a3067d 0x31ee17e8a8d053e 0x17b263ec65b0dad) (w 0x31ec6384c7f8b82 0x2ec41914c81951a 0x320e2c6852c9763 0x32160fc83cf0689))))) (q (q (q (q (w 0x1e1a643c68d0d85 0xafc4764c898d16 0x208c4104c8b8582 0x109646584251043) (w 0x1b22646c3cf067d 0x10145464c8f89de 0x324e01b815a9923 0xc8463d8b651901)) (q (w 0xfec5464c9585fa 0x32665c28780992f 0x326e47882c314f9 0x32760298059015d) (w 0x237a64fc53b1451 0x10fa650ca270586 0xcfa1f9c1ad07e6 0x22a443b4ca380ba))) (q (q (w 0x22a614e8b8490ef 0x32961dc83a904bd 0xf2e12682570795 0x27aa653c5c50bf5) (w 0x1f2a654c8d90586 0x17543af47cb9046 0x32b639a876e9957 0x23f2605c7351815)) (q (w 0x2e12657c9d5072e 0x32c63c287830d52 0x32ce51583971209 0x1ccc19983cf0f05) (w 0x189c5134cb58dde 0xb6c2204cb78c56 0x1bdc2f04cb98762 0x1e0a65ec75f1977)))) (q (q (q (w 0x32fe5c2825f080e 0x7d2660c57d1521 0x29201bc03704f6 0x71401b40a580b2) (w 0xc1e0e48306806f 0x1ae23a6c6590e99 0x195435a46b98caa 0x11ee227847a8d6b)) (q (w 0x11922e3c4530b8d 0x71c1114465889a 0x89e0e382268447 0x1ada112c1c70449) (w 0x194c34246b78caa 0x1a1e32986868d0b 0x7ca0fac1c503e9 0x7140fb41f3838a))) (q (q (w 0x3361bc80cc83ef 0x2c1a1bcc349192d 0x19546204b07838a 0x19be325866e9883) (w 0x19aa336c64b0cd9 0x6fc104466b8c96 0x8360df820c8413 0xbea105c1bf0415)) (q (w 0x112428542fb8382 0x11c622384708a17 0x116a34ec64d0d39 0x193434f445b888a) (w 0x1a6e326869a8d3f 0x7722e1c64f0b85 0x6f40ef41dd837a 0x2bbe3848aee83bf)))))) (q (q (q (q (q (w 0x1cb25d7c34d175d 0x1c645514c9786ae 0x331638887709987 0x2dca571c71d15c5) (w 0x3fc5e14b738e1e 0x302e38d8c0a9787 0x1e72660c71b1981 0x94c5bf479d8e3a)) (q (w 0x1ffe38787fe96ff 0x2a9a623c605188d 0x1c745a54aa78932 0x126624c8b429697) (w 0x32d25a1c64d1885 0x31ec5b24c438dca 0x2b9e3028ae696cb 0x1a550c1bd1541))) (q (q (w 0x1e3400347938f26 0xb63cf802c800f 0x2f2026c7a70099 0x1f8412540bd8f5e) (w 0x1e7e3f1824a8f1b 0x9c2125c7e70495 0x1fbc14b42718fda 0xbee3f982fa852f)) (q (w 0xdb23d3c80d06d9 0x20fc246436d901e 0x1f86420848c8f5f 0x12323f1c8450919) (w 0x2124285448d908e 0x1536429854c8a17 0x1bd22e1c8650b85 0x227c37a47e79132)))) (q (q (q (w 0x1fbe44e86f48fdb 0x1f1a37ac89b0de9 0x230c3d347c79186 0x2f645b80bc8f4f) (w 0xdb2138c8b704e1 0x22dc2a6436d916e 0x1f9e45b87e68a9b 0xb23d5c8930f55)) (q (w 0x224c14b402d9126 0x1eee43187ba852f 0x1323e4c8630f91 0x208c3e2404d90c6) (w 0x1eb641187ac8f8b 0x1eba3c6c8af0f19 0x22c400347af915e 0x1e7e458879e800f))) (q (q (w 0x1f3a3f0c8b10fc1 0x22843ea47cf9142 0x1fce45088268fab 0xbea406c8a1105d) (w 0x228428542fb9142 0x92e442824a8a17 0x20c2407c85f1051 0x217c42c482390be)) (q (w 0x1e4e42f8792904f 0x1ea23f1c85f0fc5 0x20543df47a9902a 0x1146228801a8f7f) (w 0x6a226c44d0035 0x110c00d48159412 0x113e227801a8887 0x6a229c4530035))))) (q (q (q (q (w 0x280400d4829930e 0x20c64fa801a905f 0x6a41fc9db0035 0x286400d4841942a) (w 0x211e506801a908b 0x6a424c9f90035 0x281400d48539382 0x217e4fe801a90b3)) (q (w 0x6a431c9a50035 0x240c00d486591ba 0x6600c849c8037 0x1272442c9530939) (w 0x5424e400f801e 0x12764b68884802b 0x3322e3c1cb0b8d 0x25ac40a40cd8392))) (q (q (w 0x110e4a88442902b 0x170a229c1cb08a5 0x250c41445c38386 0x20be4b1882e9053) (w 0x20fa418c9571061 0x25e4420483f929e 0x21164be88449083 0x2122423c971108d)) (q (w 0x252c429484992b6 0x21664b3885890a7 0x218a42fc95f10bd 0x23444324863928e) (w 0x6e47b801a90cb 0x2a9a442c719188d 0x75460748938922 0x226e58b84289133)))) (q (q (q (w 0xc3a44ec1d50ba5 0x2c6244fc1d51602 0xe4448b48a187c2 0x188450f48af871e) (w 0xbcc5a648b18c56 0xc440e988b785ea 0xcc0fa48c3861a 0x227a468c3231762)) (q (w 0x227e3878b0910d2 0x3c00a80191421 0x21a42e748dd94e2 0x2e3c21486eb1032) (w 0x187438781d50cba 0x21ac606830e9207 0x1d5445f88b90f46 0x1c340ea861d0cba))) (q (q (w 0x61e385818692a7 0x524c3c80b0665 0x1d8a4d2c5870b22 0x276e34289c184fe) (w 0x146c29084b70df2 0xfb455949f5955e 0x2ec41e4832093f3 0xc424fec6fb0e92)) (q (w 0x2806178872715fa 0x108a502c4050681 0xe3c44d4a09962a 0x28265048726941b) (w 0x19746474a1587c2 0xa9c2084a19858a 0x2a9e3a08b490f06 0x2bf64da868d135d)))))))) (q (q (q (q (q (q (q (w 0x2c061f083d913ad 0x24aa58ac2c51631 0x287a58bc9310c3e 0x270a58cc6190c4a) (w 0x23ea5c7c9c90c3e 0x1d7a606c391072e 0x1c1c52d49db93b6 0x13cc2d94c0f8e0a)) (q (w 0x270a647c591188f 0x276a65ac92b07b2 0x1d04663c519096e 0x2d443644cc9956a) (w 0x1c4278823316a3 0x1e1413a88a89997 0x100421f843b0f06 0xb0c66548a98b42))) (q (q (w 0x1fec43685ce9997 0x18744a9830f0dd6 0x333632e81d50e1e 0x10ec16782d918b5) (w 0xfdc21f42d98882 0xb6465282cf18b7 0xb041c8890285b3 0x1bbc66649038342)) (q (w 0x14fc514495392a6 0x333e01d831e999b 0x3346193803702b5 0x2a7c2e786eb0ea5) (w 0x2c12669c70b10d2 0x9de3b3876304ee 0x2c160fe82031699 0x7d266ac7410f05)))) (q (q (q (w 0xc7c190803b04fa 0x335e3b387630df6 0x17b266cc0f30f1d 0x336e2e0868d0402) (w 0x123266ec1d10fd1 0x14ba273c4e709d2 0x80463f4cdf8df2 0x4c617f813099c3)) (q (w 0x2aae1f680f71555 0x1b0a671c2c10851 0x8b2672c64b0c9a 0x2d62673c1bf037a) (w 0x2d663a185990a26 0xc0428a810501a1 0x23f2068c0df025e 0x19ba674c8d7035e))) (q (q (w 0xcca337c7e310fe 0xd02675c0f305f2 0x2962676c10d07f2 0x3352677c6270c3a) (w 0xd245cc4cf18b42 0x16842008cd499e7 0x23e25c808e99eb 0x170467bc2010bdd)) (q (w 0xfb42b9877499f3 0x336e38e8cda99f7 0x146a67ec0e90a35 0x166446e4cff81d6) (w 0x3543c94d018b3e 0x34162a08ccc9a07 0x3c00a8019107d 0x342634685ea9a0f))))) (q (q (q (q (w 0xd241a04d0b8b82 0x343e1f387709a1b 0x70c688c5cf12c1 0x3ec66c4d13837a) (w 0x345607b833299b3 0x5a268bcab70f65 0x173268cc8cb0f96 0x27fc5098d1b8cba)) (q (w 0x29ca68ec4450896 0x347e32586510eaa 0xe82690c735030d 0xf3c21e43a19022) (w 0x12e401c84649023 0x348e074815b0a3e 0x33f2692c6510ea5 0x1ce43ab4d278a1a))) (q (q (w 0x4140858a109a53 0x30ce0878c329a57 0x34b6143828b0edd 0xc9c19282fd06c5) (w 0xb243c687f09a5f 0x116c3cb882a8593 0x34c62068cd49057 0x173a699c10d1669)) (q (w 0x192c6924d358c9e 0x6fc0de822e9a4b 0x34e6132875c9a6f 0x17ba69dc3851a51) (w 0xa1463f40498092 0x21b44554d3d8516 0x12602380489a7f 0x1b62250c4a108b5)))) (q (q (q (w 0x17042e64d418d42 0x351603b822e9a87 0x351e1a483b51731 0x1d5269ac64b1a69) (w 0x108a6a4c66904ca 0x2e943aa4d4b87aa 0x343617e8d0c974b 0x108a6a6c03f0899)) (q (w 0xd1a6a7c38507a6 0x9c1174d51843a 0x6400a882e9aa7 0x99c69c4d55801e) (w 0x75c03682329a73 0x35663898c7e9aaf 0x8c26adc0eb1081 0x35326aec7b90fba))) (q (q (w 0x4341a34d4d838a 0x35862b585309abf 0x3582683c9e91a0d 0x358e0778d6188ce) (w 0x193e325864f0b99 0xcd26b2c73d0edd 0x21fc3354d6781ee 0x222434d4d698fc6)) (q (w 0x352e1c28d4a9ad7 0x35b6352821d0bf9 0x6400780151091 0x2cfc1184d6f946e) (w 0x7ec1eb8b3f884e 0x35ce37b87869ae3 0x108a6bacc330a59 0x1b943b94d779042)))))) (q (q (q (q (q (w 0x109c58687738eea 0x35e656d87728eeb 0x14c26bdc71d19c2 0x2b8a680cd2b1a02) (w 0x2a6c55b83330dde 0x33826bfc8171afb 0x21cc1184d818e42 0xb441fa8c989b07)) (q (w 0x1be428c4c9985b6 0x361e20087849b0b 0x8ba6c4cab70ee1 0x30a42e64d8b8402) (w 0x338426385ee9853 0x80439085c10c16 0xbe41f48b4c99c3 0x3dc6b3832f05ee))) (q (q (w 0x8b413385ce85f3 0x359c17c86e303a2 0x21d440587df10d2 0x119c29842f990f6) (w 0x363641187e887d3 0x1cb254ec8051539 0x38c28d4d8f869a 0x2cee59d8b709b23)) (q (w 0x18cc3944d9387b6 0x365e3a287609b2b 0x17c6c88cff1061 0x3666286852d0a56) (w 0x109c3d48289012d 0x1f2440b883302d6 0x33844048a9b08e2 0x80417c832f0bde)))) (q (q (q (w 0x18cc51085c10e42 0x288c4aa87290c06 0x8a45ec8cb513e6 0x270c038806700da) (w 0xe0c6c6409780ee 0x109c2118471056e 0x2a6c43c88170bde 0xcbc34b8699100e)) (q (w 0x28842e082011af6 0x1ca45cb86030c66 0x28b438e83db19fa 0x36642b580970b42) (w 0x4742868d8f1386 0x287c4ee89551446 0x3414114807700ce 0x2e645d781f4812f))) (q (q (w 0x17c0884289869a 0x364417cc52d0a56 0x1df438147a98a1a 0x320460f82889067) (w 0x3c23242899772 0x3206405887a97b3 0x2e1c2114d7b8662 0x35c61568d709b1b)) (q (w 0x15b62b8856d1085 0x17423c8c7910fad 0x6f40e18d37175a 0x367638e876e9b37) (w 0x367e65a85a11459 0x1c7454d8ab7166d 0x36860698afe966f 0x368e51685a11255))))) (q (q (q (q (w 0x17ba6d2cd951441 0x170439082011b06 0x1eec0924da78c16 0x34c6d5c8091b53) (w 0x36b6100851b065e 0x367c6d18da501ee 0x2d326d7c9c30a1a 0xe0c02080f303ae)) (q (w 0x20c42118125045e 0x205c3d987d7120a 0x34c07480eb056e 0x146c6b88b3f166e) (w 0x287c6d2860b0402 0x36444f98a2312aa 0x36bc1ed856b0a1a 0x27746c789c31b32))) (q (q (w 0x25e68280970a7e 0x147259bc629174d 0x20c40758b9f1a9a 0x364432085f7021e) (w 0xd3417e850d0e5e 0x5dc0b880b08bef 0x113c0758afe82ef 0x14b43d4852b0216)) (q (w 0x1ea62868d9112ae 0x1b025d3c2290bee 0x1fa427384cb0cc2 0x127c3c98797091a) (w 0xa3c0958129024e 0x5ac0b4832f002a 0x2a6c4488b971062 0x207407480eb0f8e)))) (q (q (q (w 0x1674213851b102e 0x28b46cf8da30b2e 0x28945118955143e 0x270c2868d9113e6) (w 0x35fc5c1428f8ad6 0x15ac147871d07b6 0x1b4033811d174e 0x289c30e89dd0582)) (q (w 0x8a42fb89c3143e 0x1edc092428f8a7e 0x146c40d80d309cf 0x367c6d1842701ee) (w 0x33725cbc9c30a1a 0x355c11987930e7a 0x2adc3ed8ceb15c6 0x205c40d81ff1536))) (q (q (w 0x1c741ed8b83167e 0x35c43d4856b172e 0xb0430e89c3051e 0x255451189f30bee) (w 0x14fc50f89dd144e 0x25e6828229012e 0xa3e16d82d104bd 0x17de0e481c5063d)) (q (w 0x25e6828c97012d 0x14ba3d4c53f1459 0x2e5e0858b8388ee 0x6a5d3cd27177d) (w 0x2e9a66ec0e901d6 0x341404b872d06ae 0x2e9e3908cf6812f 0xcca6a6c2d30169))))))) (q (q (q (q (q (q (w 0x35f26b8c8171536 0x38c66e4d7d8e3a 0x7245b7849c99bb 0x35f2229c453089e) (w 0x195c2e34d7d87b6 0x366640b84269aff 0x2fb26cfc3db1afa 0x80459f4da58402)) (q (w 0x333e66783209b5f 0x109a6d8c2a70d69 0x1b0a594c7351652 0x22442e78c7f0456) (w 0x36d628a84509b67 0x56a6dbc7350ed9 0x19dc55a4db98116 0x3a45d583209b77))) (q (q (w 0x36fe29f8a1a9b7b 0xf843ba4097812e 0x1c041924dc18ae6 0xd5c3984037806e) (w 0x371607b892c9b87 0x17326e3c4d10d6d 0x115e38584570cce 0x372607b83d90665)) (q (w 0x11c26e5c4b708c9 0xf640b54dcd8096 0x814198416b81ee 0xcd26e7c72107ae) (w 0x1f943c98cd9040e 0x12fc2f54dd18fd2 0xbc05a4dd38986 0x83c19f402f816e)))) (q (q (q (w 0x3dc1ec832e9bab 0x37463908dd09baf 0x17f26ecc68b0bd9 0x1d526edc5fb1666) (w 0x135c23d4ddd8722 0x1d326f0c5f51bbf 0x1cd455f4de386ee 0x1f9c4624de58d1a)) (q (w 0x1a3439a83cc9bcf 0x1cd459343cd8e32 0x15ac6624b278cba 0x37a6338875e998b) (w 0x32626f5c65d1749 0x14c6304c998d42 0x1c3c1c88dea98c3 0x1974614875c9bd7))) (q (q (w 0x522614c70f0722 0x135423d44ab8956 0x14546f6c52f0a5a 0x1a3c23485ea9bdf) (w 0x37c6346877288d3 0x176601f85d903e9 0x37ce1918bb103e9 0x37d633a81ed0bb9)) (q (w 0x1caa6fbc5c50bb9 0x17142ed472b8c72 0xa640574df98c5e 0xa9c63c4dfb813e) (w 0x3ac071882898f3 0xbf46518bb89bfb 0x37fe02e82249947 0x376a700c3bb158d))))) (q (q (q (q (w 0x3052701c62f0b8a 0x1c2c68d4c158e32 0xc543604d1b8b82 0x38163468c15062b) (w 0x892703c50d0a31 0x2b6c3b74e098532 0xb660da82d89c17 0x30c2706c0e518e9)) (q (w 0x163c1444e0f821e 0xbf461f810f0a62 0x170430285ce8513 0xe5469c84289c23) (w 0x6fc0e083309a73 0x385654d88a29c27 0x146a70bc39112a5 0x27ca70cc519007a))) (q (q (w 0x1e742944e1b8a76 0x304221457d8afa 0x15562aa8e190a36 0x22cc2108b8d0edd) (w 0x1f9c44b8819118a 0x112c22482f10722 0x27ca3cec3db0e6a 0x34fc2e64b8d8a86)) (q (w 0x1c1c30c8d3f8e4e 0x16e270ec44b088a 0x28c0c04e1f89fe 0x3886350877e8147) (w 0x2fea711c46317b1 0x111c2be4bfb8b16 0x1e122bec0ff0892 0x389e3538e258b22)))) (q (q (q (w 0x38a600c800f0885 0x134c0c04e2b89e6 0x1f9c452872689a7 0xeec3b34e2d8e6a) (w 0x112c2238cf69c5f 0x38c61dd876299ef 0x28a715c4f91c55 0x16543c240a38b26)) (q (w 0x1a9c2d187849c67 0x1d041dc87609c6b 0xdc43b14e378cfe 0xfd466a85a10272) (w 0x25443a08e371c02 0x39c2214139940e 0x261c4284e398182 0x261e29f89f290a3))) (q (q (w 0x14842c984b31c45 0x69c71c85b70b7a 0x1d7c1b8813d0276 0x281c70c86f90ec6) (w 0x261c4fd413b8886 0x2d8a09dc13b1c47 0x21c25b1c44b088a 0x103c1db4bfd97fa)) (q (w 0x155409d4e398e82 0x38ee27a85ba8277 0x14ba71ec7a310e1 0x146a71fc52d09aa) (w 0x1732060c0c1019e 0xbc468a4e41980e 0x39163ec82329c87 0x14b2060c0c10275)))))) (q (q (q (q (q (w 0x185c67b413b8b3a 0x35c42114e478e42 0x392615f84269ae3 0x1e0a715ca071c55) (w 0x2b8a725c37b06ea 0x38ac2d94e4d8e6a 0x1c74386879d1416 0x2acc3918b409c9f)) (q (w 0x249c4fb83d901fe 0x112422385950b1a 0x379c7264ab38ad6 0x2acc50b871d0e6a) (w 0xbc422584490ad6 0x2b6c2f54de78e1a 0x112c223868d1986 0x27fc3858d1c9ca3))) (q (q (w 0x14ec2c789f69ca7 0x21ec405878b124e 0x27cc4c28cf70402 0x1f9a72ac71d0c7e) (w 0xd5c4d182f10e1a 0x21e44648e4d13b2 0x1c74225844910ea 0x379c4ec4e578e6a)) (q (w 0x26141ac835b1346 0x15ac38e8e5719ee 0x280a72ace550e62 0x27da72ace551b2a) (w 0x39542d94e578a76 0x18bc3944e599c56 0x33dc68e8a031cb7 0x1f9c44b887510ce)))) (q (q (q (w 0x26144d182f10e1a 0x112c224835b06ae 0x397638e8a130e6a 0x109c244818318ed) (w 0x21c443788211076 0x27cc38580771a3a 0x111c394862f13fe 0x20ee1608a13088a)) (q (w 0x268c5018359130a 0x27641ed8e4f1ca2 0x3964505872d1cba 0x284c39a85551c46) (w 0x2e3450780c10e3a 0x3f4294486f937e 0x249c2c789f71c9f 0x26141608427031e))) (q (q (w 0x231c1ac8821109a 0x379c72689a31196 0x111c72e89d907b6 0x15ac509871d0892) (w 0x282c437884d8e5a 0x2e3450785551cb2 0x30450989bf1c46 0x155630187288183)) (q (w 0x21be22484471c9d 0x249c6f3c3ed1c85 0x202c43789f70b1e 0x1c343f787ed109e) (w 0x1c74225844905e2 0x3023f7c56b0e6a 0x3065c68a0f0aaa 0x225c2f5873317ad))))) (q (q (q (q (w 0x112c2248447163a 0x31c70c8442909f 0x27da221c50d1906 0x285c2218bd79c36) (w 0x360a060ce230182 0x280c1608cf70402 0x180c31c862f1416 0x360e0d585ba8887)) (q (w 0x236c6eb84ff124e 0x190443d82bf1016 0x179467b82011b4e 0x27fc1148603088e) (w 0x3966286852a9c9f 0x110c7278a0308ee 0x4f2727c58d00ee 0x100409e4e5f8a26))) (q (q (w 0x392c37c85130f06 0x320c08582f89cc3 0x27cc72789d91cc2 0x30400889bf0b1a) (w 0x14ac02f852c9c9f 0x16ec368843c9cc3 0x180c72e81b31416 0x13e427980148da3)) (q (w 0x280a731ca070b66 0x1b444ec8e511076 0x4dc1f6837106ea 0x1cd43018927027a) (w 0x11dc50141379426 0x276429883db1ca2 0x282c09b8e5d0216 0x3984289872d1cc6)))) (q (q (q (w 0x284c39a86030022 0x39544268a0a826f 0x285c5098603026e 0x388c4df80c11c9e) (w 0x154c2d0813c826f 0x442868e6117ca 0x219c58e8d0b142e 0x171c505870b1a3a)) (q (w 0x18dc31f89ff1406 0x111c09b89850c7a 0x284c30180c1140e 0x163c29f89fa826f) (w 0x442e38be5027a 0x14344f98e610aa6 0x249a1baca070182 0x27ec50b858f0f16))) (q (q (w 0x202c4ec853f0272 0x80403b887b0886 0xdd431e898519ee 0x154c30189bf1406) (w 0x4dc28689f31cc2 0x12dc34241398182 0xdec3b2851906eb 0x5d409e825106e2)) (q (w 0x11dc319862f0a5e 0x143473085530272 0x4de09b80c10022 0x285a09cc50d1cc1) (w 0x1f244044175909e 0x4de09b872886f7 0x1772221c10b0a65 0x17429745c78ce2))))))))) (q (q (q (q (q (q (q (q (w 0x39847258e5e8da3 0x27ec633858d0216 0x280c50b8477130e 0x26fc09b87210e3a) (w 0x3065eb80c10022 0x4de2e68a950d81 0x16da41dc70d0f39 0x21b468e484d834e)) (q (w 0xc6618c85dc909f 0x14844c3c5d50e51 0x19dc2324a95955e 0x18fc3944cf78ce2) (w 0x1dfc6d887829a3b 0x21ec4058bb29b63 0xbc438683109c97 0x39461c783109c9f))) (q (q (w 0x1e1272ac0910301 0x1be47304e5d8d4e 0x5a41bd83329cbf 0x398e0cb842286f7) (w 0xbc41884e65872e 0x3045c68a0e9ccf 0x154e2a985b68183 0x38aa734c18f0845)) (q (w 0x16342d94e2b802a 0x39b6288851a9cd7 0x365a714c0151c51 0x281c7154d978ce2) (w 0x281c7144e2b89e6 0x39be2c28b249c53 0x39c62c2858b1c51 0x1562739c3db0841)))) (q (q (q (w 0x113a73ac5870e8e 0x14346164e779cc2 0x112c2248e2c9cf3 0x3fc5a089f89c5b) (w 0x146437c875e93f3 0x39ee25884b31683 0x39ec714850f1649 0x20ee38e883a964b)) (q (w 0x282c40388791a15 0x18fc7218a0313fe 0x249c30186370c7a 0x1c74223858f0e52) (w 0x39f65598a1707b6 0xbc443780fd10a1 0x1cb473e835c90a3 0x1c741ed885113ee))) (q (q (w 0xc2420c8ab3142e 0x15ac4df8b8d141e 0x390c0388daa90df 0x285c1ad871d130a) (w 0x2ace07b858d0e5a 0x2acc4fb872310a1 0x10d456348518ad6 0x21441f68a170e5a)) (q (w 0x236c493890101b6 0x27640da81ad0366 0x16cc2de818310de 0x21464df8b8d141e) (w 0x1fbc50b858d17ad 0x21442d98a13137e 0x49468b8e4c8fdf 0x27cc3b380771426))))) (q (q (q (q (w 0x34c18d8519096e 0xd644c28aff0a1a 0x249c50b80f7031e 0x27dc2c7858d0e5a) (w 0x15ac64b89d91c36 0x24061ca8b8a90a3 0x16ca559c1a70b69 0x26fc3f789a310a2)) (q (w 0x16ca3f7cb8d141e 0x27cc29d89f71ce2 0x342c0ba47ef8fde 0xbc41ed833282eb) (w 0x2e2e2ca8d8290a3 0x2f5e16284ef0d8d 0x162450b89f9124d 0x15ac22484470b0e))) (q (q (w 0x345e13f868693f3 0x27dc28984990ab1 0x126606089510a76 0x395c70dc5131cc1) (w 0x280a24cc9f30932 0x8c472381f90c02 0x20f441a87df163a 0x18a416180750912)) (q (w 0x133450589f311b6 0x38a471584f509a2 0x26fc22284470932 0x394a24cc7ef09c6) (w 0x391c0fc8a031842 0x1f7c4348b1d0462 0x122441e8837106a 0x236c31482c300ea)))) (q (q (q (w 0x13d42668a0b13e6 0x11142238e291c56 0x156272bc74f09c6 0x30424c86f70dfa) (w 0x2e3450787ef1cae 0x1bdc4ed4499937e 0x7e45018c210c02 0x1f7c58e82311c8e)) (q (w 0x1d4244883d106a 0x282c4f988db0586 0x38ac27a84d1099a 0x138c22284471c52) (w 0x20f424a8b24907b 0x3044df87290c06 0x283c24c8a130fde 0xfb42be40c1971a))) (q (q (w 0x161c2c48a17124e 0x133c4fb8e290e46 0x1fbc4df80c11ce2 0xd644fc89a28183) (w 0x39c44fb872d0e46 0x2e3468e8a0e8933 0x1e744ed8a128afb 0x282c24a8db1142e)) (q (w 0x27fc3878a030e42 0x1d0c42786f48f3b 0x1c84387879d0e66 0x18dc31e8a0313fe) (w 0x276417887290c06 0x11241ac835b1346 0x12642be8a0b0896 0x26144df8b8d141e)))))) (q (q (q (q (q (w 0x2e34507872d0182 0x126631b872e8893 0x122441a8b1d02e9 0x268c178870f00e6) (w 0x180c222844706b2 0x280c390863d13fe 0x1ca439681758c6e 0x282c4f988db0afb)) (q (w 0x38a471584cf09ea 0x2e3450789bf0892 0x3044c287ef09c6 0x268c43789d88183) (w 0x283c396835906b6 0x394c5094449971a 0x280c6fc8e7b0deb 0x20d44348b1d1c8e))) (q (q (w 0x18a403a8489106e 0x11142238449130a 0x138c5c68a0f137e 0x282c4f984b30962) (w 0x30427d88db09f2 0x20e440d44498fde 0xb0403a84290912 0x180c0ba89d9130a)) (q (w 0xdfc3968729086a 0x60c22284470ece 0x37e450141758b6e 0x21a458e86f51c8e) (w 0x1d42448837106a 0x282a222c445088e 0x18a4222457d8afa 0x11240ba857d130a)))) (q (q (q (w 0x138c5c68a0f137e 0x282c4f984b30962 0x30427d88db09f2 0x1c3c5b140c18fde) (w 0x111629b809682eb 0xc3a224c2c10d8d 0x2c24187457d8722 0x3060608e228deb)) (q (w 0x190a355c6ab0da9 0x674211479d8452 0x20d623d852a8fdf 0xd1a41bc0ef0669) (w 0x144c296483d879e 0x21be2868c82909f 0x1692493c2170685 0x16343bf49858922))) (q (q (w 0x112c2238d08937f 0x27e63ea820c888f 0x108a501c40d068d 0x101c0984a138722) (w 0x14b423b8db48263 0x22c0aa4b258a62 0x2e3614e86b696c7 0x1232575c2cb15d5)) (q (w 0x1ec2610c4ad0a8e 0x7ca684c3e507d6 0x176c13c8db5807e 0x2bcc3af86f70bba) (w 0xa441044df98ce2 0xc8a711c5eb0bde 0x38a617e834d01d2 0xcca234c60f08d1))))) (q (q (q (q (w 0x22a2715c6e30dba 0x38c3cc48a9835a 0x144c7374e478a22 0x184c3128a629ca7) (w 0x39be2028bc49caf 0x1d7c13f836f04bd 0xc5c1834e718ec6 0x22dc1884e7d8186)) (q (w 0xaa426f86b4916f 0x6f40e0857c89bf 0x2adc637457d8e1a 0x2552637c6df102e) (w 0x14fc4aa4e7f8a76 0x21cc2f6495d92ba 0x37561fb8dd49d03 0x53605b814d0165))) (q (q (w 0x19746738bad1a25 0x25044b082c10e16 0x2eb630186370c5e 0x3512741c68d0bd9) (w 0x25526a2c1bd037e 0x6245044e858a86 0x35144aa4e87872e 0x1f7445587269d13)) (q (w 0x3a3674289729d17 0x3a32622c21d1889 0x1c041914e8f9b1e 0x3a142aa89729d23) (w 0x19fc36e8d109d27 0xf3c5708e130cb6 0x38e466a83ad197e 0x2ecc48d897b0b2a)))) (q (q (q (w 0x25a40dd81c11bae 0x2a6c3ec88690386 0x255403b822f0fae 0x25240de81bf1d26) (w 0x325c4a641bb9d1e 0x6ee74289730376 0x6ec4a083590e59 0x6ee4ae8e8512e6)) (q (w 0x384c48d83cf19e1 0x246e0e081bf1ace 0xcd44bd80fd12b2 0x25a60e081bf1766) (w 0x12624b9cd790bd9 0x2eb44b74ae186b2 0xd5c319894d175b 0x1c844b2872d0e52))) (q (q (w 0x6ec4bb8e8f1292 0x1ca43198bac99e3 0xd5c4a681bb12ee 0x25ec2338c668377) (w 0xcd45d985ef01de 0x7040df8a9b163a 0x1dc4aa4bad8386 0x180c5d687d7045e)) (q (w 0x6fc0dd89650e52 0x33c47478949037a 0xd5c4a683591282 0x20143b741bb92ba) (w 0x2eb631e872e92bb 0x34da0ddc1bb0e59 0x259403b868d1d02 0x6fc31e862f1282))))))) (q (q (q (q (q (q (w 0x3052688c6030386 0x180c7444d378ad6 0xcd440387dd0e52 0x1cb41ac894101fa) (w 0x3a3c4a481c1037e 0x6ee0dd895919e2 0x33c60e181bf1d05 0x3a326bccdd90f09)) (q (w 0x135c23c41bb8376 0x19744b74dd98bfa 0x18f431f89611a26 0x6ec4a2870d0c06) (w 0x6ec2be89449a27 0x384e3ee8d448afb 0x189c3934e3992aa 0x25ec67889649d0b))) (q (q (w 0x3a263508dda99e3 0x2c42747c3530e5d 0xdfc3b14b1186fe 0x3a5637c851e9d27) (w 0x1cb274bc0d317f1 0x1aa46524e9986a2 0x3a7626785bc9d37 0x1fea744c6331d11)) (q (w 0x11545ed4e139c26 0x384c6cd831317b7 0x25844aa80770e1e 0x143439486030c72) (w 0x6f40e08d1d1282 0x39fc4ac81bb128a 0x39fc6d089589b37 0x25ec54d891a9c27)))) (q (q (q (w 0x25546a28d110fae 0x1c3c386896112ee 0x180c70983130dba 0x25640de81c10e52) (w 0x25146cd896f1cfe 0x246e1a889490376 0x25843a0862f19e1 0xc3436e870f1d26)) (q (w 0x7043948e130626 0x2c742be8977037a 0x6ec4a28ce70fae 0x25346cd896f0582) (w 0x18a44aa491b9236 0x366c4b7891b12ab 0x38e43fd491b8e5a 0x366c4b789551236))) (q (q (w 0x15f471e8d129237 0x200c74986f48afb 0x15f44bb89690e82 0xd4c4a689490e42) (w 0x6f40e0872d06b6 0x2584387863712ca 0x246c4a087290c7a 0x14620e0c1bb128a)) (q (w 0x21a42e8857d88aa 0x1a3438c85ed10ea 0x259438781c112f6 0x1ca431e863712c2) (w 0x6fc48d89410aaa 0x6ec4a281c3037a 0x25642868d9b12de 0xfdc1a241bb9cfe))))) (q (q (q (q (w 0x1b6c26886b8837b 0x13fc5f841bf8daa 0x70e33c87668383 0x155633b84f90db5) (w 0x1b563d1837f061d 0x30520ddc1bb1d19 0x112c2e146f595b6 0x170e1a68ca28897)) (q (w 0x4ea48dc6071ab1 0x6c45b1413b8a1a 0x111e38c84469283 0x33ea4a2c64b1841) (w 0x184466d49498e3a 0x25563028d0a929b 0x286244ec70f1139 0x1d044fe49598c36))) (q (q (w 0x25963858d4892c3 0x37ba0b5c18f02d5 0x1c5c50049698022 0x19be325866e92df) (w 0x38b24bbc1931b81 0x1c24506497b8e22 0x28063888a1493fb 0x228244cc70f1131)) (q (w 0x1c2c5d248a18e22 0xa2664b8288941b 0xbae175824d05d9 0x2552176c60b1b01) (w 0x14446c849558e32 0x25be384896e942b 0x37e24bdc70512f5 0xd341444a198c72)))) (q (q (q (w 0x2d8e0f08d468513 0x17424b9c71912e5 0x2e962e081d50e1e 0x30860dd80d91a05) (w 0x2c0e0748aad1605 0xd9c05d80491699 0x8b4189830f050e 0x1f7c3d18b5d066a)) (q (w 0x80439082f11016 0x9941874b4d8376 0x1f7c3d18b4d045a 0x8b25a6c20105e2) (w 0x182c69e82950f22 0x1e4617682010e42 0xa402480bb0f25 0x2a6c18985d1066a))) (q (q (w 0x1f643eb8b0910d2 0xca406082f10e1e 0x182c0ea87210b82 0xc4a014c1bb0402) (w 0xbc43d18b4d003e 0x116a5a6c3290182 0x173c01184810952 0x8bc5a688710ba2)) (q (w 0x1c3c3f4880f0052 0x1c84100860b0bde 0x75417887910b82 0x328e0dd82ed0c9a) (w 0x142639f85090fd9 0x1cfe42187f308b5 0x142441547ed8952 0x12a41338ca30fda)))))) (q (q (q (q (q (w 0x21c42e885cf0902 0xca4060870f169a 0x8b4176864d19c2 0x182c2f7822f008a) (w 0x6ec2e087210402 0x80c033822e808b 0x80e25b876680cf 0x3ac18d848188ca)) (q (w 0x1434396851b0a32 0x18e44ee853b13be 0x18fc74745098e52 0xc4c71e85d08fdb) (w 0x18f412047f38e1e 0xd9c1b483309057 0x2d365d085ec9087 0x35525d0c28b050e))) (q (q (w 0xefc3b34cdb94aa 0x216c2c14ce78cf2 0x2bdc28d45838fc2 0x77e13181de90b7) (w 0x33c6388871713ad 0x2c6452b861f144d 0x1c5438b89c499f7 0x342e35787869a07)) (q (w 0x340c4e987231475 0x2d565aa81869a07 0x309e3008655184d 0x13b627884ed144d) (w 0x54007801910c9 0x3a742db44f191d6 0x344e2c685329a23 0x22626a2c4f90b71)))) (q (q (q (w 0x2b143934d4990d2 0x163c0828b24958b 0x1dca6aac0170016 0x19843d84c199832) (w 0x6ec2e885cf0952 0xfb407f832e8953 0x1cec2ba876c9ab3 0x5ee0d5817a9b03)) (q (w 0x6ec2ba857b0f61 0x22fc41084208aeb 0x13ec27a800e8af7 0x366e37e851e9b23) (w 0x305a04ac1bb0129 0x6ec5a14c178376 0x230e0dd88c29687 0x1e22582c1bb1609))) (q (q (w 0x6ec00347898376 0x1e5e0dd8796800f 0x1e4a3c7c1bb0f1d 0x6ec3f447938376) (w 0x1fae0dd87ea8fd3 0x1e323f2c1bb0fc9 0x6ec3cf478d8376 0x92e0dd824a8f3f)) (q (w 0xb223d8c1bb0f61 0x6ec66c42c98376 0x37060dd8dd099b3 0x22da684c1bb1a11) (w 0xf8473441bb8376 0x374629f8988916f 0x20a26f7c5431311 0x1ba45e04df981c2))))) (q (q (q (q (w 0x2f040c98b7c9783 0xf842b987710dbe 0x38b657f8a1a9c27 0x38e606985370a7e) (w 0x384a734c7930fd1 0x11b42f74e139c72 0x38e631b8e8e8bdf 0x1bf473fcbcb16f9)) (q (w 0x2882746c6371bb6 0x34147468e8f8a7e 0x1a2c70986dd0e32 0x64c2b98bc10ee6) (w 0x7544c54e8d87c2 0x14fc50f4e939462 0x380c6e881d51d3b 0x34147468b7b1d1e))) (q (q (w 0x1a2c70986dd0e32 0x15cc1f087731782 0x35dc46545738326 0x64c1f085731aef) (w 0x7743c987d08ae7 0x1f943ea82088fa3 0x3c00a885e8413 0x1232701ca470032)) (q (w 0xe9c61e4e138f2e 0x3a3637985ec987b 0x14b274fcb1d066a 0x56a750c515020e) (w 0xc4a0b7c15902de 0x3a6c5e24ea383aa 0x91401982409d37 0x3a9e37d875e9d4b)))) (q (q (q (w 0x30e25cec1c71739 0x21542b240cf819e 0x15262a48c398f5e 0x3aa6592847b0a61) (w 0xc3c18880270fa1 0x3aae26086c08fa3 0x228c55b86930eda 0xf12756c8ab1122)) (q (w 0x1a6a757c24d04ae 0x83c5b6469b8516 0x2db61a983450682 0x2a1a758c4050f0d) (w 0xf641998eb395d2 0x3ade075851e9d6b 0xcca75cc7db118d 0x3aee178872301fa))) (q (q (w 0x2652217c42f0e59 0x1d8275eca6d05c2 0x289275fc6530cb2 0x7541194ec18a86) (w 0x17f403085fa9d87 0x3b1e7608a709d8b 0x2d72221c4770885 0x185475e4ec98402)) (q (w 0x3dc1974ebd8c1a 0x1cd45514ecb8402 0x3b363468b269547 0x1dbc54885791685) (w 0x3b042178a709d9f 0x3b466098a24885f 0x176c2ee8dc31b69 0x195c32982530c72)))))))) (q (q (q (q (q (q (q (w 0xed43b04dc39d8e 0x1c143848a751366 0x1c9a3b0c6530cb2 0x273a597c735165e) (w 0x3b4e0fc8201067e 0x3b564ca80771449 0x3b5e09c850d1069 0x1e021f4c3e90be1)) (q (w 0x1d7a76cc6550cb2 0x1b1a76dc6530cb2 0x2adc448876d0b5a 0x1c4c30888a31156) (w 0x31da2d6c7350d1a 0x22443b686c70ad6 0x1c9c45188ab156e 0x29c45368761036a))) (q (q (w 0x1c9a63bca750e6a 0x29d463b8e030b5a 0x3b6453c868d1db6 0xaac53887130ec2) (w 0x10bc24d84970926 0x184412c825305d2 0x265452a8dc314da 0x1d8633287b08b5b)) (q (w 0xcd42f88d630ed9 0x1f5c54d8b1d156e 0x26cc10082f11da2 0x1cb41a88357139e) (w 0x31de34687190c22 0xbc419a88011da1 0x273c4d980fd0402 0x28dc396835106ae)))) (q (q (q (w 0x2654155873518ee 0x370c53687190b5a 0x10cc3964c7794aa 0x16b463b8a751d7e) (w 0x31de3c08a788b5b 0x10bc32a86590b5a 0x195421787808b5b 0x8041184d638cb2)) (q (w 0x3b4617e8ed29b87 0x26cc7688dc3139d 0x182c119823103aa 0x10bc1558ed51d16) (w 0x29e438c89950c16 0x3a2e2d687071ac6 0x273c0ea83491365 0x22b43ef8dc30466))) (q (q (w 0x182c1558ed50e4e 0x358c53c8719132a 0x3a2e74585ad0e0e 0x1e4413683890fd1) (w 0x2c7418785cf0052 0x1f643eb8b0910d2 0x29d438781d5045a 0x3afc4d9820105e2)) (q (w 0xd442198357139e 0x182c2e086490556 0x328a014c9950b5a 0x3b2418783e504da) (w 0x2a6c584871905e2 0x21a42e787d7163a 0x182c2e081d50fb2 0xcfc6ff83408b5b))))) (q (q (q (q (w 0x29c4014872c8f23 0x2ff42e740299d16 0x37fe2d6822c97fb 0x224456984ef1449) (w 0x1c8434687271156 0x29c475e8c770e12 0xd541ad89cf1366 0x195432c82ab069e)) (q (w 0x125c16f84f1085e 0xb8453684930936 0x3b6c53a442f8052 0x9a41b387ea95a7) (w 0x173c0c38469091a 0x2a7c58e854708ae 0x222c6f2828d10d2 0x2214766865d111a))) (q (q (w 0x306c36385c10e16 0x180c31e84ef19b6 0x125c2498731144a 0x1c6450386490936) (w 0x1c0a398c7350d1a 0x31de32b86590a1a 0x13c415587311d8d 0x124c24d849705be)) (q (w 0xb845368ad3085e 0xa66b18a790052 0x119216fc53f1449 0x39f4183851d0016) (w 0x1c0c1a883570c5e 0x35bc396850d0e52 0x3b045388a250a76 0x125c249825d0cb2)))) (q (q (q (w 0xa453086570936 0xc1e0da85bc8053 0x1d4a217c0971365 0x1d9453a44938e6a) (w 0x17746da85da8937 0x17f411a872e89e3 0x3b1c32b86550c6e 0xb9c3198dda846b)) (q (w 0x19541298ec7046a 0x8d6014865704b2 0x15bc0d080fd1b3d 0x195e0c788a08adf) (w 0x194c32c83910935 0x143470c449b86fe 0xf840c784268e63 0x2c86590852c95a7))) (q (q (w 0x173a66dc2fd067d 0x26fa6b1c26904da 0x108232cc6550cb2 0x181476649bf95ba) (w 0x3b043948a7095bb 0x7543878dfe9b3f 0x2c126dac60b0402 0x2cfa6edc2f305ea)) (q (w 0x1c9a6ffc1a100ee 0x14ec5124e7d8e0e 0x291c32c8a371d17 0x126c214465985be) (w 0x75411987dd103a 0x26cc0d080771d7b 0xa44f482ab069a 0x28944ca86030e5a)))))) (q (q (q (q (q (w 0x94c173863914aa 0x3b360148d9f04b2 0x273c10083db1bfd 0x8d453082ab1d9a) (w 0x367c51289950c06 0x196453c802913d2 0x31dc177830e9bff 0x8cc3ec8b090936)) (q (w 0x180c155870f03aa 0x3a2c51b863914aa 0x28944ca807713d2 0x964014825305ce) (w 0x3bc58d4c779b3e 0x2a6c765832f126e 0x369c11884670fae 0xd344e7820107b6))) (q (q (w 0x1dc63b89b30e5a 0x3a2c51b8dff148e 0xb9c31c8a2514aa 0xaac12c8253132a) (w 0x8d4530802913d2 0x196453c8d9f0c06 0xa411e872c8053 0x1dc11940299b3e)) (q (w 0x14c11b8224846b 0x94e03086d0846f 0x11ea368c7eb1111 0x1a443d8488980c2) (w 0x3b040148a709637 0x2da44398c7e8053 0x384458f8ca290e7 0x254c1cd838903aa)))) (q (q (q (w 0x3aea538c70d0cba 0x1cd43aa4b1f9656 0xccc05d87d09657 0x81c1788ec90622) (w 0xe445b08901030e 0x1e8c40587350e1a 0x2a8c4628a9f1196 0x73418640bb87b6)) (q (w 0x2da623285188fa3 0x22ec58e886b1b65 0x31de2e088b31172 0x330a6cfc2c31835) (w 0x23240c386c30836 0x2c7443c8a9f1116 0x1cd4346865d10ea 0x36ce39b87b08837))) (q (q (w 0x10be52a8903085d 0x197e330865f0f61 0x227232cc65914f1 0x197418989039d2e) (w 0x21a4584870d03aa 0x754387830e94f3 0x8042d68bd09bff 0xd444d989cf0e1e)) (q (w 0x36ba760c72d06ae 0x3af44d94ecd87b6 0x67c76689cf069a 0x291c27f88eb057e) (w 0x1dc76089e905be 0x1b5c4ca8a6114aa 0x289431f86330c72 0xa4329865514da))))) (q (q (q (q (w 0x1964394872d0c06 0x21ec36a8ebe8ca7 0x1964538894d14ea 0x7541a889cf05e2) (w 0x26cc387835b132a 0x200a32ac72d06ae 0x2654394860314f2 0xd444e782f106b6)) (q (w 0x1b5639683571366 0x163c3c9801d1649 0x7ec0778a370fd2 0xccc6758ebb03fe) (w 0xf3c20b86d516ba 0xe7448881b3087a 0x254c1bf83890736 0xb7c5238edb14ea))) (q (q (w 0x9644b6865514c2 0xa4503864904ba 0xd6c4ca86530ed2 0x273c17886590e3a) (w 0x1cb41ab89b306a2 0x3b244028aa28053 0x32042f842598e3a 0x3f4235833504bb)) (q (w 0x28dc2c78ed688d7 0x9641f6893708d6 0xb7c5238edb14ea 0x2984512868d0402) (w 0xbc40148a550c5e 0x26cc4ca89cf0e3a 0x125c1ab835b06a2 0x1964394872d0c06)))) (q (q (q (w 0x1c6405d40298ca6 0x29844e789b30177 0x281c31b835306b2 0x194c32c872d0e52) (w 0x3b6c53a802913d2 0xb042b7842e84b3 0x10be2bd818685bf 0x1f6c6758d570f1d)) (q (w 0x205c40d81ff1536 0x16da235c427167e 0x63c49b856f8b1e 0xe543f2846b0306) (w 0x3a2c51b842f070a 0x2c9c34a82df148e 0xd344e7871d07b6 0x289470b80771366))) (q (q (w 0x281c324862f14aa 0x1cd4394872d0c06 0xb0432c8edb14ea 0xa44f48259132a) (w 0x3ae460942df8ca6 0xb041ed82011546 0x2c34210446b8e32 0x25122bdc7191546)) (q (w 0x30545b886c709ca 0x1fac55b8a9f1122 0x199440b8819103a 0x281c3248b890852) (w 0x1c3434687350c06 0x126c2bd83df07aa 0x11ac4e7834d1366 0xb7c5308729144a))))))) (q (q (q (q (q (q (w 0x29d412c89950582 0x196439686531db6 0x11ea272c02913d2 0x14c40c0805b80b6) (w 0x3a2c51b858f021a 0xf8449b84e50306 0x14fc523857b079e 0x273c1a689b30936)) (q (w 0xb7c5308a2508d6 0x29d412c89950582 0x194c01489e91db6 0xa632c872d092e) (w 0x1f9212cc0d71b81 0xec0f942df99b2 0xa60148ec688d7 0x1db224bc2f3061d))) (q (q (w 0x21f224dc5710d2e 0xadc11944e58f1a 0xf546b2457183a2 0x1f940ff878e8c93) (w 0x195616084208ca7 0x196639b85470ea5 0x1b5639c83890ea9 0x1ec243ec34b1519)) (q (w 0x1cd460a48eb84ca 0x1c445628a909223 0xaf421049378e0a 0x684509496d872a) (w 0x26ce3cf87d2932b 0x198c3a984a30d81 0x22ac44888a5153e 0x273e32e86c08ea7)))) (q (q (q (w 0x1fa2105c9b30415 0x330a4d9c3df07aa 0x281e34689e9989a 0x17b245ac0e71169) (w 0x1a3460a8a138dd6 0xa3414a85ec944b 0x2d74115830e946f 0x208440587a30842)) (q (w 0x132426086c6948f 0x29560cf8b148983 0x892530c5951a61 0x10340c080590542) (w 0x23d2536c1a71406 0x29c647e89191406 0x387a536c59514d9 0x10343c24a758b2a))) (q (q (w 0x2a36334875494f3 0x8bc11982850419 0x32060388232962b 0x1db266bc3b519ad) (w 0x1d523b2c7650e66 0xb041184d318e72 0x8bc0ef82309d17 0x7541c7830c83bf)) (q (w 0xe8c12588129d73 0xe340ec830c8747 0x2a361ca8a8c9027 0x34c2115c22b18fd) (w 0xb046724ebd870a 0x3b0611085fe9d7f 0xfc41fb81c704bd 0x3b1e01483410686))))) (q (q (q (q (w 0x2c526a9c01f1aa5 0xabc3f24ed18fa6 0x73c1c6830c855f 0x1cf639e8d0e9da7) (w 0x2a82687c6950ee5 0x2a860ea82f1039e 0xa41fd894f0809 0xaec15887e49dab)) (q (w 0xabe15c82ae8563 0x1f9224bc389092d 0x225a76cc3d307ba 0x892198c33106d6) (w 0x1f4465e436b80b2 0x1f463388af306fe 0x32f60e481c7067d 0xe660e783990619))) (q (q (w 0x1e0a76dc2f50f2d 0x8042f84edd87f6 0x3b8637b85da9dbf 0x3b8e2e2862d0bb5) (w 0x97a1fac02907e9 0xa45b2425f8052 0x1a26014868896cb 0x2eaa1d7c029075d)) (q (w 0xa45d44bab8052 0xe9e01483a69753 0x3072625c0291895 0xa45834c1d8052) (w 0x10160148404960f 0x32921f9c02907e5 0xa41d64ca58052 0x32fe0148cbe875b)))) (q (q (q (w 0x324264ac0291929 0xa45024c918052 0x3e014800e940b 0x5213bc02904ed) (w 0xa400c40158052 0x269601489a48033 0x36f25ecc02917b1 0xa41474dbd8052)) (q (w 0x32660148c98851f 0xb625bac02916e9 0xa473842d98052 0x39be0148e6e9ce3) (w 0x3642575c02915d5 0xa45b64d918052 0x30f60148c3c96db 0x2e72758c0291d61))) (q (q (w 0xa474d4b9d8052 0xcc617b83308053 0x1b2274dc00f10c5 0x1e341d04ee58582) (w 0x1ec41f185828743 0x6442943e39a12 0x644204583801e 0x6400a88589083)) (q (w 0x5474d4ee7801e 0x644144e9b8032 0xfc45754ee9801e 0x316a775c4410876) (w 0x3bac1d48ca515d6 0x316e2e085ce95d7 0x1d72776c40f04bd 0x1bbc1874eef8722)))))) (q (q (q (q (q (w 0x3c00a88409de3 0xe041c687e89083 0x3bd61cb88f89de7 0x233277bcef10ead) (w 0x71419148cd833e 0x103c6854ef98392 0x174e32e85d29a17 0x102c2028bab15f1)) (q (w 0xb3416b825e95f3 0x1024201825e859b 0x3bee13c876685af 0x3ba22a6c7370a99) (w 0x542c14ee9802a 0x3bf61f8825e8b07 0x173a493c2fd124d 0x351c4bc4eff8cb6))) (q (q (w 0xfdc77e4f01838a 0x91431d81f69dfb 0x42442f4f03847e 0x1a543b74f058206) (w 0x1dbc34d84209e0f 0xb5c5c8825e8843 0x2e4634a86c28d37 0x18ec770c6711dc1)) (q (w 0xb2c1d34f099bd2 0x25d2165ceeb1896 0xe9e0e28947173e 0x312e08481031421) (w 0x32526eccdd90bfd 0x3bae17e8bb11d8e 0x2ea2165c1b30595 0x5fa6eac2fd1baa)))) (q (q (q (w 0x78c5dd44df89be 0x3c2e55e818683c7 0x2372786c6a50bf9 0x4c2787c4f509f6) (w 0x16f2098c25f170a 0x12cc2dc4f1189fe 0x1d042ca89db0ebe 0x132e2658c169e27)) (q (w 0x177260bc68d1899 0x97a626c6710c76 0xa6c0c04f158cfe 0x3c6623385289e2f) (w 0x17f278dc8211129 0x34b45c84f1d8d16 0x3c8640183329e3f 0x1dba791c2630d85))) (q (q (w 0x8142f64f258dde 0x198c3b04f278d22 0x1b2426186c28ec3 0x3cae35987869e53) (w 0x3cb62c3859111b9 0x1d1412f8b9d1e19 0xad45c84b9d8dee 0x3cbe35684789723)) (q (w 0x31fa798c6371441 0x30fc2274e0b9c16 0x1396272866a987f 0xd1a799c78f1db1) (w 0x13e42de4f358812 0xb2e1a782ca9e6f 0x3ce638f87231395 0x298a79dc5951099))))) (q (q (q (q (w 0x37c279ec63f0c6e 0xe340ee4f3f95b6 0x1dd27a0c3110626 0xf846f842b38566) (w 0xe8e13483a29e87 0x25c27a2c3530e59 0x112626c1c5189a 0x74c5504f47963a)) (q (w 0x3d2614d82769543 0x21c443387df1e8d 0xbc42e081d50b9e 0x38de71b83f49e8f) (w 0x3352198ca9b0661 0x3d2e3a0878109b6 0x2c5411987d50561 0xd5c1a8899e8fab))) (q (q (w 0x3d363d1830c962b 0x22661868b111131 0x2c461778c8d1781 0x2682646c1ad123d) (w 0x186c53d45098a12 0x189c4894f4f94b2 0x1abc5e24f5191f2 0x2c7455b8a249ea7)) (q (w 0xee41fa8f529eab 0x2d8c77e4f53994a 0x3c00a883096c7 0x365c1474f578032) (w 0x3d6633c825e9b2f 0xebc1e186a91cdd 0x1aa63058c5a8787 0x2c345e04c5b90da)))) (q (q (q (w 0xf6c59c84231eb7 0x1b2e3658e6e9ebb 0x1b2a7afc1971211 0xf545a146cb8cf2) (w 0x3bb27b0c7710eda 0x18b46fb4407880e 0x3bb61bf8f4c9bef 0x38427a6c6b51789)) (q (w 0x164c2d94c499892 0x3d963c98ef29ec7 0x1d7a78ac7451e29 0x20146f84f678cfa) (w 0x12943374f699d92 0xf641db89208cdf 0x12cc4ed4f6b879e 0x3dbe0d880b69edb))) (q (q (w 0xebc3b18f150ecd 0x3d367a58f4c9e2b 0x1d7a7b8c36f0789 0x19bc2244f6d9eda) (w 0x3dce10e8f348cdf 0x19fe33f8efb1775 0x3bca13cc2790bc1 0x27e476c4bbb856a)) (q (w 0x2c6a4fcc3d907ba 0x17a4224468f8d1e 0x2c6e0e7830e8bd3 0x2df2779c197161d) (w 0x1ab45524efb9eb6 0xf6c4df83109eb7 0xe40474f7585e2 0x8de14c8236811f)))))))))) (q (q (q (q (q (q (w 0x2e92493c34b124d 0x1c6c6c04ba58c16 0x36063888db68e37 0x29d2249c7050925) (w 0x189c75f4a758356 0x3dde0d38bf09d7f 0x3132428c71d10a1 0x1c247334c4d8396)) (q (w 0x3a163828e849ccf 0x370a7bcc60d190d 0x1c6456e4dc38c2a 0x106e302841a95bb) (w 0x3b22551c7191545 0x1c8476f4ec98e42 0x2f9e3868be69dbf 0x375224dc7190935))) (q (q (w 0x1c2c2e94dd586aa 0x4c65d581308ba7 0x37725bac1b316e9 0x1c347774ddd8e1a) (w 0x2f8e3858be29ddf 0x2baa793c7211e4d 0x3be45b24aeb869e 0x2be61a58af896cb)) (q (w 0x197a3b0c64b0ec1 0x1c647aa465f8c96 0x1a3e326868e9eab 0x2e8264acef91929) (w 0x182c4394ba1840a 0x289638c8a2490e7 0x31227a3c60b1e8d 0x7540224c498c0a)))) (q (q (q (w 0x31de3088c76808b 0x3d827b4c71d1ed1 0x34d42544f618e32 0x16b638785ac8953) (w 0x3d1a5d0c7211741 0x1bcc5cd4f478e1e 0x1a346f889731196 0x18a430b8a6292e7)) (q (w 0x1d9c3a28f5894c7 0xebe1d78b9b8ec6 0x11262dcc5b0ff5 0x107a7accb1d0fba) (w 0x1bec1a34f7b902e 0x9b613686c29efb 0x31b616b8c6d0d35 0x5f234fc6d10d3d))) (q (q (w 0x74c18946d18266 0x3bee77d84229eff 0x3caa7c0c1a311dd 0x109a795c5a3081e) (w 0xdbc208484b9096 0x1dd27c1ceaf1e9a 0x3c5c2094f858d2a 0x3c5e45889888827)) (q (w 0x22c478b861f131d 0x3e1e2c485b69e2f 0x28827c4c6ff0681 0x29427c5c61f0c0e) (w 0x3e2e7c58a1f0c26 0x21427c6c0191251 0x18345104f8f81de 0x188c4d64f91944e))))) (q (q (q (q (w 0x1ca45144f9392fe 0x2c2443488989f2b 0x3e143f4489983aa 0x3e161c0838d1366) (w 0x204c18681db0375 0x2eec7c24f978e1e 0x35265848d489f0b 0x1e7c3e980430419)) (q (w 0x109c1c0838d051a 0x276a021c2c1161e 0x3654514420d8e86 0x8cc0918042851b) (w 0x226440c87d916d6 0x287c51182c103aa 0x17943948603144e 0x14ec514853b051a))) (q (q (w 0x10e29d8989134e 0x10c317853b1f29 0x3847364043993e 0xa3629d89dc8247) (w 0x3a645b5c53b1385 0x10e0218e6d851a 0x14827a9cf53158d 0xb3c13b4f998076)) (q (w 0x10c64f4277887a 0x1d044e08ab48087 0x7240e38342859f 0x108c5dd8426887b) (w 0x21c073815a9383 0x28605081809777 0x3d242204f9b8b26 0x14f40214f498876)))) (q (q (q (w 0x3e7614d825e8087 0x3e7e6e384cd0c01 0xf8445b8c6f1df5 0x38e671c8c9e98df) (w 0x274c7d0c6370e51 0x1fa2021c0431c72 0x11921c1c3830726 0x14f402143938962)) (q (w 0x38e61f08efa8087 0x55a7d1c2f30621 0x98c214415781c2 0x1dc21c6c38d061a) (w 0x12627d2c80b1196 0x14f464f449986b6 0xf640c78b1e9f4f 0x3e9c31b8f94963f))) (q (q (w 0x3a8a7d4c53b0a7a 0x14dc5ff4ea38e1e 0xd743968c9e97ff 0x3ea429e80430652) (w 0x344473d8f569f57 0x24ac0d68f870b7a 0x200c5168ebb07da 0x180c50f88991ea6)) (q (w 0x1ca472d898912ae 0x3e9c7d480430a76 0x269a021cbff1f56 0x10e0218fa98a76) (w 0x8ca7d5c53d1229 0x642264fad857e 0x11747d7c49d002a 0x114428f4fb188c6)))))) (q (q (q (q (w 0x540078bd90032 0x6cc7a44fb3893a 0x1e0038ed09e93 0x2ab61dd8aad0ec5) (w 0x27d2768c3bb1e91 0x187450f4f499cb6 0x3d227dacb37144e 0x3e9c0698f499b2a)) (q (w 0xbc46e440438086 0x3ede1e18b0a9b93 0x2c25e3c0fd178d 0x2d727dcc039006a) (w 0x234a7ddc3eb03f6 0x265a469c2c1058a 0x2f22469c8d31916 0xd1c3b1875f0606))) (q (q (w 0xb0c11843039efa 0x3ef604c80b09793 0x3efe44c8bdb113d 0x3f0644f8e970619) (w 0xc326b5c7eb1ad5 0x3f0e1198b3d967a 0x37fa7e2c305068d 0x2c7465149bf937e)) (q (w 0x3f1e28785189947 0x3f2617083550871 0x3f2e1aa81e1063d 0x3f3647780731451) (w 0x3f3e1268251082d 0xa61dc83f50051 0xfd633c82750dad 0x147a7e8c35b1759)))) (q (q (q (w 0x3c00a845101da 0x19f47d8849d0032 0x38646e585189fa7 0x354c7514fd58ebe) (w 0x1aa443887df0f46 0x1c3c30581d51e8e 0x3ec26a9c20105e2 0x3c266f48f090e86)) (q (w 0x3a260e58e8912cd 0x22727a3c01901d9 0x196c28f8fd788aa 0x3bfc3af4fd98df2) (w 0x3efc6ff86f90de6 0x1d8a77fc1d510d2 0x3bfc1bf87671fb2 0x3bfe434889901a6))) (q (q (w 0x13e47d9800f1e8d 0x10d42de8d111126 0x38f41864f478776 0x1784235851e9f7f) (w 0x17862c38e2088d7 0x3bfe3878b091dfd 0x17427ecc14f155d 0x174631181d708b2)) (q (w 0x38d25cdcca51735 0x1aac12f4fdb8802 0x1bdc3a281e3059a 0x38920f1c63b0ce2) (w 0x2cd87fe 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,402911604467305548626650698080924291088388),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(20,9408979020801700765858),(22,128450877253388956818538501),(23,7674638256168252850309),(27,68916557090809215412502669),(33,139103724535895),(34,7261835529744121302002566739337220),(36,108203214755541699262603271),(38,129659876868988179732037639),(45,126457663250575),(51,10920940922624901677063),(71,108313439338637),(74,389300641935207681905832873525591345864708),(75,1026920227353051177),(80,67103020796430335752716433),(81,68009715161149554038136982),(82,113260906021007),(93,314474553079777614694311190581),(94,126033542186047456325828627),(96,1491011),(102,100067639189659),(103,116010960257179),(104,968373436358566035),(145,1286291),(152,77075699505508196780597405),(154,837758051981418645),(155,2353039321721917269672125079879748),(156,14899929223),(157,140202162643094),(165,65892360838755939798630540),(166,62870636581021727692275848),(171,846764701547470995),(179,5760439563852157033776580529463316),(181,10551960984264655495182),(183,8228094621026117386380),(186,13134550210372281212969),(187,62871189992352237745176712),(189,68010268423848631332905102),(195,14020088513050473963580),(221,419247152002633912475140212974032112369668),(222,7121271975400382447766),(223,76775681939149551442460846),(224,8892344071652400947345),(225,139104395690157),(238,10773348923201055662084),(239,6004316231099598000573751083728900),(241,76473819441643715665666210),(249,810742502202318980),(250,1026915284316102788),(251,1026919682631049348),(257,139101979844796),(260,262460819745340580137078677510),(261,262474118076930293647676858374),(262,1139542662422683852),(273,819750800968704134),(274,1035923583082487942),(275,1035927981531652230),(277,7261394825205866787613916289900581),(282,10920940906132697063460),(283,126455716831369),(293,1806001728584532012),(297,118211594215559),(300,3456759802610970293228846919682433648594952196),(302,93998336402091954315771942),(303,102266259734690),(310,111225344864159680141066285),(312,126034501461787381667758092),(315,76471679389625041353441425),(316,8707894651363545030829),(324,5152348602384162128301071193669767),(326,12885614656),(327,1085473625552068770),(329,11437512780695877312527),(331,128452426897000134244352014),(343,14610298719827592028177),(344,14610330271413866733609),(345,314470018906806646047871598609),(356,277330607695589446404865884176),(357,8301904128514037399709),(358,9408911458012136743087),(359,17114833069),(363,860288145685758111),(364,76472859994754360032903313),(367,262463237744594295481530769412),(373,1080969475564830864),(374,13208364209366676987945),(380,8191322758107861598354),(381,14646976032994075500562),(385,626455695328330927007969018006),(387,123709018349713),(390,1387141674136010772),(394,14130714927699797540944),(396,71335183677961894706487477),(407,1396149973036613654),(408,1022574140041488761575365337126),(411,9187442420738211446838),(437,1035923583082487951),(438,126035017979635242799349786),(442,1080994217999245484),(444,1148524020133961878),(445,2393557084698662332589892580884502),(446,9408708773487305965734),(449,14905446628856040898589),(454,96725429056282854917668884),(457,125358352932996),(460,11363433064927097757716),(464,262462633392378466706752110620),(465,307041168638452088749129244700),(467,824248351939559476),(470,1139514621721690274),(471,1139543208554152093),(475,1148555359033999519),(481,77078356138405333248000157),(483,1135012671898681500),(485,1135011022027219100),(486,314474553079800153585719427120),(497,144295676237479092629783422816950273032236),(500,7261652348470038079608838326902822),(505,68009198625294442967613599),(506,9335137999663073304749),(510,108203214782563847118823494),(514,1148522920622260386),(515,1148522919883980959),(521,5152281742740121750094793346826382),(525,108505778346419773397311553),(528,4259940559476217273453168278638742062718500924),(530,14130498728526183006240),(535,309521886228262374873621823536),(542,101167352012950),(545,8523395679382683246727),(546,125356473065513),(547,13208440776058102145091),(548,111225344864159681416273961),(549,224307217989731),(550,887298196832829572),(551,896305396087570564),(552,950348591616016516),(553,626461136084909589234153734276),(555,107599010100150317097787465),(557,1459208065542299652),(562,125358017388676),(564,108203214796074095909396553),(565,584376917884746612275324223656),(568,12027664488512367419398),(572,117661570228358),(573,126457663250566),(576,1139536063272288388),(582,15053020595190753755202),(585,14020097521899533074524),(587,11363757363134139375652),(588,136904701386921),(589,14093884496543895789647),(590,119860593524899),(592,1459210814321369092),(596,3969690555134157295794631275832246199942234148),(597,703177750449056501326776868884),(608,13577312602189103489072),(613,18445188565120529758305334745335291919),(617,67103094659984316997820566),(623,594283460661206683532781674650),(626,277331515939669825596911108140),(627,1896033036785582088),(630,131947905556497),(632,71335183677961894102401192),(644,9335174030108284944436),(645,1787978535861379090),(676,262472305979617089645590052891),(678,126035128804232467466305562),(681,123709756276891),(682,9335137996365679403184),(694,119688342092277903713206338),(695,123709487841439),(696,89464348029149190027550728),(697,4685909879624235917343),(698,2576128491667288936085707345477676),(701,314474553079777614144354091056),(702,1720389),(705,981897982156128310),(726,89767428043307229095829545),(737,1121500773102297223),(739,9335137996365948010660),(744,107598678045244540498288645),(745,107599010140684363212816420),(748,1049447026616762533),(752,9408965510005369086171),(756,7464206540028564911541265600159783),(759,886400735277397600362601693191),(763,103366442524835),(804,14093884494345342033979),(807,13134604256868827963460),(809,17613609726801645310645872814238875652),(810,11806425149670295044137),(811,38387859407305049750503455),(812,14020088509751603486811),(815,279807395833728110513388732462),(821,13429734148748914294828),(822,13429788193594314162220),(823,33615920458638984961565922998374854480223581601833),(831,1139538264443338925),(834,1080994217999302828),(835,1135039063399170220),(836,76171219038349435975631020),(839,279808000370424893023302664236),(845,4503148070659668846165739286274198),(846,13503584177088541343790),(847,311994441502579288907440308268),(852,107598678076772488547999780),(858,1080995317645164718),(859,1144046262788145326),(860,1144045712428351662),(869,77078356138431724882682018),(872,67103463518288104782012566),(874,14020088509751603191861),(890,13245334269153927553118),(909,1720444884026613847),(917,136905372770488),(920,1761413),(926,14093884494344268242975),(927,262470492037476336092465086468),(933,1017933926738911410),(934,1144052860663316666),(937,933444573054567718107344601165),(944,309519165997544756919495245870),(946,945862663279831104665993199710),(953,1720444884026638398),(954,38387453479834795660148768),(964,1751936540138848260),(965,1396185707164516383),(966,1751958533056086060),(967,1787965337157812228),(968,69520245219352135872135336),(969,1823994134176776196),(970,3318039),(971,1842008532686258180),(972,7748447747163028619411),(973,126035128903311657187844116),(974,1117020816129425449),(975,1769972931565568044),(976,3514653),(977,3547445),(978,8412679136658873753686),(979,124826092160020613624643610),(980,17046683745),(981,3481873),(982,3547409),(983,14352044320389790793794),(984,262470492037476332793191841836),(987,3449113),(989,3514649),(990,3547417),(991,3350811),(992,3416349),(993,12349014088),(994,3547421),(995,3383583),(996,3514655),(997,3547423),(999,3252517),(1000,93096623248321160916934676),(1002,402913099930024543022337191212044221743110),(1005,3449129),(1006,3481897),(1007,3547433),(1008,14499618272979467206722),(1009,14942340130748496445506),(1010,1783483730447679532),(1011,126035018231867610875183154),(1012,1819512527466643500),(1013,1842030525603495980),(1014,136905372393641),(1015,11806353092076257116189),(1017,257522057164172478927826354196),(1019,86867257655319),(1020,11400650854583918886972),(1023,115154169283443240294711316),(1024,2548009),(1026,3137847),(1029,3547447),(1030,3252551),(1031,3318085),(1032,869298093987987519),(1033,11363649248705133256724),(1034,80273342496875),(1040,3547457),(1041,3318087),(1043,3318109),(1044,756685010740740136),(1045,75264081708555524902273188),(1047,1026900988382969956),(1048,80273342496840),(1049,9408857413717297979570),(1050,8486502191235264528518),(1051,11437661434118532382758),(1052,3449161),(1053,38388006967726499579748405),(1054,824256599484973119),(1055,864771401797632064),(1056,1135026966690889852),(1057,11437512783995016241190),(1058,1143994578694602878),(1059,1080944183911415920),(1060,963850593599782998),(1061,1544770410477125664),(1062,123709957595293),(1063,122060489285782),(1064,11437553318590417379350),(1065,819735405523927094),(1068,1035908187637710950),(1069,945865335302799494),(1071,1008886589873487968),(1073,810728206269186100),(1074,657604719426961424),(1076,3416421),(1077,3449189),(1078,3481957),(1079,140202833797270),(1081,292187098531873319065309487142),(1083,3449191),(1084,3481959),(1086,855784546662424726),(1090,38388006967746293204910118),(1092,126457663250599),(1095,2393604140929220610521119093817382),(1096,3481969),(1097,16980517083),(1099,124826092412252981700476978),(1100,126039851215756278637076500),(1101,299617157098853693286259228704),(1102,107598382910851808959569961),(1103,126034354072493372836585513),(1104,314473344264642967556124311583),(1107,3121529),(1108,77077323003645814291841183),(1111,1134992872366907445),(1112,125352446599209),(1114,15369216133),(1115,1441221704109490207),(1118,15790975927630359339028),(1120,3137845),(1121,419247152002633912475140212974033521770502),(1126,702640711069343772),(1128,68915560935102388437680265),(1129,1080956279209861169),(1134,1117012568181407864),(1141,2150158270771006118243477641109550),(1152,114852565098911132782436397),(1153,107598382910851807952838677),(1160,14093884498193834369118),(1165,13208413752811003355174),(1171,1040432131384615062),(1172,711649014467035166),(1179,4686036011203080994878),(1184,8301958157414907936913),(1186,15053034108739421585474),(1188,14093884489946423025695),(1190,108203546837467422882455593),(1193,4612194980714644938793),(1194,13208440776058035019846),(1196,111225787599526599590420497),(1198,11474446838078146199614),(1200,77078282130749907755303060),(1202,14020088513049668231213),(1204,126458266828947),(1206,11806479219254303899693),(1207,4464580473187998277652),(1209,2576158207669025284389225705693222),(1211,4685968444011913281567),(1213,4686036011203080773682),(1218,9371954918370355814558),(1219,136905104335045),(1226,11806479210458210877493),(1234,1148541615004549255),(1241,14905541226988472623148),(1247,250083535267882063511752671273),(1248,1000352269977598010409617891360),(1255,111225787599531549473415248),(1261,1139548160786202828),(1268,63477898215840277688793395428265082942),(1274,139104328908948),(1276,262474118335261271873208705030),(1278,299617156655956188533887336477),(1280,314473344264642967556929617951),(1281,9408663734191356371094),(1282,77075810226508334890238102),(1283,7748766872050815147554488925601854),(1284,299617157098853693286393544736),(1286,940942028867007175288410374204),(1288,1116972980930379896),(1289,108203399286036679835312166),(1290,1482899),(1292,9335174030110768922792),(1298,945894393560867997995703713830),(1307,108203214755541699262930991),(1315,71946858883413538964472055771764768809),(1322,299617157098894247123717963793),(1328,1148557008301383839),(1329,1080990361453142057),(1334,5172583969358076896419974768468118),(1336,440756830163169145189180882972),(1338,1148550411231420561),(1340,1148548761762848927),(1347,11806208974138932191261),(1348,139105000063037),(1349,828761848849604741),(1350,114852565098911131977130029),(1351,6936804533563372576901),(1352,14093884498194169839678),(1353,14093884498192558907423),(1354,139104932896916),(1355,1148536116574019782),(1356,3383639),(1357,3383607),(1358,11474446839726003904543),(1359,3416445),(1360,421971238626495623837783361260723659489286),(1361,14093884498193834369086),(1362,140203706269907),(1363,77078356052838589796892830),(1364,11437535333329435811862),(1365,115463853326544816277217311),(1366,139101174210708),(1367,16980476052),(1368,11437512784544503603222),(1369,1013431975908991133),(1370,17114833132),(1371,3383679),(1372,3137917),(1373,56826191963905616159858828),(1374,3121521),(1375,2535603292889062664220725840937040),(1376,11363716799950764785693),(1377,9297884160865784561694),(1378,1724945185656176744),(1379,17114833084),(1380,9150310206077084893214),(1381,3121473),(1382,12950091770787864870978),(1383,140202833617055),(1384,6641503475754548494366),(1385,1441221704109391903),(1386,2548021),(1387,9408668240540568117398),(1388,8597047495454515265576),(1389,3137895),(1390,38388006967746293205024816),(1391,1013428127752511638),(1392,136904701288617),(1393,14093884496543291547703),(1394,11437512780696078565398),(1395,2535603293493525574025291447631910),(1396,2629943),(1397,9334921796641772290208),(1398,869298094524981415),(1399,11363739315200122454036),(1400,3023207),(1401,139104396026044),(1402,103366442524819),(1403,896315842521899142),(1404,631407152995754114171500994708),(1405,139104999710901),(1406,8855473082259450224692),(1407,1761428),(1408,1144014365272825887),(1409,16980025501),(1410,2150190453584585897409895756611588),(1411,105015844151461),(1412,3416373),(1413,139104395829436),(1414,3137857),(1415,279804976653788186213557207060),(1416,115459204999266211096936499),(1417,3449209),(1418,1121502422502916148),(1419,1026907584580100126),(1420,125352446664809),(1421,93091568025196665124528169),(1422,3383655),(1423,3210026235790281318431),(1424,8191322743814277611670),(1425,107900983300638041969311782),(1426,8523395679379461947524),(1427,2576175540341064627155385100779568),(1428,314474553079777614144353992736),(1429,14020097521899197530172),(1430,4612235510911798231069),(1431,314474553374993101358482817084),(1432,309521886338902304169849552916),(1433,136904701436071),(1434,14899929238),(1435,1080989261941514281),(1436,38385793119740276106379296),(1437,314474553190408538990710325280),(1438,1337602078234935316),(1439,257511175503540295367743766536),(1440,16980476100),(1441,314470321470415540720478142508),(1442,13540387581146570522690),(1443,2271904730338006202848682145497134),(1444,140204713033950),(1445,38387896201690914952200230),(1446,7261870196599025378302320429162534),(1447,11363716799950899028004),(1448,10957874945921974403120),(1449,15385147574505182167100),(1450,63145550647122476797166260155119534116),(1451,828762948898160788),(1452,1139531116677685405),(1453,11806488200064608370720),(1454,11437512784544503603238),(1455,62871706505693199774892168),(1456,11437553318590417379366),(1457,76471679394125893476884642),(1458,6789226077373397647508),(1459,1126024165750956215),(1460,125358420099204),(1461,12214526006),(1462,75262642858011976906588310),(1463,1139534965237235890),(1464,14020097521899197399100),(1465,107598124629397786098835497),(1466,72846082535910472508784797),(1467,8855464076159572877366),(1468,314474552304843223513463832608),(1469,287221736446443471758726299680),(1470,287221736446443471758726266900),(1471,72846562326915467196104877),(1472,1085498367650955437),(1473,1040449725516660871),(1474,1148555905367113890),(1475,11843372712352948256828),(1476,37783433354935644281241632),(1477,1148541613997547665),(1478,1144046262788145329),(1479,1026920778719633462),(1480,111225861386506744799698991),(1481,1080989263283986504),(1482,114852565098911131373248581),(1483,1040449725516734599),(1484,846777897297813668),(1485,1139543209829318818),(1486,626473528865958842726360621218),(1487,1121496924677243028),(1488,108210298305266000844955695),(1489,1040423327975784488),(1490,13134545706772720951337),(1491,108202698242201285109932073),(1492,869298644079460514),(1493,851279847053607069),(1494,136904567095465),(1495,1121499673590669445),(1496,828761849185280148),(1497,11437553318590417354790),(1498,79172421296209),(1499,1121499673590669476),(1500,1121500773102297238),(1501,846764701413154949),(1502,1873533183140954144),(1503,105563586043937),(1504,1720444882952634419),(1505,11437373174605322436639),(1506,140204713033918),(1507,100066162040855),(1508,89464680084040121072099336),(1509,1720341),(1510,1044961022799282309),(1511,9408965508355497320607),(1512,89464237222577360865640456),(1513,62870636653085369849487502),(1514,14020088509750529458227),(1515,111225344864159680946511889),(1516,1026940575633998021),(1517,14093426709),(1518,10920927395334150496294),(1519,137454121574547),(1520,1148548761762881695),(1521,14020088513050473963612),(1522,124258908332187),(1523,14020088513050473570349),(1524,11806208974137992675345),(1525,11474397264393022095380),(1526,19647332212727234408218646),(1527,136904768413877),(1528,1013428127618302111),(1529,139652339056713),(1530,123709487833238),(1531,1044961022799618212),(1532,1212485),(1533,1013428127551512736),(1534,2353026940507877404979661744947236),(1535,1835095),(1536,15034138720),(1537,14430011540),(1538,1441220604597764125),(1539,3137893),(1540,1441240395807178812),(1541,14093884498192089227295),(1542,810733703222796349),(1543,138553766912117),(1544,10920940906132697063462),(1545,10920981438529343397926),(1546,14093884496544566927454),(1547,886403456061535570322036416582),(1548,314470926191642825358326612016),(1549,2576175540341064627155384631164976),(1550,72844901921771755551326367),(1551,1144019871287582878),(1552,1823994134915096582),(1553,117658348609669),(1554,6936754982421794029713),(1555,631419243840446821342454792354),(1556,2535581006341135292622127065735221),(1557,13171538285660035973180),(1558,1013428127752904902),(1559,118210789040275),(1560,14430027926),(1561,9150553435095270719608),(1562,9408965501208202059959),(1563,1144050653183565944),(1564,262472305979671133941301526556),(1565,9664012297),(1566,68009198625294443101831325),(1567,60150848751903525773131908),(1568,1144046262788087982),(1569,11438129865658947002390),(1570,8781695141208258961583),(1571,132506252460239),(1572,287236245327382478658266857508),(1573,9150409306713055330424),(1574,1139536611148849264),(1575,1085491220154278048),(1576,1085491219684516000),(1577,123709756727456),(1578,136904701681848),(1579,136905372786872),(1580,8523251547150365376687),(1581,93393799696300595745202212),(1582,126451958226985),(1583,1139548160853319868),(1584,1044962122310688903),(1585,2576175539736601708340870654853168),(1586,1022418282630906004),(1587,1148541614467629206),(1588,869295893890195517),(1589,8523224525002509566087),(1590,4503148070054836992469201363058833),(1591,2576098778687682718925865588350996),(1592,9371810785588952809630),(1593,9298023808193663434908),(1594,8449437547608159715461),(1595,7727890247903576009709022910128169),(1596,1076461478293684399),(1597,828762948898250902),(1598,1085498366040080493),(1599,108203214782563847118823462),(1600,10920940892388331913233),(1601,1148541614467727510),(1602,828762946816958503),(1603,111225861386506744800010288),(1604,1148555358832672879),(1605,1080943079768596521),(1606,8301904120267162320926),(1607,140203907621071),(1608,77075810226509984157679766),(1609,6936718953624775065733),(1610,76773873924016205959708820),(1611,16711688373),(1612,9408924972108614082722),(1613,9298239956233342033961),(1614,6494006103054195196039),(1615,16643981399),(1616,1080943080238358569),(1617,1022569606016082725675769102377),(1618,1139516821281816738),(1619,1071984270167023814),(1620,8855301925678172479529),(1621,1139548160316448965),(1622,14093884498194169970750),(1623,9297978754048064987190),(1624,9408924967160610390178),(1625,1134992872836702269),(1626,819741998432395327),(1627,131949516365865),(1628,8892199939423304261792),(1629,1130533264211607716),(1630,104465954168995),(1631,9408839372378203242655),(1632,14093884498192089202719),(1633,14093884496544566927422),(1634,14094316844858177691710),(1635,9335178533161177743570),(1636,1148557009308385490),(1637,34156139369260885760835601),(1638,16643981409),(1639,846777897163571333),(1640,564557484216872355952596328596),(1641,126035128867289459990429732),(1642,140204712902846),(1643,9335079428127295185064),(1644,1787965339640979460),(1645,855785096552554662),(1646,99515802632220),(1647,138003139313814),(1648,13208332683068297371689),(1649,11806425149670160670752),(1650,1657386792460812336),(1651,139104395632813),(1652,7121262956098378498064),(1653,1396180759832092691),(1654,7932969247590541836447),(1655,1117018059497611305),(1656,139650191532151),(1657,869298094457921700),(1658,1148557007630377119),(1659,1139543212782297220),(1660,886400735277397602011667947561),(1661,131956697145449),(1662,14094344349),(1663,14094344325),(1664,74961333834901890245099640),(1665,136353804632183),(1666,2031713),(1667,981897982156210240),(1668,2576128490155799620174094440783916),(1669,9408965504507206557855),(1670,869299193969549462),(1671,14093884491595489198127),(1672,15101190304),(1673,9408852905719624155286),(1674,11437512784544503578655),(1675,1135039063399170237),(1676,115758115495227372037423126),(1677,107599010140684363347304516),(1678,16712081577),(1679,1711506404651393084),(1680,14020097521898996146236),(1681,8412661156899544367261),(1682,1711436585663029340),(1683,14429888669),(1684,14020088509750529458235),(1685,9150553421901131186296),(1686,14093884496544902029359),(1687,74960485212607560323203220),(1688,14020088509751603200059),(1689,122060220588191),(1690,13134604256868827963428),(1691,14094316844858177626215),(1692,940931148534666665823371108384),(1693,14020088509750529499195),(1694,108203214755541699464142895),(1695,299617157098871729127997325380),(1696,9408924972660920287408),(1697,107598678076773038438522948),(1698,1085491220154261664),(1699,1139516820879220900),(1700,126034501659974902867107860),(1701,11806488233050628382752),(1702,72845455265533976401526924),(1703,11806479192865621934111),(1704,8523251546600273993878),(1705,3984960646211910934569),(1706,1040455223410417811),(1707,10920940921525859852293),(1708,11437553330685045162015),(1709,9297974246605583335548),(1710,10367538570177045381128),(1711,7932955736241568268447),(1712,118207567093831),(1713,107598678058756990325727277),(1714,14093884494345342009403),(1715,11437512780695877238815),(1716,2271899778577775274351287710793772),(1717,277332120402588641210264829996),(1718,8892375605650314944687),(1719,981902380337037398),(1720,292173496603584993957834391574),(1721,1148548762098712766),(1722,74961592138865116760277112),(1723,1724914395572043808),(1724,7261734054629726838555180886933542),(1725,13245293703768039637030),(1726,15237582613718174720022),(1727,15436906723),(1728,14093884498194371297374),(1729,1013431975908991121),(1730,2056388),(1731,1148548761762930847),(1732,15237582629114894598206),(1733,89464348038150891455676424),(1734,309521886338974364513270726688),(1735,16711606453),(1736,1013429776952729733),(1737,314474553190408538990576066592),(1738,16712081639),(1739,76473450452699253461885090),(1740,1855518784765689888),(1741,15235317908),(1742,14093884496544365264951),(1743,21104030026474001425656910898503426065),(1744,1761301),(1745,1004420922859913246),(1746,255035295425001063863829135382),(1747,31133566412661804285370376),(1748,1932061833804546056),(1749,1400637077774827528),(1750,519965948627358777820506669064),(1751,2109625634075198725154377962881032),(1752,9408965509455546138830),(1753,2535605765745535260714062871642156),(1754,38387195256937462955900969),(1755,14093884498194169970782),(1756,7564011834922329342097),(1757,140204713058509),(1758,6789217068525882196125),(1759,14362091606),(1760,421967749342159459622661963987299036446724),(1761,89464975227449398050234376),(1762,963857187447693335),(1763,1144046262788169902),(1764,11437512786193771044895),(1765,130307430326404),(1766,12027664488512367419431),(1767,11437445232199360462895),(1768,11275083816),(1769,108203214755541699263078479),(1770,7121294493398921978018),(1771,1396151622304055327),(1772,8560329705974331129990),(1773,2150190453584401461496005454520324),(1774,14020088513050138124341),(1775,131407076188294),(1776,131407277514886),(1777,1144052860663316671),(1778,2576175539736601708340871393149008),(1779,11437553347727475515423),(1780,139105000104165),(1781,7708197100478707247403394881036341),(1782,1035946125889290374),(1783,11275280424),(1784,14093884491596093440062),(1785,68915560935102388437680260),(1786,8892375604550803300525),(1787,1085497268072390820),(1788,6198813155830516449320),(1789,52896666541324006669254792),(1790,815243901531111464),(1791,11363649245956354228265),(1792,140204712665245),(1793,1008926177124515936),(1794,314473646385435442613838397520),(1795,1761476),(1796,1035925232349929606),(1797,2576168112700718207387145928687654),(1798,8449437547608159789189),(1799,118210789040263),(1800,107598678099293235598630948),(1801,262470492037476332790507159556),(1802,3088695),(1803,4612194980714980483113),(1804,1720453),(1805,122060489285767),(1806,4464643552723396763715),(1807,1085491220153893009),(1808,1148555360108077278),(1809,59488916131983744046680402108340305926),(1811,1148550411231813822),(1812,1121496924677243037),(1813,1396180210076278806),(1814,9932816456),(1815,139104060186781),(1816,139104999710877),(1817,1148548761964232863),(1818,1148550410023714975),(1819,9408979014204631015586),(1820,2576153250165031459983562205552660),(1821,1013431975841890449),(1822,2924853),(1823,118211594543254),(1824,115758927359171785233547332),(1825,11437512784544503603231),(1826,15348159470078624301064),(1827,99516138307731),(1828,11806208975237504303121),(1829,13245334237813953413158),(1830,14093884498192558989367),(1831,11363757332347545362452),(1832,93091568047714663261249556),(1833,1139534415481462938),(1834,8191210140627843072015),(1835,1080990362527146057),(1836,14899929286),(1837,16711999717),(1838,1148550411030487230),(1839,138003609215111),(1840,122060220809351),(1841,1441187619047702557),(1842,1441220604597878813),(1843,11363739317949035880468),(1844,262463237744553761983627837444),(1845,140202833797328),(1846,136895036653622),(1847,9408979019151762096290),(1848,1139548157497426082),(1849,11806488200064943972400),(1850,1148541614736162970),(1851,67103316034428948330987652),(1852,123709488226502),(1853,16980254925),(1854,1693419988264484965),(1855,519969877746984525451743346720),(1856,89767096033440752204529702),(1857,886403455877045606638934573094),(1858,13872514559911377379369),(1859,2535600817613557656686692804059165),(1860,1148554810351706214),(1861,89464680084053315413131272),(1862,108203214782563847118413862),(1863,15435874401),(1864,950360688592978068),(1865,8412679160296561352741),(1866,16845930644),(1867,565269),(1868,16711688375),(1869,981897982156111924),(1870,15301640289),(1871,8377402724799867251619418779992086),(1872,122060220588179),(1873,11363649242107862130708),(1874,8560118009301034123397),(1875,16980476083),(1876,67103316016394208050987140),(1877,111225344864161882050388047),(1878,933445177517486532621052477519),(1879,864795044384989340),(1880,77078245444448234050519202),(1881,11474167580812160262173),(1882,292173496529775496914805170198),(1883,115461875736709),(1884,93091014645392451370721300),(1885,1396163717401862197),(1886,14020088509751603241019),(1887,13577348635934729969705),(1888,8560329705973257527431),(1889,89464348029142593159110664),(1890,1071984270166999175),(1891,7121271975400583823510),(1892,11437445230550093045801),(1893,11437445230550092947487),(1894,2576123542324171682469133957726216),(1895,4259615217133407037068699517697311712884391967),(1896,9335065917328412917917),(1897,11363487112520941248532),(1898,1148522920622260288),(1899,126458737123534),(1900,14610298723676822274079),(1901,15089733919010300411908),(1902,1148555358832697527),(1903,108202919607636518030991401),(1904,9335183037310225391812),(1905,1085497268072390852),(1906,111225344855152482161532969),(1907,1035947774888738918),(1908,981897982156013608),(1909,76773578771606326192816276),(1910,1950162546057314324),(1911,14020088505352482988085),(1912,11363748355934951743524),(1913,279804976653788186213557182484),(1914,6198808639032118452264),(1915,940927521757207821935511511076),(1916,101167217795220),(1917,2576153250165031468994611160285204),(1918,869299743725289634),(1919,15385724025360873857065),(1920,869295345544487036),(1921,4888516330822665503396764843049092),(1922,8264965591174996852832),(1923,115457101795695841719599151),(1924,1139543212245500073),(1925,13614260143428863828028),(1926,8892375605650314879142),(1927,9150598490336890331256),(1928,132506251952273),(1929,77078356133923176915927199),(1930,1139536611484385437),(1931,125355600846953),(1932,103370499912668569754288150),(1933,3023169),(1934,1044962122310926447),(1935,7748791630851748451635522859499567),(1936,15348222528170928521238),(1937,111225344864161882049978405),(1938,14093884494345342009395),(1939,108203030288100962167349295),(1940,13577312604388730724400),(1941,1148555357825917087),(1942,9408956494009484279928),(1943,9408915964910768808070),(1944,1121524411662123080),(1945,2150098845719631791801134055735300),(1946,6752310067929776644246),(1947,132506252320928),(1948,126456051982423),(1949,140202833338525),(1950,1121524411662205030),(1951,13245334264205454065726),(1952,51181200588555842052574401777100816388),(1953,115457101755155197461012511),(1954,16711606441),(1955,626470506071762914150003974324),(1956,139104932913300),(1957,140204712779966),(1958,9408979020254427988142),(1959,9150666049822886010953),(1960,8855193845888011018268),(1961,1148557008704118946),(1962,124826276857169123925016614),(1963,119860593524808),(1964,8621046651157975999391358970568708),(1965,1148544913472381135),(1966,38386863053417298511839264),(1967,1008892084880941089),(1968,63473212966837899587181743815665393708),(1969,123709018464415),(1970,2150098845719558045365482201071620),(1971,139105000005837),(1972,314470925933343354736255344681),(1973,631424986201115371362553618484),(1974,1139548160786202833),(1975,68009751991577410062631048),(1976,7084410015749225414812),(1977,8523220018653901873302),(1978,314471831225602389870454898708),(1979,1013428127618293917),(1980,111225861422538290866479152),(1981,15200409884801336999968),(1982,1130507972356915350),(1983,93091567993669817861308421),(1984,9150310227521655734288),(1985,42374274409554656497437486531816439964),(1986,8194407950801318875095517702299680),(1987,123709756276895),(1988,1022421581367271574),(1989,126459139006569),(1990,65894058146376852752597022),(1991,11437661439067005837365),(1992,1080990362527146056),(1993,8412526037910505988148),(1994,15570239560),(1995,51177428023221085793878941840464576518),(1996,13154689157),(1997,68009715161141307633746065),(1998,860289795288826018),(1999,628946084029563747881694118054),(2000,16711999657),(2001,11363716799951167463444),(2002,11474446838078146068542),(2003,2031703),(2004,12080308276),(2005,136349911539740),(2006,89464347867006408698503176),(2007,981897982156251268),(2008,125908712800453),(2009,1026940575633997972),(2010,131956697014313),(2011,77078356138414129341022365),(2012,7674732831760427630725),(2013,93696437024583479422476329),(2014,62870046294216368882516103),(2015,1607818055877165076),(2016,1032535083889495139595179073572),(2017,257509664014224383754369138696),(2018,855784545655636115),(2019,1794244),(2020,8892199942722308972713),(2021,7121289988699581685929),(2022,136349106503689),(2023,1144019320927789214),(2024,136904567169193),(2025,76473302878760408888803484),(2026,139104999997650),(2027,107601666449312979251273769),(2028,1139540460781707421),(2029,1148550410023739551)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2739506,get4 s2739506 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2739506 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3eca1ffc0db1ccd 0x1aae4498aaf0cee 0x3c225b4ce1916d1 0x1acc16641e383c6) (w 0x87c23a8600859b 0x395c7c844758d62 0x79c37d831e8d63 0x38961da835515f6)) (q (w 0x1d9a72bc0bf01d9 0x1bec1da8fcb0d0a 0x2fac75d49db93b6 0x286437b831897d7) (w 0x19c46f4872b15e6 0xdfc7bd43198c72 0x1be45b4472b9536 0x1d9c3b186771e13))) (q (q (w 0x10d42de4f479e8e 0x3e463b18f6d1ef7 0x146473d8f7b0405 0x3d1c7c886f916d2) (w 0x1d8c6e58d849e8f 0xc6c0758f7b8ece 0x1b2e3658ab49f23 0x1fec22a886d1749)) (q (w 0x1ae436b4fdd8a32 0x3f8629d89889fbf 0xafc46d88e91609 0x8cc11782f305ea) (w 0x1e8c61d830f0ae2 0xdfc26e88710166 0x1aa400e80350072 0x1b3c6e587630b66)))) (q (q (q (w 0x148437c84f30cb6 0x1ca428d86ab155e 0x3bfc3ec81d50e1e 0x1be47768762861f) (w 0x19dc3548b6910e2 0x236e0ea870f0cb6 0xdfc37c8fdd0619 0x34c46d87670ebe)) (q (w 0xc3e7f081d5061e 0xc3c46dc53b1441 0x30ec119430f9b2a 0x13cc7b148e99916) (w 0xd426e80b29ddb 0x372c04785b3036e 0x13cc6888eed0d9e 0x339c3558aaf0a42))) (q (q (w 0x3db473d8f088d57 0x1d0c6558fc69dff 0x1d8c2ea8d849957 0x3f4c5a04f638ece) (w 0x12742284b419f62 0x1be47b380151edb 0x2d0428c8123116a 0x3d8c3944b419f62)) (q (w 0x289c3088a209fa7 0x183c4c84a6394c6 0x3f7653189971312 0x391616180711c89) (w 0x3f8e26e80b3036d 0x3f9627985930b75 0x3eb27f3c2ad084d 0xf7c7f34fad80ea))))) (q (q (q (q (w 0xee41da84f09fcf 0x19c46f48af30dee 0x3fa6169825e89e3 0xf6c4e38f05068d) (w 0x9d41734feb879e 0x36166c287629fdb 0x251a408c2ab1021 0xdc0ad45f78bee)) (q (w 0x3afc53540379a46 0x322664486c29d7f 0x3f2238dc68d0e35 0x351a5b1c3b516c6) (w 0xac2e64fc983ce 0xe0e3c983828057 0x11aa7f7c2bf11bd 0x32344c1427984f2))) (q (q (w 0x323607e885088d7 0x282a7f8c109068d 0x78c6f44447888e 0x32020f1c6bb189a) (w 0x8847f84a0b8586 0x85c1a58cda989b 0x336e29b8a1c9903 0xb1e163878d0fe1)) (q (w 0x1ca44ee830f0c81 0x2624396860b1e8e 0x14ec5148a21143e 0xc3e7d48bff0a7a) (w 0x3e444fa86ab0e51 0x2c0c7d3872d192e 0x2ef2187cbff061e 0x3e4402146ab913e)))) (q (q (q (w 0xc3e187872d1e92 0x1a123f8cf9113e9 0xc3c7d346858406 0x17e426b86b4861f) (w 0x1be47be85330546 0x97a35ac7830f0a 0x1d246b685fb16fe 0x32643c086f70e8e)) (q (w 0x36323a4c3fb0d42 0x3ac63a4b7f8722 0x31d62a18a22977b 0x288c29f886f1489) (w 0x1e0c19c872c9933 0x29bc2c68e190df2 0x43c083881518ea 0x14fc5114c999932))) (q (q (w 0x273464c8f49948a 0x377264cca77146a 0x75469a886d1176 0x34d638586510c96) (w 0x1c9a7f8c8890689 0x31d453748a7914e 0xf3c2b587729fe7 0x329a590c3451642)) (q (w 0x386440a4ca78d46 0x16da40ac50d0272 0x3a8440a4ff58366 0x294a40ac9cd146a) (w 0x231453588991432 0x1dd46d087730582 0x264c4d8818f07c2 0xd4c1a689e70c06)))))) (q (q (q (q (q (w 0x19343968e990e52 0x294a535cc7514de 0x26c44c989e71a6a 0x3d1474c8fb10c06) (w 0x143428c87291b1e 0x63c1f08b7e9327 0x29ac4c98a7296ff 0x162c2c289351fe6)) (q (w 0x326440a856b0b1e 0x20567a489cd146a 0x3772329c1fb0ca5 0x2adc45f876f0d7e) (w 0xc447ba87f50f46 0x1c7439a870d05e2 0x164c26985b48d7f 0x7342df85dc89a7))) (q (q (w 0x1f7443c822d0bda 0x14bc2cf847a926b 0x187436149938a5a 0x336419a4a6b8cba) (w 0xbc406b80dd0ca6 0xfac1028e0a94e7 0x1841114c758e3a 0x379a64cc5fd0bf6)) (q (w 0xe941474d358e3a 0xe9665c8c1d07e6 0x124424a88930a05 0xfce2db81ab0b66) (w 0x277a60ec38f1401 0xdc409a4de78a7a 0x1d0c287851b0ab2 0xfcc2db87430ec6)))) (q (q (q (w 0x7240e58702826b 0x67c0c788ce86e3 0x24940c688d887e7 0x1841a3455987e6) (w 0x233e1dc876680c3 0x161409a46798cf2 0x8fc2eb81f69c17 0x161c76e41f7848a)) (q (w 0x3b763968a3a8baf 0x286a7a4ce991f4d 0x3fce51d8f758a86 0x3dd27fbce0b06a2) (w 0x382c7fb8edd1c16 0x2bb419f4edd9e92 0x3bf421c8d9705d2 0x351c17e83b503da))) (q (q (w 0x1d3c780834905b2 0x381a174c34919ae 0x41c76383b90902 0x2e6a1dcc3050016) (w 0x3bc51c81f9037a 0x1f640928a0b045e 0x36c0ca88990f6a 0x28ec48381bd8c42)) (q (w 0x3a4c74c80711da2 0x26a44c588e11462 0xb641748f490772 0x1cc4076851a8773) (w 0x1c40de4aed8a1a 0x28c451d89071d26 0x2bb44d4898b11c2 0xb641dc8e991da2))))) (q (q (q (q (w 0x12720dec2e91e92 0xeec0d982031a22 0x5c4ad8e0715da 0x2f44142823285b3) (w 0x6f21dcc1d500ee 0x3d2417482d91e8e 0x162c5a041bd9dba 0x28ec28687311aea)) (q (w 0x39647508e7699af 0x14343988b410b16 0x3a647ba8cd69a8f 0xb640de8edd1a8e) (w 0x6f67a48edd05d2 0x335c16c8d471ee9 0x6f47a48edd1f92 0x3d247f942e99d32))) (q (q (w 0x80c4ed4cd79d32 0x1d3c78083b516c6 0x10b4101801893b7 0x41c75083410b16) (w 0xb2c5758aed060a 0x335c70389db05b2 0xd3c7a48edd05d2 0x1f412241bd837a)) (q (w 0xfbc78342cb9d4a 0x133400a847a85d3 0x12742268e06885b 0x13ec6c880150032) (w 0x2bae2c58e3a93b7 0x4425b1ccdf0ebd 0x1b7c3ae4cd78012 0x11cc2fd47598eb2)))) (q (q (q (w 0x41c2264cdf8d5a 0xe741ff4d97821e 0x108c5748e2a87ff 0x335273bc3db1676) (w 0x8ac2e74ea58b1a 0x2314463886910ee 0x1704488868d079a 0x1462115c65d0e16)) (q (w 0xe6c58d4ec79f62 0x1ccc662852c9637 0x18d45ce4cc58df2 0x3b46380851a973b) (w 0x31960f88c651799 0x8b425182690f61 0xb041d044a38d92 0x128c15d87b10ac6))) (q (q (w 0x113c228852a8947 0x2bac4ed85bc9dbb 0xf6c39a842e9e03 0x3f2631588309e93) (w 0x1b7c6c4cd89102d 0xe3c2b94ff78846 0x15ce1c885729ff3 0x3fee39c87370ec1)) (q (w 0x15ea7fec68f0d81 0x2fc0894fff8582 0x2fa60cf8be88227 0x262a5f5c2f117d5) (w 0x34c46d95001812e 0x36ce3388df69a63 0x1dba559c4fb1565 0x1c1439a8711158a))))))) (q (q (q (q (q (q (w 0x71c0098dd8a007 0x12b461c4dd98396 0x2b365668580a00b 0x1272803c2c11e91) (w 0x1a5c566449d8a26 0x402e1ec8b7ca013 0x17c2806c4c50f61 0x403e390820708da)) (q (w 0x1a9c808c47b0a65 0x404e3c187850df2 0x8aa80ac4cd08f5 0x7145fb422b8c16) (w 0x2fde2ee86870396 0x1804239849d08a5 0x71c009800d002e 0x3a41e444538396))) (q (q (w 0xc8a1e4c5f70646 0x71400981c919ba 0x214c6af891c893b 0x72400b83db07c2) (w 0xf3c0e38013001a 0x7141278bf68bef 0xe744a94bf78396 0x405e66e83249abf)) (q (w 0x37846c35019928e 0x5c59a852b0222 0x1d326c3c50d0026 0x96c76b8371092a) (w 0xf946b2501b8a1a 0x25de3468976a03b 0x17aa80fc53f12ad 0x1fea6e6c5ed1b9a)))) (q (q (q (w 0x3d6617887f51eb2 0xe2406e80d71cd1 0x2d3c7518b1b03fe 0x1f7c3d183b917a2) (w 0x1c3c0ea896b12a2 0x21220ffc2f100ee 0x227422a853b1c0e 0x25e432e81ff10e2)) (q (w 0x186c80f895f1e8e 0xd6c414835110a6 0x20c4396835710c6 0x4c00b800d105e) (w 0x406c2c2874c83ff 0xee6286837104b6 0x1ca474c858d1b0d 0xee470582d8913b))) (q (q (w 0x21243968357113a 0x407c4af8e5b0a76 0x4c00681ff1062 0x6b45f841ff802e) (w 0x361e1f68f68913b 0x14b420881710b6d 0x16343c28d8f154a 0x405a208c25b04aa)) (q (w 0x7140e4837f072e 0x4c0068017107e 0x25f42fb8735085e 0x257c70b89470822) (w 0x7fc41f82c1203e 0x1046009800d002e 0x10be101814f0b79 0x381c3f88eff01da))))) (q (q (q (q (w 0x25e4396845315fe 0x18dc4148de10822 0x257c72d882f0e52 0x3400b86bb203e) (w 0x39e435b44118026 0x5c4789445384aa 0x16346338339154e 0x96c39684531d4a)) (q (w 0x71c0e586011cb6 0x16f42c68dc688a7 0x69c47b4dc78b6e 0x10a41ec8397123a) (w 0x214c6e38183084e 0x257c12a86bb1b1e 0x208470b8947203e 0xb043458a6b112a))) (q (q (w 0x4c0068017107e 0x1804229897903fe 0x1ca431b88290822 0x71c35d8e5b105e) (w 0x7fc80f895f0396 0x72e009800d002e 0x256c208c53b1061 0x3400b81cb08a7)) (q (w 0x93c1e441cb8026 0x251c12d81c50392 0x23de32087288793 0x72c35d83c906b2) (w 0xf2618485c903fe 0x1a3439a8f0b0d85 0x256a6e3c65d0c0a 0xdc42868e798a76)))) (q (q (q (w 0x5c009800d1062 0xc4474b8d4286e3 0x22fc45c87a310d6 0xbc41b88733030e) (w 0x1814396835310a6 0x1c2c32e81cb10b2 0x20fc70b89430722 0x4c006801703fe)) (q (w 0x5c4bc83c910c6 0x40621b8c013001a 0x7241bf8391072e 0x21221e4c1c50026) (w 0x3400b853b15fe 0x3400b88310026 0x1f6c6084e978026 0x10a4429881b0402))) (q (q (w 0x6c07681971b1e 0x6e009800d002e 0xc3460881d31bb5 0x2c243ed8ed30622) (w 0x63c21488191036 0x218c79d870d1252 0x3a5c069801b01d2 0x72c42c896b12a2)) (q (w 0x20a416086031062 0x257c35d8bf70c7a 0xdc44b183c9203e 0x5c0ff883f12f2) (w 0x39e200dc013001a 0x257c418801b0772 0x3400b81cb203e 0x53c688401b8026)))))) (q (q (q (q (q (w 0x32ac54a8b41078a 0xd3439486411ec6 0x2a5418d8fd286e3 0x18f439443c98fe2) (w 0x16f40a78f7a8fe3 0x21664fa8eff01da 0x21643f8837106b9 0x5c12786bb0792)) (q (w 0x72c0ff825b001a 0x407c4af801b0e5a 0x72e3428d848037 0x7fe50885431061) (w 0x4c00b800d0036 0xb140cf84288037 0xdc62c78d32849f 0x400a1e4c10d18d9))) (q (q (w 0x35c2342c60d0d1a 0x17324a8c2f10722 0x150c508496388fa 0x1144226851892d7) (w 0x20346e64bf78036 0x39e61ad872c9a67 0x54a74bc58d0a55 0x76477841538112)) (q (w 0x3a963878be70736 0xe2c1cf8f1f0f61 0x28421c5c5630aba 0x162c7304ef18a72) (w 0x3c4e2c28e609e17 0x11cc38185570031 0xe7c3aa4f1f8b8a 0xc1a1cfc7eb0ec2)))) (q (q (q (w 0x2af4362430789fe 0xdf2362c65d17c6 0xbf41a4837900ba 0x3ab41c5818686f3) (w 0x2a7c32e87350926 0x22444518ab7114a 0x2a7c3ac438b9156 0x2b2c6714abd9032)) (q (w 0xe5c0cb87591ec7 0x2a7c5ea8dfe9ed3 0x2a7c77b4bd59612 0x2a544fa4dff9612) (w 0x3dee29f8a4e9def 0x28b2653c473194d 0x9f40df50178a76 0x2ff20dfc24d04e6))) (q (q (w 0x2b9213ec2010b82 0x2ff607e8ae58402 0x3e6280cc7a9149d 0x19cc2ed4f99807e) (w 0x407e2cc884ea037 0x2dee386839116f5 0x1472810ce171509 0xee286803f0076)) (q (w 0x28b26c5c0771b15 0x11cc61650238a86 0x2cc0b980b8985b 0x40962e087f282e7) (w 0x86429780510489 0xc3210cc63508ee 0x8d2813c0db073a 0x66c21450298c56))))) (q (q (q (q (w 0x754812419b872e 0x34445a08f46a04b 0x1cc472b81b31c16 0x2162815c50d0a36) (w 0x1ca431f863712d2 0xd7e398835f06ba 0x2cc1a3823900fd 0x9d460f8011014e)) (q (w 0xf145768eaf036e 0x3a9c2de8745029e 0x372c28d875f0ece 0x12e4258848f0e62) (w 0x14b42c78e0716d2 0x29e2868f4706be 0x3ec211cc585109d 0x804591435f8b32))) (q (q (w 0xf1630585c1174a 0xc32427c6390e51 0x2df2591c26504c6 0x307e178819701b6) (w 0x40b61cb870d07b6 0x319a724c1911c91 0x1e0c3bf83390bea 0xce43c24c678b1a)) (q (w 0x397c6418e971bc2 0x1634633902f8df2 0x16348174c678e5a 0xce459a502f8e5a) (w 0x1634396902f0f06 0x14ec4d4502f8e52 0x371c6348adca063 0x1d5455c8aa298d3)))) (q (q (q (w 0x110421f837f079e 0x1c2c32e8c690556 0x13d474d443f8e6a 0x20146ac4c6989f6) (w 0x39342a384a29ab3 0x1f7444888cb17c6 0x200c403880b153e 0xe1432e8735065e)) (q (w 0x2c9c34986951e92 0x187438e83db0582 0x8c410089ae8947 0x256478d8e48964f) (w 0x3d261f08b3a9c93 0x1cd45498ab917c5 0x40d66038aa2a067 0x255281bc3971e91))) (q (q (w 0x165c76350398836 0x14344dc8cd51e96 0x40bc29f89aaa077 0x269c81d8e3706ba) (w 0x1cb439489470c7a 0x1d047ea503b9372 0x40ec28689b91fab 0x3ea67d489a8a077)) (q (w 0xa9c12f503ba076 0x15b439d8c14a07b 0x15b6416880d0fc2 0x197a699cd330fc9) (w 0x31fc6b286c303fa 0x15fc58e8ab71122 0x1dd440b881d0af2 0x1c640c783e1084e)))))))) (q (q (q (q (q (q (q (w 0x14fc4d34d658582 0x42c0828edca07f 0x240765041964a 0x25a423d851b2087) (w 0x4116286852f1c7e 0x38ba823ce570a35 0x143428c8e191b96 0x202c43b8b4ca093)) (q (w 0x412e086835c969b 0x3a6e27984f91d35 0x218a826c2bf0461 0x1cc41ae810f020e) (w 0x1cb44d48f47014e 0x26ac81d8229061e 0x218e2e489b9207e 0x3bdc42c80e11cad))) (q (q (w 0x29e3968731014e 0x40fc4d589b91a3a 0x218c4bf85c92076 0xd72431c9a72062) (w 0x351c5a08e3f2056 0x18f44d4ce0b0a1a 0x26b47d4872d0e52 0x26ac4dc894710c6)) (q (w 0x6c42de4863a07e 0x16f42c28c689a8f 0x40c60d8902b8b6e 0x23ec6068b871809) (w 0x14bc23b8bf6970f 0x2bfc70c8d9701c2 0x1cd42868b870a32 0x19041ae8c671376)))) (q (q (q (w 0x1aec4a382290582 0x26b432e870b1342 0x15f46a1494790c6 0x2564446850d10d2) (w 0x15f6431865d0e16 0x310c68a80ef15a1 0x26ec54d858d1ed6 0x371c3778733102e)) (q (w 0x1c2c2918b87180a 0x303447d87210cba 0x115c698818695a3 0x2c744348a9f08d2) (w 0x197438588171032 0x1d1c63444578b82 0x24844dd8b8b076e 0x108c54383cf07b6))) (q (q (w 0x2b4415e82b508ae 0x40c447d8c0d032e 0x26bc390857d11aa 0x25fc7a28637133e) (w 0x218c4d889a3128e 0x115e39489ad1342 0x163c2718d8311a9 0x2244490844917ae)) (q (w 0x30142bd881d07c2 0x15ee16088fb181a 0x2ac82581a71ca9 0xf842b587ad1242) (w 0x2ca460d8895079e 0x23540cf84ef17ae 0x2bf438c857b2062 0x1dc160902f1376))))) (q (q (q (q (w 0x26bc31e897f06ba 0x1aec22b8e5b0e52 0x213222bc9a110c6 0x4054295457b8b1e) (w 0x15f62898f130b66 0x15ac2be8e9b0b65 0x109c40b8ab71522 0x67c431871907c2)) (q (w 0x15ec490903111aa 0x34741ae457d935e 0x36542be47ada05e 0xafc68e897e8afb) (w 0x26ec81888d50afa 0x268422b89b50f5a 0x16f42c28e9a8afb 0x395c4b447ad8b6e))) (q (q (w 0x2bfc70c8d9501da 0x115c4da857d0a1a 0x15f66d0812488af 0x2274490818501ee) (w 0x2352426c2391d36 0x6140ca89210382 0x2134077857d0306 0x7060d987ac832b)) (q (w 0x26ec379858d1af1 0x3b2c10083ed066a 0x3dc6ca89af0e42 0x1eb421881ad1242) (w 0x6543d98b1d1536 0x25fc03b81c111f6 0x65622b8b1506b6 0x3dc46587bd0249)))) (q (q (q (w 0x15ac4908a93030a 0x320c2968adf1376 0x2bfc70c80d31cae 0x70643188fb0a1a) (w 0x1a4c3e5854902d1 0x63407b8c1b1196 0x127c38e83ed1526 0x140c16189bb1242)) (q (w 0x15ac2c6858f09c6 0x3fd468885bd11aa 0x70409f81b32062 0x16a443189b11346) (w 0x2c9a0e0c9b500ee 0x22544d687df1cb6 0x218c39a86c70d8a 0x23540da902a8afb))) (q (q (w 0x1dc2be86c58586 0x6d446a457d8c52 0x1eb627184ef0b76 0x1c2c32e86c518c5) (w 0x15f457e8e5b135a 0x25fc3148b1510c6 0x15f64da87ad06b6 0x1cb4362c4310b6d)) (q (w 0x267a3e5c58d0f0a 0x2356765884d9d32 0x26b430d87ad139d 0x23544bf8fd1134e) (w 0x232c464880b1122 0x1aec57e88631546 0xfb442647ad935e 0x7044bf47ad8f5a)))))) (q (q (q (q (q (w 0x267c39684990afa 0x396c4d6861b1d32 0x1eb635d87ad134e 0x1cb458a81c12065) (w 0x26b430d849912fe 0x218c35d89a71cb6 0x21362c789210ad6 0x163c4b983ed1241)) (q (w 0x704100857d0ad6 0x3a6439689a7133e 0x26bc30886bb0e32 0x378474b41c192fe) (w 0x15f62c686f91cbe 0x1cb42be86c50f05 0x1b163e5858d0e52 0x7044da8195134d))) (q (q (w 0x1cb4394835b0c06 0x9fc81e41c19f52 0x1b661b786db0db2 0x1ae23e5c543134d) (w 0xff2369c6d305a2 0x22e458e886b12c6 0x305246ac5c11166 0x11dc70748fb956e)) (q (w 0x258e3028d42928f 0x1b144b9d03f1355 0x492362c9b71f52 0xfac1d0497f81a6) (w 0x1b4c36d499f87ca 0x232c5a688c68da7 0x2cd24d0c71d0ede 0x115460149a381de)))) (q (q (q (w 0x15b46e649ad81a6 0x26c658e8ab70adb 0x1b224e7c13302fd 0x652543c6290576) (w 0x126462b89a71f26 0x40fc4d581c11cb6 0x6564db86c51376 0x1eb449081ad0b6d)) (q (w 0x7040ca89b5109a 0x1b144dd903f1356 0x2a420cacfa9136e 0x154438141c1884a) (w 0x146c05f80c30a5a 0x3b8a061c5c50a1a 0x1e1a212cfb10ce6 0x2a9454b44df89be))) (q (q (w 0x1b161ed899e8aa3 0x154626884cd0aa1 0x3b5a3c3c3db1b39 0x213624a87ad8b0a) (w 0x1a3458e8ab713d1 0x1c143888b2e9243 0x26ae71b8f4a933f 0x1bc429584670bd5)) (q (w 0x2aa43c349b58a0a 0x261624789849377 0x1a9e353859d1691 0xf224f4c62d194d) (w 0x41c1a143c98346 0xfb449b4aa9860a 0x2bf615f8da695a3 0x269a578caf10d81))))) (q (q (q (q (w 0x180c392819508ae 0x6564b9872d0e52 0x4e459a80bf089d 0x1f2c4db44579cb2) (w 0x448214195832a 0x37c46428a248f97 0x269e3828b2a92e7 0x300a4dbc7471b61)) (q (w 0xa9c5a44a2588c6 0x2c563a087831ce2 0x3864593c45715fd 0x1bac4474b2b8a1a) (w 0x1c841ed868d1342 0x21a454f8a0c911f 0x2d3615386b6965f 0x2e1e7a18adb12a9))) (q (q (w 0x9d61b782751f39 0x8c436181f91e39 0x303606d890697af 0x3cca62bc02308b5) (w 0x1e3a631c0f101ea 0x1e32634c0f101ea 0x159a1e9c3dd07a6 0x1e621eec5690916)) (q (w 0x122e17e83210676 0x87462282a7068d 0x159e0838478854f 0x17fc2fe834709ae) (w 0x144438183770022 0x122a2b4c5c505fa 0x2f941b9856901c6 0xbf42e285110e06)))) (q (q (q (w 0x15a607183248917 0x97c0f685dd04fe 0x5c17e85c5043a 0x19d45a647998916) (w 0x97c18e877b0bba 0xa9c1a383430e06 0x5c17e80bf018a 0x17f42ff84d70916)) (q (w 0xc92062c5c50f32 0x9fe0f685dd04fe 0x9fc12f8567054d 0x17fc2fe84d7018a) (w 0x4400b848b0f32 0x52062c2fd0b8a 0x1c0c2878fb12036 0x11e402f834706ee))) (q (q (w 0x37d412f82fd0bf2 0x1a8c6ec85c51ada 0x177c5e6844c86ef 0x20c45f78ef088f3) (w 0x88423c81f11092 0x171406283770bfe 0x7c423c43779bb2 0x17f42fd8221089e)) (q (w 0x122e6ec80c50b8a 0x7c42b3cbf7108d 0x145c2ef45f988f2 0x101438181ed04fe) (w 0xa9c1a38c410ef6 0x17e411085ff00be 0x376406282fd0b8a 0x9fe24583770916))))))) (q (q (q (q (q (q (w 0x7c44188bef12d5 0x3162e280c508f2 0x255c5f7854312e9 0x11dc76040c5818a) (w 0x171413f80c5054f 0x6e00d8970818b 0x3dba13fc51316dd 0x338c4ee437789f6)) (q (w 0x327c51d44799312 0x4cc2c4817a8917 0x3143178fa682f7 0x17e6062862f1fe6) (w 0x391c78f845d0a3d 0x2bdc512844f020e 0xbf42fc84770a1a 0x113e062862d0036))) (q (q (w 0x1de45a6451f985e 0x14cc300834709b6 0x2892110c10f0442 0x147c2b345f981d6) (w 0x143438182210bf2 0x31431682fd0b8a 0x14f47ba4221889e 0x147e7d38ff2889f)) (q (w 0x316062862f0442 0x8864c58e8b1471 0x3bf45d481ed19e5 0x17e60c788f483db) (w 0x325233ac10f18d5 0x1a8e17e8bb1140a 0x1dee06f80e50acd 0x30ec1188c8b1951)))) (q (q (q (w 0x211e38085188f33 0x1d7414384a50f61 0x34e469d84290846 0x25c60da8aea8ebb) (w 0xcba467c683119d 0x1c141f687271c2a 0x12b45a24a058e2e 0x1c144cf87550842)) (q (w 0x1d5c2a387350e22 0x2a7c45688210e6a 0x1c9c4518ab7114a 0x24dc26487050e22) (w 0x6c470f4421a006 0x2d3608b8422968b 0x6a5b7c47b0a5d 0x161c09a4be59d12))) (q (q (w 0x31161d88fca9883 0x3192635c1ab1f35 0x1d1c2eb4c6581d6 0x1b5638686d48baf) (w 0x3d6a289c5131e25 0x1c7480e4c838b22 0x15462ce8550990b 0x2ea0f6c3f703d9)) (q (w 0x13d44ed40bb9076 0x276e3868b1a9077 0x1b621e2c7210789 0x19346b546d984ea) (w 0x11617880449637 0x31b2645cef91dd5 0x1c947ca4c6d8346 0x329e3868dfe992b))))) (q (q (q (q (w 0x4092654c6171b15 0x1c644904cf38c16 0x1a8e77c86a29243 0x9f25eac70b17a9) (w 0x182446a427d8c16 0x1b9e37389b491ab 0x2dfa01bc0e9006d 0x18641c549b58e1a)) (q (w 0xf1e7c183c68717 0x277a3aecd250eb9 0x2dfe51f89c51ce6 0x32c22f0c7470bc1) (w 0xa642fe4cb1880a 0x159a692c6f7170a 0x4cc0978d31801e 0xe7c2b284929a73))) (q (q (w 0x123439a87050ec2 0x3c5a1cfc7af10aa 0x31ca249ccfb05c2 0x151c3ab47af849a) (w 0x2c3445b48558e6e 0x41c8084c0b9816 0x3bf419f4c738022 0x1cd45f14d3b8692)) (q (w 0x1c341ce8ac09ad7 0xda41b383329583 0x19c465d8c5e86d3 0x13d427d8f569adb) (w 0x8c00f87f29af3 0x16b45a7822f1eb2 0x7542e082f10402 0x8e2c68e60803f)))) (q (q (q (w 0x65c1ed8d770f0d 0xd5c1d9843a9aef 0x26f481c89c88877 0x35326c1c9d513ae) (w 0x32ac5a04d4d89fe 0x362c78888589b17 0x48c0738d110e52 0x314c41d48598362)) (q (w 0x3bda6c5c1b10b7a 0x29945818f1110b2 0x6c46c58a330a7a 0x6440698c6e90b3) (w 0x24cc28d89e506fe 0x153c718876314d2 0x15ac3a18c410b12 0x239c68885b71dce))) (q (q (w 0x28cc58189af10b2 0x3bdc0a78fd28323 0x4d477384f31dfe 0x299473d81910b62) (w 0x12020c8ca330a7a 0x39c0a78d851fa6 0x14f453281910b7a 0x3cf439441919466)) (q (w 0x3bdc54a86bb061e 0x28cc29e8a650322 0x3b9c73d842e8323 0x381c5958aff0b16) (w 0x6460c88e0b12ce 0x1be42478e5f1069 0x12061bf8b0a885f 0x131e26284c71b01)))))) (q (q (q (q (q (w 0x2caa2a7c10f068d 0x163c49e48598b1e 0x259e6468d35147a 0x23c445781b10161) (w 0x1c3c03180730622 0x34c5158a5b024a 0x146c22e84b90962 0x5ac048850d0a32)) (q (w 0x3dc58487bb0f92 0x21044018809031e 0x16142c58967127a 0x1ce178856b0b1e) (w 0x304a048cda90ff9 0x29f464d8a670402 0x75452d884f1cb6 0x22be4bc8b2a8f93))) (q (q (w 0x15f43c249678b1a 0x2b7c49e457d8f06 0x2b7e29d8a2a935f 0x23244dd4c41947a) (w 0xf6c43d88791016 0x360629d8a3c98df 0x22ba6c5c2f116f9 0x2a141ac89b900e6)) (q (w 0x27541ad89ef12ce 0x1ce4cd872d06a6 0x22be0cf82c516b5 0x3b0a039c0731881) (w 0x196c49a4d9d8c46 0x80438e82c1111e 0x26ba447c6110d1a 0x2caa49ac0ef01ee)))) (q (q (q (w 0x205c49a8d7d0ad6 0x349c48b8197084e 0xb0456f8a3d0a1a 0xca420c835d12f2) (w 0x26be1ed80730452 0x3cdc628884d1081 0x31046d4ca7d1b2a 0x259c6c04c41935e)) (q (w 0x28ac6208dd9950a 0x36b45334c418e5a 0x1cb44d78a7d1b2a 0x14ec51e850d126a) (w 0x1dc620818307b6 0x24d65158dd900e6 0x8044d7c68d1341 0x304c400832e9883))) (q (q (w 0x24f4561856e9003 0x3b1a561c5a901ee 0x25c44268dad8a1a 0x32a45e887c914b6) (w 0x2b0c19a88070fba 0x28f464b89b905e2 0x24d44f780770a76 0x1cc10087210bca)) (q (w 0x3a8c06e80448f93 0x21e43ee88031612 0x325c4314045900e 0x2b0e022833492e3) (w 0x3eca3e4c7c91455 0x146c29084b10a1e 0x245c0d985bd1a22 0x36426ecc0d301b6))))) (q (q (q (q (w 0x163c820889d1f0e 0x259c5428d35127a 0x326c0da853b147a 0x1fec54d87dd0466) (w 0x36546ec8ea30fea 0x296c178862303aa 0x27bc4bc8e5b12e2 0x1dc3e48a67126a)) (q (w 0x36023e4c0731456 0x22760698a2b15fe 0x24249ace9913dd 0x245c8228eb901de) (w 0x26e452d8a2b00ee 0x21c43ef8d9c92e3 0x11544788b73057e 0x17044b885190362))) (q (q (w 0x36546c78a671372 0x1dc53e889d1b52 0x63c2868a5b00e6 0x14ec51e8371127a) (w 0x1f244ea89351456 0xa246ad8b9e913b 0x8cc43181cd142a 0x2b4c40d87db1b3a)) (q (w 0x2a1449e889d0582 0x14ec51e896706e2 0x8a452d8623126a 0x28ac03b87c913aa) (w 0x1614420407380e6 0x1464595845d0b16 0x2b7c51e850d12f2 0x1844643407380e6)))) (q (q (q (w 0x1f262a18a2a8513 0x2106100872110e5 0x137e3a3813309bd 0x218e3a3859b0f05) (w 0xd0a439c37f1411 0x170469f489d85fa 0x345249ac7070c0e 0x2af4214496787da)) (q (w 0x25c615b83950cd2 0x21a43348d63134d 0xb140cd49b9953e 0x1fa440784a08337) (w 0x1a440fe85ec8943 0xe1417b8d7083fb 0x117e22f852094cf 0x3fa253ec4fb0b79))) (q (q (w 0x69c2de42dd85ba 0x2b7e0058110957b 0x3ea2018c0311805 0xf6c3f74195832a) (w 0x1d2631687488fdf 0x2d9e12f8b8516cd 0x2a1a5c2c08b0169 0x14c1134a878cca)) (q (w 0x26de24a89b6844f 0x313a02dc4d900b5 0x3b2c49644d98b22 0x652643c3cf0802) (w 0x3a547184ba99752 0xae404182709937 0x21a43348d6303a2 0x7461da81948107))))))))) (q (q (q (q (q (q (q (q (w 0x35ba138c4a71729 0x5215cc5870b22 0x37d21dac5131e16 0x28aa253c5c50c5a) (w 0x1a8453c4b958a7e 0xdce1b9825e94f3 0x28c469fc53b143d 0x1ec47838d689ab7)) (q (w 0x358e548876f0992 0x36063d882b51ad1 0x1d6407e84af1599 0x2a7c3e08e770292) (w 0x205c55b8e4d1032 0x12be1ed83970846 0x1efc07e8a670259 0x12bc2b1848d159a))) (q (q (w 0x2adc6758e4d0a96 0xe5c21188171536 0x2da2096c71d07b6 0x14f450d44af8a1a) (w 0x1efe5c185668a97 0x65260bcc171829 0x325c0ca496192c2 0xb2603882c89b53)) (q (w 0x376607380e10acd 0x2b0a6fac4551749 0x210c1644ac38402 0x8bc32582671f76) (w 0x36d42d68045003e 0x1c640ea860b1aa6 0x3b2200fc20105e2 0x7a164c2f1008a)))) (q (q (q (w 0x288450f88438e1e 0x3b5a6dac6330c72 0x28b46d180ef0276 0x1146da8d67066a) (w 0x287c17887210402 0x18e44e18a211312 0x1ca474c8d950c7e 0x289c6d484191436)) (q (w 0x3f43918ac29b6b 0x36d45108a1f1312 0xbc46ca884f1a3a 0x270a6dacda9144e) (w 0x36d66da8dff9d32 0x409a0c6c18d0249 0x34d270ac98903aa 0x24254ec92b153a))) (q (q (w 0x30ec06d8ac101ee 0x6b40da89051256 0x387e17881830366 0x316e32d8c5b204d) (w 0x2b0e17887211585 0x1a641028ba1052d 0x2a4a149c3eb0526 0x148214bcd35100a)) (q (w 0x6525d0c7511fae 0x41c2b343498692 0x16346584e31821e 0x229e45389a69c8f) (w 0xd1272ac709073a 0x3f7a744c05300a2 0x3bf41fb828f0cf6 0x3d5a147c48f07e2))))) (q (q (q (q (w 0xfc66288f3718a6 0x16147508e191061 0x3a2e28683b51eae 0x3a6e279858b0b65) (w 0x31f472a4e8b9d16 0x37541e581950d72 0x123c1478f8b0872 0xa3e170834f0e22)) (q (w 0x86431a82170595 0x8661a782e1051e 0x33fc6868d970a31 0xf3c3d18e15032a) (w 0x3c5c3938937115a 0x163451687110432 0x3b1c2d98a1f0ad6 0x3a2c247849109f2))) (q (q (w 0xfc40d981b5120a 0x255c513854b0a1a 0x8660de8a2b0e0a 0xe6c4d3826b0619) (w 0xf9c1f787b0851f 0x28547cc84508597 0x14f451743cb8a36 0x114629e8a3287e3)) (q (w 0x270a4d3c53d1461 0x38564e38dd58a7e 0x1b4272ac0431b7d 0x14fc4ee459b8b36) (w 0x3a2e3778ddc8da3 0x271a760c0731499 0x14ec4e24ec38a7e 0x38642878d909dcf)))) (q (q (q (w 0x271c09185bd17ee 0x23f43ea80410a7e 0x409c24b88d719d2 0x21c43ef87a31416) (w 0x6541ae81d50b9e 0x1c2c32e861d139a 0x3632674c98100ee 0x2c040c789d70e6a)) (q (w 0x2cac4918caf0b1a 0x14ec4e288591a4e 0x2724385865d0e9e 0xd5c4de853f138e) (w 0x3b9a580c9c919d2 0x2b2c6024ce99a4e 0x33a465788fd030e 0x27241ab89bd0582))) (q (q (w 0x2b2e3a789811cb6 0x2d461618b511415 0x2eec2c184651f8d 0xdfc5a888d709f6) (w 0x34442de84e312a6 0x18746af88fd0366 0x27240ca81d50cba 0x35240698ba08b07)) (q (w 0x235e0ea886919a6 0x2b2c1ae85831d85 0x6c2f28b010dd6 0x396c4e88fa11302) (w 0xc6c10145839386 0x271477b84af1c0e 0xd747a38ec2895f 0x3e844e1830f095e)))))) (q (q (q (q (q (w 0x1cb42c189d51cb6 0x160e7458310895f 0x247c2c688b71339 0x262a565c3711656) (w 0x20845658b019fc2 0x385c1c8801b117e 0x2e8629d898a96a3 0x26743948c671601)) (q (w 0x385c1c88b511a42 0x334e29d8a3096a3 0x2e0c5184ce986e2 0x1edc09280ef01f2) (w 0x24c40c78ce31036 0x146c5fb80d319d2 0x287c03b81231c32 0x143466940f98722))) (q (q (w 0x2d444c78a1f01f2 0x3e474c89e281f3 0x1f5403b89dc96a3 0x23645dd8bf70082) (w 0xe2446b87d91416 0x19742f2895306fe 0x279c5a881d50c3a 0x3e8425780f90246)) (q (w 0x240c6a447d59cb6 0x236450587d910d2 0x197407c87d50362 0x12bc5a881d50c3a) (w 0x12bc74c8e5b1f42 0x1f5474c89828fab 0x12bc7d08e5b01f2 0x3a47cc8df281f3)))) (q (q (q (w 0x65417e834d1c52 0x3e842578e5b01f2 0x1f566c784ae81f3 0x208429d8acb1315) (w 0x14345d048d9873a 0x22fc6f584550a32 0x262430d88d910e2 0x23e439683511306)) (q (w 0x254c50f48d9931e 0x240e4828195073a 0x2b2e4858e1711fd 0x230c4fc8f0714b9) (w 0x3bc023893110de 0x4941b886e90dde 0x28c476983111826 0x2adc58487db0f6e))) (q (q (w 0x205c40c881b0a76 0x65c4ff8a53180a 0x1dc3868e170582 0x278a461c39d01b6) (w 0x2b2c1ce88c312a6 0x179446c89031d32 0x3e84257801b1cb6 0x3e63ea819501f2)) (q (w 0x363c3948c67014d 0xb043ec82348fab 0x28c47498a1b1132 0x6543ea898b066e) (w 0xc3c6c7860301a6 0x1cc39687291dee 0x3e842578e5b01f2 0x10c3ea8a3881f3))))) (q (q (q (q (w 0x7545848fc08fab 0x230e29d8a389133 0x26403f48d98a1a 0x12c425c80b50172) (w 0x386449c84650356 0x20641c888b70a32 0x1f6411a82ab11d2 0x3ed45138a5703aa)) (q (w 0x319c46148e9932e 0x29fa481ca270e52 0x3a644f5890311d2 0x1f540398a2711b2) (w 0xe447da8899032a 0x1f540398e9913d6 0x363c4cb8a57032a 0x12bc7d08e5b01f2))) (q (q (w 0x1f5629f8a2681f3 0x1efa1fbc3f718b1 0x14fc52447bf9c62 0x1efa46cca2701f2) (w 0x240e09188e99c32 0x385c50f85351461 0x27e429b8a3c93f3 0xcda4fcc1951caa)) (q (w 0x23644fc89dd0a6a 0x396c257834d06a2 0x262429a898a93f3 0x240a29acfa113f2) (w 0x2c3c74e49038a1a 0x27e60d08195071e 0x27e44ffc53f1209 0x12bc1a688d91cb6)))) (q (q (q (w 0x27e406d89fe93f3 0x27e6257834d032a 0x38641e78fc51051 0x2e0c2b58b331df6) (w 0x247c8258b350a5e 0x1c3c1c780db1ff2 0x27e44c788f9133a 0xd340ca8fa11cb6)) (q (w 0x14d44818bbf0a1a 0xd4436884af06a2 0x396c2868fd5095e 0x385c51545358a6a) (w 0x3744368853f143e 0xd441a681950a6a 0x396c7d084af11b2 0x25c0ca45358e5a))) (q (q (w 0x2b2e7fc890493f3 0x286a599c53f1255 0x28f25a8c53f0a6e 0x2d5262cc9df1c2e) (w 0x19743858869153e 0xe3c06d8ef296ab 0x2c3c4d686aa98cf 0x1aae16081950c3a)) (q (w 0x65c4d6c9031211 0x10c517835113c2 0x1aac5174cd3869a 0x65470b8a4d0086) (w 0x1aac1c789ac8d57 0x29340218a2f19a6 0xd440ca89e11c2e 0x29044c6872d069a))))))) (q (q (q (q (q (q (w 0x12bc07c88d90a6a 0x238a07cce5b1f42 0x63c71c44af829a 0x1aae5d5815a8a6b) (w 0x236651580431435 0x146a07ccd9501f1 0x38670c883f01c2 0x29aa4d6cbef0329)) (q (w 0x1eec45e4bef8582 0xc042b44cd3824a 0xbc40ea87f28ad3 0x28b457f8bf28fe7) (w 0x107c093838297e7 0x1f7440f81691aae 0x1ee43dd81fb0f8e 0x297409288010f66))) (q (q (w 0x24fc7d880ef07b2 0x30b42898b830ad6 0x405c51f8b2b10b2 0x246403b8041032e) (w 0x145c01e80e9108a 0x18a41608bf301a6 0x3045708a15133a 0x29dc4be80f90652)) (q (w 0x365453f89f1145a 0x29c5424127a032 0x16147d88a5d1c2e 0x27c44be8b2b185a) (w 0x65480c8d9514fe 0x40821c1c517024e 0x145e1148a5d061e 0x28fc28b835d18a9)))) (q (q (q (w 0x3e419482290706 0x6546ca8a7f13e2 0x3e844ce4127824e 0x405c51f4127824e) (w 0x49e0938bf28707 0x174c54280a71ef5 0xbc475187fb10da 0x267452e819503aa)) (q (w 0x126472d860306ae 0x28b407c87290e5a 0x174a28bcd9514fe 0x174e0ea8ea31c7a) (w 0x28fc57f80d30a2d 0x381c22a8127202e 0x117c00741278706 0x56c0b681588707))) (q (q (w 0xe44727408d811a 0x145e1e88a6682db 0x2bfc09180e717ed 0x15ac36f8ae28f73) (w 0x21662d090409003 0x1afa4bec3d91ae1 0x201442846bf87b6 0x14bc2b580ef0ee6)) (q (w 0x2a4a402c3db0a56 0x3e441ae4a67956e 0xca477b872d1cb6 0x25625f9cd9501f2) (w 0x291a0cdc19b1e36 0x26fc335495985e2 0x2d1c43f8249055a 0x151c25684c90fc6))))) (q (q (q (q (w 0x16f2124ce4d0ede 0x9246ee466b9dfe 0x22fc4658b711a3e 0x30438e873512b2) (w 0x1c341c882f10652 0x11cc2cf8e588493 0x21fe287851a8fc7 0x9263a783db0491)) (q (w 0x309a4dfc30f1461 0x103c0bf421f843e 0x2eac0a9417f813e 0x4bc0bf81538262) (w 0x342c0a9417f81be 0x194a0a9c7470266 0x3f46e246539aae 0x28e42518a30948f))) (q (q (w 0x3044ef898b146a 0x234c5f644a38652 0x3c7b648d387b6 0x2fde77a899a97db) (w 0x159a613c87f0029 0x14dc8004c559b2a 0x14842318ce99802 0x315467f80eb0a1a)) (q (w 0x33a262aca1515c2 0x14343178d5795c2 0x11162228dd09abf 0x1adc300825319d1) (w 0x1244101874d04ae 0xc6c2328703091e 0x357c28d8519062e 0x18cc62a800915c2)))) (q (q (q (w 0x180235bc72d0c5e 0x33a472c82530ef2 0x2b8428d83170e06 0x1adc396862f18aa) (w 0x1adc2868c008d6f 0xef41d5821e8d6f 0x1e0a10fc0131756 0x94409e808d02de)) (q (w 0x87c0ac83250bb2 0x3a429084650972 0x1ada046c009142a 0x4f63178ae1088a) (w 0x49429f8c3b1311 0x25e04b8dd082b3 0x27847608e4911c5 0x28745208a49125e))) (q (q (w 0x2c41e78097131a 0x15c4c281b90f02 0x39642978b9700a2 0x146c0748ae10a46) (w 0x1d7c674872d06ae 0x119425884b70972 0x1bdc37e85f30a32 0x2b84319862f027a)) (q (w 0x25e3948c550012 0x315404b84771aad 0x234c14640979cb6 0x5be14689de827b) (w 0x12c42d98abd0b4d 0x148443f8465091e 0x25c72d80e91a4e 0x32cc23c41b98012)))))) (q (q (q (q (q (w 0x232c29d8821144e 0x2382128c28d1c9a 0x241c4ef819b8336 0x94450d8a311472) (w 0x60c2b585a70356 0x2d6a128c491091e 0x2a4a222ce4d161a 0x2494385865d1c82)) (q (w 0x16fc22289e313d6 0x2cc1558b8d0c02 0x94c0db805100ae 0x143423b8b970a5e) (w 0x60c2b5848f04a2 0xaac222828c84a3 0x7e402980b30946 0x164c3008a47036e))) (q (q (w 0x5426a84dd09b6 0x14647038fc70dfa 0x15ac0c1825108ca 0x1ca42d985bd0c06) (w 0x3b0472d8d9501f2 0x25c2d48ae117e6 0x9460048127032a 0xb0460883850ca5)) (q (w 0x242c59b896d1a42 0x2414487891311f2 0x39941ed83290182 0x202c3ef8a9f19d6) (w 0x111646588c51042 0x2cbc0c388c31725 0x3ed44cb4477953e 0x2a7c6ad818708ee)))) (q (q (q (w 0x1cd41cb84231032 0x14ec483447787b6 0x136e23b8479920a 0x6540dc835704a1) (w 0x381c25c83b484a3 0xd5c0b745a78a1a 0x19522dfc0970b4e 0x205c4c48a271966)) (q (w 0x3f41ed8d7d0a76 0x16d40c184da8bb3 0xb0460244db81f2 0x28e448388210be7) (w 0x39342ec88cb1316 0x169c2df84db0ad6 0x396c6ca80f904a2 0x2b841ab8bf31d82))) (q (q (w 0x6e409380970b52 0x1c742224251832a 0x15ac2d9444587b6 0x381c0b784451c9a) (w 0x365407c825108aa 0x2fcc76081271cb6 0x25c2d48ae106ae 0x384a128c1950372)) (q (w 0x51c0a2855d004a 0x206454d87c119d6 0xe5c0968423102e 0xf6c38e83290182) (w 0x13ec0db815d08f2 0x960c185a9093e 0x28c451c819b120d 0x7e446980fd1436))))) (q (q (q (q (w 0x5423a8f9f09ea 0x34c2db8183004a 0x14647e385210dfa 0x1324326804108aa) (w 0x15ac59387350f0e 0x3b0409384451c9a 0x2407c85a917e6 0x11da012cd950036)) (q (w 0x39342b58b27032e 0x2fcc7608127088a 0x6c00480f90b52 0x2c9c23c80251b2a) (w 0x49c2228e4d0ad6 0x3e42d48bf31d82 0x5bc6ca801b0012 0x6e412883931c0e))) (q (q (w 0x2b841ab8e5b0012 0x128a012c195012e 0x60c0d38a47027a 0x7e411185b70f5e) (w 0x133426784d10c02 0x365457083291b22 0x16a4760819506ae 0x2d1a096c0f9024e)) (q (w 0x21543c384ad0ec2 0x35f454f8d1f1b1a 0x205c40c86e3156e 0x108c73b85171ae2) (w 0x1cd438e83290182 0x164c0a5413d87b6 0xa0c09e81830b6a 0x4f625e837f1756)))) (q (q (q (w 0x4f426d856b0bb1 0x2b8407c85e501fa 0x16a47608d950036 0x28c48038a38827b) (w 0x2b8407c813d1316 0x49c2d48ec11b2a 0x2fb4096816f06fe 0x117c19284550072)) (q (w 0x1bf4287850d0a42 0x33fc0758f990e02 0x365450a80250ace 0x2b841ab8bf31cb6) (w 0x2da2012c195012e 0x396c04b848f1906 0x143c22f8d068073 0x2c9a096ccff01d6))) (q (q (w 0xa344ef813d8b1a 0x25c6ca801b025a 0x132c483412d8072 0x5ac0b4857117de) (w 0x1f1c3ed88910362 0x205c40d881d14fa 0x2cfc21388e103f6 0x1dc1ec818f1c92)) (q (w 0x286c51a8a47125a 0x26942c68595093e 0x3e419480c10ad6 0x301448341458582) (w 0x148444a80e91042 0x16cc27183930d92 0x5145184169964e 0x1e940b441458b1a)))))))) (q (q (q (q (q (q (w 0x6c1608145164e 0x159c39486031cb6 0x28e404b8d95142a 0x6c09e8ae11316) (w 0x241209ec0971b2a 0x3c6404641458a76 0x3b4437c85050dfa 0x30140a280e90a36)) (q (w 0x225444588211532 0x14a20b4c0fd0e46 0x1e0423383cf1096 0x1be428286fd011a) (w 0x236074851b1da2 0x2d540eb853b0e7d 0x3da440c855d165e 0x2340a28397180a))) (q (q (w 0x138c26185bd0306 0x19745f78ee50d16 0x3f439183290182 0x26940b48ce5093e) (w 0x180c160856b0b0e 0xa0465f408d9a7e 0x12d425982eb036e 0xc7418d86af09f6)) (q (w 0x1484552801501d2 0x16dc1c985191f8e 0x396c00d8ae10b66 0x28542b3803906ae) (w 0x3f820a2c0971b2a 0x396c3948ae1011a 0x3e42d48ec1027a 0x25c6ca8a150ace)))) (q (q (q (w 0x5a629d8a26811b 0x365409e8145011a 0x16a45708bf31d82 0x2361ab812d012e) (w 0x143c290845f17b1 0xe40468cff01d6 0x960ca8e5b004a 0x33fc0758f991d21)) (q (w 0x2365fb89828073 0x25e4ef8397120d 0x34c2012c0250e59 0x37444c6412d802a) (w 0x516552851a827b 0x29f2096c0190259 0x2bac096416b8362 0x66e0d8816b18a6))) (q (q (w 0x34e40aa80870a05 0x186c4c741b98012 0x2b320fdcfb5132e 0x13b447642238e76) (w 0xa06074819484a3 0x307a175c01517d9 0x19f415c4445871e 0x117e4ad8ab5162a)) (q (w 0x1ca4396863706b9 0x9418480f90652 0x36140738dca88eb 0x36541dd8ef71c5e) (w 0x128e1c08b7c88ef 0x12ce2e4847708e9 0x5620ccc19913fd 0x2adc3dd8771065a))))) (q (q (q (q (w 0xc4405c87f50ffa 0xdfc21a84330e66 0x23c101807f0ebe 0x34c7038e1906ea) (w 0x4b428d8e7b119e 0x3654178856b0b32 0x664012870f0b92 0x14345cb872d0932)) (q (w 0x3e467a81270e3a 0x2f2446f41598fc6 0xcd429f811d1312 0x1c74394860302b2) (w 0x6c5958cf5024e 0x1fc1c984330172 0x119425c8499172e 0x1fd454d872d086a))) (q (q (w 0xdfc18887fb0fba 0x38647038dcb0ece 0xbc438785c90a1a 0x365457f80d301f2) (w 0x14fc6da411d804a 0x3d4a08ec11d02b3 0x2b5475141998036 0x24ac4c480db1a6a)) (q (w 0x664093853f120a 0x3e401282f1023a 0x10c6df84991b2a 0x11d425980250612) (w 0xcb60da8f00823b 0x119403f84b902e5 0x2cac7038e190726 0x24bc15588e3172e)))) (q (q (q (w 0x1f7469a8d9d1416 0x3a8c3fa87fb1536 0x1dc0ea80db024e 0x2634484850d0332) (w 0x180c5178a1d1492 0x1cb423b87291e8e 0x10c07c82f10932 0x365400d80250612)) (q (w 0x202c69a41738b92 0x5cc23a41999196 0x3d1c520411d823a 0xc2423a872d1cb6) (w 0x396c74e4173804a 0x15ba08ec11d02e6 0x34c43f4173835a 0x10ce3ff8d6a86eb))) (q (q (w 0x2caa23acdb513b9 0x24c223bcd950036 0x146449c845d1a42 0x163409681271a6a) (w 0x30b423b858f0b0a 0x365401280f90a1a 0x61403b81248967 0x18dc523892d1316)) (q (w 0x36c07c87290b2a 0x342225aca1b004a 0x2f9c331855d0d26 0x1d543ab87710eda) (w 0x12d4093871d0e6a 0x1c3419480c10ad6 0x28d43fe87bb156e 0x1e8c45f84b31472)))))) (q (q (q (q (q (w 0xbc456087f51536 0x3654012839d01f2 0x130e72d8a30896b 0x282c47081b50b6d) (w 0x18bc4c58e9306ba 0x1ca439686030c6e 0x36542598a39096a 0x2a6c1ce83090652)) (q (w 0x22fc3fd87dd0fea 0x941788ac10f46 0x115470344b381f2 0x197430d8a0d096b) (w 0x22fc3fd886d073a 0x4747608ac10f46 0x287407c802505e2 0x132c72d8a408997))) (q (q (w 0x12cc5178d951492 0x2e4a259c11d1d82 0x22fc6ca87591cb6 0xe742b087a30a7e) (w 0x3e401282f11582 0x12ce259811d172a 0x2162265c11d1729 0x2f9429f8cb50e62)) (q (w 0xca42f283db024e 0x36845be44cf81f2 0x1b440d08391099e 0x132c38680f905e2) (w 0x12d42e944cf804a 0x1ca44c4860309a3 0x146c0698e9d0a7e 0x143407c802505e2)))) (q (q (q (w 0x132c72d81590932 0x34c26844cb899e 0x146c4c68a4903f6 0x290428684991b2a) (w 0x3e401282f1143a 0x133e72d811d1d82 0x146439883930b79 0x49a268c1b30a1a)) (q (w 0x163c2c688f5052e 0x133c26884770ad6 0x3b0401280f91cb6 0xe4435f44cf823a) (w 0x49c14b89251272 0x15ac2c7858d01a6 0x9423b8d9515fe 0x133c08e8ec101f2))) (q (q (w 0x2b8c4608e4e88ef 0x2c9c28d856b01a6 0xe4407c850d0e62 0x257c0938735004a) (w 0x49e08e8ec113c2 0x34c497818f2015 0x1434398851b10b2 0x257c4f08391024e)) (q (w 0x1c3407c82f108ee 0x133c012811d1d82 0x3912093c4b30996 0x5ac06988e11a92) (w 0xe4c7e380150a42 0x11de51881231092 0x3864073850f0705 0x28e4518865d08ee))))) (q (q (q (q (w 0x3444301898b1d26 0x12646ca8e5b0b7a 0x47451e80250e52 0x12cc09389070366) (w 0x31647d0898a88ef 0x4746ca8a39004a 0x49c261812708ee 0x1a5418a8f0688ef)) (q (w 0x28ba24cc71d07d6 0x286c23b84b38a7e 0x11de29d8127824e 0x223436488111d75) (w 0x16f446b84e31006 0xdfc29b8a1d1c3e 0x385c30e895313ba 0x197423b8fa11312))) (q (q (w 0x9609380f9004a 0x14ec0128e5b143d 0x161c0964025824e 0x3e60b585b71a22) (w 0x94093cb951d81 0x29cc3f24025823a 0xca406089db1c9e 0x3654513411d85e2)) (q (w 0x2b1a012c02508ee 0x3b044fa866b029e 0x32d4495818f12a2 0x11de4e185a91e76) (w 0x3354621818700e5 0x1e8c2ca8a9b117e 0xc441e78cb50fea 0x241406d838f17d6)))) (q (w 0x65438782f108ee 0x289c396835901fa 0x1c8431e8a1f0c7e 0x1ca47988f451386) (w 0x8ef 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,402911604467305548626650698080924291088388),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,1966243),(15,2576153255606599785452628997480489),(17,1148541614467727495),(18,2040039),(20,9408979020801700765858),(21,881448370804924729788666781701),(22,128450877253388956818538501),(23,7674638256168252850309),(24,118210654445701),(27,8412562073858579103901),(28,12349513861),(29,14429757573),(33,139103724535895),(34,93997782959210404992401449),(36,108203214755541699262603271),(38,129659876868988179732037639),(45,15436669071),(48,7342659925882862485639),(51,10920940922624901677063),(57,138555177050236),(65,69288544868722721246115820953237954577),(70,9298023796647515365416),(71,108313439338637),(72,1391629878520086536),(74,389300641935207681905832873525591345864708),(75,7896071240446439505981),(80,67103020796430335752716433),(81,68009715161149554038136982),(82,113260906021007),(83,628950013702623342921407717556),(93,38388006967746290789048373),(94,126033542186047456325828627),(96,1491011),(97,1040457422702567571),(98,127008962437301),(102,100067639189659),(103,116010960257179),(104,968373436358566035),(112,945861485401260096),(124,9408920465208237072529),(137,963857191810539654),(142,422001312795394800300169552841032769847337),(145,1286291),(147,16913473660),(150,131956026753228),(152,77075699505508196780597405),(154,139103322226907),(155,2353039321721917269672125079879748),(156,14899929223),(157,140202162643094),(158,15033761832),(162,140203706269844),(165,65892360838755939798630540),(166,62870636581021727692275848),(169,347126400220972726636220830991178913710225),(171,846764701547470995),(172,136902150586465),(179,5760439563852157033776580529463316),(180,16107044951),(181,123708816728209),(182,11363757335096324431892),(183,14362869824),(185,123709488111775),(186,13134550210372281212969),(187,62871189992352237745176712),(189,68010157743385838343037070),(191,5172564149018489470253818430251153),(195,14020088513050473963580),(198,10330316304961767612424),(200,1139537164662710374),(202,1474612),(204,1724948479962685471),(205,1080987620056735889),(220,4868295826080028893101086227988613),(221,419247152002633912475140212974032112369668),(222,139103321989303),(223,9372031484513433788581),(224,2576175540340363448195508410384416),(225,139104395690157),(229,9335133495515032289452),(232,139101174472756),(238,10773348923201055662084),(239,6004316231099598000573751083728900),(241,139104396026025),(246,8449478085502700003490),(249,810742502202318980),(250,1026915284316102788),(251,4807386692408058821700975837905028),(253,1080989266169634889),(254,886400735609443500039457857577),(255,136349240836228),(257,139101979844796),(260,262460819745340580137078677510),(261,262474118076930293647676858374),(262,1139542662422683852),(268,8301904128510815764552),(271,631419243840446822992326140039),(272,6004187518583481351833409825325064),(273,21103989431939094691250178431488901150),(274,1035923583082487942),(275,1035927981531652233),(277,314474553264290111771061764137),(282,10920940906132697063460),(283,126455716831369),(284,123709756727446),(292,314474553042879622396837797929),(293,1806001728584532012),(295,1441214007528095761),(296,1080943082923106385),(297,118211594215559),(300,3456759802610970293228846919682433648594952196),(302,93998336402091954315771942),(303,102266259734690),(310,111225344864159680141066285),(312,14020088513050675093573),(314,105016045478050),(315,76471679389625041353441425),(316,584376917884746612275928268968),(318,287234733911821991750637264932),(319,1139534965237276850),(320,10537312308),(324,111225861386506744732450857),(326,12885614656),(327,940927521831035346569444827156),(329,70622499146272975151635090492348579887),(331,4686035996356385349663),(339,8560329705974398378119),(343,14610298719827592028177),(344,14610330271413866733609),(345,314470018906806646047871598609),(348,9408852910117939150934),(355,277330607474187983474303238160),(356,3800484176835083935785),(357,2576128490155799620174094440693791),(358,1148541613930717359),(359,17114833069),(363,860288145685758111),(364,76472860107349298318172246),(366,1085469776657268881),(367,262463237744594295481530769412),(372,115457101795695841719476255),(373,981900731069595794),(374,13208364209366676987945),(380,8191322758107861598354),(381,14646976032994075500562),(385,626455695328330927007969018006),(387,132506252222609),(390,1387141674136010772),(391,139103523110999),(394,14130714927699797540944),(396,1139547611097505960),(406,1013429777355776145),(407,1396149973036613654),(408,1022574140041488761575365337126),(411,9187442420738211446838),(420,106115288719412),(431,8449613206687204286623),(436,11437512783995016241174),(437,1035923583082487951),(438,126035017979635242799349786),(440,123709488029855),(441,1130507421997170850),(442,1794069),(443,68009641311112967805321352),(444,1148524020133961863),(445,2393557084698662332589892580884502),(446,9408708773487305965734),(449,119860593066117),(453,62642445476905408454064726708182335517),(454,96725429056282854917668884),(457,125358352932996),(460,11363433064927097757716),(463,34712080154090341327987238397894703216697601900590),(464,262462633392378466706752110620),(465,307041168638452088749129244700),(466,596755108134178589692453453983),(467,824248351939559476),(470,1139514621721690274),(471,1139543208554152093),(474,1013428127752880263),(475,1148555359033999519),(476,9372081023009488036003),(481,77078356138405333248000157),(482,31133566412668951580811305),(483,5172608729670351969484379883028636),(484,549710363957796167558068674705),(485,815242253136199814),(486,314474553079800153585719427120),(489,14352044306644888551455),(494,1567320846489067548),(497,144295676237479092629783422816950273032236),(500,7261652348470038079608838326902822),(504,123159664599136),(505,86871082803233),(506,9335137999663073304749),(507,8523265057949247488175),(510,108203214782563847118823494),(511,11363757365882650009629),(514,1148522920622260386),(515,1148522919883980959),(520,80273342496855),(521,5152281742740121750094793346826382),(525,108505778346419773397311553),(528,172884214037719771400932070998304895778876),(530,8892371100950639263949),(534,1035947775090065607),(535,1130529965207118029),(537,21104030014093089654154149078323462164),(541,9187347847901191864477),(542,101167352012950),(543,477900471655389188519891886181),(545,8523395679382683246727),(546,4279937393164946939933),(547,13208949690512576405571),(548,111225344864159681416273961),(549,224307217989731),(550,887298196832829572),(551,1753209),(552,126458199482470),(553,963859940253941892),(555,999917325649092740),(557,1459208065542299652),(559,9408979014206778687574),(562,125358017388676),(564,108203214796074095909396553),(565,8301791526421677801502),(568,12027664488512367419398),(570,136896714440768),(571,77078208492384147974193217),(572,14362574876),(573,126457663250566),(576,139104395829309),(581,16644751480),(582,15053020595190753755202),(585,1026926829791813737),(587,11363757363134139375652),(588,314473646385435442612294574127),(589,14093884496543895789647),(590,101167217795100),(592,262467771732989741396790706180),(593,287221736446438968159098896404),(595,1085494519158710445),(596,3969690555134157295794631275832246199942234148),(597,703177750449056501326776868884),(599,4543774787472845904955789741391888),(601,123159664312393),(602,1761349),(608,13577312602189103489072),(611,14093884498194371043399),(617,8301967182756507279510),(620,1148550411231813792),(623,5172608729671458909241187981582493),(626,277331515939669825596911108140),(627,1896033036785582088),(632,9335137996365947740328),(644,9335174030108284944436),(645,1787978535861379090),(649,123709756727431),(651,37783285587324972227100694),(655,2031830),(666,314471832295536066892524675092),(676,262472305979617089645590052891),(677,14362288200),(678,126035128804232467466305562),(679,7932955736241568268423),(680,140202162659535),(681,123709756276891),(682,9335137996365679403184),(684,105563720646689),(691,131951194325124),(692,103366241058963),(694,19185017531999678667649133965369652763422021286116640177061954),(695,123709487841439),(696,89464348029149190027550728),(697,4686035998006323879967),(698,2576128491667288936085707345477676),(701,123709487833245),(702,9408888940015006703806),(705,7708078258235046549356053585633300),(717,77077101530108795473338518),(726,89767428043307229095829545),(737,1121500773102297223),(739,9335137996365948010660),(744,107598678045244540498288645),(747,1148541614736023735),(752,1148550411634614491),(756,7464206540028564911541265600159783),(759,886400735277397600362601693191),(761,11806479219254303727645),(763,968363538605678655),(764,711654507393851420),(804,14093884494345342033979),(807,13134604256868827963460),(810,11806425149670295044137),(811,38387859407305049750503455),(812,14020088509751603486811),(815,279807395833728110513388732462),(821,1139542662422732960),(822,13429788193594314162220),(823,33615920458638984961565922998374854480223581601833),(826,8523364137141049639047),(828,139104395731117),(831,1139538264443338925),(834,4686036011203685048382),(835,1135039063399170220),(836,76171219038349435975631020),(839,279808000370424893023302664236),(845,4503148070659668846165739286274198),(846,13503584177088541343790),(847,311994441502579288907440308268),(849,7084378487253365866644),(851,1148557009375387855),(852,107598678076772488547999780),(853,54710313534170732180963468),(856,131956831363177),(858,77077876437505318000713878),(860,1144045712428351662),(866,314468808837270880602240155676),(869,9408979020804385071266),(872,12885696576),(873,628946386445513125418786996417),(874,1711436585125765173),(876,8892375593003582464162),(883,108207052178212438181470291),(890,13245334269153927553118),(909,14093884491596093415511),(917,11474726029915203174432),(920,1761413),(926,14093884494344268242975),(932,77077913371533558848872610),(933,1017933926738911410),(934,1144052860663316666),(937,933444573054567718107344601165),(940,1711436585126035516),(942,4237577169922017619586524747367021285474795552),(944,309519165997544756919495245870),(946,945862663279831104665993199710),(953,1720444884026638398),(954,38387453479834795660148768),(957,1080963426908545158),(963,14093884496544365289527),(964,1751936540138848260),(965,1396185707164516383),(966,1751958533056086060),(967,1787965337157812228),(968,69520245219352135872135336),(969,1823994134176776196),(970,3318039),(971,1842008532686258180),(972,89469365953408239785025574),(973,126035128903311657187844116),(974,1117020816129425449),(975,1769972931565568044),(976,3514653),(977,3547445),(979,124826092160020613624643610),(980,17046683745),(981,3481873),(982,1035951624051941582),(984,262470492037476332793191841836),(987,3449113),(988,118208037175409),(989,3514649),(990,3547417),(991,72544072541029185182908548),(992,3416349),(993,12349014088),(994,3547421),(995,3383583),(996,16912449657),(997,98966516703367),(999,3252517),(1000,93096623248321160916934676),(1002,16107044961),(1005,3449129),(1006,3481897),(1007,3547433),(1008,14499618272979467206722),(1010,1783483730447679532),(1011,126035018231867610875183154),(1012,1819512527466643500),(1013,1842030525603495980),(1014,136905372393641),(1015,96718751479049958212427805),(1016,16711983273),(1017,257522057164172480027539349524),(1019,86867257655319),(1020,11400650854583918886972),(1024,14094316844857841688631),(1026,532377692803725957057456037941),(1029,3547447),(1030,3252551),(1031,3318085),(1033,11363649248705133256724),(1034,7181353014),(1040,3547457),(1041,3318087),(1043,3318109),(1044,756685010740740136),(1045,75264081708555524902273188),(1047,1026900988382969956),(1048,80273342496840),(1049,9408857413717297979570),(1050,8486502191235264528518),(1051,11437661434118532382758),(1052,3449161),(1053,1013429777355907217),(1054,824256599484973119),(1055,864771401797632064),(1056,33249260523575288963399721),(1057,314470623701919977375864889385),(1058,1143994578694602878),(1059,1605811),(1060,963850593599782998),(1062,126458938482903),(1063,16712081637),(1064,11437553318590417379350),(1065,819735405523927094),(1066,14020088509750731038780),(1069,945865335302799494),(1071,1008886589873487968),(1073,140202430939295),(1074,657604719426961424),(1076,3416421),(1077,3449189),(1078,3481957),(1079,140202833797270),(1081,467977909209871162575600205856),(1083,3449191),(1084,3481959),(1086,855784546662424726),(1087,1794196),(1090,38388006967746293204910118),(1092,126457663250599),(1095,8620598554945877501520764572459049),(1096,3481969),(1097,16980517083),(1099,124826092412252981700476978),(1100,15385052987364376748073),(1101,299617157098853693286259228704),(1102,828762948898177174),(1103,126034354072493372836585513),(1104,314473344264642967556124311583),(1107,314474553374993101358751350844),(1108,77077323003645814291841183),(1111,11806488226453558583313),(1112,125352446599209),(1114,15369216133),(1115,1441221704109490207),(1118,15790975927630359339028),(1126,702640711069343772),(1127,139101979812013),(1128,68915560935102388437680265),(1130,7727890247903465320234632484626505),(1131,1032479775680835256239520129065),(1132,1040449173747368008),(1133,15435874391),(1134,1117012568181407864),(1140,8855477605106101706898),(1141,2150158270771006118243477641109550),(1147,1121528264047493288),(1149,15237582629114559127646),(1152,114852565098911132782436397),(1153,1080990918591832221),(1160,14093884498193834369118),(1165,13208413752811003355174),(1168,124826276857169123924820030),(1171,1040432131384615062),(1172,711649014467035166),(1178,4464643549974282149956),(1179,4686036011203080994878),(1184,8301958157414907936913),(1186,15053034108739421585474),(1187,127008022913159),(1188,14093884489946423025695),(1190,108203546837467422882455593),(1192,309520675531379683284700364822),(1193,4612194980714644938793),(1194,13208440776058035019846),(1196,8782575547291691768124030245576745),(1198,11474446838078146199614),(1200,77078282130749906077515828),(1201,107598678099293235598630980),(1202,14020088513049668231213),(1203,11437553347727475490847),(1204,126458266828947),(1205,1116972980930379849),(1207,4464580473187998277652),(1208,37782658519626953905217568),(1209,63477898356985088577031112086896042078),(1211,38387564200849226951163935),(1213,4686036011203080773682),(1214,292173496529775496914872295446),(1215,1261089811427672072),(1218,1144037465621373086),(1219,136905104335045),(1225,8486470663285670854790),(1226,11806479210458210877493),(1231,4686036011203080978492),(1232,314473646274736963220564008998),(1233,14899929111),(1234,1148541615004549255),(1235,125358687854692),(1236,626466879183578565425298210978),(1237,9408979014205570556066),(1238,136904768413748),(1239,314473646385417427662821318694),(1240,2531777676972748915800324392997263833619170441431098130498),(1241,14905541226988472623148),(1242,38388007008281436214435871),(1243,1148549861811667163),(1244,8458079279276121550873565743300653),(1245,7748648029807043737515856499236886),(1247,1139536064412975204),(1248,1000352269977598010409617891360),(1255,67103463518288104782012558),(1261,11363757328498919055401),(1268,1085494519158989007),(1274,139104328908948),(1276,1026874047126208553),(1278,299617156655956188533887336477),(1280,314473344264642967556929617951),(1281,9408663734191356371094),(1282,314474553374930017424165298198),(1283,7748766872050815147554488925601854),(1284,299617157098853693286393544736),(1285,10920981455571303825425),(1288,1116972980930379896),(1289,108203399286036679835312166),(1290,1482899),(1292,9335174030110768922792),(1298,125908510998661),(1307,108203214755541699262930991),(1315,117658347823127),(1322,299617157098894247123717963793),(1328,1148557008301383839),(1329,131956831232041),(1331,15237582630762551107615),(1333,111225787599531549271654441),(1334,5172583969358076896419974768468118),(1336,440756830163169145189180882972),(1338,1148550411231420561),(1340,9408924972110560288927),(1347,111225787599515054718165033),(1348,139105000063037),(1349,828761848849604741),(1350,114852565098911131977130029),(1351,6936804533563372576901),(1352,14093884498194169839678),(1353,14093884498192558907423),(1354,139104932896916),(1355,1148536116574019782),(1357,3383607),(1358,47757255910775859194552373),(1359,3416445),(1360,421971238626495623837783361260723659489286),(1361,14093884498193834369086),(1363,77078356052838589796892830),(1364,968375087236694163),(1365,115463853326544816277217311),(1366,139101174210708),(1367,16980476052),(1368,11437512784544503603222),(1369,8302034744997187920017),(1370,17114833132),(1371,3383679),(1372,3137917),(1373,56826191963905616159858828),(1375,2535603292889062664220725840937040),(1376,1387177408264028189),(1377,3800484172986658922518),(1378,1724945185656176744),(1379,17114833084),(1380,9150310206077084893214),(1381,47152792874854010675699743),(1382,2150173131189928875084353894891550),(1383,140202833617055),(1384,38388007003775639509983263),(1385,1441221704109391903),(1386,2548021),(1387,9408668240540568117398),(1388,8597047495454515265576),(1389,3137895),(1390,38388006967746293205024816),(1391,819742003734560901),(1394,93696104915636158239940630),(1395,2535603293493525574025291447631910),(1396,2629943),(1398,118209580859538),(1399,11363739315200122454036),(1400,13245271212161739063376),(1401,139104396026044),(1402,103366442524819),(1403,896315842521899142),(1404,631407152995754114171500994708),(1405,139104999710901),(1406,255046176052570540550318596104),(1407,1761428),(1408,14362673192),(1409,16980025501),(1410,2150190453584585897409895756611588),(1411,105015844151461),(1412,3416373),(1413,139104395829436),(1414,3137857),(1415,279804976653788186213557207060),(1416,115459204999266211096936499),(1417,3449209),(1418,140204712902818),(1419,1026907584580100126),(1420,125352446664809),(1421,33854018585804027250196524),(1422,3383655),(1423,3210026235790281318431),(1424,945851176566060885467527635054),(1425,1387137825576951828),(1426,8523395679379461947524),(1427,122060220416132),(1428,314474553079777614144353992736),(1429,14899929250),(1430,4612235510911798231069),(1431,126035128867289459990233148),(1432,309521886338902304169849552916),(1433,10603995166),(1434,14899929238),(1436,38385793119740276106379296),(1437,314474553190408538990710325280),(1438,1337602078234935316),(1439,257511175503540295367743766536),(1440,1139536614437535924),(1441,314470321470415540720478142508),(1442,1085491220153868433),(1444,140204713033950),(1445,38387896201690914952200230),(1446,11806208975238779297813),(1447,11363716799950899028004),(1448,1753185),(1449,15385147574505182167100),(1450,126035128889807458127020068),(1451,828762948898160788),(1452,1139531116677685405),(1453,11806488200064608370720),(1454,11437512784544503603238),(1455,62871706505693199774892168),(1456,11437553318590417379366),(1457,1139540462526840982),(1458,6789226077373397647508),(1459,77077359874610465344946338),(1460,15302541516),(1461,12214526006),(1462,75262642858011976906588310),(1463,8486470663288824971398),(1464,14020097521899197399100),(1465,107598124629397786098835497),(1466,72846082535910472508784797),(1467,8855464076159572877366),(1468,314474552304843223513463832608),(1469,37781330218939061262123040),(1470,287221736446443471758726266900),(1471,792358399828260159625506553904),(1472,1085498367650955437),(1473,1040449725516660871),(1474,62871706577752443885592718),(1475,314470925933374897526839713823),(1476,37783433354935644281241632),(1477,1148541613997547665),(1478,1144046262788145329),(1479,1026920778719633462),(1480,111225861386506744799698991),(1481,1080989263283986504),(1482,16912449633),(1483,1040449725516734599),(1484,846777897297813668),(1485,1139543209829318818),(1486,76473819441644812828483746),(1487,1121496924677243028),(1488,117659019059240),(1489,1040423327975784488),(1490,13134545706772720951337),(1491,108202698242201285109932073),(1492,869298643609600052),(1493,851279847053607069),(1494,136904567095465),(1495,1121499673590669445),(1496,828761849185280148),(1497,11437553318590417354790),(1498,79172421296209),(1499,1121499673590669476),(1500,1121500773102297238),(1501,846764701413154949),(1502,1031425481885761669),(1503,105563586043937),(1504,1720444882952634419),(1505,11437373174605322436639),(1506,140204713033918),(1507,100066162040855),(1509,1720341),(1510,1044961022799282309),(1511,9408965508355497320607),(1512,89464237222577360865640456),(1513,62870636653085369849487502),(1514,126035128835757662777286697),(1515,500944830249556484759200505876703185543176),(1516,1026940575633998021),(1517,14093426709),(1518,10920927395334150496294),(1519,137454121574547),(1520,1148548761762881695),(1521,14020088513050473963612),(1523,14020088513050473570349),(1524,1441187618913329169),(1527,111225787599531549271793705),(1528,1013428127618302111),(1530,123709487833238),(1532,1212485),(1533,1013428127551512736),(1534,93696104915653750560301097),(1535,1835095),(1536,15034138720),(1537,14430011540),(1538,1441220604597764125),(1539,3137893),(1540,1441240395807178812),(1541,4686035992508765798431),(1542,963856087936049173),(1543,138553766912117),(1544,10920940906132697063462),(1545,10920981438529343397926),(1546,14093884496544566927454),(1547,7748766872050815147554488925798470),(1548,314470926191642825358326612016),(1549,2576175540341064627155384631164976),(1550,2576165636215955190222519139557405),(1552,1823994134915096582),(1553,117658348609669),(1554,6936754982421794029713),(1555,113263389081735),(1556,2535581006341135292622127065735221),(1557,13171538285660035973180),(1558,1040455223410835663),(1559,118210789040275),(1560,14430027926),(1561,9150553435095270719608),(1562,9408965501208202059959),(1563,1144050653183565944),(1564,262472305979671133941301526556),(1565,9664012297),(1566,68009198625294443101831325),(1567,60150848751903525773131908),(1568,314473646385417427662821318697),(1569,11438129865658947002390),(1570,869294245831614633),(1571,132506252460239),(1572,287236245327382478658266857508),(1573,9150409306713055330424),(1574,8523251546600273862791),(1575,1085491220154278048),(1576,1085491219684516000),(1577,123709756727456),(1579,1459208065542299657),(1581,4807240596137916488540355744268317),(1582,126451958226985),(1583,1139548160853319868),(1584,1044962122310688903),(1585,262463238002884740210099412996),(1586,1044961019980849285),(1587,4169419059958408093725),(1588,1787965338030366724),(1589,8301967182756440096913),(1590,549700692145365843257385468049),(1591,108505778314892924187762710),(1592,9371810785588952809630),(1593,69521425950599287018021011),(1594,314473646274736963223181254703),(1595,7727890247903576009709022910128169),(1596,1076461478293684399),(1597,828762948898250902),(1598,1085498366040080493),(1599,108203214782563847118823462),(1600,1040435979809628329),(1602,1720444884026351671),(1603,6288178391236706028203118634131497),(1604,7464558159129905195981896342634544),(1605,9371774752393350267028),(1606,11437553330685716389941),(1607,140203907621071),(1608,77075810226509984157679766),(1609,6936718953624775065733),(1610,16712007752),(1611,16711688373),(1612,71939646596776408078729384),(1613,1139518470817554580),(1614,6494006103054195196039),(1615,16643981399),(1616,1080943080238358569),(1617,1022569606016082725675769102377),(1618,1139516821281816738),(1619,15385147558008749203492),(1620,10920936402533539455012),(1621,139103859155163),(1622,14093884498194169970750),(1623,9297978754048064987190),(1624,9408924967160140628130),(1625,1134992872836702269),(1626,819741998432395327),(1627,131949516365865),(1628,8892199939423304261792),(1629,1130533264211607716),(1630,104465954168995),(1632,14093884498192089202719),(1633,14093884496544566927422),(1634,115461677007078480159907902),(1635,9335178533161177743570),(1636,1148557009308385490),(1637,34156139369260885760835601),(1638,16643981409),(1639,846777897163571333),(1640,564557484216872355952596328596),(1641,309512817329044202414858731528),(1643,819742003734659205),(1644,1787965339640979460),(1645,15033098312),(1646,99515802632220),(1647,9408884439714182652111),(1648,13208332683068297371689),(1649,11806425149670160670752),(1651,139104395632813),(1653,1396180759832092691),(1654,7932969247590541836447),(1655,1117018059497611305),(1656,139650191532151),(1657,31133566403653505653219348),(1659,1139543212782297220),(1660,886400735277397602011667947561),(1661,131956697145449),(1662,14094344349),(1664,74961333834901890245099640),(1665,136353804632183),(1666,2031713),(1669,9408965504507206557855),(1670,869299193969549462),(1671,14093884491595489198127),(1672,15101190304),(1673,9408852905719624155286),(1674,11437512784544503578655),(1675,1135039063399170237),(1676,115758115495227372037423126),(1677,107599010140684363347304516),(1678,16712081577),(1680,14020097521898996146236),(1681,8412661156899544367261),(1682,631425288912419899384035377314),(1683,14429888669),(1684,14020088509750529458235),(1685,9150553421901131186296),(1686,14093884496544902029359),(1687,74960485212607560323203220),(1689,32702415028987521927355516848328005818250493804588),(1690,1396185707164639263),(1691,14094316844858177626215),(1692,72543150154257864512987270),(1693,58337423119986236008480930),(1694,108203214755541699464142895),(1696,9408924972660920287408),(1697,107598678076773038438522948),(1698,1085491220154261664),(1699,123709018054801),(1701,11806488233050628382752),(1702,72846082454832482526281868),(1703,11806479192865621934111),(1704,8523251546600273993878),(1705,3984960646211910934569),(1706,1040455223410417811),(1708,14130777965446639697951),(1710,10367538570177045381128),(1712,118207567093831),(1713,285857938298936282707408083334315654616395251412582444),(1714,21103786617748996635683662992473661471),(1715,11437512780695877238815),(1716,2271899778577775274351287710793772),(1717,14020097521898996146268),(1718,9335137994714465665188),(1719,981902380337037398),(1720,292173496603584993957834391574),(1721,1148548762098712766),(1722,74961592138865116760277112),(1723,38387896273750158593155101),(1724,1013429776952729672),(1725,13245293703768039637030),(1727,15436906723),(1728,148380726276937133354443399985792811409452),(1729,5152356030023180206816579912515638),(1730,16980148412),(1731,314470925933343350887830331423),(1732,11843381719552337100862),(1733,287221736446443472858439221268),(1734,309521886338974364513270726688),(1735,16711606453),(1736,1013429776952729733),(1737,314474553190408538990576066592),(1739,7932987261437885997188),(1740,1855518784765689888),(1741,15235317908),(1742,89464237222577361335427080),(1743,21104030026474001425656910898503426065),(1744,1761301),(1745,1004420922859913246),(1746,255035295425001063863829135382),(1747,31133566412661804285370376),(1748,16711688244),(1749,1400637077774827528),(1750,125908712874190),(1751,2109625634075198725154377962881032),(1752,9408965509455546138830),(1753,1139543212379906212),(1754,136902150586440),(1755,14093884498194169970782),(1756,7564011834922329342097),(1757,140204713058509),(1758,6789217068525882196125),(1759,14362091606),(1760,421967749342159459622661963987299036446724),(1761,89464975227449398050234376),(1763,38388006967746293205008432),(1764,11437512786193771044895),(1765,130307430326404),(1766,59489565169092874325779411905010057288),(1767,11437445232199360462895),(1768,11275083816),(1769,108203214755541699263078479),(1770,12214607926),(1771,1396151622304055327),(1772,131951932645510),(1773,2150190453584401461496005454520324),(1774,14020088513050138124341),(1775,131407076188294),(1776,131407277514886),(1777,1144052860663316671),(1778,2576175539736601708340871393149008),(1779,117660630065216),(1780,139105000104165),(1782,1035946125889290374),(1783,11275280424),(1784,14093884491596093440062),(1786,13134969046239419998249),(1787,1085497268072390820),(1788,6198813155830516449320),(1789,52896666541324006669254792),(1790,815243901531111464),(1791,136902150258742),(1792,140204712665245),(1793,1008926177124515936),(1794,314473646385435442613838397520),(1795,1761476),(1796,1035925232349929606),(1797,139103322202327),(1798,8449437547608159789189),(1799,118210789040263),(1800,107598678099293235598630948),(1802,15033876534),(1803,4612194980714980483113),(1804,1720453),(1805,122060489285767),(1806,4464643552723396763715),(1808,1148555360108077278),(1809,59488916131983744046680402108340305926),(1810,1139536612759609513),(1811,1148550411231813822),(1813,1396180210076278806),(1814,9932816456),(1815,139104060186781),(1816,1080982120351064196),(1817,1148548761964232863),(1818,1148550410023714975),(1819,9408979014204631015586),(1821,1013431975841890449),(1823,118211594543254),(1825,11437512784544503603231),(1827,77077913344504263832076450),(1829,13245334237813953413158),(1830,14093884498192558989367),(1831,11363757332347545362452),(1832,93091568047714663261249556),(1833,1139534415481462938),(1835,810733704968315012),(1836,14899929286),(1838,1148550411030487230),(1839,138003609215111),(1840,122060220809351),(1841,1441187619047702557),(1843,11363739317949035880468),(1844,262463237744553761983627837444),(1845,140202833797328),(1846,136895036653622),(1847,9408979019151762096290),(1848,1139548157497426082),(1849,11806488200064943972400),(1850,1148541614736162970),(1851,314474552304843223513463783446),(1852,16711688361),(1853,16980254925),(1854,1693419988264484965),(1855,519969877746984525451743346720),(1856,89767096033440752204529702),(1857,886403455877045606638934573094),(1858,13872514559911377379369),(1859,2535600817613557656686692804059165),(1860,855785096552194183),(1862,108203214782563847118413862),(1863,15435874401),(1865,8412679160296561352741),(1866,16845930644),(1867,1148541614467727558),(1868,16711688375),(1869,132506252402895),(1870,15301640289),(1871,8377402724799867251619418779992086),(1872,122060220588179),(1873,11363649242107862130708),(1874,114859316620751259287593005),(1875,16980476083),(1876,67103316016394208050987140),(1877,111225344864161882050388047),(1878,933445177517486532621052477519),(1879,864795044384989340),(1880,77078245444448234050519202),(1881,11474167580812160262173),(1882,292173496529775496914805170198),(1883,115461875736709),(1884,93091014645392451370721300),(1886,14020088509751603241019),(1887,13577884568688433569833),(1888,138555176222816),(1890,1071984270166999175),(1891,125908712833230),(1892,11437445230550093045801),(1893,11437445230550092947487),(1894,2576123542324171682469133957726216),(1895,4259615217133407037068699517697311712884391967),(1897,11363487112520941248532),(1898,1148522920622260288),(1899,126458737123534),(1900,14610298723676822274079),(1901,15089733919010300411908),(1902,8191322731717166416004),(1903,108202919607636518030991401),(1904,9335183037310225391812),(1905,1085497268072390852),(1908,981897982156013608),(1910,132506252337311),(1911,14020088505352482988085),(1915,139104932987028),(1917,2576153250165031468994611160285204),(1919,139104328909009),(1921,4888516330822665503396764843049092),(1922,8264965591174996852832),(1923,115457101795695841719599151),(1924,16846192844),(1925,1013428127752904839),(1926,8892375605650314879142),(1927,9150598490336890331256),(1928,132506251952273),(1930,1139536611484385437),(1933,3023169),(1936,15348222528170928521238),(1937,111225344864161882049978405),(1938,14093884494345342009395),(1939,108203030288100962167349295),(1940,13577312604388730724400),(1941,1148555357825917087),(1942,9408956494009484279928),(1943,9408915964910768808070),(1944,1121524411662123080),(1946,6752310067929776644246),(1947,132506252320928),(1948,126456051982423),(1949,140202833338525),(1951,13245334264205454065726),(1952,51181200588555842052574401777100816388),(1954,16711606441),(1955,9335079445720085242036),(1956,314474553190408538990575878175),(1957,140204712779966),(1958,9408979020254427988142),(1959,9150666049822886010953),(1960,8855193845888011018268),(1962,124826276857169123925016614),(1963,119860593524808),(1966,38386863053417298511839264),(1967,1008892084880941089),(1968,63473212966837899587181743815665393708),(1969,14056927926662725967904),(1970,2150098845719558045365482201071620),(1971,139105000005837),(1976,7084410015749225414812),(1977,8523220018653901873302),(1978,14362288214),(1979,1013428127618293917),(1980,111225861422538290866479152),(1982,1130507972356915350),(1983,93091567993669817861308421),(1984,9150310227521655734288),(1986,8194407950801318875095517702299680),(1987,123709756276895),(1988,1022421581367271574),(1990,65894058146376852752597022),(1991,11437661439067005837365),(1995,51177428023221085793878941840464576518),(2001,11363716799951167463444),(2002,11474446838078146068542),(2003,2031703),(2005,136349911539740),(2006,89464347903048400192700433),(2007,981897982156251268),(2008,125908712800453),(2011,77078356138414129341022365),(2012,7674732831760427630725),(2013,93696437024583479422476329),(2014,62870046294216368882516103),(2015,1607818055877165076),(2017,257509664014224383754369138696),(2020,5387052824449145184297),(2022,136349106503689),(2023,1144019320927789214),(2024,136904567169193),(2025,139104932896956),(2028,1139540460781707421),(2029,1148550410023739551),(2030,131956831748201),(2033,37056449636267300702109819199862964360),(2034,1085491219147260063),(2035,11806488200064071442464),(2037,4543700508048247943509575008264255),(2038,8855301950424768430248),(2039,648557933122428969),(2040,69520835582720337681768598),(2041,16644751446),(2042,123709957873821),(2043,314472437607126708736328433696),(2045,37783470270965980770877486),(2046,500914421643819640010504582637496452988972),(2047,314474553079777614144354091049),(2049,4686036011203483729982),(2050,269902968640626434001976442908),(2052,172881887584468717800025651669693069017118),(2054,2150170653798176453410861072367660),(2055,108202919607636518232317959),(2057,631422266302677912840251293830),(2058,126457864577158),(2059,17046683735),(2063,120410952949910),(2065,17046683769),(2067,1387177408263913501),(2068,10921017467326362361892),(2070,4686035980413466746909),(2073,314474553079768622890031177759),(2074,13171547294508356788286),(2075,314474553190408538988696821789),(2076,38388006967746293205090369),(2080,8523395679379462021252),(2083,945854888264523908),(2084,1139536064480288925),(2086,89464347867006408832720904)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2739506 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2412261c58d0af9 0x287c38784451e76 0x6541ac87c28997 0x18f426544cf8e4a) (w 0x130c1e78f451386 0x1ca423b8a1b099e 0x2a9c1b78ac68997 0x3dc0c789511d82)) (q (w 0xf3c26784cb1256 0x11dc50d858d0986 0x10647a289c30e42 0xdbe3948f310b52) (w 0xdbe1b78e7913b9 0x348223bc3590329 0x133e48884cb9572 0x1346498858f1461))) (q (q (w 0x258c36a81db0941 0x19747088c751c0a 0x2f9c38688690d1a 0x24444628a9f0e6a) (w 0x163c50d41db8c0a 0x202c69a8c8d1256 0x27741ed87731196 0xd641ad89c3032a)) (q (w 0x28b4346872d06a6 0xdbc0128a21144e 0x1cd45c444a18ad6 0x128668e84a089b7) (w 0x1b0c41182631365 0x22446e68aa31c22 0x22ec6e98ab710d6 0x35ac55f88b31172)))) (q (q (q (w 0x1a3420d85c10e32 0x98e39a86050cba 0x288405d8d1d144d 0x27741ac8195004a) (w 0x28b41a989c306b6 0x205c45744ed86de 0x32342798a9b144e 0x35e450d8f5711be)) (q (w 0x4d42d98b2b1cf6 0x6544ee84ed1d82 0xd4c1ac835b1386 0x28b44ab84a10b52) (w 0x30a21acc72d06de 0x2a8a1b7c5c10c0a 0x12861f088b7161a 0x13b628a81050a59))) (q (q (w 0xfb440588cb1545 0x65c46645039a6a 0xbc41ed8b7c8a0b 0x1c2c2e081368a53) (w 0x27245bb86050d1a 0x20fa09bc9d11396 0x26c22bec1050216 0x2f8c55f88b309d2)) (q (w 0x1c64346865d0c0a 0x15b2274c7350b82 0x13a42af85ab15e2 0x170438c89110936) (w 0x1a3432e87350c0a 0x19840ec8c488937 0x6c478844e9857a 0x27c7f6815a8adb))))) (q (q (q (q (w 0xf401a8fb90172 0x281a01ec0870346 0x169e465887b0e32 0x942d08fdb1dad) (w 0x2c9c09c8ade8b57 0x16ac1948943166a 0x163429f898c8b57 0x36d45d086bb1b6a)) (q (w 0x14ec6da45bf8d76 0xecc0ca45d38d76 0x174e2e9898a8767 0x16fc74c85ab1301) (w 0xd5c0ca45ab8ba6 0x56635d81588b7f 0xc647a345d3931a 0x18062e985d986ae))) (q (q (w 0x3e1c79b8fe51dd1 0x11ae20c891f08d6 0x18be6288f371dd1 0x23e44c581b318a6) (w 0x200c5848ac10a76 0x18044cd846b1a6a 0xd5c4c0819505e2 0x267435d8db506a2)) (q (w 0x11ae39685d30b56 0x6b429d856f1315 0x1244106456f9312 0x942c389b6841b) (w 0x26a4281899a8b57 0x325c3968641032a 0x267429d898b0e52 0x265c01289911286)))) (q (q (q (w 0x26042b7891f08d6 0x2d022e9c9891d32 0xf3c26146019356 0x14ec54d898b1c86) (w 0x26443908ac10fea 0x18ce1788989004a 0x23e47fa858d1741 0x654300899b0c66)) (q (w 0x1ca42d583570c82 0x26044c485d30e5a 0x11ac01289431d32 0x346a1abc56f123e) (w 0x2ae46b5446b8c0a 0x4f224dc70b0936 0x6644a4413d86ae 0x2a5c26b8b488333))) (q (q (w 0x333c0ca43578b3a 0x2862d180a08adf 0xffe7218ad507fd 0x168e3308f230b9d) (w 0x174e05b802f00fd 0x26ea300c0e71bf1 0x22b4451880b156e 0x652319c71d07b6)) (q (w 0xe4414046379a4e 0x2364c1874f011a 0x1e6a329c4f90b65 0x165c76b46618e1a) (w 0x1afe5dc81948d6f 0x65224ac4950d6d 0x2ebc0ca43018602 0x2acc04c8d388d6f)))))) (q (q (q (q (q (w 0x1b26635817d0302 0x3de2074c0e90d55 0x36c1c646ab84d6 0xef40ca438d832e) (w 0x7ae0f58194877b 0x6520f0c1e10329 0xc8c0ca431f863e 0x1bf654581948647)) (q (w 0x652190c3210329 0xec40ca434d869a 0xc9619281948763 0x652193c3270329) (w 0x2a3c0ca473f9576 0x3b618480ec8edb 0x652072c0e50329 0x38c0ca40df81be))) (q (q (w 0xc6e18d819481c7 0x652075c0eb0329 0xd540ca431d863a 0x7960f2819486ab) (w 0x6521a5c34b0329 0xc5c0ca42fd85fa 0xbfe17f8194862f 0x6521d5c3ab0329)) (q (w 0x7c40ca41e783ce 0xd96184836483e3 0xd721b0c30906c1 0xc240f9435d8612) (w 0xf061e0819483e7 0x6521dfc3bf0329 0x2edc0ca47799732 0x1e965b281948f37)))) (q (q (q (w 0x6523d7cbab0329 0xc2406647c3973e 0x1f8e65c8194819b 0x6523ffcbb10329) (w 0x32440ca43ad875a 0x20fe63d81949023 0x652425ccfd0329 0x23440ca40d181a2)) (q (w 0x2306686819490b3 0x652461cd2f0329 0x28540ca48cd9a46 0x234e6fe819491a3) (w 0x65247ccdbd0329 0x170c0ca494999ba 0x254666881948b87 0x6524abcafb0329))) (q (q (w 0xc2450c49639c1a 0x26065ab819492db 0x6524c4cce70329 0x2bdc0ca498f9606) (w 0x26a675b8194932f 0x6524d5c3091d5d 0x322c0ca487d90fa 0x249e49381949363)) (q (w 0x6524dbc3091e05 0x2be40ca41318262 0xf1e18483c69377 0xc0a4ffce250329) (w 0xc247b843038612 0x28366228194940f 0x3d1a50acc810329 0xc2413c4a198612))))) (q (q (q (q (w 0x29ce1848b4084f3 0x65201bc0370329 0xe940ca4a7d98ca 0x216e42d8194874b) (w 0x7da545cd8f0329 0x12740ca41f78612 0xb6618482d8893b 0x395a021c3090085)) (q (w 0xc245764a8f8612 0x2a9657a81949533 0x652553c309208d 0xc24053437986f2) (w 0x3160628194814f 0x6520f6c1ed0329 0x1dec0ca46a38d46 0x1f2e18487ca8ef7))) (q (q (w 0x652559cbbd0329 0x34ec0ca443b8876 0x227644e81949573 0x6522b4c5690329) (w 0xc2446c43cb8796 0x129e25381948613 0x6520bfc17f0329 0x87c0ca415382a6)) (q (w 0xe601c8194843f 0xb2a074c0e90329 0x2b320cac57f0af2 0x73c18642cb8992) (w 0x424081884891b3 0xb0c7e8898a9577 0x133c4708c1b1462 0x138c27d860f0d1a)))) (q (q (q (w 0x286c390856b147e 0x27142db8acf0b7a 0x2af60128a331d32 0x262c2718d9f11c1) (w 0x1c647e885bd02d6 0x2afe0128a330d1a 0xb7a56fcdbf145d 0x2b8617883351f76)) (q (w 0x1e3c09281410179 0x304c80782b119b2 0x17b43788a1b00ee 0x35b451c86110d1a) (w 0x27dc51a81cd03a6 0xcdc100872105e2 0x28cc1ad898b0832 0x200c2df8387004a))) (q (q (w 0x1eec40388790fba 0x184474140bd9012 0x32a41898db50dc2 0x28cc1008721017a) (w 0xbc47518a31004a 0x262c2df8419066e 0x201c43c87dd06b6 0x5065638a3e817b)) (q (w 0x18443468e81045d 0x18e40df81f28de3 0x1b843788a391ada 0x740e9806d0626) (w 0x9451982010e42 0x3a8c51881410ed2 0x16fc20c833705e2 0x317a00ec35b1316))))))) (q (q (q (q (q (q (w 0x2b820dfc6391dc2 0x27dc51a8387017a 0x9451982010e42 0x106419b81410732) (w 0x741ad898b0b7e 0xc4c64283a2803b 0x232c2f686e10622 0x28d4403880b10f2)) (q (w 0x1d3c100872105e2 0x256c78a8283027e 0x6fc51c868d0c22 0x1d9c32d8d531462) (w 0xcdc1ad898b0b7e 0x28fc0128a330832 0x28ba05ec3bb158e 0x9dc05188e11996))) (q (q (w 0x3cc07d81a51542 0xf3c1f2892d01de 0x28d45ae8d67066a 0x28fc17889f712b6) (w 0xeec3b3865b158e 0x2f40698c9a8147 0x28e46b786110146 0x28c40df8f150cfa)) (q (w 0x1d8c32d87431aa6 0x1c842df895b0ece 0x262c20c83370402 0xeec0128a3306b6) (w 0x34c5568c0c8147 0x261c3b340bd8b7e 0x2f46798a31037f 0x106419b85bf05e2)))) (q (q (q (w 0x28cc22a835b1316 0x2f1451f4277804a 0x1b842f6868b0d1a 0x9dc1bf842b0622) (w 0x21e44b68a390c22 0x1c8440188071612 0x2f46798a310402 0x106419b85bf05e2)) (q (w 0x28cc22a835b1316 0x12dc0964277804a 0x2ad43a08f2b10c6 0x1b45704399947e) (w 0x8be116822f0576 0x2a8418687fb0fba 0xdfc652839907ca 0xf3c4fb895b146a))) (q (q (w 0x3cc6b3892d16ba 0x1c8413b833501f6 0x25b451c86110402 0xbc405e8cf31462) (w 0x115420c83370b7e 0xd6c4c580251466 0x2f46798a31037e 0x262c2df82f108aa)) (q (w 0xcdc0128a3306b6 0x32a450d40bd8832 0x2a820dfc7fb0fba 0x19f455a427787ca) (w 0x33406787031afe 0x32941d482a902f2 0x35bc56384350776 0x3bc7a58bc510c6))))) (q (q (q (q (w 0x359c19a8c87125a 0x16fc178835112b6 0x106419b82010e42 0x94519835b1316) (w 0x17b2067ca3f0e82 0x28e434586e10c22 0xdfc0148bc50622 0x28c0a08e37181a)) (q (w 0x11458488791462 0x28fc0678803100e 0x1c842df82f112b6 0x262c20c83370402) (w 0x2f40128a3306b6 0x761bf801c8053 0x1a342f686e10622 0x30343e88a390c22))) (q (q (w 0x21e451880a3120e 0x200c40380451612 0x80439085bf05e2 0xd6c4c58419066e) (w 0xa405e80251466 0x303400e830c808b 0x2a8405e80a3120e 0x3cc0148b5d07ca)) (q (w 0xcd407d89f7146a 0x1c842df82f1008a 0x28cc1ad898b0402 0x7620c8337004a) (w 0x32a46da8611045d 0x2a8400e87fb0fba 0xcd41f280f301f6 0x28d4014804516ba)))) (q (q (q (w 0x1c842df82f113ee 0x262c20c83370402 0x760128a3306b6 0x28cc1ad81bf1315) (w 0xa620c8337004a 0x12ca022c0771435 0x35bc50d8367157a 0xb0c47081a90142)) (q (w 0x1fec3ee80450462 0xf3c43180ef0c22 0x9dc51f8d67125a 0xa451a89f716ba) (w 0x2a6c19a80f301f6 0x80439082f10fea 0x94519835b1316 0x7451e8419066e))) (q (q (w 0x11411882b10b7e 0x33643fd87dd0c22 0xbc419a802903a6 0x9451982010e42) (w 0xd6c4c587f51536 0x27dc2df8419066e 0x12c42f14045946a 0x8c433982ab0db6)) (q (w 0x38d430b80771ade 0x11451c8db50c72 0x3a4c13b8a3f10c6 0x3cc07d8029039a) (w 0x359c19a83cf125a 0x1fec54d87dd16ba 0xbc44fb8a350fea 0xcdc10087210b7e)))))) (q (q (q (q (q (w 0x28cc1ad898b0832 0x328c3eb4029804a 0x28c47498bdd092e 0xbc44ed870d0402) (w 0x28e46da884f1316 0xcdc01480251466 0xd6c00e8a3d0832 0x244451f40458b7e)) (q (w 0x28bc7fa80f90ad6 0xb0c47081af0a7e 0xa456089071826 0x11435d801d147a) (w 0x202c46588070fba 0x1c842df82f1066a 0x262c20c83370402 0x286c0128a3306b6))) (q (q (w 0x28fc55f80148147 0x16245678d110ad6 0x212429f8a2f1fea 0x69450d8123116a) (w 0x2b0448380a3148e 0xbc400e8a3d0052 0x184420c83370b7e 0x262c0128a33008a)) (q (w 0x3747bf40bd86b6 0x210405e8a30819f 0x336415887e50d22 0x1144ed89f7146a) (w 0x262c06780251466 0x28f4386849706b6 0x16fc1788029003a 0x760518419066e)))) (q (q (q (w 0xd6c00e80bd1d25 0xa6396801d8b7e 0x3062022c7351659 0x15ac051c2c509de) (w 0x3bfc6a385b311c2 0x1114483853f145e 0x183c35d85c90e1e 0x2ec51e83db0d1a)) (q (w 0x1cb43f8835c817b 0x2f4518851f0652 0x34b4475414193be 0x3ab4361865906ce) (w 0x22444528a9f114e 0x2adc6db90031156 0x1c4439387531146 0xe7a0bcc7350e0a))) (q (q (w 0x15fc56683e707de 0x1c2460e41a58af2 0x540078f8c8353 0x3b2c3958ac6835f) (w 0x9451c8a330582 0x198440c41bf87b2 0xdfc5aa422f99c6 0x3094098427792a2)) (q (w 0xf6421342a98f5e 0xb0e3728a128563 0x146c05f8e611db9 0x21bc2c6850d0e62) (w 0xd463238c98866f 0x1f7c13b8a0b1f01 0x1a2c5358895111a 0x9f45328d0b06a2))))) (q (q (q (q (w 0x1bec37f82fd13a6 0xe5c48a82c10642 0xdfc1c888c3039a 0x1c2c4cc8cef0832) (w 0x9de53d8a590cba 0x7ac0fc8c4b1405 0x1f7c3578b67045a 0x29ac624889514ca)) (q (w 0x1c2c67789750d16 0x73417e8a590cba 0x1bdc37c88c30f0a 0xe441bf82c10832) (w 0x8b62068a7b1332 0x1f7c11a81cd1185 0x1a2c53588951452 0xb0420c822d179e))) (q (q (w 0x33bc52c839106fe 0x9da116ca7b1332 0x8b620c822d06c6 0x2de213bcdab1a69) (w 0x2a7c2c1427d8402 0x24ea1a8c70d1612 0x11aa1b3ca830a6a 0x2b545604399a06a)) (q (w 0x3b3a1cfc2f11a6a 0x157480443a38e6a 0x267c801893707cf 0x109c2b1899e884f) (w 0x69c6a24427872e 0x11161008a048857 0x1d9c3988cf71c0d 0x28f41b889d48b07)))) (q (q (q (w 0x379a348ca4d127a 0x1b0e0de892506e2 0x382c68882031f5d 0x381c39881ad194a) (w 0x2714491894b137a 0x189456246c38d86 0x146425b8a490eca 0x14b4701856b1736)) (q (w 0x32943888e3f203e 0x43446087090a1a 0x24bc4e3895f143a 0x1a443618a2f13c2) (w 0xfbc1f582950a7a 0x1b0e1e7828307be 0x381c71f82391f61 0x150c4ee46e18a1a))) (q (q (w 0x3c1a378c02513da 0x1c44174472b8e22 0x1d9627f85d285d3 0x35c23e8c57f1635) (w 0x28f23f8c2f1071e 0x21061bf83910ece 0xb0a265c4cb1545 0xf6c4d086ef1c96)) (q (w 0x268443c82c291d7 0x2d84346893d900e 0xf6c4d0494b87b6 0xa451d49518402) (w 0x80449e8ec892db 0x261e01489de927b 0x277c4c5cf7512d9 0xe960d683a4933f)))))))) (q (q (q (q (q (q (q (w 0x74c37981fd0375 0x6ee1868311039e 0x7f65e38a471389 0xbae288850f05d5) (w 0x182287c051068d 0xe44117406180be 0x8046ae8124845f 0x3cb42dd451181fa)) (q (w 0x230671888c093b7 0x230e3d781eb1185 0x28162bc857f1871 0x39420f5c1eb0649) (w 0x2a3c4b44a0b8e12 0x1cc430088d31052 0x266428680250a36 0xd5c6d646019bde))) (q (q (w 0x382c7858ec686af 0x18042868dd1131a 0x37bc4cc802511ee 0xc6c0a78a989053) (w 0x37444c685830c5e 0x20a439688930a36 0x446f789990a1a 0xcdc4ce46018c02)) (q (w 0x20a66e8898d1286 0x18ba469c9431655 0x23446588211812 0x3b1c28d8a910c82) (w 0x162c48f83e10b0a 0x260c469856b0b1e 0x26344cd850d027a 0x20a438c86011ba2)))) (q (q (q (w 0x37bc4cc80251322 0x2c046f789990e52 0xf6407f87f0811b 0x12e025820881ff) (w 0x322209ec3811f45 0x199415e84070e66 0x343a130c2611202 0x3940ad438187be)) (q (w 0x10bc2164407810e 0x10be37c852b0b66 0x35a427284c90c91 0x34b414282c28c03) (w 0x9442642858e32 0x2d740238ab08c5f 0x1bb469b86e6808f 0x2c66b46e78d1a))) (q (q (w 0x10d4396851e8017 0x1bb47e9851e8ddb 0x2136688858b1053 0x20a43988a8f0a61) (w 0x6cc42685b3099a 0x1bb43b144cd9a22 0x2da4376c6f90a1a 0x1336688848f099a)) (q (w 0x344426686ed0a35 0x1bb62c98e3a899b 0x124e67d84930aa9 0x14347058ec71eae) (w 0x20a6301853d1436 0x1cb41ac85d91fb9 0x13344148a29004a 0x394c066827e9053))))) (q (q (q (q (w 0x269c0f18a38819b 0x124c5ec427f8a7a 0x9fc7038e0b14e6 0x18ac30f8625011a) (w 0x9fe4148603099a 0x29ec5328b9d0119 0x186c30486230ebe 0x237452c8dcb119e)) (q (w 0x1ca4705897514e6 0x9fc3018e070e62 0x3d3a249c4cd1052 0x9fc41481fb1cf2) (w 0x947e88fdc83f7 0x10c53241fb83f6 0x7ec53d8a3b0c1e 0x7ee13f84931052))) (q (q (w 0x13c60f1860309e1 0x155473c889311b9 0x9fc0fd860305c2 0x188c4df427f899a) (w 0x7ec278827f011a 0x9e20fdc8290926 0x1bdc37c87431f62 0xc3c3388af31bd2)) (q (w 0x147a13cc4cd1316 0x237213cc2791cf2 0x37845b1427f8b0a 0x39ec33b85550dae) (w 0xb4446e87cb151e 0x2e6c705851b0776 0x25d4398850d0b06 0x176213cc279099a)))) (q (q (q (w 0x9e613c872d1a3a 0x329400b80130221 0x190c2fa86a516c6 0x16f421b85550dae) (w 0x19dc3b384f902e6 0xeec00c80ec8927 0x160c629851b1e6e 0x26da076c7310a1a)) (q (w 0x97c03e86d70546 0x2da424983931b96 0x10d421b87cb05b2 0x29cc18383a90776) (w 0x160c076851b1c16 0x3dd470387310a1a 0x9e4392853d0cf2 0x25ba076c4cd0652))) (q (q (w 0x34c096820306fe 0x381c286851b1c16 0x3dd407681fb099a 0x80c6c241fb8a7a) (w 0x10d4539866a84f3 0x124413c8c9f0e5a 0x7ec4b680ed099a 0x7ec64f896c84f3)) (q (w 0x28b46c3892a85b3 0x23429d8db51442 0xd6c21a8f870ad6 0xb6439681350b56) (w 0x9e409687430ec6 0x3b4266896d0086 0x3dc13b404383f6 0x34c541893b1f9a)))))) (q (q (q (q (q (w 0x33240c181ad0e5a 0xcb43358a1913ea 0x10c2868e0b14e6 0x10e07684cd03f6) (w 0x1d9c33b8af316d1 0x10c4ab86f903a2 0x27fc50681ca81db 0x255c37d81d10ece)) (q (w 0x327a09ac0ed0086 0x262c29e830f1fa6 0x4d602181d1026a 0x80c46883b50899) (w 0x6c09a8e070e62 0x7444ab86f901da 0x2c5b740ed8086 0x11dc396400b8012))) (q (q (w 0x1d8c1018f08826b 0x16541e341cb9b0a 0x53c2d980bd147e 0x3bdc3358eff1472) (w 0x1ca451981cb0c7e 0xca451d8025026a 0x150c0768a3113be 0x3bb47f140bd8a76)) (q (w 0x35bc01a85bd0b66 0x12dc6e586cf0d9a 0x224c2908aaf011e 0x19044c783bf0636) (w 0x1cb439481cb06ba 0xca41878a3b004a 0x3dd40fdc0bd01da 0x28a101c0bd061e)))) (q (q (q (w 0x62407f40a38d1a 0x26ac3b140ff8e46 0x255213bc7411e9a 0x1ab47a642798dea) (w 0xb6673784050d66 0xc3e17e89bb067d 0x86e087821b1e69 0x2c7455b82c31985)) (q (w 0x3a14046432d8d1a 0x17ac15a804a8753 0x1c1474343bb8bda 0x6ec58285ee878f) (w 0x1bcc17982f503a6 0x185c188830d0dd2 0xbc406d8a0a8377 0x17f479785fe886f))) (q (q (w 0x124e31188988923 0x2d6c110811b18dd 0x254440b87d70586 0x1844160868d065a) (w 0x9451987211472 0x286a08dc22907b6 0x8a418c872503f6 0xd640f180bc83f7)) (q (w 0xc0a05ec1fb011a 0x6ac09280ef18e2 0x3c444d58c0d0306 0xafc47084ff1a8e) (w 0x1f645e88d9d03f2 0x72c1bf88990f6a 0x1dc39686cb069a 0x180c31c8a311436))))) (q (q (q (q (w 0x6f404689df0e52 0x256c05e89c50fda 0x3c6c67140bd95be 0x3f4c51f837f0512) (w 0xb040128a3308be 0xa44ef80bd1472 0x19046df8a2f011a 0x78e05e8729004a)) (q (w 0xf3c0fc8a8f068d 0x34443b78c11029e 0x29cc55b87db1436 0x28c438c868d1c32) (w 0x1ccc3a188171036 0x338c5878a3f0df2 0x1d9c55a875f1d4e 0x34c0f1865b1082))) (q (q (w 0x9451986111dee 0x277c05e8a390582 0x36fc517808d0052 0x364455d41e39516) (w 0x256c2dc8c6d139e 0x7ee204809f049a 0xf411b850f00fd 0x3a9c25d80b1016a)) (q (w 0x4b433e808b09f6 0x27c20481fb0b12 0x2f4012895b1e2a 0x24b40cb89070dda) (w 0x277c0cf88e1031e 0x28bc0f181830052 0x5ac09641fb9b7e 0x24b437681fb041a)))) (q (q (q (w 0x65c0c788e1120e 0x28bc0f18183033e 0x2f401489df1b7e 0x24b40c781be83c7) (w 0x28fc4ad8b150b2a 0x9451982010236 0xa44ef808d017a 0x6fe56f81e3138a)) (q (w 0x1d0450d83b70965 0x159c74481f683c7 0xd4c63c8c230192 0xf644e28ab516da) (w 0x78c496898b13be 0x1e04126829d0546 0x944ad83cf1e9a 0x3263a081bf017a))) (q (q (w 0x324563837f1ae1 0x1c840fe892d031e 0x271417880251466 0x3247a281be8193) (w 0x256c2078e708193 0x261c3a080c903c6 0x20aa064c1bf026a 0x4d40df41e383ce)) (q (w 0x7de18a876e826b 0x286c0a08f451389 0x32451f81350052 0x28cc05e8a39037e) (w 0x34643b84029804a 0x3261018a1a817b 0x30c209ac0291fe5 0x91c046405580aa))))))) (q (q (q (q (q (q (w 0x6fe0f688c08283 0x24620f3c1e70119 0x7b647a88fd15a2 0x9420fdc2d10881) (w 0xcb44454203976a 0x1a341ed82010892 0x1b8c3778b52841b 0x8862118d711032)) (q (w 0x288211bc6fb0641 0x2eb40464247804a 0xb463858a5884a3 0x18444888adb1dbd) (w 0x331c3af43038d1a 0xc6606981ba862b 0xd665848bcb1c9d 0x11260ea8b3d1b39))) (q (q (w 0x2bba22fce7d143d 0x166470144b38f46 0x132458d44bb8b3e 0x2f04278c787099b) (w 0x1b0c783450f8dde 0x88e25282228bb3 0x129638e8fa51561 0x340c2f7c0251465)) (q (w 0x29922fac3290e42 0x1eba312c60f0c4a 0xbf465e833f041e 0x2164057462b8696) (w 0x93404c8224815f 0x10342d083c90302 0x190e27d8b848793 0xddc05b84f5184d)))) (q (q (q (w 0xa742ab8eb086ef 0x5540a589a5049a 0x4405684fb01d2 0x1d1c00a40ad8502) (w 0xb9c14e84e11d62 0x22404589a5168a 0xa041bb80ad0162 0x15c02f8051015b)) (q (w 0x2c61de8c2480af 0x60443e809f06d5 0x23d45388595081a 0x60c17e83290a0a) (w 0x52e0cb818f0ed2 0x161c2c88643035d 0x102c15082a30f0a 0xbf453682251c12))) (q (q (w 0x102c0c180e882ab 0x63c48e84050112 0x5541a3829d87e6 0x52c53683f30306) (w 0x3a20aac18f05fa 0x2474202840b0112 0x2b2151c2fd14da 0xd1c030805300b2)) (q (w 0xfcc48e81550546 0x60c20c82fd14da 0x24a2029c14b031e 0x26ec10a86fd01be) (w 0x2b5c21e83431022 0x52c029834b10fa 0x292a029c18f05fa 0x21f41e4805987e2))))) (q (q (q (q (w 0x24bc2068a030d7e 0x14c484895f11c6 0x6840cf818305fa 0x2ba029c197031e) (w 0x38241128963013e 0x39408482fd0676 0x7aa056cf05010e 0x162057c1310f5e)) (q (w 0xbf4056833f069a 0x1db2056c10d081a 0x1034056834b0c56 0x2424471892f1e0a) (w 0x219453a8566815b 0x10ac431800e8297 0x26a20aac5951c4e 0xa8e00785b90962))) (q (q (w 0x1be415186b3015d 0x342ca83b71c66 0x16540aa84df01ca 0x40c0a582fd0306) (w 0x65c02980ad0212 0x60c0cf81a1031e 0x164471d40af881a 0x32c4a08e75035e)) (q (w 0x308c4948113018e 0xc3a02bc91d00ae 0xd2c14088f9041e 0x247420c82fd00ae) (w 0x2b405783f30c6e 0x6840c7819700a6 0x3eaa02bc183033e 0x23d408689071516)))) (q (q (q (w 0x63c0cb805300ae 0xa44608890480a7 0x3af45f78f290d3e 0x1f7c54f889104c2) (w 0xb0445688a51156 0x1c547a883a90cba 0x245c48389130e0a 0x65c48789151216)) (q (w 0x6c06285e50ed2 0x94530859514f2 0x14c2068a15011a 0xa0c461825e80af) (w 0x3ca4345869f17c2 0x106432e8bef1d7a 0x98404682c10ed2 0x191c10e8490815b))) (q (q (w 0x364401e80e91b36 0x2b44728153010e 0x22ac54f88911d7e 0x179438a83a9114a) (w 0x9420c801b018a 0x29e43bd8a15011a 0xbf42068c4d0b2a 0x1ccc68582a8815b)) (q (w 0x1a2c6b940af830e 0x1f7c4488bef17ae 0x1dc05788bf1176 0x296432e8a290c8e) (w 0xb0405688ef045a 0x234012801b018a 0x165453c877b142a 0x2b617e840d189a)))))) (q (q (q (q (q (w 0xf40748e951a15 0xf60a980871b22 0x2be00d859511da 0x940568c0f05a1) (w 0x1dec0578a61018a 0x103450a82fd189a 0x2b620c859514f2 0x6c2ca803d11e1)) (q (w 0x2bc67780ac818f 0x31c04680c5004a 0x285417e8c4d0ef6 0x29842ca8a79081a) (w 0xf447040ad8832 0x15c3bd819f015a 0x29e450a801b0ace 0x1034626810d0206))) (q (q (w 0x60c20c82fd0b2a 0x14f4496403d80a6 0x940c7893b015b 0x17e2057c03d00a6) (w 0x1abc3c240c7832e 0x2c420284070f5e 0x247449483f301ca 0x41c08780c7031e)) (q (w 0x60c01e80af0b1a 0x63c497403d80a6 0x2c608680af8342 0x2c401281a100b1) (w 0x23d201ec053007a 0x3d7a02cc19d0326 0x21bc02b40cb8342 0x15e06380cb007a)))) (q (q (q (w 0x159a074c53d120d 0x1ebc3bd812f03d6 0x71c53c817d0d36 0x31347b98a030b2a) (w 0x1eba089c2fd081a 0x247401b829d1aa2 0x249c06282fd031e 0x60c029803d0226)) (q (w 0x3946dc403780ae 0x224701873f10be 0x67c0d088e30142 0x166c0e381310f5e) (w 0x10346268f731406 0xbf402b8037015e 0xde029803d0306 0x63c01ec6370159))) (q (q (w 0x1e9408483ca80a7 0xbf4140849d0646 0x238a029c053027e 0x2c1c64e40578342) (w 0x1ebc044885f0f36 0xb5c20180e501be 0x1afc4d88343107e 0x68417e895f1496)) (q (w 0x2bc02980370306 0xcfa044c19f00ae 0xb5c3d780331bf6 0x1ffc1908323010e) (w 0x6844af8f0501ca 0x2bc0cf80570112 0x6e2044c18305fa 0xbc6a684f509f6))))) (q (q (q (q (w 0x21e04f80e5010e 0xa6404387650acd 0x27c0818109041e 0x21e17e8409067e) (w 0x5da050c2fd11f1 0x5443f6879100fe 0xe9c27f80250f36 0x340e2801b12ea)) (q (w 0xbf408480870142 0x21e0c7891c80ff 0xc82050c18f1275 0x24c2056c2fd0502) (w 0x1fb449c84cb03c6 0x174a06fc0251266 0x24e427f80b700a2 0xa6c06f808d1ffe))) (q (q (w 0x60c1e7829f054a 0x944998037127e 0x24b429d892a81bf 0x3642081c929020e) (w 0x40c0178c230c5e 0x170c19f82990542 0x1ebc1e0807301be 0xbf40c780ad06fe)) (q (w 0x22403f80a1010e 0x23ba017c0530306 0x14c017819f0e5a 0xdc14089b0805f) (w 0x22c7de402f805e 0x14e0cb8914806f 0xbc0cb85431209 0x1fc396805280ff)))) (q (q (q (w 0xdc4065402f805e 0xd34029819701d2 0x11ac534407f805e 0x21e5428a7f14ba) (w 0xd3403f86370a3d 0x150c50e407f805e 0x31a056ca4b0113 0x1fc050818f007a)) (q (w 0x24aa017c02f069a 0x1fe49d803d8a86 0x1cb403f40df869a 0x1674096407f81be) (w 0x11ec74b40df8b2e 0x11941dc850d091e 0x7fa074c025109e 0x214a081c567109e))) (q (q (w 0x25aa089c1bd01da 0x20c4226874f01d2 0x187c50440e98ace 0xcfc5088cf10e0e) (w 0x17dc20a831b0e5a 0x253c2c781831532 0x16cc79b837f029e 0x25e40e58aff0226)) (q (w 0xe4c735884501d2 0x20c4081882f08ca 0x9540e381c90ace 0x114c074c44d04b6) (w 0x14fc42f4103889a 0x40e70388310206 0xae2089c7230be9 0x43455d412f8b1a))))))))) (q (q (q (q (q (q (q (q (w 0x52e2c784ba8263 0x25a202bc19f00ad 0x9476b4151804a 0x55638e8fba82a7) (w 0xe0a0bbc1b30875 0x1c3424b419381ce 0x6be2478424833b 0x8aa0dcc0251b61)) (q (w 0x1c2c54641c58e32 0x72617e8ab8838f 0x24d20f1c51518e5 0x1c5c02341eb8e26) (w 0x7fe32584e4808f 0x31d210ec18f0561 0x1c1c4dc422b8d32 0x9563258d68845b))) (q (q (w 0x3e212dc711114d 0x1c5c1ff40f98362 0x5fe00b817e84c3 0x6a2141c70f09d1) (w 0xa2c14241898312 0xa161c883508353 0xe2a145c7351369 0x1c6460b42998e22)) (q (w 0x20e38580828537 0xaa214ec71d1555 0x99c6c041a38346 0xa4e38c829284cf) (w 0x2262150c68d1ac9 0xdcc11b42a391ae 0x232152c6fb0ffe 0xb5404642a98c7e)))) (q (q (q (w 0x7860f0808c8563 0x23215cc2e10119 0x18ec04642d18c7a 0xb5e318808c85ab) (w 0x232170c6350119 0xd6c04642e786a6 0xcee1a7808c861f 0x2321a7c3550119)) (q (w 0x8f404642e385c6 0x1ee03d808c847b 0x23203cc0790119 0xd2c04641e583ca) (w 0x83e107808c8697 0x232108c2110119 0x85c04642138426 0x7a60f4808c842f))) (q (q (w 0x23211dc23b0119 0x11dc0464215842a 0x906120808c86a3 0x23211fc23f0119) (w 0x90c0464245848a 0x8961148224811b 0x7ca0fac22903e9 0x8a417241f38452)) (q (w 0xb9611483628487 0x19021a9c2290c89 0x8a41b243558452 0xd86114836086b7) (w 0xe8a114c22906b9 0x192c6b1435d8e32 0xd960f385de86c7 0x17fa1b5c2b90489))))) (q (q (q (q (w 0xb541b24373842e 0x40c208884886ef 0x5c60b881108707 0x143a163cd2d058d) (w 0xccc19782f70522 0x1cd41ed8787038e 0x8ec55483828717 0xcec1b540338066)) (q (w 0x2f7c10a83828477 0xdae1738f89068a 0x4921d1c34f0871 0xa1c7cb80690092) (w 0x36345c487b510ea 0x1bbc37485c1050a 0xa1638783910622 0xa1e540839106cd))) (q (q (w 0xdf213fc58b04fd 0xcca1b3c2170676 0x1ca21bec3db0e3a 0x3c1c143a78552) (w 0x178a007c019002a 0x1b6a00ac67308ba 0x13e433982b905aa 0x2e402780b48033)) (q (w 0x2d62ae8760809f 0xa8a05cc1e90481 0x20540d242a38cba 0x1a14488875307da) (w 0x2adc4528a9f0d1a 0x1cd438887271146 0x8540878344834b 0x30c471f8ff0868b)))) (q (q (q (w 0x1bc44f243a98a1a 0x58c0b28770876f 0x58e18881470dde 0x7e00f83db0591) (w 0x59606b82f50625 0x2b0a164c5410111 0x3a121dcc92f01ee 0xef631082a3114a)) (q (w 0x362a1e4c37f064d 0x2bc1c883cb87b2 0xc3c17389e1138e 0xa121f8c92f0e5e) (w 0xffe32e8609015e 0x2784201c30f0e59 0x11ac43887a307fe 0x27ec1f882a91492))) (q (q (w 0x1c3c0128a43148a 0x271c419854e87e3 0xfc467983c505de 0x29046bf8ab5149a) (w 0x146422a8fb1096e 0x380c28d80d30502 0x119c2d0888908f6 0x290c6188b350276)) (q (w 0x14340128495143a 0x17043f983f087ff 0x365c52089c70c12 0x34c28c84551f62) (w 0x16842ce81930a36 0x14340128a4312be 0x125450e895f1656 0x36ba1f8c3ff004a)))))) (q (q (q (q (q (w 0xffe30780770582 0x212a203cda913c1 0xfc6525850d07e2 0x39c28c85d51b95) (w 0x3b04394851b156a 0x224525850d07e2 0x2fe424440899802 0xd5a03ac0751072)) (q (w 0x184c50e43578a1a 0x17140f48bcc8813 0x2c55341e985ae 0x30c472c8a970b42) (w 0x11ea005c0250a1a 0x1046247851b0f96 0x380c20ac59d1655 0x16fc00584118822))) (q (q (w 0x9439684951d32 0x278450e85431496 0x1096286808912be 0x1254286895f0821) (w 0x213c5244411804a 0x207c75c8a4119c6 0x4943da87bb1612 0xe3c2088c3101de)) (q (w 0x1dc484819701b6 0xf64765442b943a 0x1ecc7078a9b138e 0x3ac05f812510be) (w 0x1684497851b01a6 0x14346188e5901de 0x375a05fc0251486 0x10e610080f71b56)))) (q (q (q (w 0x271c1a682fd187d 0x146c49780d30872 0x54c00880090b42 0x290c286895f08f6) (w 0x9450e8077017e 0x65c4af842b082a 0xd4439640bf9212 0x10ae173872c882b)) (q (w 0x2fc20a84110016 0x22450e85431496 0x3864547400b884a 0x2e0058c008113) (w 0x15ac29784670605 0x2fe28681390216 0x217a181c0eb1449 0x3c9468a4411820a))) (q (q (w 0x22b4451880b156e 0x2574715442587da 0x3dc21287270dbe 0x101c056442587da) (w 0x10f61aa872e8877 0x3a644e385ad1951 0x290c0058a4f03aa 0x28742a18a4b004a)) (q (w 0x1b9c44b444d9482 0x114e38c8b1d156e 0x150c525844d0805 0x257c595444d943a) (w 0x11de50e853b145e 0x24bc0a5845d1c0d 0x12260128a430a06 0x11dc2448e99138d))))) (q (q (q (q (w 0x213c524800b149e 0x292c29d8a2f089a 0x97223bca1d0a86 0x3bc72c833508ce) (w 0x36b44978e3f0b3e 0x80449e82f107da 0x1ca418789c71956 0x11dc526872d1d32)) (q (w 0x1a3430787190a1a 0x10ec226884f1492 0x293c29d8a2f13c2 0x292c0128a430016) (w 0xfa212eca1d0a86 0x25cc590856b03f2 0xfa63468b1d156e 0x10ee298805b0301))) (q (q (w 0x2adc6f88d611241 0x11de0c18872889b 0x202c54f8ab70715 0xe2e45688a51146) (w 0x121c244c7d70461 0xf6c100820d065a 0x383c1c1420d8582 0xec3e14487987e)) (q (w 0x2344243803b81d6 0x292a248c2fd069a 0x125e50e85430e5a 0x32a417b81d705bd) (w 0x202c3ef8bb3065e 0x2e9c15682b710f6 0x1dc1ed85c11b4e 0x520ebc2010c2e)))) (q (q (q (w 0x119c0eb8a410c72 0x24bc0a5810b1862 0xa041c180cb0872 0xc7407580e308ae) (w 0x29144af89fb01a6 0x28bc12e800b149e 0x1dc0128a430a76 0x75e2a18a4b06a2)) (q (w 0x146a16fc84f1481 0x12444e3849703ae 0x14ec517850d12be 0x75e50e85431496) (w 0x119c2b58f3f12a9 0x105218ecc31166a 0x2c527825d041a 0x290c0eb8a490c1e))) (q (q (w 0x28742a18a4b004a 0x38c40a88486841b 0x271c17e834d0076 0x292c51781d7041a) (w 0x257c50e85430a76 0xfa41e78d9883af 0xbc38c810d0d7e 0x8364d68603069a)) (q (w 0x2df220ac2c11b49 0x46455b8b351002 0x108c6b8881701de 0x2c52783db0e3a) (w 0x4660eb82f104ba 0x1ca439682290551 0x75c20c83290873 0x28742a18a4b04ba))))))) (q (q (q (q (q (q (w 0x52c27e80368923 0x32c0588993166a 0x9740c180af00ae 0x14342a18a4b004a) (w 0x271c50e853b145e 0x38641c140378922 0x14ec517850d185e 0x2c624889c7143a)) (q (w 0x2c423d84d51655 0x150c525802512be 0x2c650e853b145e 0x24bc2d283750a69) (w 0x75c12e800b149e 0x33cc17343758ad6 0x3fac52083a905de 0x3bec22a845d079e))) (q (q (w 0x52c28d80d31c0e 0x94c71f856b06ea 0x2c4004810f0272 0x2c52783910e1a) (w 0x28bc286825d03ae 0x292c0128a430a76 0x12444e38a1d0a86 0x3a9c10d4037806e)) (q (w 0x12dc3e585a5075e 0x146428d8e3f08ca 0x1434004810f0272 0x2c644987290c72) (w 0x2bfc09180e70705 0x21b425a8b728297 0x242406d8eb90ff6 0x29042e080b10296)))) (q (q (q (w 0x293439486390552 0x257c24889c7006e 0x28bc12e81d70016 0x292c0128a430a76) (w 0x37b201bca1d0a86 0x120c092421b8a1a 0x205c40d89210f6e 0x43449783e1116e)) (q (w 0x36c1c78119138e 0x75c52789090196 0x974005853b145e 0x290c01b8a490c1e) (w 0x28742a18a4b004a 0x28bc10d814b01de 0x150c52580250a76 0x20144e34119943a))) (q (q (w 0x75c087837580be 0x97429d8a2f0a1a 0x293c01b8a490d1a 0x292c0128a430016) (w 0x11ee08c8a1d0a86 0x36b46e4901f125d 0xc742d38a411016 0x293c38c81d707b6)) (q (w 0x2924307825d0016 0x38fc0128a43006e 0x11ec61884670a1a 0x14ec51785431496) (w 0xaac2574483943a 0xf843ba85010146 0x97449780af130a 0xdc524868d0c1e))))) (q (q (q (q (w 0x15ac521800b149e 0x16c2868e3f0272 0x14ec517847b1862 0x28742a18a4b004a) (w 0x28e0eb81190f96 0x1bbc3998cf306d5 0x290418e8279079e 0x34c051901f1b5a)) (q (w 0x293c28c845515fe 0x29240128a4303ae 0x15ac004800b006e 0x143471f81190272) (w 0x292c23d8c3108ce 0x287429d8a2f0a86 0x264a004c483138e 0xde012850d00aa))) (q (q (w 0xde01b810b0821 0x152018c0350061 0xc401b405580a2 0x52c48440378012) (w 0x9452187190fe2 0x3bc527892f07c2 0x41c4e3825d015e 0x217c005803702a2)) (q (w 0x75c004803100aa 0xa7c1124009815a 0xc140838aa90682 0x18447aa84888063) (w 0x28e0048c00806f 0x3e8a056c1e71301 0x38c1c141198712 0x1b40e98fc282a3)))) (q (q (q (w 0x1844100894a80db 0x36dc51b900c844b 0x17045a1876f07fa 0x173a14fc7350e32) (w 0x766386866903b2 0x1c341cd86691856 0xd062048a42860b 0xec45d4820f0391)) (q (w 0xb841098f0c8393 0xfd412186d68427 0x6f44e142438d72 0x32c2204c0ed07eb) (w 0xfc0f941c38386 0x20d20f9c67f007f 0x1fd2208c58d0046 0xbcc0ce81290f4e))) (q (q (w 0x2f6c186447b873a 0x21ec43a87a3113e 0x2e04692448383aa 0x32ea244c6a11a82) (w 0x7be34081ef08c2 0x265c16682a50efd 0x3964208802309ae 0x1e12152c58d0a1a)) (q (w 0x135c20842cd8862 0x16342868e590f0a 0x3964011885a8863 0x6e00d858d0a1a) (w 0x16e203ec21100f9 0x13cc00742118b0e 0x13e433d86d688c3 0x3400983828923)))))) (q (q (q (q (q (w 0x43c0308d12801b 0x1b6c3ce81ef0706 0x1bec0068e470cf6 0x163461a81e30df2) (w 0xfec713800f09f2 0x3cdc00740138bae 0x3a030cc5118a6 0x1a220f1cf870b26)) (q (w 0x2ea435282130b8a 0xae417087e30882 0x7843bc41ef869e 0x125e3c989c08883) (w 0xd2c10a810f1139 0xd2c1df8440893b 0x103408686b4877f 0x33ac24b44418b42))) (q (q (w 0x14aa24bc3290182 0x1e1437c8e5f1bbe 0x27409644af8f06 0x13e02780b70116) (w 0x3a045c677001d 0x3204ece2710c6 0x1684257400d802e 0x3445440178802)) (q (w 0x157c3a88ffc816f 0x165c0e144018ab6 0x1a9c7db83c3001e 0xcf413a823e8387) (w 0x9d627c800e847f 0x388437b848919be 0x30d219ec5e10b1a 0xc7a1b3c3670df6)))) (q (q (q (w 0x324c19243c385fe 0x30b400740e581ca 0x2f4a244c6f90e8e 0xbfc3a5427384e6) (w 0x876160821c895f 0x389c3c18747001d 0xe2469444bb8b1a 0x296c0e1890a8713)) (q (w 0x16ec0b5812e8387 0xe4408e412f8362 0xf5c1e887a31016 0x1a2c1e78e32823b) (w 0x13861c8895889bf 0x4e72382db0025 0x1e603c807b0acd 0x176444805d0a65))) (q (q (w 0x1ee0f382d50119 0xa92046c1050705 0x150400442a5801a 0xb6e2a189c28013) (w 0x2a061c0c30705 0x39c512400b8a82 0x34170833c89cb 0xcf46478410867b)) (q (w 0x47427044e98a1a 0x140682688de823b 0x2c19bc00d066d 0x141655487be8017) (w 0x13ac54384010375 0x62c49244018232 0x4b202cc05911fe 0x7740b2412d96b2))))) (q (q (q (q (w 0xd161fc83448317 0x194432687871029 0xbbc41e8bc087f3 0x25640238f6489d7) (w 0x55438b870907b6 0xbcc25141559016 0x12602481008947 0x3412252c56b0949)) (q (w 0x2ad43d4450f874e 0x37c3d44515896e 0x345958e070a2a 0x1ccc1b589c28a2b) (w 0xc7413c83cf07b6 0x119c29f8a21143e 0x11744c2810b0a5e 0x15ac28680250b52))) (q (q (w 0x1354096436b8ed2 0x1a340cc88051256 0xb9c29f8a211386 0xdac23282d10e5e) (w 0x1f5428a850d004a 0x2cac7038e190296 0x34682850f0a1a 0x29a43078a2c825b)) (q (w 0x3dc36e8eb486d7 0x36c1c782f10796 0x14ae6ba89d28a1f 0x22a299c6251451) (w 0x1a9c55a8b150b2e 0x1a0c503408b801a 0x2c5456380df04ee 0x155e0068025156a)))) (q (q (q (w 0xe3c6bb86df0a51 0x22e04585568acf 0x386454787cb0435 0x155e012850d15fe) (w 0x25f2096c12d1a0a 0xb5c2ee458781ee 0x165e2158dd48b23 0x1c341c883cb1665)) (q (w 0x34c2cb85a9015e 0x14fc6d1459795fe 0x166c29481368b37 0xb9c0a6820300ae) (w 0x1cb41c9805b047a 0x42c7d88c310e52 0x165c0ae859f0b32 0x942d48dd900aa))) (q (q (w 0x11542868e191656 0xe4457f80d31c0e 0x23f202bc00d0e1a 0x16447a83cb0856) (w 0x133c48540598832 0x167c2cc89191f62 0x243448980590b42 0x15ac703802500ae)) (q (w 0xe4457f80d31656 0x2e542b0800d0e1a 0xaf4013825880af 0x373c5a7816d07a2) (w 0x202c3d189950852 0xbc438683911042 0xbc43908586804f 0x3414096805680b3)))))))) (q (q (q (q (q (q (w 0x231202bcd05074e 0x6bc46e405b86b2 0x3efc5d2412d93d2 0x3ec450f813783aa) (w 0x288451684950b3a 0x941c885730a7e 0x2bfc0698b3308aa 0x5360068b2b1c0e)) (q (w 0x226418288c51ec1 0x287c39a860b0b82 0x14fc4f98a21145a 0x16842cf85991f62) (w 0xe445958e070ad6 0x3df20d7c00d004a 0x1e0c80986f900ba 0x94206810d1c6a))) (q (q (w 0x34140d7814c80bb 0x53602b855f0ab6 0xd7a0d7c84f01bd 0x4b453d42038b3e) (w 0x4b6311862914b2 0x1d0458a8f6701bd 0x9474740df801a 0x37c18a423d9a0a)) (q (w 0x9e206fc50d0e82 0x119c74e8cf30dde 0xd5439782291c1e 0x2cca12cc0250832) (w 0x11542b582590406 0x37643ea82c112ee 0x14545958e0715fe 0x36842ab800d172a)))) (q (q (q (w 0x8f4682814d00ae 0xd1c3be8a8484b3 0xdfc1778b0b0e06 0x29721afc13719e6) (w 0x35fc232835f0386 0x18e4114810f04a6 0x1cb422a80d30206 0x2bfc70c81230e52)) (q (w 0x942868b2b1c0e 0x176a0e1c00d027e 0x37a437b85c7007e 0x219c55b84ea807f) (w 0x52c058843886bf 0x10a6058814a87a3 0x2d821e8c00d07a1 0x3421444eb8402))) (q (q (w 0x16a41e88b948853 0x8f412c81c30ed2 0x106402b814d1a0a 0xfa02bcd050aae) (w 0x17201fc6390ce2 0x53c2c1405d8b42 0x29040a6caff00c2 0x34c24081368387)) (q (w 0x2bfc70c845508ca 0x93401f850d1c0e 0xfc0e1800d075e 0xfe00683af049a) (w 0xe9a0c8c1911485 0xfe0128191007e 0x8a46d684d51c1d 0x1ca439683551956))))) (q (q (q (q (w 0x2cac57f8dd9004a 0x29020e1c00d0832 0xb44394423d814e 0xc747188374849b) (w 0x292434682831366 0x29c11e8a4f148a 0x38646ec80df049a 0x940c8850d15fe)) (q (w 0xf74413803f0386 0xfe09f80570e9e 0x290429a8203125d 0x37e2b5870d0722) (w 0x213c0c8c53509a1 0x1c341c8852301be 0x163452e41c38ad6 0x70e0e182df109e))) (q (q (w 0x180c0d88fad11cd 0x1ca403087dd1442 0x4dc1868a430ff6 0x115406981c303aa) (w 0x945958e0715fe 0x9d20e1c00d0722 0x70c1d3423d8c5e 0x293c26780de8387)) (q (w 0x945218a4907e2 0x37e2b58ec10722 0x15ac38683910321 0x96629a89388323) (w 0x96426785351265 0x15ac38683910322 0x21c43d182848323 0x24fc043865d031e)))) (q (q (q (w 0x297453b8a17145a 0x6445348a7f06d6 0x16142c6858f1f62 0x115406980df0b16) (w 0x148c5958e0715fe 0x21e0068ec1004a 0x16cc2a8842f0371 0x21a06fc5ab0b1a)) (q (w 0xfc043cec10386 0x3e3c226403f80ae 0xc20c8c3db1536 0x6ea008c0250022) (w 0x362421140319da6 0x13d427d800e8373 0x70e01280de8377 0x97c35c82dd0921))) (q (q (w 0x1d7c4d582430e8a 0x3c33b84f91616 0x382c04580251d36 0x311c11e408b801a) (w 0x70e2c681c30b66 0x2b4a01fc03f0aad 0x38c41f4893b102e 0xb0411289d306e2)) (q (w 0x1c64398814d14f6 0x2812112ca290c2e 0xf8414581b9095a 0x283c537893b0142) (w 0x2b3211ec7350722 0x1a5c2a38755095a 0x13844a88b4b117e 0x274c178820107b6)))))) (q (q (q (q (q (w 0x1cd411e815d06e2 0x89454083910e1a 0x29bc29187190c2e 0x292c514813f141e) (w 0xfc20c835b00ae 0x1c747c28d70844b 0x3bc2b582f107b6 0x2e0c73089d30142)) (q (w 0x29ec3df8827172e 0x48c0a683dd0706 0x4fc537874f0e62 0x15c01f8a4b0a1a) (w 0x7346fb8a588487 0x196c40c8b7b0926 0xf8414588b70dd2 0xdc449d80a1047a))) (q (q (w 0x28a435d824913a6 0xfc53280571496 0x144c1c142498722 0x22d4763812304b3) (w 0x92453d8e1714b2 0x299461682431502 0x292c286813f044a 0x146a112c057007e)) (q (w 0x122471042499bb2 0x323c735841109f2 0x1634011824904eb 0x292c28682251506) (w 0x2962112c057007e 0x1b842b58467170e 0x38c46ba8e0f1276 0x2a0c398850d06e2)))) (q (q (q (w 0x20ea141ca7b066e 0x60c0508bf116b2 0x205c45788ef1382 0xa0c4e9819107b6) (w 0x209c121862514ca 0xf7454180e914f6 0x1cc47038123029a 0x4fc537874f066e)) (q (w 0xfc02b8a4b1452 0x13cc3d688dc81d3 0x1c6411e8f7709f2 0x15c525813f0bca) (w 0x90e01f80e91502 0x8f41f086e91cfd 0xe441b8893b0142 0xfc525850d0e1a))) (q (q (w 0x386482042dd80ae 0x274c38e823d0b1e 0x4fc1218a6505ba 0x2a0402b8a4b0a1a) (w 0x8f6006803f01d2 0xe0c121c45d0769 0x22d40918e0705bb 0x136c32e8a5905bf)) (q (w 0x66c477819f058a 0x292c286823d14f6 0xfc0748a8100ae 0x8c274824881d3) (w 0x143411280e91506 0x3a601f80571496 0xa1a112cab71959 0x3fda11eca810e1a))))) (q (q (w 0x24ec1f085350dba 0x15ac2c6858f1506 0x245406d8053071e 0x40b41b889d28493) (w 0x3a448a80571496 0x3a6c0074287807e 0x139a162c6531c16 0x22dc296881b01de)) (w 0x14c1c782871276 0x15c525824901b6 0xfc07489150a1a 0x6b7))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,402911604467305548626650698080924291088388),(4,15034146937),(5,17114521721),(6,163),(7,14631420108),(8,9187446923794593243177),(9,42374172999982519535258335848015609897),(10,1085495068914720932),(11,1148544363246657695),(12,8892362091551488745512),(13,1148549861476065332),(14,1121513967912951894),(15,314471832959790012872031379497),(17,1148541614467727495),(18,2040039),(19,589389830986674317663465021281771559755808),(20,139104932773974),(21,881448370804924729788666781701),(22,128450877253388956818538501),(23,100609676443681),(24,32704533607949322257717609316852728762254961745940),(25,64986515060305552884154408),(27,314470925933343347038734303240),(28,12349120564),(29,1121514516997251124),(30,10604191774),(31,9187446888604180684853),(33,1139534413735321653),(34,4686035998005518549021),(35,11437526295343385714695),(36,487330542497219261398660118514996592435218),(37,262464748901864310168371920935),(38,129659876868988179732037639),(39,4868318109604165922084120947654791),(41,1116978477548445729),(42,14429528199),(43,968327252440260661),(44,31132238202052501259419679),(45,14131151785106768060469),(46,9408961006404667629727),(48,132506252402848),(51,10920940922624901677063),(54,31434285157986374969884677),(57,138555177050236),(58,1042390247170899028183175471121),(60,1080944184649654312),(61,72846230033291969760231464),(62,6457112606110146134056),(63,100615917568030),(65,8458074321168365905515481684746257),(67,623997043364909752029029081141),(68,945841693789429813),(69,5132066196709519371629614883840041),(70,968361341193601156),(71,108313439338637),(72,1391629878520086536),(74,389300641935207681905832873525591345864708),(75,7896071240446439505981),(78,9408924968810817503391),(80,1116979577060073505),(81,1835104),(82,113260906021007),(83,628950013702623342921407717429),(86,8449437548705657290792),(87,123155906043937),(88,42208120932367788447174010683966677045),(90,2535581007851997329148947311476765),(91,9408852905718483189919),(92,70126146975193350708174888),(93,38388006967746290789048373),(94,2576168112700127722386565512773654),(95,4361111770523534340076616561385513),(96,1491011),(97,8523427206779433435268),(98,127008962437172),(99,86871888109601),(100,9335079445721493717047),(101,123155771826209),(102,76472897032376939128995893),(103,11363716796102272688133),(104,968361341596360756),(111,9408961005855918792919),(112,945861485401260096),(113,10000425012),(114,6936777500419930759220),(116,7932807082813543686197),(117,10000310324),(118,139103321989175),(124,1148549861475590289),(127,3210026233041367851037),(129,118207298977924),(137,14362271799),(140,11363757363134139375636),(141,5050914267210340127817505995825190),(142,8782592879058586439311844178305065),(145,1286291),(147,16913473660),(150,614088082995380117219798753321),(151,9408852901867776254038),(152,824246153117728854),(154,16980295766),(155,31133566403657354145243156),(156,14899929223),(157,140202162643094),(158,11363716802699946532884),(160,8560118009300698333224),(162,140203706269844),(165,14429692038),(166,1139543211977138333),(168,81922609938484),(169,136904097587406),(170,589390163455932529537902138022883452141572),(171,846764701547470995),(172,136905372475489),(177,285874473309124637477335163233158465984683044296122388),(178,1387172460461588499),(179,5760439563852157033776580529463316),(180,16107044951),(181,123708816728209),(182,11363757335096324431892),(183,14362869824),(184,7047475979810050818182),(185,123709488111775),(186,13134550210372281212969),(187,9187491964739139117108),(188,2576175541247758991868556340953154),(189,68010157743385838343037070),(191,631416521322206814367086944308),(195,14020088513050473963580),(196,38387859353240412939870237),(197,6247705149970195509010254652399620),(198,10330316304961767612424),(200,8377167518912596803964546518016053),(201,119860593139845),(202,314468810017930061362114166815),(204,4685968444011242233887),(205,1080987620056735889),(206,1387177408666705956),(209,631402014286158415111895785524),(210,172884214037729677036866542886198855614495),(212,115465624213968196416708655),(215,9408960999808134996172),(220,314473646569839811512922243104),(221,123709689569425),(222,139103321989303),(223,594280437793124716511207915572),(224,2576175540340363448195508410384416),(225,140204444491991),(226,38388006967746293205286953),(227,14020088513049668362285),(228,7121294493397645951016),(229,16980410556),(232,139101174472756),(235,15033172020),(236,107599010100150317097590829),(237,21104030014092485154350854717103857717),(238,10773348923201055662084),(239,6004316231099598000573751083728900),(240,95118829191208),(241,1013432525396377759),(242,90718635196456),(243,125905154768936),(244,127008962027560),(245,544994935452770372),(246,5152182697260149988047995743748124),(247,623994626103728485810009702440),(248,125905155432500),(249,626467786025566775178818920489),(250,1026915284114505769),(251,2576168112700828914875934930763838),(253,8892199941622528860320),(254,117659959279639),(255,33853944789819433645621292),(257,1031446924644360351),(260,262460819745340580137078677510),(261,262474118076930293647676858374),(262,41376582540004405519032963642356564016),(263,100617059360808),(264,1148541614736146592),(265,1085494518957334568),(266,100616522227752),(267,127005875298344),(268,8301904128510815764552),(269,126458266828934),(270,11806425149669825126431),(271,631419243840446822990715346996),(272,2535593386949125638319018499899414),(273,172883881487317051625025712916627483803678),(274,15237582630764162170942),(275,1035927981531652233),(276,864792845494951977),(277,38387896246749454301323311),(278,1032480380771010924905849700397),(279,309519165370242854677112946708),(282,10920940906132697063460),(283,1130506872912248884),(284,123709756727446),(285,72846340790326953545629736),(286,5152356036066554647059088728825876),(287,3874408231249658874001166062125096),(288,8560118009300832780328),(289,8449622213886727463047),(290,8560118009300832550952),(291,16710942792),(292,614086269791118155805348077621),(293,1806001728584532012),(294,16711983144),(295,1441214007528095761),(296,136904567095336),(297,118211594215559),(298,277331515718263861816842534956),(300,1013430327111204996),(301,38388007003782237519675452),(302,15033172032),(303,102266259734690),(304,37783396254276416444817437),(305,172884213936310199262715391661666451652673),(307,18112881625602677411431079099828224049),(310,111225344864159680141066285),(312,14020088513050675093573),(313,62870525936592130573213838),(314,9408924968812025667794),(315,631425893449107654354601738293),(316,38387896287281850947977286),(318,2576175535806817837663254319800352),(319,9150598493086072537208),(320,10537312308),(321,5030631860934481525178412980559937),(322,28135300462214386229782490319611274109648107733012),(323,532362276380079210368904732725),(324,111225861386506744732450857),(325,4686036004053637832735),(326,12885614656),(327,940927521831035346569444827156),(329,8620910540316525224013882622099503),(331,4686035996356385349663),(332,7646782895130054720405976321114141),(333,945894393560867997995703713862),(334,14094708658023879335967),(335,34897343597550057887119129673395410492580658888748),(336,2576145825548512433942821435940895),(337,126035128889807458126962729),(338,77077507516134642893127732),(339,8560329705974398378119),(340,136905372803112),(343,14610298719827592028177),(344,106114751766568),(345,314470018906806646047871598609),(348,132504104607784),(353,13208422760010325221414),(354,1139543211977195735),(355,519972560624373217060127809748227319988240),(356,1835129),(357,2251609938311388875172779078991902),(358,9408911456361929711777),(359,17114833069),(360,136904835899432),(362,132506789388328),(363,128108608659496),(364,77078356133911629225361570),(365,12214804534),(366,69219305176160071377371268),(367,1031448024156094621),(368,132506789404712),(369,132503030603816),(370,1116998273120780329),(371,136901614297128),(372,115457101795697490986917919),(373,14161658060),(374,13208364209366676987945),(380,8191322758107861598354),(381,14646976032994075500562),(382,12282388532),(383,12550823988),(384,12013690932),(385,125908510875700),(386,37783433336941040000999469),(387,132506252222609),(388,1040449169988845621),(390,1387141674136010772),(391,136902151184424),(394,1139548160786202834),(395,101716839276596),(396,32704533652867093293764209770469827150526495948841),(397,103916265185332),(398,64985297399527713002004542),(399,846777896962129972),(400,846777896961998900),(401,828760198978109492),(402,846774597487591476),(403,846777896022474804),(406,124826276857169123924754470),(407,1396149973036613654),(408,1022574140041488761575365337126),(411,17114603735),(413,106115288719400),(414,9408924972110761877544),(416,1035951067718557792),(418,64986884076261717448908840),(420,106115288719412),(421,101717106917416),(422,136901614297140),(423,106115287646248),(424,136901613223976),(425,1117024664621465641),(426,1080992019110461481),(427,1148557008570106071),(428,15385530382119017570357),(429,532352604899712784197245902856),(430,63473212974265539158703144723340951583),(431,107903381656616641577599027),(432,1116994424627699753),(433,34894767858756870447681648983888226573354873077804),(434,8560320698773867495464),(435,77077544409622790312222760),(436,11437512783995016241174),(438,126035017979635242799349786),(439,309519165776233375327597371445),(440,123709488029855),(441,8560329705973257527336),(443,8892362092100639424552),(444,1148524020133584948),(445,2393557084698662332589892580884502),(446,11437553318590417354774),(448,14093884491595489222703),(449,9798992004),(452,14020088509750529450037),(453,62642445476904501538289544504690532374),(454,11807303351597028188189),(457,125358352932996),(460,38388006967746293205073982),(463,4686035974915774210077),(464,262462633392378466706752110620),(465,7121298999746991915048),(466,72846082535910471099473972),(467,16712081448),(468,8486470652292232568982),(469,103916399468596),(470,1139514621251829812),(472,106115557072948),(473,106115556941876),(475,12885737536),(476,554644893970209336533990154281),(477,267898183950922342276890357488081325596423334580813864),(478,37783396506509884636176425),(479,1139511322648936488),(480,139100905775156),(481,846779546632224820),(482,31133566412668951580811305),(483,309521584181288422752305537053),(484,828752501322260532),(485,287221736372633977464543240212),(486,314474553079800153585719427120),(489,14352044306644888551455),(497,144295676237479092629783422816950273032236),(499,11602063193991935350354824634216382410221104119837),(504,77077286110137871703670880),(505,86871082803233),(506,1139534413735460918),(507,8523265057949247488175),(508,1720444883825246273),(510,108203214782563847118823494),(511,279805581411868421654376161312),(512,18481982273077289597250494241967975027979009664564431142854676),(513,16711688232),(514,1148522920622260386),(515,1121519458960539700),(516,139103321989192),(520,9408875429215654789326),(521,5152281742740121750094793346826382),(522,279805581116707001826910928918),(525,108505778346419773397311553),(528,172884214037719771400932070998304895778876),(530,38387859416315550157430815),(531,11602063207603230047492104238926142863872901759005),(532,5152358512251927300680421226029109),(533,16711606312),(534,1035947775090065607),(536,1148544363917926590),(537,21104030014093089654154149078323462164),(539,11363739320697814949917),(540,1121528811252793397),(541,69521425950588288814538902),(542,9187559539077065146409),(543,477900471655389188519891886181),(544,1148549860804714655),(545,8523395679382683246727),(546,2576175541247426918920890756620310),(547,13208949690512576405571),(548,250085953045702788528489005064),(549,224307217989731),(550,1022603457747123634779745738814),(551,1753209),(552,126458199482470),(553,68625756314934713543938613200231874610),(555,999917325649092740),(557,1459208065542299652),(559,13872978430672996466760),(560,1085491219885859020),(562,125358017388676),(564,108203214796074095909396553),(565,13134644792563942072388),(568,12027664488512367419398),(570,136896714440768),(571,467989998578756787108546355262),(572,14362574876),(573,309521884346505321572083163165),(577,108508840411353817052258345),(579,64986552030362042471956612),(581,16644751480),(582,15053020595190753755202),(585,15385039461172331847721),(586,140203169374423),(587,3568541201508286778916066932939361673468231684),(588,314473646385435442612294574127),(589,172884213875445638384442215364310881337410),(590,968374534258720808),(592,38388006967746290789089311),(593,35061247124809444355211284),(594,67402300465983541807063062),(595,1085494519158644788),(596,3969690555134157295794631275832246199942234148),(597,703177750449056501326776868884),(599,1017933926738911284),(601,15975425333627510358036),(602,1761349),(605,9408924968811555815614),(608,13577312602189103489072),(609,1148546013185368254),(611,14093884498194371043399),(613,38388006967746293205024828),(614,33854018585813373099032620),(617,8301967182756507279510),(620,1148550411231813792),(623,1148541610708820031),(624,8782592879058586254662610188673065),(626,125908511072389),(628,1148550411231879208),(629,93696436957034982704324649),(630,122060220391571),(632,519972560624358358756936039308879915761708),(640,732904028423698311632208052232),(641,38388006967746290117943327),(642,594281042256111085570625945732),(644,9335174030108284944436),(645,1787978535861379090),(647,2398324456700952961053),(648,2109625640724032447088760203673608),(651,37783285587324972227100694),(655,2031830),(660,314471831225602389870454767636),(661,74961592138865113337626678),(665,1117019159479066729),(666,314471832295536066892524675092),(676,262472305979617089645590052891),(677,14362288200),(678,126035128804232467466305562),(679,7932955736241568268423),(681,123709756276891),(682,9335137996365679403184),(683,136903627341877),(684,105563720646689),(691,314470017836850448827634917396),(692,103365100068916),(694,132506251927697),(695,846777896961876020),(696,89464348029149190027550728),(698,2576128491667288936085707345477676),(701,123709487833245),(702,7932964730244871258176),(705,139104395911356),(712,8707903660214080274472),(721,7464808182514804135206361469042733),(725,1148554810285105371),(735,136902151184436),(744,107598678045244540498288645),(748,7748194942846118547145597597253679),(752,1148550411634614491),(756,7464206540028564911541265600159783),(759,136903559790678),(761,11806479219254303727645),(768,285857938220870061722431707456769164950692345787301932),(786,1117019159009239113),(791,136904298946775),(793,13909417049207180025878),(795,14429691956),(804,14093884494345342033979),(807,13134604256868827963460),(809,132506252460237),(810,11806425149670295044137),(811,38387859407305049750503455),(812,14020088509751603486811),(815,279807395833728110513388732462),(816,15385147558008749203476),(821,1139542662422732960),(822,13429788193594314162220),(823,33615920458638984961565922998374854480223581601833),(826,8523364137141049639047),(834,4686036011203685048382),(835,1135039063399170220),(836,76171219038349435975631020),(839,279808000370424893023302664236),(840,9297717512285737893918),(846,13503584177088541343790),(849,7084378487251285475380),(851,1148557009375387855),(852,107598678076772488547999780),(853,911162256773433676025727131685),(856,131956831363177),(859,1121499673590276148),(860,1144045712428351662),(863,1121500773102043188),(866,314468808837270880602240155676),(868,4868335444996472794894335831359633),(869,9408979020804385071266),(872,12885696576),(873,628946386445513125418786996417),(874,1711436585125765173),(876,8892375593003582464162),(880,125909182636182),(909,14093884491596093415511),(917,115457101795697490987040815),(920,1761413),(926,14093884494344268242975),(932,77077913371533558848872610),(934,1144052860663316666),(937,933444573054567718107344601165),(940,1711436585126035516),(942,4237577169922017619586524747367021285474795552),(953,1720444884026638398),(956,846777897297674292),(964,1751936540138848260),(965,1396185707164516383),(966,1751958533056086060),(967,1787965337157812228),(969,1823994134176776196),(970,3318039),(971,1842008532686258180),(972,89469365953408239785025574),(974,1117020816129425449),(975,1769972931565568044),(976,3514653),(977,3547445),(978,6789226065278165745716),(980,17046683745),(981,3481873),(984,262470492037476332793191841836),(987,3449113),(988,118208037175409),(989,3514649),(990,3547417),(991,72544072541029185182908548),(992,3416349),(994,3547421),(995,3383583),(996,16912449657),(997,85771907293237),(999,3252517),(1000,2576143351784017126993728188547103),(1002,16107044961),(1005,3449129),(1006,3481897),(1007,3547433),(1008,14499618272979467206722),(1009,8892199939422767284276),(1010,1783483730447679532),(1011,126035018231867610875183154),(1012,1819512527466643500),(1013,1842030525603495980),(1015,96718751479049958212427805),(1016,292173496603562474858977927190),(1019,86867257655319),(1020,11400650854583918886972),(1029,3547447),(1030,3252551),(1031,3318085),(1033,11363649248705133256724),(1034,7181353014),(1040,3547457),(1041,3318087),(1048,80273342496840),(1051,11437661434118532382758),(1057,314470623701919977375864889385),(1059,1605811),(1061,14094147636),(1063,16712081637),(1064,11437553318590417379350),(1066,14020088509750731038780),(1069,945865334027501620),(1076,3416421),(1077,3449189),(1078,3481957),(1079,140202833797270),(1083,3449191),(1084,3481959),(1087,1794196),(1090,38388006967746293204910118),(1095,8620598554945877501520764572459049),(1096,3481969),(1097,16980517083),(1100,15385052987364376748073),(1101,299617157098853693286259228704),(1104,314473344264642967556124311583),(1111,11806488226453558583313),(1112,125352446599209),(1114,15369216133),(1115,1441221704109490207),(1118,15790975927630359339028),(1126,8412661156898135056436),(1128,1204276),(1130,7727890247903465320234632484626505),(1132,11363464594522804396052),(1133,15435874391),(1140,8855477605106101706898),(1141,38387453524891682856165414),(1148,6789203555527171481652),(1149,15237582629114559127646),(1153,1080990918591832221),(1160,14093884498193834369118),(1165,13208413752811003355174),(1179,4686036011203080994878),(1186,15053034108739421585474),(1187,127008022913159),(1188,81922609283100),(1190,108203546837467422882455593),(1192,314473646274736963220765335593),(1193,4612194980714644938793),(1200,77078282130749906077515828),(1202,14020088513049668231213),(1203,11437553347727475490847),(1207,4464580473187998277652),(1208,37782658519626953905217568),(1211,38387564200849226951163935),(1213,4686036011203080773682),(1215,1261089811427672072),(1218,1144037465621373086),(1219,136903559659584),(1220,139104395567156),(1223,16979828788),(1225,8486470663285670854790),(1231,14362001472),(1232,314473646274736963220564008998),(1233,14899929111),(1235,125358687854692),(1239,314473646385417427662821318694),(1241,14905541226988472623148),(1261,77078171598917448884289656),(1268,1085494519158989007),(1276,1026874047126208553),(1278,299617156655956188533887336477),(1280,314473344264642967556929617951),(1284,299617157098853693286393544736),(1285,93091752515155400356765716),(1288,1116972980930379896),(1298,125908510998661),(1322,299617157098894247123717963793),(1329,131956831232041),(1331,15237582630762551107615),(1337,1139536614437535797),(1342,1044961019980455988),(1347,111225787599515054718165033),(1348,139105000063037),(1349,16711606324),(1353,14093884498192558907423),(1354,139104932896916),(1356,118207970164789),(1357,3383607),(1358,47757255910775859194552373),(1359,3416445),(1361,14093884498193834369086),(1362,103366442246196),(1363,945841693789290549),(1364,968375087236694163),(1367,16980476052),(1369,1031425481684066356),(1371,3383679),(1376,1387177408264028189),(1380,9150310206077084893214),(1381,47152792874854010675699743),(1382,2150173131189928875084353894891550),(1384,38388007003775639509983263),(1385,1441221704109391903),(1388,8597047495454515265576),(1390,38388006967746293205024816),(1394,93696104915636158239940630),(1395,2535603293493525574025291447631910),(1396,2629943),(1406,255046176052570540550318596104),(1407,1761428),(1410,2150190453584585897409895756611588),(1412,3416373),(1413,139104395829436),(1416,115459204999266211096936499),(1417,3449209),(1419,1026907584580100126),(1420,125352446664809),(1421,33854018585804027250196524),(1422,3383655),(1423,3210026235790281318431),(1425,1387137825576951828),(1426,8523395679379461947524),(1428,314474553079777614144353992736),(1429,14899929250),(1431,126035128867289459990233148),(1432,309521886338902304169849552916),(1434,14899929238),(1436,38385793119740276106379296),(1437,314474553190408538990710325280),(1439,257511175503540295367743766536),(1446,11806208975238779297813),(1448,1753185),(1452,1139531116677685405),(1453,11806488200064608370720),(1455,62871706505693199774892168),(1456,11437553318590417379366),(1460,15302541516),(1461,12214526006),(1464,14020097521899197399100),(1465,107598124629397786098835497),(1466,72846082535910472508784797),(1470,287221736446443471758726266900),(1471,792358399828260159625506553904),(1476,37783433354935644281241632),(1477,1148541613997547665),(1478,1144046262788145329),(1479,1026920778719633462),(1480,111225861386506744799698991),(1481,1080989263283986504),(1483,1040449725516734599),(1489,1040423327975784488),(1492,869298643609600052),(1501,846764701413154949),(1503,105563586043937),(1505,11437373174605322436639),(1509,1720341),(1510,1044961022799282309),(1514,126035128835757662777286697),(1517,14093426709),(1518,10920927395334150496294),(1519,137454121574547),(1523,14020088513050473570349),(1524,1441187618913329169),(1530,123709487833238),(1533,1013428127551512736),(1534,93696104915653750560301097),(1535,1835095),(1537,14430011540),(1538,1441220604597764125),(1539,3137893),(1541,4686035992508765798431),(1542,963856087936049173),(1544,10920940906132697063462),(1545,10920981438529343397926),(1546,14093884496544566927454),(1552,1823994134915096582),(1558,1040455223410835663),(1560,14430027926),(1561,9150553435095270719608),(1563,1144050653183565944),(1564,262472305979671133941301526556),(1565,9664012297),(1566,68009198625294443101831325),(1568,314473646385417427662821318697),(1569,11438129865658947002390),(1575,1085491220154278048),(1577,123709756727456),(1579,1459208065542299657),(1581,4807240596137916488540355744268317),(1582,126451958226985),(1584,1044962122310688903),(1585,262463238002884740210099412996),(1587,4169419059958408093725),(1588,1787965338030366724),(1595,7727890247903576009709022910128169),(1596,1076461478293684399),(1598,1085498366040080493),(1599,108203214782563847118823462),(1607,140203907621071),(1610,16712007752),(1616,1080943080238358569),(1619,15385147558008749203492),(1620,10920936402533539455012),(1621,139103859155163),(1622,14093884498194169970750),(1623,9297978754048064987190),(1625,1134992872836702269),(1626,819741998432395327),(1627,131949516365865),(1632,14093884498192089202719),(1633,14093884496544566927422),(1634,115461677007078480159907902),(1638,16643981409),(1641,309512817329044202414858731528),(1645,15033098312),(1648,13208332683068297371689),(1649,11806425149670160670752),(1653,1396180759832092691),(1654,7932969247590541836447),(1655,1117018059497611305),(1657,31133566403653505653219348),(1660,886400735277397602011667947561),(1661,131956697145449),(1664,74961333834901890245099640),(1666,2031713),(1669,9408965504507206557855),(1672,15101190304),(1675,1135039063399170237),(1680,14020097521898996146236),(1685,9150553421901131186296),(1686,14093884496544902029359),(1689,32702415028987521927355516848328005818250493804588),(1690,1396185707164639263),(1694,108203214755541699464142895),(1697,107598678076773038438522948),(1701,11806488233050628382752),(1703,11806479192865621934111),(1706,1040455223410417811),(1708,14130777965446639697951),(1717,14020097521898996146268),(1720,292173496603584993957834391574),(1722,74961592138865116760277112),(1723,38387896273750158593155101),(1725,13245293703768039637030),(1727,15436906723),(1729,5152356030023180206816579912515638),(1734,309521886338974364513270726688),(1737,314474553190408538990576066592),(1739,7932987261437885997188),(1742,89464237222577361335427080),(1744,1761301),(1745,1004420922859913246),(1746,255035295425001063863829135382),(1747,31133566412661804285370376),(1748,16711688244),(1750,125908712874190),(1753,1139543212379906212),(1754,136902150586440),(1757,140204713058509),(1760,421967749342159459622661963987299036446724),(1761,89464975227449398050234376),(1763,38388006967746293205008432),(1765,130307430326404),(1766,59489565169092874325779411905010057288),(1767,11437445232199360462895),(1769,108203214755541699263078479),(1771,1396151622304055327),(1772,131951932645510),(1773,2150190453584401461496005454520324),(1774,14020088513050138124341),(1777,1144052860663316671),(1778,2576175539736601708340871393149008),(1786,13134969046239419998249),(1791,136902150258742),(1792,140204712665245),(1794,314473646385435442613838397520),(1795,1761476),(1797,139103322202327),(1802,15033876534),(1803,4612194980714980483113),(1804,1720453),(1805,122060489285767),(1806,4464643552723396763715),(1809,59488916131983744046680402108340305926),(1811,1148550411231813822),(1813,1396180210076278806),(1814,9932816456),(1815,139104060186781),(1817,1148548761964232863),(1823,118211594543254),(1830,14093884498192558989367),(1831,11363757332347545362452),(1836,14899929286),(1838,1148550411030487230),(1839,138003609215111),(1840,122060220809351),(1841,1441187619047702557),(1843,11363739317949035880468),(1844,262463237744553761983627837444),(1845,140202833797328),(1846,136895036653622),(1849,11806488200064943972400),(1850,1148541614736162970),(1851,314474552304843223513463783446),(1854,1693419988264484965),(1858,13872514559911377379369),(1862,108203214782563847118413862),(1863,15435874401),(1868,16711688375),(1869,132506252402895),(1871,8377402724799867251619418779992086),(1872,122060220588179),(1874,114859316620751259287593005),(1876,67103316016394208050987140),(1877,111225344864161882050388047),(1881,11474167580812160262173),(1888,138555176222816),(1890,1071984270166999175),(1891,125908712833230),(1893,11437445230550092947487),(1894,2576123542324171682469133957726216),(1897,11363487112520941248532),(1898,1148522920622260288),(1900,14610298723676822274079),(1901,15089733919010300411908),(1905,1085497268072390852),(1911,14020088505352482988085),(1915,139104932987028),(1927,9150598490336890331256),(1936,15348222528170928521238),(1939,108203030288100962167349295),(1947,132506252320928),(1948,126456051982423),(1949,140202833338525),(1952,51181200588555842052574401777100816388),(1956,314474553190408538990575878175),(1959,9150666049822886010953),(1962,124826276857169123925016614),(1966,38386863053417298511839264),(1968,63473212966837899587181743815665393708),(1969,14056927926662725967904),(1970,2150098845719558045365482201071620),(1978,14362288214),(1979,1013428127618293917),(1987,123709756276895),(2003,2031703),(2008,125908712800453),(2020,5387052824449145184297),(2022,136349106503689),(2023,1144019320927789214),(2025,139104932896956),(2028,1139540460781707421),(2035,11806488200064071442464),(2039,648557933122428969),(2042,123709957873821),(2045,37783470270965980770877486),(2047,314474553079777614144354091049),(2049,4686036011203483729982),(2050,269902968640626434001976442908),(2058,126457864577158),(2059,17046683735),(2063,120410952949910),(2065,17046683769),(2067,1387177408263913501),(2068,10921017467326362361892),(2073,314474553079768622890031177759),(2075,314474553190408538988696821789),(2076,38388006967746293205090369),(2080,8523395679379462021252),(2084,1139536064480288925)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2739506 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dc1ad82751505 0xb14540850d1452 0x15c52580e90492 0x3b6c2464275807e) (w 0x8f41f0857f16fa 0xa1c03780691276 0x13a45148a8306b6 0x2a04386855d0ac6)) (q (w 0xe3c5078a6f058a 0x92448a80db00a6 0xfc02b8a4b01d2 0x3a8454c406984ea) (w 0x1be49d850f13a6 0x159a044c0890a35 0x35544e98a650d1a 0x36c0298a9906e2))) (q (q (w 0x2454029806f122a 0x15c52580e90492 0x1a601f806914f6 0x1434037c08910dd) (w 0x292c0348a83047b 0xfe01f80e900ae 0x13e400785e10929 0x278202bce6b191e)) (q (w 0x3a674c80698da2 0x290c52083c5138d 0x42c61884670a7e 0x1ca423282a9130a) (w 0x3a4034884f1b6a 0x155c09184550206 0x942868e071c32 0x2cac01f86bb0ed2)))) (q (q (q (w 0x14fc4f040e9801a 0x1ca42ea90488207 0x381c2ab80691c5e 0x1a340fb4069807e) (w 0x10044ee41f78e32 0x21dc448846b15b2 0x231c46487a310d2 0x180c60a88cb118a)) (q (w 0x1ca42b5845501a6 0x1cd45958e0715fe 0x27bc4f589e50e1a 0xfc4f089e713b2) (w 0x270a13ac00d004a 0x14fc143ca2b153a 0x381c01283550406 0x1ca474c800d1656))) (q (q (w 0x974074806904ea 0x76c50f425d807e 0x14fc5158a231386 0x76e01287d51d1e) (w 0x2924520873504f1 0x119c0ed8a431d82 0x26141a2810b1862 0x974187825108ca)) (q (w 0x38642ab856b1bb2 0x14345958e0715fe 0x1a413a8769004a 0x2362034c00d01d2) (w 0x34f402540e98736 0x976700855683b7 0x2cac22e81af0f51 0x1ca20d7c00d1c0e))))) (q (q (q (q (w 0x5640d7827586aa 0xfc3688403004a 0xfc42ab434580d2 0x2784527825d1d82) (w 0x1a601f8069068a 0xc4212ecd051495 0x200c1bd8b090286 0x1c7469a80f707da)) (q (w 0x9721a2c0db05e2 0x3d54532406980d2 0xa7a1adc1f9042e 0x1704304873d060a) (w 0x2adc58e87350e32 0x3b40de89d2853f 0x2fec2818ac8860b 0x14c44e98ea914ca))) (q (q (w 0x2246ba87cb164a 0x14342d48e190a36 0xfc4f683051502 0x36b21b5c00d00d2) (w 0x2b021bac5850b16 0x1e8c55b835b1622 0x29640c388bf1166 0xd144e9833b06ea)) (q (w 0x15ac2c7893b030a 0x2a041ce87350e1a 0x61e01f89ed060a 0xd6e2e684850249) (w 0x1a448a818706d5 0xdd45538b34830f 0x61c2998f4f03d2 0x29ec034850d1452)))) (q (q (q (w 0x146c7308dd8830f 0x1b54125437b8a1a 0x22343d18a9f1d4a 0x1a4c42b86c1112a) (w 0x92e32e8c390aca 0x299461681932081 0x14342a285471c0a 0x8e4216439b801a)) (q (w 0x1cc48208d2b1a02 0x12641cd824b093e 0x29bc2d4837113a6 0x138c09f8735141e) (w 0x2a0432e81b30b6a 0x29ec01f89ed060a 0x85c2824239801a 0x14bc233827914ca))) (q (q (w 0xa5c4e9833b1866 0xdd40c9893b14b2 0x15ac2c585850b1e 0x29ec39a850d06f6) (w 0x27b40c9c3051502 0x2e3405c424b807e 0x2aa42fe84730706 0x171410b8373054e)) (q (w 0x2a0c12581868173 0xdd41b5418780d2 0xb5c05c424b80d2 0x3fd411e80688173) (w 0x27b40c3823d8b1a 0x29620c3c069007e 0x2454125839d12a6 0xc145408a7b030e)))))) (q (q (q (q (q (w 0x92e034803f13da 0xdae28684e51ae9 0x92a1b9c57f0f61 0x1a41ba8a8306f6) (w 0x39c69a852a8737 0xa8c28d893b1006 0x2a0453d850d0472 0x39e01f89ed060a)) (q (w 0x2a0414b890313a5 0x299401f89ed060a 0x15ac2c781c51276 0xe6c52c8cef01ce) (w 0xc145408a830496 0x29ec034803f13da 0x11041b040e7830e 0x8f40734187816e))) (q (q (w 0x39e034803f13da 0x146c04487cb1d51 0x8e6006850d1c32 0x8f607380691d36) (w 0x92e006833b16e9 0x8f4151c1b300c1 0x39c01f89ed00d2 0x1b5c63c86b8847b)) (q (w 0x1d54560865b05de 0x1c3414f88b30fea 0x274c19d839d0e6a 0x1c345078a6f068a) (w 0x127c2c5856b0572 0x24ec0c2855d09f2 0xc1454089150b1e 0x6452c8a651506)))) (q (q (q (w 0x39c034823d04fe 0x381a00cc03f13da 0x6417086db096e 0x13e401f89ed0572) (w 0x1a4073823d04fe 0xfc4f680e70546 0x39c03484e900d2 0x75462d86d28033)) (q (w 0xdd42d88a590f3a 0x2a043868a650472 0x15c0308915060a 0x1164016423d9d36) (w 0x3c407a80070102 0x1ed43ec87fb024a 0x29640ea8899204e 0x16141ba8345025a))) (q (q (w 0x8f42f282390ad6 0x24ec0c18a8311de 0x18402b83071d36 0x245406d839d02e6) (w 0xc14540870d141e 0x39c514801900ee 0xa8c034803f13da 0x1a401f89ed01ce)) (q (w 0x29a00cc403000f 0x3b04073c72905a2 0x1a400381c30b52 0x4b60068b2a81eb) (w 0x31fc1e686d503b5 0x278c302865d04f2 0x26f45f382e704a2 0x231c2818a9f10ee))))) (q (q (q (q (w 0x163c4888925118a 0x3d439a812d0ad6 0x27944f587190d1a 0xfc00c89f113ce) (w 0x1a400381c3004a 0x3d62ab80068033 0x314c00784b11c0d 0x3d40d98d110b7a)) (q (w 0xdd409640f580d2 0x1ca4012835503b7 0x6603480070032 0x2c2c33b8fd90115) (w 0x3c27c85bd074e 0x2dca11cce9b0c5e 0x27741298cf306be 0x38422a80d31b2e))) (q (q (w 0x14347038aff1c32 0x278c2e081c313e2 0x26f4006802513ca 0x1c3c2ab83a7003e) (w 0x3d44f889e513c6 0x3c27c85b30ad6 0x1aec4278e9b0c5e 0x1c01281c30032)) (q (w 0x34ca003c03f00d2 0x393a00cc7211e4e 0x125a00fc70d0ff2 0x1c741ed885101f6) (w 0xe443868d92807f 0x58415780aa80d3 0x1c4040812518d2 0x167472e40ab8252)))) (q (q (q (w 0x2a8c0b38c1481eb 0x2e449d8a65030a 0x1f1455b833b06e2 0x7c45f88b313a6) (w 0x1c54187350eae 0xe7406d8a7b0e1a 0x1bc12e83051502 0x1be12e850d122a)) (q (w 0x1ba4379816306b5 0x1ef406d870d1582 0x2adc45f87c50f46 0x1d6445c886b1166) (w 0x16f205cc185073a 0x4a60da8c531e1e 0xdc449d80b91451 0x36c3d18e4f13a6))) (q (q (w 0x29ec32e8759117e 0x9741828a81073a 0xfec21840b9800e 0x274c05c8a8306ce) (w 0x1d6445f87a31c9e 0x1bc52c8f4f0cba 0x36c5148a7b000e 0xc145408915073a)) (q (w 0x244727406f84ba 0xdea048c39d01b6 0x64c12e40b986ea 0x16347fa416180de) (w 0x1bc12e81611506 0x58c092406f93da 0x24ec18881850dd2 0x231445f83710f46))))))) (q (q (q (q (q (q (w 0x1d5c4e987bb0f42 0xe7400f88bd0cc2 0x1cd4386825d000e 0x75432e843282c3) (w 0x58448a80b914b2 0x9741828a81000e 0x18a403b8bcb14f6 0x5862868a2914f6)) (q (w 0x61406d839d19a5 0x3fd449d80ef122a 0x2a0c2c6818710de 0xc14540800702c2) (w 0x1bc12e8a2900ee 0x3412f406f93da 0x59e0068ba882c3 0xeb20c3c00d0809))) (q (q (w 0x3447c4193801a 0x97e0068c3c847b 0x1b2a13cc00d1d51 0x3442d429f801a) (w 0xb460068d96855f 0x1b62183c00d2081 0x3422b4345801a 0xd7e00683a486b7)) (q (w 0xb620d1c00d0345 0x343a442d9801a 0x6fe00681be86c3 0x7ba1b3c00d090d) (w 0x3411f41ef801a 0x2c600680b0847f 0x4a0e4c00d0391 0x1c40c6400d801a)))) (q (q (q (w 0x1c607b80908027 0x182048c4e91505 0x1bc2d48d351592 0xbc456087f51536) (w 0x9744f683051502 0x636037825d0122 0x1bc0c682a31229 0x3f320c6c25d13da)) (q (w 0x6140b181250252 0xbbc3748ced1276 0x1e8c3de80db0622 0x22cc55b88bf0f8a) (w 0xe7400387350eae 0x27b41828a810e1a 0x92c48a833b04ba 0x27b4037818d13a6))) (q (q (w 0x1bc12e809104ba 0x6cc03889148123 0x5cc030893b0306 0x27b403783051502) (w 0x24403b89d304ba 0xfbc2bf809480e3 0x20404281ff04aa 0x3a408c875b0256)) (q (w 0x2a7c3e381470292 0x1ed43d987c11612 0xe7406d870d024a 0x3bc37040818e6a) (w 0x29bc00385c90102 0x1aec1828a81141e 0x5cc49d809100ee 0x245409488ef0306))))) (q (q (q (q (w 0x27b403780610366 0x2a4055408184ba 0x1eec3d081470292 0x409c3fd87fd0f56) (w 0x36c03b81d50892 0xd840064085873a 0x21452c80811506 0x60c0d988ef122a)) (q (w 0x5cc03081291276 0x2a045078a6f000e 0x9744f6806f060a 0x3651480710122) (w 0x14b2037c3371505 0x14343988aa70492 0x972038c00d04ba 0x397a040c0710172))) (q (q (w 0x3dc5448733094a 0xf8457f80d30a52 0xa0c5324085801a 0x28404289d30f7e) (w 0x372c1c98f771276 0x1cc470381231bb2 0x1c3c12e850d15fe 0x204038800d14b2)) (q (w 0x7a037c25d00de 0x37644e98023186e 0xdd428d836b01a6 0x14340068391000e) (w 0x66c477408184ba 0x3bbc45f8821049e 0xe440408a590cba 0x29ec038806f1502)))) (q (q (q (w 0x1be006825d000e 0x24ea040c3750589 0x1cd400f408586e2 0x35d40698a8313a6) (w 0x13941ba851b00ae 0xe4412e80070a1a 0x9740a68a81001a 0x972048c07100de)) (q (w 0x45c0344095829a 0xdc44e9816d10a2 0x202c3d188b71276 0x2a0c5b888bf1042) (w 0xe4412e800700ae 0x1c3c04a8a81001a 0x1bc038809114b2 0x38fc80f8ec6801b))) (q (q (w 0x205c3f7406f8a1a 0x1ba038c38f0322 0xc52048c14b0216 0x93404ac7410a1a) (w 0x183c30d8a508153 0x2e624a83568157 0x9424a813b1b59 0x5e012801681d3)) (q (w 0xc3c482807113b9 0x9451082510122 0xc720a3ca27001a 0x51c0a58a1f0216) (w 0xf6c038892b120a 0x94510868d0332 0x3420189dd144e 0xc741e783a880e3)))))) (q (q (q (q (q (w 0x2b2c4954147804a 0x43c08687b90293 0xb9c1288a1f028e 0x100c4ee80251442) (w 0x3bc3f88904821f 0x181450f806f0122 0x6641ed80711256 0x27740d0810f1386)) (q (w 0x288438c868d0806 0x14fc0068a27004a 0x3fea038c53f145a 0x3bbc3ab8153097a) (w 0x35c445f8da307ae 0xbc4390802700b2 0x3a417380ef1386 0x288451189f304a2))) (q (q (w 0x6843868769004a 0x9e20189dd0722 0x9c50f84b506dd 0x94510840313ba) (w 0x1c40548a2b144e 0x9e29f800d000e 0x66449580910aad 0x340128a210d1a)) (q (w 0x1ba038c53f144e 0xb044bb892b021a 0x1c44e18e9913ba 0x9c51380251442) (w 0x9413a800d0a7e 0xd52038c00d004e 0x28b424a872906ae 0x14fc006802500e2)))) (q (q (q (w 0x28944184071804e 0x241410d8dd9020a 0xbc41438045017e 0x289c0128a210652) (w 0x1165168dff1456 0x6841c88f6316e1 0x1144ee40918e1a 0x28b424d8a1f0122)) (q (w 0x288451189f30a46 0x1165158a27004a 0x9d40228769035d 0x14fc0138071004a) (w 0x28a013c00d000e 0x252022c24d014e 0x94022849506ae 0x3c82022c027001a))) (q (q (w 0xf6c00f8359022e 0xbc439a871d00d2 0x3fec77740698722 0x21d445f8dcf08d2) (w 0x19843d186eb1006 0xe44178816d003e 0x23546f2401f8e42 0x19746b5868d0e32)) (q (w 0x2ac4f189f113ca 0x7c5ed836e80e3 0x1c40348a6914ba 0x9419480c10806) (w 0x24ca00fc50d0e1a 0x272c32e83710516 0x2465218a6914a2 0x24c204ac42b138d))))) (q (q (q (q (w 0x360c81c80a786e2 0x24442b58e5908ce 0x2dc425088b3156e 0x1e8c06982848153) (w 0x24fc45f851d031e 0xdbc1b88eef08aa 0x285c52e89d70cba 0xe4404880950152)) (q (w 0x7c40a840300e2 0x94291824d0156 0x7e2868ec10e1a 0xdc441088b71271) (w 0x1a45b889d1117e 0x29fc20189eb0722 0x3b04386801f1492 0x70c051401f8a1a))) (q (q (w 0x1c0138045003e 0xb9c128401f801a 0x98c05d8a1f1386 0x100c51589dd0e1a) (w 0x2884511852301ce 0x37c5168a27004a 0x94003801f143a 0xd6a00fc027001a)) (q (w 0x28c28d873106ea 0x7c13a80270a1a 0xc200fc00d004a 0x205c40c8b1d1612) (w 0x138445f8b70804f 0xc61ed871d0722 0x7a022c0fb08e1 0x502034c00d074e)))) (q (q (q (w 0x7a038c241044e 0x293a048c00d02b2 0x155a04aca411086 0x271a054c0610366) (w 0x3a640548a43012a 0x1ca431c86bb004a 0x1a400f800d0122 0x153a055c6d1012b)) (q (w 0x94c17787031bc6 0x146422a80e119e6 0x8a411c8da10aae 0x35fc4f1872d0a1a) (w 0x2ac4f0862f109e 0x34012809513ca 0x3a04ac069003e 0x2902055c6a71b76))) (q (q (w 0x2a44e38a430772 0x213c01280171d32 0x1a400f800d0122 0xce409d4017812a) (w 0x40a048c72d01ea 0x1cb411480910822 0x25400b89dd0a1a 0x7c006802500d2)) (q (w 0x43429f8148802f 0x10e405884290436 0x16a400f8419004a 0x1e4a034c017001a) (w 0x35c4d987d900ce 0x2cc459d8ca701ba 0x182c4b883910e6a 0x287c51581d50e1e)))))))) (q (q (q (q (q (q (q (w 0x14fc4f98a231442 0xe9c427802500d2 0x684003800d003e 0x155a033c7a9002e) (w 0x5340454069829a 0x106400f800d0146 0x272c1b889328117 0x8a439640959486)) (q (w 0x29e0538a408153 0x5942e881751609 0x17045ee8571033a 0x185c05480a703aa) (w 0x1e8c43588b7012a 0x22e440a88210fbe 0xe445b88031117e 0x1dc0458ec10e1a))) (q (q (w 0x3401280070a46 0xe447a440318832 0xdc449580691d82 0x1cb438781830452) (w 0xc450e8a1f00c2 0x7c1d3884f0832 0x19c00b8007001a 0x155c043800c8063)) (q (w 0x7c0188a4f00d2 0xc60338017001a 0x16bc45f8dd30eb9 0x21843d186e50e6e) (w 0x120c1868b311032 0x1c3c2e0839117aa 0x288450f8a2b03aa 0x34c051853f13e6)))) (q (q (q (w 0x104428d856b015e 0x2ac02e809102a6 0x125430182a90452 0x1434394872d109e) (w 0x5c0038419004a 0x1e006801f0062 0x17142c8400d8916 0x2dc48028754802f)) (q (w 0x1a64159401f8e6a 0x1e3c3c987e51366 0x1532018c06500d6 0x1f6202ec5770256) (w 0x27b2032cd9d1132 0x1a1a033ca81060a 0x1a60a085dd0562 0x28c035c00716a1))) (q (q (w 0x74396800c810f 0x271200ec00d000e 0x744ef408b9d32 0xc3c146401d800e) (w 0x3400e80918e5a 0x8a40218b6a812b 0x3b0400e872d012a 0x29e00680870b52)) (q (w 0x1fd454d8ae511b5 0x2dac055c0fd1c9e 0x9400e8f3901b6 0x29c048839d001a) (w 0x32048c01d001a 0x29e00e828d1d32 0x242057c1bb1715 0x2bc4704091814e))))) (q (q (q (q (w 0x20642d5892d049e 0x1c345848a3f0796 0x27147608e4f0176 0x9400380291466) (w 0x36c1c785a9001a 0x9dc51640a7832e 0x3f43f883cf07b6 0x16a4760853b1386)) (q (w 0x29c79c81970832 0x3401280870122 0x37741268b92815f 0x2a6c45f85951886) (w 0x1fd43d18a2d1256 0x393c05d80ff0156 0x236c29d89c301fa 0x940538f39015e))) (q (q (w 0x36c1c78087001a 0x5a451c40a78122 0x29e00380a70157 0x338a057c42b0019) (w 0x3b0438680af004e 0x28d40148a331436 0x34012800713ee 0x65c06d838f0b52)) (q (w 0x1c6c3378288804f 0xb62058c2c10d1a 0x12f40588a2d059e 0x325450f8cab14e6) (w 0x3b4c29d89f31442 0x207455b8b091122 0x319c67188171032 0x94760842b14c6)))) (q (q (q (w 0x65c06d838f0b52 0x9a058c027001a 0x1a3c74640df8a76 0x3b4c56081191bb6) (w 0x205c40c8b1d1612 0x338c036855d0ac6 0x2bc53182c1045e 0x27cc5118a210e3e)) (q (w 0x9c058870d01be 0x36c1c7800d004a 0x1c05380ab032e 0xa6a013c091010e) (w 0x198c58e8ab70aea 0x338c5c488170cca 0xf7c1ea87350582 0x2a1c18c406d9ffe))) (q (q (w 0x206c38684ef00ea 0x20645848817163a 0x11e203ac81d1122 0x28f2013c027000e) (w 0x336c29d80918052 0x29e003800d0122 0x9340e5814f0cd5 0x344453940af9dee)) (q (w 0xd547e98cab029e 0x9477b80af0e52 0x9c00680a700e6 0x2be38f8bfc814f) (w 0x21c0038ff502dd 0x156402c40b1804e 0x28fc79d80f9125a 0x940038a330176)))))) (q (q (q (q (q (w 0xe440138087001a 0x3cec5164059814e 0x14ec510892b0176 0x100c0128059163e) (w 0xe440068027010e 0x271202cc0a7012a 0x25600680070856 0x270a05dc02511b5)) (q (w 0x16404a853b0856 0x236c00e4059801a 0x8c204ac00d004a 0x28b407c8c3b1942) (w 0x202c3ee88cb1222 0x804057853b100e 0x2c42b5801d012a 0x298c0438027014e))) (q (q (w 0x256006802500b2 0x254054c4190151 0x25602c800d0652 0x39b4045c08b13bd) (w 0x2be04a800d000e 0x7e4058c847068d 0x15ac2c480371f62 0x2947d880b0806f)) (q (w 0x5f40c086c90266 0x69c09884d3006e 0x12847ff892d079e 0x286c03b82c10722) (w 0x29670b8a31116a 0x1f6c44885e91825 0x93c40d881d00ea 0x28fc07c88e109de)))) (q (q (q (w 0x28cc50d89c5014a 0x9c00389f7146a 0x340128a63010e 0x2bc1608391012a) (w 0x3203ac059014e 0x2d7a052c0750176 0xdc0dd800f00c6 0x134c04c86c902f6)) (q (w 0x23ea01bc1a70212 0x93c03688170a4e 0xf3c01b88df033e 0x1cd42508fff1256) (w 0x27cc51182c10722 0x152201bce17143e 0x1b541b684bd0cc6 0x3ec476c87390712))) (q (q (w 0x35c290878f160a 0x73c0e9830b01a6 0x1edc3cc82330026 0x206440d8a9f0fb6) (w 0x24ac46f8c3b049e 0x16ac79d80f90fee 0xe0c0208037145a 0x27cc4e18a1f116a)) (q (w 0x1d4052853b1446 0x10641c882c11c2e 0x1c3409f8095015e 0x9c09185a9014e) (w 0x9402c8a63010e 0x1c0554013801a 0x341d380138026 0x16ec79b81e2804f))))) (q (q (q (q (w 0x24b401bc4ff0356 0x20645f488b711c2 0x1ca431c8a310926 0x9c00e80910722) (w 0x4c006806b145e 0x13fc0974041800e 0xe4403282bf11c2 0x28cc30b80130122)) (q (w 0x166003800d004a 0xff458286e508f5 0x24b434580f118c6 0x13fc32d8b8b0dae) (w 0x23845ee86a9024a 0x2c743ee886d0f76 0x1ff415582b7057e 0x11fc22c87f50ff6))) (q (q (w 0x4dc1868449032e 0x28fc02c8c0d120e 0x27dc30b80770082 0x1c340128a33146a) (w 0x1ca431c8a3103aa 0x28bc00e80910722 0x1c009800d00d6 0x1e0038a1b004e)) (q (w 0x313c007401d8a76 0x10679b8f8703c6 0x1aec006801d08e9 0x9c05480598026) (w 0x741234065801a 0x69c020406d801a 0x21e27e800e80eb 0x2fa4495803711bd)))) (q (q (q (w 0xdfc44c8819116e 0x180c31c8a1f0396 0x9c0098c95143a 0x1ac02c801d001a) (w 0x2464278a1e806f 0x6ac50e80411255 0x20645f4892b11be 0xe4401380a31132)) (q (w 0x182c00680130122 0x3b041c88c0b0122 0x7402c806b006e 0x9c003801300da) (w 0x61447f401d801a 0x1654329809c806f 0xf4c211406b881a 0x4943338c57104a))) (q (q (w 0x1eec40c86a903b2 0x1fec3fe8b0910da 0x1c3c0c78137061a 0xe442e0860b03aa) (w 0x8cc0b58fee80db 0x226464787d9001e 0x36c090890510fe 0x3b041c8806d01a6)) (q (w 0x1ca40ea860b053e 0x288c49587f7143e 0x213c1238059004e 0x7429b8a2d00d6) (w 0x194003853b17fe 0x16a003c00d0026 0x39d2006ce4d0722 0x11c10540138aa6))))))) (q (q (q (q (q (q (w 0x1c245a68310803b 0x9941364027800e 0x2144079815480b3 0x23d202dc80b000e) (w 0xc32032c8fd06e2 0x1ae0038b230d56 0x12e2f5804b0bd9 0x1aa036c20f067d)) (q (w 0xe0a02cc68d00b2 0x1434474406b8886 0x150c00340959552 0x1cc416886e0813b) (w 0x176402540a59c0e 0x1a3438986ef0de6 0x2a609a8a3c814f 0xcc15386ff0ce9))) (q (q (w 0xae419d823b0482 0x28f2019c21705c2 0xe22055ca850016 0x1c38486d5200a) (w 0x24b4005893e815f 0x28bc0058a4e8163 0x1c2438b811c8177 0x163c16240df800e)) (q (w 0x39e27c846081c3 0x196032814d0d21 0xdf40238f65004d 0x1c178829307b6) (w 0x12ca013c0d701ba 0x1c9c4b788ad04d2 0x4f2023c0070e12 0x3b8a06bc0070e12)))) (q (q (q (w 0x18b46d9867103e6 0x6f452d40e98b8a 0xe1c18840f19482 0x3ce003870905e6) (w 0x1c1ed801d16c1 0x241448189c2803b 0x29740058a3081eb 0x1cac2a0822281f7)) (q (w 0xf7c32b86c70982 0x1c245c886950702 0xfd207fc2b5000e 0x2741db8a2b0086) (w 0x10e00385410146 0x27454c8d551255 0x1c9409f851f0207 0x41600385410146))) (q (q (w 0x41407ac0f50a3d 0x1c35d809d0e4a 0x62435d80f4820b 0x1c04e8725020a) (w 0x202c06b801d020b 0x1c4439388ad0f46 0x3d200ec0070e12 0x37406d811f007e)) (q (w 0x2adc44880ff003a 0x228c45588211016 0x1c943888727115a 0x1c35d809d0e12) (w 0xfe005851e803b 0x10c510801d2046 0x7604e80070e4a 0xce4ee80331385))))) (q (q (q (q (w 0x37651c800b14fd 0x5341bf88b70205 0x28c04e8a270b06 0x208428f80070a82) (w 0x1c943888727115a 0x3dd207ac0070e12 0x3d407fd0230016 0x740218a211456)) (q (w 0x274511809d000e 0x17140668fb0803b 0xb8c0db40cd9c0e 0x53403085550b1e) (w 0x180c67d8b69058a 0x29406641038a1a 0x1c2868c2d0206 0x28845158419019b))) (q (q (w 0x1c2a080a30086 0x7604e89f3003a 0x286a084c541000d 0x1c29e809d003a) (w 0x3340698046803b 0x150405180ed15fe 0x2740058a2d0e22 0x41407a4047800e)) (q (w 0x28c02181bd019a 0x28b402389c30a82 0x7451080070016 0x7604e8a2b013a) (w 0x74228809d0611 0x33c02d401d800e 0xbc400387090f46 0x32da023c3290182)))) (q (q (q (w 0x22b439388b101d2 0x288c5168043008e 0x1c38b800b0e12 0x11e04e801d1442) (w 0xe0c0c481231209 0x294398892b1162 0x1c4e1894706e2 0x10c5109023013a)) (q (w 0x27402385410146 0x28ac003800b003a 0xc24228401d813a 0x7604e8007003a) (w 0x10e4ee84091439 0x1dac01880490249 0x26cc163804b0f2a 0x1bcc17a80a70352))) (q (q (w 0x3cc4fe84230dde 0x10dc1c68a0b0312 0x208406d838f032e 0x2c7445687a30f7a) (w 0x1c9c4518ab707f2 0xc600387130e12 0xdfc023ccc50ec5 0x21440138e6701de)) (q (w 0x202c41088ab07b6 0xfe458e88ad0f46 0x1c9c4518ab70a46 0x1c02187130e12) (w 0x388c34b8470804f 0xf8402340498096 0xdfc09280ef0202 0x1ef418983110042)))))) (q (q (q (q (q (w 0x228c55b88ad0f46 0x1c38987090e4e 0x8600080030a46 0x1f4c3f488230091) (w 0x19451340478f3e 0x63c20e832d0093 0x11c37983110042 0x1e5458e80010412)) (q (w 0x22b43d180d70fd2 0x228c55b852307f2 0x10c38987090e4e 0xdfc2c14021800e) (w 0x774053830d144e 0x1e343e680211e82 0x2adc29183f9163a 0x1e8c02180d71146))) (q (q (w 0x1c4c3848727115a 0x195c0244021800e 0x28c0108b2300b2 0x22ac44888ad0f46) (w 0x1c38987090e4e 0x10c2918031004e 0x19b40f540219b42 0x3a6c007849f08b6)) (q (w 0x40518a271c16 0x11c40788810d1a 0x204c3f487eb0096 0x2c7445687a301ae) (w 0x228c55b852307f2 0x10c38987090e4e 0x846d085c1000e 0x27400e8109004e)))) (q (q (q (w 0x1604406885c8003 0x1cec2f584c51b9a 0x1dbc3b986570dd6 0x2c7434c81a907be) (w 0x1c2439388a3156e 0x148c00080070e26 0x7404e81090086 0x42a580068003)) (q (w 0x2040814001813a 0x17941a08a270043 0x27408480430832 0x7400380010c1a) (w 0x429e81348003 0x29450f4001800e 0x37d470340279386 0x229443480a3004e))) (q (q (w 0x1c9c456880b09d6 0x1c38987090c2a 0x4003854b0086 0x27400e810913e6) (w 0x760058a2c8003 0x400380278a96 0x2745154001813a 0x7450d40018002)) (q (w 0x24640058906803b 0x286c0198a208063 0x277415189048067 0x27740b9892a808f) (w 0x4240518a1b0093 0x8644e1404b813a 0x199c6a1405993ba 0x16450e405b84e2))))) (q (q (q (q (w 0x1c29e804a80cb 0x142c001818a8097 0x1f9422587cf0fce 0xba405786190fd6) (w 0x228c4658be70e4e 0x15e42bf8b09153e 0x9844018a9b1016 0xbc41f68d35052e)) (q (w 0x1cd400387110e12 0x270c19d80948007 0x286c51089dd1746 0x42400080030d76) (w 0xe04e89f30096 0x28c040c0471435 0xcc00383ed04c2 0x404e8003144e))) (q (q (w 0x3052001c04b0212 0x2adc5f38447032a 0x228c3a98a9f163a 0x18343428727114a) (w 0x1c4438486bb0d1a 0x11a019c735000e 0x286c02c83ed04c2 0x28c023ca27000e)) (q (w 0x404e80030066 0x72001c04b0212 0x288c0018007013a 0xe003853d013a) (w 0x7a025c53d000d 0x6e454f85790afe 0xa2c1f088190c96 0xe44384818f116e)))) (q (q (q (w 0x1cd4003871101b6 0x12c0698e2c812b 0x27cc00f40a7813a 0x192c2bc857f153e) (w 0x22dc14585351032 0x2be1c880070e12 0x286c495857b1209 0x172c1b140cd815e)) (q (w 0x2c2454f830d051e 0x12b42518579156e 0x6247a488171032 0x22dc14583e10a6a) (w 0x1c38883910e12 0x270a067c1970e6a 0x33c50d892b06e2 0x27cc06681970a52))) (q (q (w 0x42404e80070e12 0xc02580a70722 0x7408480a30002 0xe003809d0096) (w 0x21542648e63003d 0x22fc4658cad1032 0x37c1ed8359001a 0xe4400387110e12)) (q (w 0x25406780ae801b 0x344e183711256 0x143451189f30b52 0x22413c400d9436) (w 0x251c6168e1906ea 0xcc4e18a1f1442 0x124023839f077a 0x288c0038711027e))))))))) (q (q (q (q (q (q (q (q (w 0xc0068a1b0a1a 0x287a00fc09d0002 0x20451383bd05be 0x1434006801f120a) (w 0x1c44001809d1436 0x1c1648001000e 0x27400e80070a7a 0x6003853d000e)) (q (w 0x3a001c5630955 0x1e26c8f370422 0x3ec40b08001095d 0x129c4f4821306ee) (w 0xe0a006c0010b8a 0x345c0348aa518c2 0x5c0f48365096e 0xd3c0f385c505ae))) (q (q (w 0x3bc22640178002 0x1a341ed88a30c66 0x1cc407182dc803f 0x1434004851b0a32) (w 0x2acc0a840098002 0xbf41a5849d015a 0x242a540338002 0x80c03540098a86)) (q (w 0x2a02023c50d08c6 0xd9a025c009024e 0xbf41a6803b0022 0xee1268d048023) (w 0x381c07182431421 0x1a65258aff0e62 0x1434004824d0076 0x9405c403b8002)))) (q (q (q (w 0x1a40048ccc80d7 0x1a6000850d0012 0x270c07783db0829 0x25dc495820d00de) (w 0x27745138a210582 0x213c0358025145a 0x212c5df853f0002 0x271a037c0010a1a)) (q (w 0x1dc1608ecd0022 0x27840658a431492 0x1bc0ed8a1d149e 0x212c427806b14c6) (w 0x12c2868069004a 0x1a2008c0010076 0x4600080111b52 0x2600880090915))) (q (q (w 0x2a54396831b1fa5 0x2602580090002 0x1f2008c53f1485 0x9040388141036a) (w 0xb5415c806114fa 0x41a781e7001a 0x40f88bcc8077 0x45402f821e8097)) (q (w 0x27c6858181046e 0xa040bf81a3081e 0x17e00081ab0b2a 0x176283855d00b9) (w 0x1a618080e30645 0x205c5668a9b0f15 0x1a5c2ae85630bce 0x364c5048e630372))))) (q (q (q (q (w 0x241465981971aee 0x18dc39a83db1442 0x286c00e8a23001a 0x1c1419480c10e9e) (w 0x42d487170012 0x286c01d89dc80d7 0x1ae1948a2700d6 0x1aa037c0010605)) (q (w 0x1ae29e82c90a86 0x36346bb86bd1411 0x1d3c1ed8cb3032e 0x241439a87170e0a) (w 0x10ec730808c80e3 0x24ac1e781ad0b1e 0x1ac451081a50d0a 0x1bc03889dd002e))) (q (q (w 0x286c00e850d0c6e 0x1c1419480c10e9e 0x435d85a90012 0xb24035853d0a86) (w 0x1c67598dd680d7 0x18c7e682e300f5 0x1ac12e40638002 0x9ac137802c80f7)) (q (w 0x1e5c031845501a6 0x81c703851b0c02 0x15742b1894503f2 0x268c73b8221065e) (w 0x207454d8ab719d6 0x6e434b8699102e 0x1cd41ed8d770846 0x143453780c10b92)))) (q (q (q (w 0x79c16a801504fe 0xec4f6839700a6 0x18dc48a80090652 0x34532872100f6) (w 0x40358a3b14f6 0x40541a28568805b 0x12ec0118e591422 0x3413f802d1506)) (q (w 0x79c53d82d5002a 0x28ec03d806f0a1a 0x17ea006c00100d6 0x171416b8ec5055e) (w 0x35dc345868d14ca 0x241cb850d0e6a 0x560008637122a 0x163401182af1cb1))) (q (q (w 0x1ec28680151506 0x4006806b1476 0x3dc5fa893a802b 0x34ac21d402d81de) (w 0xfb449d8ac90b1e 0x1d5201dc5a9079e 0x11a41bf8757016a 0xbbc37982f7063e)) (q (w 0x2a7c43b83331c56 0x231446382051016 0xec55189a11196 0x2a0c39a868d005a) (w 0x189453282a50e42 0x544f6834f002e 0x1bc48a800d0d76 0x1d3c51d807b0c6e)))))) (q (q (q (q (q (w 0x79c19480c10012 0x36000806b1452 0x3200ac00100d1 0x109c482400d9f4e) (w 0x288431b83db1d96 0x15042278a23003a 0x202c19480c10a86 0x1c1462e8727115a)) (q (w 0x3f2200bc0010e2e 0x28241ba88d11c36 0x27a41ed8cb31d8e 0x113c00e86370a1a) (w 0x1c143a785430592 0x171402587170012 0x3932016c0010c5a 0x1cd47f38d4b09e2))) (q (q (w 0x2401680168097 0x12c2f28016805b 0x22b44518821156e 0x32dc5048727072a) (w 0x1c1401680dd07b6 0x243200bc7170012 0x2412016ca330c6e 0x42a1844f0c6e)) (q (w 0x5e00b81970097 0xc9c0e682350039 0x226c018837f0502 0x1f7c313870516b6) (w 0x3a144568821180a 0x2400b82c10e2e 0x223c51040638002 0x370c0164069803a)))) (q (q (q (w 0x1aec1a9806900ee 0x286a016c0010582 0x1a600089050c6e 0x242473982810791) (w 0x2dfa035c0010176 0x24b4470837f00be 0x41408637064e 0x300c5cb894880bf)) (q (w 0x241c47a850d008e 0x73400a806b00be 0xb42e280692052 0x3014031819f0342) (w 0x22ac41087df043a 0x5c74282c1115a 0x106417287170012 0x14f4000800d0652))) (q (q (w 0x31742228a20802f 0x161470d80c2805b 0x3dc01689e91d8e 0x24164804900de) (w 0x289c50d801d0a1a 0x3dc01640478a86 0x10ec3798836805b 0x163c0d683cf0bda)) (q (w 0x24ac10086850d1a 0x15040168a1d1442 0x22b4405862713ba 0x11c74288a3163a) (w 0x112016c0090e2e 0x1bcc3cf8335105a 0x17c42f68665098e 0x1a341f283eb02f2))))) (q (q (q (q (w 0x28d451982010d0a 0x202c31383290182 0x228c55b8b1d115a 0x11c01687171d0a) (w 0x962016c01d0012 0x30b40378ec711a2 0x14342a08a1d008b 0x5c50d8001005a)) (q (w 0x5e29e8543001a 0x400b86371229 0x11e00b8ccc805b 0x158c2a382671b19) (w 0x2cfc37182f70992 0x2ce44a8827d1eba 0x3041cb819707b6 0x17e39a82010652))) (q (q (w 0x1e24049846d0099 0x35406c81df0f9a 0x20243ee87bb024a 0x60c07b878b100e) (w 0x4a4030893b11de 0x1dc19480c102e6 0x13600086170402 0xec02689af14f5)) (q (w 0x29bc39a805f13da 0x185c10085e500ee 0x10d4172404d9452 0x32a40e680150ad2) (w 0xf3c19788070fba 0x80419480071c4e 0xf641ff40638002 0xa9416689da80d7)))) (q (q (q (w 0x18c53d806b13da 0x123c26b893b030a 0x3bc6958111202a 0x21bc01184111cb2) (w 0x17940268a830b1a 0x3419480090b92 0x1bc016850d1452 0x5c51d80471496)) (q (w 0x114532400d8002 0x14340238a4b001a 0x3e9c00080171476 0x113a00bc2db001b) (w 0x4fc025402d8066 0xdc4500892a8067 0x286c00e802f1966 0x1c143a786bb00ca))) (q (q (w 0x2772022c0010012 0x286c000806f037e 0x1c9c45688210be6 0x289c00487050e22) (w 0xb240228069003a 0xcc2a1802d0a82 0x317429e800d002e 0x400b80c5005a)) (q (w 0x28ec052825c802f 0x3e9c00b800d13a6 0x2fc0468992801b 0x760008636802f) (w 0x32cc482856104f9 0x6844e18a21003a 0x943a780a30a7e 0x76c004800d049a))))))) (q (q (q (q (q (q (w 0xce427800c805b 0x32d449580f70829 0x16841ad851a808b 0x287451381a1008a) (w 0x75a023c50d145a 0x11e00080470a7e 0x3852026c0111441 0x11e012804d008e)) (q (w 0x244c49c839700e1 0xf3c218893e809b 0x94026841500d6 0x41008637018e) (w 0x396426b8144809b 0x134534406382a6 0x13b40318a2d13ae 0x3bc09c835b0706))) (q (q (w 0xcc02386e106ea 0x24126806f005a 0x32016c00d004a 0x3cec4834047849a) (w 0x20746eb85f3125a 0x30443eb87dd1536 0x28fc5a88a2f1436 0x28e408d82c10c22)) (q (w 0x2402382010066 0x940168a33138a 0x36a44ee402d801a 0x14fc032c001009b) (w 0x5c497406b801a 0x292434689a107da 0x1bc286820100d6 0x1cd4006802514c6)))) (q (q (q (w 0x19401280110012 0xfb44d04011801a 0x15f4100868d124a 0x36a437083b713d6) (w 0x1bc00487350022 0x4006802514c6 0x5e00084068023 0xdd44f8835b00c5)) (q (w 0x4006806f1b52 0x18c035801680c7 0xb402380330022 0x36a44de4011801a) (w 0x4016800d0022 0x46d4800c8023 0x46016801113be 0x398a00bc0011095))) (q (q (w 0x2414659832f15d2 0xb607e853b0402 0x202c4658aa3144d 0x3f429d8201065e) (w 0x3401288db0012 0x11c008803307b6 0x19629b801080c7 0x3cec07c83f30089)) (q (w 0x2a6c74f4045944e 0x38cc40b868b00d7 0x24141e78cb50be6 0x289c50e8045005a) (w 0x1d3c032901714c6 0x340128f390012 0x14ec01980fd00c6 0x2602382010022))))) (q (q (q (q (w 0x9400488db0021 0x2dac0084009801a 0x14ec02640098012 0x40048011001a) (w 0x1afc098892c8013 0x28fc59483cf07c2 0x401780251466 0x3454580088023)) (q (w 0xeac1e140098002 0x418f400d8002 0x11600083228067 0x16fa023c0010641) (w 0x41a4404d8002 0x19600083b080c7 0xc9a037c0010649 0x4140407b8002))) (q (q (w 0x20600080e280fb 0x3aa044c0010635 0x417e408d8002 0x25600083168127) (w 0x74204ec00105fd 0x41e0409f8002 0x29e0008778814b 0x1ada056c0010f49)) (q (w 0x40b340af8002 0x2e600087e2816b 0x34205fc0010325 0x44b040c38002) (w 0x32e00082fa818b 0x2342066c0011199 0x44fc40cf8002 0x35e000823c81a3)))) (q (q (q (w 0x262206dc0010add 0x44c740df8002 0x3a6000850881c7 0x2a2a075c0010741) (w 0x436240ef8002 0x3d60008da881e7 0xde207cc0011549 0x435141018002)) (q (w 0x4260008176820b 0xe2086c0010699 0x41d940398002 0x446000835e821f) (w 0xd3a08ac00106a1 0x403f41178002 0x46600081e480ff 0xd2a017c001005d))) (q (q (w 0x40f0411b8002 0x47e00083a2823b 0x7ba090c001077d 0x400d41238002) (w 0x49e000849c8037 0x392095c0010391 0x356466040018002 0x4be026811081cb)) (q (w 0x400c1c283950999 0x3b2a099c421126e 0x4d61ed88b715d2 0x110a088c1170221) (w 0x1ec0198dd90e02 0x4e638e8966826f 0x1cb209dc10f008d 0x264209413d822a)))))) (q (q (q (q (q (w 0x5067608a80827f 0x26843778d7b0585 0x10c51541458e3a 0x279407a8a648087) (w 0x5262f78a3a828f 0x13a05dc0bb1495 0x2eec1c1810b027e 0x1e45ac80a50376)) (q (w 0x13e0d5858f0186 0x25ea03cc2c115a5 0x21a002c0050196 0x274a043c0b309ee) (w 0x28a052c7110e3a 0x36c1c140b39a0a 0x36c0fa40c381f2 0x20404683828197))) (q (q (w 0x23408c804481b7 0x2040838104808b 0x46c09380450706 0x32c00640818126) (w 0x1ea006c009013a 0x4ac061407b8232 0x27608b8093024e 0x1ee1c1808d00f5)) (q (w 0x1ea046c07d0275 0x19d4061407b81f2 0xd0c10a80da8197 0x24c0228131015a) (w 0x34409e80b2815b 0x199c1f340b38012 0x9f409a81451eba 0x1cd438583971b1a)))) (q (q (q (w 0x3e610083db0c16 0x23aa051c0b30145 0xaec07940b38402 0x182c1008c41110a) (w 0x197463b8d210e6a 0x3ce385868d0e32 0x83c10a80bf00f5 0x2ffc05141058236)) (q (w 0x244d38a588147 0x2d605a80c2820f 0x30e0048543143d 0x1cb457f80890b05) (w 0x28c452b80c314b2 0x42e0048a5b0012 0x41c048c53b0121 0x2452b810b0a46))) (q (q (w 0x42e2b5829c820f 0x1dc02f801d1215 0x287c08a89e30c06 0x1cb407a872914a2) (w 0x294c0618a59004a 0x17e0048a31020e 0x272406180ef14b1 0x14f402fc00900be)) (q (w 0x41c0488a58820f 0x17e0048a5700be 0x160c030810308ed 0x24600484191eea) (w 0x16e303870700b5 0x15e409981038f62 0x400c49b8d2d0992 0x2adc43483e11142))))) (q (q (q (q (w 0x22b44108d4b1146 0x1c9c4528a9f038e 0x17c39a87110e0e 0x16c17b835c820f) (w 0x41c0af838b0666 0x71c43488ad1016 0xf6c39a88a5153e 0x1c9c4518ab71c9a)) (q (w 0x16e388805f0e0e 0x1960328fcf023d 0x45628680cf05f1 0x1c4405180910f91) (w 0x2461ed805f0e0e 0x3f9c15b83690fa1 0x195c21288b7053a 0x202c410818f01ee))) (q (q (w 0x1c9c4518ab7115a 0x1c4402f87070c42 0x22b440583db1d96 0x17c38386210e4e) (w 0x163c495411f8e22 0x28c3e482c50a86 0x67c15f8b5a824f 0x24408f81268263)) (q (w 0x16a4213804a8123 0x304801864d00b6 0x12e05183db0652 0x15ac02589a30715) (w 0x1c1c3888727126e 0x36a025c3db00be 0x6e42b5851b1cc2 0x740348cb3032e)))) (q (q (q (w 0x1cd4025861f0a1a 0x17c1ed80910e9e 0x384491404b8e22 0xdfc2c187c880b7) (w 0x1c9c4568821116e 0x1a602f87110e0e 0x16c03fc37100fd 0x28c03485a90d22)) (q (w 0x843e4405b8096 0x17c051805b0c42 0x143f240218832 0x195c6a781071a5a) (w 0x2adc4568821031e 0x229454f81c71146 0x1cd438887070e4e 0xdc401e400580be))) (q (q (w 0x205400280a305b6 0x2e3a002c0210096 0x12c00286210102 0x16004805f0832) (w 0x862d485430085 0x2c6a01ec0050146 0x1bcc17b822d0206 0x19342bf85790522)) (q (w 0x1094568878b0272 0x22b440583290182 0x1c9c4528a9f10d2 0x1cd4388805f0e0e) (w 0x12c2a180488097 0xf601e80050146 0xe0a021c5a90085 0x91408c80cf00aa)))))))) (q (q (q (q (q (w 0x202c3c581f90482 0x1c441f68cad1196 0x1a2c0218b170c06 0x45c15c80650d12) (w 0x1da41db80ed0222 0x2430183290146 0xf4303861f0c42 0x26f201ec00500be)) (q (w 0x150c02c40438102 0x1601e80050146 0x6cc08781fb04bd 0x113a01ec2b9022e) (w 0x38641834005800a 0x289a024c50d0b1e 0x21a002c0050a86 0x6dc02a809b05a6))) (q (q (w 0x2da405f84b901b6 0x160c7038aff00c2 0x12e0048e0b0a1a 0x12a02ac0e913d9) (w 0x10642d48141029a 0x16a40a080e10146 0x3d4182404b8146 0x140a0804b00aa)) (q (w 0x28ea025c0a30b52 0x12449d40298052 0x504025802880ab 0xa600280a30b52) (w 0x1574334829106e5 0x1c46bb81b90ac6 0xe5c6c9804b9b1a 0x3dc28b801d122a)))) (q (q (q (w 0x1c2c39a893b0142 0xca4060871d00be 0xf6c014800514de 0x29942b183e680b3) (w 0x1246c98d770372 0x7448a8053072e 0x28c2d4805902ba 0x30438e870b0e6a)) (q (w 0x17c0028a6f0652 0x89202cc3db0052 0x49436b87b30d16 0xe40698dcb0726) (w 0x242868e070a36 0x24ec1f680f70e3a 0x15ac55b877680b7 0x1b5c2d987b30d16))) (q (q (w 0x34c6e58393024a 0x1434703851b0072 0x16a032c0090146 0xae408b81291f9a) (w 0x24ec01e8915030a 0x299a02dc0a30222 0x4942d987b30ad6 0x146c70c80d30726)) (q (w 0x28c28680f71c0e 0x28a403b80698012 0x16c05180610306 0xa402c89ed1276) (w 0x1644f68173000a 0x70202cc0050146 0x1d3c23a8cb307b6 0x3b34499405b8e3a))))) (q (q (w 0x16c03b8069124a 0x95c35c86d70556 0x12dc04a87030e9a 0x16c4007851b1c0e) (w 0x18408a856b0b16 0xa43a787690a1a 0xe9c39680f50652 0x946bf80a30c5e)) (w 0x3e004801d00b2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,846774597219229829),(1,703187724087068322017468194836),(2,69827109453910),(3,1148550411231821984),(4,229),(5,17114521721),(6,6936818046011723456553),(7,4888593076454201137922407452303392),(8,42208039716056038271525011511960936496),(9,1148541614736162976),(10,12349374611),(11,1720477),(12,32702359277124525600797663009032324197346728927276),(13,140203840512215),(14,1761437),(15,933471774069962972253716488247),(16,123703380615232),(17,1148541614467727495),(18,2040039),(19,8456708168),(20,1085437337507070038),(21,881448370804924729788666781701),(22,623968931707217757177010118697),(23,12281454625),(24,702630819223224348),(25,103366442500260),(27,864776894657339423),(28,1507461),(29,41210733380679234255953395346223652919),(30,1085491218207711272),(31,17114792057),(32,132506251952287),(33,968379477296332840),(34,101167016222760),(35,103366442500244),(36,127008694263967),(37,52251047544629811141727801679296759585162337818943235187320021021),(38,16711688377),(39,345768926495375619724195680673179284676648),(41,1116978477548445729),(42,9150625515783347699742),(43,140203907621079),(44,74962293115094283225579575),(46,15385147557460805148701),(47,8523743332),(48,132506252402848),(49,12953526455),(50,328067928446570558746409533019332783816712),(51,1117016410968490048),(53,1022574139820154865833218457622),(54,7010591510958326538280),(55,103366039732372),(57,138555177050236),(58,132506251944093),(60,11806488226453558468639),(61,103366442139688),(62,1286293),(63,123709488029726),(64,118210386386984),(65,8458074321168365905515481684746257),(66,9150598488685877854238),(67,72845824204910803681378440),(68,12685090965),(69,1121513960731312182),(70,106115221569693),(71,108313439338637),(73,1499315),(75,7896071240446439505981),(78,118210453495848),(79,16980123837),(81,224),(82,136351656697975),(83,103366442541220),(84,14362312790),(85,1134976383652405334),(86,828762947421126696),(87,136901815623813),(88,711638018477965342),(89,38387453524891682856165417),(90,869295895099064454),(91,9408852905718483189919),(92,1085473625417818272),(93,1117015861346697302),(94,2576168112700127722386565512773654),(96,1491011),(97,991332),(98,9408969986663806894228),(99,86871888109601),(100,9335079445721493717047),(101,8523364139340140044466),(102,1026936176379166877),(103,147),(104,125350835830825),(107,101167016558749),(109,1220742),(110,1080933187922559062),(111,16980517037),(113,2072733),(114,38388006850630159817818143),(115,132506252427473),(117,32038895677780574146494492),(118,139103321989175),(119,2039991),(120,8412584592953274302560),(121,2576175538829649066693216952459292),(122,2040001),(124,11602063187185789510872814093113897586008948736029),(125,1026889992394014806),(127,8456708182),(128,140200686051463),(130,139100503203880),(132,1121520015226945693),(133,14094708710802652061727),(134,16711622839),(135,12953559197),(136,1085491218207727656),(137,14362271799),(138,122060220579998),(139,12953526312),(141,12416639016),(142,11611185192),(144,139100503253032),(145,9298244507666356633640),(149,106115557154856),(150,1818839),(151,1121528813467476127),(152,11806488200064608313361),(155,4868350300277866682775854029987997),(158,2039848),(160,138546787582048),(162,38387453524891682654838822),(163,126451891093568),(164,117655798071382),(171,846764701547470995),(180,16107044951),(184,7047475979810050818182),(188,2576175541247758991868556340953154),(195,140200551833772),(220,314473646569839811512922243104),(221,123709689569425),(226,38388006967746293205286953),(229,16980410556),(246,5152182697260149988047995743748124),(250,1026915284114505769),(251,314473646385435442613838282814),(253,8892199941622528860320),(254,117659959279639),(266,100616522227752),(267,127005875298344),(277,38387896246749454301323311),(287,472950223541218124266982146088),(291,16710942792),(301,38388007003782237519675452),(313,62870525936592130573213838),(314,1121528264047493161),(332,7646782895130054720405976321114141),(336,2576145825548512433942821435940895),(348,132504104607784),(357,2251609938311388875172779078991902),(365,12214804534),(370,1116998273120780329),(373,14161658060),(374,13208364209366676987945),(380,8191322758107861598354),(407,1396149973036613654),(408,1022574140041488761575365337126),(411,17114603735),(414,9408924972110761877544),(435,7932928714643803881604),(440,123709488029855),(449,9798992004),(460,38388006967746293205073982),(467,16712081448),(475,12885737536),(477,267898183950922342276890357488081325596423334580813864),(483,309521584181288422752305537053),(497,144295676237479092629783422816950273032236),(507,8523265057949247488175),(525,108505778346419773397311553),(542,9187559539077065146409),(543,477900471655389188519891886181),(551,1753209),(553,68625756314934713543938613200231874610),(559,13872978430672996466760),(562,125358017388676),(564,108203214796074095909396553),(565,13134644792563942072388),(570,136896714440768),(596,3969690555134157295794631275832246199942234148),(602,1761349),(609,1148546013185368254),(613,38388006967746293205024828),(620,1148550411231813792),(623,1148541610708820031),(640,732904028423698311632208052232),(648,2109625640724032447088760203673608),(651,37783285587324972227100694),(655,2031830),(694,132506251927697),(721,7464808182514804135206361469042733),(804,14093884494345342033979),(807,13134604256868827963460),(810,11806425149670295044137),(811,38387859407305049750503455),(812,14020088509751603486811),(815,279807395833728110513388732462),(826,8523364137141049639047),(834,4686036011203685048382),(846,13503584177088541343790),(989,3514649),(992,3416349),(996,16912449657),(1006,3481897),(1008,14499618272979467206722),(1029,3547447),(1034,7181353014),(1076,3416421),(1079,140202833797270),(1084,3481959),(1090,38388006967746293204910118),(1096,3481969),(1097,16980517083),(1101,299617157098853693286259228704),(1111,11806488226453558583313),(1115,1441221704109490207),(1140,8855477605106101706898),(1160,14093884498193834369118),(1165,13208413752811003355174),(1179,4686036011203080994878),(1187,127008022913159),(1190,108203546837467422882455593),(1202,14020088513049668231213),(1215,1261089811427672072),(1219,136903559659584),(1231,14362001472),(1322,299617157098894247123717963793),(1353,14093884498192558907423),(1357,3383607),(1361,14093884498193834369086),(1367,16980476052),(1371,3383679),(1390,38388006967746293205024816),(1395,2535603293493525574025291447631910),(1406,255046176052570540550318596104),(1407,1761428),(1417,3449209),(1420,125352446664809),(1422,3383655),(1431,126035128867289459990233148),(1452,1139531116677685405),(1453,11806488200064608370720),(1461,12214526006),(1501,846764701413154949),(1505,11437373174605322436639),(1519,137454121574547),(1535,1835095),(1539,3137893),(1544,10920940906132697063462),(1552,1823994134915096582),(1565,9664012297),(1568,314473646385417427662821318697),(1595,7727890247903576009709022910128169),(1598,1085498366040080493),(1599,108203214782563847118823462),(1623,9297978754048064987190),(1625,1134992872836702269),(1626,819741998432395327),(1633,14093884496544566927422),(1638,16643981409),(1648,13208332683068297371689),(1653,1396180759832092691),(1655,1117018059497611305),(1660,886400735277397602011667947561),(1666,2031713),(1685,9150553421901131186296),(1697,107598678076773038438522948),(1717,14020097521898996146268),(1722,74961592138865116760277112),(1723,38387896273750158593155101),(1727,15436906723),(1734,309521886338974364513270726688),(1737,314474553190408538990576066592),(1746,255035295425001063863829135382),(1747,31133566412661804285370376),(1760,421967749342159459622661963987299036446724),(1763,38388006967746293205008432),(1771,1396151622304055327),(1795,1761476),(1804,1720453),(1806,4464643552723396763715),(1836,14899929286),(1841,1441187619047702557),(1844,262463237744553761983627837444),(1854,1693419988264484965),(1877,111225344864161882050388047),(1898,1148522920622260288),(1947,132506252320928),(1949,140202833338525),(1959,9150666049822886010953),(1968,63473212966837899587181743815665393708),(2003,2031703),(2022,136349106503689),(2059,17046683735),(2065,17046683769),(2073,314474553079768622890031177759),(2075,314474553190408538988696821789),(2076,38388006967746293205090369)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2739506 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x3c06380371249 0x3e02c80f5003a 0x3c01bc58f0259 0x3d84532400f8146) (w 0x36c6ba89470ad6 0x2adc286851b1c32 0x158c2ae8669102e 0xe5c81b8d8d0846)) (q (w 0x283c385873507c2 0x33c01c836680b3 0x61402c89ed00c6 0x24ec049801d122a) (w 0xa4002805f13a6 0x15ac08a405b801e 0xf8400e8caf0372 0x272c4de8719031e))) (q (q (w 0x9407a80ef1246 0xa439a874f00b6 0x3e0518037001e 0x12a01bc6231451) (w 0x1cd41cb90370a2e 0xfb407b81850e16 0x6d47e680648097 0x28a430481470246)) (q (w 0x1cd43a782b9022e 0x27b41f680f7030a 0x24ec05289d30096 0x28c5378a0f122a) (w 0xdc04e405b806e 0x61402d805913da 0xb2a02cc9151276 0x35dc0dc85630aba)))) (q (q (q (w 0x14c1cb83db1b26 0x29bc39a80a30b52 0x274c0528915141e 0xde01b811080b7) (w 0xdc4f6837100b5 0x28c00e805902ba 0x17c014870b000a 0x3c3018729001e)) (q (w 0x3c1d38a3a801f 0x15b44704037800a 0x63c01b8da5057e 0x1400781490146) (w 0x3420b403787da 0xf408481fb0172 0x277c02681b3021e 0x1da44e281fd006e))) (q (q (w 0x24b405180051476 0x28ec0778075001e 0x36051800f000a 0xa4496804b130d) (w 0x1c6451a89f700be 0x28ec07789c50292 0x3c0068907000a 0x16a40cb80f8806f)) (q (w 0x4bc4ef403d8146 0x241c01b83a7007a 0x27dc02f8029001a 0x3bc4e28149146a) (w 0x3c05180051476 0x1409e8a7a801b 0x9413a400f801a 0x3c01bc0090053))))) (q (q (q (q (w 0x16006800514f6 0x1c04066400d9f4e 0x1bc13d81f4801f 0x2403e815b0002) (w 0xf61d3800c8003 0x137401a8087036d 0xbac232808f0b26 0x146c29086770d9e)) (q (w 0x2242de85b3155e 0x72c39480df01ce 0x2439680e31126 0x39403a892a806b) (w 0x945108201005a 0x28c20c803500e6 0x145b5853b07b6 0x11d2016c03d001a))) (q (q (w 0xb400680050a76 0x232006c00d01de 0x3e004810f001e 0x16002800d02d1) (w 0x2ca006c07d008d 0x322016c0050d1a 0x7c510403d8012 0x24aa00fc0050a86)) (q (w 0x1242a181150216 0x22b4405801f0146 0x186473e88a3156e 0xb6c00280a50186) (w 0x7d404c8272803f 0x2d6409b83830376 0x72a023c1571776 0x22dc02cc37f0012)))) (q (q (q (w 0x17e05185a90282 0x13c48a80591cc5 0x22bc477805f1276 0x50420c86bb0ed2) (w 0x141ed80a30b52 0xac6e0404f93a6 0x1cec2d184a90cbe 0x330c32486ef0dbe)) (q (w 0x21a44488ceb08d2 0x207454d8b1d156e 0x81402788171032 0x1434685c1028a) (w 0x29bc52c80a50182 0x2451489d307b6 0x28c02f80548057 0x13e00f802b14ca))) (q (q (w 0x12408a810b1275 0x2a6c55b89d30146 0x29940278055902e 0x28a2015c01f0056) (w 0x2964002802b0c36 0x11a015c009003e 0xdfc0c180530b1e 0x19545ad893b11de)) (q (w 0x1aec05180790262 0xb453282c107b6 0x154004800519de 0x33bc172802d14ca) (w 0x7c4e981410056 0x1420c80a30b52 0x12c02d402b8012 0x29bc05280c1122a)))))) (q (q (q (q (q (w 0x2452c870b13a6 0x7e015801f003a 0x1fa015c4190101 0x14051802b00f2) (w 0x2c6422f402d803e 0xb440d8b130a86 0xb600480050e22 0x1aec28680cf11d1)) (q (w 0x212023ca65000a 0xac67780470542 0x28c0168a59141e 0x7e004801f000a) (w 0x1435d82750279 0xb6004802b804a 0x7a023cc0708d5 0xf451e401f805a))) (q (q (w 0x16da016c01f0146 0x15ac47080970362 0x186449b8a5504b6 0x1c7420c80a31476) (w 0xb432e870b07b6 0x2400f8a31000a 0x6423e846a807b 0x23141c284bf10d2)) (q (w 0x2a8c26581f7057a 0x170481c841b15ba 0x94519868d0c0a 0xb439a865d007a) (w 0x7c51a8a31000a 0x7c4e2800907b6 0xb600f80a88033 0x96c1bf800d012d)))) (q (q (q (w 0x46c04984190c32 0xb432e870b0032 0x2400f8a31000a 0xe141ca83ba801b) (w 0xcfc1e78d8d15ba 0x170420d8c7f03f2 0x52438c868d0c0a 0x1cd4385865d001a)) (q (w 0x28c4002811b005a 0x24c194801f146a 0x360048019005e 0xdfc04b81a70001) (w 0x1c4432b889b125a 0x187404984190146 0x28c43858019005e 0x1400682c1003e))) (q (q (w 0x2ba017c009005a 0x5240088dc706fe 0xb04016802f1476 0x7c5188019001a) (w 0x3600480050ed2 0x278c07880ed1391 0x4600485a914b6 0x66051800d0041)) (q (w 0x72a00fc0ed0f91 0x244de89d5013e 0x3400c80668043 0x1a3448d402d8146) (w 0x4f4016402f800a 0x2c744a68020805b 0xb430e87271146 0x443838711000a))))) (q (q (q (q (w 0x341db80a3001a 0x3401080a3003e 0x4401480668023 0x34002802d0d76) (w 0x2d2008c0090146 0x19a00fc3f70cea 0x28c008801901de 0xcac2294011801a)) (q (w 0x17040178179139a 0x228c58e80c30cba 0x1a34342860d0e4e 0x1c4406080050e6a) (w 0x243200cc0110e0a 0x1452f8299003a 0xbe42b581ec8043 0x7428680cf0092))) (q (q (w 0x8405187690532 0x1c1438886190e4e 0x30400c80c3000a 0x12d432740198022) (w 0x1c9c45288690032 0x1c1438880c30c32 0x278a00cc0050022 0xb60048a5901ea)) (q (w 0x15ac22a80471221 0x51c002812d1c0e 0x3401689ed004a 0x115401d8398805f) (w 0xb42f28e070072 0x45c00680050146 0x50c597403b81ea 0x2a4c05e8455118a)))) (q (q (q (w 0xfb407b8e072066 0x245449d856b030a 0x74067804905f2 0x197439a80a30a1a) (w 0x28a47a789d3014a 0x51c00480050d76 0x3d44e9803b007b 0x3400c802d005e)) (q (w 0x3aac1f1402f8022 0x3ac01dc88b0ac6 0x196458e8d6b12ca 0x31dc1f28ae7110a) (w 0x8040e2894d0456 0x1c740a3868d1882 0x279c4f689bd004a 0x1c2c06087350b52))) (q (q (w 0x28c016861d0cba 0x259401d4047800a 0x221432c8b1d1ad6 0x253411580f318ee) (w 0x1a346208201038a 0x1c2c39a80a30b52 0xf4002861d0cba 0x3d40528a6f13a6)) (q (w 0x64016802f008e 0x66008800d0182 0x8200ec01d11fd 0x7403180930196) (w 0x5e434687270532 0xca440a87111c3a 0x186432e825b06fe 0x4438280050186))))))) (q (q (q (q (q (q (w 0x10a00ec00d0032 0x86006809d0652 0x27b4012810d0879 0x84002800d0d76) (w 0xe46ba402f8012 0x840e2856b0a1a 0x18c006802d000a 0x4400c802f01ea)) (q (w 0x7c0a34021803a 0x7401780630042 0x6600680190126 0x3e0d98117001d) (w 0x3c0008701002d 0xdfc14c89070366 0x1c4430c825b0e4e 0x277c51a89f70146))) (q (q (w 0x28c432e870b001a 0x2400880050032 0x7dc1f6808a8003 0x181432e873509de) (w 0x6b449681b511c2 0x145188011087e 0x451d804d0292 0x64051800d13be)) (q (w 0x3e9c00c8a1b0012 0x1ea000c0090056 0x341405d40058256 0x3e00080fe801b) (w 0x21bc08a8e191a55 0x341405d858d0a1a 0x40078a831476 0x3145ef400f9f4e)))) (q (q (q (w 0x61c19f40118706 0x2ac51f8121020a 0x14f4000811b0126 0x5e00784190102) (w 0x46c049840b00d9 0x4606d80108033 0xf1c1e7833f042a 0x2c400c80d70062)) (q (w 0x3ec51f8607015a 0x20438985e51afe 0x24c08d80450832 0x5c29e80090002) (w 0x8fc0534017801e 0xcfc0288187023a 0x35c00882150686 0x6408d8093008a))) (q (q (w 0x3c00b8a830023 0x420c85e51afe 0x4811400f8012 0x2e005844e802f) (w 0xcf40064017802e 0x5c5328a831476 0x2ea006c001001e 0x28ec0068ccd0036)) (q (w 0x3e9c00080171506 0xe0c028823e801b 0x46c04980150066 0x3609e800c801f) (w 0x2a0a00ac0011459 0xfc00bc0012046 0x163405b81148033 0x27b452581170a3e))))) (q (q (q (q (w 0x5c0068d050032 0x3b5408e800e8033 0x3410b833f0686 0x3608d8093008a) (w 0x35fc00881010009 0x5c00c811b001a 0x342002c13d0012 0x240028a1d17fe)) (q (w 0x130c0118170801b 0x1ca4286886f00c2 0xbac009400f819e 0x1c26c8f3701ce) (w 0x1461d8500800f 0x1f8461080028023 0x196c44188871a86 0xaac15686d70d3a))) (q (q (w 0x2414659805d083e 0x1a2c00884ff0362 0x33e41768ce108de 0x21a43ee8879102e) (w 0x200c4038a9b0f82 0x24ac65a818f1786 0x182c4f98a23144e 0x1c2c4e187210402)) (q (w 0x240028001143e 0xcbc14a8e688007 0x36406a846f0662 0x14940418a9b00d6) (w 0x1f643eb85111b4e 0x237c0088905057e 0x60c0d58f3b1876 0x286c07e80070006)))) (q (q (q (w 0x804390870b001e 0x91c03985c10c16 0x10640058a29006a 0x289c4f98a23143e) (w 0x144e1800d002a 0x2c51440038012 0x540018475000f 0xc07780068007)) (q (w 0x14ec4cf4003802a 0x2bfc3dd897e800f 0x24fc6eb80f71012 0x275c0128a690402) (w 0x2e00280010306 0x3964479846715f9 0x184005858f0356 0x945349017147e))) (q (q (w 0x1dc4eb85431506 0x24000800514ba 0x150c0778a828017 0x405180030016) (w 0x350c27f8c7c8017 0xafc23f868b11c2 0x8c467c82ed0556 0x201c43487dd10f2)) (q (w 0x44c03b8dd71006 0x2a438582010c12 0x3600480051462 0x207417684df083d) (w 0x30443eb87dd163a 0x60c0d588e1057e 0x24b479d8041012e 0x2a43048201001a)))))) (q (q (q (w 0x10644e281491462 0x14ec004800500ae 0x28c00580030a86 0x3bc02b851e801b) (w 0x2e00680a30016 0x27c42a180f51505 0x36000800b0006 0xc0068057000d)) (q (w 0x2a0a003c00b0146 0xdc002400b8a86 0x29ec29c80dc801b 0x40018007001a) (w 0x340138a288007 0x1e00080030d76 0x2a006c3371475 0x150c00640018002))) (w 0x14ec05180070002 0x1aec0144001800e 0x40018009000a 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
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
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  intro h12 h28 h44 h64 h76 h100 h106 h110 h122 h123 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2739506 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z945,Z4088,Z945,Z945⟩,Z1589,(R Z2646 u123 123)⟩,⟨⟨Z258,Z3817,Z258,Z258⟩,⟨Z1128,Z4165,Z1128,Z1128⟩,Z1822,Z2798⟩,⟨⟨Z538,Z3947,Z538,Z538⟩,(R u121 Z1271 121),(R Z2058 u100 100),(R u121 Z2944 121)⟩,⟨⟨Z775,Z4018,Z775,Z775⟩,Z1501,Z2404,(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3619,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z982,(R Z4107 u100 100),Z982,Z982⟩,(R (R Z1628 u28 28) u64 64),Z2662⟩,⟨⟨Z335,Z3854,Z335,Z335⟩,(R u85 Z1167 85),(R u37 Z1906 37),Z2837⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z3964,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,(R Z1337 u122 122),(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),(R u57 Z3014 57)⟩,⟨⟨(R u12 Z796 12),Z4035,(R u12 Z796 12),(R u12 Z796 12)⟩,Z1521,Z2427,Z3337⟩⟩,⟨⟨⟨Z88,Z3663,Z88,Z88⟩,⟨Z1037,Z4133,Z1037,Z1037⟩,(R Z1658 u128 128),(R Z2696 u100 100)⟩,⟨⟨(R u65 Z437 65),Z3880,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1200,(R u37 Z1960 37),(R Z2880 u64 64)⟩,⟨⟨Z674,Z3981,Z674,Z674⟩,(R Z1390 u123 123),(R u44 (R u12 Z2242 12) 44),(R u121 Z3132 121)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4052,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1545,(R u57 Z2490 57),Z3452⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3759,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1076,Z4149,Z1076,Z1076⟩,Z1757,Z2766⟩,⟨⟨(R u106 Z492 106),Z3908,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1226,Z2009,(R u57 Z2916 57)⟩,⟨⟨Z735,Z4001,Z735,Z735⟩,(R Z1444 u76 76),Z2345,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z920,Z4070,Z920,Z920⟩,Z1563,(R Z2592 u122 122),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3578,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z957,Z4093,Z957,Z957⟩,Z1596,Z2650⟩,⟨⟨Z287,Z3825,Z287,Z287⟩,(R u21 Z1132 21),Z1841,Z2804⟩,⟨⟨Z555,Z3952,Z555,Z555⟩,Z1288,(R u57 Z2083 57),(R u57 Z2950 57)⟩,⟨⟨Z780,(R Z4022 u100 100),Z780,Z780⟩,Z1507,Z2412,Z3317⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3639,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z989,(R Z4111 u100 100),Z989,Z989⟩,(R (R Z1632 u28 28) u64 64),Z2666⟩,⟨⟨Z369,Z3861,Z369,Z369⟩,(R u85 Z1171 85),(R u37 Z1911 37),Z2841⟩,⟨⟨Z621,Z3968,Z621,Z621⟩,Z1341,Z2196,(R (R (R (R Z3099 u108 108) u122 122) u123 123) u128 128)⟩,⟨⟨Z811,Z4040,Z811,Z811⟩,Z1530,Z2435,Z3390⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3701,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u21 Z1044 21),Z4137,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u37 (R u1 Z1677 1) 37),Z2700⟩,⟨⟨(R u65 Z446 65),Z3884,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1206,(R u37 Z1972 37),(R Z2885 u64 64)⟩,⟨⟨Z697,Z3985,Z697,Z697⟩,Z1421,(R u37 Z2285 37),(R u121 Z3144 121)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4057,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1550,Z2541,Z3465⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3776,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R u21 Z1081 21),Z4153,(R u21 Z1081 21),(R u21 Z1081 21)⟩,Z1771,Z2771⟩,⟨⟨(R u106 Z504 106),Z3912,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1231,Z2025,(R u57 Z2922 57)⟩,⟨⟨Z747,Z4006,Z747,Z747⟩,(R u21 Z1452 21),(R Z2355 u42 42),Z3211⟩,⟨⟨Z925,Z4074,Z925,Z925⟩,Z1570,Z2613,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3598,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z968,Z4098,Z968,Z968⟩,Z1600,Z2654⟩,⟨⟨Z300,Z3829,Z300,Z300⟩,(R u21 Z1142 21),(R u101 Z1891 101),Z2813⟩,⟨⟨(R Z559 u76 76),Z3956,(R Z559 u76 76),(R Z559 u76 76)⟩,(R Z1311 u28 28),(R u121 (R u106 Z2100 106) 121),(R u57 Z3000 57)⟩,⟨⟨Z785,Z4027,Z785,Z785⟩,Z1513,Z2416,Z3322⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3649,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1014 u28 28),Z4125,(R Z1014 u28 28),(R Z1014 u28 28)⟩,Z1638,Z2677⟩,⟨⟨Z401,Z3868,Z401,Z401⟩,Z1189,(R u101 Z1932 101),Z2851⟩,⟨⟨Z647,Z3973,Z647,Z647⟩,(R Z1363 u28 28),(R (R Z2221 u108 108) u123 123),(R (R (R Z3104 u108 108) u122 122) u128 128)⟩,⟨⟨Z818,Z4044,Z818,Z818⟩,Z1537,Z2470,Z3428⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3724,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1062 85),Z4141,(R u85 Z1062 85),(R u85 Z1062 85)⟩,(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z455,Z3899,Z455,Z455⟩,Z1217,(R u101 Z1987 101),Z2904⟩,⟨⟨Z714,Z3991,Z714,Z714⟩,Z1427,(R u101 Z2316 101),Z3178⟩,⟨⟨Z896,Z4061,Z896,Z896⟩,Z1554,Z2565,Z3495⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3783,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1102,Z4157,Z1102,Z1102⟩,Z1787,Z2790⟩,⟨⟨(R u12 Z513 12),Z3916,(R u12 Z513 12),(R u12 Z513 12)⟩,(R u57 Z1239 57),Z2031,(R u57 Z2926 57)⟩,⟨⟨Z756,Z4010,Z756,Z756⟩,(R u85 Z1481 85),Z2390,(R Z3234 u64 64)⟩,⟨⟨Z929,Z4078,Z929,Z929⟩,Z1580,Z2619,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3615,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z972,Z4102,Z972,Z972⟩,Z1606,Z2658⟩,⟨⟨Z331,Z3835,Z331,Z331⟩,(R u85 Z1156 85),(R u101 Z1898 101),Z2824⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z3960,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,Z1325,(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),(R u57 Z3010 57)⟩,⟨⟨(R u12 Z790 12),Z4031,(R u12 Z790 12),(R u12 Z790 12)⟩,Z1517,Z2421,Z3328⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3654,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,Z4129,Z1023,Z1023⟩,(R Z1654 u128 128),Z2684⟩,⟨⟨Z405,Z3876,Z405,Z405⟩,Z1194,(R u101 Z1938 101),Z2858⟩,⟨⟨(R Z668 u69 69),Z3977,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1373,(R u44 Z2231 44),(R u57 Z3112 57)⟩,⟨⟨(R Z826 u76 76),Z4048,(R Z826 u76 76),(R Z826 u76 76)⟩,Z1541,(R (R Z2485 u110 110) u128 128),Z3436⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3747,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1068 85),Z4145,(R u85 Z1068 85),(R u85 Z1068 85)⟩,Z1728,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u12 Z470 12),Z3903,(R u12 Z470 12),(R u12 Z470 12)⟩,Z1222,(R u101 Z1997 101),(R Z2910 u128 128)⟩,⟨⟨(R Z722 u110 110),Z3997,(R Z722 u110 110),(R Z722 u110 110)⟩,Z1435,(R Z2325 u110 110),(R Z3182 u64 64)⟩,⟨⟨Z901,Z4065,Z901,Z901⟩,Z1559,Z2583,Z3509⟩⟩,⟨⟨⟨Z173,Z3789,Z173,Z173⟩,⟨(R u85 Z1107 85),Z4161,(R u85 Z1107 85),(R u85 Z1107 85)⟩,(R Z1813 u100 100),Z2794⟩,⟨⟨(R u12 Z519 12),Z3943,(R u12 Z519 12),(R u12 Z519 12)⟩,(R u57 Z1251 57),Z2051,(R u121 Z2940 121)⟩,⟨⟨Z771,Z4014,Z771,Z771⟩,(R u85 Z1490 85),Z2398,Z3251⟩,⟨⟨Z936,Z4084,Z936,Z936⟩,Z1585,Z2639,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3574,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z946,Z4089,Z946,Z946⟩,Z1591,Z2647⟩,⟨⟨Z261,Z3820,Z261,Z261⟩,⟨Z1129,Z4166,Z1129,Z1129⟩,(R u44 Z1827 44),Z2799⟩,⟨⟨Z550,Z3948,Z550,Z550⟩,(R u121 Z1274 121),(R Z2060 u100 100),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z777,Z4019,Z777,Z777⟩,Z1503,Z2406,(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3620,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z983,(R Z4108 u100 100),Z983,Z983⟩,(R (R Z1629 u28 28) u64 64),Z2663⟩,⟨⟨Z346,Z3858,Z346,Z346⟩,(R u85 Z1168 85),(R u37 Z1907 37),Z2838⟩,⟨⟨(R u44 (R u12 Z583 12) 44),Z3965,(R u44 (R u12 Z583 12) 44),(R u44 (R u12 Z583 12) 44)⟩,(R Z1338 u122 122),Z2170,(R u57 Z3015 57)⟩,⟨⟨Z805,Z4036,Z805,Z805⟩,Z1524,Z2428,Z3339⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3665,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1038,Z4134,Z1038,Z1038⟩,Z1659,(R Z2697 u100 100)⟩,⟨⟨(R u65 Z440 65),Z3881,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1201,(R u37 Z1961 37),(R Z2881 u64 64)⟩,⟨⟨Z681,Z3982,Z681,Z681⟩,(R Z1391 u123 123),(R u44 (R u12 Z2243 12) 44),(R u121 Z3137 121)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4053 u100 100),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1546,Z2511,Z3456⟩⟩,⟨⟨⟨Z141,Z3763,Z141,Z141⟩,⟨(R u21 Z1077 21),Z4150,(R u21 Z1077 21),(R u21 Z1077 21)⟩,(R u106 Z1758 106),Z2767⟩,⟨⟨(R u106 Z495 106),Z3909,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1227,Z2011,(R u57 Z2918 57)⟩,⟨⟨Z736,Z4002,Z736,Z736⟩,(R Z1445 u76 76),Z2349,(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨⟨Z922,Z4071,Z922,Z922⟩,Z1565,(R Z2593 u122 122),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3579,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z959,Z4095,Z959,Z959⟩,Z1597,Z2651⟩,⟨⟨Z288,Z3826,Z288,Z288⟩,(R u21 Z1133 21),(R u37 Z1875 37),Z2806⟩,⟨⟨Z556,Z3953,Z556,Z556⟩,Z1296,(R Z2086 u42 42),(R u57 Z2951 57)⟩,⟨⟨Z781,Z4024,Z781,Z781⟩,Z1510,Z2413,Z3318⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3641,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z990,(R Z4112 u100 100),Z990,Z990⟩,Z1633,Z2667⟩,⟨⟨Z378,Z3862,Z378,Z378⟩,Z1182,(R u37 Z1912 37),Z2842⟩,⟨⟨Z622,(R Z3969 u100 100),Z622,Z622⟩,Z1352,(R (R Z2217 u108 108) u123 123),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨Z812,Z4041,Z812,Z812⟩,Z1532,Z2437,Z3395⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3716,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4138,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u65 Z447 65),Z3886,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1213,(R u37 Z1974 37),Z2886⟩,⟨⟨Z698,Z3986,Z698,Z698⟩,Z1422,(R u37 Z2291 37),(R u121 Z3150 121)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4058,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1551,Z2554,Z3467⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3778,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R u21 Z1083 21),Z4154,(R u21 Z1083 21),(R u21 Z1083 21)⟩,Z1773,Z2776⟩,⟨⟨(R u106 Z505 106),Z3913,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1233,Z2028,(R u57 Z2923 57)⟩,⟨⟨Z749,Z4007,Z749,Z749⟩,(R u21 Z1462 21),Z2382,Z3231⟩,⟨⟨Z926,Z4075,Z926,Z926⟩,Z1571,Z2615,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3602,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z969,Z4099,Z969,Z969⟩,Z1601,Z2655⟩,⟨⟨Z305,Z3830,Z305,Z305⟩,(R u21 Z1143 21),(R u101 Z1892 101),Z2814⟩,⟨⟨(R Z560 u76 76),Z3957,(R Z560 u76 76),(R Z560 u76 76)⟩,(R Z1312 u28 28),(R u121 Z2102 121),(R u57 Z3001 57)⟩,⟨⟨Z787,Z4028,Z787,Z787⟩,Z1514,Z2417,Z3325⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3651,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1015 u28 28),Z4126,(R Z1015 u28 28),(R Z1015 u28 28)⟩,Z1643,Z2678⟩,⟨⟨Z402,Z3873,Z402,Z402⟩,Z1190,(R u101 Z1934 101),Z2852⟩,⟨⟨Z648,Z3974,Z648,Z648⟩,(R Z1364 u28 28),(R Z2222 u123 123),Z3105⟩,⟨⟨Z819,Z4045,Z819,Z819⟩,Z1538,(R (R (R Z2482 u108 108) u110 110) u128 128),Z3432⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3735,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1064 85),Z4142,(R u85 Z1064 85),(R u85 Z1064 85)⟩,(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z459,Z3900,Z459,Z459⟩,Z1218,(R u101 Z1988 101),(R Z2906 u128 128)⟩,⟨⟨Z718,Z3992,Z718,Z718⟩,Z1429,(R u101 Z2317 101),(R Z3179 u64 64)⟩,⟨⟨Z897,Z4062,Z897,Z897⟩,Z1556,Z2567,Z3500⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3784,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u85 Z1103 85),Z4158,(R u85 Z1103 85),(R u85 Z1103 85)⟩,Z1808,Z2791⟩,⟨⟨(R u12 Z515 12),Z3917,(R u12 Z515 12),(R u12 Z515 12)⟩,(R u57 Z1242 57),Z2045,(R u57 Z2927 57)⟩,⟨⟨Z759,Z4011,Z759,Z759⟩,(R u85 Z1482 85),Z2392,(R Z3235 u64 64)⟩,⟨⟨Z930,(R Z4079 u100 100),Z930,Z930⟩,Z1582,Z2621,Z3557⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3616,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z979,(R Z4104 u100 100),Z979,Z979⟩,Z1608,Z2659⟩,⟨⟨Z332,Z3839,Z332,Z332⟩,(R u85 Z1157 85),(R u101 Z1901 101),Z2829⟩,⟨⟨(R u12 Z570 12),Z3961,(R u12 Z570 12),(R u12 Z570 12)⟩,Z1326,(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),(R u57 Z3011 57)⟩,⟨⟨Z791,Z4032,Z791,Z791⟩,Z1518,Z2424,Z3331⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3658,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1029,Z4130,Z1029,Z1029⟩,(R Z1655 u128 128),Z2686⟩,⟨⟨(R u1 Z408 1),Z3877,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1195,(R Z1957 u110 110),Z2859⟩,⟨⟨(R Z669 u69 69),Z3978,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1375,(R u44 (R u12 Z2232 12) 44),(R u57 Z3117 57)⟩,⟨⟨Z830,Z4049,Z830,Z830⟩,Z1542,(R (R Z2486 u108 108) u128 128),Z3437⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3752,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1069 85),Z4146,(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R Z1734 u42 42),Z2753⟩,⟨⟨(R u12 Z471 12),Z3904,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1223,(R u101 Z1998 101),(R Z2911 u128 128)⟩,⟨⟨(R Z723 u110 110),Z3998,(R Z723 u110 110),(R Z723 u110 110)⟩,Z1438,Z2332,Z3183⟩,⟨⟨Z903,Z4066,Z903,Z903⟩,Z1560,(R Z2588 u122 122),Z3510⟩⟩,⟨⟨⟨Z179,Z3792,Z179,Z179⟩,⟨(R u85 Z1108 85),Z4162,(R u85 Z1108 85),(R u85 Z1108 85)⟩,(R Z1814 u100 100),Z2795⟩,⟨⟨(R u12 Z520 12),Z3944,(R u12 Z520 12),(R u12 Z520 12)⟩,Z1256,Z2052,(R u121 Z2941 121)⟩,⟨⟨Z772,Z4015,Z772,Z772⟩,(R u85 Z1493 85),Z2399,Z3252⟩,⟨⟨Z941,Z4085,Z941,Z941⟩,Z1586,(R Z2641 u123 123),Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3575,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z954,Z4090,Z954,Z954⟩,Z1592,Z2648⟩,⟨⟨Z262,Z3823,Z262,Z262⟩,⟨(R u21 Z1130 21),Z4167,(R u21 Z1130 21),(R u21 Z1130 21)⟩,(R u44 Z1833 44),Z2802⟩,⟨⟨Z551,(R Z3949 u100 100),Z551,Z551⟩,(R u121 Z1277 121),Z2064,(R u57 Z2947 57)⟩,⟨⟨(R u12 Z778 12),Z4020,(R u12 Z778 12),(R u12 Z778 12)⟩,Z1504,Z2409,(R (R Z3262 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3632,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z985,(R Z4109 u100 100),Z985,Z985⟩,(R Z1630 u64 64),Z2664⟩,⟨⟨(R Z349 u69 69),Z3859,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1169 85),(R u37 Z1908 37),Z2839⟩,⟨⟨(R (R u12 Z586 12) u28 28),Z3966,(R (R u12 Z586 12) u28 28),(R (R u12 Z586 12) u28 28)⟩,(R Z1339 u122 122),(R u44 Z2172 44),Z3052⟩,⟨⟨Z806,Z4037,Z806,Z806⟩,Z1527,Z2432,Z3341⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3668,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1040,Z4135,Z1040,Z1040⟩,(R u37 (R u1 Z1666 1) 37),(R Z2698 u100 100)⟩,⟨⟨(R u65 Z441 65),Z3882,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1202,(R u37 Z1969 37),(R Z2883 u64 64)⟩,⟨⟨Z692,Z3983,Z692,Z692⟩,(R Z1392 u123 123),Z2276,(R u121 Z3138 121)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4055,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1547,(R u121 Z2516 121),Z3458⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3774,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R u21 Z1078 21),Z4151,(R u21 Z1078 21),(R u21 Z1078 21)⟩,(R Z1761 u100 100),Z2768⟩,⟨⟨Z502,Z3910,Z502,Z502⟩,Z1229,Z2017,(R u57 Z2919 57)⟩,⟨⟨Z737,Z4003,Z737,Z737⟩,(R Z1446 u76 76),(R Z2351 u42 42),(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z923,Z4072,Z923,Z923⟩,Z1566,Z2594,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z962,Z4096,Z962,Z962⟩,Z1598,Z2652⟩,⟨⟨Z293,Z3827,Z293,Z293⟩,(R u21 Z1140 21),(R u37 (R Z1888 u5 5) 37),Z2811⟩,⟨⟨Z557,Z3954,Z557,Z557⟩,(R Z1309 u28 28),(R u121 (R u106 Z2093 106) 121),(R u57 Z2953 57)⟩,⟨⟨(R u12 Z782 12),Z4025,(R u12 Z782 12),(R u12 Z782 12)⟩,Z1511,Z2414,Z3319⟩⟩,⟨⟨⟨Z61,Z3644,Z61,Z61⟩,⟨(R Z1011 u28 28),(R Z4113 u100 100),(R Z1011 u28 28),(R Z1011 u28 28)⟩,Z1635,Z2674⟩,⟨⟨Z395,Z3864,Z395,Z395⟩,Z1187,(R u37 Z1913 37),Z2849⟩,⟨⟨(R Z644 u5 5),Z3971,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1358,(R (R Z2219 u108 108) u123 123),(R (R (R (R Z3101 u108 108) u122 122) u123 123) u128 128)⟩,⟨⟨Z813,Z4042,Z813,Z813⟩,Z1533,(R u44 Z2440 44),Z3399⟩⟩,⟨⟨⟨Z113,Z3719,Z113,Z113⟩,⟨(R u85 Z1060 85),Z4139,(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u65 Z449 65),Z3896,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1215,(R u101 Z1985 101),Z2897⟩,⟨⟨Z708,Z3987,Z708,Z708⟩,Z1424,Z2299,Z3155⟩,⟨⟨Z883,Z4059,Z883,Z883⟩,Z1552,Z2562,Z3488⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3780,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R u21 Z1085 21),Z4155,(R u21 Z1085 21),(R u21 Z1085 21)⟩,Z1775,Z2777⟩,⟨⟨(R Z506 u76 76),Z3914,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1234,Z2029,(R u57 Z2924 57)⟩,⟨⟨Z753,Z4008,Z753,Z753⟩,Z1470,Z2385,(R Z3232 u64 64)⟩,⟨⟨Z927,Z4076,Z927,Z927⟩,Z1572,Z2616,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z970,Z4100,Z970,Z970⟩,Z1603,Z2656⟩,⟨⟨Z308,Z3832,Z308,Z308⟩,(R u21 Z1144 21),(R u101 Z1895 101),Z2815⟩,⟨⟨(R Z562 u76 76),Z3958,(R Z562 u76 76),(R Z562 u76 76)⟩,(R Z1314 u28 28),(R u121 Z2106 121),(R u57 Z3002 57)⟩,⟨⟨(R u12 Z788 12),Z4029,(R u12 Z788 12),(R u12 Z788 12)⟩,Z1515,Z2418,Z3326⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3652,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1020,Z4127,Z1020,Z1020⟩,Z1644,Z2680⟩,⟨⟨Z403,Z3874,Z403,Z403⟩,Z1191,(R u101 Z1935 101),Z2855⟩,⟨⟨(R Z665 u69 69),Z3975,(R Z665 u69 69),(R Z665 u69 69)⟩,(R Z1365 u28 28),(R u44 Z2228 44),(R u57 Z3106 57)⟩,⟨⟨Z823,Z4046,Z823,Z823⟩,Z1539,(R (R Z2483 u108 108) u110 110),Z3433⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3742,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1065 85),Z4143,(R u85 Z1065 85),(R u85 Z1065 85)⟩,Z1712,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u12 Z460 12),Z3901,(R u12 Z460 12),(R u12 Z460 12)⟩,Z1219,(R u101 Z1995 101),(R Z2907 u128 128)⟩,⟨⟨(R Z719 u110 110),(R Z3993 u100 100),(R Z719 u110 110),(R Z719 u110 110)⟩,Z1431,(R u101 Z2320 101),(R Z3180 u64 64)⟩,⟨⟨Z898,Z4063,Z898,Z898⟩,Z1557,Z2579,Z3501⟩⟩,⟨⟨⟨Z160,Z3786,Z160,Z160⟩,⟨(R u85 Z1104 85),Z4159,(R u85 Z1104 85),(R u85 Z1104 85)⟩,Z1810,Z2792⟩,⟨⟨(R u12 Z517 12),Z3940,(R u12 Z517 12),(R u12 Z517 12)⟩,(R u57 Z1245 57),Z2046,(R u57 Z2929 57)⟩,⟨⟨Z763,Z4012,Z763,Z763⟩,(R u85 Z1487 85),Z2394,(R Z3236 u64 64)⟩,⟨⟨Z932,(R Z4080 u100 100),Z932,Z932⟩,Z1583,Z2626,Z3563⟩⟩⟩,⟨⟨⟨⟨Z35,Z3617,Z35,Z35⟩,⟨Z980,(R Z4105 u100 100),Z980,Z980⟩,Z1609,Z2660⟩,⟨⟨Z333,Z3840,Z333,Z333⟩,(R u85 Z1159 85),(R u101 (R Z1904 u69 69) 101),Z2830⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z3962,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,Z1328,(R (R (R u106 Z2167 106) u108 108) u122 122),(R u57 Z3012 57)⟩,⟨⟨Z793,Z4033,Z793,Z793⟩,Z1519,Z2425,Z3333⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3660,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1033,Z4131,Z1033,Z1033⟩,(R Z1656 u128 128),Z2688⟩,⟨⟨Z429,Z3878,Z429,Z429⟩,Z1197,Z1958,Z2860⟩,⟨⟨(R Z670 u69 69),Z3979,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1384,(R u44 (R u12 Z2233 12) 44),(R u57 Z3118 57)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4050,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1543,(R (R (R Z2487 u108 108) u110 110) u128 128),Z3439⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3753,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u85 Z1073 85),Z4147,(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R u106 Z1755 106),Z2764⟩,⟨⟨(R u12 Z473 12),Z3905,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1224,(R u101 Z1999 101),(R u57 Z2914 57)⟩,⟨⟨Z724,Z3999,Z724,Z724⟩,(R Z1441 u76 76),Z2339,(R Z3184 u64 64)⟩,⟨⟨Z906,(R Z4067 u100 100),Z906,Z906⟩,Z1561,(R Z2589 u122 122),Z3512⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3810,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u85 Z1109 85),Z4163,(R u85 Z1109 85),(R u85 Z1109 85)⟩,Z1819,Z2796⟩,⟨⟨(R u12 Z522 12),Z3945,(R u12 Z522 12),(R u12 Z522 12)⟩,(R u121 Z1265 121),Z2053,(R u121 Z2942 121)⟩,⟨⟨Z773,Z4016,Z773,Z773⟩,Z1496,Z2401,Z3253⟩,⟨⟨Z943,Z4086,Z943,Z943⟩,Z1587,(R Z2642 u123 123),Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3577,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z956,Z4092,Z956,Z956⟩,Z1595,Z2649⟩,⟨⟨Z284,Z3824,Z284,Z284⟩,(R u21 Z1131 21),(R u44 Z1836 44),Z2803⟩,⟨⟨Z554,Z3951,Z554,Z554⟩,Z1282,(R u57 Z2076 57),(R u57 Z2948 57)⟩,⟨⟨Z779,Z4021,Z779,Z779⟩,Z1506,Z2411,(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3635,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z988,(R Z4110 u100 100),Z988,Z988⟩,(R (R Z1631 u28 28) u64 64),Z2665⟩,⟨⟨(R Z352 u69 69),Z3860,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1170 85),(R u37 Z1910 37),Z2840⟩,⟨⟨Z619,Z3967,Z619,Z619⟩,(R Z1340 u122 122),(R u44 Z2175 44),(R (R Z3074 u28 28) u64 64)⟩,⟨⟨Z807,(R Z4038 u100 100),Z807,Z807⟩,Z1529,Z2434,Z3347⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3670,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1041,Z4136,Z1041,Z1041⟩,(R u37 (R u1 Z1672 1) 37),(R Z2699 u100 100)⟩,⟨⟨(R u65 Z443 65),Z3883,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1205,(R u37 Z1970 37),(R Z2884 u64 64)⟩,⟨⟨Z694,Z3984,Z694,Z694⟩,(R Z1393 u123 123),(R u37 Z2278 37),(R u121 Z3143 121)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4056,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1549,Z2537,Z3460⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3775,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R u21 Z1080 21),Z4152,(R u21 Z1080 21),(R u21 Z1080 21)⟩,Z1765,Z2770⟩,⟨⟨(R u106 Z503 106),Z3911,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1230,Z2019,(R u57 Z2921 57)⟩,⟨⟨Z740,Z4004,Z740,Z740⟩,(R u21 Z1449 21),(R Z2352 u42 42),(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨⟨Z924,Z4073,Z924,Z924⟩,Z1569,Z2601,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z967,Z4097,Z967,Z967⟩,Z1599,Z2653⟩,⟨⟨(R Z298 u69 69),Z3828,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1141 21),(R u101 Z1889 101),Z2812⟩,⟨⟨Z558,Z3955,Z558,Z558⟩,(R Z1310 u28 28),(R u121 (R u106 Z2096 106) 121),(R u57 Z2955 57)⟩,⟨⟨(R u12 Z783 12),Z4026,(R u12 Z783 12),(R u12 Z783 12)⟩,Z1512,Z2415,Z3321⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3645,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1013 u28 28),Z4124,(R Z1013 u28 28),(R Z1013 u28 28)⟩,Z1637,Z2675⟩,⟨⟨Z400,Z3866,Z400,Z400⟩,Z1188,(R u37 Z1915 37),Z2850⟩,⟨⟨Z645,Z3972,Z645,Z645⟩,(R Z1362 u28 28),(R (R Z2220 u108 108) u123 123),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z817,Z4043,Z817,Z817⟩,Z1536,(R Z2459 u64 64),Z3403⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3722,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1061 85),Z4140,(R u85 Z1061 85),(R u85 Z1061 85)⟩,(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u65 Z450 65),Z3897,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1216,(R u101 Z1986 101),Z2898⟩,⟨⟨Z709,Z3988,Z709,Z709⟩,Z1425,(R u101 Z2313 101),Z3158⟩,⟨⟨Z894,Z4060,Z894,Z894⟩,Z1553,Z2563,Z3491⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3782,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u21 Z1086 21),Z4156,(R u21 Z1086 21),(R u21 Z1086 21)⟩,Z1785,Z2778⟩,⟨⟨Z512,Z3915,Z512,Z512⟩,Z1235,Z2030,(R u57 Z2925 57)⟩,⟨⟨Z754,Z4009,Z754,Z754⟩,(R u85 Z1475 85),Z2388,(R Z3233 u64 64)⟩,⟨⟨Z928,Z4077,Z928,Z928⟩,Z1573,Z2618,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3614,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z971,Z4101,Z971,Z971⟩,Z1605,Z2657⟩,⟨⟨(R Z323 u5 5),Z3833,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1154,(R u101 Z1896 101),Z2823⟩,⟨⟨(R u12 Z566 12),Z3959,(R u12 Z566 12),(R u12 Z566 12)⟩,Z1317,(R u106 Z2152 106),(R u57 Z3003 57)⟩,⟨⟨(R u12 Z789 12),Z4030,(R u12 Z789 12),(R u12 Z789 12)⟩,Z1516,Z2420,Z3327⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3653,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1021,Z4128,Z1021,Z1021⟩,Z1646,Z2682⟩,⟨⟨Z404,Z3875,Z404,Z404⟩,Z1193,(R u101 Z1937 101),Z2856⟩,⟨⟨(R Z666 u69 69),Z3976,(R Z666 u69 69),(R Z666 u69 69)⟩,(R Z1366 u28 28),(R u44 (R u12 Z2230 12) 44),(R u57 Z3111 57)⟩,⟨⟨(R Z824 u76 76),Z4047,(R Z824 u76 76),(R Z824 u76 76)⟩,Z1540,(R (R (R Z2484 u108 108) u110 110) u128 128),Z3434⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3746,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1066 85),Z4144,(R u85 Z1066 85),(R u85 Z1066 85)⟩,Z1724,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u12 Z462 12),Z3902,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1221,(R u101 Z1996 101),(R Z2909 u128 128)⟩,⟨⟨(R Z720 u110 110),(R Z3994 u100 100),(R Z720 u110 110),(R Z720 u110 110)⟩,Z1433,(R u101 Z2322 101),(R Z3181 u64 64)⟩,⟨⟨Z899,Z4064,Z899,Z899⟩,Z1558,Z2580,Z3508⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3787,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u85 Z1106 85),Z4160,(R u85 Z1106 85),(R u85 Z1106 85)⟩,Z1811,Z2793⟩,⟨⟨(R u12 Z518 12),Z3942,(R u12 Z518 12),(R u12 Z518 12)⟩,(R u57 Z1248 57),Z2047,(R u121 Z2939 121)⟩,⟨⟨Z767,Z4013,Z767,Z767⟩,(R u85 Z1488 85),Z2395,Z3237⟩,⟨⟨Z934,Z4083,Z934,Z934⟩,Z1584,Z2630,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3618,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z981,(R Z4106 u100 100),Z981,Z981⟩,(R Z1627 u28 28),Z2661⟩,⟨⟨Z334,Z3841,Z334,Z334⟩,(R u85 Z1166 85),Z1905,Z2832⟩,⟨⟨(R u44 (R u12 Z578 12) 44),Z3963,(R u44 (R u12 Z578 12) 44),(R u44 (R u12 Z578 12) 44)⟩,(R Z1336 u122 122),(R (R (R u106 Z2168 106) u110 110) u122 122),(R u57 Z3013 57)⟩,⟨⟨(R u12 Z794 12),Z4034,(R u12 Z794 12),(R u12 Z794 12)⟩,Z1520,Z2426,Z3334⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3661,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1036,Z4132,Z1036,Z1036⟩,(R Z1657 u128 128),Z2691⟩,⟨⟨(R u65 Z434 65),Z3879,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1199,(R u37 Z1959 37),Z2863⟩,⟨⟨Z671,Z3980,Z671,Z671⟩,(R Z1389 u123 123),(R u44 (R u12 Z2241 12) 44),(R u57 Z3124 57)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4051,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1544,Z2488,Z3449⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3756,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z4148,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,(R u106 Z1756 106),Z2765⟩,⟨⟨Z491,(R Z3906 u100 100),Z491,Z491⟩,Z1225,(R u101 Z2000 101),(R u57 Z2915 57)⟩,⟨⟨Z731,Z4000,Z731,Z731⟩,(R Z1443 u76 76),Z2343,(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨⟨Z908,Z4069,Z908,Z908⟩,Z1562,(R Z2591 u122 122),Z3515⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3816,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u85 Z1111 85),Z4164,(R u85 Z1111 85),(R u85 Z1111 85)⟩,(R u44 Z1820 44),Z2797⟩,⟨⟨Z531,Z3946,Z531,Z531⟩,(R u121 Z1268 121),Z2057,(R u121 Z2943 121)⟩,⟨⟨Z774,Z4017,Z774,Z774⟩,Z1500,Z2402,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z944,Z4087,Z944,Z944⟩,Z1588,(R Z2644 u123 123),Z3570⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
