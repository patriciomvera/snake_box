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
private def s2742611 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 138548935098396) (lf 155653) (lf 155653)) (lf 1417379) (lf 1925325) (lf 132507057856689)) (node (node (lf 1171471) (lf 136350717116456) (lf 1171471) (lf 1171471)) (lf 132504104607913) (lf 103367511432038389123694614) (lf 1711436585663037500)) (node (node (lf 10404369013426366930962) (lf 17047249022) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 16845873339) (lf 140202699579551) (lf 3391797)) (node (lf 1368227) (lf 140200551768223) (lf 136904835915945) (lf 3457393))) (node (node (node (lf 2483200005) (lf 15771877406) (lf 2483200005) (lf 2483200005)) (lf 7315234829) (lf 1679557) (lf 2056403)) (node (node (lf 1543675923) (lf 138550545711156) (lf 1543675923) (lf 1543675923)) (lf 29140480991253) (lf 1827035) (lf 3162371)) (node (node (lf 10537312397) (lf 131955757547606) (lf 10537312397) (lf 10537312397)) (lf 68723839311901) (lf 107598678076773038304280612) (lf 3473729)) (node (lf 99517145063557) (lf 106115557105825) (lf 1925347) (lf 3375485))) (node (node (node (lf 4765048839) (lf 1335368) (lf 4765048839) (lf 4765048839)) (lf 7449600047) (lf 14966972615) (lf 8523800663)) (node (node (lf 12147925139) (lf 12885450816) (lf 12147925139) (lf 12147925139)) (lf 11437512784544503578646) (lf 2072781) (lf 3375385)) (node (node (lf 2214846493) (lf 136354743648356) (lf 2214846493) (lf 2214846493)) (lf 9298023808194401632412) (lf 128108608413863) (lf 3244363)) (node (lf 56628540137479) (lf 55530505183301) (lf 9298240007368015970476) (lf 98965710602256))) (node (node (node (lf 4899086345) (lf 16912449571) (lf 4899086345) (lf 4899086345)) (lf 35737416605737) (lf 132505178579089) (lf 8523833435)) (node (node (lf 118208171532435) (lf 14362894422) (lf 118208171532435) (lf 118208171532435)) (lf 136901614297257) (lf 69825364353055) (lf 3211559)) (node (node (lf 106113677910173) (lf 17047576702) (lf 106113677910173) (lf 106113677910173)) (lf 69823216607263) (lf 57731273269289) (lf 3457381)) (node (lf 26940786663461) (lf 127007486173319) (lf 140203907735759) (lf 10940022812)))) (node (node (node (node (lf 1335429) (lf 92369580261406) (lf 1335429) (lf 1335429)) (lf 1532079) (lf 1794243) (lf 1085498367650955440)) (node (node (lf 87420906365063) (lf 105565196386356) (lf 87420906365063) (lf 87420906365063)) (lf 3691421747) (lf 122060220711062) (lf 14093884496544902529118)) (node (node (lf 120407194837147) (lf 15435874376) (lf 120407194837147) (lf 120407194837147)) (lf 16845856923) (lf 6510338129) (lf 3522869)) (node (lf 29140078370853) (lf 1581121) (lf 136905372803241) (lf 3391859))) (node (node (node (lf 10000343173) (lf 139648580960286) (lf 10000343173) (lf 10000343173)) (lf 11879686285) (lf 1695823) (lf 137454121795762)) (node (node (lf 10403111059) (lf 13087719478) (lf 10403111059) (lf 10403111059)) (lf 11363716796102272647188) (lf 16846119067) (lf 3293443)) (node (node (lf 52228882915351) (lf 125359358771296) (lf 52228882915351) (lf 52228882915351)) (lf 68723570745373) (lf 1062977070778040516) (lf 3178821)) (node (lf 125906229502117) (lf 869299194036617376) (lf 62129722662957) (lf 3473789))) (node (node (node (lf 13355786375) (lf 15033720928) (lf 13355786375) (lf 13355786375)) (lf 16040468655) (lf 14966972559) (lf 7986667575)) (node (node (lf 12147925125) (lf 123158187999296) (lf 12147925125) (lf 12147925125)) (lf 101717107859607) (lf 1826911) (lf 3490073)) (node (node (lf 4362346527) (lf 15772467302) (lf 4362346527) (lf 4362346527)) (lf 69823350956091) (lf 1044962122311188646) (lf 3473751)) (node (lf 96218610196615) (lf 13758931077) (lf 62129856897103) (lf 13087408144))) (node (node (node (lf 79174032212100) (lf 98967321215016) (lf 79174032212100) (lf 79174032212100)) (lf 62126769446953) (lf 6107619411) (lf 16980599003)) (node (node (lf 118209782210711) (lf 15302418532) (lf 118209782210711) (lf 118209782210711)) (lf 136902151184553) (lf 123710025195679) (lf 3424553)) (node (node (lf 123708011454623) (lf 138555109113976) (lf 123708011454623) (lf 123708011454623)) (lf 106115691372719) (lf 66527500738633) (lf 3424615)) (node (lf 10920940892388331929608) (lf 1035945575395639430) (lf 131407143362735) (lf 105563585773596)))) (node (node (node (node (lf 1597575) (lf 10603749406) (lf 1597575) (lf 1597575)) (lf 1053944579064430754) (lf 5436448837) (lf 958515)) (node (node (lf 113810124955783) (lf 117659824472116) (lf 113810124955783) (lf 113810124955783)) (lf 3691405331) (lf 8120885321) (lf 14093884494345342271550)) (node (node (lf 1286173) (lf 16643981384) (lf 1286173) (lf 1286173)) (lf 35738222026781) (lf 123709957996704) (lf 3473719)) (node (lf 55528088969221) (lf 1441187619047702560) (lf 1117024664621449384) (lf 3375481))) (node (node (node (lf 13221601413) (lf 12080930868) (lf 13221601413) (lf 13221601413)) (lf 15906349229) (lf 6375989319) (lf 8389566565)) (node (node (lf 1946329107) (lf 125356540198966) (lf 1946329107) (lf 1946329107)) (lf 846777897163571364) (lf 2072795) (lf 3514795)) (node (node (lf 105014166282391) (lf 131956428636256) (lf 105014166282391) (lf 105014166282391)) (lf 139100906021045) (lf 1062977070777794724) (lf 3211591)) (node (lf 8412490009117514285188) (lf 581699) (lf 68726792429613) (lf 3383707))) (node (node (node (lf 13355901063) (lf 15436374118) (lf 13355901063) (lf 13355901063)) (lf 12819226767) (lf 62128917192781) (lf 16712007864)) (node (node (lf 3691175955) (lf 15772155968) (lf 3691175955) (lf 3691175955)) (lf 828762948696850582) (lf 69825498701903) (lf 3391773)) (node (node (lf 2214830097) (lf 139653412798566) (lf 2214830097) (lf 2214830097)) (lf 35738356146207) (lf 66527500755045) (lf 3318163)) (node (lf 127005875364007) (lf 1630279) (lf 69826438291535) (lf 125353990062096))) (node (node (node (lf 42333143965709) (lf 13087604776) (lf 42333143965709) (lf 42333143965709)) (lf 132503030849705) (lf 1794259) (lf 16846119099)) (node (node (lf 2214780949) (lf 1597547) (lf 2214780949) (lf 2214780949)) (lf 4228358203) (lf 140202833862863) (lf 3195179)) (node (lf 864779649745649808) (lf 140200686117039) (lf 66528037642281) (lf 3309933)) (node (lf 128105521225897) (lf 4899528713) (lf 1974385) (lf 117658213859356)))) (node (node (node (node (lf 1089541) (lf 123155906297886) (lf 1089541) (lf 1089541)) (lf 7315267629) (lf 7315496973) (lf 1007667)) (node (node (lf 7674566190327676371080) (lf 12080472116) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12550856883) (lf 991329) (lf 140204511707326)) (node (node (lf 12684861595) (lf 125358687682646) (lf 12684861595) (lf 12684861595)) (lf 35738221977645) (lf 15504023779) (lf 3350935)) (node (lf 88255274378863047984037892) (lf 106115691389089) (lf 876643) (lf 3473785))) (node (node (node (lf 2617319431) (lf 12886237248) (lf 2617319431) (lf 2617319431)) (lf 7449485359) (lf 14027448519) (lf 8121147495)) (node (node (lf 3557007381) (lf 131953610063926) (lf 3557007381) (lf 3557007381)) (lf 846777897163456660) (lf 1843357) (lf 3293453)) (node (node (lf 8191210140627843104918) (lf 126459138850916) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139101174472861) (lf 108203214755541699262988326) (lf 3375433)) (node (lf 30239321546759) (lf 1630403) (lf 132507057627309) (lf 3539327))) (node (node (node (lf 4899020807) (lf 16107044899) (lf 4899020807) (lf 4899020807)) (lf 35737416622121) (lf 123709085573265) (lf 2056315)) (node (node (lf 3691175943) (lf 139650862661696) (lf 3691175943) (lf 3691175943)) (lf 101717107974313) (lf 52232909938719) (lf 3490079)) (node (node (lf 4362346513) (lf 16644923512) (lf 4362346513) (lf 4362346513)) (lf 69823216705567) (lf 62129454243913) (lf 3342691)) (node (lf 8486285992611741450374) (lf 56630687883271) (lf 110621361574202983892762670) (lf 138548129792016))) (node (node (node (lf 95118293082253) (lf 125355600674856) (lf 95118293082253) (lf 95118293082253)) (lf 132503030833321) (lf 14161584277) (lf 14020088513050675347516)) (node (node (lf 1261025489326342152) (lf 16644595832) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 8254873627) (lf 122610245099679) (lf 3326251)) (node (lf 319523) (lf 140200551866527) (lf 136904835916005) (lf 3342703)) (node (lf 8560118009301034123400) (lf 12175328519692063703106) (lf 13577312605488510992432) (lf 10469859356))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139648446742556) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1532077) (lf 1695939) (lf 1085498367919587536)) (node (node (lf 17043571204103) (lf 138549740404776) (lf 17043571204103) (lf 17043571204103)) (lf 8855301943827497320616) (lf 122060220809414) (lf 16980599021)) (node (node (lf 10404369013426501148690) (lf 14362001480) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12819325083) (lf 140202699514015) (lf 3424565)) (node (lf 1466531) (lf 7084410014100092207262) (lf 136905372803301) (lf 3482023))) (node (node (node (lf 4630683653) (lf 131951999451166) (lf 4630683653) (lf 4630683653)) (lf 90673421238059478307602444) (lf 15906480325) (lf 2056371)) (node (node (lf 10134659219) (lf 139650057355316) (lf 10134659219) (lf 10134659219)) (lf 11363464594523139899412) (lf 2056411) (lf 3187075)) (node (node (lf 6936696433977169445004) (lf 136353804124246) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 33538661785629) (lf 107598678058756990325784612) (lf 3506497)) (node (lf 125906229469349) (lf 869299194305118384) (lf 2056427) (lf 3391869))) (node (node (node (lf 79187223900077411688054791) (lf 14362001443) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 7449468943) (lf 16040714439) (lf 8523800631)) (node (node (lf 99516339626117) (lf 13087801408) (lf 99516339626117) (lf 99516339626117)) (lf 11437512780695877238806) (lf 1679517) (lf 3408153)) (node (node (lf 18144022470673) (lf 138553766936676) (lf 18144022470673) (lf 18144022470673)) (lf 1564735) (lf 131407143297191) (lf 3293515)) (node (lf 88858040197222780681601030) (lf 55530236715013) (lf 9298226494919463764140) (lf 100065222246416))) (node (node (node (lf 40134926016521) (lf 16912769148) (lf 40134926016521) (lf 40134926016521)) (lf 26941055115281) (lf 132506252353681) (lf 8523833403)) (node (node (lf 118209782145171) (lf 15033172035) (lf 118209782145171) (lf 118209782145171)) (lf 106115288703145) (lf 105784551419033653416149022) (lf 3227943)) (node (node (lf 123705863954589) (lf 136355548954736) (lf 123705863954589) (lf 123705863954589)) (lf 106115691405495) (lf 66528037642341) (lf 3539301)) (node (lf 22542605918217) (lf 127008023044231) (lf 140203907735727) (lf 92369446043676)))) (node (node (node (node (lf 1597573) (lf 98966650126366) (lf 1597573) (lf 1597573)) (lf 1925295) (lf 1925339) (lf 1085497268139327664)) (node (node (lf 113809185431687) (lf 12080144436) (lf 113809185431687) (lf 113809185431687)) (lf 3959857203) (lf 999917328870719638) (lf 14093884496544902529086)) (node (node (lf 981886983952629915) (lf 876616) (lf 981886983952629915) (lf 981886983952629915)) (lf 9224227824150620029082) (lf 1585320401457250336) (lf 3359031)) (node (lf 55528357437477) (lf 35738356260913) (lf 1080992019110461608) (lf 3473779))) (node (node (node (lf 11074084997) (lf 11274616867) (lf 11074084997) (lf 11074084997)) (lf 15906250925) (lf 5436465223) (lf 8389599349)) (node (node (lf 12013723795) (lf 12214403126) (lf 12013723795) (lf 12013723795)) (lf 11363716799950764670996) (lf 1843419) (lf 3326211)) (node (node (lf 52231030431771) (lf 126458870415456) (lf 52231030431771) (lf 52231030431771)) (lf 106115557187765) (lf 1062977070778040484) (lf 3227973)) (node (lf 125905692565637) (lf 869298094524989600) (lf 68727060930637) (lf 3506557))) (node (node (node (lf 11208351879) (lf 15301640227) (lf 11208351879) (lf 11208351879)) (lf 12819226791) (lf 8781650092566125265038) (lf 2039929)) (node (node (lf 810733704834072708) (lf 125357211287616) (lf 810733704834072708) (lf 810733704834072708)) (lf 105015642742935) (lf 69825498701915) (lf 3522841)) (node (node (lf 6509830175) (lf 131956831289446) (lf 6509830175) (lf 6509830175)) (lf 35738356211759) (lf 1071983720075411622) (lf 3539287)) (node (lf 127005338443943) (lf 125907840311429) (lf 62129856897071) (lf 9664266256))) (node (node (node (lf 92368171745412) (lf 100066832859176) (lf 92368171745412) (lf 92368171745412)) (lf 62125695639569) (lf 6107586579) (lf 16980598971)) (node (node (lf 118209782145159) (lf 15435874371) (lf 118209782145159) (lf 118209782145159)) (lf 864792845495992488) (lf 123710025162959) (lf 3457321)) (node (node (lf 123705863938193) (lf 139654620758136) (lf 123705863938193) (lf 123705863938193)) (lf 106115691372703) (lf 66527500738601) (lf 3457383)) (node (lf 10920940892388331913224) (lf 44535120453701) (lf 140203773255855) (lf 10469531676)))) (node (node (node (node (lf 1335443) (lf 13087522846) (lf 1335443) (lf 1335443)) (lf 1417261) (lf 7315529805) (lf 1007735)) (node (node (lf 44533509398541) (lf 123157382692916) (lf 44533509398541) (lf 44533509398541)) (lf 12282405043) (lf 712777) (lf 140204578824415)) (node (node (lf 33537051025429) (lf 16912449608) (lf 33537051025429) (lf 33537051025429)) (lf 68723839311931) (lf 1859683) (lf 3506487)) (node (lf 55528894341157) (lf 1441187619047604256) (lf 1925227) (lf 3408249))) (node (node (node (lf 11074183301) (lf 12214255651) (lf 11074183301) (lf 11074183301)) (lf 3288719399) (lf 7449731143) (lf 8389566517)) (node (node (lf 3556941843) (lf 126456051843126) (lf 3556941843) (lf 3556941843)) (lf 846777897163571348) (lf 1794205) (lf 3547567)) (node (node (lf 105014032031895) (lf 136354475212896) (lf 105014032031895) (lf 105014032031895)) (lf 106115557138605) (lf 1892455) (lf 3227975)) (node (lf 1368103) (lf 680003) (lf 110016382146554406048989228) (lf 3408255))) (node (node (node (lf 13356032135) (lf 1925155) (lf 13356032135) (lf 13356032135)) (lf 16040583343) (lf 62127843385361) (lf 2039992)) (node (node (lf 2080563207) (lf 131954281152576) (lf 2080563207) (lf 2080563207)) (lf 855785096552431766) (lf 53332689936415) (lf 3490077)) (node (node (lf 4362346525) (lf 16107044971) (lf 4362346525) (lf 4362346525)) (lf 69823350956079) (lf 57731273498697) (lf 3408225)) (node (lf 127005338427527) (lf 56630151028807) (lf 69826438291503) (lf 15771762704))) (node (node (node (lf 9887797121270329483268) (lf 11274879016) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 132504104607919) (lf 1728659) (lf 9372081034554964132026)) (node (node (lf 188437) (lf 16107044931) (lf 188437) (lf 188437)) (lf 4094124083) (lf 123710025097375) (lf 3244331)) (node (lf 1008911880453079196) (lf 140200686117023) (lf 62129453998121) (lf 3211631)) (node (lf 128105521160329) (lf 4899512329) (lf 62129856946281) (lf 123155772080156)))) (node (node (node (node (lf 1409359877) (lf 125354929586206) (lf 1409359877) (lf 1409359877)) (lf 4094009381) (lf 14027432133) (lf 811059)) (node (node (lf 7674638247921714299016) (lf 15772057652) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12282388627) (lf 991305) (lf 140204511576254)) (node (node (lf 10805813389) (lf 126458199326806) (lf 10805813389) (lf 10805813389)) (lf 35738221977629) (lf 8634112179769926238370) (lf 3375425)) (node (lf 88255274414894044026257412) (lf 106115691323553) (lf 1007723) (lf 3539321))) (node (node (node (lf 4764803079) (lf 1335363) (lf 4764803079) (lf 4764803079)) (lf 4228243495) (lf 14966989007) (lf 8121147479)) (node (node (lf 3556941829) (lf 136351656640566) (lf 3556941829) (lf 3556941829)) (lf 1499191) (lf 16980385997) (lf 3326223)) (node (node (lf 8191210140627843104910) (lf 15301697636) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 103915996946589) (lf 108203214782563847118569510) (lf 3408201)) (node (lf 56628540153895) (lf 1728707) (lf 139104127590605) (lf 85771570872336))) (node (node (node (lf 2751537157) (lf 16107462768) (lf 2751537157) (lf 2751537157)) (lf 26941189333009) (lf 132505178595473) (lf 8523849851)) (node (node (lf 5838921751) (lf 589891) (lf 5838921751) (lf 5838921751)) (lf 136901614297269) (lf 69825364451359) (lf 3178789)) (node (node (lf 6509830161) (lf 16912449643) (lf 6509830161) (lf 6509830161)) (lf 34638307647519) (lf 62129454243881) (lf 3375461)) (node (lf 8486322021408760414342) (lf 98530627489893313900199942) (lf 140203907735783) (lf 139647641436176))) (node (node (node (lf 112710479126669) (lf 126455112319016) (lf 112710479126669) (lf 112710479126669)) (lf 132504104607917) (lf 14094467220) (lf 1711436586065756220)) (node (node (lf 17044376608787) (lf 16912449603) (lf 17044376608787) (lf 17044376608787)) (lf 94905178124558541550665754) (lf 140202699612319) (lf 3391789)) (node (lf 417827) (lf 105015642808479) (lf 128108608659625) (lf 3375473)) (node (lf 8560118009301034107016) (lf 1695949) (lf 13577312605488510795824) (lf 15771861020))))) (node (node (node (node (node (lf 1106053) (lf 10603487262) (lf 1106053) (lf 1106053)) (lf 1925293) (lf 1794255) (lf 1085498367919587504)) (node (node (lf 25840603766799) (lf 139649252048936) (lf 25840603766799) (lf 25840603766799)) (lf 8855234388183685070992) (lf 122060220809366) (lf 139105000063164)) (node (node (lf 87421711769747) (lf 15033172040) (lf 87421711769747) (lf 87421711769747)) (lf 16845889723) (lf 9371954918371161129118) (lf 3473717)) (node (lf 1859747) (lf 9371810785588751483038) (lf 132506789388457) (lf 3539313))) (node (node (node (lf 4630814725) (lf 136350046027806) (lf 4630814725) (lf 4630814725)) (lf 11879686309) (lf 1941709) (lf 1859763)) (node (node (lf 12013707411) (lf 105565330604086) (lf 12013707411) (lf 12013707411)) (lf 11363716799950764785700) (lf 1794203) (lf 3227907)) (node (node (lf 17044242358287) (lf 138552827412566) (lf 17044242358287) (lf 17044242358287)) (lf 68723570810925) (lf 107598678076773038304034852) (lf 3522881)) (node (lf 125905424130181) (lf 869299194305118368) (lf 1941613) (lf 3416479))) (node (node (node (lf 10134560903) (lf 14362632278) (lf 10134560903) (lf 10134560903)) (lf 11879702695) (lf 13893165199) (lf 7986798679)) (node (node (lf 10537312389) (lf 12885491776) (lf 10537312389) (lf 10537312389)) (lf 11437512784544503480342) (lf 2072733) (lf 3424537)) (node (node (lf 35736342749213) (lf 139653278580836) (lf 35736342749213) (lf 35736342749213)) (lf 35738356244535) (lf 1071984270166999238) (lf 3342667)) (node (lf 88859811120685952352403462) (lf 11953832472922519257092) (lf 1957999) (lf 105562780467216))) (node (node (node (lf 4899282953) (lf 17046683683) (lf 4899282953) (lf 4899282953)) (lf 62126769446957) (lf 1080987069898670284) (lf 8255135803)) (node (node (lf 100615985488007) (lf 15033983072) (lf 100615985488007) (lf 100615985488007)) (lf 136902151184565) (lf 123710025195735) (lf 3375401)) (node (node (lf 106113677910161) (lf 138554572243056) (lf 106113677910161) (lf 106113677910161)) (lf 106115691405471) (lf 62129454227529) (lf 3359079)) (node (lf 10920940892388331929636) (lf 963883583311200390) (lf 140203773452495) (lf 98966515908636)))) (node (node (node (node (lf 1204359) (lf 100066161770526) (lf 1204359) (lf 1204359)) (lf 1532067) (lf 1053962173398220994) (lf 974965)) (node (node (lf 96217938927759) (lf 13087703092) (lf 96217938927759) (lf 96217938927759)) (lf 3557187603) (lf 6510272585) (lf 14093884496544902398014)) (node (node (lf 981886983818403986) (lf 1925192) (lf 981886983818403986) (lf 981886983818403986)) (lf 1548349) (lf 15101321377) (lf 3408183)) (node (lf 29139809902597) (lf 11806208975238779502624) (lf 1117020816129425576) (lf 3539315))) (node (node (node (lf 13221568645) (lf 11275624488) (lf 13221568645) (lf 13221568645)) (lf 12684992677) (lf 6376005711) (lf 8121131109)) (node (node (lf 7748434236364146507923) (lf 117659958689846) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 101716973740181) (lf 16980386011) (lf 3350935)) (node (node (lf 86441664369572614550798358) (lf 15033262176) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115557187741) (lf 1044961022799544484) (lf 3293509)) (node (lf 125906229436549) (lf 1597507) (lf 68727060930605) (lf 3539325))) (node (node (node (lf 13355835527) (lf 15302156388) (lf 13355835527) (lf 13355835527)) (lf 11745419407) (lf 1712209) (lf 1693419988264583272)) (node (node (lf 1237015) (lf 126456722931776) (lf 1237015) (lf 1237015)) (lf 855785096552530086) (lf 53332690034719) (lf 3277083)) (node (node (lf 53328528793617) (lf 136354877866086) (lf 53328528793617) (lf 53328528793617)) (lf 35738356211743) (lf 1908841) (lf 3391835)) (node (lf 100616656707719) (lf 15369543813) (lf 69826572574799) (lf 117657408552976))) (node (node (node (lf 15944059559941) (lf 105564391079976) (lf 15944059559941) (lf 15944059559941)) (lf 62126769446929) (lf 12470404365078690807826) (lf 17114816731)) (node (node (lf 819742003734659206) (lf 15436636262) (lf 819742003734659206) (lf 819742003734659206)) (lf 1116994424628740264) (lf 140202833862871) (lf 3522857)) (node (node (lf 123708011454621) (lf 139654889193596) (lf 123708011454621) (lf 123708011454621)) (lf 140200686117047) (lf 57731139051561) (lf 3539303)) (node (lf 101716705222823) (lf 4899528773) (lf 8855513644349823500462) (lf 13087506460)))) (node (node (node (node (lf 1597587) (lf 10603790366) (lf 1597587) (lf 1597587)) (lf 3288703013) (lf 7315497029) (lf 974899)) (node (node (lf 82209907429036952849072136) (lf 125356405981236) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12550840499) (lf 991319) (lf 140204578824383)) (node (node (lf 10478020867438799962132) (lf 17046683720) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 68723570860085) (lf 6913040483) (lf 3522871)) (node (lf 55528894275589) (lf 1441187618913386528) (lf 893035) (lf 3424633))) (node (node (node (lf 13221798021) (lf 12215148598) (lf 13221798021) (lf 13221798021)) (lf 4228259887) (lf 7449862223) (lf 7852564533)) (node (node (lf 29139004465171) (lf 12214689846) (lf 29139004465171) (lf 29139004465171)) (lf 828761849185206420) (lf 1843405) (lf 3383707)) (node (node (lf 105014031999119) (lf 138553498501216) (lf 105014031999119) (lf 105014031999119)) (lf 139101174472885) (lf 108203214782563847118798918) (lf 3293511)) (node (lf 30239724216359) (lf 811075) (lf 132507057823949) (lf 3441023))) (node (node (node (lf 1122313) (lf 1335403) (lf 1122313) (lf 1122313)) (lf 8781505959783715618958) (lf 62128917192721) (lf 16712007864)) (node (node (lf 3691241495) (lf 136352327729216) (lf 3691241495) (lf 3691241495)) (lf 855784546461073558) (lf 69825498701855) (lf 3522845)) (node (node (lf 6509830173) (lf 16108052592) (lf 6509830173) (lf 6509830173)) (lf 69823350956063) (lf 57731273498665) (lf 3490145)) (node (lf 127005875298439) (lf 56630687899719) (lf 110620845065368920025317422) (lf 131951059927056))) (node (node (node (lf 86321394720901) (lf 117659019165736) (lf 86321394720901) (lf 86321394720901)) (lf 132503030849681) (lf 14698602707) (lf 2072701)) (node (node (lf 188425) (lf 16107724912) (lf 188425) (lf 188425)) (lf 4228341787) (lf 140202833862815) (lf 3260715)) (node (lf 1335331) (lf 105015911309471) (lf 66527500509225) (lf 3285391)) (node (lf 6789194545579406164104) (lf 5436416009) (lf 62129856946225) (lf 125354795368476)))) (node (node (node (node (lf 4630585349) (lf 126454441230366) (lf 4630585349) (lf 4630585349)) (lf 7315234853) (lf 1712333) (lf 111830139851395718072385586)) (node (node (lf 7674638256168252850316) (lf 131953475846196) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 6863008549520194945170) (lf 8255135771) (lf 140203706269886)) (node (node (lf 12684894365) (lf 14362173526) (lf 12684894365) (lf 12684894365)) (lf 68723839311925) (lf 1876069) (lf 3408193)) (node (lf 99517413531813) (lf 106115557171377) (lf 1941739) (lf 3187075))) (node (node (node (lf 2617434119) (lf 1597603) (lf 2617434119) (lf 2617434119)) (lf 3154436111) (lf 16040730831) (lf 8121147447)) (node (node (lf 99516339626131) (lf 138550679928886) (lf 99516339626131) (lf 99516339626131)) (lf 11437260579116744491030) (lf 15101173917) (lf 3457297)) (node (node (lf 8191210140627843072142) (lf 15772450916) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 139100905971885) (lf 108203214782563297027211302) (lf 3539273)) (node (lf 56627600613383) (lf 1859779) (lf 139104127590573) (lf 86871082516496))) (node (node (node (lf 4899020805) (lf 16643981347) (lf 4899020805) (lf 4899020805)) (lf 62125695688745) (lf 132506252353741) (lf 8389615707)) (node (node (lf 47832447049751) (lf 1597512) (lf 47832447049751) (lf 47832447049751)) (lf 106115288719529) (lf 69825364418639) (lf 3227941)) (node (node (lf 6510092321) (lf 16913358972) (lf 6510092321) (lf 6510092321)) (lf 69823216672815) (lf 66527500755017) (lf 3391845)) (node (lf 8486322024707295297670) (lf 127008023109831) (lf 132507192058063) (lf 86871887822876))) (node (node (node (lf 95118293049477) (lf 15771959336) (lf 95118293049477) (lf 95118293049477)) (lf 132503030833297) (lf 1761367) (lf 1711436586065690684)) (node (node (lf 32437673631771) (lf 16913031292) (lf 32437673631771) (lf 32437673631771)) (lf 12819341499) (lf 140202699579599) (lf 3178801)) (node (lf 811043) (lf 140200551833775) (lf 136905372803303) (lf 3408241)) (node (lf 10994736881380318609442) (lf 1679555) (lf 13577312605488242360368) (lf 131951865233436))))) (node (node (node (node (node (lf 1204357) (lf 10940039198) (lf 1204357) (lf 1204357)) (lf 1433763) (lf 1925327) (lf 1085498367919390896)) (node (node (lf 9961593105863934074886) (lf 100067638165556) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1466419) (lf 118211594469526) (lf 2089087)) (node (node (lf 102815008792731) (lf 15301640264) (lf 102815008792731) (lf 102815008792731)) (lf 12550824091) (lf 1843297) (lf 3506485)) (node (lf 1351717) (lf 9371806279240076607646) (lf 136904835899561) (lf 3359091))) (node (node (node (lf 9463472261) (lf 138549069316126) (lf 9463472261) (lf 9463472261)) (lf 12685025453) (lf 1679501) (lf 1728691)) (node (node (lf 14161191059) (lf 12214362166) (lf 14161191059) (lf 14161191059)) (lf 11363716799950764785684) (lf 16846151899) (lf 3252619)) (node (node (lf 34636696870935) (lf 139652339056726) (lf 34636696870935) (lf 34636696870935)) (lf 68723570810909) (lf 128108474179749) (lf 3547567)) (node (lf 99517413499013) (lf 869299194305052832) (lf 68727060930661) (lf 3441021))) (node (node (node (lf 11208302727) (lf 15033172003) (lf 11208302727) (lf 11208302727)) (lf 12819243183) (lf 16040845519) (lf 7986798647)) (node (node (lf 12147990677) (lf 117660629778496) (lf 12147990677) (lf 12147990677)) (lf 105015777091735) (lf 1135030266031079580) (lf 3473689)) (node (node (lf 2214846481) (lf 15435915366) (lf 2214846481) (lf 2214846481)) (lf 35738356244511) (lf 1071984270166999206) (lf 3227987)) (node (lf 100617059377319) (lf 15369609413) (lf 69826572574823) (lf 9664225296))) (node (node (node (lf 92918464454789) (lf 17046986878) (lf 92918464454789) (lf 92918464454789)) (lf 35737416572945) (lf 1080978823360118928) (lf 17114833147)) (node (node (lf 118208171532423) (lf 15301640259) (lf 118208171532423) (lf 118208171532423)) (lf 136901614280873) (lf 140202833862875) (lf 3408169)) (node (node (lf 123705863954577) (lf 139654083887216) (lf 123705863954577) (lf 123705863954577)) (lf 140200686117051) (lf 62129454227497) (lf 3408231)) (node (lf 10920940888539839889416) (lf 1035941177349128326) (lf 140203773452463) (lf 100066027552796)))) (node (node (node (node (lf 1335431) (lf 105563719991326) (lf 1335431) (lf 1335431)) (lf 1925307) (lf 1679437) (lf 1007733)) (node (node (lf 113810124972175) (lf 12080185396) (lf 113810124972175) (lf 113810124972175)) (lf 3959873587) (lf 794711) (lf 14093884496544365527102)) (node (node (lf 981886983952621714) (lf 16107044936) (lf 981886983952621714) (lf 981886983952621714)) (lf 35738222026805) (lf 15101206689) (lf 3424567)) (node (lf 55528894308389) (lf 1441187619047702576) (lf 1117024664621465768) (lf 3252619))) (node (node (node (lf 10000375941) (lf 12080021539) (lf 10000375941) (lf 10000375941)) (lf 15906218149) (lf 7449747535) (lf 8121131061)) (node (node (lf 1220629) (lf 123157516910646) (lf 1220629) (lf 1220629)) (lf 101716973625493) (lf 15101288605) (lf 3416479)) (node (node (lf 86441664369572614550765582) (lf 15772418144) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 103916399665309) (lf 1062975421309026468) (lf 3342661)) (node (lf 6641602578041397330052) (lf 565315) (lf 68726792429645) (lf 3359103))) (node (node (node (lf 11208417415) (lf 15435874339) (lf 11208417415) (lf 11208417415)) (lf 16040452263) (lf 62128917192783) (lf 2040040)) (node (node (lf 2080563219) (lf 12885778496) (lf 2080563219) (lf 2080563219)) (lf 855785096552530070) (lf 69825498701911) (lf 3293467)) (node (node (lf 53330676293663) (lf 138553901154406) (lf 53330676293663) (lf 53330676293663)) (lf 69823350956087) (lf 62129454243941) (lf 3211615)) (node (lf 127005875314855) (lf 1026932878448541828) (lf 69826572574767) (lf 123154966773776))) (node (node (node (lf 24740957921293) (lf 11274838056) (lf 24740957921293) (lf 24740957921293)) (lf 91882494649641645491191824) (lf 1761491) (lf 17114816699)) (node (node (lf 963857191810515078) (lf 1925187) (lf 963857191810515078) (lf 963857191810515078)) (lf 1116998273120780456) (lf 123710025162911) (lf 3162411)) (node (lf 123708011454609) (lf 106115691307167) (lf 66528037642313) (lf 3178861)) (node (lf 101716168319113) (lf 40136939708425) (lf 9372026984762365821102) (lf 10469572636)))) (node (node (node (node (lf 873787397950718084) (lf 117658348077086) (lf 873787397950718084) (lf 873787397950718084)) (lf 4094042157) (lf 5167947789) (lf 1007715)) (node (node (lf 6493974569610265067656) (lf 126455917625396) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12148170899) (lf 794697) (lf 140204511707358)) (node (node (lf 10478020867438799912972) (lf 123159664394326) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 68723570860061) (lf 106993846205060452603936802) (lf 3359035)) (node (lf 88253503491431971867082756) (lf 106115691389105) (lf 909419) (lf 3449251))) (node (node (node (lf 1105927) (lf 12885426211) (lf 1105927) (lf 1105927)) (lf 3288719375) (lf 7449731087) (lf 8523817079)) (node (node (lf 1946329093) (lf 15772074038) (lf 1946329093) (lf 1946329093)) (lf 846776247694688404) (lf 2072801) (lf 3490055)) (node (node (lf 8191075032088930599054) (lf 139653010145376) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 106115557073053) (lf 108203214782563847118798886) (lf 3342663)) (node (lf 56628003282983) (lf 1614019) (lf 132507057823917) (lf 3473791))) (node (node (node (lf 2751537159) (lf 1925283) (lf 2751537159) (lf 2751537159)) (lf 1450033) (lf 132506252353743) (lf 16712007864)) (node (node (lf 5838725143) (lf 138551351017536) (lf 5838725143) (lf 5838725143)) (lf 106115288719541) (lf 69825364451415) (lf 3359007)) (node (node (lf 35736342732817) (lf 16643981419) (lf 35736342732817) (lf 35736342732817)) (lf 69823216705591) (lf 66528037642343) (lf 3514795)) (node (lf 6715398561535624495238) (lf 56629748359175) (lf 110621361578709332567638062) (lf 136349106503696))) (node (node (node (lf 95117487743109) (lf 123156577386536) (lf 95117487743109) (lf 95117487743109)) (lf 106114751766697) (lf 14430134419) (lf 1711436586065756268)) (node (node (lf 270357) (lf 16643981379) (lf 270357) (lf 270357)) (lf 8254906427) (lf 140202699612375) (lf 3309867)) (node (lf 303139) (lf 140200551866551) (lf 132506789404901) (lf 3309935)) (node (lf 8560118009301034123428) (lf 99135754491495030974873608) (lf 13577312605488510992464) (lf 126454307012636)))) (node (node (node (node (lf 2483134469) (lf 10604077086) (lf 2483134469) (lf 2483134469)) (lf 7315365933) (lf 15906513101) (lf 2056419)) (node (node (lf 7674638256168252850312) (lf 136351522422836) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1482805) (lf 12765696389844703002650) (lf 1148555359906676926)) (node (node (lf 103914386137229) (lf 15772336214) (lf 103914386137229) (lf 103914386137229)) (lf 68723839311917) (lf 107598678076773038304280644) (lf 3440961)) (node (lf 125905692598437) (lf 106115557171361) (lf 1958123) (lf 3219847))) (node (node (node (lf 4764917767) (lf 589859) (lf 4764917767) (lf 4764917767)) (lf 7449468967) (lf 14027448463) (lf 8523800679)) (node (node (lf 10537312403) (lf 139650191573046) (lf 10537312403) (lf 10537312403)) (lf 11437512784544503578662) (lf 16980385949) (lf 3522833)) (node (node (lf 1318945) (lf 131956697071716) (lf 1318945) (lf 1318945)) (lf 139100905971869) (lf 131407277777095) (lf 3195211)) (node (lf 56628540203047) (lf 1613893) (lf 130307497500845) (lf 10939924496))) (node (node (node (lf 2751602697) (lf 16644333688) (lf 2751602697) (lf 2751602697)) (lf 62126769446959) (lf 123709085556881) (lf 8389615675)) (node (node (lf 100615985488019) (lf 14362001475) (lf 100615985488019) (lf 100615985488019)) (lf 136902151184567) (lf 69825364418591) (lf 3309861)) (node (node (lf 88521357631633) (lf 17046683755) (lf 88521357631633) (lf 88521357631633)) (lf 69823216672799) (lf 66527500754985) (lf 3424613)) (node (lf 1384489) (lf 118211393151111) (lf 132507192058031) (lf 10469269532))) (node (node (node (lf 918828892453707908) (lf 131952670539816) (lf 918828892453707908) (lf 918828892453707908)) (lf 106114751733905) (lf 5839151175) (lf 14020088513050675347516)) (node (node (lf 50029859676187) (lf 17046683715) (lf 50029859676187) (lf 50029859676187)) (lf 12685107355) (lf 122609976598687) (lf 3375413)) (node (lf 1351843) (lf 140200551833759) (lf 132506789404841) (lf 3441009)) (node (lf 1433773) (lf 1794253) (lf 13577312604388730732592) (lf 136349911810076))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25be0a2834d0721 0xb3a4b8c4c50ffd 0x68415c49738526 0x196c34649758186) (w 0x25e6321835f12ef 0xd9e1b383710421 0x120a3aec7a50eb9 0x186c161497b89fa)) (q (w 0x1ec4385497d8a72 0x260626a897892ff 0xafa4c1c7a50f45 0x6640fe835d036a) (w 0x1a8c35386db0de6 0x190c00186a10d4a 0x261e2e3868a930b 0xb024c4c6210d2d))) (q (q (w 0x2636346898b8c32 0x263e06e82890581 0x1e844c8c7b10f5d 0x26564c1877c9327) (w 0xa9a4cbc5f70cee 0x5a441349998172 0x8424cdc93511ae 0x14d21b2c36506de)) (q (w 0x1e94368436f8a2a 0x1ebc3d887908da3 0x20940b488d4933b 0x1e9438e499f9266) (w 0x268e3cf873e9343 0x1e1e35a87870c39 0x1212381c7970e05 0x202c451846f0a02)))) (q (q (q (w 0x155c2fe49a59122 0x26a64bf86fe934f 0x1d524d5c6b50dfd 0x268438047558eae) (w 0x127417c8102935b 0xbe627784848207 0x1a3224ec6670d09 0x1ec438d49af869e)) (q (w 0x26ce4bf871a9363 0xa8a4dac70b057d 0x1dea151c2ab0c22 0x1ac436942ab8f62) (w 0x1bdc3a887428d63 0xaca369c1fd07f2 0x5a4dbc0c1052e 0x1ab437c49b98182))) (q (q (w 0x1e943c946f983fa 0x186c29149bb8e02 0x8961128210937b 0x5a4dfc7a50e01) (w 0x84247cc85f11f2 0x26c43d749c186ee 0x270e4d683949363 0x1c7c4e2c7970f29)) (q (w 0x12224e4c64d138f 0x1ec43b249cb89de 0x1a324e7c75b139b 0x189c16849d18cc2) (w 0x1bde37b81fc8c4f 0x1a2c155c2ab0f5d 0x1284210840c93a7 0x261a4eac5110882))))) (q (q (q (q (w 0x5a4ebc63f1362 0xa72409c8071026 0xba417281d70412 0x26cc1c849d98302) (w 0x1c0e38187a693b7 0x2e4193867b054e 0x1e5c3d349dd8c66 0x1c0e381867a93bf)) (q (w 0x3244dc49e18546 0x9a44e182a29373 0x150432749c3831e 0x2796237848493c7) (w 0xafa4f3c34f057d 0x276e321834f13b6 0xe444d0c9a10f45 0x1c043d286e693d3))) (q (q (w 0x1ba43cb871e93d7 0x1204359874a93db 0x19c431449ef8e2a 0x19ec35987ac8ce3) (w 0x27ce333869693e3 0x1c3e3da87970e1d 0xc379878f0d49 0x14b411785c093eb)) (q (w 0xcf4108422f8a52 0x1ba63cb86e8867b 0xa92198c3310679 0xa4c15a433d8512) (w 0x27e61a7839293ef 0x190c4fdc289057d 0x27fe0c7852293fb 0x2b2355c6ad0d55)))) (q (q (q (w 0x8b410846ad852e 0x25cc15a82b306ea 0x63c0f24a018526 0xa641084a038ace) (w 0x27f61a789fc8533 0x19ea502c6690c51 0x15b42914a078cb6 0xd8c1d24a09831e)) (q (w 0x22c42d388b89417 0x283e4f4867a941b 0xa9c4d6c9ad0721 0x10e42dc840c9423) (w 0x284e1dc86090c0a 0x8ae304822b0c05 0xe4a4c7c649131d 0x8ac2e14a1584d2))) (q (q (w 0x19bc10846038c06 0x28664d08678942f 0x286e18e8633072a 0x19e250ec5ad0cf1) (w 0x1acc36545f58bea 0x9a42d38a1a8d97 0x1a9c3528002943f 0x1a9e35a89b48d4b)) (q (w 0x1814304841f0b85 0x26d608381388d6b 0x288648385a7121d 0x243c0ae834f1429) (w 0x285643988c51156 0x19da338c4750ce1 0x1943f74a23882a 0xa641674a258fc6)))))) (q (q (q (q (q (w 0xac214cc18103a2 0x1acc3764a278526 0x1c5635987148ddb 0x1acc3844a29857e) (w 0x1c264fa81fc8d67 0x7f24fac2db13ed 0x186c15f46f38de6 0x28b630b851e9457)) (q (w 0xfe2517c56d127d 0xcac10847418e82 0xcec19782109463 0x28ce4d08680865f) (w 0x27623c0c7830f01 0x280a4ecc62905be 0x1d743734a0384d2 0x28de01982b2946b))) (q (q (w 0x279a116c22d0565 0xb6c5134a398c86 0x28f616d89729477 0x28fe32180d50589) (w 0x5560ae81550fd1 0x279c520c6190d19 0x1a8c350800293cf 0x1a8e1af8a3e8d43)) (q (w 0x1baa51fc71d0729 0x168c50b46eb8f06 0x1b163cb86c4942f 0x290e324834d0589) (w 0xaf616286150579 0xb1646382df1159 0x1032522c2890585 0x11bc23d84210962)))) (q (q (q (w 0x14b2523c3b907ca 0x27c43924a49879a 0xd3c3088a0e93e3 0x79a4edc65b13b6) (w 0xf92507c18f0ada 0x186433d43e58772 0x1e8c526c2a71497 0x2052357c6af0e02)) (q (w 0x19440440d781ae 0x1945074701902a 0x11cc14d86288f47 0x1eac3838a4c949f) (w 0x1ec437247ab8c66 0xa92385c70b149b 0x169c33b49ad935a 0xc24183862894a3))) (q (q (w 0x16b41928678860f 0xfe44d1874e8613 0x268e13383948e9f 0x28c2529c3270fd1) (w 0x26cc15e4a318666 0xb6c3284a558726 0x295e27789e48ca3 0x296629684230a55)) (q (w 0x241252dc4b91005 0x297e48b8a5d8926 0xe52530c46f08f5 0x1a32531c32102a6) (w 0x1482532c4df06aa 0x29a61548a678c36 0x107e304841f0c09 0x15cc302c06503d1))))) (q (q (q (q (w 0x274e4e985f894d7 0x17f2536c5c70d11 0x1ed2537c6890556 0x80c1c24a718f2e) (w 0x14642a44a7383fe 0x140774a758af2 0x277c3af40ef800e 0x29e6275848294ef)) (q (w 0x28de1498a371475 0x38c53dc477090d 0x29fe237848694fb 0x2a061b684ed0d35) (w 0x2a0e032805f0f95 0xcb619683370421 0xb4219bc4f50d35 0x17ba542c05100a6))) (q (q (w 0xee44dc4a878886 0x2a2628c85469373 0x1da42fc87970efd 0x137c4bc477f8a6e) (w 0xeac1b4832c9517 0xcb45054a8d8752 0x2a3413d82730422 0x282e30b8534865b)) (q (w 0x1eba3afc7970ebd 0x29c43b447af9356 0x29be32d8a6e9357 0xe941d5827b06c9) (w 0x1dae3c1876a94e3 0x1442095c12b0229 0x13bc2884a8d88ae 0x115c2758510951f)))) (q (q (q (w 0x1d9652687649523 0x3ec04180850e11 0x50c096812f01fa 0x50e2d38678810b) (w 0xb42526c5c50d2d 0x1d82549c4870a82 0x15f432b47618f06 0xda413d8210952b)) (q (w 0x2a5e1d283ab06c6 0x19ec3cac9df0f29 0x41e083830a93bf 0x2422185c36d0599) (w 0x89254cc5750abe 0x1242a44225848e 0x19dc4ca85fe9537 0x2a7e31282b4953b))) (q (q (w 0x2a72355c6ab0005 0x13b42444a9d8cb6 0xc341a183a49543 0x2a961398a309547) (w 0x28c2553c1d505a1 0x2aa61d583a906d2 0xe12555c08d0279 0xdf44e0438585fa)) (q (w 0x2ab610483409383 0x1442557c1ad0569 0x92c1684ab1889a 0x181a559c29312e6) (w 0x145429b4ab58b4a 0x25cc5598384956f 0x8b611682b4870b 0xb4a55cc4ed0909))))))) (q (q (q (q (q (q (w 0x1a7a55dc1b30686 0x99c3ea4abd8b8a 0x1c9c39247d584d2 0x2afe22985fe8e4b) (w 0xacc5598a010709 0xdb44b94a018526 0x2b0e50b86989583 0x1f663ec826b12c9)) (q (w 0x2b16023804b012d 0xea2563c4931221 0xb321b2c16906ca 0x1e5c3b44ac9809e) (w 0x1e5e1248a168ed3 0x234a565c5190a89 0x196c3454acd84d6 0x299632d8a64959f))) (q (q (w 0x2b4645e83210fcd 0x1a7434d85e3142d 0x253c19087f695a7 0x244c19087ee95ab) (w 0xb041a1869a95af 0x243a56cc6190cb2 0x2a5a56dc5750ae2 0xeaa54bcaa9154a)) (q (w 0x14ba552c33304f6 0xde434d4aa98c3e 0x25da56eca170422 0x6040ed4adf89be) (w 0xa760c1829c83b7 0x17b2339c5a30ce5 0xee41f345ed8b3e 0x146e1de851a87cf)))) (q (q (q (w 0x75a1e7c3b7079d 0x6040ee41d78302 0x7660c081d883bb 0x17ba1f4c3b907d1) (w 0x16742e045ef8b3e 0x170e2ce85c28b83 0x6ba0d8c17f0361 0xb5c56041af82fe)) (q (w 0x8960bf82249583 0x16ca543c59f150d 0x5e40e145b38b2a 0x7160bc81c48387) (w 0xf6a236c3b308d9 0x5dc0cb43db8762 0x175e2cb85d6832f 0x17621e2c3af0789))) (q (q (w 0x165c2ea45d98b2e 0x145e2cc85168bab 0x66a0ccc1770331 0xb6c51b419b82ee) (w 0x2b861728652946f 0x26ba571c63f130d 0x18d450449af8c86 0x290e06e8a429413)) (q (w 0x2b7a532c64114c9 0xedc4ea46418c82 0x284e1028a1293ab 0x261256cc61315b1) (w 0x1aa4001498582ee 0x10e35b80428007 0x7f2354c6ef03f9 0x1bd40fe46b78de2))))) (q (q (q (q (w 0x88e37d822283fb 0xfe217dc71705f5 0x1d0c1fc46ef8e7e 0xfe63a283f88de3) (w 0x127a236c74708d9 0x1d6428b449f8e9a 0x1bd63c4861c8a2f 0x187237dc78d0c39)) (q (w 0x1ec436b461d8f16 0xbee3d882fa8daf 0x127a111c7a50445 0x1e9437a449f8f4a) (w 0x1af63c186bc8deb 0x1b62364c7570d91 0x1d5c02146d98eae 0x1b5639386d48087))) (q (q (w 0x1aa235fc7270d7d 0x1e7c35b46a98f3a 0x1bbe3cf86ee8d6f 0x1b8a36ec78f0db9) (w 0x1e3c39546e38f1e 0x1c9e3c787328e2f 0x7f2236c78f08d9 0x1d4435c41fd8eea)) (q (w 0x1b3e3a886ce8d73 0x1cd2395c7510e59 0x1d44001472d8ea2 0x1bc63a886f08007) (w 0x5a35dc7190d75 0xeec00b44038806 0xede1db80168777 0x5a38cc8f1002d)))) (q (q (q (w 0xee400b43ad875a 0xef61de80168773 0x5a1fec3fd002d 0x21c400b44098812) (w 0x1cd647480168e67 0x5a39fc8dd002d 0x23f400b47439186 0x1d1e48080168e8b)) (q (w 0x5a3a6c8f5002d 0x22a400b475191c2 0x1d6647680168eaf 0x5a3bac8e5002d) (w 0x1f2400b4783911a 0x5e3f680168f13 0x103200ac0150819 0x2c206478b907a))) (q (q (w 0x46008840c8017 0x146a206c8570f15 0x215438c451b830a 0xeb641d83ac8e33) (w 0x145a1dec1850779 0x20b4399451782fa 0x1cd642687348e67 0x1d0a3c5c8410e7d)) (q (w 0x218c3a247439072 0x1d1e43387468e8b 0x1d423a6c85b0e99 0x20d43ab4751908a) (w 0x1d6642887588eaf 0x1e0a3bac8490ee9 0x1efc3c447839062 0x5e3f080168f13)))))) (q (q (q (q (q (w 0x29a214cc29905a5 0x27241ca478d831e 0x1e760c785248f1f 0x1e7e0c789bd0549) (w 0x1e9618d831d1001 0x1ec6146828b0e11 0x1efe15182a7031a 0xad4116802b0361)) (q (w 0x26fc3ae879e8f93 0x5447c479f8c6a 0x1fb64ac800b0022 0x185c38e875d0a41) (w 0x63c2d38a1f072a 0xa9241ac5670c6a 0x1e9c359875f14ce 0x159c2d386790f5a))) (q (q (w 0x50a41ec633031e 0x1c5416041438c62 0x139c278801090a3 0x22361af898e90e3) (w 0x19bc11683410565 0x26ec15348a98c46 0xb3a461c2890c9a 0x271c1c848dd9382)) (q (w 0x23961aa88e18c9a 0x23a613685a7157d 0x23b644e85c7112d 0x2052478c1a10569) (w 0x241a47ac81b0ad2 0x1f9247ec5630ade 0x22aa480c31d0642 0x1e5a4ddc815069a)))) (q (q (q (w 0xe9434d869d044e 0xe9628083730752 0x185c38287610a41 0x18d42b3883d054a) (w 0x20d23cbc5a7031e 0x20d60ae8269063a 0x1e5e41e86190f2d 0x244241ec0cd090d)) (q (w 0xcc15849c7892e 0x287e51983949393 0x28ce13485a70c62 0x260c29086170ced) (w 0x28ca533c6310eba 0x6f43844a3382ba 0x199c34d4a69836e 0x2b7e06886a4957f))) (q (q (w 0x14542e381bb0a6d 0x2b9e0c586f695cb 0xfe24e8c4cb13a1 0x2ada574c44f08a2) (w 0xa540834aeb8376 0xd7c06a898c820f 0x2bb61348394931b 0x2bbe0bc817703c9)) (q (w 0xa5c23b80e10159 0xb02056c0bd020a 0xb3a082c0d10522 0x2afa1b5c0e906d6) (w 0xb5c5134af18a02 0x2bd601a83ce95e7 0x145457bc1bb0a71 0xd7c26a869095f3))))) (q (q (q (q (w 0x2b963218ae495f7 0x271a57ec0b10005 0x543a14aff8932 0xafa580c00b0022) (w 0x443a34b038c32 0x14d2582c9610016 0x2c2628a8b078b8e 0x212a585c2d7059d)) (q (w 0x5dc0be8b0d8a42 0x2b7e06c8ade961f 0x147a588c0d50581 0x239c47d8b138b4e) (w 0x50a58ac3af076a 0x166c33b4b178cb6 0x2c6e32f867a9633 0x39c47c4317862e))) (q (q (w 0x8e43454b1d81c2 0x3a42434b1f846a 0x9bc35486fc9643 0xf14355872e84df) (w 0x2c8e1bf8abe8dfb 0x2b4a592c0e913c9 0xb5c1b683a30666 0x2c662ca8b18964f)) (q (w 0x2ca60bc817703cd 0x2c6a595c2170d01 0x28b433b4b2d8626 0x14e2208c5af0822) (w 0x8cc55b403f807e 0xf401f42398472 0x2cbe2ed8608807f 0x79a598c5150a3d)))) (q (q (q (w 0xd241c84b3380ca 0x2c2e1498b0a966b 0x79a59bc035076d 0x4439a4b398042) (w 0x2caa59dc00b002a 0x16c0f54b2b8432 0x3243a24b3d8322 0x1b1c37581e8967f)) (q (w 0x2cde0bf8b368d8f 0x12225a0c0e905a9 0x23445804b438992 0x2d0e1e88b429603) (w 0x3541614b45819a 0x11ec21084c6968f 0x1bc43b885b29693 0x17563bc85d48de3))) (q (q (w 0x1bda3b8c3131669 0x151a59ac25904c2 0x2b4a5a5c5df03a2 0x2c9e1b68b2704f6) (w 0x5400580110ea1 0x27b40f44b4d923e 0x6d41a589ed8726 0x2d4630f869e969f)) (q (w 0x1a3a5a9c7250721 0x26c4347c6910c26 0xc59a46918726 0x2d564d5868e966b) (w 0x26ba5abc64315d6 0x25fc4c882c10c32 0x2baa5adc71b16b3 0xd9c5694b5d8c8e)))))))) (q (q (q (q (q (q (q (w 0x2d863b281e896bf 0x2d8e29086170cfd 0x9ec13983671585 0x2d961b9869c9587) (w 0x79a5b3c9910d19 0x29dc28f4b698376 0x2bac219853896d7 0x6ec32385150aaa)) (q (w 0xa441ad870895d7 0x3545a382bd051e 0x79410c85208523 0x2d1c14886110316) (w 0x1d9c38a86ed0eba 0xf4424442918eda 0x2db639686f686b7 0x1a8c4c0c70f1301))) (q (q (w 0x2dc616d865296df 0x11ec5b9c421079d 0x2dde00380c116eb 0x116c263815f0131) (w 0x281a5bcc405011e 0x2dee1a789e993d2 0xf9c5bec57d0c9d 0x2de6283867516f2)) (q (w 0x844198866b0d09 0x26c13e82750c02 0x291c327808f08b6 0x10840188b791226) (w 0x3b43c580c908f6 0x1214241805116ee 0x116e486884108de 0x1dc41c981051669)))) (q (q (q (w 0x25dc3dc87250e2a 0x21a300c34f0c86 0x4bc1c986bb046e 0xf6c36c871b0e6e) (w 0x14e4575871312fe 0x191c0dd8291057a 0x15342be89090a2a 0x236c485883f0c9e)) (q (w 0x16c0ef87011376 0x194455805f00ae 0x9841888b6c810f 0x14e41c9839107b6) (w 0x1c444bf876b0e36 0x2d5c15e85d10ba6 0x15f448485150376 0x13143278a250a9a))) (q (q (w 0x190c1a786011226 0x13240438501122a 0x3d45b888ab08b6 0x231441f890b11b6) (w 0x16c02b8a83120e 0x2bfc0ef805500ca 0x289c51b81b0810f 0x144076423785b6)) (q (w 0x2ddc148c4850906 0x29cc11b45d388de 0xf3a11bca3d070a 0x108457a43858016) (w 0x10841c24601856e 0x1c543b6466b88f6 0x1c0650c83908d77 0x1d0239bc259169d))))) (q (q (q (q (w 0x1b92265c4d10996 0x28d429146a78d4e 0x29ce0bb817d1652 0x2bd64b080151609) (w 0x2452582c6430d15 0x279a59ac9bb0a02 0x279e321897f1322 0x2d3e48a85011029)) (q (w 0x2c025abcb7d1211 0x14e25b6c4f909fe 0x145432381bb16c2 0x99c5ab8b618aaa) (w 0x11ec016845b0f96 0x39c1e8878b0192 0x241c24284830ba6 0x2dc4455846f16ee))) (q (q (w 0x2de636480f888b7 0xaf40578b7f8e26 0x13f406a81bb0cd6 0x2cd45a78b5709ee) (w 0x22ac237890d122a 0x3440c887089703 0x3e40f38311006e 0x1b943f7878b0722)) (q (w 0x324130871b0d82 0x27b44f380af018e 0x15540dd866b0e6e 0x20545ab84f909fe) (w 0x236c485883f120e 0xd3c264846f16ee 0x2dc4455845b1702 0x44c3f74037921a)))) (q (q (q (w 0xe4407c84c5025a 0x1c6c36089130db2 0x1a8c4f38b6f0e26 0x2d5a089c0d5069e) (w 0x2e0401b81130376 0x2dc4455845b0992 0x2bfc0438497118a 0x21e2b98a2e806f)) (q (w 0x3244fa8b3708f5 0x162c54980eb0f16 0xa4c237865516ee 0x110c34f411385b6) (w 0x180425986230cd6 0x244c519830d15ae 0x120c4868907157e 0x1192188c46f08f6))) (q (q (w 0x4c404c445b8872 0x18444de4135826a 0x1d7415e82c103c6 0x285438d871d12fe) (w 0xc4448a8643069e 0xf24018845b026a 0xee4064847b077e 0x12142e9848301ce)) (q (w 0x159c46288410a0e 0x11bc5bb8907121e 0x1540ef81131156 0x16a42fb40559506) (w 0xfe437b8ae9086e 0x3ec20780030d56 0x4411e80ff01fa 0x1e2c097812d057a)))))) (q (q (q (q (q (w 0x1b5c4bf8781144a 0x1c6c39080c70192 0x13dc27e83930cd6 0x241c48a8b35169e) (w 0x236c486890b107e 0x1324455846f16ee 0xd3c5ad8a1481f7 0x15426480fb0c86)) (q (w 0x9a402d805701ea 0x241c4878567118a 0x125c0ef81131156 0x244c56b8a3280ab) (w 0xf743358a470966 0xee45b080c91212 0x174c24180e707a2 0x24344208907090a))) (q (q (w 0x22ac2378b7704d2 0x2bc36280f880b7 0xe4c06a866b0e3e 0x2cd45a784f709fa) (w 0x22ac237890d122a 0xc3318ae681eb 0x4144d78b3d03d6 0x6e44bf89910dd2)) (q (w 0x28544f6871b0e3e 0x132407a8643069e 0x22ac02a873700b6 0x236c08982690ace) (w 0x2314487883f1216 0x77c01b8497120e 0x9cc108403795fe 0x5fc158405584f6)))) (q (q (q (w 0x2b8401b405b8306 0x125c48a403795fe 0x3ee265868881eb 0x44e07383e3090d) (w 0xb404784390131 0xf3c580848300ea 0x11ec21084b316da 0x203c3e2846f018e)) (q (w 0x32400b41e382aa 0xb940f1423d818e 0x52c0ae813f0ca6 0xde57f803702b6) (w 0x2720a5c64715ed 0x25fc160415b84ea 0x190c5ac41e38e36 0xc7c2d68a1e84e7))) (q (q (w 0x8f6060823c84eb 0xee40c18a050819 0xd3c1394311877a 0xfe62d0851a84e7) (w 0x9cc21bc71b0725 0x99c5664465869e 0x16a60dd8a548a37 0xaca2e9c1bb13d9)) (q (w 0x94c2f646019392 0x196c4eb83928d57 0x1cde23b83ba8db3 0x180a4dec65b0d11) (w 0xcbc15949c98bc2 0x125c48149d7818e 0x1a4201bc03713cf 0x195a502c4d506aa))))) (q (q (q (q (w 0x35440b4a1585ca 0xf042d7851e943f 0x1041ed43c18c62 0xd2c0df82be944b) (w 0x7041614a2f8c8e 0x1bdc379800315be 0x10bc21585349467 0x27c013809c948f)) (q (w 0x27627b8482804f 0x295606a834d0579 0x14da519c6471465 0x278c2a34a938b8a) (w 0xc7433c49e38a8a 0x2b9e22183e6959b 0x2c1dc4ae98a7e 0x11ec25a84ab0146))) (q (q (w 0x196c4cb4b3580a2 0x48403f4b578b8e 0x27c114802f084e 0x196c4e9402f8132) (w 0x176c561407f8b4e 0x8a657486968243 0x1a02213c0471535 0x18d418e85a716d6)) (q (w 0x14542d2851e93a7 0x105e20b81169537 0xf9a561c4550bfd 0x2d6624384850882) (w 0xf4c29a4b5b88ee 0x171c34743d38b92 0x21cc2ae887a8b93 0x29de53b868096d7)))) (q (q (q (w 0x2db62db81a90a55 0x25a5c0c5a71539 0x1cca5c1c08d048a 0x28f25c2c0c90182) (w 0x762564c2931592 0x14644f14b87809e 0x18fc5364b898af2 0x14543188b1294db)) (q (w 0xaae15585f69627 0x1a2a5c5c24503b1 0x30c5574b8d9356 0x2e460758a7e971f) (w 0x3ac24484ef046d 0x148211bc293150a 0xe525c9c5150a9e 0xafa595c31f1656))) (q (q (w 0x1e425cac17902f6 0xc743cb4b9792fe 0x2e6e2c083e69733 0x1a2a5cec49311b5) (w 0x1ecc3d0838f0bea 0xc7437a87870e3a 0x196c1da83b30512 0x126c46d45f5869e)) (q (w 0xdcc06a8810973f 0x196c47f869b15b2 0x2e8e18d87ea9743 0x1a725d2c5db0d2d) (w 0x2ea62f08ba789e2 0xeb25d5c4b711f5 0x115c1d6c0150016 0x2ebe3c9864c975b))))))) (q (q (q (q (q (q (w 0x2bde1da83b115ed 0x1a725d6c45d1759 0x140c34e4bb189ea 0x21443a54bb38bc2) (w 0x238c24b88da8e97 0xed41d789fe90a3 0x199c1c0833693ff 0x2ede22c8510976b)) (q (w 0xaa45dcc6b30ec5 0x121422084869777 0x2efe1448b10977b 0x25ea5e0c42108f5) (w 0x13f42424bc387ba 0x191c2b08af6978b 0x78e0f18390978f 0x2eb25e4c5c50a69))) (q (q (w 0x196c4d74bad91de 0x263c32489ee9797 0x204446f834d01ba 0xecc1d884f509da) (w 0x26ac29a498f8992 0xed41d885c715c6 0x239c3188b14979b 0x1fae25c87ea979f)) (q (w 0x12025e8c5790c9d 0x1534327448181b6 0xecc1d8848097a7 0x2f561af8bbe8903) (w 0x1e1c29a86591499 0xed41d983b1139a 0x1bd432c8ba0949b 0x2bdc3b687670e2a)))) (q (q (q (w 0x161c329886f05d6 0x191c526875b162a 0x13b42a683b50766 0x23ec3198b9d11be) (w 0x2e76453888b0512 0x2eea5d0c0b90fd5 0x14425ddc9ff031e 0x118c4088bd782ce)) (q (w 0x99c38a87c714aa 0x6ec5b0858b0eda 0x15341d8853315ee 0x120a5ecc8e703be) (w 0x1442424bdb88de 0x15e44754bdd8906 0x39c1ef848897bf 0x2f8e2378bdc97c3))) (q (q (w 0x2f325f2ca4d11fd 0x39c2454bcd8ab6 0x2fa6027848697cf 0x2c525f5c6330be9) (w 0x16243274bed8ec2 0x1a5c355869a97df 0x1db438a8a3897e3 0x171c5e6853d0c32)) (q (w 0xd3c0dd83b50762 0xa2431982a68a7b 0x206040813c979b 0x2f725f9c5e10d39) (w 0x54c1c84bf58c42 0xa9a5fcc32117ef 0x5241c84bfb8512 0x2eb60088bac97fb))))) (q (q (q (q (w 0x2eb21d6c0110759 0xeb25d6c45711de 0x139427583ad91de 0x30061a7838e97ff) (w 0xf74601c46f14f1 0x3744f7888c980b 0x27be3218bea911b 0x23cc388876b1611)) (q (w 0x16245df88eb11ce 0x20442a685810b0e 0x190c1d884ef0c9e 0x2fae4c788ff069e) (w 0xa2424080db0e95 0x194c5f582ea8e97 0x190c1a7874b11be 0xa7c1c4898f11fe))) (q (q (w 0x13244538b9f11ee 0x263e18f8a1c8e97 0x15f446d8bc711d5 0x184c52688ea943b) (w 0x19ec2bc88ff0c32 0x19d42a68b15140e 0x2bdc5ef88e6949b 0x260c526860d0c62)) (q (w 0xc841ca871d0eba 0x2936134854d139a 0x2eaa5efc64715ed 0xb944608153149a) (w 0x124c46f8bff0fd6 0x2e845dd47eb91b6 0x1fac44582890c6a 0x2f7c475857911ce)))) (q (q (q (w 0x12d45cf88f7114e 0x2f923f5c54d139a 0x1d2c3238a4d9612 0x23ac47382890c6a) (w 0x16042c3888b1182 0x1fac43782e705d2 0x23dc45383b10ca6 0x1d2e2a689cd173e)) (q (w 0x1fae144834f0581 0x2e7c47b874b0c9d 0x21bc29e88c08e97 0x2eee44582e705ca) (w 0x2f7e5cf864f11ed 0x20445f2c4f517ad 0x1c5402f8a550f8e 0x2bdc134876d03d2))) (q (q (w 0xb9443788c10376 0x2e7257bc64705ce 0x23fc3298af7096e 0x2f7c2a686e5114e) (w 0x2bde5cf88f70e96 0x2c5415384bf1745 0x230447386351742 0x1d6c37f82e90b0e)) (q (w 0x15345cf88f70e96 0x12fe453828917be 0x36c0b48a8f11bd 0x27ec161835f1022) (w 0x21bc29e81bb1182 0x1db438a8289097e 0x153457b85c70a6a 0x229c32383b117be)))))) (q (q (q (q (q (w 0x2e7c47b8bbb076a 0x12fe57b88a70c8e 0x14f613684530bf9 0x2e7c47b84bf0ca5) (w 0x59c0768484897f 0x1f1c5f1846f16ee 0x19428883f708a6 0x222c24988df17fe)) (q (w 0x236c473886f1412 0x12fc47585790b02 0x1ce43ad8bdf0a9a 0xed41d783b10e96) (w 0x12fe25a8b9f11ee 0x1d2e47f888d1021 0xecc1d884e709d2 0x13c43a544e98992))) (q (q (w 0xec427483ad09e6 0x2ffc46f84c90766 0x1dac50e864e8e97 0xb9c43784810e92) (w 0x2ffc46f874b1116 0x236a240c6470992 0x191c2c18bd900ca 0xb9443788c10c9e)) (q (w 0x273c504474985ce 0x236c473886f178e 0x222c5ef85830b12 0xed41d784810e92) (w 0x12fc4798b7d11d6 0x229c5cf88f7096a 0x12065cf88f70ca6 0x2f7225fc2310b81)))) (q (q (q (w 0x29d45e7474988ea 0x7a45e381b311d6 0x1ce4376875d139a 0x18c1fb873d0e76) (w 0x236c3e3857304d6 0x2eb422c843911e6 0x11341d783b1075a 0x23dc24084ab0cea)) (q (w 0x18e5d588a7173e 0x192417384e91115 0x13a65ff88df0ca6 0x1cee5cf8bef11ed) (w 0x23fc2fa84ad11f5 0x191c479840517e2 0x17d6473863511d6 0x19643348bed0c39))) (q (q (w 0x239c32386350bea 0x15342c0858711d6 0x222c46082890c9e 0xed41d982e705d2) (w 0x23dc274873b11e6 0x18c43788a7173e 0xece5cf88f70ca6 0x2932274c5810ca9)) (q (w 0x1841fb8739139a 0xb9c44582890c6a 0x239c2a683af0762 0x160447586470b0e) (w 0x236c3e3864f0ca6 0x2eb421d845911e6 0x23dc45383b3075a 0x21bc240844d173e))))) (q (q (q (q (w 0x18e240841d00c6 0xda1d6c63513fd 0x9a42fe43af891e 0xfde18e82a48767) (w 0x29da240c9bf0549 0x21422fac5a70c62 0x77c2c6406380c6 0x18762f086088b1b)) (q (w 0xb0a334c3e70905 0x11d42424739819a 0x1cf62378ab88e77 0x2c1a3a5c4ed0d2d) (w 0x7121d8c3b50762 0xdfc16a47c78dc6 0x214618e83909023 0x21be1fd84571391))) (q (q (w 0x1cda083c379020d 0x1cde244848507c6 0x6ba124c2490bdd 0x31c15a488d806a) (w 0xf4a453c29305b6 0x183416043d38ab2 0x5a41d248c18c22 0x11cc06086ac874b)) (q (w 0x436181810c91d7 0xc0e2ae856f1295 0xab605282ad0539 0x2722b7c7b1054d) (w 0x5ec1fb409d88ea 0x20fa1fbc63302ee 0x125c41f47b18926 0x1d9429b4847908e)))) (q (q (q (w 0x2bbc51a8b0e8ecb 0x212c13486310b4e 0x15342c085791056 0x5dc0bc8b3291f7) (w 0x23c606488f09393 0x20fa4ffc49b107d 0x1e643264a099392 0x27fc42e4a1d8dd6)) (q (w 0xb6414988f0946b 0x29360e88a8891e3 0x217253acb711469 0x2c3253bc9ff17a6) (w 0x2e542d285bd0c1a 0xcc456e8343093a 0x219427a8bb5157e 0x5ec52a8a39100a))) (q (q (w 0x1d740be885302ea 0x79c372897f0dce 0x5e453b883f00ca 0x5d653a883302ee) (w 0x21740ba8ae1106d 0xb9c329417593fe 0x27fc42e81751056 0xd0c5784175908e)) (q (w 0x5e45a38b95100a 0x36c421833182f6 0x5e451c82c310ca 0x2d5429b45bd82f6) (w 0x214e17384e8900b 0x20dc42ec8fb10b1 0x194c32782e50afa 0x29d44198647109e))))))))) (q (q (q (q (q (q (q (q (w 0x217247dc17510c2 0x5d4430864f0afa 0x2a820bac2e5106e 0x14e4066886507a2) (w 0x25fc4e682c31472 0x21760be817b02f2 0x1b940f38065107d 0x213c327854d10ba)) (q (w 0x20cc0bb817902ea 0xb9c41588fb14ea 0x5d642382e5106e 0x195242ec70f0d15) (w 0x5d432949ff8b0e 0x171c3b28b2882eb 0x15e4415884f00ca 0x15340be81790b0e))) (q (q (w 0x193c2a68a0882fb 0x36c16187110dd6 0x5e432982e71056 0x23ec53a883302f6) (w 0x1a720bac1751086 0x5d451a41799526 0x151c22183e482eb 0x2c3c2d388588ecb)) (q (w 0x15342c385891096 0x23ee0ba882f0c66 0xfde0ba83f7105d 0x20fc504c6eb1391) (w 0x29de2b8864c94eb 0x1f7a544c2e10ca9 0x194a549c31b098a 0x2a4c4174abf85be)))) (q (q (q (w 0x28243824a9382ea 0xefc057847a9413 0x282453982a915bb 0x212c41f80650c6a) (w 0x11bc327854d0b06 0x5dc0bd8bef1056 0x1ec44218175105e 0x1f7c25c88469413)) (q (w 0x1f7e0ba882f0172 0x1b94432897f0661 0x218441f89c902fa 0x183431a86331096) (w 0x193c2a687df0552 0x1ec4421817702f6 0x5d44178a0910b2 0xa8a0bec2df1066))) (q (q (w 0x21840bb87df1526 0x20dc0ba882f07ee 0x15cc41f417d82fa 0x5f60be86528663) (w 0xcc40be8a750e09 0x2f8a0beca0910b2 0x2ee447d43318992 0x2a4c24043f787ee)) (q (w 0xfdc43085bd0e1a 0xb8441b88330c8e 0x5dc0bd865305d2 0x212c31a8581109e) (w 0x5f4415864f0b0e 0x2a3a0bac175105e 0xc34152417788c6 0x5d451a417b8d66))))) (q (q (q (q (w 0x5f61da851682eb 0x2f121dac2db1591 0x18fc1d843f788de 0x12063218afa8763) (w 0x2c2228bc55b15c9 0x18d43ce45bd8a9e 0x1ec62b288e88f3b 0x2d6a333c6671151)) (q (w 0x101c43747df801a 0x20be16b8a969057 0x2812419c63d1185 0x18dc4724837829e) (w 0x1e3631a878c907f 0x9d2208c6310821 0x2b8411b427584ca 0x210e2aa8b5c846f))) (q (q (w 0x2dda2dec63f0b79 0x18bc419484788e6 0x8de16d82369067 0x2012425c0a314f5) (w 0x18d429148058c7e 0x2bf2427c515031e 0x2daa42cc175016e 0xfc38448619532)) (q (w 0xa9411a82f10142 0x27ec16181e50552 0xa2438a86ed0d66 0x1c260ba81bb0c8e) (w 0x1c240f282170549 0x6ec14486ed0d66 0x90435381e48e13 0x6ec32385550472)))) (q (q (q (w 0x28400142399086 0x148c1618023007e 0x26fc3ae897f0552 0xa2431a86e70dca) (w 0x191c28a82bb00c6 0x5d40dd8555031e 0x1c2400d82a88047 0xaec03182890d66)) (q (w 0xfbc20a83c48d4f 0x1d8c2918521003a 0x1cac01181e70d4e 0x155429c86350dee) (w 0x8e428a86470376 0x210c2cb818f0512 0x11ac37d470982ea 0x1c5c1e2446b8cca))) (q (q (w 0x1bf2332c4150e82 0x864384866508d6 0x148c29083ef082a 0x18c31a86a70ec6) (w 0x210c2cb8aeb0576 0x14e40f3803b03ca 0x145432381bb0aaa 0x15c0f3403b82ea)) (q (w 0x16245444057837a 0xaa45dc852287df 0x161c0fb44158c6a 0xbc417982be88d7) (w 0x1996515853685e7 0x149e01a8527079d 0x66a353c93d1675 0x18f4456419b842a)))))) (q (q (q (q (q (w 0x192449146fb8c76 0x1e2237dc6fb1176 0x1f4c008800b002a 0x1c5e276848a8dfb) (w 0x1932395c75d0f19 0x38439b4741933a 0x1e26009800709de 0x1e361af80dd0579)) (q (w 0x5d426b84dd0da5 0x1eb4392838e89af 0x117c22c800a89bb 0x2160ba808490cb) (w 0x29a23dfc1750f7d 0x5d4350486f82ea 0x1a960ba86a48d43 0x1bda001c1750005))) (q (q (w 0x5d437c46f782ea 0x1bce0ba86f28df3 0x1ada354c1750d51 0x5d40fe46b782ea) (w 0x1b4e0ba86d283fb 0x2b7a137c17504dd 0x5d451948a982ea 0x5d60ba856e9187)) (q (w 0x21ca2b7c35517f9 0x126c43948e5892e 0x290247dc88111d3 0x161c544499d8c2a) (w 0x26740a78a109393 0xd5426a868d0c1e 0x12644b88968940b 0xd5426a89770172)))) (q (q (q (w 0x27243fa4971940a 0x239448984c50fce 0x1b340fe81930312 0x4b409781010486) (w 0x2e424b80f3177e 0x53c26a83550166 0xc37b41018b2e 0x1b5c4bf8100825b)) (q (w 0x1a3c0a783910e36 0x1a3433189d112ee 0x25c4502835509aa 0x183c4ce814f135a) (w 0x4061aa84d50d1a 0x22f2097c3d70a71 0x2e43f384c513d2 0x7f62c08a891422))) (q (q (w 0x7f4121c4971211 0x183431f864315fe 0x53c26a899d0202 0x63c43a41fd86aa) (w 0x125c48346639232 0x2e24472818f0d9b 0x2bfc0fe89ad0486 0x1714080860d0c7e)) (q (w 0x13541aa868f133a 0x2d4c3dc4101829e 0x53c1aa810103fb 0x66400186de8203) (w 0x1bcc37181c2829f 0x2c00887748387 0x14da121c92f002a 0x273416184d58c36))))) (q (q (q (q (w 0x11dc07184848c1b 0x1b8e0c782a88dbf 0xa941538021029d 0x1a2421685f6829f) (w 0x1e043c889910b9a 0x26cc4b7442d8f32 0x17de1a682c10b9b 0xb024b8c6e90f69)) (q (w 0x26b6144864901b6 0x21f24e4c3970ca5 0x1a124e8c9550502 0x2432502c59d0b46) (w 0x63c0f54a098936 0x28ce50489589457 0x27ea51ac3e317cd 0x157c4e84a418376))) (q (q (w 0x35415e49d18aae 0x196c4c34a698376 0x29ce24c8242930f 0x256253ac5c700fd) (w 0x24324e4ca091392 0x28544464a7b94d6 0x8142c185290a56 0x223651985a10b3a)) (q (w 0x257444d83350d09 0x16742d1862b0c5e 0x196c4ef864c8d0b 0x6ec16688b693bf) (w 0x1944864a158366 0x11bc3344a8990fa 0x14ea54bcbe31527 0x163c295435b86b6)))) (q (q (q (w 0x1a62564c5a10b3a 0x3ea56fc59f0b46 0x2d430c84510d4a 0xa8c15285fd037a) (w 0x1acc4c8878103ca 0x1e6c3c887990dda 0x12dc00c82430c9a 0xc343fd889b035e)) (q (w 0x8145028339066a 0x164c20584070802 0x18e443e855b11de 0x2d62e381870d0a) (w 0x1e0434485090bf9 0x156c3c887991322 0x3ee32d85c70c72 0x1a242fe84c91561))) (q (q (w 0x1e443cc89910f02 0x2554342816f0c9a 0x6be4ae865b12b2 0x6bc12180fb0c99) (w 0x25842e380b512ba 0x18e43428ac915be 0x101c200825712b2 0xa1429989c90816)) (q (w 0x25542ad820b040a 0x2d643e893d111a 0x1a2207dc5ad0da5 0x2644161853b168a) (w 0x29ec372897f139a 0x22dc44d81bb0512 0x156c32982df05ca 0x29ea0d7c5c70c7e))))))) (q (q (q (q (q (q (w 0x6ec14482c30e16 0xb9445b889b01b6 0x6bc48f865305be 0x2d443e82570cb6) (w 0x24f444689550c7e 0x28141ce8652835f 0x2d605a81af12ba 0x2d40d7c69912c1)) (q (w 0x2d64e4859f0b46 0x168c2cf89c90d31 0xcd60dd81e8850b 0x22da19cc2931429) (w 0x63c44d8339066a 0x28742aa81eb03d2 0x15544e482571512 0xa144b0863f10fa))) (q (q (w 0x226a19cc0b50c5a 0x7ac45b818f05ae 0x19343cd86ed066a 0x21f42aa82571512) (w 0x18b414289610c7e 0x1bda19cc339016a 0x8c11c821f062a 0x1d744e682a50a42)) (q (w 0x79437386e5137e 0xa244ae8635031e 0x22dc502889b0376 0x95c16f839d05ca) (w 0x2d42aa85150b26 0x87c384402390fa 0xa2452082a506ae 0x27344bf89bf0c7e)))) (q (q (q (w 0x1b9c3ae85210dca 0x2d62aa8515031e 0x8e61668b87059d 0xce44ac80230ca5) (w 0xce632989588047 0x24321cec0b503c9 0x1e643c089a708a6 0x18bc32385c70c9a)) (q (w 0x226c4ac89d1035e 0xb7417182e9116e 0x27242cf85a304ae 0x102c203827f0dfa) (w 0x8c14089550802 0x142625b892e835f 0x1e643c089a708aa 0x1bf412b86850c9a))) (q (q (w 0x1004205840704fe 0x27444ae85c70c7e 0x2584011828112aa 0xce60d78339050a) (w 0x1a9c31885a716ad 0x24342a6858708a6 0x102c20384010cae 0x168c23786288caf)) (q (w 0x195c51946858b42 0x102c203827f0dfa 0x255419c81af0802 0xa144b080230502) (w 0x6be24b890c8047 0xa7423d8007079d 0xb7c1728579055a 0x194c237864f0c52))))) (q (q (q (q (w 0x25644868493169a 0x100410785a31412 0x25242d0840b080e 0xdc44d40238046) (w 0xa1632d867684ff 0xa764ae84c50ff5 0x1952156c3cd0a5d 0x167c2c0854703da)) (q (w 0x278a0f6ca330b42 0x28cc0f682830afa 0x1684105859f040a 0x36c23241ed8046) (w 0xa7219cc4cf02ba 0xe4a14ec31d0636 0x1212200c3550292 0xa4c166440b8c4e))) (q (q (w 0x86c10f852088cb 0x167c2d1874a8437 0x133e2a78a74843f 0x1686504864f12b1) (w 0x6ec0c786350739 0x1944f6439d8aaa 0x18b432645a382ba 0x65c36e86f28c4f)) (q (w 0x195e249890c832f 0x6bc497821f123e 0x1c8414e8394843f 0x1bf60c781eb0dd6) (w 0xb6c44d815d00ca 0x194c01188d104ae 0x24f4486887d0a9a 0x82c10282830b06)))) (q (q (q (w 0x168a3a5c0230b42 0x1d2c45b81bb069e 0x15340f6894904ae 0x23442d0890d10fa) (w 0x168e10f89610046 0xa7434282870549 0x63c0f586e7137e 0x24f42a682570c6a)) (q (w 0x234432b891f0b06 0xa0c486887d00ca 0x16841058023040a 0x208406689ca8d0b) (w 0x1b944bf8a69057a 0xd3c5b081e907a2 0x194c16d88b70376 0x24bc03286851136))) (q (q (w 0x24f432b891f0b46 0x21f41418583121a 0x234412b820b040a 0x15340f689490046) (w 0x8e10f89610b42 0x168401181f10ca5 0x7b603281ea8047 0x1de20f8c05317d1)) (q (w 0x14c1f342058df2 0x282401189588507 0x2e4c4e787088047 0x1e5c1928315031e) (w 0x19e22d0c6330b4e 0x2840a745a38cb6 0xa2452082a70582 0x27f44c781430382)))))) (q (q (q (q (q (w 0x1c5432d8633063a 0x1ecc4c187b90d66 0x2b8a050c34f130e 0x1edc0a185f90716) (w 0x27343b589830ef6 0x196c2e385a70ece 0xe2e32e86d2829f 0x9fe49e883504fd)) (q (w 0x299a10fc21f12c1 0xa92342c18f0b4e 0x283a384c18f0c6a 0x22dc31a81bb016a) (w 0x194c17282df1136 0x1de61a785d28e97 0x22dc16d86fd1135 0x1f4c13381590ef2))) (q (q (w 0x23440d7892f08c6 0x252449e80650e96 0x15f42c1860710fa 0x167c4aa890d0b12) (w 0x194c2a680230b3a 0x28122cec21f0c9e 0x145c4ae876d02f6 0x22dc144821f0b42)) (q (w 0xba443e818f05be 0x194c172889b0c6a 0x1534342870c82f7 0x226c174887d0c9e) (w 0x1cda28bc65305ca 0x1bdc27780030032 0x6e40da80cd123e 0x27ec1608105135a)))) (q (q (q (w 0xe9c1a183870a2e 0xc9419387fb02da 0x25743cb830d062a 0x25240d7892f096e) (w 0x83c105885702f6 0x1a1c01188ef0b26 0x190c174887d0b3a 0xb7c45b8289043e)) (q (w 0x8e32982e51136 0x190c520870f130d 0x82e35d853a82f7 0x83e06d83d50586) (w 0x83c48f84ef152d 0x25740bd835f1042 0x6ec0d7892f096e 0x15e44a4890d0b8e))) (q (q (w 0x190c1448023127a 0xb7c44d887d116e 0x153420382e505d2 0x167410f864f0ca6) (w 0x5ee0d785088047 0x226c050c63f0141 0xb841738949116e 0x194c32788ef0b02)) (q (w 0x8c468859d043e 0x9fa0d7c17b12ba 0x50a107c2690672 0x2cf4352427f89ba) (w 0x6e44bf86e9020a 0xe4c4f6871b0e3e 0x2a3c2268a9c8673 0xce409f81491042))))) (q (q (q (q (w 0x9fc189831f0de6 0x83c4978657123e 0x190c1a7807f0b9e 0x19444d82db116e) (w 0x24345cc86310b4e 0x23bc2c98579127a 0x196c32786530a9a 0x9a410f817b12ba)) (q (w 0x8c46881af10fa 0x25c4535407f8b3a 0x9a41a781bb130e 0x26c41c7420f8c7e) (w 0x281a19cc63f130e 0xe541d3c71d1306 0xb6c44d829d0c66 0x2524486820f116e))) (q (q (w 0x6bc43e826900fe 0x194c2ce817b12ba 0xf5601188d1043e 0x4f4026c04d07cd) (w 0x247c27780e90912 0x20841ea813f0cae 0x24bc19c834306aa 0xb6c44d829d092e)) (q (w 0x2524486820f116e 0x6bc43e826900fe 0x8c468817b12ba 0x87c32984070b3a) (w 0x1fe05988c28047 0x28ca0bdc8a90de5 0xa2c15240238046 0x13442e88688835f)))) (q (q (q (w 0x87e354876e841f 0xa760c5826103d5 0xf5637981b90d49 0x19da203c269071d) (w 0xb644b944d18cba 0x85e10b86d289bb 0x25da284c65b14d9 0x145e31586370e82)) (q (w 0x164e18f8265071d 0x19da2cec15d10a1 0x167e3c989830b56 0xd261a983490ded) (w 0x14da2d0ca0b15c5 0x171c53685d18c2e 0x27ec0f082a48caf 0x1c9438a86b3071e))) (q (q (w 0x1a1627a8b2283c3 0x1f9c40188110fb9 0x1bf61bf869c8d13 0x20623a5c65f0cf1) (w 0x7a20b0c16102da 0xa8a0cdc1e70336 0xa8a3b7c18f0636 0x1d2a3dbc3190326)) (q (w 0x7542a447d38626 0xda40c082108ff7 0x8c16782d106c6 0x20d600d8b389043) (w 0xa8a12dc25b0de5 0x2612428c1890632 0x215e0c782890312 0x8c1b688391381)))))))) (q (q (q (q (q (q (q (w 0x96e131825a9073 0x1bca0d7c315035d 0x1e1a43ec34706a2 0x76215fc2bf05ee) (w 0x604166404b8096 0xc8c15142f78306 0xdb434d43238312 0x22360dd853a8f0f)) (q (w 0xd9a10ec21d03d5 0x8c10843678046 0x226e01189d48423 0x1ad214cc0230531) (w 0x8c19746b58046 0x8be011822e865f 0x180a45bc0231461 0x8c53846038046))) (q (q (w 0x20be011882e9187 0x2702112c0230449 0x8c1b248d18046 0x23be0118a0086cb) (w 0x2a46ec02311b9 0x8c008400b8046 0x5601180148023 0x19aa438c02310e1)) (q (w 0x8c5af466b8046 0xe160118384921b 0x15248fc02313ad 0x8c59a40558046) (w 0x4860118120925f 0x2192196c0230659 0xa3c15f40238046 0x21960058782857f)))) (q (q (q (w 0x1bda49ec2690bfd 0x543a249498696 0x54008875892ab 0x187c34b49598016) (w 0x1fcc0b487dc92bb 0x44432416182c2 0x1cca4b0c01510cb 0x14824b8c00b002a)) (q (w 0xe0410849738a2a 0x261618e868092ef 0x25524d3c6190549 0x1f8a4aac00b0022) (w 0x269c33d49ad8642 0x1eee0ac87ba934f 0x27060c1817f0569 0x842292c5a70a49))) (q (q (w 0x1a5a4e4c37b06ea 0x197424f49cb8886 0x25c60088970893f 0x17f21b1c3630421) (w 0xda41b149cf8b96 0x37c072877486c7 0x27562e7868a93a3 0x26d64e489b50421)) (q (w 0x5fc41889f510bd 0x1d963b2854893af 0x23ba4f1ca870a8d 0x2086149822d1042) (w 0x50a03ec07d0245 0x177c2a349ed932a 0x84450b81068bbf 0x28065168a50820f))))) (q (q (q (q (w 0x1a2a502c70d0581 0x6fc29b4a098c32 0x16ac07d41bf8b96 0x12bc25e801481f7) (w 0x17fc21785f88b57 0x139c27887ec885f 0x12bc2d588648bff 0x282e54283b890cb)) (q (w 0x21f210fc21f0b65 0x192445945b38d4a 0x26ac2e446458c8a 0x25261a28948942b) (w 0xea50ec2e10ca5 0x63442b4a2d939a 0x1d6c3768a2c90af 0x14540c785210ec6))) (q (q (w 0x25fc15f475b8512 0xc8e19187be857f 0x28b617282df110d 0x258a518c1691011) (w 0x1ff2519c9410aca 0x1522538c7e30ae2 0x443c549e393c6 0x25ca53ac0150016)) (q (w 0x26c44ce49738aaa 0x29ee0a987f2933b 0x202a1bcc37912ed 0x25de1a1834d066e) (w 0xd341a887c710f9 0x21f60c482a48f8f 0x26224cec99d1421 0x15544274a858bca)))) (q (q (q (w 0x26f631b89bc909f 0x1faa142c62b0509 0x18bc5fd47eb8c86 0x29de3158a769513) (w 0x133a19ac55f0669 0x153c0a744cf8c7e 0x157e31f8986829f 0x22324c3c6471481)) (q (w 0x18cc184488d8c8e 0x83e31f820e8613 0x41a292c6310a49 0x5b41964107865e) (w 0x29063198acc865b 0x29424c2c6331309 0x191c0df4a518c62 0x3ee2ca80fa837f))) (q (q (w 0x195a477c9c111dd 0x15543ad46578c7e 0xee0c7803a8eb7 0x1d6a05ac6350169) (w 0x186c514475b8c6a 0x171c2e488050f72 0x15cc2b0894a900b 0x2734375803a9297)) (q (w 0x2ac631182d49453 0x26d64e48aab1369 0x4e2102c2050bb1 0x26741c841098212) (w 0x15a42a889088273 0x241c2ae89388bb3 0x155c484455d8bb2 0x15b444a45d9921e)))))) (q (q (q (q (q (w 0x6540ba499d90d2 0x1ede31a87b70546 0x712395c9bf0e55 0x8ec35b86e10072) (w 0x241201cc30f0632 0x123c24981c5896e 0x12c426089708477 0xc6624988c4861f)) (q (w 0xb42370c4931155 0x4f2555c1830302 0x91c108408f811e 0x2b362c0864e9593) (w 0xa9a09cc3550271 0xba42744adf8516 0x2b9624a8ac689d3 0x2972371c6350dc5))) (q (q (w 0x124c4474a5d891e 0x2bc624a87fe95df 0x10340088015076d 0x241a57bc3cd078e) (w 0x2bee043890f0ace 0xf3c018802d0131 0xd740da89fa95fb 0x2c2613587ce960f)) (q (w 0x175204cc0890131 0x27ac15145d58df2 0x7e00f819893d7 0x2c3614082e30745) (w 0x1863eb80611221 0xe1e0ff8203070d 0x2c3e0ff82030705 0x1bb435988350dc5)))) (q (q (q (w 0x63c3ad89730ec6 0x6ec14486350aaa 0x20d65dc82a28eb7 0x148a58ac4e71749) (w 0x148e2b681910786 0x90a591c3731765 0x2e9a594c4b10982 0x2e45444b3386e2)) (q (w 0x17ae2f58b329513 0x17a40e983e10a95 0xc0e18185d883a7 0x21ca2ecc0a30195) (w 0x124c4844b338926 0x243c2ad8908966b 0x1564466494b9296 0x144259cc8d3118a))) (q (q (w 0xe4a59dc45709e6 0x20c21a9c35304b2 0x9944a4405b80b6 0x17e24a4c3950722) (w 0x28c44364abd957a 0x2d1605786e29463 0x1192479c3b111e5 0xab2232c1cf05b2)) (q (w 0x123c48242ad835a 0x22141a7886a96a7 0x28fe3cf8a3e96ab 0x93c2a184430bd9) (w 0x1a743108ab10916 0x284c10845ed8d36 0x19b43378b4b0a8a 0x176c09086990c3e))))) (q (q (q (q (w 0xc74380469986da 0x2d6e0648aae9427 0x24b25aec49b1215 0x2d7e48584970e7a) (w 0x188434d82c70ca5 0x254c1df89d296d7 0x256c2a688cf1132 0x2afc5b88b7d125e)) (q (w 0x120c1ee84b70c9e 0x13b45e8893b16d6 0x2d744ab859910aa 0x125c485459996be) (w 0x16645afc92d12a7 0x257c48e88b5128e 0x2dae14182d28b33 0x1a723cac7950c99))) (q (q (w 0x120c5ee82c715ce 0x14cc23784ed1572 0x194c5ae895696ef 0x24744a9892d16ee) (w 0x16662cc895f116a 0x4400580150e31 0xd0c264868e92a7 0x2b2a205c2d30816)) (q (w 0x2c9440f495f8bba 0x1e844c8868b06aa 0x165c2cd85950cee 0x255c55f88cf12b6) (w 0xf745ed459b96ba 0x166e2cd863f128e 0xb6c4dc8aaf0e31 0x24ec5ed8be30526)))) (q (q (q (w 0x166c31986311132 0x256c5ae89570dbe 0x24742cc8855096e 0x12ac1c24599916a) (w 0x24bc38c83c9079a 0x11bc4f28bdb17c6 0x22d448e86df10aa 0xd5450943c98b32)) (q (w 0x12d44a945998292 0x24741e484eb09ca 0x134c28543c996be 0x6d60da83d489a7) (w 0x14dc0c385130a55 0x796375876b03ca 0xf9a039c41900e5 0xf56242848709fe))) (q (q (w 0x10662d385670bf1 0x2ec0da88a90585 0x2f52289c2890166 0xcac02a459b8c86) (w 0xd9655288c306ca 0x19de0c181850c51 0x1c660ac81490f79 0x1c6440781470f89)) (q (w 0x14e02982d4828f 0x240a3c3c4e70f0d 0x207e49187bd8936 0x194507823303d5) (w 0x1d745984233831e 0x22d622186069153 0x2752461c86f03d1 0x441f348cf86c2))))))) (q (q (q (q (q (q (w 0x13ac5db49478872 0x256e27780ec92a7 0x1a02509c00501d9 0x151233ec67d0c1e) (w 0x2a22552c5e507ba 0x26cc4604a89864e 0x2abe1a789e90722 0x135e18f831309ad)) (q (w 0x21f2565c4b514e9 0x2a7c524487d864a 0xbfc1a04a9f835a 0xeec24141198232) (w 0x2d9c38d42ff8772 0x40618d810096bb 0x197e32f865d01f5 0x268a5afc2690671))) (q (q (w 0xdc43a49a382b2 0x2dde18e838e96cf 0x1a2a1c5c74b0715 0x18ac32d86370e82) (w 0x60400787648e83 0x1d3c271474b830a 0x1d3e2768bda89c7 0x10323b2c41d0819)) (q (w 0xd345084b8788ea 0x2e561f3848a9713 0x1a6c34e86210bc2 0x2e7e21c83e6973b) (w 0x17040c2817f14b1 0x2e1c1884a598a56 0x24009854b07ba 0xc460c28181001e)))) (q (q (q (w 0x16c15a80c70681 0x1d5c5a0880680b7 0x60c009834f06aa 0xd0c0c0800f0012) (w 0x5fc1008a589683 0xc9c3cb4a59830a 0x2e8611e82b6970f 0x2ba45b24ba39062)) (q (w 0x4c4f2848301da 0x19ca5b2c46f001e 0x83454b8677080a 0x171c41b4bab88de) (w 0x2eb624b8840906f 0x289629b8a250a69 0xa2437f8a290e09 0x2ec059812c9453))) (q (q (w 0x1b8c43e81b9062a 0x1acc1198a0f067a 0x63c42a883b0dda 0x6e614480650c6a) (w 0x8ce05c84b90fc1 0x11bc23d84b90195 0x1e741df84930ea2 0x218c2d381b90ec6)) (q (w 0x15945d68849096e 0xba439982df0eae 0x1e2c32982e50f06 0x3c00980090e6a) (w 0x2eac27286728373 0x1e762378677041a 0x193c55f84ed16c9 0x1f8425b879c8fc3))))) (q (q (q (q (w 0x21245e884930ea2 0x240dc878b175a 0x2a3a0dcc013001e 0x3b45cf87e182d2) (w 0x2a3a41dc4850906 0xe0c33681310eca 0x2dc44c48697090a 0x83410384ed0d3a)) (q (w 0xc341908ba08ecb 0x4c3a1817f0306 0x9fc42ac00f0012 0x1d944338b410cb6) (w 0x2eb44248b991062 0x4c0dc874304d2 0xc4213fc00f0012 0xf7413f88630976))) (q (q (w 0x193c2c0873315d2 0x2eb44248bd10e6a 0x9fe00780090026 0x81e1038c030bdd) (w 0x81c2f284bb0819 0x6040c2854b095a 0x169c42a8680840f 0x260c5cc88310c62)) (q (w 0x9a42e284190efa 0x3c00480130e86 0x152c10388630372 0x193c2c0873304fe) (w 0x6042f88bd10e6a 0x4c5d68849030a 0x1e2a0c2c00f0012 0x61442282078926)))) (q (q (q (w 0x61600780090026 0x5fc0c1820100b5 0x193a02dc831041a 0x17c402d82e70b16) (w 0xa7c28e81b9030a 0x196c4f685f880b7 0x9fe2d3854f0b8e 0x11bc188c4931089)) (q (w 0x3c004878b0cee 0x8cc153440d8026 0x19640a187ad0d66 0xb843ab8289081a) (w 0x18c45d688490ca6 0x1d0c5cc882d063a 0x3c00480130372 0x4c431805b0f06))) (q (q (w 0x2e8a02dc00f0012 0x60c186831d0642 0xd02119c17f001e 0x60c10082b70972) (w 0x21220c1c20d02fe 0x3e2100cbad0972 0x11bc55c820d819a 0x124c38f87510d8a)) (q (w 0x5c05c8153072a 0x9a40c187830402 0x29642c3873300ca 0x213411985f10f16) (w 0x6e43a1886300b6 0x212400780090026 0x1ba43024183975a 0xe543ab871f0376)))))) (q (q (q (q (q (w 0x5c065815316e2 0x12e400780090026 0x1e2c0c287590306 0x161c39982690a9a) (w 0x2eb442485f114b2 0x218c02d884d0466 0x2400981b90e86 0x1e741884017801e)) (q (w 0x2eb4424878b002e 0x3c0048013030a 0x5e5d68849096e 0x23e402dc49b0f15) (w 0x2a4a00bc0170307 0x5a0c2c40509ca 0x5e00780130012 0x6e613681590729))) (q (q (w 0x20ec221836d0d39 0x2c92100c4ed07ce 0x3a44da423389de 0x10362a587588623) (w 0x12b62ab85c70e81 0x204a25dc01705fd 0x19de25d84ef0292 0x102433b815d0485)) (q (w 0x19de00b83fd0806 0x1d3e00b83b90e9d 0x1d962438a1d01d9 0x78a3cec50101d9) (w 0xbfa418c289063a 0x125c53a48458a02 0xff4201874f0486 0x10323a7c0170812)))) (q (q (q (w 0x9a434885c50b8e 0x194c3b282c90e66 0x204c1aa8677077a 0x1324243874f0e8e) (w 0x5c1dc83bb0906 0x19de1f5851e881b 0xeec1dc8b210819 0x132417f440d802e)) (q (w 0x120c27782428d23 0x29d424380ed092e 0x100c1dc8409081a 0x103600b83bb07fa) (w 0x120c243895b0485 0x12dc121474f8932 0x10340c147658e8a 0x1cfe00b873e881b))) (q (q (w 0x1d92426c4b70e89 0x1d9632684990c56 0xee412184ef17b5 0x5c1fe84090806) (w 0x23e242ac35f1026 0x15e40c148678936 0x151412785ee92b7 0x13bc241424f8a92)) (q (w 0x11ec4df8b44936b 0x1e2c0328a0f0dce 0x27b63ab82890e66 0x1e0a3a7c74f11f1) (w 0x26d4121803713da 0x1d5c399835f1026 0xedc20481d10396 0x1cd423e83bb07fa))))) (q (q (q (q (w 0x100c343824f12b6 0x17c41de80170772 0x16043a749ed8366 0xff420483bb03ae) (w 0xee42018687049e 0x27b42f883bd002e 0x93c4ad85908e9f 0x5c1dc84030d0e)) (q (w 0x1d3c0e785f1077a 0x1034580874f157e 0x5c20183fd0812 0x103455f8b008e9f) (w 0x5c20183fd0812 0x26f4426850493db 0x120c24384c901d2 0x18dc32687911322))) (q (q (w 0x10241dd89ed11f2 0x1d3c2a585c50a9a 0x93c4ad87350c6a 0x5c1dc84030d0e) (w 0x90a39ac5f1077a 0x204c4da878b092e 0x102439a875706be 0x100c1dc83bb07fa)) (q (w 0x126447c4735802e 0x1cd43c18ae10e9f 0x100c1fe840d1602 0x1d5a426c0170812) (w 0x1cd43c1846510aa 0x2b842c8884d0686 0x93c4ad87350f06 0x2c041dc83bd0be2)))) (q (q (q (w 0xff42048403081a 0x26f2127c687002e 0x1d1424189910992 0x16463b284b70f22) (w 0xeec1dc8ae111f2 0x1024201840d1602 0x18fc2e3801707fa 0x93c3ac87330ab6)) (q (w 0xeec1dc85908e6b 0x5c1fe84090806 0x155c2c847658b8e 0x1cd4171865311f2) (w 0x103458083bb0772 0x5c1fe84090806 0x93c3ac863f0b8e 0x10345708b008b23))) (q (q (w 0x5c20483fd0806 0x100c2c882430e9e 0x164600b840907fa 0x1d9239ac7271449) (w 0x93c3ac863f0aae 0xff4201840914e6 0xba43294765802e 0x1d943f6840d1602)) (q (w 0x5c1fe84090806 0x1dac3dc8656909b 0xb0a42ac7110e2a 0x215241ec289107a) (w 0x6ec41e82ff0992 0x1d5c42687330ab6 0x1d6431f83bb0772 0x5c2c88783049e)))))))))) (q (q (q (w 0x100c3b287ed13da 0x93e00b840907fa 0x19642a589d90ca5 0x1a3c34687590b8a) (w 0xeec1dc83bd0b92 0xa243c14591802e 0x1c5432982e50582 0x121c06685910f72)) (q (w 0x103458083bb0772 0x27b43ab8643049e 0x5c20483fd0806 0x1a9a2c8c0170d22) (w 0x17c42a68563045e 0xef425d84c90a2e 0xff420183b70812 0x23e43a2824f002e))) (w 0x23e453984b70b22 0x102420183fd0b22 0x22f802e 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1823994134176776196),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,1335409),(15,10773348923201055662093),(17,1013429776952729733),(19,7674638256168252850309),(23,7674566192526900969608),(27,1026920227353051177),(28,2150187977402460415754767190777865),(29,7261835529744121302002566739337220),(31,108203214755541699262603271),(33,129659876868988179732037639),(37,1035923583082487951),(38,126457663250575),(41,7342659925882862485639),(42,1085473625552068770),(43,10920940922624901677063),(45,80273342496889),(48,136349106503689),(49,1491011),(57,9887945740058032709636),(62,56825896815999337094086789),(63,3456759802610970293228846919682433648594952196),(64,8191210140627843072015),(66,389300641935207681905832873525591345864708),(67,1080989261941514281),(71,67103020796430335752716433),(76,62870046294216368882516103),(78,140202431144134),(80,314474553079777614694311190581),(86,968373436358566035),(90,89767428043307229095829545),(107,86867257655319),(119,117658348609669),(122,17046683745),(125,309519165997544756919495245870),(128,4685909879623765975069),(129,1270082716897075218),(130,1396180759832092691),(131,77075699505508196780597405),(132,67103463518288104782012566),(134,981889732597473426),(137,1040449725516734599),(140,1135012671898615963),(144,9408924972108614082722),(149,703178656626871830444914221076),(150,262463237744553761983627837444),(151,886400735277397600362601693191),(154,62871189992352237745176712),(156,2576153250165031459983562205552660),(161,14020088513050473963580),(163,105563720646689),(165,108202698242201285109932073),(167,108505778346419773397311553),(170,105563586043937),(173,72845455265533976401526924),(176,869283245211238428),(186,419247152002633912475140212974032112369668),(187,8892344071652400947345),(188,7261734054629726838555180886933542),(189,262463237744594295481530769412),(190,224307217989731),(193,136349240836228),(194,1035951624051941510),(203,262460819671553603842240454660),(204,10773348923201055662084),(205,6004316231099598000573751083728900),(215,11363757363134139375652),(216,1026915284316102788),(218,2150098843603716459575852614696964),(220,1441214007528095761),(223,108203030288100962167349295),(225,262460819745340580137078677510),(226,16979329096),(233,1040455772629491847),(235,819750800968704134),(236,1035923583082487942),(237,1035927981128999046),(238,1035927981531652230),(240,71946858883413538964472055771764768809),(241,292173496603584993957834391574),(242,578519240697557083158538168222716399001638),(246,10920940906132697063460),(248,118211594215559),(254,1724914395572043808),(256,5172583969359257632172924967469190),(258,311994441502579288907440308268),(259,80273342496855),(261,93998336402091954315771942),(262,1261090910939283464),(263,14093884496543895789647),(264,102266259734690),(267,2150158270771006118243477641109550),(269,107598678058756990325727277),(270,89464532510091380156342280),(271,277331515939669825596911108140),(273,126034501461787381667758092),(274,105015844151461),(276,9408965505606718382214),(277,1085498367650955437),(278,828761849185280148),(279,7932757550916841758833),(281,123709488029855),(283,5152348602384162128301071193669767),(284,69520245219352135872135336),(285,2072663),(286,99515802632220),(289,1008926177124515936),(292,1144046262788145329),(301,14610298719827592028177),(311,277330607695589446404865884176),(313,15237582613718174720022),(314,4612208498110932295712),(319,38388006967746293205008432),(321,126457663250599),(322,1711437685778751596),(328,8191322758107861598354),(332,8523251547150365327510),(334,89464348029149190027550728),(337,1387141674136010772),(341,14130714927699797540944),(342,1062975421308903557),(350,1396149973036613654),(351,1022574140041488761575365337126),(354,9187442420738211446838),(377,11437512783995016241190),(379,104465954168995),(380,1013428127752511638),(381,124826092160020613624643610),(383,8191322731717166416004),(385,131956831363177),(387,124258908332187),(388,14020088513050473570349),(389,9408708773487305965734),(391,139102046715944),(392,4503227301542266204636248473313425),(395,1711436585662636061),(396,12885614656),(401,419247152002633912475140212972383449022470),(406,72846082535910472508784797),(407,851279847053607069),(408,14429511775),(410,89464975227449398050234376),(411,1148555359033999519),(412,314474553079777614144354091056),(414,11363716799950899028004),(420,14905541226988472623148),(425,11806488200064071442464),(429,7261652348470038079608838326902822),(433,869299743725289634),(434,596755108134178589692453453983),(435,1148524020670759074),(437,7932969247590541836447),(439,108203214782563847118823494),(444,1148522919883980959),(450,1026940575633998021),(451,1144019320927789214),(453,4237311749343512328257711196668428412822863916),(462,38387195256937462955900969),(466,77077323003645814291841183),(467,1445725307763851324),(470,13134550210372281212969),(471,125356473065513),(472,13208440776058102145091),(473,111225344864159681416273961),(474,1121500773102297223),(475,887298196832829572),(476,896305396087570564),(477,950348591616016516),(480,107599010100150317097787465),(482,1459208065542299652),(484,7181353014),(487,125358017388676),(489,108203214796074095909396553),(490,8486470663285670854790),(493,12027664488512367419398),(498,117661570228358),(499,126457663250566),(500,126458200121478),(503,136905372393641),(507,140202162643094),(508,15436906723),(510,923326993851793540),(512,1441221704109391903),(513,932334193106534532),(515,11806425149670295044137),(516,986377388634980484),(517,945851176566060885467527635054),(518,7932757550916841644097),(520,114861087508177387602452557),(522,257522057164172478927826354196),(523,85836574302007384460206100),(524,111225787599531549271654441),(527,1085498367650930864),(531,1044962122310688903),(534,933445177517486532621052477519),(535,13577312604388730724400),(539,1855518784765689888),(557,1080987069898653895),(562,1040435979809628329),(565,75264081708555524902273188),(566,1787978535861379090),(576,14093884489946423025695),(590,140204713017532),(591,15385147559110341443610),(598,4686036011203685048382),(607,1135039063399170237),(613,119688342092277903713206338),(615,38388006967746293205024816),(616,1711436585663037531),(617,12986944721041146249247),(618,108203214782563847118413862),(619,21104029996757999467943174895263260718),(622,855784546662424726),(625,2150173131189928875084353894891550),(628,136904701386921),(644,14093884498193834369118),(649,540419908648873741938555603450339256508437),(651,4686036011203080994878),(653,1080969466973855761),(657,107598678045244540498288645),(658,107599010140684363212816420),(659,128106796458149),(670,111225344864159680946511889),(686,126459139006569),(687,14093884498193834369086),(695,1441221704109490207),(710,1117020816129425449),(713,11806479219254303899693),(716,314474553411877577905983103007),(717,1396185707164639263),(718,11806479210458210877493),(719,13909408048608418078797),(720,63477898215840277688793395428265082942),(721,14020097521899197530172),(724,255035295425001063863829135382),(725,123708883837075),(729,2150098845719631791801134055735300),(734,13208440776058035019846),(736,1135039063399170220),(737,1135037413527748780),(740,14093884491596093440062),(742,11474167580812160262173),(744,108203399286036679835312166),(745,2109625634075198725154377962881032),(746,277332120402588641210264829996),(747,13503584177088541343790),(748,810733704968315012),(751,8892375605650314879142),(757,1148541613930717359),(758,77077876437505318000713878),(759,1144046262788145326),(762,1607853794032132156),(763,292173496529775496914805170198),(767,9408956494009484279928),(768,846777897163571333),(769,76171219038349435975893196),(770,10920940906132697063462),(774,8377402724799867251619418779992086),(782,9408924972659376775344),(787,1693419988264484965),(800,14093884498192089202719),(802,126456051982423),(808,136904768413877),(811,945894393560867997995703713830),(815,37783470270965980770877486),(817,8412679160296561352741),(818,7261870196599025378302320429162534),(819,77078282130749907755303060),(820,8486502191235264528518),(821,1026940575902449812),(824,1017933926738911410),(825,1144052860663316666),(827,7220825053633943386428761229041735),(830,208915598770236),(834,1148557008301383839),(836,440756830163169145189180882972),(839,1720444884026638398),(844,77077913376038257987870882),(848,1751936540138848260),(849,1396185707164516383),(850,1787965337157812228),(852,1751958533056086060),(853,1080995317645164735),(854,7748447747163028619411),(855,15385147571202888736788),(856,3514653),(857,3547445),(858,76171219038349435975631020),(859,1769972931565568044),(860,3318029),(861,2941239),(862,3481873),(863,3547409),(866,3449113),(867,10367538570177045381128),(868,3514649),(869,3547417),(870,15301640289),(871,3318043),(872,3416349),(873,262470492037476332793191841836),(874,3547421),(875,3383583),(876,314474553079777614144353992736),(878,3252517),(879,122060220588179),(880,12214526006),(881,11363649242107862130708),(884,3449129),(885,3481897),(886,3547433),(887,14499618272979467206722),(888,2271899778577775274351287710793772),(889,1783483730447679532),(890,126035018231867610875183154),(891,1819512527466643500),(892,1842030525603495980),(893,136353804632183),(894,1148548761762848927),(896,309521886338974364513270726688),(897,1391681012522451004),(900,11363649245956354228265),(901,2548009),(903,3137847),(906,3547447),(907,9408852905719624155286),(908,86871082803233),(914,3547457),(915,3252551),(917,126034501659974902867107860),(918,3318087),(922,65970200685651656059639037635917889608),(923,8523395679379461947524),(924,11437661434118532382758),(925,122060489285782),(926,140202833797270),(927,657599221734449224),(928,4686036011203483729982),(929,864771401797632064),(930,1134987379439861884),(931,1143994578694602878),(932,122060489285767),(933,127558852722851),(934,1080944183911415920),(935,1116972980930379873),(936,963850593599782998),(938,3514721),(939,819735405523927094),(940,1035908187637710950),(941,3984960646211910934569),(942,3416421),(943,3449189),(944,3481957),(948,3449191),(949,3481959),(951,93091014645392451370721300),(952,11806488233050628382752),(954,1008886589873487968),(956,2576123542324171682469133957726216),(959,2393604140929220610521119093817382),(960,3481969),(963,9408965501208470495415),(964,1040455223410417811),(965,80273342496840),(966,11437553330685045162015),(967,299617157098853693286259228704),(970,1715937986401435752),(971,4612194980714644938793),(974,77077249216663469924958342),(975,126034354072493372836585513),(977,10920927395334150496294),(978,1134992872366907445),(981,1927609364018274324),(983,3137845),(984,111225787599526599590420497),(987,51177428023221085793878941840464576518),(989,702640711069343772),(990,14362288214),(991,419247152002633912475140212974033521770502),(995,262474118335261271873208705030),(996,68915560935102388437680265),(1001,14020088509751603241019),(1002,1080943079768596521),(1004,9298239956233342033961),(1007,126458266828947),(1008,1013428127618572447),(1013,11437553318590417379350),(1014,1117012568181407864),(1021,8560329705973257527431),(1026,2576158207669025284389225705693222),(1032,9408663734191356371094),(1033,711649014467035166),(1039,16644751446),(1040,76773578771606326192816276),(1045,77078319244940828349309135),(1047,8892199938873548357792),(1048,309520675531379683284700364822),(1049,4464580473187998277652),(1050,1607818055877165076),(1051,38387564200849226951163935),(1052,1148522920622260288),(1053,4665511348960878653057223539966086),(1055,314473344264642967556929617951),(1057,13208364209366676987945),(1058,77076953830054865602134148),(1059,15302303891),(1061,118210788761747),(1063,13134545706772720951337),(1064,11363487112520941248532),(1065,136904701288617),(1067,421971238626495623837783361260723659489286),(1068,1823994134915096582),(1070,11474446838078146199614),(1072,126455112474729),(1074,8301962686854803464244),(1075,1116972980930379849),(1079,2150190453584585897409895756611588),(1080,1148541615004549255),(1086,93091900318791571029205033),(1094,108202919607636518030991401),(1101,1013424278723928224),(1107,1121496924677243037),(1108,126034796825896133352792132),(1114,8892393607403165769904),(1115,869298644079460514),(1120,1396180210076278806),(1121,3300654586388159899674493626128887333768986628),(1127,115457101795695841719476255),(1128,1148522920622260386),(1134,77075810226508334890238102),(1136,299617157098853693286393544736),(1138,11275083816),(1140,11275280424),(1141,99516138307731),(1142,8855473082259450224692),(1143,76773873924016205959708820),(1144,100617462030469),(1145,13208949690512576405571),(1146,1026907584580100126),(1148,1116972980930379896),(1149,16644374568),(1150,125352446664809),(1152,810733703222796349),(1158,9408924967160811716770),(1167,6789217068525882196125),(1175,68009825913684786888851607),(1182,111225344855152482161532969),(1187,1035947775090065607),(1188,1000352269977598010409483690016),(1189,131956831232041),(1193,1013428127551193233),(1194,1135026966690889852),(1196,1035947774888738918),(1198,140203706310878),(1199,8892375605650516467910),(1200,981897982156111924),(1207,11806208974138932191261),(1208,981897982156013608),(1209,107598678076772488547999780),(1210,6936804533563372576901),(1211,631424986201115371362553618484),(1212,14093884498192558907423),(1213,1148536116574019782),(1214,7261870196598804012851693875413014),(1215,3383607),(1216,11474446839726003904543),(1217,3416445),(1218,1711436585125814325),(1219,11437445230550093045801),(1220,140203706269907),(1221,11437535333329435811862),(1222,115463853326544816277217311),(1223,114852565098911132782436397),(1224,3383679),(1225,3137917),(1226,3121521),(1227,309521886338996907253506572368),(1228,11363716799950764785693),(1229,9297884160865784561694),(1230,8412526037910505988148),(1231,9150310206077084893214),(1232,3121473),(1233,1441187618913329169),(1234,6641503475754548494366),(1235,114859316620752905803571236),(1236,2548021),(1237,3137895),(1238,6198808639032118452264),(1239,14093884496543291547703),(1240,3137857),(1241,2629943),(1243,103366442524819),(1244,896315842521899142),(1245,819741998432395327),(1246,14093884498194371297374),(1247,3416373),(1248,101167217795220),(1249,279804976653788186213557207060),(1250,3449209),(1251,16643981409),(1252,860288145685758111),(1253,1148555358832812231),(1254,3383655),(1255,111225344837137533896097839),(1256,8264965591174996852832),(1257,309519165813126866773551358005),(1258,115457101795695841719599151),(1259,824248351939559476),(1261,38388006751549868504039456),(1262,563017027187785757),(1263,38388007003783337568174140),(1264,37783433390961692521037844),(1265,76775645027646455489609894),(1266,14899929238),(1267,14362091606),(1268,38388006981236198748946464),(1269,1337602078234935316),(1271,38388006967726499579748405),(1272,1445724208050896956),(1273,140204713033950),(1274,1121496924677243028),(1275,828762948898160788),(1276,11806488200064608370720),(1277,11437512784544503603238),(1278,11437553318590417379366),(1279,136904567095465),(1280,7708197100478817968404084491591748),(1281,89464680070542517336350758),(1282,15348222528170928521238),(1283,1711437685778710588),(1284,14093884494345342009395),(1285,60150848751903525773131908),(1286,8855464076159572877366),(1288,287221736446443471758726266900),(1289,819742003734659205),(1290,13245334264205454065726),(1291,1148555905367113890),(1292,11843372712352948256828),(1293,37783433354935644281241632),(1294,16711606441),(1295,963857187447693335),(1296,1080989263283986504),(1297,14020088513050675093573),(1298,59489565169092874325779411905010057288),(1299,846777897297813668),(1300,93393320049403090404974596),(1301,89464348029142593159110664),(1302,1121502422502916148),(1303,11437445232199360462895),(1304,8301791526421677801502),(1305,9150666049822886010953),(1306,8523395679382683246727),(1307,1121499673590669445),(1308,11437553318590417354790),(1309,1121499673590669476),(1310,1121500773102297238),(1311,2109620683221846651329439890481184),(1312,14020088513050138124341),(1313,11437373174605322436639),(1314,11437512780696078565398),(1315,108203214755541699263078479),(1316,1044961022799282309),(1317,1711436585662644275),(1318,8781695141208258961583),(1319,137454121574547),(1320,1711436586065731685),(1321,7084252354570109820981),(1322,1396151622304055327),(1323,123709487833238),(1325,139653077254172),(1326,1835095),(1327,15034138720),(1328,14430011540),(1329,1441220604597764125),(1330,14093884498192089227295),(1331,15385147566807795408932),(1332,11437445230550092947487),(1333,10920981438529343397926),(1334,14093884496544566927454),(1335,2576175540341064627155384631164976),(1336,8855193845888011018268),(1337,1008926177124515961),(1339,13872514559911377379369),(1340,1013428127752904902),(1341,1008892084880941089),(1342,118210789040275),(1343,14430027926),(1344,9408965501208202059959),(1345,9664012297),(1346,1148544913472381135),(1347,1144046262788087982),(1348,11363757365882650009629),(1349,14093884498192089145375),(1350,1085491220154278048),(1351,1013428127618302111),(1352,1085491219684516000),(1354,136905372786872),(1355,126458737123534),(1356,126451958226985),(1357,107603142224867673168977988),(1358,314474553190503138225203839024),(1359,8560320675683117465733),(1360,1148541614467629206),(1361,869295893890195517),(1362,9408884439714182652111),(1363,8523224525002509566087),(1364,1130533264211607716),(1365,101167352012950),(1366,9298023808193663434908),(1367,38388006751549868503990294),(1368,1130507972356915350),(1369,828762948898250902),(1370,1085498366040080493),(1371,108203214782563847118823462),(1372,1148541614467727510),(1373,828762946816958503),(1374,7464558159129905195981896342634544),(1375,16711688375),(1376,1148524020133961878),(1377,111225344855152483302244369),(1378,6494006103054195196039),(1379,16643981399),(1380,860289795288826018),(1381,123709689544776),(1382,16711999657),(1383,14093884498194169970750),(1384,9297978754048064987190),(1385,9408924967160610390178),(1386,9298194926832661831741),(1387,1134992872836702269),(1388,11438129865658947002390),(1389,131949516365865),(1390,14093426709),(1391,11363716799951167463444),(1392,16711688373),(1393,14093884496544566927422),(1394,2031703),(1395,131407076188294),(1396,131407277514886),(1397,13208332683068297371689),(1398,11806425149670160670752),(1399,12080308276),(1400,136349911539740),(1401,869298094457921700),(1402,1144034165945630846),(1403,125908712800453),(1404,886400735277397602011667947561),(1405,131956697014313),(1406,68916446482411162749247630),(1407,2031713),(1408,981897982156210240),(1409,11437535333329435811878),(1410,14093884496544365264951),(1411,93696437024583479422476329),(1412,8264789925497070297129),(1413,869299193969549462),(1414,8892199942722308972713),(1415,864796144030818462),(1416,11437512784544503578655),(1417,107599010140684363347304516),(1418,9408965510005369086171),(1419,14020097521898996146236),(1420,208915598835819),(1421,1711436585662644283),(1422,9150553421901131186296),(1423,14093884496544902029359),(1425,1148550410023739551),(1427,77077913330981370322133154),(1428,139103254986848),(1429,114859759342610675168288800),(1430,1711436585662685243),(1431,9408924972660920287408),(1432,107598678076773038438522948),(1433,11275001896),(1434,15435874391),(1435,108312969494662),(1436,1080990367291875392),(1437,1085491219147260063),(1438,10920940921525859852293),(1439,9297974246605583335548),(1441,118207567093831),(1443,11437512780695877238815),(1444,9298167939327006572692),(1445,8892375605650314944687),(1446,981902380337037398),(1447,1004420922859913246),(1448,1148548762098712766),(1449,15033098312),(1450,9371765736939972976680),(1451,314474553190503138225204027472),(1452,1035946125889290374),(1453,1031425481885761669),(1454,11843381719552337100862),(1455,314474553079777614144354091049),(1456,31133566412661804285370376),(1457,7708197100478817945883887129821220),(1459,8412679167448890220630),(1460,89464348038150891455676424),(1461,69520835582720337681768598),(1462,8892375604550803300525),(1463,4686035998005652668447),(1464,16711606453),(1465,15302434948),(1466,125358419640452),(1467,11806479192865823432752),(1468,1932061833804546056),(1469,38388006981236198614687776),(1470,16712081639),(1471,1400637077774827528),(1472,314474553190503136025979256880),(1473,52896666541324006669254792),(1474,815243901531111464),(1475,4612194980714175078429),(1476,2352920464364617543399433895665684),(1477,1035925232349929606),(1478,13245334269154263154750),(1479,8449437547608159789189),(1480,118210789040263),(1481,107598678099293235598630948),(1482,69521425950599287017750662),(1483,3088695),(1484,4612194980714980483113),(1485,9187528000683587739782),(1486,631422266302677912840251293830),(1487,126457864577158),(1490,1148555360108077278),(1491,1148548761964372158),(1492,1148550411231813822),(1495,1873563973359403112),(1496,1148548761964232863),(1497,1148550410023714975),(1500,2924853),(1502,118211594543254),(1503,11437512784544503603231),(1504,14094540948),(1505,1148544913002610895),(1508,108207678930658481849253958),(1509,14093884498192558989367),(1510,11363757332347545362452),(1512,16711999717),(1515,1013431975908991121),(1517,14899929286),(1518,122060220809351),(1520,999917328669073543),(1521,14899929223),(1522,1148541613997547665),(1527,16712081577),(1528,9408965509455546138830),(1529,1148550411030487230),(1530,138003609215111),(1531,1441187619047702557),(1532,1441220604597878813),(1536,11806488200064943972400),(1538,127008694264015)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742611,get4 s2742611 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742611 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb7c17f879d090d 0x1d1c1dd83b90ca6 0x100c2068b01045e 0x93e00b83fd0812) (w 0x29ca1dec4ed0905 0x100c117874709da 0x23e400b840907fa 0xeec1dc8483049e)) (q (w 0x124c39f422f802e 0xff4201822f169a 0x23e2127c0170812 0x13ac5ee43fd8922) (w 0x10362728bdc8813 0xf7431484a90029 0x11cc18344bb8a32 0xdc41a0459191d6))) (q (q (w 0x19e21b8c2fd03fe 0x8761948263043a 0x169c52889950bf5 0x2b04027830a8653) (w 0x19f22fdc29305ae 0x2bb2348c71d1306 0x54c33e86a79342 0x149c23d47338642)) (q (w 0x292c38445279782 0x269a384c9bf1306 0x257a39fc9bf1306 0x124c48a476587ba) (w 0x1e760dd8a448f07 0x2dda294c5b50a51 0x18640a1483d84d2 0x1d8435987a9054a)))) (q (q (q (w 0x18cc2d38b930ec6 0xd4019847a854b 0x12d44a3403388de 0x2bda01ac5110956) (w 0x1cdc24384a10882 0x111c244444188de 0x1945b444a18886 0x215624d8914909b)) (q (w 0x256e26184b30015 0x48a4afc3dd14f1 0xa8a054c0a30152 0x43a4cac0b9064e) (w 0x15d40f6410f894a 0x15d630c89f0894b 0x55e19081570729 0x2bda39dc4e50e75))) (q (q (w 0x160c32749a789f2 0x54c05c8a10936b 0xc84319834f0512 0xb1c29f8aa093b3) (w 0x27b6276869b0d2e 0x2ba4507c2c70d39 0x18845fa8ab9077a 0x194c27689ed148b)) (q (w 0x194c2768a4493db 0x1a6c16389e4948b 0x193c2768653148a 0xfec20284c6948b) (w 0x296620e89609497 0x133a539c34f0671 0x157a53ac27f1546 0xc341a186791326))))) (q (q (q (q (w 0x29d412b83ab0752 0xea632d86310b4e 0xeae22f845912c1 0x28e233cc70f0f19) (w 0x18fc0dd855b09aa 0x2e3442144d58b8e 0x6ec44b478d8c7e 0xd544f44a7583d2)) (q (w 0x25e44c98a5094f3 0xc8453c4a938cb6 0x2a8e25a89609543 0x152a580c14f0b79) (w 0x2bbc448495d92ba 0x2bbe12982109123 0x2c861cc843d0a21 0x1bbc265866114d9))) (q (q (w 0x1bca265c7310e4e 0x2c0c3c646618e6a 0x1db438a81bb0c86 0x125c44747279086) (w 0x1e3627f80ec8e6b 0x1cdc07380e105fd 0x1cde00280ca85ff 0x2ef43ef83e70cd6)) (q (w 0x2dd2581c46f090e 0x1da43324b258bb2 0x3a417546658e2a 0x115c22e89608ed3) (w 0x2d1613381e89683 0x228439a84b71125 0x2da60b38a8e96cb 0x10242418b9f0a21)))) (q (q (q (w 0x12f44b04b7789d6 0x2e360b584af12a6 0x1f944808a1914c5 0x228c32d84b91433) (w 0x9a42c582eb13da 0x18c444485f103be 0x2e865b288950b4e 0x1c9453184b90fc9)) (q (w 0x2d943d8826d0f0a 0x2c4406689a49747 0x25fc276897715b2 0x186432c871b1146) (w 0x11f450c8a6304fe 0x1f9432385a70c62 0xe2c0a149779202 0x1d744c183d30782))) (q (q (w 0x18c438d871d139a 0xeaa1c5c5150b4e 0x228c5f283370cda 0x25bc1a1834f1016) (w 0x99412f838b0722 0x1f94480815312ee 0x191c5d187c1171a 0x28742c08887112e)) (q (w 0x22644458ba110d2 0x193c44a888916ca 0x11345eb87c0866f 0x202c1d9853d09de) (w 0xce439083550f02 0x9a43f2890114c6 0x1da40b180808673 0x132435f880b012a)))))) (q (q (q (q (q (w 0x29bc3c2834306aa 0x564229853d0db2 0x18fc19c8b8d0f82 0x9a452288a311da) (w 0x161c43482eb00ca 0xcdc5e8864f112e 0x2064448b650be2 0xcde54884bd10c9)) (q (w 0xce65228bef05d5 0x18c432785831129 0x2da43e0438b96ca 0x21a439d82671682) (w 0x202c17080e914c6 0x1eb41aa88870e4a 0xe2c50389e916f6 0x12e43f2890102a6))) (q (q (w 0x20444e83391146 0x2582040cb651112 0x29842378421177a 0x50406a80f9015e) (w 0x1cec5a087e11016 0x1024003883a8673 0x12ac4b083cf09d6 0x193c2108b7d0b06)) (q (w 0x3e40578a6108de 0x202c0bb87c08717 0xe2c09f814102a2 0xcda0a8c339019a) (w 0x2a44551417782da 0x13b40bc43378956 0xd7c16188a30c36 0x225c3238a690376)))) (q (q (q (w 0x5a440580d516fa 0x27344bf83370732 0x5dc3f281510d82 0xb7c174886900ca) (w 0x29d20a8c081145a 0x1e1444a86ed17a2 0x2d9432d85fd0652 0x144425583aa82ef)) (q (w 0x5e613587c102de 0x5de2b9806502ee 0x114c288816f0f81 0x5e454e4329889a) (w 0x2f4444a86310b4e 0x28b45b2817711da 0xca417488690ae6 0x10e452c4177913a))) (q (q (w 0x120c32983990a22 0x1a7434b89890cda 0x5dc329417989da 0x194c5498a2c8653) (w 0x13245b28bd1112a 0x202a19bc4ef1016 0x1324277880506be 0x223c44381bb02ee)) (q (w 0x17c431f8abf0ca6 0x5de43488970ab6 0x18845fa8ae90779 0xe64288433989da) (w 0x2fc4590869a8717 0x13b432786530672 0xeac20e84668783 0x179429f8511013a))))) (q (q (q (q (w 0xba434d858b0732 0x194c2a6833902a2 0x223c0bc84ed0c9e 0x2f444da83c0813b) (w 0x223a04ec179013a 0x15340bb889d02a2 0x2244329864f05d2 0x18241188aee82ef)) (q (w 0x223a0bcc2fd0c16 0x19dc1b743ab8936 0x1e843d389cd0ebe 0x1cd444943c18a2a) (w 0x227c448809d0843 0x119e1e8888c813b 0x1a2c3dc86650f69 0x3344f2453d8c86))) (q (q (w 0x2bc1df8a608a7f 0x26442658a248ae7 0x26740a844cb939a 0x2f442748a95111e) (w 0x228c39a889302ee 0xca20a8c89f013a 0x54444e888f066e 0x228c39a889302ee)) (q (w 0x276448889f013a 0x29424284a70c51 0x2ac31440a58146 0x29423d84a30882) (w 0x296003851908de 0xa12055c9470911 0x26244bd41518f2a 0xca621e843902ef)))) (q (q (q (w 0x24f219bc34f1609 0x116c5ed443d8b4e 0x139454b4441883a 0x26442d0445b880a) (w 0x277a253c5c7139a 0xcda2d0c62b0c6e 0x13f44f945fd9316 0x15dc3b246658bc2)) (q (w 0x57e0af83108cef 0xb42188c4df1525 0x145a26fc29b01c6 0x22a43be451786be) (w 0x18c42a987b10b4e 0x1cd61338b608d7f 0x192c04e8081111d 0x1084329864f0a9a))) (q (q (w 0x279405183b88103 0x227a04ecbdb17c6 0x1cda040c0810756 0x2aec32b43ab801a) (w 0x18ac2d144218b92 0x195e3368bf08b47 0x171c29e86170efd 0x17ba39bc647069e)) (q (w 0x89c56445ef84a6 0x2e43f8422785fa 0x1d9600e83c485fb 0x16ce06780d30b65) (w 0x34e06780d30d49 0xd1e1a883470d51 0xa4c15982c90d59 0x293412982d486a3))))))) (q (q (q (q (q (q (w 0x38c1f2425383a2 0x151c16a84430d4b 0x18a4182800d0a92 0x1aa628c829308e6) (w 0xc0435480c106a1 0x14642398629060e 0x30415b43078526 0x6a4295823106a3)) (q (w 0xa4c28c81d10422 0x17ba0e8c3070026 0xabc34a852b0b6e 0xb5416886290422) (w 0xa4c05180a704a6 0x152422183070026 0x29e28c81d10a8e 0x6a42958231056d))) (q (q (w 0x844352825288e7 0x151c22180a708e6 0x4c18381d10a92 0x29e1498519001a) (w 0x11c457b85290021 0x14416a83050c52 0x844149854307ca 0x1d2c28c8b4b16da)) (q (w 0x29241db41d18bba 0x19441fe43078a5a 0xc1c0d687510f16 0x29c0e8854903aa) (w 0xc1a0e8c74b0a32 0x15140ea83b9035a 0x1d2c05385190a8e 0x93e127874c876f)))) (q (q (q (w 0x14b21fec307035a 0x18a40d4847308f2 0xb54543869511a2 0x7542a4805104a6) (w 0x29c149851907fa 0xedc0e883b70e96 0x1e2c328886683a3 0x14640538307035a)) (q (w 0x194424d885e814f 0x1fea053c0a71082 0x744053825387c6 0x5c42d40a78a32) (w 0x16ec4688672802f 0x7461ff83050b7e 0xee2183cac71245 0x272416a805101be))) (q (q (w 0xede14981ad0352 0x207c053857915c9 0x2a1fec0a70af2 0xffe15684a3084a) (w 0x14bc26183b70215 0x12ec25483c703a2 0x38c475859105aa 0x11bc31483ff0772)) (q (w 0x15041fe83e307ba 0x15dc00b82930a32 0x74653e810b814e 0x12fa117c22f0e99) (w 0xab415b8683084a 0x1a4c2f741ad835a 0x122c2a582d5088e 0x6b20eac0eb03aa))))) (q (q (q (q (w 0x74411741ad8192 0x11bc31481d5035a 0x29c2bb82930a32 0x12543de410b8216) (w 0x746572881e835b 0x29e05385790216 0x2bca085c527056d 0x6a61b188b70352)) (q (w 0x2a9a0eac1490fb9 0x2374477422f81d6 0xeaa156c293045a 0xb56238847b0966) (w 0x12ac1dbc4b512e1 0x173c20884d687fb 0xffe32d843d0286 0x1b4a208c26702ad))) (q (q (w 0xe4434082350826 0x104e5958b2d072a 0xaf2212c16f12a5 0x18ac1af864d172e) (w 0xf9c243443d8c7a 0x185c5e4869e888f 0x12d43f644718cb2 0xe9c1c744738956)) (q (w 0x2ca21c7c34f0642 0x8840394479896e 0x8860648a9e80e7 0x1032251c66d0f0d) (w 0x13c4542440d88ea 0xca627e832888eb 0x2820d4c3690351 0x18cc43e40a193de)))) (q (q (q (w 0x5e6113817886d3 0x17520bbc4fd02ed 0xa2401d44a98b2e 0x12ee4e088208077) (w 0x213226bc6330e7d 0x18fc25345298ac2 0xab64e082ac894f 0xf022a0c6310e11)) (q (w 0x18cc2cc43c18aa6 0x80610083e88a87 0x2c521f4cb190825 0x234456944138cda) (w 0x285c12285468a8b 0x2c12745918c3e 0xa1607d82848b33 0x15ba2ddc1ff1559))) (q (q (w 0x2e522e7ca651362 0xb322eac00d01c6 0x29422f7c2d706c6 0xc9c4cc46738cb6) (w 0x6c20a46818c66 0xcf40f38a29003a 0x145414481bb016a 0x13b45ee401b831e)) (q (w 0x10562558aca803b 0x54c1a781fd066d 0x1a0e20e8a8e83fb 0x22fc4528b011161) (w 0x118c0ad4693917a 0x10c421989bc82b7 0x10ce25a89548863 0x298234ac4e509d6)))))) (q (q (q (q (q (w 0x3b400380a3079e 0x1a741fd8b770262 0x120c5ee8ae91736 0x161c27682bb1572) (w 0xbac237864f0b02 0xe2414f82bb0ca6 0x1aa65bc87068d4b 0x1f644a781bb14d5)) (q (w 0x250c4da8bd112ca 0xca428846ad831e 0x1a74194838a8e13 0x12d42558ae912aa) (w 0x2f6c5f1864f0ca6 0xe2e27686a511ae 0xadc0988b0f0681 0xca4311866f0a22))) (q (q (w 0x255434b869d0a4e 0x12d42558ae91372 0x2f6c4f28be30972 0x2b84276886308de) (w 0xe2c15d864f16ca 0xce434e438b917a 0x194c16383398d36 0x27941c584ed0c9e)) (q (w 0x1074288438b89da 0x1a9617c8826883b 0x249439fc4931225 0x1d3624989248e97) (w 0x78a3bec2891421 0x12e440087a502a6 0x1a5414489e5019a 0xd3c32182e71142)))) (q (q (q (w 0xba446b838b12da 0x220c32982e1117a 0x15b451546958e96 0x1cdc2d281e48eff) (w 0x171c0dd864304d2 0x35435241e58ab6 0x12ac21946a5819a 0x273426a894f12be)) (q (w 0x54c1c9871b12fe 0x249423784b91002 0xd3c34a82690e7e 0x2a4422d895489ab) (w 0x1d2c4b28b7d096a 0xe2c3a6473789aa 0x244c39b874b92da 0xf442868bda8e6f))) (q (q (w 0xaf4388876b0a72 0x253c4a181bb0a2a 0x15344b28b7d0b06 0x11bc352864f09aa) (w 0x190c1a78493124a 0x13563a586950e6e 0x244a29cc5c50c05 0x171c29e44d589aa)) (q (w 0x29ac38582bc8c07 0x1f8434180aa8d4b 0x1cec413899b09de 0x235c28380cd01aa) (w 0x109422d84328157 0x1c4437585290d5a 0x228414480ab0586 0x235c249892515c2))))) (q (q (q (q (w 0x6ec323853309aa 0x2ec01d40ab8d2a 0x1bac38689bf0dc6 0x2d9201dc7110ed6) (w 0xec16146ad95c2 0x2ae05589128e17 0x1cde05c84b91001 0xbfc3f084ab0045)) (q (w 0x25b42cd882709de 0x1f6424989250716 0x1c144bf86eb03d6 0x2df439b86e30dfe) (w 0x250c144856d031e 0x235c4318bd10d5a 0x194055894f09aa 0x2282055c6951226))) (q (q (w 0x2ac45e8b710e6e 0x1ab655f88d689ab 0x2c0c3b780cd0d51 0x250c48980651002) (w 0x2dc422d84b91142 0x1a544b284d516fa 0x249411988270292 0x22f435689130926)) (q (w 0x2cfc4fa44d58156 0x2d940c38847046e 0x1c7c374877f03d6 0x209c26a82690802) (w 0x24941c5823312da 0x250c2b686ad0926 0x19405588bd03be 0x22f211bc6951226)))) (q (q (q (w 0x10ca26ac0ab16e2 0x2e407c80cd177a 0x1b1425c88010956 0x209c0a484010e3e) (w 0xe2c237823312da 0x1354450873f124a 0x1ab4134891300ca 0x2ae34a80ab117a)) (q (w 0x8dc05589b512c9 0x8de1e68a608157 0x1e4438a89cd12f9 0x126c489438b8f36) (w 0x19b427d869a8867 0x1a5614982d089ab 0xe52356c35f1621 0x98418f85b10d22))) (q (q (w 0x16c410d85a28d23 0x55a39bc9830eba 0x6dc29b415784da 0x1c07645cb8b96) (w 0x11bc04e8b748e7f 0xa60148a608e97 0x1a62040c0811121 0x11c0ee46998aee)) (q (w 0x195e2028656808f 0x2a32026c4450099 0x22dc040444589e2 0x98c03782228e9b) (w 0x1d742d8821b0316 0x1034204801080df 0x14642bb8b6c8317 0x88e24b89128437)))))))) (q (q (q (q (q (q (q (w 0x842131c5db0df9 0x124c48343018602 0x125448144099232 0x15de3338080881b) (w 0x9ba333cae10101 0x2fc127426f80be 0x6ec38546fd818a 0x2c1c179826e8e17)) (q (w 0x6c0f385950432 0x1d6c1ce80b50076 0xa2431f818f0aaa 0x241c00dc6350376) (w 0x79e2be85831212 0x2d3c06683f7152d 0x79c5a382c3122a 0xa2432381bb0076))) (q (q (w 0x22ac4848873120e 0x2afc5be85890b06 0x199c1c489030c9e 0x1924385403b921e) (w 0x2424483887301b6 0x2df44da8bef0076 0xee333890f0512 0xec0f3cabf1155)) (q (w 0x86612581dc8077 0x9be40a89810b35 0x2e434080d50d51 0x5bc3f788151506) (w 0xa2409f816d02d2 0xa24323870a85e7 0x166c3878978873b 0xb5e16b80808afb)))) (q (q (q (w 0x1c2e07580e3049d 0x168a2a2c4ed0a89 0x18bc19385a38f2a 0x1e1659380808eb7) (w 0x230a3c3ca910829 0x87418b82570162 0x1bb44c1860701f2 0x1e6c3c985a50d96)) (q (w 0x2184541864d02a2 0x18ac48588db10e6 0x196c48486390f96 0x15342d2875a843b) (w 0x23c430486070102 0x6448a821d0502 0x1e2c10084430c72 0x1b7c5ed80cd1212))) (q (q (w 0x115c2758bbd12be 0x12dc489818b082a 0x1fbc0b7813f08de 0x103425a878702da) (w 0x804241418b921e 0xd641b086d28403 0x1e1e24a8916843b 0xe8c58681211715)) (q (w 0x22bc24b88aa8243 0x1e9611d89e68f2b 0x2312084c4fb0211 0x186452044fb892e) (w 0x1ed605589348f63 0x22ba3e0c497115d 0x26543f384970972 0x63c29087630d66))))) (q (q (q (q (w 0x18c42d385670102 0x1ccc3f3476390d6 0x22c42d3886b0972 0xb944528497115e) (w 0x298a3b1c8b10ec6 0x2b443f381431342 0x9a424b88af0972 0x2f4445882e5114a)) (q (w 0x1f9a3ecc67510d6 0x22c40408b870972 0x1d8c30b87d90f82 0x2f4445c8acd10d6) (w 0x12dc3e047639156 0x1d8e3b188bd1156 0x5de2f283dd02ed 0xa9a3b1c7630ca5))) (q (q (w 0x2ccc43a47b18f62 0x1f6624988748f83 0xff23f0cb710ec5 0x124c43a846f12be) (w 0x1e5c48347e590e6 0x1fee3f78081064e 0x20163fa8b990fd1 0x1efc3e389d51289)) (q (w 0x33401e881b0e7a 0x3e411986150c32 0x246442882a714d6 0x26444df86e90d8a) (w 0x1c6c38e871f0926 0x54c473893b14c6 0x1943198b9904d2 0x232a01ec3270172)))) (q (q (q (w 0x2014193803d0f2e 0x14cc3f287fb157e 0x12e4566876317a2 0x2aa01ec7e10102) (w 0xf601e86e9896e 0x1ff43d686b31329 0x1efe18e84b9140e 0x1efa3e3c4931241)) (q (w 0x21fc49f818f0c6a 0x193c4f687c68f7f 0x1efc4b347c7921e 0x2ac55f88d30f8e) (w 0xf45b88081096e 0xf63b18acd17a2 0x243c01e84971261 0x241c24689188f7f))) (q (q (w 0x123c49247c79732 0x1e9604087a50f8e 0x1e94462848d0589 0x1d8c16d82df0f7e) (w 0x123443a47a597a2 0x123656687a510e6 0xe4c501803903d5 0x63c38e86e715da)) (q (w 0x127201cc2690ace 0x270c395830d0b4a 0x1b3201cc5670072 0x574040831b1386) (w 0x127624b87ee83d7 0xb6c3df8bd103d6 0x2e424e41eb8ec6 0xb6c04081eb0e57)))))) (q (q (q (q (q (w 0x2ef418741eb8ec6 0x221408088090ed2 0x20456681eb0fc6 0x1234262846f05b6) (w 0xb7c27d876305be 0xe436641eb8ec6 0xe623e83c90e56 0x13ec01c8bc3061d)) (q (w 0x11bc262815503d6 0x1efc5668bd10a66 0x1d8c16d808105be 0x2e644894039891a) (w 0x239427d8497120e 0xb7c16d80810072 0x2f4456687630f7e 0xdc04040398ca6))) (q (q (w 0x40608087ee83d7 0x240a187c4971029 0x48a246c497091e 0x15cc51f472b821e) (w 0x9a404085671386 0x1da626287f28ae7 0x1e9616f88c902a6 0x24d411d8573122d)) (q (w 0x1da22b9c0811732 0x24d43d285730636 0xb7c04088c91732 0x24a443b865305b6) (w 0x1d8c01e87bf0072 0x2a01ccbd1159a 0x4e201ec4bd095e 0x2df401c41398292)))) (q (q (q (w 0x15ce32880808073 0x1eaa20cc2690831 0x170a328c0f90d92 0xa5c1a842318462) (w 0x170e3c1892686a3 0x63c3718bb90a49 0x12ac4af866a8a4b 0x2ef43c68bda8ec7)) (q (w 0x260c500476987ba 0x1e362d386310eba 0x18d42d3832716c5 0x12ac25a8af48f4b) (w 0x11bc07a893712be 0xc745e645c38b86 0x132430789ae8f7f 0xbfe28082fe8f8f))) (q (q (w 0x1faa3f0c34d03c5 0x1324066868f0e1e 0x1a3e1a78483090e 0x782387c5e5174d) (w 0x10e44ae41e18512 0x13fc5ed47e58bca 0xe0409d47eb87ba 0x2cf40da413b811a)) (q (w 0xe0606d8a1e836b 0x21e43fa8321080d 0x1ecc39289830ce6 0xc840fe44078f72) (w 0xcdc20387fd0ff7 0x232a203c65b069e 0x203c46988c70622 0x1cce2d387328623))))) (q (q (q (q (w 0x2d9a402c9ad1105 0x231a405ca5f091e 0x1fee32d87f10ff6 0x6d240fc319118d) (w 0x2c5c13486050626 0x1f8c3fa80870b26 0x18c3f787f90ffa 0x4145fc834f0576)) (q (w 0x1c9438a86ed1306 0x1fc2043c7b90f66 0x298a082c7ef0926 0x190c04341b584d2) (w 0x13b43a54087869e 0x2086249890e8b27 0x18c42d381530e01 0x21e45aa887f0fc6))) (q (q (w 0x2014436482790da 0x231c19087f0900b 0x209e40288269077 0x170c20383190ff5) (w 0x1ed401c85c50bca 0x5c23fdcbd10a0e 0x1444225808b0122 0x169c28d8a9c8117)) (q (w 0x232c46987c50c62 0xe3c5c087fc8123 0x2443ea84090c62 0x2f2a225c44d08b2) (w 0x146e188844d810e 0x112c04584c909e6 0xaec2e1865b104e 0x2f4428387b50072)))) (q (q (q (w 0xe0a426c3e10ff6 0x10fc0e9804f026e 0x43430f850f0fca 0x1c3c34b808b060a) (w 0xaec1f0884d10e2 0x1022045c7fb0072 0x1c744c1867b0c62 0x226c09f881f0722)) (q (w 0x16ec0eb87e50a96 0x188c32c82b7061a 0x11ec29383430c3e 0xaec23a870f0d2e) (w 0x193c28387b50072 0x93c06488530ff6 0x4365be8bd1108e 0x234c3e284530121))) (q (q (w 0xffc3f84091918a 0x1d744c187810ffa 0x18c438e8721071e 0x1f54204859713f2) (w 0x18c0488407089a 0x2a2c3ee40918576 0x21c557883b0642 0x2440b383110702)) (q (w 0x209c2258511027e 0xaec08685c30cb6 0x1ed45be88530072 0x193c2a68bd10a0e) (w 0x13cc28d85c2810f 0x22c04384c909e2 0x12ac5be88530072 0x12dc3da84b9096a))))))) (q (q (q (q (q (q (w 0x15345e888470a0e 0x442cc40878c9e 0x22c60280868117 0x12ac5be8bd1108e) (w 0x245a043cae1096a 0x239443b409196ce 0x232439987b4821b 0xebc49889290fe6)) (q (w 0x9cc3604137821a 0xdc54188c901f2 0xbc0578147021a 0x3b4002804516ea) (w 0x10ec22484ff02e6 0x2f6c06685c30992 0x11bc1ee8bbd1786 0x12c426080910116))) (q (q (w 0x21c42381370476 0xe415d885315c2 0xbe0408b7d17a2 0x1a5c4c486230215) (w 0x2dd427f8a12806f 0x11bc1ee8bbd17b6 0x2f44423808b1016 0x31c25984c316fa)) (q (w 0xe415d8087005e 0x22a017c08110a6 0x21e25e85ab095e 0x21e2045c0150115) (w 0x24657d887f0aca 0xbaa085c0c70101 0xaec32786530b02 0x4de017829f0072)))) (q (q (q (w 0x51e25884c10115 0x74e5be81738fd6 0x51a0ebc4970075 0x26a4371431182ee) (w 0x205443980b90b36 0xc442e184970fde 0xe4017828903a6 0x8ec4f384e916fa)) (q (w 0x20620e9c137098a 0x1bfc4bf859b02e6 0xc4405c85c30dc6 0x12dc48b88770fe6) (w 0xe414484e9098a 0x5ce5be802f0476 0x8ee3dc87150b35 0x4de0e98173026d))) (q (q (w 0x5ce5e884b71251 0x4dc0b98bd10d99 0x5ce01d88c4826f 0x12ac25a8af70709) (w 0x5c5ed89e5125e 0x74e237895f16fa 0x74c27284b50115 0xc465be846f12be)) (q (w 0x15e433187a51231 0x2484327854d0b02 0x1c143b08b7d0622 0xa2434086b30f5a) (w 0x19f2188c039005e 0x1acc3d683270b4e 0xa2409b87b50d02 0x24a21c0c039005e))))) (q (q (q (q (w 0x2df4498838117a2 0xc4609b87b50622 0x2df433e8bd11441 0xc9c35984970f5a) (w 0xe401782890d02 0xc4618881370446 0x1c002876912b5 0xe0623780390576)) (q (w 0x12721c1c1370445 0x44c18743858702 0xc3e237884b049e 0xf8c1dc80bf0939) (w 0x13dc2618010871f 0x93c2be85c31786 0x29fc425830f0bb2 0x1d2c5ba84c9071e))) (q (q (w 0x11bc01c802f053e 0xe0c5e88b7d002e 0x22a187c311070a 0x166c26185c302ee) (w 0x44c16a897f1032 0x14943ba86ff077e 0x24405780bf0dc6 0x2df45ba88771262)) (q (w 0x24a4237838109d2 0xa2414f89050fe6 0x4dc3da8039005e 0x15f42e1409197a2) (w 0x132427784ed0fba 0x24425c80bf83a6 0x4dc3da802f0072 0xbc05f80388123)))) (q (q (q (w 0x2fe09b87b50972 0x2bc4d787af1799 0xe043a58b750992 0xbc18e803908de) (w 0x232442485c30cb6 0x2e220e9c1370f6a 0xbfc05788190292 0x74c237838116ea)) (q (w 0x21243f988c9063a 0x18cc01c8289017e 0x24401781370f6a 0xe6188830f17a2) (w 0xe4048c4b90fe1 0xd3441840bf8622 0xb5624b891683a7 0xe601c8903017e))) (q (q (w 0x12e448240bf8926 0xc9c3f7848f05ff 0x2fc56688730f2e 0x241a017c039005e) (w 0x1fa2017c02f17a2 0x124c017430f8972 0x88c3da402f8072 0xbe09b802f0073)) (q (w 0xda45e685130de5 0x4de14482bb00c6 0xbc05f8b7d121d 0x2fe4e58bf0805f) (w 0x1fba111c4ed0671 0xb9c04043118972 0xce64c98b1685cf 0x17e439682150691)))))) (q (q (q (q (q (w 0x1e04512855f1726 0x1ea452389910ebe 0x19cc4cb87a10f4e 0x171c0a785150c7e) (w 0x85632d854f0b4e 0xda628a854f13a5 0xd542b789b10abd 0x11dc07084848703)) (q (w 0x1c543dc855e8707 0x20c21c2c59b06be 0x54c3dd438f869e 0xa241a78a10875f) (w 0x38407387428773 0x1e8422884ca87c3 0x169c2a78a51132e 0x196c28a863f0b8e))) (q (q (w 0x2a5a107c65b041e 0xf8e01785011646 0x27943a58be30e7d 0xf8c2c182bb105a) (w 0x13b424b887687c7 0xec3ec85f10076 0x124c01d43ff8be2 0x21aa203c8750be2)) (q (w 0xffc3278abf07c6 0xb9404043e3880e 0x75e2f881d687ff 0x102625b840790ee) (w 0x12ac25a8b3b12e1 0x10ee1c488091462 0x5b42578a91076d 0x1a0424987e310ea)))) (q (q (q (w 0x10ec2cd870d137e 0x20414484091106 0xec16f82e510d6 0x101c1f188850be2) (w 0xd45ed42df8ca6 0x21d42778035805e 0xede43981690926 0xf8e01784e70cad)) (q (w 0x20425b83851105 0xbc43d888515c2 0xedc40482df10fe 0x88a16fcabf10d6) (w 0x25fc43a8bbf0686 0x191c34086ff0926 0xa24439802f10f6 0x101c25c87e2880f))) (q (q (w 0xb9404084b71106 0x21ac16f86530c9e 0xb7e1db8809157e 0x19ca172c54f1625) (w 0x83e318820f1326 0x120216fc2df0219 0x110c4f9423b8476 0x2021dbc4fd12f6)) (q (w 0x140c04744078c02 0x102616f88fa811f 0x10ee5df89a91511 0x10fe04f802700d5) (w 0x1e4438a89910bf9 0x1126321834f0f36 0x1c6c43a833104e5 0x1f8c4028bf70b9e))))) (q (q (q (q (w 0xe3c0408b85018e 0xd7c321867501aa 0x21b2063c1490712 0x272063c0c70812) (w 0x21cc249887509da 0x20b432982eb0192 0x31c20488850576 0x13b45ee8b8484e7)) (q (w 0x20c443a808108de 0x9cc440863d092a 0xd3444280d50292 0x434063840910da) (w 0x9ce31986ae818f 0x202198c4f7152d 0x1014198438f947a 0xa5e14b80808663))) (q (q (w 0x202204c58310f1 0xcec040444b946e 0x69e0d380808677 0x2020cec19d0101) (w 0xad404042b18562 0xace1598080856b 0x20216dc2db0101 0xccc040432b8656)) (q (w 0xade15b80808667 0x20215cc2b90101 0xa7c065444d92ea 0x30e06180808197) (w 0x20205ec0bd0101 0x32404040c18182 0xabe15780808193 0x202171c2e30101)))) (q (q (q (w 0xb6404041a18342 0xa4e149808085b3 0x20214ac2950101 0xa7c17641a38346) (w 0xbae14f82ea85db 0x20219fc33f0101 0x28ec0404451944e 0xcbe197808088eb)) (q (w 0x202240c9f50101 0x8b4040449d9582 0x12be5598080845b 0x202056c0ad0101) (w 0x2c2c04044b18f92 0x132e4238080897b 0x202273c91f0101 0xed4040423d847a))) (q (q (w 0x13a65c78080876b 0x202278c9f70101 0x26e40404503914e 0x137626e80808a27) (w 0x20225dc4bb0101 0x20bc0404107820e 0x119623280808a37 0x202110c2210101)) (q (w 0x2dc4040436586ca 0x149e14f85d88a4b 0x2c922a5c9b70101 0x17ec0404579853e) (w 0x29e05380808b03 0x2020d4c1a90101 0xa7c1d542ad855a 0xeae5ad8080853f))))))))) (q (q (q (q (q (q (q (q (w 0x2022ccc5ef0101 0xd4404045ab8d2a 0x486090808086a3 0x20210dc21b0101) (w 0x136c10e4037806e 0x624151408189c2 0x39406f8750843b 0x12cc261808a8b77)) (q (w 0x12dc4f389168b87 0x1bac29489028bb3 0xd5c42b45ef8e0a 0xba42f788748bf7) (w 0xe24162802f1236 0x17f603289028bdf 0x2d3448184b505a9 0x9ac3e68165011e))) (q (q (w 0x1c1437585fd03d2 0xd0c26a80cd0ab6 0x17ec4938b47102e 0x17bc48e88df13f6) (w 0x25fc16180d101b2 0x6ec32382890dfe 0xbc48d82e910ea 0x5961ff8389058a)) (q (w 0xb56305841b0a61 0x2d340f485b504ae 0x160c5d9856100ca 0x13540b289210076) (w 0x61c33185fb124e 0x205c06880d90bde 0x27ec5a382c30686 0x1bfc382897f0dd6)))) (q (q (q (w 0xffc14488df123a 0xe2416281bb0c8e 0xbc48d82e910ea 0x3462da82d48077) (w 0x1fc424b84b9122d 0x1764492803b0d02 0xe2416283ff0512 0x596329803b9206)) (q (w 0x85a162c65b13b9 0x17e426882f1163e 0x1e4c4c185a3085a 0x26443a087990f02) (w 0x18dc326859f0f22 0xa1210bc65b0c56 0x1384271835906c2 0xa54314428589b6))) (q (q (w 0x9cc38e42d58cde 0xd341c942f195da 0xdc41d0825486b3 0x1742104c2090682) (w 0x13ac23942558c26 0xe4e0dd89da86e3 0x18cc4df89830f61 0x1acc3d6867c8837)) (q (w 0x10b618d86190d02 0xc9c32682730f25 0xc842d044d18172 0xc5c012819689ab) (w 0x169c4c18a670f1a 0x65e0dd843c804b 0x231218bcbbd08f1 0xbc46a843d8936))))) (q (q (q (q (w 0x1686276870889c7 0x10fa2e8c637119d 0xc6c0f145ef88c6 0xce42af45f98512) (w 0x14f43b582548673 0x27f42e385fb8e22 0x59449145fd869e 0x6ec2fd89868c03)) (q (w 0x5960b288c68bf7 0x180646387bd0c01 0x5d21b2c16906c9 0x6240c6861b0b96) (w 0x273a0bac2a3054e 0x49c07c425d84ba 0x14e02880528b97 0x3e2314c31d05e1))) (q (q (w 0x195e06d81bb0d8e 0x12f22ffc5ff0a21 0x6dc19144bd8e16 0x1eb429d86b3037a) (w 0x196c139867b0ece 0x6de19386330b8e 0x69e19d81a7056d 0x51a086c4b70219)) (q (w 0x31c01b41bd876e 0x202458782eb0682 0x12e4098830510d6 0xd45748229058e) (w 0xef4329873d0446 0x2214327801d09da 0x21dc441846f05be 0x23a4440810d11ca)))) (q (q (q (w 0x21fc3188408818f 0x20241aa838113d2 0x54c557886b0466 0x220c436802f10f6) (w 0x11bc24280cd018e 0x21dc25c88050fc6 0x23a444082df11ca 0x13ac1fe40c7821a)) (q (w 0x193c4728877018e 0x31e3e088e91102 0x3761a680dd0bf1 0x2af2020c0410385) (w 0x16b413283790cb2 0x116a086c213131e 0x1c50941c3805e 0x1fb401789588427))) (q (q (w 0xc1627287ec85bf 0xc8e0028213088d 0x376324814501b9 0x27344c8825515c5) (w 0x29dc06341458b8e 0x14d412f804084ab 0x21bc09740418a6e 0xa2c146818d02ea)) (q (w 0xa9c15186150c36 0x2624242412f8ac2 0x5d632984ed058e 0x5d416384a10d55) (w 0x11aa0bac02f0ca6 0xaac345418d8346 0x1260248a7e8557 0x12f20fdc1fb018d)))))) (q (q (q (q (q (w 0x68c06341a98352 0xd0635d814a8347 0x6ec1d981450ef5 0xaca1d9c5c7069e) (w 0xbc48443fd8c46 0x111e4ff80c68813 0x156c28489ab1119 0x260c33d445b8b8e)) (q (w 0x12d416f446b8c66 0x63c4f5877e85bf 0x12f62db86068943 0x90a29ac627120d) (w 0x12a227cc4ff09f2 0x246a19bc337086a 0x191c37d8435805e 0x71c19746638576))) (q (q (w 0xb6414982f7059a 0x25e25880968d17 0x4f40ff808903b1 0x2261bf850102be) (w 0xcec03c80a90e55 0x23402540a98406 0x13d41bf813d09ba 0xaec1d787dd0d12)) (q (w 0x524343813f0526 0x24ca025c4b902a6 0x1374044815f8f0e 0x20641bf8811071e) (w 0x12c3f988490f9e 0x5740ac813f0526 0x25a025c1530292 0x2e2c0ec84e9011a)))) (q (q (q (w 0x30c07282930592 0x57a044c9d100ea 0xa4c04482cd05b6 0x1132044c0e906fe) (w 0xdfc04482d90d16 0x1fcc3e7881913a2 0x5240a9804b0972 0x22609f815902ba)) (q (w 0x3a43f8852515e1 0x54c02580890fba 0x18143f7404b8292 0x10642178205047e) (w 0x260c3c0810d0fa6 0x1e6c3c987990dda 0x29c412a85a704d2 0x1fc43fe862b0c76))) (q (q (w 0x1fe43ff87f51002 0x29c299868702a6 0x1a1427a8263002e 0xdfc23280c7005e) (w 0x3a425c80898096 0x209424a8816812f 0x25c025802f0292 0x7560a981d4821b)) (q (w 0x43c2f2866f0d3d 0xf603a8123007a 0xf419785e70d39 0x1c6406180a911a2) (w 0x7540a488071026 0x43427680e301d6 0xf6025813f012e 0x25e0ae81491031))))) (q (q (q (q (w 0x5740af40a981d2 0x12c01e80a9005e 0x12e0ae8a7a807b 0x12c01e873d0111) (w 0x12543f8408983aa 0x43e25c8088821b 0x23c091c4c30485 0x4240ac815d0f9e)) (q (w 0x224087809706fe 0x1f3a01ec03d027e 0x12bc273408982ba 0x25c14980e91556) (w 0x5743c3408f8972 0x2b12047c4b9011e 0x1e43ba8475044a 0xdd406180bd065e))) (q (q (w 0x12ec16884af1392 0xa4c4248933071e 0x23c01e813f02ba 0x1e60ac8089012e) (w 0xcbc0158b830599 0xacc15a80751392 0x21244e880c3045a 0x564044807902ba)) (q (w 0x1e609f8293012e 0x9c0ad8459010d 0x93a03ac08d00ea 0x71c12280750bde) (w 0xb3404680df01ca 0x139a03ac29306f6 0x1ac09a40878526 0x11d408f83ef0472)))) (q (q (q (w 0x217c4eb8463005e 0x21c004817f002e 0x1d614980e500ea 0x2092043c149100d) (w 0x42c159408d8292 0x63440d40bd8526 0x20741f788230672 0x11421f40df805e)) (q (w 0x2d7c4118463013e 0x94412380df018e 0x20a409f83430496 0x37e017881d007a) (w 0x38c40b84931029 0x70c01140e59026 0x934072802701de 0x37c1da82cd048a))) (q (q (w 0xc34197833f0156 0x21c1498149017a 0x4fc03c8075011a 0x194c3eb4023811e) (w 0x8e047802302b2 0x8c01e810b0975 0x9e03d80988047 0x1fba01ec1530ffd)) (q (w 0x1d601181530936 0x8c03a86530079 0x434119804a8047 0x8c16d803d02a6) (w 0x126c48240758972 0xb6c03dc93300f3 0x8e011815d00ea 0x8c0ea84b9012d))))))) (q (q (q (q (q (q (w 0x209424d88148047 0x1d2043c2db00eb 0x22a03ac0870ca6 0x60a043c4f709fa) (w 0xf3a046c24f136a 0x1dd2047c08d096a 0x1e2c0478099892e 0x210425b8098811f)) (q (w 0x7ac06340998e8a 0x1d142478478817b 0x32a06fc0990806 0x2f4072c47b098a) (w 0x1d3c32785830b12 0x1dd412780990776 0x37c3a2808f096e 0x2f632486628133))) (q (q (w 0x16ea06fc4ff17c1 0x13bc27c410981d2 0x2260ac8088821b 0x2a5a087c02f0fbd) (w 0x18cc0d7411f805e 0x5661498598826b 0x87a0adc4770ba9 0x156c12e415f8b2a)) (q (w 0x60e0a4835882ff 0x1bc20c6c62d0e6d 0x191c1c541af8b2a 0x54631b81508407) (w 0x168a102c6370eb5 0x18f421d421f8c6e 0x8e618e841a844b 0x11c2122c65b0a85)))) (q (q (q (w 0x18c403742478c26 0x936321898c80df 0x482104c1ff0411 0xc041fe41218302) (w 0x31a0c0c623045a 0x9dc06342518b12 0x97613c80c684ab 0x31a0cec19d018d)) (q (w 0x161c06342638502 0x9e62c280c684ef 0x31a140c57b018d 0xb8406342c98afe) (w 0xba617480c685c3 0x31a16ec2dd018d 0x9c406342e385c6 0x19e03380c684e3))) (q (q (w 0x31a0d0c1a1018d 0x7cc06342d985b2 0x71e0e380c683e7 0x31a0e4c1c9018d) (w 0x73c06341cb8396 0x67e0cf80c6839f 0x31a0d2c1a5018d 0x73406341ef83de)) (q (w 0xb9e17380c6839b 0x31a0fbc1f7018d 0x7e406341f583ea 0x76e0ef81da818f) (w 0x6c20ecc1df03b1 0x77c17741b183be 0xbbe0ef858e83f3 0x1aa180c1df0b15))))) (q (q (q (q (w 0x77c176406b83be 0x77e0ef82ea85db 0x6da012c6310049 0x12e406541b78ab6) (w 0x68c29640cb94c2 0xcbe13180c685d7 0x19f219fc1cf0a91 0x135c0c3852f0b4a)) (q (w 0x9e417543599306 0x32e04780ca86eb 0x32c3ba84970f15 0x11bc27682008197) (w 0x32c10387508403 0x94417386548197 0xdee47c80cb049e 0xe2e065852511f1))) (q (q (w 0xd41d7c13101d9 0x1d1c2768ab90446 0x8f4190815313b6 0x23c04c846f14c2) (w 0x193c01787590376 0x7ac3ba86670e86 0x2341bd838b0eae 0x32c47c82070ea2)) (q (w 0x137c02dc05b011b 0xcba015c02b03de 0x30c0d3408f85ba 0xcec03e40998c46) (w 0x30c09883790266 0x30e17183a280fb 0x4ce12e82710421 0x3e20d3c44f09a5)))) (q (q (q (w 0x8d43db8059007e 0x1c0450d86c30ece 0x186430a85150472 0xfe31a831d054e) (w 0xc2a0f7c4eb0609 0x193a103c1cf05ba 0x2c046423584a2 0x2a440e180150022)) (q (w 0x14c211cc64b083a 0xa62138c5b5078e 0xd8c16e83e500a2 0x6940fb4299867e) (w 0x22e255808a860b 0x167c1af83c90509 0x1e4c4c184ad0a12 0x18dc32687911322))) (q (q (w 0x3ac16942858cb6 0x2ef45b542d3839a 0x2332185c46f14fe 0x4a4346432f89c6) (w 0xa9c08a8619024e 0x2cc14682a8824f 0xa3624c80788253 0xaa640c80d50739)) (q (w 0x18b418e8541175d 0xc3415c433b8ad6 0xde60dd820286c7 0x194a1bdc34d0ef9) (w 0xfdc091438b85d2 0x48a1d1c02f0662 0x31404e412389fa 0x84c5078652818b)))))) (q (q (q (q (q (w 0x74a1dac51d16ea 0x27c58441d3812e 0xe5c03581bb0d4a 0x1a7417483430732) (w 0x191c0e988c90ca6 0xf34498870b115e 0x20641da8929136a 0x13406689051256)) (q (w 0x2f745cf811f0886 0x29840178bdb08de 0x274c11a893083a7 0x14541ce838b1192) (w 0x22bc1e689290aa6 0x74c07080e9108a 0x2f740628a61077e 0x241449588490246))) (q (q (w 0x334237802f0662 0x47409d41238746 0xadc08381190f9e 0x24c431180990d7e) (w 0x1f40198bb30d3e 0x212428e8b750426 0x19d41d189051256 0x13f40858a61077e)) (q (w 0x130c121897b0886 0xbc198846f0246 0x9a42e9407d8712 0x111a04cc55900ca) (w 0x25c1a6809905ce 0x24c404680e11032 0x1f449489b5079a 0xe8c482892b0576)))) (q (q (q (w 0x25ec1ef810b14c2 0xcc409184c30486 0x1f62378933005e 0x41e0718b370a05) (w 0x1f408cc6671191 0x25ec1ef8107115e 0x42c2618a610486 0x11bc01783310246)) (q (w 0x1ed203ec9330746 0x1e4499807d098a 0x11bc0de407994be 0x4762fa82e4820f) (w 0x2922091c1f103b9 0x4ee1408519034a 0x90c19185271781 0x29fc5ed897b0a02))) (q (q (w 0x696017833108de 0xfec5e0829f07cd 0x90c1db8a4a837b 0xffc0d281d3837a) (w 0xbc3298331157e 0x2324482849b1266 0x292a0eec46f00f2 0x7c627e844313e6)) (q (w 0xbc198846f03a5 0x2bb44da893083a7 0x26fc391876f1252 0x33407c86c30d92) (w 0x2e418d81d314fe 0x241403287f302a6 0x22bc1a68a68853f 0x1dd43608b9112fe))))) (q (q (q (q (w 0x2bc06480a301f2 0x140412188191782 0x29fc5ed897b019a 0x28e017892b08de) (w 0x6ec06a8b7f14a9 0xb6c1498a0a856f 0x206405782b7115e 0x3400285011782)) (q (w 0x21241f3811f0486 0x194051892b08de 0x7c40178331120a 0x54c032829f0146) (w 0xbc19889050fe6 0x7c617386528147 0x694121c2e10ca5 0x24cc05181f103a6))) (q (q (w 0x77403c89050936 0xf4422d407994be 0x2f8c07384c9090e 0x32411b40a388de) (w 0x74e0708774834b 0x1c544c88a091621 0x7761af879b0f22 0x1934307885d1181)) (q (w 0x7761af80d503ba 0x14a214fc11900f5 0x63c55f88af016a 0xbc4958079126e) (w 0x24a4482849b1266 0x241424d89330716 0x3841c28818816b 0xf34385808d115e)))) (q (q (q (w 0x101426380c508f6 0x47c5f189e507f6 0x11bc03c89371092 0xbc4958493122e) (w 0x24c4482849b1266 0x130c08640c58cea 0x1a0440c87f30647 0xbc4958289070a)) (q (w 0xe7455f88ae873b 0x132453687b90d66 0x1e449b865b018a 0x245c05a89b51262) (w 0x24cc017892b0926 0x82a062c9050936 0x3345ed82c307a2 0x51c40c8bbd09fe))) (q (q (w 0x6ec2fd828906be 0x194c55f82e9115e 0x18fc23780c5126a 0x26d449885c70ab2) (w 0x245c464829f016a 0x24ac03c89370926 0x241424d8933005e 0x13240d9835a816b)) (q (w 0x27344c884210816 0x13409e40c58b8e 0x2d0c253413d8912 0x7a2105c9910b92) (w 0xecc0a283f50dca 0x516134834f0376 0xa7e5058b910119 0xce06480330901)))))))) (q (q (q (q (q (q (q (w 0xb6c2c184cb053e 0x24ca1adc5730526 0xe76482849b0ca6 0x14a4147819102f5) (w 0x1c543768a39057a 0x52c12c82610eda 0x1941a7851516c2 0x9c20a5c1bb0ac2)) (q (w 0xf440a589290b06 0x206408680e714fe 0x42c046804b056e 0xabc06480c1013a) (w 0x24b442488e3015e 0x245c05a8079126e 0x194017892b0926 0x23624d893305ce))) (q (q (w 0x126c49989b51251 0x120c086821282f7 0x52c5ba83d114fe 0x2345e0817b0a3a) (w 0xd6c457839d05ce 0x24dc496884911c6 0x245c23780b500f2 0x24cc017892b0926)) (q (w 0x16f2046c9050936 0x27941e884c9142a 0x5140f8414b94fe 0x156403c8937016a) (w 0xbc495808d1262 0x516482849b1266 0xcc385810f053d 0x514457829305b6)))) (q (q (q (w 0x124c4998917011a 0x23642489050936 0xe3c0628343086d 0xb6c011863f01d2) (w 0x16a2062c5730a9a 0x1f1c508414584d2 0x334079899113ca 0x190c1c881e30e36)) (q (w 0x2d403c8937069e 0x2062079c08d0512 0x3a440c41398272 0x194c0ef825082f7) (w 0xe2415d81918c9e 0x126c49980b5011a 0x118401341f1920a 0x2a41ea89e5021a))) (q (q (w 0x4fc04b80890096 0x126c499802f016a 0x2414249891708de 0x26a013c1f1115e) (w 0x2062044c09f0236 0x29fc04fc0e914f2 0x124c48b8079126e 0x9c0f888af120a)) (q (w 0x23431980b5063a 0xf9c04f8bbc8153 0xbc03c89370152 0x245c237849b1266) (w 0x7c445789050926 0x18cc05a831d004e 0x43409c409f811a 0x24dc3f981bd0172))))) (q (q (q (q (w 0xbc04680b500f2 0x24cc249891708de 0x2a626489050936 0xc8c03c84b30a09) (w 0x2f8c5c88bbd0152 0xc74319809f01d6 0x245c23780b5011a 0x7c445789050926)) (q (w 0x145b980e4813f 0x193c2c1846f001a 0x3e40668316800b 0x2e43b787070d92) (w 0x24a403284c50fe6 0x24d4327858304a2 0x2d40468027013e 0x24cc249891708de))) (q (q (w 0x2d62013c9050936 0xfc407c409f88de 0x1c6c38f84a70d8a 0x3a440c83550ade) (w 0x2e418d80f3115e 0x23449b87f30096 0x2d403c8493122e 0x24ac01389310ab2)) (q (w 0x241424d8933005e 0x5ec45740e5819a 0x24d418e80a10702 0x24dc04f80e5098a) (w 0x245c05a808d00f2 0x24cc017892b0926 0x9c49889050936 0x14434788ae81cb)))) (q (q (q (w 0x245c237808d01d6 0x24c42e380b50926 0x24ac03c8937004e 0x241424d8933005e) (w 0x9c0a3405181ca 0x245c028846f177a 0x2a2079c9050926 0x24d418e86330b86)) (q (w 0x14453f8bbd01e6 0x11bc01380e517c6 0x2344828493122e 0x1241ea4027816a) (w 0x74a028c02f08de 0xa2028c05101ce 0x1140244029805a 0x9c0148050805b))) (q (q (w 0x1fcc26289348093 0x24ac31f85f91062 0x24dc40c8355005e 0x22bc05a8097019a) (w 0x1e4024810f01c6 0x9c014802d0eea 0x762013c07b011a 0x38c26f82cf0496)) (q (w 0x9c52f40298536 0x1460d184f08093 0x16a03dc31515bd 0x6ec2fe40a98182) (w 0x64c29040b58ab6 0x22d2072c6330b62 0x48416640e78872 0xdb416b82930b02)))))) (q (q (q (q (q (w 0x1d340e3815881e7 0xca4304410d8666 0x674158410f8bc2 0x1a5c48686230666) (w 0x46e17185e109fa 0x48616481cb0bbd 0x2c008801500b5 0x4607384828017)) (q (w 0x9e42db825d0c15 0x13b400e8668802b 0x3f417d86fe81cf 0x4e6193828b026a) (w 0x1acc3cf8add0545 0x5660c7876d0ece 0x176c597822b0b21 0x6ac1e58aa882f7))) (q (q (w 0x67c0fa41938b7e 0x60434b419f80d2 0x7422185130bd6 0x13b42378bdb01ce) (w 0x6ae1cc869c8303 0x2f6c34e844301cd 0x22a0e5c4ed08de 0x5dc00e85131782)) (q (w 0x13b4045c46f17b6 0x12f42c64017802e 0x74e22b85e10c12 0x32a034c1c900d1) (w 0x1c5a0e4c009001e 0x64c06580eb00a6 0x15142dc860b0b1a 0x56c31086230392)))) (q (q (q (w 0x2c22e84ed1502 0x14e251836d1752 0x107c30385b50b19 0x4343a680550bc6) (w 0xb5c07982f70656 0x12d4005405586da 0x12ac548800a8197 0x32a079c1690d06)) (q (w 0x64e548815b8956 0x72625584f30015 0x16aa0ecc1a10569 0x7c616c81cd01d6) (w 0x14041bf80e90bd9 0x2fd457384828457 0x92e34d869d0c42 0x34400584570c39))) (q (q (w 0x16a068c2790346 0x260098009001e 0x3e1b985010495 0x7d2009c0090749) (w 0x22ca0fac2cb044e 0x2a113c6390c7a 0x187c0bd8aa508ba 0x5ee20984ed174a)) (q (w 0x81e10386231501 0x2a12ec0031291 0x19c2145c41d0b42 0x9a40c14295852a) (w 0x1a6c336800a8307 0x2c6a14dc4ed1752 0xc7409b42af862a 0xd2c1a286b30e2a))))) (q (q (q (q (w 0x17141a18bb0826f 0x78618e81e0856f 0x1542a2827b00a5 0xdb45d4800b08ba) (w 0x13c24540538946 0x38402d404f8506 0xa4c16c81d880ab 0x240c041d98e16)) (q (w 0x1f440b38afc8303 0x93e070824f079a 0x2cc07b81c104b9 0xc743df82030176) (w 0x244c45587250d66 0x1e6c48789091216 0x1214066864d0936 0x27cc317830307a2))) (q (q (w 0x120c5ee83e70886 0x3de113806308de 0x15e41cd8399033d 0x12e40038123142e) (w 0x92c34b85a1084a 0x3dc21e82010bd6 0x2f741f38443090a 0x126403c846f0906)) (q (w 0x6644ca40f78012 0x91c36d87ef0286 0x260c4e683470972 0x1e4413283430d66) (w 0x1e3c470879b0f26 0x18e418e81490c9a 0x243c4848913102a 0x80400c843d0936)))) (q (q (q (w 0x1b7c38580e90792 0x1e44f980f70576 0x121423e862f0932 0xf9c221830307a2) (w 0x66237848317ba 0x93a013c499004d 0x97c4dd8793004a 0x238413a864d04da)) (q (w 0x244c0a9862b0f1e 0x243c4858ad70fde 0x9625c843d0936 0x27cc01282e30301) (w 0x76423d8227004e 0xfec22180190a26 0xc0c1f3804d173e 0x11bc2418bdd090a))) (q (q (w 0x126c45540198012 0x257c24d8414804b 0x6600c846f004e 0x1e2045c0090115) (w 0x84c2bc40798932 0x4cc087827901ef 0x4c434b84b90cde 0x11bc07381cb0bc2)) (q (w 0x48e00481930e7a 0x50e00482c902f5 0x15e403b80670135 0xdb4099801502e2) (w 0x48c1bb88d106fe 0x1340e581930e7a 0x12e45ed801d173e 0x56004846f0286))))))) (q (q (q (w 0x7cc1e780310135 0x29840b880d1021e 0x19bc28981330aee 0x12e400a811b0262) (w 0x2e7c1fd85e10d2e 0x39c0c281cb009a 0x745ed81930286 0x11bc00c80270e7a)) (q (w 0x4dc0f040198012 0x19e5a287ca8063 0x153456d817b1531 0x1de00480790032) (w 0x10544af83791211 0x18f4489862b0c9a 0x11bc00c849b1156 0x2f6c1e8873d019a))) (q (q (w 0x26e03b8079096e 0x11bc068c95f0829 0xf345a88358821f 0x23843c989070686) (w 0x110c31c864d0676 0x52408780e71212 0x1dc5ed8019063a 0x7439e80e300b6)) (w 0x26c119881508de 0x12dc24d89130c56 0x7780f2 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1823994134176776196),(2,9335174030109829029941),(4,163),(5,14631420108),(7,1148544363246657695),(8,72846488494901527555203248),(9,9408852905718483189919),(10,77077913344508114269282344),(11,9408920468511134507060),(12,1148539965199556648),(13,314470623701919977375864889385),(14,1148541614467727495),(15,10773348923201055662093),(17,100609676443681),(18,12214804534),(19,15034146937),(20,69521167556555819269013545),(21,64986515060305552884154408),(22,14429528199),(23,2040039),(24,8782592879058586439311844178305065),(25,1121514516997251124),(26,1121520017173307552),(27,77077802700072467219775540),(28,16913473660),(29,1121513967912951894),(30,1116978477548445729),(31,28135300462214386229782490319611274109648107733012),(32,267898183950922342276890357488081325596423334580813864),(33,129659876868988179732037639),(35,1035927981531652233),(36,1835104),(37,123155771826209),(38,15436669071),(39,69521425950599287017889927),(40,8449437548705657290792),(41,42374172999982519535258335848015609897),(42,968361341193601156),(43,10920940922624901677063),(45,9798992004),(48,136349106503689),(49,1491011),(51,732904028423698311632208052232),(52,6457112606110146134056),(53,75325540171817),(55,8458074321168365905515481684746257),(57,1207024624592855044),(58,100615917568030),(59,9408839394914768265269),(60,17114595449),(61,11363757363134139375636),(62,77077286110137871703670880),(63,3456759802610970293228846919682433648594952196),(64,314468810017930061362114166815),(66,389300641935207681905832873525591345864708),(67,1148549861341847756),(68,7674638254518985408648),(69,77077876478043214352932916),(70,15033172020),(71,72846340790326953545629736),(72,123709420126236),(75,123155906043937),(76,279805581411868421654376161312),(77,1148539965200056441),(78,999917325649092740),(79,126458266828934),(80,38388006967746290789048373),(81,4361111770523534340076616561385513),(82,8523427206779433664659),(83,127008962437172),(84,81922609938484),(85,138555177050236),(86,968361341596360756),(90,38387564200831634094071849),(94,14362271799),(95,9408965509455546138823),(96,10000425012),(97,7121298999746991915048),(98,41376582540004405519032963642356564016),(99,8560118009300832550952),(100,10000310324),(101,15101280462),(104,1040455223410835528),(105,1787965338030366724),(107,86867257655319),(110,3210026233041367851037),(111,118211392823431),(114,107599010100150317097590829),(115,9408875429215654789326),(119,117658348609669),(121,1085491219684401311),(122,17046683745),(123,68916520170286825040175157),(125,309519165997544756919495245870),(128,47152792874854010675699743),(129,1270082716897075218),(130,14362574876),(131,140204713050327),(132,824246153117728854),(133,10537312308),(134,7121294493397645951016),(137,1040449725516734599),(140,1121519458960539700),(142,4612194981816908152892),(143,136904097587406),(144,1085494518957334568),(147,34896786292617753598307505371445258394563483197460),(148,1387172460461588499),(149,703178656626871830444914221076),(150,262463237744553761983627837444),(151,32704533607949322257717609316852706240407930216468),(153,1085469776657268776),(154,1387177408666705956),(156,309521884346505321572083163165),(157,127008962027560),(158,69521425950588288814538902),(161,9408924972110761877544),(162,279805581116707001826910928918),(163,16980508878),(165,64985297399527713002004542),(167,108505778346419773397311553),(168,4686036011203886415976),(170,105563586043937),(171,11806479219254303629329),(172,108508840411353817052258345),(173,1843406),(175,33853944789819433645621292),(176,869283245211238428),(178,136903559659584),(185,136896714440768),(186,77078208559968937301237943),(187,140203236450511),(188,8892375593003582464162),(190,224307217989731),(191,13577312601638340780073),(192,77077507516134642893127732),(193,11806425149669825126431),(197,8301904128510815764552),(198,1032480380771010924905849700397),(200,1121528811252793397),(201,132506252402848),(203,2576175541247426918920890756620310),(204,10773348923201055662084),(205,6004316231099598000573751083728900),(206,95118829191208),(207,4645127414369808931194982588514344),(208,90718635196456),(209,125905154768936),(210,125908510875700),(211,12987016787981033013279),(212,594280437793124716511207915572),(213,9408911456361929711777),(214,1753209),(215,277331515718263861816842534956),(216,1026915284114505769),(218,11806479219254303727645),(219,1416267480898560151306392312903079032682422292),(220,1441214007528095761),(222,8486448142541439336501),(223,108203030288100962167349295),(225,136904298946775),(226,16979329096),(227,100617059360808),(228,123710025072799),(229,1148544363917926590),(230,100616522227752),(231,127005875298344),(232,2031830),(233,5172628540036928654201940637753385),(234,86871888109601),(235,136905372475489),(237,1035927981061619753),(238,38387859416315550157430815),(239,864792845494951977),(240,8782592879058586254662610188673065),(241,292173496603584993957834391574),(242,8620598554945877501520764572459049),(243,136902150258742),(245,1026874047126208553),(246,10920940906132697063460),(247,9150598493086072537208),(248,968374534258720808),(250,3874408231249658874001166062125096),(251,8560118009300832780328),(252,1116998273120780329),(253,8560118009300698333224),(254,38387896273750158593155101),(256,77077507516134642892816518),(258,38388007003777839204311069),(259,77077544409622790312222760),(260,5172638442649035714316601402818702),(261,1022603457747123634779745738814),(262,1261090910939283464),(263,21104030014092485154350856367310962754),(264,102266259734690),(265,100066162565253),(266,21104030021522241120936937458296750145),(267,2576175541247758991868556340953154),(268,1035932929870848134),(269,1085494519158644788),(270,11363464594522804396052),(271,38388007003782237519675452),(272,1044961019980455988),(273,1148546013185368254),(274,37783396254276416444817437),(276,9408965505606718382214),(277,1148549860804714655),(278,828760199582089268),(279,8523364137141049639047),(280,1135037413527748797),(281,123709488029855),(282,16712081448),(283,125908510998661),(284,9187564039927511048352),(285,4685968444011242233887),(286,81922609283100),(289,16711606312),(290,4686036004053637832735),(292,1144046262788145329),(293,1148544363716599998),(294,14094708658023879335967),(296,136905372803112),(297,8560329705974398378119),(298,106114751766568),(301,14610298719827592028177),(305,132504104607784),(311,47757255910775859194552373),(312,1085495068914720932),(313,1878069768117198868),(314,4612208498110932295712),(315,136904835899432),(316,132506789388328),(319,38388006967746293205008432),(320,128108608659496),(322,172884214037729677036866542886198855614495),(325,9408852909568451862688),(326,1835129),(328,8191322758107861598354),(329,12282388532),(330,1017933926738911284),(331,12013690932),(332,38552297673994586739347457191703756840),(333,9408924968811555815614),(334,89464348029149190027550728),(335,532369834232725851930268565624),(337,1387141674136010772),(338,37783101291044111051563044),(340,554644893970209336533990154281),(341,2576168112700828914875934930763838),(342,7084378487251285475380),(343,1711436585662636085),(344,846777896962129972),(345,846777896961998900),(346,828760198978109492),(347,1148541610708820031),(348,846777896022474804),(350,1396149973036613654),(351,1022574140041488761575365337126),(354,572025875709968413),(356,132506789404712),(361,7932955736791659372584),(362,1148542163887808564),(363,106115288719412),(364,101717106917416),(365,136901614297140),(366,106115288719400),(367,1013429776751198310),(368,136901614297128),(369,106115287646248),(370,13134644792563942072388),(371,136901613223976),(372,136902151184424),(373,8560320698773867495464),(374,1116994424627699753),(375,1117024664621465641),(376,309519164374096156698660306964),(377,557131354289632110836292427817),(380,1013428127752511638),(382,963856087936049173),(383,10536878152),(384,1080992019110461481),(385,131956831363177),(386,70126146975193350708174888),(387,16644751480),(388,14020088513050473570349),(389,8486470652292232568982),(391,123707943551004),(392,15100084252),(396,12885614656),(406,72846082535910472508784797),(407,12885737536),(408,140203169374423),(409,106115557072948),(410,89464975227449398050234376),(411,519972560624358358756936039308879915761708),(412,38388006967746293205024828),(414,11363716799950899028004),(415,8560329705973257527336),(416,93997819861729392307134505),(419,14352044306644888551455),(420,14905541226988472623148),(424,103365100068916),(425,11806488200064071442464),(433,828752501322260532),(434,72846082535910471099473972),(435,1148524020670759074),(436,37783101291044111588532277),(437,7932969247590541836447),(439,108203214782563847118823494),(440,1117016417613045880),(442,8892362092100639424552),(445,287221736372633977464543240212),(448,38388006967746290789089311),(449,122060220391571),(450,38388006967746290117943327),(451,1144019320927789214),(453,16711688232),(455,1121500773102043188),(457,314474552710671593135073992736),(467,1445725307763851324),(468,477900471655389188519891886181),(469,1031425481684066356),(470,13134550210372281212969),(471,7047475979810050818182),(472,13208440776058102145091),(476,314471831225602389870454767636),(478,1148541614467727558),(480,7727890247903465320234632484626505),(482,1459208065542299652),(484,7181353014),(489,108203214796074095909396553),(490,8486470663285670854790),(493,12027664488512367419398),(496,7932964730244871258176),(497,1148554810285105371),(500,517282369375246290848638231982038462201888),(507,140202162643094),(508,15436906723),(511,136902151184436),(512,1441221704109391903),(513,932334193106534532),(515,846777896961876020),(516,16710942792),(518,14362288200),(520,11806479192864413949969),(522,15101182024),(523,85836574302007384460206100),(530,1013428127551463569),(531,1044962122310688903),(534,4612240020559544885277),(536,14093884498194371043399),(537,16912449657),(538,136903559790678),(544,1080987070771159249),(546,1148550411231813792),(547,136904567095336),(548,13909417049207180025878),(549,1121499673590276148),(552,846777897297674292),(563,108206203155103788065808425),(565,1878069772278005813),(566,1787978535861379090),(569,136354543026296),(582,1753185),(590,1148524020133707828),(591,15385147559110341443610),(592,250085953045702788528489005064),(594,10921017467326362361892),(596,33854018585804027250196524),(598,4686036011203685048382),(607,1135039063399170237),(613,15302025268),(615,38388006967746293205024816),(616,37783396506511534104944669),(618,4686036011203080757277),(619,1878069768117198884),(623,968375087236694163),(627,6789203555527171481652),(637,12885696576),(644,14093884498193834369118),(649,896305396288897076),(651,38388007003775639509983263),(653,8892199938872273272884),(657,107598678045244540498288645),(658,16711606324),(660,10920936402533539455012),(666,13872978430672996466760),(668,76171219011325637846204527),(670,314473646274736963220564008998),(671,14899929111),(672,15385147562956551528489),(674,77077913344504263832076450),(677,103366442246196),(686,126459139006569),(687,14093884498193834369086),(695,1441221704109490207),(698,1445724207647785011),(699,77078282130749906077515828),(702,4686035996356385349663),(704,1148524020133584948),(710,1117020816129425449),(713,9408866422016399655044),(717,1396185707164639263),(718,11806479210458210877493),(719,13909408048608418078797),(720,1148541614467702944),(729,262463238002884740210099412996),(736,1135039063399170220),(741,84627131806909561951125512),(742,11474167580812160262173),(743,4686035992508765798431),(744,115457101795697490986917919),(747,13503584177088541343790),(748,16980295766),(763,292173496529775496914805170198),(764,292173496603562474858977927190),(767,77078171598917448884289656),(768,14362001472),(769,314473646385417427662821318694),(770,10920940906132697063462),(774,8377402724799867251619418779992086),(787,1693419988264484965),(788,37783101119880935657177108),(800,14093884498192089202719),(802,126456051982423),(808,37781145710954380769001480),(811,2109625640724032447088760203673608),(815,37783470270965980770877486),(816,32702415028987521927355516848328005818250493804588),(818,1148557009375387855),(819,16711688244),(821,1026940575902449812),(825,1711437685778686053),(827,1085494519158989007),(828,14130777965446639697951),(830,208915598770236),(832,1387177408264028189),(840,4612140917726900461600),(841,5152356030023180206816579912515638),(844,77077913371533558848872610),(848,1751936540138848260),(849,1396185707164516383),(851,14056927926662725967904),(852,1391629878520086536),(854,11437553347727475490847),(856,3514653),(857,3547445),(858,76171219038349435975631020),(859,1769972931565568044),(860,3318029),(862,3481873),(868,3514649),(869,3547417),(871,3318043),(872,3416349),(873,262470492037476332793191841836),(874,3547421),(875,3383583),(876,314474553079777614144353992736),(878,3252517),(880,12214526006),(884,16711950460),(885,3481897),(886,3547433),(887,14499618272979467206722),(889,1783483730447679532),(890,126035018231867610875183154),(891,1819512527466643500),(892,1842030525603495980),(894,131951932645510),(896,309521886338974364513270726688),(897,1391681012522451004),(901,1080982120351064196),(903,1148544913673674942),(906,3547447),(914,3547457),(915,38387453520386983515840553),(921,4612194980714980384797),(922,255046176052570540550318596104),(924,11437661434118532382758),(925,123709756727446),(926,140202833797270),(932,122060489285767),(938,3514721),(942,3416421),(943,3449189),(944,3481957),(945,8523422706478341570708),(946,1459208065542299657),(949,3481959),(952,11806488233050628382752),(956,2576123542324171682469133957726216),(960,3481969),(961,17046683735),(962,77077913330981370321977396),(964,1040455223410417811),(965,80273342496840),(967,299617157098853693286259228704),(970,15033876534),(974,93696104915636158239940630),(977,10920927395334150496294),(981,1927609364018274324),(986,138555176222816),(987,51177428023221085793878941840464576518),(990,14362288214),(991,11363757335096324431892),(1008,292173496529775496914872295446),(1040,16107044951),(1045,77078319244940828349309135),(1049,4464580473187998277652),(1050,1607818055877165076),(1051,38387564200849226951163935),(1052,1148522920622260288),(1053,7896071240446439505981),(1054,96718677764131257546350633),(1055,314473344264642967556929617951),(1057,13208364209366676987945),(1063,13134545706772720951337),(1066,17046683769),(1068,1823994134915096582),(1079,2150190453584585897409895756611588),(1120,1396180210076278806),(1128,1148522920622260386),(1136,299617157098853693286393544736),(1145,13208949690512576405571),(1146,1026907584580100126),(1148,1116972980930379896),(1150,125352446664809),(1189,131956831232041),(1199,1040455223410835663),(1207,11806208974138932191261),(1209,107598678076772488547999780),(1215,3383607),(1217,3416445),(1218,1711436585125814325),(1224,3383679),(1226,1387177408263913501),(1231,9150310206077084893214),(1232,3121473),(1233,1441187618913329169),(1235,8449613206687204286623),(1241,2629943),(1242,16712081637),(1245,819741998432395327),(1247,3416373),(1250,3449209),(1251,16643981409),(1254,3383655),(1260,4686035980413466746909),(1264,37783433390961692521037844),(1265,76775645027646455489609894),(1266,14899929238),(1268,38388006981236198748946464),(1272,1445724208050896956),(1276,11806488200064608370720),(1282,15348222528170928521238),(1283,1711437685778710588),(1286,8855464076159572877366),(1291,1148555905367113890),(1293,37783433354935644281241632),(1296,1080989263283986504),(1297,14020088513050675093573),(1303,11437445232199360462895),(1305,9150666049822886010953),(1306,8523395679382683246727),(1312,14020088513050138124341),(1313,11437373174605322436639),(1315,108203214755541699263078479),(1317,138553499181212),(1319,137454121574547),(1321,7084252354570109820981),(1322,1396151622304055327),(1323,123709487833238),(1325,139653077254172),(1326,1835095),(1328,14430011540),(1329,1441220604597764125),(1334,14093884496544566927454),(1337,314474553079777614144219832368),(1339,13872514559911377379369),(1340,38388006981236198614499359),(1343,14430027926),(1345,9664012297),(1350,1085491220154278048),(1356,126451958226985),(1357,107603142224867673168977988),(1360,38388006981236196735442973),(1367,38388006751549868503990294),(1368,1130507972356915350),(1370,1085498366040080493),(1371,108203214782563847118823462),(1375,16711688375),(1377,111225344855152483302244369),(1381,123709689544776),(1383,14093884498194169970750),(1384,9297978754048064987190),(1386,9298194926832661831741),(1387,1134992872836702269),(1388,11438129865658947002390),(1389,131949516365865),(1390,14093426709),(1394,2031703),(1397,13208332683068297371689),(1398,11806425149670160670752),(1403,125908712800453),(1404,886400735277397602011667947561),(1407,2031713),(1408,38388006967746293205090369),(1415,864796144030818462),(1422,9150553421901131186296),(1432,107598678076773038438522948),(1434,15435874391),(1436,1080990367291875392),(1444,9298167939327006572692),(1447,1004420922859913246),(1449,15033098312),(1451,314474553190503138225204027472),(1454,11843381719552337100862),(1455,314474553079777614144354091049),(1456,31133566412661804285370376),(1463,4686035998005652668447),(1469,38388006981236198614687776),(1486,631422266302677912840251293830),(1487,126457864577158),(1492,1148550411231813822),(1496,1148548761964232863),(1497,1148550410023714975),(1502,118211594543254),(1509,14093884498192558989367),(1510,11363757332347545362452),(1517,14899929286),(1518,122060220809351),(1521,14899929223),(1522,1148541613997547665),(1529,1148550411030487230),(1531,1441187619047702557),(1536,11806488200064943972400)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2742611 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdb4100870f0829 0x11bc00e873d01c6 0x20ac399890e821f 0x105448387630b1a) (w 0x12e428987ef046e 0x244c08788c500ee 0x26c071805b0936 0x1cf400e8bdb096e)) (q (w 0x11bc325801900f2 0x13b401340198012 0xc7452940198032 0x1e60cc812880ef) (w 0x14aa04dc0d50fc1 0x8403f410f8502 0xcf43df834504ca 0x1acc2ce8395145e))) (q (q (w 0x18cc18e87250e2a 0x191c04d40218512 0x20d4427407f8512 0x13c558409b831e) (w 0x2ecc34d8b9d0c42 0x13e017837f01d2 0x269a043c9b5010d 0x1404027411b89fe)) (q (w 0x48e13b864e809f 0x36017800d0051 0x2a014cb5d0721 0x203209bc45908be) (w 0x9a45af8a7306aa 0x61611988ba82f7 0xaaa0ccc4971191 0x22aa0e0c63f0b8e)))) (q (q (q (w 0x8720ecc91304de 0xc0432741f3864a 0x87657f89328407 0x11bc51a813b00b5) (w 0x147c1f980f8844f 0x16c1248304848f 0x94c26f854707ba 0xa0428c81cf067e)) (q (w 0x4c11582ec8493 0x2416e832c8457 0x9760b68192849f 0x198200ac4ed0029) (w 0x2f320dfc647037e 0x2a136c6330e06 0x2dea137c4c30966 0x25213dc31d0c66))) (q (q (w 0x3e4069812504b6 0x17e07e805f00da 0x29b204ac4fd17e5 0x25340a0855f0256) (w 0xb741198249104a 0x1e8445d86d51322 0x196c33d826d0f5a 0x2e44b1863312d6)) (q (w 0x87425b8969064e 0x864003819e81a7 0xe6c1b683670732 0x168421281cb0402) (w 0x34c00e847302ee 0x2410e846f0ffe 0x186c0938246800f 0x2e431986810c2a))))) (q (q (q (q (w 0x1eb436a86b30d96 0x1e9c3af87a11322 0x34e0a083270cfa 0x244207ec42508e5) (w 0x22ec119882501a6 0x1eb405c86b3179a 0xc9c4b185a70cfa 0x34e10e84b712d2)) (q (w 0x25ac103836d0395 0x1acc5e688bb01a6 0x28cc2d3867d0f5a 0x24444b180071282) (w 0x25a43ff83270172 0x2f32003c21d096e 0x34e19380b90d52 0x1c092c4b90439))) (q (q (w 0x49c07c400791aa 0x209415381410c2a 0x1ecc3d682330d66 0x19ec45d86c90d62) (w 0xc9c13687ab04e6 0x4ae32d8633043a 0x4ac0cfc4b90ffd 0x4ae10e84b712d2)) (q (w 0x19409580b9033d 0x1942095c21d1222 0x1ffc0a080b9064e 0x1cf425c8825019a) (w 0x25a4095896b0456 0x8744888065096e 0x842003c8d5000e 0x2450b412b8012)))) (q (q (q (w 0x84600488d0840f 0x1e1210cc0090805 0x24273422b8012 0x96e0048512848f) (w 0x5e2141c0090a35 0x2405241798012 0x276004809c814b 0x164a155c0090a89)) (q (w 0x241b242cb8012 0xbb60048698859f 0x6a214cc0090531 0x2414f41a98012) (w 0x7d600481f4853f 0x432099c0090265 0x24029410d8012 0x14e06a80d28013))) (q (q (w 0x64a00ac01512d5 0x1c283859b133e 0xa2434086ff12fe 0x5410e84b712d2) (w 0x1ffa17bc007043a 0x235400382f704ba 0x3f403042f7843a 0x20940a0812701f2)) (q (w 0xa9c143861506d6 0x1b5435986cb0172 0x19ec3d089910f5a 0x25a431983270cb6) (w 0xb7410e88d5096e 0xbdc45d824f0ffe 0x5410e88d5000e 0x1ffa030c007043a)))))) (q (q (q (q (q (w 0x209409f816d00a6 0x12dc4b480f30326 0x22ec10e88d5000e 0x212093c06100ca) (w 0x57c0d7836109c2 0x19fc07f806d00e2 0x45408b81f300f6 0x1b444df89830dae)) (q (w 0x18cc07c86c30d82 0x1b632d83270172 0x1b4066837113c9 0x25a447b89570a3a) (w 0x18403285f1096e 0x1f5c09f80f3104a 0x64c0b687ff01fa 0x1b610e88d5000e))) (q (q (w 0x45408b809300bd 0x1c1c35e86c90d62 0x63c25089950e0a 0x17e19380b900ca) (w 0x1b44b582ed0011 0x1f5c3ff805f1282 0x3f4412813f02da 0x23dc4ab80f30326)) (q (w 0x235400384b712d2 0x24440938061043a 0x2625b821c800f 0x402e85cb0205) (w 0x7c4f0842d00e6 0x1bcc35c86cf0dba 0xe4412f82f50dee 0x45408b815714c6)))) (q (q (q (w 0x9d436486b10e3a 0x25a431987ab04e6 0x24444ab851d0012 0xc6c05c803d12c6) (w 0x172a00fc0070ffe 0x8cc3db882500b2 0x97c08a88bb0d66 0x1ac413687010f5a)) (q (w 0x10b44c28a1b0d92 0x244b485a70f56 0xc6c00f89410c6a 0x255c3ff803d0172) (w 0x2444003821d11ee 0x7e10e84b912c6 0x22ec02cc2331049 0xf410e89d914f2))) (q (q (w 0x18cc00387ff0636 0x25a410e801500bb 0x56092801f0012 0x8440b8827d03a5) (w 0xa6c0bb88bb06fe 0x33425a847301a6 0x258c4b5873d0326 0x244b482f100ba)) (q (w 0x1ffc01e80b90636 0x1940038389043a 0x1e0928911002a 0x262378bbd028d) (w 0x5fc28584cd01f5 0x9ac22a8ac3034e 0x20f200ac55b029a 0xc741aa8a071342))))) (q (q (q (q (w 0x15642b28938803f 0x17e06f821880bb 0xfdc00584c30379 0xbc198846f14fe) (w 0x292c1cb808880c3 0x1104125804d00d6 0xbc5ed8be3023e 0xbc007406b8ca6)) (q (w 0x52c1a1830a801f 0x40440a406d805e 0x1b407484c500e3 0x24241708447120e) (w 0x1b61c588c5005e 0x131406685f90fdd 0x1b4455834f0012 0x18fc1c588c502ba))) (q (q (w 0x1c487802f1212 0x48c483406d892e 0x24540368913041e 0x242448588db08fa) (w 0x125c4878007005e 0x47c214865e80db 0x2d3c1a589850cf6 0x8403f81e30f5a)) (q (w 0x33445582890c8e 0x236c223806105c2 0x1a1c01789091216 0x231418e815d0c66) (w 0x103c26340738716 0xb4c39786fd078a 0xd0c12f86f905c2 0x16741ca807b1156)))) (q (q (q (w 0x1c943598021015e 0xefc0ca87ad08f6 0x28841b482a50cfa 0xc7413a8073120e) (w 0x11bc1c588c502ba 0x242448588db0a0e 0x18cc487802f0662 0x1c03681071226)) (q (w 0x119c5ed4021892e 0x51c38884ff0ed6 0x205400480cd0f3a 0x171c010894b0476) (w 0x1c01789090c7e 0x22036c497121e 0x9a441b881501d2 0x1b44558abf118a))) (q (q (w 0x84487802f1212 0x2452036c007092e 0x1b624b806d020e 0x1bf407082370f15) (w 0xb1405187ef013e 0x242415d828903b2 0x79c489890f005e 0x1a9c5034073922a)) (q (w 0x1ee319815d063a 0x241c03d80731189 0x236c23e8915041e 0x243c01789091216) (w 0x21c03540739226 0x1fbc00a84c30f96 0x1e043aa8681055e 0x1c4438989bf1306))))))) (q (q (q (q (q (q (w 0xa24323879d0e1a 0x3c45588150426 0x242446d8507157e 0x244c319890f005e) (w 0x560398061019a 0x21bc30982c31155 0xabc33d82a10e16 0x25fc4c184d7046e)) (q (w 0x1c7405780b30176 0x9d457682f10e36 0x54462815d063a 0x242c46d8061019a) (w 0x18cc487802f1212 0xbc10180731226 0x1c24b802100da 0x8625b8048802b))) (q (q (w 0x2bc1364061802a 0xf8425c823700ee 0x196c1c2880f05f2 0x1ae237832f11b2) (w 0x9b423580f11409 0x196c321827b069e 0x2612036c31d0512 0x1eb451783d30cbe)) (q (w 0x1acc30b870d0ece 0xa243df826d04e6 0x296a039c647063a 0x1b44a880730172) (w 0x2d5a035c02f00d6 0x19cc2e3863f0782 0x2364466807b8b4e 0xda203fc05d1196)))) (q (q (q (w 0x25444a2807315ba 0x18c1c5807f00da 0x11bc319802f0576 0x8cc122881c810b) (w 0x254449c88b30b4e 0x90c45740879256 0x24e119881a8113 0x2f6c1e886931602)) (q (w 0x1e844c885090992 0xfa06fca070702 0x11ec0a486b3015e 0x26141df88290f5a) (w 0x22fc2d383690466 0x22406f88ff128a 0xe2c03f831d010e 0x48c02e80850792))) (q (q (w 0x1ed4319802f08fa 0x15bc411403f88de 0x22e43d682330e4a 0x234c18e806d140e) (w 0xfc49889670716 0x1ca01fc7b50c66 0x232403e87f30172 0x18c003802f1256)) (q (w 0x84c165405d8576 0x92c13b80738262 0x13b4327807d8b42 0xaec02e873d01ce) (w 0x1c1c5846f005e 0xd0c32c870080bb 0x1dc50688a5027e 0x168412582770452))))) (q (q (q (q (w 0x741de84b905c2 0x194c07384ed0c9e 0x18cc017805d0092 0xfc1c5846f0f6a) (w 0x176003801500c2 0x13b432782e100f9 0x24c4329873d01ce 0xbc237803f00ba)) (q (w 0xfe0308015000e 0x241c45582e1088d 0x231431982150142 0x11f425b838b1226) (w 0x243c01789091216 0x1cc01a405d922a 0x92c09181750e7a 0xfc482805d09da))) (q (q (w 0xfe00a8007005e 0x3343fb813f01a5 0x13ac5de84b9006a 0x1c237802f05be) (w 0x4fc069816080bb 0x1864f28035019a 0x200a039c4eb0195 0x4fc02987fd070a)) (q (w 0x12e402e8061006a 0x234a029c00700e6 0x14c035896700da 0x19400382bb00c6) (w 0x18fc05c81b680a7 0x22e445f87e71166 0x7c40e405d80c6 0x7e31988cd12a2)))) (q (q (q (w 0x6241d886b3025d 0x19ec4f087670f5a 0x186319865b04e6 0x200c46c815305e1) (w 0x7e03b801f00c2 0x234c411815314f1 0x2bc00f89670ffa 0x8cc3858077046e)) (q (w 0x14c1e4805d157e 0x27945ed84b907a2 0x18cc02481c300e6 0x5423e80210f6a) (w 0xfc003802f1296 0x1c017803f0406 0x1cc1798034803f 0x2afc45584b71226))) (q (q (w 0x71405540538386 0x20541aa81490db2 0x2d413488ab0466 0x24544828053118a) (w 0x7c0178909121e 0x7e003803f002a 0xa2a00ac0150091 0x194c0ba81df0732)) (q (w 0xbc19884ed0496 0x1c01f801f002a 0x7e3d68a06802b 0xd3c321831d03c2) (w 0x14e06c83da807f 0x17600382350029 0x11e0fb804703f5 0x18600381d70029)))))) (q (q (q (q (q (w 0x6e494801b126d 0x5b428680f713c9 0x1ae23780f30326 0x1ac495801b115d) (w 0x160c2f8802f157e 0x5400380610c9e 0x1b627d801b80ba 0x83203bc0b9061d)) (q (w 0x1f638389e50d92 0x4fc3f489950a1a 0x12dc3da84b900ee 0x26d4465818f0326) (w 0x2314032806d1192 0x17400a80070036 0x1994260800a8037 0x24ac154892880db))) (q (q (w 0x3c55f806b115e 0x1c03089b5005e 0x3e00d805d002a 0x194c04a82c707ed) (w 0x184073819880c3 0x2314237865303be 0xbc02e801b001e 0x1c2007c015000e)) (q (w 0x131404f80e9092e 0xe240178191000a 0x160078007002a 0xd2437380570005) (w 0x27a426b80bb0166 0x1a4418e865b13c2 0x244c0c786350aaa 0x236c4858909120e)))) (q (q (q (w 0x26d40178005092e 0x5740038015046a 0x2072001c0f5001e 0x1649588b30466) (w 0x24a200dc1df0ca5 0xeb443740578126 0xa7409a81290a46 0x15c0c785150f46)) (q (w 0x15bc00285610036 0x1c9437686b30ebe 0xfc3d687a70792 0x1ed4319831d140e) (w 0xbc23e80650042 0x29e2010c389000e 0x205425b87b5063a 0x18d409f81df0466))) (q (q (w 0x241448381930ca6 0x8d44da83890042 0xc0078007002a 0x2e403e89948043) (w 0x1ed425c88030a1a 0x64c25b818f027e 0x245449b894500ca 0x5411a89b50042)) (q (w 0xfa2001c003000e 0x197428587ad148e 0x1c743a986b30c26 0x15040ac82a313c2) (w 0x63c31a8515063a 0x236c48489071226 0x25c0578049092e 0x47c073866b0992))))) (q (q (q (q (w 0x77c036804f00c2 0x26d4198854d04a2 0xbc237864f0ca6 0x54001800f0712) (w 0x17a414c4003800e 0x73c4f1854703fe 0xc1a003c5190502 0x1464087400f8006)) (q (w 0x136407f849e802b 0xfe25b89688043 0x7ec29582550b81 0x15e001848c809f) (w 0x194c007405d8092 0xee00780030076 0x231a030cabf1159 0xc6201dc0030076))) (q (q (w 0x172035c65305d2 0x2cd2036c00f0dd2 0x2f3437f897f0f3a 0x2e4370807181b6) (w 0x3c017803b0c8a 0x3c036806b064e 0x2afc007406b8076 0x2f9203bc03b0632)) (q (w 0x1dc035407d826e 0x6e403e87cc80d7 0xdec38e83e3102e 0x28431989bf124e) (w 0x246c45687b5179a 0x3c01780030bb2 0x54c05c831b0a0e 0x29040918a2080ef)))) (q (q (q (w 0x25fc3d684f515b2 0x1bfc3598915102a 0x2f3405080dd00e2 0x2cd424988ab01b6) (w 0xbc03b864500da 0x2e418d805d001e 0x2084490406d80d6 0x1b6001806d00e3)) (q (w 0x3a03bc243001d 0x18a403b407d8dd2 0x1c40a980b900fa 0x1ac02e800300da) (w 0x1ac001810480d7 0x1b62ec892480d7 0x1c60368b530926 0x17603584b900b9))) (q (q (w 0x231a00dc3890035 0x8d402e406180c2 0x12d40e4406b801e 0x205c23181670a22) (w 0x1c744d1856f0f9a 0x193c2c189190a82 0x1ac01d806d063a 0x1740078057122e)) (q (w 0x184c09c40778006 0x33c2d9836f10de 0x2f9430388170b8a 0x25cc07c84630b4a) (w 0x1d8436487cd0f46 0x98413389cd0dd6 0x1bfc382870704ae 0x12840a983ed0786)))))))) (q (q (q (q (q (q (q (w 0xbf43f8809b0546 0x19403b89270972 0x246c48e88df0ac2 0x24640c78633005e) (w 0x1b418e864f0b06 0x3c02b89170076 0x240c035800300ba 0xee24980038006)) (q (w 0x12ac0e48a8d0015 0xec0b94077896a 0x1f602e85f1001e 0x6e007806b0036) (w 0x71203fc16300ed 0x241a042c0570076 0x1dc40a4087936a 0x20543e58167120a))) (q (q (w 0x1242a0871d1346 0x174043831d00d6 0x1ed418e85cf001e 0xec03e8057010a) (w 0x105201dc00f0006 0xe4202bc37f1766 0x16bc3b28729068e 0x1c744b980e501f2)) (q (w 0x1c1c4df87610d92 0x52404d82a30e0a 0x14542aa818f0c6a 0x2e41884085863a) (w 0x241c25b87b5010a 0x1ac485881501ae 0x15c4da840900fa 0x297401d848f122a)))) (q (q (q (w 0x17400d80030926 0xb741244003801e 0x18bc2684007800e 0xb32007c0030c6e) (w 0x28d402d401b838e 0x15e24d80028077 0xac1298625045d 0x98c16e808f03ee)) (q (w 0x89a015c1cf0592 0x64a02ec4ef0f12 0x1ae283832f02c2 0x1f6001862f055d) (w 0x21648b8019126d 0xc317863d0061 0x8c427580108063 0x6448c400b8016))) (q (q (w 0x12dc4894011928a 0x12640248057010f 0x640e840898006 0x231401588aa811f) (w 0x248400c89668057 0x215400c87bc8127 0x25e24c8002812b 0x103404dc0191229)) (q (w 0x26e04d8902813f 0x28640180190fe1 0xae481802b1211 0x2be32d832704d9) (w 0x240c40a805d120d 0x15c057831080bb 0x2ce04b80490112 0x542002c0051235))))) (q (q (q (q (w 0x2ee2d380b58ac6 0x18bc059800500ba 0xc04480570136 0x240a002c0970092) (w 0x25c024805700d6 0x174057802a80bb 0x26c0448005121e 0x1fba002c00300ae)) (q (w 0x2e402b805d85fe 0x1604b800500d7 0xc2ab800f00b9 0x1fba007c0030136) (w 0x2052057c8c504ba 0x240c059c8c501e6 0x25c007890f0092 0x1600280570112))) (q (q (w 0x3e462818b1155 0x32e51185af1661 0x12067c00f1209 0x1e2002c003092a) (w 0x1b7437a846d0002 0x158c37c86f302fa 0xc2432685d100fa 0x26fc4c187910f72)) (q (w 0x1c344bf871509b6 0x18bc144859b0afa 0x632d80030c6e 0x23f451082050621) (w 0x242446288ab000e 0x24142f886870006 0x1404b80890002 0x2bc481400180ae)))) (q (q (q (w 0xc1af82250092 0x15c000890f0056 0x600280970112 0xc24479808114d9) (w 0x167c4c189cd1322 0x12b432687930f22 0x18dc31785f10aae 0x2ba003c65b0006)) (q (w 0x240c007835f044a 0x124015c90f0006 0x22402b8001000e 0x26a000c005012e) (w 0x242c000800300ae 0x6001849500ae 0x15ba002c4950005 0xc18e862f074e))) (q (q (w 0x1ae04b806a800f 0xc18e862f14f1 0x8cc455407982a6 0xee403c8903102a) (w 0xc317831102a6 0x14035831d00ae 0x25c02480890002 0xc02b80050136)) (q (w 0x18bc018801e8003 0x2052002c31d0006 0x144558233000e 0x22aa002c9031216) (w 0x205456d82331066 0x1342003c0030166 0xc9c003802b0ae2 0xc31b862f0172)))))) (q (q (q (q (q (w 0x22400080051206 0xa3402b831100ae 0x26c00184950006 0xc24a800300ae) (w 0xe222815a8003 0x2bdc09580010529 0x86c33b812106ea 0x16a002c0010a32)) (q (w 0x12fc027854b084e 0x5409d82eb0846 0xb8c0d185190502 0x33410540078002) (w 0x171c1a787910892 0x10cc25b8026802b 0x1441d580a8803f 0x414982d903e2))) (q (q (w 0x126c00f840c804f 0xf3408d803a803f 0xe44b4402b88de 0x3414f4031803e) (w 0x3614982db0066 0x24ca019c12315fd 0x48c0198039896e 0x41a019c031003e)) (q (w 0x7c4e3403b936a 0xe6018801f0072 0x22ac066834f0289 0x20dc40a80c50012) (w 0x2314487890904d2 0x26d401d802f122a 0x13140aa84970002 0x1de400688ae8013)))) (q (q (q (w 0x24ac498806504d2 0x241449b88c90096 0xec4a58009096e 0xe401784c5136a) (w 0x40198031003e 0x2433380388013 0xc425b80710002 0x3624b892a8013)) (q (w 0x11c0fd816f00d1 0x98c0c9822103ee 0xb8c0d1800504f2 0x11a401040318002) (w 0xa5c06082b48043 0x2b5c0a98b7a8067 0x19d404d84b90fde 0x231201dc0090c56))) (q (q (w 0x243c01d89030062 0x40d2403b8576 0xa3424d803a808f 0x17cc470403b892a) (w 0x2b5c0a9870103fa 0x18f43158675069e 0x152025c7ef0cb6 0x5a4277813d17ba)) (q (w 0xa1425688150686 0x231400383031212 0x11bc25c80470096 0x18c33a89030136) (w 0x141c004862b0576 0xec24a849b0be2 0x173452a403b851a 0x13e01d821c8097))))) (q (q (q (q (w 0x9c40f7853f155d 0xc8401e81a304f2 0x2415d803111aa 0x258c02784b90ffe) (w 0xc6000803b1246 0x23e45cf817906a1 0x25ac14d801d17b6 0x9c400281ef0062)) (q (w 0x11bc0d1896304f2 0xec491804f008e 0x257c23940058002 0x171c028c94d0063) (w 0xc84237865b03fa 0x15e25c87ff0012 0x17dc4b786110ae9 0x2c744a688250c8e))) (q (q (w 0x13b439e808b019a 0x24190805712d6 0x13c25c87ff008e 0x142f8803b1246) (w 0x295c41240578002 0x4f2034c0cd01aa 0x20944cf84ef163a 0x1ae283834306be)) (q (w 0xa1c158830d0cf5 0x1c544c182c11182 0x1ac2af87b90f66 0x191c4b5865b00d2) (w 0xb8c003894d0302 0x142f8805711aa 0x19d4491804f008e 0x401d81a30012)))) (q (q (q (w 0x1e0008032800b 0x1fba002cae50009 0xa3404d84b909aa 0x1052019ca990936) (w 0x126c14681ad0cee 0x1dc419b8bca8077 0xca027c65b06a6 0xca01dc0090076)) (q (w 0x1c944c8804f0a66 0x193418f879b0f22 0x24c1a78adb11c2 0x18f4004862b0076) (w 0x24ac25c87f68067 0x126c188828c8077 0xce0198153009f 0xae40c381ed0135))) (q (q (w 0x1e3c050830d0216 0x1bb42b8862b13f2 0x29dc3cd872514c6 0x2401982690c7a) (w 0x79448440578002 0xcd401d40698136 0x17c4177806900ca 0x42c1b1403b84d2)) (q (w 0x404287f31802 0x2984089823c80d3 0x1fc43ee846f0056 0x61c00380690972) (w 0x57401d805d094a 0x1bb40c18a6300ae 0x9a43cd87990e4a 0x18f4004803314ee))))))) (q (q (q (q (q (q (w 0x1415d838903f2 0x2422015c4950002 0x16a019ca99032e 0x2b2c2728749014a) (w 0x11c06a80330cee 0x26c004828d0166 0xee24d890f1206 0x1ce2019c0d50065)) (q (w 0xd0c29b813d0c36 0x12b42e384ef02d2 0x241448488150376 0x15c446284990066) (w 0x1e444e6879b0e2a 0x2431e803b14ee 0xb0c39880528067 0x16b4218861b0d6e))) (q (q (w 0xd7410b853b0a6e 0x6ec25685c706ae 0xaec031891d1236 0x27343cd87150ae2) (w 0x18f453b87911322 0x26c004803b0066 0x126406889048067 0xac481803308de)) (q (w 0x1cec039402b800a 0x126c015403393ca 0x4943ff402b892a 0xac4e3403b8056) (w 0xc840a9839280a7 0x20c1eb804280af 0x2dc0cd86db0d42 0x1bac36480f90162)))) (q (q (q (w 0x35435187110e26 0x64c41287d7027e 0xaec03180f301fa 0x42b081bb00ca) (w 0x10c30189628087 0x196c02b88d500d6 0x24442b081bb0a66 0xd441cf81f88087)) (q (w 0x1bac2948187000e 0x2ea41a182bd0e22 0x40dd82bb0006 0x1ae1a6809880d3) (w 0x23540c081ab0bfd 0x504034896300d6 0x2e7c1fd8443104a 0x2f6c0668b1d01da))) (q (q (w 0x13b439e801d01ce 0x1474299804312d6 0x244400282bb0012 0x24cc023803b08de) (w 0x4015892300a6 0x11bc029893300a2 0x16572802b1246 0x9c0d6402b804a)) (q (w 0xee088804e804f 0x2b5c119883f1029 0x33c481809b0046 0x2431586750be2) (w 0x6a446240438002 0x6d44818001008e 0x18dc326879b0e4a 0x26c48780090c56))))) (q (q (q (q (w 0x1264146804300ba 0x3ac02d4043804e 0x146019804701c6 0xac01d849b0085) (w 0x9c54c8495000a 0x9e000802b014e 0x22ec49180510439 0x165728027000a)) (q (w 0x9e051805507a9 0x4056805f04dd 0xac56b83928057 0x24240dd8b6f102a) (w 0x12424b815d1156 0x11c091802f0cea 0x1ff201dc009000a 0xc8456b8ad50132))) (q (q (w 0x10e33a834f155e 0x22cc45c8ad102f5 0x16c1c181d50086 0xcc03980cd17c6) (w 0xec4da81c30972 0x48c01780090cea 0x1201dc005008e 0x3540a24043936a)) (q (w 0x2d22028c9bb102a 0x144280802b013a 0x2414487833102ba 0x11bc0178675122a) (w 0xac24b808c8057 0x34484402b8002 0x144015879480a3 0xc84025402b805e)))) (q (q (q (w 0x20a2025c7fd1046 0x51403583430396 0x12e40ea802f0096 0x824103404b8376) (w 0xd405f8b0f006e 0x13425c81cb0c9e 0x47c5ed8443005e 0x12c4a840358002)) (q (w 0xe0c01a8915117e 0x2f8c04e81db00b6 0x70c0198073019a 0x11c01d80430056) (w 0xbc00486750246 0x12015c389000a 0x6d4048403b8246 0x240c30286eb0e42))) (q (q (w 0x9a42ad848d122e 0xec0dd80431242 0xac48d88ad0012 0x2312015c005005e) (w 0x136000804b8cce 0x2062028c005092e 0x171c29e835f004e 0x11bc0dd80511262)) (q (w 0x14017894b008e 0xbc00680090cb6 0x14f2006c005009a 0x6ec2e3880f06be) (w 0xcc19788d307c2 0x2432d800d0cce 0x14017894b008e 0x408c400d8002)))))) (q (q (q (q (q (w 0xf840ed8034804f 0xcc46c8be3013a 0x19d433381c300e6 0x14023802f0012) (w 0x14401340338002 0xec021800d0066 0x2292006c0050056 0xac002800d0cce)) (q (w 0x199c002400d8002 0xac00688c70002 0xaf44d98bf6801b 0x124c0dd87ef15ae) (w 0x157c487402781b6 0x6ec15e87150f72 0x2cd400480db0926 0x10c1a78005005e))) (q (q (w 0x32015c03b001a 0x25fc3064033891e 0x2ec438d85c5006b 0x1fbc1a189bb036a) (w 0x243c48284b9004e 0x19d401987831296 0x1401786450012 0x124c02180db0056)) (q (w 0x2601d81bb001a 0xbc0048b350019 0x1b840064009800a 0x124c02540098012) (w 0x4004800d000a 0xe3c08488168013 0x249c36c834306aa 0x4011802f1236)))) (q (q (q (w 0x142928008801b 0x415840058002 0xae00082b48013 0xffa019c0010565) (w 0x416b403b8002 0x11e00083328087 0x42a025c0010571 0x4060404d8002)) (q (w 0x14e00080c880a3 0x114202ac0010525 0x4225405d8002 0x1a6000849c80bf) (w 0x15da035c0010459 0x426540718002 0x1e6000822a80e7 0x91a03ec00103d5))) (q (q (w 0x420340818002 0x226000825a8107 0x1492045c0010505 0x4333408d8002) (w 0x25e000854a8123 0xab204cc0010b01 0x401b409b8002 0x27600082ce806f)) (q (w 0xb9a050c00105a9 0x417140a38002 0x1d60008074814b 0x8a053c0010341) (w 0x416c40238002 0x2b6000819c8153 0x5a057c0010185 0x40f840178002))))) (q (q (q (q (w 0x6000810c8173 0x27205fc6790c81 0x29404e40c18076 0x31632186ac8187) (w 0x25a2064c0a30ca5 0x2444a640cf8f6a 0x10d449140d3919a 0x216042893281ab)) (q (w 0x22ea06bc2690801 0x12206cc6370c86 0x20c02d40dd95fe 0x14c02d40df812e) (w 0x29c01540e180a2 0x38c04d40e580a6 0x2e4072805b00a2 0x12a028c0550152))) (q (q (w 0x406f404b814e 0x26e05280550172 0x25c02d80530095 0x1f406480dc8097) (w 0xd0415e4053800a 0x121424180cd07a2 0x14c02440978376 0x14e03581b08093)) (q (w 0x241a024ca5d0091 0x122035c0050936 0x144a180b9896e 0x37e264824c819b) (w 0x232c02b84b90fe9 0x194c04889390146 0x1240358941005e 0x2502051c005019a)))) (q (q (q (w 0x28c458806b011a 0x18b406540a3800a 0x2ba065c6d30aa2 0xa42023c047070e) (w 0x2be002846f00e6 0x1572027c4d5009d 0x13c2b4846f01a2 0x140518049003e)) (q (w 0x1d61198074809f 0xa3c0c680cb0951 0x138426d823f0c36 0x145c35180c50b2e) (w 0x1c5415d806303ba 0x1e4c4c1875d0f36 0x18dc051862d0c9a 0x126c05940638cb6))) (q (q (w 0x7c027804900c6 0x1cc016805a80c7 0x6cc0fb80c7014e 0x2b3c3dc87150d46) (w 0x142a6863706be 0x1ad42e2808711ea 0x30c0528263008e 0x124343832f096e)) (q (w 0x15ac002854d0576 0x28c03185510ad2 0x126c007402d809e 0x6b4016804f0092) (w 0x384255866a801f 0x11bc2778a3512be 0x126c487402d800a 0x12dc067400f801e))))))))) (q (q (q (q (q (q (q (w 0x18e0248507009f 0x124283800f009d 0x21e25c8048809f 0x1ffc01e832116f5) (w 0x3c3188087007b 0x2ba053c04f0146 0x30c02482bb06e2 0x14e439340b38092)) (q (w 0x143c4af894d0b1a 0xd7c33a84b508e6 0x14024819308de 0x235441280a30166) (w 0x3cc007804f014e 0x3c02480a711aa 0x64c28680ae814f 0x25a059c0490576))) (q (q (w 0xd3c5bd8ad50a2a 0x181a04bc6310cea 0x1d9c12b875d1536 0x25c0698af916c2) (w 0x2245cf8a61077e 0x2f8c08f83d10886 0x190c318846f17b6 0x8e409f8235005e)) (q (w 0x58c0b38a830092 0x8d405984ef0472 0x3c0518049014e 0x18c45504089809e) (w 0xe84255800a812f 0x1cc14f8083096a 0x2354021808b08de 0x21c3ff8141012e)))) (q (q (q (w 0x12445d882500aa 0x13c33a800f0146 0x2ba041c0050112 0x21c56880290992) (w 0x229431f814906aa 0x244046880d1166 0x196c33a8083005e 0x122014c089009e)) (q (w 0x27c42084083830a 0x229456887e70f86 0x8e4046816302ce 0x13bc0418091046a) (w 0x3c02480890052 0x13c318865b0cea 0x15b448840298146 0x2260a080968107))) (q (q (w 0x154c06985dd08e5 0x98c02386b51222 0x23542a686750d0e 0x1243ff88250112) (w 0x26a023c083000a 0x11c04b88d50106 0x11e3ff88250282 0x30a01ec03d1175)) (q (w 0x8cc01e40838106 0x21c023808311aa 0x13c318800f0092 0x153432780290146) (w 0x2240b240298052 0x248c051804f102e 0xa404387f1001e 0x15c06088c6808f))))) (q (q (q (q (w 0x21c3f88047046a 0x23445680d5009e 0xa4024800f1246 0x3c06489628053) (w 0xbc10140478052 0x11c02bc005009f 0x3e014800f12c6 0x10c04e402995ca)) (q (w 0x14029802a808f 0x14e11a80288057 0x9c05f807f1029 0x2ac01789090376) (w 0x124c1a78049096e 0x14c014800f0dc2 0x3c2498172804f 0xa404680270052))) (q (q (w 0xca007c00f1042 0x544844027809a 0x205200ac00f0936 0xb424d80af01be) (w 0x1e6c38a80150092 0x158c31387911322 0x9400780d900d6 0xf2012c063002b)) (q (w 0x12e400289410c62 0x560248025002a 0x1d2012c38900a1 0x3c024802501ae) (w 0x23f429a4025802a 0x9438f89c50936 0x96002800f0c6e 0x141c01280b9019d)))) (q (q (q (w 0x25c0cf40298092 0x144a080230092 0x54014802500b2 0x80c06440158092) (w 0x96017800f0be2 0x1b400ac015000a 0x18c405a89228053 0x246400780290b4e)) (q (w 0xb92016c005002a 0x10ac3ae81bf07d6 0x70413287b30626 0x53c267855f0672) (w 0x171c2a785151602 0x169c016802f1236 0x246400780290cb6 0x141a78015123a))) (q (q (w 0x20ea016c015115a 0x158c10f830d004e 0xb405480550712 0x3c01485a70c62) (w 0x9e00280151232 0x133c189831f0081 0x6cc16683430e02 0x153c28a814f156e)) (q (w 0x9c06a863f0b8e 0xa432d86310b4e 0x247448c800f0152 0x8c02a82bb002a) (w 0x542011c005005a 0x246431885a70ace 0xa40078023002a 0xc3402f4027800a)))))) (q (q (q (q (q (w 0x248c06a800d04fe 0x8c1348029004e 0x1a1c00a8919005a 0xe2006c005001e) (w 0x13c01f40158192 0x3c00a85f1003e 0x1aa00ac0050092 0x3c00a862b0176)) (q (w 0x250404888ca803f 0x1ec4624023800a 0x235401780d31672 0x3401186310be2) (w 0x1ec4884027801e 0x3c011854f0c62 0xc2011c091001a 0x8c069804908de))) (q (q (w 0x3400f80270122 0x18c405a401f802a 0x3c00f89190b4e 0x182011c005002a) (w 0x196c22981c106be 0x5bc3e6854f0b4e 0x541d48169102e 0xec06a800f1232)) (q (w 0x3446380231246 0x240c002801f0092 0x140128ae5003e 0x6000804a801b) (w 0x3e002806b1281 0x25200acaff0109 0x2c01b401f801a 0x110c1fd81331056)))) (q (q (q (w 0x7407084ed17b6 0x258a005c00508de 0x29841df800b023a 0x74198832101c2) (w 0x11bc05087ff01ce 0x3c29983f90972 0x2bfc04280390cea 0x3400f896b1246)) (q (w 0x293a005cae5000a 0x6a007c05b00e2 0x6e054805506fa 0x172007c0e1001d) (w 0x11410880ad03ea 0x3c0e682d1059a 0x2a402a80e50102 0x3442a400f8036))) (q (q (w 0x6600c81ac8037 0x50c00a401b8036 0x6c4a6896b1246 0x21200ac00d0016) (w 0x248c00a89c7002e 0x2c00d894d12d6 0x7d2005cae5001a 0x1c004805b008a)) (q (w 0x2a003c0a900aa 0x3448a40098192 0x3442a896a8017 0x2ba00dc08f002b) (w 0x2940e884ed0026 0x2bfc00d88d51266 0x1a009c0150012 0xb341688839015a))))) (q (q (q (q (w 0x1540728009039e 0x26400040078152 0x2a400383f9001e 0x32400280150026) (w 0x241452e807c8003 0xeba003c0050002 0x1cf40c98223003a 0x14039864f08de)) (q (w 0x454180668013 0x1bbc42c8416801f 0x16943b987771662 0x95c12c86070bae) (w 0x1fbc56b8021071a 0x1714007846302d6 0x2be44218aeb07b2 0x1d74375876b0e36))) (q (q (w 0x1c34388897f0da2 0x20544dd81491486 0x155446d890b121e 0x18c445586470376) (w 0x14000800d120e 0xaf4120812c8027 0x2dc05883d9057e 0x11fc037897f006a)) (q (w 0x1b9c372865716c2 0x1f2c00787ef04ce 0x4fc0b384b91506 0x240c06d80030026) (w 0x6ec32386310012 0x102405585150aaa 0x241c00c8911096e 0x2c48788db1216)))) (q (q (q (w 0x1400088ab000e 0x1e00c89108007 0xe005800302e6 0x2c001808d000d) (w 0x1e24986008007 0x26237850d0521 0x2f6c3ed83d10e69 0x64c00484ef02ce)) (q (w 0x25443c18073124e 0x22fc24d896b005e 0x34000894500ca 0x2344b54009800a) (w 0x12400180090936 0x4c414d4009801a 0x13b40c980af096a 0x118c55a400b8e7a))) (q (q (w 0xfb42e287cd1662 0x2be4421825704ce 0x1d74375876b03d2 0x19452a870d0e22) (w 0x18c40dd8553017a 0x14000891900da 0x210c15b838c801f 0x1b9437589cd0e42)) (q (w 0x59c3e682670c0a 0x12e403b883b027e 0x154c0dd800f102e 0x22b406a891900da) (w 0x14000800b0712 0x24001849b0926 0x126c001400f8092 0x9f40bb81d28027))))))) (q (q (q (w 0x8cc0c9817108e6 0x404684b90556 0xe24046801303a2 0x2600780490012) (w 0x236424d809112d5 0x3e00680090006 0xc007800b000d 0xaa003c0090092)) (q (w 0x11c07084ed01de 0x10c034809900f2 0x154046849b11aa 0x24003800f0002) (w 0x2003c0490006 0x1244049400980ae 0xc003800912c6 0x27c4884003801a))) (q (q (w 0x3400185f10012 0x140088940800f 0x1ccc3ff4009801a 0x126c01f400b8972) (w 0x3c00d800a801f 0x12400380030012 0x1e00384930002 0x1400085f1009d)) (q (w 0x1e00380018006 0x5c0398bdd0401 0xc1c00284ed08de 0x37400d88d512d6) (w 0x3400380030be2 0x2 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2742611 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3959,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1061 85),(R u101 Z1892 101),Z2898⟩,⟨⟨Z300,Z4031,Z300,Z300⟩,Z1226,Z2196,(R (R Z3184 u46 46) u64 64)⟩,⟨⟨(R Z643 u5 5),Z4102,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u85 Z1482 85),Z2427,Z3564⟩,⟨(R u85 (R u65 Z868 65) 85),Z1599,Z2682,Z3829⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3976,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1086 21),(R u110 (R u101 Z1936 101) 110),(R u121 Z2940 121)⟩,⟨⟨(R u1 Z408 1),Z4048,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1296,(R u110 (R u101 Z2304 101) 110),Z3317⟩,⟨⟨(R u110 Z715 110),Z4129,(R u110 Z715 110),(R u110 Z715 110)⟩,Z1516,Z2563,Z3617⟩,⟨Z923,Z1646,(R u101 (R u85 Z2745 85) 101),Z3873⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3994 u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1144 21),(R u101 Z1995 101),(R u57 Z3011 57)⟩,⟨⟨(R u106 Z495 106),Z4065,(R u106 Z495 106),(R u106 Z495 106)⟩,(R Z1364 u28 28),(R u110 (R u106 Z2372 106) 110),Z3432⟩,⟨⟨(R u12 Z778 12),Z4145,(R u12 Z778 12),(R u12 Z778 12)⟩,Z1550,Z2630,Z3665⟩,⟨Z956,Z1724,Z2803,Z3901⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4013,(R u12 Z159 12),(R u12 Z159 12)⟩,Z1193,Z2053,(R u57 Z3117 57)⟩,⟨⟨Z551,Z4084,Z551,Z551⟩,Z1429,Z2402,Z3500⟩,⟨⟨Z806,Z4161,Z806,Z806⟩,Z1573,Z2657,Z3780⟩,⟨Z990,Z1810,Z2840,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3963,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1066 85),(R u101 Z1898 101),(R Z2910 u128 128)⟩,⟨⟨Z331,Z4035,Z331,Z331⟩,(R u57 Z1239 57),(R (R Z2221 u108 108) u123 123),(R Z3232 u64 64)⟩,⟨⟨Z648,(R Z4107 u100 100),Z648,Z648⟩,(R u85 Z1493 85),(R u44 Z2440 44),Z3570⟩,⟨Z894,Z1606,Z2691,Z3835⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3980,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1105 85),Z1958,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u65 Z443 65),Z4052,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1312 u28 28),(R u101 Z2322 101),Z3325⟩,⟨⟨Z737,Z4133,Z737,Z737⟩,Z1520,(R Z2588 u122 122),Z3632⟩,⟨Z927,(R Z1657 u128 128),Z2766,Z3877⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4000,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1159 85),(R u101 Z1999 101),(R u57 Z3015 57)⟩,⟨⟨(R u106 Z505 106),Z4070,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1375,Z2382,Z3437⟩,⟨⟨(R u12 Z783 12),Z4149,(R u12 Z783 12),(R u12 Z783 12)⟩,Z1557,(R Z2644 u123 123),Z3721⟩,⟨Z968,(R u106 Z1756 106),Z2812,Z3905⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4017,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,Z1200,(R u57 Z2076 57),(R u121 Z3137 121)⟩,⟨⟨Z557,Z4088,Z557,Z557⟩,Z1438,Z2412,Z3510⟩,⟨⟨Z813,Z4165,Z813,Z813⟩,Z1584,Z2661,Z3787⟩,⟨(R Z1014 u28 28),(R Z1815 u100 100),Z2851,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3967,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1906 37),(R u57 Z2918 57)⟩,⟨⟨Z344,Z4040,Z344,Z344⟩,(R u57 Z1251 57),(R u44 Z2231 44),(R Z3236 u64 64)⟩,⟨⟨Z671,(R Z4111 u100 100),Z671,Z671⟩,Z1503,(R (R Z2486 u108 108) u128 128),Z3577⟩,⟨Z899,(R (R Z1629 u28 28) u64 64),(R Z2699 u100 100),Z3858⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3984,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1111 85),(R u37 Z1969 37),(R u57 Z2951 57)⟩,⟨⟨(R u12 Z460 12),Z4057,(R u12 Z460 12),(R u12 Z460 12)⟩,(R Z1336 u122 122),(R u110 (R u106 Z2361 106) 110),Z3337⟩,⟨⟨Z756,Z4137,Z756,Z756⟩,Z1533,(R Z2593 u122 122),Z3644⟩,⟨Z932,(R u37 (R u1 Z1672 1) 37),Z2771,Z3881⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4004,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1169 85),Z2025,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨(R u12 Z515 12),Z4074,(R u12 Z515 12),(R u12 Z515 12)⟩,(R Z1391 u123 123),Z2390,Z3452⟩,⟨⟨(R u12 Z788 12),Z4153,(R u12 Z788 12),(R u12 Z788 12)⟩,Z1561,Z2649,Z3756⟩,⟨Z980,Z1765,Z2823,Z3910⟩⟩,⟨⟨⟨Z262,Z4021,Z262,Z262⟩,Z1215,(R u121 (R u106 Z2096 106) 121),(R u121 Z3150 121)⟩,⟨⟨(R u12 Z566 12),Z4093,(R u12 Z566 12),(R u12 Z566 12)⟩,(R u21 Z1449 21),Z2416,Z3519⟩,⟨(R Z824 u76 76),Z1588,Z2665,Z3816⟩,⟨Z1033,(R u44 Z1827 44),Z2859,Z3951⟩⟩⟩,⟨⟨⟨⟨Z35,Z3972,Z35,Z35⟩,(R u21 Z1080 21),(R u37 Z1915 37),(R u57 Z2925 57)⟩,⟨⟨Z401,Z4044,Z401,Z401⟩,(R u121 Z1274 121),(R u44 (R u12 Z2242 12) 44),(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u110 Z707 110),Z4125,(R u110 Z707 110),(R u110 Z707 110)⟩,Z1511,(R u121 Z2516 121),Z3613⟩,⟨Z906,Z1638,(R u37 (R u21 Z2719 21) 37),Z3862⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3988,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1133 21),(R u101 Z1985 101),(R u57 Z3001 57)⟩,⟨⟨(R u12 Z471 12),Z4061,(R u12 Z471 12),(R u12 Z471 12)⟩,(R Z1340 u122 122),(R u110 (R u106 Z2368 106) 110),Z3378⟩,⟨⟨Z773,Z4141,Z773,Z773⟩,Z1542,Z2618,Z3652⟩,⟨Z944,(R u101 (R u65 Z1698 65) 101),Z2795,Z3886⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4009,(R u12 Z150 12),(R u12 Z150 12)⟩,Z1187,Z2046,Z3105⟩,⟨⟨(R u12 Z520 12),Z4078,(R u12 Z520 12),(R u12 Z520 12)⟩,Z1422,Z2395,Z3465⟩,⟨⟨(R u12 Z794 12),Z4157,(R u12 Z794 12),(R u12 Z794 12)⟩,Z1569,Z2653,Z3774⟩,⟨Z985,Z1785,Z2832,Z3916⟩⟩,⟨⟨⟨Z287,Z4026,Z287,Z287⟩,Z1221,(R u106 Z2152 106),(R Z3180 u64 64)⟩,⟨⟨(R (R u12 Z586 12) u28 28),Z4098,(R (R u12 Z586 12) u28 28),(R (R u12 Z586 12) u28 28)⟩,(R u21 Z1467 21),Z2421,Z3525⟩,⟨(R u21 (R u1 Z842 1) 21),Z1595,Z2675,Z3825⟩,⟨Z1040,(R u37 (R Z1888 u5 5) 37),(R Z2881 u64 64),Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3960,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1062 85),(R u101 Z1894 101),(R Z2906 u128 128)⟩,⟨⟨Z305,Z4032,Z305,Z305⟩,Z1230,(R (R Z2217 u108 108) u123 123),(R u110 Z3192 110)⟩,⟨⟨(R Z644 u5 5),(R Z4104 u100 100),(R Z644 u5 5),(R Z644 u5 5)⟩,(R u85 Z1487 85),Z2428,Z3566⟩,⟨(R u85 (R u65 Z873 65) 85),Z1600,Z2684,Z3830⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3977,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1102,(R u101 Z1937 101),(R u121 Z2941 121)⟩,⟨⟨(R u65 Z434 65),Z4049,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1309 u28 28),(R u110 (R u101 Z2310 101) 110),Z3318⟩,⟨⟨Z718,Z4130,Z718,Z718⟩,Z1517,Z2565,Z3618⟩,⟨Z924,(R Z1654 u128 128),(R u101 (R u85 Z2746 85) 101),Z3874⟩⟩,⟨⟨⟨Z113,Z3997,Z113,Z113⟩,(R u21 Z1145 21),(R u101 Z1996 101),(R u57 Z3012 57)⟩,⟨⟨Z502,Z4066,Z502,Z502⟩,(R Z1365 u28 28),(R u110 (R u106 Z2373 106) 110),Z3433⟩,⟨⟨Z779,Z4146,Z779,Z779⟩,Z1553,Z2639,Z3668⟩,⟨Z957,Z1728,Z2804,Z3902⟩⟩,⟨⟨⟨Z160,Z4014,Z160,Z160⟩,Z1194,Z2057,(R u57 Z3118 57)⟩,⟨⟨Z554,Z4085,Z554,Z554⟩,Z1431,Z2404,Z3501⟩,⟨⟨Z807,Z4162,Z807,Z807⟩,Z1580,Z2658,Z3783⟩,⟨Z992,Z1811,Z2841,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3964,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1068 85),(R u101 Z1901 101),(R Z2911 u128 128)⟩,⟨⟨Z333,Z4036,Z333,Z333⟩,(R u57 Z1242 57),(R Z2222 u123 123),(R Z3233 u64 64)⟩,⟨⟨(R Z668 u69 69),(R Z4108 u100 100),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1496,(R (R Z2459 u46 46) u64 64),Z3572⟩,⟨Z896,Z1608,(R Z2696 u100 100),Z3839⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3981,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1106 85),(R u37 Z1959 37),(R u57 Z2947 57)⟩,⟨⟨(R u65 Z446 65),(R Z4053 u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1314 u28 28),(R u110 (R u106 Z2356 106) 110),Z3327⟩,⟨⟨Z740,Z4134,Z740,Z740⟩,Z1527,(R Z2589 u122 122),Z3635⟩,⟨Z928,(R Z1658 u128 128),Z2767,Z3878⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4001,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1166 85),Z2009,Z3052⟩,⟨⟨(R Z506 u76 76),Z4071,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1384,Z2385,Z3439⟩,⟨⟨(R u12 Z784 12),Z4150,(R u12 Z784 12),(R u12 Z784 12)⟩,Z1558,(R Z2646 u123 123),Z3724⟩,⟨Z969,Z1757,Z2813,(R Z3906 u100 100)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4018,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,Z1201,(R u57 Z2083 57),(R u121 Z3138 121)⟩,⟨⟨Z558,Z4089,Z558,Z558⟩,(R Z1441 u76 76),Z2413,Z3512⟩,⟨⟨Z818,Z4166,Z818,Z818⟩,Z1585,Z2662,Z3789⟩,⟨(R Z1015 u28 28),Z1819,Z2852,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3968,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1076,(R u37 Z1908 37),(R u57 Z2919 57)⟩,⟨⟨Z369,Z4041,Z369,Z369⟩,(R u121 Z1265 121),(R u44 (R u12 Z2232 12) 44),Z3251⟩,⟨⟨Z677,(R Z4112 u100 100),Z677,Z677⟩,Z1504,Z2488,Z3578⟩,⟨Z901,(R (R Z1631 u28 28) u64 64),Z2700,Z3859⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3985,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1130 21),(R u37 Z1970 37),(R u57 Z2953 57)⟩,⟨⟨(R u12 Z462 12),Z4058,(R u12 Z462 12),(R u12 Z462 12)⟩,(R Z1337 u122 122),(R u110 (R u106 Z2362 106) 110),Z3339⟩,⟨⟨Z762,Z4138,Z762,Z762⟩,Z1537,Z2594,Z3645⟩,⟨Z936,(R u37 (R u1 Z1677 1) 37),Z2776,Z3882⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4006,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1170 85),Z2030,(R (R (R (R Z3101 u108 108) u122 122) u123 123) u128 128)⟩,⟨⟨(R u12 Z517 12),Z4075,(R u12 Z517 12),(R u12 Z517 12)⟩,(R Z1392 u123 123),Z2391,Z3456⟩,⟨⟨(R u12 Z789 12),Z4154,(R u12 Z789 12),(R u12 Z789 12)⟩,Z1562,Z2650,Z3759⟩,⟨Z981,Z1771,Z2824,Z3913⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4022 u100 100),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1217,(R u121 (R u106 Z2100 106) 121),Z3155⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4095,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,(R u21 Z1452 21),Z2417,Z3521⟩,⟨(R Z826 u76 76),Z1589,Z2666,Z3820⟩,⟨Z1035,(R u44 Z1833 44),Z2860,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3973,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1081 21),(R u101 Z1932 101),(R u57 Z2927 57)⟩,⟨⟨Z402,Z4045,Z402,Z402⟩,(R u121 Z1277 121),(R u44 (R u12 Z2243 12) 44),(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u110 Z712 110),Z4126,(R u110 Z712 110),(R u110 Z712 110)⟩,Z1512,Z2537,Z3614⟩,⟨Z908,Z1640,(R u37 (R u21 Z2720 21) 37),Z3864⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3991,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1140 21),(R u101 Z1986 101),(R u57 Z3002 57)⟩,⟨⟨(R u12 Z473 12),Z4062,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1341,(R u110 Z2369 110),Z3390⟩,⟨⟨Z774,Z4142,Z774,Z774⟩,Z1543,Z2619,Z3653⟩,⟨Z945,(R u101 (R u65 Z1703 65) 101),Z2796,Z3896⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4010,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1188,Z2047,(R u57 Z3106 57)⟩,⟨⟨(R u12 Z522 12),(R Z4079 u100 100),(R u12 Z522 12),(R u12 Z522 12)⟩,Z1424,Z2398,Z3488⟩,⟨⟨(R u12 Z795 12),Z4158,(R u12 Z795 12),(R u12 Z795 12)⟩,Z1570,Z2654,Z3775⟩,⟨Z986,Z1787,Z2837,Z3917⟩⟩,⟨⟨⟨Z288,Z4027,Z288,Z288⟩,Z1223,(R (R (R u106 Z2167 106) u108 108) u122 122),(R (R Z3181 u46 46) u64 64)⟩,⟨⟨Z619,Z4099,Z619,Z619⟩,Z1470,Z2424,Z3528⟩,⟨(R u21 (R u1 Z847 1) 21),Z1596,Z2677,Z3826⟩,⟨Z1041,(R u101 Z1889 101),(R Z2883 u64 64),Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3961,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1064 85),(R u101 Z1895 101),(R Z2907 u128 128)⟩,⟨⟨Z308,Z4033,Z308,Z308⟩,Z1231,(R (R Z2219 u108 108) u123 123),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z645,(R Z4105 u100 100),Z645,Z645⟩,(R u85 Z1488 85),Z2432,Z3568⟩,⟨(R u85 (R u65 Z875 65) 85),Z1603,Z2686,Z3832⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3978,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1103 85),(R u110 (R u101 Z1939 101) 110),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z440 65),Z4050,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1310 u28 28),(R u110 (R u101 Z2311 101) 110),Z3321⟩,⟨⟨Z735,Z4131,Z735,Z735⟩,Z1518,Z2567,Z3619⟩,⟨Z925,(R Z1655 u128 128),Z2753,Z3875⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3998,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1156 85),(R u101 Z1997 101),(R u57 Z3013 57)⟩,⟨⟨(R u106 Z503 106),(R Z4067 u100 100),(R u106 Z503 106),(R u106 Z503 106)⟩,(R Z1366 u28 28),(R u110 (R u106 Z2374 106) 110),Z3434⟩,⟨⟨Z780,Z4147,Z780,Z780⟩,Z1554,(R Z2641 u123 123),Z3670⟩,⟨Z962,(R Z1734 u42 42),Z2806,Z3903⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4015,(R u12 Z161 12),(R u12 Z161 12)⟩,Z1197,(R Z2058 u100 100),(R u57 Z3124 57)⟩,⟨⟨Z555,Z4086,Z555,Z555⟩,Z1433,Z2409,Z3508⟩,⟨⟨Z811,Z4163,Z811,Z811⟩,Z1582,Z2659,Z3784⟩,⟨(R Z1011 u28 28),(R Z1813 u100 100),Z2849,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3965,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1069 85),(R u101 (R Z1904 u69 69) 101),(R u57 Z2914 57)⟩,⟨⟨Z334,Z4037,Z334,Z334⟩,(R u57 Z1245 57),(R u44 Z2228 44),(R Z3234 u64 64)⟩,⟨⟨(R Z669 u69 69),(R Z4109 u100 100),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1500,(R u110 Z2465 110),Z3574⟩,⟨Z897,(R Z1627 u28 28),(R Z2697 u100 100),Z3841⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3982,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1107 85),(R u37 Z1960 37),(R u57 Z2948 57)⟩,⟨⟨Z455,Z4055,Z455,Z455⟩,Z1317,(R u110 Z2358 110),Z3328⟩,⟨⟨Z747,Z4135,Z747,Z747⟩,Z1529,(R Z2591 u122 122),Z3639⟩,⟨Z929,Z1659,Z2768,Z3879⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4002,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1167 85),Z2011,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨Z512,Z4072,Z512,Z512⟩,(R Z1389 u123 123),Z2386,Z3446⟩,⟨⟨Z786,Z4151,Z786,Z786⟩,Z1559,Z2647,Z3735⟩,⟨Z970,(R u106 Z1758 106),Z2814,Z3908⟩⟩,⟨⟨⟨Z258,Z4019,Z258,Z258⟩,Z1202,(R Z2086 u42 42),(R u121 Z3143 121)⟩,⟨⟨(R Z559 u76 76),Z4090,(R Z559 u76 76),(R Z559 u76 76)⟩,(R Z1444 u76 76),Z2414,Z3515⟩,⟨⟨Z819,Z4167,Z819,Z819⟩,Z1586,Z2663,Z3792⟩,⟨Z1020,(R u44 Z1820 44),Z2855,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3969 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1077 21),(R u37 Z1911 37),(R u57 Z2922 57)⟩,⟨⟨Z378,Z4042,Z378,Z378⟩,(R u121 Z1268 121),(R u44 (R u12 Z2233 12) 44),Z3252⟩,⟨⟨(R Z694 u46 46),(R Z4113 u100 100),(R Z694 u46 46),(R Z694 u46 46)⟩,Z1507,(R u57 Z2490 57),Z3579⟩,⟨Z903,(R (R Z1632 u28 28) u64 64),(R u37 (R u21 Z2710 21) 37),Z3860⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3986,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1131 21),(R u37 Z1972 37),(R u57 Z2955 57)⟩,⟨⟨Z465,Z4059,Z465,Z465⟩,(R Z1338 u122 122),(R u110 (R u106 Z2366 106) 110),Z3341⟩,⟨⟨Z767,Z4139,Z767,Z767⟩,Z1539,Z2615,Z3649⟩,⟨Z941,(R u37 (R u1 Z1678 1) 37),Z2791,Z3883⟩⟩,⟨⟨⟨Z141,Z4007,Z141,Z141⟩,Z1180,Z2031,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R u12 Z518 12),Z4076,(R u12 Z518 12),(R u12 Z518 12)⟩,(R Z1393 u123 123),Z2392,Z3458⟩,⟨⟨(R u12 Z790 12),Z4155,(R u12 Z790 12),(R u12 Z790 12)⟩,Z1563,Z2651,Z3762⟩,⟨Z982,Z1773,Z2829,Z3914⟩⟩,⟨⟨⟨Z284,Z4024,Z284,Z284⟩,Z1218,(R u121 Z2102 121),Z3158⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4096,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,(R u21 Z1461 21),Z2418,Z3522⟩,⟨Z830,Z1591,Z2667,Z3823⟩,⟨Z1036,(R u44 Z1836 44),Z2863,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3974,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1083 21),(R u110 (R u101 Z1933 101) 110),(R u57 Z2929 57)⟩,⟨⟨Z403,Z4046,Z403,Z403⟩,Z1282,(R u37 Z2296 37),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u110 Z713 110),Z4127,(R u110 Z713 110),(R u110 Z713 110)⟩,Z1513,Z2541,Z3615⟩,⟨Z920,Z1643,(R u101 (R u85 Z2736 85) 101),Z3866⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3992,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1141 21),(R u101 Z1987 101),(R u57 Z3003 57)⟩,⟨⟨Z491,Z4063,Z491,Z491⟩,(R Z1362 u28 28),(R u110 Z2370 110),Z3395⟩,⟨⟨Z775,Z4143,Z775,Z775⟩,Z1544,Z2620,Z3660⟩,⟨Z946,(R u101 (R u65 Z1704 65) 101),Z2797,Z3897⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4011,(R u12 Z156 12),(R u12 Z156 12)⟩,Z1189,Z2051,(R u57 Z3111 57)⟩,⟨⟨Z531,(R Z4080 u100 100),Z531,Z531⟩,Z1425,Z2399,Z3491⟩,⟨⟨(R u12 Z796 12),Z4159,(R u12 Z796 12),(R u12 Z796 12)⟩,Z1571,Z2655,Z3776⟩,⟨Z988,Z1808,Z2838,Z3940⟩⟩,⟨⟨⟨Z290,Z4029,Z290,Z290⟩,Z1224,Z2170,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨Z621,Z4100,Z621,Z621⟩,(R u85 Z1475 85),Z2425,Z3545⟩,⟨(R u21 (R u1 Z849 1) 21),Z1597,Z2678,Z3827⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1890 101),(R Z2884 u64 64),Z3957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3962,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1065 85),(R u101 Z1896 101),(R Z2909 u128 128)⟩,⟨⟨(R Z323 u5 5),Z4034,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1235,(R (R Z2220 u108 108) u123 123),Z3211⟩,⟨⟨Z647,(R Z4106 u100 100),Z647,Z647⟩,(R u85 Z1490 85),Z2435,Z3569⟩,⟨Z883,Z1605,Z2688,Z3833⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3979,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1104 85),(R u110 (R u101 Z1940 101) 110),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z441 65),Z4051,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1311 u28 28),(R u101 Z2316 101),Z3322⟩,⟨⟨Z736,Z4132,Z736,Z736⟩,Z1519,Z2583,Z3620⟩,⟨Z926,(R Z1656 u128 128),Z2764,Z3876⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3999,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1157 85),(R u101 Z1998 101),(R u57 Z3014 57)⟩,⟨⟨(R u106 Z504 106),Z4069,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1373,(R u110 Z2379 110),Z3436⟩,⟨⟨(R u12 Z782 12),Z4148,(R u12 Z782 12),(R u12 Z782 12)⟩,Z1556,(R Z2642 u123 123),Z3701⟩,⟨Z967,(R u106 Z1755 106),Z2811,Z3904⟩⟩,⟨⟨⟨Z179,Z4016,Z179,Z179⟩,Z1199,(R Z2060 u100 100),(R u121 Z3132 121)⟩,⟨⟨Z556,Z4087,Z556,Z556⟩,Z1435,Z2411,Z3509⟩,⟨⟨Z812,Z4164,Z812,Z812⟩,Z1583,Z2660,Z3786⟩,⟨(R Z1013 u28 28),(R Z1814 u100 100),Z2850,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3966,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1073 85),Z1905,(R u57 Z2915 57)⟩,⟨⟨Z335,(R Z4038 u100 100),Z335,Z335⟩,(R u57 Z1248 57),(R u44 (R u12 Z2230 12) 44),(R Z3235 u64 64)⟩,⟨⟨(R Z670 u69 69),(R Z4110 u100 100),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1501,(R u110 Z2476 110),Z3575⟩,⟨Z898,(R (R Z1628 u28 28) u64 64),(R Z2698 u100 100),Z3854⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3983,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1109 85),(R u37 Z1961 37),(R u57 Z2950 57)⟩,⟨⟨Z459,Z4056,Z459,Z459⟩,Z1328,(R u110 Z2359 110),Z3331⟩,⟨⟨Z749,Z4136,Z749,Z749⟩,Z1532,(R Z2592 u122 122),Z3641⟩,⟨Z930,(R u37 (R u1 Z1666 1) 37),Z2770,Z3880⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4003,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1168 85),Z2019,(R (R (R (R Z3099 u108 108) u122 122) u123 123) u128 128)⟩,⟨⟨(R u12 Z513 12),Z4073,(R u12 Z513 12),(R u12 Z513 12)⟩,(R Z1390 u123 123),Z2388,Z3447⟩,⟨⟨Z787,Z4152,Z787,Z787⟩,Z1560,Z2648,Z3752⟩,⟨Z971,(R Z1761 u100 100),Z2815,Z3909⟩⟩,⟨⟨⟨Z261,Z4020,Z261,Z261⟩,Z1206,(R u121 (R u106 Z2093 106) 121),(R u121 Z3144 121)⟩,⟨⟨(R Z560 u76 76),Z4092,(R Z560 u76 76),(R Z560 u76 76)⟩,(R Z1445 u76 76),Z2415,Z3517⟩,⟨Z823,Z1587,Z2664,Z3810⟩,⟨Z1029,Z1822,Z2856,(R Z3949 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3971,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1078 21),(R u37 Z1912 37),(R u57 Z2923 57)⟩,⟨⟨Z400,Z4043,Z400,Z400⟩,(R u121 Z1271 121),(R u44 (R u12 Z2241 12) 44),(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R Z697 u46 46),Z4124,(R Z697 u46 46),(R Z697 u46 46)⟩,Z1510,Z2511,Z3589⟩,⟨Z904,Z1637,(R u37 (R u21 Z2716 21) 37),Z3861⟩⟩,⟨⟨⟨Z88,Z3987,Z88,Z88⟩,(R u21 Z1132 21),(R u37 Z1974 37),(R u57 Z3000 57)⟩,⟨⟨(R u12 Z470 12),Z4060,(R u12 Z470 12),(R u12 Z470 12)⟩,(R Z1339 u122 122),(R u110 (R u106 Z2367 106) 110),Z3347⟩,⟨⟨Z772,Z4140,Z772,Z772⟩,Z1540,Z2616,Z3651⟩,⟨Z943,(R u101 (R u65 Z1692 65) 101),Z2792,Z3884⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4008,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1182,Z2045,(R (R (R Z3104 u108 108) u122 122) u128 128)⟩,⟨⟨(R u12 Z519 12),Z4077,(R u12 Z519 12),(R u12 Z519 12)⟩,Z1421,Z2394,Z3460⟩,⟨⟨Z791,Z4156,Z791,Z791⟩,Z1566,Z2652,Z3763⟩,⟨Z983,Z1775,Z2830,Z3915⟩⟩,⟨⟨⟨Z285,Z4025,Z285,Z285⟩,Z1219,(R u121 Z2106 121),(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u44 (R u12 Z578 12) 44),Z4097,(R u44 (R u12 Z578 12) 44),(R u44 (R u12 Z578 12) 44)⟩,(R u21 Z1462 21),Z2420,Z3524⟩,⟨(R u21 (R u1 Z836 1) 21),Z1592,Z2674,Z3824⟩,⟨Z1037,Z1841,(R Z2880 u64 64),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3975,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1085 21),(R u101 Z1934 101),(R u121 Z2939 121)⟩,⟨⟨Z404,Z4047,Z404,Z404⟩,Z1288,(R Z2299 u46 46),(R Z3263 u123 123)⟩,⟨⟨Z714,Z4128,Z714,Z714⟩,Z1515,Z2562,Z3616⟩,⟨Z922,Z1644,(R u101 (R u85 Z2742 85) 101),Z3868⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3993 u100 100),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1142 21),(R u101 Z1988 101),(R u57 Z3010 57)⟩,⟨⟨(R u106 Z492 106),Z4064,(R u106 Z492 106),(R u106 Z492 106)⟩,(R Z1363 u28 28),(R u110 Z2371 110),Z3399⟩,⟨⟨Z777,Z4144,Z777,Z777⟩,Z1545,Z2626,Z3663⟩,⟨Z954,Z1712,Z2798,Z3899⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4012,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1191,Z2052,(R u57 Z3112 57)⟩,⟨⟨Z550,Z4083,Z550,Z550⟩,Z1427,Z2401,Z3495⟩,⟨⟨Z805,Z4160,Z805,Z805⟩,Z1572,Z2656,Z3778⟩,⟨Z989,Z1809,Z2839,Z3941⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4030,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1225,(R u44 Z2172 44),(R Z3183 u46 46)⟩,⟨⟨Z622,Z4101,Z622,Z622⟩,(R u85 Z1481 85),Z2426,Z3563⟩,⟨(R u85 (R u65 Z862 65) 85),Z1598,Z2680,Z3828⟩,⟨(R u85 Z1060 85),(R u101 Z1891 101),(R Z2885 u64 64),Z3958⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
