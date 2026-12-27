import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s2676430 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211601) (lf 57349) (lf 57349)) (node (lf 127005875314855) (lf 138552827412566) (lf 127005875314855) (lf 127005875314855)) (lf 118210990497927) (lf 13208400242012121219110)) (node (node (lf 110512261111943) (lf 3416479) (lf 110512261111943) (lf 110512261111943)) (lf 7449468943) (lf 14027448463) (lf 974931)) (node (node (lf 2080563207) (lf 136350046027806) (lf 2080563207) (lf 2080563207)) (lf 93696104730988573316399126) (lf 12618104422856248672326) (lf 139105067180253)) (node (node (lf 10671579287) (lf 109963377180726) (lf 10671579287) (lf 10671579287)) (lf 106115691405471) (lf 123709890928797) (lf 3522847))) (node (node (node (lf 4630585349) (lf 3391835) (lf 4630585349) (lf 4630585349)) (node (lf 1333091880732508168) (lf 16643981419) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 7969930299079227113608) (lf 1876169)) (node (node (lf 17043571204103) (lf 100065222246416) (lf 17043571204103) (lf 17043571204103)) (lf 26941055115281) (lf 12396644407632502292496) (lf 1126035161941164210)) (node (node (lf 118209782145159) (lf 14228414548) (lf 118209782145159) (lf 118209782145159)) (lf 16845889723) (lf 123709622509769) (lf 1024097)) (node (node (lf 123155906789520) (lf 125357211287616) (lf 123155906789520) (lf 123155906789520)) (lf 106115624304816) (lf 6510338079) (lf 3326251))) (node (node (node (lf 1543577607) (lf 3457381) (lf 1543577607) (lf 1543577607)) (lf 1925295) (lf 1925339) (lf 1925347)) (node (node (lf 10035389090457605734408) (lf 10940022812) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 1466419) (lf 6107603027) (lf 974951)) (node (node (lf 10404369013426366930962) (lf 98967321215016) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 68723570745373) (lf 14967087323) (lf 3293443)) (node (node (lf 55528894341157) (lf 15435874371) (lf 55528894341157) (lf 55528894341157)) (lf 55531042086981) (lf 1008928926440472734) (lf 3473719))) (node (node (node (lf 1122313) (lf 3309935) (lf 1122313) (lf 1122313)) (lf 12684992677) (lf 15906480325) (lf 1957999)) (node (node (lf 7748434236364146507923) (lf 10603487262) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1387172460931489842) (lf 1531287650685304900) (lf 1024123)) (node (node (lf 12684861595) (lf 105565196386356) (lf 12684861595) (lf 12684861595)) (lf 7084401006900703232156) (lf 68725987057749) (lf 3457297)) (node (node (lf 1368103) (lf 136352864600136) (lf 1368103) (lf 1368103)) (lf 8412670170696942895236) (lf 8634112179769926238370) (lf 3227975)))) (node (node (node (node (lf 1106053) (lf 3277139) (lf 1106053) (lf 1106053)) (node (lf 127005875298439) (lf 15772418144) (lf 127005875298439) (lf 127005875298439)) (lf 8486430125394151096454) (lf 9076870067985174806694)) (node (node (lf 756683911430455428) (lf 3383707) (lf 756683911430455428) (lf 756683911430455428)) (lf 16040468655) (lf 16040845519) (lf 811091)) (node (node (lf 5838659591) (lf 12080021539) (lf 5838659591) (lf 5838659591)) (lf 1107989974220161190) (lf 12618104422856248573974) (lf 139105000063196)) (node (node (lf 14966579351) (lf 125356540198966) (lf 14966579351) (lf 14966579351)) (lf 105015911309471) (lf 139103053717661) (lf 3227943))) (node (node (node (lf 9463472261) (lf 3318163) (lf 9463472261) (lf 9463472261)) (node (lf 11342749833) (lf 138555109113976) (lf 11342749833) (lf 11342749833)) (lf 647235) (lf 15369576617)) (node (node (lf 9961593105864873598982) (lf 109960827043856) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 11879702697) (lf 14027448465) (lf 8121131061)) (node (node (lf 963870386419851398) (lf 15033720928) (lf 963870386419851398) (lf 963870386419851398)) (lf 1548349) (lf 136904298930389) (lf 794689)) (node (node (lf 417827) (lf 136352327729216) (lf 417827) (lf 417827)) (lf 680003) (lf 6376054863) (lf 3211569))) (node (node (node (lf 4764852231) (lf 3408231) (lf 4764852231) (lf 4764852231)) (lf 3288703013) (lf 6241787981) (lf 68726792429613)) (node (node (lf 3422740499) (lf 105563585773596) (lf 3422740499) (lf 3422740499)) (lf 3959873587) (lf 6107586579) (lf 7986798647)) (node (node (lf 120407194820755) (lf 13087604776) (lf 120407194820755) (lf 120407194820755)) (lf 103916399665309) (lf 16846151899) (lf 3416479)) (node (node (lf 88255274414894044026257412) (lf 1925315) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 117111747322053) (lf 6510321745) (lf 3350935))) (node (node (node (lf 40134925950983) (lf 3506547) (lf 40134925950983) (lf 40134925950983)) (lf 15906349229) (lf 8707854109071898083468) (lf 16040911055)) (node (node (lf 99516339626117) (lf 100066161770526) (lf 99516339626117) (lf 99516339626117)) (lf 103366241173668) (lf 121510599237829) (lf 16980599003)) (node (node (lf 121508719730843) (lf 116560312827956) (lf 121508719730843) (lf 121508719730843)) (lf 4362592315) (lf 51132995575837) (lf 3424537)) (node (node (lf 30239321546759) (lf 125358553464916) (lf 30239321546759) (lf 30239321546759)) (lf 56630151028807) (lf 13134604257418382426180) (lf 3457353)))) (node (node (node (node (lf 1204359) (lf 3490133) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 15301697636) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 40136939708425) (lf 15504023721)) (node (node (lf 42333143965709) (lf 3539327) (lf 42333143965709) (lf 42333143965709)) (lf 12819226767) (lf 53331750412361) (lf 2056439)) (node (node (lf 47830836371463) (lf 12885426211) (lf 47830836371463) (lf 47830836371463)) (lf 9076653868811560468630) (lf 8191327264458147414166) (lf 1007711)) (node (node (lf 12953313425) (lf 136351656640566) (lf 12953313425) (lf 12953313425)) (lf 1581121) (lf 9298154428528259072156) (lf 3424553))) (node (node (node (lf 10000375941) (lf 3473761) (lf 10000375941) (lf 10000375941)) (lf 876603) (lf 1695949) (lf 16711753897)) (node (node (lf 113811198713999) (lf 125353990062096) (lf 113811198713999) (lf 113811198713999)) (lf 11879686313) (lf 15101206733) (lf 7852564565)) (node (node (lf 18790662152) (lf 15436374118) (lf 18790662152) (lf 18790662152)) (lf 68723570860061) (lf 1117012018962530504) (lf 8120967233)) (node (node (lf 1466531) (lf 14227767363) (lf 1466531) (lf 1466531)) (lf 1728707) (lf 123710025195679) (lf 3375413))) (node (node (node (lf 10134560903) (lf 3539303) (lf 10134560903) (lf 10134560903)) (lf 4094009381) (lf 5167947789) (lf 15906676941)) (node (node (lf 10134659219) (lf 116558702215196) (lf 10134659219) (lf 10134659219)) (lf 12282405043) (lf 14295916691) (lf 16712130743)) (node (node (lf 981886983952629915) (lf 123156577386536) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115557138589) (lf 9224371956933029675162) (lf 3522821)) (node (node (lf 125906229469349) (lf 16913031292) (lf 125906229469349) (lf 125906229469349)) (lf 117111478853765) (lf 15101305049) (lf 3506497))) (node (node (node (lf 4899020805) (lf 3408249) (lf 4899020805) (lf 4899020805)) (lf 3288719399) (lf 7449747535) (lf 1958125)) (node (node (lf 810733704834072708) (lf 109961766567966) (lf 810733704834072708) (lf 810733704834072708)) (lf 103366241058964) (lf 990910679573217476) (lf 8389615725)) (node (node (lf 14832345229) (lf 126455917625396) (lf 14832345229) (lf 14832345229)) (lf 4362592287) (lf 105181121531399715726917660) (lf 3244315)) (node (node (lf 56628540137479) (lf 136353669906516) (lf 56628540137479) (lf 56628540137479)) (lf 56629748359175) (lf 13134604257418382180388) (lf 3195211)))) (node (node (node (node (lf 1597587) (lf 3424599) (lf 1597587) (lf 1597587)) (node (lf 26940786647049) (lf 15435915366) (lf 26940786647049) (lf 26940786647049)) (lf 1477220814650114056) (lf 16711999689)) (node (node (lf 774704907479523460) (lf 9663963152) (lf 774704907479523460) (lf 774704907479523460)) (lf 1450033) (lf 53331750395921) (lf 2056403)) (node (node (lf 118209782145171) (lf 1597603) (lf 118209782145171) (lf 118209782145171)) (lf 12819341499) (lf 9076798001593970114710) (lf 8255168575)) (node (node (lf 15100780689) (lf 109964048269376) (lf 15100780689) (lf 15100780689)) (lf 106115691421873) (lf 53332690001999) (lf 3162411))) (node (node (node (lf 13221666949) (lf 3342691) (lf 13221666949) (lf 13221666949)) (lf 1532077) (lf 1695939) (lf 876643)) (node (node (lf 1187857) (lf 136349106503696) (lf 1187857) (lf 1187857)) (lf 12953460905) (lf 14027399313) (lf 991351)) (node (node (lf 17044376608787) (lf 16643981347) (lf 17044376608787) (lf 17044376608787)) (lf 35738221912093) (lf 8255152219) (lf 3195139)) (node (node (lf 55528357437477) (lf 15033172035) (lf 55528357437477) (lf 55528357437477)) (lf 55530505183301) (lf 122610245099679) (lf 3506485))) (node (node (node (lf 11208417415) (lf 3342701) (lf 11208417415) (lf 11208417415)) (lf 90673421238059478307602444) (lf 14027432133) (lf 139104127590605)) (node (node (lf 10403111059) (lf 126454307012636) (lf 10403111059) (lf 10403111059)) (lf 12282388627) (lf 1744981) (lf 2039929)) (node (node (lf 51131384569883) (lf 15771959336) (lf 51131384569883) (lf 51131384569883)) (lf 103915996946589) (lf 68725718605909) (lf 3244301)) (node (node (lf 6641602578041397330052) (lf 125357748158536) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 125908377182341) (lf 1859683) (lf 3227973))) (node (node (node (lf 40134926016521) (lf 3539321) (lf 40134926016521) (lf 40134926016521)) (lf 3154436111) (lf 7449862223) (lf 974965)) (node (node (lf 1237015) (lf 125354929586206) (lf 1237015) (lf 1237015)) (lf 11437512784544503578662) (lf 990910679573102740) (lf 8389500989)) (node (node (lf 34636696870927) (lf 138550545711156) (lf 34636696870927) (lf 34636696870927)) (lf 4228309039) (lf 139103053766869) (lf 3522845)) (node (node (lf 100617059377319) (lf 126458199326806) (lf 100617059377319) (lf 100617059377319)) (lf 98531217785703672605851654) (lf 130307497435301) (lf 3342667))))) (node (node (node (node (node (lf 548869) (lf 3244369) (lf 548869) (lf 548869)) (node (lf 127004935774343) (lf 125359358771296) (lf 127004935774343) (lf 127004935774343)) (lf 127008023109831) (lf 13208400238163494748198)) (node (node (lf 92918464454789) (lf 3441021) (lf 92918464454789) (lf 92918464454789)) (lf 91277957943850287122137102) (lf 14966972615) (lf 974899)) (node (node (lf 3691241495) (lf 138549069316126) (lf 3691241495) (lf 3691241495)) (lf 105015642841239) (lf 12617996332616565440534) (lf 139105067180221)) (node (node (lf 10671579279) (lf 116560447045686) (lf 10671579279) (lf 10671579279)) (lf 106115691372719) (lf 139103322218701) (lf 3227941))) (node (node (node (lf 4630618117) (lf 3277149) (lf 4630618117) (lf 4630618117)) (node (lf 1333091880732491784) (lf 16644923512) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 647245) (lf 1876137)) (node (node (lf 25840603766799) (lf 105562780467216) (lf 25840603766799) (lf 25840603766799)) (lf 35737416572945) (lf 123709085573321) (lf 8389599349)) (node (node (lf 819742003734659206) (lf 14362001443) (lf 819742003734659206) (lf 819742003734659206)) (lf 12550824091) (lf 136904298930391) (lf 1024065)) (node (node (lf 1335331) (lf 126456722931776) (lf 1335331) (lf 1335331)) (lf 1597507) (lf 6376087639) (lf 3391789))) (node (node (node (lf 2617319431) (lf 3506533) (lf 2617319431) (lf 2617319431)) (lf 1532067) (lf 1053962173398220994) (lf 2056427)) (node (node (lf 7674638247921714299016) (lf 92369446043676) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3691421747) (lf 5704933395) (lf 974935)) (node (node (lf 87421711769747) (lf 100066832859176) (lf 87421711769747) (lf 87421711769747)) (lf 95509714830349899919622172) (lf 14832853203) (lf 3326211)) (node (node (lf 55528894275589) (lf 15436636262) (lf 55528894275589) (lf 55528894275589)) (lf 55531042021381) (lf 1004422578034032798) (lf 3506487))) (node (node (node (lf 1140924423) (lf 3482023) (lf 1140924423) (lf 1140924423)) (lf 11611185293) (lf 13758931085) (lf 7449927759)) (node (node (lf 99516339626131) (lf 10940039198) (lf 99516339626131) (lf 99516339626131)) (lf 1387172460461703204) (lf 12544308438262509879364) (lf 8389615707)) (node (node (lf 14832345243) (lf 12080144436) (lf 14832345243) (lf 14832345243)) (lf 9298023808194401632412) (lf 53332555767837) (lf 3391763)) (node (node (lf 30239724216359) (lf 138551887888456) (lf 30239724216359) (lf 30239724216359)) (lf 8412670172895966150788) (lf 1876069) (lf 3342663)))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 1204357) (lf 1204357)) (node (lf 6715398561535624495238) (lf 136354475212896) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 8486466154191170060422) (lf 1892581)) (node (node (lf 900799099506311300) (lf 3408255) (lf 900799099506311300) (lf 900799099506311300)) (lf 12819226791) (lf 14966972559) (lf 811059)) (node (node (lf 5838921751) (lf 12080930868) (lf 5838921751) (lf 5838921751)) (lf 1107989974220161174) (lf 122609976533143) (lf 139105000063164)) (node (node (lf 8191210140077751713934) (lf 126456051843126) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 105015642808479) (lf 139103053652125) (lf 3309863))) (node (node (node (lf 10000343173) (lf 3375457) (lf 10000343173) (lf 10000343173)) (lf 792726454291169416) (lf 745551) (lf 2040009)) (node (node (lf 96216999387271) (lf 116557896908816) (lf 96216999387271) (lf 96216999387271)) (lf 12953460911) (lf 123709085556937) (lf 8389566565)) (node (node (lf 18790662152) (lf 15301640227) (lf 18790662152) (lf 18790662152)) (lf 35738222026805) (lf 136903762026697) (lf 8389599329)) (node (node (lf 811043) (lf 138551351017536) (lf 811043) (lf 811043)) (lf 811075) (lf 6376054815) (lf 3227955))) (node (node (node (lf 2617434119) (lf 3424615) (lf 2617434119) (lf 2617434119)) (lf 4094042157) (lf 7315529805) (lf 13429720636300764741676)) (node (node (lf 5570224147) (lf 10469531676) (lf 5570224147) (lf 5570224147)) (lf 3691405331) (lf 102157552558725185994768402) (lf 7986667575)) (node (node (lf 120409073868947) (lf 109962437656616) (lf 120409073868947) (lf 120409073868947)) (lf 139100906021045) (lf 14967070875) (lf 3457285)) (node (node (lf 99517413531813) (lf 16643981379) (lf 99517413531813) (lf 99517413531813)) (lf 125907840344261) (lf 1585320401457348688) (lf 3375425))) (node (node (node (lf 1140924421) (lf 3539315) (lf 1140924421) (lf 1140924421)) (lf 15906218125) (lf 1695823) (lf 16040911023)) (node (node (lf 117108525670533) (lf 105563719991326) (lf 117108525670533) (lf 117108525670533)) (lf 103366241173652) (lf 121510599237781) (lf 16980598971)) (node (node (lf 12684861589) (lf 117659824472116) (lf 12684861589) (lf 12684861589)) (lf 35738356211743) (lf 68725718556701) (lf 3473689)) (node (node (lf 56628540153895) (lf 126458065109076) (lf 56628540153895) (lf 56628540153895)) (lf 43435608825863) (lf 13134604257418382426148) (lf 3490121)))) (node (node (node (node (lf 1335431) (lf 3539285) (lf 1335431) (lf 1335431)) (node (lf 1384489) (lf 15772450916) (lf 1384489) (lf 1384489)) (lf 44535120453641) (lf 2040039)) (node (node (lf 9887797121270329483268) (lf 3211649) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16040583343) (lf 44535523123217) (lf 2023635)) (node (node (lf 47832447049751) (lf 12886237248) (lf 47832447049751) (lf 47832447049751)) (lf 4228358203) (lf 9076798002144061571222) (lf 909407)) (node (node (lf 15100797073) (lf 138550679928886) (lf 15100797073) (lf 15100797073)) (lf 4362592305) (lf 1826911) (lf 3457321))) (node (node (node (lf 11074117765) (lf 3514795) (lf 11074117765) (lf 11074117765)) (lf 10994736881380318609442) (lf 1679555) (lf 1117019166727536808)) (node (node (lf 113811198828687) (lf 126453501706256) (lf 113811198828687) (lf 113811198828687)) (lf 12953460909) (lf 14027432081) (lf 7852564533)) (node (node (lf 18790662152) (lf 1925155) (lf 18790662152) (lf 18790662152)) (lf 35738221977645) (lf 1117015867454570696) (lf 1729450434685042752)) (node (node (lf 1859747) (lf 14228676692) (lf 1859747) (lf 1859747)) (lf 1859779) (lf 123710025162959) (lf 3391797))) (node (node (node (lf 11208302727) (lf 3178861) (lf 11208302727) (lf 11208302727)) (lf 7315234853) (lf 7315628109) (lf 16980484301)) (node (node (lf 10403094675) (lf 117658213859356) (lf 10403094675) (lf 10403094675)) (lf 12550840499) (lf 14698602707) (lf 16577781975)) (node (node (lf 981886983818403986) (lf 125355600674856) (lf 981886983818403986) (lf 981886983818403986)) (lf 139101174472885) (lf 1810525) (lf 3547567)) (node (node (lf 125906229502117) (lf 116561655005256) (lf 125906229502117) (lf 125906229502117)) (lf 125908377247941) (lf 15101305041) (lf 3522881))) (node (node (node (lf 40134925950981) (lf 3449251) (lf 40134925950981) (lf 40134925950981)) (lf 4228259887) (lf 5436465167) (lf 1941713)) (node (node (lf 954848892909928580) (lf 116558836432926) (lf 954848892909928580) (lf 954848892909928580)) (lf 1499191) (lf 990910679573217428) (lf 8389615677)) (node (node (lf 1302559) (lf 12080472116) (lf 1302559) (lf 1302559)) (lf 4228341815) (lf 105181121531399715324264476) (lf 3391773)) (node (node (lf 88858040197222780681601030) (lf 138552693194836) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 56630687948871) (lf 15906676933) (lf 3244363)))) (node (node (node (node (lf 873787397950718084) (lf 3473751) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1333091880732508196) (lf 15772467302) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 1477224663142154248) (lf 16711999657)) (node (node (lf 918820095555379332) (lf 10939924496) (lf 918820095555379332) (lf 918820095555379332)) (lf 35737416622121) (lf 53331750363153) (lf 2056371)) (node (node (lf 100615985488007) (lf 13422362659) (lf 100615985488007) (lf 100615985488007)) (lf 12685107379) (lf 123709622509781) (lf 7449862207)) (node (node (lf 15101075613) (lf 116561118134336) (lf 15101075613) (lf 15101075613)) (lf 12953575613) (lf 6510338135) (lf 3195179))) (node (node (node (lf 13221798021) (lf 3375461) (lf 13221798021) (lf 13221798021)) (lf 1925293) (lf 1794255) (lf 1007723)) (node (node (lf 44533509398541) (lf 138548129792016) (lf 44533509398541) (lf 44533509398541)) (lf 11879653521) (lf 15101206673) (lf 8121147495)) (node (node (lf 32437673631771) (lf 16644333688) (lf 32437673631771) (lf 32437673631771)) (lf 33538661785629) (lf 6241869851) (lf 3227907)) (node (node (lf 29139809902597) (lf 15033983072) (lf 29139809902597) (lf 29139809902597)) (lf 55531042054213) (lf 122609976598687) (lf 3522869))) (node (node (node (lf 13355901063) (lf 3211631) (lf 13355901063) (lf 13355901063)) (lf 11879686309) (lf 14832771277) (lf 139104127590573)) (node (node (lf 14161207443) (lf 10469859356) (lf 14161207443) (lf 14161207443)) (lf 1482805) (lf 12544308438262509879364) (lf 206716307161204)) (node (node (lf 51131384569869) (lf 136350717116456) (lf 51131384569869) (lf 51131384569869)) (lf 139100905971885) (lf 51133398294557) (lf 3326221)) (node (node (lf 8412490009117514285188) (lf 126457259802696) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8412670172896167502018) (lf 6913040483) (lf 3293509))) (node (node (node (lf 4899282953) (lf 3187075) (lf 4899282953) (lf 4899282953)) (lf 7449468967) (lf 100949364644900102929432590) (lf 958563)) (node (node (lf 2080563219) (lf 126454441230366) (lf 2080563219) (lf 2080563219)) (lf 11437512784544503578646) (lf 1761367) (lf 8389369917)) (node (node (lf 10551960982613777399830) (lf 105565330604086) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 4228309023) (lf 139103053766813) (lf 3359007)) (node (node (lf 96218610196615) (lf 14362173526) (lf 96218610196615) (lf 96218610196615)) (lf 98531217821735768159698950) (lf 1062975421309026468) (lf 3391821))))) (node (node (node (node (node (lf 155655) (lf 3293521) (lf 155655) (lf 155655)) (node (lf 100617059360903) (lf 126458870415456) (lf 100617059360903) (lf 100617059360903)) (lf 118211393151111) (lf 15504007367)) (node (node (lf 110510650499205) (lf 3539325) (lf 110510650499205) (lf 110510650499205)) (lf 11879702695) (lf 16040714439) (lf 1007699)) (node (node (lf 5838725143) (lf 11274616867) (lf 5838725143) (lf 5838725143)) (lf 105015642742935) (lf 12618104422856248672278) (lf 139105067049149)) (node (node (lf 12819095707) (lf 117659958689846) (lf 12819095707) (lf 12819095707)) (lf 106115691372703) (lf 139103322218653) (lf 3309861))) (node (node (node (lf 4630814725) (lf 3293533) (lf 4630814725) (lf 4630814725)) (node (lf 11879653543) (lf 16912449643) (lf 11879653543) (lf 11879653543)) (lf 630851) (lf 16711983305)) (node (node (lf 43432789811215) (lf 9664225296) (lf 43432789811215) (lf 43432789811215)) (lf 11215908654132681342992) (lf 14027448521) (lf 8121131109)) (node (node (lf 963857191810515078) (lf 14362632278) (lf 963857191810515078) (lf 963857191810515078)) (lf 16845856923) (lf 136903762043081) (lf 991329)) (node (node (lf 303139) (lf 12885778496) (lf 303139) (lf 303139)) (lf 565315) (lf 52232909938719) (lf 3457327))) (node (node (node (lf 4764803079) (lf 3539301) (lf 4764803079) (lf 4764803079)) (lf 1053944579064430754) (lf 1679437) (lf 1941613)) (node (node (lf 1204243) (lf 98966515908636) (lf 1204243) (lf 1204243)) (lf 3959857203) (lf 6107619411) (lf 974903)) (node (node (lf 120407194837147) (lf 105564391079976) (lf 120407194837147) (lf 120407194837147)) (lf 106115557187765) (lf 16846135515) (lf 3350935)) (node (node (lf 88253503491431971867082756) (lf 1925187) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 97926090784102505085681668) (lf 1843297) (lf 3522871))) (node (node (node (lf 2751537159) (lf 3359091) (lf 2751537159) (lf 2751537159)) (lf 15906218149) (lf 15906611405) (lf 7449927727)) (node (node (lf 117108525670547) (lf 92369580261406) (lf 117108525670547) (lf 117108525670547)) (lf 1387172460931489828) (lf 1531287651155091524) (lf 8389615675)) (node (node (lf 103914386186389) (lf 13087703092) (lf 103914386186389) (lf 103914386186389)) (lf 9298010295745849426076) (lf 53332555702301) (lf 3375385)) (node (node (lf 25841275035655) (lf 117661971955796) (lf 25841275035655) (lf 25841275035655)) (lf 1630279) (lf 55531981545509) (lf 3375433)))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 1335429) (lf 1335429)) (node (lf 8486322024707362447522) (lf 138553498501216) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 1646665) (lf 16711999717)) (node (node (lf 15944059559941) (lf 3441023) (lf 15944059559941) (lf 15944059559941)) (lf 11745419407) (lf 8781650092566125265038) (lf 679987)) (node (node (lf 47830836371475) (lf 12214255651) (lf 47830836371475) (lf 47830836371475)) (lf 1107986125593821334) (lf 135804653068439) (lf 139104999932092)) (node (node (lf 12953313437) (lf 12214689846) (lf 12953313437) (lf 12953313437)) (lf 864796144299262110) (lf 8265136760400524181660) (lf 3375401))) (node (node (node (lf 11074084997) (lf 3408225) (lf 11074084997) (lf 11074084997)) (lf 483373) (lf 876635) (lf 2039977)) (node (node (lf 113809185431687) (lf 117657408552976) (lf 113809185431687) (lf 113809185431687)) (lf 11879702673) (lf 14027432137) (lf 8389566549)) (node (node (lf 18790662152) (lf 15302156388) (lf 18790662152) (lf 18790662152)) (lf 33539064504349) (lf 136904298930377) (lf 8389599297)) (node (node (lf 1351843) (lf 13422362691) (lf 1351843) (lf 1351843)) (lf 1614019) (lf 6375989279) (lf 3277107))) (node (node (node (lf 4764917767) (lf 3457383) (lf 4764917767) (lf 4764917767)) (lf 3288702989) (lf 6241755205) (lf 13429788191944845393964)) (node (node (lf 5570256915) (lf 13087506460) (lf 5570256915) (lf 5570256915)) (lf 3959840787) (lf 14430150867) (lf 16712130791)) (node (node (lf 837756402579759250) (lf 116559507521576) (lf 837756402579759250) (lf 837756402579759250)) (lf 139100906021021) (lf 14698569883) (lf 3482023)) (node (node (lf 95119098552453) (lf 16644595832) (lf 95119098552453) (lf 95119098552453)) (lf 112713432342661) (lf 15101321437) (lf 3408193))) (node (node (node (lf 40133315338245) (lf 3252619) (lf 40133315338245) (lf 40133315338245)) (lf 8707709976289488437388) (lf 5436465223) (lf 16040714415)) (node (node (lf 117110136348821) (lf 10603749406) (lf 117110136348821) (lf 117110136348821)) (lf 99517749035156) (lf 119311307415701) (lf 1135045110511911098)) (node (node (lf 14832345237) (lf 123157382692916) (lf 14832345237) (lf 14832345237)) (lf 4362592311) (lf 68725718491165) (lf 3490073)) (node (node (lf 56627600613383) (lf 14227955796) (lf 56627600613383) (lf 56627600613383)) (lf 56630687899719) (lf 13134604253569890156580) (lf 3539273)))) (node (node (node (node (lf 1597575) (lf 3359063) (lf 1597575) (lf 1597575)) (node (lf 26940786663461) (lf 136354743648356) (lf 26940786663461) (lf 26940786663461)) (lf 1477224663142154308) (lf 1892553)) (node (node (lf 9887797121271134814221) (lf 85771570872336) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 16040452239) (lf 53331750395977) (lf 2023603)) (node (node (lf 100615985488019) (lf 1597475) (lf 100615985488019) (lf 100615985488019)) (lf 4094124083) (lf 9076770979996205891734) (lf 909375)) (node (node (lf 15101075615) (lf 12885450816) (lf 15101075615) (lf 15101075615)) (lf 4362575921) (lf 53332690034775) (lf 3506473))) (node (node (node (lf 13221601413) (lf 3539297) (lf 13221601413) (lf 13221601413)) (lf 1433773) (lf 1794253) (lf 893035)) (node (node (lf 783713206245908614) (lf 9664552976) (lf 783713206245908614) (lf 783713206245908614)) (lf 11879686289) (lf 15101206729) (lf 7852433461)) (node (node (lf 2293768) (lf 1335403) (lf 2293768) (lf 2293768)) (lf 35738221977629) (lf 1117015867454554312) (lf 3162371)) (node (node (lf 1351717) (lf 14362001475) (lf 1351717) (lf 1351717)) (lf 1613893) (lf 123710025162911) (lf 3424565))) (node (node (node (lf 13355786375) (lf 3244397) (lf 13355786375) (lf 13355786375)) (lf 7315365933) (lf 7315496973) (lf 16980484269)) (node (node (lf 12013707411) (lf 123155772080156) (lf 12013707411) (lf 12013707411)) (lf 12148170899) (lf 14430134419) (lf 16577781943)) (node (node (lf 981886983952621714) (lf 126455112319016) (lf 981886983952621714) (lf 981886983952621714)) (lf 139101174472877) (lf 53332555817045) (lf 3383707)) (node (node (lf 125905692565637) (lf 117661166649416) (lf 125905692565637) (lf 125905692565637)) (lf 117111747289221) (lf 15101272273) (lf 3547567))) (node (node (node (lf 2751602697) (lf 3473785) (lf 2751602697) (lf 2751602697)) (lf 7449485359) (lf 6375989319) (lf 1941681)) (node (node (lf 954862087519248530) (lf 117658348077086) (lf 954862087519248530) (lf 954862087519248530)) (lf 34638307581975) (lf 972894631594852500) (lf 68727732019293)) (node (node (lf 17044242358287) (lf 15772057652) (lf 17044242358287) (lf 17044242358287)) (lf 4228341791) (lf 123709890978005) (lf 3440925)) (node (node (lf 88859811084653856798556166) (lf 123159664394326) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 56630687883271) (lf 15906676901) (lf 3260747)))) (node (node (node (node (lf 1089541) (lf 3490135) (lf 1089541) (lf 1089541)) (node (lf 10920688686960707141640) (lf 136354877866086) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1477224663142137864) (lf 15503794345)) (node (node (lf 918828892453707908) (lf 92368640737296) (lf 918828892453707908) (lf 918828892453707908)) (lf 26941189333009) (lf 12396644407632502292552) (lf 1859795)) (node (node (lf 118208171532423) (lf 13423108168) (lf 118208171532423) (lf 118208171532423)) (lf 12685107355) (lf 119311441764553) (lf 14093861976347205419070)) (node (node (lf 15101075601) (lf 117660629778496) (lf 15101075601) (lf 15101075601)) (lf 12953575601) (lf 53332690001951) (lf 3244331))) (node (node (node (lf 1105927) (lf 3391845) (lf 1105927) (lf 1105927)) (lf 1433763) (lf 1925327) (lf 1941739)) (node (node (lf 10035389073414974177288) (lf 86871887822876) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 12953460881) (lf 1728595) (lf 8121147479)) (node (node (lf 50029859676187) (lf 16912449571) (lf 50029859676187) (lf 50029859676187)) (lf 68723570810925) (lf 6376087635) (lf 3252619)) (node (node (lf 55528894308389) (lf 15301640259) (lf 55528894308389) (lf 55528894308389)) (lf 46734143692805) (lf 1008928926708973726) (lf 3359031))) (node (node (node (lf 13356032135) (lf 3244399) (lf 13356032135) (lf 13356032135)) (lf 12685025453) (lf 15906513101) (lf 139104127393965)) (node (node (lf 12013756563) (lf 136349911810076) (lf 12013756563) (lf 12013756563)) (lf 1387141674136125476) (lf 1531274456545771588) (lf 16712122584)) (node (node (lf 1279072875734867994) (lf 138549740404776) (lf 1279072875734867994) (lf 1279072875734867994)) (lf 139100905971869) (lf 68725718605853) (lf 3211535)) (node (node (lf 8412526037914533249156) (lf 13422649416) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 7822338331541218279556) (lf 106993846205060452603936802) (lf 3342661))) (node (node (node (lf 92918464454791) (lf 3219847) (lf 92918464454791) (lf 92918464454791)) (lf 4228243471) (lf 14027448519) (lf 958547)) (node (node (lf 3691175955) (lf 10604077086) (lf 3691175955) (lf 3691175955)) (lf 11437512780695877238806) (lf 52232641470535) (lf 68726792364093)) (node (node (lf 10551960982613777367054) (lf 12214362166) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 4228243487) (lf 123709890928845) (lf 3440927)) (node (node (lf 127005338443943) (lf 15772336214) (lf 127005338443943) (lf 127005338443943)) (lf 118211393167559) (lf 1892455) (lf 3539279))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3342673) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005875364007) (lf 15033262176) (lf 127005875364007) (lf 127005875364007)) (lf 127008023044231) (lf 16040911047)) (node (node (lf 110512261111941) (lf 3359103) (lf 110512261111941) (lf 110512261111941)) (lf 12819243183) (lf 13893165199) (lf 1007667)) (node (node (lf 3691175943) (lf 11275624488) (lf 3691175943) (lf 3691175943)) (lf 855784546461073558) (lf 12618104419007622332438) (lf 139104127525053)) (node (node (lf 10671546511) (lf 123157516910646) (lf 10671546511) (lf 10671546511)) (lf 106115691307167) (lf 139103053717709) (lf 3211559))) (node (node (node (lf 9592613182895642705925) (lf 3342685) (lf 9592613182895642705925) (lf 9592613182895642705925)) (node (lf 11879653541) (lf 16913358972) (lf 11879653541) (lf 11879653541)) (lf 745549) (lf 16711983273)) (node (node (lf 9961593105863934074886) (lf 13087408144) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 106114751783081) (lf 15101206735) (lf 8121131093)) (node (node (lf 963870386419851410) (lf 15033172003) (lf 963870386419851410) (lf 963870386419851410)) (lf 9224227824150620029082) (lf 123709622493385) (lf 991297)) (node (node (lf 319523) (lf 15772155968) (lf 319523) (lf 319523)) (lf 581699) (lf 6376087583) (lf 3178801))) (node (node (node (lf 2617368583) (lf 3359079) (lf 2617368583) (lf 2617368583)) (lf 1417261) (lf 5436448837) (lf 68726792429645)) (node (node (lf 1812127763) (lf 100066027552796) (lf 1812127763) (lf 1812127763)) (lf 3557187603) (lf 5839151123) (lf 7986798679)) (node (node (lf 102815008776339) (lf 11274838056) (lf 102815008776339) (lf 102815008776339)) (lf 139101174472891) (lf 14832853147) (lf 3391749)) (node (node (lf 88255274378863047984037892) (lf 1597547) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 97926681079912863791333380) (lf 6510338129) (lf 3309885))) (node (node (node (lf 4899020807) (lf 3391859) (lf 4899020807) (lf 4899020807)) (lf 12684992653) (lf 15906480269) (lf 13503516619794991923246)) (node (node (lf 117110136283283) (lf 98966650126366) (lf 117110136283283) (lf 117110136283283)) (lf 103915996881045) (lf 121510599237843) (lf 8255135803)) (node (node (lf 121506572230805) (lf 109963242962996) (lf 121506572230805) (lf 121506572230805)) (lf 1564735) (lf 68725718556749) (lf 3408153)) (node (node (lf 56628003282983) (lf 123159530176596) (lf 56628003282983) (lf 56628003282983)) (lf 47834058006599) (lf 59930162274341) (lf 3408201)))) (node (node (node (node (lf 1597573) (lf 3473749) (lf 1597573) (lf 1597573)) (node (lf 8486285992611741450374) (lf 126459138850916) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 44535120453701) (lf 15504023753)) (node (node (lf 24740957921293) (lf 3506559) (lf 24740957921293) (lf 24740957921293)) (lf 16040452263) (lf 1712209) (lf 111830139851395718072385586)) (node (node (lf 47832446984211) (lf 12215148598) (lf 47832446984211) (lf 47832446984211)) (lf 1107989974220062870) (lf 9076798002144061571270) (lf 139104060407996)) (node (node (lf 15100797085) (lf 15772074038) (lf 15100797085) (lf 15100797085)) (lf 860289795624386718) (lf 9298167940976811278492) (lf 3408169))) (node (node (node (lf 13221568645) (lf 3440993) (lf 13221568645) (lf 13221568645)) (lf 483375) (lf 12175328519692063703106) (lf 1646761)) (node (node (lf 96217938927759) (lf 123154966773776) (lf 96217938927759) (lf 96217938927759)) (lf 106114751766697) (lf 114912724066449) (lf 8389566517)) (node (node (lf 2293782) (lf 15435874339) (lf 2293782) (lf 2293782)) (lf 68723570860085) (lf 1008925627905638600) (lf 8389402689)) (node (node (lf 1368227) (lf 13423370312) (lf 1368227) (lf 1368227)) (lf 1630403) (lf 123710025195735) (lf 3309875))) (node (node (node (lf 4765048839) (lf 3506535) (lf 4765048839) (lf 4765048839)) (lf 7315267629) (lf 7315497029) (lf 16980484325)) (node (node (lf 10109185075051814371347) (lf 109961632350236) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 92484965266054652776169490) (lf 14698586323) (lf 16712130775)) (node (node (lf 981871590655615122) (lf 117659019165736) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115557138605) (lf 16846119067) (lf 3514795)) (node (node (lf 99517145063557) (lf 16912449603) (lf 99517145063557) (lf 99517145063557)) (lf 125908377215173) (lf 15101321433) (lf 3440961))) (node (node (node (lf 2751537157) (lf 3375481) (lf 2751537157) (lf 2751537157)) (lf 1433647) (lf 6376005711) (lf 1076488969238724782)) (node (node (lf 117110136283269) (lf 13087522846) (lf 117110136283269) (lf 117110136283269)) (lf 846776247694688404) (lf 121510330671253) (lf 2072701)) (node (node (lf 12684861581) (lf 125356405981236) (lf 12684861581) (lf 12684861581)) (lf 4362592303) (lf 105181121531399715726983196) (lf 3522841)) (node (node (lf 56628540203047) (lf 15772319828) (lf 56628540203047) (lf 56628540203047)) (lf 47833655336967) (lf 107598678076771388835266596) (lf 3162443)))) (node (node (node (node (lf 1335443) (lf 3408215) (lf 1335443) (lf 1335443)) (node (lf 22542605918217) (lf 138553766936676) (lf 22542605918217) (lf 22542605918217)) (lf 12101424440460528091144) (lf 1892521)) (node (node (lf 95117487743109) (lf 86871082516496) (lf 95117487743109) (lf 95117487743109)) (lf 8781505959783715618958) (lf 44535388905489) (lf 2056419)) (node (node (lf 118208171532435) (lf 1335363) (lf 118208171532435) (lf 118208171532435)) (lf 3959840795) (lf 9076798002144061472918) (lf 778303)) (node (node (lf 12953297041) (lf 13087801408) (lf 12953297041) (lf 12953297041)) (lf 1441187619047702576) (lf 6510338139) (lf 3522857))) (node (node (node (lf 11074183301) (lf 3309923) (lf 11074183301) (lf 11074183301)) (lf 1417379) (lf 1925325) (lf 909419)) (node (node (lf 927837191354310790) (lf 15771762704) (lf 927837191354310790) (lf 927837191354310790)) (lf 106114751733905) (lf 123709085524113) (lf 2023543)) (node (node (lf 1269787) (lf 1925283) (lf 1269787) (lf 1269787)) (lf 68723839311925) (lf 6376104027) (lf 3187075)) (node (node (lf 29140078370853) (lf 14362894422) (lf 29140078370853) (lf 29140078370853)) (lf 46734412161093) (lf 123710025097375) (lf 3473717))) (node (node (node (lf 10134610055) (lf 3309933) (lf 10134610055) (lf 10134610055)) (lf 7315234829) (lf 100344827939109294114897932) (lf 15906480301)) (node (node (lf 14161191059) (lf 125354795368476) (lf 14161191059) (lf 14161191059)) (lf 12550856883) (lf 8043744303020015894674) (lf 16577650871)) (node (node (lf 1286173) (lf 11275165736) (lf 1286173) (lf 1286173)) (lf 139101174472861) (lf 53332555816989) (lf 3178765)) (node (node (lf 125906229436549) (lf 123158724870216) (lf 125906229436549) (lf 125906229436549)) (lf 125907840311429) (lf 1013431976714764496) (lf 3178821))) (node (node (node (lf 4899086345) (lf 3506553) (lf 4899086345) (lf 4899086345)) (lf 4228243495) (lf 7449731143) (lf 130857723101360)) (node (node (lf 954862087519248516) (lf 123155906297886) (lf 954862087519248516) (lf 954862087519248516)) (lf 11437260579116744491030) (lf 990909030104334484) (lf 8389501021)) (node (node (lf 34636696870935) (lf 136351522422836) (lf 34636696870935) (lf 34636696870935)) (lf 34638307647519) (lf 139103322218715) (lf 3490077)) (node (node (lf 88859811120685952352403462) (lf 125358687682646) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 98530627489893313900199942) (lf 15369543845) (lf 3293515)))) (node (node (node (node (lf 2483101701) (lf 3539287) (lf 2483101701) (lf 2483101701)) (node (lf 1333088032240467976) (lf 138553901154406) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 14564270279) (lf 2040037)) (node (node (lf 1171471) (lf 98965710602256) (lf 1171471) (lf 1171471)) (lf 35737416605737) (lf 12396576851988690042896) (lf 1728691)) (node (node (lf 118209782210711) (lf 14227767331) (lf 118209782210711) (lf 118209782210711)) (lf 12819325083) (lf 136903762043093) (lf 1024121)) (node (node (lf 105563720745104) (lf 123158187999296) (lf 105563720745104) (lf 105563720745104)) (lf 12953559217) (lf 6510338127) (lf 3309867))) (node (node (node (lf 1006706695) (lf 3424613) (lf 1006706695) (lf 1006706695)) (lf 1532079) (lf 1794243) (lf 1958123)) (node (node (lf 10035389090457605750792) (lf 10469269532) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 7084346957107568115856) (lf 5839167571) (lf 8121147447)) (node (node (lf 32437673615379) (lf 16912769148) (lf 32437673615379) (lf 32437673615379)) (lf 68723570810909) (lf 104576584825608357357961242) (lf 3260675)) (node (node (lf 55528088969221) (lf 15302418532) (lf 55528088969221) (lf 55528088969221)) (lf 55530236715013) (lf 1008928926708908190) (lf 3408183))) (node (node (node (lf 7305658333200028598407) (lf 3285391) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906250925) (lf 14832738501) (lf 9298226494919463764140)) (node (node (lf 14161240211) (lf 138548935098396) (lf 14161240211) (lf 14161240211)) (lf 11363716799950764785700) (lf 1531287651155091538) (lf 2056315)) (node (node (lf 1279072875734867980) (lf 100067638165556) (lf 1279072875734867980) (lf 1279072875734867980)) (lf 139100905906333) (lf 53332555767885) (lf 3293455)) (node (node (lf 8412526040113556504708) (lf 15772221512) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 8412634141899923931268) (lf 15504023779) (lf 3211591))) (node (node (node (lf 110510650499207) (lf 3391869) (lf 110510650499207) (lf 110510650499207)) (lf 7449600047) (lf 14966989007) (lf 958515)) (node (node (lf 5838659603) (lf 15771877406) (lf 5838659603) (lf 5838659603)) (lf 11437512784544503480342) (lf 52232641372183) (lf 114852565098911132447113276)) (node (node (lf 86441664369572064459407374) (lf 13087719478) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 106115691405495) (lf 139103322218709) (lf 3490079)) (node (node (lf 100616656707719) (lf 136353804124246) (lf 100616656707719) (lf 100616656707719)) (lf 127008023060679) (lf 13208400242012121219142) (lf 3178833))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc3a515c3ed0a01 0xc2a183c3070d2a 0x12fc282430f85a2 0x1ad41758976945b) (w 0x28c6440883c945f 0x140e28486810a05 0x14263b28755102a 0x28d62ce8a338266)) (q (w 0xb8251bc59d0a05 0x205251cc2c30d6a 0x1a2c17e4a3b9112 0x21343e18a3d8c06) (w 0x206c40e874d0e9e 0x1b2c1f681eb0a06 0x28fe44487bc8e9b 0x4bc17d8a418eca))) (q (q (w 0x220443f4a438586 0x2916085812e90ff 0x110c04e80ad0185 0x193c01c83de948f) (w 0x1ba438484f109e6 0x28ec3b24a49899e 0x4cc526c5051497 0x1a342824a4f80ee)) (q (w 0x1a642794a518d06 0xb0c17d4a538e12 0x12fc26f4a558226 0x2966444888694af) (w 0x144628886930a2d 0x13d228bc5b307fa 0x29760778a5b87a2 0x19f452fc33505c1)))) (q (q (q (w 0x41451b4a618d1a 0x298e342871c946f 0x29964bc864f12dd 0x27cc533c3530e15) (w 0x1a443844a699336 0x29b60ca890294d7 0x912537ca0d1356 0x17fa1c0c381070e)) (q (w 0x22043b94a718bb6 0x2054444880a8ee7 0x24040ca89a894e7 0x21cc3ba4a759416) (w 0x221c38e4a778f6a 0x22043e648878eaa 0x29ee43e87f094f3 0x1a3a53eca7309c1))) (q (q (w 0x1ed2432c75510ca 0x218c40d47b590e6 0x28fc3d84a7f909a 0x2a0e34485ec9503) (w 0x2682542c8811019 0x2a1e4a289990c52 0xb741cb8a790f65 0x2a2636b830a94f3)) (q (w 0x144a545c3ff0a29 0xf242784a8d8b6a 0x2a462008510951f 0xb92549ca3f0f95) (w 0xe5c33f87cf0f6a 0x1a5417547b594f2 0xabe157824494f3 0x9e613e827905f1))))) (q (q (q (q (w 0xb8a54ac7bd05f1 0x19fc16e4a978586 0x193c38742dd85ca 0x2a6634d870a85cb) (w 0x1fda3a7c74f0eed 0x8cc217879f1052 0x2a6e36786dc8eef 0xc3254ec9e113aa)) (q (w 0x1b4436e4a9f83fe 0x2a8e3908a289543 0x39c552c2d505d5 0x2aa615c83a0954f) (w 0x1392555c3530e19 0x1c3226ec4dd0cfa 0x2ab62a984e58652 0x1e8611987450f41))) (q (q (w 0x2abe3d9888110e1 0xc1a558c4cd09e5 0x17b2559c38503fe 0xd743864ab58d16) (w 0x2ae63758244956f 0x91255dc58909e5 0x22043d94abd84b6 0x24ec4e6801a957f)) (q (w 0x2b06329870e939b 0x20cc3dc4ac38b16 0xb8c563c811158b 0x203a565c4e11593) (w 0x1384566c84110c6 0xd741754acf8bda 0x2b4e0fc830695a3 0x2b2a408c8331021)))) (q (q (q (w 0x1a7c28a4ad58d6a 0x2b66322870e95af 0x211a56dca8510e1 0x2b7e41d8add9112) (w 0x175a570c6e90aa1 0x1a342704ae38b06 0x1e7e3cf823295cb 0x2ada573c727133d)) (q (w 0x12143374ae98b0a 0x238c477801a95d7 0x2bb636b830c91df 0x2bbe0d781b1121e) (w 0x220a568c2d115a1 0xdb417c488390e6 0x1ecc440878e95e3 0x1e4443987ce95e7))) (q (q (w 0x1f3e2cd85008f23 0xb7257ac68d05c1 0x2bde3a481b50f66 0x199c2178a7b10b5) (w 0x2234439881890b7 0x29ee436873a9033 0x91257cc0070f3a 0x1fca57dc34b06b6)) (q (w 0x29ee217800714f6 0x1fca57ec2c305bd 0xb441764aff90da 0x2c0e36187ce9603) (w 0x2c1640688810fcd 0x1b14583c2c305f1 0xd341af82449613 0xd7e3a28742869b)))))) (q (q (q (q (q (w 0x10bc3ab887b0fdd 0x1d1634485e88e87 0x1d24406883d09b6 0xe2413082448e93) (w 0xb4418782ed05d6 0x2076419881c8eaf 0x38c552483d8f86 0x2c2e0718ad0954b)) (q (w 0x912586c1bd0435 0x3a45684b0f85ae 0x2c261b68b0895a3 0x1a82588c68909c1) (w 0x158c26f4b138dd2 0x6f42f64b158d6a 0x26841dd8998962f 0x2c6e41e85029633))) (q (q (w 0xbf252ac6cb14a9 0xb0c2818b1d907a 0x41451a4b1f8216 0x1fae41987ea946b) (w 0x4d43b7c7530edd 0x2c8e1dd84da9643 0x1cee39e873b000d 0x4d239ec7551529)) (q (w 0x29cc3e74a958ece 0x1f3e25f86c309be 0x2c9614582850741 0xb8c593c68d09bd) (w 0x2cae03a81329653 0x2cb62cd85a111e9 0x25ba597c07b0831 0x2602598c9670776)))) (q (q (q (w 0xc2a599c9890776 0x2c3e0d78207161e 0x25d259ac2d105d1 0x1d4c3cb4b3785a2) (w 0x1f163a987c48f2f 0x27623a9c7530f75 0x8ca3ddc3c3077a 0x74c59a4af995f2)) (q (w 0x1e763ce82329673 0x10ba59dc68b05f1 0xd1412247f38fe6 0xd641a48244967b) (w 0x1d9a1a4c9a71192 0x4d43d9c7b31102 0x2d0651887e6967f 0x1e3a5a1c7291331))) (q (q (w 0xdc1754b459462 0x2d2613082ea968f 0x2bc25a5c6b505c5 0xdec5214af18d8a) (w 0x25825a6c6c50206 0x218c3f44b4f8e52 0x4d45a8c76b0fd3 0x2d5658284e096a7)) (q (w 0x2d5e03d80771139 0x2d66362810305fd 0x1d9a5adc7291289 0x2d7e2708b5d950a) (w 0x1cd639b8735000d 0x1ec239bc37b16b1 0x218c3c94b619476 0x141a5b1c76b0f27))))) (q (q (q (q (w 0x2d9e5228b659496 0x12fc5b4c6cb0216 0x2db658e850696d7 0x2d2a5b7c7291355) (w 0x2d740974b718ea6 0x2d7426f4b7389be 0x6940d48b4a96eb 0x2de6083813296ef)) (q (w 0xbda3b4c8730ed1 0x23a217bc2ff0d06 0x1ecc17142ff820a 0x2df6394899a96f7) (w 0x27ca58fc6cb163d 0x6f410f4b7f8e42 0x1d543de82fc9703 0x1db456282e08eab))) (q (q (w 0x4ca5c1c679158b 0xf6427c4b8596a2 0x23c403d88e4970f 0x2e2e03d8b809713) (w 0x1f925c6c59b129d 0x158c3e74b8f9112 0x22243c647cf8d6a 0x2db23dec7bd1723)) (q (w 0x13342894b6d8d96 0x2e5619f88c89727 0x1b2c180883d0a0d 0x2cf61a78b3c972f) (w 0x22ba06dc0db09ad 0x1e5c10d44d780ea 0x2e6e26684f49733 0x17aa5cec8891075)))) (q (q (q (w 0x2e5a5cfc2e30d16 0x4d25cbc37b0226 0x1ec1104ba196c6 0x2e9629686dc9747) (w 0x66c0794ba78da2 0x272406d86a09753 0x36e32184410c82 0x272600b80130249)) (q (w 0x2eae1f685ab0a05 0x2eb628386890bfd 0x295a5d7c19511d1 0x1a4c2784bb18ad6) (w 0x2ece294857f0dba 0x1a5438585f505d1 0x3ca5dac6dd0d22 0x148c54d4bb781a2))) (q (q (w 0x1a6c12d82e89773 0x4b25ddc25f0e16 0x2efe5d58bbd9496 0x2cd25e0c5d11769) (w 0x137a5a3c2d1168e 0x4f43bb4bc38ad6 0x12d42104bc58276 0x2d740964bc78a42)) (q (w 0x2f2e439888c9793 0x206651688190e39 0x1b725e6c19b11b9 0x8e41c64bcf8a52) (w 0x240924bd1846a 0x2c1420e4bd38016 0x2f265e484e0960b 0x267241fc883107d))))))) (q (q (q (q (q (q (w 0x16cc28748839772 0x8763cb821c97ab 0x143a5ebc51b1735 0x14525ecc4d30b5e) (w 0x2f6e36b811909aa 0xeec541ca8309c1 0x4644e64bdd8d62 0x14642e7851497bf)) (q (w 0x2f8e2d58a7497c3 0x29ce5168a7309bd 0x22a25f2c5ab1459 0x2ec25f3c07b00ea) (w 0x289c59e4be98d5a 0x1dbc0964beb86a6 0x2dd65ba812c97db 0x268458c86b109c1))) (q (q (w 0x2fc653f850697df 0x8e416981db05d1 0x2e165c2841a97e7 0xc325fac8811091) (w 0x27325fbc05b00ba 0xbac59a80d1006e 0x2d0420c4bf985a2 0x198c332877697f7)) (q (w 0x2ffe2b58bcc97fb 0x102a600c6890c05 0x300e1d785230a5a 0xc02602c1e10c01) (w 0x22343e0871d0d0e 0x212c426887310c6 0x1bfc41f85ea8603 0x20fe35586490372)))) (q (q (q (w 0x210a603c62b13bd 0x2b342f44c099066 0x303609e815c9817 0x212a607c6450e15) (w 0x218c4264bcb9796 0x20365fa880c909b 0x211a41fc341107d 0x18ac4e94b919722)) (q (w 0x30460518bc497eb 0x4e405080a315f1 0x2860bd817d0276 0x304e50085ab1205) (w 0xc32271cac709c5 0x1b7260ac1e101f2 0x218c4204c178d9a 0x2be05782969083))) (q (q (w 0xc2260cc69b05d5 0x28ec4374c1b840e 0x307e1bf8244983b 0x2e4a610c5d10a25) (w 0xed42f64b938a36 0xac01682f09847 0x2b6e56d84de984b 0x309e35186a713e5)) (q (w 0x2802614c64f0e15 0x2e7440a4c2b8e3e 0xeec28385ed102b 0x278a5cec5db07da) (w 0x1c7c50b4c2d8e3e 0x30c638f8a1e985f 0xba2619c71f1325 0xa1c55e4c359532))))) (q (q (q (q (w 0x119e233809c957b 0x2f121afc35f000d 0x30de0ae815f011e 0x30da61cc5af0a21) (w 0x2940518bc50682 0x1dd43be817d02f6 0x1df603c841c8eeb 0x289a61dc2090619)) (q (w 0x16ac4794c3d8e3e 0x310618c838c987f 0xbb2621c7231351 0x202c2704c4583ae) (w 0xeec53e8504988f 0xc22624c6b1097e 0xa2c1864c4b851e 0x914626c2d1061e))) (q (q (w 0x314634886eb189f 0x1802629c71f1355 0x1b5460d4c558bb6 0xc3c6268c4098af) (w 0x2d265a482ec9883 0x106262cc64f0bf5 0x1f543e94c5b96aa 0x31762ed86028fa7)) (q (w 0x1d5c6204c5f87da 0x310616882eb189a 0x1c3a62fc6c718bd 0xf3c0ed4c6184ca) (w 0x19da631c2ed09ea 0x30243b645d58baa 0x319e0908bf898cb 0x17b2634c0d70d41)))) (q (q (q (w 0x4b4344876d1812 0x49a604c6b11792 0x1062093c1290022 0x3ca094c847171e) (w 0xc22423c0110012 0x21cc4254b8f80b2 0x21ce3518bb09097 0x13ca5d8c71f127d)) (q (w 0x1c7c4bc4c6b8afe 0xd541a3824498db 0x8d411f836498df 0x29ce25f8a7298e3) (w 0x1e02639c385060d 0x2bfc3ec47818faa 0x17ea57fc3c7085e 0x31de3848c758d2e))) (q (q (w 0x31e64f183bb142d 0x6b4019826303b5 0x8360d7820c98f7 0x19ba376c6430dd9) (w 0xebc204466f8c7e 0x17861d985e08813 0xf8a1edc3ad07b5 0xeb41ee43e3875a)) (q (w 0xf7e1d683de87bb 0x145a1f0c3ad07c1 0x6bc10545178a42 0x8460d782108417) (w 0x102a107c1af041d 0x18f432f440b875e 0x76e0d681da8cbf 0x7720ecc1ad03b1)))))) (q (q (q (q (q (w 0x6b40ef41dd835a 0x2bae31f8aea83bf 0x2af263ec6d1061d 0x18d43264abd835a) (w 0x192e31a864a8c9b 0x7da0f9c1a703e5 0x69c0fa41f7834e 0xb3e0d482ce83eb)) (q (w 0xf1a265c3a90995 0xe9c1fb43c7874a 0xfee1d383fa87ef 0x7121fcc3a707f1) (w 0xe941e241c5834a 0x199e31b8666878b 0x71a2eec6390bb9 0x6940e441c7834a))) (q (q (w 0x31fe3548a968393 0x2a5a559c11b1565 0x244c1a44a978d6a 0x28ae3638a2a8693) (w 0x2c5a517c6a7145d 0x4145d54b178d66 0x2f0e3568bc29757 0x2c3a5ddc35b1775)) (q (w 0x90c5f94b0f8daa 0xc06362830097e7 0x2ff2524c43f1491 0x31343ab4bfd8c6e) (w 0x291e00a8a468eaf 0x1a5cec6c71739 0x1ce400347418e82 0x1e39f80068e73)))) (q (q (q (w 0x9a39fc747004d 0x1d4401347478e96 0x33e3b180ce804f 0x8ca3a5c7990465) (w 0x1e8c12c42338f36 0xa0e3d2828284b3 0xb3a3a8c7ab059d 0x1ebc16747638f5a)) (q (w 0x1e663f7842e859f 0x10ba3cdc7f1085d 0x1fdc21747a38fea 0x10be3fc842e8f4b) (w 0x11ea22bc7fb08ad 0x2024265447b8ffa 0x14fe410853e8997 0x17723d5c8390bb9))) (q (q (w 0x219c34745dd906e 0x1ebe435868e8f5b 0x1dea347c8690d1d 0x220439f477b9112) (w 0x33e44080ce8e7f 0x115a12cc88104b1 0x220429f44579102 0x1eb644087ac8a7f)) (q (w 0x1d1a3b0c8630ec1 0x218c141474790c6 0x1db6419876c8507 0x1de23bfc8330efd) (w 0x1f5401347798faa 0x1d2e43d874a804f 0x1ce23ccc87b0f31 0x21f4119473990fa))))) (q (q (q (q (w 0x1e6e43e879a8467 0x1e223c1c86d0f05 0x21b43ec478990da 0x1f6643687e08fab) (w 0x1a3a8c86d0ea1 0x217c3d1400790be 0x1d7e414875e8f47 0x20123edc8290fb5)) (q (w 0x20a441247e19052 0x1d0641487408fdf 0x1d6a3d2c8290f49 0x10e400d475b8f92) (w 0xec61d8801a8873 0x6a1d6c3ad0035 0x271c00d47c9922a 0xe8e1d1801a8fe3))) (q (q (w 0x6a1d7c3af0035 0x10cc00d43b38766 0x10fe21f801a8867 0x6a3fac9490035) (w 0x26bc00d47f7937e 0x1fee4d9801a8ff3 0x6a3fec9970035 0x26dc00d480593a2)) (q (w 0x20864bf801a9013 0x6a412c9c30035 0x259400d48299376 0x20de453801a9067) (w 0x110a00dc8cd0035 0x246422140198032 0x3e00784429073 0x20e200ac0150885)))) (q (q (q (w 0x6cc2f04443926e 0x1f260d187c88bc3 0xe8a3f8c9350fe1 0x6cc1d943a3922e) (w 0x1eae0d587aa8767 0x1fd22eec1ab0bb9 0x24b43fb47f5920e 0x1fe648e87f88fef)) (q (w 0x1ff23fdc9210ff5 0x24fc40247fd9226 0x20264928808900b 0x2092410c90f1041) (w 0x24a441448259262 0x20ce48588329053 0x6a41bc89b106d 0x2c3c183401b9182))) (q (q (w 0x217e21a8a489073 0x2e7a431c009148d 0x6f42f84867837a 0x13441e883b090d3) (w 0x21ae2bf84f309f2 0x21b616382c515f1 0x21ee16e82e10376 0x3c00a80191399)) (q (w 0x2abc170487d9446 0x1a9c35289e89103 0x93c22787769113 0x226e2f585ed0c6a) (w 0x229e4b383ed12e1 0x140c26383ef0e75 0x125c22b48cd8a0a 0x191c2b683b90122)))))))) (q (q (q (q (q (q (q (w 0x24560e782ec88af 0x1af4516491985a2 0x1a8c3528a16926f 0x259625385d69293) (w 0x25fe35286a912dd 0x2940bd8c1102f9 0x21042f5499782fa 0x147427a49af8f6e)) (q (w 0x26de01b82e89367 0xf124ddcbf305a6 0x130453d49bf8fae 0x2d7426e49c38986) (w 0x158c4e8c135138f 0x292654284dc948f 0x2afc5428ae505c1 0x1c3412f8ab895cb))) (q (q (w 0x147c36e425f8e1e 0x2be2587c6cf1573 0x76a5cfc1e703da 0xba4175803704ca) (w 0x2fce387870d0d36 0x26ee16989bb05d5 0x226a608c0fd0e75 0x1452640c68b0592)) (q (w 0x7ac62a4c838d32 0x4cc17a8220990b 0x6fc1648af885eb 0xbd2643c21f05f2) (w 0x22c217ac7970ede 0x231a644c8f90322 0x4ba645c8a1032e 0x1941af4c8d81fa)))) (q (q (q (w 0x323409a8c8f80de 0xb2407e82fa9923 0x7a40f187a106be 0x88c11081bf0372) (w 0x325616582fa9927 0x323c6494c9781fa 0xe141854c8f992e 0x1b5c168811f1927)) (q (w 0x326e4c889011933 0x4ba64ec79310e9 0x2b6264fc21b182a 0x3ec0974ca18aa6) (w 0x1a3434082fa9947 0x1d945428a3f09be 0x3296081812f0ece 0x1c32653c68d05f5))) (q (q (w 0x118c04e4ca98dd6 0x2cd40da8c9e9957 0x180a64fc6d705a2 0x3bc1d14cad83d6) (w 0x117c43e4caf81ce 0x162407684f29963 0x32d62c38a8e9967 0x21f265bc0ef09e5)) (q (w 0x32da65cc5bb0b72 0x45c43e83af0af2 0x143c289840107fa 0x133465a8cb91276) (w 0x5400c87fc9977 0x8546404cbd801e 0x1ec1dd841c997f 0x330e64c89809983))))) (q (q (q (q (w 0x33164d08c991311 0x194663c1010265 0x30460838c109993 0xbea665c07b0265) (w 0x4745484ccd8206 0x32ee28e8cba9523 0x2732667c51d09e5 0x2f7a668c117023a)) (q (w 0xe9426d4bdf8242 0x198433b4cd38752 0x1e64429864c99ab 0x18d4127844b19af) (w 0x335e31a8cd699b3 0x6d410f4cdb849e 0xa943a587a699bb 0x1e663cc87fe8f4f))) (q (q (w 0x93c3264cdf893e 0x338e16882ea99c3 0x3396266851d0a25 0x17aa057c38b015d) (w 0xa3c57d4ce78c72 0x180a674c1af0c7e 0x4644024ceb8d16 0x9c417b4ced8242)) (q (w 0x69410f4cef84e6 0xf043a44cf1834e 0x1343014cf38c8e 0x9d41388c5499eb) (w 0x33e6037813499ef 0x1b6c2f5884110e9 0x33ee35286bb0bb6 0x4fc16680fb019d)))) (q (q (q (w 0x1e9c3d487390986 0xf044e140cf854a 0x4fe66984df09ba 0x237a152c4790bfd) (w 0x338a23cc35306a2 0x12c67a47a986a6 0x237e3b788788097 0x33f636d8cf58266)) (q (w 0x17a267fc44b19c1 0x1ec10f4d018bb6 0x34161a98b349a07 0x341e2158427093d) (w 0x17c2684c45319ad 0x333a685c44d08a6 0xfec20d4ccf899a 0x1a6c3864d0d878a))) (q (q (w 0x34461a982ef1a1f 0x18d467087a110b1 0x1f8c2aa8d0c9a27 0x1cec1af87f30fba) (w 0x345622985e89a1b 0x345e35d85db0095 0x317268cc4cd09ed 0x1ec20d4c5d8d76)) (q (w 0x339e31a8ce69a37 0x4d268ec03b0759 0x126c20e4d1f80f6 0x348e10383109a43) (w 0x2de2692c65503b5 0x32c26f4b7980ca 0x6400a87f68197 0x1bc1114d27801e)))))) (q (q (q (q (q (w 0x14745454d29837e 0x1aec62a4a8b899a 0x34b636b830e9a57 0x882697c0ef1009) (w 0x88a698c76b0f26 0x2faa699c13516c6 0x76a5f5c353127e 0x1ea4682803718c2)) (q (w 0x34d60c6815498c3 0xc4268ec1ad1a39 0x269c65e4d37823e 0x111c2258748997b) (w 0x330e66188f08e93 0x34e631a86390bd1 0x21d269dc10305f9 0xeba69ec6db109a))) (q (q (w 0x215c3254d3f8032 0x1f643f948578f4a 0xa6c14f879e9a83 0x3c00a88089a87) (w 0xe826a2c9fd0032 0xe141d04d478706 0x1b5c5ef85129a93 0x39c5a48c629a97)) (q (w 0x1452631ca5d05aa 0x353636b84010242 0x13d42a583fd1961 0x39c0708bdb09e6) (w 0x352c6a689cd0232 0x32c62668a5d05a2 0x136a6a7c1ed0c05 0x33642f84d518982)))) (q (q (q (w 0x14746584d538432 0x162c2bd887c9963 0x1d763ae80a69aab 0x355e6688cb90a21) (w 0x356639287291351 0x8826adc6c91909 0x100c3044d5d9722 0x35861df84189abf)) (q (w 0x41c28c873b07ca 0x87a6b1c0f901fa 0x176c0f585ed168a 0xd440768ce29acb) (w 0xbf416487769acf 0x1fa41108d630542 0x1d943b58a3f0f26 0x22e42b287f3026a))) (q (q (w 0x6340c881e111ba 0xaac059866d052e 0xe04122887d04de 0x1a4434c86eb0dd2) (w 0x1c3c38686530caa 0x288449c893b0aa6 0x358e03d89cb1446 0x29ea6b4cd1f13c1)) (q (w 0x1fa420e83bf0772 0x3f40838d690ed6 0x28544e58a211272 0x32026b5c9e100f6) (w 0xbec67782150cfe 0x1d945188a3f05ee 0x1c5c6b581330ece 0x1b1403d89cb1272))))) (q (q (q (q (w 0x167c2cb85a11936 0x28544ff8d5913c2 0x64445c4c818e4a 0x32046b6c49b19df) (w 0x16844808d5913c2 0xee42174c818e4a 0x1e4c3f48c8f083a 0x4cc3b2876b147e)) (q (w 0x288449c87171ad6 0x278403d8a151396 0x171c36285970b3e 0x27fc2d08c9b1902) (w 0xc322e3c7251ab2 0x1e4c10f81e118ce 0x34140da81350ed6 0x319e1a986d705a2))) (q (q (w 0x7ac22683bf1a19 0x325c20e841b0092 0x28fc3f4817d0e6e 0x4cc3b2876b0ef6) (w 0x1b1403d837b0206 0x155c0c688dc8093 0x21f42358cb91ac6 0x1c3438786e90ca6)) (q (w 0x17240244c818aa6 0x21f42358c811202 0x1c3c38686530dd2 0x272c51089390aa6) (w 0x87a024c6c513fe 0x2c8441a45c983d6 0x199a640c07b0b96 0x29c38e875f10c2)))) (q (q (q (w 0x11c0f581e30d0e 0x29640be873705f6 0x4cc3b2877b147e 0x2186362837b0206) (w 0x2184686c1911201 0x320424d84911172 0x171c63389910092 0x1ec3908a2906a6)) (q (w 0x1c944ff8a1513c2 0x168464d40499ab2 0x218603a8cee8b8f 0x1cec4f883c313a1) (w 0x3e407e810719ca 0x1e7a640c9cb1272 0x12942464d6386e6 0x21f433680b307fa))) (q (q (w 0x195437586e9048a 0x24ec387870d0ca6 0x78c65f4d6b9446 0x1e4c17b8c8f05f6) (w 0x1d943b58a31147e 0x10bc6408c910ece 0x272c51089390fe6 0xf044e84c818d62)) (q (w 0x1c5c65d89f11902 0x171c36285970b3e 0x24041a98d6b0aa6 0x2142640c5930b42) (w 0x1c4c647cc851642 0x32043698a1d0d8a 0x27fc2e387211452 0x28542d0890110c2))))))) (q (q (q (q (q (q (w 0x171e0248d590e4a 0x176c64284770c05 0x2be2430c1eb0d92 0xbdc16482cb06ee) (w 0x17aa1bbc1031a76 0x19fc0dc821b049e 0x1e5c5188d3b06ee 0xdde42888490f8a)) (q (w 0xc3428c8401041d 0x2be616886d7189a 0x20bc2ff846d0b95 0x32063b2876915ba) (w 0x91433b86570029 0xdfc337820f09a6 0xc3c626830d15f2 0x198c640812f01f2))) (q (q (w 0xaf416886d708d6 0x354a57cc6c10972 0x341c1cd8c9f0782 0x1c843ff830f093e) (w 0x4bc2e5873501f2 0x1e5c420882d1946 0x204c4078a850ede 0x23742b18af9027e)) (q (w 0x185450e85db032e 0x288449c893b0426 0x326c20689cb1446 0x32c44f886b10dae) (w 0x1940378a151322 0x28a224fc0751172 0x127c3ffc72118ce 0x218c4e6449f9322)))) (q (q (q (w 0x1c3432a80e70dd2 0x32cc511870f09e6 0x1c2c69282ee95f3 0x1084348869509de) (w 0x15e443e83fd0a1e 0x28a41a98cb515f2 0x133428e8a5d0e42 0x12e415e80610426)) (q (w 0x2372633c0751172 0xfda640c563032e 0x324443086030fc6 0x20d4415876f15ba) (w 0x180a64fc1eb0bb6 0x337c1fb87491092 0x341c3f185db0d62 0xddc6864749900e))) (q (q (w 0x272c510893910c2 0x4fa403c1eb0bb6 0x1d246488767150a 0x320464f85cb100e) (w 0x1ac430a8a1d03d6 0x24e4633874993e2 0x103450a89cb1442 0x27fc2e3849f0d8a)) (q (w 0x22e46ac806500de 0x201e024872500ea 0x40c0998a410e6d 0xbdc0838c8698cf) (w 0x199438a81b9192e 0x2b743c98c85043e 0x4d43b2876b147e 0x1b144e58a211272))))) (q (q (q (q (w 0x320630a8a1d03d6 0x27fc50a849f100e 0x171c0248d590e4a 0x122c00880b6893f) (w 0x31ec01b80c301e6 0xd4c3d48d051a8e 0xaf40cb87211452 0x18403a88b90972)) (q (w 0x26446588c990426 0x27205bc9910ffe 0x122c33b80c30caa 0x32e42bc85bf0912) (w 0xd4c65a8cb315f2 0x147452e87211452 0xaf44ff85c5099a 0x288449c87490972))) (q (q (w 0x1b142068a151396 0x27fc2e3849f016e 0x3564032806f00c2 0x12439280751172) (w 0x171e330871c8b7f 0x2dc50a85bf1901 0x27fc6ac8049093e 0x1d046b140498e4a)) (q (w 0x87c14e81bf190e 0x1b143e287970442 0x127e03d8b42816f 0x13cc27a845f07bd) (w 0x1d2600580e70b7f 0x325a3ffc6eb0e15 0x319409a48079482 0xd740ed8b3495f3)))) (q (q (q (w 0x2d1c0ed4b4395a2 0xe4c1104c65966a 0x87a1c9c76b0f26 0x321e09a8c8196c6) (w 0x19543854c9f836a 0x32ee1228afb1963 0x144c287805b0245 0x133428f8749197f)) (q (w 0x33e439d4cdf8d9e 0x1062651ccc91946 0x3bc3f484f5076a 0xf9409983af0ed6) (w 0x144c28780f9023a 0x1b3c266851f0e92 0x7960f282209993 0x3a43c98cdd1601))) (q (q (w 0x78409987fd0ed6 0xc2407c81210232 0x337616886cf061e 0x1c844d58bd11685) (w 0x327a5a1ca471192 0xd241868b3503c2 0x33745a1838b023e 0x266c58c8a471192)) (q (w 0x1ca44bd8b0f05a2 0x12424f86cf0426 0x2d0e394897a8693 0x214264fc5871581) (w 0x290417b4cdd8f8a 0x165c3f94d0d8266 0x201c09945978b3e 0x337a2cfcc110e76)))))) (q (q (q (q (q (w 0x244c4cc899b1992 0xbcc24f80490e52 0x304409948078692 0x6e4428879d0ede) (w 0x33fc6604cc9837e 0x1f0451887e90bd2 0x1e7416482f90f7e 0x35940df859f10aa)) (q (w 0xeec35885db0d92 0x1e3266fcd0d020e 0x884164873d8e7a 0x167c0dc8cdf0f3a) (w 0x1ac41dd8d65037e 0x337e3648d0d020e 0x17b23c8c791072d 0x6940d58cf1168a))) (q (q (w 0x724640813299ff 0x3212640c7831822 0x184c4d18d651992 0x24441b983790e2a) (w 0x1b1435889a5132a 0x337c3328c8e9993 0x1c8466486131346 0x26944ca89110d8a)) (q (w 0x184c4d14c8f9342 0x2c646478cc983d6 0x12440387291332 0x13ca403c349093e) (w 0x266a647c4cd0a3e 0x34ee0248729161e 0x32f26a9c35d1585 0x319a6b1c5b90b76)))) (q (q (q (w 0x354c6b188eb1992 0x291c46487211356 0x201c69d87291632 0xd2624f80490692) (w 0x1b240f58d5d0c05 0x2d8c099449f8bb6 0x464107830c900f 0x351c5a380f30022)) (q (w 0x1c844f183530f52 0x184c4c082d1032e 0x2d8e15e8b0f0d9e 0xfdc3b68c910fc5) (w 0x1cdc43086030f86 0x7ac0c88b8906ee 0x1945f38b630d92 0x277448d821300de))) (q (q (w 0x184c4ed85db135a 0x11c42608cda86ef 0x17ac38e8223088e 0x20bc4e885cb09be) (w 0x2a145188a590f26 0x1da41b385530dbe 0x1c2c3b387650ed6 0x99409a83a10e1e)) (q (w 0x341463281b504b6 0x168439089e306a6 0x84c66189810d82 0x2c3c5fa86b1135a) (w 0x276430989db0bb6 0x158c0c688ce96c7 0xe8414c82f49713 0xd9c38a8c8510a2))))) (q (q (q (q (w 0x218409f42f58d92 0x1d9c3b28a8515ba 0x291c08381350786 0x63417a88cf1a1a) (w 0x2e2439089e306a6 0x2d8c0f58c6711e2 0x2fd44ed86b106ee 0x2c3c4ec891b13ba)) (q (w 0xbd602483490c26 0x68438e84b319a9 0x1ba40b68a590b1a 0x1c3c3b283670dbe) (w 0x99409a83a114d2 0x1ea46828c6504b6 0x168439089f306a6 0x27ac64c86c111e6))) (q (q (w 0xe4410985c51306 0x2a0a1bbc613161e 0x4d43b38a851462 0x29a63588b35036a) (w 0x2a0e15982ab0489 0x2d8e24d8b530839 0x1c8423c8a691916 0x29a603d83bb148e)) (q (w 0x2e413d81ed019d 0x1c74111821f0f76 0x29643c989d10342 0xd9c2a9816d0dbe) (w 0x1c2c3b387650ed6 0x91c09a83a10e1e 0x31940da825b04ca 0x285c1a987a91a0a)))) (q (q (q (w 0x23e436085a10e42 0x26f44c48cc5141e 0xddc5348a111256 0x184c1c882130b8a) (w 0x6b417440cf80f6 0x15844e8425b8362 0x172a534c90306ef 0x167c2cb87f30aae)) (q (w 0x107443083bf0772 0x126c3f6883510a2 0x22ac4688247016e 0x6341c080fd020e) (w 0xd9c4798d0d0322 0x2a0c0f583a118ce 0x27bc4f689b113d6 0x1b1403d89e9123e))) (q (q (w 0x9bc0f58cde8b3f 0x23b447e88fb0dde 0x33fc1798a69071e 0xd9c03d83bb0d62) (w 0x3f408380b694d3 0x7ac6608d0d0fda 0x236c46582470936 0x6341c0889511b2)) (q (w 0x1ac467f8a470322 0x2de1b3807b0776 0x65c660849b1165 0x7ac3b588d90fd2) (w 0x29a40818c670266 0x291c54183a1016e 0x289a05bc07b0776 0x190c31e870b06ee))))))))) (q (q (q (q (q (q (q (q (w 0x96c03d83bb016e 0x20bc2cb85ca816f 0x1eec1db87691902 0x91c2b18a47026a) (w 0x6341c0849b11ae 0xe8463388f91912 0x26f45078a8303d6 0x2dc5098a111256)) (q (w 0xb6c4dd825b0b3e 0x11e205bc07b0426 0x1ec1dd8a470e42 0x167e3908a1686ef) (w 0x2dc1a98b7f06ee 0x184c58782f5019e 0x3ca05bc0490692 0x2a0c1d040cf82da))) (q (q (w 0x23c40c888a885eb 0xdde15e88b68693 0x20be1fe84011a7d 0xeba44ac6c91959) (w 0x133452e4a6981ce 0x178632085e09713 0xbaa640c7211355 0x3e417b49b7936e)) (q (w 0xf342578420990b 0xca460744af810a 0x15162a286ec981f 0x322620081210a21) (w 0x2142645c4d50761 0x149454d4c918ede 0x2de02480b71987 0x306a662c77902b9)))) (q (q (q (w 0x1ca44ce4c1b8716 0x11ac6a24cc9816e 0x336e27782ee99ab 0xbd266fc10311e9) (w 0x18ac29742f59376 0x1ea436e84eb1a77 0x34941744d3f8da2 0x1a4434a870b136e)) (q (w 0xbe43de821e9a4b 0xbac17882c1036a 0x27e403d84eb03d6 0x18ac30989d50a5e) (w 0x26143628d250dba 0x2fcc17a83671a7e 0x17143908a0106a6 0x2dc49289fd0426))) (q (q (w 0x3482024c0491992 0x191c2f440b780ee 0xbea17ac6ab0772 0x143a3dec10306d6) (w 0x11841ef4cc987ca 0x34fe02783f69a43 0x30446aec1f105f9 0x358e3cf879d0e82)) (q (w 0x35ae238846d0bfd 0xe9c1d284151359 0x35c60fc83089adf 0x358a6b9c3c309b9) (w 0xf3c0ed4d638d92 0x35de6148d249aeb 0x35e60f080f9060d 0x256a6bdc71f12b9))))) (q (q (q (q (w 0x17343864d7d8e4e 0x16ac3618c489aff 0x360632787089893 0x30ea6c1c72312b9) (w 0x2ee44a74c3b8daa 0x361e1dd84189b0b 0x25426c4c6450bd1 0x1d0c0494d8b8e4a)) (q (w 0x144c24184088e87 0xec2fb81da9b1b 0x35d61e88d749b1f 0xf1e39a87d7078d) (w 0x1f5e1768b4903b5 0x2c8a600cc011455 0x21042f64b238d62 0xa4c6254d91901e))) (q (q (w 0x364e26685149897 0x13e26cac6c71459 0x2e3c63e4d979aea 0x19da5c7c2d10da2) (w 0x366e3228d99891e 0x83a6cec3bb09b9 0x7841834d9f80b2 0x34402c87f49b43)) (q (w 0xe826d1c30b0612 0x94c66b4da58cea 0x3fc084835e9b4f 0x36a63f9842f119a) (w 0x36ae2818a7f0bfd 0x1c223c1c7830fe5 0x29fc3014dad8d36 0x36c63308d989b5f)))) (q (q (q (w 0xa440ed8c250185 0x35de1a98d769b67 0x13c26dacb0f1299 0x1b0c5394db7899a) (w 0x36ee52487e69b73 0x36f62ed83bb159d 0xf3c2784dbf8d62 0x149c6cb4dc18a4e)) (q (w 0x2ac628d8ab09b2f 0x2eb26cbcd9705d9 0x313a5d6ca3b15ba 0x1c3c34886eb04ca) (w 0x2af2627cb350e1a 0x2a8255ecb3506fe 0x15fc3874dc38a52 0x302e60584e09b8b))) (q (q (w 0x2ce26e3c5230db9 0x3a4622435986b2 0x372e0908d929b93 0x175a6e6c74509c1) (w 0x137a6e7c5b30946 0x141a29ec5370a7a 0x1dc4524dd18216 0x307a6e9c1990266)) (q (w 0x21ba60fc3a11a8e 0x177c3504dd5947e 0x375e1b682fa8bbf 0x13ca6ecc70d139d) (w 0x26f26edc4f10072 0x1fa45974ddd8c1a 0x23b408181330ed6 0x25f41d283a7028a)))))) (q (q (q (q (q (w 0x377e29289ad00f6 0x1ec6ef8a471195 0x147c4d689b91362 0x377e1d285250a46) (w 0x158c6f0c9c7025d 0x1b3c6ef86dc9bc7 0x1dc0c888a49bbf 0x1374409876f025a)) (q (w 0x48c0a288cb0ac6 0x5161d280f901b2 0x51428c861b0811 0x147c4d689b91362) (w 0x10ec54d85250a46 0x251c367854b0a9a 0x1c844dc41459bbe 0x379639489949bbf))) (q (q (w 0x371c4dc4145828a 0x334a0a2c6cf028a 0x258a6f3c5610d5a 0x1b726f4c3291472) (w 0xb5468e4deb8a5e 0x251a6f6c2f105d6 0x4cc03d8def8c5a 0x374440f876f0216)) (q (w 0x1b2c1d383a9135a 0xe9c20c4df1936a 0x2aac4e74df3874a 0x14b425a85d69beb) (w 0x376a6fbc54b0a8e 0x158c26e4df98a56 0x13cc06983a29bf7 0x151c2a6852b1bf2)))) (q (q (q (w 0x1c3455b8de89bf3 0x379c6fd89cf1196 0x1d4c5428df91362 0x26e46e8881f102e) (w 0xea41d38df11bee 0x1b2c2a3854f074a 0x32b44a34de7936a 0xe9c309862d1382)) (q (w 0x379a6f4c84d0756 0x37420a2c97d028a 0x1b2c6f3c3a9074e 0x37de56382e09be3) (w 0x37d26fcc71f139d 0x37d62a3854f0e3e 0x28ec6fec86f0db5 0x51438f89ca9bff))) (q (q (w 0x12d429085d69c03 0x1d4c2728a389c07 0xea4270881309cb 0x3c2702c6a9074a) (w 0x13cc27880d30072 0x26d2703c5470a9a 0x28ec703851b1ba2 0xca41ab82e10f62)) (q (w 0x273c70289b10e1a 0x153c1d483a71c02 0x1aa416186bf0a8e 0x272c4be8df512c6) (w 0xf4427c4df5828a 0xca41704e0181d6 0x273c703c70d1c0b 0x382e39289b89c13))))) (q (q (q (q (w 0x37d60a289cb1bea 0x193c4de86a50bd1 0x38361d583a50c8a 0x272a707c7271329) (w 0x26540a28e118e4e 0x3c1d141459bea 0x384e2538df58032 0x1a9c4e7857f1361)) (q (w 0x1b844324e158d46 0xd440a94e179016 0x1b4c28a4e19863a 0x38762bf8df89c37) (w 0x1c3a70fc57f1c15 0xe9c6564e2186ae 0xd5c3864cad8756 0x384e2588e129c47))) (q (q (w 0x38546e285f909ed 0xe8c06f87251372 0x1a9c4d88caf03ae 0x26f435189cf06a6) (w 0xf6427b45f98d4a 0xb540a983a30b12 0x17e4177869f05a6 0x26f44d88353195e)) (q (w 0x1a8c35286a7139e 0x32be6ff8dd08bf3 0xb540a98ae91c15 0x514177869b05a6) (w 0x21c436d4dff86a6 0x17b4713ca311c4b 0x26f40da83ab074a 0x38ae1e784f49c53)))) (q (q (q (w 0x1bac716c19502a1 0x382c387870b0b0a 0xd4c6ff8e290c9e 0x25f40a285f90d7e) (w 0xc8c4db45f99bf2 0xe8c70c80e902a6 0x17e60a285f901a6 0xb8436f86f31bb1)) (q (w 0x204c405875310ca 0x59c07589b109c2 0xeac1d283a902ca 0x387c38641658d52) (w 0xc74192871f139e 0x1afc0b2815301ea 0x25f406989630586 0x17e40a280d30746))) (q (q (w 0x59e1ab8df882cb 0x1bce28d8caf1369 0x1b7c432883b1c19 0x273c2c4870d0e1e) (w 0xeac1d481670e3e 0xe9c37941678d7e 0x3822657c6bf0752 0x383434c88450ea6)) (q (w 0x15fc6578a5309e6 0x382c37786a90586 0x210437885e8995f 0xb843d887b710ca) (w 0x232c65789cf067e 0xeac1d283a902ce 0x1aa44be82c30d7e 0x5944de85f912c6))))))) (q (q (q (q (q (q (w 0x59e5428e2482cb 0x5944d886f189c2 0x25f435f83a50752 0x5962fc89630d52) (w 0x26c4432880b19a5 0x1c2c6e285530dbe 0x193c1d583a905ca 0xc741ab8e2c995f)) (q (w 0x1afc38f89cf195e 0x258c354897d0586 0x59439289b90bf2 0x54a0b2ce0f028a) (w 0x17e618e8155031e 0x15fc6ed86990e1a 0x26e2657c3a30a52 0x32be6578cd38e52))) (q (q (w 0x21925cccb991089 0xeac1d486df0d8a 0x28e4194870d1bb3 0x1384409880b0ea6) (w 0x1ad416183a50752 0x1bac0c781549bff 0x5562fc85850e1a 0x145c4d6807713a1)) (q (w 0x6044528b6b136a 0x154c2c1800f0326 0x54c0a783250e1a 0x37944dc85f902aa) (w 0x27141d38caf1362 0x272c0a2897d074a 0x5564ca83a302ca 0x58c38686eb1a69)))) (q (q (q (w 0x3764623418186ae 0xb0c1d283a90d6a 0x5540a281808bf3 0x22963a988448303) (w 0xe940de85ef05c6 0x26f43598c478756 0x191455489471852 0x292c0974caf8e16)) (q (w 0x258c1618cae9a6b 0xc74192831f136e 0x5540c081530646 0x5560a2897d0746) (w 0x2c3c4da8d35146d 0x14520c0c103074e 0x26e218fc5130906 0x37820c0c57f0302))) (q (q (w 0x6044d88103074a 0x51e2a9814711da 0x16345878b691369 0xe9c0b18151032a) (w 0x144a0c0c4650752 0x602191c6cf0a3e 0x51e386870b028e 0x1ad41708a7702b9)) (q (w 0xbac4b182c3066a 0x16142bf88cb1362 0x4dc2a987291372 0x265438680d301ba) (w 0x2dac4d84147828e 0xb820c0c3a70a52 0x206a192c8650f62 0xea41d38b031bd2))))) (q (q (q (q (w 0x17e44d84a378d8a 0x17e253bc5290bf3 0x28dc4dc8a7718d6 0x2a3253bc2eb12c6) (w 0x161c6474a8d8a46 0x32be34886dc96d3 0x26d4657851f0bf1 0xbac4b180df14ee)) (q (w 0x33322fcc0d301ba 0x17e40a34a778586 0x1ad427182e0828f 0x334a271c3a50752) (w 0x17e63678151151a 0x28e40bd877f0f71 0x23b44b1836b0206 0x26c42fc814306ba))) (q (q (w 0x164c241801916d2 0x4dc4e285130a2a 0xca406c80df01a6 0x258a0a1c6cf063a) (w 0x5a61ae81691bfe 0x37ec2b18cc51025 0x26e44d881691196 0xe940a185230a3e)) (q (w 0x2daa09bc329026e 0x6046354143874e 0x26d40a189b119a6 0x4de06f80d3026e) (w 0x1b2c1d483a716cd 0x158c27141438216 0x2da42dd801882d3 0x26e40b489b10646)))) (q (q (q (w 0x50c4da86cf151a 0x232c0a889630586 0x4dc4ca835706a6 0x3640a38329063a) (w 0x27140aa80d301be 0x5944e5814512fa 0x13cc22f84f4826f 0x4dc6ef89ce8287)) (q (w 0x51e3648cac828b 0x10620aac9c51c25 0x184c4e041698fd2 0x2fa46e988ca8303) (w 0x207c40b876f150a 0x26d44d8810b1ba2 0xea41d385230a52 0x4a603d812886d7))) (q (q (w 0x18b44e08947195a 0x18ac4d6836b182e 0x51436283a5074e 0x5944e58137139e) (w 0xdec53b413792fa 0x59653e8df0828b 0xdae287805b0a25 0x5408e84050a21)) (q (w 0x442c28583029e 0x149459789ac8907 0x32b442787eb1536 0x18b41d283a7128e) (w 0x138e4be86131382 0x1b3c266851f06d5 0x232e3bf87c28bf3 0x138a5b3c0590a29)))))) (q (q (q (q (q (w 0x1382271c97d0d8a 0xea40b24b69950a 0xea42704165874a 0x1ac46ee4be9874a) (w 0x32be4da89b102ca 0x32bc2948a371371 0x25f42718c17136a 0x21340a38dee946f)) (q (w 0x175a657cdf11036 0x11843844cc58b26 0x34d634883df19a7 0x374e327865307bd) (w 0x4ca6eeccaf1381 0x37744da4ddf80ee 0x138e4be84e3146e 0x32d24d9c4cd1365))) (q (q (w 0x54a51bc4cd0a3a 0x272a2a7c6eb0a9e 0x38426eec4e30e4a 0x6540a64de589c6) (w 0x26546f4c70d063a 0x37744dc857f1bca 0x379609b80110a9e 0x37944d886a702c9)) (q (w 0x5964be84e31396 0x594393819b1329 0x37744dc84e31396 0x152c2da814e82cb) (w 0x379618e870c8a97 0x5326f7c3550e19 0x153c6f44de59bca 0x1744241454f8022)))) (q (q (q (w 0x66c2a5854f0a8e 0x26d47078011138a 0x4dc27189cb02ca 0xdaa09bcddd1372) (w 0xbea0b2c6910d32 0x2a42241c17b1196 0xb0c17045478b6a 0x272c09b8df88a97)) (q (w 0x2fa44d8413789c6 0xea41d381670de6 0xb920b3c97d0d7e 0x273c4de896306a6) (w 0x1a8c35286a91c2a 0x59e393899502ce 0x37ca0aac01502a9 0x1fac2a7c9ad00f6))) (q (q (w 0x27044a38147109e 0x25f430586210c46 0x1afc69e8cac8de7 0x2a4631789469197) (w 0x1a9430a89c11196 0x232e4be86f3137a 0x12825f4c6bf0db5 0x10a43c287e100ee)) (q (w 0x712212c5c5084a 0x106412984250a9e 0x1fac2f685e91ade 0x2fa443888771462) (w 0x26f435288cb135a 0xe9400183a70de6 0xe16d897d0756 0x1ffa0e2c0151be9))))) (q (q (q (q (w 0x27140aa44258c9e 0x27140e24155894e 0x10a635386da838b 0x1bc22a7c5af15c1) (w 0x1aa435f83a50752 0x25f400189b112c6 0x1f866fb84e08de7 0xca46f38b6105c1)) (q (w 0x1ba42a7870d136a 0x4dc267871f139e 0x1aa44be82c30d7e 0x4de379800312c6) (w 0x26f41ef8c471521 0x1c24322864f08c2 0x1ffc6ec8dfc8fff 0xb0c35f8ddb09e2))) (q (q (w 0x7845cb47ff8d52 0x122c1cd88ed052e 0xaac33685d70b6e 0x194c6378155038a) (w 0x1334384870d136a 0x273c4ca87ff0d32 0x245c1d3871f0e4e 0x4dc16183a9138a)) (q (w 0x25f4001896302ce 0xe3798e1d0de6 0x1c2209bc36b075d 0x117427881558d32) (w 0x379c4da416788b2 0x51c427881d1772 0x2704364862d128e 0xc4e5897d182e)))) (q (q (q (w 0x26d46578180828f 0x272c0a3897d0a46 0xd7417240038006 0x272c0018e0a828f) (w 0x84c319400389c6 0x716204850e8303 0x144a1e7c3cf1b6d 0x15fc278448b89a6)) (q (w 0x1bce100830c89c7 0xbf23ffc1d11601 0x643fd48cb94a2 0x23b64f78015001e) (w 0x144428984071915 0xa9c15749638da6 0x25f636a8308855f 0x2a4601c84ef07c5))) (q (q (w 0x317c1f682170831 0x2a2e3698a8a95c3 0x7ca5b0c35d1191 0x9ee2ff860304f6) (w 0x2e5e33f867905f5 0x153e2bb84d30a9d 0x311e25184ab0029 0xbea645c6a90db5)) (q (w 0x42c3658cad94a2 0x8aa657ca3b147e 0x8aa014c0330052 0xb826b7c0370056) (w 0x15f4547486d90da 0x36de362890c951f 0x376609788df0db5 0x1246eecbb9124d)))))))) (q (q (q (q (q (q (q (w 0x1f2462281cf120a 0x2c0449181210232 0x12fc5ce4de785a2 0x2f3c48d891f173b) (w 0x140a6f4c1a50c56 0x37ce1f68c5f14fe 0x37cc6fac62b1235 0x69c6f489270b36)) (q (w 0x9946a382449bd3 0x1c3c5f982270dd6 0x341436e84eb0e1a 0x24cc0d187a906a6) (w 0x3443e44df78da2 0x2bec6fccb4705d6 0x31f45c7830903f2 0x1b4416889330346))) (q (q (w 0x246c6f9892e9bff 0x18c430d85ab1256 0x69c09089230c4e 0x312448d4e0981f2) (w 0x2ee4296891f1246 0x249a624c6dd0a52 0x24ac6248e0b8e52 0x244407c88e10c3e)) (q (w 0x1b441c18c4d0716 0xe3470489ba9893 0x1f2408d88e10722 0x2d1c16882eb01a2) (w 0x68c4998c4915f6 0x38240b68bf29c1b 0x38344888df701e6 0x3443e4811b11c2)))) (q (q (q (w 0x2bec5a382d105d6 0x38360d189331892 0x1f242f0832118d1 0x72c0ff8201048a) (w 0x1b4416889330346 0xc84309820e8643 0xba43688e0d061a 0x312457d82eb168e)) (q (w 0x31a616881a31266 0x68c6fb80cf189d 0xb441758b471266 0x1ca45e789269bef) (w 0xbac5a386d101e6 0x446fb891105a2 0x312457d8e0d18d2 0x313a707c1a31266))) (q (q (w 0x383c39489270b0a 0x31a40088df71222 0x24cc6248afb1c1a 0x382a624c61f0346) (w 0x313e36886dd0a5a 0x31a603d8ba119e1 0x246c6248dff120a 0x1ea4627c911189e)) (q (w 0x2d1c1a98c4e9bef 0x2e3c6fb80d10f92 0x24f2624cc4918fa 0x2382627cc490e46) (w 0x33fa6fbc11b1c12 0x2414495807b0776 0x180a67fc61b0c1a 0x24bc36383ed17e2))))) (q (q (q (q (w 0x246c35684bf19fe 0x2f3c2968923123e 0x6ac0d386dd1772 0x382c624893d0da2) (w 0x201c6784bf181f2 0x1aac6f44cf180f6 0x312449e86d11256 0x2cf4103892f01f2)) (q (w 0x246a67fc1a31266 0x28d2678c62519e2 0x33fa6f4c07b07da 0x244407c8de719e2) (w 0x1c844934cf197e2 0x12fc70b8bc299ff 0x1ab40d581a90d8e 0x33fc2918aa09bcf))) (q (q (w 0x3bc48f8de71246 0x24bc67880d10f92 0xd4459e88bf040e 0x312449e89330346) (w 0x37e402c8bf11222 0x2ea245fc2d100b2 0x34439089271b86 0xe0c59e8b4705d6)) (q (w 0x24cc0d188bf0612 0x312449e86d105a2 0x1f2245fcbf11222 0x2d1c17580d11bee) (w 0xe0c6b847c985a2 0x22fc48287c9167a 0x24cc0d18bf11222 0x24423e4c6d105a2)))) (q (q (q (w 0x31344998b3d189e 0x22fe0d186d10f92 0x246a190c1d10641 0xc84482862b18d2) (w 0x22fc5a382eb05d2 0x1f2463e8c4d061a 0x180a190c6d105a2 0x6ac0d386c707da)) (q (w 0x6940d38d028f93 0x24560778914917f 0x24e254fc121153d 0x2e225d4c3210e3e) (w 0xeec2f64b898a3a 0x31260d581a517e3 0x313e19087251271 0x34140e58227183d))) (q (q (w 0x24f449981a306a6 0x47c18641a39752 0x24ac2fa8dc4844f 0x24ce35386a5123e) (w 0x6940d38075043d 0x1b6a44cc19d1132 0x226460fc79310ea 0x1ae40d189051266)) (q (w 0xc8449c83531a0a 0x313c4938ba9127a 0x226639389388347 0x68e0d189110642) (w 0x249a190c6b90db5 0x1c7c49e49338e4a 0x237e46f81349753 0x1db4627c0750269)))))) (q (q (q (q (q (w 0x1f04426860098d3 0x33c63e48df498fb 0xbf267fc69f05d9 0x6a40d386db1baa) (w 0x379e0ca88e09a07 0x243435f8d030206 0x193c6e24d038346 0x1a9c352891f1256)) (q (w 0x1c9c48883531a06 0x340c31589389a07 0x37de08582fc9beb 0x28fc5dc89230d96) (w 0x246c03d821f0f1a 0x6940d481a71bea 0x340c49c81a3121a 0x247c1da8bb29beb))) (q (q (w 0x374433e84bf0bda 0x21244278a31103a 0x248c3648c5f07da 0x2ee448d892b125e) (w 0x241431886270c36 0x69c68189391bea 0x68c48681ab034a 0x2c7658e85049767)) (q (w 0x24ba681c10b0a05 0x1ec48d861919e2 0x1f043c9884d043e 0x6a40d3810b05fa) (w 0x1b2c3168905034a 0x122678c1a3121a 0x24145d989270c3e 0x24ca678ccf10c5a)))) (q (q (q (w 0x2ece67889391766 0x33c6266851d1c55 0x36da6fac67d0a09 0x1c8449e4db78346) (w 0x37da49ecddd1766 0x24340d481a71b6e 0x1f1449e89230346 0x184c49787c910a2)) (q (w 0x18ac48d893d1246 0x24e45d98ba88347 0x134463141a38346 0x2ea630f892a927b) (w 0x2ece0d481a71bed 0x24bc62f8adf1891 0x187c309891b1256 0x2dda56fc1a70c56))) (q (q (w 0x4146f34c638f62 0x1c443938a2d1222 0x219451d8725124e 0x1ad425f81ab0352) (w 0x2b620d5c1a31212 0x6ac49c47118652 0x6ae0d1890918c6 0x2b7a493c5850e19)) (q (w 0x6ac0d189090d6a 0x2b7e1f68b1e8357 0xb8a58fc69909ed 0x317c4288c638ea6) (w 0x246c495892f0d66 0x69c31886270c36 0x68c48481a50352 0x24ac35982e2834f))))) (q (q (q (q (w 0x2b743e4892f0c1a 0x22fc3c7878d157e 0x241436e852b1236 0x24240d281a9034e) (w 0x1b440d5891f0346 0x6ae55f82e2834f 0x6a43598bb30f7e 0x24340d18909034a)) (q (w 0x22640d3cba9034e 0x1f265bd812e8c63 0x6a40ca88e1020a 0x68c48486a9034a) (w 0x244449981a71272 0x69e0d389390c62 0x69a318cac709bd 0x2c3c48f41a78d86))) (q (q (w 0x68c5bb89089133 0x246c62488450ea6 0x1ad430f862b1256 0x248c44c81a31212) (w 0xe0c18341a7834e 0x22fe38a86009133 0x23860d386b91271 0x322a482c6550e1d)) (q (w 0x146c635490d8d72 0x6a41714911899a 0x69c49c86a9034a 0x38920d2c1a31212) (w 0x1aa447081a5157e 0x68c48481a71272 0x6961ab8ac28347 0x1eaa0d3c3ab0bb9)))) (q (q (q (w 0x117c54841a98756 0xc8e26683228757 0xf3a2a3c5210a8d 0x1b5460d43cf8a3a) (w 0x1eae35e84288bbb 0x59a470c6a517d1 0x1b3c546416788b6 0x246e36b8dca9213)) (q (w 0x217a48fc6d7153d 0x149c435485f8af2 0x21a6359886890d7 0x3742491c0171279) (w 0x14846e7492b8d96 0x24ce35a8ae4925f 0x2eb249cc6ad19e5 0x1acc433493d8d8e))) (q (q (w 0x232e36588ca90cf 0x3da546cb491b2d 0x170207ac0f50016 0x1d2207bc5bd0876) (w 0x1ac45ce45bd89a2 0x1d262b389388b83 0x33a49cc1cb1a09 0x10ba548c0090022)) (q (w 0x2c5a54fc5550abe 0x16140a34ae58bb6 0xd7460c8ab6828f 0x2b9258bc58901da) (w 0x21c25bbc6bb1c4e 0x322a5bdcc8b1266 0x318a440c6a91102 0x1cf410d4b9d8586))))))) (q (q (q (q (q (q (w 0x7ac3648cf704fe 0x6ac3c7473d9ab6 0x6ae0de82c30d66 0xf1437184c30f5d) (w 0x10442278ce10e82 0x17b42f5889b0042 0x86c0228b9d108a 0x1f6c42981ab043e)) (q (w 0xc359879f0e96 0x7ac301886105e6 0xb0c39e85db0d92 0x68c6ad8637037a) (w 0x1b9c26487ae8357 0xf144e187ae8993 0x1fcc66b87d50dca 0x26fa39ec1a3089e))) (q (q (w 0x13243d787350982 0x93c0d5873d0dce 0x17b42f58411089e 0xc3598b9d108a) (w 0x356c31b886105e6 0x180c10f80450436 0x68c2ed86c903d6 0x1b9e0d488648993)) (q (w 0x87a39ec1c305c5 0xf1a3d7c1ed00ca 0x2b1c16e43c78346 0x154c19484df0fab) (w 0x23223edc7090e16 0x15ec55b49bf8b0a 0x18b45f94ac78dd2 0x1225d4c35d05ca)))) (q (q (q (w 0x25144bd81eb18be 0x364426e4bad9342 0x21245d68b35036a 0x2c642ed86b11492) (w 0x18ac4d189a11332 0xd7431686130c3e 0x2ece2f086a0975b 0x16244cf8bad1335)) (q (w 0x2ea65d485530b0a 0x317a5d6c07b13a1 0x2eb44a2480d901a 0x18ac58c89990c5a) (w 0x2eb62a9861f1336 0x1fa44208ae10bd9 0x2c8c405880f15ba 0x2b8635885db097e))) (q (q (w 0x1b043a582cd0d1d 0x1b7c57d873504de 0x270c384870f10a6 0x6fc0dc86450c9a) (w 0x17a4225846d07e2 0x21046608b2f0bda 0x367440788110fd2 0x26544d289a71226)) (q (w 0x68c35885db0dde 0x1b0433185fe859b 0x17a40dc8cd707d2 0x2654420884d0bda) (w 0x220a591c5db0dde 0x2c8c4078bef097e 0x156c2b18569133e 0x2c643588bad059a))))) (q (q (q (q (w 0x25145d488c91336 0x268430989a30c5a 0xb3631589990c3e 0x2672441c4610e1d) (w 0x123c20d4b23961e 0x213c2c987eb0bae 0x7ac0858c5f0e9a 0x25ea5d4c07b07da)) (q (w 0x14a42bf8ba91542 0x2bec2758bf29753 0x1b443ab8c4d0dba 0x23ac07c810b12f6) (w 0x267c2cd8a351466 0x26844d389131752 0x187c1668b2307da 0x266403d86131346))) (q (q (w 0xb3631689450c56 0x232e51f8a3b1195 0xfb40988a4b1255 0x141a591c10b00f6) (w 0xfb45d4c4c701fe 0xa646cd4bad8d8e 0xb8c45285ec9837 0x292c5164c498d66)) (q (w 0xc5417c4a4b825e 0x2cec30043138626 0x2872139c27504e6 0x17fa13ac6bd0d8e) (w 0x356c4a84b3b87da 0x2cea631c987140a 0x42c0984cf38bb6 0x365e3928a029b23)))) (q (q (q (w 0x14126cdc5ab11f1 0x284c6934db78b36 0x19541ad870e9a4f 0x12d429385d69b97) (w 0x377607f85049ba3 0x140407f83f314f5 0x141a53dc1a31b2a 0x29a26cac6c707da)) (q (w 0xb2c17e4a6981de 0x232c4374de7821e 0x1eaa6fbc10b11c2 0x280249bc937183a) (w 0x1c844f14c1d8e42 0x37fe3908a1e9bf3 0x2612704c3df09ed 0x2832705c6bd0d7e))) (q (q (w 0x94c3264e0d8e3e 0x1a2433e85ed0bd2 0x3c00c88369c1f 0x138a708c8b7002a) (w 0x28c44334e138a36 0x21e443887531c2b 0x1742884e179916 0x1542884e1980b2)) (q (w 0x44c17b4e1d80a2 0x16942824e1f86f6 0x1f8c1fc4e25820a 0x1a7634e84f69c4f) (w 0x282714c1050265 0x68c5e240a18346 0x1dd60d18774978b 0x2ff261bc1a3186d)))))) (q (q (q (q (q (w 0x68c43d4bfd8346 0x2e7e0d18b9e90f7 0x1cd244dc1a31135 0x68c00347358346) (w 0x1ce60d18738800f 0xd7a4e1c1a31385 0x68c39d435f8346 0x1d060d187408e77)) (q (w 0x265a3cfc1a30f3d 0x68c3d049978346 0x1e760d1879c8f43 0x8ca3a5c1a30e95) (w 0x68c46642338346 0x4fe0d1813e919b 0x350a3bbc1a30eed 0x68c3d34d438346))) (q (q (w 0x328e0d18ca28f4f 0x3042689c1a31a25 0x68c6b14c118346 0x36a60d18da89ac7) (w 0x7d20d1c1a310d9 0x1e7a436c7410f16 0x6f44a74e2b8e82 0x103c3014e2d93ee)) (q (w 0x17ac227864c9c5f 0x6f435985db15ca 0xc340fc82449c63 0x38ce348869b0dd6) (w 0x7ce3ce878903e5 0x1b2c71ac10b1495 0x3c00a88289c6f 0x10ba71cca090032)))) (q (q (q (w 0x1a2c3004e3b86be 0x1f1471ecadd05fa 0x144a71fc87910de 0x390626a86d70232) (w 0x1632441c45f1105 0x390e385870f0dd2 0x23c2722c1bd05c5 0x391e4c08967169a)) (q (w 0x17a2724c6b91101 0x15340a94bfb97f6 0x102428840df81be 0xf9c280415392c6) (w 0x292a2a6c6b90b52 0x8fc1b04963820a 0x16543f94e4b846a 0x1ad452f45958b32))) (q (q (w 0x39361db8e3a94bf 0x13da379c6d50de5 0x42c17d4e4f81de 0x1412728c2c30d96) (w 0x394e36185ab020a 0x21c43a98a851651 0x190c3854e5590f2 0x6f41114e578c7a)) (q (w 0x82e112820a9cb3 0x1f663f987d907f1 0x396e4f785c113bd 0x2c1a72ec695136d) (w 0x1c9471c4e5f83d6 0x2d660f58b589cc3 0x3432731c07506ed 0x2ee45044e6583d6))))) (q (q (q (q (w 0x289c53389749ccf 0x18f432186a30d52 0xc1c07c813294cf 0x8840f081eb131e) (w 0x1b6c43c876f0f2e 0x30f2734c0790d76 0x299c7344c3d8afe 0xe7414c862113be)) (q (w 0x10f415e8e1112b2 0x187c51184370882 0x7ac184898e9cd3 0x13340e24e6b83c2) (w 0x284a0e2c6cf0bf2 0x7ac6fb4e699cd2 0x39b610783089bef 0x39aa737c1eb0441))) (q (q (w 0x263a735c6d705a2 0x6f44ba8e6b1cde 0x2562735c2230442 0x307c7354e639cc6) (w 0x25641ce82991cc6 0x10f42208d450d82 0x307e73486a5086e 0xb7c1b982550355)) (q (w 0x2afc36082c31cbe 0x17ac3c68add147e 0x176c0de878f1462 0xaf46278e108357) (w 0x39ae220843d086e 0x39c61848d9f0615 0x25643ca876d1cd5 0x1ec66189de8f2b)))) (q (q (q (w 0xa640de87950446 0x11046a289591cd2 0x307c5118437087a 0x2e665cc85ea8f2b) (w 0x178c5dc80491c71 0x10dc21e84411a8a 0x39ac3ca89749cd7 0x307c5118e6912b2)) (q (w 0x2e3c1688e6c8f2b 0x1c845134c1f8da2 0x289c5f58e569cd7 0x1ec24f4e6d8482) (w 0x1e5460383ed1ce7 0xe742fe8c1f131e 0x39a414c89590482 0xbdc38d8c54983f))) (q (q (w 0x1e3451f8add1196 0x1b0408580750442 0x1c7c5f54e7583d6 0x367c1844e5d9cba) (w 0x289a6cfc2d1061e 0xbda73bc71f1a0a 0x39d47084e798e36 0x10f421b8299057a)) (q (w 0x263c3ca8e690882 0x90472e4e7592b2 0x39740ed8e769cbb 0x307c5118e751b3e) (w 0x17f41ce82410476 0x88a60fce690bc6 0x1b6c43c87971cc6 0x6f435986c10532)))))))))) (q (q (w 0x307c4ba89591cd2 0x2f3c2968e5a9b3f 0x396e0de87211412 0x1ee472ec76d025d) (w 0x289c72b832905be 0x1b440de86b31cb6 0x1e410e4a2781f2 0xaf462f8e1110a2)) (q (w 0x10f421b8299180e 0x1e544ac8e690882 0x1b74513830703c2 0x288c3688e710582) (w 0x17f41ce82411b3e 0x307c4ba81bd0f2a 0x10ece6912b2 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1491011),(3,1805979735667294212),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(19,15975186632399147565061),(20,792726454290980997),(36,1026920227353051177),(37,13208400238163494363143),(80,389300641935207681905832873525591345864708),(87,71937838568131166416920721),(91,1477234008990973969),(101,12544308438262509395987),(103,995412075881840772),(109,9076856547839504171159),(111,116010960257179),(122,116560313417877),(123,123160269340830),(147,117659959279767),(148,1616832403098599465),(155,4990022473165680938140083596443780),(159,6896306499370943028834304690012164),(161,972894631594926228),(162,1396180759362314271),(163,1139536614907093149),(169,4503229787095005882048728666259588),(170,139104060408019),(178,1130525566757953671),(179,1139529467276435661),(180,1914069978505052168),(192,1117019166727536681),(209,51177630859696522518938014279056539652),(210,139101979811997),(211,222108194734179),(212,224307217989731),(213,89767022214937607485693993),(226,616563660990074482535658275016),(227,10773348923201055662084),(228,10773348927599370608644),(236,810742502202318980),(237,1026915284316102788),(238,1026919682362613892),(239,1026919682631049348),(242,10920688690259443122183),(249,262460819745340580137078677510),(250,10847144907794660253702),(251,10847144912193109417990),(261,819752450638798982),(262,1035927981531660455),(263,1035923583082487942),(264,1035927981531652230),(270,8670839009988765352039),(275,9076766458802244731039),(281,1769972931565568044),(300,126034501461787381667758092),(301,12617949347),(303,76473192157747075364536482),(313,886458764233247912985744498726),(314,136354877857879),(316,11437512780695877312527),(317,7261830582517509964676751480389638),(321,128452426897000134244352014),(338,108203214751035350655295558),(343,8633945523490613698722),(358,1139547607808778304),(359,14905230450026009223186),(366,169328817643556),(370,139103590645948),(378,13134644785966536564809),(379,1396149973036613654),(383,819741999438938135),(384,108505151017481638055821334),(387,104465886920854),(391,1107989974220185750),(393,11437512783995016241190),(399,9076770979996205965462),(400,25233924212),(401,1121518367436087446),(402,302093037177397441584142131250),(420,900826033178263568),(422,9335106447525364908189),(428,1031424932129906845),(431,1842008532686258180),(437,9076798002144061571207),(443,129205569724432),(448,8633945526239057166495),(457,10367362938037915140104),(465,80273342496835),(469,125359158239381),(470,887298196832829572),(471,896305396087570564),(472,950348591616016516),(473,124804368744580),(482,11953868503918762827780),(483,247610980104290664207699984388),(487,1031445275377049801),(493,1026937276964864197),(494,954875284611965060),(495,1026932878649892996),(496,1026937276696404100),(497,1026937276964839556),(507,12027664488512367419398),(508,12027736546106405347334),(509,12027736550504854511622),(516,1035941177416278150),(517,1035945575462789254),(530,139103590383803),(532,206716307161173),(535,15053020595190753755202),(537,923326993851793540),(540,932334193106534532),(543,986377388634980484),(545,119860593524899),(555,126035128835749417312296977),(563,1067447680156934276),(572,869298644079050780),(573,130568047225458517709733902),(577,292182261315754679271159971862),(581,9076798003793396162710),(591,31133566412661804285370376),(599,7969916788280344584325),(612,59488956659663841706005026728650768388),(613,14757800630218742456338),(619,1008885487810977801),(622,186923151433796),(625,9335065929974743187652),(626,130875555151805764021444661),(641,1540282755446259734),(644,1265563178176659478),(648,999917878962077846),(651,1013428127551529110),(670,1531287651356467285),(671,126035018123768025208995866),(674,138555311235258),(675,1013428127148531847),(677,1387172460931506229),(678,12618117929806504517705),(679,1139534415481462938),(714,119687567288493311217205314),(715,14610298741271156064322),(719,138553766740065),(734,8412688192242479177875),(735,68916741670855888258367620),(736,31133566489239492302766102),(739,14094388899703167893566),(740,10920936392636995239944),(746,1071986468787527856),(750,1040432131183337631),(751,9224480049372071608498),(752,15436906723),(764,1121518367436087431),(792,1391676062706606162),(805,1639370194458083372),(806,1639378441399271468),(815,1135037413527748780),(819,1648378493358686254),(823,131407076245678),(839,129359564235807841105625138),(846,1022438075987951764),(883,8377645362256788207715756328763442),(886,138555311210682),(888,4464643554371120545860),(889,1040432131183288470),(904,139102985756733),(922,1751936540138848260),(923,170427993604127),(924,1769950938648330244),(925,1787965337157812228),(926,11363716822490753155077),(927,15384890822040441913349),(928,1823994134176776196),(929,2150158270771006118234128973406212),(930,13134604257418382303300),(931,15680038727219794739205),(932,1878069770868924493),(933,1751958533056086060),(934,31133308234815862091358230),(935,3514653),(936,14646976032994075500562),(937,3547445),(938,15237542059880044871702),(939,609137228241178122638452768916),(941,3350797),(942,14462598659849064669190),(943,3318031),(944,3481873),(945,14757656497436332810258),(948,3449113),(950,3514649),(951,3547417),(953,3416349),(954,4683326650489069047411050351887272877389692945),(955,262470492037476332793191841836),(956,3547421),(957,3383583),(958,12101424440460393652241),(959,3514655),(960,3547423),(961,10810269458237556883522),(964,3252519),(968,1337604827618181168),(969,3481897),(971,3547433),(972,12433582936723997425730),(973,14499618272979467206722),(974,1783483730447679532),(975,1819512527466643500),(976,1842030525603495980),(977,14794766178158820032578),(978,14942340130748496445506),(979,32038895664264827462058000),(980,1139516820879220884),(981,206716306907221),(982,126035018231867610875183154),(983,1333122117302255623),(985,2531609),(986,2398355985748044677156),(989,1026930671908069381),(990,11437512786193771020319),(994,3547447),(996,522446697188851734),(999,3579060210201176481821),(1001,3547457),(1002,187470759501860),(1003,8412530547011919970436),(1004,2150187984958800258232302042628102),(1005,626473226449514000504806875172),(1008,35061985084649333556944946),(1012,3481929),(1013,3514697),(1015,3318109),(1016,80273342496875),(1017,14610298737421724516418),(1018,756685010740740136),(1019,1026900988382969956),(1020,900800198816596040),(1021,954843394345042004),(1022,864771401797632064),(1023,1031424932129874068),(1026,1134987379439861884),(1027,19931512840),(1028,963850593599782998),(1030,12581143384562709635110),(1032,3514709),(1034,2924887),(1036,302093036956018501051574894614),(1038,3514711),(1040,819735405523927094),(1042,1035908187637710950),(1044,1008886589873487968),(1047,579421832775745762476176982148),(1049,810728206269186100),(1051,657604719426961424),(1052,8634116662475879710870),(1054,2810167),(1055,309521885785527021147976441885),(1056,3481957),(1059,116558702747783),(1061,3449191),(1062,3481959),(1067,269902968788186869195566759980),(1069,274854729019115366590001463342),(1071,1139531116745236680),(1072,13208332683068297371689),(1073,38884340957047103400135936313234882695),(1074,124826092412252981700476978),(1075,13135468948546837192745),(1076,13134568224770857803817),(1077,76472860084835697019748486),(1078,252559716987521837668862312452),(1081,12544348986602209058845),(1085,51177630859696522518938014279056826374),(1086,1117012568181407864),(1087,3416445),(1088,545000430124834866),(1089,139101979844796),(1091,15237560108917197619262),(1092,125358553636981),(1098,13208332681418425950249),(1100,869295345141858454),(1101,484581366350121286672230124211884259655716),(1106,2924853),(1107,8486403092793753395252),(1119,13208400238163494690854),(1125,15237433991081509568534),(1126,8052963399303364416785811996065796),(1135,3088392),(1136,206716307021879),(1142,981901280825409620),(1143,711649014467035166),(1154,139102986404013),(1156,9187491976835109216406),(1158,25233924149),(1160,1139534415213011092),(1162,959366238378991749),(1164,824258248953725061),(1165,7969961830873688367239),(1167,968374537145360519),(1169,7969952817076222886035),(1171,1139548159779242141),(1173,1540278906820018231),(1175,1013430876867518665),(1177,1878047778421571637),(1179,544987237797502998),(1180,9334921796642577686697),(1182,15237506057473788264470),(1188,138553766912117),(1201,531476438915391519),(1202,1013431976714764495),(1214,1040435979809603750),(1215,125356406153333),(1227,389300641935232441916208542080267184160785),(1239,11400610314489684574244),(1241,968391031363502228),(1243,103366241173637),(1245,1026924081684324520),(1247,9335065932722111774748),(1249,262468981064678267941168398340),(1251,154487558414404),(1252,117658684211351),(1254,1116972980930379896),(1256,50583239688200),(1301,12618036868861838114889),(1302,12618104422856248696854),(1303,9150431835156351197269),(1304,3416421),(1305,423386198426435592),(1306,436896997308620808),(1307,1139528917520589001),(1308,1387155418501275701),(1309,3383639),(1310,886458764233247921232484286486),(1311,3383607),(1312,2547993),(1313,531458844581601302),(1314,18791194679),(1315,436895897662758920),(1316,229254349103172),(1317,531476438915391510),(1318,10367601645863683375126),(1319,35666780058375670506635281),(1320,1540282755446104086),(1321,9335115471769868869780),(1322,11437373172956055117855),(1323,1531287651155107925),(1324,3383679),(1325,7969952822025367224453),(1326,7969952822025367494789),(1327,11363577191111095369757),(1328,1387154319325175837),(1329,14093843957549575594046),(1330,1067452076055625780),(1331,129205569265781),(1332,7859209291242790887558),(1333,139104798736604),(1334,1135030814108516382),(1335,1134975282261262366),(1336,13208400242012121243718),(1337,35667591746645609616678934),(1338,1116958684728524830),(1339,11437512784544503603231),(1340,135802303979668),(1341,31240913386211602475062111454624386613639194394628),(1342,1544798449567416388),(1343,2941271),(1344,2548021),(1345,1053948428160475298),(1346,3416405),(1347,864746108868886568),(1348,968378385771675798),(1349,1040449725718405270),(1350,557139516457718226752334266516),(1351,8302007727800893153481),(1352,121510263169159),(1353,2629943),(1354,3407880),(1355,1387155418165714980),(1356,139104060145843),(1357,16711876823),(1358,972887478728573000),(1359,123314344747336099095494722),(1360,16711876791),(1361,138555109081185),(1362,103366241001619),(1363,117110606307475),(1364,106115624304809),(1365,1139548159443738805),(1366,139104998891581),(1367,3088693),(1368,1013430876867567764),(1369,869295344739147911),(1370,13134604253567876751396),(1371,1139548159443640477),(1372,136905708200149),(1373,9335025395928627650708),(1374,70729281750959153810415793),(1375,3416373),(1376,139102986543292),(1377,139101979771037),(1378,1265575270992486450),(1379,139102919237789),(1380,1535791248164929572),(1381,35061985084649333087158308),(1382,2924885),(1383,35062575452526633625878564),(1384,1139511323186667653),(1385,855784546259771542),(1386,3136315825087020679204),(1387,9076770979995400429718),(1388,139102986403949),(1389,1697920837367799890),(1390,3383655),(1391,31133308234815862091456550),(1392,255046176864326375480163336233),(1393,9335065933273479381197),(1394,13134545706772720951337),(1395,123158188204128),(1396,1139548159779184797),(1397,131407076188334),(1398,968374537145335958),(1399,118208439959606),(1400,1396151622304153638),(1401,2531625),(1402,1387172462475051061),(1403,229259247845429),(1404,2924552),(1405,9335106447525834768546),(1406,11363716799950899028004),(1407,2150183033198643116711202311913476),(1408,100617461989524),(1409,1540284404713799750),(1410,1535771458297954312),(1411,11437512784544503603238),(1412,1396151622304178214),(1413,1139511323186667667),(1414,10920927384338698674214),(1415,16711868629),(1416,1531287651624853572),(1417,9335160511064878760114),(1418,12544222866021097578525),(1419,139102516584605),(1420,8412616123095850721344),(1421,1400671166997774358),(1422,292182262238213482896630792214),(1423,1130524467044843668),(1424,3547144),(1425,3800421137436625002537),(1426,106115489980583),(1427,1531287651155091507),(1428,102770058384061024948363300),(1429,153934379532305),(1430,117658348167263),(1431,1477220814650114089),(1432,8412616116498780954676),(1433,8412616117598292582454),(1434,103366375415972),(1435,129204898652212),(1436,1031427681043259565),(1437,108203214782563297027350601),(1438,8633945525140149616802),(1439,2531336),(1440,2924873),(1441,105565330874422),(1442,2924841),(1443,103366375415941),(1444,99517749108884),(1445,1387155418031472676),(1446,3691421727),(1447,105565196656692),(1448,2695449),(1449,2695176),(1450,1481748054784229444),(1451,92368641007625),(1452,11437445230550092947487),(1453,105564391350312),(1454,2793753),(1455,1265575272670445636),(1456,9334917296341484306460),(1457,436889300592893960),(1458,10367601642015057035286),(1459,74356907868128918665224327),(1460,1878064821992833092),(1461,47834460635191),(1462,26297162157928486757777430),(1463,138551351017569),(1464,1950105371452784676),(1465,522468140014780438),(1466,4280059003001081348104),(1467,36574286151893924671037481),(1468,153935319212039),(1469,4464643537327549284405),(1470,116561118240852),(1471,138552692973652),(1472,10920927384338228887560),(1473,1265576920259928114),(1474,360328107061854216),(1475,8449599696438547349637),(1476,968391031363379333),(1477,10920927395334150496294),(1478,963862685744357416),(1479,1121500773102297223),(1480,2941225),(1481,9076811516241478590614),(1482,7084252354570109820981),(1483,1396180210076278806),(1484,287234733838021500808156463140),(1485,972895731307806868),(1486,1950122414017257508),(1487,2150190453584585897409895756611588),(1488,2433032),(1489,1333105625097642022),(1490,136905708282057),(1491,136904298799287),(1492,1540295949585793043),(1493,1540287703248609311),(1494,1540287703248609299),(1495,1013416031244697630),(1496,16912769145),(1497,9224480048822248685746),(1498,9335174023512826806453),(1499,954848893044170884),(1500,16711950551),(1501,139100369068205),(1502,23018520584),(1503,3800421132486003834888),(1504,76473745600622027215438005),(1505,1531292598487629853),(1506,2150128559605231334346751075393563),(1507,8302003217603390636168),(1508,4280027476153482788872),(1509,3137895),(1510,1117016415599001628),(1511,136905708282069),(1512,105565935476894),(1513,117658348609669),(1514,74357239914028594649227462),(1515,1013428127954141332),(1516,9076811514592278274246),(1517,972895730301067411),(1518,13135613059885548773412),(1519,9150553435095270719608),(1520,9076811512392852226198),(1521,9150125545298156249152),(1522,12618104419007823339542),(1523,109960826789897),(1524,206716307144759),(1525,869298644079460476),(1526,29058318344),(1527,102767107283366575700852800),(1528,107598678045244541303857188),(1529,9335079442970970595496),(1530,136903425425480),(1531,1107994922022486151),(1532,74960337616136971368841336),(1533,287234733838021514553998213128),(1534,33551491928950896100589612),(1535,74961702720203633743077461),(1536,7261949424761281343178090410983462),(1537,9187514500331274297478),(1538,13208620922792378687586),(1539,16712032328),(1540,3726625146243467362312),(1541,35062833720461611468734532),(1542,10478165015064549253149),(1543,139104999022653),(1544,1787965339640979460),(1545,1135024764445753439),(1546,1107986125592780823),(1547,16711999704),(1548,138001327235220),(1549,130849199235121),(1550,138552827191382),(1551,8670839008889253724263),(1552,74357239941053491283902614),(1553,13134969053386245947428),(1554,103366240837765),(1555,138552693170293),(1556,139105000005820),(1557,138552827387990),(1558,138551887863880),(1559,138553766912100),(1560,138553901129830),(1561,138550679904310),(1562,1139540460714762404),(1563,386578382959305069783817540949021254983697),(1564,8302021240249378193558),(1565,1040432131183132807),(1566,1058469622322995321),(1567,954849988797194324),(1568,609137228573228533610041229460),(1569,136352327770232),(1570,1031423832416747653),(1571,8634089656273023344775),(1572,3726683693039764258852),(1573,1108016912255041711),(1574,1107986125795221654),(1575,18790817809),(1576,626473528607483721824894992534),(1577,138551350992960),(1578,13208400242012121243686),(1579,1040435979809603759),(1580,1139536614974324900),(1581,35061985084652083007225864),(1582,13208413748962578186278),(1583,13208332683068834390054),(1584,626466576767557143488575742120),(1585,886434589627921210525738639456),(1586,8412562074958963245224),(1587,30239120154632),(1588,28790038545),(1589,9335065929974743187604),(1590,138550545686580),(1591,9335106449725394895010),(1592,1135011022027219100),(1593,869295344537821334),(1594,1130533264211607716),(1595,9335115476717939490980),(1596,9298185943824139460677),(1597,125355601207437),(1598,11474406299083423367206),(1599,1387175209375014948),(1600,138551350796352),(1601,9261373529272213880982),(1602,1396198901773951014),(1603,22542538801160),(1604,8191327264457543311495),(1605,206716307161141),(1606,18790932499),(1607,1121517267924459668),(1608,2941209),(1609,9076667379610442522774),(1610,11437512784544503349267),(1611,1396180759832092691),(1612,968380035039142047),(1613,74961333785352945877303326),(1614,3088681),(1615,139102516781244),(1616,139100838273117),(1617,1788082988123496479),(1618,4280059002999739441183),(1619,11437512796089845473302),(1620,139102986404027),(1621,887303695062114436),(1622,846844682976075229385384714262),(1623,1860038328989499447),(1624,139104999669933),(1625,9335025395928627847325),(1626,9335025395928628043977),(1627,8117540287063797440645),(1628,9150589481488032718968),(1629,76473782516606729610182818),(1630,981897982156210240),(1631,609133602681357536392912289938),(1632,12101519022650443767849),(1633,16711868617),(1634,1013430876934635615),(1635,153933708328967),(1636,9076798002144061571143),(1637,153936527171606),(1638,11437512784544503578655),(1639,990910129817329812),(1640,9150553421901131186296),(1641,1139548159443837125),(1642,981902380201853007),(1643,37480722203628425615786028),(1644,37480722203630075017445425),(1645,66801010733996155004666020),(1646,2941239),(1647,963857187447693335),(1648,1639378441399271473),(1649,103366375415956),(1650,9076798001594171465878),(1651,1603345246199783460),(1652,1139542110049312935),(1653,13208400238161615544358),(1654,9298127387684947132540),(1655,1116998821131255824),(1656,1031442526463664276),(1657,108203214782563297228677193),(1658,25300221960),(1659,13208400238163695902767),(1660,18790817797),(1661,544994935452770340),(1662,545000433882677256),(1663,116010624778388),(1664,13134604257418516668484),(1665,1540282755446259767),(1666,1139516820879220900),(1667,1513259508011958288),(1668,37480722217145821701881900),(1669,13134604253569554685988),(1670,279253416017051656),(1671,139102986404019),(1672,9335043399330074755220),(1673,37480722140567033904218156),(1674,107598678045244541840760900),(1675,13208413748962577801223),(1676,990910129817288852),(1677,1477224663142154281),(1678,108312969494662),(1679,18791079977),(1680,1067478469435760772),(1681,74357461157846294518423702),(1682,9335165015761937146024),(1683,1026940575633997924),(1684,1333121018260430853),(1685,13208413752811003355174),(1686,968378385771700374),(1687,76170185763930494244798588),(1688,1265537886321950728),(1689,26391030824968),(1690,76473671809139382561579140),(1691,74356870862035935812698271),(1692,1603345246199783492),(1693,1121519467081941204),(1694,197370458325108),(1695,12027664488512367419431),(1696,12064648055249806393410),(1697,14905446628855839596585),(1698,981902380337037398),(1699,869298094457880751),(1700,869298094457880735),(1701,614085362838499057492575682680),(1702,7969961829224622252167),(1703,108203214751035348977262599),(1704,12544308438262912557124),(1705,139101979713693),(1706,9335169515514481582200),(1707,614083549412826601206813065336),(1708,16644571233),(1709,13208364209366676987945),(1710,93696104915636158038458375),(1711,74357719596934553157623974),(1712,12101519016052702380037),(1713,421967749342159459622661963987299036446724),(1714,287233222680611878381157646344),(1715,959372835784401053),(1716,1261144248528338985),(1717,13208400238163494838351),(1718,74960521975457778678505545),(1719,792726454291046533),(1720,9076653868811560542377),(1721,1531279404817883141),(1722,7859218307238809895077),(1723,9335178537006515265704),(1724,104465885880343),(1725,138549740380200),(1726,136350716665896),(1727,1139548159779528892),(1728,139105000005852),(1729,138549739921448),(1730,1121520013548372008),(1731,12101519022649973981192),(1732,13135149197371340767300),(1733,123156577591336),(1734,4990042280206309504225034221305990),(1735,108313439436965),(1736,153937466810376),(1737,9076770979996407218326),(1738,12618036865013211799574),(1739,125359358943332),(1740,130857722839121),(1741,1026907583170732119),(1742,1531279404817883209),(1744,104465886789671),(1745,609123930057148854216512536616),(1746,130305081458876),(1747,37480722203628425615786021),(1748,465525886210949823445525536671426889138180),(1749,292187098531859830809033228310),(1750,139104060407987),(1751,12654997915952208199718),(1752,129754184147025),(1753,2542568099300901199494519804879232591740412044),(1754,1121514515990216744),(1755,12618104424505516113942),(1756,4280068014048962846742),(1757,180875837481028),(1758,35062649253013727346237476),(1759,3800484189481279758372),(1760,8449622216635707965641),(1761,136904298897591),(1762,1139540463198052540),(1763,136905708282071),(1764,1031423832416821381),(1765,139102986346669),(1766,107606942254149056225517636),(1767,8302025743849005637833),(1768,1013431976714739913),(1769,1139541011276013700),(1770,3088695),(1771,11437512786193771020310),(1772,66528373276694),(1773,990910679573217413),(1774,12618104422856248672275),(1775,153936527015953),(1776,50583239688214),(1777,436895897662758934),(1778,76473782453540939986329746),(1779,11437512798288398827539),(1780,3800466176181677662239),(1781,9187586557375355191496),(1782,887312492832915590),(1783,1139548159443738797),(1784,188022327369783),(1785,31133566520765789206003734),(1786,12618104435501102194710),(1787,36573806527536961952342057),(1788,138551887667272),(1789,1531277205324726301),(1790,226507516461172),(1791,138553900974177),(1792,8117540287063193264261),(1793,1013431976714756297),(1794,1387212596864000050),(1795,93096623288848604392235058),(1796,564567156693471053444235296900),(1797,117659958976631),(1798,138553498476640),(1799,110025384225213620800815172),(1800,981897982155816976),(1801,9335065929424987373764),(1802,15385971725539402489897),(1803,4464643549974147538985),(1804,999917878961823879),(1805,8523368657784919343254),(1806,999917878961578119),(1807,1396163716931960863),(1808,1139540462862344349),(1809,1139548159443738781),(1810,12618104421206981230623),(1811,15053002574194771812358),(1812,153937466613768),(1813,262463237744553761983627837444),(1814,8412679160296561352741),(1815,886400735240481584871197155366),(1816,901327947572958998693593579561),(1817,626473528607483716876891340950),(1818,531476438915391543),(1819,51682885673015),(1820,1008926177124515936),(1821,262470492037476332790507159556),(1822,1022632168554671294810721402902),(1823,113945612425732782721122326),(1824,999917878961954963),(1825,76473265962750964663812252),(1826,11363716822490753155113),(1827,900819993113116744),(1828,66524480446514),(1829,864795044384989340),(1830,17614096571487847391846150224063021060),(1831,8117526774614708363397),(1832,1396163717401862197),(1833,188022327492639),(1834,13909367499717016461348),(1835,16980467900),(1836,10920927384338698674184),(1838,3514390),(1839,93696104915640006664953897),(1840,1008926177124515961),(1842,3800308532600386011144),(1843,136904970002528),(1844,8670839006689625956452),(1845,16913358945),(1846,129205569757308),(1847,10920936392637465042952),(1848,74357424264358147099312296),(1849,31133566426180849974509609),(1852,11437481277489053745174)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2676430,get4 s2676430 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2676430 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7ac3cac1ab0435 0x1acc0de821d131e 0x39a414c8c1f12ea 0x14ac2c6421d92b2) (w 0x289e22084370a5a 0x25f210ec2b90439 0x88c0f081bd166e 0x184c50d4b378442)) (q (w 0x65447f4c1f843a 0x396e08588ca9b3f 0x256403b82b7116d 0x377a15bcd1b0836) (w 0x149c4ef88790ede 0x28ec0858a2d13de 0x288c35c86db10de 0x288c5338377183e))) (q (q (w 0x16ac6cf4e63983e 0x25626cfc98f1cc6 0x277c0f082251746 0x351436985210c12) (w 0x1e5c32082991b3e 0x1ae453386db10f2 0x288c31f821d1436 0x10dc21e8441183e)) (q (w 0x389e1af8e269b3f 0x307c5118d9f1cc1 0x367e21b843d0882 0xdde4ef849b06ed) (w 0x27bc28d8d9113f9 0x349c03b8b2f0776 0xae43058e1112b2 0x110421e8437057a)))) (q (q (q (w 0xddc504821d1436 0xf9420f89df056e 0x1fac43c876f1b3e 0x299c4c786db10ee) (w 0xdde60f8a230d72 0x13342c9850113f9 0x30f427885d7097a 0x2cbc1da83bb13de)) (q (w 0xae430589591a4e 0x28ec4ef82b7091e 0x1b6c43b87eb10de 0x87450d86b914ce) (w 0x10f42208c1f1446 0xf9430a8377086e 0x1cda15bc21d1436 0x16d430488ff03c2))) (q (q (w 0x107e320863f0da6 0x30f610e86151435 0x67409980771c21 0x42c220843d086e) (w 0x299c36d88790ede 0x277c60f8a230d72 0x82a61ec98f187a 0x1b4c20f86091c32)) (q (w 0x90415b8c3d1a8a 0x1b6c43c87c50c82 0x286c35c8a67131e 0x307c511863f043a) (w 0xddc21b843d0882 0x110460f8a231cc2 0x288a105c437087a 0x2f9c59b42b78e4a))))) (q (q (q (q (w 0xaf430586151a4e 0x286c1ce829912b2 0x10dc21e8441043a 0x1b6c64e82b90416) (w 0x307c5118a670d72 0x87601c83dc8417 0xdde17e868d1255 0x107e1058727134d)) (q (w 0x10f601c80d3075d 0x184c533c7271445 0x269a59bc20b134e 0x30f61058c1f8e52) (w 0x329c4954c9d9412 0x28ec43c87c50216 0x13347094ca790de 0x15fc2668dda9b3f))) (q (q (w 0x386607c8dd89c27 0x17aa611cc2309ed 0xc32730c25104aa 0x36e36882d101b6) (w 0x7ac0de86b30f29 0xb141638b9e8f2b 0x165e39d85969cc7 0x1f8e1fb835f0fc5)) (q (w 0x3002734c3bb15c9 0x20547344c0187da 0x36c25f89750a02 0xfb43638bcf13de) (w 0x4145194e7593fa 0x16ac0c988fe9cef 0x23fe27d86d11cea 0xa6447f8e73131d)))) (q (q (q (w 0x187c50982bf12b2 0x82c11d8c0707da 0x327459b8a1b0482 0x30f46e38a088477) (w 0x18b411d89fd0d9e 0xafe34a82e88477 0x299a47fc07b0445 0x82e10589a70476)) (q (w 0x83c106805d1235 0x8ee02e8b66841b 0x2d9e51d8add1801 0x82a600c05d0811) (w 0x2d145864225844a 0x187c6038a131cd2 0x78459b8a1b0532 0x256420f8a230416))) (q (q (w 0x147c1064b45844a 0x25d40248e66841b 0x27f410689ef168a 0x2e8c3c68add18be) (w 0xa6430f8c071426 0x107c51181e11436 0x89459b820b12b2 0x28ec6ca420b8482)) (q (w 0x9ec3a0878a841b 0x1ee43b68d1e844b 0x277c0de824185ba 0x183430c89591426) (w 0x42c112441f8c36 0x4bc033807100f6 0x2b743b68bad026a 0xb843d887b91476)))))) (q (q (q (q (q (w 0x1a8436383ed0582 0x163458784e713fa 0x110421b86430b8a 0x289c4ef89c50c82) (w 0x286c2ed86b30dba 0x17445044225883e 0x25d419482250c37 0x395c1ab86dd06a6)) (q (w 0x896321863d0e12 0x17ea4e2c1b505b9 0x4d4274876715ee 0x110421b85c50b1a) (w 0x1ec30d86410c7a 0x894509862712b2 0xca436e8a2713be 0xd5c321863d0e12))) (q (q (w 0x89672b835312ea 0xb7c3d88b67180d 0x18b44ac81bd03d6 0x10de35982c30b36) (w 0x27bc17084bf0c61 0x1acc21b8a090afe 0x27f4161861f1426 0x1adc36886cf131e)) (q (w 0x25d420f8a1b044a 0x1c241a983290aa6 0x39ac31e86431cae 0x18f431f85d4844b) (w 0x89450486dd0416 0x213c3f5841a883f 0x7ac45b860300f2 0xfb44ac848f0976)))) (q (q (q (w 0x18fc603862d0cee 0x28242ed820b0c7a 0x286c4c789fd044a 0x1adc36686d10d9e) (w 0x187c5094225883e 0x18b44ac4225844a 0x10de1128c1e883f 0x39a40f080db12e9)) (q (w 0x1f9c3cb8a310442 0x27bc1dd84150fda 0x127c4c786d1179e 0x12ec45b80790546) (w 0x27f41f684371412 0x301c20f8225134e 0x187c50986131436 0x18f431f8677091e))) (q (q (w 0x10dc73340db8416 0x1acc16f40db81b6 0x21dc36d4225837a 0x282406d82b6883f) (w 0x10de38f8e6c856f 0x288a220cc110f39 0x76221bc0db086e 0x237c64544e9806e)) (q (w 0x1dc21b89750bab 0x12d425d89df116e 0x18f431f8677056e 0x288c4d386b90416) (w 0x166c681420b81b6 0x10de16282de856f 0x354230dc3bb1265 0x18fe1dd863d8ab2))))) (q (q (q (q (w 0x180a320c74b10a5 0xa7c1114643973e 0x1e64250474b8372 0x6fc1e185ec8f33) (w 0x7b41fa8c5c916f 0x25d62d4842e92b3 0x36e10580db14cd 0x1cea105c07b0839)) (q (w 0xb8a4c7c79d03d2 0x4241af49a794a2 0xca438749df81fe 0x114021837693df) (w 0x8cc3c343778216 0xda43cf41f583ea 0x161471049fd86de 0x3ae0758b869413))) (q (q (w 0x9fe13b827f0c01 0x8aa509ccd90bd1 0x2e7250dc1e1036a 0x4240984a23837a) (w 0xfd42834a2780ca 0x136a533c9df06be 0x219226dc3c11a2a 0x8c631d82310ec6)) (q (w 0x1fcc53d83f30549 0x12fc003873b0462 0x15c2152cadd1476 0x25d23b1c7a31046) (w 0x18e411847a393be 0x379c31b8e3a8463 0x1e6a411c1eb1ab6 0x379c3ef821719ce)))) (q (q (q (w 0xddc4118e2707f2 0x14f422683bb0786 0x1a9c26f84e11b22 0x2a1443c876f0f8a) (w 0x37c456e88711462 0x28b425f892b08ea 0x1eac4378a3b0216 0x11e463043778d7a)) (q (w 0x2fca23cc8c71192 0x178c23c85e306ba 0x15542ad855914de 0x41439384df0aa6) (w 0x1eac4388a85126e 0x2d8223cc6a7097e 0x11e4152482386a6 0x1a9c2ed88b709b6))) (q (q (w 0x21bc16d84bf0d7a 0x1eac4388a31150a 0x11e649b810901fe 0x2bde58c86151345) (w 0x2bdc59bc35317e5 0x1b541c2830e95ef 0x1c9c2f18af6968b 0x2a1427084df0aa6)) (q (w 0x12fc23c86a710e2 0x2d144814af78f56 0x1c7c50f89931356 0x41407c872715ee) (w 0x7da23cc479126e 0x7de10f822304e2 0x1ea4682803701e5 0xa9407f8dd895ef))))))) (q (q (q (q (q (q (w 0x11e416d86bd0a7a 0x22dc4378add12b2 0x2a1451885db09b6 0x1a9c25f87ab10e2) (w 0x37644ef8a9e92b3 0x1a9c26f86bd0b32 0x1eac4388a85097e 0xd7c03281308b33)) (q (w 0x141fc4a9f93be 0x277c54f87df0a0e 0x162d4842f0f36 0x21e43b786bd134a) (w 0x113429e886f1476 0x12fc35384df09c2 0xfe63d58871150a 0x339c4c681b51a09))) (q (q (w 0x1dbc35e83f9000a 0x21bc51d8a3110f2 0xeec26f844d0a7a 0x2a1425f84e10786) (w 0xfe635387ab10e2 0xfe4002871f1449 0x14f422683bb0786 0x1af435384df09c2)) (q (w 0x2a1443c876f097e 0x1eac4378a3b10e2 0x141c027821e800b 0x121fcc10900ca) (w 0x1623c89590e4e 0x11e654283a509c1 0x21c423c83770009 0x1625f86a70f56)))) (q (q (q (w 0x15641bbcaab12b9 0x13842a983c3054a 0x251c16d84bf09be 0x176c348810901fe) (w 0xe1418786d512aa 0x250c07c810511ca 0x1b544aa85db09b6 0x4144728385061e)) (q (w 0x1af4353893701f2 0x2a143938945097e 0x1eac43788711462 0x230a23cc0051286) (w 0x2cdc4ae88730336 0x154c1e1859912a2 0x12fc35384df09c2 0x2a144ab89470bc6))) (q (q (w 0x144a287ab10e2 0x2912002c4790e4e 0x1eac23cc8790ede 0xb3a002c00509b7) (w 0x7dc43281c9045a 0x36a43c387850a72 0x1d040d4807b07ce 0x42c4ef83c70e72)) (q (w 0x14041d3810901fe 0xf1a0d4c44d1476 0x7261d383ed19f2 0x42c00382310351) (w 0x14041d3810901fe 0x11340e441a99476 0x72467c81a88393 0xb6c35384df09c2))))) (q (q (q (q (w 0x2a1443c87970ede 0x12fc35e850110e2 0x3fc3d5886f1476 0xb920e4c9370212) (w 0x140e4422d8aa6 0x6a41f683c68393 0x14041d3810901fe 0x240a0d4c44d1476)) (q (w 0x10ba167c99318e6 0xf1c1188d1b08de 0x42c1d289df000e 0x33e4118c4ff01fe) (w 0x21bc00282db0d7a 0x72429e88770fd6 0x113443c876f144e 0x12fc35384df09c2))) (q (q (w 0x37643d58871150a 0x23da0e4c6bd0d4e 0x269227fc18d0336 0x10441e345998e5a) (w 0x104457f47858042 0x141c09884750042 0x1134516853d0823 0x256625f84df09c2)) (q (w 0x2bfe082818d11c9 0xc3c5e1869106ed 0x239457f83851186 0x3e408581051286) (w 0x154c393894512b2 0x12fc35e86a709be 0x1dbc0028957128e 0x28ec4388a8510f2)))) (q (q (q (w 0x160e487ab10de 0xd0a0e4c7271289 0x6f416e82c51cc2 0x176c432872712c2) (w 0x15c421585391c4e 0xe9c3a087c70d7a 0xdde37e82dc8687 0xd0a215ce17037a)) (q (w 0x28c43a983bb0e3e 0x137c270844d0212 0x209c4388a850d4e 0x1af428083a7153e) (w 0x3fc4378a3b097e 0x1eac43c876f126e 0xd3411646fd82ae 0x9bc4d089131356))) (q (q (w 0xb143cf872701b6 0x15c4216853910ca 0x1dbc0ab8a9f104e 0x7dc0db8741034e) (w 0x1ce43c383c707da 0xe9c08480ff0f0a 0x42c2268a3b0a02 0x2a1427084df0352)) (q (w 0x21bc43c879710e2 0x1af425f89370f56 0x16646d441a78d4e 0xf1c1f381a70ab2) (w 0x24dc08480ff0dfa 0x28ec35e8501074e 0x137c270844d10de 0x21c454284bf0d4e)))))) (q (q (q (q (q (w 0xd9c38e41a78f56 0x1b5416086870616 0x6f423b89a31696 0x25844bd842f14f6) (w 0x12fc28083a7134a 0x6f419a82dc8353 0x156c39381a8845b 0x296451887530686)) (q (w 0x137c226810b01f2 0xe9c54f88270212 0x21bc51d86bd0a02 0x21e43b7893701fe) (w 0x2a1425f84e10776 0x6a635387ab10e2 0x6a4439842b1189 0x137c43c87530d7a))) (q (q (w 0x21c454284bf0d4e 0x4d20d3c1a70f56 0x1dbc0d381a98f0a 0x24dc08480ff10f2) (w 0x28ec35e8501074e 0x137c270844d10de 0x21c454284bf0d4e 0x21e43b78cf90f56)) (q (w 0x1c9c4b041a78f56 0x69e00281a68687 0x414473819512d9 0x954326442b926e) (w 0x385c0de842d85ba 0x216443c87530856 0x1af428083a713be 0x113449b886f1476)))) (q (q (q (w 0x12fc35384df09c2 0x6a43d58871150a 0xe9c07f88790ede 0x21bc51d86bd0a02) (w 0x138422689370212 0x2a1425f86a709be 0x33e438f87ab10e2 0x1eac43c876f034e)) (q (w 0x2a7c4ba41a7800a 0x6f45a58635058e 0x8c420841a99c2e 0xe945138a3b12e6) (w 0x18e416388648463 0x4c44ac87850c76 0x25cc3d144118a0e 0x3fc68f83c68857))) (q (q (w 0x8c420883a5144e 0xe9429e8a271476 0x12fc26f84e1089a 0x14f42158dd88463) (w 0x137c270844d074a 0x1eac4388a85097e 0x1d4c0d486a70d7a 0x138422683a50a7a)) (q (w 0x1fac11884bf09be 0x1dbc4388a8510ee 0x1af43d5886f10f2 0x33e40d380050d4e) (w 0x163d588790ede 0x277c1e383e7085d 0x69e1d3810901fe 0x724002c7250009))))) (q (q (q (q (w 0x24dc08288e5032a 0x37620d4c00512a2 0x7264ba86bd13be 0x11344ab89470786) (w 0x14f425f84df09c2 0x1eac4388a850352 0x4d2118c0050d4e 0x10bc208c9df0042)) (q (w 0x1af411889590b52 0x21bc51d88790ede 0x13842268957128e 0x6a429e84bf09be) (w 0x1eac4388a85000a 0x11340e440058d4e 0x13841e1853d09be 0x1eac4388a85097e))) (q (q (w 0x65447241a98d4e 0x1639280048393 0x8c61de83e71c75 0x10ae1f981e70eed) (w 0x91223bc0db18a1 0xc341bf8383035e 0x7da29cc0db0616 0x1c9c62941f78f0e)) (q (w 0x1a1e14e879c8b33 0x1bf60db833305b9 0x219a3c2c66b0c11 0x17ea216c1bd085a) (w 0xd5c4bd47878cb6 0xa8434347a3918e 0x275c2c288ce8d0f 0x1f1e4df899e8f57)))) (q (q (q (w 0x2a221bc32f086d 0xd4c61440a984fa 0xca44e28c7684fb 0x8c2439c64f05ca) (w 0xb92118c3b707de 0x1cec42a497386ae 0x26fe5cf860092eb 0x27160d881af0611)) (q (w 0x2a7e0db833b05b9 0xbec0f587190dcd 0x14dc2b846e785fa 0x1a420c45379a16) (w 0xc540ae457187de 0x43c64a4315862e 0x91606d8244821f 0xe0218bc0db10c5))) (q (q (w 0x36c41c438181b6 0x1d5e06d87568e33 0x2cf21a6c0db0699 0x36c637483981b6) (w 0x2bee06d8afa90c7 0x3a57fc0db1881 0x36c12f400f81b6 0x5606d801484bf)) (q (w 0x32ea00cc0db0031 0x36c5414b3d81b6 0x20be06d882e9507 0xaba55ec0db1579) (w 0x36c62342af81b6 0x36e06d8e32968b 0x261c46a835119c5 0x2e1e007883296c3)))))))) (q (q (q (q (q (q (q (w 0x125cec11b060d 0x644104bc38426 0x644024c07801e 0x128c5a2800f1823) (w 0x544124c1f8956 0x322a61ec00f0032 0x65445e4adb95b6 0x2e1a620c4ff11aa)) (q (w 0xbb25c3c019002a 0x1fd2623c1b1035a 0x17aa3fac00f0032 0x12c13d4c518bb6) (w 0x31be022850698c3 0x304600780151821 0xcce19583330f3d 0xc3264ac5db0bd9))) (q (q (w 0x175a4e4c1af1392 0xac41224c9d891e 0x4140974cbb8552 0x63c0cd88ea99b3) (w 0x342e0828dd89a07 0x74459a4d158d7a 0xe2c1c482449aa3 0x371e2ed827a8713)) (q (w 0x268a56dc6a715b5 0x2a1c30e83c314f6 0x24da543c999097e 0x1b8c29f4de78216) (w 0x28143088a028a7f 0x37c6028822a8dc7 0x301a3fac0150fe9 0xdfc1224c07802a)))) (q (q (q (w 0x389e1d08d471c2f 0x38ce49c83530572 0x17aa72bc2d10de5 0x8044be4e678c8a) (w 0x2ebe5d789869cd3 0x2ebc735c10b1bb1 0x1af453787a91cdb 0x7e41224e738d4e)) (q (w 0x39d61c08c73064e 0x36f473dc62f11e1 0x36c73a88f911f6 0x6d406880d31cae) (w 0x341449c8af71aa2 0x1a9c25f84d905a2 0x39b41a9825b09fe 0x13fe35e86a714de))) (q (q (w 0x36f60d68d05127d 0x1c7c27fc4ff1ce5 0x39b600287250b56 0x46c739c1150ff9) (w 0x2bec0fc838b060e 0x2466489891919c6 0xd7c40f806317d9 0xf0c21789df14ce)) (q (w 0x268c2ed8acf0782 0x3cc06280d11cae 0x2cd44db89a1036a 0x1a9c25f84d91aa2) (w 0xb442d485a30d7a 0x3164ca84db12f6 0x34407982a91add 0x2bec0fc838b060e))))) (q (q (q (q (w 0x63c0c988a3018a 0x25ec48c891309b2 0x3162d588eb09b6 0x26aa26dc1ff1739) (w 0x14736899f018a 0x239a062c71f0e4a 0x25b44b08b9d832a 0x3162d58725018a)) (q (w 0x1c7c002872509fd 0xd4c60c8aaa89ff 0xb943178b3297db 0x278a60cc99306a6) (w 0x4b445d80770c5e 0x351a736ca0d033a 0x2aac3758245055e 0x36f473683531272))) (q (q (w 0x1dbc54284e11832 0x36e440f88170aa6 0x12fc27f8105145a 0x1c9400286bd0d4e) (w 0x3146f380c50e3e 0x1ff406880da89ff 0xb4448989b70e1a 0xc1c6b78e729833)) (q (w 0x306457d81f90552 0x154c6e5838909b6 0x246448986a71b72 0x34c19382449833) (w 0x136c18387fd03f2 0x26dc0e5838901b6 0x24641688913166a 0x2bec1c48ad281b7)))) (q (q (q (w 0x3e406d891986b6 0x2fba06dc9131832 0x25ec3ff8c198c5e 0x30666a88c188fff) (w 0xaa409680610455 0x306457d82e703f2 0x205c3b78a850ffe 0x23ac0828a2d103e)) (q (w 0x25ec38f89ab01b6 0x12fc27f89131bce 0x36e06280050d7a 0x4b403b862f12cd) (w 0x414516881f0ede 0x67444f819511ce 0x31406d896d12c2 0x31600286bd0e4a))) (q (q (w 0x25b206dc3831c2d 0x188c0ef44ff8e4a 0xef472647ff8456 0x31639380c49833) (w 0x379e54288711915 0x1af435384bf09c2 0x10444ac4e17818a 0x10bc35e86a70352)) (q (w 0xe942d485a3089a 0x21c454288790ede 0x1af4645886f1476 0x31456d8e17018a) (w 0x1bc20d4c4bf0d7a 0x104635e86a7097e 0x1bc6393862317dd 0x340e46481051a05)))))) (q (q (q (q (q (w 0x2a1e35e83a5150d 0x2a1c08281951cf5 0x12fc35e8501009a 0x1bc66f386f0809b) (w 0x171449b81051881 0x28ec0d38500950f 0x156c645886f126e 0xef41dd86f1150e)) (q (w 0x31435e84bf081a 0x28ec02641a7889a 0x340c645855b10de 0x11340628bc30d7a) (w 0x22f42ad804c8de3 0x21bc51d819b032a 0x24dc3788c8b020a 0x2f0c35e8727034e))) (q (q (w 0x104422681a9018a 0x1b8c2aa8da8809b 0x12fc280854d07da 0xe941de83bb0d7a) (w 0x18bc4eb41a7889a 0x21bc51d81a70e4a 0x31435e804d1916 0x268a026c4110352)) (q (w 0x13456d41a78c2e 0x1406286bd097e 0x65468a88fc800b 0x1c9c4d28725140e) (w 0x2732002c0050d4e 0x317a026c11b022a 0x28a2062cd9514fe 0xf3421041a98e46)))) (q (q (q (w 0x14e457f43cd8956 0x492208c2d11692 0x2d74522454d9be2 0x24aa371c4bf09c2) (w 0x16dc43e46f19b5e 0x170450d80c4926f 0xaa425f8617143a 0x1ba4329887c818b)) (q (w 0x19b433b45c18e1e 0x2bec38382a91437 0x1db440e895894ff 0x2a1e3df87c3150a) (w 0x397256dc6b11815 0x72c1224b5d8216 0x2f0e17582f105a6 0xd7c5ae87c3192d))) (q (q (w 0x23141ab89609817 0x13c3e182f69a07 0x10bc5b58b5d1816 0x2d7608583c10786) (w 0x3062605ca3f172d 0x1fa420d4daf8b52 0x37c60cd8c429bcf 0x385e002856b11ba)) (q (w 0x29d408285ab1b71 0x282c70b86ad0e46 0x1440624e17800a 0x28544f0824501f2) (w 0x273431786eb08ee 0x2b445858ae9028e 0x1d92585cdcb1276 0x185c0968a1d041a))))) (q (q (q (q (w 0x312106c22b00c2 0x8340e88a150452 0xd2c57d8cbb03f2 0x316002893b097e) (w 0x1c3407980d108ed 0x8361688ce3136e 0x3e408289191201 0x1406289199276)) (q (w 0x393631789e0818b 0x372c585820d018a 0x14514893b09b2 0x21042ed8e66818b) (w 0x203c50e870b041b 0x34426f8e5708ee 0x6d40e580f30d62 0x338c59a89b7142a))) (q (q (w 0xb4449d84d91aa2 0x2c2c2538a7e9617 0x16142bb858310fa 0x385c51480c50aa6) (w 0x12fc4c8893b1416 0x2eba062c62d000a 0x36f44894a7f820a 0x1ca471989a89617)) (q (w 0x264449d87211452 0x316062862d000a 0x1ac4671c3bb0dc5 0x385e3118a149aa3) (w 0x354600289e11aa2 0x1b8c2ad85a916b9 0x1b2c0c788dd1c6e 0x1ac450582f30006)))) (q (q (q (w 0x42c25f8b7306da 0x18bc6a84b5d8d62 0x1d9451d8be49aa3 0x35440624be5825a) (w 0x1ac41dd84e0818b 0x395e37b85e89aa3 0x2dca062c62d0189 0x18b44bb4e678ad6)) (q (w 0x3652062c0c5000a 0x1ad453ec4bf14fa 0x1ad45b44e6d8776 0x16a402287d896d3) (w 0x205c0988a2d0a0e 0x38ea739c4bf0ece 0x20444ac43ef87de 0x1ec43dc8a3b0eda))) (q (q (w 0x39d65fb83ae92b3 0x39ee08a811b1009 0x192a73ec5e509c1 0x140d446418c82) (w 0x1f8635a87e08c97 0x26a20b4c3ed02d1 0xc42325c0050c96 0x1c845054e7f8716)) (q (w 0x16ac5ff8db89d03 0x140ca8901020a 0x140628e810d6a 0x18b432580051452) (w 0x2c8659088128c97 0x3a0e36386cb1315 0x267a671c6b519c5 0x1652742c7230e42))))))) (q (q (q (q (q (q (w 0xfcc71d45958f12 0x31bc098478987ea 0x31be0848767102e 0x3a1e2bb858310f9) (w 0x297a6ebc2c31bad 0x154c2c288dd0c62 0x63c50546318d6a 0x16ac4b14e89800a)) (q (w 0x3a364808e8b8d86 0x22e2744c0051d12 0x1dc54a4e8f8326 0xeec749c9331d23) (w 0x27f41cb4e95866a 0x22e474a8e4c9d2f 0x23740628a0b0326 0x1474680051d12))) (q (q (w 0x3a260028e170e52 0x1dbc09680771c99 0x22e43618a2d103e 0x24042d58105033a) (w 0x1474489a9032a 0x3a660cd8a0a9d1b 0x3a360028e8d1415 0x20b42e5849b1c99)) (q (w 0x237458a8563150a 0x12fc0c8818d1172 0x19547134e4d8b36 0x3a763878e9b8572) (w 0xd5c3618a730aa6 0x36e274fc59b1276 0x41474f88dd0ac6 0x1ad42cd8e4d1202)))) (q (q (q (w 0x3a7e2cd8e369c9b 0x26a47468e4d1322 0x31606280051d12 0x6d45a5464b8c96) (w 0x5060a0817e9d13 0x21ca0bfc84d0bfd 0x18b43254e8d8aa6 0x3a8e2978aa09d43)) (q (w 0x16525b4c3bb16d1 0x10545158c61092a 0x2da43f388171092 0x154c272881e8b2b) (w 0x1ad425f8a730a0a 0x1ad45b944e58d96 0x2da60ca88f094e7 0x1ec41e18add0991))) (q (q (w 0x176c0d582e31892 0x3a9616186b5037a 0x1ad40de83bb1595 0x3a9e3098a049597) (w 0x1df2564cac909bd 0x187c507477d8936 0x30a44c44ea98c26 0x1e8e34886d10f46)) (q (w 0x2fca532c5e314c9 0x187c755c3530ba2 0x3abe16689609d5b 0x138410b85e512a5) (w 0x1d4c5428131152e 0x205c40e868f0ede 0x28b458e86df103e 0x12fc08582c309ca))))) (q (q (q (q (w 0x34ec36e45e58d6a 0x1714347c4fb09b2 0x3ac631589669a77 0xc32759c10b0e9a) (w 0x3cc75ac20f01a2 0x2fcc0b68a91046a 0xb443d48c65168e 0x1a2c5674a9186a6)) (q (w 0xf042704eb79596 0x1ee455f88111ce6 0x6f454b4e73952e 0x3ae63df8a87157e) (w 0x3aee35a810b1ca2 0x12fc0de8acb1ce5 0xb0c08586b50d86 0x1dbc10b81309597))) (q (q (w 0x256458e881f152e 0x12fc08582c3145a 0x2ef45164e738d6a 0x4c437387649d7b) (w 0x2a5c0db82170f42 0x25641b9837905fa 0x42c1618ebb150e 0x85e35a86c3097e)) (q (w 0x3ada373c19d17cd 0x256635a81bd0776 0x2b2a10bc2171ce5 0x3a944ed4a879d4a) (w 0x85a565c9591302 0x2ef46ca42178d86 0x36562d581c8977b 0x2f96361810517c9)))) (q (q (q (w 0x23e2739c95916d1 0xe9460c4ea5832a 0x39cc30f8ea49833 0x18ac29786e717ca) (w 0x1b7425f84fb09b2 0x1dc5f281c89ce7 0x674296889d1296 0x39ce36e8e7312a2)) (q (w 0x2ef2752cba50d1d 0x2c8c4b34eb780f6 0x1b7275dc97112be 0x184c75d8ead9d5a) (w 0x13ec26c8ea51bd6 0x2542752ce73097e 0x39cc75289411d5a 0x18643128a909d4b))) (q (q (w 0x3ab636e896d0a5e 0x17d429c8a09176d 0x34145488b4703a6 0x2e741a982d10f52) (w 0x1364373861317ca 0x36a548c6dd0a5a 0x3aac5a38da303a6 0xd4c16887a91a0a)) (q (w 0x2a4436e8941120e 0x34ec7398ea51d5a 0x2a4631684fb09b2 0x2b2c1f687cf0f45) (w 0x262c4a1862b1302 0x1b3431684bf1d3e 0x257a3d1ca910da2 0x35dc2cd89711d66)))))) (q (q (q (q (q (w 0x18b436886cd0d22 0x250a3d1c7a31522 0x18b42cd87a31c6a 0x1e8e54886d10d86) (w 0x85c2f285a3150d 0x2ab426f45e58d86 0x210c3a9881105ba 0x1f6c32285eb108a)) (q (w 0x262c4c481bd0bb6 0x1ad400184bf0bca 0x85c7458bae8bcb 0x1b3434885e50bc6) (w 0x1e8c54886d10006 0x365427245e58c5a 0x17944a889430216 0x2a4436886910c5a))) (q (q (w 0xd4c69244e58f46 0x25b47458b9c8bcb 0x12fc75d47cf8bca 0x1a443e7862504fa) (w 0x179213ec6d10d9a 0x1f3e1a98aab1782 0x1e8c548862d04f9 0x1f3c4a8427d89ca)) (q (w 0x1e8c272827d1282 0x9f63168a910d22 0x203c3a9884110cd 0x2c9473844e59026) (w 0x16744b147a38612 0x258e54f887a8f9f 0x1ad41618eb905f9 0x19144334a878216)))) (q (q (q (w 0x205c38787531462 0x36e42828553103e 0x2a4636186b5097e 0xb72556c4e509bd) (w 0x28b4194881f0ea6 0x28b60de86c31522 0x2a4616e871110cd 0x12fc4ac8ba51331)) (q (w 0x34ec4cf862d128a 0x187c4d04acb84fa 0x17aa565c27d1596 0x2b2c7574815902a) (w 0x2a1c7574acb84fa 0x1b444d1897b03d6 0x265456586b70d9a 0x9f6316827d128a))) (q (q (w 0x2cea543c3bb15b5 0x65447e4acb8d8e 0x2f9c5de4adb820a 0x18340ce89571432) (w 0x27745438a110c4e 0x18d425f86dd0a5a 0x34ec5038adb0c72 0x2632543c27d134a)) (q (w 0x206256dc6d11d3e 0x65447e85ab06f6 0x263456d8a070216 0x269454386b70da2) (w 0x9f613e863b0c6e 0xe0231dc7b30261 0x206638583a10caa 0x1e4c42688b70991))))) (q (q (q (q (w 0x1ac43df87c11462 0x2a1e16181bd0bb6 0x2b6e0af8091186d 0x63450587cf1201) (w 0x1d469947cf8336 0x137c65088669783 0x1ad455f8a851462 0x204c3b78c4e90cf)) (q (w 0x29d40c88b151172 0x1f3c46e8e8b1202 0x192a3e7c6c3097e 0x2f8a58ac95b04fa) (w 0x2f9671b8be38b36 0x4144804c379322 0x154c5dd8db91a92 0x28545f981db0d62))) (q (q (w 0x18544f04ca19a0a 0x25da6bbca1d1a77 0x36561a987cf8f9e 0x2f923e7c27d0f9d) (w 0x31f417e4be584fa 0x328263ec67f0cf6 0x26dc13e82130c42 0x2f944c88be305a2)) (q (w 0x24025f2c7cf04fa 0x38d65058da3832a 0x256a739c93901b5 0x278413e8be50c5e) (w 0x9f46ca8be584fa 0x282c7268c369b2b 0x25dc7458901032a 0x36544ad827d06a6)))) (q (q (q (w 0x280a5f2c27d17ca 0x36564eb8c378c42 0x1fe2726c0510115 0x3a7e00c800f002a) (w 0x271253fc10b14fd 0x145f24ea5870a 0x3ab63d982dc97cb 0x1413e87cf1629)) (q (w 0x1ac41dd8bc88f9f 0x2c56085807b097e 0x1d34759c60b1439 0x2c5450a8be30216) (w 0x2a0a3a6cbe504fa 0x36c1d08be5884a 0x24ec75cc35303a6 0x2f8c6504ebb9a0a))) (q (q (w 0x264416889b71d76 0x1f3c1a982130e9a 0x192c4ad474d84fa 0x192e002827d0e9a) (w 0x9f432580051351 0x1c32325c72904fb 0xcd43ea457b8af6 0x1d362a987ab09be)) (q (w 0x34ea3e7c6550489 0x14b450247d58c26 0x299c42c842c97c7 0x203c16387531082) (w 0xf0c26f8ac91026 0x6f42ed8acf0782 0x38aa216c4bf0d6a 0x219437e82c7058a))))))))) (q (q (q (q (q (q (q (q (w 0x211441d826f0ea6 0x1b7c37585eb048a 0x31bc1e186450caa 0x219c567870f0e1a) (w 0x6f42ed864b0e9a 0x24744d689d913b6 0x1f5425f862b13ba 0x1d3613e86b50d86)) (q (w 0x26041b68a871cbd 0x2b2631589d913b6 0x276a3a6c74d1d61 0x8343db4be397c6) (w 0x1ad40de82dd0fb6 0xc441b387b4841b 0x55c29b8a2d01f2 0x86c12381e106c2))) (q (q (w 0x209c42c8d431c62 0x10b45338ce70e82 0x210463782c7058a 0xf0c1928a3b0f26) (w 0x1ec43db8abf074a 0x2b3c34d86df0dd6 0x6f42ed820d05ba 0xca41c886ef097e)) (q (w 0x836361827d0d6a 0x8344ec852d1405 0x192c36e86d117c6 0x8363a687d50da2) (w 0x9f41068e831591 0x2e62106ceb10faa 0xb1c3a08b9f1a86 0xb7437e8b4b0656)))) (q (q (q (w 0x191462888450ea6 0x1bbc21685530e1e 0x176c35a8acf0786 0x1e3c0de881707f2) (w 0x288425f827d10ce 0xe246d0432b9396 0x38c467082470436 0x6f407c89df10b2)) (q (w 0x1bbc7458901025e 0xf041e1893b1396 0x31442ed84bf159e 0x1db44bb86b5037a) (w 0x1edc3dc87931082 0xcac19481bd05ba 0x28543ea8a1d04ea 0x2c22195c20d12ee))) (q (q (w 0xcac4c881eb150e 0x8344bb8a15143a 0x187c106c27d0faa 0xcac31089e08657) (w 0x18ac4a5420d841a 0x836106895b0657 0x295a1fcc4bf12b1 0x300a216c5531642)) (q (w 0x175c14b8613040a 0x19b4059848d0cea 0x9141c484a70b6e 0x1bac32a86531a4e) (w 0x10b4386870f0dd2 0x280c745807b11f2 0x10b635a83f9125a 0x141c28081091b5d))))) (q (q (q (q (w 0x14de11886c3097e 0x2afc51d82e1058e 0x156c09a87670eca 0x63c46b474d8d6a) (w 0x2c8426f84e10e9a 0x280c745807b11f2 0xca41fc8a11137a 0x10b635a84bf085a)) (q (w 0x26223a6c3f90419 0xc3a68a11042e 0x85e325820d085a 0x1ec30988a718b5) (w 0x1ac42068b31097e 0x187c106821712de 0x39b42ed8594842f 0x184c4aa86c707da))) (q (q (w 0xeec4a38957097e 0x64c44e442d85e6 0x23940c788c31d2a 0x9f4409876f19b2) (w 0x12fc1dd86b509c2 0x250a216c42d12a2 0x10b64a0842d19c6 0x10b42cac61f12a5)) (q (w 0x282a10bc20d042e 0x1d3610b842d8c96 0x287443d86651675 0x17ec1da860b0ae2) (w 0x1fa454f82dd036a 0x202c407875315ba 0x237419a84df1026 0x18c42c286c30d16)))) (q (q (q (w 0x30a417286970aa6 0x1ad44e58a21097e 0xfe450a864f04fa 0x14f42d487628ae3) (w 0x28ec408850114ae 0xedc43987b10f72 0x1ad437784bf076a 0x1bf443d453d8b8a)) (q (w 0x316c40980690ea6 0x1ad425f853d09c2 0x182c50e83ed04fa 0x16141a6826f0d86) (w 0x24ec4e58a2102ae 0x15c419483f9142a 0x85c4bb895b0e9a 0xfb43214069841a))) (q (q (w 0x6ec56e860b143a 0xb143ed880b036e 0x1c1426f868b058e 0x288425f85530c62) (w 0x193c13e86b51396 0x14f62b883f9142a 0x180c62d8073173d 0x212434582c7058a)) (q (w 0x287449987e107da 0x98463b860b076a 0x36043758361048e 0x28841c884bf0a7a) (w 0x193c13e86b51396 0x15c419483f9142a 0x1d3403486c312ee 0x1a6106821712b6)))))) (q (q (q (q (q (w 0xca432289af05bd 0x8363b38c4e80e7 0x85e32c858b0e11 0xb7e08480651d79) (w 0xd821fcc83d0a09 0x81c73f43198632 0xd4655453d8daa 0x15c61688914806b)) (q (w 0x2fa22c5c51b1c25 0x1b2c08746318d52 0x190e3628dd6821f 0x270a2a5c6a90a95) (w 0x93c68946fd8752 0x1ed61cc8abc8e9b 0x38923edc6a516ed 0x1acc39e47e1898a))) (q (q (w 0x209e3638cf28e7b 0x7121e3c3a5078d 0x1b2472f41c58a3e 0x219e35888b6907b) (w 0x272231fc6b10c7d 0x96c5e1487b8362 0x1d5e6238756916f 0x2d9a48ac6b51ca9)) (q (w 0x1b2c65349598d8e 0x1f661d387d89387 0x1e22118c3a70461 0x1b2463e4789874e) (w 0x28b66238afe9393 0x9ca52bc6c71b55 0x1ac4567427383de 0x2a1e3658b1c94cf)))) (q (q (q (w 0x132209fc6b1027d 0xe9c21544c9837a 0x29ee3638a7a8857 0xf7a55ec35d1549) (w 0x11842f98ddb0c56 0x1c24294869309e2 0x11865e786910afe 0x6aa564c3bb15c1)) (q (w 0x1b2413941ab8d66 0x29ee25f8a7a84e7 0x3132567c07b1b21 0x20346a84ae181f2) (w 0x2e94502480d897e 0x16145f94aff93b6 0x4475a4b0986ba 0xbac63280f3046a))) (q (q (w 0x2c7616886d1168e 0x1d9456e871318a9 0x3e40f0812f1496 0x2bec1c48c4d0612) (w 0x23c45848b1d06b6 0x18ac48e89d913ae 0x2bfc16886c309b2 0x187c74586d10c96)) (q (w 0x260257fc0690c26 0x11343ec4b3b8c56 0x1b8c5b981eb03d2 0x168c51f8b9705ee) (w 0x291471b84750eca 0x42c31589dd16d6 0x9f459d836d097e 0x16c42bb85d6889b))))) (q (q (q (q (w 0xcac57f844c88eb 0x35445158ea88657 0x1d9c3b28a851476 0x113625f859b026a) (w 0x14bc2268aa1130d 0x113620684fb09b2 0x1ac457d8ae11791 0x1b4475489310776)) (q (w 0x6bc57d47d98c26 0x2ef407c8c4d061a 0x187c5848b1d0fb2 0x136436882d10c26) (w 0x1ac462d47d9897e 0x187c20689891666 0x1f64309898b07da 0x113603d84bf089a))) (q (q (w 0x28623ecc1e112b1 0x13841188a110c1a 0x35440878b971256 0x168c5428a3f1476) (w 0x2c8c75e87670eca 0x11341b6810b159e 0x1b0c13e84bf00f6 0xd6c1c48308821f)) (q (w 0x2c244068b1d03c2 0x1b4448384d912a6 0x239430f895505a2 0x184c32589511d16) (w 0xfb45b5810f1286 0xcac087861312aa 0x1bac3e7410f80d2 0xd34118c70d0e1e)))) (q (q (q (w 0x43e750810e8657 0x25c21a6c0770269 0x1e4c264444d8c26 0x1e24301464b95ba) (w 0x43c06280688f9f 0x1a4434d831080d3 0x24de2d88936901b 0x10b2570c7291415)) (q (w 0x33e4152442d821e 0xa96409880b0ede 0x1dbc09a80751d1d 0x5fa57fc4df1026) (w 0x1e24217881b0cc6 0x13841e1835f14f6 0x2bfc2b4855b054a 0x12fc30a8a1d0bb6))) (q (q (w 0x1ac416d89cb1442 0x292c07f895b05be 0x24040c788dd0d86 0x43c034842d1d16) (w 0x23c74b40698c5e 0x1d843e880c102b6 0xa8c09a876b0eda 0x200445c849d00ea)) (q (w 0x15a43cd87a50326 0x256c2e289cb1442 0x103425f895b15fe 0x23742d185a90d62) (w 0x1a42d58901031e 0x18bc087842d04fa 0x3063108a1480d3 0x256a034c10f00d2))))))) (q (q (q (q (q (q (w 0x43c062415b9a3e 0x3544409876f02b6 0x43c03489e1097e 0x12fc5158eb2818b) (w 0x2eb429b841882ff 0x168c759807b07da 0x1dac51d87e902fe 0x28844ad815b0eca)) (q (w 0x285403489e11396 0x11da034c10f018a 0xb4461482e903a6 0x2854311806882ff) (w 0x38dc034c10f018a 0x24045108b5c818b 0x1a413e87291d16 0xa9608780c1021e))) (q (q (w 0x2e5c64b85370dc5 0x29143b28a3f1476 0x2884062810b0b46 0x1a41b686c31396) (w 0x43c15289e104fa 0x31666e860280d3 0x1082087c7550ec9 0x1a2c5b642a58756)) (q (w 0xb7e08586cb0de2 0x26ea216c6611ab5 0x314450e449d8696 0x44c1fc8e1e8a6f) (w 0xe5a1fcc6cb0b56 0x197400743398672 0x1a4393827c8cbb 0x2bec654824480d3)))) (q (q (q (w 0x1b8e00c88ee84fb 0x2932378c6970e19 0x2a423aaccd9020a 0x1e260de8abf1462) (w 0x1f22400ca4d025d 0x20023e4c2c701fe 0x4ba525c4c701fe 0x2afc70a45098a12)) (q (w 0x3942688aba949b 0x2a463c48a9494f7 0x388254ac75f0f15 0x28ec4d34aff8b12) (w 0x269e3b38765157e 0x22e2591c03709f1 0x2d760958075033a 0x282c4ad8a75020a))) (q (q (w 0x16243fd4b679352 0x5c00680131182 0x2dae16083109183 0x2dde2bb858311d9) (w 0x2e6632c83d30bf5 0x21f226bc4d70269 0x21f25d2c5790b0e 0x2eb634c86e9196a)) (q (w 0x8aa5e1cde70ed5 0x14cc27a802f1a3a 0xb5c1578d6f0c3a 0xc2408a804d0d3e) (w 0x1b54559838518e6 0x1e7a08ac93b0402 0x68a30ec32d0676 0x2ad2559c2dd0382))))) (q (q (q (q (w 0x2ad60e1873d077e 0x21ea22cc45907bd 0x1dc44b487b9d4a 0x2f8e01085ec9793) (w 0x2fa632981551969 0x21b2601c2c505c1 0x3944e6486d898e 0x14141bc886c98b7)) (q (w 0x1b2c51d8caf1196 0x21b608582f30006 0x2854632c6b31c89 0x1db456789e10c1e) (w 0xb0c3df87c3157e 0x190e085864312b6 0xeb2567c8cd0f39 0xf4c22180150032))) (q (q (w 0x81c1954c6f87b2 0xee41f74c73835e 0x7da1f7c41d0836 0x13c15b41f78e72) (w 0x42c51d88cb10da 0x42c17f42b78b36 0x1cec08888cc85ff 0xde40f18b068223)) (q (w 0x280c0de85ea90db 0x1c6263ec6450c9e 0xf7c2714c9781b6 0x2bce57982dc9943) (w 0x218c383839f1435 0x7ac087812e994f 0x3192654c10b0586 0x2982655c7bf157e)))) (q (q (q (w 0x33643aa8767157e 0x338e23f86768eab 0x339e09787b30a95 0x154c3838d990b95) (w 0x32bc3b2812e99e7 0x166c480837b0226 0x28ec6fa82e09a27 0x4bc3b38765157e)) (q (w 0x2f269dc2c30216 0x1ac04684990152 0x18746b187770ebe 0xde40f883f3098a) (w 0x232c3b085030a0a 0x1dac51f8a3b195e 0xcb4525812f0eca 0x237445c8d3b0676))) (q (q (w 0x28844e5818d0322 0x42c0b982c30b36 0x28743618d130153 0x294433e82e0817b) (w 0x1d9455f8a3b0a0a 0x4143afc12f0ece 0xa5c3ec89e09a27 0x33cc24084a51056)) (q (w 0x218c5d2866d194e 0x120649d83471506 0x206c4ac8d790a05 0x344a3ecc7e90fca) (w 0x33ce480859b0652 0x2854446884b104d 0x18bc311871d13c2 0x140a425c6770cc2)))))) (q (q (q (q (q (w 0xfb451d8959182a 0x12942e589e11056 0x1b7c1b3884b091e 0x154c5d286910d36) (w 0x3a6c387870b0742 0x20ae2cd893b0572 0x29444f08c650181 0x1d9455f8a3b1756)) (q (w 0x4144ad812f0ece 0x2404679882b0183 0x212e50e859b0d86 0xa5c6b7867114a5) (w 0x2b4c2408187009a 0x2a0c431838503f2 0x1202446c93b068e 0x19f45154481870a))) (q (q (w 0x1d9455f8a3b12c6 0x256603d81350ece 0x29463c4820d1171 0x27843108a150322) (w 0x12043af810912b2 0x23741948a211396 0x24ec431826f06ae 0x2236446848192b6)) (q (w 0x2f041628cf70e99 0x28540de8a4d18ca 0x126c24c89e10c42 0x2afc56e88350b96) (w 0x313c3b387650ede 0x12662a9895b0dde 0x2854106c7890419 0x64445c849905ca)))) (q (q (q (w 0x212c446882b12b6 0x1b0c50e80bd1322 0x34ec4c840bd8b36 0x212e2e284fb022a) (w 0x2bc3dc8c691171 0x26440de820705ba 0x19ac3058d3b142a 0xfba057c84b12b6)) (q (w 0x172c1df83e70aae 0x1e424d877d0836 0x1acc0de89a687df 0x41450a8cd90837) (w 0x240430b895b0c16 0xde40fa488d8b36 0xadc65788cb0002 0xcec196812f0eca))) (q (q (w 0x17f42cd8a211096 0x4544c8810b0426 0x1f52000c4fb0b8a 0x1dbc3f4883507de) (w 0x64445c8c4f0ed6 0x272c3058a151496 0x256c0c688dd1442 0x63446e8001022b)) (q (w 0x1b0c2cd80bd111a 0x1a4c34f8308817b 0x3764084896283eb 0x1aa436d88790ea6) (w 0x356439280bc9097 0x394472e87c2817b 0xe6c482488d8226 0x166c060490581b6))))) (q (q (q (q (w 0x44c58d8a548183 0x18bc29949a786f6 0x24042e284fb0182 0x287430a85328183) (w 0x3062e284fb0182 0x2c6e25e86891845 0x28744c8862f0901 0x218c54180af1a76)) (q (w 0x2be49d8329068e 0x64445c84990419 0x166c4ad8115143a 0x2a44158990822b) (w 0x285408a8001143a 0x2bc0c6862111ba 0x1c942cd80c10a66 0x2f42e284fb0d86))) (q (q (w 0x1a443c240019ab2 0x2aac6e586f104fa 0x1a946ec40a986a6 0x1f1451d8cac815f) (w 0x1af436d887910de 0x272471f86da817b 0x4560858b2a8183 0x17ea106c1cb05d1)) (q (w 0x1a6c106448199b6 0xae455488190702 0x2f940ed449986a6 0x1dc4f047859776) (w 0x198c3ae482b9172 0x1c7439c817d0cca 0x19403a877f1122 0x1f1434284c700de)))) (q (q (q (w 0x2d641fc8c670f86 0x1a16082837b03d6 0x2b4061807f0c65 0x74c1318ba50952) (w 0xaf41d080db1b96 0x39c07781a1139a 0x1a144c887a91a0a 0x2c5c49d89cb0bfa)) (q (w 0x2b64ad83531202 0x1d94099807b0fa9 0x4142ce837b195e 0x12a433486768d0b) (w 0x2a406d8ba50caa 0xaf41048bf70742 0x39c07781a1139a 0x26443d482d10daa))) (q (q (w 0x256c0568a1d0d0a 0x24042ce893b0b8a 0x2aaa056c353162e 0x16761a98ba50b82) (w 0x3bc4e6807d062d 0x2c5c6e58bed01ce 0x12a421d84310572 0x15418b45c18b3a)) (q (w 0x73c24689cd0d0b 0x8d4149829105aa 0x10c445b82eb05e2 0x8e41c7475d8876) (w 0x1f418b838f846a 0x1d7407380ef139a 0x1674218843b0952 0xae455481a11ce6)))))))) (q (q (q (q (q (q (w 0x356407b8353015a 0x24ec2e284fb0d86 0x43928977162e 0x1d945958cee815b) (w 0x3de08581eb1196 0xb446a489b70f09 0x1d761a984991a0a 0x7842e585530151)) (q (w 0x1d943b788cb106a 0x12a423e8be70266 0x2a6085848f094a 0x1fa441a84c707dd) (w 0x22e43b5876f149e 0x285403d81910266 0x272c33b864f0faa 0x19d438547859442))) (q (q (w 0x2a43c28a830dd6 0x42c07b8a1d0cd2 0x166c4ad875d1322 0x356424c83530b3a) (w 0x2c5c46e80ad0d86 0x4392893b12ee 0x2a669084f68003 0x2b632a825d0ced)) (q (w 0x1d7c09786831705 0xec407884f681ef 0x110c00c800f002a 0x1c2a12ec65918de) (w 0xdec446459d9b4a 0x21143a98c648cd3 0xb0c35981bd18a2 0x1d7e19480f68ceb)))) (q (q (q (w 0x32a23c2c66911c9 0x1ecc63249c98d96 0x2eac4a54a4f825e 0x184c3158a3b12aa) (w 0x2394082812f0eca 0x2c0e3468b029707 0xc2c0f080f91be5 0x12a46534c238612)) (q (w 0x3364082841a98d3 0x28ec5818c648837 0x4d43b38765157e 0x23c4581c3ed00f6) (w 0x13ec596841b0c56 0x37a431589d8994f 0x329e5c18ca711f2 0x32a6309841b11f5))) (q (q (w 0x32a4656c613141d 0x13ec5968b83194e 0x358c15b4b2d8c3e 0x232c657873d04ee) (w 0x1d9c3b28abf147e 0xcb40858a4b025e 0x230c4a98d3b0676 0x1b2c27d8b8d12ae)) (q (w 0x9de17980030586 0x27243098a4f141d 0x63416182770216 0xade5e1813484ef) (w 0x255403b849b07da 0x18ac309889d1296 0x256459d49c98322 0x218c3af826f0212))))) (q (q (q (q (w 0x263448780030652 0x313c450475f8b36 0x191452687670322 0x1b44463875f0e16) (w 0x2f9c09a475f8d22 0xb743dc81910eda 0x260259dc62b0652 0x1a6c3d14b039606)) (q (w 0x2cec58183850b3a 0x1d7c31581bd0bfa 0xfb45e1459d9392 0x2f9c4ec849b189e) (w 0x16740c8862b1162 0xfba13bc2771392 0x1dac3b787e9106a 0x28644ed81350b36))) (q (q (w 0x184c5f388b31382 0x6f435987c90322 0x167630988d887df 0x18ac2ce83ef1959) (w 0x2cb40c689c904ee 0x1ec5df42778c3e 0x414315844d12ce 0x64444f43ef8002)) (q (w 0x7ac46587651656 0x346a2cec44d0216 0x229c44f849b0fb2 0x11341c2819112ce) (w 0x16744af86130c56 0x25042cd83ef11ce 0x89213bc00104ee 0xfbe1618675181e)))) (q (q (q (w 0x268a226c7291341 0x2b7c4cc459d8e52 0x16740f587290b36 0x2d6c00086130c56) (w 0x37a44cc475f84ee 0x1c323ecc72911d6 0x20341608dad00e6 0x2e02039c6b30622)) (q (w 0x2ad2453cc5f1722 0x1d04459cabf1462 0x292c09a861d0ece 0x1acc36388c912b2) (w 0x79c0f68995134a 0x28ca4acc07b114e 0xcac1c5807301f2 0x229c0f089590b12))) (q (q (w 0x244c4cc83ed00f6 0x18ac3ec87290b36 0x176c0de80010da2 0x1cc30f844c80e7) (w 0x43af8b4316b6 0x3ab409a407384ee 0x1672226c3350717 0x9dc00080730c26)) (q (w 0x388a039c277169e 0x18b403942778b12 0x1a2406240738002 0x3432062cb6d05fa) (w 0x3121c9c1330726 0x356a062c2df0d1a 0x2ed42f242df99ba 0x6822cec3530dba)))))) (q (q (q (q (q (w 0x2cf432a86731b66 0x1a6c63d870b1032 0x13ac1d082eb05e2 0x2c5c24e8bf31506) (w 0x12761a9825b0b3a 0x1ca4166c2cd0c3e 0x18b403980010b8a 0x1e2443840018002)) (q (w 0x1d7e2bf878880e7 0x13c220dc5ab0835 0x1cc36d47d98d32 0x6443b784d69033) (w 0x345436d88f710f2 0x4505895112fe 0x16ac68944d78d86 0xca40ca88e512b3))) (q (q (w 0x36c4a149c18d86 0x65454187850742 0x371438686550dd6 0x1e162bf89071382) (w 0xb724e0c75f10e1 0x270436d48a5914a 0x23e24e4c6c31383 0x1b0c0ca89c912b2)) (q (w 0x270449649598652 0x23e444689889393 0xe841b380db1382 0x195437581951506) (w 0x27244ac8dc50e1a 0x22362bf86c312fe 0xb743dc876d16cd 0x26424acc3910652)))) (q (q (q (w 0xd9c06d8a3f14aa 0x2a0c5b383a10eca 0x1c3432a86eb14ea 0x28540de89591b8a) (w 0xe443c2888d1276 0x342c47347858afe 0x25dc4bf81950d86 0x135e00084d70f0a)) (q (w 0x281c4dc86c31095 0x9bc194896d12a2 0x2bfc46a892910c6 0x1aa468a47858c9e) (w 0xe1472889869097 0x21e43e2884b11ee 0x2f941d086db06ce 0x24a450586a90f0a))) (q (q (w 0x19da3c2c6c312da 0x13a427b484b8912 0x345447144e98bf6 0x19dc0ca866d10c6) (w 0x22361cf86a9094e 0xd1c4318a831435 0x24ec446890a92b3 0x13a463784a712b2)) (q (w 0xd5434b86990dd2 0x1e142bf8dc50e12 0x135e00084d70c9e 0x135c0008ae71415) (w 0x223624480ac8f0b 0x27064a289c11341 0x1af43c284d70e4e 0x272626b834312fe))))) (q (q (w 0x264438c80f9025d 0x21046288a1d0c86 0xca418c82dd0f6e 0x25dc0de86b31352) (w 0x66445c464392b6 0xdc41cb82a30e33 0x1d9c321818f1202 0x256c194875f0f9a)) (w 0x191432a89a912ee 0x321c78509ae 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139102515896407),(1,1491011),(2,8120885333),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(19,15975186632399147565061),(20,792726454290980997),(26,108313439338637),(36,1026920227353051177),(37,13208400238163494363143),(38,9150409306713055330424),(52,16979255381),(57,13909984563235784138793),(80,389300641935207681905832873525591345864708),(84,586852495510515058780119662724),(86,1139541561568633005),(87,66528373153814),(91,1477234008990973969),(94,36574286111353831040671766),(96,36574359970396515539927062),(98,35667112099762399000969238),(101,12544308438262509395987),(103,995412075881840772),(109,869299743725289634),(111,116010960257179),(117,8449599696438547423365),(122,116560313417877),(123,423386197755600918),(135,10367601624420723245078),(136,65969876167093161302309371872375095300),(138,1261055728110870545),(147,117659959279767),(148,1616832403098599465),(155,4990022473165680938140083596443780),(159,841831266974935055394060419076),(160,389329884951174371177438964367626783047694),(161,972894631594926228),(162,1396180759362314271),(163,1139536614907093149),(169,4503229787095005882048728666259588),(170,139104060408019),(173,1261144246380855369),(178,1130525566757953671),(179,1139529467276435661),(180,15680196381248393347080),(191,76473007546188401682432150),(192,1117019166727536681),(209,51177630859696522518938014279056539652),(210,139101979811997),(211,105564458500160),(212,138555109081153),(213,10957829906074121445417),(226,75264118773201901591314632),(227,10773348923201055662084),(228,1013416030305058846),(236,810742502202318980),(237,1026915284316102788),(238,1026919682362613892),(239,1026919682631049348),(242,10920688690259443122183),(249,262460819745340580137078677510),(250,116011228913830),(251,49183504813245866964854251157456994308),(261,1477224663142137897),(262,846776247694762153),(263,1035923583082487942),(264,1035927981531652230),(267,1139548160047816861),(270,954875284611965077),(274,11363649245956354228265),(275,9076766458802244731039),(278,11363649248705133223965),(280,1139531664621682850),(281,1769972931565568044),(285,9076770979996205637767),(288,328795761703985188),(290,102266259734690),(300,126034501461787381667758092),(301,12617949347),(302,5132036482521614609740739795910812),(303,9335043396581027332258),(313,13209264929289064030255),(314,136354877857879),(315,1139548158973976733),(316,11437512780695877312527),(317,7261830582517509964676751480389638),(318,9335043392732535292066),(319,13208400238163494690863),(321,128452426897000134244352014),(338,564567459035597412695129890952),(343,869296994543542434),(347,43985364631560),(351,135802303979684),(358,76473745578097429324300352),(359,76169447826614099730939934),(366,169328817643556),(367,11474370266437979136041),(370,139103590645948),(378,13134644785966536564809),(379,1396149973036613654),(383,100066162040855),(384,108505151017481638055821334),(387,104465886920854),(391,1107989974220185750),(393,11437512783995016241190),(394,1279072875667939357),(395,4422080338314117699579800034803847),(396,7084410015749225414812),(399,9076770979996205965462),(400,25233924212),(401,1121518367436087446),(402,302093037177397441584142131250),(405,1139531663682060445),(409,14905446628856040955950),(412,11806208975237974171677),(417,105565196853300),(420,900826033178263568),(422,18791079953),(428,1031424932129906845),(431,1842008532686258180),(437,9076798002144061571207),(443,11363757359288130379812),(448,869299742987010207),(452,860288145685758111),(453,32988905897992),(455,105015575683230),(457,2398324450104285773832),(465,80273342496835),(469,125359158239381),(470,887298196832829572),(471,896305396087570564),(472,950348591616016516),(473,124804368744580),(482,11953868503918762827780),(483,30225949719762040749342724),(486,68010047270111171421732997),(487,1031445275377049801),(493,1026937276964864197),(494,954875284611965060),(495,1026932878649892996),(496,1026937276696404100),(497,1026937276964839556),(503,762647537981720837778584281129),(507,12027664488512367419398),(508,391858251249270815),(509,12027736550504854511622),(516,1035941177416278150),(517,1035945575462789254),(520,9076622342513583374484),(525,454911394677334047),(527,235303609483380),(530,139103590383803),(532,206716307161173),(533,17614360255194815450199064448174727207),(534,13208945173718607781929),(535,15053020595190753755202),(537,923326993851793540),(539,11363757363134139375652),(540,932334193106534532),(542,7342691439533838475398),(543,986377388634980484),(544,262463237744594295481530769412),(545,119860593524899),(550,292763115253374984),(555,126035128835749417312296977),(556,1026935627428962436),(560,139104932864213),(563,1067447680156934276),(570,9335065931624211939487),(571,76473819180408546650243222),(572,25300754487),(573,130568047225458517709733902),(576,4787215711312250152694669966196900),(577,292182261315754679271159971862),(581,9076798003793396162710),(588,9334921795542260662431),(590,626472923923397650804110696616),(591,31133566412661804285370376),(599,7969916788280344584325),(612,7261835529744121302002566739337220),(613,14757800630218742456338),(619,76473708635058690820735063),(621,855784545857036423),(622,186923151433796),(625,9335065929974743187652),(626,1535786853339668521),(628,39216871107069651019518920144064970920),(639,123157382897716),(641,1540282755446259734),(644,51682885550102),(648,999917878962077846),(651,1013428127551529110),(667,881488269858049632377609429028),(668,9076667379610442629270),(670,8523220018653901873302),(671,126035128804232467466305562),(674,138555311235258),(675,1013428127148531847),(677,1387175209710575669),(678,529891535785952985963042103442),(679,1139534415481462938),(696,959367338091946117),(701,1139548159376588957),(709,1139534415213011077),(714,136900472766504),(715,262472608284849956897687650308),(716,16913006713),(718,9335174016364457664680),(719,138553766740065),(734,8412688192242479177875),(735,68916741670855888258367620),(736,5132063714482137426949254646210680),(739,14094388899703167893566),(740,10920936392636995239944),(746,66528372760584),(750,1040432131183337631),(751,9224480049372071608498),(752,15436906723),(754,9335165015762272690344),(764,1121518367436087431),(781,15385039467770274086965),(782,14905446626656480772125),(792,206716306645045),(797,20736819208),(798,12544348983853698424900),(799,12544348975607361216585),(800,32947139744644019507281964),(801,42041865991127630989692766667590639703),(805,8621046651157975999391358970568708),(806,1639378441399271468),(814,9335119974269313196165),(815,1135037413527748780),(819,1648378493358686254),(820,47832447229983),(823,131407076245678),(826,3984960646211910934569),(834,4422080338314966267830386014953607),(835,14610298719827592028177),(839,1121531562178568277),(846,1022438075987951764),(881,65894058146376852752597022),(883,1013419880273485833),(886,138555311210682),(888,139103456428220),(889,1040432131183288470),(894,32039670540121858879045636),(904,139102985756733),(908,1117016413183082512),(922,1751936540138848260),(923,170427993604127),(924,1769950938648330244),(925,1787965337157812228),(926,1387164214124494853),(927,15384890822040441913349),(928,1823994134176776196),(929,2150158270771006118234128973406212),(930,13134604257418382303300),(931,15680038727219794739205),(932,1878069770868924493),(933,10920927390935567114248),(934,4575283464424686755886),(935,3514653),(936,14646976032994075500562),(937,3547445),(938,35666780058366323315695645),(939,9076622342513382047892),(941,3350797),(942,9334921796642577596575),(943,126039851760753409421385769),(944,3481873),(945,2515281263158786803703400460992540),(948,3449113),(950,3514649),(951,3547417),(953,3416349),(954,4683326650489069047411050351887272877389692945),(955,262470492037476332793191841836),(956,3547421),(957,3383583),(958,12101501001654058950673),(959,3514655),(960,3547423),(961,10810269458237556883522),(962,76473708684609281838088279),(963,9335083949869669654692),(964,15385724089132548268073),(968,1337604827618181168),(969,3481897),(970,3800484172986658979881),(971,3547433),(972,262472305868950137102397882384),(973,14499618272979467206722),(974,1783483730447679532),(975,1819512527466643500),(976,1842030525603495980),(977,609136019684333936175377432744),(978,14942340130748496445506),(979,32038895664264827462058000),(980,1139516820879220884),(981,9335047906772287815708),(982,126035018231867610875183154),(983,1333122117302255623),(985,2531609),(986,869299743725363377),(989,1026930671908069381),(990,11437512786193771020319),(994,3547447),(995,9335047902374241239068),(996,522465389087850515),(999,487303957693912170445851008618103142760452),(1001,3547457),(1002,15503130696),(1003,8412530547011919970436),(1004,1130524467246309572),(1005,4464575992129231691817),(1008,1540295949854367775),(1009,212949263467218831024366600196),(1012,3481929),(1013,3514697),(1015,3318109),(1016,80273342496875),(1017,14610298737421724516418),(1018,981897982156013608),(1019,1026900988382969956),(1020,900800198816596040),(1021,954843394345042004),(1022,864771401797632064),(1023,54408155911284314405404804),(1024,531476438915366934),(1026,1134987379439861884),(1027,19931512840),(1028,963850593599782998),(1030,1130507972356915350),(1032,3514709),(1034,12654988911501934084132),(1036,626464155263124778075759747113),(1038,3514711),(1040,819735405523927094),(1041,1139514621720789020),(1042,1035908187637710950),(1043,13208364209366677250121),(1044,1008886589873487968),(1045,1117002668415320073),(1047,65894390187793823386845316),(1049,810728206269186100),(1051,657604719426961424),(1052,869298644079460514),(1054,11437445230550093045801),(1055,309521885785527021147976441885),(1056,3481957),(1059,116558702747783),(1061,1062972121566273712),(1062,3481959),(1067,269902968788186869195566759980),(1069,274854729019115366590001463342),(1071,1139531116745236680),(1072,13208332683068297371689),(1073,1139516821281816738),(1074,124826092412252981700476978),(1075,13134536697925339521029),(1076,13134568224770857803817),(1077,76472860084835697019748486),(1078,11437512780696078639145),(1081,11364333886019655467061),(1085,1108003169030824099),(1086,1117012568181407864),(1087,3416445),(1088,545000430124834866),(1089,139101979844796),(1091,15237560108917197619262),(1092,125358553636981),(1094,9335056918377039110317),(1098,13208332681418425950249),(1100,869295345141858454),(1101,484581366350121286672230124211884259655716),(1106,196266852524068),(1107,255046176679795866753950859272),(1113,15385107030560777609221),(1115,846776247426293908),(1119,13208400238163494690854),(1120,1139532212699037724),(1125,15237433991081509568534),(1126,8052963399303364416785811996065796),(1135,3088392),(1136,206716307021879),(1142,981901280825409620),(1143,711649014467035166),(1151,1333105625097642020),(1154,9335043399330745999522),(1156,9187491976835109216406),(1158,25233924149),(1160,1139534415213011092),(1162,1697907642758242340),(1164,5132063705111855466241660082118679),(1165,7969961830873688367239),(1167,968374537145360519),(1169,7969952817076222886035),(1171,1139548159779242141),(1173,1540278906820018231),(1175,1013430876867518665),(1177,1878047778421571637),(1179,9150598493085333971064),(1180,9334921796642577686697),(1182,15237506057473788264470),(1188,138553766912117),(1196,76473265890690621108625570),(1201,51177630859696522518938014278855401478),(1202,1013431976714764495),(1209,1139536614571647133),(1210,1643850149081956356),(1214,1040435979809603750),(1215,125356406153333),(1223,17613609726801645310645872814238875652),(1227,389300641935232441916208542080267184160785),(1235,3468379737511575330847),(1239,11400610314489684574244),(1241,968391031363502228),(1243,103366241173637),(1245,1026924081684324520),(1247,3991994022093203357795497823711395735712972804),(1248,344403642885939176440312271118806664347701),(1249,1697904892972613687),(1250,135252682399907),(1251,154487558414404),(1252,626472621691893189407295873111),(1254,1116972980930379896),(1256,50583239688200),(1263,1842020080779714564),(1271,139104060407869),(1278,1819512527936544812),(1284,1139540463197888669),(1289,484582695882360645701408225311820884754481),(1293,1062963875161702575),(1297,15975402840918275301417),(1299,153937466695687),(1301,12618036868861838114889),(1302,9076662876011016405140),(1303,9150431835156351197269),(1304,3416421),(1305,423386198426435592),(1306,436896997308620808),(1307,1139528917520589001),(1308,1387155418501275701),(1309,3383639),(1310,886458764233247921232484286486),(1311,3383607),(1312,2547993),(1313,531458844581601302),(1314,18791194679),(1315,436895897662758920),(1316,229254349103172),(1317,64877494984723),(1318,1878060425019826217),(1319,454892702778335254),(1320,626472621396434502863808798761),(1321,9335115471769868869780),(1323,33249260510085932839911446),(1324,3383679),(1325,7969952822025367224453),(1326,7969952822025367494789),(1327,11363577191111095369757),(1328,1387154319325175837),(1329,14093843957549575594046),(1330,1067479017848799284),(1331,3726683702387559399460),(1332,7859209291242790887558),(1333,139104798736604),(1334,1135030814108516382),(1335,1134975282261262366),(1336,13208400242012121243718),(1337,414377900465627158),(1338,1116958684728524830),(1339,11437512784544503603231),(1340,135802303979668),(1341,1139529467276009619),(1342,35062649189963331959029782),(1343,869294790083797015),(1344,2548021),(1345,106115355779234),(1346,3416405),(1347,28412966863738020437475350),(1348,968378385771675798),(1349,1040449725718405270),(1350,557139516457718226752334266516),(1351,8302007727800893153481),(1352,9335043348743948935176),(1353,2629943),(1354,2416911),(1355,1387155418165714980),(1356,139104060145843),(1357,16711876823),(1358,972887478728573000),(1359,1387137825308483613),(1360,16711876791),(1361,138555109081185),(1362,103366241001619),(1363,117110606307475),(1364,106115624304809),(1365,1139548159443738805),(1366,287234733837994499554108940329),(1367,3088693),(1368,1013430876867567764),(1369,51177630859707100841252100214666346500),(1370,107605761662524488644206597),(1371,1139548159443640477),(1372,136905708200149),(1373,9335025395928627650708),(1374,139100368904339),(1375,3416373),(1376,139102986543292),(1377,139101979771037),(1378,1265575270992486450),(1379,139102919237789),(1380,31133566511758590756855849),(1381,13208364209366475923529),(1382,2924885),(1383,3813588059840100946233873277528458817108623364),(1384,1139511323186667653),(1385,855784546259771542),(1386,3136315825087020679204),(1387,9076770979995400429718),(1388,139102986403949),(1389,47189744013587044282383003897085272081),(1390,3383655),(1392,136354475212865),(1393,9335065933273479381197),(1394,13134545706772720951337),(1395,123158188204128),(1396,1139548159779184797),(1397,131407076188334),(1398,968374537145335958),(1399,118208439959606),(1400,1396151622304153638),(1401,163281503690788),(1402,1387172462475051061),(1403,76472380379407893694480530),(1404,2924552),(1405,1139514621721690274),(1406,11363716799950899028004),(1407,1139540462392582301),(1408,100617461989524),(1410,1535771458297954312),(1411,11437512784544503603238),(1412,9335079445719279796381),(1413,824258248550875200),(1414,10920927384338698674214),(1415,16711868629),(1416,1531287651624853572),(1417,9335160511064878760114),(1418,3726634162791054237737),(1419,139102516584605),(1420,8412616123095850721344),(1421,881479806750249132256358195236),(1422,5050889512643931194787782383173788),(1423,1130524467044843668),(1424,2793480),(1425,8117540287062857785477),(1426,106115489980583),(1427,1531287651155091507),(1428,102770058384061024948363300),(1429,153934379532305),(1431,1477220814650114089),(1432,8412616116498780954676),(1433,8412616117598292582454),(1434,103366375415972),(1435,9335079442971306139816),(1436,1031427681043259565),(1438,9335178503470605254818),(1439,2531336),(1440,2924873),(1442,1013429776953188487),(1443,103366375415941),(1444,99517749108884),(1445,1387155418031472676),(1446,3691421727),(1448,2695449),(1449,2695176),(1450,1481748054784229444),(1451,92368641007625),(1452,11437445230550092947487),(1453,105564391350312),(1454,84633957971500629250875414),(1455,1265575272670445636),(1456,67706967156864588527878172),(1457,436889300592893960),(1458,10367601642015057035286),(1460,1013419880273739806),(1461,9076653868810755031091),(1463,138551351017569),(1464,1950105371452784676),(1465,522468140014780438),(1466,4280059003001081348104),(1467,9335065932723455115348),(1468,153935319212039),(1469,4464643537327549284405),(1470,116561118240852),(1471,138552692973652),(1472,10920927384338228887560),(1474,360328107061854216),(1475,981897982156111924),(1476,968391031363379333),(1477,10920927395334150496294),(1479,1121500773102297223),(1481,9076811516241478590614),(1482,7084252354570109820981),(1483,1396180210076278806),(1484,9335083949870810767524),(1485,972895731307806868),(1486,1013416031110463518),(1487,2150190453584585897409895756611588),(1488,2433032),(1489,1333105625097642022),(1490,9335169515514951745656),(1491,136904298799287),(1492,1540295949585793043),(1493,1540287703248609311),(1494,626473529124141192270933729400),(1495,869294790083526686),(1496,16912769145),(1497,9224480048822248685746),(1499,954848893044170884),(1500,16711950551),(1501,139100369068205),(1502,3800421137436624732168),(1503,3800421132486003834888),(1504,26391030824977),(1506,2150128559605231334346751075393563),(1507,8302003217603390636168),(1508,711647910860931081),(1509,3137895),(1510,1117016415599001628),(1511,136905708282069),(1512,105565935476894),(1513,117658348609669),(1514,74357239914028594649227462),(1515,1013428127954141332),(1516,9076811514592278274246),(1517,972895730301067411),(1518,13135613059885548773412),(1519,9150553435095270719608),(1520,9076811512392852226198),(1521,107598678045244538014998533),(1522,9335083931727190958242),(1523,109960826789897),(1524,9335043411976606294217),(1525,869298644079460476),(1526,1139531664957284500),(1527,102767107283366575700852800),(1528,107598678045244541303857188),(1529,9335079442970970595496),(1530,136903425425480),(1531,1107994922022486151),(1532,74960337616136971368841336),(1533,287234733838021514553998213128),(1534,33551491928950896100589612),(1535,74961702720203633743077461),(1536,1035941177416278183),(1537,1387172460931538997),(1538,13208620922792378687586),(1539,981897982156128310),(1540,3726625146243467362312),(1541,1860050971695439894),(1542,10478165015064549253149),(1544,1135026966690889852),(1545,1135024764445753439),(1546,1107986125592780823),(1547,16711999704),(1548,262470492295739760873408970758),(1549,130849199235121),(1550,138552827191382),(1551,9298172442926567202940),(1552,74357239941053491283902614),(1553,4989943235028163120981304092057673),(1554,103366240837765),(1555,138552693170293),(1556,139105000005820),(1557,138552827387990),(1558,138551887863880),(1559,138553766912100),(1560,138553901129830),(1561,138550679904310),(1562,1139540460714762404),(1563,123158792011872),(1564,8302021240249378193558),(1565,1040432131183132807),(1566,1035947774888738918),(1567,954849988797194324),(1568,106109314777116),(1569,136352327770232),(1570,1031423832416747653),(1571,12148039828),(1572,3726683693039764258852),(1573,1108016912255041711),(1574,1107986125795221654),(1575,18790817809),(1576,13134604257418516668452),(1577,138551350992960),(1578,13208400242012121243686),(1579,1040435979809603759),(1580,1139536614974324900),(1581,74961259836229473207877752),(1582,13208413748962578186278),(1583,13208332683068834390054),(1584,7261830582517509964676751480389655),(1585,886434589627921210525738639456),(1586,1387164214124494889),(1587,30239120154632),(1588,76472712483857113344655505),(1589,9335065929974743187604),(1590,138550545686580),(1591,1031444175731146949),(1592,1135011022027219100),(1593,9335092953769517047965),(1594,1130533264211607716),(1595,9335115476717939490980),(1596,9298185943824139460677),(1597,125355601207437),(1598,7221164288196992549327560182767657),(1599,1387175209375014948),(1600,138551350796352),(1601,9261373529272213880982),(1602,1396198901773951014),(1603,22542538801160),(1604,8191327264457543311495),(1605,206716307161141),(1606,18790932499),(1607,1121517267924459668),(1608,2941209),(1609,9076667379610442522774),(1610,13134604254669603110948),(1611,8523265057398753345686),(1612,968380035039142047),(1613,74961333785352945877303326),(1614,1013431976714764369),(1615,139102516781244),(1616,5132014198391834056808925222207620),(1617,1788082988123496479),(1618,4280059002999739441183),(1621,1400675013006606377),(1623,1860038328989499447),(1624,139104999669933),(1625,9335025395928627847325),(1626,9335025395928628043977),(1627,8117540287063797440645),(1628,9150589481488032718968),(1629,102266461036706),(1630,981897982156210240),(1631,609133602681357536392912289938),(1632,12101519022650443767849),(1633,16711868617),(1634,1013430876934635615),(1635,153933708328967),(1636,9076798002144061571143),(1637,153936527171606),(1638,11437512784544503578655),(1639,990910129817329812),(1640,9150553421901131186296),(1641,1139548159443837125),(1642,981902380201853007),(1643,37480722203628425615786028),(1644,18791194655),(1647,963857187447693335),(1648,1639378441399271473),(1649,1071986468653228208),(1650,9076798001594171465878),(1651,544968543952085014),(1652,1139542110049312935),(1653,13208400238161615544358),(1654,9298127387684947132540),(1655,1116998821131255824),(1656,1031442526463664276),(1658,25300221960),(1660,18790817797),(1661,544994935452770340),(1662,545000433882677256),(1663,116010624778388),(1664,13134604257418516668484),(1665,9334903780586948034588),(1666,1139516820879220900),(1667,1513259508011958288),(1668,37480722217145821701881900),(1669,545000433883209759),(1670,279253416017051656),(1671,139102986404019),(1672,9335043399330074755220),(1674,66528238821407),(1675,13208413748962577801223),(1676,990910129817288852),(1677,1477224663142154281),(1678,108312969494662),(1679,18791079977),(1680,1067478469435760772),(1681,74357461157846294518423702),(1682,9335165015761937146024),(1683,1026940575633997924),(1684,1333121018260430853),(1685,13208413752811003355174),(1686,968378385771700374),(1687,76170185763930494244798588),(1688,1265537886321950728),(1689,26391030824968),(1690,76473671809139382561579140),(1691,74356870862035935812698271),(1692,1603345246199783492),(1694,197370458325108),(1695,12027664488512367419431),(1696,12064648055249806393410),(1698,981902380337037398),(1699,869298094457880751),(1700,869298094457880735),(1701,614085362838499057492575682680),(1702,7969961829224622252167),(1703,108203214751035348977262599),(1704,1531279404348096585),(1705,139101979713693),(1706,9335169515514481582200),(1707,614083549412826601206813065336),(1708,16644571233),(1710,93696104915636158038458375),(1711,74357719596934553157623974),(1712,12101519016052702380037),(1713,421967749342159459622661963987299036446724),(1714,287233222680611878381157646344),(1715,959372835784401053),(1716,1261144248528338985),(1717,13208400238163494838351),(1718,74960521975457778678505545),(1720,9076653868811560542377),(1721,1531279404817883141),(1722,7859218307238809895077),(1723,136347495743560),(1725,138549740380200),(1726,136350716665896),(1727,1139548159779528892),(1728,139105000005852),(1729,138549739921448),(1730,1121520013548372008),(1731,12101519022649973981192),(1732,13135149197371340767300),(1733,123156577591336),(1734,4990042280206309504225034221305990),(1735,108313439436965),(1736,153937466810376),(1737,9076770979996407218326),(1738,123152013983816),(1739,125359358943332),(1741,1026907583170732119),(1742,1531279404817883209),(1743,1139534415213011140),(1745,1117016415599001630),(1747,37480722203628425615786021),(1748,465525886210949823445525536671426889138180),(1750,139104060407987),(1752,129754184147025),(1754,1121514515990216744),(1755,12618104424505516113942),(1756,4280068014048962846742),(1757,180875837481028),(1758,869295345544487036),(1759,3800484189481279758372),(1760,8449622216635707965641),(1761,136904298897591),(1762,1139540463198052540),(1763,7261830582517509978187550362501126),(1764,1031423832416821381),(1765,139102986346669),(1766,107606942254149056225517636),(1767,8302025743849005637833),(1768,1013431976714739913),(1769,1139541011276013700),(1770,3088695),(1772,66528373276694),(1773,990910679573217413),(1774,12618104422856248672275),(1775,153936527015953),(1776,50583239688214),(1777,436895897662758934),(1778,76473782453540939986329746),(1780,3800466176181677662239),(1781,9187586557375355191496),(1782,887312492832915590),(1783,1139548159443738797),(1784,1117016413183123576),(1785,31133566520765789206003734),(1787,36573806527536961952342057),(1788,138551887667272),(1789,1531277205324726301),(1790,226507516461172),(1791,138553900974177),(1792,8117540287063193264261),(1793,1013431976714756297),(1794,1387212596864000050),(1795,93096623288848604392235058),(1796,564567156693471053444235296900),(1797,117659958976631),(1798,138553498476640),(1799,110025384225213620800815172),(1800,981897982155816976),(1803,136350784225380),(1804,83021249036404),(1805,8523368657784919343254),(1806,999917878961578119),(1808,1139540462862344349),(1811,7121289989798959087778),(1812,153937466613768),(1814,8412679160296561352741),(1815,886400735240481584871197155366),(1817,9334921796642577653922),(1818,1116998818513813534),(1820,1008926177124515936),(1821,262470492037476332790507159556),(1822,1022632168554671294810721402902),(1824,999917878961954963),(1825,76473265962750964663812252),(1827,900819993113116744),(1828,66524480446514),(1829,864795044384989340),(1830,900802948266795140),(1831,8117526774614708363397),(1832,1396163717401862197),(1833,188022327492639),(1835,107599010154193512626364484),(1836,10920927384338698674184),(1837,1860038328989442086),(1840,13134604253569890099245),(1841,2150190453584401461496005454520324),(1842,3800308532600386011144),(1843,4612208482718910226454),(1844,1040435979809603753),(1845,545000433883209783),(1847,10920936392637465042952),(1848,74357424264358147099312296),(1849,76471679394125893476884642),(1850,74356280534697629862477956),(1851,423386198426509320),(1852,11437481277489053745174),(1853,9297983259302731743356),(1854,102762974766786574360920101),(1856,136354475253880),(1857,126456051982423),(1858,15033958525),(1859,9335169517714511872120),(1860,1387199400644091954),(1861,5839167519),(1862,11364333886018044010549),(1863,1117016413317300240),(1864,27917885457),(1865,3136275292690844131345),(1868,1116998820997038176),(1869,76473302716614328085455010),(1870,76472675527315821960700066),(1871,981897982156275784),(1873,9187487472685860585655),(1875,136904230879328),(1877,76472970819352132979171496),(1879,1139547607807819828),(1880,136901277843508),(1881,136354810757222),(1883,3800421137436624887830),(1884,76473007568706399819309218)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2676430 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa6433b866b0c65 0x256c4f0807b0446 0x28642938bac9433 0x1c24374887d0962) (w 0x5ac5294a558afe 0x29542538a190a4e 0x6f449d8361048a 0x1e3c2bf87090dd6)) (q (w 0x256c4bb8a150ebe 0x56e0ad89e094a7 0x12d46e8888d1759 0x1d9c529815b0a4e) (w 0x28544bb895b0ebe 0x2854321857f0e12 0x190e3c284d71392 0x25fc39389c112c1))) (q (q (w 0x18544208536911b 0xcd416e815b0f6e 0x14de4ad81bd0d66 0x27064f0807b1c51) (w 0x4140cc8b2b1171 0x14dc46e818f1202 0x26a43af895b0ece 0x22344ad8977142a)) (q (w 0x190c6e286c30c8a 0x2cba29bc78509ae 0x1d4c3f58873076a 0xfb436d887910ee) (w 0x25144d189990d52 0x3704305872712c2 0x190e2bf8d810d32 0x26441cb8a931079)))) (q (q (q (w 0xa1c480830906e2 0x19dc0c78299050a 0x914637866d094e 0x24ec194836109d2) (w 0xa164d4897712b6 0x1ec20c8b5102b5 0xa141308c77076a 0x256c50e89e107da)) (q (w 0x1bac3748dc10c86 0x1b0c34886970d32 0x3604172860b1b5a 0x1e142bf85370c9e) (w 0x7ac62f426189ae 0x318c3898df6850b 0xa1e4c38951140a 0xb4468289b703b5))) (q (q (w 0x18544eb44d786a6 0xa1c085813300f6 0x336447b4287930e 0x2b7414389290eba) (w 0x1b6c43c886f0ede 0x280c35286bd12a2 0x282c1308727133e 0xfb45c242878002)) (q (w 0x42c305848f140a 0x351c33689870cee 0x12040e98929048a 0x1ba42c38e3900f6) (w 0x109417286970d36 0xd4c6ca8c2917ca 0x2b9c32785e31252 0x45058951050e))))) (q (q (q (q (w 0xdec05e428784c2 0x2cda05ec1130b56 0x65447744e98afe 0x5400780190a6f) (w 0x1d762d588008c87 0x13a614384e904c1 0x62e05985b70315 0x42c3afc6bd1bb1)) (q (w 0x25ec400c6a50f0b 0x3624384488d8e4e 0x1b5430486970bb2 0xf944d182070cd6) (w 0xed44cc8b2f07da 0x15fc63584f70a4e 0x123405988ea9393 0x141c2c985ab07ca))) (q (q (w 0xe240c545078a0a 0x141c07c810511d6 0x194c65e84a70cda 0x12f426780df0e12) (w 0x8fc489857f0d32 0x46c1c483068a0f 0x342c3fe88eb040a 0x141c4e480e701de)) (q (w 0x28c451d87eb111a 0x1b6c438886f10ee 0x244c4d0827d0d4a 0x2c5c35e8727128a) (w 0x984143857f1b96 0x85444d450789d2 0x168c1cb868b0592 0xbec17b8b970b52)))) (q (q (q (w 0x28c451f8caf0fa2 0x4bc3b387650eda 0x30a2d4c36d0216 0x2236156807f0156) (w 0xd465a8937033e 0xd625a857f09e2 0x26445f983290b51 0x9bc50a895b1396)) (q (w 0x15fc6e5893b04fa 0x1e722d4c9a90d86 0x5ec466874b0276 0x1dac3bd8a3b0f26) (w 0xdc408289c10eca 0x1ec51089cb0b56 0xda456749c993c2 0x22e415183970e2e))) (q (q (w 0x1e4c3e881930e96 0x1d943b5876d1476 0x1ec51089cb0266 0x85433e8b1a94a7) (w 0x27f438983971456 0x2b743a58c5f104e 0x1f4c3cb8a311476 0x2cbc3f687e70fca)) (q (w 0x14f43a08a1d07da 0x294c07c80ff0212 0xbc419489c91202 0x272c1ef801d0076) (w 0xb444d4826f1442 0x278403d8a15076a 0x1e4c50c421592b6 0x27044e4876b037e)))))) (q (q (q (q (q (w 0x1f4e50a895b04de 0x2404026853d0c65 0x194c25883d50fa6 0x31ac27b8527042a) (w 0x24ec13e8b1711ba 0x26a4361857f1b96 0x13a428385a905a2 0x1d7210ac261050e)) (q (w 0x1f9648087d3820a 0x123408d85dd0815 0xe240598dd10316 0x1b0c27d87e5126e) (w 0x12f427485a905a2 0x129c11f8b1701be 0x1c24329887d0cda 0x9f410a84cf0d32))) (q (q (w 0x15fc6e585071276 0x17b206fc261050e 0x272408dc1bf077e 0xd46e8421593c2) (w 0x85201ac57f0a4e 0x4143ae867d0d12 0xe240268306842b 0x28c410a404d9276)) (q (w 0x8564ad815b0ece 0x1fc3848653062d 0x67c34c84cf055a 0x240410a84b5006a) (w 0x3bc4e68205009a 0x1b0c2d480df01ce 0x26a446e827d04de 0x13a4283893b142a)))) (q (q (q (w 0xa1c2bf8dcb162e 0x363c176403584c2 0x67a026c69909ee 0x175c33b85b7055a) (w 0x32f427684a70cda 0x1341738b9918ee 0x2c5c393891304fa 0x1a5c3278dad1b96)) (q (w 0x360417283530dd2 0xa1c2bf8261006a 0x28741da816881bf 0x56c3058c770ed6) (w 0x278403d804d05ce 0x1a646e080df12b6 0x193c6c082e51b5a 0xa1c2bf8dcb006a))) (q (q (w 0x218c118403584c2 0x36c70c8ad2809b 0x280c3528801130e 0x1af4494804d046a) (w 0x305462f40df9416 0xfb451d8add0a06 0x34ac38a8e5082b7 0x7f40fc8a05130e)) (q (w 0xe1c059829703c2 0x261a0b4c2b90cda 0x5a443187851a92 0x21bc47b87c515ba) (w 0x25b46458d1510f2 0x280c35286bd1252 0xae42c385791c72 0x2f44c341698002))))) (q (q (q (q (w 0x126455488f71ce6 0xd406f816906a6 0x282c50186a51252 0x45058ae70002) (w 0x15e42c38e3881bf 0xd431180de82d3 0x15fc3748e0681bf 0x194c2588676842b)) (q (w 0x85615c82150c86 0x15fc37486710e11 0x194c7028dc48463 0x1d4c10a82310c86) (w 0x2f4161863110f2 0x2f45ce421592fe 0x8564bf82150463 0x1ffa130cd15175d))) (q (q (w 0x2b4c3178bd31c9a 0x6540ce80db03f2 0x982143c2350572 0x134143897f042a) (w 0x37c00084fb0afe 0x1a9405e4215806a 0x194c6938c070c86 0x2aac6e28d470dd2)) (q (w 0x13415c821506a6 0x85601a80df0afe 0x1a244788acb11f5 0x78414b85050166) (w 0xbf41b387170e2a 0x1f1451d8add1ca2 0xb0c43c886f0216 0x1af411880bd0c62)))) (q (q (q (w 0x19b415c86170c5e 0x2eba118c57f009a 0x322c4378a3b1756 0x8c44af89811316) (w 0x427d897f050e 0x13431786170d7a 0x1a946cd42318afe 0x1af40858dd90a12)) (q (w 0x176c40a8baa84c3 0x26044c588e90d4a 0x17c1f282611312 0xba421c81b50452) (w 0x1a6c14880e701de 0x351c5f68b25024e 0xd4c24c8aab1552 0x18bc32286170462))) (q (q (w 0x854253866d0cee 0xae42bf84fb009a 0x238a02fc0df006a 0x2a2093c0bd032a) (w 0x18bc13b870901e2 0x15fc43d86910d26 0x243a054c00d002e 0x24b435280a9024e)) (q (w 0xd4c17440a989f6 0x17c05481ad0362 0x269a02fc0df006a 0x19a453a40a98b56) (w 0xa1c4c889770722 0x13ec49d857f009a 0x287451d8baa824f 0x1dc09686170eca))))))) (q (q (q (q (q (q (w 0x351c17f88b913c2 0x12642e0862f1c6a 0x24ec026812706a6 0xd400082b900be) (w 0x3da02fc0df0afe 0x3822093c329020a 0x8560a6800b01ce 0x23ac114cbab034d)) (q (w 0x5841b042318b62 0x19541188551063a 0x1ba426787090e1a 0x322c4378a3b0afe) (w 0x58635e899912c2 0x185c33088271345 0x1c243758cbb0cee 0x58465e86530962))) (q (q (w 0x2664645886f15ba 0x268448986bd0afe 0x49c475416192c2 0x15fc37484750e1a) (w 0x49c5f48cbc824f 0x149c25a8dd10b26 0x49e2bf896102c2 0x8ac0308bbf034d)) (q (w 0x7e41ef84f705ce 0x41405e897b0ae2 0x5864d089990d4a 0x15c41c484db0ff9) (w 0x15440a4880112f6 0x1c340b088eb0b62 0xaa421a86e9099e 0x15fc6e5891304fa)))) (q (q (q (w 0x34f441341499342 0x19dc30b86611346 0x52465e86530962 0x268435286bd1332) (w 0x372c489827d0552 0x1c9c317857f024e 0x1234342840a824f 0x15fc6ed8ca08293)) (q (w 0x21bc51d822882c3 0x228a0d3c6bd1916 0x69c4758193069a 0x258464588790ede) (w 0x38ea0d3c9990d7a 0xee4023813d0272 0x17a40be817b077e 0x295c3c08a310e2a))) (q (q (w 0x41440f88171be6 0xfb42ed85ab1756 0x25ec4e186da8453 0x7ec14b83670712) (w 0x16dc059848d0816 0x268c1f6822911d6 0x19b433b86450c2e 0x372c13e88c90552)) (q (w 0x13ec4cc81a7162e 0x129c23586bd0afe 0x1a944ca89a51226 0x18bc09387271342) (w 0x170c2e7885e824f 0x20344c841a789f6 0xa3c52b80f90216 0x19bc2ed83ed0526))))) (q (q (q (q (w 0x19dc3308617143a 0x12c438486eb1976 0x164c0d389370ca6 0x278450a893b0afe) (w 0x98630b8a1c8463 0x22e403b8a3307da 0x4143aa88dd0332 0x19541b042e78b56)) (q (w 0x1544384870d063a 0xe1e2bf86e9099e 0x91405686170cdd 0x37143848e4b0dd6) (w 0xe1c43e86530962 0x24040c7893b0afe 0x26a44bb823105ce 0x295a056c6c313c2))) (q (q (w 0x69c06f423187da 0x42c48c8990834f 0x28742ed83ed14ae 0x371433b86170cc2) (w 0x69c49b86530962 0xaa44f08a150b26 0x2b46e5893b04fa 0x37c2bf805f024e)) (q (w 0x8542a841a7806a 0x85643e86e9099e 0x198450e85db0461 0x194c25886770c2e) (w 0x24042d58105042a 0x8fc58b89e1142a 0x372c49d827d0552 0xdb468642158afe)))) (q (q (q (w 0x7840fc89910216 0x61445c829700ee 0x27840c1c1930306 0x372c49d827d0552) (w 0x133c2a887090ce2 0x2620c2c57f0dd2 0x10641da84691c9e 0x2b2c03b884f0fd6)) (q (w 0x287445c85db07da 0x185c34c86610326 0x194c25887090cee 0x69c10a818510fa) (w 0x2c5c6e5827d0552 0x24ec2bf89e1015a 0x37c09389a9142a 0xd4317805f006a))) (q (q (w 0x28ac3898a70815b 0x2984130818587da 0x1d9455f8a3b15ba 0x237445c834d0ece) (w 0xb9c480818f0326 0x26a450a89770d86 0x37c02f812713c2 0x2a5413d41a7806a)) (q (w 0x1ef40be8047014e 0x1f143c0884d0172 0x19fc40f881b033e 0x4141148bab1be6) (w 0x164c2db890106e2 0x11ac51089cb0426 0x176c13a89a911ba 0x11e30b8a1d07da)))))) (q (q (q (q (q (w 0x10ec21880b10291 0x1d94389893c814f 0x42c058c1331466 0x16c0c583891322) (w 0x2cc0c1848d0816 0x29c45c819f00ee 0x191450e83ed008e 0xaa433686770c2e)) (q (w 0x2c5c6e5827d04de 0x15fc27d89e1034e 0x49c4d48a151276 0x2b4253805f006a) (w 0x188c01a862f01be 0x42c0624035806a 0x11a02dc1eb008f 0xba2023c1eb07da))) (q (q (w 0xd4c55581d10d36 0x29e06880f080bf 0x2b629384ab0bad 0x2544059c07b1521) (w 0x18b4501849d12da 0x44eb8001006a 0x32bc3b28e28818b 0x49e0f58ea681bf)) (q (w 0x2544085807b0726 0x18b4000899f006a 0x44eb8035018a 0x8943468184818b) (w 0x20ec3a98a3b15ba 0x1c3463e8329108a 0x1acc36180010e12 0xa646d841498bb6)))) (q (q (q (w 0x21241118d1b104e 0x1c0c3c4878f0fce 0x60e1f681bd00f6 0x2b740c2868d18c9) (w 0x211441d87531476 0x5240c1870f18fa 0x1acc36180010bb6 0x25444eb896d1d4e)) (q (w 0x401a8a030c5a 0x3e41f680b08293 0x9f43098c4d140a 0x254403d81491b96) (w 0x3144c3862d0da2 0x44eb8929006a 0x42c0938d0c818b 0x403d803506da))) (q (q (w 0x1d9c4598738824f 0x1f24453813503da 0x25b450286b3037a 0x2544166861300f6) (w 0x1bbc39988930c5a 0x280c4dc80350db2 0x18b44a841498002 0x49e0008035024e)) (q (w 0x1a820c1c1bd0899 0x139c2f082eb0e0a 0x2a84168861309d6 0x254403d818312da) (w 0x49c4c3862d0da2 0x235450180350292 0x275c06280010b12 0x187c01a40018002))))) (q (q (q (q (w 0x1b1c02d40018002 0xd4315800080b7 0x31634c84e28003 0x312093c66f0ced) (w 0x15fc6e2870d0be6 0x9740aa84e2818b 0xec20a4c57f18de 0x1a6410b80150886)) (q (w 0x5242718a7b01d6 0x2075c57f18de 0xfba000c03508c2 0x25a414288510ea6) (w 0x1b342f2898313d6 0x27c44f486910da2 0xd60008069129a 0xd44f884fb1bd5))) (q (q (w 0x44e989e70e4a 0x44f38b7d00d2 0x1c944f8862d00d2 0xd6000806913ce) (w 0x2f40a4c19511e5 0x468a89f0817b 0x1a4000814900d2 0x27c401a81559112)) (q (w 0x2f20c2c00100d2 0x1c9c4cd40bd80d2 0x1a44f881850317 0x1b2c02341858002) (w 0x7b630989ea834f 0x1a400081a71299 0x37e2d580de842b 0x7b210bcdcb04f9)))) (q (q (q (w 0x1a40c289d3042a 0x106c47942158002 0x25a40348001032a 0x27a44a68aa11d56) (w 0x61401a82151306 0x39da112c0690002 0x63c47942298b56 0x60c46883ed0452)) (q (w 0x266c4a6823180f6 0x27a44e98035044a 0x6140f680690002 0x2c2112c0690002) (w 0xfb457d8c4d01f2 0x2c2430989eb163a 0x1b4403d822512d2 0x24844a682151306))) (q (q (w 0xd4034800113a6 0xd60c2862d030a 0x1c944f880b18c3e 0x616034800113ce) (w 0x25344e986bd008d 0x522023c00100d2 0x1a40c286a91a2a 0x3440bf42158002)) (q (w 0x25a41a987a915ee 0x27ac0238983042a 0x24843278a090c16 0x44f88185006a) (w 0x44f8818b00d2 0x129c4ac404780d2 0x11e058804682ff 0xd602386230069)))))))) (q (q (q (q (q (q (q (w 0x1a4000872513cd 0x11c5fa89f0808f 0x40348035081a 0x444480bd008f) (w 0x2f631589f08163 0x403480350162 0x6160ce88aa8163 0x260c5d3815513e1)) (q (w 0x1a401a80470162 0x62c01a86210002 0xd405e80690002 0x912000c0690002) (w 0xea42804035855a 0x208c6814047874e 0x2f6104897c8163 0x242a0aac7d90e19))) (q (q (w 0x434088421584b6 0x1bc4ef410d919a 0x89613382448223 0x2f8a12dc61d05c1) (w 0x2cba12ec1350386 0x7244a2426187da 0x149c2bf8be884cf 0x9f601981d884f7)) (q (w 0x35c2142c3b518ed 0x1a7c34988630736 0x1294256800e859b 0xe1e0388d6085cf) (w 0x140a1c9c4c71bb9 0x85a1d3c93d0e36 0x17ea11fc243047e 0x1cfa1d4c1d707b2)))) (q (q (q (w 0x70c1df808d00da 0x31243468a6680db 0x31120e1c1bd0776 0x643f843b981de) (w 0x143a1f7c015001e 0x236a205c4cd0a36 0x2dc6fd88b5032e 0x34e442187eb1022)) (q (w 0x27744f686b10776 0x187c3158b0f1422 0x2ee45038729134a 0xeec57c8d388837) (w 0x1a940ce88b500ee 0x1266625867688eb 0x1340b38dad0556 0x367c2bf81611a42))) (q (q (w 0x27b4266851b0b16 0x1b5c49a85e308ea 0x5fc637416793ba 0x146c6cf885f018a) (w 0x237c36d40c58c9e 0x27b424ec6a708eb 0x1dc0b38a11018a 0x277449a819d116a)) (q (w 0x218c1cf8498818b 0xfbc329870f1b5a 0x24d42d985cd0b5e 0x386428b41678dae) (w 0x160c4f683ef0d4e 0x59c2eb857f0aee 0x281c06284b50a42 0x1c9c3928a25134a))))) (q (q (q (q (w 0x106c51086b90e3e 0x59e1dd8d38818b 0x3164c680c513f5 0x279a1f7caf509bd) (w 0x263a20dc9f30e42 0x115404944c783c6 0x11bc344850088ab 0x1b140a2446f9ad6)) (q (w 0x15dc3398708828b 0x136e2bb85d70dd2 0x532274c07708e9 0x40c6ec44ed8486) (w 0x140e393899c8a03 0x2792283c6b908e9 0x44ce45098002 0xd5c0c545a98e4e))) (q (q (w 0x62e37485770e1a 0x62c28d82770b51 0x34820c5c4db0dd2 0x2c06984f71b02) (w 0x1c3418e8709029a 0x16de6c089f6829b 0x9a41b081950299 0x1c343848551063a)) (q (w 0x1ba44f28527099e 0x40c584db0aee 0x53455585a8829b 0x6120a6c5770dd2) (w 0x1aa435c847500ee 0x1c9c4cd8aab12d2 0x534290851b13a6 0x53626d85770dd2)))) (q (q (q (w 0x6165988dcd12dd 0x1a8218ec07508e9 0x227a1b0c1b10366 0x13b22d4c077033a) (w 0x1ba46f244ed802e 0x36c69182448b83 0x179635c831c8bbb 0x14642048def0bb9)) (q (w 0x4406c814b01ba 0x6540cd84ed0b82 0x1b5c2a785770876 0x136c29084d30dd2) (w 0xd5438740d98b5e 0x1a44b540dd8caa 0x17d40ef414b92d2 0xa1c431454f8456))) (q (q (w 0x1ba42bb8aab0e1a 0x20409245c181b2 0xc245e982d90a9e 0xe7c43181f915a6) (w 0x1c3438483550736 0xb0456240819556 0x81c07c83090256 0x1aec23a4125992e)) (q (w 0x1aa403a812513f2 0x25ac45689ff129e 0x2045d3819d1556 0xd5419480d9032a) (w 0x15dc38688630736 0xc72040c0010dd2 0x22b44ff894f0d52 0x1adc2e0800112d6)))))) (q (q (q (q (q (w 0x15dc5558ba70102 0x2060ce80d90dd2 0x16da103c6a90a0d 0xca409a87670c36) (w 0x27fc230870d13ca 0x22b44ea8077040e 0x3642bb8aab12d6 0x274a18ec19d0dd2)) (q (w 0x1f4a2a7c8ab00ee 0x418e45b78d86 0x17060008924863b 0x20606c831d0102) (w 0x366614864f02fd 0x15fc71982870099 0xa1e15783a082ff 0x1bbc6de8eb91a09))) (q (q (w 0x27947208af6863b 0x2cdc755857f0b9a 0x1776000831d1612 0x17d63c988751915) (w 0x1d40de86b9043e 0x25344f889e912d2 0x2a2c690461d9156 0x83c30e8d9f1b8a)) (q (w 0xc3411a835503c2 0x1b5c5dc81190a72 0xb64008800b0bba 0x78444c804c8c3b) (w 0x1e3c095821f01f2 0x190e03a87890ece 0x22b44fb8e2d0afe 0x18744b589e5129e)))) (q (q (q (w 0x18760ce85dd0002 0x3762338c3fd0a1d 0x3e435986738d72 0x17d635c85f48d0b) (w 0x1a6c1cd8cb101b5 0x87c0f0830d060e 0x6f44f886850bea 0x25a436b8bb900ea)) (q (w 0x2794455894d13d2 0x17d60ce85dd0002 0x146c2c580f118d5 0x38b43214685899a) (w 0x25ac4a788ad13ee 0x17d42bf819b0d0a 0x1774000819d0c3a 0x24840cd86848beb))) (q (q (w 0x88a30ec017124a 0x6f403d8b8104e2 0x177430e85f484e3 0xd5413e45f58002) (w 0x1964234870f18ee 0x23b213ec4ab0796 0x190e290827d1b9e 0xff4287869901b1)) (q (w 0x14843218b770b66 0x175206cc6d70102 0x1ae406c89d300f6 0x27c206cc969129a) (w 0x18744f280d91772 0x3662fa80010bba 0x162c6a585b301d5 0x190e4ff84cd0a36))))) (q (q (q (q (w 0x16cc2058e41026d 0x133428d858b01d6 0x1ec23a41378dae 0x118410386428d27) (w 0x81e040813712d6 0x81c03a819d1159 0x3640408137129e 0x42ee861d0bea)) (q (w 0x364492817e81b3 0x36f471941378002 0x220c00c417f8dde 0x390418585b30736) (w 0x66c34282d90232 0x1b5c28d8d9f02fe 0x4de06c8081026e 0x81e441862f07b5))) (q (q (w 0x108464480870871 0x16cc72084a307fa 0xf6e2a785d4810f 0x14840438b771d39) (w 0x24840ce820707b6 0x2ee44f889690d72 0x18bc2a740878c46 0xb843dc876d0256)) (q (w 0x2b4c18480f90582 0xca41cd886303f2 0x1b5c4b486a9010e 0x2ee44f88921033a) (w 0x2bdc08c8538810f 0x21c103c2d11272 0x4dc4f286d70336 0x81a043c00101b2)))) (q (q (q (w 0xdfc0a840d98dae 0x135408c830b01c2 0x1c3a09bc6d705b2 0x14542e683af0cba) (w 0x54629085170a26 0x16cc28985d11d39 0x2040a88be11802 0x3a6c38541518dae)) (q (w 0xc341cd81510d32 0x247c379830b0a72 0x66c0ca81370dae 0x2b4c43141518102) (w 0x308438642078736 0x1a6c34f82071afe 0xa1a0a8c6d702a2 0xaba143c2d70606))) (q (q (w 0x1782193c3a1064e 0xf6e28786a10c0a 0x1841ed84bd16e9 0xc1432d82650456) (w 0x174419380db073a 0x1c2c6bf870d0aa6 0x6540cd814f0dae 0x53e14380f90102)) (q (w 0xebc0e6802904d9 0x17342e887010a1e 0x19cc43e40298d32 0xc14014804c864f) (w 0xabc1d0838301b6 0x48436b814f0dd6 0x4dc5dc8287145e 0x54404081950336))))))) (q (q (q (q (q (q (w 0x121c24282968053 0x174428783af001e 0x3a0a7c5830b9a 0x143c2eb847d08ba) (w 0xabe724889e850f 0xabc03b8e4912cd 0x194c00742af9056 0xc9a143c2870b66)) (q (w 0x10e421989cd0d4e 0xa1e0a78bb9050e 0x1a9c3228a650309 0x34020c2c6a705c2) (w 0x287470b83278776 0x25dc4f086b50c2e 0x2afc5428a31030a 0x1484157812d0ece))) (q (q (w 0x53c6d68645050e 0xb340fc83090582 0xca41cd839f10c6 0x54407c81210052) (w 0x67406c80f5026e 0x204377819b032a 0x2ee436b808709b2 0x18467a8c8a8053)) (q (w 0xae40d781ad0456 0x2bbc49d80f90d72 0x1bbc0148b0b1216 0xa65dc82f30722) (w 0x3a6a06cc4850ced 0x13a445640f5924a 0x27fc35c86a7033a 0xa404380690c5a)))) (q (q (q (w 0x160c66a813e826f 0x2a1407a870f0aa6 0x11d4438806b00c6 0xbcc06280811916) (w 0x1ae4353819d115a 0x3d6034862d13fe 0x275407a862113ed 0x2494719896b026e)) (q (w 0x3d6014808700d2 0x2afc17086831bb1 0x153209bc12f0ece 0x189c18481df05b2) (w 0x2f4c09b89ff0da2 0x218c10381f901f2 0xca41aa839b073e 0x38cc4b580f50d6a))) (q (q (w 0x1a40148925032a 0x1a0c6754029810e 0xb740128e6307e2 0x2b7454f896305c2) (w 0x1d944fc8abf1266 0x1ad409a81250ece 0x36c469896b04de 0xd541ab835310c6)) (q (w 0x1a44da89250652 0xc242e88d0e81eb 0x97a092c383164a 0x49609283a10ba2) (w 0x1c3c3c4865b13ed 0x196c59b896a826f 0x17444a7870f026e 0x49406d81350ece))))) (q (q (q (q (w 0x2e9c4ea86e701ea 0xbcc0628029129e 0x1a449286d11542 0x141c4ff40f5810e) (w 0x22b435886dd00ea 0x67469289f71d56 0xa44a78353063a 0xc82092c08700d2)) (q (w 0x25ac35a876d10ee 0x18844ea413780d2 0x49409b813500f6 0xa44a780f513fe) (w 0x319209bc08700d2 0x2454486414f935e 0x38b407a89ff0aa6 0x4944b58029026e))) (q (q (w 0x24320a8c08700d2 0x27dc0a8878910e2 0x253c07a89ff026e 0x1a4092896b0052) (w 0x29344bb40f5810e 0x196c1328a151a0a 0x148433841258c8a 0x1ad459441378b66)) (q (w 0xc742fd8977036a 0x4dc4f083bb142a 0x49438586970d32 0x154c74389d1076a) (w 0x1d9c55f8a85120a 0x1b5c0438bb9026a 0xe0c43180db01ea 0xa740f2412580ea)))) (q (q (q (w 0x27841db8c190eee 0x13041708137065a 0x137c34684bd0986 0x2afc5428793153e) (w 0x4d44e887670ed6 0x161474388dd08d6 0x1ad403a89cb0aa6 0x97c592830882a3)) (q (w 0x61638683a10d36 0x285449983b510e5 0x3d45dc80870f12 0x1d409a8767157e) (w 0x7941a9897683cb 0x2ee436b81850652 0xe820c2c12501ea 0xd4c18e84d71776))) (q (q (w 0x3140c2815112ee 0xa4179808700d2 0x2ee445c81250dae 0x2ee449d819d01ea) (w 0x2ee4014895b01ea 0x1ae440c412581ea 0x1384322874482a3 0x6165428a310e1e)) (q (w 0x11d45ab8be71295 0x1a9c0ce86b903cb 0x81e0438029024a 0x384212fc58304f9) (w 0x12f45b942658bca 0x145c09b855301f2 0x1fd213ec5211b9e 0x97c132c27d04ca)))))) (q (q (q (q (q (w 0x1b5c0148081063a 0x21c10386a701ea 0x99212fc19d024a 0x54444f42658d4e) (w 0x31820a8c5e51162 0xf941ff89550bb6 0x108434c8cd284fb 0x1d043c5827d17c2)) (q (w 0x1ac07c80fb15ba 0x3764437806100c6 0x227435c86db08ea 0x5444a3895304ce) (w 0x9942c184ab166e 0xbcc1c8819d04be 0x1a9c36b80290102 0x21c07a82070a42))) (q (q (w 0x1a44764029824a 0x5420440639a8a 0x12c45c3406b88fa 0x21e2d784da8103) (w 0xa441081450a6d 0x5462da8122824b 0x48c28a86911afd 0x81e1a980290b6a)) (q (w 0x144412fc1950245 0x14840928833040e 0x28fc6fe41258052 0x208436286a7024a) (w 0x148404384e311da 0x54428a41258052 0x49443e86cf0a1e 0x20bc01483ad0872)))) (q (q (q (w 0x25a2092c521010e 0xf8a103c6a70d52 0x99670e84210c42 0x546e785b30afe) (w 0x21c4178125168a 0x97c28b41258a42 0x99212fc0130886 0xec45a280150b66)) (q (w 0x97c4178125099a 0x49629080870052 0x97e0a287890f7d 0x2852103c2070ce5) (w 0x24044ad897704be 0x2ee411582071322 0xd541a9839f03be 0x16421088830796))) (q (q (w 0x160c01480f900a2 0x14840ca84ab146e 0x1a4464140598802 0x194c103c70903bf) (w 0x16420085210b06 0x28e4128899680b3 0x1f0c55f877f1696 0x20cc16181450f7e)) (q (w 0x6b4081837b1a22 0x1fec47788370036 0x16421988210fe2 0x6740cd859301e6) (w 0x28dc25585d7032a 0xc09284450b06 0x3c02cc5210052 0x49629080870032))))) (q (q (q (q (w 0x2a8a12fc0090245 0x4641d642658002 0xcfc2a5427d8242 0x4d4020813e850f) (w 0x13c2020cd73025e 0x50a09fcc6f0afa 0x11430141438d3e 0x10e68b81330086)) (q (w 0x382157c0ed1561 0x38626a82d90232 0xb3634a869f0a1d 0xc761d783b10a1d) (w 0x1ff2190c7230ff9 0x1a44c143558e4e 0x144ce43cb930a 0x5362d8814c800b))) (q (q (w 0xa8c03c87910445 0xffe16b8a8280f3 0x13ec20685c51d45 0x31443308c1a88bb) (w 0x210441382231a36 0x1edc56e87930fd2 0x6f419f82dd0f62 0x121e35583ed00f6)) (q (w 0x36c0ca8c3f1845 0x25a41688b1d069e 0x1b4449088d1090e 0x184c4f5821313d2) (w 0x11744f380f513e6 0x11744f3819b09f6 0x13142d18a2a81eb 0x56c3898826890f)))) (q (q (q (w 0xb4409a876515ba 0x3d44cd823112d2 0x1b4403d861313d6 0x3d622e89e713d2) (w 0x3d607a862d1299 0x8aa0adc839116d 0x1a246a842318572 0x25aa26bc1c308bb)) (q (w 0x16449f44db8002 0x1c9c38f89291226 0x138e00680170e4a 0x6e4628824f0435) (w 0x21c451888790f2e 0x11406487e28437 0x9fc73782f705f2 0x1f140f586bf04e6))) (q (q (w 0x5c19040458f2e 0xd52064c013001a 0x9fe00b8013001a 0x3400b872d0ff9) (w 0xfa420a45078026 0x19642fd44159ad6 0x6cc0d68c588a6f 0x153639289288367)) (q (w 0x168e48583530429 0x1bb22d8c7251399 0x1b3c0e283610876 0xfda0e2c4cd0486) (w 0xfde49a89171a82 0x17763008d3f0bfd 0xb0c3d8864b0f6d 0x7142d786ec8bcb))))))))) (q (q (q (q (q (q (q (q (w 0x1b3c26683610486 0xbb40768362838b 0x6b40d88237042a 0x3332076c90b0486) (w 0x1604157421586f6 0x15f42ba8442846f 0xd8656c85e8855f 0x1c3c2fd858307b9)) (q (w 0x47c1c2831086c7 0x1c7c40245f58dae 0x190e28f84f48c0b 0x192e168883905d5) (w 0x13c232cc51b09e1 0x14ac278465b8b02 0x19c62d9836a8cbb 0x6a2339c5af06d5))) (q (q (w 0x1b2e4d486858002 0x88a366c0011451 0xec59146f3900e 0x1c6e08781328e07) (w 0x190a0f8c06703e2 0xdc3214733899a 0x912321c4cd0076 0x144216bc53905ae)) (q (w 0x1722242c4850912 0x100c5ea45c980f6 0x15d427947398da6 0xcfc16e473f899a) (w 0x1d763a98c7e8eab 0x1384194868906c1 0x1ad45428a311266 0x137c1da8e8c86c3)))) (q (q (q (w 0x122a3c2c6b509c2 0x16e463747918b5e 0x134407384f28f93 0x34c34885508fa7) (w 0x133439f87910b5e 0x1ec22883c681a7 0x57c26e80cb00ca 0x20440978cf9026a)) (q (w 0x264a065c76d0e9e 0x34c07843c79542 0x146c2798ddb014e 0x3a069c4d30aea) (w 0x2582228c82f07fa 0x44bc473f8e46 0x25c456489668fb3 0x32123f1c6130c56))) (q (q (w 0xf943c68511147e 0x1fb603d8a468fcb 0x7841f28ad70621 0x2c82400c6010bfe) (w 0x3ac4316894100f6 0x37ec30f8b30900f 0x2314758840d100e 0x203600480f0900f)) (q (w 0x1b3c4038ab912d1 0x16fa403c7d912d6 0x348457f45bf814e 0x13342c484f11bb6) (w 0x168447348158a3e 0x1c3c2a985cb031a 0x28c441883270c8a 0x126c3be87e70fd2))))) (q (q (q (q (w 0x25840588197113e 0x184c4b8880702ae 0x2cc44bc862d1282 0x25a43588eb1081a) (w 0x25bc3ec896b0a3e 0x180a058c7290c3e 0x1b72301c5db0252 0x1f644b586cf0162)) (q (w 0x20625380808163 0x25e426c8bb90295 0x25a20a5c0b112da 0x2c44b6814b08c2) (w 0xb7c5ac40b192f2 0x25a42b587e28297 0x1b440cd8bcf118a 0x25bc4b381a712be))) (q (q (w 0x18b430f862b1282 0x2ee44b589710162 0x136e26d8c6c85bf 0x1df636b811f1725) (w 0xb7a3ecc3f10831 0x1c8405842df8c26 0xb7e4bb82df12da 0xe82263c2c9098d)) (q (w 0x7a408743ff87fe 0x1a043468b79020e 0xaac4318be4821f 0x1f8e09f8b8683d3) (w 0x35428985490d41 0x1b5c28c40d581a2 0x19c39d4807823e 0xfa460c481980e2)))) (q (q (q (w 0xb7c39f481b87e2 0x147c266850e85bf 0x12c6ae473f8d9e 0x209e39389769047) (w 0x1a2428783e50bfd 0x1404473482f897a 0x1afc310897f032a 0x2c44bb802912be)) (q (w 0x1c944bb48318dde 0x220e37780b11067 0x25dc4b688310685 0x20c644186ef0162) (w 0x386a040c0810bad 0x4641864407880e 0xb7a441c6d705b2 0x20c641889790e3e))) (q (q (w 0xb7e05886d905bd 0x17e419180d1075d 0xb7c41945f98e7e 0x94612885f08e7f) (w 0xb7c2f8c4ff12ed 0x22263b681349067 0x25dc44485a90685 0x259c20f883305be)) (q (w 0x1f8c4bf86b91062 0x10d426684311066 0x20322d4c2df12ee 0x10f42a847e38022) (w 0x16cc5c3443d89e2 0x15fc040480d8b5e 0x25dc040c71f12f2 0x1cfc4b6880d05be)))))) (q (q (q (q (q (w 0x25b40ab80d30b52 0x62c4bc40d38e7e 0x231426c871f0102 0x1cfc4b6880d01a6) (w 0x20616f89770b52 0x20428f851b0be1 0x376c2fc8c8e8103 0x2a2a069c4cd0a3e)) (q (w 0x11ba0c5c3d104fa 0x841e2446f88da 0x3ec080873a878b 0x15cc213856e8b53) (w 0x15be38f89cc884f 0x14da2b9c4d31625 0xf5e0eb800f07ae 0x14de0e9835b05dd))) (q (q (w 0x17c606d88391671 0x1e1a2fcc1211875 0x1a44ff473f83a6 0x15f43fa478793e2) (w 0x1304270480d8aea 0x21f23cdc7df0f36 0x5a2418c5750afa 0x95c22a41698afe)) (q (w 0x1df62da877c9113 0x2b2106c34f0419 0x149c54740ad8afa 0x59e35881669127) (w 0x19ca44cc6d11925 0x14a432d467389a6 0x227e36b8d368cb7 0x1b6a2f8c3830be1)))) (q (q (q (w 0x1ac419348b38d76 0x22d63588bf0864f 0x1042264c2c30991 0x1b1c2374411988e) (w 0x22de1518bc088df 0x432060c6c90181 0x1aa46ec4047808e 0x23163598ab4821b)) (q (w 0x208a464c6a71bb1 0x1a0441748238d92 0xd8e6e28362905f 0x9720f8c10703e1) (w 0x1b5c400425d8d66 0x233606d8e689003 0x12fc2e285b714dd 0x236e034871f0e4e))) (q (q (w 0x27a246fc4a70919 0xd7a471c9f700d2 0x4d40388067191a 0xb0c35782e0920b) (w 0x245e06d83089217 0x26a44cd88db1339 0x1abc19f82e09233 0x193c63a8c28923f)) (q (w 0x17940108c48925b 0x7ac0d58afd043e 0x860de85db0586 0x17962b584bf16e5) (w 0x179249ac06f0261 0x278c35685e5820a 0x1c9c50e493980d2 0x250600089f8927b))))) (q (q (q (q (w 0x12ac20449639772 0x10c42eb81650a1e 0x25920b2c6990d22 0x258c49e44ab8b66) (w 0x2b0a49ec19b1346 0x44ae49638652 0x25b660b8a1e92cf 0x1fcc37e88190fb1)) (q (w 0x1a0426084c3082a 0x25be44c89028fb3 0x25724b8c4bf1aa1 0x2c5450b49798c5a) (w 0x1a2c56a460d8c1a 0x2c3c500497d8386 0xfee3cd83fa92ff 0x25e40d38bb91401))) (q (q (w 0x1bc42684c88f37 0x6ac17e821f0f82 0x18ac4f144c9837a 0x186450f479b8f36) (w 0x1e6c4b646198f36 0x280430689f28f83 0x278c3e085230a52 0x25e43cd8a1f0c32)) (q (w 0x18663098a1e8c1b 0x25c440787e904c2 0x25e44f18a1718f2 0x14a44f985231402) (w 0xe241ac88468f37 0xc34481820f0eae 0x3e4082830f189a 0x2ef430582d1127e)))) (q (q (q (w 0x2c43cd860b143e 0x18344c986d10426 0x12fc4bc89e300f6 0x14a44f985231402) (w 0xd6625f8eb68163 0x1d5e25f8b5504c1 0x285c63c81bd12f9 0x27cc25f80b10c3e)) (q (w 0x25e429185291402 0x1a2c5b840b193c6 0x6f426b81c31026 0x2a145188bdc8387) (w 0xf1e30683c689af 0x1a2c53340b18162 0x4144b7460d95aa 0x14b41e3479b81f2))) (q (q (w 0x160470040b18162 0x1f1456e8a3c878f 0x37023e0c87910de 0x270a267c4cf0aea) (w 0x21bc51d810b074e 0xdec48143a78db6 0x1b1c4a48e6a908f 0x2572426c0b11452)) (q (w 0x1884426496d8c5e 0x166c543484d9402 0x25724b7c67d0cfe 0x25244b781eb0c52) (w 0x188c4a4496f941a 0xf0c5af813492e3 0x28a2037c6b100de 0x28324bcc0b111b6))))))) (q (q (q (q (q (q (w 0x28a44bc897d8e4a 0x263e6388b24931b 0x4544cbc1911175 0x26324d3c7651206) (w 0x26aa4d7ca1f0c26 0x1ca41fc88cb134e 0x25e450684bf0b36 0x26bc4ae810b03d6)) (q (w 0x1b444bc868e87f3 0x18b44c683f91326 0x2fac59a43f9931a 0x13042618c188d1f) (w 0x2bb24bcc4dd09be 0x19e46db498d85a2 0x11243ec46798cfa 0x204466084dd1aa2))) (q (q (w 0x20ec4218add0fd6 0x1bf2224c3bb0bb6 0xeec26e8d5108a6 0x269e391899c88a7) (w 0x219416082e906a2 0x27ec22986fd1016 0x1b8436085db0d62 0xfa40948a7088a7)) (q (w 0x114a094c6c10cc6 0x26d4224832705ea 0x176c0e1896b13f6 0x17a2094c3bb0252) (w 0x2cbc344846d19ae 0x1fa46a8874b1982 0x156c5428a310f26 0x27443b3876b0ad2)))) (q (q (q (w 0x2804755899d026a 0xeec35885e3136a 0x14bc0e1896b00f6 0x114e10984d9081a) (w 0xeec229856b13a1 0x6d4094445380f6 0x176c3588c9510ce 0x4a61dd8b2f07e2)) (q (w 0x22dc126875b0129 0x159c21787971a52 0x6fc26e863f004e 0x211442184491022) (w 0x3304597846d0252 0x27e40ab807b0776 0x14c44da89fb0c26 0x1ec5a9840d09b2))) (q (q (w 0x9c0cd899c804f 0x9e20684d90a5e 0x178c0138b091401 0x103429781c312d6) (w 0x234a013c21309b2 0x1bf2013c02708a6 0x1a24087846d10ce 0x1fa46a88cc1165e)) (q (w 0x1dac2b48a851462 0xeec09a89d10ece 0x1a2472b409580f6 0x347a087c4dd1aa2) (w 0x125c3b141298ede 0x330459784c108da 0x1dac54287e91aa2 0xeec09a89d10ece))))) (q (q (q (q (w 0x27ec4da85c500f6 0x664456424d82ae 0x2a844ff424d849a 0x26146a886810852) (w 0x4a404a881310f2 0x1244fa824d11a6 0x25ac2f189fb004e 0x211408740278386)) (q (w 0xeec35881291026 0x44409a4027804e 0x1f741e24095825e 0x13e204ac135012a) (w 0x312c738410f87aa 0xd615a80348223 0x209a094c02918d9 0x4a44bb424d85be))) (q (q (w 0x13fc126896105be 0x119a094c2df12ee 0xd0c4bb424d84d6 0x1c420e426b85be) (w 0x232408188e6856b 0x20cc13586bf032a 0x4a44af82df12ee 0x25dc26d808112d2)) (q (w 0x1dc67e408185be 0x21bc73c8e5a8253 0x9ae08588790f8a 0x2a0a16fc44308a1) (w 0xae41a981e91376 0xf161728bf28687 0x27d2224c9590e15 0x20e404044538e4a)))) (q (q (q (w 0x2d646ea88b288cf 0x136e58f8276892f 0x23d40818e0b1191 0x13e60148985032a) (w 0x253a27fc1030219 0x33f44ea80750c5e 0xb944fb86a50252 0x22b427f808106a6)) (q (w 0x23d40818e0b033a 0x15fc0148985032a 0x114e22984f913ca 0x6e4150808f04b1) (w 0x96651886491cc2 0x140c150c4531855 0x13fe1a9808089f3 0x34ba013c02713c9))) (q (q (w 0x24fc41c815b154e 0x140e000897082b7 0x5f45f5809f052d 0x1c543c08aa90572) (w 0x2eac52b881f0cc2 0x3e473d89031826 0x15c410680db060e 0xfb449f84fb05a2)) (q (w 0x285c2ed862f13c6 0x27e0008a1f0c46 0x140c04f83a71325 0x287c31789e307da) (w 0x1b6a04fc0010d7a 0x184404f43a79292 0x80c0fe815a8a07 0xb4410688cc83fb)))))) (q (q (q (q (q (w 0x140c4a4875e8407 0x80c4c9810b03fa 0x3020fec001127e 0x287c35e83a704d6) (w 0x27c000810b03c2 0x56a101c62303fa 0x80c4c981f903fe 0x27e00081fd013e)) (q (w 0x28ec3928bab14dd 0xe4403d821f0f1a 0x133c60f842082b7 0x278c6ba897d0a4e) (w 0x6d44ae81d302b6 0x14c02e81e10d1e 0x26dc4028209143e 0x24fc41c8aa705a2))) (q (q (w 0x64462788ba80bb 0x345443c89030ede 0x287c02e89491166 0x26dc402895d0412) (w 0x24fc41c8aa705a2 0x240c73d82ce80bb 0x19f468a415b9326 0x1740ad81fd8b6e)) (q (w 0xb4449f8839136e 0x25246ec405d9326 0x7f40ad83b90407 0x3e44c982d10d7a) (w 0x265a0adc993060e 0x321a106c95d00ea 0x25740da820d03c2 0x9ae0738d2e841b)))) (q (q (q (w 0x814135820d05d9 0x7f4481420d85a2 0x1741c1815b041a 0x187c3eb405d9326) (w 0x9ac27d82d117a6 0x278c2958aa082b7 0xb442cd8c2303fb 0x285c0588a0d0da2)) (q (w 0x287c0ad8e7b0772 0xe0c62b8c4d040a 0x56e51486d105a2 0x166c50b8df303f9) (w 0x2e3c10485f1143e 0x7840ad864b04d6 0x2834168879b127e 0x2e120adca290162))) (q (q (w 0x30c03d83ed091e 0x2a8429581a113c6 0x14430c80b1070a 0x1a3c1358c7b00ae) (w 0x8d45a485f10f6a 0x56c48b8309061a 0x17451486d10f36 0x359c168895d127e)) (q (w 0x2f5c506405d9326 0xee417680490076 0xb440908ced04d6 0x146c506415b9402) (w 0x17c413580490476 0x56c696830d0822 0x17450084cd0dae 0x257449f899305a2))))) (q (q (q (q (w 0x1d946058dd880bb 0x7f6097815b8d7e 0x12450685b51725 0x393c2e8897c8413) (w 0x1b6c4a483d909ea 0x287c3058208841b 0x42c0f589031402 0xbec17c8ccd01f2)) (q (w 0x10642d98cc88413 0x13d42ba83b5001e 0x1ec28d814309e6 0x2e2402489e3141a) (w 0xb3e34f869509f6 0x1afc34f84790419 0x21dc3f582cf1402 0x1a7c16a8805041a))) (q (q (w 0x358a167c6bf04d6 0xbf4124837301fa 0x1ec0f585c91cde 0x188430589e3143e) (w 0x75c1788beb04de 0x1f143cb8209059e 0x201400e820d10f2 0x1a54160869f05aa)) (q (w 0x9ac35f89cf144a 0x14cc27d804883af 0x8262e886d9141a 0x108422d8c1f0b1d) (w 0x278c03d8cfc841b 0x28ec49583e5041a 0x280408588e110de 0x12f4266854309ce)))) (q (q (q (w 0x113c04a420d8d7e 0x280204ac5ed0bd6 0x1dbc104851d148a 0x83427a88e110f2) (w 0xb401d8a171292 0xbb417583510772 0x36da016c26b03ae 0x13f4104c10b0d7e)) (q (w 0x1b6c4378a3b1cb6 0x16e0f5805b12de 0x2804085860f143e 0x248c2938cf1141a) (w 0xbe2106c6bf12ba 0x1b6c33f867b117e 0x1e4c51f8add10ea 0x1afc0f585c90f1a))) (q (q (w 0x1b4c2a285de8493 0x56a167c2eb068a 0x1d9451d85050e2e 0x42c67e81330cfa) (w 0x92450f82cf1402 0x134410689e300f6 0x1afc01688050fae 0x1740eb82ed036a)) (q (w 0x13da016c26b12ba 0xee440284d10bee 0x257402e81d705da 0x2802106c02d04d6) (w 0xec68c8cfd0216 0x1afc10689490fae 0x257402e81d705da 0x822106c02d04d6)))))))) (q (q (q (q (q (q (w 0x285c470886f1476 0x134450083b10772 0x283427b8d19097a 0x1ec4f18a8d1aea) (w 0x2d24176893f041a 0x9ac4ae805d03ae 0x19c400a402d805a 0x67445d41d78ce6)) (q (w 0x7f2106c0750413 0x926481810306f6 0x7ac060871503f9 0x3040818a6e8183) (w 0x25741c886d3143e 0x922060c5c500ba 0x146c060836b0b6a 0x25f4266802d00ba))) (q (q (w 0x1d9451d8678805b 0x1afc03d8ccb19fa 0x1afc02d40c18216 0x283406089e30216) (w 0x287c307820280b7 0x283406089e300b6 0x16e08586bf12ba 0x21e43b7820d0265)) (q (w 0x287c3078a1711c2 0x16c085895d109a 0x30602e802d1402 0x29b4714837b02b5) (w 0x16c06089e300f6 0xb4500810b12ba 0x69c30c402d80ba 0xb4514895d13c6)))) (q (q (q (w 0xb4514862b00ba 0x16e0168a2912fe 0x43a02ec00113a9 0xb2c26340c18afa) (w 0x1f4c6ed87fc821f 0x1a439083f883fb 0x83639089d68407 0x18b430f80491295)) (q (w 0x9264eb852f09f6 0xb2e50083f913e5 0x137a167c0750f4d 0x7ac26443458ac2) (w 0x21b418982ce874f 0x8410f8635049e 0x19d43ca81ab1956 0x7ac16186c1037a))) (q (q (w 0xb0c655883c8357 0x93e3468344843f 0x42c46587650229 0x2cfc48f41158b36) (w 0xc4e35981aa859f 0x184c30f89db13b2 0x252c0de8754868b 0x84614582108823)) (q (w 0x28ec21b87e11135 0xfcc14e8abf1462 0x28d437987670eca 0x22a45f381051656) (w 0x26b40c6819711e2 0x6f42ed86c70d5e 0x21043b68094853b 0x233c20887b70f72))))) (q (q (q (q (w 0x27642ed81bd053a 0x275c4ea89db0c3e 0x13642948b0f0c26 0x1abc316894b135a) (w 0x14bc49c8b68812b 0x83214ec9d313aa 0x83604a829d0a46 0x2afc542824f18c9)) (q (w 0x313c30f876713b2 0x66c0cb89d71152 0x2544e9820d119e 0x256357862d1296) (w 0xe4455083451301 0x25604a862d1296 0xb0c48f8a810289 0x252c1c88344841b))) (q (q (w 0x1a34539424f8c5a 0x2afc3c48c650aa6 0x2ab214ec12f0ece 0x13442a85530c9a) (w 0xe0c123873b0782 0xc2c29c806f0c1a 0x6f435982c10d1a 0x78406d830680df)) (q (w 0x33843268b0d048e 0x210439d8c5110aa 0x1edc3dd83c10f26 0x4040378b4b1892) (w 0x1acc14e80f901f6 0x172037c5db037a 0x1ecc5a5405d961e 0x226445482c1189e)))) (q (q (q (w 0x1bc07c88f10322 0x6f402e89d3053a 0x187c30989d913b6 0x278c12789810da2) (w 0x26b4316894b012a 0x184c4fc405d923a 0x25639089f480df 0x37e202ec62b00b9)) (q (w 0x91e29489d70002 0xd240ca811513ad 0x1b9c4eb411591e2 0x278c08a872118ce) (w 0x18b44a5859d03d6 0x184c4ed8aa11302 0x233c2f288f0822b 0xfe4356819b032a))) (q (q (w 0x91c4e9852f00d2 0x20431584fb022a 0x2c3c124411580ba 0x1b644ea8a9d1772) (w 0x17404081150c56 0xb0c36483a680bb 0x7bc1398282822b 0x91e1bc82790cca)) (q (w 0x2e6a124c1bd0eb9 0x263c16b424f9bda 0x36c36b8d2d060e 0xd9418d8e7084e7) (w 0xffc3d1427998e2 0x18435c8cfc8507 0x16bc285800f079a 0x9cc07c85210b66)))))) (q (q (q (w 0x9ce014800d0336 0x9e214ec4650cbd 0x19dc30a811105a2 0x44625a8029073e) (w 0x16cc497840b0b21 0x2bac218843b04f3 0x16cc24642d78cde 0x15141ed431b87fa)) (q (w 0x16bc3c885d70606 0x195c18d800f09a6 0xe0c05a82d70cee 0x6741ce837f01b6) (w 0x65436b80090506 0x1854014800d0336 0x2d6290862f096a 0xe6413482d70ced))) (w 0x12d401480db0706 0x3038dae 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2072663),(1,1491011),(2,963875881494421568),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(16,35062649252999981638787113),(19,7896161282199799799849),(20,139103321989303),(22,76170185817991283435602041),(26,102266460979345),(32,102769025321361849212117070),(33,886449697400348848095371214855),(34,324041769438182429437940475563401872727102625493098500),(35,983027758704023976658424029188),(36,1026920227353051177),(37,13208400238163494363143),(38,1139531664957227170),(44,76472860093842898354847876),(45,9298118385985264091260),(46,16711688264),(47,9335083946570933510313),(49,9335034403677772824780),(52,16979255381),(53,8486484173537817460935),(54,126034243265919892595023877),(55,136903559790678),(57,13909984563235784138793),(60,22065294563952729677660177),(64,1474612),(67,1139534415481471191),(74,123159664631894),(79,64382421152935905049124951),(80,389300641935207681905832873525591345864708),(83,810733704968315012),(84,391851654179627039),(86,1013431976244912329),(87,66528373153814),(88,138555177050236),(89,9335043348745291210793),(90,564568667924492009580776579205),(91,1477234008990973969),(94,1040435979809603719),(96,8302007727800557142149),(98,7181353014),(100,12886237309),(101,1062187616245388292750414520349),(103,995412075881840772),(105,9187478468785342161058),(106,609134811717862121814629720211),(108,1062963875161890992),(109,869299743725289634),(110,139102986444973),(111,391847256132935688),(112,968374535534575763),(117,626466879183592093268825456820),(118,1135024216971960372),(122,75264044941172009836642377),(123,423386197755600918),(134,66528372760598),(135,262463237633895815541051154436),(136,334877065840118974121311254714592917782684),(138,3800484172986658922518),(141,107598678045244540498288645),(146,76472860093845647872565441),(147,8707899145068238733486),(148,4464643554370314747921),(155,9076811512392852299977),(159,567044548113810799563835556045),(160,389329884951174371177438964367626783047694),(161,972894631259168916),(162,170427993727007),(163,1139536614907093149),(164,1013426477343604766),(165,33249260523579137388257311),(166,9335065931620386021460),(167,287234733838021503557539536932),(168,68010305569553751114662022),(169,4503229787095005882048728666259588),(170,9335043411976606220476),(173,1265578019905789974),(176,626466576952128180762808254664),(178,621515421257923492424256774349),(179,1603340297994674249),(180,1139532216055480416),(191,1139516820879220905),(192,1117019166727536681),(193,3726535066004918345736),(194,1032518465439511907501771235396),(197,69823399142073764716929186),(209,51177630859696522518938014279056539652),(210,139101979811997),(211,463918595274367017),(212,138555109081153),(213,35062649253002180662042665),(217,139103590449315),(225,454910296507981865),(226,623997043918618371249631985827),(227,10773348923201055662084),(228,1013416030305058846),(235,74357239914028594649202823),(236,810742502202318980),(237,1026915284316102788),(238,1026919682362613892),(239,1130522268155822230),(242,7379454313394177228916),(244,1139536612759576738),(246,136903425572948),(248,4353895512292939153415),(249,262460819745340580137078677510),(250,116011228913830),(251,49183504813245866964854251157456994308),(254,544758907139085347818329653312),(257,6510272597),(259,76473265944738765915865238),(260,1135030814108516368),(261,1477224663142137897),(262,562980193548099613),(263,1035923583082487942),(264,1035932929870848134),(266,1396180759362289695),(267,1139531664151920802),(269,113945538607230190308630566),(270,954875284611965077),(271,3800484176835083935785),(274,851282595832676493),(275,9076766458802244731039),(276,47833453682696),(278,11363649248705133223965),(280,869287647956467848),(281,1769972931565568044),(283,1013428127954018461),(285,9076770979996205637767),(287,139102986395829),(288,328795761703985188),(290,102266259734690),(291,1052357243690941550059883741231),(292,15975425358916412153897),(294,130302598029444),(295,65289927318511757412171910),(296,107598678076771386821943341),(300,8458074324795143364359369208864785),(301,1000348643310819624366475952157),(302,13135342843908778795013),(303,819742003734659205),(304,12101528030948740333609),(306,136347495702615),(307,1013402279430389790),(309,9298118379386046562428),(312,10920927395334150545449),(313,37389060891167345784340732880696057972),(314,136354877857879),(315,1139548158973976733),(316,41875671897126260376016643398924026012),(317,1139534415078727881),(318,7932987261437885997188),(319,12886237305),(321,609136019684333936175377350818),(322,9335115476717939228741),(323,11363757365882650009629),(334,1135037413527888044),(336,117660697174102),(338,564567459035597412695129890952),(343,1013431426489106595),(346,1477224663142137861),(347,43985364631560),(351,135802303979684),(357,138552828133500),(358,999917878962077875),(359,562979093835128840),(363,5111776358861353591606084424286364),(366,169328817643556),(367,8043748803320638677191),(370,139103590645948),(371,119860794826885),(378,13134644785966536564809),(379,1396149973036613654),(383,100066162040855),(384,108505151017481638055821334),(385,38219868953352125508282498334097424540),(387,104465886920854),(391,1107989974220185750),(393,3800484177934595563561),(394,1279072875667939357),(395,4422080338314117699579800034803847),(396,7084410015749225414812),(397,71939388270291888180371598),(398,609133602681357510002217107588),(399,9076770979996205965462),(400,864771401797632125),(401,1121518367436087446),(402,302093037177397441584142131250),(403,13134568225872584286281),(405,1139531663682060445),(409,14905446628856040955950),(412,11806208975237974171677),(417,1139516820744970402),(422,18791079953),(426,864771401797632121),(428,3800421139085892329494),(431,1842008532686258180),(432,126039851738173837559758901),(433,5132034006641757431427123870204036),(437,9076798002144061571207),(443,11363757359288130379812),(448,869299742987010207),(451,1477236208014245893),(452,860288145685758111),(453,32988905897992),(455,105015575683230),(457,1540295950055694355),(465,80273342496835),(468,8707894651364685815941),(469,125359158239381),(470,887298196832829572),(471,896305396087570564),(472,950348591616016516),(473,124804368744580),(476,1031441424804364421),(482,1139531664621740200),(483,8302007727800288780421),(485,1139528367697477686),(487,1031445275377049801),(491,76473007717344430653874309),(494,954875284611965060),(495,1026932878649892996),(496,1026937276696404100),(497,1026937276964839556),(503,102770058384061024948420661),(507,403595656811166602008797437958),(508,138546787311701),(509,3791284592382797212389206207313362225021337606),(515,8523368657784918950023),(516,1035941177416278150),(517,9076811516241478590662),(522,886464204399436202458544152644),(525,138553499222100),(527,235303609483380),(530,139103590383803),(531,12839492374438441811996),(532,206716307161173),(533,17614360255194815450199064448174727207),(534,13208945173718607781929),(535,15053020595190753755202),(537,923326993851793540),(540,932334193106534532),(542,340319257460493890709275695937201821098118),(543,986377388634980484),(544,262463237744594295481530769412),(545,119860593524899),(548,76473782525626025237815458),(550,292763115253374984),(552,8043748802220925706402),(553,1139528366421909590),(554,9887945740058032709636),(555,126035128835749417312296977),(556,1026935627428962436),(558,1531279405287645257),(560,139104932864213),(563,869298643609600052),(567,13209409044479287631951),(570,66528373276680),(571,76473819180408546650243222),(573,130568047225458517709733902),(576,4787215711312250152694669966196900),(577,292182261315754679271159971862),(578,1076479072627450006),(579,1540287703517159497),(581,9076798003793396162710),(587,36574286151872483321782303),(588,74357645706351824906617007),(590,66528373022728),(591,31133566412661804285370376),(597,1013430876934693071),(599,7969916788280344584325),(613,14757800630218742456338),(619,1878056575655551012),(621,76472675617392213225611412),(622,186923151433796),(625,118210990203001),(626,1535786853339668521),(628,545000433883095057),(630,89620802142363),(636,14362288214),(639,139101174472756),(640,545000433882947615),(643,105564056035449),(644,139102583947348),(648,999917878962077846),(651,1013428127551529110),(667,9335083925129450070164),(668,9076667379610442629270),(670,8523220018653901873302),(671,126035128804232467466305562),(675,1013428127148531847),(677,1387175209710575669),(678,15033720953),(679,954873081829687305),(695,1116972980930379901),(697,9335160511064878801074),(701,1139548159376588957),(709,1139534415213011077),(714,136900472766504),(715,262472608284849956897687650308),(716,16913006713),(718,9335174016364457664680),(719,138553766740065),(721,139101174259764),(724,1787965338030366724),(728,1116972980930379873),(734,8412688192242479177875),(735,4624924244112600568747583270477956),(736,16980295843),(739,14094388899703167893566),(740,10920936402533539455012),(746,66528372760584),(750,7261909810680282505964770405498952),(752,15436906723),(760,8449478085502700003490),(762,7932969247040450379935),(764,1040449723704950919),(769,292184982837775925727040184358),(770,1134987379439861881),(781,15385039467770274086965),(782,76472859994752159666847828),(792,206716306645045),(797,20736819208),(798,12544348983853698424900),(800,32947139744644019507281964),(801,1121514519010779269),(806,1639378441399271468),(812,8302025743299115630788),(813,9187491975735597891741),(814,9187469457737461080260),(815,1135037413527748780),(819,1648378493358686254),(820,47832447229983),(823,131407076245678),(825,9076811514592278274183),(826,3984960646211910934569),(834,136347495620673),(835,14610298719827592028177),(839,7121267470701176324220),(841,545000433883095081),(846,1022438075987951764),(869,136352327729239),(870,136347764326487),(881,65894058146376852752597022),(886,138555311210682),(888,139103456428220),(897,990910679572848773),(904,139102985756733),(908,1117016413183082512),(909,4353679326865300570120),(921,1121514519011033236),(922,1751936540138848260),(923,170427993604127),(924,8523409190731657134287),(926,1387164214124494853),(927,9335083949869669720237),(928,1823994134176776196),(929,2150158270771006118234128973406212),(930,13134604257418382303300),(931,15680038727219794739205),(932,1878069770868924493),(934,4575283464424686755886),(935,3514653),(936,14646976032994075500562),(937,3547445),(938,1387177408263913501),(939,35062649189963331959029801),(941,3350797),(944,3481873),(948,3449113),(950,3514649),(951,3547417),(953,3416349),(954,4683326650489069047411050351887272877389692945),(955,262470492037476332793191841836),(956,3547421),(957,3383583),(958,1013428127954034847),(959,3514655),(960,3547423),(961,10810269458237556883522),(962,102770059001129490444861493),(963,1139547059529613432),(964,15385724089132548268073),(968,9076811514592278274198),(969,3481897),(972,262472305868950137102397882384),(974,1783483730447679532),(975,1819512527466643500),(976,1842030525603495980),(978,14942340130748496445506),(980,1139516820879220884),(981,9335047906772287815708),(982,126035018231867610875183154),(983,1333122117302255623),(985,2531609),(990,11437512786193771020319),(992,113945612394189443387670550),(994,3547447),(995,9335047902374241239068),(996,69219231389185426411004063),(999,487303957693912170445851008618103142760452),(1001,990910679572979859),(1002,15503130696),(1004,3992279858616742088600209392421291999455887364),(1005,4464575992129231691817),(1008,1540295949854367775),(1009,98966516703367),(1010,735403486688466248008510922790),(1012,3481929),(1013,3514697),(1014,3579051196404717658141),(1015,3318109),(1016,80273342496875),(1017,14610298737421724516418),(1018,981897982156013608),(1019,1026900988382969956),(1020,900800198816596040),(1021,954843394345042004),(1022,864771401797632064),(1023,54408155911284314405404804),(1024,59487334344221021694586087446615482466),(1026,1134987379439861884),(1027,8191322758108935544991),(1028,963850593599782998),(1030,8302030245798761267240),(1032,3514709),(1034,626472923923357118407934222493),(1036,1787969188669833225),(1037,262474421489152474352848510994),(1038,3514711),(1040,819735405523927094),(1041,108210298300759652438523911),(1042,1035908187637710950),(1044,1008886589873487968),(1045,1117002668415320073),(1047,886439425257565840973453123667),(1048,9150598491986426708088),(1051,657604719426961424),(1055,309521885785527021147976441885),(1056,3481957),(1059,1134993975837974583),(1061,1062972121566273712),(1067,269902968788186869195566759980),(1069,274854729019115366590001463342),(1071,1139531116745236680),(1072,13208332683068297371689),(1073,1139516821281816738),(1074,124826092412252981700476978),(1075,13134536697925339521029),(1076,13134568224770857803817),(1077,76472860084835697019748486),(1078,11437512780696078639145),(1081,11364333886019655467061),(1085,1108003169030824099),(1086,1117012568181407864),(1087,3416445),(1088,545000430124834866),(1089,118209782268051),(1091,15237560108917197619262),(1092,1207024624592855044),(1094,7674750854405274304647),(1097,1013427028241260745),(1098,13208332681418425950249),(1100,9187347844052699832470),(1101,484581366350121286672230124211884259655716),(1103,7932955736241568268447),(1106,196266852524068),(1107,255046176679795866753950859272),(1113,206716307144807),(1114,13134536697925339783204),(1120,1139532212699037724),(1122,13135468944696667447301),(1124,66528373022742),(1133,123703179010133),(1135,8781663611061588770958),(1136,206716307021879),(1137,1139536064413335652),(1142,981901280825409620),(1143,711649014467035166),(1151,1333105625097642020),(1154,1842126184121909303),(1156,9187491976835109216406),(1157,1387177408733831221),(1158,25233924149),(1160,1139534415213011092),(1162,1697907642758242340),(1163,74356059173768746019111074),(1164,9150598488138068787264),(1165,7969961830873688367239),(1167,1387177408264028189),(1169,7969952817076222886035),(1171,1139548159779242141),(1174,1139536612960993444),(1175,1013430876867518665),(1177,1878047778421571637),(1178,153934379532293),(1179,9150598493085333971064),(1182,1139537164662710374),(1184,139103657705574),(1188,138553766912117),(1196,76473265890690621108625570),(1201,139101979516989),(1202,1013431976714764495),(1203,92367298945064),(1206,138551954997288),(1209,1139536614571647133),(1210,1643850149081956356),(1212,841834289473951532704093249542),(1222,968374537346662550),(1235,117660630098006),(1241,968391031363502228),(1243,103366241173637),(1247,3991994022093203357795497823711395735712972804),(1250,135252682399907),(1251,154487558414404),(1254,1116972980930379896),(1256,50583239688200),(1271,139104060407869),(1289,484582695882360645701408225311820884754481),(1293,1062963875161702575),(1297,15975402840918275301417),(1299,153937466695687),(1302,9076662876011016405140),(1304,3416421),(1305,423386198426435592),(1307,1139528917520589001),(1308,1387155418501275701),(1309,3383639),(1311,3383607),(1312,2547993),(1313,531458844581601302),(1315,436895897662758920),(1316,229254349103172),(1317,64877494984723),(1318,1878060425019826217),(1319,454892702778335254),(1320,626472621396434502863808798761),(1324,3383679),(1325,7969952822025367224453),(1326,7969952822025367494789),(1327,11363577191111095369757),(1329,14093843957549575594046),(1331,3726683702387559399460),(1332,7859209291242790887558),(1333,139104798736604),(1335,1134975282261262366),(1336,13208400242012121243718),(1338,1116958684728524830),(1339,11437512784544503603231),(1340,135802303979668),(1342,35062649189963331959029782),(1343,869294790083797015),(1344,2548021),(1345,106115355779234),(1346,3416405),(1348,968378385771675798),(1349,1040449725718405270),(1352,9335043348743948935176),(1355,1387155418165714980),(1356,139104060145843),(1357,16711876823),(1359,1387137825308483613),(1360,16711876791),(1361,138555109081185),(1362,103366241001619),(1363,117110606307475),(1364,106115624304809),(1365,1139548159443738805),(1367,3088693),(1369,51177630859707100841252100214666346500),(1371,1139548159443640477),(1373,9335025395928627650708),(1374,139100368904339),(1375,3416373),(1376,139102986543292),(1377,139101979771037),(1378,1265575270992486450),(1379,139102919237789),(1380,31133566511758590756855849),(1381,13208364209366475923529),(1382,2924885),(1384,1139511323186667653),(1389,47189744013587044282383003897085272081),(1390,3383655),(1392,136354475212865),(1393,9335065933273479381197),(1394,13134545706772720951337),(1395,123158188204128),(1396,1139548159779184797),(1400,1396151622304153638),(1401,163281503690788),(1404,2924552),(1405,1139514621721690274),(1407,1139540462392582301),(1408,100617461989524),(1410,1535771458297954312),(1411,11437512784544503603238),(1415,16711868629),(1416,1531287651624853572),(1419,139102516584605),(1420,8412616123095850721344),(1426,106115489980583),(1427,1531287651155091507),(1429,153934379532305),(1433,8412616117598292582454),(1434,103366375415972),(1435,9335079442971306139816),(1438,9335178503470605254818),(1439,2531336),(1440,2924873),(1443,103366375415941),(1444,99517749108884),(1445,1387155418031472676),(1446,3691421727),(1451,92368641007625),(1452,11437445230550092947487),(1453,105564391350312),(1454,84633957971500629250875414),(1456,67706967156864588527878172),(1457,436889300592893960),(1458,10367601642015057035286),(1461,9076653868810755031091),(1463,138551351017569),(1466,4280059003001081348104),(1469,4464643537327549284405),(1471,138552692973652),(1477,10920927395334150496294),(1481,9076811516241478590614),(1482,7084252354570109820981),(1485,972895731307806868),(1487,2150190453584585897409895756611588),(1488,2433032),(1489,1333105625097642022),(1490,9335169515514951745656),(1492,1540295949585793043),(1493,1540287703248609311),(1495,869294790083526686),(1496,16912769145),(1497,9224480048822248685746),(1499,954848893044170884),(1500,16711950551),(1503,3800421132486003834888),(1506,2150128559605231334346751075393563),(1507,8302003217603390636168),(1508,711647910860931081),(1509,3137895),(1510,1117016415599001628),(1511,136905708282069),(1512,105565935476894),(1513,117658348609669),(1516,9076811514592278274246),(1517,972895730301067411),(1519,9150553435095270719608),(1523,109960826789897),(1527,102767107283366575700852800),(1530,136903425425480),(1531,1107994922022486151),(1532,74960337616136971368841336),(1533,287234733838021514553998213128),(1534,33551491928950896100589612),(1535,74961702720203633743077461),(1537,1387172460931538997),(1538,13208620922792378687586),(1539,981897982156128310),(1540,3726625146243467362312),(1542,10478165015064549253149),(1544,1135026966690889852),(1546,1107986125592780823),(1550,138552827191382),(1553,4989943235028163120981304092057673),(1554,103366240837765),(1555,138552693170293),(1556,139105000005820),(1557,138552827387990),(1558,138551887863880),(1559,138553766912100),(1560,138553901129830),(1561,138550679904310),(1562,1139540460714762404),(1563,123158792011872),(1564,8302021240249378193558),(1566,1035947774888738918),(1568,106109314777116),(1569,136352327770232),(1574,1107986125795221654),(1575,18790817809),(1576,13134604257418516668452),(1577,138551350992960),(1578,13208400242012121243686),(1579,1040435979809603759),(1581,74961259836229473207877752),(1582,13208413748962578186278),(1583,13208332683068834390054),(1586,1387164214124494889),(1587,30239120154632),(1588,76472712483857113344655505),(1589,9335065929974743187604),(1591,1031444175731146949),(1593,9335092953769517047965),(1594,1130533264211607716),(1599,1387175209375014948),(1600,138551350796352),(1605,206716307161141),(1607,1121517267924459668),(1608,2941209),(1610,13134604254669603110948),(1612,968380035039142047),(1613,74961333785352945877303326),(1614,1013431976714764369),(1615,139102516781244),(1617,1788082988123496479),(1618,4280059002999739441183),(1623,1860038328989499447),(1625,9335025395928627847325),(1627,8117540287063797440645),(1628,9150589481488032718968),(1630,981897982156210240),(1631,609133602681357536392912289938),(1632,12101519022650443767849),(1633,16711868617),(1634,1013430876934635615),(1635,153933708328967),(1637,153936527171606),(1638,11437512784544503578655),(1639,990910129817329812),(1640,9150553421901131186296),(1643,37480722203628425615786028),(1647,963857187447693335),(1649,1071986468653228208),(1650,9076798001594171465878),(1651,544968543952085014),(1652,1139542110049312935),(1654,9298127387684947132540),(1655,1116998821131255824),(1656,1031442526463664276),(1661,544994935452770340),(1663,116010624778388),(1664,13134604257418516668484),(1666,1139516820879220900),(1667,1513259508011958288),(1668,37480722217145821701881900),(1670,279253416017051656),(1676,990910129817288852),(1677,1477224663142154281),(1678,108312969494662),(1680,1067478469435760772),(1682,9335165015761937146024),(1684,1333121018260430853),(1686,968378385771700374),(1688,1265537886321950728),(1689,26391030824968),(1690,76473671809139382561579140),(1699,869298094457880751),(1700,869298094457880735),(1702,7969961829224622252167),(1703,108203214751035348977262599),(1704,1531279404348096585),(1705,139101979713693),(1706,9335169515514481582200),(1707,614083549412826601206813065336),(1708,16644571233),(1711,74357719596934553157623974),(1714,287233222680611878381157646344),(1715,959372835784401053),(1716,1261144248528338985),(1718,74960521975457778678505545),(1723,136347495743560),(1725,138549740380200),(1726,136350716665896),(1728,139105000005852),(1729,138549739921448),(1730,1121520013548372008),(1731,12101519022649973981192),(1733,123156577591336),(1734,4990042280206309504225034221305990),(1736,153937466810376),(1737,9076770979996407218326),(1738,123152013983816),(1739,125359358943332),(1742,1531279404817883209),(1743,1139534415213011140),(1745,1117016415599001630),(1747,37480722203628425615786021),(1748,465525886210949823445525536671426889138180),(1750,139104060407987),(1754,1121514515990216744),(1756,4280068014048962846742),(1757,180875837481028),(1759,3800484189481279758372),(1761,136904298897591),(1762,1139540463198052540),(1763,7261830582517509978187550362501126),(1764,1031423832416821381),(1765,139102986346669),(1768,1013431976714739913),(1769,1139541011276013700),(1772,66528373276694),(1773,990910679573217413),(1775,153936527015953),(1776,50583239688214),(1777,436895897662758934),(1780,3800466176181677662239),(1784,1117016413183123576),(1791,138553900974177),(1792,8117540287063193264261),(1793,1013431976714756297),(1798,138553498476640),(1799,110025384225213620800815172),(1806,999917878961578119),(1808,1139540462862344349),(1811,7121289989798959087778),(1814,8412679160296561352741),(1815,886400735240481584871197155366),(1820,1008926177124515936),(1821,262470492037476332790507159556),(1822,1022632168554671294810721402902),(1825,76473265962750964663812252),(1827,900819993113116744),(1829,864795044384989340),(1833,188022327492639),(1836,10920927384338698674184),(1841,2150190453584401461496005454520324),(1842,3800308532600386011144),(1843,4612208482718910226454),(1850,74356280534697629862477956),(1854,102762974766786574360920101),(1856,136354475253880),(1857,126456051982423),(1858,15033958525),(1860,1387199400644091954),(1861,5839167519),(1862,11364333886018044010549),(1863,1117016413317300240),(1864,27917885457),(1865,3136275292690844131345),(1868,1116998820997038176),(1869,76473302716614328085455010),(1871,981897982156275784),(1879,1139547607807819828),(1881,136354810757222)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2676430 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19dc088823505ad 0x44636b84b50052 0x9a414e82731c05 0x442139c0291292) (w 0x4460cd8303073e 0xa0c088862104e5 0x18bc30a800d0dae 0xc0c31080b48223)) (q (w 0x1854006819b0222 0x4462668892816b 0x10c421d83fd04f1 0xa438f82ca84e7) (w 0x2b40ca85c284f3 0x41438f8902815b 0x188461589491bb2 0xb5e01486b9032a))) (q (q (w 0x236c49240b5816a 0x236c46843039242 0x1c7c608434591a6 0x14c02883068693) (w 0x3e43c8844280a7 0x20dc5e38b2b07fa 0x21e43b7819d0112 0x4c48389311166)) (q (w 0x252429086d7002e 0x11421b2c3e30052 0x148408c8bdb0f22 0x145c00a43798dae) (w 0x1b5c29081210ce6 0xa41bc86048733 0x16bc70143998732 0x133409b8443055e)))) (q (q (q (w 0x18bc30a8364855f 0x1b5c1cc82af0c42 0x2ec216bc0b505ae 0x48454443658052) (w 0xe662908d4d0d3e 0x2a0c093c657024d 0xe761bf80db0706 0xe6621884b50732)) (q (w 0xc2c1cec4310739 0xe6421982d90232 0xd9436b84b50bfa 0xa430a8c3086cb) (w 0x2b413c436586ca 0xb5c218843506ca 0xa461640ad816a 0x1c944eb40b5815a))) (q (q (w 0x359c0404279816a 0xd9659e808085af 0xe660bf83530789 0x2804165809f0059) (w 0x27e3928e0c805b 0x18541ce43a7816a 0x10e4337439d895a 0x19dc210861500fe)) (q (w 0x13ac0d08e750972 0x19541ce8e43154e 0x5b41d58d2503b6 0x18841d08d471a92) (w 0x1ea41a18399136e 0x168c0bf83531a0a 0x2d404082d1074e 0x2f4c186407f84f2))))) (q (q (q (q (w 0x2427a820f0a3a 0x5fe0ee80370076 0xa821d3c0970341 0xeae10784391106) (w 0xa821e2c1210541 0x12241d583c519ca 0x26c25c86770cde 0x18540bf826d074e)) (q (w 0x36c1ce8383070a 0x1a64348837f1506 0x438586210d36 0x36c32a870f0b12) (w 0x254459588ae8137 0x1b6c43c876f0e4a 0x1ae4107830d01f2 0x9b40ee80090c2a))) (q (q (w 0x26c721819702e2 0x188438586910d36 0xdfc541839d0706 0x26e06d86550e1e) (w 0x26a0bfc00108a5 0x1fc35482db016a 0x218c13c862f04f2 0x26e05a83830a9a)) (q (w 0xa0a0eec02b0871 0x26e04d8aa90dae 0x5fa1bfc00113e9 0x26e13c86150136) (w 0x21e43a981bd05b9 0x10c12e8ab2873b 0x255c4a389550bb6 0x1d4c5188add073a)))) (q (q (q (w 0x21e4438886f0ede 0x1ae46cb86a90db6 0x1854431826f0652 0x97600089f68087) (w 0x26c13c80b50085 0x18bc13c862100fe 0x10e05a854d04f2 0x21a04dc5490dd9)) (q (w 0x2c450642798a46 0xe9e03489f4873b 0x138207ac0f513a5 0x262404086b31666) (w 0x2043598b330e8a 0x154c0c243ab9312 0x1ac409a89d10ece 0x266c0e18998830b))) (q (q (w 0x2afc16e43c59342 0xe0c62b43cd837a 0x233c0e188d687b7 0xffe0e18a1687e7) (w 0x3192208c7211205 0x1240404435967e 0x113e0008a0c886f 0x2792229c7230739)) (q (w 0xdc403c40f581ea 0x119639180b080f3 0xbba134c2690cbd 0x13c223cc2d501ce) (w 0x279a25cc4cd0a3e 0x43c17b43a7874e 0x43e179800305f6 0xc7a127c24f0101)))))) (q (q (q (q (q (w 0xeec4a642f781f2 0x154c26f42fb9296 0x13260858cde898f 0x33fa024c049129d) (w 0x133e65b80ef0e06 0x27da024c04913e9 0x13464ea8027804e 0x1c409a87b30e79)) (q (w 0x10d603d843489a7 0x332a273c54f0265 0x40c0a284f59482 0x13f602e899889ef) (w 0x140e09787b31215 0x2f62295c63b123d 0x16bc3fa45318d9e 0x15e421e84f28a67))) (q (q (w 0xd4404045438dd2 0x291c0c88b5686a3 0x151602e818d1186 0x1e2c2e584131b8d) (w 0x1c43a08add105a 0x3ec080880b150a 0x378c2b18d9d148e 0x22745ab8b628827)) (q (w 0x168420988c3032e 0x251c2a288e5169a 0x17430989550d82 0x2041a98c348827) (w 0x22d432281b50826 0x36744078841064e 0x10344a682fb0ac6 0x17430989550bb6)))) (q (q (q (w 0x4587894e86a7 0x154c6dd454592ba 0x20444e8b37016e 0xd4c4618413032e) (w 0x178c2a2894d05f6 0x25744a8805d081a 0x2de4a887210b2a 0x44c0ce8b571465)) (q (w 0x7244a783ed0b56 0x25546e18b0f1286 0x44e05b805d0c26 0xe441338e8b1b09) (w 0x2de089894d016e 0x4da089cc6f09e1 0xba20e4c6cf099a 0x20217dc1d3069e))) (q (q (w 0x1c40984353936e 0x140635f85008827 0x256c4a7871f12cd 0x1ae44644545816e) (w 0x153605b895b0a93 0x15344a6827b1af5 0x256c05689430206 0x153e0ca88e5016e)) (q (w 0x20342a785331ba1 0x250c081854d129a 0x239405b895b015a 0x35ea056c545032a) (w 0x256c2a6894d0afe 0x145c07c892f016e 0xa1a056c545015a 0x2d2a143ca771502))))) (q (q (q (q (w 0x1d4c34586891cfa 0x14ce4388a8510f2 0x29c211bc2370101 0x19dc330871d1796) (w 0x11a40b7819f006a 0x1c3c1f086df0dd6 0x12c400483710e12 0x102447285830ca6)) (q (w 0x24243fa859307ca 0x241c18f85130a2a 0x148c13c80b7128a 0x184c4aa86c10d9e) (w 0x11522a2c61f12a6 0xca42d4815f0eb2 0x1c2438588e50aa6 0x1c432282530326))) (q (q (w 0x4bc09a8327113a 0x1dbc3bc8841069a 0x299c6a88813101e 0x25542ed89471186) (w 0x1a644a583bb0c26 0xca47494455897a 0x6644938081113a 0x187c4a983bb15d2)) (q (w 0x254c34c84551296 0x29642e344558c3e 0x4bc01a87650cee 0x23941b88907033e) (w 0x24cc3b34035928a 0x354c44e80811bbe 0x164c2da80350332 0x175c36f86eb0652)))) (q (q (q (w 0x194c25887090e1e 0x184c4aa86c1016e 0x252c30f89530776 0x136422a854501f2) (w 0x12ac3fa40358a46 0xd613c8523006a 0x3e401a85531bc1 0x254c1dd84550a8a)) (q (w 0x36d426c894b0c3e 0x2dc4a28d830c56 0x253c0008d82806b 0xd601a80b7128a) (w 0x35f222ac4b115c5 0x56c6ef4545806a 0x22742a6c10306f6 0x250c4a5819d04ce))) (q (q (w 0x1c7c4ae8029015a 0xd44ad8545128a 0x2d6a056cd8b006b 0x2544056895b016e) (w 0xb540404035806a 0x2de5a38080815b 0x2020e5c1cb0101 0xbb4040426785d2)) (q (w 0xba6187808085ab 0x202175c2eb0101 0xbbc04042ed869e 0xbc6178808085df) (w 0x202078c2db01e1 0x38c04040e981d2 0x39e073808081c7 0x202077c0ef0101))))))) (q (q (q (q (q (q (w 0xb4404041cf839e 0xb4e169808085a3 0x202187c34b0101 0x74c04041d183a2) (w 0x76616d81d883a7 0x2021a5c35d0101 0x2adc040434f86b6 0xd7659a808086b7)) (q (w 0x2022a2cad10101 0x3094040454f9602 0x163e5a480808ae3 0x2022c8cafb0101) (w 0x2fe40404595945a 0x170e62680808b6f 0x2022e3cc9b0101 0x34b404045df9966))) (q (q (w 0x17b63d480808bcb 0x2022fbcd050101 0x16f404046059aa6 0x183649180808b7b) (w 0x202307cc990101 0x33a4040461994ba 0x192e69280808c7f 0x20232bcae90101)) (q (w 0x3724040465f9556 0x19c653c80808ccb 0x20233ccdcb0101 0x2b1c0404147828e) (w 0x1af658b80808cfb 0x391a373ca690101 0xafc04046ed85b6 0x1bce16d8e4a857f)))) (q (q (q (w 0x1ffa23bc4770101 0x2a9404046fd85b6 0x1cee5b080808e07 0x20239ecabd0101) (w 0x1674040405f80be 0x120624080808b3b 0x3aa18cc2db0631 0xea404040eb85b6)) (q (w 0x8fe11f80808753 0x187210bc2170101 0xb6c053461d85b6 0x1d163e98080814f) (w 0x16fa3a5caa70101 0x17c404045bf85b6 0xf5e1eb80808be3 0x1f8a29bc5370101))) (q (q (w 0xee4040475d85b6 0x1cfe39f80808773 0x2023afc98d0101 0x7f4040468f8d1e) (w 0xb6016808083fb 0x20223cc4790101 0xd0c040426b84d6 0xe661cc80808687)) (q (w 0xeaa02dc05b0101 0x133c04042db85b6 0x12602480808757 0x27fa040c2fb0101) (w 0x7b44f842fb89f2 0x133e0db82dc83db 0xb0c17e886d0881 0x137c34486008883))))) (q (q (q (q (w 0x2c1c1b984408ec7 0x27da0dbc1bb036e 0xdce1618c650c3e 0x154c1938acd1b39) (w 0x1106385870d0c8a 0x28fc3c981b70b91 0xdcc3c5c7b10f6e 0x1b244da89fb03d6)) (q (w 0x253a3c6c61313f2 0x1e5602e878d0c5a 0x1b8e00a800f0dc5 0x1e5e479806911e9) (w 0x1e6e0f6806913f1 0x44e28d84cd0225 0x21f23d1c5b31061 0x316a22dc54108b6))) (q (q (w 0x1c7c4d445419c02 0x28dc4d583c90cba 0x2d451447a7899a 0x1c7c0148dc3081a) (w 0x1ea46ed89cc8f53 0x370c29084cd1a9a 0x5c08883788f53 0x1c9c0d447a98f52)) (q (w 0x28dc1e487a70cba 0x1ea4266801706f2 0x1ea439387a68f67 0xf243d3865d0352) (w 0x19763d484cd146e 0x16bc2eb84b7033d 0x14843be83c7001e 0x1ea426686d7026e)))) (q (q (q (w 0xabc1d643c78cba 0x273438f88051b3e 0x353436b83c70c56 0x19743d98521099a) (w 0xf1e6ed80a6855f 0x144400b843d0031 0x376c05380f10a2e 0x44426685210d22)) (q (w 0x1e4416f8514887b 0x148409b81d70246 0x110c2d7855085bf 0x48c1d6851709da) (w 0x5225bc2df0d22 0x100429085171872 0x13b42868dd089db 0x376c27884b709db))) (q (q (w 0xabc266852105be 0x10f424544b78222 0x34428b80190b5e 0x44429080110e8a) (w 0x12dc2da8dd0887b 0x444276443d887a 0x27340cd83548917 0x148470086cf0916)) (q (w 0xb7a245c43d01ca 0x10f4072848b031e 0x13cc08882af099a 0x25b2072c4cd0a42) (w 0xa1a088c71f022a 0x23e446b8a1706f6 0x28a2088cc330222 0x264446e8901041a)))))) (q (q (q (q (q (w 0x18bc30641118222 0x45c09b86b70222 0xde40e484cd01f2 0x33c42908581002e) (w 0x15d400c851701a2 0x446072857f0afa 0x2872106c723143d 0x444143ca1f0e3e)) (q (w 0x148439c81c90afe 0x3942be85750032 0x38740ee4111899a 0xa1a0e4c4ef0842) (w 0x1ce431580e50afe 0x16620eec4cd0a42 0x1c7c4ae811500b6 0x52a02dcc33185e))) (q (q (w 0x2854480895b06f6 0x15fc317805b1322 0x3e4310862b01ca 0x133409b86d70a2e) (w 0x296c21c405b83ba 0x4de1fe84cd0392 0x151c09b857f1761 0x44425a85b300b6)) (q (w 0x4dc49d852101ca 0x394290805b0a8e 0x16cc31584b50222 0x4dc271893a80b7) (w 0x16c33088df00ae 0x18ac25a811101ca 0xff429085b30a2e 0x16c1a4883080b7)))) (q (q (q (w 0x15fc2ba857d0c56 0x160c228405b81ca 0x1a2c44a40e58aee 0x1f14088cadd05f2) (w 0xbaa09bc87910de 0x874177414b89fe 0x1884496845f0d36 0x72627f82e51852)) (q (w 0x1a5434f80ad05bd 0x162c6e98d9e83bb 0xfe2143c05b1b8a 0x64445742af80d2) (w 0x344635859885bf 0xdac5c98913063a 0x26a4369851b099a 0x162c2cc42f98c26))) (q (q (w 0xbe630989a905f2 0xed41a4cd9f18a5 0x322c43b87eb0832 0x16c4cc894500f6) (w 0xf9430989a90d72 0x133428d80f90a2a 0xd244d4436b8da6 0x37144d543498c26)) (q (w 0x2f440cc871f0632 0x1dc16c88a30622 0xf546908419075e 0x21dc3f58349076a) (w 0xdac10086111916 0x1454203897b07ca 0x1b4c48980f90206 0x16d4475805b1332))))) (q (q (q (q (w 0x146c39c85af197a 0x184c4d486b9099a 0x26a435c810c8693 0x2682086c3490c26) (w 0x101c63780f9015e 0x15f408681fd09e2 0x1ce42d78cbd0d72 0x184c4d484cd0a36)) (q (w 0x331c1fd40af85f2 0x2c646608d8708da 0x266403d860b1342 0x13ec4d289950c2a) (w 0x32f44a284450bfa 0x1dbc2da88eb0b5e 0x1fac4388a8510f2 0x185c2d986db10ee))) (q (q (w 0x2bc4cd86a70d72 0x4da086c6131352 0x380a09bc1eb0d92 0x3e417e868d098e) (w 0x1cdc47585b50a22 0x1f14353852103d6 0x10a44388a8510f2 0x7f6364805b1336)) (q (w 0x23ac26385b51c05 0x1f0444a81030d12 0x2a1456e81fd07ca 0x1a9c214887110de) (w 0x7ac364805b1336 0xbe61a288dc83fb 0xfba17ecac5025d 0xd1635a8abf150a)))) (q (q (q (w 0x32521a4c72913e9 0xa844ff436b9082 0xde64c2894f0f1a 0xde61bc805d05f5) (w 0x187c0248bcf004d 0xde417d894f00ba 0xbee00084f88093 0xbec1eac00113fd)) (q (w 0xfe65518a0a87df 0x13244c243fb813e 0x9944ff440785fe 0x117e1328a0a887b) (w 0x7ca245ce271321 0xddc48a404f809e 0x10220f9c8790ea6 0x1b3c29185310ce6))) (q (q (w 0x297c346878486ef 0x175c0b2806a8813 0x10ba035c6990a1e 0xdda0b2c5a70b5a) (w 0x1e0a1bbc6130876 0x940e384c1076e 0x2a1448a84df09ba 0x954128402590e2)) (q (w 0x9461a5870e838f 0x31fa12ac5831581 0xa8225bc631155e 0x173428744c780d2) (w 0x1c2c38786910d32 0x138e1c783a08993 0x44210862f0111 0xff40ce805907c6)))))))) (q (q (q (q (q (q (q (w 0x16c29081250946 0x2e005825e89db 0x18a404485f30841 0x2c02c84ed0022) (w 0x128c28b819d032a 0xbcc329812507fa 0x2a0466640898a42 0x27c453a8a3906f6)) (q (w 0x112212fc2c30d8a 0x132402c8705002e 0x145c49781950016 0x148417983fd0946) (w 0x10a447940598112 0x2afc51f8871028a 0x1b7412f854b0f62 0x1c3c535832909fe))) (q (q (w 0x16409281950b06 0x171402d85210112 0x5fc02cc6c50722 0x1e1c00087948113) (w 0x14b42ce80590112 0x16404487870c5a 0x1b7402c83d48113 0x149c2bf865f0d22)) (q (w 0x22602c817f0112 0x18b4092c17f07a9 0x41bc425f80b2 0x97c044805905e6) (w 0x339c07b89fe80b3 0xbcc203832908c2 0x16cc1728089832a 0x15fc4b2857f0b26)))) (q (q (q (w 0x2242538cc484bf 0x58434c84cd0e1a 0x15fc218805904be 0x14a428d83d48113) (w 0x22428d817f0112 0x5fe0db8a968113 0x285212fc4f711f1 0x2d346d143799772)) (q (w 0x1a45dc879487ab 0x2ee433489e487fb 0x5241ea808907fa 0x22604483d507fa) (w 0x6740ca84e9112d 0x140404486a90d7e 0x1bb2044c0890d52 0x1641798089032a))) (q (q (w 0x21f43098c3c8113 0x43ca89fe87fb 0x13262d7887c8893 0xf562248bb907a9) (w 0x218c00b80130245 0x18cc303866b040e 0x12c40ca839f0cee 0x81e2c186530e1e)) (q (w 0x194c38783290a95 0x1b6c43c87530b06 0x11261ea86a90d7e 0x23b40a6814511e5) (w 0xeec29985e8829b 0x28c447888f909db 0x59c50844ef90e2 0x1404277416793ba))))) (q (q (q (q (w 0x16438782e50c8a 0x21e43a98a390652 0xf5435486bf0db6 0x15dc28086e289df) (w 0xf54354808909de 0x1f14224814d032a 0x1afc04486db10f2 0x1bf20a6c3d50d52)) (q (w 0x9140458677051e 0x58410384591a42 0xd5c1cf875d0c3a 0x21c075819d068e) (w 0x133428d828718d6 0x3741508d9f0b16 0x53426c857f0002 0x16417983d50db2))) (q (q (w 0x11844ff40898112 0x674273408b8002 0x56c1bd814881d7 0x14245dc89f101d6) (w 0x40c0a440eb80b2 0x14a409240eb81d6 0xa1c32982e502c2 0x1a6427f8dc500b2)) (q (w 0x3ac044857f0cbe 0x16cc39c806a81d7 0x612035c6990d22 0x49650a89e10776) (w 0xebc18e815103bd 0x75c00780190886 0x1a4434c806b0ca6 0x164179865f0e1e)))) (q (q (q (w 0x1ae043808909fe 0x48c0a941498b9a 0x5400780190886 0x6c40d682ee829b) (w 0x52a0a8c43901e6 0x30a432540ad815a 0x52e27f85130d22 0x12740d6cbc911e1)) (q (w 0x28720ebc6a7194a 0x75c50a89e10882 0x30a40a58aa906ce 0x34428986910d6e) (w 0x13fc26a8739015a 0x154c07580891772 0x160c0a4814d033a 0xbcc02c808700d6))) (q (q (w 0x101416682ea815b 0x13fc05680f302a2 0x161407584d90112 0x1ac2c18149029a) (w 0x2b61798059010e 0x73c2b882110461 0x19dc32786331552 0x144424284030686)) (q (w 0x2b400680090016 0xbcc0a4814d094e 0x2245dc84ff00b2 0x6540358583010e) (w 0x127428081ac80d7 0x3022056c6bf0d4e 0x20ac50a81030776 0x6d4056890113c2)))))) (q (q (q (q (q (w 0x197c02f869b04ce 0x13fc0ce81950ba2 0x16407580891772 0x13fc092405f80d6) (w 0xd45dc89e100f6 0x2b42e882e4815b 0x16403580eb09fe 0x792035c08900be)) (q (w 0x1afc02f8059033a 0x17e075806b0d4e 0xd41bd807b1cc9 0x27e402c89d50c4e) (w 0x1e5c17984070c26 0x1a42638787032a 0x1ae02f80eb09b2 0x6d445680771811))) (q (q (w 0x110434d8267033a 0x101c03588e30776 0x1e1c30989f9032a 0x1a402f84c713aa) (w 0x22427f80eb09b2 0xfba02cc2f300b2 0xbec3c3405f8c5a 0x1c42b487d880d7)) (q (w 0x204409a8d9d1aa2 0x210c3b78add0fd6 0xeec2ed88451076 0x184c0d3879a815b) (w 0xd40458787004e 0x203a02fc2fb00be 0x1ac46ce83bb06d6 0xae0158b9a8117)))) (q (q (q (w 0x18ac4ea8461004d 0x34631680350c3e 0x2e842e440eb8692 0x13ac386412580f6) (w 0x16320a4c6910ce2 0x1220a5c4310876 0xe8434880db0c5a 0x13415580dd0e1a)) (q (w 0x536075899d124a 0x54601a8e2d0481 0x53419484ff0c5a 0x3ac4ce805d0c3e) (w 0x13fc30f8150829b 0x3ac4ce805d0652 0x398c5c541ad8c5a 0x1e4c21a833b118a))) (q (q (w 0x27dc0a88abf1462 0x4d430f87670ed6 0xd403d89b513f6 0x234c02e861313f2) (w 0x5242f6804882a3 0x5442ce852f09d6 0x267402e840d035a 0x18b40a680d101d6)) (q (w 0x9e30f80268093 0x18b401a80490b12 0x3ac4ce805d029a 0x3461a288708093) (w 0xd2075c2e70841 0x74401a41499552 0x54606d85e4829b 0xff20d6c6270069))))) (q (q (q (q (w 0x2bcc72c413f827e 0x1a2c63241d1837a 0x16ec2dc8e3883af 0x7963528c3683bf) (w 0x133451b854308a1 0xacc13642078802 0x36c1ed82828423 0x8c606e804d1d36)) (q (w 0x9062c2865504a1 0x8f611e838d1389 0x10da128c7251051 0x238441488791446) (w 0x1fdc35284fb0a42 0x10dc0de84b68507 0x330c23a89cc851f 0x1afc5e380610543))) (q (q (w 0x273414788290d4a 0xd43fb84fb1986 0x1841f2813680c3 0xdb402d87fb0852) (w 0xa3c414805903fa 0x1fdc35f84fb104a 0x18601a8cc3139a 0x2b8c2da850111dd)) (q (w 0x20a402d84b507c6 0x1a940308283051e 0x185427d80350fee 0x1863108cc3139a) (w 0xfdc3d082c91045 0x3174433842f008a 0x1d242ed821b10c2 0x2b7431e86210fee)))) (q (q (q (w 0x21bc3e28a851462 0x1fc4214887910e2 0x7ac20683b50746 0x13ec30a88250d92) (w 0x16c3fd86ad075a 0x114315893a808b 0xf82022c3ad006a 0x4de309861f038a)) (q (w 0x1afc0e2c6a30d25 0xeb43778137139a 0x11601a80450ff2 0x69c49886130add) (w 0x86e1d680350ff2 0x1d441b819d01d9 0x21e43b782491b22 0xc0c31087f711c2))) (q (q (w 0x86c37783ad006a 0x17406442499012 0x86c20682491276 0x2012064c3ad1012) (w 0xeb2022c061008a 0x1944ba421b8a0e 0xa842618e0f10ce 0xf8c27085db088a)) (q (w 0x28c410d86210fee 0xd44598871150a 0x209435d83b50746 0x185402d87fb0d4e) (w 0x1f6c03f890e80cb 0x18bc01a8065008a 0x1854412840d076a 0x24ea022c7f7075a))))))) (q (q (q (q (q (q (w 0x18841d680451986 0x188c0e28034808b 0x209435d80450ff2 0x19630f89cd0c16) (w 0x24fc1b1861d09fd 0x13ec68e83b300ca 0xeb426c85f3008a 0x187c4e683ad04fe)) (q (w 0x1384260879880cb 0x16441041c5869a 0x11b40e2421b8052 0x2a143f5820b0832) (w 0x21e443888770ede 0xf743538429088a 0x1ec35d80650ff6 0x188c3058035104a))) (q (q (w 0xe8c3f8861f139a 0x1143fc85c5076a 0x1bbc09b856e80cb 0x273209bc045075a) (w 0x244c54d81c58e4e 0x146c09b893f0436 0xeb4022806507c2 0x11431680c8808b)) (q (w 0x440288210ade 0x24ea032c0451012 0x2014032871f1b86 0xeb402288090002) (w 0x236c30f893a80cb 0x11440480650ff6 0x18ac1f040c9875a 0x236c49d80c9026f)))) (q (q (q (w 0x11440480650ff6 0x4dc2d84045875a 0x942032c0451052 0x2c3c49d40c9808a) (w 0x202403283ad0192 0x43958804826f 0x20a402e89cd0417 0x9262068137008a)) (q (w 0xeb412487291225 0x3b2124c0451052 0x28c43688ae510f6 0x9840d387e7121e) (w 0xeb41da8613104a 0x4dc27d80650fee 0x19439589cc80cb 0x9243fc8001100a))) (q (q (w 0x19609b80451052 0x4dc022820b1051 0x3b63168034808b 0xeb4022893b00ca) (w 0x3244e640458c3e 0x1a4c4e64045808a 0x1ec0c188c10972 0x20a421b86b309b2)) (q (w 0x1fdc27d89131b3e 0x8f2032c0450366 0x18448786d7044e 0x6c43608065123a) (w 0x32601a8243035e 0x19209bc0011011 0x18544e687f90d72 0x4dc06489310c26))))) (q (q (q (q (w 0x2ee449d4065806a 0x70c21b882904fe 0x1140d987f70ff2 0x330c0e240c99012) (w 0xabc40480c91226 0x201401a80650ff6 0x9fc316893a80cb 0x18b42d8406580ca)) (q (w 0x19410d88290193 0x107c4e641af900a 0x10d4399876d0d06 0x11435980f1026a) (w 0x168c01a807b02ae 0x6cc3fb80011012 0x26cc48e41b1808a 0x170421b81b101e2))) (q (q (w 0x20a402281b30002 0x6c60ab80350436 0x24840d881970035 0x89e2758a908417) (w 0x55211ec58909b5 0xd5c35e823d044e 0x1d40d8801b1182 0x248402281b30fee)) (q (w 0x6bc1058837006a 0x168a0aac065100a 0x1c9449d805d0386 0x6bc0648034835f) (w 0x1140d987f702aa 0x2014032821b1052 0x201410d825080cb 0x21f458781368193)))) (q (q (q (w 0x10cc21f84390192 0x2732064c80500ca 0x440241378e62 0x20a4587813682ab) (w 0x11406487fd1b3e 0x3260aa8809100a 0x18209bc21b06a9 0x10fc06480630c5e)) (q (w 0x201403284390866 0x556317803480c3 0x184410804306a9 0x3240318cc3139a) (w 0x10cc21c8e9f100a 0x20a2030c065087e 0x4de4028725026e 0x187c3fb81c301d9))) (q (q (w 0x1fec030813710fa 0x10e4219843f0192 0x10dc414406180ca 0x1fec15781379772) (w 0x324031862d006a 0x19421c8433087e 0x1220d7c80500c2 0x5c03241b18002)) (q (w 0x6ce392826480cb 0x77a105c47f08b5 0x168c1a141df8b6a 0x8f6251831a844f) (w 0x1902121c2d1122d 0x35c06a42498c6a 0x35e31b885a81ab 0x36e2128c63510ad)))))) (q (q (q (q (q (w 0x19ec29942618d6a 0x7c636481f084cb 0x91a12cc6ab04b1 0x1ab453e42478d82) (w 0xd213fc3bb055e 0x73401a42838562 0x72e0e58034839b 0xd2147c2a70069)) (q (w 0x188c01a42a18572 0xac630b8034854f 0xd215cc2bb0069 0x20c01a42a98552) (w 0x1f603e80348107 0xd20e7c1cf0069 0x7ec01a41f983f2 0x806100803483f7))) (q (q (w 0xd20ffc1ff0069 0x84c10740358456 0x76e10981da841f 0x16c20ecc21303b1) (w 0x1641aa4213835e 0x273440282131052 0x6bc0e24213835e 0x17b40678398835f)) (q (w 0x84c41081af0ffa 0x33e03080c9100a 0xc746a381890245 0x14d412286910a2a) (w 0x86c0f484251852 0x18c1d883af09fe 0x10cc0648439087e 0x187c310873f00ca)))) (q (q (q (w 0x18440283b3008a 0x33c30f89cd06aa 0x2734031c71f00c3 0x182067c61f0193) (w 0x1cb44e641238e42 0x18402e83208313 0x273435d8428835f 0x6be55f8871035e)) (q (w 0x273421481f319f5 0x1a0c19b87fd00ba 0x70c0d78c6505ba 0x1fda0d7c061037a) (w 0x3220d7c1af019e 0x3b40d788250c26 0x20820d7c063139a 0x18ac3fc8aa1024a))) (q (q (w 0x3b430f87f7037a 0x1fec309851f104a 0x3b20e2c0c9035e 0x209441081f3834e) (w 0x324309805d1b86 0x1132064c1c51012 0x1fe43fb81bd00f6 0x2734315861f01da)) (q (w 0x1ff4030801b0e5a 0x1b94192401b8192 0x2ea41c38e63173e 0x229c2ed87e7102e) (w 0xf340e8829f07da 0x3b43fc87f700f6 0x12f4363862b0c3e 0xe8c309865b104a))))) (q (q (q (q (w 0x71440486af0fe2 0x3243fe8061066e 0x1ff40c480450036 0x20a200dc0610192) (w 0x6e00d80458246 0x6e00d81af0ff5 0xeec13f8c150c05 0xb44368861f0fee)) (q (w 0x1b1c00d81a71042 0x209431587f907da 0x1fe2030c0ed0c26 0x184c412862b03e6) (w 0x1b445e780448193 0x1843fd80c91042 0x3b44e64045939a 0x6c09b880880c3))) (q (q (w 0x27340678061008a 0x28a2022c0630037 0xb8a030c39d005a 0x237200fc131003e) (w 0x1744d24063981a 0x330c4cc40c99442 0x15ea091c05d133a 0x53a09bc6e906ae)) (q (w 0x139426f868d0d12 0x9120a7c1bd0d6a 0x35620c4c2830552 0x16cc26441af8722) (w 0x2aec6a68540838b 0x84e26685890a3a 0x23ca10dc5230955 0x1962115c9e50b6a)))) (q (q (q (w 0xb5c04c427f899a 0x262019c03303b2 0x17ec34e80310336 0x32442ff40318066) (w 0x17ec33085d9069a 0xc415982630cee 0x9d445c84b108d2 0xa9c0d3899107da)) (q (w 0x27fc50e852713c2 0x14a42be83d304fe 0x27fa018c19d0ca2 0x15f41e9827f0d0a) (w 0xc629480311352 0xc2019c28d0c11 0x73401a40318c16 0x2be05789a28133))) (q (q (w 0x7660d5836d043d 0x364a131c4a51c71 0xf645cd42759b1a 0x19dc21681548507) (w 0xaee2448ce2851b 0x6e73a891b0035 0xb5e07786430a9d 0x9d2171cb0f13cd)) (q (w 0x1546c94275899a 0xae017802a80ab 0x83a017c05100a9 0x464441830b0516) (w 0xcbc601405185b2 0xb1c73187ce80ab 0x19242ac86f5064a 0x21044088c5109be))))))))) (q (q (q (q (q (q (q (q (w 0x1ec43db87b915ba 0x299c16e83c10786 0x12fc36385db037a 0x289a145c2af0d5a) (w 0x1b1c08483f516ca 0x220407c8b6a8213 0x21e43b78329025e 0x1ec0a642e79916)) (q (w 0x1a5c34d84810266 0x365432782e51852 0x1a9c35289e71406 0xdec081815b0a02) (w 0xa34502415b89fe 0x1c2c37586151506 0x13fc2068d951252 0xbee0da8266851b))) (q (q (w 0xa3437484ad04c5 0x33ea131c4ff0e16 0x365430a8a0505f6 0x98c32284ff081a) (w 0x79436d886f15ba 0x1d424e428d8d7e 0xb4c54183a08607 0x98c32a8381051a)) (q (w 0x79436d886f15ba 0x56c47b89290d7e 0x13a445741e589fe 0x362131c6bf0322) (w 0x45c06740d988fa 0x1a5c28c83a9023a 0x30a40b480d90d22 0x280c32782e503d2)))) (q (q (q (w 0x13fc49482630d4a 0x7944eb815b11ee 0x77a067c37f099a 0x13fc1bf80cf193e) (w 0xa9a067c15b11ee 0x367450181178d26 0x13fc329870f0aa6 0x2a0c06c411d8d4e)) (q (w 0x1ba4375850f1c72 0x24a438586910d32 0xeec22e85e884c7 0x98c322864f1406) (w 0x2a14518811d03be 0x14d4353842910e2 0x7944eb80cf13ce 0x1b6427f815b11ee))) (q (q (w 0x275a067c6bf06fe 0x56e1dd811d82aa 0x280c63282650bd2 0xb0c35486450c9e) (w 0x21e43a988711462 0x56a0f2c0cf121a 0xed44968a0318ca 0x794387855309ba)) (q (w 0x28e454b8329036a 0x21c454287530586 0x56e067890d10f2 0x14744eb834d05bd) (w 0x1c3c2c381df04c6 0x22bc1a6811c83bf 0x193c5018c650322 0x279c2a5832903be))))) (q (q (q (q (w 0x1d4c0a288f702b6 0xb0c43c87c50ede 0x33e1bf80cf121a 0x1ae4173869303f1) (w 0x24a443180430706 0x476354837f0dae 0x12a40adc84b0a31 0x19540b481df81b2)) (q (w 0xa841d080db01ba 0x4bc34988af01f2 0x1aa436b8929069a 0x1ae408e837f099a) (w 0x261c48688790ede 0x280a08ec9870086 0x6d41da83bb125a 0x21c4542891509ba))) (q (q (w 0x280c32284ec82d3 0x5a42a982e50e1e 0x243402188711462 0x4744f389870d52) (w 0x3a345014169819e 0xed41dd8753068a 0x24345bd887910e2 0x5a419480430d72)) (q (w 0x33c4c3811d13ce 0x72c35286928087 0x1ae42f880db1406 0x13fc2fb82270742) (w 0x33c4c3804300fe 0x7e412140439252 0x27a03fc2ed08ce 0x192021cae70086)))) (q (q (q (w 0x369a032c00d0026 0x176c1938c95082a 0x33e0688c8a813f 0x7ec275802f0069) (w 0xb4c022870d06ca 0xbc413380ef0d36 0xa8427f8479057e 0x47623f851881a3)) (q (w 0x56a0b4c0f905f9 0x13fc385415b81b2 0x19dc158866e83cb 0x10e392804283f7) (w 0x3c00a80190089 0x562c18577001f 0x1afc4d180291315 0x1a2402540198d76))) (q (q (w 0x137c4bc8ccb0097 0xa44c14227804a 0x2dea121c99b00b2 0xb944398329076a) (w 0x10540e38d0884c7 0x186c19384dd0982 0x268458c8bef0bb6 0x28c456e87eb04c6)) (q (w 0x21bc43b8753150a 0x1bbc645887910e2 0x71e4cc89950d4e 0x10c12186a7022d) (w 0x32f208bc7271332 0x29ac6d684450ae6 0x216432282530c9a 0x28c44828327116a)))))) (q (q (q (q (q (w 0x1b6c43c88710ede 0x265435386ef12f6 0xaa424c42538bb6 0x15cc65e86530d26) (w 0x13e412986d705a2 0x1c9c12186a70002 0x1bbc03282170086 0x1f9c518832684a7)) (q (w 0x1dc384841d0c8a 0x12ec65e88a30dd2 0x90c129848f0962 0x622129c0430e4e) (w 0x10a20c4c6770302 0xc9c518826590e2 0x129c33681890c8a 0x17844d08b1904a6))) (q (q (w 0x71c10b823f022e 0x19436c89991346 0x10c39382430dde 0x27bc30d41178d72) (w 0x98c16d89890c8a 0x21c43a98a851462 0x71e4c08c8b10f2 0xa446c383e511bd)) (q (w 0x22843f583a100ee 0x19b4193819d1086 0x262460386450b66 0xaac17282550e1e) (w 0x197c10b84ff0dd2 0xa44c0898b038e 0x1bbc032811700b2 0x1c9c121800109f2)))) (q (q (q (w 0x62208bc6b90086 0x1c1c18785910cda 0x89a11fc6ef00ca 0x1dbc5428add1b3a) (w 0x21e4438886f0676 0x33e3538c8b019e 0x4c426f804b12f1 0x21bc3b78a8515ba)) (q (w 0x1ec459887910e2 0xbec64a404b8d4e 0x1104407869b1082 0x268458c823f1b3a) (w 0x1f1c067804b054e 0x26544d289991346 0x90c35385c50db2 0x11ac2a986b90e4e))) (q (q (w 0x10c08b8015094e 0x367419d8024819f 0x322c4388a85068a 0x36428740258d4e) (w 0x1a4434c87010263 0xa9c4c485d10882 0x12c150802509fe 0xc4c0898b118e)) (q (w 0x33c02c8029018a 0x161400a846b0b66 0x13e435c81170aa6 0x10c39382430002) (w 0x1ae434982b0804b 0x1c9c12186a71332 0x1232025c0250086 0x16cc25384030066))))) (q (q (q (q (w 0x1ba43358255180e 0x197c10b84ff0d2e 0x16401486b9038e 0x90c37780650096) (w 0x9436980430e4e 0x992019c00109f2 0x1ae4025cd9d150a 0x33e2a989991342)) (q (w 0x1ae44c0804b1311 0x182c06780590052 0x90c01280330aa6 0x10a2012c0430e4e) (w 0x1ae4121815500e6 0x9402186211342 0x43470140338e4e 0x198414988008097))) (q (q (w 0x232433b8add01f2 0x10a44bd82ad10de 0x85c1a581fd033e 0x268c0aa80330bb6) (w 0x194c31089a10096 0x19465e86b904aa 0x21c39382430dde 0x148470185b5125e)) (q (w 0x9425a800109f2 0xc0c0aa40338086 0xa40ce86b91142 0x1c9c121803300b2) (w 0x1522019c043004a 0xcc00a851701f2 0x10c3938243004a 0x30a012c00109f2)))) (q (q (q (w 0x16f40cf8045005e 0x19bc14a86f30512 0x16d40b586eb0312 0x11542318a6b0e12) (w 0x31bc0b08d2108b2 0x19436c82870956 0x15fc48884cd0dde 0x21c6cf858b00b6)) (q (w 0x427c80250a36 0x1c9c05740338086 0x13e401280330bfa 0x13fa019c0430002) (w 0xe4400c82870baa 0x26040ce88a100ee 0x164014802500b6 0x10c00084f90066))) (q (q (w 0x262435284748033 0x6439c8c6f0d72 0x6744c088a100ee 0x21c01980590052) (w 0x133428d805b1b3e 0x10c00084f9004a 0x9608d8da88033 0x240a019c0190b31)) (q (w 0x12e50f8993092e 0x264a039c3ff13e5 0x50a057ca1f034e 0x30b2067c2d901e2) (w 0x64619410d8032 0x1c7c423804a822f 0x153445d404b984e 0x1c7c08680191206))))))) (q (q (q (q (q (q (w 0xcc0218195033a 0xd34104411b822e 0x10c64588790ede 0x1ae408680330032) (w 0x72c34741438e3e 0x1fc1d08d4701b6 0x1ae461386930542 0x46c032802d0dae)) (q (w 0xcc0a1810d0032 0xd740e580da8313 0x71e150807f0742 0x33b409483b91291) (w 0x9d2094c2d101f2 0x146c094875f0476 0x67445d8189099a 0x64021802d0dae))) (q (q (w 0x50c08d86b9021a 0xac408dc71f0066 0x119c135824e8253 0xb41ed85f90a36) (w 0x27cc032811b05a2 0x4a4086807b093a 0xcc0a186b90086 0x153408b402d8032)) (q (w 0x67453788bb005a 0xcc1c880190b8a 0xb638f810d0086 0x65438f8b4d1205) (w 0x10c00c80b5022e 0x196019802d081a 0x12a086c1550059 0x6405a8117032a)))) (q (q (q (w 0xcc016840d0086 0x12e0168615021a 0x12c02d871f00c1 0x64019802d00ca) (w 0xd7200cc0430b8a 0x4843af402d8396 0xd3c016403383fe 0x16002899a805b)) (q (w 0x5c00680130089 0x4e5428408801b 0x12ba00bc3bb06c1 0x15e400740438a16) (w 0x2e00585be8097 0x218a030c3371729 0x70c458406583f2 0x186c1538a14816b))) (q (q (w 0x32e41038d56821b 0x45e28e8a371bb6 0x35600785e101a9 0x9d418f8a37079e) (w 0x1334053875d01e2 0x6f44528ae48237 0x50e2dd87c88253 0x147c6478ddb0235)) (q (w 0x6263678613099a 0x7f60c4861f13d1 0x18843ae80a704e9 0x133428f8c8f1bb6) (w 0x184c0fe89f3142e 0x5ac14341fd8d9e 0x280c4f4816b9222 0xf7c4b181288413))))) (q (q (q (q (w 0x12e428f8ddb076a 0x89e30f8cc3099a 0x22ac22a80790455 0x148c10d8199001e) (w 0x279c4e9833306ee 0x330c27d822713da 0x187c10481bd04de 0x281203cc00d0656)) (q (w 0x1e40764209927a 0x109c3f786130412 0x55c39485530dde 0x280a03cc72908a6) (w 0x8ae30f82278386 0x2ee466189d701da 0x1e639480790477 0x1b3c309801100a1))) (q (q (w 0x11a437582248023 0x9541da87090de6 0x3c09486530962 0x3413c821b03fa) (w 0x62446883350722 0x6240f689e701da 0xf2406a4051873a 0x3c413a831f079e)) (q (w 0x323c6ed875d014e 0x184c26684b90a3e 0x1c8c02840a78d9e 0x330c11589d680a3) (w 0x154c11d805081ab 0x27c2028c0790e52 0x1ca40288a0b02d6 0x1f3203cc0510352)))) (q (q (q (w 0x11a41cb83b51266 0xca445c816f0546 0x2b0c32984b10332 0x12ac480887d06e2) (w 0x24ca078c18f010e 0xe2c3b381b5050a 0xb943278329026a 0x278403d81c3142a)) (q (w 0x3a42078c0f10a42 0x55450a89e1002e 0x5e0cc88b9054e 0x5a0b7c34d0e31) (w 0x282c2a9801781e2 0x6a402880790e52 0x70c50a407980a2 0x2f4418c40f193c2))) (q (q (w 0x182c07889f083fb 0x2f7c107858b095e 0xc2c18481210a16 0x7143298dad14d6) (w 0x4ac10c839681e3 0x2afc3b687cb05ba 0x40c3df87c3147e 0x67c0788991028a)) (q (w 0x7f437983710b9e 0x71419a890104aa 0xe442da88dd0352 0x67c15c81fa81e3) (w 0x194c12a86f301e2 0x16d40e281a90962 0x4a078c3910b66 0x28a43b38a15157e)))))) (q (q (q (q (q (w 0x27842b58d690386 0x282c28d852113e2 0x14403c88dd0e52 0x21c255800e8027) (w 0x7f60d481fb88aa 0x282c03c80f10026 0x4e2a980510e52 0x282c03c80f103f9)) (q (w 0x7f62a980510e52 0x287436080ad013d 0x21243f386b50562 0x272c19a810d0776) (w 0x15ac1538a151442 0x27c44f0855b0ad2 0x4c0fe851b0a42 0x1ca4505807911ba))) (q (q (w 0xf1c279401380a2 0x1e612f898880a3 0x4364cf85611355 0x7f60398561044d) (w 0x83e076861f0789 0x7b44f4821f1305 0x21a45a0841c8433 0x2d403c849b0776)) (q (w 0x8c45f383670432 0x1a6c2dd81970742 0x4dc3868645001e 0x1b3c1ab8e21034a) (w 0x13415585250a3e 0xfca05ac00d0c3e 0x2cc4f442198ac6 0x147c30f80b50432)))) (q (q (q (w 0x13ec00981230a4a 0x3544f340b58aa6 0x4c10780ed016a 0x2d654d85250a3e) (w 0x2dfa086c10d1335 0x187c039421f8a3e 0x17428f821f0ac2 0x1cc11589e680e7)) (q (w 0x147c05a810d00ba 0x1ce07680131536 0xe0c1d083290715 0x1acc0de81ab1306) (w 0x48c0f689e900f6 0x8c471040b58556 0x341ab870d0d36 0x6340e180788357))) (q (q (w 0x1e6076861f0356 0x2d403c821901a9 0x83c02680ed0c3e 0x1b3c00984fb0246) (w 0x14942a9807301a6 0x1e2a03cc00d1536 0x7f205ac1eb0d82 0x43402e841b0c3e)) (q (w 0x1cc069807901da 0x1ce00680130aa6 0x1acc33a87110041 0x1e619e84ce8043) (w 0x34e572807b15f1 0x154c06ac9731351 0x48e2fe8180821b 0x48c50e8c731abd))))) (q (q (q (q (w 0x1340d2887d0cda 0xd5c37881370dae 0x154c086800d0426 0x2562086c0131352) (w 0x31bc13e80d9023a 0x360443986e907b2 0x154c172864f03d2 0x2afc00686d7099a)) (q (w 0x278403d81350ece 0x47600989a90c42 0x46a059c0b313c1 0x333c2788ddb0316) (w 0x2854059811b8a3a 0x154c36b810d023a 0x4360068073099a 0x40c3e1876d1655))) (q (q (w 0x65c48088b9028a 0x36428c411d831a 0xf64637814319a2 0x36044398a6b0dd2) (w 0x34266864f03d2 0x24043b38abf0247 0x278403d8b4d026a 0x14454541378c42)) (q (w 0x2cc010851d143a 0x264408e8137142a 0x4c4d48553021a 0x46a086c073099a) (w 0x46e00686d7099a 0x8c208ec28f1a8d 0x1a6c3488aff06ae 0x1a09bc00d04ee)))) (q (q (q (w 0x5f409984cb007e 0x1dfc29d80cd003e 0x120c3d68abf0eda 0xdec2ed87bf0f86) (w 0x28742d081450206 0x272c0c682b11202 0x1acc13b86df09b2 0x2402003c6c50586)) (q (w 0x1c4c8401f969a 0x13ec06a8a15026e 0x282c00989a90aa6 0x342668116800f) (w 0x2afc0ac82e0807f 0x40c1bd87bf0906 0x33616186c5028a 0x1d9c3d28abf04b5))) (q (q (w 0x20ac43e813508d6 0x1c3c0c886e90ca6 0x9bc4e58a210e1a 0x33ba06ac00d009a) (w 0x1ee43b68117869a 0x278406a832905c2 0x1684066403f807e 0x154c161803f1202)) (q (w 0x4c2ab85651352 0xc1c1608168807f 0x4740fc83290612 0xfc4c886d701b6) (w 0x1acc00388dd1416 0x37408682a7142a 0x1cc4d48553009a 0x122a003c00d0026)))))))) (q (q (q (q (q (q (w 0xa840c68901169a 0xfe00680dd06ae 0x285401f819714a1 0x23741ab855305ca) (w 0x282c00389f10ac6 0x2a8c00980731352 0x2642003c0731416 0x44a014c0590052)) (q (w 0xad201fc5af0b66 0x1d740a94073877a 0x13346ed84f300a2 0x146c2558051801a) (w 0x154c46e856b13e2 0x26a400380291452 0x26a4003819b0026 0x13a06ac40d0026))) (q (q (w 0x3154538871d06fa 0xb1456e8a5917fa 0x4d416781c10eca 0x1b0419f86e10716) (w 0x240678bf6809f 0x13a067c2751b26 0x1abc4e58a21019a 0x24042ae84450b26)) (q (w 0x23740ce882b0b6a 0x287420680291452 0x3540e282a7142a 0x13e00989a9000e) (w 0x13a067c6d7019d 0x4c4d4819b0562 0x2ffc4f8404f800e 0x3560148a2900b6)))) (q (q (q (w 0x12ac028803f0301 0x146c028410d8a36 0x2341df874680a3 0x4ac07d810103ee) (w 0x1d543b3878f0f6e 0x33450a81bd079a 0x17f40288593007e 0x12ac48088b9021a)) (q (w 0x27c428d8195033a 0x154c46e856b067e 0xa451486af1396 0x3544f0804f00f6) (w 0x66c00380131352 0x2ee400380131352 0x130440d4007800e 0x35b42e540138986))) (q (q (w 0x290c3b78717106a 0x13e5a68901025e 0x28fc56e824704b5 0x1d9c3b2876b157e) (w 0x3f43a081170586 0x272c5108007009e 0x7c45a689010d92 0xb0c4f084d30586)) (q (w 0x23741538a150d66 0x1941d0404f82aa 0x47c1c28051860e 0x340284065801a) (w 0x19540ef8ba480a3 0xa8402880db01ba 0x33600684cd0dae 0xec68c8c691749))))) (q (q (q (q (w 0x218c0fc8035006e 0x3345ef80830542 0xc1404c4037801a 0x20c01b83a101b6) (w 0x3415080cd17be 0x19dc2598e42806f 0x37432a814b0cde 0x3406d83830736)) (q (w 0x6d40458a148133 0x7e40418035054e 0xe84028886317be 0x27c450e89e10132) (w 0xa8403281a1006e 0x26445518155001a 0x1c5058a1d009e 0x7c0c680358562))) (q (q (w 0x1140ff830c803f 0x9b407081cd17be 0x5b40b881631532 0xe8406d80dd0caa) (w 0xd5c00f89910dae 0xfe400680350542 0x144200fca0b1ab2 0x240407c8cb9040e)) (q (w 0x14741618b4d149e 0x3451b8621142a 0x2a145938c64806b 0x287201bc6b5157e) (w 0x16244c880210c2a 0x863108a150426 0x26440f581b70249 0x36450e88070d82)))) (q (q (q (w 0x161c5d2860b1972 0x288432781e90246 0x28fc3b38abf1396 0x133403d81350eca) (w 0x17d44c8404f801a 0x2e2c16082c303c2 0x1e4c0278a15086a 0x13e03d81350ed6)) (q (w 0x57c0dd813d0e85 0x2a7c3b9838b02ba 0x14609a8767157e 0x9140ea80970421) (w 0x2e940ad866d17be 0x193c33b82e5084a 0x3415e86d7099a 0x9c43a68e5880cb))) (q (q (w 0xcb40328a15149a 0x126c45c80510652 0x264424784950922 0x24042d08b4d0b96) (w 0x272c5108007009e 0x20d43b587930ece 0x1bbc03d81350ede 0x1a34744892c809f)) (q (w 0x137c50a83b50652 0x1ad40e187ed068a 0x2afc003804f13e2 0x1ec09a8767150a) (w 0x3aa027c9e11546 0xc7c5ef83d10056 0x46c2bc8ba508a2 0x28dc01a89910dae)))))) (q (q (q (w 0x3400f84cd0a3a 0x11c43408a628057 0x57402084df02ee 0xb743dc874f1022) (w 0x75c2f740358d6a 0x112c22387531082 0x1043f98813101e 0xdc3b381bd0d6a)) (q (w 0x108c326814e8083 0x341c01a833b0082 0x200c42a85a10b96 0x22e40c889011946) (w 0x20b4445812f189e 0x28540de80370ece 0x1bbc01589f10c42 0x10344e58a21000e))) (q (q (w 0x7c46e89a9009e 0x6bc5058aa31416 0x1a1c05f402b9416 0x23409585a902ea) (w 0x285201ac13b00ea 0xd5c2c482e50166 0x2a8c4d4802b003e 0xaec28740419416)) (q (w 0x3554348869901b2 0x193c0f482e51852 0x2854551800d06ae 0x1044f885350386) (w 0x2784505802b1352 0x10650581af003e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2072663),(1,1491011),(2,963886881375723584),(3,118205553811509),(5,37887379407770423859189210450857484341),(6,163),(7,14631420108),(8,1121514516997365801),(9,32040334631918460255920197),(10,139103322218702),(11,42041865961419186626155048321906384949),(12,121),(13,40878142403239150797521697701683560568),(15,9150593985082022076456),(16,5132063712970980188446567768170537),(18,2182529575755597087560306168418967103093982491587895640105),(19,9187442435581618495529),(20,1139547060267655288),(21,9150593985084438544437),(22,1139511322648936488),(23,9076770979996406718599),(24,8449622214986440482936),(25,968374534258720808),(26,381161446853441274560809811828981169790989),(27,15385039471619370033193),(31,8449622218285445210325),(32,9150593985087391334453),(33,552186547448562092710214901893),(34,9798992004),(35,983027758704023976658424029188),(36,139104932773974),(37,1139532216055480524),(38,1139531664957227170),(41,104465886683271),(42,1387177412491960373),(44,139103321989175),(45,123709488275657),(46,16711688264),(47,9335079445721493610551),(48,864776898751209525),(49,703224901470836736687841181727),(52,16979255381),(53,139104865665236),(54,126034243265919892595023877),(55,136903559790678),(57,1477227412391010309),(60,1387177408263987241),(62,79723788034088),(63,74356059200793091890380840),(64,1031430429486719028),(67,1139534415481471191),(68,1139534413735321653),(74,123159664631894),(77,138555311251642),(79,267919926185126806106473580162536889818377658462404674),(80,389300641935207681905832873525591345864708),(83,9187469458837173665845),(84,391851654179627039),(86,883921228384465493431780130845),(87,76170812957718852141654057),(88,138555177050236),(90,765078984612942875805329301545),(91,103366375022644),(94,1040435979809603719),(96,8302007727800557142149),(98,7181353014),(100,65977878904896),(101,1062187616245388292750414520349),(103,38219686411669319863469913561688621109),(104,626462647500388965716274348072),(105,3800484182883270303785),(107,33551455035463848864268334),(108,129756265242800),(111,391847256132935688),(113,86321663205428),(114,76472860120872193237770402),(115,117107988783156),(116,86321663090740),(118,2039848),(119,117107988668468),(120,5030594722129024665530321462632501),(122,75264044950195159594098772),(123,423386197755600918),(132,463918595878232071),(135,6287839163020111044943508718927876),(136,8377402724799608844057459527327782),(138,3800484172986658922518),(146,463910897484898340),(147,69520909401230075711832237),(148,3800484180133954363433),(152,609137834143091622829824270512),(159,4645228938148338070026940874424422),(160,389329884951174371177438964367626783047694),(162,170427993727007),(163,1139536614906896436),(164,106115624304680),(166,125905154768936),(168,64986884071752070709035060),(170,1646632),(176,626466576952128180762808254664),(178,15053020597939398524959),(179,1603406825092112469),(181,1139534415213011101),(183,10331293697690531987529),(191,51513832111009303731326392234739572774),(193,3726535066004918345736),(194,9334899233558020784136),(196,76473745560084132473831477),(209,51177630859696522518938014279056539652),(211,463918595274367017),(212,138555109081153),(214,16711983144),(215,16643792961),(216,16980582614),(217,16643792983),(225,454910296507981865),(226,9150598493086072537208),(227,9076667379609367904296),(228,9335083942172886859828),(229,95118829191208),(231,90718635196456),(232,3726512548007251353608),(233,125905692565556),(236,4280108551391263760425),(237,1026915284114505769),(238,557138004968402315688916795444),(242,1139548160517480500),(244,1139536612759576738),(246,116556286443604),(249,1121452937903153207),(250,116011228913830),(253,9335065933273747882199),(256,127005875298344),(257,6510272597),(260,1139537160098857056),(261,1117015317967151224),(262,138553900974145),(266,1396180759362289695),(267,1139531663682060340),(269,1121520017039089871),(270,954875284611965077),(276,47833453682696),(278,11363649248705133223965),(281,1769972931565568044),(283,1013428127953821748),(286,8781663607213298098318),(288,1139534412393979956),(289,1139534415010627648),(290,102266259734690),(292,4021840609816753848364),(294,130302598029444),(296,32946918338680239438708780),(298,139103322087612),(300,1032479775422553786822154231825),(302,139103523487844),(304,3468402264857574285334),(307,103366039732276),(308,1135037413527748797),(313,76171403447234030657413276),(317,1139534415078727881),(319,1013430876867567812),(321,8449581681490282053765),(323,1139534415213011132),(325,2150190464163756914855506216394793),(334,1135037413527888044),(336,12953460776),(338,564567459035597412695129890952),(339,1876008),(340,11879702568),(343,8322211925),(344,1892392),(347,43985364631560),(357,138552828133500),(358,999917878962077875),(360,12282388532),(361,12550823988),(362,97867541938228),(363,9187446939737511731252),(366,169328817643556),(369,1121519466946756692),(370,139103590645948),(372,1107989974219931700),(373,103366039601204),(374,106115557072948),(375,846774597487591476),(376,103365100077108),(378,13134644785966536564809),(379,9076770979996205965335),(380,9150598488138068492316),(383,100066162040855),(384,108505151017481638055821334),(387,104465886920854),(391,139100906020916),(393,3800484177934595563561),(394,1279072875667939357),(395,4422080338314117699579800034803847),(401,1121518367436087446),(403,13134568225872584286281),(412,11806208975237974171677),(418,1878051627853119541),(421,139100905775156),(423,139100905906228),(424,106115556941876),(425,103366039478324),(428,3800421139085892329494),(429,1139548159443443764),(430,103366375276596),(431,1842008532686258180),(434,9335178503470135394356),(441,93096475552692756757782569),(443,1121520016971981000),(444,1026944424527986788),(448,869299742987010207),(452,860288145685758111),(453,32988905897992),(455,105015575683230),(457,1540295950055694355),(460,1139531664957300788),(462,138555176222816),(467,1139533865390080096),(468,8707894651364685422644),(469,990910679572586548),(476,1031441424602669108),(482,68916594038346598693904425),(485,1139528367697477686),(491,76473007717344430653481012),(505,68916151118271621449981980),(509,16913465568),(515,117659959279639),(517,9076811516241478590662),(520,138549069094942),(521,153936527015941),(522,886464204399436202458544152644),(530,139103590383803),(533,17614360255194815450199064448174727207),(535,15053020595190753755202),(538,454903698096013353),(539,1026874047126208553),(542,136353804124257),(551,123153624596567),(552,8043748802220925706402),(553,138555175993409),(554,1139534415682797773),(555,126035128835749417312296977),(556,1026935627428962436),(559,136354475212887),(560,139104932864213),(562,138555177050177),(563,869298643609600052),(567,13209409044479287631951),(571,76473819180403598176731188),(573,130568047225458517709733902),(576,4787215711312250152694669764755508),(579,1540287703517159497),(591,31133566412661804285370376),(616,8412679184493467844649),(619,1878056575655551012),(622,186923151433796),(625,7121289989249203282078),(634,170978957402134),(638,136902620020800),(639,139101174472756),(641,562982942461566998),(648,999917878962077846),(651,1013428127551529110),(661,4611924736697375571976),(667,9335083923479846879284),(668,9076667379610442629270),(670,8523220018653901873302),(671,126035128804232467466305562),(674,1139511321575858228),(709,1139534415213011077),(711,97868145918004),(712,1139514621251829812),(714,9076662876008936013876),(715,262472608284849956897687650308),(719,138553766740065),(724,1787965338030366724),(731,74960337616120477553459252),(734,8412688192242478899252),(735,4624924244112600568734388795244597),(737,1107986125392363572),(739,74961333785319406343454750),(750,7261909810680282505964770405498952),(751,9335025395928627650612),(752,15436906723),(758,1139516820878950452),(760,8449478085502699847732),(769,292184982837775925727040184358),(770,139101979516980),(775,968380035038961716),(780,7969952822025367101492),(797,20736819208),(799,1139542110049198132),(806,1639378441399271468),(811,1139548159778988084),(815,1139548159443738676),(818,1031422181739896884),(819,1648378493358686254),(825,9076811514592278274183),(828,139102986281012),(830,139102919041076),(862,139102516387892),(869,136352327729239),(870,136347764326487),(883,7859209280796557885492),(888,139103456428220),(897,103364630306868),(909,4353679326865300570120),(922,1751936540138848260),(923,170427993604127),(924,8523409190731657134287),(925,67706967008217210703740956),(926,139098758209588),(928,1823994134176776196),(930,990910679572701236),(933,117110606028852),(935,3514653),(936,14646976032994075500562),(937,3547445),(938,1387177408263913501),(939,35062649189963331959029801),(941,3350797),(944,3481873),(945,7261944473001603889069298668970022),(948,3449113),(950,3514649),(951,3547417),(953,3416349),(954,4683326650489069047411050351887272877389692945),(955,262470492037476332793191841836),(956,3547421),(957,3383583),(959,3514655),(960,3547423),(963,1139547059529613432),(964,15385724089132548268073),(968,9076811514592278274198),(969,3481897),(972,262472305868950137102397882384),(974,1783483730447679532),(975,1819512527466643500),(976,1842030525603495980),(977,74961702855364405498650744),(981,9335047906772287815708),(982,126035018231867610875183154),(983,1333122117302255623),(990,11437512786193771020319),(994,3547447),(1002,15503130696),(1008,1540295949854367775),(1010,735403486688466248008510922790),(1012,3481929),(1034,626472923923357118407934222493),(1036,1787969188669833225),(1038,3514711),(1045,1117002668415320073),(1047,886439425257565840973453123667),(1048,9150598491986426708088),(1055,309521885785527021147976441885),(1056,3481957),(1071,1139531116745236680),(1074,124826092412252981700476978),(1075,13134536697925339521029),(1077,76472860084835697019748486),(1086,1117012568181407864),(1087,3416445),(1089,118209782268051),(1091,15237560108917197619262),(1092,1207024624592855044),(1094,7674750854405274304647),(1100,9187347844052699832470),(1101,484581366350121286672230124211884259655716),(1103,7932955736241568268447),(1107,255046176679795866753950859272),(1151,1333105625097642020),(1157,1387177408733831221),(1160,1139534415213011092),(1164,9150598488138068787264),(1167,1387177408264028189),(1178,153934379532293),(1179,9150598493085333971064),(1184,139103657705574),(1212,841834289473951532704093249542),(1235,117660630098006),(1247,3991994022093203357795497823711395735712972804),(1251,154487558414404),(1256,50583239688200),(1289,484582695882360645701408225311820884754481),(1293,1062963875161702575),(1304,3416421),(1305,423386198426435592),(1309,3383639),(1311,3383607),(1316,229254349103172),(1317,64877494984723),(1324,3383679),(1327,11363577191111095369757),(1333,139104798736604),(1336,13208400242012121243718),(1338,1116958684728524830),(1343,869294790083797015),(1345,106115355779234),(1346,3416405),(1356,139104060145843),(1360,16711876791),(1361,138555109081185),(1375,3416373),(1377,139101979771037),(1380,31133566511758590756855849),(1381,13208364209366475923529),(1389,47189744013587044282383003897085272081),(1390,3383655),(1392,136354475212865),(1394,13134545706772720951337),(1400,1396151622304153638),(1410,1535771458297954312),(1415,16711868629),(1416,1531287651624853572),(1426,106115489980583),(1429,153934379532305),(1433,8412616117598292582454),(1452,11437445230550092947487),(1454,84633957971500629250875414),(1463,138551351017569),(1466,4280059003001081348104),(1477,10920927395334150496294),(1481,9076811516241478590614),(1489,1333105625097642022),(1493,1540287703248609311),(1495,869294790083526686),(1497,9224480048822248685746),(1499,954848893044170884),(1500,16711950551),(1503,3800421132486003834888),(1506,2150128559605231334346751075393563),(1510,1117016415599001628),(1511,136905708282069),(1516,9076811514592278274246),(1519,9150553435095270719608),(1523,109960826789897),(1530,136903425425480),(1533,287234733838021514553998213128),(1534,33551491928950896100589612),(1538,13208620922792378687586),(1550,138552827191382),(1553,4989943235028163120981304092057673),(1556,139105000005820),(1568,106109314777116),(1569,136352327770232),(1575,18790817809),(1576,13134604257418516668452),(1578,13208400242012121243686),(1583,13208332683068834390054),(1587,30239120154632),(1594,1130533264211607716),(1600,138551350796352),(1614,1013431976714764369),(1618,4280059002999739441183),(1623,1860038328989499447),(1631,609133602681357536392912289938),(1632,12101519022650443767849),(1633,16711868617),(1640,9150553421901131186296),(1643,37480722203628425615786028),(1664,13134604257418516668484),(1670,279253416017051656),(1677,1477224663142154281),(1680,1067478469435760772),(1684,1333121018260430853),(1688,1265537886321950728),(1689,26391030824968),(1690,76473671809139382561579140),(1699,869298094457880751),(1703,108203214751035348977262599),(1704,1531279404348096585),(1707,614083549412826601206813065336),(1708,16644571233),(1714,287233222680611878381157646344),(1716,1261144248528338985),(1723,136347495743560),(1728,139105000005852),(1742,1531279404817883209),(1743,1139534415213011140),(1757,180875837481028),(1759,3800484189481279758372),(1761,136904298897591),(1768,1013431976714739913),(1773,990910679573217413),(1776,50583239688214),(1780,3800466176181677662239),(1784,1117016413183123576),(1791,138553900974177),(1793,1013431976714756297),(1815,886400735240481584871197155366),(1821,262470492037476332790507159556),(1822,1022632168554671294810721402902),(1833,188022327492639),(1841,2150190453584401461496005454520324),(1843,4612208482718910226454),(1850,74356280534697629862477956),(1856,136354475253880),(1857,126456051982423),(1858,15033958525),(1861,5839167519),(1863,1117016413317300240),(1864,27917885457),(1868,1116998820997038176),(1879,1139547607807819828),(1881,136354810757222)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2676430 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x22e2010c0211545 0xdc3b38c4f032e 0x26a40038621142a 0xac020802113e2) (w 0x282c0d78a0b003e 0xcfc31d890a803f 0xef46dd80728043 0x145c3c8800e8057)) (q (w 0x3412240378a42 0x13e00683808083 0x1642028c00d08cd 0x344354065801a) (w 0x20e006836480e7 0x1142045c00d1505 0x343734097801a 0x2ce00684768133))) (q (q (w 0x13205fc00d0711 0x3410b404d801a 0x35600685f0819b 0x39d206dc00d03d1) (w 0x3407240dd801a 0x396006815081c3 0x34200dc00d0035 0x340e340d1801a)) (q (w 0x36006807e81d7 0x29d2010c1030041 0x1ec451f85c5028a 0xa451482c3123e) (w 0x26a45e6801f1352 0xac4067407f803e 0x105c4188c9c819f 0x1bfc32285e701b2)))) (q (q (q (w 0x2afc43f87e905ba 0x4ac50a87670ed6 0x102c07c83e5054e 0xa8435780071726) (w 0x237419f86d713c2 0x28a403f89910336 0x674415851b0052 0x11ea07dc01f1352)) (q (w 0x2f140d183eb0926 0x1c541be8179011e 0x1b43ba815d02be 0x1dbc3b48773157e) (w 0xcfc357812b0ece 0x1b407c80ce80db 0x71401f8445142a 0x20ac07d85930f46))) (q (q (w 0x6540ce89011172 0x272c51080070a36 0x26440cd88dd13c2 0xa451486e100fe) (w 0x3a42036c01f1352 0x1c03689f1068a 0x66c46e833f13c2 0x67445c80291452)) (q (w 0x1b60aa801f1352 0x24040cd802111b9 0x26a40148a29032a 0x1b403d8991003e) (w 0xdf42d680a08043 0x234048824904a2 0x1e402a86ff027a 0x21fc3bd815d02be))))) (q (q (q (q (w 0x1d9c3b28773157e 0x1b8419f86af0256 0x2e4c3d1803e80ff 0x1c2f1807f01f2) (w 0xa451489cb1442 0x8436b806d00f6 0x67445c81951202 0x7c4d4819b11ba)) (q (w 0x57c05d80348043 0x1d843b6874f02ba 0x7443aa87b70f72 0xd619f807b037a) (w 0x237401a80211429 0x674480819b1172 0x272c5108007032a 0x7c4d480291452))) (q (q (w 0x35a2010c9e100da 0xcfc01ac3450ece 0x26a40148a29000e 0x1b401089f1003e) (w 0x8600f89a9179a 0x8c4df407f8c42 0x2b942ed86c117fa 0x19243238d770047)) (q (w 0x288400386e10dfe 0xcfc20686af1396 0x28540148a2911ba 0x57c031813b0272) (w 0x21043a7888502ba 0x1edc3dc875315ba 0x28540de87550f62 0x1c46e833f00fe)))) (q (q (q (w 0x240403680291452 0x7c01089a9032a 0x8600f89a90336 0x15fc2df80f10a25) (w 0x27c4266851b0b16 0x7ea031c021003e 0x1b628d857f007e 0x34d203fc7230041)) (q (w 0x18c2c58d9f0afe 0x3402031c01f13e2 0xac43ac8a1d1112 0x297c0af82c71032) (w 0x1de4420807100ee 0x204c40789d10ea6 0x27844e58d9d0776 0x28a203bc6b3066a))) (q (q (w 0x1dc031807f80fe 0x1c46e82a7142a 0x271c0b740638042 0x1c0b589f10776) (w 0xa9c50a81a9003e 0x18e4f0802100c6 0x7ea01ac03513e1 0x146c010857f01e2)) (q (w 0xcd401a807f003e 0x18c010800711ba 0x5ac00b89f0806b 0xd4010801f0b0a) (w 0x55401ac0210352 0x1de310803480c7 0x1d6c0638b2b0125 0x193442988590e6a)))))) (q (q (q (q (q (w 0x31441e083c304ae 0x185450e8ae50f5e 0x57c0de86b51396 0x21043b6874f02ba) (w 0x8b43db87b90f26 0x1c3778077142a 0x7c01a805b13e2 0x8446e833500c6)) (q (w 0x161400b406380fe 0x18c02d89f10042 0x840d4801f006a 0x4ec09c8022802f) (w 0x5740af8257027a 0x2b74420874f18a2 0x1ec43db87b90782 0x6f435a82dd0252))) (q (q (w 0x130c1f88596803f 0x20d426f8d1b0b96 0x1dac3b78a850fd2 0x274409a83b70ece) (w 0x353a010c02b00f6 0x2b7426f89790d12 0x1d9c3b28491150a 0x274409a8021081e)) (q (w 0x1372010c6c100f6 0x4c68d4023960a 0x1dac54287e909be 0x4e03d80230ece) (w 0x1f1436081eb02fd 0x41c4bc402b8ea6 0xfc2be800e806b 0x2c3c00b403f8b66)))) (q (q (q (w 0x204c428876280c7 0x1ad4360802b03d6 0xbcc0018a1113d2 0x1fe550898880ef) (w 0x5a00fc335003d 0x10d4507408d81da 0xb0c30f805d0c26 0x3c17b871a811f)) (q (w 0x20540c4885f0b0e 0x1743678a1700f6 0x147c266808d0586 0x2340f58313002e) (w 0x187c04787210d92 0x27aa047c08d002e 0x184c048ca0f0386 0x204c33180348127))) (q (q (w 0x1ad401580770e36 0xb0c50889e900f6 0x1b240f582f30006 0xac35981d88057) (w 0x234003808f0126 0xae00b861f00ba 0x26f44f486b50041 0x398c3c98b8a8043)) (q (w 0x10d41df824b0ed6 0x34c1c58d33026a 0x26c401ac07b037a 0x17406280210386) (w 0x187c01580630126 0x174046800709f6 0xc4c5014021802e 0x173400583228057))))) (q (q (q (q (w 0x13340ca819b014e 0xac4c3400b8a3e 0x147c550800b140a 0x70c4f3400b8c26) (w 0x174015cbb91406 0x5c010861f0016 0x2c3c1e2400b811a 0x23400b800b0c3e)) (q (w 0x2362010c7290017 0x1de50782090306 0xae076861f0055 0xfcc00f819311e1) (w 0x276c4ee89ad0332 0x1eaa00fc9d90c26 0x1e3c55f8789045a 0x2f9c45482a30446))) (q (q (w 0x27644e981bd003e 0x3b430f802b13ae 0x5c010806308a6 0x5c661800b000e) (w 0x27fa005c43d000f 0x7e00380178d9a 0x8609f803110f9 0x27fc0b981b314e9)) (q (w 0xcfc281402b800e 0x8bc14081408063 0x11c3b8885d0cce 0x104c3f083930e3a) (w 0x1d943bf881d1122 0xf9c65787c30f8a 0x2a4018837b028a 0xc62d586e1020a)))) (q (q (q (w 0x41419f85ab01ed 0x1c4ff802b1202 0x2c50580291452 0x2c74c402b9352) (w 0x2e01588dd1352 0x1c7437d837d0345 0x24d403c805517fa 0x20743b78753111e)) (q (w 0x394c2b38559103e 0x41437085ab04c2 0xae25f81090d5e 0x7a023c76d16b9) (w 0x3742005c00b0e46 0x14fa00fc7870afe 0x1e1a031c5a5027a 0x42c4c5408d8afe))) (q (q (w 0x1c0d8408f8c26 0x1ec15b40938016 0x1c0248c1c814f 0x12450040a98016) (w 0x69c55083ca8177 0x184c4a089d30a5e 0x31e05d82af13e6 0xdca067c1ad01e9)) (q (w 0x27ec4fc89d5016a 0xc0058613000e 0x370c4c240b585e6 0x184c6e1898a81a7) (w 0x33e067898281e3 0x34a07bc0ed0015 0x18ac05489f5016a 0x3dc005800713ca))))))) (q (q (q (q (q (q (w 0x2674013805c8153 0x2a426c80070016 0x1c05d872301ee 0x187c07a40278016) (w 0x2d604984528153 0x184c00381b1015d 0x1c8401380f70016 0x45431089a081a7)) (q (w 0x26644d1897b0216 0x2c30980d300ba 0x262a069c0f7004e 0x184c50289a30112) (w 0x11841e540898016 0x1c04481a7130e 0x22607b80270016 0xb0c018852b1881))) (q (q (w 0x3a0c4d1898b011e 0x34c04480af00f6 0x3dc0058613004e 0x28cc2d58bae8063) (w 0x29fc0d383ed00f6 0x69c4bd802701ee 0x34c01380f70062 0x17431589988063)) (q (w 0xc600580310113 0x1ec106861f00ed 0x184c07b80310e52 0x11844c140778016) (w 0x1c8c4c382af073a 0x2c3948077034e 0x1de07b8031004e 0x275a047c7290061)))) (q (q (q (w 0xe745fa84610c56 0x1dc0478723055e 0xc600580270062 0x3c450280931bfd) (w 0x2c309803105e6 0xc1c1c2841080ef 0x37a42cd8a3301f2 0x1ec45381e107da)) (q (w 0xc4005861f0b3e 0x24c640802701ee 0x16ac519408f80ee 0x281c01a80f68127) (w 0x2c30f8a031372 0x23c03b80311b86 0x12cc00740358016 0x1ca405a800a80ef))) (q (q (w 0x2c0448035011f 0xd405a8729006b 0x187c04840358016 0x22607b800b0c26) (w 0x14bc0188aa10015 0x17140038035081a 0xd4101899a8123 0x2c048805d004e)) (q (w 0x90c1d340918e52 0x18e4565406980d2 0x121c2378bfd085e 0x28ec56e805500f2) (w 0x4d43b38765157e 0xfb403d86af014e 0x12fc08483bd06be 0x1d5c1db835901fe))))) (q (q (q (q (w 0x2a43ab83a50d5e 0x3dc005840d0112 0x1a416586af0062 0xd400380270122) (w 0xa2c0c780608063 0xac31288eb1342 0x268c4ca899b133e 0xc402e89990192)) (q (w 0x1b0c00580f70c26 0x9c04880690596 0x640478035000e 0x146c2bf81fa800f) (w 0x9a42d981308017 0x161c0254027801e 0x287c10488d88057 0xd605f889e8063))) (q (q (w 0x12e4ea82af13a5 0x15608f86d7006d 0x28a2030c00701a1 0x3562034c019161e) (w 0x3bc1414079835a 0x1c0a680608113 0x282a030c06900f2 0x6b4030806d80da)) (q (w 0x1b2030c0690032 0x187c03480191ab2 0x1464668890080db 0x19dc0f5820b18ce) (w 0x1046a3866d1322 0x3641d4848103a6 0x287401586910d2e 0xb9421281e51532)))) (q (q (q (w 0x1334327860b01b6 0x18844f0807b09fe 0x1a40368061000e 0x5a020cb0f0032) (w 0x5e30f80410032 0x106003830f0849 0x5a030c723002d 0x28fc08840698e42)) (q (w 0x13142ae806280db 0x1e6003808880c7 0x146c5c98791007d 0x282c3978016807f) (w 0x65463389008113 0x1c8c4d481eb00f6 0x1884153801713c2 0x23e00c80691416))) (q (q (w 0x13cc339809917b1 0x1b4c39c88310042 0x282c28d808f143a 0x644ff84cd00d2) (w 0xdec06f4021800e 0x1c8c3908a7500d3 0xa9c010807b002e 0x8600c862113c2)) (q (w 0x1e408c81210089 0x22436b851b007e 0x64010899113fe 0x14e41dc8bde807f) (w 0x1b5c01f89a90102 0x644c882d113fe 0x2402010c0070042 0x282c01fc1950452)))))) (q (q (q (q (q (w 0xa9c03d80170e42 0x18844f0802107da 0x1844d4860b143a 0x38f200bc61f0032) (w 0x49450e4021947e 0x72430581b5029a 0x27845518007002e 0x26440d789a90c42)) (q (w 0x2ea030c61f0032 0x644f84079855e 0x22600382668103 0xbaa047c00705a9) (w 0x1c1764091800e 0x29e00382ee8133 0x39a054c00705e1 0x1c07740b5800e))) (q (q (w 0x32600382d0817f 0x13fa068c00705a5 0x1c1a540d3800e 0x36e003834e81b3) (w 0x151206fc00706b5 0x1c05b40e7800e 0x1460038050816f 0x192077c0070b1d)) (q (w 0x1c2db4065800e 0x3de00385c281e3 0x177a07dc0070b8d 0x1c3a840fd800e) (w 0x40600382e881ff 0xd72084c0070bd9 0x1c041410b800e 0x43600386048107)))) (q (q (q (w 0x1862088c0070b79 0x1c31f4113800e 0x45e0038352822b 0x199208dc0070cbd) (w 0x1c33c411d800e 0x49600381468247 0x1af2094c0070cf9 0x1c7574131800e)) (q (w 0x2ce00380b2826f 0x1cea09fc0070cad 0x1c3814141800e 0x516003873c8287) (w 0x8da066c0070199 0x1c3a24147800e 0x536003874a8297 0x165206ac00701a9))) (q (q (w 0x1c1eb414f800e 0x54e003853682a3 0xe620acc007086d 0x1c071415b800e) (w 0x57e003860e81c7 0xd420b1c0070755 0x1c0744169800e 0x5be00381dc81d3)) (q (w 0x902072c00701c9 0x1c0e74171800e 0x5de00381ca82eb 0x3aa016c0070059) (w 0x1c01940eb800e 0x36003800c8067 0x282a003c00705ad 0x1b2403641798032))))) (q (q (q (q (w 0x187c505406d83d6 0x2ff20bfc0610032 0xa7c300855b0ad2 0x19fc34582c912f2) (w 0x41c57883e90442 0x28fc56e806d0f26 0x1d943b58d0d150a 0x27846b4807b0ece)) (q (w 0x28a409288dd0c42 0x7ac00c89f11442 0x1b1430f8003002e 0x3a4022406d86da) (w 0x1b400c8eb281d3 0x5fc15387230c3e 0x41e1bd8ca480db 0x66c46e856b14ea))) (q (q (w 0x16451486ad00c2 0x644f8806d1352 0x1860bf861f002e 0x2642036c6c50429) (w 0x186030861f0032 0x28720bfc39d1451 0x1e43c341819772 0x1bc4ff41838596)) (q (w 0x1ab473382f880df 0x6264ff84bf0306 0x187c040c0170101 0x1d46988c4e8317) (w 0x66600c8ae08323 0x19b40a88bdf0621 0x1a5c37481150526 0x3246c082e5019a)))) (q (q (q (w 0x2f1208ac0610dae 0x13740ae846b076e 0xe5408a8553002a 0xa8c45c84bb0cee) (w 0x31414c829b053e 0x193c4e582f309f6 0x2a143b989e111ba 0x62c0928d690ece)) (q (w 0x45615380610c42 0x29c092c21d18e9 0xca40da82551852 0xdc408a839711fe) (w 0x278432780c9002e 0x1db43e8876b0f26 0xa9c03086211ad2 0xa9c1518e8e822b))) (q (q (w 0x20c12a812482a3 0xd411a80db02a6 0x2e8c47f81e1036a 0x1e4c08a890102a2) (w 0x1044f08d690ed6 0x64514864f0c42 0x66403080c9002e 0x1da01ac723054e)) (q (w 0xd2020c0c30952 0x1ac16540358c3e 0x187c3918035002e 0x1600289a8806b) (w 0x48407880d31545 0x282c06a86d70202 0x18400c89a913fe 0x213c717406b806a)))))))) (q (q (q (q (q (q (q (w 0x32c6f080130d12 0x2f9c4f08d6916ea 0xa9c2f1819d0c42 0x15ac356860b143a) (w 0xd44d480291452 0x3c408e832911ba 0x3e40908bdf03c2 0x1b0436b81010612)) (q (w 0x26a450e89ff01aa 0x314040806b0032 0x18430580c905e6 0x3a040c14013806a) (w 0x13ec00b801913e2 0x66c0c440618026 0x644f88901020a 0x4c27d80611232))) (q (q (w 0x12030c035002e 0x4c27d8035002e 0x1840ca845e800b 0x187c00c80050026) (w 0x1ae43628990800b 0x5e6ac81788027 0xd60a681170089 0x18605a80bf0089)) (q (w 0x1ae05f8175011d 0x11405a8119029d 0x1b5c064803300d6 0x514073804480d7) (w 0x206069814880ef 0x114041c1750151 0xcc00680348153 0x20a006c0c90dae)))) (q (q (q (w 0x2eda01ac045017e 0xb408b853900ee 0x32436b80330212 0x53401a407781a6) (w 0x195454c8088806b 0x34c040804f02ee 0x20e07180e8809f 0x2d61e18b1110cd)) (q (w 0x30e1a083310f41 0x27e56e87e9013d 0x1d943b58a1d1462 0x1a4409686090ece) (w 0x37c3788b250cda 0x154c2af8555009a 0x3c35886ef1396 0xeec09480d31586))) (q (q (w 0x20b2065c005142a 0x101406585cb1492 0x126c0948ac3001e 0xeec06981971172) (w 0x27fc09889f1142a 0x20c05440cb800a 0x27842d081030196 0x65c0aa89011056)) (q (w 0x1dc0098991031a 0x27fc5058131028a 0x5c1fd80d30032 0x15e425483168027) (w 0x102015c02b0b0e 0x1c3c14886e9049a 0x1f4015804d0236 0x3401a838f0012))))) (q (q (q (q (w 0x13c04082a101a6 0x4e424a8e3a8013 0x19c0388473027a 0x4b40be817b0b96) (w 0x2a143b78781105a 0x5544f08d9d1026 0x1dc2b189910206 0x6842d0800913e2)) (q (w 0x20402783671202 0x28844e5801311ba 0x644ff8a0b142a 0x2600283fb002e) (w 0x36084816d02b5 0x6450581590011 0x4e0768009800a 0x6a00bc0950175))) (q (q (w 0x1b3c36c80c9000e 0x26c28c40078a3e 0x36fc11c84bd0d42 0x140ac402b8242) (w 0x42405b80f2806b 0xd601a8012809b 0x13606980110099 0x133428f80fd08a5)) (q (w 0x280a027c009006a 0x1ec1dd8005030a 0x283406c8cc313ae 0x13c4f380090e46) (w 0xd44cf80131406 0xfa466b404f800a 0xc9c0dc855b0ad2 0x2b46b289d10c06)))) (q (q (q (w 0x26e450186b10776 0x1ec0f588d5140e 0x275c1718067800a 0x281436087231986) (w 0x267c02780090c26 0x27a038c013006a 0x1d943b5855b0ad2 0x1c8c09a807793a2)) (q (w 0x1ac41dd80ad00f6 0x1c66189e713ae 0x235403889870022 0x280c009899f009e) (w 0x28143608a071372 0x140048613006a 0x460f58c66800f 0x3740da802b03b5))) (q (q (w 0x3405b810b0106 0x444c381410192 0x5a40c6814311ee 0x280c36785e102ae) (w 0x17403d8613140a 0x1c58789e70026 0x3600280350012 0x1b044e8856b00cd)) (q (w 0x235450183bb00f6 0x200c250402b800a 0x105443382f50b52 0x2b743f48841025a) (w 0x204c405880f0ede 0x15ac05c8d9d0046 0x13447b839d0342 0x2354015898702be)))))) (q (q (q (q (q (w 0x1ec4f383bb001a 0x1b04003805d161e 0x280c4dc8a050bb6 0x4c0048613006a) (w 0x1e0048017000a 0x13ec0d840098366 0x1c840048b6f000e 0x4e07781da801b)) (q (w 0x13ec0d880af01d9 0x17400382f30c26 0x5e390800d0012 0x26240ad84eb0211) (w 0x8e0028a1700fe 0xe144818105177d 0x2bc06486d11846 0x13ec01181b1143e))) (q (q (w 0x3b403d86130b36 0x31c067402380ba 0x103427d80790046 0x1c006800900ba) (w 0x285a004c721002e 0x1a006c00504ba 0x226a00bc009089e 0x6fc69487ad098a)) (q (w 0x8e518874101fe 0x5e200bce85002d 0x7cc003402b8012 0x1740048613140a) (w 0xc2201ac0170056 0x317c47b81e1070a 0x280c51d8add1756 0x1406480070012)))) (q (q (q (w 0x41444c88f6809b 0x1d9409680c901f2 0x1b44076807b009a 0x1745028035130e) (w 0x1c00b802b0c26 0xa8c0c840078012 0x27dc00c83788013 0x3200bc005000e)) (q (w 0x36391801709f6 0x370c07681a71311 0xae0028613141e 0x23e40158e8b13d1) (w 0x344d0805d032a 0x6450a8007002e 0x129c50d400d800a 0x5e03280150e0e))) (q (q (w 0x1614086821b001d 0x5a007c62b06ee 0x1a00bc065055a 0x1f9424f402b9772) (w 0x13604c84e2806b 0x142668111197d 0x15622a8054809f 0x220c05982011765)) (q (w 0x45c02284d50232 0x32436b8033005a 0x184039402d800a 0x29ac01780408067) (w 0x1840cf82a90156 0x217c0328d2108c6 0x367c488857f02c2 0x146c0a382870b16))))) (q (q (q (q (w 0x19e0028155099a 0x28fc6a8868d0f79 0x4bc3b38765150a 0x5cc081806713e2) (w 0x2ee40aa89e100b2 0x20aa033c5c502fe 0x1c60aa8bb90326 0x1064344846d1425)) (q (w 0x1f441cb8d51083a 0x156c5428a310fd2 0x1d9c3b5876d0652 0x1c409a818513a2) (w 0x23744f886b10776 0x24042da818f0016 0x2ee40aa89e100ce 0xbcc00185c502fe))) (q (q (w 0x2b0c0e28e0280cf 0x1442038c58501b2 0x25c0488117176e 0x16c12a81c502de) (w 0x18ac0388521010e 0x3152039c5c502fe 0x19dc0f586610602 0x71430a8653143a)) (q (w 0x5c1568e030b26 0x1c40cf807300ca 0x1b14179862b096a 0x1c2e2817f00b2) (w 0x1e60ed808880e7 0x5c409f869b022e 0x10203ec00501b2 0x29ac01780ab055a)))) (q (q (q (w 0x34842318061033e 0x24442bf816100ca 0x1334143858b1b3e 0x2d62017c005010e) (w 0x7b44e9804189ea 0xba03fc10306da 0x44018402f8a36 0x2374467861300f6)) (q (w 0xce2008c0070b8a 0x2d40b3810f053e 0x2a145188a3f0fa2 0x4bc3b387650eda) (w 0xbc03f86b10022 0x1640b9810300e6 0x1b141b6806700fa 0x1400385c502fe))) (q (q (w 0x194336823c8023 0x145c1668117030e 0x115400a80e11aae 0x148448085b51c06) (w 0xc62e2817f0c56 0x1ce09a80ad00ed 0x1ec1dd88fb0d62 0xbc478861311e6)) (q (w 0x5fc48088bd11fa 0xd45d140778b8a 0x1ec0c988ab0546 0x7b44e9852303d6) (w 0x1e6201ac5b513e2 0x33041cb846d0546 0xca42ad85690832 0x6144e887e90fa2))))))) (q (q (q (q (q (q (w 0x1ec1dd876b0eda 0x28844f088dd1ad2 0x22a40f5800880ff 0xeec4e8400993b6) (w 0x154c5f380090103 0x184c29181fb0326 0x16d4005803500fe 0x1f4008803100ee)) (q (w 0x1b14006836d00ce 0x171400c817f00b2 0x261798003000e 0x24008c1371351) (w 0x171400c817f00b2 0x2b404f4009800e 0x1dac2ad85690d82 0x4bc6f08a1d0eca))) (q (q (w 0x1ac41dd80f90562 0x3644f880f711ba 0x1b5c016806b00ca 0x5544e589e11322) (w 0x17140bf800d1772 0x332016c391000e 0x1b5c28b801501ee 0xec01c80a6802b)) (q (w 0x12d412a80970842 0x712018c521010e 0xc400b8e030086 0x67c00a8bdf010a) (w 0x5fc315852100e2 0x15200ac0c90b8a 0x14844c880150b6a 0x562e2817f0c56)))) (q (q (q (w 0x27841dd807b0309 0x5ac06c800f13e2 0x27c41b8807e801f 0x1c2e289cb1202) (w 0x2ccc0394017801a 0x231c360807b0d62 0x262c00189811306 0x5c30985231542)) (q (w 0x5fc006800f005e 0xe4400a802d0b8a 0x1dda007c005000e 0x6e420c8a1d07d2) (w 0x19426b87e90a7a 0x156c2b4836f06d2 0x1fc0c287670ed6 0x47c1dd813513a2))) (q (q (w 0x23744f8807b0192 0x17144e589e11322 0x274200bc00d000e 0x260c2a9807b1666) (w 0x148c55081fb1302 0x16d40c7800b002e 0xe440168015001e 0x1400385c502fe)) (q (w 0x445dc80288017 0x5fc00480c50016 0x2600385c50032 0x5fc004804913fd) (w 0x2600c80070b8a 0x40c5ac80470f85 0x602005c1951202 0xdec0aa800b0faa))))) (q (q (q (q (w 0x1c8c4d481951202 0x22005c007081a 0x164c443400f8e46 0x19dc2eb87650cc2) (w 0x58c69084590256 0x14003851b04fe 0x7bc37c8ada8023 0x1dcc51880210bd6)) (q (w 0x6d409587670eca 0x19b42ed80510112 0x19dc50e86950cc2 0x174c2358739009e) (w 0x154c41887a3053a 0x67445c882b0022 0x1b8437784cd0a36 0x288400186c50d56))) (q (q (w 0x40c17982a1009a 0x24040cd88dd06f6 0x460028007032a 0x444f8856b020d) (w 0x6540cd890111ba 0x35a008c6ab000e 0x340438e80a50146 0x28c43bd8a5902fa)) (q (w 0x175c3b387650b26 0x376c1da84590256 0x15b42ae86f704fe 0x3435586e10aa6) (w 0x40c17980030d8a 0x1c28d84cd06f6 0x30c56d4015800a 0x1cdc2d6816503c6)))) (q (q (q (w 0x1dcc22b8a3f0eea 0x4ac3b387650ed2 0x40c03d82f30006 0x237445c801506f6) (w 0x1c5108147033a 0x2784006801100f6 0x1a346a840039202 0x1d945428a3f00da)) (q (w 0x40c03d81330ece 0x44480800313e2 0x2c4f0800f1352 0x65400c800d0012) (w 0x64003800f1352 0x37c400340038056 0x49a005c0190012 0x39401b80f70566))) (q (q (w 0x1c30a84b50dae 0x1f7c18a8232801f 0x20bc2ee81e710ca 0x164c38985ad0c02) (w 0xc22008cadd0d82 0x2841b38715180a 0x1dcc3bd8add0022 0x2cac00e87670eca)) (q (w 0x22e400780f917be 0x554139819d107e 0x1b042ed87231352 0x18544f88a1d0ad6) (w 0x1c206805b0a42 0x272c35586e10dde 0x3e46e86d70192 0x23744f8856b0101)))))) (q (q (q (q (q (w 0xe7c2ba80268023 0x45c05f81630182 0x133428d81110036 0x26a40ce882b0022) (w 0x2c00789e10e46 0x264448080c90dae 0x1bbc00c800d000e 0x1400180c50012)) (q (w 0x310a005c0071772 0x2c5dc817301f6 0x2400c80070006 0x18ac26880ec8007) (w 0x2e00286d1179e 0x3b2007c195134d 0x1c8c4ce805d0082 0x2447a840706f6))) (q (q (w 0x27fc005898500de 0x3c00180070032 0xe00180070012 0x1c2e2800102fd) (w 0x2600180190e46 0x554034819d1055 0x2e00381951202 0x278441583ed007d)) (q (w 0x3ac36a8a1d02aa 0x26a40058991033a 0xc00380190012 0x67c04e888c8017) (w 0xcc00f8163126e 0x278425a852704f6 0x17c06681230262 0x6a4002808d0f0e)))) (q (q (q (w 0x264427d80070722 0x1e2007c0030032 0xacc1cf80d102c6 0x1a2008c0050116) (w 0xc0ce88b900ea 0x3c4d489011322 0x65400c80070016 0x64003800f1352)) (q (w 0x14009808e801f 0x18042158a708027 0xa5c68086610c8e 0x2b742788057076a) (w 0xc1c12c8a3100c6 0x176c3b3876503ea 0x14450e8b2b040a 0x4402283a1017a))) (q (q (w 0x324510814b02c6 0x1e7a008c6ab020a 0x28c12c879d0046 0x5ec0be813b014a) (w 0x1b8417989cb1442 0x340148a290d56 0x1e4c3bd87671496 0x18401e86890ed6)) (q (w 0x12f429381130026 0x2cac3b28a3b0a0a 0x1b0c2d5819d1172 0x237474589f1020a) (w 0x2c06486cb0336 0xc4808007001e 0xa9400840158032 0x541b3837500a6))))) (q (q (q (q (w 0x149c089801300c2 0xa4514800d096a 0x66c46e8e8b13e2 0x12f403a803f07ca) (w 0x2cac3b28a3b0a0a 0x1b2c003819d1172 0x16ac005800f0192 0x6448081050d86)) (q (w 0x92007c0050006 0x3c4f083e708ae 0x18c51d85050d12 0xfc3b387651462) (w 0x1aac45c80751656 0x66c51488dd033a 0x16ac08286cb0052 0x1b0c00680071202))) (q (q (w 0x272c510800b0006 0x4001400b8032 0x2c0ca89a90352 0x3b4000c019000e) (w 0x1402f83ca8017 0x42308464801f 0x18ac0004011800e 0x2c4007804a8027)) (q (w 0x1c00880130e46 0x3e000800309f6 0x268c0ca806911f5 0x1ec3098007034e) (w 0xbfc04988e88023 0x25ec4c583ed032a 0x4c27e807b0022 0x1c00086130006)))) (q (q (w 0x2fea007c00f0016 0x176c1f68ac90dee 0xeec3588003055e 0x23ea006c07b001a) (w 0x344d181951d16 0x2f3c07a800909fa 0x2c00786d10c56 0x13ec00380010c26)) (w 0x50006 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h10 h12 h28 h44 h63 h64 h80 h92 h116 h120 h122
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u16 := (R u80 Z777 80)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2676430 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3690,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z971,Z4131,Z971,Z971⟩,Z1800,(R Z2616 u52 52)⟩,⟨⟨Z177,Z3875,Z177,Z177⟩,(R u21 Z1145 21),(R u101 Z1988 101),(R u57 Z2921 57)⟩,⟨⟨(R u12 Z517 12),Z3978,(R u12 Z517 12),(R u12 Z517 12)⟩,Z1367,(R Z2191 u44 44),Z3192⟩,⟨⟨(R u80 Z751 80),Z4053,(R u80 Z751 80),(R u80 Z751 80)⟩,Z1582,Z2368,Z3467⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3735,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1014 u28 28) u52 52),Z4156,(R (R Z1014 u28 28) u52 52),(R (R Z1014 u28 28) u52 52)⟩,Z1866,(R u120 (R u116 Z2685 116) 120)⟩,⟨⟨Z305,Z3902,Z305,Z305⟩,Z1194,(R Z2035 u56 56),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z558,Z3996,Z558,Z558⟩,(R u85 Z1488 85),Z2254,(R u64 (R u63 Z3267 63) 64)⟩,⟨⟨(R u80 (R Z825 u76 76) 80),Z4071,(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,(R (R Z1654 u92 92) u128 128),(R u63 Z2392 63),Z3525⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3780,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1068 85),(R u101 Z1901 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z379 u16 16),Z3942,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1235,(R u57 Z2070 57),(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨(R Z643 u5 5),Z4017,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1520,(R u101 Z2304 101),Z3325⟩,⟨⟨Z901,Z4089,Z901,Z901⟩,Z1729,(R Z2433 u127 127),Z3577⟩⟩,⟨⟨⟨Z141,Z3824,Z141,Z141⟩,(R u85 Z1107 85),(R u101 Z1937 101),Z2806⟩,⟨⟨Z455,Z3961,Z455,Z455⟩,(R (R Z1311 u10 10) u28 28),(R (R Z2141 u10 10) u44 44),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u80 Z700 80),Z4035,(R u80 Z700 80),(R u80 Z700 80)⟩,Z1547,Z2341,Z3395⟩,⟨⟨Z936,Z4111,Z936,Z936⟩,Z1762,Z2537,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3703,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z982,Z4136,Z982,Z982⟩,Z1814,Z2646⟩,⟨⟨(R Z188 u76 76),Z3881,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u85 Z1159 85),(R u101 Z1998 101),(R u57 Z2926 57)⟩,⟨⟨(R u12 Z521 12),Z3983,(R u12 Z521 12),(R u12 Z521 12)⟩,(R Z1389 u92 92),(R Z2195 u44 44),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u80 Z757 80),Z4057,(R u80 Z757 80),(R u80 Z757 80)⟩,Z1591,Z2374,Z3501⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 Z1031 116),Z4165,(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R u37 Z1878 37),(R u116 Z2689 116)⟩,⟨⟨(R Z326 u5 5),Z3906,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u120 Z1215 120),(R u120 Z2047 120),(R u57 Z2950 57)⟩,⟨⟨(R Z563 u76 76),Z4000,(R Z563 u76 76),(R Z563 u76 76)⟩,Z1500,Z2261,(R u64 (R u63 Z3274 63) 64)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4076,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u37 (R u1 Z1677 1) 37),(R u63 Z2399 63),Z3546⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3786,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1077 21),(R u37 Z1907 37),Z2771⟩,⟨⟨(R u1 Z420 1),Z3946,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u57 Z1248 57),(R u57 Z2083 57),(R u57 Z3014 57)⟩,⟨⟨Z657,Z4021,Z657,Z657⟩,Z1532,(R u101 Z2316 101),Z3331⟩,⟨⟨Z908,Z4094,Z908,Z908⟩,Z1749,(R u64 Z2449 64),Z3613⟩⟩,⟨⟨⟨Z151,Z3840,Z151,Z151⟩,(R u85 Z1111 85),Z1957,(R u120 Z2838 120)⟩,⟨⟨Z502,Z3965,Z502,Z502⟩,(R (R Z1336 u92 92) u122 122),Z2154,(R u121 Z3137 121)⟩,⟨⟨Z707,Z4039,Z707,Z707⟩,(R u63 Z1557 63),Z2347,Z3434⟩,⟨⟨Z944,Z4116,Z944,Z944⟩,Z1771,(R Z2562 u52 52),Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3713,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z988,Z4142,Z988,Z988⟩,Z1822,(R u116 Z2677 116)⟩,⟨⟨Z262,Z3886,Z262,Z262⟩,(R u85 Z1169 85),Z2016,(R u121 Z2935 121)⟩,⟨⟨Z530,Z3987,Z530,Z530⟩,Z1393,Z2218,(R u64 (R u63 Z3214 63) 64)⟩,⟨⟨(R u80 Z811 80),Z4062,(R u80 Z811 80),(R u80 Z811 80)⟩,Z1606,Z2380,Z3510⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3761,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1057 21),(R u101 Z1889 101),(R u116 Z2693 116)⟩,⟨⟨Z336,Z3910,Z336,Z336⟩,(R u120 Z1221 120),(R u120 Z2051 120),(R u57 Z2954 57)⟩,⟨⟨(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),Z4004,(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44)⟩,Z1510,(R Z2273 u76 76),(R u64 Z3283 64)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4081,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u101 (R u65 Z1703 65) 101),Z2412,Z3563⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3792,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1081 21),(R u37 Z1912 37),(R u120 Z2791 120)⟩,⟨⟨(R u65 Z434 65),Z3950,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1265 121),(R u121 Z2100 121),(R u121 Z3029 121)⟩,⟨⟨(R Z668 u69 69),Z4025,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1538,Z2325,Z3338⟩,⟨⟨Z924,Z4100,Z924,Z924⟩,Z1753,(R u80 Z2474 80),Z3618⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3859,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u21 Z1130 21),(R u37 Z1961 37),(R u120 (R u116 Z2886 116) 120)⟩,⟨⟨(R Z506 u76 76),Z3969,(R Z506 u76 76),(R Z506 u76 76)⟩,(R (R Z1340 u92 92) u122 122),(R Z2164 u122 122),(R u64 Z3160 64)⟩,⟨⟨(R u80 Z712 80),Z4043,(R u80 Z712 80),(R u80 Z712 80)⟩,(R u63 Z1563 63),Z2353,Z3445⟩,⟨⟨Z956,Z4121,Z956,Z956⟩,Z1775,(R Z2567 u52 52),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3719,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1001,Z4148,Z1001,Z1001⟩,(R (R Z1842 u44 44) u52 52),(R u116 Z2681 116)⟩,⟨⟨(R Z294 u69 69),Z3898,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1182,Z2026,(R u121 Z2940 121)⟩,⟨⟨Z554,Z3992,Z554,Z554⟩,(R u85 Z1475 85),Z2222,(R u63 Z3227 63)⟩,⟨⟨(R u80 Z818 80),Z4067,(R u80 Z818 80),(R u80 Z818 80)⟩,Z1634,Z2387,Z3517⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3774,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1062 85),(R u101 Z1894 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z353,Z3915,Z353,Z353⟩,(R u120 Z1226 120),(R u120 Z2056 120),(R u63 (R u57 Z3000 57) 63)⟩,⟨⟨Z619,Z4011,Z619,Z619⟩,Z1514,(R u37 Z2284 37),Z3319⟩,⟨⟨Z896,Z4085,Z896,Z896⟩,Z1724,Z2421,Z3569⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3817,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1102,(R u101 Z1932 101),Z2796⟩,⟨⟨(R u65 Z443 65),Z3954,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u121 Z1277 121),Z2117,Z3052⟩,⟨⟨Z681,Z4029,Z681,Z681⟩,Z1543,Z2335,Z3375⟩,⟨⟨Z930,Z4106,Z930,Z930⟩,Z1758,Z2488,Z3635⟩⟩,⟨⟨⟨Z160,Z3864,Z160,Z160⟩,(R u21 Z1141 21),(R u37 Z1972 37),(R u57 Z2914 57)⟩,⟨⟨Z512,Z3973,Z512,Z512⟩,(R Z1363 u28 28),(R Z2169 u122 122),(R u64 Z3173 64)⟩,⟨⟨Z738,Z4048,Z738,Z738⟩,(R u63 Z1571 63),Z2361,Z3458⟩,⟨⟨Z967,Z4126,Z967,Z967⟩,Z1788,Z2586,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3691,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z972,Z4133,Z972,Z972⟩,Z1808,(R Z2618 u52 52)⟩,⟨⟨Z179,Z3876,Z179,Z179⟩,Z1154,(R u101 Z1995 101),(R u57 Z2922 57)⟩,⟨⟨(R u12 Z518 12),Z3979,(R u12 Z518 12),(R u12 Z518 12)⟩,Z1379,(R Z2192 u44 44),Z3193⟩,⟨⟨(R u80 Z752 80),Z4054,(R u80 Z752 80),(R u80 Z752 80)⟩,Z1584,Z2369,Z3491⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3746,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1015 u28 28) u52 52),Z4157,(R (R Z1015 u28 28) u52 52),(R (R Z1015 u28 28) u52 52)⟩,(R u37 Z1873 37),(R u120 (R u116 Z2686 116) 120)⟩,⟨⟨Z308,Z3903,Z308,Z308⟩,Z1199,Z2042,(R u57 Z2947 57)⟩,⟨⟨(R Z559 u76 76),Z3997,(R Z559 u76 76),(R Z559 u76 76)⟩,(R u85 Z1490 85),Z2255,(R u64 (R u63 Z3268 63) 64)⟩,⟨⟨Z830,Z4072,Z830,Z830⟩,Z1659,(R u63 Z2394 63),Z3528⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3782,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1069 85),(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z402,Z3943,Z402,Z402⟩,(R u57 Z1239 57),(R u57 Z2074 57),(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z645,Z4018,Z645,Z645⟩,Z1524,(R u101 Z2307 101),Z3327⟩,⟨⟨Z903,Z4090,Z903,Z903⟩,Z1732,(R Z2434 u127 127),Z3578⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3830,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u85 Z1108 85),(R u101 Z1938 101),(R u63 Z2823 63)⟩,⟨⟨Z491,Z3962,Z491,Z491⟩,(R (R Z1312 u10 10) u28 28),(R Z2142 u10 10),(R u57 Z3111 57)⟩,⟨⟨(R u80 Z701 80),Z4036,(R u80 Z701 80),(R u80 Z701 80)⟩,Z1550,Z2342,Z3403⟩,⟨⟨Z941,Z4112,Z941,Z941⟩,Z1763,Z2541,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z983,Z4138,Z983,Z983⟩,Z1815,(R u120 (R u116 Z2674 116) 120)⟩,⟨⟨(R Z189 u76 76),Z3882,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u85 Z1166 85),(R u101 Z1999 101),(R u57 Z2927 57)⟩,⟨⟨(R u12 Z522 12),Z3984,(R u12 Z522 12),(R u12 Z522 12)⟩,(R Z1390 u92 92),Z2214,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z776,Z4058,Z776,Z776⟩,Z1596,Z2375,Z3505⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3758,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1036 u92 92),(R u37 Z1879 37),(R u120 (R u116 Z2690 116) 120)⟩,⟨⟨Z332,Z3907,Z332,Z332⟩,(R u120 Z1217 120),Z2048,(R u57 Z2951 57)⟩,⟨⟨(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28),Z4001,(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28),(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28)⟩,Z1501,Z2263,(R u64 Z3276 64)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4077,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u37 (R u1 Z1678 1) 37),(R u63 Z2401 63),Z3557⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3787,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1078 21),(R u37 Z1908 37),(R Z2776 u56 56)⟩,⟨⟨(R u1 Z421 1),Z3947,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u57 Z1251 57),Z2086,(R u57 Z3015 57)⟩,⟨⟨Z663,Z4022,Z663,Z663⟩,Z1533,(R u101 Z2317 101),Z3334⟩,⟨⟨Z920,Z4097,Z920,Z920⟩,Z1750,(R (R Z2457 u16 16) u44 44),Z3614⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3841,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u85 Z1112 85),Z1958,(R u120 Z2839 120)⟩,⟨⟨Z503,Z3966,Z503,Z503⟩,(R (R Z1337 u92 92) u122 122),Z2156,(R u121 Z3138 121)⟩,⟨⟨(R u80 Z709 80),Z4040,(R u80 Z709 80),(R u80 Z709 80)⟩,Z1559,Z2348,Z3436⟩,⟨⟨Z945,Z4117,Z945,Z945⟩,Z1772,(R Z2563 u52 52),Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3715,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z989,Z4143,Z989,Z989⟩,Z1825,(R u120 (R u116 Z2678 116) 120)⟩,⟨⟨(R Z270 u5 5),Z3888,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1170 85),Z2018,(R u121 Z2937 121)⟩,⟨⟨Z531,Z3988,Z531,Z531⟩,(R u21 Z1449 21),Z2219,(R u64 (R u63 Z3219 63) 64)⟩,⟨⟨(R u80 Z812 80),Z4063,(R u80 Z812 80),(R u80 Z812 80)⟩,(R u64 Z1615 64),Z2382,Z3512⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1890 101),(R u116 Z2697 116)⟩,⟨⟨Z346,Z3911,Z346,Z346⟩,(R u120 Z1223 120),(R u120 Z2053 120),(R u57 Z2955 57)⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z4006,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,Z1511,(R Z2274 u76 76),(R u64 (R Z3290 u56 56) 64)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4082,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u101 (R u65 Z1704 65) 101),Z2413,Z3564⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3810,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1083 21),(R u37 Z1913 37),(R u120 Z2793 120)⟩,⟨⟨(R u65 Z437 65),Z3951,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1268 121),(R u121 Z2102 121),(R u121 Z3039 121)⟩,⟨⟨(R Z669 u69 69),Z4026,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1539,Z2329,Z3339⟩,⟨⟨Z927,Z4103,Z927,Z927⟩,Z1755,(R u80 Z2476 80),Z3619⟩⟩,⟨⟨⟨Z157,Z3861,Z157,Z157⟩,(R u21 Z1131 21),(R u37 Z1962 37),(R u120 (R u116 Z2897 116) 120)⟩,⟨⟨(R Z507 u76 76),Z3970,(R Z507 u76 76),(R Z507 u76 76)⟩,Z1341,(R Z2166 u122 122),(R u64 Z3162 64)⟩,⟨⟨Z724,Z4044,Z724,Z724⟩,(R u63 Z1566 63),Z2355,Z3452⟩,⟨⟨Z957,Z4122,Z957,Z957⟩,Z1782,(R u116 Z2579 116),Z3665⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3721,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R Z1011 u28 28) u52 52),Z4149,(R (R Z1011 u28 28) u52 52),(R (R Z1011 u28 28) u52 52)⟩,(R (R Z1843 u44 44) u52 52),(R u116 Z2682 116)⟩,⟨⟨(R Z295 u69 69),Z3899,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1187,Z2029,(R u121 Z2941 121)⟩,⟨⟨Z555,Z3993,Z555,Z555⟩,(R u85 Z1478 85),Z2250,(R u63 Z3231 63)⟩,⟨⟨(R u80 Z819 80),Z4068,(R u80 Z819 80),(R u80 Z819 80)⟩,(R u80 Z1635 80),(R u63 Z2388 63),Z3519⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3775,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1064 85),(R u101 Z1895 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z369,Z3916,Z369,Z369⟩,(R u120 Z1227 120),(R u120 Z2057 120),(R u57 Z3001 57)⟩,⟨⟨Z621,Z4012,Z621,Z621⟩,Z1517,(R u37 Z2285 37),Z3321⟩,⟨⟨Z897,Z4086,Z897,Z897⟩,Z1726,Z2426,Z3570⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3820,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1103 85),(R u101 Z1933 101),Z2797⟩,⟨⟨(R u65 Z447 65),Z3955,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1288,(R Z2138 u44 44),(R (R (R Z3076 u28 28) u44 44) u52 52)⟩,⟨⟨Z691,Z4031,Z691,Z691⟩,Z1544,Z2336,Z3380⟩,⟨⟨Z932,Z4107,Z932,Z932⟩,Z1759,(R u57 Z2490 57),Z3639⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3866,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u21 Z1142 21),Z1983,(R u57 Z2916 57)⟩,⟨⟨(R u12 Z513 12),Z3974,(R u12 Z513 12),(R u12 Z513 12)⟩,(R Z1364 u28 28),Z2170,(R u64 Z3174 64)⟩,⟨⟨(R Z747 u16 16),Z4050,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u63 Z1572 63),Z2365,Z3460⟩,⟨⟨Z968,Z4127,Z968,Z968⟩,Z1791,(R Z2592 u122 122),Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3694,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z979,Z4134,Z979,Z979⟩,Z1809,(R u116 Z2623 116)⟩,⟨⟨Z180,Z3879,Z180,Z180⟩,(R u85 Z1156 85),(R u101 Z1996 101),(R u57 Z2924 57)⟩,⟨⟨(R u12 Z519 12),Z3981,(R u12 Z519 12),(R u12 Z519 12)⟩,Z1384,(R Z2193 u44 44),Z3194⟩,⟨⟨(R u80 Z753 80),Z4055,(R u80 Z753 80),(R u80 Z753 80)⟩,Z1585,Z2371,Z3495⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3747,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u116 Z1022 116),Z4158,(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R u37 Z1874 37),(R u116 Z2687 116)⟩,⟨⟨Z309,Z3904,Z309,Z309⟩,(R Z1206 u56 56),(R u120 Z2043 120),(R u57 Z2948 57)⟩,⟨⟨(R Z560 u76 76),Z3998,(R Z560 u76 76),(R Z560 u76 76)⟩,(R u85 Z1493 85),Z2257,(R u64 (R u63 Z3270 63) 64)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4073,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u37 (R u1 Z1666 1) 37),Z2395,Z3540⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3783,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 (R Z1075 u69 69) 85),Z1905,Z2753⟩,⟨⟨Z406,Z3944,Z406,Z406⟩,(R u57 Z1242 57),(R u57 Z2076 57),(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨Z648,Z4019,Z648,Z648⟩,Z1527,(R u101 Z2310 101),Z3328⟩,⟨⟨Z904,Z4092,Z904,Z904⟩,Z1734,Z2435,Z3579⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3833,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u85 Z1109 85),(R u101 Z1939 101),(R u63 Z2824 63)⟩,⟨⟨Z492,Z3963,Z492,Z492⟩,(R (R Z1314 u10 10) u28 28),(R (R Z2143 u10 10) u44 44),(R u57 Z3112 57)⟩,⟨⟨Z703,Z4037,Z703,Z703⟩,Z1551,Z2344,Z3432⟩,⟨⟨Z942,Z4114,Z942,Z942⟩,Z1765,Z2551,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z984,Z4139,Z984,Z984⟩,Z1818,(R u116 Z2675 116)⟩,⟨⟨Z258,Z3883,Z258,Z258⟩,(R u85 Z1167 85),Z2009,(R u57 Z2928 57)⟩,⟨⟨Z525,Z3985,Z525,Z525⟩,(R Z1391 u92 92),Z2215,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u80 Z806 80),Z4059,(R u80 Z806 80),(R u80 Z806 80)⟩,(R Z1603 u127 127),Z2377,Z3508⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3759,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1046 21),(R u37 Z1885 37),(R u120 (R u116 Z2691 116) 120)⟩,⟨⟨Z333,Z3908,Z333,Z333⟩,(R u120 Z1218 120),(R u120 Z2049 120),(R u57 Z2952 57)⟩,⟨⟨(R (R (R u12 (R Z587 u10 10) 12) u16 16) u44 44),Z4002,(R (R (R u12 (R Z587 u10 10) 12) u16 16) u44 44),(R (R (R u12 (R Z587 u10 10) 12) u16 16) u44 44)⟩,Z1506,Z2266,(R u64 Z3277 64)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4079,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u101 (R u65 Z1692 65) 101),(R u63 Z2402 63),Z3559⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3789,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1079 21),(R u37 Z1910 37),(R Z2777 u56 56)⟩,⟨⟨(R u1 Z424 1),Z3948,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u57 Z1254 57),(R u121 Z2093 121),(R u121 Z3027 121)⟩,⟨⟨(R Z665 u69 69),Z4023,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1536,(R u101 Z2320 101),Z3335⟩,⟨⟨Z921,Z4098,Z921,Z921⟩,Z1751,(R u80 Z2465 80),Z3615⟩⟩,⟨⟨⟨Z154,Z3854,Z154,Z154⟩,Z1128,(R u37 Z1959 37),(R u120 Z2842 120)⟩,⟨⟨Z504,Z3967,Z504,Z504⟩,(R (R Z1338 u92 92) u122 122),Z2158,(R Z3155 u127 127)⟩,⟨⟨(R u80 Z710 80),Z4041,(R u80 Z710 80),(R u80 Z710 80)⟩,(R u63 Z1560 63),Z2349,Z3437⟩,⟨⟨Z946,Z4118,Z946,Z946⟩,Z1773,(R Z2565 u52 52),Z3660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3716,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z990,Z4145,Z990,Z990⟩,(R (R Z1839 u44 44) u52 52),(R u120 (R u116 Z2679 116) 120)⟩,⟨⟨(R Z271 u5 5),Z3896,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u85 Z1171 85),Z2022,(R u121 Z2938 121)⟩,⟨⟨Z550,Z3990,Z550,Z550⟩,(R u21 Z1452 21),Z2220,(R u64 (R u63 Z3220 63) 64)⟩,⟨⟨(R u80 Z813 80),Z4065,(R u80 Z813 80),(R u80 Z813 80)⟩,(R u64 Z1621 64),Z2383,Z3514⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3764,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1060 85),(R u101 Z1891 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z347 u69 69),Z3912,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u120 Z1224 120),(R u120 Z2054 120),(R u57 Z2956 57)⟩,⟨⟨(R (R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28) u44 44),Z4007,(R (R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28) u44 44),(R (R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28) u44 44)⟩,Z1512,(R Z2275 u76 76),Z3317⟩,⟨⟨Z883,Z4083,Z883,Z883⟩,Z1712,Z2415,Z3566⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3813,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1085 21),(R u37 Z1915 37),(R u120 Z2794 120)⟩,⟨⟨(R u65 Z440 65),Z3952,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 Z1271 121),(R u121 Z2106 121),(R u121 Z3040 121)⟩,⟨⟨(R Z670 u69 69),Z4027,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1541,Z2330,Z3341⟩,⟨⟨Z928,Z4104,Z928,Z928⟩,Z1756,(R u80 Z2479 80),Z3620⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3862,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u21 Z1133 21),(R u37 Z1969 37),(R u120 (R u116 Z2898 116) 120)⟩,⟨⟨(R Z508 u76 76),Z3971,(R Z508 u76 76),(R Z508 u76 76)⟩,Z1358,(R Z2167 u122 122),Z3166⟩,⟨⟨Z735,Z4045,Z735,Z735⟩,(R u63 Z1569 63),Z2356,Z3454⟩,⟨⟨Z959,Z4124,Z959,Z959⟩,Z1785,(R u116 Z2580 116),Z3666⟩⟩⟩,⟨⟨⟨⟨Z35,Z3722,Z35,Z35⟩,⟨(R Z1012 u52 52),Z4151,(R Z1012 u52 52),(R Z1012 u52 52)⟩,(R (R Z1844 u44 44) u52 52),(R u116 Z2683 116)⟩,⟨⟨(R Z298 u69 69),Z3900,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1188,(R Z2032 u56 56),(R u121 Z2942 121)⟩,⟨⟨Z556,Z3994,Z556,Z556⟩,(R u85 Z1481 85),Z2251,(R u63 Z3237 63)⟩,⟨⟨(R u80 Z823 80),Z4069,(R u80 Z823 80),(R u80 Z823 80)⟩,(R u80 Z1640 80),Z2389,Z3521⟩⟩,⟨⟨⟨Z88,Z3776,Z88,Z88⟩,(R u85 Z1065 85),(R u101 Z1896 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z375 u16 16),Z3940,(R Z375 u16 16),(R Z375 u16 16)⟩,(R u120 Z1228 120),Z2064,(R u57 Z3002 57)⟩,⟨⟨Z622,Z4013,Z622,Z622⟩,Z1518,(R u37 Z2287 37),Z3322⟩,⟨⟨Z898,Z4087,Z898,Z898⟩,Z1727,(R Z2431 u127 127),Z3572⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3821,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1104 85),(R u101 Z1934 101),Z2799⟩,⟨⟨(R u65 Z449 65),Z3958,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1309 u10 10) u28 28),(R (R Z2139 u10 10) u44 44),(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨⟨(R (R Z694 u10 10) u16 16),Z4032,(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,Z1545,Z2339,Z3384⟩,⟨⟨Z933,Z4108,Z933,Z933⟩,Z1760,Z2511,Z3641⟩⟩,⟨⟨⟨Z173,Z3868,Z173,Z173⟩,(R u21 Z1143 21),(R u101 Z1985 101),(R u57 Z2917 57)⟩,⟨⟨(R u12 Z515 12),Z3975,(R u12 Z515 12),(R u12 Z515 12)⟩,(R Z1365 u28 28),Z2181,Z3178⟩,⟨⟨(R Z749 u16 16),Z4051,(R Z749 u16 16),(R Z749 u16 16)⟩,(R u63 Z1573 63),Z2366,Z3463⟩,⟨⟨Z969,Z4128,Z969,Z969⟩,Z1796,Z2594,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3696,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z980,Z4135,Z980,Z980⟩,Z1811,(R u116 Z2626 116)⟩,⟨⟨Z183,Z3880,Z183,Z183⟩,(R u85 Z1157 85),(R u101 Z1997 101),(R u57 Z2925 57)⟩,⟨⟨(R u12 Z520 12),Z3982,(R u12 Z520 12),(R u12 Z520 12)⟩,(R Z1388 u92 92),(R Z2194 u44 44),Z3204⟩,⟨⟨(R u80 Z755 80),Z4056,(R u80 Z755 80),(R u80 Z755 80)⟩,Z1587,Z2372,Z3500⟩⟩,⟨⟨⟨(R Z61 u10 10),Z3749,(R Z61 u10 10),(R Z61 u10 10)⟩,⟨(R u116 Z1028 116),Z4159,(R u116 Z1028 116),(R u116 Z1028 116)⟩,(R u37 Z1875 37),(R u116 Z2688 116)⟩,⟨⟨(R Z323 u5 5),Z3905,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1213,(R u120 Z2045 120),(R u57 Z2949 57)⟩,⟨⟨(R Z561 u76 76),Z3999,(R Z561 u76 76),(R Z561 u76 76)⟩,Z1496,Z2260,(R u64 (R u63 Z3271 63) 64)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4074,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u37 (R u1 Z1672 1) 37),(R u63 Z2398 63),Z3545⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3784,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1076,(R u37 Z1906 37),Z2770⟩,⟨⟨(R u1 Z417 1),Z3945,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u57 Z1245 57),(R u57 Z2080 57),(R u57 Z3013 57)⟩,⟨⟨Z656,Z4020,Z656,Z656⟩,Z1530,(R u101 Z2311 101),Z3330⟩,⟨⟨Z906,Z4093,Z906,Z906⟩,Z1735,(R u64 Z2443 64),Z3603⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3835,(R u12 Z150 12),(R u12 Z150 12)⟩,(R u85 Z1110 85),(R u101 Z1941 101),(R Z2829 u56 56)⟩,⟨⟨Z495,Z3964,Z495,Z495⟩,Z1331,Z2144,(R u57 Z3124 57)⟩,⟨⟨Z704,Z4038,Z704,Z704⟩,Z1553,Z2346,Z3433⟩,⟨⟨Z943,Z4115,Z943,Z943⟩,Z1770,Z2560,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3712,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z985,Z4141,Z985,Z985⟩,Z1819,(R u116 Z2676 116)⟩,⟨⟨Z261,Z3885,Z261,Z261⟩,(R u85 Z1168 85),Z2011,(R u57 Z2929 57)⟩,⟨⟨Z528,Z3986,Z528,Z528⟩,(R Z1392 u92 92),Z2217,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u80 Z807 80),Z4060,(R u80 Z807 80),(R u80 Z807 80)⟩,(R Z1605 u127 127),Z2379,Z3509⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3760,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1050 21),(R u37 (R Z1888 u5 5) 37),(R u120 (R u116 Z2692 116) 120)⟩,⟨⟨Z334,Z3909,Z334,Z334⟩,Z1219,Z2050,(R u57 Z2953 57)⟩,⟨⟨(R (R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28) u44 44),Z4003,(R (R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28) u44 44),(R (R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28) u44 44)⟩,Z1507,(R Z2271 u76 76),(R u64 Z3280 64)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4080,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u101 (R u65 Z1698 65) 101),Z2409,Z3560⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3791,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1080 21),(R u37 Z1911 37),(R u120 Z2790 120)⟩,⟨⟨(R Z429 u10 10),Z3949,(R Z429 u10 10),(R Z429 u10 10)⟩,Z1256,(R u121 Z2096 121),(R u121 Z3028 121)⟩,⟨⟨(R Z666 u69 69),Z4024,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1537,(R u101 Z2322 101),Z3337⟩,⟨⟨Z923,Z4099,Z923,Z923⟩,Z1752,(R u80 Z2468 80),Z3616⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3858,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1129,(R u37 Z1960 37),(R Z2858 u127 127)⟩,⟨⟨Z505,Z3968,Z505,Z505⟩,(R Z1339 u122 122),Z2161,Z3158⟩,⟨⟨(R u80 Z711 80),Z4042,(R u80 Z711 80),(R u80 Z711 80)⟩,(R u63 Z1562 63),Z2352,Z3439⟩,⟨⟨Z954,Z4119,Z954,Z954⟩,Z1774,Z2566,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3718,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z992,Z4146,Z992,Z992⟩,(R Z1841 u52 52),(R u120 (R u116 Z2680 116) 120)⟩,⟨⟨Z285,Z3897,Z285,Z285⟩,Z1180,Z2024,(R u121 Z2939 121)⟩,⟨⟨Z551,Z3991,Z551,Z551⟩,(R u21 Z1464 21),Z2221,(R u64 (R u63 Z3221 63) 64)⟩,⟨⟨(R u80 Z817 80),Z4066,(R u80 Z817 80),(R u80 Z817 80)⟩,(R (R Z1627 u16 16) u28 28),(R u63 Z2385 63),Z3515⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3773,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1061 85),(R u101 Z1892 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z352 u69 69),Z3913,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1225,Z2055,Z2999⟩,⟨⟨Z618,Z4008,Z618,Z618⟩,Z1513,(R u37 Z2278 37),Z3318⟩,⟨⟨Z894,Z4084,Z894,Z894⟩,Z1723,Z2417,Z3568⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3816,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1086 21),Z1931,(R u120 Z2795 120)⟩,⟨⟨(R u65 Z441 65),Z3953,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u121 Z1274 121),Z2112,(R u121 Z3041 121)⟩,⟨⟨Z671,Z4028,Z671,Z671⟩,Z1542,Z2333,Z3372⟩,⟨⟨Z929,Z4105,Z929,Z929⟩,Z1757,(R Z2482 u128 128),Z3632⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3863,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u21 Z1140 21),(R u37 Z1970 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R Z511 u76 76),Z3972,(R Z511 u76 76),(R Z511 u76 76)⟩,(R Z1362 u28 28),(R Z2168 u122 122),(R u64 Z3172 64)⟩,⟨⟨Z736,Z4047,Z736,Z736⟩,Z1570,Z2358,Z3456⟩,⟨⟨Z962,Z4125,Z962,Z962⟩,Z1787,(R u116 Z2583 116),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3724,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1013 u28 28) u52 52),Z4152,(R (R Z1013 u28 28) u52 52),(R (R Z1013 u28 28) u52 52)⟩,(R u116 Z1852 116),(R u120 (R u116 Z2684 116) 120)⟩,⟨⟨Z300,Z3901,Z300,Z300⟩,Z1193,(R Z2034 u56 56),(R u121 Z2944 121)⟩,⟨⟨Z557,Z3995,Z557,Z557⟩,(R u85 Z1487 85),Z2252,(R u64 (R u63 Z3265 63) 64)⟩,⟨⟨(R u80 (R Z824 u76 76) 80),Z4070,(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,(R u80 Z1646 80),(R u63 Z2390 63),Z3524⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3778,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1066 85),(R u101 Z1898 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z378 u16 16),Z3941,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1229,(R u57 Z2067 57),(R u57 Z3003 57)⟩,⟨⟨Z630,Z4014,Z630,Z630⟩,Z1519,Z2299,Z3323⟩,⟨⟨Z899,Z4088,Z899,Z899⟩,Z1728,(R Z2432 u127 127),Z3574⟩⟩,⟨⟨⟨Z139,Z3823,Z139,Z139⟩,(R u85 Z1106 85),(R u101 Z1936 101),Z2804⟩,⟨⟨(R u65 Z450 65),Z3959,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1310 u28 28),(R (R Z2140 u10 10) u44 44),Z3105⟩,⟨⟨(R (R Z697 u10 10) u16 16),Z4034,(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,Z1546,Z2340,Z3388⟩,⟨⟨Z934,Z4109,Z934,Z934⟩,Z1761,(R u121 Z2516 121),Z3644⟩⟩,⟨⟨⟨Z174,Z3874,Z174,Z174⟩,(R u21 Z1144 21),(R u101 Z1986 101),(R u57 Z2918 57)⟩,⟨⟨(R u12 Z516 12),Z3976,(R u12 Z516 12),(R u12 Z516 12)⟩,(R Z1366 u28 28),Z2188,Z3183⟩,⟨⟨Z750,Z4052,Z750,Z750⟩,Z1580,Z2367,Z3465⟩,⟨⟨Z970,Z4130,Z970,Z970⟩,Z1799,(R Z2615 u52 52),Z3689⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
