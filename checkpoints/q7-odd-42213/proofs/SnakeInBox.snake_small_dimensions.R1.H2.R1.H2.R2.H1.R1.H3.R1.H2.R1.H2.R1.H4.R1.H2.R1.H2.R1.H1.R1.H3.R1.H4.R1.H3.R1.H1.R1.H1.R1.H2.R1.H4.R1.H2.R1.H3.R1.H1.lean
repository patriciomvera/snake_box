import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1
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
private def s2752633 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 116557896908816) (lf 286725) (lf 286725)) (lf 92919941079177) (lf 8707854109071898083468) (lf 2023669)) (node (node (lf 918828892453707908) (lf 16644333688) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879702697) (lf 6510272597) (lf 17114816699)) (node (node (lf 12416360585) (lf 126458065109076) (lf 12416360585) (lf 12416360585)) (lf 16845873339) (lf 69825364353055) (lf 3162395)) (node (lf 123705863938193) (lf 581699) (lf 9076870067985174806694) (lf 3424599))) (node (node (node (lf 2483200005) (lf 10469687324) (lf 2483200005) (lf 2483200005)) (lf 1433773) (lf 1712209) (lf 16980582645)) (node (node (lf 1204243) (lf 136350717116456) (lf 1204243) (lf 1204243)) (lf 12282388627) (lf 16846151899) (lf 9445872513900345131228)) (node (node (lf 981886983952629915) (lf 15033262176) (lf 981886983952629915) (lf 981886983952629915)) (lf 8389107757) (lf 6510321697) (lf 3457321)) (node (lf 55528894308389) (lf 14295801989) (lf 13429720636300764741676) (lf 3391845))) (node (node (node (lf 11208302727) (lf 10603905054) (lf 11208302727) (lf 11208302727)) (lf 12685025453) (lf 15101206673) (lf 8523800663)) (node (node (lf 10182981046450943836164) (lf 12214362166) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 9002857885867424645268) (lf 68725718491165) (lf 9445881521099734106302)) (node (node (lf 121508719763613) (lf 16912449643) (lf 121508719763613) (lf 121508719763613)) (lf 4228341815) (lf 6913040483) (lf 3424567)) (node (lf 8412526040113556504708) (lf 13356277897) (lf 17114718439) (lf 3424627))) (node (node (node (lf 11342520453) (lf 1335363) (lf 11342520453) (lf 11342520453)) (lf 11879702695) (lf 5704933397) (lf 1153058410315284664)) (node (node (lf 1302675) (lf 15033172035) (lf 1302675) (lf 1302675)) (lf 101717107974313) (lf 139103053717661) (lf 3162371)) (node (lf 14966579343) (lf 140200551833775) (lf 1099004218327990436) (lf 3342661)) (node (lf 127005875298439) (lf 1053962173398220994) (lf 140753462198480) (lf 3539325)))) (node (node (node (node (lf 1204357) (lf 136349106503696) (lf 1204357) (lf 1204357)) (lf 101716705222821) (lf 7449862223) (lf 2007219)) (node (node (lf 113809185431687) (lf 17046986878) (lf 113809185431687) (lf 113809185431687)) (lf 11879653521) (lf 189122443133012) (lf 68726792364093)) (node (node (lf 17044376608787) (lf 138552693194836) (lf 17044376608787) (lf 17044376608787)) (lf 9224227824150620029082) (lf 123710025097375) (lf 3440925)) (node (lf 303139) (lf 1630403) (lf 66527500738601) (lf 3211609))) (node (node (node (lf 13221568645) (lf 15771861020) (lf 13221568645) (lf 13221568645)) (lf 1433763) (lf 1712335) (lf 16980549861)) (node (node (lf 10403094675) (lf 12080144436) (lf 10403094675) (lf 10403094675)) (lf 1387141674136125460) (lf 9224371956933029675162) (lf 9335178535360133824700)) (node (node (lf 18143888236565) (lf 139653010145376) (lf 18143888236565) (lf 18143888236565)) (lf 68723570810909) (lf 123710025113761) (lf 3244331)) (node (lf 88255274378863047984037892) (lf 125908377182341) (lf 15906676909) (lf 3359079))) (node (node (node (lf 1630343) (lf 10604077086) (lf 1630343) (lf 1630343)) (lf 11611185293) (lf 5839167571) (lf 7986667575)) (node (node (lf 99516339626131) (lf 123157516910646) (lf 99516339626131) (lf 99516339626131)) (lf 1396180759832092722) (lf 123709890977949) (lf 9408965512754617893054)) (node (node (lf 8117414157133615890572) (lf 139654620758136) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 4228309023) (lf 57731139264549) (lf 3359035)) (node (lf 30239321546759) (lf 13289160840) (lf 17114718383) (lf 3408249))) (node (node (node (lf 11342585993) (lf 704547) (lf 11342585993) (lf 11342585993)) (lf 12819226791) (lf 51132995510293) (lf 140754200461496)) (node (node (lf 1499271) (lf 15435874371) (lf 1499271) (lf 1499271)) (lf 136901614297257) (lf 1826911) (lf 3293443)) (node (lf 2214846493) (lf 1144019321196298398) (lf 61029942616163) (lf 3162443)) (node (lf 8486322024707295297670) (lf 5167947789) (lf 140753461969072) (lf 3441023)))) (node (node (node (node (lf 1335431) (lf 10469269532) (lf 1335431) (lf 1335431)) (lf 828759099802173604) (lf 16040730831) (lf 2023603)) (node (node (lf 927837191354310790) (lf 13087604776) (lf 927837191354310790) (lf 927837191354310790)) (lf 3959857203) (lf 6376104027) (lf 14020088513050138345532)) (node (node (lf 10404369013426501148690) (lf 15435874390) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 8389107771) (lf 1144037465621479630) (lf 3490079)) (node (lf 1351843) (lf 55531042086981) (lf 1007723) (lf 3178845))) (node (node (node (lf 13221666949) (lf 10603487262) (lf 13221666949) (lf 13221666949)) (lf 1925307) (lf 14027448465) (lf 16443547829)) (node (node (lf 1220629) (lf 123157382692916) (lf 1220629) (lf 1220629)) (lf 103916265447589) (lf 68725987057749) (lf 14093884496544902529086)) (node (node (lf 51129505521685) (lf 138553766936676) (lf 51129505521685) (lf 51129505521685)) (lf 103915996946589) (lf 141302345474209) (lf 3375413)) (node (lf 99517145063557) (lf 56630687883271) (lf 139104127590605) (lf 3178861))) (node (node (node (lf 1188959098322862084) (lf 139648580960286) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 15906218125) (lf 6107586579) (lf 17114783975)) (node (node (lf 12147990677) (lf 15772074038) (lf 12147990677) (lf 12147990677)) (lf 105015777091751) (lf 123709890928845) (lf 17249067257)) (node (lf 10805829787) (lf 8523341855) (lf 13134568226422340206628) (lf 3408193)) (node (lf 56628540137479) (lf 1695949) (lf 9372022478413690945710) (lf 3539321))) (node (node (node (lf 42333143965709) (lf 15301640227) (lf 42333143965709) (lf 42333143965709)) (lf 16040583343) (lf 1098999269653364884) (lf 8389615675)) (node (node (lf 1319061) (lf 16644595832) (lf 1319061) (lf 1319061)) (lf 16711622837) (lf 69825498701911) (lf 3449251)) (node (lf 6509830173) (lf 1441185969645944864) (lf 108203214755541699262988326) (lf 3293515)) (node (lf 57727649128485) (lf 15906513101) (lf 974931) (lf 86871082516496)))) (node (node (node (node (lf 873787397950718084) (lf 100066027552796) (lf 873787397950718084) (lf 873787397950718084)) (lf 828759099802157192) (lf 16040845519) (lf 1859795)) (node (node (lf 7674638247921714299016) (lf 125355600674856) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12282405043) (lf 14832853203) (lf 141304224653501)) (node (node (lf 120409073885339) (lf 16912449622) (lf 120409073885339) (lf 120409073885339)) (lf 4094074925) (lf 1843297) (lf 3309861)) (node (lf 1351717) (lf 14295867589) (lf 2056427) (lf 3490145))) (node (node (node (lf 4764803079) (lf 100066161770526) (lf 4764803079) (lf 4764803079)) (lf 7315267629) (lf 15101206733) (lf 8121147495)) (node (node (lf 29139004465157) (lf 15772057652) (lf 29139004465157) (lf 29139004465157)) (lf 9002857885867424759972) (lf 68725987057693) (lf 115457101795695841518534718)) (node (node (lf 85837127663781805736280076) (lf 138553901154406) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 851282596235411612) (lf 9445746397716005126304) (lf 3506485)) (node (lf 125906229436549) (lf 13893165191) (lf 69826438291535) (lf 3342703))) (node (node (node (lf 1122439) (lf 12080930868) (lf 1122439) (lf 1122439)) (lf 4228243495) (lf 14698569875) (lf 8121147497)) (node (node (lf 14295670933) (lf 14227767363) (lf 14295670933) (lf 14295670933)) (lf 12282388647) (lf 123709890863261) (lf 141304224751841)) (node (lf 14966595743) (lf 69823216672815) (lf 130307497435301) (lf 3547567)) (node (lf 100616656707719) (lf 1794255) (lf 17248936113) (lf 3391869))) (node (node (node (lf 112710479093893) (lf 1925155) (lf 112710479093893) (lf 112710479093893)) (lf 3288703017) (lf 6376054867) (lf 17114833147)) (node (node (lf 1515681) (lf 17047249022) (lf 1515681) (lf 1515681)) (lf 94905178124558541550665754) (lf 52232909938719) (lf 3326217)) (node (lf 10805829777) (lf 175926021586976) (lf 1108016365720846502) (lf 3424597)) (node (lf 10920940892388331929608) (lf 13758931085) (lf 1007667) (lf 98965710602256))))) (node (node (node (node (node (lf 286727) (lf 9664380944) (lf 286727) (lf 286727)) (lf 101716705222823) (lf 1695823) (lf 2056437)) (node (node (lf 1171471) (lf 16912449571) (lf 1171471) (lf 1171471)) (lf 11879702673) (lf 8120885333) (lf 16846119099)) (node (node (lf 12416458889) (lf 14227955796) (lf 12416458889) (lf 12416458889)) (lf 12819325083) (lf 140202833862875) (lf 3277083)) (node (lf 15100813457) (lf 680003) (lf 66527500755045) (lf 3490135))) (node (node (node (lf 4630683653) (lf 123155772080156) (lf 4630683653) (lf 4630683653)) (lf 1417379) (lf 53331750412305) (lf 16712114405)) (node (node (lf 1812111379) (lf 138549740404776) (lf 1812111379) (lf 1812111379)) (lf 12550824083) (lf 14967070875) (lf 9445872513900345131196)) (node (node (lf 981886983818403986) (lf 15772418144) (lf 981886983818403986) (lf 981886983818403986)) (lf 8389107741) (lf 12986944728738600452128) (lf 3522857)) (node (lf 55528088969221) (lf 15369543813) (lf 13429788191944845393964) (lf 3424613))) (node (node (node (lf 13355786375) (lf 123155906297886) (lf 13355786375) (lf 13355786375)) (lf 11879686285) (lf 1712273) (lf 8523800631)) (node (node (lf 10537312403) (lf 13087719478) (lf 10537312403) (lf 10537312403)) (lf 1499191) (lf 105180088500219139439820828) (lf 9445881521099733975230)) (node (node (lf 8117288054694580748428) (lf 16913358972) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 4228341791) (lf 15504023779) (lf 3473719)) (node (lf 1368103) (lf 14027366537) (lf 16040911055) (lf 3539315))) (node (node (node (lf 1122437) (lf 1597603) (lf 1122437) (lf 1122437)) (lf 12819243183) (lf 6241820741) (lf 1153058410315284664)) (node (node (lf 1499283) (lf 15033983072) (lf 1499283) (lf 1499283)) (lf 12416639157) (lf 9298167940976811344076) (lf 3187075)) (node (lf 14966841503) (lf 140200551833759) (lf 9003074083391570215076) (lf 3211591)) (node (lf 6715398561535624495238) (lf 7315529805) (lf 140753462198448) (lf 3359103)))) (node (node (node (node (lf 1335429) (lf 138548129792016) (lf 1335429) (lf 1335429)) (lf 97318121808009) (lf 7449731087) (lf 2056439)) (node (node (lf 113810124972175) (lf 98967321215016) (lf 113810124972175) (lf 113810124972175)) (lf 797232803100295312) (lf 189124053745748) (lf 1711436586065690716)) (node (node (lf 32437673631771) (lf 139652204838996) (lf 32437673631771) (lf 32437673631771)) (lf 1548349) (lf 140202833862815) (lf 3490077)) (node (lf 319523) (lf 1728707) (lf 893035) (lf 3227993))) (node (node (node (lf 11074117765) (lf 136349911810076) (lf 11074117765) (lf 11074117765)) (lf 1532079) (lf 14027448465) (lf 16980549845)) (node (node (lf 1269907) (lf 13087703092) (lf 1269907) (lf 1269907)) (lf 1387137825643986964) (lf 1810525) (lf 9445872510601273245884)) (node (node (lf 51129505521691) (lf 126459138850916) (lf 51129505521691) (lf 51129505521691)) (lf 103916399665309) (lf 141302345490593) (lf 3260715)) (node (lf 99517413531813) (lf 8412670172895966150788) (lf 16980484301) (lf 3424615))) (node (node (node (lf 13356032135) (lf 15771877406) (lf 13356032135) (lf 13356032135)) (lf 15906218149) (lf 6107603027) (lf 17114800375)) (node (node (lf 117108525670547) (lf 125356540198966) (lf 117108525670547) (lf 117108525670547)) (lf 1396180759362289702) (lf 139103053766869) (lf 141304359002361)) (node (node (lf 1302559) (lf 139654889193596) (lf 1302559) (lf 1302559)) (lf 8523341879) (lf 59930162520101) (lf 3522875)) (node (lf 56628540153895) (lf 13960265864) (lf 16040714415) (lf 3424633))) (node (node (node (lf 1384585) (lf 1335382) (lf 1384585) (lf 1384585)) (lf 11745419407) (lf 12544200348022960848916) (lf 2056315)) (node (node (lf 12282224787) (lf 15436636262) (lf 12282224787) (lf 12282224787)) (lf 16711622839) (lf 53332690034775) (lf 3326211)) (node (lf 2214846481) (lf 1144019321196232862) (lf 57731273482279) (lf 3195211)) (node (lf 1384489) (lf 7315628109) (lf 140753327751344) (lf 3506559)))) (node (node (node (node (lf 1597575) (lf 10940022812) (lf 1597575) (lf 1597575)) (lf 792726454291169416) (lf 14966972615) (lf 2056419)) (node (node (lf 44533509398543) (lf 116559507521576) (lf 44533509398543) (lf 44533509398543)) (lf 3557187603) (lf 6376087635) (lf 1711436585126035516)) (node (node (lf 102815008792731) (lf 876630) (lf 102815008792731) (lf 102815008792731)) (lf 33539064504349) (lf 1008928926708908190) (lf 3522847)) (node (lf 1368227) (lf 55531042021381) (lf 1941739) (lf 3318163))) (node (node (node (lf 13221798021) (lf 10940039198) (lf 13221798021) (lf 13221798021)) (lf 1053944579064430754) (lf 15101206733) (lf 16443416757)) (node (node (lf 29139004465171) (lf 125356405981236) (lf 29139004465171) (lf 29139004465171)) (lf 103916265447573) (lf 53332555767837) (lf 14093884496544902398014)) (node (node (lf 51131384602653) (lf 139653278580836) (lf 51131384602653) (lf 51131384602653)) (lf 139100905971885) (lf 1153045214564942032) (lf 3391797)) (node (lf 125906229469349) (lf 12027664488512300269574) (lf 139104127590573) (lf 3309933))) (node (node (node (lf 9731907719) (lf 11274616867) (lf 9731907719) (lf 9731907719)) (lf 3288719399) (lf 102157552558725185994768402) (lf 17114783927)) (node (node (lf 14295474325) (lf 136351656640566) (lf 14295474325) (lf 14295474325)) (lf 12819308727) (lf 139103322218709) (lf 141304358969569)) (node (lf 105014166282395) (lf 34638576148511) (lf 13134550210374361710628) (lf 3440961)) (node (lf 100617059377319) (lf 1679555) (lf 17248936173) (lf 3187075))) (node (node (node (lf 86321394720901) (lf 15302156388) (lf 86321394720901) (lf 86321394720901)) (lf 1450033) (lf 1098995421161226388) (lf 8523833435)) (node (node (lf 1220745) (lf 16912449603) (lf 1220745) (lf 1220745)) (lf 16711622825) (lf 53332690001951) (lf 3514795)) (node (lf 6509830161) (lf 175926021685296) (lf 127008828350631) (lf 3342667)) (node (lf 10920688686960707141640) (lf 14027432077) (lf 974899) (lf 9663963152)))) (node (node (node (node (lf 1089541) (lf 10469531676) (lf 1089541) (lf 1089541)) (lf 385069) (lf 14966972559) (lf 1859763)) (node (node (lf 7674638256168252850316) (lf 126455112319016) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12550840499) (lf 16846135515) (lf 141304224522429)) (node (node (lf 120407194820755) (lf 17046683734) (lf 120407194820755) (lf 120407194820755)) (lf 4094074909) (lf 6510338141) (lf 3375401)) (node (lf 29140078370853) (lf 15369609413) (lf 1941613) (lf 3514795))) (node (node (node (lf 4764852231) (lf 10603749406) (lf 4764852231) (lf 4764852231)) (lf 7315234853) (lf 123709085556881) (lf 8121147479)) (node (node (lf 46731190509573) (lf 136351522422836) (lf 46731190509573) (lf 46731190509573)) (lf 9002857885867424759956) (lf 68725718556749) (lf 141304358985951)) (node (node (lf 85837127663781805736230924) (lf 139653412798566) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1135011022429913260) (lf 1153045214564843680) (lf 3522869)) (node (lf 6641602578041397330052) (lf 15503777927) (lf 69826438291503) (lf 3482023))) (node (node (node (lf 11342520455) (lf 12214255651) (lf 11342520455) (lf 11342520455)) (lf 7449468967) (lf 981901281160872082) (lf 206716307161192)) (node (node (lf 117108525670533) (lf 14228676692) (lf 117108525670533) (lf 117108525670533)) (lf 12819292327) (lf 139103322218653) (lf 17249050849)) (node (lf 12819095707) (lf 69823216672799) (lf 1099008066820260036) (lf 3178821)) (node (lf 127005875314855) (lf 1925327) (lf 17248919761) (lf 3416479))) (node (node (node (lf 112711552966797) (lf 1335403) (lf 112711552966797) (lf 112711552966797)) (lf 3288702993) (lf 5839151175) (lf 16980599003)) (node (node (lf 1515657) (lf 14227783764) (lf 1515657) (lf 1515657)) (lf 12819341499) (lf 69825364451359) (lf 3244303)) (node (lf 15100813471) (lf 175925887369248) (lf 1071983720075411622) (lf 3490133)) (node (lf 10920940892388331913224) (lf 15906611405) (lf 811059) (lf 100065222246416))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 123154966773776) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 97318121824393) (lf 7449747535) (lf 2007267)) (node (node (lf 43432789811215) (lf 16912769148) (lf 43432789811215) (lf 43432789811215)) (lf 11879686313) (lf 8120967255) (lf 9372081034554964132026)) (node (node (lf 101165808386184) (lf 15772319828) (lf 101165808386184) (lf 101165808386184)) (lf 12550824091) (lf 123710025195679) (lf 3293467)) (node (lf 1008894837821505680) (lf 811075) (lf 57731273498665) (lf 3539287))) (node (node (node (lf 9463472261) (lf 125354795368476) (lf 9463472261) (lf 9463472261)) (lf 1532077) (lf 53331750395921) (lf 16712114389)) (node (node (lf 5570207763) (lf 139649252048936) (lf 5570207763) (lf 5570207763)) (lf 1482805) (lf 14698569883) (lf 9445872513900345000124)) (node (node (lf 981886983952621714) (lf 136354475212896) (lf 981886983952621714) (lf 981886983952621714)) (lf 33538661785629) (lf 141302345490653) (lf 3162411)) (node (lf 55528894341157) (lf 125908377247941) (lf 16980484325) (lf 3457381))) (node (node (node (lf 1171591) (lf 125354929586206) (lf 1171591) (lf 1171591)) (lf 15906250925) (lf 15101206673) (lf 7986798679)) (node (node (lf 12147925139) (lf 116560447045686) (lf 12147925139) (lf 12147925139)) (lf 1396149973036711974) (lf 123709890978005) (lf 9445881521099197104318)) (node (node (lf 8117414157133615939732) (lf 17047576702) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 8523341883) (lf 8634112179769926238370) (lf 3506487)) (node (lf 30239724216359) (lf 13960265924) (lf 16040911023) (lf 3252619))) (node (node (node (lf 11342585993) (lf 14227767331) (lf 11342585993) (lf 11342585993)) (lf 11879702671) (lf 6241820693) (lf 136905708437688)) (node (node (lf 1302663) (lf 15301640259) (lf 1302663) (lf 1302663)) (lf 136901614297269) (lf 9298167940976811278492) (lf 3227907)) (node (lf 1318945) (lf 140200551768223) (lf 1099008066820014244) (lf 3227975)) (node (lf 8486322024707362447522) (lf 6241755205) (lf 130857723101360) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 139647641436176) (lf 1597573) (lf 1597573)) (lf 101716168319113) (lf 14027448519) (lf 2023651)) (node (node (lf 113811198713999) (lf 100066832859176) (lf 113811198713999) (lf 113811198713999)) (lf 1466419) (lf 189124053827668) (lf 1711436586065690684)) (node (node (lf 50029859676187) (lf 15033172054) (lf 50029859676187) (lf 50029859676187)) (lf 4094124085) (lf 140202699612319) (lf 3522845)) (node (lf 417827) (lf 1859779) (lf 909419) (lf 3293529))) (node (node (node (lf 13221601413) (lf 138548935098396) (lf 13221601413) (lf 13221601413)) (lf 1925295) (lf 15101206735) (lf 16980549813)) (node (node (lf 1728659) (lf 116560312827956) (lf 1728659) (lf 1728659)) (lf 1387141674136010772) (lf 68725987057755) (lf 2089087)) (node (node (lf 33537051025429) (lf 15772450916) (lf 33537051025429) (lf 33537051025429)) (lf 139100906021045) (lf 141302345474257) (lf 3309867)) (node (lf 95119098552453) (lf 1630279) (lf 16980484269) (lf 3457383))) (node (node (node (lf 1122313) (lf 136350046027806) (lf 1122313) (lf 1122313)) (lf 12684992653) (lf 5704933395) (lf 16712130791)) (node (node (lf 117110136283283) (lf 126456051843126) (lf 117110136283283) (lf 117110136283283)) (lf 1396180759832092710) (lf 121510733455517) (lf 17249067261)) (node (lf 10551960982613844549658) (lf 4228243487) (lf 59930430971941) (lf 3350935)) (node (lf 56627600613383) (lf 13960249480) (lf 140203773452495) (lf 3449251))) (node (node (node (lf 15944059559941) (lf 15033172003) (lf 15944059559941) (lf 15944059559941)) (lf 16040452263) (lf 1098999269653364932) (lf 8523849851)) (node (node (lf 12282224775) (lf 1925187) (lf 12282224775) (lf 12282224775)) (lf 12416622761) (lf 69825498701915) (lf 3350935)) (node (lf 6509830175) (lf 1144019320927797406) (lf 108203214782563847118798918) (lf 3244363)) (node (lf 26940786663461) (lf 14027432133) (lf 1007735) (lf 3539327)))) (node (node (node (node (lf 1335443) (lf 92369446043676) (lf 1335443) (lf 1335443)) (lf 828755251310133384) (lf 16040714439) (lf 2056403)) (node (node (lf 6493974569610265067656) (lf 11274993704) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3959873587) (lf 104576584825608357357961242) (lf 139105067180221)) (node (node (lf 120407194837147) (lf 1925206) (lf 120407194837147) (lf 120407194837147)) (lf 68723570860085) (lf 1144037465621381278) (lf 3178789)) (node (lf 1466531) (lf 11953868503918561476612) (lf 1958123) (lf 3375457))) (node (node (node (lf 7231862348606289805445) (lf 92369580261406) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1417261) (lf 1712333) (lf 2023543)) (node (node (lf 46731190509587) (lf 126455917625396) (lf 46731190509587) (lf 46731190509587)) (lf 103915996881045) (lf 68725987057741) (lf 14093884496544365527102)) (node (node (lf 51131384569877) (lf 15772467302) (lf 51131384569877) (lf 51131384569877)) (lf 139100905971869) (lf 1013431976714698912) (lf 3424565)) (node (lf 125905424130181) (lf 12027736546106338197510) (lf 9298226494919463764140) (lf 3211631))) (node (node (node (lf 9731907719) (lf 11275624488) (lf 9731907719) (lf 9731907719)) (lf 4228259887) (lf 14698586323) (lf 16577781943)) (node (node (lf 12147925125) (lf 138550679928886) (lf 12147925125) (lf 12147925125)) (lf 12416639143) (lf 123709890928797) (lf 17249067233)) (node (lf 10805829775) (lf 69823216705591) (lf 13134568224772871192612) (lf 3506497)) (node (lf 96218610196615) (lf 1794253) (lf 16040960209) (lf 3219847))) (node (node (node (lf 95118293082253) (lf 15435874339) (lf 95118293082253) (lf 95118293082253)) (lf 3288719401) (lf 9003002017000365523092) (lf 8523833403)) (node (node (lf 1515669) (lf 16913031292) (lf 1515669) (lf 1515669)) (lf 1116994424628740264) (lf 69825498701855) (lf 3547567)) (node (lf 10805829789) (lf 175926021685280) (lf 131407143297191) (lf 3277139)) (node (lf 10920940892388331929636) (lf 14832738501) (lf 1007715) (lf 10939924496)))) (node (node (node (node (lf 1409359877) (lf 13087506460) (lf 1409359877) (lf 1409359877)) (lf 385059) (lf 16040714383) (lf 1728691)) (node (node (lf 7674638256168252850312) (lf 11275165736) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12148170899) (lf 14832853147) (lf 139104664395965)) (node (node (lf 837756402579759250) (lf 125359358771296) (lf 837756402579759250) (lf 837756402579759250)) (lf 8389107765) (lf 53332690051105) (lf 3408169)) (node (lf 55528357437477) (lf 13758931077) (lf 68726792429645) (lf 3539297))) (node (node (node (lf 4765048839) (lf 13087522846) (lf 4765048839) (lf 4765048839)) (lf 7315365933) (lf 14027432081) (lf 8121147447)) (node (node (lf 46732801187861) (lf 138550545711156) (lf 46732801187861) (lf 46732801187861)) (lf 9002839869819446395028) (lf 51132995575837) (lf 141304358756543)) (node (node (lf 121506840682651) (lf 16643981419) (lf 121506840682651) (lf 121506840682651)) (lf 1135011022429847708) (lf 1153045214430625952) (lf 3359031)) (node (lf 8412490009117514285188) (lf 1035941177349128326) (lf 13503516619794991923246) (lf 3359091))) (node (node (node (lf 9731907717) (lf 12215148598) (lf 9731907717) (lf 9731907717)) (lf 7449600047) (lf 1744981) (lf 141303956283577)) (node (node (lf 117110136348821) (lf 704579) (lf 117110136348821) (lf 117110136348821)) (lf 16577388711) (lf 139103053717709) (lf 17249018081)) (node (lf 14966579355) (lf 140200551866551) (lf 1099008066820260004) (lf 3227973)) (node (lf 127004935774343) (lf 1794243) (lf 17248919729) (lf 3441021))) (node (node (node (lf 918828891648401540) (lf 1925283) (lf 918828891648401540) (lf 918828891648401540)) (lf 3288670225) (lf 6376054855) (lf 16980598971)) (node (node (lf 10805747849) (lf 123159530176596) (lf 10805747849) (lf 10805747849)) (lf 12685107379) (lf 69825364418639) (lf 3178773)) (node (lf 10805813393) (lf 1597507) (lf 1108012517094375590) (lf 3359063)) (node (lf 97318121824421) (lf 14832738445) (lf 679987) (lf 9664225296))))) (node (node (node (node (node (lf 1106053) (lf 125353990062096) (lf 1106053) (lf 1106053)) (lf 101716168335497) (lf 7449731143) (lf 2007251)) (node (node (lf 9961593105863934074886) (lf 17046683683) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11879686289) (lf 8120967253) (lf 2072701)) (node (node (lf 1269787) (lf 136353669906516) (lf 1269787) (lf 1269787)) (lf 16845856923) (lf 140202833862863) (lf 3391773)) (node (lf 1335331) (lf 1614019) (lf 66527500754985) (lf 3178841))) (node (node (node (lf 11074084997) (lf 126454307012636) (lf 11074084997) (lf 11074084997)) (lf 1925293) (lf 15101206735) (lf 16712114357)) (node (node (lf 1220755) (lf 100067638165556) (lf 1220755) (lf 1220755)) (lf 1387141674136125476) (lf 16846119067) (lf 9445872513899808129212)) (node (node (lf 1286173) (lf 138553498501216) (lf 1286173) (lf 1286173)) (lf 68723570810925) (lf 123710025212065) (lf 3195179)) (node (lf 55528894275589) (lf 117111747289221) (lf 15906676941) (lf 3539301))) (node (node (node (lf 1368199) (lf 126454441230366) (lf 1368199) (lf 1368199)) (lf 12684992677) (lf 1728595) (lf 7986798647)) (node (node (lf 14295408787) (lf 12214517814) (lf 14295408787) (lf 14295408787)) (lf 11437512784544503578662) (lf 139103322218715) (lf 9445881518900173848766)) (node (node (lf 8117414155484147122316) (lf 138555109113976) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 4228309039) (lf 1876069) (lf 3522871)) (node (lf 56628003282983) (lf 114362498449544) (lf 17114718415) (lf 3375481))) (node (node (node (lf 1187977) (lf 14228414548) (lf 1187977) (lf 1187977)) (lf 16040468655) (lf 5704818709) (lf 140754200477880)) (node (node (lf 1499295) (lf 15302418532) (lf 1499295) (lf 1499295)) (lf 12416639145) (lf 9298154428528259072156) (lf 3252619)) (node (lf 18144022470673) (lf 860289795624386718) (lf 1892455) (lf 3342663)) (node (lf 8486285992611741450374) (lf 7315497029) (lf 1153052362329948336) (lf 3408255)))) (node (node (node (node (lf 1204359) (lf 86871887822876) (lf 1204359) (lf 1204359)) (lf 6789194545579406164104) (lf 14966989007) (lf 2023635)) (node (node (lf 113811198828687) (lf 11274838056) (lf 113811198828687) (lf 113811198828687)) (lf 3691421747) (lf 1794139) (lf 1711436586065559612)) (node (node (lf 10404369013426366930962) (lf 15301640278) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 4094124061) (lf 140202699514015) (lf 3359007)) (node (lf 811043) (lf 1613893) (lf 876643) (lf 3391835))) (node (node (node (lf 11074183301) (lf 139648446742556) (lf 11074183301) (lf 11074183301)) (lf 1532067) (lf 123709085573265) (lf 16443547861)) (node (node (lf 14161240211) (lf 12080300084) (lf 14161240211) (lf 14161240211)) (lf 103915996995749) (lf 68725718605853) (lf 14093884496544902529118)) (node (node (lf 51129237069845) (lf 136354743648356) (lf 51129237069845) (lf 51129237069845)) (lf 139100906021021) (lf 123709890896033) (lf 3326251)) (node (lf 125905692598437) (lf 56630687948871) (lf 15906480301) (lf 3539303))) (node (node (node (lf 22541129293831) (lf 138549069316126) (lf 22541129293831) (lf 22541129293831)) (lf 15906349229) (lf 6107619411) (lf 16712130743)) (node (node (lf 10537312389) (lf 12214689846) (lf 10537312389) (lf 10537312389)) (lf 11437512784544503578662) (lf 139103053766813) (lf 141304359002337)) (node (lf 10551960982613844549646) (lf 8523341871) (lf 13134568226422340206660) (lf 3375425)) (node (lf 56628540203047) (lf 12175328519692063703106) (lf 140203773452463) (lf 3473785))) (node (node (node (lf 24740957921293) (lf 15033720928) (lf 24740957921293) (lf 24740957921293)) (lf 12819226767) (lf 990909030104334484) (lf 8389615707)) (node (node (lf 100066162524294) (lf 16643981379) (lf 100066162524294) (lf 100066162524294)) (lf 136901614280873) (lf 53332690001999) (lf 3416479)) (node (lf 2214830097) (lf 4094042145) (lf 108203214782563847118798886) (lf 3260747)) (node (lf 57727649128487) (lf 14832771277) (lf 974947) (lf 85771570872336)))) (node (node (node (node (lf 1597587) (lf 98966515908636) (lf 1597587) (lf 1597587)) (lf 828759099802173576) (lf 13893165199) (lf 2056371)) (node (node (lf 7674566190327676371080) (lf 123156577386536) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3691405331) (lf 14967087323) (lf 141304224653533)) (node (node (lf 120407060603027) (lf 16643981398) (lf 120407060603027) (lf 120407060603027)) (lf 68723570860061) (lf 1144036915530023070) (lf 3227941)) (node (lf 1859747) (lf 11953940561512599404548) (lf 1925347) (lf 3408225))) (node (node (node (lf 1105927) (lf 98966650126366) (lf 1105927) (lf 1105927)) (lf 3288703013) (lf 14027432081) (lf 8523817079)) (node (node (lf 46732801122323) (lf 12080472116) (lf 46732801122323) (lf 46732801122323)) (lf 6936804533563976614036) (lf 53332555702301) (lf 14093884494345342271550)) (node (node (lf 85837127663781805736280084) (lf 136354877866086) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 139100905906333) (lf 1153045214564941984) (lf 3473717)) (node (lf 125906229502117) (lf 15503843527) (lf 1957999) (lf 3285391))) (node (node (node (lf 11342520455) (lf 12080021539) (lf 11342520455) (lf 11342520455)) (lf 7449485359) (lf 14295916691) (lf 2039929)) (node (node (lf 14295408773) (lf 139650191573046) (lf 14295408773) (lf 14295408773)) (lf 16577405111) (lf 139103322218701) (lf 17249050873)) (node (lf 12819112095) (lf 69823216705567) (lf 13134568226422339960868) (lf 3522881)) (node (lf 127005338443943) (lf 1695939) (lf 17248936145) (lf 3375485))) (node (node (node (lf 112710479126669) (lf 15436374118) (lf 112710479126669) (lf 112710479126669)) (lf 3288719377) (lf 1098999269653250196) (lf 8255135803)) (node (node (lf 1319049) (lf 17046683715) (lf 1319049) (lf 1319049)) (lf 8254906427) (lf 69825364451415) (lf 3383707)) (node (lf 123705863954589) (lf 1441185969645944864) (lf 1108016365720846534) (lf 3391829)) (node (lf 10920940888539839889416) (lf 15906480325) (lf 1007699) (lf 92368640737296)))) (node (node (node (node (lf 4630585349) (lf 116558702215196) (lf 4630585349) (lf 4630585349)) (lf 10994736881380318609442) (lf 8781650092566125265038) (lf 9224480056518695862450)) (node (node (lf 7674638256168252833928) (lf 15771959336) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12550856883) (lf 14967070931) (lf 139104127525053)) (node (node (lf 981871590655615122) (lf 126458870415456) (lf 981871590655615122) (lf 981871590655615122)) (lf 4094009373) (lf 6510338081) (lf 3424553)) (node (lf 29139809902597) (lf 15369674949) (lf 68726792429613) (lf 3375461))) (node (node (node (lf 1122439) (lf 116558836432926) (lf 1122439) (lf 1122439)) (lf 11879686309) (lf 1843409) (lf 8523800679)) (node (node (lf 46732801122309) (lf 139650057355316) (lf 46732801122309) (lf 46732801122309)) (lf 9002857884217955877012) (lf 68725718556701) (lf 9445881521099734106334)) (node (node (lf 121506572230805) (lf 16644923512) (lf 121506572230805) (lf 121506572230805)) (lf 1564735) (lf 1859683) (lf 3408183)) (node (lf 8412526037914533249156) (lf 14027382981) (lf 13503584176538449985582) (lf 3391859))) (node (node (node (lf 9731907717) (lf 1597475) (lf 9731907717) (lf 9731907717)) (lf 7449468943) (lf 6241820755) (lf 140754200477940)) (node (node (lf 117110136283269) (lf 1597526) (lf 117110136283269) (lf 117110136283269)) (lf 9076653869361651925158) (lf 121510330736797) (lf 1157564759124410592)) (node (lf 12819095695) (lf 140200551866527) (lf 1062975421309026468) (lf 3293509)) (node (lf 127005875364007) (lf 1925339) (lf 17248690353) (lf 3506557))) (node (node (node (lf 918828892453732493) (lf 16643981347) (lf 918828892453732493) (lf 918828892453732493)) (lf 97318524493969) (lf 12618104422856248672326) (lf 17114816731)) (node (node (lf 12416458901) (lf 125358553464916) (lf 12416458901) (lf 12416458901)) (lf 12685107355) (lf 69825364418591) (lf 3195157)) (node (lf 15100813469) (lf 565315) (lf 1108016365720617126) (lf 3408215)) (node (lf 101716168335525) (lf 15906480269) (lf 13651140118577370775602) (lf 13087408144))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x5a44a6c34906e9 0x231c24288c8929f 0x23ec24288fc92a3 0x121c241890c92a7) (w 0xb024a9c95312ab 0x1aca15bc2b70c12 0x190c1ad82c18cda 0x17c42fb86b292af)) (q (w 0x16403180188be3 0x1e863ed87a092b3 0x1a9a4adc3f900f9 0x1df2353c6ab0c06) (w 0x1f9439e46ab8fca 0x257e27a895692bb 0x15924b0c7db0fb1 0xb1a2afc55f0c0a))) (q (q (w 0x6a410f8359038a 0x1b8c37387150e52 0x190c00286e10dca 0x184430d85788acb) (w 0x20404480988e2b 0x194c1b3496387c2 0x1afa4b2c6bf0d8a 0xb224b3c60f0c2a)) (q (w 0x1d144b4c6b30bf2 0x1e0c37886f30fd2 0x14141f0496b8f02 0x181c237496d8a12) (w 0x1854238446f88ee 0x25be31586a108ef 0x1a824b8c28f0591 0x1f8a4b9c62b0cf2)))) (q (q (q (w 0x25de3eb89758fca 0x190427f868f0d66 0x39400c49798cda 0xe84239497b81c2) (w 0x23fa4bfc0df12fb 0x1a824c0c9090b4a 0x15042b649838c16 0x1c1e3ed8706930b)) (q (w 0x261e3f187e50f8d 0x19a24c4c0d908e1 0x22f436c82f30c42 0x262e45d88b11116) (w 0x199a4c6c7db0ea1 0x1daa4c7c6690c02 0x19e435249918faa 0x1bdc3de85fe9327))) (q (q (w 0x2656312865e8f7b 0x265e17682f11141 0x197a4ccc3650465 0x1f3439a499b8d96) (w 0x267e4ae8730933b 0x156a4d0c7db0eed 0x1cc24d1c39f0b4a 0x1e6c3cc49a58dee)) (q (w 0x269e4c687328f33 0x1e5c29149a986e2 0x1bbc39982aa9357 0x26be3108662935b) (w 0x11ac38487cd0ef1 0xe6423647098276 0x222c17988ba8ef3 0x19e43514997932e))))) (q (q (q (q (w 0x262631989889363 0x1d3a4d9c34b0d65 0x1b3c4c949b58fca 0x26e62c1891c936f) (w 0x1d3a4ddc43f0795 0x267415649bd92ba 0x20524dfc3710ea6 0x8ca4e0c82b05e6)) (q (w 0x36440f49c38356 0x184415d49c5902e 0x27261cc846e938f 0x14f24e5c73d058d) (w 0xa3c15549cd887e 0x2746325891a939f 0x224c4e9c0d91115 0x189c31088bc93ab))) (q (q (w 0x2766327866493af 0x276e45d80d9120d 0x1c2a4eec5a50d4d 0x18ac48346f38de6) (w 0x364485470b8c42 0x1e4c3b849df917e 0x278610f83cf0e5a 0x3344f1c29d0575)) (q (w 0x87c376872e93cb 0x1ccc3ed87c88e5f 0x27a6025821493cf 0x1a924f5c5fb0aa5) (w 0x25224f6c3350c5a 0xbb445749ef8c82 0x34c45649f1912a 0x11c24e2c9c501a2)))) (q (q (q (w 0x20d24f9c4e10c56 0xb9c45349f582ea 0xb8c44649f79116 0xf2a4fbc9f705da) (w 0x8ca4fcc3c907da 0x1f6c39949fb847e 0x2204478801893fb 0xb9c17988d291e3)) (q (w 0x280630386a493ff 0x1ce2501c5ab0d4d 0xaea502c77b0f36 0xd741194a07866a) (w 0x282e4da87e29413 0x1e6c3bd4a0d86f2 0x14ae29586a48ef7 0x283e0bf81751085))) (q (q (w 0x28460c881930429 0x1f2a509c59b0d4d 0x285e3a98a158f9a 0x286e1bc8a198cb6) (w 0x28760bd84d30a6d 0x1e7c50fc7e50f51 0x288e33986b29443 0x10fc512c5a50bc1)) (q (w 0x28842b84a278db6 0x28a633d84a89443 0x198a396c72d043d 0x142c29d4a2b8c96) (w 0xbcc4924a2d82f6 0x127429b4a2f912e 0x28ce0ee82169463 0x178251ac4150ba1)))))) (q (q (q (q (q (w 0xfd41f04a3787ee 0x14ec29e8413092e 0x116408b84a89473 0x16b414285ea9477) (w 0x20cc41e8018947b 0x237c4bd8840907b 0x25ec41f4a3f90d6 0x281a4bdc8db10ce)) (q (w 0x62503c2990c5a 0x235c520c0e901c6 0x26f41ba4a4391f2 0x291e4ce87dc948b) (w 0x1a3a524c7cd0fb9 0x292e1568a47948e 0xd2c526c6d11235 0x1bbc3a88a4f86ea))) (q (q (w 0x294614782a90e66 0x1a3a529c1db118e 0x246c48c866d0972 0x1bc43ee86d10dae) (w 0x22540d082ad0e6a 0x137c4e44a5394a6 0xf341f7846e94ab 0x115c1f089590732)) (q (w 0x16d42f24a5788aa 0xe7c1df83e10996 0x295c23984710732 0x31c00c4a578712) (w 0x295e1c48a5701ae 0x2641bd827d1005 0xf041df80810ea2 0x1ccc2b0839b0dde)))) (q (q (q (w 0x2f452982a9121e 0x15cc41081710636 0x294e0b68a3e877f 0x51428a817912b5) (w 0x19ec34c8a3b028e 0x45c48c86cb0d2e 0xe6c2cd83e10d26 0x68448785610aba)) (q (w 0x1bbc39987d9054e 0x29442328a4f0ea2 0xa3c48a85190712 0x246228ac00914a6) (w 0xefc28a831d0dae 0xa3c44a80090376 0x23ec07a826b118e 0x78c110826114ae))) (q (q (w 0xedc48a82f305d6 0xbc445781930aea 0x15cc32686650cbe 0x157448740f58096) (w 0x1a4c0cc81a10b36 0x1bbc39987d9054e 0x12c418e8a4f0ea2 0xefe14786d71232)) (q (w 0x200c41080730129 0xefc0b2817302e2 0x23ec07a89590032 0x884135826114ae) (w 0x225446381e3115e 0x197c17982eb05e2 0x64c32683890cca 0xedc2b985750096))))) (q (q (q (q (w 0x1f743474095922a 0x1cd448d86f10cda 0x9a418e82a70d82 0x231c0f181a1051e) (w 0xbcc175865d112a 0x189c45786030326 0x24642588623121e 0x3d631288fb0c42)) (q (w 0xefe347866d1499 0x1456139816506f5 0x22540358219020a 0xa9c05881990342) (w 0x110c40145738552 0x1a66139827d0bca 0x7cc0b2804d0209 0x15542cd869906f6))) (q (q (w 0x68415680b108ce 0xa3c46381db112a 0x1e8c0e185730bf6 0x1bc438e87510e6a) (w 0xefc3ec87dd0dde 0x12c407a898f063a 0x246445788fb121e 0x188431386250c46)) (q (w 0x15d4025864d012a 0x3d6255868e812b 0x8ac25086bb0d09 0x25dc34641f3845a) (w 0x253c4de82c4877f 0x25743eb44678692 0xdd4290868e8943 0x1cf43f2874f0fae)))) (q (q (q (w 0x19b41a58643058e 0x1a3c25082c68ae7 0x1286336834b0c86 0x229a342c2f11159) (w 0x231234cc2eb05e2 0xd2c16346bb85d6 0x1cd63a783748de3 0x190c1a58a45058d)) (q (w 0x29364c687d88e7b 0xc742b94a4f86ea 0x294e147890b14a3 0x78c48482690d82) (w 0xbac17986030c42 0x263c32f86bb0d0a 0x294a52cc1c30326 0x23140e18a538da2))) (q (q (w 0x296e2408627115a 0x256452ec0cf0209 0x26aa52fc0e31482 0xf3439984210dde) (w 0x4140588031055a 0x290441f895909e6 0x12e40b880e701c6 0x256618e8a5f103e)) (q (w 0x1acc4d5c6d11215 0x17cc2fc868f0a36 0x1f8c39987d9054e 0x1d3c3a886f70dde) (w 0x1f343a9451b86ea 0xd444d54a418e3e 0x59428d80e7107e 0x224c0d0831d12b2))))))) (q (q (q (q (q (q (w 0x22b447f8a5b03b6 0xe2431386230cba 0x2542408a590326 0x146e326804b0aea) (w 0x199435d8a530d09 0x29640e189090a36 0x12c2ba80950902 0x193452c86d70c9a)) (q (w 0x25424085750096 0x11fc37a8784812b 0xedc52b451b8e8e 0x9842ba804b0326) (w 0xbcc0f18221045a 0x1994025819305d6 0x25632680950c4a 0x187a4acc39f0ac1))) (q (q (w 0x291c15349ab8d06 0xf3c4c887b494a7 0x1e0252bc5bd1323 0xd441bc47818f9a) (w 0x19e435f4a5982da 0x1fa43e6874094b7 0x297e35982c70e83 0x1ca4530c7c50dc9)) (q (w 0xccc1194a63800a 0x1c7e3e6871e94cb 0x2992533c4ab08e9 0x29843b64a65865a) (w 0x1a3a530c3cf000a 0xaf2534c6ef0fb2 0xa3c15349c39386 0x29b63e2876c94d7)))) (q (q (q (w 0x272a537c2990579 0x190c37846f78dee 0x29c62d8855a9397 0xb1a539c5fb058d) (w 0x29de3218a75851e 0xcbe19783370465 0x1baa53cc1a10aa5 0x177410c46eb8dda)) (q (w 0x1bb617781b30aba 0x1e0a53dc29f0c3d 0x3244f147838f36 0x278e1a58a768193) (w 0x297a53bc34b14bd 0x19b432184f506b6 0x29fe3eb868e94fb 0x1a3a540c31d0551))) (q (q (w 0x269c1ba4a83949e 0xf82543c2a9150b 0x17a42f1840d0b5e 0x9142f04a898712) (w 0x180c32f4a8b8bd2 0x19244b84a8d8d82 0x178454585b4951f 0x98410181e29523)) (q (w 0x2a5634082329527 0x1254bca4d0d19 0x156a372c6e70dca 0xfc42da46e78c46) (w 0x1ee254cc5e30bd2 0x166c2f24a9b8e5e 0x2a7e1f3868a953b 0x1c8a550c2990571))))) (q (q (q (q (w 0x1bd43a347238dea 0x1bd637a873a8e8f 0x29ba39dca63043d 0x1ca410f4a6385ca) (w 0x29be2fa854e8e53 0x8ca3b6c76d079d 0x1a4a198c3310656 0xc044e14aa3949a)) (q (w 0x252a4e1c5990c2e 0x12a2552c6d10dae 0x2a9e33f850d022a 0xaea554c7a10e39) (w 0x267c3784aab848e 0x16cc2ae4aad8c86 0x2ac62fc86b2955f 0x1b8400246f18de2))) (q (q (w 0x68449846e18dc6 0x1c82371c62313ae 0x166454a47218f76 0x19fc28686c8952b) (w 0x19241a482cc9567 0x2ade33c86c0956b 0x1dda549c1931525 0x17cc1624777931a)) (q (w 0xd1454d42c5859a 0x1abc359825d0b7a 0x1df64da877c859b 0x11c24c6c28f0595) (w 0x15824dac0b10956 0xd2c5414a9b8752 0xc743464ab98cda 0x2af65228a749577)))) (q (q (q (w 0xaa455fc5f90d1d 0x1bbc39987d91583 0x1c063e987008ddf 0x1cce44a84f11149) (w 0xa8622b82a10c3d 0x2b023ecc35f0d91 0x25a561c7df0e72 0x18943324ac580ba)) (q (w 0x29de3218a76958f 0x272564c7e50e35 0x1b5c2f44acb80ca 0x2b3e2708470959b) (w 0x412568c2f3131d 0xd2453a4ad382ca 0x2a1654282a695ab 0x2b1a56bc3510d65))) (q (q (w 0x7cc30f4ad985e6 0x2b160398ac483e7 0x1f6256dc2ff0675 0x1ac08247d98d02) (w 0xdea56fc2f315bb 0x189c3324ae184fa 0xcf2572c2f115c7 0xa245654ae7848e)) (q (w 0x13c433689b29597 0x88454c4ae98c82 0x2a4c310862303c6 0x263c32f82eb05e6) (w 0x78a54cc193128a 0x9a433382eb05e6 0x12c0c98a99151a 0x2a364cf82a88ccf)))))) (q (q (q (q (q (w 0xde454cc9bd0589 0x19342ba866695d7 0x189c17286608ccf 0x2bbe36e892895db) (w 0x11ba578c667012a 0x2bd62a78af3871e 0x199257bc64d15c9 0x1c8c0fa4af98c46)) (q (w 0x199c3688af095f7 0x2bc62f7854e8ccf 0x2b7a57ec7e50f3d 0x13fc56b4aff82ea) (w 0x2c062fd855095af 0xfc42f14b038556 0x8fc15c4b058bd2 0x2c1e12286a30c2e))) (q (q (w 0x2c26085810d13c1 0x1fa257ecafd0fc5 0x18943314b0b8f9a 0x19342a1857c961b) (w 0x2c462e78232961f 0x2c4e3468a490f45 0xae258ac50b0d85 0x2c5e112829b037a)) (q (w 0x278258cc2490291 0xaf258dc5b90b76 0x2c7606a8105004e 0x11fa4abc4ff12ad) (w 0x17e41674b1f8bfa 0x1eec3f487430d72 0x2c863d587ad0f9a 0x135c591c4330a79)))) (q (q (q (w 0x2c86590856e964b 0x1f8a3d1c7cd0f45 0x166c35147e3934a 0x2c2e58587aa934b) (w 0x22ac45c896d106d 0x1eb63dd87ac92db 0x1ea2593c42d0a75 0x18c52e47a99592)) (q (w 0x252c27f884e9593 0x28142354b299232 0x1e963dd87a4940b 0x263a3ddc64d15f1) (w 0xbec5734b2b8dba 0x1f2a573c2bd0576 0xeb42b847cb9492 0x44e08983089493))) (q (q (w 0x27ea596c5a50d45 0x10c2be49fb84c6 0x2cc606c8472965f 0xae2599c6130d81) (w 0xaf259ac6050c36 0x1259bc6050c36 0x1bc58446eb8dd6 0x2c260b381370276)) (q (w 0x2b5a59cc6510af1 0x17040f34b3b8c82 0x194c36082df0b92 0x2cfe1a88978967b) (w 0xcf2504c3611411 0x6e415e4b418456 0x9b416f4b438c62 0x194c33c83610d82))))) (q (q (q (q (w 0x2d1e2a0856e968b 0xaf25a4c3bb0795 0x1c0774aab9556 0x1e0c23f4b4b8012) (w 0x1ddc1bb4b4d8fd6 0xc8c25f8b3e8eef 0x2d462988104969f 0xddc3abc7590ead)) (q (w 0x15042b84b538fda 0x2d5e336868e96ab 0x2d6614c8b4514c9 0xaf4239839f0379) (w 0x1eae3e687aa96b7 0x156a5aec4d308e1 0x14da5afc5a70736 0xa42394b6189d2))) (q (q (w 0x19b45a98ad696c7 0x1c4a5b2c64106a2 0xefc16047138eb2 0x2d9e2558b60877f) (w 0x26ea4f7c63b13dd 0x19b456b4b698776 0x2354191881895af 0x1b0c2e48a9496d7)) (q (w 0x29b43ae4b6d8d8e 0x28321cbc397079e 0x2db2506cad706a2 0x19442e087d91332) (w 0x1a8430985629333 0x8cc1af86c294db 0x182c3634b6f952a 0xa7407746c58d8a)))) (q (q (q (w 0x13fc16046c78532 0xac12481bc96e3 0x256e016895a96e7 0x7925b9c19116e5) (w 0x16542e841e58326 0xef61c483bc8ba3 0x116a2a2c38d0a89 0xe1c1d5445b8716)) (q (w 0x78e0c981e28757 0x79a0f4c19303d1 0x164c2da41e78326 0x6f60c881bc8b6b) (w 0x6fa0ddc1910375 0x6440e041bf8322 0x28d62ca8a348383 0x298a371c6210dc5))) (q (q (w 0x193c5764a638c4e 0x27ee0c889fa95db 0x16822d1c58b0b45 0xe0c22945a18b16) (w 0xece1c083b288a7 0x16fa1dac3810769 0xdfc1ca45bf8b1a 0x16f62c685bc872b)) (q (w 0x28ca0d4c1890351 0x22245214a3380b6 0x256631789589487 0x2b12557c629155d) (w 0x18bc54d4ac582fa 0x2dd632686649537 0x1aca598c6331661 0x190c4d94b778c6e)))))))) (q (q (q (q (q (q (q (w 0x29b63148a6c9367 0x2c1a56bc64115ad 0x19045b84b078666 0x25ae321896a96e3) (w 0x2a2251cc3871471 0x180c4e14a89844e 0x2c5e1178b169387 0x283252fc64314bd)) (q (w 0x163458d4a0d8c82 0x1bb631386ec9637 0x258a590c6471641 0x6242b249638026) (w 0x1637480048acb 0x87a374c725043d 0x1cac10f47258e4e 0x1c9e3a482f8843f))) (q (q (w 0xf3a17cc74b05f1 0x1dac1e7472b8ed2 0x1d2e3b783ce8e93 0xf3a3b4c771079d) (w 0x1dd422943cf8ee6 0x12563c7849488a7 0x17fa3b5c7bf0bfd 0x1f0c2ff476f8f82)) (q (w 0x1c3e3f2870e8bff 0x1252393c7e50e4d 0x1f6c3b544958fb6 0x1dbe3e6876e8ed7) (w 0x1c32388c79b0e21 0x1d6417c470d8eb2 0x1ba63e986e885f3 0x1bfa395c7d30e55)))) (q (q (q (w 0x1f5439246ff8faa 0x1d263ea87488e4b 0x1d7238bc7c50e2d 0x1f143b247598f8a) (w 0x1d963e2878a8ebb 0x1d2a10fc7b7043d 0x1e4c382474b8f6e 0x1d7e3c9875e8e0b)) (q (w 0x123b8c7930f19 0x1e4c3b440058f26 0x1be63a686f88ed3 0x621ebc3d70031) (w 0xe1c00c438b8716 0x1d3642f8018870f 0x621bec37d0031 0xe3400c43898712))) (q (q (w 0xf4e1e98018871b 0x621eec3dd0031 0x239c00c47739122 0x1e2e46d80188eeb) (w 0x623c6c8f50031 0x237c00c478f91f2 0x1e6e46180188f27 0x623dbc8eb0031)) (q (w 0x22ac00c47bf91c6 0x1f0e3ff80188f83 0xf8200cc81d0031 0x218c1f04017802e) (w 0x3600683e08f8b 0x1f12009c01307c1 0x65c2a243e190fa 0x1d360c3874c8a8b))))) (q (q (q (q (w 0xe321bec86106f9 0x21543b9438d832e 0x1dd643987748ee7 0x1e323c5c8670f15) (w 0x22243c7478d910a 0x1e4e43587928f1f 0x1eda3cdc85d0f35 0x21bc3df47b790ee)) (q (w 0x1f0642c87c08f7f 0x623e1c7f50f85 0x18b458340199026 0x1f3600389628f8b) (w 0xe2a3e9c1a11605 0x171c3eac013001a 0x158a3edc45712ce 0x12ac30c86930b36))) (q (q (w 0x1f96317846f08e6 0xdc23faca1906f5 0x1ffe1a48a8f137a 0xa9a2abc1a10aad) (w 0x1f5240ec1a113d6 0x164c2d587db0a0e 0x11c44b7845708aa 0x286a3eac62b09a6)) (q (w 0x1645b447db86a2 0x115c1d0838a90bf 0x134c238846f10c7 0xc7441648918c56) (w 0xa4439d48ab8636 0xe7c1e6473b8526 0x6f246dc43f1187 0x237e15e8aab004e)))) (q (q (q (w 0x20764fe87a11039 0x34009801711e1 0xe8c1e648e3927e 0x38c1c348e7887e) (w 0x38c47848eb81d2 0xd2416448f581d2 0x258e03588da91f3 0x76c4f5c6550af9)) (q (w 0x2c0e3a382c89437 0xa3c1ad89570fda 0x16a419e4b078c76 0xadc15e855d0536) (w 0x2de60d98631166e 0x2dee2d384390bc1 0x2df628185070025 0x7025bfc24f0d49))) (q (q (w 0x7745198215047e 0x2e061ad8a8e9467 0x1a04555833d0575 0x279c15446818c2e) (w 0xdd24f3c28f0cb6 0xc6c3fa4b83942e 0x2e0e5c1865a970b 0x35c3b94b8786a2)) (q (w 0xf9c4f04b89818e 0x15442a9858b0472 0x1b0c13883669717 0x235a5c6c67914b6) (w 0x253a5c7c3510692 0xe241e44b919432 0x2e4e07180e911d6 0xa645cac1b10579)))))) (q (q (q (q (q (w 0x180c3404b978c5a 0xc7419188168d03 0x141c21685329733 0x2e7622b83869737) (w 0x1c225cfc46f1312 0x27ea036c39300da 0x85c10a82df06ba 0x76c32985c10e2a)) (q (w 0x1ffe18d87fe86bb 0x27ee1478a8d151d 0x38c3b94a8d8692 0x38c3e04ba181d2) (w 0xc6c4a74ba381d2 0x17040ed8578974b 0x2ea61c78474974f 0xb225d5c5b70d61))) (q (q (w 0xbc15c4bad851a 0x2c5e58b829b175f 0x29823adc75b0729 0x154a530c44d0896) (w 0x19e43614bb18332 0x6640e181f49767 0xa6c58b82ba976b 0x13b62768a22962f)) (q (w 0xeaa511c1cb168d 0xa6c0894bb787ea 0x62c0c481f48227 0x2eee14b82c89773) (w 0x2025dec67d0d49 0x72c2b843f987f2 0xdf25e0c541177f 0x11c25e1c0cd01be)))) (q (q (q (w 0x18b42708bc581ba 0x2f261fd86a4978f 0x11c23bcc4dd0ef1 0x7241654bcb81be) (w 0x34009878e979b 0x17c04f4bcf928a 0xd5c3594bd180e6 0x299e0588a6686af)) (q (w 0x2f4e0c5818d0595 0x25a25eac7130299 0x1e543a38bd792ea 0x1a344a04bd98f3a) (w 0x11c25edc58b0b22 0x19c43474bdd8162 0x25fa18bc31717bf 0x95c358497f8c66))) (q (q (w 0x1ec42d14be184aa 0x168a5f1c58b0e56 0x1bac3b04be58472 0x1d861bf8023072a) (w 0x15425f3c3631765 0x6240fb458f8b1e 0xc445ef4be98316 0x95c1298b4697bf)) (q (w 0x1f3e3d287ce84a7 0x153a5f5c5c10bd1 0x185c3524bed8a82 0x16343574bef857e) (w 0x19d45bb4bf18b22 0x18b45f74bf3868a 0x2fd62e086c497df 0x17925fbc6331211))))) (q (q (q (q (w 0x18e45aa4bf98886 0x2fee185837496ab 0xdd22c7c58b0b1d 0x29bc3464bfd868a) (w 0x2ffe019838694df 0x1dd2600c02103ed 0x300e00680170026 0x2d1a602c5c10d91)) (q (w 0x18b45fb4c078c72 0x2ffe0c88bfe97ef 0x1ac2604c66b0d91 0xfd42724c0b8cea) (w 0x171c52d4c0d88e6 0x30462d689b0981f 0x26a609c62d0666 0x264a60ac08b0862))) (q (q (w 0x305e31689938d9a 0x30663b487b30b41 0x1db260dc7b90b79 0x17042bc4c1d8eba) (w 0x2ff61888bfc983f 0x30862e281df0af1 0x1e4a611c6cd1825 0x245400b800d0026)) (q (w 0xde452081f8984b 0x309e30986c89483 0xa740668aab16b5 0x1b0a614c97f0c66) (w 0x19e43668c131412 0x30ae3ab83749827 0x1ad2616c75306e9 0x2c2c35ac6b70bda)))) (q (q (q (w 0x53a35bc6431446 0x25745eb4c2f8e22 0x30c63238a2297af 0x7da3d4c7a903f1) (w 0x15040e585531552 0x30ce4ba86b29553 0x107a61ac67b11c5 0x101c2b84c378852)) (q (w 0x191c2a085851446 0x55404c4a238396 0x10d44714155813e 0x287c5244c398852) (w 0x293e5278b569493 0x1a8a61dc67d0d45 0x30f61198a650b5a 0x170435f86130af1))) (q (q (w 0x184c2bb4c3f8da2 0x170404a8c418d7e 0x1eba61fc6d1187e 0xc8c5414c438e8e) (w 0x2a5c1ba4a838972 0x170c1db857e952f 0x311e37b871a988b 0x2f3e4a28017179d)) (q (w 0x1bc2624c6430d61 0xb02378c95d12ea 0x1ea42b84c4b92ea 0x16142a086470396) (w 0x313636589b08f53 0x313e0ca81910571 0xb22628c647177d 0x2f5a629c74f12ba))))))) (q (q (q (q (q (q (w 0x3341c44bd78c86 0x2f663218bd898ab 0xf2a62bcaa306f5 0xeac1e44c5980aa) (w 0xd2c5eb4c5b93f2 0x15dc13681e297af 0x110c1e5426d8afa 0x165c2a24c5d80aa)) (q (w 0xf2c01483c48a8b 0x31861d583c498bf 0xd2c5eb874f06f1 0x31960e58aea98c7) (w 0x2902633c0cd08e5 0x2ebc15d4a418396 0x2f265e48c4c975f 0x148a4d2c30b1349))) (q (q (w 0x19b43574c4d8842 0x31ae2e38a9098d3 0x31b62d584dd12e5 0x31be06e83310575) (w 0x197a638c61d057d 0x11c2639c64b0da2 0x94c1bc4c758c1e 0xf601e83b298ef)) (q (w 0x191c1a381cf058d 0x31e60e882ca8767 0x31ee04e80250135 0x15e263ec5c10aed) (w 0x192c35685770cce 0x31fe1cf81bc8ccf 0x26c04e80250101 0x26e040809e804b)))) (q (q (q (w 0x1f9a640c509164d 0x1b644d74c838ed6 0x3216041809c935f 0xda61b4822b06d9) (w 0xef21b6c6d31455 0x18942394a2b8826 0x18c06a8104990f 0x322e3298ab69913)) (q (w 0x323607080e50ee5 0x1a82295c5270a55 0x193c4d74c8f8db6 0x324e269846e9923) (w 0x11aa64ac5a50d41 0xbfc0914c978ef6 0x3d618580f49933 0x17aa597c041165d))) (q (q (w 0x9c54d4c9b8b4e 0x327e2cd854e993b 0x32863368a690fcd 0x198a651c05d0209) (w 0x329e3108ca58dae 0xe2a654c6d1131d 0xfc0824cab80b2 0x31fe1d08c7e995b)) (q (w 0xaf4657caab0379 0x32ce31982ba9963 0x32d62d481b70ab9 0x2562bb80950af1) (w 0x1b9a65bc5430ab9 0x19041604cb98a86 0x32f663f846e9977 0x25265fc04703cd))))) (q (q (q (q (w 0x3292660c64d0a86 0x260e31185a51306 0xaf2652c39f08d9 0x134c3534cc3997a) (w 0x331e21f85ea998b 0x50a585cb0b0d61 0x14ea664c15902ba 0x6341634ccb887e)) (q (w 0x25743e34ccd8316 0x33463128470999f 0x1894669c3a108d9 0x335e36c853699ab) (w 0x23da66cc2f11151 0x33763698cdb949e 0xc8c66e86c319b5 0x47418181690692))) (q (q (w 0x128c2538127097e 0x18452e411d9076 0xaec14e8bfe94bb 0x25ac23f4cdb856e) (w 0xdf266fc4ff19bb 0x33542388ce18152 0x338e24e84a50c4a 0x1894672c48111b1)) (q (w 0x33966718ce499cf 0x2e6425f8c971585 0x339447086d911e6 0x22a440d837f0706) (w 0x238264bcce311b2 0x237432f86dd0902 0x2372672cce311b2 0x338c674c8d90902)))) (q (q (q (w 0x20ec05e8a8c99d7 0x129c51d811b1036 0x14da08dc49d0946 0x47405e817b192e) (w 0x22a467188d91036 0x14da08ec4a3093a 0x46c08e817f0dba 0x188445488f3063a)) (q (w 0x33ac4708ce50c4e 0x128c4608ce311b2 0x2d3208dc8dd093a 0xe0c1c08ad709fe) (w 0x5ec29b411d8c92 0x47441d86dd192f 0x1274251848111c2 0x325e36c8c9699cb))) (q (q (w 0x1274251848111c2 0x5b466b88e099d7 0x1e14389814d02ca 0x33ac41d84ff08fe) (w 0xe0c1c08ce511e6 0x192424e84a3020e 0x338c46c4cd78696 0x46c32588f719ae)) (q (w 0x1b1208dc8c111ba 0x35c6704cd78b92 0x338e21f853299c3 0x36c672c3a108dd) (w 0x33b624388d899d7 0x11c2677c8f30c56 0x12946768cf199c2 0x153a676ccef093a)))))) (q (q (q (q (q (w 0x1b6c6714cef8f9e 0x196a679c49d0946 0x33cc4704cef99de 0x33c2676c8f319da) (w 0x23ba678c49d094a 0x239a676c11b19da 0x1ef439a48e780c6 0x1b5447b866d0696)) (q (w 0xe0c29a853302ca 0x1cd618e828f070a 0x128c477863d087e 0x46c67688c1093a) (w 0x33ce24188dc99db 0x22a43198cf591b2 0x33b608d88ef19da 0x33d267bc43f0a69))) (q (q (w 0x33b408d88ef19e2 0x33c624188d899db 0x11bc05583a106f9 0x33ee670849d19f3) (w 0x236267ec48511b9 0x33b4470848719f6 0x15da08dc11b11de 0x19442e68ced876e)) (q (w 0x33fe2c4855299f7 0x6640dc888f11ca 0xc1415d82bf05da 0xe141bf837d0246) (w 0xbb40d982b69a03 0x19442e086be9a07 0x2f565ea87849a0b 0xa3c18e87bd14fd)))) (q (q (q (w 0x238253fc3850706 0x5ec08f4d0799fa 0x109c29a4d0982fe 0xe0c1c08cde9a17) (w 0xe045ea847e99bf 0x272446c4bd58706 0x338467c4d0d8906 0x1b1267cc8dd19e2)) (q (w 0xc0c687c5c70a0e 0x344608f8121002e 0x344e00b800d06f9 0x23b41f78d15885a) (w 0x134426a8d109a2f 0x1b545168cf311b2 0x32646804d1191da 0x1f7431987a30156))) (q (q (w 0xc8c53f868f1152 0x1354479881b0cda 0x23dc31e84ab09a6 0x341c67c8d171a22) (w 0xaa264cc8c10236 0x2f418d8a05940a 0x34061bf8383051e 0x11ca64ccc9919e9)) (q (w 0x34044544d11873e 0xdf440d88d901aa 0x3264054813f19c2 0x4fe4608cf90956) (w 0x154a64cc0bd0551 0x68467f47cf8f9e 0x196a67cc38506fe 0x19b43b58cff8f92))))) (q (q (q (q (w 0x345e12581ba9a03 0x236c4ac855b00c6 0x23942a1862f073e 0x223c2c3858911d2) (w 0xe141c08bbe9a33 0x345621c8d14977f 0x1b1268dc50b0d89 0x1aa268ec5c70a1e)) (q (w 0x318268fc62b09c2 0x36c1be4d2198be 0x1f3c32d40a98152 0x348e2a189588f9f) (w 0x32692c62b16b9 0xbfc5b78bc90a1e 0x48c08f82250456 0x192c31088ed10c2))) (q (q (w 0x22425b7c6790d96 0x1a9417f81230152 0x1b642698cd50c2a 0x2f261be862110c2) (w 0x339266ac4f317a9 0x3372693c0d709c2 0x13c432183830702 0x2dbc47b834b11ba)) (q (w 0xdf45e488e11a4e 0x2f26179866496df 0x197a57dcafb0f4d 0x3376365864b0c42) (w 0x4fc4778b6f19d1 0x325b7c8c10236 0x34a629e850907e2 0x325c2848b250019)))) (q (q (q (w 0x494091817709b6 0x325e36c88ed05fe 0x4940bb8d290a6d 0x136c35386a50cfa) (w 0x325c36c862111da 0x34ae0bd8c809a53 0xc1c35284d7001a 0x325c6948123023e)) (q (w 0x23b45b788e10db2 0x4fc47786210236 0x1bd43d34b6f86fa 0x34a617882ba992f) (w 0xaa266ac64919a9 0x197a696c7bd0e62 0x12ac2354d2f8c9a 0xe0c05e8a049a63))) (q (q (w 0x18845ae4a0586fe 0x2dbe0558b6e9a67 0x34d623883f508e5 0x412606cc0d08e1) (w 0x574361415182a2 0x29fc33688f70da2 0xbfc1818d291152 0x2bc3248123023e)) (q (w 0x237430786150c3a 0x206c25c8ce1181a 0x2be31288e111e6 0x3bc0ae815b0d85) (w 0x20ec1a48cd482b7 0x56a0aec16502ea 0x29fc33688f70da2 0x57408282f11152))))))))) (q (q (q (q (q (q (q (q (w 0x2dbc479810700c6 0x4fc477837d0152 0x237432486150c1e 0x12ac672415b9182) (w 0x25f41be80a902b6 0x2a409f88ef0c4a 0x23bc5b780af06fa 0x2384460811b027e)) (q (w 0x2be1a48bd48153 0xdd2054c0ab0151 0x9f41bc415b98a6 0x2f5621a83cc82bb) (w 0x33a266ac6271a51 0x3452054c8e10152 0xc0c5b64ce191da 0x28b40bf8121044a))) (q (q (w 0x4864308ce10a76 0xc0e18383030d85 0x1cd2183c66d1365 0x22a453f84ab19c2) (w 0x33a6336864305e2 0x23dc32586d30241 0x2a3c324851a8243 0x142c41d88dd0692)) (q (w 0x345627483830702 0x190c3368c83060d 0xe0c2748d1511ee 0x197a641c28f070a) (w 0x33a40904d298c46 0x2cac17888a91906 0x23bc5b788f30152 0x2a6460811b027e)))) (q (q (q (w 0x6e408dc3a30ac1 0x1b4c325865e8243 0xd240b68378827f 0x320e207801296df) (w 0x15f2674c5a50ab9 0x10b40094d37808e 0x5dc29b853b09b2 0xc0c00788ed0246)) (q (w 0x14da69cc64d0da6 0x129c24e86c302a6 0x54e369864d1a72 0x1afc36185cf06cd) (w 0xc0c0a98125094e 0x1b4c32680a9001e 0x19240b280ae82a7 0xd240b5814c815f))) (q (q (w 0x2bc29e843b0ffa 0x136423f87850e26 0x142c5be883b023e 0x23b41c084e90946) (w 0x192400781070706 0x2a446081530da6 0x339c32f415391ba 0x1c4e6738c728607)) (q (w 0x54e46e815311c2 0x1e1618386d711e5 0x11fc27887830fd6 0x19241c1838109e2) (w 0x339c36e88e099cf 0x2cbc62d4ce791ee 0x197c30286250c46 0x34e632680070776))))) (q (q (q (q (w 0x34e269dc1770a6d 0x2a4460815319ce 0xd2c164415391ba 0xac42ae4ce7851e) (w 0x34f6178898e9a73 0x197a69fc4e90a65 0x10e40094d418c1e 0x14f4251840f1a87)) (q (w 0x13a40574d458a6e 0x3514671883b020e 0x2be46e88e111da 0x14ec5be811d11ed) (w 0x4f44798013084e 0x127408f84db09b2 0x238400788ed015e 0x23ca057c8dd1076))) (q (q (w 0x1b4c36c88f7023a 0x238446e883b015e 0x1ebc3a389ca815f 0xf2c51c83cc820f) (w 0x23b421f805902f6 0x238436e80af0152 0x297a057c8c10152 0x223c1a5828f0396)) (q (w 0x19b417882f31152 0x192c1814d4589e2 0x23cc4c78d4511ee 0x351e1cf855a8607) (w 0x2efc2c289a311c9 0x12043a188d90f5a 0x22a444781cb13c6 0x192c47b82f105e6)))) (q (q (q (w 0x19244c7865f0c1a 0x237418189a38c42 0x2bc0a988e91182 0x35260e58ab48607) (w 0x2e646a5c28f0551 0x2c406c80d31152 0x47437a883b02a2 0x1b5c3c288f30fda)) (q (w 0x199432588f709e2 0x236402c82f30c4a 0x3644544d4d8902 0x1d1c41d8a7502a2) (w 0x1fb408e8d450696 0x192436b878511e6 0x1f920a8c4f10396 0xa9c15481990162))) (q (q (w 0x54436888f68f0b 0x223c24088d900b2 0x23a405783031a9a 0x2a446088dd02a6) (w 0x187434d82ba815f 0x54606c8b3108de 0x23ba0a9c31b0551 0x18bc6884303890a)) (q (w 0x1de631587789a23 0x129e33e84a70245 0x2b3e31580d3159d 0x35161d584290799) (w 0x11c2500c6151401 0x23ba6a6c4a5093a 0x262267ec0af19fa 0x93c0918339094a)))))) (q (q (q (q (q (w 0x129c35286a105fe 0x3c36d862b09a6 0x48e67e88e10152 0x33c2253c6291929) (w 0x48e05788ef0246 0x3256057848311dd 0x14f429b83f71905 0x39441d4c838d42)) (q (w 0x1b3c47b834b19be 0x11c464986151906 0x236431580d31a9a 0x2a4476817f192a) (w 0x230405788ef0c7a 0x33f4470812309b6 0x320e30a86a48247 0x237264ac63d0cb5))) (q (q (w 0x5ec67b41238246 0x23cc08e883b19bf 0x14da08ec49d0946 0x353624e84a30daa) (w 0x353e4a789bd11f1 0x5ec0bf883b1036 0xa3c18e8d4d1aa3 0x120c46c89891152)) (q (w 0x23cc31e811d11ee 0x237424e84a511de 0x34c072811e823b 0x3c46e848311b2) (w 0x6641398212893b 0x27f43a782a706e6 0x2a3c17a873f12ba 0xd24152828f063a)))) (q (q (q (w 0x18cc65e82be894b 0xbb424188d909aa 0xc1417f84a51152 0x20ec08f8125044a) (w 0x1274082804701ca 0x23cc684805911ba 0x48c08e800f11de 0x2a40578cfd11c2)) (q (w 0x128c51840a99182 0x4761cf846e815f 0x33cc46c811f81b2 0xc160098ce08247) (w 0x287c24ec7c70cb5 0x28c631e8bbf094b 0x9841318b330af1 0x170454585e90516))) (q (q (w 0x1f6c47b86d50ca2 0x60c41d87fd04fa 0x2cce447816502f6 0x23dc3e38975060d) (w 0x1b6c36a865b11e6 0x2ccc29a853d09d2 0x18f44478a3111d2 0x236443189889463)) (q (w 0x218442f88dd0906 0xe840248b9e90c7 0xa040f44ce181b2 0x33d267ec219042a) (w 0x1ac1e683cb19c2 0x10fc46088611462 0x1ac43183cc9463 0x160c2c488e9111e))))) (q (q (q (q (w 0x48c472843f1462 0x218e22b84708247 0x30ea518c0131a25 0x23b41824c3b8b4a) (w 0x33861f78305885a 0x2372689c5c10bc1 0x13a41c1838108fe 0x28c64768a309a9b)) (q (w 0x35366708d4d0a75 0x17826a9c4971995 0x10643d0854f0b36 0xdfc6a68a310efe) (w 0x14ec2c4863d070a 0x179a3bfcd5319c2 0x2ccc4744ce184c6 0x18f429784a5177e))) (q (q (w 0x2cce472888f0b12 0x2c44dd80fb056d 0x2364518846b076e 0x23a440d84d50992) (w 0x2efc18583230332 0x258450f868f0aa6 0x1f1c33689a10f42 0x196c47988f70f92)) (q (w 0x2ccc3bf86db0daa 0x18f41c2837f0706 0x239444785890956 0x1dfc2688cf48eff) (w 0x2eda3bfc1231182 0x1ac17683cd1912 0x36417681049667 0x10fc5998bb780d6)))) (q (q (q (w 0x2efe03589ba9667 0x171c1918ab911ed 0x23cc5488a311036 0x134c26284d509a2) (w 0x33cc46c84ab11da 0x2ccc298852f02ca 0x48e46081230efe 0x344422b80630715)) (q (w 0xe7c1e280431786 0x33d421f886111b6 0x131c25441238246 0x2cce22b8d108eff) (w 0x142429a4bc399e2 0x2cb63148b2c99e3 0x12a26a6c34b06e5 0x1b126a9c5030cfe))) (q (q (w 0xf126aac40f0822 0x258c4474d57876e 0x23a42c1858711ca 0x1ac4474963876e) (w 0xf2c1cf88e50b12 0x13145188963078a 0xe0c680496389a2 0x2e4441d4d01870a)) (q (w 0x340447b86d5145a 0x23cc40d832912c6 0xa3c31e84d309aa 0x23cc3368a7e92c7) (w 0xca45024a7f91ee 0x23cc6acc81b1a03 0x356e25584d709b2 0xc124b1c96319e9))))))) (q (q (q (q (q (q (w 0x28c26aec3ef098e 0x340440d84270992 0x357447983ef0956 0x236426283049a03) (w 0xa3c4b183ef1a02 0x258e03583ca860b 0x340640d831b1aa1 0x22a4147863d02fe)) (q (w 0x22a418284270a6a 0x146e28d8b809aa3 0x141c41d88f711ba 0xe046a884e90a12) (w 0x2e06454863d0706 0x18f41c183810a35 0xdf402c83cc9aa3 0x10cc1cc80d7018e))) (q (q (w 0xc142828a311a1a 0x23040918b811152 0x354468a88f69abb 0x48c4548d5d1076) (w 0x354646e84e91182 0xfc423686150d41 0x28a26aec62b07da 0x206a6afca3108aa)) (q (w 0x1cc4154832901a6 0x19ac23887bd0162 0xe0c22a84a90c06 0x10e439a4d61870a) (w 0x35446b08a310c7a 0x22a414783051702 0x2a4460863d0246 0x34c68085348e6b)))) (q (q (q (w 0xa3c31e8d0d0866 0x23cc6af88dd060a 0x2a45c08d510e6a 0x230409188a9060a) (w 0x1b7429940a999ea 0xc1602c83bc8247 0x2dd439ac3cd078a 0x356a5c0c62705e2)) (q (w 0x23645c088a9051e 0x48c5c0c4d107ea 0xf445c0412387a2 0x33d60bd85169703) (w 0xdb41ea83d10a7a 0x2e0436e82f10c4e 0x345428b4d018246 0x22a436e853d02f6))) (q (q (w 0xf440918b811a02 0x2a447788c107aa 0x12ac2648d588247 0x1ae41ad883a9703) (w 0x2e0429984e90a0a 0x190c336876f0fd2 0x170c2e08a3111ee 0x23cc548828f0b6e)) (q (w 0x188431188a911b2 0x193432f86270c4a 0x1ae61c2838311da 0x146e47b851b1075) (w 0xe0c1c085030a0a 0x141c28d483b89d2 0xe0441d8a310a12 0x336446e84e90706))))) (q (q (q (q (w 0x31cc53f451b8c8e 0x20ee255862509a6 0x20ec18d8a0511b1 0x2a4477817f1036) (w 0x22a414784ab0c8e 0x14cc29d8d3d1182 0x48c35c88e90a36 0x2cac46080a911de)) (q (w 0x23bc36e80a911de 0x31c1be40a98152 0x131422a8cd308e2 0x2a621f80a88247) (w 0xa9a28dc31d0d25 0x34dc13646b9863a 0x13c45a683069077 0xe0c1c0871311ee))) (q (q (w 0x237432480a911c2 0x193447447139182 0x2384460865f1346 0x1b5c31088dd0152) (w 0x27a389c71311e6 0x277203bc43d00ee 0x10a42f4443d866a 0x268e2e585e29183)) (q (w 0xdd2502c3b70795 0x2a46834a7f82e2 0x196a054c71311de 0xbac57c47138b06) (w 0x2e0630c855a969b 0x18642b08d170ab5 0x2f0c1be4cd38c0e 0x23bc080806300b2)))) (q (q (q (w 0x2f0e46e80a905d6 0x2e1266cc43f0799 0x134c0f688e102e2 0x23a447985870ae2) (w 0x15842cd85430d22 0xab42fc81990abe 0x1bd44b08a1f0552 0xe043e887c90f8e)) (q (w 0xc6c255862f070a 0x238468c865a8d23 0x2c440d8691090a 0x18ec23980d308da) (w 0x223c24188d90c5e 0x22a417588ef05ce 0x1a4646e80a905c6 0x238440dc4270799))) (q (q (w 0xfec51888e9890a 0x334c2ad80d708de 0x18bc348861908aa 0x23bc5e1848311b2) (w 0x2a417182eb05ce 0x186464e469191ba 0xfc071847306fa 0x3ce31780a901e6)) (q (w 0x23a2479c1db0429 0x237424188d901e6 0x23a60638b3281e7 0x28c406b84d11a19) (w 0x23a4074812306fa 0x120c46c862f01e6 0x3ce46e80a91a0e 0x3cc477864f15f1)))))) (q (q (q (q (q (w 0x2772079c0a90d22 0x1b3435041238db6 0xdf631486790b4a 0x193c2408ac711b1) (w 0x1a4624288ef0152 0x2a434882eb0605 0x1b74331430391ba 0x28c61758b2a8d23)) (q (w 0x2cce18188e10152 0x10fc5e1c06b0799 0x23942c4888f193b 0x23bc18188e101e6) (w 0x9f40fd4d019666 0x33e40d087a70e46 0x1ac033888f0ffa 0x239459988ef009a))) (q (q (w 0xc0c4708cd901e6 0x18ac23647fd9a02 0x18cc15e4cf989a6 0x33cc4774d0781b2) (w 0x18ec3e74cf39666 0x236468388dd0332 0xa641718d0119e6 0x2ccc47787fd1152)) (q (w 0xe141bf80f311ca 0xcc47540f38152 0x239613e8b848ffb 0x2364599c3a111d5) (w 0x2a443088dd0906 0xc0c47040f381e6 0x3cc47782eb1656 0xbac56340f38152)))) (q (q (q (w 0x193c56343038c9e 0x2d363278b4c91b3 0x33ce14c86310579 0x18c40d980c50579) (w 0x303e2838c0e9a03 0xeaa686c31d06e9 0x34561e28c5f07ee 0x1b541e8842d18d5)) (q (w 0x3400b878a98d7 0x44a68cc9050026 0x8cc54a833106be 0x1e2a089c2870506) (w 0xae269bc0c501aa 0x85a6a8c1b30536 0xb7a6acc1d70502 0x10541824d5b8caa))) (q (q (w 0x15da182c3c5079a 0x12441e74d5f8ca2 0x19442bf4d6187d6 0xcc0dd4d638b82) (w 0x157437382471acb 0x16944ee86a10c26 0x98410a4d678dae 0x299415a8d698432)) (q (w 0x5cc0b687f09ad7 0x2dc05f86ea9adb 0x350e2138d429adf 0x8ca645ca091915) (w 0x1a94350824f05f6 0x1cee39d82a89ae3 0x6a26b9c3270d1d 0x1ca40028717179a))))) (q (q (q (q (w 0x8ec34947178e5a 0x25844fe8327054e 0x6240c686b89aeb 0x35de36b88828d73) (w 0x21b26bcc6d1110d 0x29dc42d4d7b8dba 0x215a6bec83101ce 0xdd4013831d14c6)) (q (w 0x1fb407187570e9a 0xd4453e8b3b10b6 0xfc0c6818b02da 0x13c46be88690cda) (w 0x21b4443866d10d2 0x1b5c36e86d11106 0x35da531c18d0316 0x19241a584f10582))) (q (q (w 0xb2c3a387ed1af2 0x35de0c6818b0c92 0x41435c82f110ad 0x21b436c817b1106) (w 0xb2c39f89fd1aee 0x39c42d88690c92 0x35de531818d0316 0x1cc44ba8ad71af1)) (q (w 0x21a436b88830d72 0x33526bccd771062 0x1fb414c875717f6 0xd4453e8ad710b6) (w 0x62c43486d1110e 0x215c6bb8831031a 0x59436b88831af2 0x215c17881051af6)))) (q (q (q (w 0x298e0588a631af2 0x329a53ec0e30e99 0x189c3484bfb8c9e 0x2b8a348c2e50c9e) (w 0x35de1728ae38c9e 0x35e631980df1729 0x35ee19181691705 0x2e5e17080d5172d)) (q (w 0x219253ec0e914f9 0x21fc06c8d7d8906 0x21a46bc8d7c9aff 0x21fc170829914fa) (w 0x1ac10c4d7d9aee 0x31406a874c9b03 0x36160b483749b07 0x1d326c3c43f0bc9))) (q (q (w 0x60c04e4d8991d2 0x206c0064d8b888a 0x115c074874d00c6 0x31fc26284d11662) (w 0x3646838aab1986 0x21b443282e30c66 0x21e443484850906 0x35f46bb887f0532)) (q (w 0x5c006874c9037 0x16ac4d84d7d96fa 0x363e4ae849c9b1b 0xaf26c8c6d9131d) (w 0x363c1654d938c3a 0x21a4324818d0316 0x364443f881b10b6 0x29946c18cda9b1f)))))))) (q (q (q (q (q (q (q (w 0x1ac6ac885f079a 0x61c2c18875087e 0x364443f862d10f2 0x1ac6b54d959b1e) (w 0x16942ae8b37166a 0x6cc3168879030e 0x336a6b5cd9510e2 0x360c2ad85c514ca)) (q (w 0x150c42f85a50bc2 0x162443a8871087e 0x363c6b588530b0e 0x21fc3168879030e) (w 0x28726b5c6db1b22 0x221c41888650a16 0x25744e58ab50906 0x28760c6818b0e36))) (q (q (w 0x3400980170e99 0x106c1fe84970e9b 0x362c04f853b0a7a 0x9f43f98183088a) (w 0x2fa45dc804d04e6 0x287636d8879143a 0x6dc2e28c3b0465 0x16942ae85e10562)) (q (w 0x21d4438843f0a86 0x1b6c50e85870b12 0xbc4176887f10a6 0x21e40c388691ad6) (w 0xac6316881b10b6 0x2ada50ec1b7155d 0x1425f4c5c10ca2 0x16fc13e87b90df2)))) (q (q (q (w 0x15c41d781f71772 0x40c585870ade 0x8740c781890006 0x1f1c50f87d10e46) (w 0x21fc24288688003 0xac44368d3d0007 0x6340c589ca80a3 0x114e3a58452843b)) (q (w 0x1b5c158800310d9 0x2574165400380a2 0xac6368866080a3 0x341a37cc2f11655) (w 0x1aba3a5cac70c22 0x29da5dcc66d09e2 0x206c42d818d0316 0x13c400188830cda))) (q (q (w 0x29de37c886d10d2 0x221c32582f1158d 0x12044324a7794ee 0x1be4436886914ee) (w 0x29de242887e8df3 0x1be46bf4d6b8df2 0x360e241887e9aff 0xc8c2334d8f8df2)) (q (w 0x5ec0bf88311022 0x6340c582ed15ba 0x206c42d80031106 0xe6b5886d1afe) (w 0x21c442f88e71b11 0x161c2c4846790ea 0x1be443f863d0cb6 0x363c432881b10b6))))) (q (q (q (q (w 0xc4298d6b10da 0x1b545fa88749aff 0xcfc41880010a16 0x8746668ab5110e) (w 0x214c6bf87d10e8e 0x21fc31e818b0006 0x21b440d885b0df2 0x1d1c16540019ad6)) (q (w 0x600088688007 0x1ae210ec4571851 0x1be6000885713fa 0x230240dc6050af1) (w 0xeec2be48c18b8e 0x31ca614c1dd17eb 0xb2c42d4ccd8c4a 0x62c37c873f1ad7))) (q (q (w 0x119c4364d7f831a 0x196c24285870b12 0xb9c175885310fe 0x1be43e488651afe) (w 0x35fe242886c88cf 0x156c2d481bb11ce 0x150c317839f12b2 0x161c2c4887510e2)) (q (w 0x35aa429c00110a6 0x10fc1e683a114fa 0x6340c5885300d6 0x1214436873f10ca) (w 0x1be43e4865b0df2 0x21c63268ac690a7 0x199432789e310b5 0x215c0c58c73110e)))) (q (q (q (w 0x119c37c873f0002 0x2194429887f0c4a 0x192c4f1888688cf 0x214e00088570316) (w 0x120443686d31629 0xcfc39887bd0cd6 0x29d435c8831110e 0x6340c58ad513c6)) (q (w 0x11240008857031e 0x21b235cc85308ce 0x170433348538902 0x35ae241846694fb) (w 0x1cfa35cc6b910fe 0xb7a35cc6b90df2 0xbac4c746f9853e 0x216c6b5887f1b13))) (q (q (w 0x1b7442946b98d72 0x1ae42338d6b10fe 0x193c174866488cf 0x214e1858a128d73) (w 0x1dac443873f13c5 0x6340c5866b0cf2 0x63e0008857031e 0x1a92509c2eb1921)) (q (w 0xc2c4088c9189b6 0x63415582a7017a 0x35ae00088570312 0xcfc418864b1629) (w 0x278c53a8ad5110e 0x63c6b5873112ba 0x21b436c8a1310b6 0x215c224818b0902)))))) (q (q (q (q (q (w 0x220c6c186210002 0x1384408418f88ce 0xa9c185831b0d4a 0x221c4e5873f13fa) (w 0x182c327864b10b6 0x215c0c4818d0316 0x63c432862b0002 0x18ac32f84671106)) (q (w 0x119c441818f10ca 0x2bce0588af29ad7 0x62c4e589ad0e7d 0x442b8189031a) (w 0x62c181885a8317 0x35ac365888714c6 0x63c43284671106 0x26b637a87ae8317))) (q (q (w 0x1cc2531c2eb194d 0x14143a64d6b80a2 0x14f429b8d5d0a12 0x21b23a6c87909a6) (w 0x119c44184850db6 0x2d726aec18b10fe 0x2d7631584d31906 0x2c41858d5d1afe)) (q (w 0x1cfc4fe89cf054e 0x21940c4818d17a6 0x21fc2338883031e 0x2f4e00088570316) (w 0x14f253bc18b14ed 0xc6c4084c83881e 0x215c1858b5d01a6 0xd441ba48118002)))) (q (q (q (w 0x140c43c8d7c9abb 0x322c5d984190b56 0x26dc4b9824f1412 0x18ac43c81870ca6) (w 0x5ec3a6418789a6 0x14f422087f28e9b 0x20c46ae816502d6 0x1d440c388870e9a)) (q (w 0x134c40882a713fa 0x6240c68a7710da 0x63c43284671106 0x2f4c42d800110ae) (w 0x119c36d88828003 0x62c43f8d7f0002 0x198430286668003 0x21fc0c3c6d10b82))) (q (q (w 0x21d432088870c76 0xbac00086350c8a 0x192442d863b10fe 0x145429e40018002) (w 0x1f843474189998e 0x4434418b8cda 0x17ac20885d08003 0x5fc4e6418d8bc6)) (q (w 0x17aa233c4db031f 0x14ea28ac5ab0872 0x2fa2330c183088a 0x36469b46678d9a) (w 0x61e32881868e9b 0x2d523f9c6d51735 0x160c60348118b06 0x215e3288c3e9063))))) (q (q (q (q (w 0x2e9a04ac64d0129 0x18bc652485b8ca2 0x21a63148c3a90cb 0x2f2a436c6d71305) (w 0xb9c46c48758c66 0x21fe2c58d6090f3 0x3402441c6311aa1 0xbc43a5488785da)) (q (w 0x236632488f88e97 0x1a023ffc1690ffd 0x5410e46818cf2 0x260e1ed8c6a843b) (w 0x28ca3eac6d50fa9 0x18f44f34a33800e 0x29de06c8b9e93cf 0x2a0a5aac6531825))) (q (q (w 0x18cc6374a8382e2 0x54631981509737 0x2e1a5cfc6231acd 0x18f45c84b878c6e) (w 0x1b605d806c9723 0x30f23edc6370fb5 0x161435b4ba78c5a 0x2aa62c28aa88d6f)) (q (w 0x330a5e5c6511809 0x18342bf4bd39556 0xa74443457b8af6 0x221e2c28c308aff) (w 0x28ca5dcc6411771 0x18cc5e9405b80b6 0xf240188c5a9467 0x161c2c4892a97a7)))) (q (q (q (w 0x29e62a08a7897d3 0x27b221ec4db0879 0x18ac27080dd08ee 0xe1478002980b) (w 0x7d2603c1cb0c8e 0x1614129825d188e 0x94e44381cb0c8e 0x191c14780510e35)) (q (w 0x11342ff4c138396 0x2f9400283950cde 0x15445c5801f07ce 0xe460387a70aa6) (w 0x1ec460981f703ea 0x2a439686e90ebe 0x16142b88a230586 0x94c2a086470396))) (q (q (w 0x221c2c681a1051e 0x11442ff42538002 0x29842ff444d8cee 0x2f8c3ac8671072a) (w 0x114600083e70eda 0x17fc370844b0eb5 0x94c2288677089a 0x154c2a883e70472)) (q (w 0xb0c0548c070f4e 0x7d4443858d1446 0x16142b881f70072 0x42a086470396) (w 0x11360d382aa8897 0x17aa228c6cf14b5 0xb2a33bc5ad050e 0x5dc09247598396))))))) (q (q (q (q (q (q (w 0x6f40a381490012 0x133c4f6412596e6 0x110429e44cf8cf6 0x298664b85528eb7) (w 0x194c5f34b8b8556 0x29ce539856e97cb 0x2f9e31d8645126d 0x187a601c92d1805)) (q (w 0x1a9a609c6790ca6 0x852199c5ad0666 0x2292618c05703b2 0x37c62a4c3b8b12) (w 0xa5c1654c3d88e2 0x311e06a8ca2987f 0x3643198caf1a0d 0x13d4279891a98ab))) (q (q (w 0x2104278885098d7 0x18f446b4c6b98d6 0x18f44634c6f8c6e 0x192448b4ca38c76) (w 0x1efa651cca311a6 0x25e2652c0e501c2 0x1654588497986b6 0x160632885811623)) (q (w 0x14da528c28f14a1 0x1b2c52d4c839906 0x10e426c8538995f 0xa3c62983729987) (w 0x196a629c34b0c86 0xd6c1624987930e 0x19cc27b86ae9a03 0x35465c7896a9a6f)))) (q (q (q (w 0x27823b3c7670769 0x358600084f709fa 0x11d26b3c6cf17c9 0xb326bec6050c32) (w 0x458442cd8002 0x2c6e0008b1a9613 0x1baa370c0010dc1 0x437246eb8002)) (q (w 0x1600080048dcb 0x1cba396c0010e59 0x4394472f8002 0x1ba600086e88e53) (w 0x87a392c0010e49 0x44f0421f8002 0x1d86000876093c3 0x35ba39dc0010e75))) (q (q (w 0x438b4d6f8002 0x1c5e24b85128003 0x85a558c5f31561 0x23326bfc05703b2) (w 0x1ae43328d838c9a 0x365636b89089b1f 0xeb448383a10791 0x365e5c9847f0902)) (q (w 0x13d4558816d150d 0x365c48b4d9986a2 0x1aac2f884f51422 0x13d40b683750e9e) (w 0x70c10a4d9786a2 0x6646cb88d313c6 0xd441ba874f12ba 0x2f5c4ff4d9782da))))) (q (q (q (q (w 0x1d3c27a806b1b2e 0x365e0b6835106ea 0x25426cdc4f517ad 0x160c4664d9d85ce) (w 0x14646ce4d9f9196 0x2e4c1d089529b3b 0x14640358a11079a 0x368628c842112a2)) (q (w 0x28445c98ce512a5 0x148c255895100d6 0x366c6ce85191b42 0x1d3c05884f51b2e) (w 0x36641ba87550f32 0xa9a672c16d06a2 0x13d45588ce5133a 0xd440b68c2d06a2))) (q (q (w 0x22842428894933b 0x243c6918910985b 0x365e28c895299cb 0x196c242858719ca) (w 0x2562672c1a10332 0x12044838d110c32 0x684672892f122e 0x1d4c50a80b1185a)) (q (w 0x1d444fe82a70332 0x2ac40b6899d06ea 0x26766cc835109ea 0x2d3446a88d91231) (w 0x30b627a83511562 0x2352672c0050e59 0x6844518d9b10f2 0x30b64ae8c2d1262)))) (q (q (q (w 0x30b448484811231 0x366e36b898e985b 0x368644a8d9d85e6 0x5323b2c7650ed9) (w 0x1c0437e40a38146 0x368237ec0c1021e 0x1b840cd803b08fe 0x19d42c685f10dd2)) (q (w 0x97c05180210d66 0xd4435a816d029e 0x195c24546e189ea 0x1db421280868917) (w 0x11fc01d86e50df6 0x148c37087870916 0x97c20586fd025e 0x16342f8814d029e))) (q (q (w 0x5b405186ab0042 0x1ad4276870f185a 0x13d416086b30cea 0x66c6d0403b86a2) (w 0x87c12f814e810f 0x16340a6810f0e06 0x120405e84f5010e 0x1acc33a8c2d0076)) (q (w 0x28c35a82c109da 0xd4427a816d0e1e 0x1d3c3aa879901e6 0x36641a8816d06ea) (w 0x2ac40b68a85133a 0x363a01dc35109ea 0x244404a860505e6 0x18fc31b8643122e)))))) (q (q (q (q (q (w 0x1ad42db803b0c82 0x24aa043c35109ea 0x226c46681a1169a 0x243c0d088948147) (w 0x2a140518cc1021f 0x18dc3218917010e 0x16dc01d86410c7e 0x13d41a886b51562)) (q (w 0x30ac3f6403b82da 0x5b41a8803b010f 0x15441f385a28077 0x28e0d0854114f2) (w 0x87e125823f0bc9 0x6a60d480050e31 0x24ea12fc64b195d 0x1efa205c64b0c9a))) (q (q (w 0x248c00b800d0026 0xb2c2fd856e884b 0xaaa2d1ca1f0917 0xfbc1e346e18342) (w 0x1cac3c884c28df7 0xaa401081a88987 0x8ac19c41a9854e 0x95c2de46fd8442)) (q (w 0x12fc05e8ac08e03 0x2d0a381c96113fa 0x326238cc0d505c6 0x35c237472b8636) (w 0x10fc2f047878742 0x351a3c8c5930b2a 0x26762cb85930c5e 0xaec66d861d1661)))) (q (q (q (w 0x2b0631980d9195a 0x30ae2bc804b0aed 0xed2616c5970b2a 0x4121dac76d0eba) (w 0x72c53a475d814e 0xd5411e82528edb 0x18fc147876d054e 0x1c6c50f895d13fa)) (q (w 0x68438e87a10aa2 0xb7a11ec5850a82 0x2bec2a84355997e 0x32be4bf8c5495f7) (w 0x41265fc23d03e9 0x120448a4d4781ae 0x366632886c09b1f 0x20a23b3c6eb0ecd))) (q (q (w 0x1572414c9431a3e 0x35942ad4da18332 0x164c1138d658aba 0x31c1c44da38b2e) (w 0x369e24189149b4b 0x212a6d4c1690fb5 0x1d740b2817b141a 0x1b541c48943128a)) (q (w 0x33643c883a10db6 0x9cc43e84851246 0x81410189151b57 0x30b42bc8da7120a) (w 0x36b62cb85950aee 0x245403382d51b55 0x15dc6d6828b03c6 0x16541138579185a))))) (q (q (q (q (w 0x369c4828597045a 0xdcc18582be985b 0x31fc17a875701b2 0xf341e58dab0fa2) (w 0x1104033885f0cb6 0x89c44f828b0b12 0x18443008273045a 0x19444a2834b0c6a)) (q (w 0x1214491865511a2 0x30b448a899d125a 0x36b649f8da7120a 0x22e46d7c31d18a5) (w 0x36ac36d82ed1286 0x121449182730f22 0x19444a283bb00d6 0x369c482865511a2))) (q (q (w 0x24fc61689151b5a 0x248c6d6806b1376 0x1e4649f8915090a 0x2541018b2b1245) (w 0x19342cb85950af2 0x11142f04c2d8f22 0xa2c04a89230dba 0x16541138791185a)) (q (w 0x1e462cb8593045a 0x30b6278816d18c5 0x318e14c82e318a9 0xc2c18d831d1051) (w 0xef2414c5930b32 0x248c4dd8da78092 0xf6c0358915090a 0xba41b34dab8f22)))) (q (q (q (w 0x1b0435f898f0a16 0x8b42ca85990da6 0x32a26d6c64b0462 0x36c66d5893f05e6) (w 0xcf26d9c9a706e5 0x41415d869b0282 0x1d2c06c89890416 0x18944c78231044e)) (q (w 0xbcc56386110c1e 0x22e44148c528417 0x189435c88d10416 0x35bc43f420b84e6) (w 0x1a345ab81d10b72 0x29d435889b30552 0x25744ba89fd12c2 0xa3c1b9874f0ea2))) (q (q (w 0xc74336863f0696 0xb7c073836a9053 0x8b432786b90c12 0x250a118c2f30462) (w 0x6c410a46099052 0x34419e487f80c2 0x248a6b7c2b9057a 0x24142408db58dba)) (q (w 0x263c6d889450416 0x36ac49f82ef122a 0x234436b86089b6f 0x82c118898f120a) (w 0x24d413988ed05e6 0x24fc6d889450f22 0x82e6db88b91b56 0x120448280d916b5)))))))))) (q (w 0x183c3088923122a 0x21f44c786650dba 0x1b9c0198da3044e 0x188c2cb85930aba) (w 0x8c63118da305e2 0x16140e581a1197d 0xc13 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,28317910111549297610169615708280454289189360517124),(1,1950123513528885286),(2,1823994134176776196),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(18,515044718053547161499015979150),(29,572010483016966175),(30,1468220762757849127),(40,1860051520981450790),(45,8523422683936004055175),(54,2048751176628746425861783922286597),(59,7563957791726800871560),(67,210560637960224),(74,1121527164602957921),(77,4219246330294658346999938901147780),(81,7383678546517717019819654160678953),(84,1491011),(87,1153045214363123867),(100,9002857885867424587923),(121,67),(122,1711489367120257146),(131,1616862088905768998),(135,1026913079789002789),(137,631420148874509976893289373841),(141,1099004218327728261),(142,125908847075476),(143,125908847075509),(144,1099004218327867525),(145,1139536614907412668),(146,310374907631947240924395466014091417723028),(159,140204444647649),(168,9482765981703577469109),(169,1387137825643929620),(170,7674638255618497020040),(173,4353710857561391382560),(174,1441185968370745361),(195,140204444541112),(196,96723511365109295150137404),(197,1945624866401779772),(198,9445877009802451091630),(199,140752589652125),(212,51177306242105847302383458256748167174),(221,810742502202318980),(222,1026915284316102788),(223,1026919682362613892),(224,1026919682631049348),(241,819750800968704134),(242,1035927981531660455),(243,1035923583082487942),(244,1035927981531652230),(249,5213203264276220065956782671282351),(261,129204495917222),(270,959367887847751827),(271,130855843766437),(280,136904970117288),(286,89767428043307229095829545),(297,886396201694690895436865437737),(303,1148557009912447198),(310,74357461319984127709347974),(336,75566940623001156706558099),(344,1148554810687914168),(347,846777897163456660),(352,14093884498194169839678),(354,170428463505446),(358,7748194942241507995822901554692140),(380,130870721258093759498174490),(385,16711852215),(386,131407076262084),(387,1720444885033271351),(395,1711436584052023325),(407,9335106447525364908189),(408,8633927506343123763357),(409,1153060607593193645),(426,609136019573626447386241253544),(427,115457101795695840444506143),(430,77077655117091787232321672),(436,139650796011678),(438,1148554810553540792),(446,140204712960220),(451,887298196832829572),(452,896305396087570564),(453,950348591616016516),(454,124804368744580),(458,1459212463857246212),(459,262473514794756239832709087236),(469,1026937276964839556),(473,1396172513025081391),(474,262474119257666047147430658054),(478,126457663250566),(479,314474553411886585107184074812),(487,15053020595190753755202),(489,923326993851793540),(491,932334193106534532),(494,986377388634980484),(496,119860593524899),(508,887303695062114436),(517,136905774579814),(530,1008926177124515936),(542,9445872502354197520541),(549,59488956659663841706005026728650768388),(550,11363649242107861958661),(552,9408979023553500029150),(553,2150158273189152981948456065581074),(557,119860996235410),(563,140754468741277),(567,120960574849172),(571,1130537661654278292),(581,886458764233279465124794916902),(586,126035018123768025208995866),(590,226507516461160),(592,38388006873147058443141158),(594,197370458325096),(595,1153060609606852828),(609,2150173130585465956269840052797468),(615,1153060607526084765),(630,14093884494344469831742),(650,1153060607928934576),(653,1711436585126035509),(661,76473782561664169179316385),(674,15436906723),(683,107598382910851808959569961),(687,129757741613220),(690,28318010464902690997973752619012672195767316824068),(697,38388006895665056579993638),(701,130857387475110),(703,125906229469331),(704,631419243840446821342454792354),(711,1603340298196131876),(720,1639370194458083372),(721,1022632168554671295363698581542),(730,1135037413527748780),(734,1648378493358686254),(735,1648386740299874350),(744,1144045712428351662),(760,1720444882952806462),(767,15938536383717355175986),(772,38387195256937462955900969),(816,140752589668497),(819,140204712976574),(827,1153060606787821713),(832,9408969982265559056532),(834,1121512867863625780),(840,136904298651829),(844,136901613240372),(851,1153060608667254972),(853,3383639),(858,1720444884026638398),(859,314470019239010186554421731369),(860,136905573720233),(861,1121512867863625782),(866,1153061708313116862),(867,99517816094854),(880,11363649242107862130708),(881,1121531005711491109),(882,1787965337157812228),(883,1121526064957112516),(884,1751958533056086060),(885,1842008532686258180),(886,77682671420237203461447816),(887,15385147558008749203476),(888,124826276879681621751947302),(889,3514653),(890,3547445),(891,15237542063728671211558),(892,9076653871010986516646),(893,995408230879887496),(894,103915929854108),(895,3219733),(896,1648378493358686257),(897,15385147554160458506269),(898,3318043),(899,3416349),(900,1866192158128120523177374324523020),(901,139104663568468),(902,3547421),(903,3383583),(904,3514655),(905,1693419988264476773),(906,130857387319462),(907,1008928926910234782),(908,1031424932129947781),(911,3449129),(912,3481897),(913,3547433),(914,1769972931565568044),(915,124826092160020613624643610),(916,1783483730447679532),(917,1387155418031472669),(918,1819512527466643500),(919,1842030525603495980),(921,1144006670839177256),(922,126457797525700),(925,51177427936563469212387987540404125700),(926,4685743240939793858592),(928,3137847),(931,3547447),(932,14499618272979467206722),(933,136903493329060),(934,99515802632276),(939,3547457),(940,11437512807084491948073),(941,1153045214430232721),(942,101165808377992),(943,3318085),(944,3099395315889445421062),(946,12728730841903350251586),(947,30830486412040401280090116),(948,14942340130748496445506),(949,15385134061506068627506),(950,93696104915640006664953897),(951,15532708014095745040434),(952,3318105),(953,756685010740740136),(954,1026900988382969956),(955,1535761561820725280),(956,139102516822221),(957,3514709),(958,2810177),(959,76473782476094126723580058),(960,3449175),(961,3514711),(962,7708078289670696924036464338444338),(963,14765695109),(965,954843394345042004),(966,1134987379439861884),(967,1143994578694602878),(968,15772475569),(969,80273342496854),(972,3514721),(973,819735405523927094),(976,3416421),(977,3449189),(978,3481957),(980,31133566412661804285370376),(981,3449191),(982,3481959),(987,1035908187637710950),(989,136904701681848),(990,15237560108916392214578),(991,1008886589873487968),(992,810728206269186100),(993,657604719426961424),(994,9445872477612233072813),(997,3121529),(998,38884340957047103400135936313234882695),(999,36574359943373821150003236),(1001,881506399244266231986032812052),(1002,9408979012006949699732),(1004,9408947493956987871391),(1005,4686017987454964072479),(1009,3137845),(1010,940903648719257717540706558012),(1017,140202833838287),(1018,4464643547772372779040),(1022,108314177609890),(1023,3209981195945246973981),(1032,13208413748962578186278),(1037,1108020214481346726),(1038,126034354072493372836585513),(1044,314474552710761668426156384304),(1048,13208413752811003355174),(1053,9076838540037124964520),(1054,711649014467035166),(1065,1153060607592603709),(1067,1148554809681100897),(1069,1148544913740587177),(1071,15503990919),(1073,1098999269652856979),(1074,125908847075538),(1076,1153060608197230779),(1078,1139547610292125880),(1080,136904701550776),(1082,990909030104211589),(1084,136903493345449),(1087,828761848581243013),(1089,8449455565305607004329),(1091,13208364209366676987945),(1096,9335065928322052685958),(1109,138548934582325),(1120,140754602811568),(1121,125908377272456),(1132,1396163716932059167),(1133,125909182619784),(1135,604183654732200676539210301577),(1137,1117012568181407864),(1138,299617156655902138740215357457),(1139,15369773189),(1140,15369674899),(1141,108314177585284),(1144,1116972980930379896),(1145,8523224525001905701000),(1146,136351723847800),(1148,1396180759362289695),(1190,1441184869798641695),(1191,1441184869798633501),(1192,123157517115446),(1193,15034122361),(1194,15033376853),(1195,14093884498192089145375),(1196,125909249728676),(1197,108313439240333),(1198,3383607),(1199,14093884498192760234015),(1200,3416445),(1201,13960265897),(1202,633902378359559148982603464862),(1203,1153061708313116883),(1204,115463853326544816277274679),(1205,1544804497485185079),(1206,8302039248048467902494),(1207,9445872506202152935572),(1208,1396180759832092725),(1209,9445881522748330311893),(1210,3383679),(1211,3137917),(1212,38388006873161902185701407),(1213,116557091602462),(1214,1098995421160833157),(1215,117112082702469),(1216,1067469668241670228),(1217,1148556458747240655),(1218,108203214782563847118823494),(1219,210564597858408),(1220,120960574963893),(1221,6641386378866373066792),(1222,1396180759362314278),(1223,17181909176),(1224,13540387581146570522690),(1225,1148557009576755388),(1226,140754200477909),(1227,101712879058984),(1228,633902377769231813425566597279),(1229,1148557009912512756),(1230,15772459221),(1231,2548021),(1232,3416405),(1233,1153051260871901359),(1234,9445872513900344090685),(1235,2629941),(1236,1391646373744869408),(1237,74357940935341590908985522),(1238,2941237),(1239,1139547611433017528),(1240,9445881522748867313852),(1241,1720444884831944759),(1242,1098995421160382485),(1243,9408979022453115945148),(1244,8412724170455587283040),(1245,15101116552),(1246,2629943),(1247,18740564052032768300023828),(1248,833251701023899676),(1249,621503028255454755554388623508),(1250,81919253839900),(1251,9113790554088039424148),(1252,120960574922900),(1253,1396185707164614694),(1254,140752589652128),(1255,1387138925356941332),(1256,136905774579798),(1257,959359089606295592),(1258,756686656652083240),(1259,136905640345652),(1260,136905573728439),(1261,1116974629257904180),(1262,1153060608197492924),(1263,1143996227424780340),(1264,262470492037476332793191841836),(1265,1396185707164639270),(1266,9002970478057333629075),(1267,4464580473187998277652),(1268,7342632896587577229447),(1269,1040455772025577638),(1270,9445872513898734067869),(1271,139654620700759),(1272,101710597357608),(1273,1139527817807241364),(1274,756693258620698654),(1275,101708449873960),(1276,13758939272),(1277,3210012724991399206932),(1278,3416373),(1279,101716167950390),(1280,1153060607593439420),(1281,1153060607593390268),(1282,127007553347720),(1283,9334881264245931221140),(1284,9408893424920318804130),(1285,3137857),(1286,4686035992507624718367),(1287,88521222914078),(1288,101166412488840),(1289,139104932864183),(1290,3449209),(1291,3088705),(1292,176479737397352),(1293,1040455772025577641),(1294,1139536614974202029),(1295,3383655),(1296,107900983300638041969311782),(1297,13208332683068297371689),(1298,1153060608801546448),(1299,139104194699489),(1300,9335052421375286984858),(1301,126458804101254),(1302,1153061707440586911),(1303,1008908029410410536),(1304,16711950519),(1305,66498779220541854063067284),(1306,1144045712428294318),(1307,1153052360450875589),(1308,77379886544987041975279776),(1309,9224371956933029240979),(1310,1153060606787821737),(1311,8859074590),(1312,257522660298858163390787092488),(1313,139646836129846),(1314,170978219360288),(1315,1391681012522254396),(1316,124828933210833736237334566),(1317,37783433282875301464145940),(1318,3121473),(1319,4686035995257343541280),(1320,4686035998005652791334),(1321,37783433282875301464260644),(1322,117111746961556),(1323,274854729019115366590001463342),(1324,1441221706256875551),(1325,9445881522749001547998),(1326,828755250907422853),(1327,38387896201690914952200230),(1328,11400556267445663858724),(1329,139104933036215),(1330,9335106447525834768546),(1331,9002970490152766119957),(1332,1878069772278267964),(1333,1387141674270367780),(1334,77380587570812985120686244),(1335,940942028867007175288410374204),(1336,9335151505515361181892),(1337,7261870196599025378302320429162534),(1338,11437512784544503603238),(1339,8117526758669507674244),(1340,107598235332395619655786537),(1341,75566940623001156505264311),(1342,140204444541154),(1343,1441205211233746973),(1344,1387177408264028180),(1345,563017030140674077),(1346,2287666510258040504352),(1347,2287666510258040471572),(1348,9445804942310728138925),(1349,140753461969069),(1350,3210003715043230998548),(1351,1396163717401862197),(1352,77380550686334786272362700),(1353,833265998501306502),(1354,1148555905367113890),(1355,4612235516959716245536),(1356,176475777458214),(1357,1031448573777313925),(1358,130855843790957),(1359,14020088513049064480837),(1360,9002857885867559002276),(1361,1445724207111176252),(1362,141303955308668),(1363,9408830389920510238877),(1364,31133566403654604560826376),(1365,9002839869819446468756),(1366,1391682107537244198),(1367,1139536614974136484),(1368,1720444882952634419),(1369,9408947493956786569375),(1370,1396163716931960863),(1371,9445881522749001547966),(1372,4686035995257209282592),(1373,1711436586065690677),(1374,35665599345142918407307296),(1375,1711436584052031539),(1376,959370087072440480),(1377,15790975927630359339028),(1378,936835043887792261),(1379,136905708183736),(1380,101165808459909),(1381,936841641964216462),(1382,1139547610896007344),(1383,139102516822173),(1384,17181909161),(1385,101165002981409),(1386,11437512780696078565407),(1387,1720444885033213983),(1388,136905708183721),(1389,1135011022027194523),(1390,101166412464276),(1391,136900540366996),(1392,1441184868859117585),(1393,136901547188405),(1394,16712122549),(1395,623995531322313148935049543828),(1396,14093884498192760496183),(1397,279253416688271392),(1398,140754199961781),(1399,1157564758922084448),(1400,13134617768217465888836),(1401,120960573808661),(1402,881479806750249127858513158242),(1403,16711999669),(1404,136905708314808),(1405,267426484283635801780595769380),(1406,3137893),(1407,1121489226619396244),(1408,13134568226422339821604),(1409,1950123513998663730),(1410,140753461944496),(1411,38388007003766291043885087),(1412,3166850113202627131669033295454382120826470417),(1413,13245334269154263154750),(1414,1153058410315030712),(1415,1121523316177813670),(1416,9408915964908889538722),(1417,1607853794636169276),(1418,77380661420849020926410911),(1419,73752887558569537844977832),(1420,66497856833789775383339156),(1421,314470321470415540720478142508),(1422,9002839869819446362245),(1423,12618104422856248574003),(1424,2576138397908276708165766120661030),(1425,1153045214430601376),(1426,1153060607928934560),(1427,1153045214564835488),(1428,1144052854421422175),(1429,16711950520),(1430,1153060609606852796),(1431,1108012517093875847),(1432,117112082825397),(1433,117111210303650),(1434,1022420481855627428),(1435,1022418282630906004),(1436,1148548762367180966),(1437,1720444884831887391),(1438,42540468498593689517227840538143899782),(1439,4686035995259021262879),(1440,1135011021691650204),(1441,8449437547608159715461),(1442,77380661434325732129390767),(1443,108203214782563847118823462),(1444,127007552766087),(1445,12215107717),(1446,16711983287),(1447,4686035992510107738141),(1448,9482639885311252005000),(1449,1724912746170286112),(1450,77078356106898277798420642),(1451,1711437685778513980),(1452,5192928284428055190603983178080418),(1454,9445872500154369015956),(1455,134155788370125),(1456,1153045214430232671),(1457,9002970490149545255045),(1458,38388006850629059836379167),(1459,1153045210403168349),(1460,127008693616775),(1461,1135007172124975158),(1462,77380661402821425928437922),(1463,1441205210763886623),(1464,14093884498192089202719),(1465,125355601207437),(1466,136905574113464),(1467,14093884496545103724606),(1468,76170776073269245562290324),(1469,1153052361860325581),(1470,9408893443614701092999),(1471,77380587633871627382128813),(1472,1099008066820137156),(1473,4464643547772507095072),(1474,36574359943347429515198493),(1475,4686017987455769378847),(1476,959359089606967336),(1477,257522057164172478927826354196),(1478,633902378470275642221879804062),(1479,139650191056927),(1480,4464580473187998097437),(1481,100616186691716),(1482,73751264213560905203613829),(1483,1139511323186765957),(1484,98966516506685),(1485,579420320474669516182225436829),(1486,7859263343234412232836),(1487,9335174023513095176360),(1488,100616589312040),(1489,100617394618420),(1490,1441182120885346333),(1491,633901773896631307477961785506),(1492,9003002017000365129797),(1493,14094388902452215595070),(1494,1396214298694893623),(1495,9002857885867424759941),(1496,13134824931601100324932),(1497,9445881522749001416894),(1498,10921224683490514436137),(1499,117110136447136),(1500,14093884498193632993367),(1501,1396180759832092691),(1502,9445872510600199241915),(1503,15101116585),(1504,886400735277397602011667947561),(1505,13960249513),(1506,9003002017000365400221),(1507,1139527817807437981),(1508,136905708437673),(1509,1148555359436914878),(1510,11437512780695877263367),(1511,1144034165945630846),(1512,7674638256169058181253),(1513,1026937276561793160),(1514,13758922888),(1515,227057674731575),(1516,1589840493758890039),(1517,208924121587772),(1518,1098999269653364757),(1519,208915598639163),(1520,14093884496544902029359),(1521,37480722203628425615786028),(1522,9445881522747390484639),(1523,136354877857879),(1524,1035953266741813289),(1525,1153061707843240112),(1526,13134568226422474448964),(1527,77380587498732848476881044),(1528,1720444884563615838),(1529,1720444884764835899),(1530,1108012517094113415),(1531,134702322122836),(1532,130857722839185),(1533,139104932528311),(1534,1441221708136013856),(1535,108312969494662),(1536,89464347758918367367462917),(1537,1026940575633997924),(1538,1153060607123431581),(1539,1950115267191676969),(1540,9408947493956987895931),(1541,14093884494345342009403),(1542,623995532539951397781544075412),(1543,9445881522749001441487),(1544,9445881522748866920621),(1545,77078356151936474907336882),(1546,7637744768021773295756),(1547,1148557007965880501),(1548,269902968788186869195566759980),(1549,1837529677708247086),(1550,12064648055249806393410),(1551,1148553160413692070),(1552,1108012517094252719),(1553,140204712566957),(1554,119860593524822),(1555,9408947493957323702462),(1556,1108012517094137991),(1557,1108016365720846471),(1558,4685909891718528237599),(1559,15827729787694776311822),(1560,828762948092854407),(1561,15237582629114894598206),(1562,9335183041156771053688),(1563,1071978770998018190),(1564,136354073288824),(1565,9371702663459204046949),(1566,604181237950603219490953248902),(1567,1396180759362191379),(1568,77380661402830224773333190),(1569,2941239),(1570,135255434059942),(1571,828761847977091205),(1572,14093884496544365264951),(1573,15237582630764162039870),(1574,12987449133546267705376),(1575,1098981675520925859),(1576,108202698242201285109932073),(1577,571990141716308016),(1578,68916630859771112412479620),(1579,4612172457768705720352),(1580,114362498031751),(1581,1026937276561686660),(1582,13288743047),(1583,13960265861),(1584,8412670175095459201156),(1585,8412674664949647474820),(1586,3800308532600855928864),(1587,9002970490152766840979),(1588,14093884498194169970782),(1589,139648580722783),(1590,1153061709319676109),(1591,139650191532151),(1592,9002961470857877422228),(1593,17114800372),(1594,1112523263144796308),(1595,7261894955399589720474234757963808),(1596,11437512807084491948039),(1597,7674638256168252850309),(1598,1148553160413692102),(1599,959375034069352613),(1600,1153045213557817503),(1601,1153045214430617760),(1602,7674638256168252801039),(1603,1121513419298078868),(1604,101167217770629),(1605,633902378470239620021729198242),(1606,92369648123944),(1607,9335178535360133865692),(1608,77380587633871626576560285),(1609,1139534415078654100),(1610,206716307046455),(1611,2924853),(1612,11363577188362316300317),(1613,1153047412648550576),(1614,15101100201),(1615,13135149190774271000644),(1616,1724948484660625468),(1617,16644489335),(1618,123155973701728),(1619,139104933036216),(1620,17114800312),(1621,950348591616041092),(1622,101165808386183),(1623,68916630976866352192962728),(1624,604183654732200676539210301572),(1625,7859159753297432559764),(1626,1099004218327867565),(1627,1099008066954502308),(1628,1121526065091354820),(1629,14093884498192559169598),(1630,8117526753722108256404),(1632,1121527164602982497),(1633,9445746397714998100125),(1634,9445872506202488479932),(1635,140753327890608),(1636,8228238736214193242252),(1637,140752589668512),(1638,17114800341),(1639,3088695),(1640,1121517267790217364),(1641,8449559153044570308740),(1642,1121499673456427156),(1643,1153061707239112879),(1644,15101100168),(1645,73751743860435318383739014),(1646,17114833145),(1647,123709958095007),(1648,9445804952206936891567),(1649,140752589668572),(1650,262463237744553761983627837444),(1651,1396185711392514101),(1652,1139544861513105572),(1653,120960574529669),(1654,1108016365720846543),(1655,36574359961389869128499268),(1656,8302025739450421870751),(1657,8449437548707872800916),(1658,9371959421970788499617),(1659,123709958095008),(1660,1139534415078768836),(1661,140203236540623),(1662,69520023849408354581545094),(1663,228706539716712),(1664,1396185707164516383),(1665,1031427680908943508),(1666,1153061709118496990),(1667,959367887847833764),(1668,1013429773731586194),(1669,1013431976714690720),(1670,1441220604396478496),(1671,1153061707440578750),(1672,125908377288852),(1673,1153061708178972880),(1674,1067478470241157318),(1675,1067452079008948356),(1676,981901280825409620),(1677,9445881514501254660255),(1678,1153061706232479903),(1679,9335178530960543547549),(1680,1026937277233332422),(1681,127008962683044),(1682,1139534415078768788),(1683,139102516387973),(1684,140754200477925),(1685,140752589545631),(1686,302093036513242585241462652948),(1687,140754200461543),(1688,12544781312374891642900),(1689,9335174021313602404500),(1690,1098995421161300116),(1691,14093884494345342246999),(1692,73753182891143742732312757),(1693,9445746397716004724893),(1694,17181909173),(1695,1153045214430625887),(1696,140754200461523),(1697,1053966022494265479),(1698,8412670174545702879364),(1699,959367886438203525),(1700,11437445244293988294687),(1701,1387141674270367764),(1702,1441221703773904944),(1703,4353701847613021872157),(1704,103674760797668853661753375),(1705,9408852908469007302810),(1706,1153061706366836926),(1707,127007553347780),(1708,1040432680737775752),(1709,8523251547150365376678),(1710,1441221703773716511),(1711,1148548762367180998),(1712,2576128491667288936085707345477676),(1713,140203236311206),(1714,73753182891143742128226472),(1715,9408979012007553851551),(1716,828758550046343304),(1717,1391677159734919206),(1718,86871083065377),(1719,623995531137845708197954158756),(1720,5192923331761572821935160869372066),(1721,14020088513049064284205),(1722,15385147558008279416877),(1723,16711606453),(1724,7859141737249454235781),(1725,37783396506504934216425501),(1726,1022438075987951764),(1727,828762948562657415),(1728,101166882300068),(1729,1121532109115932726),(1730,1441185969645805597),(1731,130857723240624),(1732,17181909175),(1733,1013406682913554568),(1734,9445881522748867059900),(1735,15771377749),(1736,139104932864184),(1737,9002961468658854166676),(1738,1157562007659970644),(1739,14228070497),(1740,9445881521099197178046),(1741,16980582584),(1742,16980582569),(1743,8486529194685113376822),(1744,1099008066820259877),(1746,7859209280796557885572),(1747,15436726471),(1748,4686017987454964064285),(1750,1148554809949561001),(1751,572025875844210736),(1753,169878707732528),(1754,141303956201568),(1755,129204764418217)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752633,get4 s2752633 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752633 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24b430482f11171 0x1e4449a889f0462 0x31fc598487d84e6 0x245424089050e96) (w 0x199436e860f1246 0x22e4313887d131e 0x9cc118892d0c12 0x227c1138791126a)) (q (w 0x21f603383ca8463 0x248c476cd8f1209 0x263c33286dd0c4a 0x8c446882eb0c9e) (w 0xd2c16242318416 0x1f443a38b5b8396 0x161c6c7c65b197f 0xf2a6d5c63f1b47))) (q (q (w 0xf6c003805f077a 0xef443e405f8f22 0x241243ec79107b6 0x318c45c4db18906) (w 0x36c44ce892d14f2 0x21f402a8cd9071e 0x36ac468891500be 0x111432d87c90f42)) (q (w 0x8b4113828b1246 0x82c44f85870c7e 0x8c449f8791126a 0x17e242891480ab) (w 0x15602a8231127e 0xf7c1ed80e70a25 0x111436a85e08463 0x1b2243ec5930b2a)))) (q (q (q (w 0x17c49142318462 0xa2c02a894510fa 0x17e11682270416 0x1b44364c4430bc1) (w 0x1544a2805f127e 0x1654113820b0516 0xb1202ac593045a 0x17e1a587d10e8e)) (q (w 0x12c1138c5d0515 0x1543c8822d03ce 0x89e02583bc8417 0x245424289231376) (w 0x82c102879107b6 0x8140f3420b80aa 0x1cbc3dc42058082 0x11c0f447b98b7e))) (q (q (w 0x1e44161822d10fb 0x2f4c082492d80aa 0x8141ed83bd169a 0x2b1c0ec822d0f22) (w 0x80c49688d10c9e 0x594105893f00aa 0x25146d682308407 0x39c16d884b16ca)) (q (w 0x1ae43108943063a 0x15413985950b32 0x23443278db71172 0x80c105893f125a) (w 0x3944254203922a 0x1b744a289230076 0x250c18e81e70da2 0x79432782eb194e))))) (q (q (q (q (w 0x1e4402a822d0406 0xbac4c7820b127e 0x154116820303ca 0x816105893f0f22) (w 0x166414c845b0c3d 0x189c0f2864f0b2e 0x82c49f82051172 0x8b410181e7001e)) (q (w 0x11741ef879100aa 0x82c181893e801f 0x154116820303ca 0x3e00789050f22) (w 0x1a3202ac64f0cbd 0x3c2f141e58cda 0x1b5c101c5930b2a 0x82e3688202840b))) (q (q (w 0x303462a814115b9 0x26744bf898919aa 0x2414307861101b2 0x189c48a84810cca) (w 0x8b628c820507be 0x227c15381990421 0x1fb40e181cb0dea 0x3c183828f14a2)) (q (w 0x27644684231863a 0x250c48a84f10462 0x165404a8935040a 0x22e410589450b2e) (w 0x1894476420b845a 0x1b444a2420b8416 0x227c45c81cb14a2 0xbac17982f111a2)))) (q (q (q (w 0x165404a89350416 0x8144a182030b2e 0x2c6a101c2031b6a 0x6641564205895a) (w 0x321c06984e48417 0x684153422d88da 0xf6e1a58a408463 0xa9a1efca0b06e5)) (q (w 0x1ba43d845978522 0x68c1c985528b33 0x7341d888108f23 0xec61a28c0a839b) (w 0x212e39481c90dc9 0x227e31b89870581 0x22e61a783450e59 0x127627f8bd70939))) (q (q (w 0x3c2c985951b0d 0x17d42b7400f9246 0xdcc0f68a748b27 0x24fc242800e83db) (w 0x9742b7400f8406 0x3c48a420384b2 0x9760b9815c801f 0x16fa2cac50b1acd)) (q (w 0x1a32203c811080e 0x1b6c21e48118b3e 0x68418d82ac887b 0xc640d282ac91a3) (w 0x2046190881091db 0xf12482c6db1399 0xa543964915887e 0x24b602c878c9247)))))) (q (q (q (q (q (w 0x281a49ac5a50bd5 0x129a49fc0d105c6 0x71c4f049438cf2 0x7842be41c7875e) (w 0x267600e8c00928b 0xd5a4ecc2e311a9 0x66c2b243578cea 0x357a2b2c1a1051e)) (q (w 0xdc233ac5c10a86 0x16942af4a0782d6 0x165e18a85969483 0x30061a1834d0e51) (w 0x1ef2096c12d06e1 0x29b217bc2c705ee 0x16944ee830b0416 0x302e0bd880e8417))) (q (q (w 0x30360ca819305bd 0x366262ec2910f79 0x150c60f4ca78b82 0x3a43c64d5f8ca2) (w 0x19442e784509acf 0x16ce2d981ba9b0f 0x4d609a813106e9 0x8ca6d6c5430ab5)) (q (w 0x3c3e64233801e 0x28e60078a388f9b 0xcc2197c00f065d 0x3c5484331801e) (w 0x266600789989523 0x2992504c00f1411 0x3c5ac4a65801e 0xd76007835c96b3)))) (q (q (q (w 0x4a006c00f0019 0x3c00b4013801e 0x2df60078b7c802f 0x2e9a5aac00f16a9) (w 0x3c5cd4ba7801e 0x35c60078d709737 0x44a645c00f1915 0x3c6a14113801e)) (q (w 0xbde14a82f6801f 0x32b46a1c0e10f19 0x36d600687c09b63 0x1cb26dbc2e30575) (w 0x5c3cd4db9868e 0x5c3c64dbb801a 0x109c007800d1b7b 0x2f3a6e0c4331b7f))) (q (q (w 0x1eda6e1c433084e 0x371600680170026 0x371e00b80131b69 0x372600680170ee5) (w 0x299466bc36519ad 0x37362a085509b97 0x2e326e7c3650465 0x271a5c6c6110536)) (q (w 0x17e415349c78c02 0x374e2e08a909ba3 0x36f600680131b79 0xa9c0d4823706e5) (w 0x375619188148353 0x1a3a6ebc17f15b9 0x64415e4dd19ba2 0x15042a94dd9832a))))) (q (q (q (q (w 0x283c60588229bb7 0x5d40bc87ee9817 0x203c0be87f09bbb 0x27d440a4ddd9bba) (w 0x1b346e58c1693eb 0x377e14482169b97 0x378606180cf0f7d 0x378e14082850465)) (q (w 0xa3c46c4de58426 0x104c20a86be9bcf 0x10642894de9877a 0x2612289cbb3156e) (w 0x17242f34deb8b6e 0xfbc1968a651bc6 0x19e42d586a10d46 0x4c00c4ded8c5a))) (q (q (w 0xf326f7c00d002e 0x19bc24a4df18a52 0x14342878424892b 0x37d621f85e89be7) (w 0xa9a6b3cd6711a9 0x1fba6fbc319034a 0x178a6fcc17f0306 0x37226fdc5c1050a)) (q (w 0x37f65928dc98026 0x15426ddc0131b75 0x38060cc8dff8b36 0x20d2652cca51085) (w 0x3b43df4e03970e 0x9240e040eb81d6 0x3b61098bd1013e 0x381628285091b8d)))) (q (q (q (w 0x381e358870106e5 0x3b6034844101d9 0x8ca704cbe106e5 0x3446eb4e0b8496) (w 0x5fc52e8ba29baf 0x38361b08d7094bb 0xb7c10782411411 0x1b543614e0f8ca6)) (q (w 0x6c415b8e0f05b6 0x194c14c88f500c2 0xe4403887089c1f 0x35447a44bd897a) (w 0x38462ef82168e13 0x3242709c6d3131d 0x2e5c47a4c918db2 0x39c4268b4f128e))) (q (q (w 0x2e5e2418dd71056 0x37c4281839d11c5 0x2b7447a8e0f0a0e 0x1c24340806b1102) (w 0x375c2418b971292 0x12045718483124a 0x2d3c52e88168e13 0x39c7098837117e)) (q (w 0x1c2445d88b11316 0x1c260f584830902 0x22ea0d7c1af155d 0x120c38482e905c2) (w 0x1a60348dde8e13 0x297607080e511e1 0x238a571c5c50af1 0x13644714b978992))))))) (q (q (q (q (q (q (w 0x85a6f8c5070a06 0x2972707c28103aa 0x1d6a709c17b1912 0x14244714e158db6) (w 0x386628688e29c2f 0x8ca70dc6db094d 0x15d42f04aaf955e 0x12410a83bd07ee)) (q (w 0x2efc21f89830756 0x1ac5a586d5193a 0x2efa2bac5470d0e 0x23c44f4c06b13d2) (w 0x387e0628e1d81aa 0x11745a785751291 0x375c4158e13109a 0x344a2bac481124a))) (q (q (w 0xeac02483bd07ee 0x32745df843f1306 0x25242a386870daa 0x375c415845d169e) (w 0x384c42685750362 0xb3a2bac481124a 0x1d444ae8961157e 0xd240b483770e9e)) (q (w 0x8640e182730646 0x15d449781b3042a 0x20ac0358ca3097e 0x2494709884d1bae) (w 0x2992167c8d30902 0x1ac44082b71ad2 0x344e355847e8aeb 0x12044928e1f0ae9)))) (q (q (q (w 0x387e24182cf128e 0xeac20983d50a2d 0x32745df843f0a66 0xeb423f4e218db6) (w 0x388426b83aa9c47 0x151c3568e21993a 0x37b41d54e258362 0x38944a486cf193a)) (q (w 0x11742a38e1f0362 0x384c44082cf128e 0x37b62418481124a 0x6cc2bf8e1d0ae9) (w 0xb3c4a38ded125e 0x120c3848481124a 0x220c59a8aae859f 0x85410c826114ca))) (q (q (w 0x220e070879a8aeb 0x2abe3ba80e11089 0x37b60688331056d 0x7a26a2c3d11a89) (w 0xaf41308bd30096 0x18440358d81042a 0x2f4e3138bc90c9a 0x15d60d98a110ae9)) (q (w 0x6c462d8d451b4d 0x183432686ed17a6 0x11745e4806b131e 0xb3e16787090c4e) (w 0x8ca384c5f90d61 0xaec15b829b0356 0x3582709c33117a7 0x136400b4e1d8b3e))))) (q (q (q (q (w 0x2cac4584e1f8992 0xb3c45d84811c4b 0x19e458a42cf8906 0x120c4cb82ce962b) (w 0x194422842cf83d6 0x118c58444518b9a 0x2e5e26c8b9688c7 0x389e2d3839b0abd)) (q (w 0x38a6281850711c5 0x378a70cc50f1c31 0x192c1584e2b86be 0x131c26b8dc68563) (w 0x38261a78e089c5b 0x38be15484650d1d 0xef26a1c0e51a85 0x38c61e483cd081a))) (q (q (w 0x38ce3ab86f50351 0x6d41d188f31c61 0x1ac17388f501d2 0x180430685609c6b) (w 0x220e07288829c6f 0x38e607280e10f1d 0xe22585cb0b168d 0x9840f44b478092)) (q (w 0x105e20b83c683d3 0x32722ccc5990b41 0x38ee21f8bbf1472 0x2ba271ec42d11c5) (w 0x17aa4bbcb5712ee 0x140c4714e3f886a 0x390e1798b2a9c83 0x391632286491199)))) (q (q (q (w 0x50a69dc50b1a75 0x7446724e47822a 0xa7c58887149c93 0x22c04e47159ab6) (w 0x131c26b88e29623 0x320426388e29c97 0x2492726cb250a6e 0x14144714e4f964a)) (q (w 0xd046dc4e519902 0x24940bd8e4c9b73 0x39347278e509c9b 0x1a92726c92502f6) (w 0x2f44174e51865e 0x395650f844a9ca7 0x23322b2c19f0ac9 0x1c8c72a4e579a5e))) (q (q (w 0x6842a887a70f3e 0xbda3cfc28f0a82 0x10645d942f792ba 0xab272ac6790d82) (w 0x214c3e94e598616 0x2bc3bf47d3855a 0x170c2bd40af8a0a 0x199c2d68a088eff)) (q (w 0x396e12381ba90a7 0x158272ec5c30bd1 0x16ce314855b0b66 0x397e44b85891239) (w 0x21cc674c62919d1 0x6440cb88550b12 0x76c03582169cc3 0x30ee61d89329cc7)))))) (q (q (q (q (q (w 0x15e2508c06b1421 0x162444545cf8b9e 0x1e442254e659166 0x1d0c3d087210f5a) (w 0xa3c0d085410e7e 0x4ec0388b089ccf 0x39a61db857a9613 0x1dfa49ac43f1269)) (q (w 0xbec6ad477f876e 0x37ea735cde305fa 0xe6c5384dfb8b5a 0x39762148e5c94e3) (w 0x39b621a85ab0bd5 0x8ca737c3ad1a29 0x30843538e718b5a 0x39ce35286130cfa))) (q (q (w 0x33b273ac35f0465 0x399c3b64ced8b86 0x39e61a585851cef 0x39ee40c84671191) (w 0xcbc19b85c91915 0x37362c28dcc866f 0x2ac273ec5cb0bc1 0x1cf41ba8e7f9416)) (q (w 0x32047164e818696 0x1572716c17b139a 0x18345968d65048e 0x1b5c2d286290c16) (w 0x194c6078e4a9d07 0x8fc2ae49439286 0x19841454e859aca 0x2cb42e882410832)))) (q (q (q (w 0x250c74286130a86 0x24d421f85e104ce 0x250e2d28629124a 0x2c6a742ca8d1099) (w 0x1abe35986af068a 0x163a359c35f1b9d 0x2f922c7cbf115fa 0x1da445c4afd9be6)) (q (w 0x15962b282a69637 0x1caa5f2c17f0a79 0xf7c4d94dcf851e 0x135c70243df8696) (w 0x5ec36c853d0a76 0x381672085369be7 0x393c3528c831869 0x30d6492817f09b6))) (q (q (w 0x390273fce7f150d 0x16c46b886c31caa 0x22044db86a10dfa 0x390636786790c52) (w 0xa3c1a58db30551 0xfe601683f89d0f 0x220a38cc2990e31 0x188c697488381ce)) (q (w 0x30c61738c309d13 0x29e2607c6cf181d 0x190469b4a798b0a 0x145636d85149a6f) (w 0x360261fc649187d 0xb9c6bf4d8185e6 0x21fe176887e9aff 0x119a745c63718d1))))) (q (q (q (q (w 0x19245dd4e8d8db6 0x375e1768dd69777 0x339a648c6211921 0x1b746654ce78c86) (w 0x48631881209d1f 0x308249ac6db1269 0x191c3b64c218caa 0x1d9e1c087668edb)) (q (w 0x2f4a709cdd91c25 0x1b3419b4bd3989e 0x2bf62ca8afc866f 0xe5a61ec6331879) (w 0xe041da437f86fe 0xed614c8b8c872f 0x1e7a051c5850145 0x684225479f8b0a))) (q (q (w 0x2e361618d508897 0x3b20e3c381038d 0x2fc416640ed8302 0xe0631f86ae859b) (w 0x2357c6470595 0x187423840018c92 0x37431684e10576 0xca43814bf1866a)) (q (w 0x313e2c28e668e07 0x2e326a8c6db1c59 0x1b646974b8d8d5a 0x2a943344e2d8c42) (w 0xd7e1af8ba68cd3 0x2d825d3c17d0209 0x131c2994b6182ca 0x120444b4e678a0a)))) (q (q (q (w 0x3a4e36b8d3c9d23 0x39c274ac40d0aed 0xcbc35286a70cfa 0x10a42e585e89ce3) (w 0x24a4325899a9d2f 0x313c165499b8c42 0x22fc46b81cb051e 0x4fc31a840b114a)) (q (w 0x1b643108a130cbe 0x4fc7418932989f 0x313c36c86210cbe 0x19924cdc4811336) (w 0x34ba627c64f05d6 0x39e448f8e998dae 0x19043108c4f1192 0x39c4214e9b8902))) (q (q (w 0x3a7e3108e989d3b 0x38dc352838f1a61 0x1b5c310865f0c16 0xaa4155830b0332) (w 0x1db439f89fd1342 0xd2c1478e9f123e 0x3a6c48e8b4d1192 0x120422488971162)) (q (w 0x1cc44ae8ce69a63 0x395c0d0828f0556 0x284c36c86211136 0xc142f04e379c5a) (w 0x37341c7859b1caf 0x1cdc3d28a791d37 0x39ec21f831b055a 0x38b4509888d0342)))))))) (q (q (q (q (q (q (q (w 0x37f273dc6d91c6e 0x5ec7338dfd9902 0x270418d8a8d106a 0x39ec73c8e8d087e) (w 0x263c32084811c6e 0x39bc2b84e378db2 0x1d0c2db87ad0bc2 0x20dc27f8ab51642)) (q (w 0xd2c3208d51087e 0x16140e585411aa3 0x38dc4458699116a 0x151c36c845d131e) (w 0x38de4cd8d311c5a 0x24aa6fec17b1bf9 0x267c3b64e679d06 0xd2c14782a91cdf))) (q (q (w 0x3a0c41288cb0636 0x197c7338a131d1a 0x399e31086d91c5a 0xc2c18d8c911029) (w 0x5940578dfc9923 0x32445468a87106a 0x399c446834b051e 0x183c3058e371426)) (q (w 0x266c69886d90cbe 0x3a0c45940af8c42 0x1b6471b865f015e 0x2be4cd8d310c42) (w 0x266e50f87210895 0x2ba648c73f0589 0x3946f040af9d26 0x36740574aff95fe)))) (q (q (q (w 0x34c62828e16815f 0x171c4608e2b0d89 0x37f666b8e709bc3 0x1ac5df835d1b4d) (w 0xf2a1aec653181e 0x184c50e4e1780b2 0x29944348b2d0466 0x24d42d285e104ce)) (q (w 0x2c5c7054a1d925e 0x2d145ac82b91362 0x1c6447a4b1785c6 0x19c0c18c84968b) (w 0x9f43878809029e 0xab44df873104e6 0x234c4a1892f0342 0x228445d831b151a))) (q (q (w 0x3a344158169087e 0x249436d8e4d109a 0x11fa4a1c0af0902 0x1df61d683710efa) (w 0xcc40483c704fa 0x2c7415e830b0306 0x228403180d5175e 0x23d45acc2e30532)) (q (w 0x5a421f89ef0892 0x250c3168e8d1056 0x393442684ff06a2 0x252424089250db6) (w 0x9840f14c85815e 0x1df2705c77f1cba 0x323c3528d150616 0x392c29985170cf6))))) (q (q (q (q (w 0x112422e885f1c16 0x20ac0b4843f13de 0xd444a1862d1d1a 0x1b6c726884d09fe) (w 0x2bc4a48481124a 0x424672477d990a 0x5340ce80390216 0x1c440fa81f90ae2)) (q (w 0x16ec3c887210f5a 0x2c843d087430e8a 0x15042c28c911a02 0x24f43be89370396) (w 0x5a44f788a111de 0xd4427f8e8d1056 0x249436d8e4d109a 0x321446989490902))) (q (q (w 0x392a01cc547015e 0x198470a809d0836 0x9f440480670306 0x42e21f86db04e6) (w 0x250c08580391439 0x393442684ff06a2 0x249444086db087e 0x2bc4a488a10902)) (q (w 0x1df642f8e0a8073 0x24944828c0f1c95 0x118c53c47918ca6 0x2f9c2c28985075e) (w 0x1704477893d126e 0x1e9437986c10b6e 0x1ce419f834d143e 0xab44df87310e6e)))) (q (q (q (w 0x202418d827d097a 0x5940bf81831056 0x19e422486530f22 0xe43678e4d109a) (w 0x22840d08481124a 0x257446c4463815e 0x234c14782ab0e62 0x213445081a108c6)) (q (w 0x249401c86cf1c9a 0x20aa231c0af0902 0x1e46185831b186a 0x2c9a4a1cc831c09) (w 0x250c7258a1d8a0e 0x250e49286cf1c9e 0x11ac1f4810d06fd 0x1c1c4d0813b026e))) (q (q (w 0x26fc1b8819f0ea2 0x392c2018e55067e 0x234c3298e410956 0x118c497831b0ffe) (w 0x213449e84491176 0x20ac0b286cf1c9a 0x60c404827d02fe 0x120449280391286)) (q (w 0x2c5a1bfc0af1142 0xafa1f4c62d0532 0x2bec0cc82b901fe 0x24dc0e585410b0a) (w 0xed42cd8e4b08a2 0x19e429589b1136e 0x60c404827d0d9e 0x2141cb42b98c5a)))))) (q (q (q (q (q (w 0x53423f814f021a 0x72c49b8d8709d2 0x25743558ab50392 0x12f41b8874f0e1e) (w 0xd2415c830b14ca 0x151c1f488d31946 0x2134440893d0892 0x20ac0b286cf1c9a)) (q (w 0x60c404827d02fe 0x120449280391286 0xe5e1bf80af1142 0xed636786791659) (w 0x24dc32885430b9d 0x257455a81c30396 0xc2c53283710e9e 0x2d144698349076a))) (q (q (w 0x9f41bf8397125e 0x250c0b281831012 0xe43678e4d109a 0x120449288811142) (w 0x39fc1ba4039815e 0xe471d892486ff 0x187a1cbc0af0902 0x116c29983090d3a)) (q (w 0xf64209867d1a12 0xb6416e82db0466 0x8546b48545077a 0xcc004800711e6) (w 0x10fc64e8e21147a 0x234c4ff806b1376 0x5fc415831b151a 0x1174726884d072e)))) (q (q (q (w 0xe424089251102 0x1b6c2a380af1176 0xb660578481124a 0x1b6c72687911d09) (w 0x24bc71a88d30c52 0x1204492803905b2 0xb3a16cc0af1176 0xb6401c82dd854a)) (q (w 0x234c4ff835c85b3 0xe445d831b151a 0x20ac3678e4d109a 0x249416c894302fe) (w 0xe416e80af0902 0x2be3278a628073 0x247c7418e791239 0x188436b8d2f0cbe))) (q (q (w 0x232432088b1112e 0x2bc2408e931252 0xb64240892485b3 0x199c1348d5e85b3) (w 0x120466e892485bb 0x92c09242d985b2 0x133c3538bef0cfa 0x6f40bd8b4a824b)) (q (w 0x237c15e8aab020a 0xbc450989af0c22 0x1d04162435d8c42 0xed613185e8872f) (w 0x206222dc6d908cd 0x12f64538463817a 0x209a267ce53117d 0x3542295c8b5017a))))) (q (q (q (q (w 0x11742c285411cf2 0x20922e7c1cb0c92 0x1c1e459869d817a 0x14ac50985cf0979) (w 0x1c1c31086d91a5e 0x205405e898a897b 0x1a1c22d84cf097a 0x4fc16c85190072)) (q (w 0x2c41ae862105b2 0x34a21aec03905b2 0xb6436c835d1d06 0xd7616c86d91a7a) (w 0x116e05e8e8d1055 0xd7416c80391176 0x136c09289ec897b 0xe405886db066a))) (q (q (w 0x6f2092c4bd05b2 0xa6415e8aab16b2 0xed4333452b85c6 0x257455a81cb126e) (w 0xd241b885c90e9e 0x20241858a6504fa 0x234c0b281830572 0x228444083e91286)) (q (w 0x1464726884d125e 0xd4429542b9887e 0x13fc31688d302d2 0x1d3c096814c876b) (w 0x5a43a2895d0e22 0x11fc0428766825b 0x1c3c3558809029e 0xdc44e6874f0306)))) (q (q (q (w 0x1ca43be831f1c96 0x71414a86e5126e 0x340446c81c90396 0x24f40b4810b025a) (w 0xb0c27f88a111de 0x27bc1da808586b6 0x2c421f82b91292 0x112428c8e4d109a)) (q (w 0x2d405d84bd05b2 0xe41ae81251056 0x3932085c2d90db6 0x4961ae82d90a32) (w 0x22ec05e84671055 0x4b61ae82d90072 0x171c2f382630d89 0x392c5328507085a))) (q (q (w 0x18a4440837d1362 0x23d4469414d8b4a 0x10f4415808511ce 0x2d40a689ef1292) (w 0x112421e882b0176 0x213408582d90072 0x1b6c1ae812d024a 0x5c6da408585b2)) (q (w 0x2d6283850316fa 0x2f4a05dcd9d0109 0x1d1c673410b94ca 0x249422d8996824b) (w 0x2140f584810072 0x2f4167412d8176 0x4b456e817f1056 0x21405d8481124a))))))) (q (q (q (q (q (q (w 0x226a01cc0390162 0x2165f488990b06 0x2ee44b8587123d 0xe2096c42719e1) (w 0x91c6b2414d8906 0xe2215cc543196e 0x37ec50442cf8776 0x216a16cc6cd0cce)) (q (w 0x24ea16cc2d9032e 0x22d21aec9330b06 0x247a1dac8b30b06 0x5ec71d43e99372) (w 0x116e0688e12887b 0x8ca085c62d0215 0x119e3168a65177a 0x12f6439858310ed))) (q (q (w 0x65c44485c11671 0x1814352452b8326 0x1b5c4ca45cf8c26 0x2c00888810f16) (w 0x1e843e94707802a 0x1cea387c1a113fa 0x1ca647682ad034e 0x1a8239dc6d91329)) (q (w 0xbc65e47678cf6 0x1b9c2d9824b0d2e 0x1df61cf89590cbe 0x25642d9802f1925) (w 0x14d23c8c543073e 0x13746e447d3885e 0x115c4f9485b8996 0xbc23748df8196)))) (q (q (q (w 0x19e45bf897291db 0x1b34494498b8c56 0x34624d7c6db1343 0x2724dcc4c709ae) (w 0xe942b149ed881e 0x238a4ffc62b0b62 0x8ca531c4cb09ba 0x13746f74afb84c6)) (q (w 0x2a6a58bc4e10996 0x207a54dc543036a 0x286a590c4d309b6 0x1cb25a2c38d0712) (w 0x323a189c313064a 0xc962d587790c2a 0xf32148c2910551 0x39425acc39f0882))) (q (q (w 0x21925bfc62b09c2 0x5c1c34bbd8c2a 0xea41d283e10026 0x6840cd8000874b) (w 0x616180a9051e 0x25a5f7ca3b002d 0x29d261ac02d0052 0xe52642c359038a)) (q (w 0x2cc0024ce58ebe 0x31c06b87be99e3 0x354618d8d4e9a13 0x34c6a5831b1045) (w 0x19ac59d4d878162 0xc2c18d86a51816 0x39cc7358e629b6b 0x134c31581db05ce))))) (q (q (q (q (w 0x33e26f7c6550db6 0x27326fdc38b070e 0x385636d8e0589a6 0x166c0d08b010461) (w 0x2c0625386a1123a 0x1c3c40e80b11751 0x6842a84ba98c56 0x38862cd85a5123a)) (q (w 0x2bce40e8af30559 0x225c48e8e5f0342 0x1cbe3978c1a9c57 0x306e05980b90009) (w 0xc4a71ac2f316e9 0x18a465b43139836 0x32de6d982309837 0x8c26d9c17f103d))) (q (q (w 0x11542384e37851e 0x183c3088cae9c77 0xe7c5c08d10995f 0xafa5c0c62b0b4a) (w 0x183c308897f037a 0x113605c844c9c83 0xa4e15682930ec1 0x132c3b0c45508d9)) (q (w 0x2e42254e4b8c56 0x27f439087ad0dc2 0x3936147873f0e86 0xae2727c4430139) (w 0x115430f42b98b4a 0x39460ca819707c2 0x187a14fc29f1825 0x262c2a2833905fa)))) (q (q (q (w 0x144c265845506fa 0xbf633c862b0cce 0x304e2d682410bcd 0xbf2731c31b1031) (w 0x132c2e486a516fe 0x19e43158513156e 0x2dfe2078c128a27 0xd9e110822506cd)) (q (w 0xd9633c83651ae1 0x1c8c37a899d0dc1 0x6843cf8dcd0f4e 0x1e7e0e5828f0b0a) (w 0x8c26c1c64f1b05 0x2696147879f134a 0x21da733ce830cbd 0x2c02735c19714fa))) (q (q (w 0x1bd43158ba90c2a 0x2c063e487a10fa2 0x166c23a838f0aad 0x1a943538e718c2a) (w 0x1c3c0588b010616 0x2c0631587c90f42 0x18542fd8dff191d 0x134c3158ba90462)) (q (w 0x1a925d4c1a10f42 0x2ea41858cc51ce2 0x134c315870f0162 0x1854236470f8f42) (w 0x247c32a8cec9753 0x166c7108dcd0a7e 0x1bd43874dff8342 0xab2738c7d10f92)))))) (q (q (q (q (q (w 0x2c42ab8c97992e 0x323c692838f0b36 0x18ac33d84551c96 0x82a2abc1a109a6) (w 0x82e31584750162 0x194c57e8a090a25 0x210a289cc6d10de 0x199c4ae836511b2)) (q (w 0x1e7c153891f0e62 0x166c28988c9051e 0x21bc315898b12e6 0x296a1b2c8b10342) (w 0x171c3298c8b16fe 0x210c13987fe95fb 0x171c6aa8d1d0bce 0x39ce2818ce296ff))) (q (q (w 0x24ca73cc4d3114a 0x134c73c85571ce6 0x140c68245578616 0x155c61d80851ce7) (w 0x5c6fd45578d2a 0x1fca34ac013001a 0x1ffc5214dfb89a6 0x2144417880d04fa)) (q (w 0x5ec0bf81830f0e 0x37ec45284d31c0a 0x155e2d585570d2a 0xce45e784191825) (w 0x5fc1cc843f19c6 0x19f433d8e0519f2 0x18ac4b986a10c2a 0x5fc70a469589a6)))) (q (q (q (w 0x16b42ab822f0672 0x27f438745578d2a 0x1e8406c8af48b5b 0x247c2a081cb1922) (w 0x104c19f82690b02 0x11544b38ab7084a 0x166c4c4860f0c32 0x23241968c6d12e6)) (q (w 0x308c53285c91916 0x10a42f0458190de 0x132c34f84250d2b 0x21bc53285c90b02) (w 0x31c4598458198da 0x153c2a8838f0332 0x15040e58c910f42 0x1041e5470f81b2))) (q (q (w 0x1c3c48f8d631c16 0x2adc52d833f0826 0x26c42cd80d91c82 0x322c46484290c56) (w 0x397c4378c230b8e 0x132c2128897123a 0x225c2c08c6d182e 0x1606492891d1cbe)) (q (w 0x2012387c50f19ad 0x9cc13e85e70862 0x1f543f98e5092e7 0x28ca521c4d30c56) (w 0x28ce2698d250c3a 0x2b3c46f81d50715 0x1ac11586fd1bca 0xbf40588c748dfb))))) (q (q (q (q (w 0x1a94185814b151a 0x28a217ec62b0cf2 0x347421284550a1a 0x8cc17f82fd1086) (w 0x70437e832f1ae2 0x22c428988c90f0e 0x1a944c58c6d10de 0x109217ec62b0cf2)) (q (w 0xa044c484551d2e 0x21bc4c582fd08ce 0x2bf460842fd98da 0xcbe437862b0a26) (w 0xedc03584290795 0x3784421451387d2 0xf2c13984130ffe 0x232403584291182))) (q (q (w 0x24a443788b1065e 0x42c14088c08dfb 0x109437e80d905da 0xbf427084cb1046) (w 0xbf64948c6d10de 0x1bf626584dd0849 0x6bc6f189a30465 0x6be2d286130cfa)) (q (w 0x19f63ea8b7d1b49 0xce422a82ff1aa5 0x31b44db898b1b8e 0x18ac45f8e1502fe) (w 0x2f7454649a389a6 0x20bc42884550636 0x1e1c1cc867d179e 0x5fc0bd8bbf193a)))) (q (q (q (w 0x338c269862b1c2a 0xef24d1c9a309a6 0x19f446b8def1862 0x1e1c51e83990382) (w 0x10fc6718bbf193a 0x262233ec4d31346 0x14542e48bcf08aa 0xccc23382811bea)) (q (w 0x27a41c449a389a6 0x115423880c701fe 0x2efc3c385170382 0x104c5df49b782f6) (w 0xd924f4c4d319c6 0x18ac33c86a50616 0x2e7c3098d3886cb 0x1694253886d13ba))) (q (q (w 0x2bd613e87fe90db 0x134c253860b0e75 0x18ac6a08d328e77 0x2f761f0838a973f) (w 0x119a228c50708a1 0xf9c1ca43338666 0x119e73789a4872b 0x22c24d2ca8b1411)) (q (w 0x1c3c73a4c138b02 0xa0c0124c179a3a 0x9d41bc40258442 0xc2c06c8db698e3) (w 0xe1a63ac299170e 0x1e1c23780e501c2 0x3474387835e9917 0x364645435f8cf2))))))))) (q (q (q (q (q (q (q (q (w 0x34c2708c8a8e1f 0x247c1398e5c99f3 0x1d5c1a58cbf06f2 0xd3c6384d398fa2) (w 0x5a4387884298e3 0x2c044588c051046 0x32fc48f470f90de 0xc6c71b88c89aa7)) (q (w 0x138437e8823065e 0x225c2c08c1306ca 0xe64212432f923a 0x232423784551a72) (w 0x22c463180d91312 0x247444b8b010f0e 0x5e463d80ea86cb 0x179c4028843083a))) (q (q (w 0x37fc139827d170e 0x1f243d08b850636 0x3a72075c4290cb6 0x232407588b118ea) (w 0x138437e88231a72 0x24a444b862b06ca 0x196c3e886f5065e 0x195c48e8e5f0c76)) (q (w 0x382c6a940eb890a 0x210c07380e51192 0x138437e882302d2 0xcbc49480eb0e1e) (w 0x397c32d87d10dea 0x195c2428897123a 0xad423a40eb8c76 0x2e4215ac62b14da)))) (q (q (q (w 0xd7c16e88430176 0x2bf4464830b14ca 0x333c3b642dd90de 0x247c05d865b067e) (w 0xb7445882b916fe 0x1bf44118afd1192 0x18ac1be89b109c2 0x21bc07585a50c76)) (q (w 0x8ca16ec485112e 0xe7c105432f8506 0x2ec32d87d10dea 0x18ec31582a50572) (w 0x3ac2538615090a 0x22c41cf82b48417 0x169425386150416 0x17aa105c48501d6))) (q (q (w 0xad613989730822 0xd7e31d8823170a 0x23241af81691d39 0x247c05d865b197e) (w 0x169431d88b10572 0x2e0215cc823112e 0x1bf415c835f81b2 0x3ac315820b09c2)) (q (w 0x82e24282dd1252 0xad631d82b50fe9 0xae605d85c30d29 0x22c01286770465) (w 0x5a440288430862 0xc6c15a816502de 0x96411886f0b4a 0xae4012835f1161))))) (q (q (q (q (w 0x277427084dd0dfa 0x121444b820b10d2 0xf1a012c0eb0b4a 0x19c1e640eb80ce) (w 0x18ac5d486a48417 0x8c4149881c856b 0x9e41bd42938342 0x1e1c2d942b9863e)) (q (w 0x11ba16ec39f023e 0x10ac6e4435f81a6 0x4c44f34365886e 0x23ac23741338266) (w 0x10de1cf8bc28863 0x29c223ac42b1409 0x10ac58845818c32 0x1c3e3668dfc8d2b))) (q (q (w 0x23a41cf82cf0791 0x348c0c88a9b00d6 0x25ce0708388859f 0x9fc2bd81850776) (w 0x75c43f821704ce 0x1ac56e8bf10216 0x1de213fc0d905da 0x10341de80130b02)) (q (w 0x1ac21b8e4b0792 0x7022c0c39f0c56 0x21fe6bf8c31050a 0x35f435480b11cb1) (w 0x22c24eec6130c56 0x247c44b88c9180e 0x20545d28834940b 0x23644224a6d9116)))) (q (q (q (w 0x1f443a38e71051e 0x352441b4a718db6 0x1d5c5368a71116a 0x229a536c7d10e8e) (w 0x1b6c44688cb0b5a 0x3a340bd8a6c94e3 0x29c426986db139a 0x196c3e887c9140a)) (q (w 0x281604284850c76 0x29b64648d8f135d 0x18ec48f8025112e 0x145a538c085090a) (w 0x1f5422a8e170772 0x3644c4817b1122 0x134c67189cd087e 0x28145388a9b8db6))) (q (q (w 0xf2c0818c54940b 0x15c41d6843f139a 0x1f1c7388a1f10b2 0x1b6c2a081cb0cb6) (w 0x21cc42e887709a6 0x654005886f10aa 0x214242863b140a 0x225c05d8a6c8207)) (q (w 0x121431d891f004a 0x134c5de8c8e8ae3 0x18ac08185a50ae2 0xd3c2dd86b08207) (w 0x347c3d8866b0dd2 0xc3418c88230146 0xf9c149830b0636 0x29e40e68e211b9a)))))) (q (q (q (q (q (w 0x53434385410342 0x1f4437a84851242 0x25d450f87c90f42 0x28e31d865b0f8e) (w 0xc6c15680b11701 0x6644ee84e11046 0x16941cf8a410ab6 0x1f4437a80a3123a)) (q (w 0x18ec31588b10cb6 0x121401289af112e 0x5445558c7e8147 0x18ac17180d91a0e) (w 0x9405d80a30532 0x28e0818485123e 0x2ee17180d91465 0xf9e45285571325))) (q (q (w 0x1b6c3fc85ad100d 0x16941cf8e568aaf 0x134c31583e68ae3 0x380a1f3c88b0db6) (w 0x25d40b2817b1b6a 0xf9c31d865b0f8e 0x2734242862b1116 0x2d721f3c4d30db6)) (q (w 0x9f43fa830b01e2 0x59436d81830aae 0x18ec1f3865b0f92 0xf9e26986db139a) (w 0xc96269862b0649 0x15c404280bb07cd 0x40c05186db087e 0x2ee06b8cd28147)))) (q (q (q (w 0x1aa2081c455154d 0x4c2d889ff1cb6 0x16400783c70772 0x18ac3c3811f0f82) (w 0x186430a839f1c96 0x47e269886508ae 0x35a437e81b114ed 0xa040358e971c1e)) (q (w 0x21bc17680d90216 0x10c443f8d088aaf 0xf322b8c86f0f0e 0x16b637e84291666) (w 0x1d1c67388c90ae2 0x1ac458865b0fa2 0x21bc31d82fd0aae 0x2ec46b44557890a))) (q (q (w 0xbb40a8810b071e 0x1e8467388b101b2 0x196c3e887c90e8e 0x26bc2a0886f0c76) (w 0x16b2085c06b090a 0x36421845ad90de 0x23242d687870ae2 0x21bc2ab806b0216)) (q (w 0x3612085c485123a 0x31e400245578636 0xfa408545719b72 0x19f2085c0a3090a) (w 0x268a2d6c6db13d2 0x16b62d686db13d2 0x2efa2d8c4ff17ad 0x26da33ecce31456))))) (q (q (q (q (w 0x28f41dc80111536 0x10fc6718bbf0cfa 0x385436d84d30c56 0x21fc5be867c90ff) (w 0x134c36d832519c6 0x32085c0a30216 0x42a33ec429086a 0x28a085c0a30b02)) (q (w 0x21dc242891f0b5a 0x9cc6a649a38216 0x268c356887e935f 0x42c0518485123e) (w 0x1efa051c0a30b02 0x92085cd0910c6 0x208a2c0c4851342 0x2f341188cf90626))) (q (q (w 0x6841478c85139e 0x2484470863b1162 0x11d2189c48510de 0x322c40286fd00ce) (w 0x1bf243fc86f02de 0x110c04e8c8b0116 0x9f4402806702f2 0x268643f837904e6)) (q (w 0x21bc4d1ccf91045 0xc4c06c89a11086 0x28c1a585b11086 0x1d5c3e3889710de) (w 0x196c3e886f50e8e 0x1604242891d0c76 0xe3c2148d568627 0x2474715881d0dfa)))) (q (q (q (w 0x33b400949a1912e 0x186422a838b0732 0x2b3c46f835f0f0e 0x268418d882309c2) (w 0x1bd43e4886f1162 0x195431d865b0fa2 0x28c24283131192 0x208c0b48c749343)) (q (w 0x2684073893f1086 0x121431583131192 0x121417e43138b02 0x121449486cd0626) (w 0xdd443f884285fb 0x12141a585b11b0e 0xc6c37a87570146 0xf241db86fc8b03))) (q (q (w 0x16c5a28bff0f0e 0x21bc17380e311e6 0x268c421487f80d6 0x21fc46485b10b02) (w 0x21bc05188b105fa 0x196c3e387d10626 0x28a17ec4850c76 0xbf4242886f04fe)) (q (w 0x17543b3427f8626 0xf2c2bd84250bae 0x42c1dd81dd13f2 0x144c03586fd0f0e) (w 0x121413f8e5f0c56 0x9fe1f3810b8146 0x28c356852b0b59 0x8bc19c42fd8216))))))) (q (q (q (q (q (q (w 0x28f433d89b70d4a 0x10fc5df84130a2e 0x3854671843d1d1a 0xc4e269862b0db6) (w 0xf9e30c860f1851 0x9fc17ec2fd0625 0x290c67a427f8216 0x1b6c70a8ce319da)) (q (w 0x1154649839909a6 0x262430786150c32 0x9fc26980a301b2 0x8ac199427f8216) (w 0xbb46ec4313845e 0x18ac69283e71122 0xe244dd433381b2 0x217c44880c701fa))) (q (q (w 0x1e1c73086db139a 0x9fc17e80fd89a6 0x3f217ec0a30216 0x42c13f82fd0666) (w 0x1a5c01240fd8146 0x156c3c8802585ba 0xb3c2a1862b073e 0x92085c0fd0146)) (q (w 0x18ac1cf855b023e 0x3f405182cf0a86 0x2a12012c10b054a 0x8c2051c31b02e2) (w 0x5c418d837b134e 0x42e2d8874e81fb 0x47e452834b1119 0x2c0a13fc7ff11a5)))) (q (q (q (w 0x1f2c32d42cf851e 0x162c2c88aba85bb 0xcce50586b085fb 0x87a1f3c3510d69) (w 0x8841e884350ba2 0x10f636888be843f 0x10f2289c39f1971 0xc8c0b884b91572)) (q (w 0x22c22c0c2f10d32 0x205c45e85810dba 0x714425459185e2 0x17b43388a750b5b) (w 0x1bf62cd8aba8d2f 0xb123b3c6dd1045 0x1a3c09787270b5a 0x257405980b90d2e))) (q (q (w 0x2a140cd85570e9e 0x2a1c5ed828f02d2 0x1d444b08169051e 0x1b7449346978aae) (w 0x1c9c0cd85ac8f23 0x4c43a78a850e7a 0x2cc147812f026a 0xbe42b240b98172)) (q (w 0x4a40e487470dea 0x2d5c55c84a10fc2 0x19b414780b30172 0x4ac39389e08173) (w 0x2aec248840907d6 0x1f8418386b116ae 0x1bd413a827912ea 0x2a1c1548e870e62))))) (q (q (q (q (w 0x24a433686430172 0x1e4436e89210da2 0xa3c45580f30ece 0x1b7444b40b98b22) (w 0x14d205cc2f30172 0x11b2094c505098a 0x1f4a05dc46f0176 0x1b44577412b8a12)) (q (w 0x232205cc0b90696 0x2e617580b90dba 0x214445283490d2d 0x4be0b884b91572) (w 0x1f84183851d16ad 0x4d639886f512ea 0x249c48488db1261 0xd640e78b0a8337))) (q (q (w 0x131c67141c98c86 0xbe618d8b86839f 0x235a1acc16f11c9 0x22ba28ec851129a) (w 0x1c2a2b2c8ad029a 0x1e2a01cc9170072 0x179a2c8c025029a 0x9246b245ad882a)) (q (w 0x18dc48d46978aba 0x245c2c4890e8e4f 0x53468c4767912a 0x133408147cb984a) (w 0x110c143809e8207 0x11cc24c84e48fa7 0x1fe224cc63308de 0x3843e147ff80ce)))) (q (q (q (w 0x32b403380630fe2 0x12c6af484b820a 0x12b41e7487f8cea 0x1704358878e879f) (w 0x1f8c35844ad8b6e 0x1e8c578865a8fc7 0x17b467f4891942a 0x1f74537868d0f42)) (q (w 0x53446248919122 0x14140e748e5918e 0xc8c4e282ba91e7 0x1d3a4a6c2a50616) (w 0xc6c01d49a19866 0x269e18e803a9347 0x207c0718ac90f15 0x242a4dbc2eb01d2))) (q (q (w 0x5fc47e803b1952 0x2fec484831d136e 0x35dc45682eb103e 0x32a24dbc0e7107e) (w 0x1d5c2ab49cf85d6 0x284c4848ad70fda 0x242c1a8803b11fa 0x22b44db831b139e)) (q (w 0x39c41f88fb1aee 0x30c40308b44936f 0x38c17381db042a 0x53401288fc93bb) (w 0x22bc012856493d3 0x281636e8d2e93ff 0x188c2b08d170dcd 0x8c409a8a849467)))))) (q (q (q (q (q (w 0xd2c14781a1063a 0xf8626483e0826b 0x6746e6823903e9 0x1f243d087d10e46) (w 0x88c3138d6e947b 0x29061178191032a 0x1fb2521c62318e5 0xd2c2568a6d824a)) (q (w 0x4400580150c86 0x29aa256c8770cda 0x684537c34b1cde 0x3034441836a94e3) (w 0x543cd864f05d6 0x8bc11480110016 0x1dcc09a88848453 0x2cac50886d710de))) (q (q (w 0x440058015131e 0xc343d68252826b 0x1824537874304f2 0xbcc3b981a10eda) (w 0x440058015026a 0x5343a6436b8696 0x189c17882bd1482 0x21ac0c88011032a)) (q (w 0x22241b582289483 0x2c0088a410f82 0x26b4129436b802a 0xd0418e859f14d6) (w 0x19140a68e77110a 0x1f043cf85850342 0x26b600a800b0022 0x1e6c4d689950f15)))) (q (q (q (w 0x32a417982eb0ee6 0x21ac1b5864b0da2 0x5400580111482 0x1c1c256888486d7) (w 0x19342bc8e6b1112 0x21dc0c981971102 0x19b43f18a6a895b 0x12b40a68885063a)) (q (w 0x4d417987730342 0x15e4320834b0b6e 0x39ac32688890452 0x65c0c9836b10ee) (w 0x220452087c110d6 0x4d600a800b0022 0x19342bc85d31a5d 0x188c0c8855d0326))) (q (q (w 0x15cc437436b832e 0x1b74444828f0396 0x197c639879b0ee6 0x2c00a8b4d1792) (w 0x1694442831d0022 0x65c31181910aba 0x1db40e881a8895b 0x1d1c37a89e31776)) (q (w 0xa3c34687e10eae 0x2224114834b0cda 0xdac3db84ad0c96 0x166c2d28885063a) (w 0x4d443986230aba 0x21ac43081970322 0x444408a410f82 0x306a09ac0150016))))) (q (q (q (q (w 0x13641f041a98b4a 0x18dc4c386b08453 0x2e645ab436b8cda 0x271431982be87c3) (w 0xc2c18e832310b2 0x2c3c58191032a 0x3872256c011002a 0xd141a7868d07d6)) (q (w 0xdac3368b571d16 0x1f1c4b089750a56 0x348c32d87750f92 0x18ec241878b095a) (w 0x44005801510d6 0xd3e43d88610322 0x1e6c1a583331a99 0x284410982e704e6))) (q (q (w 0x14ac42a866d00d6 0x12b469187750b12 0x4400580150f16 0x21ac31d81930322) (w 0x39c4194333869e 0x541a583510f36 0xcca1a7c0110016 0xcce43b886b0906)) (q (w 0x21aa295c349147d 0x16dc19988850b22 0x15ce008800b002a 0x1a34380859d1321) (w 0x1d5c4b0877506e6 0x13dc3e887c91a46 0x196c3c584ad09fa 0x21840c88483113e)))) (q (q (q (w 0xd3c199863710f6 0x1644442866d10ee 0xcce00580150022 0xbb41398daf0f81) (w 0x6440358a110426 0x442c888850326 0x219a1a7c00b002a 0x21cc69187018906)) (q (w 0xccc1a787730b12 0x54008886b0322 0x19543cd88770016 0x4400580150af2) (w 0xcce43b81970326 0x15cc1998b390f1d 0x540cb819310ee 0x1e6a199c0110016))) (q (q (w 0xbb417187730eb2 0x18e40c881951a0e 0x2c00a80110666 0xd3c11887c0869f) (w 0x12ac3b9868f0bf2 0x12b4718846f00d6 0x1bd43a3877508ba 0x196c3e489610fa2)) (q (w 0x65c0c88959097a 0x221419986390ace 0x2c00a80110b22 0x21bc26a81488ae7) (w 0x5940b781731026 0xa243fa87c312b6 0x2154035821304e6 0xd3c3e0833b0462)))))))) (q (q (q (q (q (q (q (w 0x12b411781930446 0x1f4437a874708ba 0x12f431c865b0ae6 0x164444283330ace) (w 0x65c0c889590eea 0x88e008800b002a 0x21543cd82e71421 0x2c00a81a1051e)) (q (w 0xf3c437422f8022 0x288c14b87f30dd6 0x1e6c72881cd0346 0xb8c30786150ee6) (w 0x341c319898905da 0x1a3c255822f10b2 0x154c2ce82230bf2 0x15cc1c7839917da))) (q (q (w 0x1f1c3d08961143e 0x12f42a0865b0f92 0x11744ac84ad0eea 0x21840cb8191032a) (w 0xccc31c856710f6 0x2c00a8591110a 0xab20cac7010022 0x1f4437a82a9045e)) (q (w 0x1f043ba84bd0cb6 0x1e2c256874d12b2 0x6440ca80b10906 0xccc31c8567032e) (w 0x2c00a8591110a 0x318c42c41958022 0x32fc0e6879b0526 0x1f4437a87750ee6)))) (q (q (q (w 0x2d5c1f587c7143e 0x196c3e489610d1a 0x19b431c8567097a 0x1644442845d095a) (w 0x88e00580150022 0xb9c1398d4d0f35 0x88c0358a110426 0x12f432d87d10eae)) (q (w 0x64422e8959095a 0x18e42b381970326 0x540088591110a 0x65444487010016) (w 0x1f4209ac1350666 0xdca0cac65b024a 0x4d43c941978a56 0x46008800b002a))) (q (q (w 0x15b209ac4d11645 0x146a01ec56f007a 0x266c39b422392c2 0x11ba117c28f0e62) (w 0x131429b429389aa 0xa3c18e815a852f 0xcee27789e08667 0x1e2a1a7c64d04d9)) (q (w 0x91c58c43cf8906 0x12f63268ad8895b 0x2832116c6250459 0x1b3c0e7452b82d6) (w 0x15b606b8472839f 0x15be06280d50f25 0x15ce07180e90f25 0x1e4a2c8c0d91965))))) (q (q (q (q (w 0x34ea30ac05700c2 0x31da375c6d509aa 0x3482380c5410406 0x25846e84707876e) (w 0x1f8e240891a8f87 0x27f44b08abf0461 0x20ce0b98ae09027 0xdea3e1c9fd0f85)) (q (w 0x2f3a430c27d02d6 0x199221dc42f0876 0xbc4439c625138e 0x21ee307866490ef) (w 0x32c4440c03308e6 0x21dc15782f10c4a 0x21de312887a855f 0x344243dc95d1569))) (q (q (w 0xabe17882af10ee 0x614034822b10f9 0x14c40a08e39067a 0x183c4e3898915ba) (w 0x2dd456886650606 0x6c40d5862505e2 0x242c4ef8e93055e 0x92c0c64069917e)) (q (w 0x19920c6c221047e 0x1a44a4422b8816 0xabe0e5898c80d3 0x334a19ec03311d9) (w 0x35c440440b873e 0x102c68845318c4a 0x18341cf86e68817 0x6fc0dd824b158e)))) (q (q (q (w 0x632298c2a50a62 0xa940dd81bf1d12 0xc746b58a6a831b 0x229432381cb154a) (w 0xc745424877851e 0x21dc289893a90fb 0x6fc0dd824b031a 0xbac46b82a50332)) (q (w 0x19f41e6418d8a62 0x189423981bf88aa 0x634013803301ae 0x9c5a8833c831b) (w 0x6344a4451381ae 0x35c0138104831b 0x21f2298c17b1c72 0x21de46b8b8f051e))) (q (q (w 0x24a4428816d10f2 0x2b3c6a8882e90f3 0x191c5e4828f0c1e 0xbcc5ba893b11ae) (w 0x252c35c88510c4a 0x390c312819910f2 0x38e243cc18d1292 0x1e3a440c4730066)) (q (w 0x220406380d701ca 0xbcc3128ac70c1e 0x6360c6894910f2 0x1a243cc7e10a35) (w 0x3362034c90b031a 0x2206013818d8066 0x23b626f84cd0019 0x2e2a3e7c5410f9d)))))) (q (q (q (q (q (w 0x18cc63349878a82 0x135465e499b88ae 0x22243fe8c9c935b 0x217c53b47fd91ae) (w 0x6c4347835d0956 0x22fc4b085f90366 0x21dc5c887511a9e 0x66444488510a3a)) (q (w 0x944a583230c76 0x220471c451d8586 0x121449487fd0a3a 0x1476034890b1236) (w 0x239c46d80590f1d 0x19c04f47fd91d2 0x9f440681831423 0x30ec5b987f504e6))) (q (q (w 0x1ff6452843f0ffa 0x1ff4511c4851251 0x18ec012894b0646 0xfe612483f88ffb) (w 0x242c48d851d0ff9 0x2ac0a3451d80d2 0x26240e082470492 0x2ae474845701a6)) (q (w 0x2ac0a3c4d51445 0x51c48d40ab9236 0x23ac43b88be8383 0x214424289291bae) (w 0x252c444835f01ca 0x2ac3c781c1004a 0x288a055c91b0332 0x242c48d80ab1102)))) (q (q (q (w 0x2ae28e882f00d2 0x13544d6817f0959 0x70606984851252 0x246c28e882f0156) (w 0x246a055c0691216 0x706034890b0382 0x25c11f802b0101 0x2f3c21d808b013a)) (q (w 0x38e2124c4d1098a 0x19c124c249067a 0x5c440688511252 0x704417816f02d2) (w 0x70605581651216 0x214449480650491 0x5bc0b48171101a 0x2032124c165105e))) (q (q (w 0x474076885102d6 0x7fc10482ed1c72 0x59424281051252 0x522076c24901a6) (w 0x6b408ec14315b6 0x94076802b0362 0x51c12480d302ca 0x14c4428402b8492)) (q (w 0x20340b9816b1252 0x704015820d00ca 0x246c034890b0156 0xc8c0b7837a8057) (w 0x2ae0d0898680d3 0x148a076c2e50cc9 0x11c67e414782e2 0x159c179806b042a))))) (q (q (q (q (w 0x229453581990586 0x24cc147831d0462 0x12c1e541498dea 0x1ac2ef821519fa) (w 0xac35c898f1b02 0x242c312822b0ace 0x94c1a08c90835b 0x8c42cf87af13fa)) (q (w 0xa3c18e879f0292 0x24cc0e5874b117e 0x1834327895911ae 0x8ac0158669158e) (w 0x6b4452890b0c4a 0x6b61d0856c8293 0x5244a484851235 0x176c1e641498fc6))) (q (q (w 0x12144a4865f0202 0x1864239855f1236 0x18bc4ac839f0c1a 0x1f8c015890b0292) (w 0x3f4069882e8383 0x203422a827d190e 0x10a42218435179e 0x22940e08933079a)) (q (w 0xc0c46b828f05e6 0xbc445f87e31216 0x7fe0a484851292 0x34c106c4cd08e1) (w 0x115413e80fd105e 0x10a42218bcf101a 0x229431281c11266 0xc0c46b828f05e6)))) (q (q (q (w 0xbc445f87e31216 0x8ae0a484851292 0x22ac4a58e39025d 0x23dc26684cb105e) (w 0x29e40e58a20825f 0x38ea124c5850a82 0x2f3c3c780c7025e 0x92449d83b70776)) (q (w 0xe6411583cb075a 0x24cc0ff838f0742 0xbcc45286250382 0x19240a482f1117e) (w 0x12144a4830311ae 0x52407d87e31216 0x1b5c733412f9236 0x70606982928293))) (q (q (w 0x11c20ffc4d50a69 0x8ae3198457019a 0x56a124c0630799 0xc8c1a58643051e) (w 0x14643c8898e8527 0xa45ce42e59b22 0x704656810508e2 0x234221dc17f09aa)) (q (w 0x5ac0ae44ad8162 0x14c636a8bea8a3b 0x13922afc5af1c7d 0x1fe22b6c3d107b2) (w 0xfbc6e346698856 0x11c23fec497081e 0x117425584b9138a 0x2206073883690ef))))))) (w 0x19b44d98ad7114e 0x14f421c896c9113 0x8f78a6e 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,421967749017621098016838501415330152333316),(1,1950123513528885286),(2,1823994134176776196),(6,119860593524869),(7,123709689569415),(8,163),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(18,139102516093015),(21,139649050722388),(28,139104865919096),(29,572010483016966175),(30,7261909810680282510471119617310798),(40,1860051520981450790),(42,140754200461495),(45,8523422683936004055175),(47,207266465112102),(52,1441220603456757777),(54,2048751176628746425861783922286597),(59,7563957791726800871560),(66,1035953269896061033),(67,210560637960224),(74,1121527164602957921),(77,4219246330294658346999938901147780),(81,3578947602616963858461),(84,1491011),(85,257522661737762750684671057940),(87,16980582583),(90,9408852910117267865652),(92,9482761497894420971616),(93,73752924596187167796396200),(100,9002857885867424587923),(117,114362498449553),(118,1121531563521532085),(121,67),(122,1711489367120257146),(126,30528955852337957577236509),(129,1148538315798208669),(131,1616862088905768998),(133,1445725305213214751),(135,1026913079789002789),(137,77075699519013497903227025),(141,1099004218327728261),(142,623988277361513036796581281932),(143,1144014372185038888),(144,125909249466501),(145,1139536614907412668),(146,238052790689845),(148,8302021238599640678559),(149,8302025738897511932049),(150,1013430876330262687),(151,17046683745),(153,36573843384974869593858077),(154,1153045213960839328),(159,140204444647649),(163,12986944728738600452125),(164,9335174031760036364456),(166,16979255381),(168,9482765981703577469109),(169,1387137825643929620),(170,7674638255618497020040),(173,4353710857561391382560),(174,1441185968370745361),(195,140204444541112),(196,96723511365109295150137404),(197,1945624866401779772),(198,123706132201605),(199,140752589652125),(202,4686017995155303751733),(203,11806510729607952916528),(205,9297771570875368996948),(212,139103724937380),(214,134154714497157),(215,77380587638366978658607266),(221,810742502202318980),(222,1026915284316102788),(223,959382732261097605),(224,123709353918621),(227,17614360255194815450199064448174727207),(228,314473646274736963223181254703),(230,108203325431501441642864647),(231,1148557008301703387),(241,819750800968704134),(242,1711437685778645052),(243,1035923583082487942),(244,1035927981732978822),(246,6491138631658490816576476275875877),(249,5213203264276220065956782671282351),(255,8302034749398522790045),(257,108203214755541699262930991),(258,21104030009139818081447655068085469228),(261,13960249489),(262,9002997513400737833108),(270,959367887847751827),(271,1144040762948034725),(273,1878069771338743861),(275,126457663250599),(276,1013431426018992285),(277,120960574726291),(278,623997043697225916068012851396),(279,93393320049403090404974596),(280,11363649245956354228265),(281,102266259734690),(286,89767428043307229095829545),(292,13960249477),(297,886396201694690895436865437737),(302,1441205211233591313),(303,1148557009912447198),(310,74357461319984127709347974),(319,614073270037951501975567982621),(328,1387141674538803220),(329,4686035974915774218269),(331,9445746397715938058400),(335,77078356151936474907369655),(336,75566940623001156706558099),(343,11437512807084491972649),(344,140204444647608),(346,9445872497405590012092),(347,846777897163456660),(348,1441176622521909277),(352,14093884498194169839678),(354,170428463505446),(358,945824577910340329321790029868),(359,1950123513998663733),(364,1148557008704037033),(366,209465086230632),(370,136904298659964),(379,124825944748209705161515046),(380,38387859353233814460817437),(382,208915598762037),(385,16711852215),(386,131407076262084),(387,1720444885033271351),(393,1153060607593242805),(395,1711436584052023325),(402,139103322153165),(407,837766849014022289),(408,851279847053607069),(409,4612217477271969505312),(411,9408978992213727133853),(413,17614238573117501033245926504272347180),(414,120960574595205),(423,75264155684695099590377606),(426,609136019573626447386241253544),(427,14093884494344268242975),(428,36574359943347429045411857),(430,9371981942711529709673),(431,120960574849181),(434,981899629007347752),(435,105015575683230),(436,139650796011678),(437,4686036011203483729982),(438,1148554810553540792),(446,140204712960220),(447,38386863039906499495460884),(448,7748194942240954539450896461873196),(451,887298196832829572),(452,896305396087570564),(453,950348591616016516),(454,124804368744580),(458,1459226208289464324),(459,210560637919270),(466,1031444175731146949),(469,1026937276964839556),(472,1720444884563640379),(473,1396172513025081391),(474,8486529193585601749044),(478,126457663250566),(479,314474553411886585107184074812),(487,7822077086474584399959),(489,923326993851793540),(491,932334193106534532),(493,314468205850073573737623715848),(494,986377388634980484),(495,4686022485557838798896),(496,14020336229722616733788),(499,1720444884026638367),(500,8486529217774857560160),(508,108312969576589),(515,7424248318090267637324368723689510),(517,8449568151446926557316),(523,936862535101046920),(530,1008926177124515936),(536,8117526759769019416708),(539,125908377272489),(541,73752776990693435527897236),(542,1157562005512503348),(549,7261835529744121302002566739337220),(550,11363649242107862032389),(552,1148557008704381135),(553,2150158273189152981948456065581074),(557,9002839869819178000541),(561,6715317451105015078933),(563,42540427933790799723709891247849513001),(567,120960574849172),(570,127007485730952),(571,1130537661654278292),(581,886458764233279465124794916902),(586,126035128804232467466305562),(588,623989487504961895271482228884),(590,38387859416312250481696799),(592,38388006873147058443141158),(594,197370458325096),(595,1153060609606852828),(598,11363865441278456307741),(606,136904701550761),(609,2150173130585465956269840052797468),(615,9371756723147742289941),(630,14093884494344469831742),(649,9482639880913205633157),(650,139103322087600),(653,1711436585126035509),(654,1441185968370737169),(661,4686035992507624710161),(664,1148544913673683120),(674,15436906723),(683,1441185969176043549),(687,140751247114413),(690,139102449467444),(694,1135030266232430748),(695,99515802632278),(696,421969743245091975788480258764708608360452),(697,12282003542),(698,9335083926778918805640),(701,130857387475110),(703,125906229469331),(704,77682671222023288881840157),(711,38387748686308213263155236),(712,959370087072440498),(713,108203399286036679835312166),(714,1148557008301383839),(715,1387177408666705956),(716,32947139744644019507281964),(720,1639370194458083372),(721,1022632168554671295363698581542),(726,9445795929614452318384),(728,1860056470931300383),(729,76473007717332334281031812),(730,1135037413527748780),(734,1648378493358686254),(735,1648386740299874350),(743,1153060608063275196),(744,1144045712428351662),(760,1720444882952806462),(767,15938536383717355175986),(772,38387195256937462955900969),(778,92918531563606),(816,140752589668497),(819,140204712976574),(820,941366133653930000),(826,140203236565190),(827,1153060606787821713),(830,14631444613),(832,9408969982265559056532),(834,1121512867863625780),(840,136904298651829),(842,7637744768021773295752),(843,73753182891143742128193677),(844,136901613240372),(846,8412417914134711410709),(851,1153060608667254972),(853,3383639),(855,1396172513025081382),(857,1148522919883980959),(858,1720444884026638398),(859,314470019239010186554421731369),(860,136905573720233),(861,1121512867863625782),(866,1153061708313116862),(867,99517816094854),(868,140753462198417),(880,11363649242107862130708),(881,1121531005711491109),(882,1787965337157812228),(883,1121526064957112516),(884,1751958533056086060),(885,1148541614333091997),(886,77682671420237203461447816),(887,15385147558008749203476),(888,124826276879681621751947302),(889,3514653),(890,3547445),(891,15237542063728671211558),(892,9076653871010986516646),(893,995408230879887496),(894,1711498158918287413),(895,3219733),(896,886461786547801479550077362208),(897,1878069769794920477),(898,3318043),(899,8523422699331046203596),(900,14093884494345342009395),(901,139104663568468),(902,3547421),(903,631425893596645593538542952605),(904,3514655),(905,1693419988264476773),(906,631419242512218195991316447394),(907,1008928926910234782),(908,125906363785349),(911,3449129),(912,3481897),(913,3547433),(914,1769972931565568044),(915,139646097875030),(916,6247244631740855176926266120110086),(917,1387155418031472669),(918,1819512527466643500),(919,33551602663459632861003820),(921,1144006670839177256),(922,126457797525700),(925,9445872513349582594261),(926,4685743240939793858592),(928,3137847),(931,3547447),(932,14499618272979467206722),(933,136903493329060),(934,99515802632276),(939,3547457),(940,11437512807084491948073),(941,1153045214430232721),(942,101165808377992),(943,3318085),(944,1098999270056042692),(946,12728730841903350251586),(947,1117018063188598870),(948,14942340130748496445506),(949,15385134061506068627506),(950,11437445230550093045801),(951,15532708014095745040434),(952,3318105),(953,756685010740740136),(954,1026900988382969956),(955,1535761561820725280),(956,139102516822221),(957,3514709),(958,5132066198221377685491792622289064),(959,15503843494),(960,3449175),(961,3514711),(962,7708078289670696924036464338444338),(963,14765695109),(965,954843394345042004),(966,1134987379439861884),(967,1143994578694602878),(968,1157563659410440288),(969,80273342496854),(972,3514721),(973,819735405523927094),(975,3984960646211910934569),(976,3416421),(977,3449189),(978,3481957),(980,31133566412661804285370376),(981,3449191),(982,3481959),(987,1035908187637710950),(988,38085258972469627871150124),(989,136904701681848),(990,15237560108916392214578),(991,1008886589873487968),(992,810728206269186100),(993,15385147558008749203492),(994,9445872477612233072813),(997,1139530566720929996),(998,4422080338314117699579800034803847),(999,36574359943374920862957604),(1001,779210706197250184),(1002,9408979012006949699732),(1004,9408947493956987871391),(1005,4686017987454964072479),(1009,139646433239125),(1010,940903648719257717540706558012),(1017,140202833838287),(1018,4464643547772372779040),(1022,1004424226965717044),(1023,98965240840208),(1032,1711436586065633325),(1033,126035128835757662777286697),(1037,1108020214481346726),(1038,126034354072493372836585513),(1044,314474552710761668426156384304),(1048,13208413752811003355174),(1049,1441205211099373585),(1053,9076838540037124964520),(1054,711649014467035166),(1061,828750302298750992),(1065,9408979018605227597986),(1067,1148554809681100897),(1069,9335047913926496157736),(1071,15503990919),(1072,1441184868859109393),(1073,1098999269652856979),(1074,125908847075538),(1076,1153060608197230779),(1078,77380587629368027217887400),(1080,136904701550776),(1081,9187437918794429145236),(1082,990909030104211589),(1083,73752334255292427660927028),(1084,1945623765749301301),(1085,1860034478551121951),(1086,4611965270744698748960),(1087,140203236565127),(1088,100617393963038),(1089,10671390774),(1091,13208364209366676987945),(1092,115459057173089500084756532),(1096,37783396461468940560269372),(1103,4686036011203080994878),(1109,138548934582325),(1116,1819524075560099884),(1120,140754602811568),(1121,125908377272456),(1128,11363649242107258052628),(1132,1396163716932059167),(1133,125909182619784),(1135,139102516387987),(1137,1117012568181407864),(1138,139102449483830),(1139,15369773189),(1140,15369674899),(1141,108314177585284),(1142,995412629462950021),(1144,1116972980930379896),(1145,1153060607929049247),(1146,136351723847800),(1147,77379554481060321285275678),(1148,1396180759362289695),(1154,139103322210464),(1162,15101116612),(1169,14905446623357811671084),(1174,1134987379641188476),(1178,139103590686896),(1183,139100503318685),(1185,9408979024647776305248),(1186,9076838540037124972679),(1190,73751264213560902250299453),(1191,1441184869798633501),(1192,123157517115446),(1193,15034122361),(1194,15033376853),(1195,14093884498192089145375),(1196,125909249728676),(1197,108313439240333),(1198,3383607),(1199,14093884498192760234015),(1200,3416445),(1201,13960265897),(1202,633902378359559148982603464862),(1203,1153061708313116883),(1204,115463853326544816277274679),(1205,1544804497485185079),(1206,8302039248048467902494),(1207,9445872506202152935572),(1208,1396180759832092725),(1209,896305396959985796),(1210,3383679),(1211,38388006895682650913603639),(1212,38388006873161902185701407),(1213,116557091602462),(1214,1098995421160833157),(1215,117112082702469),(1216,1067469668241670228),(1217,1148556458747240655),(1218,108203214782563847118823494),(1220,120960574963893),(1221,9445881522747256512685),(1222,1396180759362314278),(1223,17181909176),(1224,13540387581146570522690),(1225,1148557009576755388),(1226,140754200477909),(1227,101712879058984),(1228,77380661335267430309839007),(1229,117111143178387),(1230,10920940888539839766533),(1231,2548021),(1232,11843381719552337100862),(1233,572010482547023901),(1234,77380661366784932395278498),(1235,572025878662783007),(1236,1391646373744869408),(1237,74357940935341590908985522),(1239,1441249196060934199),(1240,9445881522748867313852),(1242,1098995421160382485),(1243,136903426236500),(1244,9335065932723455115348),(1245,15101116552),(1246,2629943),(1247,18740564052032768300023828),(1248,833251701023899676),(1249,621503028255454755554388623508),(1250,81919253839900),(1251,1112492474403037332),(1252,120960574922900),(1253,1396185707164614694),(1254,140752589652128),(1255,17114800311),(1256,136905774579798),(1257,959359089606295592),(1258,756686656652083240),(1259,136905640345652),(1260,1135008823070654518),(1261,1116974629257904180),(1262,1040432130579267746),(1263,1143996227424780340),(1264,262470492037476332793191841836),(1265,1396185707164639270),(1266,9002970478057333629075),(1267,4464580473187998277652),(1268,1139533859148005463),(1269,1040455772025577638),(1270,67405252188283597323616392),(1271,139654620700759),(1272,101710597357608),(1273,1139527817807241364),(1274,756693250768879644),(1275,101708449873960),(1276,13758939272),(1277,3210012724991399206932),(1278,3416373),(1279,139100301500468),(1280,1153060607593439420),(1281,1153060607593390268),(1282,136905574113505),(1283,11806195463339580317713),(1284,1148522920622260386),(1285,3137857),(1286,4686035992507624718367),(1287,88521222914078),(1288,936845490254913676),(1289,139104932864183),(1290,3449209),(1291,3088705),(1292,176479737397352),(1293,1040455772025577641),(1294,1153061707440578720),(1295,3383655),(1298,1153060608801546448),(1299,139104194699489),(1300,9335052421375286984858),(1301,126458804101254),(1302,1153061707440586911),(1303,1008908029410410536),(1304,16711950519),(1305,75264081897717705106325636),(1306,1144045712428294318),(1307,1153052360450875589),(1308,9445746390018014355616),(1309,9224371956933029240979),(1310,113945095885372421279391782),(1311,8859074590),(1313,17114800357),(1314,170978219360288),(1315,1391681012522254396),(1316,124828933210833736237334566),(1317,37783433282875301464145940),(1318,3121473),(1319,4686035995257343541280),(1320,4686035998005652791334),(1321,37783433282875301464260644),(1322,117111746961556),(1323,274854729019115366590001463342),(1324,1441221706256875551),(1325,9445881522749001547998),(1326,136350113235064),(1327,38387896201690914952200230),(1328,11400556267445663858724),(1329,9335169515514951745656),(1330,1139514621721690274),(1331,9002970490152766119957),(1332,1878069772278267964),(1333,1387141674270367780),(1334,210564999995445),(1336,38387195256940211869229097),(1337,7261870196599025378302320429162534),(1338,11437512784544503603238),(1339,8117526758669507674244),(1340,13134545706772720951337),(1341,75566940623001156505264311),(1342,140204444541154),(1343,1441205211233746973),(1344,1387177408264028180),(1345,563017030140674077),(1347,2287666510258040471572),(1348,9445804942310728138925),(1349,140753461969069),(1350,3210003715043230998548),(1351,1396163717401862197),(1352,9445868003702574022860),(1353,833265998501306502),(1354,1148555905367113890),(1355,4612235516959716245536),(1356,176475777458214),(1358,130855843790957),(1359,14020088513049064480837),(1360,9002857885867559002276),(1361,1445724207111176252),(1364,31133566403654604560826376),(1365,9002839869819446468756),(1366,1391682107537244198),(1367,1026894391178723358),(1368,1720444882952634419),(1369,9408947493956786569375),(1370,1396163716931960863),(1371,9445881522749001547966),(1372,4686035995257209282592),(1373,1711436586065690677),(1374,35665599345142918407307296),(1376,959370087072440480),(1377,15790975927630359339028),(1378,936835043887792261),(1379,136905708183736),(1380,101165808459909),(1381,936841641964216462),(1382,1139547610896007344),(1383,139102516822173),(1384,17181909161),(1385,101165002981409),(1386,11437512780696078565407),(1387,1720444885033213983),(1388,136905708183721),(1390,101166412464276),(1391,136900540366996),(1393,1108012517094187174),(1394,16712122549),(1395,623995531322313148935049543828),(1396,14093884498192760496183),(1397,279253416688271392),(1398,140754199961781),(1401,69292256807204661012440982612533911588),(1402,26296165957179614920155153),(1403,16711999669),(1404,136905708314808),(1405,860289795288826018),(1406,77380661434338376915804322),(1407,9187487447943291838560),(1409,1950123513998663730),(1410,140753461944496),(1411,38388007003766291043885087),(1412,3166850113202627106908418604445470220431294481),(1414,1153058410315030712),(1415,1121523316177813670),(1417,1607853794636169276),(1418,77380661434359819808522399),(1419,1139532216055480348),(1421,314468809833471633322033012780),(1422,9002839869819446362245),(1423,12618104422856248574003),(1424,1139534415614607388),(1426,1153060607928934560),(1427,1153045214564835488),(1428,1144052854421422175),(1429,16711950520),(1430,1153060609606852796),(1431,1108012517093875847),(1432,117112082825397),(1434,1022420481855627428),(1435,1022418282630906004),(1437,1720444884831887391),(1438,42540468498593689517227840538143899782),(1439,4686035995259021262879),(1440,1135011021691650204),(1441,8449437547608159715461),(1443,109412279795844),(1444,127007552766087),(1445,12215107717),(1446,16711983287),(1447,4686035992510107738141),(1448,9482639885311252005000),(1449,1724912746170286112),(1450,9408979010355669147810),(1451,1711437685778513980),(1452,1031448024021344392),(1453,1396185710385881129),(1454,9445872500154369015956),(1455,134155788370125),(1456,1153045214429700129),(1457,9002970490149545255045),(1458,38388006850629059836379167),(1459,1153045210403168349),(1460,127008693616775),(1461,1135007172124975158),(1462,77380661402821425928437922),(1463,1441205210763886623),(1464,14093884498192089202719),(1466,136905574113464),(1467,14093884496545103724606),(1468,76170776073269245562290324),(1469,1153052361860325581),(1470,1148541615004549255),(1473,4464643547772507095072),(1474,36574359943347429515198493),(1475,4686017987455769378847),(1476,959359089606967336),(1477,257522057164172478927826354196),(1478,1544804497485127711),(1480,4464580473187998097437),(1481,100616186691716),(1482,73751264213560905203613829),(1483,9150598491985956544632),(1484,98966516506685),(1485,64382089111547529435299997),(1487,9445872513349314060436),(1488,100616589312040),(1489,100617394618420),(1491,828748653032251528),(1493,14094388902452215595070),(1494,1396214298694893623),(1495,9002857885867424759941),(1497,9445881522749001416894),(1498,10921224683490514436137),(1499,117110136447136),(1500,14093884498193632993367),(1501,1396163717401862163),(1503,15101116585),(1504,886400735277397602011667947561),(1505,13960249513),(1506,9003002017000365400221),(1507,1139527817807437981),(1508,136905708437673),(1509,1148555359436914878),(1512,7674638256169058181253),(1513,73751411801025943365296276),(1514,13758922888),(1515,227057674731575),(1516,1589840493758890039),(1517,208924121587772),(1518,65894242622850078675615876),(1519,208915598639163),(1520,14093884496544902029359),(1521,37480722203628425615786028),(1522,1153045214430625949),(1523,136354877857879),(1524,1035953266741813289),(1526,13134568226422474448964),(1527,75566055071188231870718099),(1528,1139527816062607517),(1529,1720444884764835899),(1530,1108012517094113415),(1531,134702322122836),(1532,130857722839185),(1533,139104932528311),(1534,1441221708136013856),(1535,108312969494662),(1536,1783483730783207455),(1537,1026940575633997924),(1538,1153060607123431581),(1539,1950115267191676969),(1540,9408947493956987895931),(1541,88517128732700),(1543,1148557009711014095),(1544,9445881522748866920621),(1546,7637744768021773295756),(1547,9445881497455267430559),(1548,269902968788186869195566759980),(1550,12064648055249806393410),(1551,1148553160413692070),(1552,127008761110703),(1553,140204712566957),(1554,119860593524822),(1555,9408947493957323702462),(1557,1108016365720846471),(1558,4685909891718528237599),(1559,15827729787694776311822),(1562,7674732831760427630725),(1563,1071978770998018190),(1564,136354073288824),(1566,66498779337645340180627590),(1567,1396163716931960851),(1568,77380661402830224773333190),(1569,2941239),(1570,135255434059942),(1571,828761847977091205),(1572,14093884496544365264951),(1573,15237582630764162039870),(1574,12987449133546267705376),(1575,16712106167),(1576,108202698242201285109932073),(1577,571990141716308016),(1579,4612172457768705720352),(1580,114362498031751),(1581,1026937276561686660),(1582,124826092412243085021896757),(1583,13960265861),(1584,8412670175095459201156),(1585,8412674664949647474820),(1586,3800308532600855928864),(1588,14093884498194169970782),(1589,139648580722783),(1590,1153061709319676109),(1591,139650191532151),(1592,1441221702901375008),(1593,17114800372),(1596,11437512807084491948039),(1598,1148553160413692102),(1599,959375034069352613),(1600,1153045213557817503),(1601,1153045214430617760),(1603,1121513419298078868),(1604,101167217770629),(1605,990909026882805908),(1606,92369648123944),(1608,228702579777574),(1610,206716307046455),(1611,1607818055877165076),(1612,11363577188362316300317),(1613,1153047412648550576),(1614,15101100201),(1615,13135149190774271000644),(1616,1724948484660625468),(1617,16644489335),(1618,123154161467422),(1619,1153061709118496958),(1620,17114800312),(1621,950348591616041092),(1622,101165808386183),(1623,9113718510237896843432),(1626,1099004218327867565),(1627,30527664611779644701933609),(1629,14093884498192559169598),(1631,1697926885419704361),(1632,1121527164602982497),(1633,9445746397714998100125),(1634,9445872506202488479932),(1635,140753327890608),(1636,8228238736214193242252),(1637,140752589668512),(1638,17114800341),(1640,1121517267790217364),(1642,1121499673456427156),(1643,1153061707238989983),(1644,15101100168),(1645,73751743860435318383739014),(1646,17114833145),(1647,123709958095007),(1648,9445804952206936891567),(1649,140752589668572),(1650,1824004033674256388),(1651,170432825581621),(1652,139103590695076),(1653,120960574529669),(1654,135255434215631),(1655,36574359961389869128499268),(1656,122406174444905658178387972),(1657,8449437548707872800916),(1659,123709958095008),(1660,1139527814586032285),(1661,140203236540623),(1664,1396185707164516383),(1665,1031427680908943508),(1666,1153061709118496990),(1667,959367887847833764),(1668,1008923424519667808),(1669,1013431976714690720),(1670,1441220604396478496),(1671,1153061707440578750),(1672,125908377288852),(1673,15237542081323005001798),(1674,1067478470241157318),(1676,981901280825409620),(1677,9445881514501254660255),(1678,1153061706232479903),(1679,9335178530960543547549),(1680,1026937277233332422),(1681,127008962683044),(1682,1139534415078768788),(1683,139102516387973),(1684,140754200477925),(1685,140752589545631),(1686,302093036513242585241462652948),(1687,140754200461543),(1688,9150598493085333971064),(1689,9335174021313602404500),(1690,1098995421161300116),(1691,1720444884026613847),(1694,17181909173),(1695,1153045214430625887),(1696,140754200461523),(1697,138549136490620),(1698,1026937277165666436),(1699,959367886438203525),(1701,1387141674270367764),(1702,1441221703773904944),(1703,4353701847613021872157),(1706,1153061706366836926),(1708,1040432680737775752),(1709,8523251547150365376678),(1710,1441221703773716511),(1711,140203236565158),(1712,2576128491667288936085707345477676),(1713,140203236311206),(1714,73753182891143742128226472),(1715,1134987379305578550),(1718,86871083065377),(1720,633901773896676362166604251298),(1721,14020088513049064284205),(1722,15385147558008279416877),(1724,7859141737249454235781),(1725,37783396506504934216425501),(1728,136901010202788),(1729,136905774383158),(1732,17181909175),(1733,1013406682913554568),(1734,9445881522748867059900),(1736,139104932864184),(1737,9002961468658854166676),(1738,1157562007659970644),(1739,14228070497),(1740,9445881521099197178046),(1741,16980582584),(1742,16980582569),(1743,8486529194685113376822),(1744,1099008066820259877),(1745,4686017995155236642857),(1747,15436726471),(1748,4686017987454964064285),(1749,572023680042197033),(1750,1099008066954502340),(1752,76169115758204124608364668),(1753,1013426475196121116),(1756,1819512527802261548),(1757,981897982156128310),(1758,1135026966690889852),(1759,9298172442926567227516),(1760,1135030815786934396),(1761,1144038015041675390),(1762,1035947774888738918),(1763,981897982156111924),(1764,981897982156013608),(1765,77078356052853982623973535),(1766,13134568225872583925796),(1767,1387155418165714973),(1769,77380661429847974045417676),(1770,756690507694317608),(1773,13134550211474074664996),(1774,88512699531280),(1775,828755251309977736),(1777,102266461036706),(1779,1396163716932083743),(1780,77380661420849021262028934),(1781,108207678930658481849278534),(1782,6789217066326187851933),(1784,77078171598925696362324088),(1785,76473745582598280105418804),(1787,1387164214124494893),(1788,123705862881296),(1792,13135149224309576999010),(1795,63478060952964682481485127055581888572),(1796,115464222261428491102158895),(1798,5192928284428645734132113135296674),(1799,828758550046113927),(1800,9482567807375242477704),(1801,73751264213558706180432020),(1802,139103322153120),(1803,13960265863),(1804,9408956492908697215096),(1805,1139548160047980764),(1807,1013431426018943123),(1809,12618469227620675018834),(1810,1121497474365390900),(1811,15369609380),(1812,9408956494009484279928),(1814,139104932913377),(1815,940927521757234839684985036850),(1816,126456991645830),(1817,71946493676245762537683182017566621702),(1818,136905574113449),(1819,11363649245956488470569),(1820,139648648118398),(1822,9150598490336890814584),(1825,16711950505),(1826,126456051982423),(1827,66499000473372251483439244),(1828,17614360195764928077432756408097587204),(1829,139102919499972),(1830,93997782959210404992327709),(1831,792721505079378056),(1833,9371648620261259255829),(1834,9445881522749001294014),(1838,140752992198832),(1841,819740898182479925),(1842,8412526037911579992116),(1844,130857387548838),(1846,140754468577456),(1847,11400551742402673942569),(1849,9445881521098727366875),(1854,1153051260939264175),(1856,4685896366076239069216),(1857,9335174033409303806120),(1860,140754200355045),(1862,16980385949),(1863,136904298971296),(1864,1008898681346891816),(1866,9076870067985174896847),(1868,139104933019879),(1869,7221171713721017722928102115713060),(1870,123157584019486),(1871,16980582631)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752633 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x261e5cc8ca1060d 0x136471289ad8d32 0x22f4274896d117e 0x10fc6f9853b145a) (w 0x52c28c88f70956 0x1d0468048f782f6 0x22fc4578ad71367 0x72c47b8837027e)) (q (w 0x1544538ad11116 0x288674488b50c46 0x2b4451081491179 0x3ba510c6dd0c46) (w 0x1b7447b8b2b05d6 0x1a2511c0070012 0xd445274a419546 0x72c43d874e94df))) (q (q (w 0x29f41a488b506e2 0x22f430286990646 0x9f466e813f131e 0x205c0b281830ff2) (w 0x10e44458be50a7a 0x56a43dc6d31c86 0x2a6e54b8a858bf2 0x21ee457887b117d)) (q (w 0x18142f08a7d0609 0xfd41fd86d3027e 0x20dc6e3887b0ffa 0x22fc28585030a0e) (w 0x13542098c6090f7 0x23dc4d6851709b2 0x1ab42748a231442 0x21ec24b87fd0956)))) (q (q (q (w 0x15924d6c525131e 0x26b64d688bd09a6 0x14aa3adc1830eb5 0x282c28e4a2184fa) (w 0x21ec274835b060e 0x23dc41b8e431116 0x26b436e875b0ff2 0x23de5d188a690f7)) (q (w 0x22f243dca2310f6 0x11c2505c87b0aca 0x282c70a80ff1a82 0x22f436c82e5135a) (w 0x1d8243dc87b13ae 0x3e474747618c4a 0x21ee43d8b2b135b 0x2b12505cbd90a45))) (q (q (w 0x105e031842b082e 0xf2a215c3bd0df5 0xde4026874f1492 0x10a4566827307b6) (w 0xc2c35284cb1b8e 0x205c2db81711d02 0x13c43bc8acf0d6e 0x197c45f860b0c1e)) (q (w 0x19142a086d718e6 0x159443d88b113ae 0x265c0e58585117a 0x31cc45f43db8cae) (w 0xf6e4eb83db0696 0x197a2b2c87b1161 0x1b6469446b78dae 0x22bc1ed88b28df7))))) (q (q (q (q (w 0x275c45e88b50292 0x3a6445e41498d32 0x22f46cd814913ae 0x5240f589968293) (w 0x2f5c3a741498cae 0x22f40a48d9a87b7 0x1d1c3d58a728293 0x10b421c8dc68f57)) (q (w 0x34bc3028a7c9447 0x29ce3128d2e9493 0x1ac43f687ab0fd1 0x12c54947ab8c86) (w 0x326a551c5770af2 0x5ac3ed4aa5886a 0x2afe1cf81c0954f 0x1fd43a885ed14d1))) (q (q (w 0x205c5cc816f00d2 0x2b365a982c094d3 0x11ba2d3c5a71b59 0x2b5c45f43c38786) (w 0x2b8624188ae95b7 0x22ba577c4851161 0x14bc6654af1890a 0x1ff457888b10a5a)) (q (w 0x14b42b288ba8a5b 0x1ff624088ac8acb 0x22bc32f8b018c4a 0x14b445d85650c96) (w 0x2c461a58c489617 0x25d40a484f11111 0x13c429187958f2a 0x12044574889915e)))) (q (q (q (w 0x5c440b84cd115a 0x108458588bf1112 0x14b445d85650956 0xcfc12e89969113) (w 0x22fc3258d55161a 0x371c3ce87950eae 0x159428c888909c6 0x22ec0a4868707de)) (q (w 0x192c4ca47958a5a 0x148c27888bf1617 0x12ac21081730f2a 0x1a1c2b2851909c6) (w 0x222429688bb0292 0x22246e3866907de 0x229a271c8af07de 0x192c32788bf15d2))) (q (q (w 0xc0c3fe46698292 0x14b445d8565114e 0x22b426688168f2b 0x1e64291848102e2) (w 0x12ac2788ae90fd6 0xfbc2108dc7087a 0x14b445d81490aca 0x22bc214879509c6)) (q (w 0x18dc16e8b56887b 0x1aa42e986a489c7 0xf9e27a83e68a5b 0x10022b2c0631955) (w 0x22ea3cac39d00f2 0x1ff6343814913fe 0x14da444c9c515b9 0x114a58cc53b087a)))))) (q (q (q (q (q (w 0x2d8a052c493014a 0x13446e3445381ae 0x2c8e2668e468927 0x296a599c6cd18d9) (w 0x19e43618d7104e2 0x296e0c0853484e3 0x2ce631586cd04e1 0x124a137c26f0121)) (q (w 0xd2c12e4493898a 0x2740be8080968b 0xfac3b44b538132 0x1a3434784fd1172) (w 0x1f8469b8c690d62 0x190439886f512ea 0x38c3c54b638cda 0x90457d4b7381d2))) (q (q (w 0x180460f424185f6 0x27bc39342fb8c0a 0x1941798dde8e4f 0x23f4746881e95f7) (w 0x20b25c0c90916ff 0x944988927157e 0x14146de4abf9702 0x318c46a4b8f825a)) (q (w 0x228c0d088d9117a 0x154c23f83ad177e 0x2cec55885f10bea 0x1d1c3d086ab12ea) (w 0x18ec3e887c90f8e 0x14d427487870a8e 0x944278351087e 0x1b544a58b8f0cb6)))) (q (q (q (w 0x273429a838f0732 0x10fc0bf84d506be 0x2e040128927105a 0x154e241863b157e) (w 0x2512355c63b1431 0x26aa4a2c6550776 0xb5415d49ab88b2 0x2d7c00b42d58532)) (q (w 0x1a0c4f58579082a 0x150c14c80ad0c3e 0xb52341c6310caa 0x187c1808683014e) (w 0xa642a18655015a 0xc8c40f40ad8c62 0x93c06282be85ab 0x77c11981b70aba))) (q (q (w 0x5431882990a86 0x93c15f41df815a 0x6de31881b70aba 0x29c0db8ae30465) (w 0x195400a80ad03be 0x251200ac2990a86 0x254c48b40ad8a86 0x7840908388836f)) (q (w 0x19542bc85770326 0x23c20c9c0150a86 0x156c2e98aed0906 0x2b43c58793070e) (w 0x64c00a86310a86 0x2b600885430242 0xf120efc6311969 0xe7c1c4855b0baa))))) (q (q (q (q (w 0x440c989450242 0x543188543015a 0x2b656b88a4802b 0x64e449814d1129) (w 0x786402816b1085 0x22ea1d2c3a50ab5 0xe922eac8ad15c2 0x53448b43a58c5e)) (q (w 0xe1462e461f920e 0x1ed43a487250706 0x95c1f582390b7a 0x2aec5ed84090922) (w 0x2ddc358837316ae 0x1bd44ba87510fc2 0x1a1c31b873113fa 0x295a1c2c31d0cda))) (q (q (w 0x1ac412b84090922 0x1d5c31b837316ee 0x2f6c3e389750fa2 0x19b455d83eb0d0e) (w 0x1f244b0831d16ae 0x31c06b83d68b7b 0x13142688dc88d07 0x27ae24288968e93)) (q (w 0x1a255fc69910e1 0x5ec0944aed84fa 0xe241c383c88253 0x2e3e1cc8bd49703) (w 0xf561e883d50a21 0x26425cec6dd1d11 0x138c3468e0707d6 0x1a3c248866d0c6e)))) (q (q (q (w 0x25843e887570cda 0x196c3e389750f92 0xdac44f84090c6e 0xdcc11c868c9323) (w 0x134447142398642 0x5a45064ba5898a 0x29365268b569753 0x2ec61a5832306e6)) (q (w 0xe25dec26b03c5 0x195c39340398c42 0x26e626989b88e4f 0x29225e6c62500a9) (w 0x18cc4f24a498da2 0x73e28181ce93cb 0x30425cfc6d9173d 0x188435b4bcf8d9a))) (q (q (w 0x6be00881ae8d6f 0x21b257ec6cd15f9 0x1634397486d8c46 0x112e147844a8e5f) (w 0x28f250cc63d1431 0xf443834a3d8b0a 0x2ae2c280aa97b3 0x290205dc62f0175)) (q (w 0x191c63c4a418646 0x1df6311877c97d7 0xb3a584c1671611 0x19142b842cf8c92) (w 0x25c13280908ae3 0x6345c94265813e 0x2112606c06b13ba 0x24c2608c8470b06))))))) (q (q (q (q (q (q (w 0x14c2609c9390b06 0x256c08e4c1b887e 0x169e1cd85a692b7 0x307e28c8c0b0a69) (w 0x30a636a867f1ce5 0x1be25b6ca0916d9 0x194c5b646f99412 0x30c60088a0896db)) (q (w 0x30ce49885891145 0x15e251bca371521 0x19443098a9504c2 0x30ee216841e952b) (w 0x28b25a0c2211681 0x154c4a34c498daa 0x247453c891e8aa7 0x19bc248868e98ab))) (q (q (w 0x31861ed8d5c98bb 0x318e487814d11fd 0x1ee03d85af0801 0x8bc00f801d1715) (w 0x72c11e8a6b03ee 0x760d08541051e 0x331211ec34b0f55 0x2eac2f244018db6)) (q (w 0x2a5c3a7859b12ea 0x218a5d5c66d06ea 0x5bc0ae40cb8196 0x218e1778b7482bb) (w 0x319e0a680251201 0x31a645180251125 0x275c331c2f10cc5 0x141414b49d78292)))) (q (q (q (w 0x36fa636cdc1052f 0x353a63ac3ef098a 0x34c324882d1156 0x36f422a84711232) (w 0x22f414786251906 0x2f3446a82e505e2 0x31d421c80f9109e 0x390c45142e585ca)) (q (w 0xda60ab836898eb 0x2c4263bc3fd013d 0x36f263cc5790b6e 0x14f4283850309a2) (w 0x2c3417280f90a76 0x136441642e58c96 0x27f46e0872b0a7a 0x23541478de70e7e))) (q (q (w 0x192c4eb82eb01f2 0x141c2818dbd1232 0x26fa63dc909131e 0x26b44c74c8582de) (w 0x142c63d884e935b 0x28b24d6c45d135a 0x2c3417280f918da 0xb9632589ad1212)) (q (w 0x19c405827d1909 0x24e469786e3079a 0x1cac398895d0eda 0xfd441688ab017a) (w 0x37046de853d09b2 0xbc445e828f18ea 0x252c17588d50696 0x141474746e385ca))))) (q (q (q (q (w 0x1b8e0bd8c810dc6 0x37046de84d10a79 0x32043718909052e 0xf2a371c98f02f6) (w 0x11fc1d6843f01f6 0x1e0c59486430892 0x22f448c8a8f0e8a 0xb944a5835b05e2)) (q (w 0xbac46a86e3109e 0x40468849ad9656 0x66e48489310336 0x1b8422585851339) (w 0x72c4ca860f0336 0x26b44848a731272 0x1d0c4fe87210f5a 0x146448c8a8f0e7e))) (q (q (w 0xb944a5835b18ea 0x235414786e3109e 0x2cac17888bd05d6 0x2a420cdc5190f22) (w 0xb962a388870b6e 0x1b8e1e283f51a41 0x33aa3c8ca3919b1 0xb845ca499d89aa)) (q (w 0x132425442e18532 0x5ec0824115822a 0x196c50b825c8953 0x1d1c3ab81ec84bb) (w 0x26b6242891883db 0x251a03ac0750fa5 0x249a3e9c19b0906 0x8ba3e9c7d30902)))) (q (q (q (w 0x18c4964a738726 0x19fc28686c2925b 0x2e560718d66961b 0xa242f242e185c2) (w 0x350c2e881850886 0x262456e85b50ada 0x183c0d581b11a6a 0x21cc56c874b1682)) (q (w 0x2dd40cd82b116f2 0x1f4c5fb890905da 0xb8617088d48563 0x2364185828d0b21) (w 0x196c3e887471722 0x1f4c48485d18c76 0x1b546cc4add85da 0x252c24285c1124e))) (q (q (w 0xa343a78ae70b62 0xc2c4e18d4f129e 0x304c0358d5917a6 0xb8431d888515ba) (w 0x20b45bc87d317ee 0x213c158894705da 0xa6c6f182189387 0x350c03081b11af2)) (q (w 0x1f4c48488851386 0x187458e49c385da 0x235256ecd4308a6 0x32b43c64b79972a) (w 0x344210ec21d1912 0x36f43c68455005e 0xf341e484290776 0xe7c69188e9125a)))))) (q (q (q (q (q (w 0x1f4c484862f0b4e 0x30cc45185871272 0x1214493492d9232 0x2b044398183128e) (w 0x202c3a7894f0616 0x2bac162827d12ba 0x1f4c48481690692 0x2e5609389c31146)) (q (w 0x21c44a3892d0ba1 0x213c5ca81cb1272 0x228c3e989091a86 0x2de409389191386) (w 0x266c1fc82be8ba3 0x27c022878d0d8e 0x202c13984451b16 0x253c0ae83790616))) (q (q (w 0x24b42428a19124e 0x3e407d82f1128e 0x24245fb88a30ba2 0x5a448c87d31386) (w 0x2de46a1884f0692 0xe8466c415d824e 0x26221fccd4301f6 0x27222e8c455098a)) (q (w 0x31fa4cdc4d101b2 0x10ec6838aab1386 0x3642378633110a 0x2e5648c89890c3a) (w 0x24642a980d902b9 0x66c4a382ed125a 0xfe45a58927172a 0x154e4938b9505c6)))) (q (q (q (w 0x251c31e849d1295 0x98c145449d8336 0xea42da85e7172b 0x1b144b3836708e6) (w 0x1b5428385c70cc2 0x66c4a3892d093a 0x17a224ec42d109e 0x19843628367172a)) (q (w 0x10b436a85070b8e 0x36424e815c86cf 0x17444cd8dbd0c66 0xfe417689d905c6) (w 0x249c2a984d5105a 0xb0c1b343f99232 0x52c2e8899b1b7a 0x341c2898b3c86cf))) (q (q (w 0xa645bc80e915ce 0x18cc442836711aa 0x154c26a80d90d02 0x12a21b3c3f9124e) (w 0x18cc06c817b15ba 0x213a24ec3f9124e 0x8721b3c49d06ce 0xfe61fc821d81b2)) (q (w 0xd4428e86ab1231 0x252c1fc81831016 0x251c451892d06ce 0x127442789270336) (w 0xd9c4e1891886cf 0x364493855309aa 0x8765db821c86cf 0xbc41fcc9ad128d))))) (q (q (q (q (w 0xfe210ec367043a 0x2b9c5a0835510e2 0xcf423981410c1e 0x3a45d78d0717fe) (w 0xb845bc829901c6 0xd9c31980d911aa 0xd9a170c21d01f2 0x9f45754355935a)) (q (w 0x24e40be81cb1016 0x2d2c0ae8871105a 0x3641a48355128e 0x87407c884f02ca) (w 0x57645182e10586 0x21cc707814114ed 0xac431980d91c26 0xd544a389191696))) (q (q (w 0x3dc17082c302ba 0x87406c888501f2 0x15b4215849882bb 0x18cc3c383a116ea) (w 0x3e407283670a32 0x5d406c8d4301ee 0xd9c1fc821d02ba 0x114c0138d9282bb)) (q (w 0x364a10ec63301b2 0xd6c4b442b18c0e 0x24243e9891885c3 0x14720aec15d06ab) (w 0xd2431e865b142e 0x160c2a08cee86cf 0x5600a891087f3 0x10ae4568ccd1175)))) (q (q (q (w 0x9e4190859f18ad 0x127621f8c4888a7 0x9721e1c43d0785 0x1436a88b11b72) (w 0x22a445b81cd05ca 0x68c0ce84a50c76 0xb0c13688b51552 0x23dc445863b0ffa)) (q (w 0xe641e086010c0a 0x22bc2378471071e 0x22cc05087ff009a 0x10ac03588e91cca) (w 0x1f0422b80c70786 0x736456806300b2 0x9f453484d515dd 0x1ffc45787fd117a))) (q (q (w 0x1f044748e651116 0x1ac456806300b2 0x7360e684ab0856 0x16d212ec0d30209) (w 0x15e2128c25107fe 0xb962a18d23176a 0x1b5409a80b51631 0x7341cc83cc816b)) (q (w 0x22bc6e38483115a 0x22ec29485030a0e 0x236a1e1c8b110f6 0x338a1ffc8ad039a) (w 0x2bc445844a58daa 0x144e1dd8c588953 0x154e188829502b5 0xb221d3c3a708dd)))))))) (q (q (q (q (q (q (q (w 0xa1c19746ab963e 0xcbe20a8a90850f 0x206a438c4bf1761 0x2d1235cc6b903b6) (w 0x1aaa40dc7ed0eae 0x1fe422183cb075a 0x1d5c3a38781168a 0x2ba41a587ed0fd2)) (q (w 0x229c45f864909e2 0x21ec45883030856 0x52422e88af0cae 0x21ec24088b08857) (w 0x2e9a355c8af115a 0x2ba23c0c817138a 0x73445f481b9036 0x22b421587ff1036))) (q (q (w 0x5244cb86990902 0x22bc43d88b10cae 0x21ec58088b0839b 0x12043c04873915e) (w 0x229c40d87f90ffe 0x22c40a48873189e 0x73465488bf10f6 0x378c54e4781915e)) (q (w 0x371c184868b082a 0x4f44b0866d0796 0xda421e84cd0282 0x21dc23887e7117e) (w 0x1844334864b1112 0x2954181860b0c1e 0x2b6422e862501a6 0x1e04445806b0d56)))) (q (q (q (w 0x52443d88b110b2 0x4f60e68817115e 0x1d5c0e6c34b14fd 0x192c3f688a7117e) (w 0x189433286690c9e 0xc8c4578481115a 0x21ec4588149027a 0x192c40d88be8613)) (q (w 0x22b421589950ffe 0x195c4cb88af0902 0x4f418485810d32 0x4f60a4887b1162) (w 0x28843fc87ff16b1 0x4f445d8483115a 0x1ff445e88bf1102 0x22ba0a4c8b1115e))) (q (q (w 0x12ac271430995b6 0x25d4184888086d3 0x524732865b0f8e 0x18dc3fe88bd03d6) (w 0x2bc409e88bb117e 0x12a20a4c13d1176 0x216409e88bb181a 0x1b120a4c1491116)) (q (w 0x22c436a80b50786 0x4f445d85d515e2 0x2a2a184c1490b82 0x170461486d51446) (w 0x30c409e88bb0952 0x28da0a4c1490612 0x1752184c3ad1bd6 0x160622e842b827a))))) (q (q (q (q (w 0x175609e84a91175 0x7fc29a84ab07c1 0x20dc65d84e902f6 0x22ec4ff88bd15ae) (w 0x196a1f0c8af027a 0x1fa450a8d11076a 0x2e8c41b80d715ae 0x52445a863901ce)) (q (w 0x22b44ff88bd115e 0xed609e88bb0b02 0xffc25289830925 0x2d41e183ff915a) (w 0x22b409e88bb13fe 0xed445f80b58b02 0xf1a1dac5d50a32 0xf0e3c383a1087a))) (q (q (w 0x10f622b88590ac9 0x28ac59f83ff117d 0x26741e184ab1732 0x3a441b843d0f0e) (w 0x22bc0a480e71746 0x22b41da89ff117a 0x12a409e88bb0b02 0x22b20a4c13d1176)) (q (w 0x146405a43b595c2 0x2e6463040b58baa 0x22bc4ff84ff117a 0x5940bd817f106e) (w 0x22ec0a485d5114e 0xf0e05a88bf027a 0x25d416084e919ed 0x2ae41ba84ab0e9e)))) (q (q (q (w 0x229c1a585d50c7a 0x22ec05a88bf0292 0x14d21ffcb99027a 0x22c2ea849302c2) (w 0x1fe42228acb076a 0xffc0b4816f106e 0x205c09e88bb0baa 0x1d1c2fe88d8876b)) (q (w 0xc1c5c687ed08fe 0x29541d684e912da 0x18f421f8bbf03fe 0x2d445f8149114e) (w 0x22bc24189c5115a 0x49c2ea813d1176 0xf0c3fe88bd076a 0x239c42f87c0876b))) (q (q (w 0x161c73288b511d2 0x524453863d0cb6 0x4f445d888b0baa 0x175421f83e0827b) (w 0x25d40a488a70696 0x4f43e487c712c2 0x2d445f83b50856 0x4f60e582c4816b)) (q (w 0x15ca0a4c4d514b5 0x18e400a43b58e32 0x289200ac9171946 0x9042f343c38db6) (w 0x171c21686c507c3 0x131c26b8c250a0e 0x21ac70d85a5165a 0xf8435343ff8cf2)))))) (q (q (q (q (q (w 0xca46a543e18b56 0x149c1f0442b817a 0x11446828c250a52 0x21ac3338c290b82) (w 0x26a415443e18cf2 0x10f605e828f0636 0x124e26384d71849 0x30921f2c3e5153d)) (q (w 0x77a254c5030a0e 0x12cc48441df8a86 0x9424188fe8967 0x149e0b98374898f) (w 0x14a60a580e5155d 0x14a2180c3010465 0x7b4535458180e6 0x13441d341ed8dea))) (q (q (w 0x175634080b4874f 0x19a614c82e31a0d 0xa3c3708a730155 0x36e06d897c8157) (w 0x28ca1dfc66d077d 0xe7c6888959005e 0x28ac0218cd8805f 0x452021c43f1472)) (q (w 0x96472441158a0a 0xa3c31e89710596 0xca425f8a4684b3 0x2722215c42b0597) (w 0xb740f2468189a2 0x1a2e1fd85b485bb 0x2442355c32905b9 0x33623c0c63b0c72)))) (q (q (q (w 0x24521cec39d00c6 0x125c29e47c1876e 0x120c48547e98a76 0x207a3fec91b0ff3) (w 0x34623ffc8210906 0x16d240bcc250906 0x120c48048378442 0x8ec15648599222)) (q (w 0x8ac19e838a8477 0x207a439c63308e2 0x244243dc4b10972 0x27a4486488198ce) (w 0x2226263890e910b 0x1eea102c4b50409 0x120446244b585e6 0x377459183a49117))) (q (q (w 0x12e441986bb1032 0x1f0c3ab80b10962 0x1fb43f38b63055a 0x2ee411a81991072) (w 0x1a5c6b2855d134e 0x1b442e985c311ae 0x232404a85b7063a 0x233c05485430c46)) (q (w 0x12d444687bb1d12 0x1b7446a80b5118e 0x4b46dd40959d12 0x2541528698874b) (w 0x25674486d70f76 0x25225ac9ab002d 0x17e455d4095969a 0x66e0cd89268d33))))) (q (q (q (q (w 0x4723ddc14d1219 0x188471a411d82ee 0x1a9e26d86a6914f 0x10ea454c16b0ff5) (w 0x1a64154443b81a6 0x6844fe8af28d33 0x22be2558812915b 0x120447f48b1915a)) (q (w 0x22d624088929167 0x1b444948a211d39 0x263c45bc14d0fa6 0x201418188fd05d6) (w 0x59450648bb8886 0xc407381051086 0x5e45b28842917b 0x22f45c0875d02ca))) (q (q (w 0x208a45ec06710de 0x2445a7809d02fa 0x22f413980e71086 0x30844028067079a) (w 0x181445b8929128a 0x263c5ba8a4917b2 0x232404a88bb05d6 0x23f40a687d3063a)) (q (w 0x22de4648303121a 0x2ffc35c85d71785 0x16c4ee80e315a2 0x25417482a50c9a) (w 0x22dc44b886f1192 0x2d431380ec80b7 0x1934464805b01db 0x136403c8cc880b7)))) (q (q (q (w 0x4540bb800d1986 0x1364264800c80f3 0x1ae621f879085d3 0x3e450286051076) (w 0x19347218b2b01f6 0x16c518805b0dba 0x12ac2cd818880b7 0x1d443f08b571576)) (q (w 0x19b421f89fd0dea 0x10d46dd40f9863a 0xe6446241898852 0xf2c1db84811b76) (w 0x1045de4791879a 0x170c3bf841f040e 0x231456383991b76 0x1e4432683c50902))) (q (q (w 0x107e02d88c70312 0x217423984570ac9 0x23143128ac70202 0x1e4420f83c10902) (w 0x62402d88c70c9a 0x13340698cd08203 0x101429143c188aa 0x223415c8bb9059a)) (q (w 0xbcc3ab89750f32 0x1a3c3f087d70fbe 0x20645b581710972 0x4044458ac70782) (w 0x235c33684f10c82 0x1a1c326856710ae 0x2232080c8c700b6 0xbcc55f86f511a2))))))) (q (q (q (q (q (q (w 0x2c425c868f0fc2 0xf04238881916d6 0x232c3438497093e 0x1894080805b012a) (w 0x1b4446b866d158e 0x1792166c64d132a 0x2a4c0f183c1906e 0x1e440208207080b)) (q (w 0x14440c485c30efe 0x265436883d5059a 0x146404a864d158e 0x404463868700b6) (w 0x25602d88c71116 0x25604a8e9f11a9 0x33b447641019b12 0x36e06d8ceb0c32))) (q (q (w 0x21020c4cc4f0129 0x269c240820781ce 0x1b5c04a89b706aa 0x62431380b50c4a) (w 0x16a04ac10100b6 0x4043688095025e 0x390c240892880b7 0x175c1e540959236)) (q (w 0xb0c587834f0082 0x2a02080c54300b6 0xb3602d8189851e 0x181413680fb0d71) (w 0x281442f8b2b0dba 0x5ec02d82c30c9a 0x12044948de710a2 0x1f4c166873112ba)))) (q (q (q (w 0x2bdc05a891b029a 0x24ca166c05b012a 0xa3c4528231173a 0x197403c434f80b6) (w 0x370c71c8bd91592 0x180c3038623022a 0x379c4288a0502fe 0xc741a7873112ba)) (q (w 0x24a402d80b51236 0xb3405884cf0fc6 0x5343e9809515ee 0x218a03cc45d1236) (w 0x93c2da40958c4e 0xb360978928849f 0x1e44858625140a 0xd3e1a0855280f3))) (q (q (w 0xc74147864902b5 0x70c4ba8c7887ab 0x19b45ab84a10fae 0x193456c88fa883f) (w 0x1d5c293880088e7 0x2ba40e187ed15f6 0xc7436e88fd14a2 0x2b6402d84730696)) (q (w 0x11ce179898f0c9a 0x1e2001c6490005 0xbcc239849f830e 0x133e04a80b488e7) (w 0x229c484447388e6 0x210a239c473097a 0x11944118a8d15fe 0x38d4302841f097e))))) (q (q (q (q (w 0xc7402d828f0c9a 0x133c179818700f2 0x61e2398e43121a 0x66a25ec34902b5) (w 0x127a0c3c187114e 0x1814326831d083e 0x16c04a80b5051e 0x2dd431083550962)) (q (w 0x61c239845d05e6 0x49609287e0812b 0x23f20c3c31d16ae 0xd2c03c44738f76) (w 0x189c331449f80b6 0x127e524849e899f 0x2d2288caf70169 0x32dc2d04527899e))) (q (q (w 0x295c3d9821b04ea 0x12441f584090ed2 0x86e34683070d62 0x7b43f087ed16ae) (w 0x159c57280b5051e 0x127c16180a90c9a 0x190c04a88971242 0x292403c866d00b6)) (q (w 0x154e57280b48923 0x12463268491063a 0x12462488e9f0335 0x1fb45ab8bdb0435) (w 0x190c33681ed0fc2 0xc7414782c30152 0x181e52480788437 0x127c716819b0436)))) (q (q (q (w 0x1976248856700b6 0x225441a87471bcd 0x372418385050fda 0x320c29b843909d2) (w 0x12ac4e0817f17ca 0x1814449841f097e 0x2924502899500f2 0xc7432e8b2b0dba)) (q (w 0x16c3268657051e 0x2542488e2d0336 0x385c202441f8a22 0x170c21483b70efe) (w 0x83622a820c880b 0x27a248ca8b0d65 0x330469780670bb2 0x107a2ecc41f0c46))) (q (q (w 0x5e42ec88ff0902 0x82c1d085288cbb 0x198e1a5821a8a53 0x5e432e85d90a51) (w 0x2b942e986968bb3 0x150c311864d1a5e 0x174e20f80951982 0x17642e985291165)) (q (w 0x2cbc5a44529883e 0x174c4b9826c8ba7 0x25402d82c30c9a 0x922136c5430022) (w 0x2d2124c26d0746 0x206c303426d99aa 0x107c02d80951132 0x14a412488070bb3)))))) (q (q (q (q (q (w 0x14a628688568493 0x9242ec8443100d 0x188c2eb8d2e8bb3 0x9242ec841f1982) (w 0x269c10d88348493 0x1e41a58af7016a 0x16c2b3854314fa 0x175e343841f012a)) (q (w 0xd240b683330a21 0x192412485d7108a 0x1e2124c41f00b6 0x16c2b38a7d0cc6) (w 0x150c57b80b50d0e 0x2541248895121e 0xa3c0d0887c8493 0xd240b68af7016a))) (q (q (w 0x25444a8249083e 0x103c612451180b6 0x14a42e08b050bd2 0x1e413986d110ae) (w 0x1a1c2b3821b196e 0x25444a8249083e 0x16c14785111082 0x193424f8553063a)) (q (w 0x1bd425c887880f3 0x2c406982a9102a 0xb3c3f6421b863a 0x107c02d860715d2) (w 0x19342a9849f00f2 0x926343866280f3 0x169c6de877d0f95 0x33047448101082a)))) (q (q (q (w 0x25432686230a86 0x24c2080c079083e 0x2b94080840f9d3e 0x103a080c0790c9a) (w 0x1154017440f80f2 0xbc74f8354805f 0x1934080854315ca 0xbe207809500f2)) (q (w 0x83452a84051b79 0x127c051882d01a6 0x18942a3841f0586 0x16c147864d158e) (w 0xbc0ae80b50342 0x1e404a8e9f1146 0xbc03c8354805f 0x387c1c4402f9d3e))) (q (q (w 0x345ee405b85d2 0x2566ea88a280f3 0x317458883eb14ad 0x2f5c4b08bdb152e) (w 0x2ae43a7875112ea 0x19b416180a906ea 0xcf46c941018696 0x2082174c87501be)) (q (w 0x90c04044058646 0x2c4204bc09d012e 0x4c03c42438e82 0xa8e15184b480f3) (w 0x90e336824319cd 0x2a5c43e859b1b41 0xd24199440f863a 0x2d5c09882a88667))))) (q (q (q (q (w 0x107e191828f0526 0x99c11085b5198d 0x10fc6908a91146a 0x12d62628760893f) (w 0x316a288c4d50195 0x85c0d88d45044e 0x1ac177802f1b02 0x225c09f88a4844f)) (q (w 0x38c4003840a85df 0x321c307856515ca 0x102e474839f005e 0x164294c0490791) (w 0xe7c2058b890baf 0xcea2ecc89310aa 0x16742cf85230cde 0x5c425c83170d1e))) (q (q (w 0x205444e888f0436 0x1f8439c879901a6 0x2c418e82a90dea 0x225c25a800e8437) (w 0x1641e684210436 0x1cc44ae83b31712 0x226c058831d0552 0xc0c446828f005e)) (q (w 0x86e1d08e30801f 0x2d219dcd3d0169 0x69c5c543b39582 0x34c52a43938726) (w 0x12d647687868843 0x2252303c7871919 0x1976449864d8906 0x33da331c48318d1)))) (q (q (q (w 0x1a3644b817b0e92 0x227c34bc0e7023d 0x1a34274850b114a 0x225c0bd8e151146) (w 0x27e41dd80848d1b 0x2e2406c80590176 0xbd205dc39908de 0x2d23b0c1051742)) (q (w 0x2545c8477d9312 0x17e46a74791902a 0x1d444b0868f0f67 0x1ece3d98a828f77) (w 0xc7406ec0dd0169 0x133a3efc687012a 0x338436046d38da6 0x5b425e47e38b92))) (q (q (w 0x34d43078ae4906f 0x20ee4e980b50c4a 0x115c2b283ef0799 0x189442a8d3508de) (w 0x22641cc800f0732 0x20ec44a845d0bb2 0x120444a400f9146 0x34606880b49077)) (q (w 0x3e44a800f1169 0x1f845ab8c731149 0xdec12a87290dea 0x5c4377875106ea) (w 0xdc40a88990972 0x1f7c5c480d30bb2 0x120444989d50c4a 0x2c4451889d111e))))))))) (q (q (q (q (q (q (q (q (w 0x312c3a74037912a 0x34745868dc884ab 0xa7614e80b48e53 0x265c2ec8caf158d) (w 0x120444980b50cae 0x269c66688a48bb3 0x20d42ec84811126 0xee42148e168bb3)) (q (w 0x83406587731b92 0x12ac01b800f19d6 0x224c31284b9102a 0x2b12065c8a30962) (w 0x22c1ec8c8d06ca 0x205445188950bb2 0xd960b987f702e2 0x8323b9c8b51129))) (q (q (w 0x1f7e6e487730c4a 0x3c0b8881506ca 0x124468e4365806e 0x12462e386d10852) (w 0x265c082821d1919 0x12444524857816a 0x223442b831d1572 0x195c42a89f501ce)) (q (w 0x20ec44981270296 0x22542ec800f0fbe 0xd9406588a3006e 0x1a5c12a8a7e806f) (w 0x225432288a50e66 0x133a12ac02f1136 0x2d412a864b0da2 0x223212ac8950bb2)))) (q (q (q (w 0x1ca419f836307aa 0x224a1b1c64b0da2 0x261c44684810606 0xa941b188a50e66) (w 0x205444a85d904aa 0x32c1b28037012a 0x1002007c8a3001e 0xde18580950b56)) (q (w 0x2e84065c0d7074d 0xdc40a8b91111a 0x9448140379126 0x6ac05a42559282) (w 0xbc617880b48357 0x2d215ec2bd0169 0x36405a42bb8576 0xafe15f80b481b3))) (q (q (w 0x2d215bc2b70169 0x33405a40c5818a 0x35606a80b4819b 0x2d2159c2b30169) (w 0x189c05a40df81be 0xd9631680b486c7 0x2d21d3c6330169 0xbb405a43d58c62)) (q (w 0x6c60d880b485db 0x2d2171c2e30169 0xa9419c42998532 0xa6e14d80b48673) (w 0x2d2195c32b0169 0x6cc05a432d865a 0x6e60dc80b48367 0x6ea17ac2a505e9))))) (q (q (q (q (w 0xcd405a41bb854a 0x124655080b4866b 0x2d2267c6ed0169 0x2cc405a43318662) (w 0x189e3e280b48bb3 0x2d2316caab0169 0x299405a463195ce 0x1a5e58e80b48c67)) (q (w 0x2d2376cb430169 0x2cdc05a4729966a 0x1f165e380b48e67 0x2d23efca770169) (w 0x2fdc05a46c78d8e 0x215e5aa80b49077 0x2d242ecc230169 0x2e6c05a486392fe))) (q (q (w 0x21e664480b490eb 0x2d2445cd030169 0x336c05a415182a2 0x1d363a680b49133) (w 0x2d2453cd790169 0x15fc05a48b399e6 0x44e08980b48aff 0x2d245acc3d0169)) (q (w 0x311c05a474b8e96 0x22ee60280b4916f 0x2d238cc7190169 0x372c05a48bd927e) (w 0x233e4e380b4917f 0x2d246dcded0169 0x2fc405a40c98192 0x16ce15285b291ef)))) (q (q (q (w 0x2d2496c2a51d05 0x15d405a41218242 0xc4e18980b48aeb 0x28ca49fc94d0169) (w 0x1a4405a4945854a 0x126624c80b48d23 0x2d22c8c5910169 0x279405a422b8456)) (q (w 0x2566152895a929b 0x2d22e8c5d10169 0xac405a415d82ba 0x87610e80b48563) (w 0x2d21dac3b50169 0x5405a46698cd2 0x15be2b780b4802b 0x2d222dc45b0169))) (q (q (w 0xa9408e487390e6 0x256e4cd80b4823b 0x2d20efc1df0169 0x2f1405a42e985d2) (w 0x89e11380b492cf 0x2d2152c2a50ec1 0xbc48040b58da6 0x57c13746d3920e)) (q (w 0x1d861478c9884df 0x20fa08dc5430235 0x21024b4c025029a 0x1a24b6c83f029a) (w 0x66415b49738ea2 0xa6c19582be92fb 0x2f419489fa8657 0x164e2f6859292ff)))))) (q (q (q (q (q (w 0x261e4fe89610d31 0xa3c54b854d10f9 0x21f618e866d0696 0xe841c3c011070d) (w 0x266e45589e69313 0x26a632d86ef0f91 0x278a4d5c2f11655 0x31cc40f890b1c9a)) (q (w 0x390c44981cb1d1a 0x1bea4d6c9070e16 0x26b447f46fb925a 0x26ac4838e430df6) (w 0x5343e949ad920e 0x180430882bc8fa7 0x270e3ff882a9383 0xf441ec84e71905))) (q (q (w 0xa3c18d815a938f 0x244431f815a9393 0x56e1a5828f005e 0x110c10583a1147d) (w 0x56c0b989d39006 0x1894639891b0076 0x2b7c205415b91f6 0x5940b8882101a6)) (q (w 0x1ac708440b90d6 0x2254568843705e6 0x244439e81c30396 0x246a205c40b005e) (w 0xa3c312840b18e6 0x313c463440b91f6 0xbc4888585003a 0xc74639891b112a)))) (q (q (q (w 0x7632f86d71232 0x1a3c55d83eb0b41 0x72c5284437863a 0x16845a688c68b43) (w 0x2464486801d121e 0x31cc36b86dd1236 0x225432f802f1222 0x197e4d38206803b)) (q (w 0x275644a85a1118e 0x225412480e7118d 0x27564ea89a71082 0x149a4ecc623027d) (w 0x1b1a4f2c2f11382 0x24624fac10502f6 0xc6c18e88210d4e 0x166c71b86a78616))) (q (q (w 0x231c36e879f045e 0x244459582eb05e2 0x390c44a801b005e 0x30941f98cc88037) (w 0x320c5f28b4b0a0a 0x1b640bf84db0a6e 0x2c5442043f39426 0x2b5419f891b13a2)) (q (w 0x1cc44ae876d13c6 0x191c36c828f0e56 0x27e601789110396 0x20844fc81b913c9) (w 0x284c47d88c707e6 0x390c44a8b9f0db2 0x1f921f9c01b121e 0x29ac47d83a90332))))) (q (q (q (q (w 0x1cfc4fe89610ec2 0x191c00d890f131a 0x244472188950396 0xfcc48c8323005e) (w 0xbc44fa86ec8db3 0x2d9c25049e5800e 0x274469449f5860e 0x5fc36e89f513f7)) (q (w 0x1b643a388210fda 0x191c0e5828f131a 0x22540178911118e 0x243c4f2831d1c86) (w 0x28c41f989190036 0x12844ec891a8037 0xa3c4fc8919097e 0x2cac17588c70396))) (q (q (w 0x208418d802f1222 0x28c446343f391f6 0x23ec1f9890f0156 0x2c406780d70ade) (w 0x244472188950036 0x6e0318007005e 0x29e2067c31b1041 0x1e9400fc1f7003e)) (q (w 0x38dc39b822f0e42 0x72c3cf859b0d4e 0x15cc46341f78b0a 0x225408786dd03ee) (w 0x243c00d802f1222 0x245c4d589171c86 0x17e408385928037 0x2d82083c34b0f56)))) (q (q (q (w 0x128439e8a5f0956 0xc744fd834b0cda 0xbc414786fb1232 0x15446381cb131e) (w 0x2254311802f1222 0x7de0e5823c821f 0x245c00d86dd021d 0x15fc30a84ce8037)) (q (w 0x245c721801a821f 0x5cc57d88028037 0xa3c528840f0386 0x19b41a5801b121a) (w 0x245c08789170c46 0x43c3068664821f 0x43e48b82f30c46 0x154c0c3c4b1030d))) (q (q (w 0x6c4868ad911f6 0x29341bb423d922e 0x200c22d8173080a 0xdde13982890502) (w 0x18041bb845d044d 0xbcc1a5810f047a 0x43e00d890d122e 0x1f5c51f897512bd)) (q (w 0x23ec49f88a716ae 0x1804179890d021e 0x245c00d823d0c22 0x21dc25888fa821f) (w 0x183c300890d021e 0x56a087c01b047a 0x2434087831d030e 0x245c56889170036))))))) (q (q (q (q (q (q (w 0x56e654891a821f 0x43e48b82f3021e 0x43c48c8d9d122d 0x32a432f891a821f) (w 0x2f2407680391232 0x193c179801b121a 0x43e48b810f118e 0x24345a286f10e9d)) (q (w 0x22540e5863f0036 0x245c0178911021e 0x8f61788d9a844f 0x200c0be88211346) (w 0x13d448b835b044e 0x231a113c01b121a 0x89e48b8227015e 0x243c463834908cd))) (q (q (w 0x244469489d700aa 0xe40878895005e 0x246c365867913a2 0x15648b8919044e) (w 0x2af2113cc73122d 0xd242938377863a 0xbc48886470396 0x1b44325810f112a)) (q (w 0x273c46343f3922e 0x1540b2891707e6 0x15408789d487e7 0x6c48683f31236) (w 0x116e48b864f0aa6 0x3a04401817d0809 0x257c3f68757168a 0x31ac22d88c70396)))) (q (q (q (w 0x52c02a83f31236 0x243448b802f1222 0x59408788950036 0x56a1f9c20700ab) (w 0x12e420281651572 0x20841f988c7122e 0x243402a884102ea 0x102c487415b8036)) (q (w 0x56c1788e370e06 0x231c034875113fa 0x243448b840507e6 0x9f40ba88210036) (w 0x43c44a81791006 0x34a20adc0551082 0x246c4e8890f0d96 0xa3c13e873d01fa))) (q (q (w 0xbc48881cb0636 0xbac17888c707e7 0x59400d890d122e 0x5e440181751042) (w 0x154420810f112a 0x245a205c15b1232 0x116e0ad8919047a 0x116c1f98bfb118d)) (q (w 0x200c0ad89190816 0x21040ba81791042 0x243448b816500aa 0x15608788950036) (w 0x178a0adc0af122d 0x246a1f9cab70482 0x112a205c039044e 0xa3c3708a790046))))) (q (q (q (q (w 0x243c496801c8897 0x1e8439087ad0896 0x278c39f874313fa 0x56c46381cb0816) (w 0x225448b802f1222 0x245a01cc039021e 0xd04129415b939e 0x1cc44ae8a1f14ea)) (q (w 0x72c3cf8e370b3e 0x56c463840b8c8e 0x245c0178911121e 0x275448d831d112a) (w 0x6c48680391232 0x274400e415b821e 0x243401c891913aa 0x43c0ad86230036))) (q (q (w 0x366c48c401d922e 0xe648b801d05e2 0x1d620adc6d10a4d 0xa3414c88c70c8e) (w 0x192c0ad445b912a 0x257c0e5839682b7 0x15cc51f88c706a2 0xe411388791236)) (q (w 0x6c486802f1222 0xbc402a810f112a 0x6e48b801d06c6 0x344200ec1b9147d) (w 0x1e4a01cc0d90562 0x34442b285290372 0x21ac01c839f11d2 0x24d44a9403981b2)))) (q (q (q (w 0x274022879280ab 0x10140be80c917a2 0x110c03380551232 0x6c139827d1006) (w 0x156185803907aa 0x1e4c04ec29d0575 0x2444473885f0ade 0x1d4c50a865b0b0e)) (q (w 0x195c00a837912a6 0x32600d803907aa 0x19c087c0d10209 0x5ac0b488031042) (w 0xd24463422782ca 0x89c18583b50192 0x34420289188193 0x222c2bf86150aea))) (q (q (w 0x15406443978616 0x28fa02ac397112a 0xe5e02a80c981aa 0xc2c1cb801d056d) (w 0x52c064401d80aa 0x3260bc88b680ab 0x1ccc0a58121147d 0x3ba02ac1b300aa)) (q (w 0x852090c56f1166 0x185402a8121008e 0x254a02ac1b30afe 0x28642c3891110be) (w 0x362c48641218036 0xdd4401827302da 0xd24090886106e6 0x1c022803f147e)))))) (q (q (q (q (q (w 0x9f406488028243 0x21e2064c055112a 0xe5e3a7837b02ca 0x257422d811b1221) (w 0x1e4c07780c9072e 0x231c090856f057a 0xe400e8055112a 0x15bc15e829d07aa)) (q (w 0xe41ea88c70242 0x32602a8895003a 0xd24090c22706e9 0x7406481b9147e) (w 0x24621cbc3b5118e 0x14042db83c30202 0x10fc48d83df1622 0x7bc11389531abe))) (q (q (w 0xe5c3a78a1912ea 0x70c0e281cb1222 0x5416482c50bf2 0x7400d80390cae) (w 0x28fc1a48055112a 0xed446380c90372 0x25743a78120802b 0x6e451f8349002a)) (q (w 0x741da88c70192 0xf442178096802b 0x1d1c09e872e803b 0x196a01cc34b0fa2) (w 0x344202ac6570ece 0xc7427140c981a6 0x40644a88a50cc6 0x23a400885651185)))) (q (q (q (w 0xfc420680788243 0xe7c317855b0792 0x442b284550c32 0xe22090c12111d2) (w 0x6e61e683c500b2 0x16ca113c39f0bad 0xe341e484e500d6 0x10fc113838907ba)) (q (w 0x21940d681b907de 0x23a409085d90192 0x3261cf862f0022 0x1e2090c4d31109) (w 0x2bb203cc45708aa 0x183461341b98eae 0x282436042278a1e 0x1a6c73e8632872f))) (q (q (w 0xf162e585e4873f 0xf7e33c86bd1c19 0x225c00784851141 0x10fc0ff43f1912a) (w 0x216064808483ff 0x35c0298089012d 0x2154341818301a6 0x82a029c42f07a2)) (q (w 0x60c217801d186a 0x22343c88834803b 0x72044cba1191a 0x94044401d80ce) (w 0x30243474089912a 0xb4c4fb831b0202 0x22402e810505ae 0x20d42558791111a))))) (q (q (q (q (w 0x106c20e808b0a6a 0x25840128815003a 0x18ec331865b0f92 0x60c029842f112a) (w 0x141c0568834803b 0x7426a81490256 0x196c3e389750306 0x10bc44a863b0cc6)) (q (w 0x14e36a8d0e803b 0x138c26084af1635 0x9ec19f8053114a 0x2540b7806906ea) (w 0x2054201888f113a 0x196c3e88757004a 0x1fdc44a863b0cc6 0x5dc685401d803a))) (q (q (w 0x19b459d88350a12 0x1a43f988a480d3 0x1f1c4ba801d09aa 0x2254331863b0cb6) (w 0xc744fb83b2803b 0x70c1ba8d010616 0x1d5c3a3835102d6 0x2143f688350af6)) (q (w 0x1a428484190826 0x5fc3f988a51a16 0x135400e88950cc6 0x34045d0888c80d3) (w 0x15ec3a38ac50386 0x229456b80850fda 0x20d420c841b0826 0x60409585350fe6)))) (q (q (q (w 0x198c03487f7085e 0x1a626a801d112a 0x2ea41a882731755 0x5ec41a40898c76) (w 0x25e33181650112 0x142441a81690111 0x229404a80970a6a 0x94331842d0fe6)) (q (w 0x25e0348815112a 0x20d404780e703c5 0x22942928b3f1876 0x2544c18a370082) (w 0xedc3e089bb0efe 0x225433180250192 0x10b404b84ab00d2 0x7600e80850b86))) (q (q (w 0xa94126806712b1 0x128c2e88143028a 0x5fc29a86070a2e 0x10fc4ce80d30382) (w 0x1d2444a80250cae 0x222034c6ad003a 0x22543318169087e 0x4a441a4085902a)) (q (w 0x22540128095010a 0x2ec346408980d2 0x1d2428c80891b92 0x2540428835003a) (w 0x10fc0348895004a 0x34c05d803680d3 0x140c41a8dc90d02 0x1a445284a50a16)))))))) (q (q (q (q (q (q (w 0x27ac00e874908ba 0x44c0398c14803b 0x1a627a8356806f 0x338a00ec01d1129) (w 0x1ce00e88a10dba 0x1d24216817b0a75 0x7445086dd00e6 0x2261a489c8810b)) (q (w 0x21e56b8351010d 0x2d417583331119 0xbc44d88950c8a 0x2284312836d0c96) (w 0x225404388a5003a 0x205404a88a302d2 0x20d403984d309aa 0x171c42d4073810a))) (q (q (w 0x1b2c42a864b04e2 0x225c007825f0c4a 0x21600e88a100e6 0x7445080af001d) (w 0xcea047c073112e 0x223408f86d71392 0x19140b88085011e 0x3c017889b112a)) (q (w 0x744508073112e 0x1adc3078ace810b 0x3c0428815011f 0x744508073112e) (w 0x2160b889c880e7 0x25e70a80ff1a65 0x205419d8085112e 0x193c08f888d011e)))) (q (q (q (w 0x1adc639898f0c1e 0x225432286250dae 0x74450802f1136 0x2be5368cba815b) (w 0x13a444a88a5023e 0x223405688a300e6 0x22845e6833b1616 0x2eec7194073803a)) (q (w 0x297c3f681d10e8e 0x47c18e828f060e 0x1b7403940b5911a 0x2284056800f112e) (w 0x193c076401d803a 0x2b636b886c80e7 0x313c44a80b505e1 0x3c33688971656))) (q (q (w 0x223c31180ad1146 0x1972056c6ad0a8e 0x2ee45080b5803a 0x3b61a889a11ab9) (w 0x1dca056c0ad0175 0x276445040bb803a 0x2ec44b88950906 0x7444980ad114a)) (q (w 0xbc32688a0815b 0x2b444d801d1126 0x166420483b0815b 0x276444b41019832) (w 0x64c05a88a1001e 0x337c41a412b803a 0x225c09588a509fe 0x64c05a88a1001e))))) (q (q (q (q (w 0x7405684e9112a 0x2b65a787d2801f 0x38ca05ac5f91ae9 0x12843f080b703a2) (w 0xa3c07c8b571a96 0x223408f8997063a 0x2cac36e8d290c9e 0x188c44d813f05de)) (q (w 0x1f4c24188a1005e 0x151c00e8893111e 0x2ec44b800f0956 0x16fc01e400f912a) (w 0x1aa205bc7630f6a 0x2ee33585f5193e 0xbc36e8983093d 0x22840c9800f1b92))) (q (q (w 0x7444988950906 0x10cc36e853c801f 0x5fc24188a109b2 0x47e00e8893112a) (w 0x3c26486dd031d 0x224c24188a1023e 0x22547488895003a 0x2292007c01d1126)) (q (w 0x2a3407c8835093a 0x1b7404a833b0ec2 0x5341f884831142 0x205400e88930fa6) (w 0x2f44d54095801e 0xfc424188a1012a 0x205400e8893029a 0x28c4446400f801e)))) (q (q (q (w 0xfc424188a1001e 0x3e00e8893029a 0x17f42fb82cb0e55 0x76561877b08d6) (w 0x280a007c00f1129 0xbc6e2409589ae 0x385430f40f991c6 0x4ae2088e94823f)) (q (w 0x10c209fc17b1c29 0x52633480d9067a 0x22632481690111 0x1a3a0c0c353151d) (w 0xd2c2de4193936a 0x21ec259882c83a3 0x242c0a6891a849b 0x231424188c684bf))) (q (q (w 0x47611a811c84e3 0x21ac34f839f0925 0xa9632b801a846b 0xb2e33c86cf0d41) (w 0x129200ec0bd0039 0x134c169cb330952 0xc2c1ed837485af 0x33b444042ef8696)) (q (w 0xe3c61283f9067b 0xad42cd860b0cf6 0xbbc20085cf0d4a 0xc94671816509d2) (w 0x18ac269890f139a 0x246c32b8ca30db6 0xad606488c705ae 0x1b6c1e184190a75)))))) (q (q (q (q (q (w 0x320a16bc493085a 0x2d7c61243258db6 0x129c309867b064a 0xb5e36d862905ae) (w 0x16dc05e8709150d 0x1d3c1e1823512ea 0x5ec42083511aba 0x134c297882111f6)) (q (w 0xffc393891b0282 0xc2c15289170db6 0x289a11ac2d702ca 0x1d3c4ba86b10b6e) (w 0xb5c0b2830b1aba 0x129c335891b06a2 0x1b6c1ff8727046a 0x210211ac2a5122e))) (q (q (w 0x8d616b823502f6 0xb5e00a82e3118d 0x1b6c0918d2b0925 0x161c19e4325846a) (w 0x5a42f582730fb6 0x6bc00783251082 0x182c3098821085a 0x48c59684db0926)) (q (w 0xffc2d2891b046a 0x48e15289170db6 0x245c6d48e8d1041 0x22020d7c2a504e6) (w 0x243c0d785830e0e 0xf4415289170246 0x22020d7c45d085a 0x8d62c185e90b86)))) (q (q (q (w 0xc9636d81af1cb9 0x19cc01e83911839 0x16dc2cd86b107f2 0x22042a085e90bd6) (w 0x1f1c50f8975064a 0xd440d782350cb6 0x245c36d88dd1226 0x100c091890f054a)) (q (w 0x10545df403d885a 0x6be21686db0bc2 0x166c2a7838f1939 0x196c3e487a1035e) (w 0xa9448b8123121e 0x70c4e588c6835f 0x170c2bd891b1436 0x15044408451076e))) (q (q (w 0x1d1c0d785fb0a7e 0x48c487865b0fa2 0x258a0d7c2a5122e 0x395416c80e9077a) (w 0x246c463800f0ca6 0x35744a78861067e 0x10fc36d831b0aae 0x200c0b28e8d1042)) (q (w 0x8d60bd88410306 0xb6644087810e25 0xc2c64e82ed1131 0x1c9c2b78d5d00aa) (w 0x8d41b283e11236 0x1b6c0b2817b1082 0x1f2416c885f0ea2 0x15600d8123121e))))) (q (q (q (w 0x2c9469084130925 0x15470a8ccb139a 0x15609186db087e 0xd943e887570469) (w 0x16ac1f082cb05b2 0x6c2498c25120a 0x73c091890f0db6 0xd9c0d7800e846b)) (q (w 0x220446388030b06 0x114431a86530cc2 0x210411a8c0f0a0e 0x48c48786db1892) (w 0xdfa0d7c43f0036 0x1df427480b10636 0x23ec0908ce31a4a 0x21041a8803d02d2))) (q (q (w 0x208436d85191a56 0x6bc393891b1d1a 0x195444042358036 0xbbc5c388c70b06) (w 0x5ec274830b1082 0x241429986a502ca 0x182c30782350926 0x48c48786db0c02)) (w 0x6c0d7891b087e 0x597 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,421967749017621098016838501415330152333316),(1,1950106471098654758),(2,1823994134176776196),(6,119860593524869),(7,1376296),(8,163),(9,119860593524871),(10,125906430115892),(11,119860593524883),(12,702641815212294172),(13,983126),(14,37782326446710080015867933),(15,59156649663194098976360092661241380869),(18,139102516093015),(21,139649050722388),(23,2040039),(27,5172527005074839474195088094044212),(28,7646782890897227684038414445150249),(29,572010483016966175),(30,626465669593279810535422599199),(33,9445768917363610673312),(40,1860051520981450790),(41,140202833731774),(42,228715398963286),(45,68010231742054406217244806),(47,207266465112102),(52,14093884494344469569567),(54,2048751176628746425861783922286597),(57,16711606324),(58,779210707002597512),(59,7563957791726800871560),(60,117112150016204),(61,8117504253867792375965),(66,4353868484647861002269),(67,4686035992508430024735),(68,391843407708020765),(71,139104932765853),(74,1153060607928934588),(75,9335174021313602404537),(77,4219246330294658346999938901147780),(78,9002857885865209913396),(81,3578947602616963858461),(82,2150170652589545835751205056823317),(84,1491011),(85,31133566480215799031472148),(86,572004987136368669),(87,38388006882169101574660149),(90,15385147575053326917677),(91,65139433208095542119279471879978074158),(92,9482761497894420971616),(93,7221164290312465483973489165377604),(98,10000425012),(100,1876181),(101,123709353992325),(102,117107988783156),(103,85767678828597),(104,10537312308),(106,10000310324),(108,14295408692),(109,9076897089582066278533),(110,117108525670452),(111,117107988668468),(117,114362498449553),(118,38387896309794898530533407),(121,67),(122,1711489367120257146),(124,981897982155620454),(126,30528955852337957577236509),(128,4259615215970068839720583721061500540550496300),(129,1148538315798208669),(131,4685968447862754172966),(133,1445725305213214751),(135,828750302903599156),(137,77075551877505264414498868),(138,9224385467181551575197),(141,1099005318040682629),(142,5111724359634686218524970929528877),(143,1139547060267384952),(144,1139532216054784096),(145,139103590686806),(146,209465488367669),(148,1013430326977495199),(149,1108012517094465743),(150,1013430876330262687),(151,17046683745),(153,36573843384974869593858077),(154,1153045213960839328),(158,1396172513494884393),(159,139103322153119),(163,12986944728738600452125),(164,990909028292116532),(166,16979255381),(168,9482765981703577468980),(169,1387137825643929620),(170,7674638255618497020040),(173,17114800180),(174,16912449588),(192,11437373171306787676191),(195,4686035998007666073653),(196,1387177408398270484),(197,1945624866401779772),(198,123706132201605),(199,140752589652125),(201,940908182191144301352672788501),(202,4686017995155303751733),(203,11806510729607952916528),(205,138555176222816),(212,139103724937380),(213,95119098552372),(214,134154714497157),(215,140204712927318),(216,92919806599220),(217,125905424130100),(219,136354475966550),(220,1950127360879861777),(221,774711505958502453),(222,1026915284316102788),(223,959382732261097605),(224,123709353918621),(227,17614360255194815450199064448174727207),(228,314473646274736963223181254703),(230,11806488217657130016797),(231,140204712927451),(232,933445177628180501812058972213),(239,127008962355252),(240,1008893187614048289),(241,819750800968704134),(242,1711437685778645052),(243,1035923583082487942),(244,1035927981732978822),(246,130870573684141169553350697),(249,5213203264276220065956782671282351),(251,38387896273771601955577897),(255,1013431976244543645),(257,108203214755541699262930991),(258,2576175538225075449395465035399212),(259,12281626654),(261,13960249489),(262,1098998719897116820),(269,1035945021411475589),(270,959367884894674996),(271,1144040762948034725),(273,1878069771338743861),(275,9408911459111648346271),(276,1013431426018992285),(277,120960574447668),(278,623997043697225916068012851396),(279,93393320049403090404974596),(280,11363649245956354228265),(281,102266259734690),(282,1139534414877417558),(284,14020966716627682312237),(285,11363685274753373151252),(286,16980582452),(288,105016045478050),(289,572025879535214645),(292,4686036000754431860777),(294,1135023664799686749),(295,1135037413527748797),(296,138554371768461),(297,886396201694690895436865437737),(298,558512881428783188),(300,421970241705590395131748130253268385415172),(302,959367886438375560),(303,139654957006974),(306,515045321926098099812703469702),(310,1121499673254854708),(311,113262516625542),(312,116560447348790),(319,614073270037951501975567982621),(323,102266460979345),(328,1387141674538803220),(329,4686035974915774218269),(331,9445746396066267529375),(332,12282388532),(333,12550823988),(334,12013690932),(335,77078356151936474907369655),(336,75566940623001156706558099),(337,74357940935334443680751763),(338,2039894),(343,11437512807084491972649),(344,950360687451996212),(345,103916265185332),(346,9335065928323394642006),(347,846777896022474804),(348,1441176622521909277),(349,9002857885867223187508),(350,9002839868169239298100),(351,9002857882567748780084),(352,14093884498194169839678),(354,170428463505446),(357,139104798646358),(358,17047486590),(359,1950106471568433205),(361,9408979012007419879510),(362,954848891298807869),(363,125899853185076),(364,1693492563548250213),(366,38388007003783337031303228),(368,115463853326544816277217311),(369,12416639028),(370,6004202381119832546857546093559849),(372,9003002016998620176436),(374,12416524340),(376,16711622708),(378,1116994424628641845),(379,124825944748209705161515046),(380,38387859353233814460817437),(381,140204176105638),(382,208915598762037),(384,1130507421997170850),(385,16711852215),(386,131407076262084),(387,1720444885033271351),(388,487326889838380780637105751284340619010149),(393,1153060607593242676),(395,1711436584052023325),(405,9002853371271070253108),(406,139100906020916),(407,77380550641284494938177735),(408,851275997957562420),(409,4612217473423544418335),(410,139100905775156),(411,9408978992213727133853),(412,851282595698409525),(413,17181909044),(423,563014828567224352),(426,16913170556),(428,36574359943347429045411857),(430,9371981942711529709673),(431,120960574849181),(433,16712114228),(434,16980549684),(435,4464580470438279503889),(436,8154032906459895627836),(437,4686036011203483729982),(443,37783285573811974187565088),(446,140204712960220),(448,7748194942240954539450896461873196),(450,93394205601241306692567093),(451,108311694327940),(452,896305396087570564),(453,950348591616016516),(454,124804368744580),(457,257522057164249040121491521541),(458,1459226208289464324),(459,633902378359595186575514108066),(462,15101173893),(463,626468994656157425334517776436),(466,557139516642199178836859674678),(467,16443416628),(469,1026937276964839556),(474,125906363007028),(478,126457663250566),(479,38388006990267039651184700),(480,76171108312835801694470319),(481,1139541562978214096),(482,1062963875161702575),(487,7822077086474584399959),(489,923326993851793540),(490,16443547700),(491,932334193106534532),(494,986377388634980484),(495,631425893596650097140116676770),(498,1711436586065436741),(499,1720444884026662943),(500,8486529217774857560160),(505,633902378470275651021328326818),(508,4464643549974282149956),(511,9445881522747860590678),(514,85770296279101),(515,7424248318090267637324368723689510),(517,37782732347132897281876009),(519,4949474988137921331327251828326432),(523,932352885542494341),(527,114859316629765052525092893),(528,14295867549),(530,1008926177124515936),(533,4612235504314862706717),(536,8117526759769019416708),(539,114861382656092462492590124),(541,9003024534996757266589),(542,25691961310803129731907613),(549,7261984144513478249273217291558953),(550,11363649242107862032389),(553,4612140932570307436576),(561,6715317451105015078933),(563,42540427933790799723709891247849513001),(567,120960574849172),(569,139103255036000),(570,127007485730952),(571,1130537661654278292),(581,886458764233279465124794916902),(584,9002857885867558862900),(585,1139534415615606870),(586,126035128804232467466305562),(588,623989487504961895269804441652),(590,17114603679),(592,38388006873147058443141158),(594,140202833854684),(596,1148541615004549206),(598,11363865441278456307741),(602,117111814070405),(606,4353701847613021880351),(609,2150173130585465956269840052797468),(611,1139536058171293783),(625,4686036011203080978492),(630,14093884494344469831742),(648,1099002018432000147),(649,127007552839815),(650,139103322087600),(653,1711436585126035509),(654,1441185968370737169),(659,140754200477748),(661,4686035992507624710161),(662,9335178535360335151292),(664,1148544913673683120),(674,15436906723),(681,16712122420),(683,1441185969176043549),(687,140751247114413),(690,116009349562505),(694,1135030266232430748),(695,81922609561652),(696,421967749342211455522458759613479662010372),(697,12282003542),(701,130857387475110),(704,8412431456273702166628),(711,38387748686308213263155236),(712,959370087072415796),(713,13208422760010325221414),(714,1148557008301383839),(715,1387177408666705956),(716,32947139744644019507281964),(720,38388006922706995309355049),(721,1022632168554671295363698581542),(723,134155922612429),(726,9445795929614452318384),(728,1860056470931300383),(730,1135037413527748780),(734,933445177628180501812059029557),(735,1648386740299874350),(744,123709756710964),(745,1108012517094457479),(746,9408969982263881269300),(748,117112082825268),(760,1720444882952806462),(767,15938536383717355175986),(772,38387195256937462955900969),(783,139104865648760),(787,9445872477611964604468),(790,9002839868169843277876),(792,623995531322313147284305641524),(793,1139514621251829812),(816,140752589668497),(819,140204712976574),(820,117110270623796),(826,140203236565190),(827,1153060606787821713),(830,14631444613),(832,123709353992340),(834,1121512867863625780),(837,1135037413527888044),(840,136904298651700),(842,7637744768021773295752),(843,9002839868168970739764),(844,114859316620748507757060116),(846,8412417914134711410709),(853,314474553374993096960435986461),(855,1396172513025081382),(857,1148522919883980959),(858,1720444884026638398),(859,16980582646),(860,1153045213020946568),(861,1121512867863625782),(866,1153061708313116862),(867,98416894984244),(868,140753462198417),(873,116556286443604),(881,1026942225304125638),(882,1787965337157812228),(883,1121526064957112516),(884,1751958533056086060),(885,1148541614333091997),(886,8449437545956878884916),(887,15385147558008749203476),(889,3514653),(890,3547445),(891,15237542063728671211558),(892,631423775873361286408464285858),(894,1711498158918287413),(895,3219733),(896,886461786547801479550077362208),(897,1878069769794920477),(898,3318043),(901,139104663568468),(902,3547421),(903,631425893596645593538542952605),(904,3514655),(906,631419242512218195991316447394),(907,1008928926910234782),(908,125906363392052),(911,3449129),(912,3481897),(913,3547433),(914,1769972931565568044),(915,17046642807),(916,1022420481855488052),(917,1387155418031472669),(918,1819512527466643500),(919,4095636594410358423596),(921,1022418281489924148),(922,126457797525700),(925,9445872513349582594261),(928,3137847),(931,3547447),(933,136903493189684),(934,81922609545268),(939,3547457),(941,140752589652113),(942,101165808377992),(943,3318085),(946,12728730841903350251586),(947,1117018063188598870),(948,14942340130748496445506),(949,15385134061506068627506),(950,11437445230550093045801),(951,15532708014095745040434),(952,3318105),(954,1026900988382969956),(955,1535761561820725280),(956,139102516822221),(958,120960574963764),(959,15503843494),(960,15436030071),(961,3514711),(962,7708078289670696924036464338444338),(963,14765695109),(965,954843394345042004),(966,1134987379439861884),(967,1143994578694602878),(969,80273342496854),(970,8707854109071897763973),(972,3514721),(973,819735405523927094),(975,3984960646211910934569),(976,3416421),(977,3449189),(980,31133566412661804285370376),(982,3481959),(985,309520676711971306751024947229),(987,1035908187637710950),(988,38085258972469627871150124),(989,794795288506923059197159661597),(990,15237560108916392214578),(991,1008886589873487968),(993,15385147558008749203492),(994,1139527817807241268),(997,1139530566720929996),(998,4422080338314117699579800034803847),(999,36574359943374920862957604),(1001,8322211925),(1002,9408979012006949699732),(1004,9408947493956987871391),(1005,4686017987454964072479),(1007,8117526748222268145716),(1009,77380661420849021664755887),(1010,940903648719257717540706558012),(1012,1153045214363517088),(1017,140202833838287),(1018,4464643547772372779040),(1020,1144030862041358423),(1022,139652204839033),(1023,116558702518300),(1032,1711436586065633325),(1033,126035128835757662777286697),(1035,981901280825409657),(1037,38388006895679899986894865),(1038,126034354072493372836585513),(1044,314474552710761668426156384304),(1048,13208413752811003355174),(1049,1441205211099373585),(1051,4353868483548349349919),(1053,134698496589876),(1054,711649014467035166),(1061,828750302298750992),(1065,9408979018605227597986),(1067,9408979010355668992052),(1068,126458065264742),(1070,140204712501300),(1071,15503990919),(1072,1441184868859109393),(1073,117112082309172),(1076,1153060608197230779),(1080,4686035991408582983709),(1081,66498779134963013769019444),(1082,64382089098034530724585524),(1083,73752334255292427660927028),(1084,101165808263220),(1086,38388006931716393587351584),(1087,140203236565127),(1088,139103656943718),(1089,10671390774),(1090,139103254290528),(1091,13208364209366676987945),(1092,139103522725988),(1096,37783396461468940560269372),(1100,73751743860435316169031732),(1103,4686036011203080994878),(1108,819734300642779167),(1109,138548934582325),(1110,1032508491542867359161358131241),(1111,126038670718711153870413865),(1112,1032506372676056076587421311017),(1114,66498779337645338905329716),(1115,828750302098268212),(1116,1819524075560099884),(1117,1153060607123234868),(1118,139100503121972),(1119,77078356052853981348880436),(1120,140754602811568),(1127,1112492474402766900),(1128,11363649242107258052628),(1132,1396163716932059167),(1133,6789185535631103860788),(1135,139102516387987),(1137,1117012568181407864),(1138,139102449483830),(1139,15369773189),(1141,108314177585284),(1142,995412629462950021),(1144,1116972980930379896),(1145,1153060607929049247),(1146,136351723847800),(1147,1139527816062410804),(1148,1396180759362289695),(1154,139103322210464),(1162,15101116612),(1169,14905446623357811671084),(1178,139103590686896),(1183,73751264200020963558400052),(1185,9408979024647776305248),(1186,75264081897717704300724277),(1190,959370087072161844),(1192,123157517115446),(1193,15034122361),(1194,15033376853),(1195,14093884498192089145375),(1197,123709353992244),(1198,3383607),(1200,3416445),(1202,633902378359559148982603464862),(1203,9003002017000365203508),(1204,1139497575264215070),(1205,1544804497485185079),(1206,139102449287198),(1207,9445872506202152935572),(1208,1396180759832092725),(1209,1873566167684325393),(1210,3383679),(1211,38388006895682650913603639),(1212,38388006873161902185701407),(1213,116557091602462),(1214,846777894947946533),(1215,37782141979266044049924125),(1216,1067469668241670228),(1217,1148556458747240655),(1218,108203214782563847118823494),(1219,15385147566804842225684),(1220,117111210000518),(1221,9445881522747256512685),(1223,17181909176),(1224,2576175541247500710426625423425596),(1225,1148557009576755388),(1226,140754200477909),(1228,77380661335267430309839007),(1229,76168082564865368594489364),(1230,123709353599109),(1231,2548021),(1232,11843381719552337100862),(1233,572010482547023901),(1234,77380661366784932395278498),(1235,572025878662783007),(1236,309521584181288437595578474516),(1238,76472860080287563211505719),(1239,1441249196060934199),(1240,9445881522748867313852),(1241,1724948479962562591),(1243,136903426236500),(1244,1139534415615606868),(1245,15101116552),(1246,2629943),(1247,18740564052032768300023828),(1248,1112490274037334068),(1249,136353670201372),(1250,81919253839900),(1251,77380550627775895078961308),(1252,4353710854812477947933),(1253,1396185707164614694),(1254,140752589652128),(1255,17114800311),(1257,117103759966224),(1261,1116974629257904180),(1262,1040432130579267746),(1263,1143996227424780340),(1264,262470492037476332793191841836),(1265,1396185707164639270),(1267,4464580473187998277652),(1268,1139533859148005463),(1270,67405252188283597323616392),(1271,139654620700759),(1272,101710597357608),(1273,1139527817807241364),(1278,3416373),(1280,1153060607593439420),(1283,11806195463339580317713),(1284,1148522920622260386),(1285,314466089898014505589604278304),(1287,88521222914078),(1288,936845490254913676),(1290,3449209),(1291,3088705),(1294,1153061707440578720),(1295,3383655),(1296,4686035992507154948113),(1299,139104194699489),(1300,9335052421375286984858),(1301,126458804101254),(1302,1153061707440586911),(1303,1008908029410410536),(1304,16711950519),(1307,9445868003702574022853),(1308,9445746390018014355616),(1309,9224371956933029240979),(1310,13909308957866978517030),(1311,8859074590),(1312,4612172457767900258321),(1313,17114800357),(1314,170978219360288),(1317,37783433282875301464145940),(1319,4686035995257343541280),(1321,37783433282875301464260644),(1322,117111746961556),(1324,1441221706256875551),(1326,136350113235064),(1327,38387896201690914952200230),(1328,11400556267445663858724),(1329,9335169515514951745656),(1331,9002970490152766119957),(1333,1387141674270367780),(1335,4686035995257209094175),(1336,38387195256940211869229097),(1340,13134545706772720951337),(1341,75566940623001156505264311),(1343,1441205211233746973),(1345,563017030140674077),(1346,4538430500977466859552),(1348,9445804942310728138925),(1349,140753461969069),(1350,3210003715043230998548),(1351,1396163717401862197),(1352,9445868003702574022860),(1353,833265998501306502),(1354,77078282337941328869294242),(1355,4612235516959716245536),(1356,176475777458214),(1357,37783285780981405807206432),(1361,74357719596934551144153265),(1362,140752857964720),(1363,4686017987454964064273),(1366,1391682107537244198),(1368,1720444882952634419),(1369,9408947493956786569375),(1370,1396163716931960863),(1371,9445881522749001547966),(1372,4686035995257209282592),(1373,1711436586065690677),(1379,136905708183736),(1380,101165808459909),(1382,314474553264204520835401515040),(1383,139102516822173),(1385,101165002981409),(1386,11437512780696078565407),(1387,1720444885033213983),(1393,1108012517094187174),(1396,14093884498192760496183),(1397,279253416688271392),(1398,1441220602986995729),(1402,26296165957179614920155153),(1404,136905708314808),(1406,9408979002109734609058),(1409,1950123513998663730),(1411,38388007003766291043885087),(1412,386578382959305066761281567924922548912145),(1416,1720444884832075831),(1417,1607853794636169276),(1419,1139532216055480348),(1424,1139534415614607388),(1425,66196547657539709675143308),(1427,1153045214564835488),(1428,1144052854421422175),(1429,16711950520),(1433,140204712829133),(1436,77078356160941475810156706),(1437,1720444884831887391),(1439,4686035995259021262879),(1440,138551150108828),(1442,11806488217656794357777),(1443,109412279795844),(1445,12215107717),(1446,16711983287),(1448,9482639885311252005000),(1449,515044718053547153251739172996),(1451,1711437685778513980),(1453,1396185710385881129),(1454,9445872500154369015956),(1460,127008693616775),(1461,1135007172124975158),(1462,9445881505702342918306),(1463,1441205210763886623),(1464,14093884498192089202719),(1465,116560514547796),(1467,14093884496545103724606),(1469,1153052361860325581),(1470,1148541615004549255),(1471,1139527260400418844),(1473,4464643547772507095072),(1474,36574359943347429515198493),(1475,4686017987455769378847),(1479,14295867528),(1480,4464580473187998097437),(1481,100616186691716),(1483,9150598491985956544632),(1490,9150598491986426708088),(1494,1396214298694893623),(1496,4686035995256873680925),(1497,9445881522749001416894),(1500,14093884498193632993367),(1504,886400735277397602011667947561),(1509,1148555359436914878),(1510,140754200207543),(1511,1148557009576493229),(1512,7674638256169058181253),(1514,13758922888),(1515,227057674731575),(1519,208915598639163),(1520,14093884496544902029359),(1521,37480722203628425615786028),(1522,1153045214430625949),(1523,136354877857879),(1524,1035953266741813289),(1525,1396172513025081351),(1526,13134568226422474448964),(1527,75566055071188231870718099),(1529,1720444884764835899),(1530,1108012517094113415),(1532,130857722839185),(1534,1441221708136013856),(1535,108312969494662),(1536,1783483730783207455),(1537,1026940575633997924),(1539,1950115267191676969),(1541,88517128732700),(1543,1148557009711014095),(1544,8486529181490973843486),(1545,9298194966416557285481),(1547,9445881497455267430559),(1549,140203236532400),(1551,8302034753246812422172),(1554,119860593524822),(1556,140203236532443),(1557,1108016365720846471),(1558,4685909891718528237599),(1559,15827729787694776311822),(1560,140200551833772),(1563,1071978770998018190),(1564,136354073288824),(1565,8781663611061588770958),(1567,1396163716931960851),(1568,77380661402830224773333190),(1569,2941239),(1570,135255434059942),(1572,140202833739935),(1574,12987449133546267705376),(1575,16712106167),(1576,108202698242201285109932073),(1577,571990141716308016),(1578,881482829618542753614930550825),(1581,1026937276561686660),(1582,1711436584253612092),(1583,13960265861),(1584,4685896366076239020063),(1585,139103523471460),(1586,3800308532600855928864),(1589,139648580722783),(1591,139650191532151),(1592,1441221702901375008),(1593,17114800372),(1595,66800826302577616448790664),(1598,1148553160413692102),(1601,1153045214430617760),(1605,990909026882805908),(1608,228702579777574),(1610,206716307046455),(1611,1607818055877165076),(1614,15101100201),(1617,16644489335),(1618,123154161467422),(1619,1153061709118496958),(1620,17114800312),(1622,101165808386183),(1627,30527664611779644701933609),(1629,14093884498192559169598),(1631,1697926885419704361),(1635,140753327890608),(1637,140752589668512),(1638,17114800341),(1640,1121517267790217364),(1643,1153061707238989983),(1644,15101100168),(1646,17114833145),(1650,1824004033674256388),(1651,170432825581621),(1652,139103590695076),(1654,135255434215631),(1656,122406174444905658178387972),(1660,1139527814586032285),(1661,140203236540623),(1664,1396185707164516383),(1666,1153061709118496990),(1668,1008923424519667808),(1670,1441220604396478496),(1673,15237542081323005001798),(1674,1067478470241157318),(1677,9445881514501254660255),(1678,1153061706232479903),(1679,9335178530960543547549),(1681,127008962683044),(1682,1139534415078768788),(1683,139102516387973),(1684,140754200477925),(1685,140752589545631),(1686,302093036513242585241462652948),(1688,9150598493085333971064),(1689,9335174021313602404500),(1695,1153045214430625887),(1698,1026937277165666436),(1699,959367886438203525),(1701,1387141674270367764),(1702,1441221703773904944),(1703,4353701847613021872157),(1709,8523251547150365376678),(1710,1441221703773716511),(1711,140203236565158),(1712,2576128491667288936085707345477676),(1713,140203236311206),(1715,1134987379305578550),(1718,86871083065377),(1720,633901773896676362166604251298),(1721,14020088513049064284205),(1722,15385147558008279416877),(1725,37783396506504934216425501),(1729,136905774383158),(1733,1013406682913554568),(1734,9445881522748867059900),(1736,139104932864184),(1738,1157562007659970644),(1739,14228070497),(1741,16980582584),(1742,16980582569),(1743,8486529194685113376822),(1745,4686017995155236642857),(1747,15436726471),(1749,572023680042197033),(1752,76169115758204124608364668),(1753,1013426475196121116),(1756,1819512527802261548),(1766,13134568225872583925796),(1767,1387155418165714973),(1769,77380661429847974045417676),(1773,13134550211474074664996),(1774,88512699531280),(1777,102266461036706),(1779,1396163716932083743),(1780,77380661420849021262028934),(1784,77078171598925696362324088),(1787,1387164214124494893),(1788,123705862881296),(1792,13135149224309576999010),(1796,115464222261428491102158895),(1802,139103322153120),(1803,13960265863),(1804,9408956492908697215096),(1807,1013431426018943123),(1809,12618469227620675018834),(1811,15369609380),(1812,9408956494009484279928),(1815,940927521757234839684985036850),(1816,126456991645830),(1819,11363649245956488470569),(1822,9150598490336890814584),(1826,126456051982423),(1829,139102919499972),(1830,93997782959210404992327709),(1831,792721505079378056),(1833,9371648620261259255829),(1834,9445881522749001294014),(1841,819740898182479925),(1844,130857387548838),(1846,140754468577456),(1847,11400551742402673942569),(1856,4685896366076239069216),(1862,16980385949),(1863,136904298971296),(1869,7221171713721017722928102115713060)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752633 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x66447d89dd0569 0x166c18985550e56 0x16dc2f485e11bc6 0x2ac435a838f0bea) (w 0x25d44408c9d16ee 0x2e1c3a785830ece 0x243c32b886b1aba 0x1e844fe801b0246)) (q (w 0x594746882100aa 0x10fc36d853309d2 0x24140bd884106a2 0x1a9202ac1af1236) (w 0x154185831b06ca 0x14cc0bd85170cf6 0x10fc36d8493120a 0x1560d78e8d1042))) (q (q (w 0xad40a4858305f1 0x33b447d88810242 0x210430c803d02d2 0xb2c02a8d2b046a) (w 0x20840d7891b0e4e 0x1b6c091890f1d1a 0xf600d886b0a32 0x3a02ac67d078d)) (q (w 0x186c15d41af8432 0x6cc00742198c0a 0x31414e82bc8367 0x276062809c846b) (w 0xaea165c8b71011 0x3a177c6030c2e 0x64c6a5405780ae 0x232a0c9c9fd12c2)))) (q (q (q (w 0x12e434943138192 0x85400743258652 0x2a3c6178744842b 0x1024397433d89e6) (w 0x2ac41abcb1106a7 0xfec612436d8bf2 0x1374612437f892e 0xbc4884391892e)) (q (w 0xec616186471946 0x2dca165c2cb11e1 0x3a400c88eb0382 0x120c40043b381c6) (w 0x203a1e3c8031012 0x20f21e8c17102da 0x354062801902d2 0x20fc2418840818b))) (q (q (w 0x5bc02e87f087b7 0x1fba1f0c80f107a 0x5a40b5801900ba 0x32b408280e307c2) (w 0x3a4062401982ca 0x6607382e30032 0x594426816b0595 0x15cc24183b2818b)) (q (w 0xf1c0b583da8597 0x314165805d043a 0xb8c07480e30d22 0x39c00c81270022) (w 0x59400c80d1020a 0x112447e401985c6 0x1efc0b6883c818b 0x7866b681e08767))))) (q (q (q (q (w 0x3a407183b3116e 0x64171816501ce 0x25636d80948033 0xece463802511c9) (w 0x1e3a075c44301d5 0x2c5c0e58e4d13c6 0x11b43cd87750c96 0x2f3400789450d6e)) (q (w 0x238c07c86d71b3a 0xe1c1c68793004a 0xf4c1ee83d70716 0x17643c6862b0022) (w 0x1f2c008838b070e 0x441eb83d307ba 0x19241d840f98f1a 0x9be022826e8763))) (q (q (w 0x25c212ac7d304a9 0x3ec10e43db8c7a 0xf861d38966843b 0xba202dc22900b5) (w 0x18e41fc4229874e 0x6460c8887285d3 0xe5a1f8c6cf07fd 0x162c2cc43978ca6)) (q (w 0xfee18e893e87f3 0x21da0e4c5bb0391 0xe0c05243ff874e 0xe0e31b86aa814b) (w 0xe4a16ec63705b9 0x25fc3e940bf817e 0xbe60b482f88727 0x1762200c31d130d)))) (q (q (q (w 0x19b4704441180f2 0xcce32483328827 0xb82005c00b006d 0x1b341f940378c86) (w 0xe7e34f839e85c3 0x72000c19f0001 0xc04177401d8652 0x67e30b86030c5a)) (q (w 0x263c177c2f3001d 0xa16142800e85e7 0x3a0d5c1ab001d 0x7f400742898512) (w 0xa06140800e83fb 0x3a032c065001d 0x184007406b80d6 0x6c60d8800e80c3))) (q (q (w 0x3a173c2e7001d 0x75400741d383a6 0x75e0eb800e83ab 0x3a0eec1dd001d) (w 0x6d400741db83b6 0x826104800e836b 0x3a100c201001d 0xbb400741d983b2)) (q (w 0x846108800e85db 0x3a107c20f001d 0x84c0074217842e 0x78e0f581e2801f) (w 0x6f20f3c1eb03cd 0x7ac0dd41bd83d6 0x84e0f5828a8377 0xe20f5c1eb05e9)))))) (q (q (q (q (q (w 0x92c0dd4039852a 0xa2e31186e70ac2 0x31f217ac06b0791 0xc7445843018ca2) (w 0x160c1e4c65b0f92 0x3243ba85d905ea 0x1edc31c84870f16 0x3e41c683870602)) (q (w 0xfce3df83890716 0x10563e18a670559 0x441c3838905e9 0x1624064877485eb) (w 0x10be45880f8883b 0x166c28d8a670801 0x18bc20a81990ac6 0x1bd44b0842f0eea))) (q (q (w 0xe2c32d87d10f92 0xe341c38011063a 0x18ec17a841d01f2 0x9a40f144158f26) (w 0xa64171859084d3 0xf4c1eb8410883b 0xf5e1c384150022 0xf3e1eb83cf0f25)) (q (w 0x1dd21ebc2ef1655 0x1e6c145831d0816 0xe1c07c82eb05e2 0x23c401787b7071a) (w 0x1e4a17ac2f5079e 0xf4c116878b0902 0xf7434383870716 0x263c36e87bf0022)))) (q (q (q (w 0x3e41e788f105ea 0x8b6191897681f3 0x15da05fc0bf045d 0xe342e080110712) (w 0x1a242a842f58f1e 0xaae15582ad0bf6 0xbd21c3c60f1329 0x96c1b643898ca2)) (q (w 0xdb616482c5052a 0xdb21c4c3890f1d 0x19b41a58b111022 0x39c144818486db) (w 0x85c66c810511da 0xe361d082e70f0e 0x8521e7c06b042d 0xafa1e9c2e700d6))) (q (q (w 0xa0411943dd874e 0x1c10d440b850a 0x104603583ca8437 0x10561a586430591) (w 0x10be3ae80e901f1 0x2352219c05701f1 0x1092228c3b315ae 0xe9c06e8a55041a)) (q (w 0x2aec2a68a6a88b7 0x11fc2fb865b063a 0x27f44b087830f8e 0x379c39f874512ba) (w 0x28ec27480e31192 0x21bc1d6804907e6 0x243431d80c9123a 0x116c25a8885124e))))) (q (q (q (q (w 0x40c42184cd0cfe 0xfce0698a55084a 0x60453581a704b1 0x167c3e887470dea) (w 0xfa431d82e90cb6 0x232418e8301123e 0x248447080a101c6 0x2b544644181923a)) (q (w 0x6bc00782e70386 0x31546ed81990816 0x11b648e886f123e 0x6ba249c1dd0af9) (w 0x379c13988c905ce 0x1f40a181650fea 0x66418e84110886 0x11b46ed82250232))) (q (q (w 0x1e84180891f18aa 0x196c3e887c90e8e 0x1efc02c863b123a 0xd7c1c783f30302) (w 0x40c421820d0c0a 0x249c22d8425099a 0x34c52a890d110a 0xfa203ec4b50192)) (q (w 0x1efc03e85890926 0x32448e83f30302 0x12d44428927121a 0x1804081884308b6) (w 0xd7c1c7820d0c0a 0x34c52a8425099a 0x3a407180f880fb 0x283c19988c90233)))) (q (q (q (w 0xfa20a1c10502ca 0x7843e3865b08ea 0x52c6f3833312ba 0x38407c41818c76) (w 0x604652430181ca 0x1ac0a182e71192 0x1541db8e308287 0x1ac0a180070742)) (q (w 0x249c48680c901a6 0xf22003c3d9110a 0x247400381438b12 0x249c486863b0192) (w 0x1ee2003c07d110a 0x11ec16282f70406 0x72c6288887147a 0x287c3e887470a82))) (q (q (w 0x38442141818f8e 0x385c55a80f90407 0x19446b180db0386 0x1d1c0c0891f076e) (w 0x24842c4865b0fa2 0x18ec064891d0d5a 0x10a41d38403121a 0x1f7a0c0c00700fa)) (q (w 0xee41d088990282 0xbb420883cd020a 0x10a41d380d300d6 0x6440a0869685ef) (w 0xa6412380e9037a 0x232433482e3083a 0x32443782f70302 0x1c1d3807d01a6))))))) (q (q (q (q (q (q (w 0x184219400792a6 0x1c0ad892480fb 0xa3c05f8e368303 0xbbc47e88c90b0a) (w 0x31cc654862505d6 0x247c2a08181063a 0x2fe0038925005e 0x1460e5864500a1)) (q (w 0x249405f8a431239 0x1adc0cd40bf800e 0x1c492864b017e 0x265405c8ac6800f) (w 0x14439840bf99ba 0x2472028c28f1c6e 0x2fa0c0c0c90286 0x60449340bf8c96))) (q (q (w 0x60648688850c76 0x6060c08ccd1249 0x18c45a081e705bd 0xb8c14c841d01d2) (w 0x79e1d380d90ca6 0x79c2a08c511191 0x196c3e38a1f123e 0x1624486863b110a)) (q (w 0x2f2a0f3c15b124a 0x19fc24b8373067e 0x109403c88b504e6 0x170423a85130bca) (w 0xeb4448859b03ce 0xf341e5838f0732 0x2bb440280670886 0x162432d87d10eae)))) (q (q (q (w 0x249c0648323123a 0x249448688850c76 0x208c437818102b6 0x254c4924181800e) (w 0x60417bc02f03cf 0x2f425f89a88793 0x254a1f9c31b07b3 0x337405c44338302)) (q (w 0x2e63258af91a52 0x247405589cf1191 0x1c41180bd0172 0xf2448f818111fa) (w 0x24940ad8433124a 0x1b4417940ab8866 0x2ac0adc1e70173 0x7641e9418188ba))) (q (q (w 0x279c15688c90332 0xc020f3c0b11a12 0x2ac03583c98436 0x210c0c088fd0ace) (w 0x5640ab8bca8867 0x18146158d09020a 0x15ea0abc6510c06 0xbd20acc3bb03ba)) (q (w 0x15e430c81ad01c2 0x56432886ad05f6 0x10d403c42fb8b82 0xe840d6856d079a) (w 0x1ac07082f51916 0x17040ac86510d5a 0x20141378e4e85eb 0xcfc1bb816502de))))) (q (q (q (q (w 0x2a8c5c784251566 0x18141d3815719da 0x342417d81c305ea 0x249c07388c902b2) (w 0x60447e806b110a 0x1c411886f0b82 0x196405586511086 0x10cc48f802f124a)) (q (w 0x70c00183a682af 0x56468482fb05ea 0x196c46487d10b82 0x22140ab863b01ce) (w 0xbc49282f7121a 0x21bc4218433123e 0x2fe20abc0ab000e 0x22640c2824f0512))) (q (q (w 0xbb41d38499020a 0x6060358b8f0192 0x1dfc1c680e3168d 0x22446481db1ac6) (w 0x17040ac8d090302 0x1ac0a5882310de 0x2e4a0c0c885121a 0x93e035886f0436)) (q (w 0x2322137c1b10cd1 0x6041f48b91049e 0x208c44289270646 0x2fc49241818192) (w 0x1c0ab80ab0302 0xaea003c0ab02b6 0x2ae1d3847101ea 0x6ea01bc975006d)))) (q (q (q (w 0x1bd40f340bf843e 0x12ac3e887870862 0xc7443784e30cb6 0x254c4f489270286) (w 0x3d600389290c6e 0x85c043828903c1 0xfa407381db1086 0xc740a182e701ea)) (q (w 0x18dc4f48953124e 0x3d648e80071252 0x5f41a8851d1009 0x1c49488231816) (w 0x3d607a890c82af 0x3a44a9826f01f1 0x2b5c493415b81c6 0x39c48688851086))) (q (q (w 0x1f1c4ba80071252 0x3d40ad85890cb6 0x1c4948637123a 0x56e1cd8bd481eb) (w 0x3d40c0c0c912a5 0x16741f2854e81eb 0x17ec14a825b1ac2 0x258420a82c50472)) (q (w 0x1f243ab87470f42 0x196c44f836b0fa2 0x786336834b0c6e 0x1d1c4b0897506d9) (w 0x79e3e887c90f8e 0x2ae403c84ab0ef9 0xa340e183fb0efe 0xe9c1a58415058a)))))) (q (q (q (q (q (w 0x255c1918c0a843f 0x1d1c3a787ed06ea 0x4140b2821f12ba 0x87e1a580d905da) (w 0x29ac2a681251575 0x87c1c2831d024b 0x16241f48583171e 0x120c493866d03c2)) (q (w 0x24744868953110a 0x3d4464834b0302 0x1c494892111c2 0x3540d889c081eb) (w 0x39414780f90aa6 0x11e442185ff01c2 0xb043368a2f12ae 0xbc48f863f0fda))) (q (q (w 0x1c494834b124a 0x3d43a3890d043f 0x12404e80f8849f 0x2761b984110616) (w 0x9cc2ef81b10eae 0x243410b8215043e 0x339c16283630386 0x1c494834b049e)) (q (w 0x1b5c4938a2f0a82 0xbc48f858505e6 0x2b4a12dc0f5124a 0x210c71880870062) (w 0x39c0748b93121a 0xbc003892910de 0x3d44928073063a 0x96c14ac8c90063)))) (q (q (q (w 0x28bc17986d7124e 0x2494017891f0b0a 0x7c4535425b81ea 0xc7439f8c5313fa) (w 0xd2c17782f10eda 0x64c062876a83e3 0x339c121873f0ad2 0x19b431f828f063a)) (q (w 0x1bb2062c0071252 0xfac6b042f581aa 0x9e454d82751d02 0x31941a781cb1572) (w 0x233c0b281b30616 0xd2c31f8105057a 0x2b442142f78c22 0x3e441188fd01ca))) (q (q (w 0xbdc05380d101b2 0x184448680c505ea 0x23840f886650c1e 0x247c00389291242) (w 0x2d344648623005e 0x3d4492825b123a 0x249c0648472814f 0x96c48e80a7018b)) (q (w 0x7c66a3842e814f 0x182c1a584671239 0x265419d88c90192 0x24a436b8c4f08e6) (w 0x1884017891f000e 0x96e07a8925124e 0x96c17ac6d705e5 0x96e07a8925124e))))) (q (q (q (q (w 0xbde0e18273042d 0x1d7402381b501f1 0x9cc0b28217035e 0x19b41478829081e) (w 0x17742ae40478696 0x11c0d981b5835e 0x247c47080c911fa 0x263c0038929005e)) (q (w 0x19943068c4f1192 0x3d4492825b145e 0x177c0d8809c808f 0x70c10b821504e6) (w 0x263c10f82c50eae 0x93c517890d0696 0x2324017891f0a82 0x24740038929189e))) (q (q (w 0x3d4492825b008e 0x24742a0824f19ce 0x247c62788c9008e 0x96c0038929005e) (w 0xb1a023c0f5124a 0xa3c414824f05ee 0x24a431f88e10696 0xd8c12d8a2f000e)) (q (w 0x24742a0862511fa 0xbc48f80470c46 0x28bc14a80f5124a 0x96a023c25b01ea) (w 0x3d449282eb0062 0x59408788228063 0x1d3c5ab8375097e 0xb1439f895d12c2)))) (q (q (q (w 0x72c00389290696 0xbc48f80311192 0x3d449282f1008e 0x2a640ab409d84b6) (w 0xd2c41180d1020a 0x23240e580071252 0x11c017891f0062 0x55e07a892505e2)) (q (w 0x4140b28a450589 0xc8c04e88fd01b2 0xd2c12d82f102ae 0x23240e580071252) (w 0x2494017891f0062 0x40204ec04701ea 0x1d3c55d823907d6 0x25743f087ed18ba))) (q (q (w 0x29c40f68a5f0942 0x27418e828f0eda 0xd2c0e581f70b76 0x19b402380311192) (w 0x248447080a704b6 0x2494017891f0c7e 0xc6003892901ea 0x11e06a81b1056d)) (q (w 0x2760e18199001d 0x201413e852b0405 0x16403380630f7e 0x243401880071252) (w 0x8f2053c91d018a 0x9f400389290c12 0x247c0188067100a 0x24344f48925005e)))))))) (q (q (q (q (q (q (q (w 0xc0c46440c5814e 0x27a42398925018a 0x38c3df40c5921a 0x166018805900c6) (w 0x1c6a06ac58903c1 0x1ea40fc847d17ae 0x201207ac1cb0b0a 0x247c07a827d00ce)) (q (w 0x232406a8925005e 0x29c062892700b2 0x1c494892111c2 0x1ac4868031009a) (w 0x7a410a404d8062 0xa140d74059835e 0x31618a8290814f 0x154206ac6530df1))) (q (q (w 0x167c589859f034a 0x10342d640f5864e 0x18cc1f787e28203 0x19e42d58d8d0d42) (w 0x17040ac415786ca 0x8cc0d581ae82b3 0x304a020c1d50082 0x75c57141a58192)) (q (w 0x4c00b80f883c3 0xa142f5400d801a 0x2a2c54a40138b52 0x7a62e080178a62) (w 0x4f63e887470279 0x14e2020c0410421 0x320fbc4c50a06 0x16bc2f34203885a)))) (q (q (q (w 0x142400642118872 0x140c006421f852e 0x4d46658507047b 0x96e03080f8849f) (w 0x916122824b035d 0xa461448065035d 0x250203bc0770019 0x55c006429585fa)) (q (w 0x10412d81ae82af 0x34446d832b0502 0x6cc17683d5046a 0x34617680148083) (w 0x205a12dc4d90019 0x1b5402986c30cfe 0x1e2438006858f 0x31606283f90801))) (q (q (w 0x10ba17bc17f0ffd 0x1ac17383159592 0xfcc17b436d82fe 0xf420883550d72) (w 0x1b5421f848300d6 0x12ac00e42f78f02 0x12a40bf85331386 0x33640ad86b9071e)) (q (w 0x10fc32b806b0822 0x120c1f883550daa 0x120c17b8583121e 0x36e217bc95310b2) (w 0x29fc0a9844d19e2 0x39b440b43bb8636 0x1fd419f82731caa 0x270c18d81690aae))))) (q (q (q (q (w 0x379c462865306da 0x73c21f8a2d107e 0x1d5c47d86570d9e 0x73e32d87d10e8e) (w 0x92c1fb85590b69 0x2e1413985eb035e 0x312466c883f02d2 0xdb44e1843f0daa)) (q (w 0x73c035865705ce 0x127441f41cf8f02 0x254c0e788c51bce 0x1e0432d87d10e8e) (w 0x26e20e7c2f711f6 0xf0e1be83c30b8e 0x102c10481fd01a9 0x140c40b8aa51c4e))) (q (q (w 0x4c6188b6d00a6 0xcca06ac43f0daa 0x104441f86b902ca 0x354462806b093a) (w 0x10fc36a83c31212 0x73c2c188ff12a6 0x4417b890111f6 0x29e0d580a681ab)) (q (w 0xf2a087c17f021d 0x1b5401e8cd90612 0x1ac068890f087e 0x120c32d87c7143e) (w 0x120c00387811222 0xa040d741cf81aa 0x160c068890e83fb 0x3540e7848310b2)))) (q (q (q (w 0x1ac176810e839f 0x8260d88b72821f 0x83e16d8241041d 0x12e10a804b00b1) (w 0x6cc47f85830f9d 0x10441c7804b0332 0x18e44a9843f19b2 0xbb403581cf1202)) (q (w 0x37a4208424181aa 0x67c4a9843f0daa 0x6bc07482810e9a 0xbb412086530412) (w 0x73c43380d500d6 0x18e431e88cc81ab 0x8fc6188714833f 0x1ac17383d3042e))) (q (q (w 0xb844d841cf83b6 0x170432886cd10a6 0x90621c800c8413 0xe5c25482850421) (w 0x76c2bc86130d7e 0x84636a85c10ca2 0x10f41bf818f0ffd 0xcfc283884102d6)) (q (w 0x1b0435f86b31006 0x2a2c2f082730512 0x194421f8c1b03d2 0x84446386d50b82) (w 0x4406a80070906 0x414070807c85c3 0x15c030838885ef 0xdfe3288c408613)))))) (q (q (q (q (q (w 0x75e14081d7042d 0x33ec11982a30711 0xf542d3811b03c2 0x1ab42a181df0366) (w 0x73a08dc1590ca2 0xe2606a81cf8022 0x55e36a8c0f02ad 0xf3208dc0110235)) (q (w 0x3421c8a3700d6 0x1b540ab811b1306 0x442e0811b9852 0x1c17080d50ca2) (w 0xdfc2058a8885c3 0x194428587d91332 0xdfe36a8c290b82 0x2242088db30d71))) (q (q (w 0xe24462843f00d6 0x1b5447d837f107e 0xb8406a801112a6 0x170408d895285c3) (w 0x4406a865105c2 0xb860b48b848237 0x70c2b7897d03e9 0xa6417182df01d2)) (q (w 0x207c5908be486ff 0x120c01e83548713 0x17041824397800e 0x1b5416386c50736) (w 0x8fc0dd42c7887e 0x12a47138aa5047f 0x243c47383b5058e 0x1b54241833f0236)))) (q (q (q (w 0x2732163c653000e 0x1f240b28019115e 0x329a182c65b0fea 0x10fc36a85c1002e) (w 0xc74391837e802f 0x196c18287d10616 0x194c16380170f02 0xcfc0088397118e)) (q (w 0x1c241811b0daa 0x21640e5848a858f 0x210468d85b70b82 0x1d1c36a833f0692) (w 0x196c3e38a1f0fa2 0x120c163811b0c7a 0x5c42c42c7800e 0xc1608d80110b0e))) (q (q (w 0xb1e19f8007058e 0x4432d80170f01 0x357c43f826886ff 0x17cc2f68e2e84d3) (w 0x27f44b08a150cb6 0xc741b987510ea6 0x10fc2e08a8a876b 0x196c1bf87811412)) (q (w 0x641bc8753142a 0x441cb83b504e2 0xdfe00386d5058e 0x332c4e684d90951) (w 0x59401e8355080a 0x1f443ab837906e6 0xb1c1bf863d0cb6 0xb1e00386d50906))))) (q (q (q (q (w 0x21621bcc2691195 0xdfe163811b0b0e 0x17041bc843f1349 0x46c2c4801106fe) (w 0x1c16383050daa 0xdfc134890e86f3 0x120c18283790586 0x46c1638589000e)) (q (w 0x207423482ac858f 0xc1618e81a11026 0x17b41bcc31d14a5 0x132412d437f8be6) (w 0x198463b84a884b7 0x9cc033875b0306 0xf1c22286d50906 0xb1c08d827d0cae))) (q (q (w 0x17403b4007800e 0x140c42b400b8016 0x4f202ec65302ae 0xc740f640778692) (w 0x200413e82e0827b 0x26e421f875b0712 0x165402e8c0f107e 0x1b54003811b0022)) (q (w 0x207a02ec65312a6 0x332c400817f15da 0xe745b941578cc2 0x55c2838503001a) (w 0x1d5c48489530daa 0x46c02e865b0fa2 0x17600389010c72 0x170421f89a5002d)))) (q (q (q (w 0x254c36a801100ba 0x20fc03b865a80bb 0x18f44a9811b093a 0x1de003805d118a) (w 0x84c03381830d71 0x178454582691a2a 0x10fc60d801704c6 0x17403b89010b82)) (q (w 0x46c00889530daa 0x2dec006405d800e 0x1de2e086d51852 0x23fc33a83b712a6) (w 0x1742c385891202 0x6ea003c0070236 0x132c006405d8f2a 0x35e06b80f88237))) (q (q (w 0x88a0abc06b171d 0x8c20ddc7510a9a 0x50c2f985ef14c2 0x26f44b841ed8342) (w 0x88e12b872e8427 0x95e0d08c9714f1 0x209202ec07b00b9 0xe3c12b407b81a6)) (q (w 0xe6c02e8e2684af 0x98e4db88c480bb 0xdd2134c0c91261 0xd2c73742c79342) (w 0x106c4f643979b9e 0x137c266800c8737 0xf0e2118522876b 0xcc2119c0110465))))))) (q (q (q (q (q (q (w 0x4431943318022 0xfbe0088b9287d3 0xe2a1f8c0110fa9 0x44475438b8022) (w 0xfde008887487e7 0x44a200c0111ae1 0x4445a41138022 0x103600888be8817)) (q (w 0x2bf219bc011066d 0x4467c440f8022 0x10960088c8a8837 0x1592217c0110861) (w 0x4459c44318022 0x10d60088b6c8867 0x10ea143c011050d 0x441ef443b8022))) (q (q (w 0xe7e008839e87bf 0x1c3a165c0110595 0x4460b443d8022 0x526008814888b7) (w 0x822020c0110081 0x4410742098022 0x7a600881e8841f 0x5a108c0110421)) (q (w 0x2ffc66c40118022 0x389c03180be802f 0x13d450540bf82b6 0x2d5c58187e088d3) (w 0xc741a4828f0c86 0x11ce268800c88db 0x62a234c35b08d1 0xd2c321831d027a)))) (q (q (q (w 0x73618d81cc8317 0x209a23ac2491271 0xc223cc8471346 0x11da018c06b07ae) (w 0x386421e44778c06 0xcde19b8992887b 0x3c33f82d10d85 0x260c125824511c6)) (q (w 0xa140098cc70abe 0x1b5421a8653087e 0x91626a84a48027 0x111c22a8e2300a9) (w 0xaba125c1ad0742 0x212129c2531886 0xee470b42858696 0x24da157c15700f2))) (q (q (w 0xc64186825319da 0xec157842100f2 0x23c430786191872 0x2b3c46f820d109a) (w 0x20ac20d80d31a4e 0x1c2c064892f050a 0x27bc4a387d30c3e 0xb1a129c9171292)) (q (w 0xc7433689770a42 0x27bc1a5825305a3 0x94e48b894909e2 0x10ba063c0c701ad) (w 0x35e27080d31a4e 0x268c186c0e71099 0x10be12988d31292 0x23c41dc8c391c2d))))) (q (q (q (q (w 0x237c693820d00f2 0x269c4a3870b159e 0x39c21080d3109a 0x1204483842f1056) (w 0x245c4a4825311a6 0x238c17f8a2884a7 0x262c3078d1d0466 0x1c2c4c984330802)) (q (w 0x335c599867908ba 0x171c53142ff8d9a 0x1b3433c84330d7e 0x151453d82328803) (w 0x1e42e4837d1316 0x199c72a8ab714c6 0x2ccc36686790ca6 0x10f425e884c885f))) (q (q (w 0x138459989930616 0x245c0a6861f0e16 0xcde27083368867 0x171c2148a8b08b5) (w 0xbfe36682ff14c6 0x27846dc86711505 0x2cc088443d8ed2 0x1bd438682a90272)) (q (w 0x1c438283250fc2 0xa3c21e8db90b3a 0x1c61a384b90636 0x4466ba827b12e5) (w 0x1c625c828f00e2 0x554105802d14b9 0x4e640482890886 0x13bc4e4834f00e2)))) (q (q (q (w 0x245c49e88ef09d6 0x32449788d31946 0xbfc4a3806b0296 0x55612981571c32) (w 0x20ac4698ca31391 0x1f5c1d68d12864b 0x113c61c868f0822 0x328c48b848f0cde)) (q (w 0x15c221ec4b90636 0x1bbc49b844d0166 0x1e5c5e587470dea 0x238c291867f0f3a) (w 0x10f403884030846 0x245c129893d11de 0xc6c064892f051e 0xcfc4a384b902ae))) (q (q (w 0xa3c08888d30682 0x4e44a384b911a6 0x386417f8155064a 0x52c129806b02ae) (w 0x31c08240719056 0x2024033817901ca 0x1c40f580fd04fa 0x24bc469828f1056)) (q (w 0xe841e640718192 0x40c61c8a5d00c6 0x251a031c25300e2 0x224199882b0866) (w 0x245c1298063109a 0x18e469828f1946 0x238c52e83a1082d 0x20ac42684210206)))))) (q (q (q (q (q (w 0x5cc0b8816d1012 0x241a031c25300c6 0x245c03180718902 0x73c10d88f480c7) (w 0x3f6129806300d6 0xf7c5e7840f14c5 0x1c2c200842f1862 0x82a088c45d0ca6)) (q (w 0x202447a84430742 0x12e43e1875115da 0x3f40d0882b0636 0x4444a380c9125e) (w 0x23d209cc25300c6 0x24bc40984ab0f0e 0x251c18e80fd0192 0x55612980630222))) (q (q (w 0x110c0e7cbd111e9 0xdec404827302fa 0x5b40aa87511066 0x4e418e80e7109a) (w 0x94c07e8111128e 0x18e48b807100c6 0x3f627c810d0929 0x14dc29e83ed1c51)) (q (w 0x4e62e68e68821b 0x312409a82971c79 0x14d20aac17b0daa 0x362c0b0808b174a) (w 0x2024222828900ca 0x5544a4829302de 0x234c0bd813f128e 0x2132045c063124a)))) (q (q (q (w 0x234c48b808b0112 0x2c8c71e85348117 0x5fc065802d1a62 0x297406981c109aa) (w 0x432016c063124a 0x1fb456b89490daa 0xb44268de70e8e 0x13540e08e15128e)) (q (w 0x245c045882b02fe 0xb64698063124a 0x179200ec4bf0039 0x9cc2db89610dfa) (w 0x105462982430e7e 0x1b6c4a3831d0cda 0x5ec24e86b91292 0x10fc20888d3051e))) (q (q (w 0x22e031892500d6 0x25240bf86d50d71 0x1f4c1c98ad71056 0x1d1c3f6802d120e) (w 0x22c4268de70692 0x234c21f806b0822 0xb60318925122e 0x1dda045c0e300f9)) (q (w 0x14c1de40cb867e 0x2b40ed82db1292 0xe840198907042a 0x20ac42688f501d2) (w 0xdb40738cd90822 0xb4173843f00d6 0xb60318925122e 0x60c4268af51011))))) (q (q (q (q (w 0x18c492891702f6 0x258420f410d805a 0x385439f894713fa 0x2494415810d082a) (w 0x2022086c28f00c6 0x21a0aace290cc2 0x134c30f416182d2 0x446088861e8487)) (q (w 0x1b5409a8e290cc1 0x12b449742538306 0x1a3c0dc87e08527 0xb6e51089468373) (w 0x10fc29a84ab0371 0x32414986808373 0x1d444fe8703120e 0x34c413e816f06f6))) (q (q (w 0x251c194866d0372 0x2494016817b023e 0x20ac404894900c6 0x32dc2fc82c68527) (w 0x24bc18d827d06a2 0x27bc016861f0192 0x59c48b894909fe 0x20244158293109a)) (q (w 0xb4149884d05b6 0xa4e40489171292 0x62c16dc0e711a5 0x10fc0168c1f0956) (w 0x24947468947024e 0x2972093c14b00c6 0x49c17fcd31073a 0x249414981279292)))) (q (q (q (w 0x2884426432580c6 0xa4c7468947064a 0x18c492802d1012 0x241a149c9171292) (w 0x3940828397018e 0x252401681eb0492 0x60c08f894700ce 0x234c03189250526)) (q (w 0x4341c9890681cb 0x234c072884d06b6 0x39641589171292 0xca407281610619) (w 0x47c4a389171056 0x18c49282930306 0x49c49240e59292 0x2ba086c0e500c6))) (q (q (w 0x60c08f894706b6 0x13fc03189250526 0x245c4a4810d109a 0xdcc13981ce815f) (w 0x2b5c1a887ed0eae 0x213405788d3063a 0x47c4a380e5021a 0x252414984410306)) (q (w 0x2be0318925122e 0x1b0a072c27f122d 0xe3c24d846b0196 0x33642738449017a) (w 0x245c064815b120e 0x14cc255882b0636 0x249421f80af0daa 0x260c5d240cb80c6))))))))) (q (q (q (q (q (q (q (q (w 0x43621f86d50a66 0x16dc1d785851309 0x1b14584893717ce 0xd3450f86f30022) (w 0x26fc3988739067e 0x43448380bd11a2 0x23bc065892f0342 0xc6c0b38917127a)) (q (w 0x9f407281110ca6 0x20ac24e884d005a 0x2bc36a85330956 0x3dc0318925087e) (w 0x38a41ce88f48197 0x9f407280cb01ef 0x2bc24e884d005a 0x32e4158063124a))) (q (q (w 0x141c03b80431229 0x7ea072c6d51996 0x4402789370b0a 0xdc4600833f0dca) (w 0x4dc037810904fa 0x1c8437987510276 0xab439b873913fa 0x39449781a100da)) (q (w 0xca41fa8449017a 0x251c71484ab120e 0x250c66589cd049e 0x24f447781670196) (w 0x213436a802d122e 0x18c49280af093a 0x124075402d9056 0x38a41fe83f504ca)))) (q (q (q (w 0x1d6c3308943138e 0x2024033818304a6 0x1b5424e843f005a 0xb60318925015e) (w 0x5fc0c78df11995 0x2bc36a802d0093 0x26da016c063124a 0xa1449d4063979a)) (q (w 0x1b6016802f1c8a 0x1960c1806503e1 0x622037c17505ed 0x2be14781cb155a) (w 0x1cfa05ec6d11329 0x2c9c00640cb8326 0x39609a8297043e 0x24ca084cd9b0335))) (q (q (w 0x1b744ca410d8192 0x30c2088c0c9123a 0x14c2e3811f9516 0x24ec05e8900824f) (w 0x3a6c40e40bd805e 0x34c03741378f42 0x1b5c2708a0080df 0x34c49c830b13e6)) (q (w 0x211c23c89a70076 0x2b3a09dc02d005e 0x206418584e11402 0x18c41c89a30076) (w 0x209a01dc02d0dae 0x24e4036813b0836 0xb0c016802f1276 0x360c35b406d8036))))) (q (q (q (q (w 0x24ea09dc02f1272 0x56e016802f08ea 0x8bc3d3871d003d 0x161471b80031162) (w 0x72c2d0810d0342 0x1a1c00d831d02b6 0xbc18188cc8007 0x59e1818312803f)) (q (w 0x260440085b70d91 0x1fb42338b450d6a 0x1d1c33586210e9e 0x297c6ca890912ba) (w 0x13c41a585a11396 0x72c147801b1216 0xb4017890104c6 0x73e36e873a8327))) (q (q (w 0x39636e817b01c9 0x211c71b899f1bcd 0x6c016802f1256 0xc6018802c83f7) (w 0xc2c088879f03f5 0x25bc5ae860f0b36 0x4fc70a80ff1a4a 0x66c08484d3039e)) (q (w 0xc4016804d0dba 0x272c30780ca81ff 0x189408681110cda 0x72c18e828f005a) (w 0xc6018868702b6 0xc7456b88b10fcd 0x12ac69f8a5e8197 0xa3c1a5818b0cda)))) (q (q (q (w 0x2f946418240839f 0x1b7429b85030dba 0x5fc50e825b02fe 0xb40178136843f) (w 0x232a09bc5850342 0x8be65482eb1486 0x1b8a10fc6dd043d 0x1fa4021800d017e)) (q (w 0x34ac0bd8e8f139a 0x10fc01686dd005e 0x30b404984688087 0x213c255833d1016) (w 0x1bc668816502fa 0x183c416825d01a6 0x3654563828500d6 0x120417982ef05ea))) (q (q (w 0x190401683d7009a 0xd2c168834b0036 0xb41eb804d09e2 0x20e2037c01b0c82) (w 0x183c4d381ad1106 0x18941818ac711aa 0x1204097806f04c6 0xf5c02682f505de)) (q (w 0xe52037c01b005a 0x1e8c53c8dcd0046 0x1d7c5ab8a4b0fba 0x32ec1a288b9040a) (w 0x22c407a87e71772 0x9a404788248127 0x1d3c22581cd0192 0x27f43d087210f5a)))))) (q (q (q (q (q (w 0x1db439f874312ba 0xd2c037802d00da 0x64c037406d825e 0x22b4214811a811f) (w 0x1de436b8585026e 0x3d601686b70c1e 0x110c33b81790135 0xdec3fd827300ce)) (q (w 0x5c407a87511066 0x6b43bc8e631032 0x1adc01d860f0836 0x59c62788d50dae) (w 0x4bc037806d0276 0xee016808f0c4a 0x15042c2858f0125 0xc7400f81670342))) (q (q (w 0x23c01d866d0006 0xb409784f10c82 0xe037801b01e6 0xbc07f89ad1201) (w 0xb4001819b009a 0x98c1c380968077 0x1b740cd81090076 0xee0168003009a)) (q (w 0xc4485843f039d 0x6c0ad80510396 0xc02686dd00de 0xec18e8687005a) (w 0x161406588388063 0x235c00f816701ca 0x18c01d803104c6 0xb4001804d0dba)))) (q (q (q (w 0x2ba001c06f0036 0x56c3e9818b08ca 0x1bc00d8003029a 0x20341398a06803f) (w 0xf2c20c80670bd2 0x3a3c3f48a39001a 0x2574729874f02fe 0xa2c6f38349151a)) (q (w 0x34a447388510c1a 0x24cc21f8043017e 0xbc0ad8051003e 0xc740a6845d00de) (w 0x120402686dd0fa6 0x7e016801b0006 0x2cfc40c84ab031d 0x10c1758839015a))) (q (q (w 0xc7422e806f1656 0x120402686dd0fa6 0x7c016801b0006 0xc451888d68063) (w 0xc240804d003e 0x3334001c01b005a 0x33741aa401f805a 0xc6001802d003e)) (q (w 0x265435d805111fd 0x2f4018831d1952 0x1b44356801b0902 0xc05c8a430c96) (w 0xc6c0284031805a 0x6c05e88ff103e 0x2e4521864b0d5a 0xc018804d043e))))) (q (q (q (q (w 0x7ea01dc01f005a 0x22ac05c8a43093a 0x87c00d803b029a 0xb40018031009a) (w 0x127454688448087 0x22ac02180510d3a 0x290c00d803b029a 0xc4026821f0172)) (q (w 0x233201dc02d0006 0x95a021c02f139e 0x260c175873508c6 0x22ac0218ca9087e) (w 0xec131822f029a 0xc4026821f003e 0x6c0018a430172 0x24e2001c02d005e))) (q (q (w 0x94410401f9102 0x74c16f402d905a 0x1ff4012894a8063 0xc9c2cf81e48077) (w 0x14621c82028087 0x1a62031c3b311a9 0x652036c3270476 0x46a037c0030c6e)) (q (w 0x152c3b5408f89ba 0x1f4437a87c9054e 0x33ec2e682268127 0x6646918930812f) (w 0x244a04dca6b1c6e 0x1c12f40af84aa 0x484169891a817b 0xc05e8885004a)))) (q (q (q (w 0x32e003890a817f 0x39604b81030019 0x25843e886f500d9 0x2d46b9406d8f92) (w 0x45400640b592c2 0x1a04096847700f2 0x16745f640f589aa 0x5dc07a40ff87ca)) (q (w 0x9143f9823c81eb 0x1a0426a80f510a2 0x3426284a48213 0x20bc40789830a16) (w 0x45634080c90212 0x12944c184c508e5 0x1b4062411b8192 0x1b63e886f50f92))) (q (q (w 0x31642280f51049 0x1f466c8b691311 0x4be24280028243 0x1f443e486f50609) (w 0x4de00185890cb6 0x15cc0788c450719 0x1954173806b03e2 0x4ee48880f183b6)) (q (w 0xf4c026818d0ae5 0x720adc1db00d6 0x1ac66c8827071e 0x56c48f890106da) (w 0x56c00f401d8276 0x30200ec01d0006 0x69c51f86ff1a9e 0x122415382a90f12))))))) (q (q (q (q (q (q (w 0x30a448d834b070a 0xedc050831d001a 0x26ec090828f0742 0x243c4638ca319b2) (w 0x740018657009a 0x24640ab845d00d6 0x74001804d056a 0x1dbc3ee81e48183)) (q (w 0xaa42a4854d08c2 0xc741a58385054e 0x23ec48d828f0cda 0x1c637890f118e) (w 0x30600e80c10006 0x13409dc03d1231 0x362a060c0c102b7 0x30448841678512))) (q (q (w 0x11942368a3e8183 0xc741a583850552 0x56c48d88e7051e 0x1c47d804d118e) (w 0x34120bbc0030192 0x740bb418b83d2 0x16c5f7401d8182 0xedc21383ca80b7)) (q (w 0x30c08b81448183 0x246c17c88408187 0xdb410880e71042 0x55c00641178006) (w 0x74448d80071852 0x45c4638ca30cb6 0xc32b806b0182 0x1340ad891101e6)))) (q (q (q (w 0x654001401d803a 0x145418589ae822f 0x141c0c54095812a 0x59c4544145885a) (w 0x4a441c8091010e 0x180430281e107e6 0x115c00684c508e2 0x336406383b70012)) (q (w 0x10fc4dd81570242 0x13418e806b10be 0x38c0904009803a 0x13400488d502ef) (w 0x26001801d004a 0x38c03080170429 0xb9c0ed8b7301d2 0x134241800904e2))) (q (q (w 0x1f82004c003003a 0x21142a68abb059e 0x3860708120802f 0xe1432d8a6b002e) (w 0x19b40e8831d160e 0x74026863b01e6 0x17c200bc34b0006 0x25ac23f87470fda)) (q (w 0xeb40708b2919ce 0x1ab431d806b1376 0x5c1a58003004a 0x5e004801d009a) (w 0xc741c281250cb5 0x18ec079866d03a2 0x25a2074c34b0006 0xe2435c808902f6))))) (q (q (q (q (w 0x1b6c035843f1376 0x13424180e906aa 0x5c47f8003003a 0xc00e84830012) (w 0x10fc0ab8a908013 0x5dc46b86d50b82 0x59a00bc0030196 0x5ac0f0880d0122)) (q (w 0x11c419986010c0a 0x30a4262803b10a2 0x31c1db800d00f2 0x1ac42f89bb02ae) (w 0x38400184830196 0x5c00184830196 0x120c00480cb004a 0x26001801d009a))) (q (q (w 0xc05880d31335 0x1b540a28076802f 0x246064800880ef 0x2dca070c1dd17e9) (w 0xc13880e991ce 0x1ffc044883e8243 0xc241817f02f6 0xd54583897a8113)) (q (w 0x239c4dd86b90db6 0x224003890b00d6 0xc24180090242 0x2600e804d0122) (w 0xf2c0938b7d0779 0x10fc0ab86d50236 0x58449d809180d6 0x39c1b68847104e)))) (q (q (q (w 0xc7402688591102 0xc00e8009003e 0x2c1c18088468243 0x4964668003003e) (w 0x24ec08d8b7d1455 0x55c1e5821b024a 0x2442c8881087e 0x1ac00e804d0006)) (q (w 0x3c446340098242 0xc2b38009090a 0xc2428008803b 0x153428f83be81e3) (w 0x199c48d412190fa 0xcfc1098a7e824b 0xc6c001863d024a 0x49600e85670012))) (q (q (w 0x2b3c30c8cfb00f1 0x246c09288210842 0x25c559800c824b 0xbec0e18377067e) (w 0x1944001801d0c7a 0x240b885c102ae 0x6ec05140978ace 0x21041a485571722)) (q (w 0x159c00484b9012e 0x246418e891b051e 0x74064890f024a 0xedc61b40978006) (w 0x40c612815f02c6 0x2102051c5c101ca 0x25c41080a3106e 0x49448c831d02ae)))))) (q (q (q (q (q (w 0xa3c2b380091236 0x1214001801d0c7a 0x25e00185670012 0xd2c001863d0109) (w 0xe2c09585d2810b 0x349c307861900f2 0xb42108acf11be 0x196a051c0031232)) (q (w 0x16f41c282a70242 0x243c04280a3063a 0xa3c2b3800901e6 0xd2c06480030c7a) (w 0xc242801d012e 0x6ba00ec5670012 0x365c00440858056 0x76001801d0ace))) (q (q (w 0x96204bc6eb1155 0x3cc09980b517be 0xc4f380b312c2 0x8dc2b840a3863a) (w 0x2cc05187f51a1a 0x29ac14a8021022a 0x1d1c37a89611bce 0x279c3e887c90eae)) (q (w 0xa3c079865b002e 0xc01280f1063a 0x260c2818c028043 0xd742c1811b02ae) (w 0x1e04097804d0042 0x9407880c9003a 0x15c41ed40218006 0x20b44f3844d0166)))) (q (q (q (w 0x4bc02686eb012e 0x1bd46f38df7109e 0x9a432d87d10e8e 0x840d280af1296) (w 0x743c080f301e2 0x860018025051e 0x70c0078273032d 0x29ac0cc86af0436)) (q (w 0x1d1c3ab806b063a 0x196c3e886f5051e 0x2444064890f0b06 0xc00e87810042) (w 0x37dc07983ba801f 0xc2c05d4097851e 0x5b41a487bd1706 0xd7c4208447071e))) (q (q (w 0xb4270841b159e 0x246405f862b012e 0x1bd43ab8913001e 0x1d1c5f587c90f42) (w 0x196c3e385410fa2 0x1e04064890f0b06 0x740108911051e 0x22c0f8400f8006)) (q (w 0x4d450e800c8043 0x22e36a817b052e 0x10fc5be8a2b0795 0x55c097804d0236) (w 0x94007801d11ae 0x21204bc06b0006 0xb9c035845d0122 0xc7401287f504e6))))) (q (q (q (q (w 0x134173802102ca 0xc00e8781025e 0x2441ae4085812e 0x25c097804d010a) (w 0x3240018025003a 0x1ac10d83ee810b 0x7404280630123 0xcda042c003001e)) (q (w 0x151414f40978c56 0x1e41be898b0672 0x2adc72a83910a5a 0xc6c53f833f1766) (w 0x2ccc36680971042 0x25e33c862b0ca6 0x214463801d0121 0x4cc261400f801e))) (q (q (w 0x162c1f584fd09ee 0xb74271889f1706 0xd2c18e80f30006 0x246097845d010b) (w 0x2c1c04883c91821 0x1e0400780c900d6 0xe92048c003003a 0x2b5c41c817b0252)) (q (w 0x10fc3e384ab12ea 0xc7432d84e302ae 0x4bc02680911b3e 0x3c001801d0f02) (w 0x65403140918192 0x1e0404881a50006 0xc012800f003a 0x35844ba83808123)))) (q (q (q (w 0xd143e3859d095e 0xb74271827704f6 0x3cc3fa8b830cb6 0x211460880030cda) (w 0x21c424880f0fe2 0xdb403280e7063a 0x5940978009009a 0x743c080c90042)) (q (w 0x244173800f0006 0x20b417c884e80cb 0x4bc026836d01ce 0x1940d28091001e) (w 0x1960018025003a 0x167404984090149 0xb744f3889f06d6 0x32448785830cb6))) (q (q (w 0x244c22e828f0696 0x24618e80030cda 0x160c049cb87040d 0x324010890f02ca) (w 0xc7404888c705ce 0x244400780030f02 0x45a010c01d00ca 0x244400785830f02)) (q (w 0xc03280c9121e 0xbe41034091803a 0x246406b8821001e 0x160c010809100c6) (w 0x244400180c9121e 0x1fe2007c01d00ca 0xc00e800f01aa 0x23fc1d1897a8043)))))))) (q (q (q (q (q (w 0x2c1c042858319b2 0x2402682710906 0x3c00e8781025e 0x26001802100d6) (w 0x10fc66c8a390821 0x4bc44280890db6 0xc004835500c6 0x20fa004c06b001e)) (q (w 0xdb407387ff02c2 0x4bc0268483063a 0x84004800f0006 0x160c07484c680cb) (w 0x39c3ff896d05f2 0x1f4c097888506da 0xc0328355003e 0x84004800f003a))) (q (q (w 0xde404e84a08013 0x8618e828f0cda 0x34b4274856b14bd 0x12ac232845f0a6a) (w 0x1ac21f806f0042 0x20a4486827302fe 0x3cc0c3831d0696 0x208414789110f02)) (q (w 0x35448d866d0856 0x3c47d8003003a 0x5a453740218012 0x39c3ff8841097e) (w 0xc74243890d06da 0x3c06a891b11f6 0x844638003003a 0xf44a9401d8012)))) (q (q (q (w 0x3c00e83550012 0xa3c47c40098006 0x3e32d87d10e8e 0xa00ec2f90005) (w 0x213a010c00906b2 0xf60018841004a 0xc0048c07003d 0x3c00140658fa2)) (q (w 0x106c0678e36801f 0x3240048919121e 0x5d45648db080df 0x9404d80171156) (w 0xc004806500de 0x3c01e87d10dea 0x195c651865b03d6 0x3e00180630012))) (q (q (w 0x38dc032c0c9121d 0x1f4437a8009063a 0x195c651865b025e 0x14644a88003001e) (w 0xea451f406f8006 0x50c1a4890f0f0a 0x1f4437a813d063a 0x2432d87c912c2)) (q (w 0x2092042c28f0006 0x3e401481c10fca 0x2cc6058cad020a 0x29ac0cc80010142) (w 0x5c0a183470682 0x4f446c831d0312 0x25843e886f50e8e 0xc004865b0f92))))) (q (q (q (q (w 0x214147804d0d0e 0x1f244b082fd03d6 0x2432b8ca30cb6 0x60378003001e) (w 0x328c00081430625 0x3c00180090cae 0x3e06488448003 0x5e064807b0189)) (q (w 0x9c432b8ca30329 0xc00080070ffa 0xa606488fa8003 0xe3c2018a790445) (w 0x1a41f38a590632 0xf4456835f00f2 0x106c2708acf0842 0x1f243d087d10eae))) (q (q (w 0x18dc32d87c712ea 0xf2034c0030012 0x2084037c01d01ce 0x222448c800100d2) (w 0x23ec48c80030052 0x285c16c4029809a 0x3241048889012e 0xa448d80030c56)) (q (w 0x13447d89190002 0x1a606488888053 0xc4aa813b0051 0xb9448740298276) (w 0x27f438f82310b82 0x18d42f987270f02 0x20cc3fa87510ea6 0xc004827d02e6)))) (q (q (w 0x12d2042c029063a 0x15cc044c3a1082e 0x208400080851006 0x21424388fa810b) (w 0x22042c04d0006 0x19418e800303da 0x208401481c1071e 0x11940364085810a)) (q (w 0x1f443ab8413026e 0x23ec18e84e30976 0x1c9c32d87c712ea 0x1c3fe80290012) (w 0x42c003010a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,12214665269),(1,983093),(2,1823994134176776196),(3,17114497145),(4,434216),(5,5172554243986944121212337986248756),(6,14631420108),(7,117108592377886),(8,140203236532414),(9,5172638445672678640605008084533288),(10,125906430115892),(11,1013427020857851932),(12,12281348129),(13,983126),(14,572014330837721117),(15,126452159684710),(16,531481934191370257),(18,139102516093015),(20,68176700948533),(21,139649050722388),(22,959352490859372572),(23,2040039),(24,74355948497810652570968104),(27,15238406790593871536159),(28,7646782890897227670525416539783209),(29,1143983582907146327),(30,959353590370443294),(32,125904617898024),(33,14020097521898190446637),(35,846777893941313576),(36,9445881519998812528760),(37,69520577260744911948415016),(38,1835104),(40,15101280465),(41,140202833731774),(42,981893583572369541),(43,9195020328),(44,69520023849405603923410984),(45,5071159541033579993124540886704262),(46,584376917663376681137812709417),(47,207266465112102),(48,9195003944),(49,100063880618038),(50,14295007318),(52,139102516093028),(53,1122344),(54,113945870635098974840012820),(55,64382051974835310625726493),(56,1117009263874285655),(57,16711606324),(58,779210707002597512),(59,140203236565217),(60,117112150016204),(61,1026937823028871196),(62,9799016488),(66,57180376440860),(67,4686035992508430024735),(68,117108525637765),(69,140202833780895),(71,139103053717710),(73,55313042265356742257246240),(74,11807055741588654252087),(83,828757448319205416),(84,1491011),(85,7707843075319765066406325224685620),(86,572004987136368669),(91,65139433208095542119279471879978074158),(92,17114800168),(94,139102449025145),(96,127008694198408),(97,8117553784115428565139),(99,14295408774),(100,1876181),(101,116556689252436),(102,117107988783156),(104,125899853168680),(108,14295408692),(109,9076897089582066278533),(110,117108525670452),(111,117107988668468),(112,1108012517093859368),(116,1031448023954546772),(117,13289160849),(118,38387896309794898530533407),(121,67),(122,1013427024818315412),(123,9408956494009484107896),(124,9798992004),(126,1032479775090480891390486372381),(127,940942028867070225683328049229),(128,1153051260872089776),(129,1148538315798208669),(131,4685968447862754172966),(132,8301994186211524067358),(133,1445725305213214751),(134,139652271947876),(135,123705594642472),(136,1121531561440477280),(137,9408636702147627589684),(140,1499268),(142,5111724359634686218524970929528877),(143,9445881514500113817783),(145,139103590686806),(150,1013430876330262687),(151,6510272565),(154,1153045213960839328),(156,140203236384934),(157,15100510294),(159,139103322153119),(161,64379912125497863817306153),(163,12986944728738600452125),(164,120960574742580),(166,16979255381),(168,9482765981703577468980),(169,1387137825643929620),(170,77380661411830275389718544),(171,14295867432),(172,140203235794984),(173,8322285654),(174,16912449588),(176,4686035992508430016541),(192,15369764985),(200,8117526749872475127860),(207,126456051998839),(212,139103724937380),(213,95118829191208),(215,828759099466383400),(216,90718635196456),(217,125905154768936),(218,636374933117308654118644023336),(219,136354475966550),(220,4564091854560713574305923766394897),(222,1026915284114505769),(223,959382732261097605),(227,17614360255194815450199064448174727207),(228,38387896246749454301323311),(234,96218475716648),(235,1040432680737505320),(236,100616522227752),(237,127005875298344),(239,127008962355252),(241,819750800901324841),(242,1711437685778645052),(243,113945944534688353395449911),(249,5213203264276220065956782671282351),(251,77380661308244186030014624),(254,828758549710569512),(255,1013431976244543645),(256,91820295004200),(261,13960249489),(262,1098998719897116820),(263,57733181584621353059811368),(266,828753601908244520),(267,828759099600601128),(268,1022420481855356980),(270,117107183362100),(273,4095636594410358448172),(276,990909028358987828),(277,120960574447668),(278,38388006895682650913562653),(281,12483674284),(282,1098979475155214388),(284,14020966716627682312237),(287,797227852612673577),(289,1139547060267884664),(292,4686036000754431860777),(293,846824739205122138485692285015),(294,1135023664799686749),(296,138554371768461),(302,959367886438375560),(305,136903425425462),(308,138552760303716),(310,1121499673254854708),(311,959367334869762088),(312,116560447348790),(320,11879702568),(323,12483698833),(324,11879456808),(328,101166076796968),(330,208924121587765),(332,12282388532),(333,12550823988),(334,12013690932),(336,75566940623001156706558099),(337,74357940935334443680751763),(338,2039894),(341,7221300427746963705813745826824212),(343,959382733066395688),(344,950360687451996212),(345,103916265185332),(346,9335065928323394642006),(347,846777896022474804),(348,1441176622521909277),(349,9002857885867223187508),(350,9002839868169239298100),(351,9002857882567748780084),(352,14093884498194169839678),(354,170428463505446),(355,38387896309794898664980512),(357,1013410530331664412),(358,17047486590),(362,954848891298807869),(363,125899853185076),(364,1693492563548250213),(365,136350113136694),(368,36574359943347429515190301),(369,12416639028),(371,12416639016),(372,544994935452770372),(374,12415565864),(375,16711622696),(376,16711622708),(378,16980582440),(379,828750303037915176),(383,1117016417612587128),(384,1302660),(387,1720444885033271351),(388,1040411787466358824),(390,136351723749406),(393,117110202990646),(394,828762947488817288),(395,1711436584052023325),(405,9002853371271070253108),(406,139100906020916),(407,77380550641284494938177735),(408,103915527053364),(410,139100905775156),(413,17181909044),(423,563014828567224352),(425,4095636603756207259692),(426,16913170556),(427,7748194942240917650448755074646060),(433,16712114228),(434,16980549684),(435,4464580470438279503889),(436,8154032906459895627836),(437,4686036011203483729982),(444,4612235508163019161636),(447,563015380537614372),(449,38388007003777839204311069),(461,8228180198765087563912),(462,15101173893),(463,9335047911177784369204),(467,16443416628),(469,1026937276964839556),(472,974903),(474,121510330744989),(478,126457663250566),(480,76171108312835801694470319),(481,106389051217826614836723729),(482,1062963875161702575),(483,136353670103056),(487,101166882275368),(488,86871888371745),(489,100616455356456),(490,16443547700),(491,16711950376),(492,309521584181288433747287777309),(494,7859159749997756579892),(496,990909030104014900),(500,139100905914420),(504,1148557008301629588),(507,7859141735599918260276),(508,4021840609816753848364),(509,9002839868166621528125),(511,7859258800048003850292),(514,85770296279101),(515,7424248318090267637324368723689510),(517,8117526774614909304884),(518,9408979010358151995444),(520,13960265768),(521,115464222261430140369600559),(526,117110606323764),(528,14295867549),(530,120960574546068),(536,14161166473),(538,1153061707239055532),(539,114861382656092462492590124),(541,1099002018432221341),(552,115459130960063595429675039),(553,4612140932570307436576),(557,1153061706232332447),(567,120960574849172),(571,138003474981012),(584,9002857885867558862900),(590,17114603679),(611,1139536058171293783),(625,4686036011203080978492),(630,14093884494344469831742),(648,1099002018432000147),(654,1441185968370737169),(659,140754200477748),(674,15436906723),(694,1135030266232430748),(695,81922609561652),(697,12282003542),(704,8412431456273702166628),(712,959370087072415796),(713,13208422760010325221414),(715,1387177408666705956),(721,1022632168554671295363698581542),(723,134155922612429),(728,1860056470931300383),(735,1648386740299874350),(744,123709756710964),(745,1108012517094457479),(746,9408969982263881269300),(783,139104865648760),(787,9445872477611964604468),(790,9002839868169843277876),(792,623995531322313147284305641524),(816,140752589668497),(820,117110270623796),(832,123709353992340),(834,1121512867863625780),(837,1135037413527888044),(842,7637744768021773295752),(843,9002839868168970739764),(867,98416894984244),(873,116556286443604),(884,1751958533056086060),(890,3547445),(891,15237542063728671211558),(896,886461786547801479550077362208),(904,3514655),(907,1008928926910234782),(908,125906363392052),(913,3547433),(914,1769972931565568044),(915,17046642807),(916,1022420481855488052),(918,1819512527466643500),(919,4095636594410358423596),(921,1022418281489924148),(928,3137847),(931,3547447),(933,136903493189684),(939,3547457),(941,140752589652113),(946,12728730841903350251586),(952,3318105),(958,120960574963764),(959,15503843494),(961,3514711),(963,14765695109),(972,3514721),(976,3416421),(982,3481959),(985,309520676711971306751024947229),(989,794795288506923059197159661597),(994,1139527817807241268),(998,4422080338314117699579800034803847),(1001,8322211925),(1005,4686017987454964072479),(1012,1153045214363517088),(1018,4464643547772372779040),(1022,139652204839033),(1023,116558702518300),(1032,1711436586065633325),(1035,981901280825409657),(1037,38388006895679899986894865),(1038,126034354072493372836585513),(1048,13208413752811003355174),(1053,134698496589876),(1061,828750302298750992),(1068,126458065264742),(1070,140204712501300),(1071,15503990919),(1072,1441184868859109393),(1073,117112082309172),(1076,1153060608197230779),(1080,4686035991408582983709),(1084,101165808263220),(1091,13208364209366676987945),(1092,139103522725988),(1100,73751743860435316169031732),(1103,4686036011203080994878),(1112,1032506372676056076587421311017),(1117,1153060607123234868),(1118,139100503121972),(1120,140754602811568),(1127,1112492474402766900),(1132,1396163716932059167),(1139,15369773189),(1145,1153060607929049247),(1146,136351723847800),(1147,1139527816062410804),(1169,14905446623357811671084),(1178,139103590686896),(1190,959370087072161844),(1192,123157517115446),(1193,15034122361),(1197,123709353992244),(1198,3383607),(1200,3416445),(1202,633902378359559148982603464862),(1204,1139497575264215070),(1205,1544804497485185079),(1206,139102449287198),(1210,3383679),(1211,38388006895682650913603639),(1212,38388006873161902185701407),(1213,116557091602462),(1217,1148556458747240655),(1218,108203214782563847118823494),(1223,17181909176),(1224,2576175541247500710426625423425596),(1230,123709353599109),(1241,1724948479962562591),(1245,15101116552),(1248,1112490274037334068),(1249,136353670201372),(1250,81919253839900),(1253,1396185707164614694),(1254,140752589652128),(1257,117103759966224),(1261,1116974629257904180),(1263,1143996227424780340),(1264,262470492037476332793191841836),(1272,101710597357608),(1273,1139527817807241364),(1288,936845490254913676),(1294,1153061707440578720),(1295,3383655),(1296,4686035992507154948113),(1299,139104194699489),(1307,9445868003702574022853),(1310,13909308957866978517030),(1311,8859074590),(1312,4612172457767900258321),(1319,4686035995257343541280),(1326,136350113235064),(1329,9335169515514951745656),(1345,563017030140674077),(1346,4538430500977466859552),(1353,833265998501306502),(1355,4612235516959716245536),(1362,140752857964720),(1363,4686017987454964064273),(1370,1396163716931960863),(1372,4686035995257209282592),(1373,1711436586065690677),(1379,136905708183736),(1380,101165808459909),(1382,314474553264204520835401515040),(1387,1720444885033213983),(1396,14093884498192760496183),(1397,279253416688271392),(1398,1441220602986995729),(1404,136905708314808),(1416,1720444884832075831),(1429,16711950520),(1433,140204712829133),(1437,1720444884831887391),(1439,4686035995259021262879),(1442,11806488217656794357777),(1445,12215107717),(1446,16711983287),(1448,9482639885311252005000),(1449,515044718053547153251739172996),(1451,1711437685778513980),(1453,1396185710385881129),(1461,1135007172124975158),(1463,1441205210763886623),(1464,14093884498192089202719),(1465,116560514547796),(1467,14093884496545103724606),(1471,1139527260400418844),(1473,4464643547772507095072),(1475,4686017987455769378847),(1480,4464580473187998097437),(1483,9150598491985956544632),(1494,1396214298694893623),(1496,4686035995256873680925),(1504,886400735277397602011667947561),(1509,1148555359436914878),(1515,227057674731575),(1520,14093884496544902029359),(1521,37480722203628425615786028),(1523,136354877857879),(1524,1035953266741813289),(1526,13134568226422474448964),(1529,1720444884764835899),(1534,1441221708136013856),(1535,108312969494662),(1537,1026940575633997924),(1544,8486529181490973843486),(1551,8302034753246812422172),(1556,140203236532443),(1560,140200551833772),(1564,136354073288824),(1565,8781663611061588770958),(1567,1396163716931960851),(1574,12987449133546267705376),(1576,108202698242201285109932073),(1581,1026937276561686660),(1583,13960265861),(1584,4685896366076239020063),(1585,139103523471460),(1586,3800308532600855928864),(1589,139648580722783),(1591,139650191532151),(1592,1441221702901375008),(1593,17114800372),(1608,228702579777574),(1610,206716307046455),(1617,16644489335),(1620,17114800312),(1631,1697926885419704361),(1644,15101100168),(1650,1824004033674256388),(1652,139103590695076),(1654,135255434215631),(1664,1396185707164516383),(1679,9335178530960543547549),(1685,140752589545631),(1688,9150598493085333971064),(1689,9335174021313602404500),(1698,1026937277165666436),(1702,1441221703773904944),(1709,8523251547150365376678),(1713,140203236311206),(1715,1134987379305578550),(1725,37783396506504934216425501),(1736,139104932864184),(1738,1157562007659970644),(1739,14228070497),(1745,4686017995155236642857),(1747,15436726471),(1749,572023680042197033),(1756,1819512527802261548),(1769,77380661429847974045417676),(1773,13134550211474074664996),(1774,88512699531280),(1788,123705862881296),(1792,13135149224309576999010),(1803,13960265863),(1807,1013431426018943123),(1812,9408956494009484279928),(1829,139102919499972)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2752633 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x243c0d0837f0285 0xc00484b90192 0x200a048c0850052 0x1b5457684ab0eb6) (w 0x17b4393875106f2 0x6840a188b10be6 0xc00480c9121e 0x13401480850652)) (q (w 0x1c9c1ec40918122 0xca4048800711f6 0xa60018029010a 0xb0c07180891acd) (w 0xa4242804c810b 0x2a9c01d40898006 0x3d44e6803d0daa 0x5fc001802901a6))) (q (q (w 0x202c004827d09aa 0x2140018029004a 0xa401280010112 0x32016c003005a) (w 0x1b5450e813503ee 0x201c4308016807b 0xc7432d87d10eae 0xa431d81430192)) (q (w 0x22401680090006 0xfe42c0811c802f 0x104c5f9884507d6 0x19b40f28b3b09c6) (w 0xf429a893309d2 0x5fc26a8017088a 0x1d5c064882500f6 0x25d43e489610fa2)))) (q (q (q (w 0xc74012865b0f8e 0xa431d80890286 0x5e01680090006 0xb6001899d0595) (w 0x60c01e806f0075 0x18ec010843f1016 0xc00b8029004a 0xfe2010c0890002)) (q (w 0x1b409882b917fa 0xe0c27184130982 0x1f1c4ba87d10eae 0x24014863b0cb6) (w 0x3201ec3290006 0x1b0c05885030d02 0x10dc2fc866b02a6 0x9e437480530f62))) (q (q (w 0xb841a1833f069a 0x1b54045800f1af6 0x258414a87d10dea 0xf40868653004a) (w 0x8419480891162 0x18ec32d87c9002e 0x400180090052 0x74073896c802f)) (q (w 0x1c485800116fe 0xc0148483002e 0x5c48480890a32 0x600180290906) (w 0x17400ec505102d 0x166c21f812d183e 0x19b434784ab1576 0x5ec3e48961063a))))) (q (q (q (q (w 0x242c0008ad7107e 0x196c3e38975000e 0xa424180090c76 0x22400b80030ffe) (w 0x242c0008547007a 0xa42418017000e 0x8c67240218006 0x207415585970e5a)) (q (w 0x1e8437a81a10086 0x1f443ab84131206 0x1a3c1f587c712ea 0x242c3368abb063a) (w 0x25842418017000e 0xa431d865b0f92 0x600080030012 0x5c000802111fd))) (q (q (w 0x600180290906 0xc000858900d1 0x162403240178012 0x8600480030002) (w 0x9240864023825e 0xf636a8dd28053 0x10fc06386810052 0x161c0648be910be)) (q (w 0x42c4801704d2 0x8c02680090006 0x58401688248053 0x3c340803d021a) (w 0x217c21f80e7018e 0xc4c18e80c917d2 0x84011804d0052 0x42c4801704d2)))) (q (q (q (w 0x365c007c0090006 0x8fc49a40178006 0x5c02688e70352 0x42c38355003e) (w 0x7e00780090006 0x7c13882490ff9 0x1c00480010b0e 0x243a00fc003001e)) (q (w 0x7c010c8ff0906 0x3c00480010b12 0x239c2b9401f8006 0x8e00b804d003e) (w 0x134011848301d1 0x7c001800f002e 0x42c4800f0042 0x347a000c0030012))) (q (q (w 0xf72001c001066a 0x37419a87c50c3a 0x11dc00140098002 0xe00080dd09c2) (w 0x3e000832d10d1 0x2ae200bc00101a1 0xf7200fc32302e2 0x272c0fa828d0332)) (q (w 0xc44111872f038a 0x25844c882390616 0x32fc3ab87470e46 0x196c2c687d10f92) (w 0x19b416180a906d6 0x86000834b0c86 0x5d4089800b0601 0x248a005c0010206)))))) (q (q (q (q (q (w 0x8e16282c9038a 0xa622784af01f9 0x414e80cd0579 0x2ff41ab8306805b) (w 0xda201ec66d18e2 0x416b404396d6 0x17627a80ec80a7 0x7a032cddd1095)) (q (w 0x13541f0401f8972 0x25742d140698002 0x1be00082ec80db 0x16607c806100b1) (w 0xdd43a785f90ded 0x1ee0b883231506 0x21628c80c9036d 0x1ca402b81fd07d1))) (q (q (w 0x8d40d48ce900b2 0x22600081b307aa 0x32403884850109 0x365419d4085810a) (w 0x1f4c00d408b8002 0x21432b80c90116 0x6cc03581b48123 0x19204bc00107aa)) (q (w 0x206c00f8d01138a 0x1fb43a380970396 0x54485860d15d2 0x1a1419d8ca915f2) (w 0x195c06486d304c6 0x120400a401f8002 0x214048801f05e2 0x1f4c152401f8002)))) (q (q (q (w 0x191c6d1804080cb 0x21600080c90196 0x70c400816f15d5 0x6bc10a82730512) (w 0xbb411a805900ae 0xd2c2b383d50366 0x324042881f0196 0x3240658dab0002)) (q (w 0x3243428b2a810b 0xa4440040918002 0x166c3368a9702de 0x15740ae881f05aa) (w 0x6cc17680890082 0x24448380cb07aa 0x4064801f11fa 0x8cc2e28a268113))) (q (q (w 0x77c0ae86db001e 0xc2c06140978002 0x7bc3bf8d4d102e 0x7204dc17f0386) (w 0x26c55a883f025a 0x227c3f687570e8e 0x14d407c84e916ee 0x10fc42f85a711f6)) (q (w 0x19b41a583d511ce 0x32447e817f0196 0x32400f89010002 0x30ec29285e8803b) (w 0x1dfc0f1826b04c2 0x170c216885f076e 0x1364264800d013b 0x240400f88fd003a))))) (q (q (q (q (w 0x5844bd401d8192 0x207c16a88e711f6 0x150c0448097003a 0x32c042834b1202) (w 0x32447e8091120e 0x415e401d803e 0x22600082ba810b 0xada048c001057d)) (q (w 0x406e40978002 0x28e00082b28143 0xa72052c00101bd 0x41b140af8002) (w 0x2ce00083648163 0xf5205ac001074d 0x414c40bb8002 0x30e000829a817f))) (q (q (w 0x1df2062c0011389 0x44ed40cd8002 0x34600089f0819f 0x1a12069c0010921) (w 0x419840d58002 0x376000862681af 0x18c206fc0010c59 0x41f440e38002)) (q (w 0x3a6000869681cb 0x1b1a076c0010e65 0x42ea40f18002 0x40e000883a81fb) (w 0x218a086c00110b9 0x41fb41138002 0x45e0008878822b 0x54208dc00104d9)))) (q (q (q (w 0x444c411d8002 0x496000840a8243 0x22ea093c0010e95 0x438c41298002) (w 0x4b600088bc8257 0x233a097c0010819 0x44ef41318002 0x4d600085908267)) (q (w 0xffa09bc0010455 0x44a6413d8002 0x36600080d88287 0xac20a2c00102b9) (w 0x433441518002 0x1ce000807282a7 0x8720aec0010add 0x40c8415f8002))) (q (q (w 0x59e000895a82c7 0xf820b5c00103bd 0x447b41778002 0x61e00085d08307) (w 0xb8a0c4c0010a4d 0x4178418b8002 0x63e0008228831b 0x520c8c0010655)) (q (w 0x41cf40158002 0x65600089c08327 0x8620cbc0010365 0x40d8419b8002) (w 0x6600080188343 0x6aa0a4c0010291 0x411a41a58002 0x1060008040834f))))))) (q (q (q (q (q (q (w 0x11a0d4c0010839 0x408740478002 0x29e00080a6821f 0xf72055c0010155) (w 0x413741ab8002 0x743e9815a8003 0x26ec026415b803e 0x69c02c80570096)) (q (w 0x159c00f80bb00de 0x7c026404b832e 0x1ff402f865a80af 0x72c32380070b0e) (w 0x17e4d98b7080b3 0xc020cbc18d1655 0x65c42681a791ce 0x6c0e5834b00be))) (q (q (w 0x12636a8048835b 0x9cc13e8aa502a9 0x270c191816906e2 0x2ad44ae874f0092) (w 0x1b5424e884d0692 0x6b406481971292 0x32402c801b0396 0x12e0ad804b00ae)) (q (w 0x5ec08bc1170601 0x5143e9812282ab 0xc4419083528247 0x56e4c8889f06d6) (w 0x1c8c0fa81990121 0x1f4413a81c50616 0xd2c32d815b1322 0x13a44ae80368123)))) (q (q (q (w 0x26c29a874f147e 0x343ff84c902fe 0x70c0f7877f10e2 0x120c21f80070ffa) (w 0x2dda01bc85f01f2 0x16c27482c50e82 0x217c1a589bb0182 0x1ff4336860b01f6)) (q (w 0x16e42f80f9000e 0x11643f481f30a69 0xa8c0068e1f0466 0x3240bf805b19da) (w 0x5ac2a180150d0e 0x2bc21f80bb0b4e 0x5642f88e701f2 0x9f40b28a111005))) (q (q (w 0x12fc4388ab904e6 0x543ff84050102 0x3e40578091006e 0x169c473843f02ba) (w 0x48c05480bb10be 0x32400387fd18de 0x24440b580171226 0x12c02b801d0906)) (q (w 0x2b40aa884c802b 0x32403780411386 0x5e0cb80771292 0x11fc03383ad1375) (w 0x28844b58809006f 0xd2c0d3884d09fe 0xec40cb80771292 0x65c49b80170892))))) (q (q (q (q (w 0x12c00e81230036 0x8ca00ac01500ae 0x289c49a80dd04ce 0x234a007c6db001e) (w 0x23240648271032e 0x8ca00ac01f002a 0x19430f40178186 0x25ac01b401d86aa)) (q (w 0x190c51084ff078e 0x32c483401f8696 0x245c003891a806f 0x12e240804c8083) (w 0x15ca02dc953120d 0x4ac47a40778256 0xd540c5800e8123 0x3e02b80150192))) (q (q (w 0xdc0c583fb010d 0x6405f80c90176 0x15e00a82c300a6 0x3c02b84830121) (w 0x3e00a82c300a6 0x3e0078b4d0029 0x14e1aa80bd0039 0xc3202bc0770029)) (q (w 0x62c0aa40778906 0x241c41f81810123 0x26e00780150192 0x26c00780770029) (w 0x3e00a8b4d00ae 0x6c48882e9121d 0x166c2ed838f0ba6 0x11bc0b1860f0c32)))) (q (q (q (w 0x4a400489f30006 0xe00784e10142 0x234a00ac07d042d 0x3202bc6370c86) (w 0x4c40cd807d99da 0x3440ab8911041a 0x16242c188210616 0x19b444f8a8300ba)) (q (w 0x5b448780d9016a 0x2f5c3e3405d801e 0x3c4878589192a 0x1140a18bfe8137) (w 0x26418581af0416 0x20463082890886 0x4140538b4b030a 0x26c068806b02ae))) (q (q (w 0x5b402e81450006 0x2104635834b01b2 0x15c35688c70036 0xc02001c8fb009a) (w 0x19c22183cd0742 0x1d5c5a28803008b 0x15e2c48c950fa2 0x3c00d890f01a2)) (q (w 0x6841d0803480bb 0x5d40bc830100fe 0x1ac0ab8117014e 0x17402b803581b2) (w 0x231c00d88fb121e 0xe0268003001e 0x2d405281a10109 0x17601a884080af)))))) (q (q (q (q (q (w 0x24a03fc0010ae5 0x6a4185807f0b12 0x245c007890f0032 0x6da001c00311f6) (w 0x25a001c00308ba 0x50c07c80a50342 0x24e0e581068103 0xaba001c2a50005)) (q (w 0x4dc22a80ef1872 0xee407c4097819a 0x1044066813700f2 0x1f3204cc1570f0e) (w 0x64c0c280810512 0x132c05381050852 0x25c0358157011e 0x1bc0c180d90586))) (q (q (w 0x1bc01a8003004a 0xc0a287d300b6 0x25e197800c8103 0x1ac0ab8c390796) (w 0x36405a820d001e 0x20ac25c822c8137 0x1a1c00184850136 0x1b7c2428481120e)) (q (w 0xc35680810d0e 0x8cc06181348103 0x26e0eb80a701ca 0x75c05380170229) (w 0x2962428002802f 0xf3a053c1a116e5 0x38c6ad40a980de 0x206441380bf03b6)))) (q (q (q (w 0x60008118815f 0xc24288d300e2 0xbd40a240818102 0x10a41e240bb8102) (w 0x37c14083b50d16 0x3c050811502ee 0x10442b68da6817b 0xf4462640c1819a)) (q (w 0x1fac3cc80350182 0xbc00184f1060e 0x1a1c30880bd027a 0x2c417786650c1e) (w 0xef205ec0bb0102 0x2a462d8d4503aa 0x65413980d70342 0x14840628acd0236))) (q (q (w 0x1ac4bb84b9049a 0x1994308834b07f6 0xbc27886410902 0x3c34382ef0162) (w 0x2ec04080bd0006 0xfec59f8838805f 0x183c3088035027a 0xbbc05880730cca)) (q (w 0x2ec040800308ba 0x12041314035805e 0x20401780350006 0x12dc1f18146805f) (w 0x6740048be31056 0xe3c6ed8bed0332 0x13b41d6880901d6 0x1d3c3f68c51168a))))) (q (q (q (q (w 0x25743a387ad0f32 0x1e845ad87430e8a 0x16140498c910b72 0x13c432081cb0a82) (w 0x3c1a58025125e 0x6ac11081bc8013 0xd670b819303c6 0x23c3bf83b70852)) (q (w 0x183c30884710226 0xe6403e4073801e 0x334237861908aa 0x186c62f803480fb) (w 0x1dfc1db8ced0852 0x3c039807d011e 0x40c0048937006b 0xc01287d3019e))) (q (q (w 0xa0c08040098586 0x39c047869f030a 0x3a4725811d00aa 0x4b40c580bf08de) (w 0x9c01981a901ca 0x54c06f81bd02a6 0x2446980bf0316 0x3cc0a28025019e)) (q (w 0xc3e98103005e 0x12144834009801e 0x2600187d30012 0x70c0e5877f126d) (w 0xd2c3f68747058a 0x63a013c4f1060e 0x37c0de8ac90282 0x2fc0c581a902a6)))) (q (q (q (w 0x1084006802711a6 0x117406780b5041a 0xb6c4264027801e 0x12e41918b3f12ee) (w 0xc24280271056 0x1c2004c009005e 0x260048003014a 0x9e36b818d131d)) (q (w 0x2b1a02ac0df0379 0x6f2038c18d0262 0x1c430782470226 0x3640c68ac7024e) (w 0x240178071801e 0x196032808a80e7 0x98c183874116b5 0x195c27884810da6))) (q (q (w 0x24017800300ca 0x18c469400380e6 0x24bc44489308013 0x120402d402f801e) (w 0xe001804c80b7 0x34ca032c00f121d 0x182c30786a50146 0x318c6c884d30222)) (q (w 0x24c405986db005e 0x1ce00780030a32 0x584422817b05ed 0x1bc21d88250646) (w 0x3c06c8003016a 0x22e3208da28103 0x70c3bf81670019 0x120c47f818700be)))))))) (q (q (q (q (q (q (q (w 0x300a02fc00f0006 0x3640b38425013a 0x17c422800f030e 0xb0c1a5808b1256) (w 0xc24188ff0102 0x17e007807300ca 0xfec07380871089 0x232c05f80190316)) (q (w 0x23fc05a807300be 0x17e00780650906 0xa032c0a101e9 0x3c02f892f032e) (w 0x1ce2c180fe80bf 0x20605a806f0875 0x162c28087650911 0x2a5c16384c1095e))) (q (q (w 0x208419181691572 0x117431b80f30a32 0xc040866d0696 0x204037805c8103) (w 0xc16182b5028a 0x72401c89ca8103 0x227c1b584090396 0x20443e887470696)) (q (w 0x162432d87c912c2 0xe602f866d0c6e 0x664050828d0355 0x7140fa88211396) (w 0x56c1b7830b0646 0x204401c803d1322 0x1d1c391896112ea 0x1f243e3858d0eae)))) (q (q (q (w 0x162432d836b0fa2 0xad40a2866d0102 0x3cc00182c30696 0x231a01cc05f0c6e) (w 0xfec1b4403d80fe 0x231c05f818b0292 0xe409d803d0b12 0x17c001845d016a)) (q (w 0xf604a800c8073 0x1ffa040c13b0005 0x18dc0018d7b021e 0x55442040878696) (w 0x1bc00180870127 0x4140b28a4e810f 0x270c202815d097e 0x2164087806b10be))) (q (q (w 0xc1a580870b06 0x23ec037805f0cae 0x56c03989e0810f 0x227c5f0840909f6) (w 0x1e841a887db06d6 0x1d5c5fe87c712ea 0x1f244b088110fa2 0x17c33686370cb6)) (q (w 0x1bc00180738126 0x15ca051c0191226 0x21640ed83d30342 0x21c13880a30b06) (w 0x20401c80f300be 0x20402c81e6810f 0x17c04385890cb6 0x1ca02cc0390c6e))))) (q (q (q (q (w 0x16413880190316 0xc04385891226 0x20401c805f01e6 0xedc00640398036) (w 0x1ce05a843a80b3 0x212a040c10f0005 0xc8c5c1816502de 0x20fc407884f01b2)) (q (w 0x120c1a585b112d2 0xe4320865b0f8e 0x28e2288838810f 0x514255830b09c5) (w 0x29601281490352 0x1b6c3518e0101a5 0x40c33585f50616 0x2b5c59d8b8706aa))) (q (q (w 0x28c00c80a5107e 0x1e840018483010e 0x196c3e389750f92 0x21e01c864100be) (w 0x2960bd80d905ed 0x204054c155010d 0x162040c06f0006 0x16621f841102ce)) (q (w 0x2c600781871822 0x183c255807d104d 0xfec055897902c2 0x1f5c3a388d9051a) (w 0x2c456b85b10fda 0x9406c81450cda 0xc241810f016a 0xc8c04a83548157)))) (q (q (q (w 0x31843a78b4b0756 0x5a427f85b1079a 0x1ffc41f843f00d6 0x120c08782c30156) (w 0x58204ac00f0006 0x51405780ab8646 0x2d401280d90162 0xf4a057c003021e)) (q (w 0x216413881db014e 0x5542418095015e 0x1bc04085830006 0x262040c03900be) (w 0x51204ac243087e 0x20ac42680950156 0x1bc0018073014a 0x2b4087882a814b))) (q (q (w 0x55401c8003109a 0x294483806f0006 0x20aa040c0810072 0xc2c19180890142) (w 0x23cc01e4089816a 0x120c2d8883f1a56 0xc0a286db004a 0x62c09680a8807b)) (q (w 0x1d5c0a2803d00c6 0x162432d87c70fa2 0xe4001864100be 0xc1c27e8020807b) (w 0x162432d87c712ea 0x8601c864100be 0x1a1c07a80430849 0x84051800301b2)))))) (q (q (q (q (q (w 0x196c3e3897501b2 0x17c01c86410b12 0x86040803d0316 0x5540018073010d) (w 0x2042c480030042 0x22c0f3402180be 0xe432085890cb6 0x62c08b404380be)) (q (w 0x20fc0bd804304e2 0x2b5c00184830042 0x196c3e38975007a 0x190402f80810b12) (w 0x42c46940218072 0x20240a483510a3a 0x187c09f875b109a 0xf600186db0486))) (q (q (w 0x8e401187710919 0x1fb43a787d70e8e 0xc28c8ad70b62 0xd2c33680390c82) (w 0x202403386948047 0xc8c5d881b904e6 0x34c4006882b0956 0x19b40b38065084a)) (q (w 0xc0bd818701b2 0x24f422e8023109a 0xe4040803d028a 0x7c42640238042) (w 0x234c01e81450006 0x2f0200fc9070892 0xb143a385850f5e 0x2e5c04e89370396)))) (q (q (q (w 0x234c274847d183e 0x307a021c43f1056 0x18e21f814b05fe 0x2e5c04e8b5b126d) (w 0xb043f6874700c6 0x190402f80030086 0x52c1a5803d028a 0x2044698023003e)) (q (w 0x10e010882b0072 0x19c04f82510bc9 0x16dc007844502f6 0x1f5c40489751622) (w 0x21c45ab827304fa 0x7c0218323097e 0xc4698023120e 0x20401e81450cda))) (q (q (w 0x20aa00fc0210072 0x1cc044884d02c2 0x62c05f80030122 0x62c03383148047) (w 0x2b4404882b1bf2 0x8c48380031442 0x8c48380770072 0xe401e8145003e)) (q (w 0x21200fc0210102 0x2612010c00f00aa 0x65c00f4023838e 0x25c20840038006) (w 0x1ac5a88098803f 0x59c00f843f01b2 0x7e007843f030e 0x24cc0038485123a))))) (q (q (q (q (w 0x3c037890f098e 0xe6007892f0006 0xf6037806b04b9 0x10e00184071061) (w 0x1ed402181c30029 0x2dbc38082730e4a 0xc7c3ab8a1f0286 0x1f443e3830b061e)) (q (w 0x160c410865b1722 0x159c0cf88c71226 0x243200ac84107a2 0x60c00d8015056a) (w 0x26200ac03900de 0xa2422188c114c6 0x1b340358105030a 0x33c4a480950306))) (q (q (w 0x51400a802500de 0x4d200ac00308ba 0x10e03788c7175a 0x334237839900f1) (w 0x15622e80cf14c6 0x44a02fc08d16a5 0x172031c1a102a2 0x2972032c06f0296)) (q (w 0x1174067806f00c6 0x54032802500c7 0x14c01b4015828a 0x4ba00ac003002a) (w 0x116c047800d0a1a 0x14e59986cd021a 0x10a032c003016d 0xd240b68b830616)))) (q (q (q (w 0x10e463806f00ba 0x1d1c0218487006d 0x159c0cf865b0fa2 0x10e00180390b06) (w 0x20841918b910125 0x10c486806f021e 0xe400a8583118e 0x1c940324039922e)) (q (w 0x5041dc81208087 0x10a404c8411079a 0xf4035820d001a 0x28405a806f0842) (w 0x1a1c037801e807b 0xdc00a8485009a 0x19600180390906 0x1bc242801f0099))) (q (q (w 0x20ac19187b280e7 0x18c4268349007a 0x2f9c00a851900b6 0x19446985670072) (w 0x10444c18da68073 0x159c01c804d087e 0x1944a480150d0e 0x2a0a00ac003001e)) (q (w 0x10201cc323150a 0xa82032c00300fe 0xda03bc0f901fa 0x603280010906) (w 0xc2032c003002a 0x194c17380bf06c2 0x2d406380768063 0x83c06940778ca6))))))) (q (q (q (q (q (q (w 0xb7c01f8c31034a 0x15c08a807703b2 0x194c17380bf016a 0x252402080318062) (w 0x159c2a2801500ca 0x38a201fc00f0006 0x1844a48013073a 0x534240804d0006)) (q (w 0x159c2a28031006e 0x19401f88f51292 0x4e0078003002a 0x3e200ac0031235) (w 0x544076811301c2 0x4cc05a802d032a 0x4c49d80370056 0x54241800300de))) (q (q (w 0x1c035809a802b 0x54009891100de 0xe400f890c8063 0x4140b2803d1042) (w 0x36402e806b0692 0x231c03780311232 0x7e00a8ca3000e 0xc6003802500e5)) (q (w 0x358c3bf83b50249 0xc2422b802d0402 0xc05a801702b2 0x54018801e802f) (w 0x2f2a00fc917002b 0x15b438b80f101c6 0x56403e80fd0136 0x1944031801700d6)))) (q (q (q (w 0x36405a806f1292 0x146400989370006 0x7c28c805b002a 0x24dc0c38058802f) (w 0x5400b89250026 0x28dc0358cd8803f 0x170436a8c2900a2 0x5c4928949126e)) (q (w 0x5400f861f0026 0x400ac003001e 0x83c02340018006 0x694173811900c2) (w 0x76c6ad89491862 0x5417380bf126e 0x600180130002 0xc00083d70599))) (q (q (w 0xb32000c0010172 0x9c01740138006 0x1b340944015828a 0x1d1c1a482c4802f) (w 0xb6402987d11082 0x40e58567122e 0x10a41258b52803f 0x20c033802500aa)) (q (w 0x1c443c18809029e 0x31943a2827304fa 0x21341a48ab509e6 0x4340298b3302e2) (w 0x191c00f80251056 0x40a2804d0396 0x9e06c8034803f 0x24da016c0011222))))) (q (q (q (q (w 0x7c0168025004e 0x540a28103002e 0x62200ac0010026 0x2200bc64b0da2) (w 0x260098017002a 0xc01b80d51951 0x24bc242890e802b 0xd040214017801e)) (q (w 0x72c51e82c5068e 0x1d1c2c489130a82 0x43e38a1f0fa2 0x78c13083c0803f) (w 0x24443bf83b71c2e 0x100c21485c7003e 0x196c1068421001a 0x1a1c05a89170b12))) (q (q (w 0x40078ca30142 0x68c0278004803f 0x1d1c0fa81f9187e 0x221c03687af0e36) (w 0x36e439287b50b7e 0x213421284ab08a6 0x2bac1a783470692 0x24f40e585850142)) (q (w 0x5cc001800104fa 0x8cc143805e800b 0x1d45a581bd0322 0x20240be80670016) (w 0x30e40068403000a 0x3cc242820d0842 0x7c65180a1016a 0x3c0008015002e)))) (q (q (q (w 0x78c54983c0800b 0xedc30d8e170042 0x3406d8ced0272 0x108432885c11872) (w 0x142428937041a 0x5c34380b5003e 0x400780150142 0x2e4413e89d2800b)) (q (w 0x208420281710fea 0x245c00085890c7a 0x4c00a804d002e 0xd1c0e2807a8017) (w 0x13bc1e1401f8002 0xc5c347866f13c2 0x29044b087990b3a 0x2bb413e87510eaa))) (q (q (w 0x12e40b884530646 0xd2401c40258002 0x2132013c1710c92 0x944048027008a) (w 0x121449e882b003e 0x54026801701e6 0x1400586490026 0x13400980150012)) (q (w 0x144a888d2800b 0x4c00a80b518e6 0x57c0df8112800b 0x62c0a980210066) (w 0x405f80b501b2 0x160028013002a 0x7fc40682870735 0x5fc0c883670862)))))) (q (q (q (q (w 0x2d4084851100d2 0x235c0c38167001a 0x1c44a4858902a6 0x3c00080031266) (w 0x2144022880c8013 0x20bc1918b9115da 0x196c3e887570012 0x235c4a4803b0b12)) (q (w 0x54c0388ca31236 0x14499802b0266 0x2600780010006 0x59c00683f11305) (w 0x2400280d9030e 0x544854005801e 0x1174002c003000a 0x252424180408013))) (q (q (w 0x2e00280090006 0x240058007122d 0x2c00389250902 0xdd2006c009000a) (w 0xc8c25f81690f76 0x12442689c30692 0x1c469801d093a 0x4e00480051946)) (q (w 0x5600480070091 0x10fc00885c1023d 0x8c2c940118daa 0x1a3c33589650b6e) (w 0x287c4b08029062e 0x29043a787510b3a 0x884112827d15da 0x24f43308435078e)))) (q (q (w 0x16140208be70daa 0x270c25f84530646 0x740088937002a 0x1c49780130032) (w 0x40a5800d0016 0xc002800f0012 0x1c006801301ee 0x4c18680090016)) (q (w 0x240058007001a 0x195c025801a8003 0x2001c0050002 0x3032e) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h58 h64 h75 h76 h100 h107 h116 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752633 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3907,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1018,Z1957,(R u121 Z2930 121)⟩,⟨⟨(R Z298 u69 69),Z4012,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u120 Z1215 120),(R u44 Z2224 44),(R u121 Z3144 121)⟩,⟨⟨(R u76 Z605 76),Z4117,(R u76 Z605 76),(R u76 Z605 76)⟩,(R u85 Z1482 85),Z2402,Z3441⟩,⟨Z818,(R u37 (R u1 Z1672 1) 37),Z2646,Z3719⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3951 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1060 85),Z2011,(R u121 Z2973 121)⟩,⟨⟨Z406,Z4031,Z406,Z406⟩,(R u121 Z1277 121),(R u101 Z2316 101),Z3205⟩,⟨⟨(R Z668 u69 69),Z4135,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u32 Z1515 32),(R u44 Z2448 44),Z3512⟩,⟨Z898,(R u100 Z1753 100),(R Z2776 u56 56),Z3776⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3971 u107 107),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1104 85),(R u100 Z2055 100),(R u57 Z3011 57)⟩,⟨⟨(R Z481 u12 12),Z4051,(R Z481 u12 12),(R Z481 u12 12)⟩,Z1340,Z2349,Z3259⟩,⟨⟨Z713,Z4158,Z713,Z713⟩,(R u32 Z1554 32),(R u57 Z2490 57),Z3575⟩,⟨Z934,(R u100 Z1848 100),(R u120 Z2837 120),Z3837⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3991,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1156 85),(R u44 Z2121 44),(R Z3100 u116 116)⟩,⟨⟨(R u76 (R u75 Z539 75) 76),Z4085,(R u76 (R u75 Z539 75) 76),(R u76 (R u75 Z539 75) 76)⟩,Z1422,Z2374,Z3317⟩,⟨(R u75 Z768 75),Z1597,(R Z2591 u116 116),Z3641⟩,⟨Z982,(R u101 (R Z1904 u69 69) 101),(R u120 (R Z2906 u116 116) 120),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3915,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1026,(R u37 Z1972 37),(R u121 Z2934 121)⟩,⟨⟨Z333,Z4016,Z333,Z333⟩,(R u120 Z1227 120),(R u44 (R (R Z2245 u12 12) u36 36) 44),Z3178⟩,⟨⟨Z619,Z4122,Z619,Z619⟩,Z1496,Z2417,Z3454⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1698 65) 101),Z2662,Z3726⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3956,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1065 85),(R u120 (R u100 Z2043 100) 120),(R u121 Z2977 121)⟩,⟨⟨(R u65 Z437 65),Z4036,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1311 u28 28) u58 58),Z2325,Z3209⟩,⟨⟨Z672,Z4140,Z672,Z672⟩,Z1519,Z2470,Z3521⟩,⟨Z906,Z1758,(R u120 Z2792 120),Z3784⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3975,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,(R u85 Z1108 85),(R u57 Z2067 57),(R u57 Z3015 57)⟩,⟨⟨Z491,Z4056,Z491,Z491⟩,(R (R Z1364 u11 11) u28 28),Z2359,Z3263⟩,⟨⟨Z723,Z4166,Z723,Z723⟩,(R u32 Z1559 32),Z2545,Z3589⟩,⟨Z944,(R (R (R u100 Z1868 100) u108 108) u116 116),(R u120 Z2841 120),Z3859⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z3997 u107 107),(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1166 85),Z2135,(R (R Z3104 u108 108) u116 116)⟩,⟨⟨(R u76 (R u75 Z546 75) 76),Z4089,(R u76 (R u75 Z546 75) 76),(R u76 (R u75 Z546 75) 76)⟩,Z1429,Z2382,Z3325⟩,⟨(R u32 Z780 32),(R Z1602 u96 96),Z2595,Z3661⟩,⟨Z988,(R u37 Z1912 37),(R u120 (R Z2910 u116 116) 120),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3941,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1037 u116 116),(R u101 Z1987 101),(R u121 Z2938 121)⟩,⟨⟨(R Z352 u69 69),Z4021,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u57 Z1242 57),(R u37 Z2278 37),(R Z3183 u58 58)⟩,⟨⟨(R Z644 u5 5),(R Z4126 u107 107),(R Z644 u5 5),(R Z644 u5 5)⟩,(R u32 Z1504 32),(R Z2429 u107 107),Z3465⟩,⟨(R u85 (R u65 Z862 65) 85),Z1729,(R u37 (R u21 Z2720 21) 37),Z3742⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3961,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1073 85),(R u120 Z2047 120),(R u121 Z2981 121)⟩,⟨⟨Z459,Z4041,Z459,Z459⟩,Z1325,Z2341,(R Z3233 u64 64)⟩,⟨⟨Z684,Z4146,Z684,Z684⟩,Z1543,Z2477,Z3563⟩,⟨Z923,Z1785,Z2796,Z3810⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3980,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u85 Z1112 85),(R u57 Z2083 57),(R u121 Z3036 121)⟩,⟨⟨(R u76 Z497 76),Z4060,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1372,Z2366,(R u120 Z3295 120)⟩,⟨(R u75 Z751 75),(R u32 Z1563 32),(R Z2563 u58 58),Z3615⟩,⟨Z956,(R u101 Z1889 101),Z2858,Z3864⟩⟩,⟨⟨⟨Z262,Z4001,Z262,Z262⟩,(R u85 Z1170 85),(R Z2166 u108 108),(R u57 Z3112 57)⟩,⟨⟨(R u76 (R u75 Z592 75) 76),Z4098,(R u76 (R u75 Z592 75) 76),(R u76 (R u75 Z592 75) 76)⟩,(R u76 Z1436 76),Z2388,Z3333⟩,⟨(R u32 Z793 32),(R u32 (R Z1627 u28 28) 32),Z2618,Z3668⟩,⟨Z1002,(R u101 Z1934 101),(R u57 Z2921 57),Z3897⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3945,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1041 u116 116),(R u101 Z1998 101),(R u121 Z2942 121)⟩,⟨⟨Z402,Z4026,Z402,Z402⟩,(R u121 Z1265 121),(R u101 Z2307 101),Z3199⟩,⟨⟨Z654,(R Z4131 u107 107),Z654,Z654⟩,(R u32 Z1511 32),Z2435,Z3495⟩,⟨Z883,(R u100 Z1749 100),(R u101 (R u85 Z2746 85) 101),Z3762⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3965,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1080 21),(R u120 Z2051 120),(R u57 Z3001 57)⟩,⟨⟨Z476,Z4045,Z476,Z476⟩,Z1336,Z2345,Z3237⟩,⟨⟨Z695,Z4152,Z695,Z695⟩,(R Z1547 u96 96),Z2485,Z3569⟩,⟨Z929,(R u100 Z1798 100),Z2823,Z3825⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3984,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,(R u21 Z1140 21),(R u121 Z2109 121),(R u44 Z3060 44)⟩,⟨⟨(R u76 Z501 76),Z4081,(R u76 Z501 76),(R u76 Z501 76)⟩,(R u75 Z1381 75),Z2370,Z3302⟩,⟨(R u75 Z757 75),Z1571,Z2586,Z3620⟩,⟨Z970,(R u101 Z1895 101),(R u120 Z2894 120),Z3874⟩⟩,⟨⟨⟨Z291,Z4006,Z291,Z291⟩,(R u32 Z1193 32),(R u44 Z2171 44),(R u121 Z3132 121)⟩,⟨⟨(R u76 (R u75 Z597 75) 76),Z4102,(R u76 (R u75 Z597 75) 76),(R u76 (R u75 Z597 75) 76)⟩,Z1470,Z2395,Z3359⟩,⟨(R u76 Z808 76),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z2642 u116 116),Z3710⟩,⟨(R Z1014 u28 28),(R u101 Z1938 101),(R u57 Z2925 57),Z3901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3908 u107 107),(R u1 Z10 1),(R u1 Z10 1)⟩,Z1020,Z1958,(R u121 Z2931 121)⟩,⟨⟨Z300,Z4013,Z300,Z300⟩,(R u120 Z1218 120),(R u44 Z2226 44),(R u121 Z3150 121)⟩,⟨⟨(R u76 Z608 76),Z4118,(R u76 Z608 76),(R u76 Z608 76)⟩,(R u85 Z1487 85),Z2411,Z3446⟩,⟨(R u76 Z821 76),(R u37 (R u1 Z1677 1) 37),Z2649,Z3722⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3952,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1061 85),Z2020,(R u121 Z2974 121)⟩,⟨⟨(R u1 Z411 1),Z4032,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u121 Z1280 121),(R u101 Z2317 101),Z3206⟩,⟨⟨(R Z669 u69 69),Z4136,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u32 Z1516 32),(R Z2459 u64 64),Z3515⟩,⟨Z899,(R u100 Z1754 100),(R Z2777 u56 56),Z3778⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3972,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1105 85),(R u120 (R u100 Z2056 100) 120),(R u57 Z3012 57)⟩,⟨⟨(R u76 Z486 76),Z4052,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1341,Z2351,Z3260⟩,⟨⟨Z719,Z4159,Z719,Z719⟩,(R u32 Z1556 32),(R u121 Z2516 121),Z3577⟩,⟨Z936,(R u100 Z1857 100),(R u120 Z2838 120),Z3841⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3992,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,(R u85 Z1157 85),(R u44 Z2128 44),(R Z3101 u108 108)⟩,⟨⟨(R u76 (R u75 Z541 75) 76),Z4086,(R u76 (R u75 Z541 75) 76),(R u76 (R u75 Z541 75) 76)⟩,(R u76 Z1423 76),Z2376,Z3318⟩,⟨(R u75 Z769 75),Z1598,Z2592,Z3644⟩,⟨Z983,(R u37 Z1908 37),(R u120 (R Z2907 u116 116) 120),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3916,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1027,(R u37 Z1974 37),(R u121 Z2935 121)⟩,⟨⟨Z335,Z4017,Z335,Z335⟩,(R Z1229 u96 96),(R u44 (R (R Z2247 u12 12) u36 36) 44),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z621,Z4123,Z621,Z621⟩,Z1500,Z2418,Z3456⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2710 21) 37),Z3727⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3958,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1066 85),(R u100 Z2044 100),(R u121 Z2978 121)⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4037,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,(R (R Z1312 u28 28) u58 58),Z2329,Z3210⟩,⟨⟨Z675,Z4141,Z675,Z675⟩,Z1532,Z2471,Z3522⟩,⟨Z920,Z1763,(R u120 Z2793 120),Z3787⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3976,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1109 85),(R u57 Z2070 57),(R u121 Z3026 121)⟩,⟨⟨Z492,Z4057,Z492,Z492⟩,(R (R Z1365 u11 11) u28 28),Z2361,Z3291⟩,⟨⟨Z724,Z4167,Z724,Z724⟩,(R u32 Z1560 32),Z2548,Z3596⟩,⟨Z945,(R (R (R u100 Z1869 100) u108 108) u116 116),(R u120 Z2842 120),Z3860⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),(R Z3998 u107 107),(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,(R u85 Z1167 85),(R Z2142 u58 58),Z3105⟩,⟨⟨(R u75 Z550 75),Z4090,(R u75 Z550 75),(R u75 Z550 75)⟩,(R u76 Z1430 76),Z2383,Z3327⟩,⟨(R u32 Z785 32),(R Z1603 u96 96),Z2598,Z3663⟩,⟨Z989,(R u37 Z1913 37),(R u120 (R Z2911 u116 116) 120),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3942,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1038 u116 116),(R u101 Z1995 101),(R u121 Z2939 121)⟩,⟨⟨Z363,Z4023,Z363,Z363⟩,(R u57 Z1245 57),(R u37 Z2287 37),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z647,(R Z4127 u107 107),Z647,Z647⟩,Z1506,(R Z2430 u107 107),Z3467⟩,⟨(R u85 (R u65 Z868 65) 85),Z1732,(R u101 (R u85 Z2736 85) 101),Z3756⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3962,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u100 Z2048 100),(R u121 Z2982 121)⟩,⟨⟨Z465,Z4042,Z465,Z465⟩,Z1326,Z2342,(R Z3234 u64 64)⟩,⟨⟨Z687,Z4147,Z687,Z687⟩,Z1544,(R Z2482 u108 108),Z3564⟩,⟨Z924,(R Z1787 u36 36),Z2797,Z3816⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3981,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u21 Z1130 21),Z2086,(R u121 Z3038 121)⟩,⟨⟨(R u76 Z498 76),Z4062,(R u76 Z498 76),(R u76 Z498 76)⟩,(R u75 Z1373 75),Z2367,Z3296⟩,⟨Z753,Z1565,(R Z2565 u58 58),Z3616⟩,⟨Z967,(R u101 Z1890 101),(R u120 Z2887 120),Z3866⟩⟩,⟨⟨⟨Z284,Z4002,Z284,Z284⟩,Z1182,(R Z2167 u108 108),(R u57 Z3117 57)⟩,⟨⟨(R u76 (R u75 Z593 75) 76),Z4099,(R u76 (R u75 Z593 75) 76),(R u76 (R u75 Z593 75) 76)⟩,(R u76 Z1440 76),Z2389,Z3337⟩,⟨(R u32 Z797 32),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2636,Z3670⟩,⟨(R Z1010 u28 28),(R u101 Z1935 101),(R u57 Z2922 57),Z3898⟩⟩⟩,⟨⟨⟨⟨Z35,Z3947,Z35,Z35⟩,(R u21 Z1044 21),(R u101 Z1999 101),(R u121 Z2943 121)⟩,⟨⟨Z403,Z4027,Z403,Z403⟩,(R u121 Z1268 121),(R u101 Z2310 101),Z3200⟩,⟨⟨Z657,(R Z4132 u107 107),Z657,Z657⟩,(R u32 Z1512 32),(R u44 Z2436 44),Z3508⟩,⟨Z894,(R u100 Z1750 100),Z2753,Z3763⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3967,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1083 21),Z2052,(R u57 Z3002 57)⟩,⟨⟨Z477,Z4047,Z477,Z477⟩,Z1337,Z2346,Z3240⟩,⟨⟨Z697,Z4153,Z697,Z697⟩,(R Z1548 u96 96),(R Z2486 u108 108),Z3570⟩,⟨Z930,(R u100 Z1801 100),Z2824,Z3830⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3985,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u21 Z1142 21),(R Z2112 u107 107),(R (R (R Z3074 u28 28) u58 58) u64 64)⟩,⟨⟨Z503,Z4082,Z503,Z503⟩,(R u75 Z1384 75),Z2371,(R u120 Z3304 120)⟩,⟨(R u75 Z762 75),Z1572,(R Z2588 u116 116),Z3632⟩,⟨Z971,(R u101 Z1896 101),(R u120 Z2899 120),Z3875⟩⟩,⟨⟨⟨Z293,Z4007,Z293,Z293⟩,(R u32 Z1196 32),(R u44 Z2172 44),(R u121 Z3137 121)⟩,⟨⟨(R u76 (R u75 Z599 75) 76),(R Z4114 u107 107),(R u76 (R u75 Z599 75) 76),(R u76 (R u75 Z599 75) 76)⟩,(R u85 Z1475 85),Z2398,Z3385⟩,⟨(R u76 Z810 76),(R (R u32 (R Z1632 u28 28) 32) u64 64),(R Z2643 u116 116),Z3713⟩,⟨(R Z1015 u28 28),(R u101 Z1939 101),(R u57 Z2927 57),Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3909,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1021,(R u37 Z1961 37),(R u121 Z2932 121)⟩,⟨⟨Z309,Z4014,Z309,Z309⟩,(R u120 Z1221 120),(R u44 Z2229 44),Z3155⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z4119,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,(R u85 Z1490 85),Z2412,Z3447⟩,⟨(R Z827 u96 96),(R u37 (R u1 Z1678 1) 37),Z2651,Z3724⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3953,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1062 85),Z2026,(R u121 Z2975 121)⟩,⟨⟨(R u1 Z415 1),Z4033,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1288,(R u101 Z2320 101),Z3207⟩,⟨⟨(R Z670 u69 69),Z4138,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1517,Z2464,Z3517⟩,⟨Z901,Z1755,(R u120 Z2790 120),Z3780⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3973,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,(R u85 Z1106 85),(R u120 Z2057 120),(R u57 Z3013 57)⟩,⟨⟨(R u76 Z488 76),Z4054,(R u76 Z488 76),(R u76 Z488 76)⟩,(R (R Z1362 u11 11) u28 28),Z2356,Z3261⟩,⟨⟨Z720,Z4161,Z720,Z720⟩,(R u32 Z1557 32),Z2537,Z3578⟩,⟨Z941,(R (R (R u100 Z1865 100) u108 108) u116 116),(R u120 Z2839 120),Z3854⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3995,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1158 85),(R u44 Z2130 44),(R (R Z3102 u108 108) u116 116)⟩,⟨⟨(R u76 (R u75 Z543 75) 76),Z4087,(R u76 (R u75 Z543 75) 76),(R u76 (R u75 Z543 75) 76)⟩,Z1424,Z2379,Z3321⟩,⟨Z777,Z1599,(R Z2593 u116 116),Z3645⟩,⟨Z984,(R u37 Z1910 37),(R u120 (R Z2908 u116 116) 120),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3917,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1029,(R u101 Z1985 101),(R u121 Z2936 121)⟩,⟨⟨Z336,Z4018,Z336,Z336⟩,Z1235,(R u44 (R (R Z2249 u12 12) u36 36) 44),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z622,(R Z4124 u107 107),Z622,Z622⟩,(R u32 Z1501 32),Z2424,Z3458⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2716 21) 37),Z3730⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3959,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1068 85),(R u120 Z2045 120),(R u121 Z2979 121)⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4039,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,(R (R Z1314 u28 28) u58 58),Z2332,Z3211⟩,⟨⟨Z677,Z4143,Z677,Z677⟩,Z1533,Z2475,Z3524⟩,⟨Z921,Z1765,(R u120 Z2794 120),Z3789⟩⟩,⟨⟨⟨Z141,Z3978,Z141,Z141⟩,(R u85 Z1110 85),(R u57 Z2074 57),(R u121 Z3027 121)⟩,⟨⟨Z495,Z4058,Z495,Z495⟩,(R (R Z1366 u11 11) u28 28),Z2362,(R u120 Z3292 120)⟩,⟨(R Z747 u11 11),(R u32 Z1561 32),Z2554,Z3613⟩,⟨Z946,(R (R (R u100 Z1870 100) u108 108) u116 116),Z2849,Z3861⟩⟩,⟨⟨⟨Z258,Z3999,Z258,Z258⟩,(R u85 Z1168 85),(R Z2164 u108 108),(R u57 Z3106 57)⟩,⟨⟨(R u75 Z555 75),Z4092,(R u75 Z555 75),(R u75 Z555 75)⟩,(R u76 Z1434 76),Z2385,Z3328⟩,⟨(R u32 Z787 32),(R Z1604 u96 96),Z2615,Z3665⟩,⟨Z990,(R u101 Z1932 101),(R u57 Z2919 57),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3943,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1039 u116 116),(R u101 Z1996 101),(R u121 Z2940 121)⟩,⟨⟨Z400,(R Z4024 u107 107),Z400,Z400⟩,(R u57 Z1248 57),Z2299,Z3193⟩,⟨⟨Z648,(R Z4128 u107 107),Z648,Z648⟩,Z1507,(R Z2433 u107 107),Z3488⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1734 u36 36),(R u101 (R u85 Z2742 85) 101),Z3758⟩⟩,⟨⟨⟨Z87,Z3963,Z87,Z87⟩,Z1076,(R u120 (R u100 Z2049 100) 120),Z2999⟩,⟨⟨Z466,Z4043,Z466,Z466⟩,Z1331,Z2343,(R Z3235 u64 64)⟩,⟨⟨Z690,Z4149,Z690,Z690⟩,Z1545,(R Z2483 u108 108),Z3566⟩,⟨Z925,(R Z1788 u36 36),Z2804,Z3820⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3982,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1131 21),(R u121 Z2096 121),(R u121 Z3040 121)⟩,⟨⟨(R u76 Z499 76),Z4063,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u75 Z1375 75),Z2368,(R u120 Z3298 120)⟩,⟨(R u75 Z755 75),Z1566,(R Z2566 u58 58),Z3618⟩,⟨Z968,(R u101 Z1891 101),(R u120 Z2888 120),Z3868⟩⟩,⟨⟨⟨Z287,Z4003,Z287,Z287⟩,(R u32 Z1187 32),Z2168,(R u57 Z3118 57)⟩,⟨⟨(R u76 (R u75 Z594 75) 76),Z4100,(R u76 (R u75 Z594 75) 76),(R u76 (R u75 Z594 75) 76)⟩,(R Z1442 u96 96),Z2392,Z3339⟩,⟨(R u76 Z804 76),(R (R u32 (R Z1629 u28 28) 32) u64 64),Z2639,Z3703⟩,⟨(R Z1011 u28 28),(R u101 Z1936 101),(R u57 Z2923 57),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3948,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1049 21),(R u101 Z2000 101),(R u121 Z2944 121)⟩,⟨⟨Z404,Z4028,Z404,Z404⟩,(R u121 Z1271 121),(R u101 Z2311 101),Z3203⟩,⟨⟨(R Z665 u69 69),Z4133,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u32 Z1513 32),Z2439,Z3509⟩,⟨Z896,(R u100 Z1751 100),Z2770,Z3764⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3968,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1085 21),(R u120 Z2053 120),(R u57 Z3003 57)⟩,⟨⟨Z478,Z4048,Z478,Z478⟩,Z1338,Z2347,Z3247⟩,⟨⟨Z701,Z4156,Z701,Z701⟩,(R Z1550 u96 96),(R Z2487 u108 108),Z3572⟩,⟨Z932,(R Z1817 u107 107),(R Z2829 u56 56),Z3833⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3986,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u21 Z1144 21),Z2117,Z3091⟩,⟨⟨Z504,(R Z4083 u107 107),Z504,Z504⟩,(R u75 Z1387 75),Z2372,(R u120 Z3307 120)⟩,⟨(R u75 Z763 75),Z1592,(R Z2589 u116 116),Z3635⟩,⟨Z972,(R u101 Z1898 101),(R u120 Z2900 120),Z3876⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4008,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u32 Z1199 32),(R u44 Z2175 44),(R u121 Z3138 121)⟩,⟨⟨(R u76 Z602 76),Z4115,(R u76 Z602 76),(R u76 Z602 76)⟩,(R u85 Z1478 85),Z2399,Z3412⟩,⟨(R u76 Z814 76),Z1659,(R Z2644 u116 116),Z3716⟩,⟨Z1016,(R u101 Z1940 101),(R u57 Z2928 57),Z3904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3910,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1023,(R u37 Z1970 37),(R u121 Z2933 121)⟩,⟨⟨(R Z323 u5 5),Z4015,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u120 Z1224 120),(R u44 Z2235 44),Z3158⟩,⟨⟨Z618,Z4121,Z618,Z618⟩,(R u85 Z1493 85),Z2416,Z3452⟩,⟨Z830,(R u101 (R u65 Z1692 65) 101),Z2656,Z3725⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3954,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1064 85),(R u100 Z2042 100),(R u121 Z2976 121)⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4034,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,(R (R Z1310 u28 28) u58 58),(R u101 Z2322 101),Z3208⟩,⟨⟨Z671,Z4139,Z671,Z671⟩,Z1518,Z2465,Z3519⟩,⟨Z903,Z1756,(R u120 Z2791 120),Z3783⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3974,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R u85 Z1107 85),Z2064,(R u57 Z3014 57)⟩,⟨⟨(R u76 Z489 76),(R Z4055 u107 107),(R u76 Z489 76),(R u76 Z489 76)⟩,(R Z1363 u28 28),Z2358,Z3262⟩,⟨⟨Z722,Z4165,Z722,Z722⟩,(R u32 Z1558 32),Z2541,Z3579⟩,⟨Z943,(R (R u100 Z1866 100) u108 108),(R u120 Z2840 120),Z3858⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3996,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,(R u85 Z1159 85),(R u44 Z2132 44),(R (R Z3103 u108 108) u116 116)⟩,⟨⟨(R u76 (R u75 Z544 75) 76),Z4088,(R u76 (R u75 Z544 75) 76),(R u76 (R u75 Z544 75) 76)⟩,(R u76 Z1428 76),Z2380,Z3322⟩,⟨Z779,(R Z1600 u96 96),Z2594,Z3651⟩,⟨Z985,(R u37 Z1911 37),(R u120 Z2909 120),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3940,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1036,(R u101 Z1986 101),(R u121 Z2937 121)⟩,⟨⟨Z346,Z4020,Z346,Z346⟩,(R u57 Z1239 57),Z2276,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R Z643 u5 5),(R Z4125 u107 107),(R Z643 u5 5),(R Z643 u5 5)⟩,(R u32 Z1503 32),Z2428,Z3460⟩,⟨(R u21 (R u1 Z849 1) 21),Z1712,(R u37 (R u21 Z2719 21) 37),Z3735⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3960,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1069 85),Z2046,(R u121 Z2980 121)⟩,⟨⟨(R u65 Z450 65),(R Z4040 u107 107),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1319,Z2339,(R Z3232 u64 64)⟩,⟨⟨Z678,Z4145,Z678,Z678⟩,Z1536,Z2476,Z3525⟩,⟨Z922,Z1782,(R u120 Z2795 120),Z3792⟩⟩,⟨⟨⟨Z147,Z3979,Z147,Z147⟩,(R u85 Z1111 85),(R u57 Z2076 57),(R u121 Z3029 121)⟩,⟨⟨(R u76 Z496 76),Z4059,(R u76 Z496 76),(R u76 Z496 76)⟩,(R Z1367 u11 11),Z2365,Z3293⟩,⟨(R Z749 u11 11),(R u32 Z1562 32),(R Z2562 u58 58),Z3614⟩,⟨Z954,(R u37 (R Z1888 u5 5) 37),Z2850,Z3862⟩⟩,⟨⟨⟨Z261,Z4000,Z261,Z261⟩,(R u85 Z1169 85),(R Z2165 u108 108),(R u57 Z3111 57)⟩,⟨⟨(R (R u75 Z564 75) u107 107),Z4097,(R (R u75 Z564 75) u107 107),(R (R u75 Z564 75) u107 107)⟩,Z1435,Z2387,Z3331⟩,⟨(R u32 Z791 32),(R u32 Z1620 32),Z2616,Z3666⟩,⟨Z996,(R u101 Z1933 101),(R u57 Z2920 57),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3944,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1040 u116 116),(R u101 Z1997 101),(R u121 Z2941 121)⟩,⟨⟨Z401,Z4025,Z401,Z401⟩,(R u57 Z1251 57),(R u101 Z2304 101),Z3198⟩,⟨⟨Z651,(R Z4130 u107 107),Z651,Z651⟩,Z1510,(R Z2434 u107 107),Z3491⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1735 u36 36),(R u101 (R u85 Z2745 85) 101),Z3759⟩⟩,⟨⟨⟨Z88,Z3964,Z88,Z88⟩,(R u21 Z1077 21),(R u100 Z2050 100),(R u57 Z3000 57)⟩,⟨⟨Z469,Z4044,Z469,Z469⟩,Z1335,Z2344,(R Z3236 u64 64)⟩,⟨⟨Z694,Z4151,Z694,Z694⟩,Z1546,(R Z2484 u108 108),Z3568⟩,⟨Z927,(R u100 Z1797 100),Z2806,Z3823⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3983,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u21 Z1133 21),(R u121 Z2100 121),Z3052⟩,⟨⟨(R u76 Z500 76),Z4064,(R u76 Z500 76),(R u76 Z500 76)⟩,(R u75 Z1377 75),Z2369,(R u120 Z3301 120)⟩,⟨(R u75 Z756 75),Z1569,(R Z2567 u58 58),Z3619⟩,⟨Z969,(R u101 Z1894 101),(R u120 Z2893 120),Z3873⟩⟩,⟨⟨⟨Z288,Z4004,Z288,Z288⟩,(R u32 Z1190 32),(R Z2169 u108 108),(R u57 Z3124 57)⟩,⟨⟨(R u76 (R u75 Z596 75) 76),Z4101,(R u76 (R u75 Z596 75) 76),(R u76 (R u75 Z596 75) 76)⟩,(R u21 Z1462 21),Z2394,Z3341⟩,⟨Z807,(R (R u32 Z1630 32) u64 64),(R Z2641 u116 116),Z3708⟩,⟨(R Z1013 u28 28),(R u101 Z1937 101),(R u57 Z2924 57),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3950,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 (R Z1059 u5 5) 21),Z2009,(R u121 Z2945 121)⟩,⟨⟨Z405,Z4029,Z405,Z405⟩,(R u121 Z1274 121),(R u101 Z2313 101),Z3204⟩,⟨⟨(R Z666 u69 69),Z4134,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u32 Z1514 32),(R u44 Z2442 44),Z3510⟩,⟨Z897,(R u100 Z1752 100),Z2771,Z3775⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3970,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R u85 Z1103 85),(R u120 (R u100 Z2054 100) 120),(R u57 Z3010 57)⟩,⟨⟨Z479,Z4049,Z479,Z479⟩,Z1339,Z2348,Z3258⟩,⟨⟨Z704,Z4157,Z704,Z704⟩,Z1553,Z2488,Z3574⟩,⟨Z933,(R u100 Z1845 100),(R Z2830 u56 56),Z3835⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3990,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u21 Z1145 21),(R u44 Z2118 44),(R (R Z3099 u108 108) u116 116)⟩,⟨⟨Z505,(R Z4084 u107 107),Z505,Z505⟩,Z1389,Z2373,(R Z3313 u96 96)⟩,⟨(R u75 Z767 75),Z1595,(R Z2590 u116 116),Z3639⟩,⟨Z980,(R u101 Z1901 101),(R u120 Z2905 120),Z3878⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4011,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1214,(R Z2196 u11 11),(R u121 Z3143 121)⟩,⟨⟨(R u76 Z603 76),Z4116,(R u76 Z603 76),(R u76 Z603 76)⟩,(R u85 Z1481 85),Z2401,Z3413⟩,⟨(R u76 Z816 76),(R u37 (R u1 Z1666 1) 37),(R Z2645 u116 116),Z3718⟩,⟨Z1017,(R u101 Z1941 101),(R (R u57 Z2929 57) u58 58),Z3905⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
