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
private def s2746917 : Store4 := (node (node (node (node (node (lf 286725) (lf 1135011022429913260) (lf 8523800663) (lf 1597526)) (node (lf 14295408787) (lf 7315628109) (lf 3490077) (lf 14295408787)) (node (lf 417827) (lf 104576584825608357357961242) (lf 3482023) (lf 417827)) (node (lf 3288702993) (lf 6913040483) (lf 139648580960286) (lf 3288702993))) (node (node (lf 4630683653) (lf 140200551866527) (lf 16980598971) (lf 14227914836)) (node (lf 1499271) (lf 13893165199) (lf 3506485) (lf 1499271)) (node (lf 56628003282983) (lf 139103053766869) (lf 3539325) (lf 56628003282983)) (node (lf 1387141674136125476) (lf 1941613) (lf 1335396) (lf 1387141674136125476))) (node (node (lf 9731907719) (lf 811075) (lf 9445872510601273245884) (lf 15033262176)) (node (lf 33537051025429) (lf 14027432081) (lf 3293509) (lf 33537051025429)) (node (lf 1925293) (lf 53332690001999) (lf 15771762704) (lf 1925293)) (node (lf 11437512784544503578662) (lf 17248936173) (lf 14227767336) (lf 11437512784544503578662))) (node (node (lf 113810124972175) (lf 12027664488512300269574) (lf 17249067233) (lf 17047576702)) (node (lf 6509830175) (lf 51132995510293) (lf 3490145) (lf 6509830175)) (node (lf 12684992653) (lf 1008928926708908190) (lf 10469965852) (lf 12684992653)) (node (lf 4094074925) (lf 2007219) (lf 12080578612) (lf 4094074925)))) (node (node (node (lf 1204357) (lf 4228341791) (lf 7986667575) (lf 1597540)) (node (lf 12147990677) (lf 14832738501) (lf 3375401) (lf 12147990677)) (node (lf 1466531) (lf 1810525) (lf 3375481) (lf 1466531)) (node (lf 97318457409680) (lf 1603336999258325028) (lf 12080930868) (lf 97318457409680))) (node (node (lf 11074117765) (lf 860289795624386718) (lf 68726792364093) (lf 138552693194836)) (node (lf 1319061) (lf 8781650092566125265038) (lf 3473719) (lf 1319061)) (node (lf 56628540203047) (lf 139103322218709) (lf 3539327) (lf 56628540203047)) (node (lf 6936804533563976614036) (lf 13429788191944845393964) (lf 1335403) (lf 6936804533563976614036))) (node (node (lf 1122437) (lf 1859779) (lf 14093884496544365527102) (lf 139653010145376)) (node (lf 121508719763613) (lf 15101206673) (lf 3195211) (lf 121508719763613)) (node (lf 1925307) (lf 69825364451415) (lf 86871887822876) (lf 1925307)) (node (lf 12416639157) (lf 1712305) (lf 1925160) (lf 12416639157))) (node (node (lf 7674638247921714299016) (lf 745549) (lf 3227907) (lf 7674638247921714299016)) (node (lf 10805829789) (lf 1098999269653364884) (lf 3457381) (lf 10805829789)) (node (lf 7449485359) (lf 12986944728738600452128) (lf 10940039198) (lf 7449485359)) (node (lf 8389107757) (lf 2056403) (lf 13087719478) (lf 8389107757)))) (node (node (node (lf 1597575) (lf 8523341879) (lf 8523849851) (lf 983107)) (node (lf 14295670933) (lf 1695823) (lf 3195179) (lf 14295670933)) (node (lf 55528357437477) (lf 68725987057693) (lf 3473785) (lf 55528357437477)) (node (lf 3557187603) (lf 13208400238163494748198) (lf 1335363) (lf 3557187603))) (node (node (lf 1105927) (lf 1441185969645944864) (lf 1711436585126035516) (lf 835670)) (node (lf 101165808386184) (lf 1712335) (lf 3375425) (lf 101165808386184)) (node (lf 1333088032240467976) (lf 139103322218653) (lf 10939924496) (lf 1333088032240467976)) (node (lf 9002857884217955877012) (lf 1957999) (lf 16912449571) (lf 9002857884217955877012))) (node (node (lf 42333143965709) (lf 11953868503918561476612) (lf 9445881521099734106334) (lf 17046683748)) (node (lf 8117414157133615890572) (lf 5704933395) (lf 3178833) (lf 8117414157133615890572)) (node (lf 7315267629) (lf 69825364418591) (lf 98966515908636) (lf 7315267629)) (node (lf 12685107379) (lf 974899) (lf 100067638165556) (lf 12685107379))) (node (node (lf 1204243) (lf 1679555) (lf 3350935) (lf 1204243)) (node (lf 10805813393) (lf 5839151175) (lf 3457383) (lf 10805813393)) (node (lf 12819243183) (lf 123709890896033) (lf 13087522846) (lf 12819243183)) (node (lf 103916399665309) (lf 16980549845) (lf 12214632502) (lf 103916399665309)))) (node (node (node (lf 1089541) (lf 69823216705567) (lf 8523833403) (lf 17047249022)) (node (lf 1302675) (lf 14027448519) (lf 3375413) (lf 1302675)) (node (lf 88255274378863047984037892) (lf 68725718491165) (lf 3375485) (lf 88255274378863047984037892)) (node (lf 12550840499) (lf 1941739) (lf 704547) (lf 12550840499))) (node (node (lf 1171591) (lf 175925887369248) (lf 9445872513900345131196) (lf 16912449622)) (node (lf 102815008792731) (lf 14027448465) (lf 3522881) (lf 102815008792731)) (node (lf 385059) (lf 9298167940976811278492) (lf 116557896908816) (lf 385059)) (node (lf 11437512784544503578662) (lf 13503584176538449985582) (lf 12080021544) (lf 11437512784544503578662))) (node (node (lf 918828891648401540) (lf 117111747289221) (lf 9445881518900173848766) (lf 983147)) (node (lf 1318945) (lf 14295916691) (lf 3490135) (lf 1318945)) (node (lf 11879686285) (lf 123710025097375) (lf 10469687324) (lf 11879686285)) (node (lf 4094124085) (lf 811059) (lf 12080300084) (lf 4094124085))) (node (node (lf 29139004465157) (lf 1053962173398220994) (lf 3383707) (lf 29139004465157)) (node (lf 1008894837821505680) (lf 8120885333) (lf 3162479) (lf 1008894837821505680)) (node (lf 8781505959783715618958) (lf 1153045214564941984) (lf 10604019742) (lf 8781505959783715618958)) (node (lf 139100905971885) (lf 8121147495) (lf 139650191573046) (lf 139100905971885))))) (node (node (node (node (lf 286727) (lf 1135011022429847708) (lf 8523800631) (lf 15033172035)) (node (lf 117108525670547) (lf 14027432133) (lf 3359007) (lf 117108525670547)) (node (lf 811043) (lf 14967087323) (lf 3359091) (lf 811043)) (node (lf 3288670225) (lf 128658095751330) (lf 327715) (lf 3288670225))) (node (node (lf 9463472261) (lf 140200551833775) (lf 17114816731) (lf 14227955796)) (node (lf 12282224787) (lf 16040845519) (lf 3522869) (lf 12282224787)) (node (lf 30239321546759) (lf 121510733455517) (lf 3359103) (lf 30239321546759)) (node (lf 1387141674136125460) (lf 68726792429645) (lf 835619) (lf 1387141674136125460))) (node (node (lf 1122439) (lf 1614019) (lf 2089087) (lf 15772418144)) (node (lf 51129505521685) (lf 1843409) (lf 3342661) (lf 51129505521685)) (node (lf 1532079) (lf 69825498701911) (lf 9664659472) (lf 1532079)) (node (lf 12819308727) (lf 2105581) (lf 704552) (lf 12819308727))) (node (node (lf 113811198713999) (lf 113263053914246) (lf 17249050849) (lf 16912449656)) (node (lf 2214830097) (lf 12544200348022960848916) (lf 3514795) (lf 2214830097)) (node (lf 15906349229) (lf 1144036915530023070) (lf 138548935098396) (lf 15906349229)) (node (lf 4094074909) (lf 2056439) (lf 138550545711156) (lf 4094074909)))) (node (node (node (lf 1335429) (lf 8523341883) (lf 17114783927) (lf 835651)) (node (lf 14295474325) (lf 15906480325) (lf 3457321) (lf 14295474325)) (node (lf 1859747) (lf 68725987057755) (lf 3408249) (lf 1859747)) (node (lf 1466419) (lf 1603340847750348836) (lf 12214255651) (lf 1466419))) (node (node (lf 13221601413) (lf 1144019321196298398) (lf 1711436586065690716) (lf 139652204838996)) (node (lf 1515681) (lf 53331750412305) (lf 3506487) (lf 1515681)) (node (lf 95668720124038) (lf 123709890928797) (lf 85771570872336) (lf 95668720124038)) (node (lf 9002857885867424759972) (lf 16980484301) (lf 1925283) (lf 9002857885867424759972))) (node (node (lf 1187977) (lf 1613893) (lf 14093884494345342271550) (lf 835684)) (node (lf 8117288054694580748428) (lf 1728595) (lf 3244363) (lf 8117288054694580748428)) (node (lf 1053944579064430754) (lf 52232909938719) (lf 10469269532) (lf 1053944579064430754)) (node (lf 12416630964) (lf 1153052362329948336) (lf 983080) (lf 12416630964))) (node (node (lf 7674638256168252850316) (lf 745551) (lf 3252619) (lf 7674638256168252850316)) (node (lf 123705863954589) (lf 1098995421161226388) (lf 3539301) (lf 123705863954589)) (node (lf 4228243495) (lf 123710025212065) (lf 10603528222) (lf 4228243495)) (node (lf 8389107741) (lf 2056371) (lf 116560447045686) (lf 8389107741)))) (node (node (node (lf 1335443) (lf 4228243487) (lf 8389615707) (lf 1597560)) (node (lf 117108525670533) (lf 5436465223) (lf 3244331) (lf 117108525670533)) (node (lf 29139809902597) (lf 68725718556749) (lf 3539321) (lf 29139809902597)) (node (lf 3959873587) (lf 893035) (lf 1597603) (lf 3959873587))) (node (node (lf 4764803079) (lf 175926021685296) (lf 141304224522429) (lf 876630)) (node (lf 17044376608787) (lf 14027448465) (lf 3408193) (lf 17044376608787)) (node (lf 1333091880732508168) (lf 139103053717709) (lf 9664004112) (lf 1333091880732508168)) (node (lf 9002857885867424645268) (lf 69826438291535) (lf 16912769148) (lf 9002857885867424645268))) (node (node (lf 86321394720901) (lf 14295867589) (lf 9445881521099734106302) (lf 1925222)) (node (lf 1302559) (lf 6107619411) (lf 3424597) (lf 1302559)) (node (lf 7315234853) (lf 140202833862875) (lf 100066027552796) (lf 7315234853)) (node (lf 12685107355) (lf 1007715) (lf 12080144436) (lf 12685107355))) (node (node (lf 1220755) (lf 1695939) (lf 3416479) (lf 1220755)) (node (lf 15100813469) (lf 6376054855) (lf 3539303) (lf 15100813469)) (node (lf 11879702671) (lf 141302345474209) (lf 116558836432926) (lf 11879702671)) (node (lf 139100906021045) (lf 16980549813) (lf 15772074038) (lf 139100906021045)))) (node (node (node (lf 1409359877) (lf 69823216672815) (lf 8255135803) (lf 14227783764)) (node (lf 1499283) (lf 14966989007) (lf 3391797) (lf 1499283)) (node (lf 94569074278532) (lf 123709890978005) (lf 3391869) (lf 94569074278532)) (node (lf 12148170899) (lf 1958123) (lf 1335382) (lf 12148170899))) (node (node (lf 1630343) (lf 1597507) (lf 9445872513900345000124) (lf 17046683734)) (node (lf 120407194837147) (lf 15101206733) (lf 3547567) (lf 120407194837147)) (node (lf 10994736881380318609442) (lf 9298154428528259072156) (lf 9664380944) (lf 10994736881380318609442)) (node (lf 1396180759832092722) (lf 17114718415) (lf 12214255656) (lf 1396180759832092722))) (node (node (lf 918828892453707908) (lf 1630279) (lf 9408965512754617893054) (lf 1925240)) (node (lf 18144022470673) (lf 1744981) (lf 3391835) (lf 18144022470673)) (node (lf 12684992677) (lf 140202833862815) (lf 123155772080156) (lf 12684992677)) (node (lf 8389107771) (lf 13651140118577370775602) (lf 123157382692916) (lf 8389107771))) (node (node (lf 46731190509573) (lf 7315529805) (lf 3178761) (lf 46731190509573)) (node (lf 1335331) (lf 8120967255) (lf 3211631) (lf 1335331)) (node (lf 1450033) (lf 9445746397716005126304) (lf 15771877406) (lf 1450033)) (node (lf 139100905971869) (lf 8121147479) (lf 14227767363) (lf 139100905971869))))) (node (node (node (node (lf 9518817198302440767492) (lf 1564735) (lf 7986798679) (lf 15033983072)) (node (lf 117110136283283) (lf 14832771277) (lf 3490079) (lf 117110136283283)) (node (lf 1351843) (lf 14967070875) (lf 3539315) (lf 1351843)) (node (lf 11879702673) (lf 1603340847750594628) (lf 1335336) (lf 11879702673))) (node (node (lf 11074084997) (lf 140200551833759) (lf 17114816699) (lf 15772319828)) (node (lf 12282224775) (lf 14966972559) (lf 3359031) (lf 12282224775)) (node (lf 56628540153895) (lf 139103053766813) (lf 3383707) (lf 56628540153895)) (node (lf 1387137825643986964) (lf 68726792429613) (lf 1335398) (lf 1387137825643986964))) (node (node (lf 9731907717) (lf 1630403) (lf 14093884496544902529086) (lf 15033368672)) (node (lf 85837127663781805736280084) (lf 15101206673) (lf 3211591) (lf 85837127663781805736280084)) (node (lf 1925295) (lf 53332690001951) (lf 138548129792016) (lf 1925295)) (node (lf 16577405111) (lf 1941681) (lf 15033172008) (lf 16577405111))) (node (node (lf 927837191354310790) (lf 1630405) (lf 3162371) (lf 17046683768)) (node (lf 6509830173) (lf 1098999269653364932) (lf 3375461) (lf 6509830173)) (node (lf 3288719399) (lf 1843297) (lf 139648446742556) (lf 3288719399)) (node (lf 8389107765) (lf 2023635) (lf 139650057355316) (lf 8389107765)))) (node (node (node (lf 1597573) (lf 4228309039) (lf 25233924214) (lf 1925187)) (node (lf 12147925125) (lf 13758931085) (lf 3522857) (lf 12147925125)) (node (lf 1351717) (lf 68725718605853) (lf 3424633) (lf 1351717)) (node (lf 3691421747) (lf 13208400242012121219142) (lf 12215148598) (lf 3691421747))) (node (node (lf 11074183301) (lf 1144019320927797406) (lf 1711436586065690684) (lf 15033172054)) (node (lf 1515657) (lf 1513254010252525584) (lf 3522871) (lf 1515657)) (node (lf 26940786663461) (lf 139103322218701) (lf 86871082516496) (lf 26940786663461)) (node (lf 9002857885867424759956) (lf 16980484269) (lf 983075) (lf 9002857885867424759956))) (node (node (lf 15944059559941) (lf 55531042086981) (lf 115457101795695841518534718) (lf 983140)) (node (lf 8117414157133615939732) (lf 5839167571) (lf 3293515) (lf 8117414157133615939732)) (node (lf 1417261) (lf 69825364451359) (lf 10940022812) (lf 1417261)) (node (lf 8254906427) (lf 1007735) (lf 16912449576) (lf 8254906427))) (node (node (lf 7674638256168252850312) (lf 12175328519692063703106) (lf 3293443) (lf 7674638256168252850312)) (node (lf 10805829777) (lf 9003002017000365523092) (lf 3359079) (lf 10805829777)) (node (lf 7449468967) (lf 141302345490593) (lf 98966650126366) (lf 7449468967)) (node (lf 68723570810925) (lf 1728691) (lf 12214517814) (lf 68723570810925)))) (node (node (node (lf 1597587) (lf 8523341871) (lf 8389615675) (lf 16912449603)) (node (lf 117110136348821) (lf 7449731143) (lf 3309867) (lf 117110136348821)) (node (lf 55528894308389) (lf 51132995575837) (lf 3187075) (lf 55528894308389)) (node (lf 3691405331) (lf 909419) (lf 14227767331) (lf 3691405331))) (node (node (lf 4765048839) (lf 175926021685280) (lf 139104127525053) (lf 1925206)) (node (lf 32437673631771) (lf 15101206735) (lf 3440961) (lf 32437673631771)) (node (lf 1333091880732491784) (lf 121510330736797) (lf 98965710602256) (lf 1333091880732491784)) (node (lf 1499191) (lf 69826438291503) (lf 17046683683) (lf 1499191))) (node (node (lf 95118293082253) (lf 13758931077) (lf 9445881521099733975230) (lf 983142)) (node (lf 10551960982613844549658) (lf 6107586579) (lf 3359063) (lf 10551960982613844549658)) (node (lf 11879686309) (lf 123710025195679) (lf 13087506460) (lf 11879686309)) (node (lf 9224227824150620029082) (lf 1007699) (lf 13087703092) (lf 9224227824150620029082))) (node (node (lf 1220629) (lf 1794255) (lf 3514795) (lf 1220629)) (node (lf 123705863938193) (lf 12618104422856248672326) (lf 3178861) (lf 123705863938193)) (node (lf 16040452263) (lf 1153045214564942032) (lf 10603905054) (lf 16040452263)) (node (lf 139100906021021) (lf 16443416757) (lf 12214796342) (lf 139100906021021)))) (node (node (node (lf 4630585349) (lf 69823216672799) (lf 17114833147) (lf 123159530176596)) (node (lf 1302663) (lf 14966972615) (lf 3424565) (lf 1302663)) (node (lf 1368103) (lf 139103322218715) (lf 3416479) (lf 1368103)) (node (lf 12550856883) (lf 1925347) (lf 15033172003) (lf 12550856883))) (node (node (lf 22541129293831) (lf 565315) (lf 9445872513899808129212) (lf 15033204832)) (node (lf 981886983952621714) (lf 1712333) (lf 3178821) (lf 981886983952621714)) (node (lf 1433773) (lf 1826911) (lf 123154966773776) (lf 1433773)) (node (lf 1396180759362289702) (lf 17114718383) (lf 548904) (lf 1396180759362289702))) (node (node (lf 1171471) (lf 56630687948871) (lf 17249067261) (lf 16912449643)) (node (lf 2214846493) (lf 6241820741) (lf 3318163) (lf 2214846493)) (node (lf 11611185293) (lf 140202699612319) (lf 10469802012) (lf 11611185293)) (node (lf 68723570860085) (lf 2056437) (lf 12080431156) (lf 68723570860085))) (node (node (lf 46732801187861) (lf 6241755205) (lf 3326217) (lf 46732801187861)) (node (lf 303139) (lf 8120967253) (lf 3244399) (lf 303139)) (node (lf 3288719401) (lf 1153045214564843680) (lf 10604183582) (lf 3288719401)) (node (lf 139100905906333) (lf 8121147447) (lf 14228676692) (lf 139100905906333))))) (node (node (node (node (lf 1106053) (lf 4228341815) (lf 7986798647) (lf 819267)) (node (lf 10537312389) (lf 15906513101) (lf 3227941) (lf 10537312389)) (node (lf 1368227) (lf 9224371956933029675162) (lf 3252619) (lf 1368227)) (node (lf 11879686289) (lf 1603340847750594596) (lf 12080021539) (lf 11879686289))) (node (node (lf 13221568645) (lf 140200551768223) (lf 2072701) (lf 14228062292)) (node (lf 100066162524294) (lf 16040714383) (lf 3408183) (lf 100066162524294)) (node (lf 56627600613383) (lf 123709890928845) (lf 3441023) (lf 56627600613383)) (node (lf 1387141674136010772) (lf 13429720636300764741676) (lf 1925155) (lf 1387141674136010772))) (node (node (lf 9731907717) (lf 1728707) (lf 14093884496544902398014) (lf 138553498501216)) (node (lf 85837127663781805736230924) (lf 1712273) (lf 3162443) (lf 85837127663781805736230924)) (node (lf 1532067) (lf 69825498701855) (lf 139647641436176) (lf 1532067)) (node (lf 9076653869361651925158) (lf 2105521) (lf 876584) (lf 9076653869361651925158))) (node (node (lf 7674566190327676371080) (lf 114362498449544) (lf 3187075) (lf 139654889193596)) (node (lf 6509830161) (lf 990909030104334484) (lf 3391845) (lf 6509830161)) (node (lf 4228259887) (lf 6510321697) (lf 10603487262) (lf 4228259887)) (node (lf 4094009373) (lf 2023603) (lf 12214362166) (lf 4094009373)))) (node (node (node (lf 1335431) (lf 4228309023) (lf 2056315) (lf 1925315)) (node (lf 14295408773) (lf 14832738445) (lf 3162411) (lf 14295408773)) (node (lf 29140078370853) (lf 53332555702301) (lf 3449251) (lf 29140078370853)) (node (lf 3959857203) (lf 13208400242012121219110) (lf 1597475) (lf 3959857203))) (node (node (lf 13221798021) (lf 4094042145) (lf 1711436586065559612) (lf 819286)) (node (lf 12416458901) (lf 15101206735) (lf 3350935) (lf 12416458901)) (node (lf 1333091880732508196) (lf 123709890863261) (lf 9663963152) (lf 1333091880732508196)) (node (lf 9002839869819446395028) (lf 1135037413930401964) (lf 1335416) (lf 9002839869819446395028))) (node (node (lf 24740957921293) (lf 55531042021381) (lf 141304358756543) (lf 16912449636)) (node (lf 8117414155484147122316) (lf 6107603027) (lf 3342667) (lf 8117414155484147122316)) (node (lf 4094042157) (lf 69825364418639) (lf 10469310492) (lf 4094042157)) (node (lf 12819341499) (lf 974947) (lf 17046683688) (lf 12819341499))) (node (node (lf 7674638256168252833928) (lf 1695949) (lf 3326211) (lf 7674638256168252833928)) (node (lf 15100813471) (lf 1098999269653250196) (lf 3424615) (lf 15100813471)) (node (lf 7449600047) (lf 141302345474257) (lf 100066161770526) (lf 7449600047)) (node (lf 68723570810909) (lf 9224480056518695862450) (lf 123157516910646) (lf 68723570810909)))) (node (node (node (lf 873787397950718084) (lf 8523341855) (lf 8523833435) (lf 16913031292)) (node (lf 117110136283269) (lf 7449862223) (lf 3326251) (lf 117110136283269)) (node (lf 55528088969221) (lf 68725718556701) (lf 3219847) (lf 55528088969221)) (node (lf 12282405043) (lf 1007723) (lf 14228414548) (lf 12282405043))) (node (node (lf 1122439) (lf 175926021586976) (lf 9445872513900345131228) (lf 983126)) (node (lf 50029859676187) (lf 123709085573265) (lf 3506497) (lf 50029859676187)) (node (lf 385069) (lf 139103053717661) (lf 13087408144) (lf 385069)) (node (lf 1396149973036711974) (lf 13503516619794991923246) (lf 17046986878) (lf 1396149973036711974))) (node (node (lf 112710479126669) (lf 14295801989) (lf 9445881521099197104318) (lf 16912449638)) (node (lf 10551960982613844549646) (lf 14698586323) (lf 3408215) (lf 10551960982613844549646)) (node (lf 12685025453) (lf 140202833862863) (lf 116558702215196) (lf 12685025453)) (node (lf 1548349) (lf 1007667) (lf 116560312827956) (lf 1548349))) (node (node (lf 29139004465171) (lf 1794243) (lf 3547567) (lf 29139004465171)) (node (lf 15100813457) (lf 6510272597) (lf 3309933) (lf 15100813457)) (node (lf 16040583343) (lf 1013431976714698912) (lf 123155906297886) (lf 16040583343)) (node (lf 103915996946589) (lf 8523817079) (lf 138550679928886) (lf 103915996946589)))) (node (node (node (lf 2483200005) (lf 140200551866551) (lf 16980599003) (lf 14227898452)) (node (lf 1499295) (lf 16040714439) (lf 3473717) (lf 1499295)) (node (lf 30239724216359) (lf 123709890977949) (lf 3441021) (lf 30239724216359)) (node (lf 1482805) (lf 2056427) (lf 15033720928) (lf 1482805))) (node (node (lf 1188959098322862084) (lf 581699) (lf 9335178535360133824700) (lf 15033221216)) (node (lf 1286173) (lf 123709085556881) (lf 3227973) (lf 1286173)) (node (lf 1532077) (lf 69825498701915) (lf 9664495632) (lf 1532077)) (node (lf 1396180759832092710) (lf 1958125) (lf 1597480) (lf 1396180759832092710))) (node (node (lf 113809185431687) (lf 56630687883271) (lf 141304359002337) (lf 16913358972)) (node (lf 2214846481) (lf 6241820693) (lf 3408225) (lf 2214846481)) (node (lf 15906218149) (lf 140202699514015) (lf 15771861020) (lf 15906218149)) (node (lf 68723570860061) (lf 2007251) (lf 15772057652) (lf 68723570860061))) (node (node (lf 12147925139) (lf 7315497029) (lf 3440925) (lf 12147925139)) (node (lf 319523) (lf 6376104027) (lf 3342703) (lf 319523)) (node (lf 3288703017) (lf 1153045214430625952) (lf 138549069316126) (lf 3288703017)) (node (lf 851282596235411612) (lf 8523800679) (lf 704579) (lf 851282596235411612))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19a606e820f0469 0x19ae2f682fb0bdd 0x19b630d82fb0c39 0x19be17e82f90c59) (w 0xcdc2b0466d8cda 0x19c60eb81e3087e 0x6a60d483e10365 0x8740d9c411088d)) (q (w 0x147427343e18806 0x166146805889cf 0x10f622083dd0879 0x146a220c5250949) (w 0x102c11446738a3a 0x114233ac45108ae 0x6ea33bc3e507d2 0xb9a33cc44707ae))) (q (q (w 0xba2173c2ef07be 0xfc421b82ef87d2 0x19f60c681ba8cf7 0x19fe1f8841d086d) (w 0x1464340c5250a45 0xd4421784470a33 0xbaa341c4110802 0xf74342c09704ae)) (q (w 0xe041c6468787d2 0x148c29285088d13 0x1a3604882e88d17 0x1322347c51d0965) (w 0x107421d44c98a2e 0x11e428183da8d23 0x1276287849c8a07 0x1382349c4410931)))) (q (q (q (w 0x1a3c24d44e189c6 0x11fc28784d28d2b 0x10e2171c0c705c6 0xfd4346447f883a) (w 0x1a36108844689a7 0x1a4234bc5250961 0x1104258469988be 0x12d424e81a68d37)) (q (w 0x2442ab469d8462 0x94c173469f8aa2 0x129625281b88d43 0x692351c2c306fd) (w 0x24431346a5831a 0x11d424046a78bc2 0x12061f8862688eb 0x1aa62f280910c55))) (q (q (w 0x9b424a84dd0999 0x11c424b46ab8276 0x147428544978276 0xf641c446ad8936) (w 0x7ec1f9843a8d5f 0x1ace20086648d63 0x1a7c044808b0bad 0x16e40e485ba8d3f)) (q (w 0x1ade28e849a8d6b 0x184e2d78613002d 0x6b21efc3df0875 0x87c0a546b983f6) (w 0x148e34b8522843f 0xdb421d46bb846e 0x3cc074857686db 0x1afe1d0843c8d7b))))) (q (q (q (q (w 0x12d4360c50f0a19 0x8dc362c40d0d87 0x13b629284ec8d8f 0x4ea20bc417088d) (w 0xd6c1be4495892a 0x15c400b46c981de 0xfcc35c45698ad2 0x26c00b4571832e)) (q (w 0x1ae630c85f90142 0x147a365c69b0469 0x143c28f449d893a 0x127624e842e8a3f) (w 0xcd435046cd834e 0x1b461e881a08d9f 0x6e2369c2110371 0x1b2e20182110d96))) (q (q (w 0x8d4347c68f0a35 0x21e04380b08dab 0x13ea24ec49d0341 0xedc264c26d0992) (w 0x38410b82368daf 0x1b6e20e84508db3 0x52a36ec50708d1 0x132a0f9c1f303f2)) (q (w 0x1b7613680050dba 0x129236fc18d0341 0x100c369447988f2 0x1b4e1ec81b8894b) (w 0x52a370c18d0371 0xe220fac1f503fa 0x11c423746e3822a 0x11c60ce83ee88df)))) (q (q (q (w 0x68a26cc4e309b1 0x1b5421746e583ca 0x19f6204867c8dab 0x12373c4250295) (w 0x10aa234c46b08d2 0x65c0d5446b84fe 0x123623b848c8dd3 0x128a256c4770959)) (q (w 0x124c09d447788ee 0x128e265826c8927 0x7de0fb81f10295 0xc1a265c68f0861) (w 0x108e211835d0176 0x111a347c15b0359 0x119400246eb87ae 0x1404245446588ce))) (q (q (w 0x122e1cf86e688cf 0x1b9e204820f037d 0x6da376c41d08a5 0x13520dbc1bf07a2) (w 0x6340de41bf8d2e 0x1a5e0f2842c89ab 0x68c377c3d7085d 0x11cc24d851b0de3)) (q (w 0x126e022806688e7 0x111a28dc33705d1 0x14c24d46f3842e 0x74e0e982008937) (w 0x80a100c1830471 0x104434646f582b6 0x68a37bc4010686 0x1a6c0db46f98d26)))))) (q (q (q (q (q (w 0x92c17346fb846e 0x4ba37fc3850dfb 0xd443794701891a 0x1c0e1ec83868de7) (w 0x2dc3554705834a 0x143c2934707816a 0x66408d81aa8e13 0x574068470b827e)) (q (w 0x2c401281ae8e1b 0xd441f0470f811a 0x11341eb81c087c3 0x143c28085270952) (w 0xdfa0e0c4ef09e2 0x1c46196844d8576 0x13ba0e0c1c1071d 0x140427847098e12))) (q (q (w 0x1c4e15a837c89e3 0x13a2043c049010d 0x73c37a44e98a02 0x1432280c1af035a) (w 0x147e217850d8a3e 0xbaa05cc0b903a9 0x11bc00241d58122 0x31c027870688df)) (q (w 0x195237ac0db018a 0x10043794707824a 0x71c1de812a8e2b 0x1a0a38bc40b08a6) (w 0x88c10f4683842e 0x1c660a18202843f 0x88c2298175038d 0xe3a0bac40b083a)))) (q (q (q (w 0x1a3c0d7471b8702 0x2400380a68d1f 0x7ac18b86828e3b 0xdce1b980b08e3f) (w 0xe4225cc4bb0971 0x104421744bb8702 0x65c0ba81f28e43 0x1c9608d81ae8e47)) (q (w 0xba2277c50f09dd 0x9c175450f8652 0x1ace1fd86b28e4f 0x154a379c4110de5) (w 0x122a2a9c5f703d6 0x1ca622c8455077a 0x1aee37982170d75 0xf8e22b83e308b1))) (q (q (w 0x29e0cb819b014d 0x115e014815d0235 0x115a02cc02b00b1 0x9141314457820a) (w 0x9261248382848b 0xeba083c1070255 0x41408d412b8732 0x98e1c983a88237)) (q (w 0x9821c1c393074d 0xe541dc4261847e 0x94611e8250874f 0x4621d4c395076d) (w 0x16dc35c411981fa 0xede078849a875f 0x111a0eac3f503a9 0x100c34643b987ee))))) (q (q (q (q (w 0x126e20086f288b3 0x19c2346c1470e15 0x100435d467187e2 0x70620381c08d73) (w 0x4ea002c46d0009 0x124409d446d891e 0x123e263826c8277 0x9b2248c4cd04d9)) (q (w 0x136c180426d899e 0xf6e28283da8603 0xc02241c5250905 0x138c24243018a3a) (w 0x131e28a84f8890b 0x123a236c51508d9 0x145c09d448f8a2a 0x121e28384868277))) (q (q (w 0x130225fc507097d 0x137400244c189ba 0x124626e8490800b 0x5a23ec4af08f9) (w 0x9cc00b44af8c1e 0x91e123801684e7 0x5a121c243002d 0x8ec00b44cd8b1e)) (q (w 0x9c613880168477 0x5a13bc277002d 0x182400b44cf8b7e 0x13762fe801689b7) (w 0x5a271c617002d 0x180400b44f98c32 0x141e2f480168a0b 0x5a28ac605002d)))) (q (q (q (w 0x14dc00b45178baa 0x5e2aa80168a3b 0x9e200ac01504f1 0x3413c45258b26) (w 0x460088278801b 0x12ba13cc5ab0a49 0x42c12444af8b56 0x133607d84cc8493)) (q (w 0x133a11dc5910475 0x168426d44cf8b0a 0x13762cb84dc89b7 0x13e2271c5b309c5) (w 0x166c28244f98b6e 0x141e2c685068a0b 0x145a28ac59f0a29 0x14c428e45178b12))) (q (q (w 0x5e2a680168a3b 0x91a292c1150e09 0xeec298c011001a 0x8e229bc2d90cee) (w 0x1a6c118454d8d8a 0x163e107867d0aab 0x6821c5c1150715 0x14c22c9c1150d5e)) (q (w 0xe641d5853706ae 0xba433d82d905ae 0x1b1a298c3f10652 0x95c1234537842e) (w 0xca417482e705b2 0x7942b1459787e2 0x139c2c9459b83c6 0x5430945938d6e))))))) (q (q (q (q (q (q (w 0x168632d800d0022 0x16ae050809b0485 0x16fe050809b0c25 0x422eac20f0375) (w 0x10ea2f4c35306ae 0x80c0d645fd82c6 0x10961f584250d1e 0x63420686ad0345)) (q (w 0x181636182348c03 0x1032304c1e30a99 0x183e10b86058c0a 0xe4c0a8827f0d55) (w 0x8a230bc3870712 0x107436d845502ee 0x1ab636286688c33 0x1542212c3dd0849))) (q (q (w 0xdd2357c1e503d6 0x90a35dc357056a 0x13417146c785b2 0x78c2c7404d849e) (w 0x63437c867c8b1f 0x28404d84ce8cfb 0x1be60f186688de7 0x6aa382c24b05d9)) (q (w 0x1a340cc870b805a 0x12f625e82508d1b 0x1b7616882cf0db9 0x6b2395c41d08a9) (w 0x105a346c1990d1a 0x49438d433f867e 0x2e60cc80b8882f 0x1cb607f80fd025d)))) (q (q (q (w 0x16a397c4210875 0x4941c8428d851a 0xba2399c3810e63 0xfcc19b8735812a) (w 0x1ce604b82e88e6f 0x13e239dc1230379 0x1cf6330800d0022 0x1cfe029804700dd)) (q (w 0x6f210cc219088d 0x19e23a0c0ff0202 0x10b432e46798d02 0x10aa3a1c393072e) (w 0x1054217442b872e 0x1a120efc1df0e8b 0x5a4222468587ea 0x13d4131474782ce))) (q (q (w 0x98a247c393091e 0x11bc261474982a2 0x130e11e802104a2 0x10aa112c2250e55) (w 0x53c218442b8726 0x1d160ed8744829f 0x5960b481650e35 0xe12288c4e90a21)) (q (w 0x9a4156474b8702 0xfac21d426984d6 0x10641dc426b8362 0xf641c242ad8416) (w 0x9ae1f9826a8773 0x12ea1f5c3f50c51 0x82c11a44bb87f2 0x1d3e01782428e9b))))) (q (q (q (q (w 0x53a00fc01f0261 0xfcc1f5414f82a2 0x1d3e082874e87d7 0x1b6a3a8c40f08b5) (w 0xeb423f47538776 0x1d5e1f981f90eab 0xae603082b900d5 0xfcc348c45d0d21)) (q (w 0x1d6e27f83a88eb3 0x1d5a3a6c1db0e99 0x44282475d88ba 0x1d7e31a8015001a) (w 0x66c042868f0e49 0x1152392c68507ea 0x107422e8757043e 0x1d8625c82348eaf))) (q (q (w 0x112622583cd0891 0x105a225c4410cf1 0x1a042234679880e 0x105c14a8390888f) (w 0x105e09284070702 0x1d8e15882bd0b41 0x1b523b2c4ad09e5 0x122236ac31103d6)) (q (w 0x5439e476788f2 0x100c222473d8cc2 0x1dae20387308ed3 0x1db625884410375) (w 0x8e2225c4030895 0x844225476f8996 0x9261ce82488897 0xbaa1cec1250df5)))) (q (q (q (w 0x1c2c0d64771810a 0xeac199867e8e17 0x1dd61f681b08ee7 0x1aa01ac03504c1) (w 0x16a130c06d0046 0x8e035806d0046 0x1b2035c3590e25 0x50c116477780ba)) (q (w 0x23405841438456 0x102c376422b8092 0x26404e84ce845b 0xdae1b5836c8ef3) (w 0xb9a1b6c463086d 0x114058477b8652 0x10e02182468efb 0x46a01bc0370161))) (q (q (w 0x1a3c08d477f84ae 0x1e0e1fa81ac8f03 0xb9a3c2c4010365 0x1e260d787878efe) (w 0x11123c5c3290879 0x53c11c47098e12 0xb0c1be414f83d2 0x6b40cd874e8f1b)) (q (w 0xef41f1419b8352 0x1e3e16183748e9f 0x24e049825705cd 0x1e4620685110709) (w 0xdda3c9c2f90bfd 0xbec2ff47958586 0x1e6615783768f2f 0x1e6e1dd835707c5)))))) (q (q (q (q (q (w 0xe223cec07d0345 0x8f437145118a22 0x142c206479f8482 0x90411f87308f43) (w 0x1e8e1ad83e28e63 0x1e961dd835f07c5 0x1e9e1f88337087d 0x143a288c5110819)) (q (w 0x1c0427547a987e2 0x1eae077806a8e03 0x8d23d6c47709d5 0x60c11b476d8eda) (w 0x116620884588f5f 0x1ec60c682110375 0x1ece27984ad0949 0x6b23dac1250dcd))) (q (q (w 0x75417383ed0866 0x78c0d144338122 0xfc4045851a8f6f 0xf7e1f483de8a37) (w 0x10ea3cbc7970c21 0xff420647b987d2 0x19a434d85d48f77 0x1ef60cf81ca8d37)) (q (w 0x13b43dfc5090819 0xff430585bd0e62 0xb6417445e78bce 0x1cc60b883ca8c17) (w 0x10da3e0c35906ed 0xa0c14382e507d2 0x179c308428387e2 0x179e0f281a0850f)))) (q (q (q (w 0x15e160805700dd 0x1032160c0e50469 0x13ac28584770da2 0x7943cf81150b26) (w 0x181c308823d0b7a 0xca41f882e48da3 0x17ec04785968f3f 0x28404d823b05f2)) (q (w 0x180c14385910bfe 0x1b4430a86110f2e 0x2441fa81ae8477 0x165e3c986108b23) (w 0x17fc08683fb0a21 0x7242cb85fb0b22 0x184411d85d3032e 0xa1c120823d0c0e))) (q (q (w 0x8f60c186088477 0x99a120c3570ea5 0x5426e4047808e 0x14463128011001a) (w 0x122c0fb82210171 0x2e60c381850296 0x7de07380e10a59 0x52a116c21f0459)) (q (w 0x10ec21b8163039e 0x121c39d8118839f 0x46624a8493000a 0x121e07e81010bcd) (w 0x159c38780d90c1d 0x28404f809b099a 0xfd40d681d707ee 0x165404881c9032e))))) (q (q (q (q (w 0x122e2d6859905f2 0x165e0f580dd0c09 0xfc1d384c708f5 0xe3c1c88183052a) (w 0x1234276872d0262 0xfe420685130a12 0xc00080ff0b46 0x122c09c810301fa)) (q (w 0x1b214ac5830b5a 0x133223dc2c901ee 0x122e2f48015001a 0x6ba263c3ab08fd) (w 0x5426645d387da 0xfa266c00d0022 0xe9c0c184ff08fa 0xe4412e81310e5a))) (q (q (w 0xc00080ff071e 0x123409c810301fa 0x628484ed0a26 0xe08080ff0949) (w 0x16b201fc4410379 0xbe42d640ff85f6 0x162c3dd85ac8207 0x42d14139852a)) (q (w 0x4e428984ad0006 0x162c2d683fd0b06 0x12b40de4001852a 0x600085988007) (w 0x121a09cc2d90e49 0xa5600085870d6e 0x1e8223ec2fb0b39 0x1afa14ac5ad052a)))) (q (q (q (w 0x1d437e448783ae 0xd641aa84cc8b07 0xca41bf83790506 0x118c2ce42838b4e) (w 0x16b414a85b105f6 0xca43dc850e899b 0x133423e850f87e2 0x1a940d0807503ae)) (q (w 0x4043a084a70d6e 0x16c4081859501fa 0x42c385ad052a 0x168e14d837e899b) (w 0x143c04581e30a95 0x152e000858703ae 0x122a2f3c2170469 0xa8c1d583530b4e))) (q (q (w 0x58c10f822d0e56 0x3ec20586990cfe 0x3ee19483f10b4e 0x14ba0b1c0ef0505) (w 0x36406f837f058a 0x16d40b185670bce 0x68435b84b301f6 0x3fc2ce83290a96)) (q (w 0xa542d880fd0202 0x42c381030b2a 0x16c2000c4cd0b16 0x11f4000829508c6) (w 0xfec2d640018b5a 0x148421740018002 0x42cc40fb8822 0x3f607986a28003)))))))) (q (q (q (q (q (q (q (w 0xb241be40ff8662 0x118435d410181ee 0x58e1fa87388207 0x163a141c4090ba9) (w 0x1074212429581ba 0x4e60098138884b 0x180223ec4610a61 0x102c3ab448b87fa)) (q (w 0x14be07286d4899b 0x183a219c3f50865 0xff4356453187ee 0x13603d804c8a97) (w 0x1e2203dc3f70a6d 0x1b8a29bc3f50d1e 0xbbc35845678702 0x161e1f88337012a))) (q (q (w 0x494203818d0005 0x5bc3b3812e8007 0x19e4092840702ca 0x63401f848882cb) (w 0xf6a01fc125080e 0x14128841305a2 0x185c00e827f0e92 0xc2758389070e)) (q (w 0xfc098812f0066 0x125423684c109ea 0xe4420b81b5050e 0x5941c08407024a) (w 0x19e41ca8115031a 0xb541ed401d8002 0x1b741ed403f8836 0x123c25f841504a2)))) (q (q (q (w 0x596000827f0946 0xf6c23282cf0979 0x740b2841b007e 0xe241c3827f02a2) (w 0x6d4143800309d6 0x4bc33c8395082e 0x4941c881310066 0xfe0008381080e)) (q (w 0x2f2098c1250379 0x33c068800901d6 0x1ac2004c4570236 0xdfa05ec41f064a) (w 0x1eb41c440cf858a 0x896205822482cb 0x1952167c6d3071d 0xfba168c3fb080a))) (q (q (w 0x10f216ac41d0816 0x6f20fcc3ad03f2 0x2343be4325832a 0xfd43c0859087b7) (w 0xff42f6441b8122 0x102431b446587f6 0xde2232c4650bea 0x1a2c20644a38b46)) (q (w 0x12fe10e81b6897b 0x1aaa023c257008d 0xd260008349069e 0x8922c5c4b90465) (w 0x437a458f88be 0x11be000846e8b2b 0x12234c00108d1 0x424a40058002))))) (q (q (q (q (w 0x125e0008496892b 0x11b2249c0010925 0x409d446d8002 0x166600086aa8277) (w 0x462261c0010985 0xf4437540018002 0x172c17d85c28233 0x454206864c8b3b)) (q (w 0x68425a86c10b3a 0x38411a84b30d6e 0x167610b83470232 0x13f22d1c0050929) (w 0x18da27ec3a908d2 0x16762ce840107ee 0x16742d3c7610a51 0x98a2cec0e1042e))) (q (q (w 0xe042b3838704fe 0x4428a4263822a 0x16b63218015001a 0xe3a136c46f04d9) (w 0x13b4237c1bd07b2 0x16d608a81a48b63 0x1bc21d4c1690751 0x19cc35b831700fa)) (q (w 0x179e0f1879c8bab 0x17ee12b808f05cd 0x6b40cd83ed03a9 0x66e1fa8091006e) (w 0x12ba039c0730161 0x1b822ffc09b0142 0x147c2064601824a 0x181e194867e8a3f)))) (q (q (q (w 0x1ea30ac701070d 0x72420d461781ba 0xfc421b441b832e 0x8ca345c399073e) (w 0x8440db46998d2a 0x144c25686a5824a 0x1892356c40d0d57 0xbec31a46bb85f2)) (q (w 0xd6c22d46bf8cb6 0x15ea22dc2050af6 0x102c1ad85f3041e 0xe7c102845307c6) (w 0x7ac2c546d18736 0xcac206855f0a26 0x181c07b865f0d46 0x5040c482f90c4a))) (q (q (w 0x10140bd8399028a 0xf1c36886530c6a 0x101632d86bf0c86 0x196a2c5c0910d75) (w 0x7ac28f460785f2 0xca42af865f0822 0x3dc1bf83090656 0xbec17c86430c4a)) (q (w 0x5040c483c70792 0x196c32983ff028a 0x51631a84050cc2 0xf261d3849709fd) (w 0x6821ffc4110859 0x63c0d04405822a 0x147e23684f489ff 0x93e08b824f0711)))))) (q (q (q (q (q (w 0x49e093825f0975 0x6ca25dc3290d15 0x1252345c3f7097a 0x1efa105c2150416) (w 0x1aea35fc3510896 0x196c23184bb8976 0x15ea35dc6350cbe 0x1424340849b013e)) (q (w 0x196c1fb86bb081a 0x6427e46d38c6a 0x12bc0ca811f0246 0x26404e81bb036e) (w 0x144c256860d0d56 0x15ec2088445052e 0x1424340845907c2 0x84432d83f7081a))) (q (q (w 0x172435d86d30be6 0x162c32d40198c6a 0x6600c86428247 0x65632d845f0975) (w 0x6b438780f30405 0x17fc303862507ea 0x65409181490282 0x6da0a0c1970392)) (q (w 0x194c09286e708b6 0x1bba0a4c39b073e 0x4942af81bd03d6 0xba432983090656) (w 0x18941fa814907ca 0x12b409185c90c0e 0x103428586730a26 0x196c1fd81950cbe)))) (q (q (q (w 0x6433081410be6 0xb241e541238c86 0xe6c0c1854108c2 0x1b420a0c1450732) (w 0x7940a0823308c2 0xfec20685130972 0x65432f85c90cb6 0x6433086430bbe)) (q (w 0xe3a00cc6350246 0x4b4370412387a6 0xbec00c412d8466 0x5bc1c740198cb6) (w 0x6431a414182d6 0x51607387ae8033 0x10b20a4c35b0b1d 0x78c0d3416b874a))) (q (q (w 0x7a40b5416f822a 0x65623186a282d7 0x6f604481c90ae1 0x48612e81210b31) (w 0x17da00dc01b003d 0x3dc296401f8392 0x106410c420381de 0xe660ee84fe8433)) (q (w 0xe6e10482130925 0x140a060c0c10461 0x15220dcc1b9039a 0x28427141cd81de) (w 0x52e00c814a873f 0x87a0fac01903e9 0x640f9421f8032 0xf8600c872283e7))))) (q (q (q (q (w 0x42006c0190019 0x6400a40118032 0x106600c85e8802b 0x73a22dc0190999) (w 0x6411641cf8032 0x6600c80b8845b 0x138a05cc1930371 0x3428b41b98132)) (q (w 0x12be0e481ac8927 0x138a25dc20d0929 0x4424944cd802a 0x5426744fd802a) (w 0x89c3a744ff801a 0xe1a281c1f3044f 0x66430c45418702 0xf5c0d0455f87ce))) (q (q (w 0x3400884cc8343 0x15c60f5854e899b 0xe220d0c1a1085d 0x7342ad457b8702) (w 0x140c3ac41cd8d7a 0xa7c228450388ba 0xd822c5c245053a 0xd8639586ed0546)) (q (w 0x16b2180c4130601 0x17da2c7c35d06be 0x3dc295439f873e 0x4427f45c981e6) (w 0x177e1d0838689ff 0x14c42b545e9821a 0x28c05285148be7 0x11141d482328147)))) (q (q (q (w 0xea63a38232814b 0x73a2ffc15f0295 0x95413342238446 0x14417142558576) (w 0x184a126c315049a 0x168215dc099013a 0xb8e1ab8353065e 0x168218ac463019d)) (q (w 0xd742d0460786b2 0x186612d82f48c1b 0x189626d80990af1 0x16521dcc3b90375) (w 0xd5c2d042dd85ba 0xd7c306463586a6 0xea610a83a88c1b 0x190e0d182df085d))) (q (q (w 0x13e20dcc09d0371 0x1c6a27cc09d0132 0xa8413346538e12 0x147e28f83828cb7) (w 0x146639085190ded 0x9b232fc3530b41 0x1b212fc25f04ba 0xcb42d0426d80c2)) (q (w 0xc742d04661863a 0x1aee388837900d6 0x168235ec7110c89 0x12ea035c06b06aa) (w 0x3bc35d44bb840e 0x1af403546bb8c8a 0x1ae32280ef0d76 0xfa35dc1f50875))))))) (q (q (q (q (q (q (w 0x13ac272848d09da 0x6341c08115070e 0x2e622080b8807f 0x107422982a30e55) (w 0x69c243852489cb 0x31c0288594890f 0x14961d6814a80a3 0x8b2110c2210295)) (q (w 0x7f60fa81fd077a 0x1b2c11a85230231 0x163c11245238422 0x82e248820a844b) (w 0x179a1bfc0f306fd 0x197c1bc458f831a 0xae015828c8b2b 0xc92120c45f0481))) (q (q (w 0x118c07f428d8812 0xc9620187b081ff 0x7f22f3c4070c01 0x52411241fd88ba) (w 0x157e0cb855e844b 0x48212fc23f04bd 0x10240004121847e 0x8fe0f785d48003)) (q (w 0x10ec21e84210a49 0x27c2bb41f583ea 0x175634985e68a4b 0x1b9a2f3c4a7036d) (w 0xd5430345558aaa 0x7d611381f48c03 0x6ac23f868d0bfd 0x5d60e4817507c2)))) (q (q (q (w 0x35c02580f70eed 0x5ec0c184830a86 0x4540d3869d0932 0x172c2f081e30c9a) (w 0x3fc2b080dd0586 0x1914231806b0afa 0x6fc17a43e185ee 0x99c0c1825b0462)) (q (w 0x75c07b802f0a86 0x234385870f035e 0x7240cb85cb0092 0x1acc16685bf037f) (w 0x3fc2b080dd0586 0xd4410b83e107e6 0x1914231806b0afa 0x168a1f0c66505ee))) (q (q (w 0x44401980b50166 0x4bc099839101aa 0x93c23384f1090a 0x139c25484ab076a) (w 0xe042f384bf0382 0x184432c8655024a 0x158406e86b30b96 0x15f410b835101fe)) (q (w 0xbdc322846300d6 0xce1f085f50cca 0xc5403682a50cc1 0x150c02580f70202) (w 0xb0c231817b0306 0x2d4019864c816b 0xce2e582f70c8a 0x19140ca82410cc1))))) (q (q (q (q (w 0xb742b341c18816 0x1954168868904ba 0x114c1d886110cb2 0x84c27684e908ea) (w 0x126424f84a1040a 0x60c12681a70d3a 0x3dc2b0854303c6 0x102c0e080d901e6)) (q (w 0x1ac2be841d059a 0xbdc322803308be 0xa0a0e0c5cb022a 0x6340d284990882) (w 0x172c08a81c10bea 0xcc22f806b0afa 0x16520e0c2f70c8a 0xd5c389424d8946))) (q (q (w 0x1af41268661049f 0x1932126c64508be 0x5d20e0c5e10382 0x6c20bac3f3032e) (w 0x185408681ab015e 0xe8432a81250702 0x10741b5847f0abe 0x3dc2a1818308be)) (q (w 0x1c1c37340af87e6 0x6ae11884b10882 0x17d410780af03ae 0x1ac2be85af02ea) (w 0x150c0c180d908be 0x1914019824d01ee 0x19340e085cb05ee 0x70617b86448067)))) (q (q (q (w 0x9ac210815f0011 0x1582004c0bd087a 0xcc2f0807d01fe 0x2435840bd8382) (w 0x1d423181fb0662 0x2605e81c10066 0x6bc34781bf0235 0x6aa0afc1c9032e)) (q (w 0x150c0eb8183041e 0x17d406c80f7015e 0x172c2d78175049a 0xd94035857d0c9a) (w 0x37410b815e815f 0x57e1a883f30bea 0x121425880c101a9 0x30606e84ab0882))) (q (q (w 0x2d40608707097d 0x57c10e83510b96 0xb0c05786650d66 0xd94035857d00ea) (w 0x158405e81c1059a 0x70423180330012 0x106400a84928013 0xc92019c35706a6)) (q (w 0xabc3e0406b895a 0x2617c8008815f 0xfcc0f9872f0295 0x1adc2738486816b) (w 0xadc1bb40bd822a 0xb601682e68183 0xfc420e85fd0cfd 0x118c22e864881ab)))))) (q (q (q (q (q (w 0xc74196851082bf 0x6ae14d806c82eb 0x6fe19083330b41 0x70619483310aad) (w 0x1aea0c7c18f0345 0x2135c3f1066e 0xa1c0c68115021e 0x13041284001836a)) (q (w 0x7342078714821f 0x9460eb81e30876 0xabe12382430f3d 0x118c16ec3290d45) (w 0x4543818404862b 0xc9621b863d0742 0x2f42c980750e09 0x4541c3433187e2))) (q (q (w 0x69a1b5c3a10c7a 0x1d6a1f0c5930b06 0x1a642024419892e 0x121e0c684048907) (w 0xf9c342811b0361 0x64426143e787ca 0xb5c1724191834e 0xfba249c3f10642)) (q (w 0x424085827905ae 0x6760ce82d48217 0x9240ff81d107dd 0xd8419082d701aa) (w 0xf2a0e8c41d07e2 0x7420abc3ad02ae 0xc841de843b04d6 0x10741f883610dda)))) (q (q (q (w 0x9ae14d815683a3 0x8a609e813f0451 0x123423b801b0b69 0x45401f854109d6) (w 0xc9200dc125031a 0x11dc1f8833107d2 0xfe28584e70a26 0xe84176824b0715)) (q (w 0x10ec21e82d587d2 0x2f403a803f03ae 0xfe1f8850b09ce 0xfa41ec85df06d9) (w 0xca41f88331080a 0x10ea176c11509ce 0xbb40eb878b05aa 0xca41f880bd00ea))) (q (q (w 0xfa417240bd89ce 0xe842a0863e85ab 0x11dc05e42e5822a 0x69a176c5130a16) (w 0xe8403a838b0f5a 0x124c1b687a90496 0xca41f8841f05ae 0x87c0e84325822a)) (q (w 0x1dcc2cf840b044a 0x17bc00d863e83a3 0x35433f83a103a2 0x9ac36d401b8bb6) (w 0x8961dd840b045a 0x173c135c3530f1d 0x9ac32843318652 0x75c1948331064a))))) (q (q (q (q (w 0x3400a82ae84d7 0xca408142af8022 0x60c14a83ae864b 0x17ec2c085650a8e) (w 0xb7407780f301ee 0xabc19285cf0652 0x55a135c3ab04d6 0x1e3c0ff873d0546)) (q (w 0x1e7c07982530586 0xfa4210841f05ba 0xca41f8867f086e 0x7fc079831482af) (w 0x55c1d6826b028e 0x2f635b80bc828f 0x179c27380910dfd 0x81431f8381024a))) (q (q (w 0xe8426983e50dda 0xef411685ef0cfe 0x55e2cf875d03e6 0x15dc092820f0aa9) (w 0x14f43d2863f01c6 0xf2c0bd818502e2 0xc8421a85ad0562 0xef411685ef02ae)) (q (w 0x156c2cf81d703e6 0x55e3ae87730b0e 0x92c086877503a9 0x179c2738385070e) (w 0x18fc0488381024a 0x2441f386ed040a 0x17bc1f8847f0742 0x167c3ae83bb045a)))) (q (q (q (w 0xc842d685c50c7a 0x17140ab87730eb2 0xd7c11341578c7a 0x173c048847c844f) (w 0x40c085422d8b0a 0x9ae19483f108fa 0x12c427584410771 0x60c10782310972)) (q (w 0x9ac32885470b02 0x92c14581d70742 0x3dc07783e507d2 0x1dec287867b01b2) (w 0xca4048831509a6 0x1642116c22d07f6 0x17e40e4841b005e 0xfa41f6828b04d6))) (q (q (w 0x134c3bd867b07ca 0x14da135c3290122 0xa2e19487a907da 0xfc40e882250ea9) (w 0xccc2d641d18b3e 0x60c14a42af8642 0x9e613c824685bb 0x176a05ac1f90169)) (q (w 0x89c11041f982ae 0x5f411b42218f4a 0x75c04884ae844f 0x90a192c1970a62) (w 0x17ec173809d0132 0xcc21afc0910663 0x18fa1b0c08b066e 0x854113436d8d56))))))))) (q (q (q (q (q (q (q (q (w 0x3741af8576844f 0xfc2ed85870ab6 0x121c2f7435f8b3e 0xabc2ad81d103c6) (w 0x55c0fc801b066e 0x17ba00dc63d0b8a 0x176c20d815786da 0x18f42e2803f0bf6)) (q (w 0x3b413080a2807f 0xf2c29e8577054e 0xb940bd81830a62 0x142c273860903c6) (w 0x1492051c2b1081a 0x17bc05185db064a 0xcdc157855b06da 0x19242e283f1007e))) (q (q (w 0x103428984770036 0xfe17d863d07f6 0x3742bb809f02ad 0xfc1af83370ab6) (w 0x144c23b801b0c92 0xbec2e2863d081a 0x6140a5401b87f6 0x28e0258266807f)) (q (w 0x55e1f882d50875 0x45420281910b25 0x79c0bf82388323 0x79e04582e683a3) (w 0x9b20fcc5ab05cd 0x11740fa42618566 0x17bc00185da83eb 0x15aa136c63f0b8a)))) (q (q (q (w 0xabe2dc854f0df2 0xbb40c682830af1 0xb562318513095a 0xb542ee87b50ad9) (w 0x144c25684b9055e 0x17c405e85d0855f 0xaba16ac4630b76 0x118c35180ff01de)) (q (w 0x142c13682d50652 0xbec1fd840d0a26 0x17bc356815e84db 0xfec31f801b0b8a) (w 0x148c11642af85f6 0x14c42b742d588c6 0x5e408e82d504d6 0xefc1e28363054a))) (q (q (w 0x11f416b814303ae 0x134c077850f0cf6 0x2d419e80d90122 0x1e3c351832908c6) (w 0xabc231826d0652 0x1034355822c816b 0x2d42c2858d0b4a 0xfec157846304da)) (q (w 0x8541da8444816b 0x1e9c27a840f08da 0x7640f0855b04c6 0x9fc0c881d703c6) (w 0x159c093836b0a82 0x242138381022a 0x144c23b82fb0c82 0x1a04276850b09ce))))) (q (q (q (q (w 0x18f41fd840d0a12 0x6c0af85c50bb6 0x1a3c3bf412785f6 0x72404885910866) (w 0x6c093819707e2 0x6e05a82fb0c7e 0x49e0e480910515 0x50e2e781470d21)) (q (w 0x118c29a80bd0a7d 0xca41f88142817b 0x17ca0a1c5b908c6 0x1a0406c80ef04a2) (w 0x50c1fd840d0a12 0x1a8c17d83f10b72 0x143a0a1c32908c6 0x60c2a681d70152))) (q (q (w 0x36423180f7017a 0xfec0a1840d0a16 0x49c19484630d46 0x108a00dc0b50036) (w 0xd4422540b585ae 0xac415e800c817b 0x8e434a8404824f 0x12c20a1c0e503c6)) (q (w 0x8442dd4147817a 0xa542fa415f8b9e 0x646286840c82f3 0x8561c983970d2d) (w 0xdda116c2170891 0x302128c3550636 0x4a432940c186b2 0x1e3a094c4030436)))) (q (q (q (w 0x78c298421b863a 0x8f6071823c84c7 0x9ae2eb80090bb1 0x9b600d800909b9) (w 0x18ea13fc29f0795 0x24288428b87ee 0xc8c05a42958ebe 0xb1c0c3806e816b)) (q (w 0x14b404c851c853f 0x2c401b804b0092 0x17b400485ea855f 0x7ac34f81ac857b) (w 0x12c216ac19f03ae 0x78c2ce42e5888e 0xc960f2859c85db 0xd7e004801b0c39))) (q (q (w 0x9ae2ec801b04d5 0x4442a08151025d 0x142c2738513091a 0xdb6035852886d7) (w 0x10441fb84bd0889 0xe5e35787208717 0x162434f83f50361 0x4240eb81e503d6)) (q (w 0x4c00584dd020a 0x4542c243af801e 0x24428b81a709b6 0x3c005801300ea) (w 0x97c185859e8773 0x42c1c8828d0206 0x141c1f283e9024a 0x16241fa841b09a6)))))) (q (q (q (q (q (w 0xe242678117022a 0x136c12582530702 0x10bc140830905ce 0x3c0058013085a) (w 0x4c4283410b8b52 0x4242c881c9099e 0x3c2d283f9020a 0x1612084c00b0026)) (q (w 0x42428b84db080a 0x13b41dc810b07ae 0x12b423b84e70ce6 0xebc289850b0a12) (w 0xfe417c840d09ba 0x4c13685b30b4a 0x1622084c00f0016 0x1aac2b385070836))) (q (q (w 0xb9c26d824b099e 0x19cc39083b90612 0x144c285847709ce 0xbe420684dd075e) (w 0x3c13685b307f2 0x4242db800b0026 0x144a084c5af0b4a 0x1412035c40d00d6)) (q (w 0x3c00580130212 0x4e193844c801f 0xd61c780350719 0xde2084c32b05cd) (w 0x7943b6410b8636 0xbe426e4131831a 0x9b60ad870c84bf 0x86a185c0df0d71)))) (q (q (q (w 0x23c175421b88be 0x1fc0468504871b 0x26c0508504871f 0xebe04887828723) (w 0x10120d0c6730341 0xee635b86730dde 0x682100c0e70401 0x37c11c41a18d6e)) (q (w 0xafc39e43bf8306 0x49426a42bf856e 0xb6017802c878b 0xdce047802506e6) (w 0xcd619a83230019 0xf9616c83f50ee1 0x1ba1f3c32b0f0d 0x60c2a380f70096))) (q (q (w 0xb0c22b854d02f6 0xbec32443ef8b9e 0x6c33381eb07de 0x57401543ef87f6) (w 0x18ac1f7863a8057 0x3cc136415d8cca 0xbec324832b07ce 0x5742b2826d8116)) (q (w 0x576332862b0c76 0x1994315826d0c75 0x554014805a84db 0xafc030806d00ce) (w 0xa6193831b0e7a 0x12c014802d09f1 0x3942a385810c92 0x9b42b280e301ba))))) (q (q (q (q (w 0xa60ae80d90c56 0x34606581d301a1 0x5560f580e30471 0xe320aec0e506d1) (w 0xbec31d41d384ae 0xc8c174426d8cca 0x4260458108857f 0xba21c6c32b06ed)) (q (w 0x2161fa82d9010a 0x844201818d0ed9 0x9c36343e783d6 0x42401b80b105d2) (w 0x5ba1f7c0f30656 0x37c3d7442180ea 0x9bc13a83388847 0xa6c14284fc8673))) (q (q (w 0x132c0aa429b8606 0x111e1eb876c887b 0xc2a067c0f7019d 0x196c1db430b8306) (w 0x12c2159c0490566 0x13bc16743b78896 0x11142948527095a 0x37c03d42cf8806)) (q (w 0x112e17c85d88893 0x1762226c6af0a95 0xdc43c6445785f6 0xa6c22b85db06de) (w 0xdbe10887688537 0x1c8214dc29b0bc1 0x10ea1b8c3f70322 0x8b21e0c43f0782)))) (q (q (q (w 0x124021422d868e 0xdf414d83788087 0xde622685508537 0x1dca21fc08f0e4d) (w 0x5dc36d444d88ba 0x5de20e8455039e 0x5da07ac0f506ed 0x5120bbc3f108ba)) (q (w 0x3c402d41458422 0x1372034c06900da 0xa2a0e7c0a10136 0x3fc2ab428b8d66) (w 0x125e314847f8c3a 0x12be24b801b0c9d 0x12fe05783550999 0xa0c2f1841b0bed))) (q (q (w 0xf4c1c485cd022a 0x139c34087150232 0x144c2858509095a 0xb0c1bb833d0bf6) (w 0x103400d857f042e 0x94c2308667097e 0x79c35183770496 0x158c16180f30656)) (q (w 0x12bc24b801b0c8e 0x1b121c4c2f907f6 0x824236441b87f6 0x19b431b44978426) (w 0x12fe24d85ce895f 0x130629e80df0aed 0x175c261c44b0bc1 0x189c00486368997))))))) (q (q (q (q (q (q (w 0x2040478272899f 0xc6c19384fe89ab 0x13a617d85c489bb 0x1662275c18302a9) (w 0x8d4218816704f6 0x53e0a787450472 0x10b405282810991 0xbfc20883f706e2)) (q (w 0x144c25c8411085e 0x1424340850b0ce6 0x1a2c14b83f7081a 0x54421640a58716) (w 0x16820a8c1e90466 0x5d20b3c31b064e 0xd4c10d41758652 0x132622e87548437))) (q (q (w 0x1062112c45d0449 0xff43624419872a 0x10f60f5843c89df 0x53a028c0db00a1) (w 0x5cc032414f8856 0x342032c06f00ce 0x7341bb405980b2 0x87c394442b86ca)) (q (w 0x3c10f44f98816 0x13f609e8718843f 0x1b22283c3f90a99 0xe24331450d88c2) (w 0x18f42b3863e8713 0x1446231878a8a1f 0x1eba041c0830c15 0x6c310451781c6)))) (q (q (q (w 0x6c2e0451d8012 0xd5408545238b9a 0x1496147806e8217 0xc1a049c32b0125) (w 0x2c205dc0bb063e 0x12e4096430781de 0xbec31c412d895a 0x15602a829e863f)) (q (w 0xe7a14fc2f90cc5 0xfb438745278136 0x17da29ec1b9087e 0xdc27145278a4e) (w 0x191a09cc1390456 0x66c07b866305f6 0x1514258866903ae 0x1bec0db81830882))) (q (q (w 0xa7c31480dd041e 0x49432b419b8b9a 0x17340dc857f0336 0x6c20cdc5270c72) (w 0x138c05383e50056 0xb2423d806f0072 0x8dc0eb854502f6 0x13bc32386690a2e)) (q (w 0x2ac056866305f6 0x18a41f585cd0336 0x83c06e8639053e 0x2fc29381b90afe) (w 0x1eac1e3847a8057 0xc9c02384cd0542 0x9440dc80ad0bf6 0x145a01cc0ef0592))))) (q (q (q (q (w 0x199c2b1821109de 0xb0c198850d0656 0x7c01c85450b66 0xe633180910b9a) (w 0x1be16b831b09a5 0x29e19380910d41 0x134c1f680910a6d 0xe24048802a8157)) (q (w 0x72401c871d0c72 0x199a015c6470156 0x2ae33183fd0d7e 0x4ac1e581710311) (w 0xeec08083e30452 0x2ac0b8c46106ae 0x5c2055c2b50afe 0x2ac2664171856a))) (q (q (w 0x7c0e4806f014e 0x7e31c86470072 0x29c26681b502e1 0x1c5a01cc0d300de) (w 0x284280859106e6 0xe42fb81970a4e 0x24421283f50b66 0x7c323802b0656)) (q (w 0x3bc29e83068057 0x7c32383f50122 0xe4015857e8073 0x7c04881388057) (w 0x108c20d8638803f 0x7c07b8545042e 0x198c2e6802b0cce 0x7e01c857f0c8e)))) (q (q (q (w 0x7e00f831f0cc5 0x24421f80250ba5 0xa7c31c402b87ea 0x7e00f80398c52) (w 0xff420686c30845 0xe043c840ab841e 0x7a41d2876e8273 0xb0c286417182fe)) (q (w 0x4c019829a8337 0x60c283403388c2 0x1abc2f085b90bba 0x3642f0826b0bc6) (w 0x176c07b853501e6 0x946230878e8373 0x1db214dc4570bb5 0xb9a150c1db0326))) (q (q (w 0x61c01f425984b2 0x61e1848370807f 0xe5a14dc29b0bc1 0x3bc1c683770612) (w 0x126c2b68785067a 0x17642f0826b0bc6 0x15b425e849a860f 0x17642ee83f9013e)) (q (w 0xc7e2f0826b0bc6 0x130c2eb81b90065 0xa6c1b2831f0bca 0xce019829a8373) (w 0x1784019844b0bad 0xde413585e28067 0xcc07780f30ada 0xa6c0dc85d10bc2)))))) (q (q (q (q (q (w 0x6e43dd85d08067 0xb0c183426b8bc2 0x6e42e882110536 0x142c28486730d02) (w 0xcc2f284cb04d6 0x6e609281b68067 0x1d7a07ac32b01e9 0x11aa135c31d065a)) (q (w 0xd5c3af427d84fa 0xbe430f429b86a6 0x27431243078036 0x1b7a18ec05301a6) (w 0x962096c477025a 0x7242c84259864e 0xd5405d431f832e 0xc9e19386a08177))) (q (q (w 0x6460f7819107fd 0xcb61fd83f90c61 0x1c024824504a9 0xbe4315400784de) (w 0xbe42ab40498c76 0xbe431042558ab2 0x54c0d343558c62 0x214016824682a7)) (q (w 0x18c2042c3f505d2 0xd7c31642478a3a 0xc1e183862e85d3 0x3421afc3d70d2d) (w 0x22c1f740d181d6 0xd7e1af81a286e7 0xde608a86b707c1 0xde41c4c3090771)))) (q (q (q (w 0xf8604f8574872f 0x19221f2c18d0dc9 0x81c150426d84da 0xfbe107876c8543) (w 0x4dc0be84830705 0xa5c24886d709ee 0x116422282ff0502 0x14a43908743085a)) (q (w 0x100c208812d0a42 0x7940c681b5050e 0x5f616b82be826f 0x4de2138211026d) (w 0x173213cc00d04f1 0xb42e942bf8ae2 0x156204bc163012e 0x56402d416383d6))) (q (q (w 0x9e202dc06d00ce 0x83c09840678022 0x1c8406181a28263 0x5660f5818d07ce) (w 0x1b3a041c32b0105 0xcd42fd41a38116 0xf741f482ea84f3 0xbfe2fd877885d7)) (q (w 0x1e5219ac2f90a45 0xf9e2e280ef09ba 0x173c345809f02bd 0x17341f3833d06b6) (w 0x57e2e280ef062a 0x72e05886f30395 0x152a1f3c4d30065 0x1a6a1f4c54f057e))))) (q (q (q (q (w 0x12cc339842f07ae 0x25604a80328837 0x10961de873108a5 0x1442044c0890065) (w 0x10b60eb82bf0756 0x16ec379808f04b1 0x1704216854f0a96 0x6be0d7803284b3)) (q (w 0xca0d6c1ad0065 0x6c401940918122 0x6a60d480328363 0xca03fc07f0065) (w 0xfcc019408d811a 0xfd61fa803287e7 0xca0e4c1c90065 0x67c0ff4197832e))) (q (q (w 0x6660cc803283ff 0xca0f8c1f10065 0x7ec019442d8d0e 0x10fe374803283f7) (w 0xca0eac1d50065 0x140401944458d1e 0x7ce0f980328897 0xca229c70f0065)) (q (w 0xfac01944578e6e 0x116e22d803287d7 0xca235c75d0065 0x8ac019447b8d0a) (w 0x10ce21980328457 0xca00cc0190065 0x161c01943db87b6 0x6f60de8032897b)))) (q (q (q (w 0xca261c5030065 0xebc01942d585aa 0x1660cf8058875f 0xca037c06f0065) (w 0xac019401f803e 0xc7e18f80328057 0xca1c7c38f0065 0x67c0684085810a)) (q (w 0x29e053803281a3 0xca04bc0970065 0x67c0e540338e6a 0x6c0048572833f) (w 0x15cc00485748397 0x6a608681a88997 0x6660cc81f10361 0x7c603e81ef0cf9))) (q (q (w 0xd7a091c3cd0245 0x90a266c6b70ce6 0x166c2454243801e 0x1034239850a8917) (w 0xa7e004829e88e7 0x128a12ac2550ac1 0x9d613782750676 0xcee0c681e30ed9)) (q (w 0x10bc34b82810705 0x1ecc091438383ca 0xb3e10882cf07ae 0x128e13782b700b5) (w 0x144c25681b90831 0x7941b844d38422 0x13be2e185cf066a 0x19e16c82d700cd)))))))) (q (q (q (q (q (q (q (w 0x88a16cc4b909d5 0xe32111c41d089e 0x17c02d444f8586 0x3dc045808f0082) (w 0xadc137858509aa 0xa741e3837c8083 0xadc251806d008e 0xfa42b5405b81ee)) (q (w 0x17e37987790b76 0x17a02dc04b00b5 0x10ba02fc5c30036 0x1ad40f184ef0ea2) (w 0x11405881c50386 0xc241f485bb00be 0xa9c03083770ad6 0x6c2a7805b054a))) (q (q (w 0xcd4206850b0ce6 0x10415b85c307f6 0x12fc2b5404181ee 0xcac07a80c106ae) (w 0x142434080f70082 0x170c1fd8335081a 0x11843cd4041856e 0xc64186820a80b7)) (q (w 0x81402d85cf06e2 0x38c0aa82350302 0xa442de85c7057e 0x144c25c801b0a9e) (w 0x170c1fd8335081a 0x1e62020c0410a66 0x1c542b5835901d6 0x40c2e7405f8822)))) (q (q (q (w 0x1a04020832b00be 0xcd41fd840d0a12 0xfec30740418b86 0x584025805880bf) (w 0x1bc06580cd033e 0xddc17f8363060a 0x24c045810901e6 0x13742e1801b0586)) (q (w 0x17a02cc4430082 0x17e2a785c301ba 0x15ac020836502bd 0x170c00d82bf00be) (w 0x22c12c405980b2 0xd4c2b584ff064e 0x1642e7825106b6 0x13a402084dd05b6))) (q (q (w 0x6402982b88083 0x1661a3821880a7 0xcea020c0410b85 0x85c2d3405f841e) (w 0x39419d40618936 0x24e1b6878480db 0xa7a020c0410b95 0xe9c01a40c18e3e)) (q (w 0x172a01ac4c509f6 0x170c02085c105f2 0x32e18a84ce8083 0x7e2066c0ef0629) (w 0xb618f8091005a 0x17e20480dd00bd 0x3d62f582f90bd9 0x10da068c14d01a1))))) (q (q (q (q (w 0x9420a6c41d08be 0x556194844d0536 0x8440eb83b70469 0x92c09c824682bf) (w 0x57c28881570742 0x1a8c3c780d9067a 0x119423183290c5e 0x4e62f681550c76)) (q (w 0x18dc30b80ff0ab1 0xa94011415582f6 0x14ec07b878d01fe 0x9bc1d680410846) (w 0x103428984b9042e 0x18dc23182b502aa 0x108c080853a8047 0xf2c151804108c6))) (q (q (w 0x144c25c82170046 0x118c15a8155081a 0xefc02040238c6e 0x14ec07f855903c6) (w 0x556077857501ee 0x5520abc32d0819 0x55c1f985130972 0x1d7c0ca83ab029a)) (q (w 0x53610d863704d6 0x17b429d80ab0081 0x9041ab840b0202 0x118c2868575029a) (w 0x15d20a6c2c30c6e 0x18ec23187ab0046 0x8e31b814d0516 0x15d406c85310c6d)))) (q (q (q (w 0x53431d819501de 0x78c1f9843a82ab 0xd8c20f815503ae 0x9ac0ca837501de) (w 0x3fc2ac82c308c6 0x99a011c023029a 0xf6c2a14127824e 0x556273857a829b)) (q (w 0xdbc0afc2970831 0x4661eb811902c3 0x60618183330ebd 0x73a0a6c14d0c25) (w 0x28400b85ab0212 0xbe429c41958136 0x15a20cfc53b0a86 0x23403f801701ba))) (q (q (w 0x15cc17c857480ff 0x38c022852c811b 0x14aa0e1c5490ad2 0x37406f8017008a) (w 0xdc058809b0386 0x28403f401781b2 0x5e04f81c9002e 0x3642be80df0299)) (q (w 0xe4417c819480ff 0x67c06f808c829b 0x1fc0a680450056 0x3c0e480a10136) (w 0x2c404f8017017e 0x72406c80170112 0x14540708568802f 0xf6c0fb84c080ff)))))) (q (q (q (q (q (w 0x27c050809b00fe 0x5e00b81c901b2 0x1fe2f6801b0579 0x1682044c2c70145) (w 0x9dc13985050036 0xa54271800f04e2 0x3c139827104ee 0x2b4015408d89c6)) (q (w 0xce1fa80328057 0x21204bc3f5012d 0xe4c28f4085820a 0x2b60f282d48147) (w 0x64206fc3b50251 0x7c414f410587ee 0x53606e82628253 0x7520c8c1e50999))) (q (q (w 0x10441d4419580ce 0x4c620481308387 0x2005c00b00a5 0x64c26940018226) (w 0x142c0f2839680a7 0x7160208113881a 0x142c26d83970119 0x10404681e5081a)) (q (w 0xeba046c50507f6 0x6520f8c1970392 0x234007827104e6 0x97c282408d8486) (w 0xe1a046c613011a 0x6940d383d90852 0x64c0b68118832b 0xdbc0b581bb036e)))) (q (q (q (w 0x6c208cc4110422 0x100c0dd41a587ea 0x28404641b18422 0x126c2fb407380e6) (w 0x5f42d641bb80fe 0x7de1fa80950d9e 0x142c273850f0081 0x79c12583fb081a)) (q (w 0x18b40fb85ad0646 0x2320fbc08b0d9e 0x18f204cc09d0132 0x191c31683fb038a) (w 0x5041e441c585d2 0xdac17881b70172 0xe04092876b0cf2 0x14242768513095a))) (q (q (w 0x1904206863f0173 0x18b41fd863d0886 0x114a0a0c1f70522 0x28408d80850192) (w 0x7240f8819702b6 0x1040a085ef063e 0x19b40e283f50116 0x44c31e40858c8a)) (q (w 0x18b417483fb0c8e 0x41c0e341418c8a 0x7c4050844b09fa 0x24420581c9032e) (w 0x105c05c410787ea 0x13b431f81070bde 0xfec31e840d0a12 0x110c320862d05d2))))) (q (q (q (q (w 0x2160a080850c8a 0x2e603e831708e5 0x10432280850cd9 0x15dc24d8646810b) (w 0x192404f862d05d2 0x10342848681010a 0x506042864907ee 0xd241d1827d0709)) (q (w 0x5441ec819302da 0x139c33981b1036e 0x144c28584b9095a 0xfdc206868b0716) (w 0x4620adc4110422 0x142425686730d02 0x191a08cc5130a16 0x18f431682e902b6))) (q (q (w 0x190430181410bde 0x50632280850c92 0x9fa0adc1dd031d 0xa14212416d8532) (w 0xeac263843703e6 0x2320c7c3f3083a 0x360068011002a 0x6e2008c1730311)) (q (w 0xdea00ac513095a 0x320b9c31b06a6 0xd4c006418986ae 0x4c3c683570327) (w 0x15e02b800c8373 0x320e2c2150cb9 0xbf4042418f831e 0x56c0518190810b)))) (q (q (q (w 0x1ce043807282b7 0x63e2308241031d 0x4ba0c8c0dd0c11 0x28408e838f0352) (w 0x4760cb81c9038e 0x6a62ab81c106fd 0x21417c80230071 0x71e17c862e8383)) (q (w 0x36400b83890d45 0x776206854d0a16 0x75c0f2848d0239 0xcb420681dd0a26) (w 0x7042f6840b038e 0xbe40208461040a 0x494237411d810a 0x15d43d183b106aa))) (q (q (w 0x12b42308205041e 0x103428484ed0a26 0xbe408e804107fa 0xf34321411d810a) (w 0x19cc360840d07a2 0x8cc25984b50d6e 0x1b040ab41c783ca 0x5c11b81dd896a)) (q (w 0x4740e081c701ea 0x1a8c197829a8383 0x8c01c81630f1a 0x12e411b823301b2) (w 0x7041fe840d0a26 0x21423082f9023a 0x164c17081a6823b 0x7060f281150772))))))) (q (q (q (q (q (q (w 0xf340e3c1e50939 0x149414d41f787a2 0x12c06780f70202 0xb2423082f902f6) (w 0x4740208183033e 0x11402b4085810a 0xd4c22d400b8016 0x52022c40b031e)) (q (w 0x7940964015841e 0x14e40c1819080af 0x5d416180cf0352 0x52402282410ae6) (w 0x11840428041001e 0x155a022c40b0cda 0x1e3429c80f309d6 0x1c0e7411d8202))) (q (q (w 0x4741ab8353001a 0x12e4314866d08c2 0x104022840d0a26 0x116042862107f2) (w 0x66c2b980150819 0x17ac1fe866d0082 0x2143108085008a 0x116190800c802b)) (q (w 0x1012042c08f0119 0x44c1e883cf02ca 0x5a420c408f822a 0x4b6045855c823b) (w 0x17520a4c2e50469 0x6aa0b2c58f0422 0xaac1b44169854a 0x52e007814a82eb)))) (q (q (q (w 0x11f20c7c00f03e5 0x3c00c41a9801e 0x6ae00784c28033 0x8920e7c00f03f9) (w 0x3c1b041f3801e 0x7f6007833083f3 0x5da021c00f0085 0x3c27c4177801e)) (q (w 0xfe007803e8417 0x88a10cc00f06e5 0x3c0fa421b801e 0x886007822083eb) (w 0x3ea007c00f0059 0x84420181e500ae 0x3ee1ee82ee805b 0x1a420fac60d03e9))) (q (q (w 0xcac12841cf839e 0xb5c30c81268447 0x74e0e982570596 0x7600e87650789) (w 0x1952036c21100d9 0x1040f081d9003a 0x15840fc857d0b3a 0x198c267864d00da)) (q (w 0x7631b86650d66 0x104428c83670291 0x1acc108801d03ca 0x7631b86650686) (w 0x15f2036c0810109 0x19941768081813e 0x19c2042c01d0bea 0x146c1ef80fb0786))))) (q (q (q (q (w 0x167433181d7066e 0x27c045857d064a 0xbdc31380850ac2 0x18dc332801d0bea) (w 0x11441dd81be803b 0x21622e841d02ee 0x35412484710295 0x1bb40df8067077a)) (q (w 0x117420e840b09ca 0xfbc2be4177889a 0x113434881d703ea 0x242678481066e) (w 0xcdc0e740098c6e 0x12ec20a852e839f 0x2c20ecc4910b32 0x12c076809d00da))) (q (q (w 0x1ef40a181830a86 0x17d40c685610082 0x1ef404340ed8c9a 0x3b607680e90576) (w 0x4c42b080090cc5 0x74076857d00be 0x17d40c684650c6e 0xaec12b82b28013)) (q (w 0x15f40d180b50b42 0x39407085430ac2 0x2600e800901ce 0x2402fc2f70c4d) (w 0x7cc0df40098c6e 0x5dc10f821b0992 0xb6c2058481010a 0x53c14982f4810b)))) (q (q (q (w 0x11dc1e683d50a42 0x135c259816f0d9a 0x3b60f181150342 0x17ec02383390489) (w 0xc42df8047858e 0x3b403b807908d2 0x125c1b484d104d2 0x27c2be83450736)) (q (w 0x137c27582c10a86 0xc440b881a10966 0x18442b080e503c6 0x45431b83650cb2) (w 0x214331864d0082 0x16fa018c01d0012 0x19341dc83090bf6 0x21433181e50082))) (q (q (w 0x16fa03cc01d0012 0x3c416380ed8e7e 0x80411c854302f6 0x15f407080790966) (w 0x198c01881e5013e 0x2400e8041010a 0xc02004c63700be 0x150a00ec34b016e)) (q (w 0x3bc07b857d05ba 0x10400486450c6e 0x1adc33981588063 0x6c418a84a70cc6) (w 0x2432285610062 0x3740304031831a 0x21619484ce80f3 0x118400986350201)))))) (q (q (q (q (q (w 0x108432640b781ee 0x10bc16c852081c3 0x4c616183770612 0x8fc31380e1064d) (w 0x38c11c84b30d6e 0x104409886010306 0x3bc065866303de 0x199400486450082)) (q (w 0x522070c5610a86 0x60c10b848307ae 0x1acc020864d03c6 0x36c31b866506a2) (w 0x150c2b080e10afa 0x4c604f85f481c3 0x1042158309005a 0x3fc33180bf0586))) (q (q (w 0xb606980090c8a 0xb430080070575 0x1914070802d8cca 0xc2c2be40bf8012) (w 0x38407f8663017e 0x2432280410a86 0x189a05fc6370cca 0x274058816500da)) (q (w 0x199402087bd026e 0x3dc06586630096 0x17d40048645017e 0xc4094862680db) (w 0x17d4036857d043a 0xc62b086370cca 0x7bc01880790101 0x32c33186370ac2)))) (q (q (q (w 0x2432280bf01ee 0xb432240318cca 0x24a016c0310012 0x3dc0658663043a) (w 0xd440048645017e 0x18dc332802d0afa 0x8cc0bd80ec80db 0x126c10b85290972)) (q (w 0x15f403685f503ca 0x32c3318031005a 0x199405f82c501ee 0xb600486450c6e) (w 0x552018c1790c6d 0xbac32a84b30496 0xeec10284510462 0x11841ba816700b6))) (q (q (w 0x1a22036c64d0586 0x195416883b104ba 0x13b423a83e300a2 0x126425082050426) (w 0x189c03e816f0d3a 0x2a4326811500da 0x36c31b86590c22 0x60c018840b03c6)) (q (w 0x15840cd857d0082 0xb423083750612 0x14600486450586 0x1e31a80070b7d) (w 0x1040c1803100a2 0x1914016819b0afa 0x4d2018c5610012 0x8c41cd8469007a))))) (q (q (q (q (w 0x31402780b30306 0x119c23a84b3018e 0x69c24f84a10d6e 0x1f43268115009a) (w 0xc2431381ef059a 0x93435181b90cc6 0x196430880db0062 0x15f423080410c6e)) (q (w 0x24322802d0336 0xec04440318ac2 0x18d4147828900ca 0x33c080824d04ea) (w 0x150c02580f7016e 0x11840cd82c30062 0xc60048645005a 0x3cc07e82e30f19))) (q (q (w 0xb423080310077 0x195a004c0090c8a 0x6c2ac402d848e 0x6c33340318ac6) (w 0xe941ff404d8092 0x1fc2fb404f83da 0x7b40a9835e80a3 0x116199804480cb)) (q (w 0x192036c0150c55 0x142c339851308ee 0x19c05d800c80cb 0xcac19380af01f6) (w 0x9f41d1874a80fb 0x1f6075807c80ff 0x160411181030325 0x24e193832b00fa)))) (q (q (q (w 0x11dc285806502b5 0x1f42ae40658a26 0xbec00440a98af2 0x142c23b81c0815f) (w 0x2ce004840d0a26 0x122a011c0230c71 0x2de00480750116 0x42c009824f0019)) (q (w 0x73a05dc46101de 0x9240ce40bf87e2 0xf0403380d503fe 0x1cac37684e50302) (w 0x15640f182c1040a 0x102c226845d017e 0xf8205fc41d07e2 0x53400440c58a62))) (q (q (w 0x10411e8008818f 0x15d400d857e8197 0xc01640d58012 0x103428980090082) (w 0xe004805108ca 0x1040f284870c5d 0x1034057851308ee 0x19ac004800308ca)) (q (w 0x18ba057c00906ca 0x36e00480410226 0x23401381090ab9 0x1dc0e680370162) (w 0x81c36f800100e2 0xf9405b8113041a 0x12b402b828303ca 0x104206851308ee)))))))))) (w 0x6340a084270012 0x19cc10a87bd01b6 0xc232840d0a16 0xc0af0012))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,117110202622005),(1,12214829109),(2,1823994134176776196),(3,1148541615004377208),(4,983093),(5,5172554243986944121212337986248756),(6,14631420108),(7,120960574742580),(8,97318322962575),(9,1153045213960839328),(10,17114497145),(11,12281348129),(12,9408636702147627589684),(13,139102516093015),(14,1032479775090480891390486372381),(15,16912449588),(17,15100510294),(20,139649050722388),(21,117107183362100),(22,8322490470),(24,959352490859372572),(25,990909030104014900),(26,7951590967785100351851008195412014),(28,16913170556),(29,1153061707440169080),(31,12483698833),(32,40),(33,14161166473),(34,139103053717710),(35,76170591736419152154378373),(36,139652204839033),(38,1143983582907146327),(39,14020097521898190446637),(40,100063880618038),(41,7646782890897227670525416539783209),(42,779210707002597512),(44,14093884494344469569567),(45,140202833731774),(47,116556286402647),(48,4686035992508430024735),(50,113945870635098974840012820),(51,117112150016204),(52,515044718053547153251739172996),(53,572023681048830005),(54,116556689252436),(55,123709756710964),(57,828762947488817288),(60,4686035992508430016541),(61,572023676351021087),(62,1013427024818315412),(63,114861087508187283341484109),(64,12281905182),(65,1099002018432000147),(66,139103322218616),(67,101165808459909),(68,13289160849),(71,527400240132001921056234709033),(72,14295408692),(73,8301994186211524067358),(74,117108525670452),(75,990909028358987828),(76,1302660),(81,4021840609816753848364),(82,314474553374939050463822594108),(83,123709353992244),(84,8301994181260499730460),(85,544965794233311249),(86,9002839868166621528125),(89,4612217498714459512873),(90,1148538315798208669),(92,37783396506494488721924125),(93,140202833780895),(94,1860056470931300383),(95,792358703498655677174814261301),(96,572004987136368669),(98,6752080354656597278752),(99,69822545387549),(101,64874743046161),(102,139103322153119),(103,140752589652113),(104,5111724359634686218524970929528877),(106,959353590370443294),(111,4686022490508392587311),(122,116560447348790),(128,140752589668497),(130,4686036011203349094429),(131,9408974501808239247412),(132,123709353918621),(135,1824004033674256388),(137,64379912125497863817306153),(140,113945944534688353395449911),(141,11544076420),(142,4095636594410358448172),(144,17614360255194815450199064448174727207),(145,1612356293946564646),(147,981893583572369541),(149,138554371571884),(150,117107988398108),(152,10671292470),(156,9335065928323394642006),(157,1769972931565568044),(160,1835104),(162,11806488217656794357777),(163,1445725305213214751),(165,12483674284),(168,14020966716627682312237),(171,3080313),(174,12986944728738600452125),(175,4095636603756207259692),(176,7748194942240917650448755074646060),(177,85770296279101),(180,8228180198765087563912),(181,1711436586065633325),(182,1153051260872089776),(184,4612140932570307436576),(185,77380661308244186030014624),(186,106389051217826614836723729),(190,1098998719897116820),(195,995365345026842684),(196,1148541615004664012),(199,139100905914420),(200,4464643519734020825117),(202,881506399871442015295228903444),(203,12282388532),(204,9002853371271070253108),(205,17114603679),(207,14228258832),(209,14295867549),(210,7859159749997756579892),(212,1148557008301629588),(213,9408979010358151995444),(214,9002857885867223187508),(215,9002839868169239298100),(217,14093884498194169839678),(219,170428463505446),(221,115459130960063595429675039),(222,139100503121972),(223,1139532216055480440),(225,115464222261430140369600559),(226,208924121587765),(227,4612235508163019161636),(228,12416639028),(229,1139497575264215070),(232,1441176622521909277),(233,846824739205122138485692285015),(234,117112082825268),(236,170158797699029966205144363584085859598365),(238,2629753),(239,1711436584052023325),(243,120960574849181),(248,117110606323764),(251,563015380537614372),(252,139102516404381),(253,139100905775156),(254,120960574546068),(257,123705862897680),(261,1153061707239055532),(268,1099002018432221341),(272,1153061706232332447),(275,1441221702901375008),(276,105015575683230),(277,101165808263220),(278,1720444884026662943),(285,67),(295,1153061707440578720),(298,14228357148),(304,7637744768021773295752),(310,17047486590),(316,117111814070405),(323,1491011),(325,17046642807),(326,1396163716931960851),(335,8322211925),(336,563014828567224352),(342,1720444884764835899),(343,828750302298750992),(345,932352885542494341),(359,572017632728244262),(360,974935),(371,120960574849172),(387,16979533924),(389,4686035992507154948113),(398,716158662146629732),(399,117110270623796),(403,123709353992340),(406,991351),(415,14093884494344469831742),(437,13909308957866978517030),(440,572025880273715260),(444,126038634221539773659914281),(449,114861382656092462492590124),(453,572025880273862718),(454,8302034749398522790045),(456,12282003542),(459,126038375570805974517588009),(460,1387177408666705956),(462,3800308532600855928864),(463,1134987379305578550),(467,1648386740299874350),(479,1441184868859109393),(499,120960574963764),(501,134698496589876),(506,16443416628),(511,1711437685778645052),(523,13208332683068297371689),(524,4095636594410358423596),(525,794795288506923059197159661597),(529,1441185968370737169),(534,138003004563508),(537,9482765981703577468980),(542,4612172457767900258321),(543,9002857885867558862900),(544,3383607),(546,9002839868169843277876),(547,4538430500977466859552),(548,572023676351012881),(550,140204712829133),(551,1013431976244543645),(553,9002839868168970739764),(555,1139527817807241268),(556,1720444885033271351),(562,1491063),(565,140204712501300),(566,1751958533056086060),(571,3547445),(572,15237542063728671211558),(573,117112082309172),(575,1139527260400418844),(578,3514655),(582,3547433),(583,37480722203628425615786028),(585,139102919499972),(586,1819512527466643500),(589,1720444885033213983),(594,1396185707164614694),(598,3547447),(599,15034122326),(604,3547457),(605,1819512527802261548),(606,1153060607123234868),(613,139102449287198),(615,16980279416),(620,3514711),(624,3514721),(627,3416421),(629,1441220602986995729),(630,3383655),(632,3481959),(652,38388006895682650913603639),(653,139102516822173),(663,563017030140674077),(664,572023677156327455),(677,544968543951904797),(678,545000430124793888),(681,1135007172124975158),(691,13134545706772720951337),(701,1603338098971279396),(709,9445881521099733786758),(713,15385039458423552778281),(715,4612231018857646776349),(716,262470492037476332793191841836),(728,124833028388021398292324390),(740,123705862881296),(755,228702579777574),(756,1603411770545578082),(765,14765695109),(770,545000430259109920),(821,123157517115446),(823,15033376853),(825,3416445),(826,633902378359559148982603464862),(827,1153061708313116883),(828,13208364209366676987945),(832,3383679),(833,4686035995259021262879),(836,13208400242012121243718),(837,572025880273731646),(843,1711436586065690677),(849,140752589652128),(850,1396185710385881129),(851,81921670021172),(852,1143996227424780340),(853,1697926885419704361),(854,4686017995155236642857),(876,1441221706256875551),(883,1396163716931960863),(893,279253416688271392),(899,65974388989991),(906,1720444884831887391),(910,12215107717),(921,108203214751036998244818985),(931,14093884496544902029359),(933,1603340847884836932),(934,1441221708136013856),(945,14631444600),(949,13208332681418425950249),(981,140752589545631),(987,1387137825643929620),(989,25233924151)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2746917,get4 s2746917 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2746917 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x119400081130be1 0x600180090082 0x1aa001c12d0151 0x5402480f508ca) (w 0x472000c0090002 0x78412582910ace 0x19c02c822d0db2 0x68c06a837903ce)) (q (w 0x12e40fc83370a36 0x1a0428584e70a26 0x1041fb840d0a12 0x27c06a40278012) (w 0x9c2ac8037818e 0x2418386390002 0x9e0a0861b0c72 0x18ec00481dd017d))) (q (q (w 0x186c31c8001004e 0x2433780230282 0xcb42a640278046 0x24020818301ce) (w 0x9e202bc02703ca 0xe4402cc2570566 0x156400080570a76 0x15c17e861a80af)) (q (w 0x10202bc1410012 0x18bc0f28009011e 0x156401381090496 0xb7c032405780ae) (w 0x144c25c81c30166 0x186c0f283710626 0xa2c20685090d02 0x5402480270082)))) (q (q (q (w 0x44a024c00900ae 0xc44317811503ee 0x12401380090082 0xc24067853a80af) (w 0x12cc0e3846109d6 0xe5c1e883cd0516 0x10431781150226 0x9c02481ef0012)) (q (w 0x2e202bc0570282 0x15c00a861b0516 0x24013804903de 0x26c02c839e804f) (w 0xbec0a04049836a 0x13202bc009004e 0x1a8c06a84610892 0x24013808b00fa))) (q (q (w 0x1040c1832b01e6 0x24013801b0a8a 0x6c00080570092 0xc60048031004e) (w 0x93c00981730019 0xefc001401388c2 0x103428984b90a7e 0x9c1fd811303ca)) (q (w 0x15c01880410012 0x28c18e80d08007 0x70c15685790502 0x10441ff871506e2) (w 0x4c1bb8651067a 0x3cc19580030592 0x144c25c855d025a 0x1424340850b0ce6))))) (q (q (q (q (w 0x44c0f2801b081a 0x2401383fb00ae 0x132001c0310082 0x151407b8013006e) (w 0x6c1fd80cb0586 0x40048003004e 0x1d34051403180ae 0xc6403280c303a2)) (q (w 0x12e408283710386 0x103428486810a26 0x24020802707f6 0xc9c006403783de) (w 0x1edc22a807506a6 0x13d41c183d7081e 0x84c0bf846d00b6 0x165c0c88209040a))) (q (q (w 0x11dc23080bb0af2 0x6c33981c50a26 0xe5c01b86510816 0xc01881ef00ae) (w 0x9c1fd840d0a16 0xe00080090082 0x4e07b82c90025 0x11fc063809f0995)) (q (w 0xc00a862b0002 0xd94004802705f2 0xbe4001862900ae 0x43a000c009004e) (w 0x6541cc84950042 0x11dc08a804f0b26 0x12e40e1862309ce 0xa0428486810a26)))) (q (q (q (w 0x104434b81e5085e 0xbe400180150c56 0xfec206850b0ce6 0x40048041004e) (w 0x9c17c80030c3e 0xfb40d240018012 0x404a81fb08ae 0x62c08681a48007)) (q (w 0x106408f84a5025e 0x5440eb81db023a 0x12b42468673014a 0x144c28586ab0972) (w 0xa1c1c5840d072a 0x8442018411036a 0x2c04c40098002 0x405a80e90032))) (q (q (w 0xb4c186801c8017 0x1d340b084588033 0x61a00ec411044e 0xcac01940218aa6) (w 0x11042d840278002 0x12c41eb84788063 0x3940f5852f046a 0xde00081ae8067)) (q (w 0x252024c0010359 0x41fa404f8002 0x166000819680af 0xf9a032c0010859) (w 0x4353406b8002 0x1d6000843e80e3 0x111203bc00103a9 0x40c7408b8002)))))) (q (q (q (q (q (w 0x23e0008452811b 0x11aa04ac00107d5 0x423d409b8002 0x2a6000822a8147) (w 0x12f2057c0010865 0x40de40b18002 0x2d600081aa8167 0x24205bc0010d51)) (q (w 0x400f40918002 0x2e6000831e803f 0x29a015c0010055 0x403740a78002) (w 0x2ee00081c880df 0x66204bc001012d 0x400b40bf8002 0x3e000800e802f))) (q (q (w 0x41a061c00103e1 0x40d240c78002 0xee230803a8003 0x3bc065c0a90131) (w 0x76c0f4815e81a3 0x356052868b0716 0x189a06dc4cf0071 0x5431d406d80da)) (q (w 0xbe404040e18c6e 0x3ae05d80d081d3 0x170c3dd86ab0c61 0x3de2f6863701db) (w 0x5c06181d70189 0x31607b861b0c6e 0x31606282db095d 0x31207bc125059d)))) (q (q (q (w 0x9ec0ae40fb85f6 0xc2478561061e 0x15ec3a5810d0222 0x96c2a180890496) (w 0x14a43b58145067e 0x12b427884e10962 0x1a9425484ab0882 0x3dc2f383b309ce)) (q (w 0xd0c20081250702 0x1954108801b0c9a 0x5b2001c0c50036 0x11421a80f9030a) (w 0x124c0578127013e 0x2ec02c82e7011e 0xbc061808d0166 0x22c08d80b9004a))) (q (q (w 0x17d402c80bb0172 0x7c00d80710006 0xa7c04a80410476 0xbec3134003818a) (w 0xe062829f0006 0x14a42568707036d 0xd0c22c80258422 0x21c06480968113)) (q (w 0x30c05c808b0236 0x2242fa80590176 0x21e16d807100ae 0x1a0c28c81310af9) (w 0x21c2b0831103d6 0xc02080c505f6 0x31407d805e8007 0x22c08d40038006))))) (q (q (q (q (w 0x21e02885f480bf 0x22632683070c9d 0x1ab2001c0030281 0x104325808b8802) (w 0x1842bc408d8c5e 0x5c05d80ad013e 0x22404685f100b2 0x18bc17c861f00ae)) (q (w 0x14c25240618c9a 0xe2c14b812501be 0x144c25682110d16 0x1034285867302d6) (w 0x14e030841107ee 0x434027818b0001 0x47c0978559094a 0x35411781d703d6))) (q (q (w 0x5ac029801d014a 0x12b424686730d02 0x142c28483950972 0x104206838b0a26) (w 0x84409c801f0822 0xfdc11d8003036a 0x2b40c3400180c2 0x17b402c80bb001e)) (q (w 0xb6c02b80010046 0x8c00140018006 0x8e0688574803b 0xd3406a807f0b31) (w 0xe2c3458747052e 0x1a04273821700f6 0x144c25c874d0a12 0x1034285867302d6)))) (q (q (q (w 0x8c030841107ee 0x3b407a80170176 0x411d80030c66 0x862000c637003a) (w 0x38c157401d80ae 0x2440f5860501b2 0x72c2b985490afe 0x142417c8211017a)) (q (w 0x8e0008401081a 0xdc2029c1bb0add 0x30c00f830903ae 0x1d203dc01b001e) (w 0x75c23184390bd2 0xe404a840f07a6 0x15cc24d87150a62 0x8c029801700f6))) (q (q (w 0x142c273800305f2 0x18420685090d02 0x344011c0010802 0x12402785608073) (w 0x12602b81d703d6 0xe2016c08b0059 0xb402880bb0166 0xb60008003003e)) (q (w 0x1a0422c834f0011 0x4200840d0a12 0x1f401081fc8013 0x14c0018091084e) (w 0x142434080910012 0x2ec0008401081a 0x8a004c041005a 0x240688003003a))))))) (q (q (q (q (q (q (w 0x22c08c40098006 0x1840008401081a 0x3d405d80ca8043 0x242b980ef0042) (w 0xb424d800305f2 0x10420685090d02 0x17d2004c0010802 0x3c10b8423028e)) (q (w 0x334067857d0a86 0xc2318085099e 0x12b42798732801f 0xbcc32a8125036e) (w 0x940d940218bea 0x7c20080610042 0x1042fa8211001e 0x1582010c0090002))) (q (q (w 0x74024857d00f2 0x2ec02c800301d6 0x2ec0258072803b 0x3042a185610b92) (w 0x7431380030616 0x7431380e90002 0x4007801f0042 0xda000c0090082)) (q (w 0x484344400380be 0xb9c12980668013 0xb6c03881bf00d6 0x760318068801f) (w 0x114006835d0169 0x113422e809b0442 0x4ec00080348043 0x7ac223852e8047)))) (q (q (q (w 0xb6000826c804b 0x6da01ac45d0161 0x144c2ba84ad041e 0x49431b81570042) (w 0x74c03440378082 0x12c00d800f0562 0x13642a180d700ba 0x12ac0bd8183090a)) (q (w 0x83c3738345073a 0x8422680e50afa 0xdc00d85610136 0x7c0a08125080e) (w 0x6c32a400f8082 0x25401a800f0c62 0x3e043802d003e 0x18ba00dc00100d9))) (q (q (w 0x8a00fc64d05f6 0xdac0db820d040e 0x12b43198381024a 0x10428484ed0a26) (w 0x68c00682910c62 0x15c31b840d02fa 0x12010c465009e 0x4cc1468117007a)) (q (w 0x13cc24484ad025e 0x13ec1d386790062 0xc240b884bb0276 0x834107857d03fa) (w 0x49402786fb0542 0x402081830cb2 0xfc00e400581ce 0x1c7408d80bf0296))))) (q (q (q (q (w 0x3c4025800b00aa 0x3414880050a86 0xbec0be81a30ec6 0x119402780570476) (w 0x1600d801f0042 0x8400282fb0ca9 0x18c2002c01b003e 0xe8c20981d9082e)) (q (w 0x7441068431085e 0x181425c867309da 0x142c28480e50622 0x10342ac81630a26) (w 0x18dc02083fd0c66 0x2e0a0801f0476 0x7604c809d008d 0x104106811f0065))) (q (q (w 0x16641a081748043 0xe8c0ef842f0826 0x12dc21e867309c2 0x7ac27581830966) (w 0x10418880e502e2 0x102410780248047 0x742be402581ca 0x840118543004a)) (q (w 0x8ec17d86590ac2 0x6c0a0801f084e 0x3c002800b0812 0x160a0802d0036) (w 0x16002866b0be9 0x3e402380af0b15 0x19416b80c9024e 0xac05180a90bf6)))) (q (q (q (w 0x2e4001802f0142 0x24405d809f0186 0x6c205805900ae 0x5a2001c005005a) (w 0x10c2278547007e 0x9c07980bf0156 0x3402b80930106 0x2e42fc806f014e)) (q (w 0x1602080010cca 0x1eac02583c704c1 0x13ac2c082030a8e 0x142b281eb0a96) (w 0x13420685130972 0x119431d85f90cca 0x29c03780b9001a 0x40018029016e))) (q (q (w 0x6241c640058082 0x3cc03780a70586 0xf2c00882a88017 0x8a403b812b04ca) (w 0x66c02d83bb0cee 0xd5c16184610026 0x6a403780a7001a 0x2c0d480c70122)) (q (w 0x6c00280030122 0x382002c2db0007 0x14000866505f2 0x5431b400b8006) (w 0x191417b80050016 0x14001800b002a 0x37420d8234801b 0x95410781eb062e)))))) (q (q (q (w 0x36c0cd803b0afa 0xc23280150bea 0x5401d400f800a 0x240914011800a) (w 0x10bc20786750762 0x13b4339801903be 0x10f425884b30746 0x4f409f818309d6)) (q (w 0x1964080820b033e 0x7ac07082d108c2 0x4412a831702e2 0x3c00b80db0caa) (w 0x3400580150c9a 0xc002804101a6 0x3400780070002 0x204002800b002a))) (q (w 0x2c00a800d001e 0xa 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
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
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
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
  have u52 := (R u116 Z2647 116)
  have u115 := (R u120 (R u116 (R u100 Z2679 100) 116) 120)
  have u114 := (R u120 (R u116 (R u100 Z2685 100) 116) 120)
  have u124 := (R u120 (R u116 (R u100 Z2690 100) 116) 120)
  have u84 := (R u120 (R u116 (R u100 Z2692 100) 116) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2746917 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z1548 u96 96),(R u57 Z3011 57),(R Z4084 u107 107)⟩,⟨(R u76 Z489 76),(R u37 Z1913 37),Z3456,(R u76 Z489 76)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2299,Z3830,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u32 Z1196 32),(R u57 Z2490 57),Z3980,(R u32 Z1196 32)⟩⟩,⟨⟨(R u1 Z44 1),Z1595,(R u121 Z3138 121),(R Z4117 u115 115)⟩,⟨(R u76 (R u75 Z546 75) 76),(R u101 Z1997 101),Z3569,(R u76 (R u75 Z546 75) 76)⟩,⟨Z943,Z2361,Z3879,Z943⟩,⟨(R (R Z1310 u28 28) u58 58),Z2753,(R Z4002 u114 114),(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u76 Z172 76),(R u37 (R u1 Z1678 1) 37),Z3210,Z4135⟩,⟨Z677,(R u120 Z2053 120),Z3639,Z677⟩,⟨(R u85 Z1064 85),Z2387,Z3913,(R u85 Z1064 85)⟩,⟨(R Z1367 u11 11),(R u120 Z2887 120),(R Z4023 u84 84),(R Z1367 u11 11)⟩⟩,⟨⟨Z335,(R Z1787 u36 36),(R u120 Z3298 120),Z4161⟩,⟨(R u32 Z787 32),Z2135,Z3762,(R u32 Z787 32)⟩,⟨(R u85 Z1110 85),(R Z2430 u107 107),(R Z3958 u124 124),(R u85 Z1110 85)⟩,⟨(R u32 Z1511 32),(R u121 Z2934 121),(R Z4047 u124 124),(R u32 Z1511 32)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u32 Z1556 32),(R u57 Z3015 57),(R Z4088 u114 114)⟩,⟨(R u76 Z497 76),(R u101 Z1936 101),Z3508,(R u76 Z497 76)⟩,⟨(R u85 (R u65 Z873 65) 85),Z2329,Z3858,(R u85 (R u65 Z873 65) 85)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z2565 u52 52) u58 58),Z3984,(R (R Z1229 u84 84) u96 96)⟩⟩,⟨⟨(R u65 Z67 65),(R Z1600 u96 96),Z3178,Z4122⟩,⟨(R u76 (R u75 Z592 75) 76),Z2009,Z3577,(R u76 (R u75 Z592 75) 76)⟩,⟨Z954,Z2367,Z3886,Z954⟩,⟨Z1335,(R Z2777 u56 56),Z4007,Z1335⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R u101 (R u65 Z1704 65) 101),(R Z3235 u64 64),Z4140⟩,⟨Z713,(R u120 Z2057 120),Z3663,Z713⟩,⟨(R u85 Z1073 85),Z2394,Z3940,(R u85 Z1073 85)⟩,⟨(R u76 Z1423 76),(R u120 (R u116 Z2904 116) 120),(R Z4029 u84 84),(R u76 Z1423 76)⟩⟩,⟨⟨Z402,(R u37 Z1875 37),Z3321,Z402⟩,⟨(R u76 Z804 76),(R Z2166 u108 108),Z3780,(R u76 Z804 76)⟩,⟨(R u21 Z1133 21),(R Z2459 u64 64),Z3962,(R u21 Z1133 21)⟩,⟨(R u32 Z1515 32),(R u121 Z2940 121),Z4052,(R u32 Z1515 32)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u32 Z1560 32),(R u57 Z3106 57),(R Z4097 u124 124)⟩,⟨(R u76 Z501 76),Z1958,Z3519,(R u76 Z501 76)⟩,⟨Z896,Z2345,Z3862,Z896⟩,⟨(R u57 Z1245 57),(R Z2618 u52 52),Z3991,(R u57 Z1245 57)⟩⟩,⟨⟨Z88,(R u32 (R Z1627 u28 28) 32),(R (R Z3184 u58 58) u64 64),(R (R Z4126 u107 107) u115 115)⟩,⟨(R (R u76 Z617 76) u108 108),(R u120 (R u100 Z2043 100) 120),Z3614,(R (R u76 Z617 76) u108 108)⟩,⟨(R (R Z1013 u28 28) u52 52),Z2371,Z3899,(R (R Z1013 u28 28) u52 52)⟩,⟨Z1339,Z2806,Z4013,Z1339⟩⟩,⟨⟨Z262,(R Z1734 u36 36),Z3258,(R Z4147 u114 114)⟩,⟨Z723,(R u57 Z2074 57),Z3689,Z723⟩,⟨(R u21 Z1080 21),Z2401,Z3944,(R u21 Z1080 21)⟩,⟨(R u85 Z1478 85),(R u57 Z2922 57),Z4034,(R u85 Z1478 85)⟩⟩,⟨⟨Z406,(R u101 Z1890 101),Z3328,Z406⟩,⟨(R u76 Z814 76),(R u44 Z2172 44),Z3789,(R u76 Z814 76)⟩,⟨(R u85 Z1157 85),Z2476,Z3968,(R u85 Z1157 85)⟩,⟨Z1532,(R u121 Z2978 121),(R Z4057 u114 114),Z1532⟩⟩⟩,⟨⟨⟨Z35,Z1569,(R u57 Z3118 57),Z4102⟩,⟨(R u76 (R u75 Z539 75) 76),(R u101 Z1985 101),Z3563,(R u76 (R u75 Z539 75) 76)⟩,⟨Z906,Z2349,Z3873,Z906⟩,⟨(R u121 Z1268 121),(R u101 (R u85 Z2736 85) 101),(R Z3997 u107 107),(R u121 Z1268 121)⟩⟩,⟨⟨(R u75 (R u65 Z125 65) 75),(R (R u32 (R Z1632 u28 28) 32) u64 64),Z3206,(R Z4131 u107 107)⟩,⟨Z647,(R u120 Z2047 120),Z3619,Z647⟩,⟨(R u21 Z1049 21),Z2379,Z3907,(R u21 Z1049 21)⟩,⟨(R Z1363 u28 28),(R Z2830 u56 56),(R Z4017 u84 84),(R Z1363 u28 28)⟩⟩,⟨⟨(R Z296 u69 69),Z1756,Z3262,(R Z4156 u124 124)⟩,⟨Z777,(R u121 Z2100 121),Z3722,Z777⟩,⟨(R u85 Z1105 85),Z2417,(R Z3951 u107 107),(R u85 Z1105 85)⟩,⟨(R u32 Z1501 32),(R u57 Z2927 57),(R Z4040 u107 107),(R u32 Z1501 32)⟩⟩,⟨⟨Z476,(R u101 (R Z1904 u69 69) 101),Z3341,Z476⟩,⟨(R Z827 u96 96),(R u44 Z2226 44),Z3818,(R Z827 u96 96)⟩,⟨Z1180,(R Z2484 u108 108),(R Z3973 u114 114),Z1180⟩,⟨Z1544,(R u57 Z3001 57),Z4064,Z1544⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z1550 u96 96),(R u57 Z3012 57),Z4085⟩,⟨Z492,(R u101 Z1932 101),Z3460,Z492⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z2304 101),Z3833,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u32 Z1199 32),(R (R Z2537 u114 114) u115 115),(R Z3981 u84 84),(R u32 Z1199 32)⟩⟩,⟨⟨(R u65 Z62 65),Z1597,(R u121 Z3143 121),Z4118⟩,⟨(R u75 Z550 75),(R u101 Z1998 101),Z3570,(R u75 Z550 75)⟩,⟨Z944,Z2362,Z3880,Z944⟩,⟨(R (R Z1311 u28 28) u58 58),Z2770,(R Z4003 u115 115),(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R u101 (R u65 Z1692 65) 101),Z3211,Z4136⟩,⟨Z684,(R u120 (R u100 Z2054 100) 120),Z3641,Z684⟩,⟨(R u85 Z1066 85),Z2388,(R Z3915 u124 124),(R u85 Z1066 85)⟩,⟨(R u75 Z1373 75),(R u120 (R u116 Z2896 116) 120),(R (R Z4024 u84 84) u107 107),(R u75 Z1373 75)⟩⟩,⟨⟨Z336,(R (R Z1817 u107 107) u115 115),(R u120 Z3304 120),(R Z4165 u124 124)⟩,⟨(R u32 Z791 32),(R Z2142 u58 58),Z3763,(R u32 Z791 32)⟩,⟨(R u85 Z1111 85),(R Z2434 u107 107),Z3959,(R u85 Z1111 85)⟩,⟨(R u32 Z1512 32),(R u121 Z2935 121),Z4048,(R u32 Z1512 32)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u32 Z1557 32),(R u121 Z3038 121),(R Z4089 u115 115)⟩,⟨(R u76 Z498 76),(R u101 Z1937 101),Z3512,(R u76 Z498 76)⟩,⟨(R u85 (R u65 Z875 65) 85),Z2332,Z3859,(R u85 (R u65 Z875 65) 85)⟩,⟨Z1235,(R (R Z2567 u52 52) u58 58),Z3985,Z1235⟩⟩,⟨⟨(R u65 Z68 65),(R Z1602 u96 96),(R (R Z3179 u58 58) u64 64),Z4123⟩,⟨(R u76 (R u75 Z597 75) 76),Z2020,Z3578,(R u76 (R u75 Z597 75) 76)⟩,⟨(R (R Z985 u84 84) u115 115),Z2368,Z3896,(R (R Z985 u84 84) u115 115)⟩,⟨Z1336,(R u120 Z2793 120),Z4008,Z1336⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z1712,(R Z3236 u64 64),(R (R Z4141 u114 114) u115 115)⟩,⟨Z719,Z2064,Z3665,Z719⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2395,Z3941,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R (R (R Z1442 u84 84) u96 96) u124 124),(R u120 Z2909 120),(R (R Z4031 u84 84) u124 124),(R (R (R Z1442 u84 84) u96 96) u124 124)⟩⟩,⟨⟨Z403,(R u37 Z1879 37),Z3322,Z403⟩,⟨Z807,(R Z2167 u108 108),Z3783,Z807⟩,⟨(R u21 Z1140 21),Z2465,(R Z3963 u84 84),(R u21 Z1140 21)⟩,⟨(R u32 Z1516 32),(R u121 Z2941 121),Z4054,(R u32 Z1516 32)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 Z1561 32),(R u57 Z3111 57),(R Z4098 u124 124)⟩,⟨Z503,(R u37 Z1959 37),Z3521,Z503⟩,⟨Z897,Z2346,Z3864,Z897⟩,⟨(R u57 Z1248 57),(R u37 (R u21 Z2710 21) 37),Z3992,(R u57 Z1248 57)⟩⟩,⟨⟨(R u1 Z92 1),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z3200,(R Z4127 u107 107)⟩,⟨Z619,(R u100 Z2044 100),Z3615,Z619⟩,⟨(R (R Z1014 u28 28) u52 52),Z2372,(R Z3900 u84 84),(R (R Z1014 u28 28) u52 52)⟩,⟨Z1340,Z2823,Z4014,Z1340⟩⟩,⟨⟨Z284,(R u100 Z1749 100),Z3259,(R Z4149 u115 115)⟩,⟨Z724,(R u57 Z2076 57),Z3710,Z724⟩,⟨(R u21 Z1083 21),Z2411,Z3945,(R u21 Z1083 21)⟩,⟨(R u85 Z1481 85),(R u57 Z2923 57),Z4036,(R u85 Z1481 85)⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),(R u101 Z1894 101),Z3331,(R u75 (R u65 Z434 65) 75)⟩,⟨(R u76 Z816 76),(R u44 Z2175 44),Z3792,(R u76 Z816 76)⟩,⟨(R u85 Z1158 85),Z2477,Z3970,(R u85 Z1158 85)⟩,⟨Z1533,(R u121 Z2979 121),Z4060,Z1533⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1571,(R u57 Z3124 57),(R Z4114 u107 107)⟩,⟨(R u76 (R u75 Z541 75) 76),(R u101 Z1986 101),Z3564,(R u76 (R u75 Z541 75) 76)⟩,⟨(R (R Z932 u84 84) u114 114),Z2356,Z3874,(R (R Z932 u84 84) u114 114)⟩,⟨(R u121 Z1271 121),(R u101 (R u85 Z2742 85) 101),(R Z3998 u107 107),(R u121 Z1271 121)⟩⟩,⟨⟨(R u75 (R u65 Z129 65) 75),Z1659,Z3207,(R Z4132 u107 107)⟩,⟨Z648,(R u100 Z2048 100),Z3620,Z648⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2380,(R Z3908 u107 107),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R Z1364 u11 11) u28 28),(R u120 Z2840 120),(R Z4018 u84 84),(R (R Z1364 u11 11) u28 28)⟩⟩,⟨⟨(R Z298 u69 69),Z1765,Z3263,(R Z4157 u124 124)⟩,⟨Z779,Z2117,Z3735,Z779⟩,⟨(R u85 Z1107 85),Z2418,Z3952,(R u85 Z1107 85)⟩,⟨(R u32 Z1504 32),(R (R u57 Z2929 57) u58 58),Z4041,(R u32 Z1504 32)⟩⟩,⟨⟨Z477,(R u37 Z1908 37),Z3351,Z477⟩,⟨Z830,(R u44 Z2229 44),Z3820,Z830⟩,⟨Z1182,Z2485,Z3976,Z1182⟩,⟨Z1545,(R u57 Z3002 57),Z4081,Z1545⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1553,(R u57 Z3013 57),Z4086⟩,⟨Z495,(R u101 Z1933 101),Z3465,Z495⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z2317 101),Z3841,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u120 Z1218 120),(R (R Z2562 u52 52) u58 58),(R Z3982 u84 84),(R u120 Z1218 120)⟩⟩,⟨⟨(R u65 Z64 65),Z1598,(R u121 Z3144 121),Z4119⟩,⟨(R u75 Z555 75),(R u101 Z1999 101),Z3572,(R u75 Z555 75)⟩,⟨Z945,Z2365,Z3881,Z945⟩,⟨(R (R Z1312 u28 28) u58 58),Z2771,(R Z4004 u115 115),(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u76 Z178 76),(R u101 (R u65 Z1698 65) 101),(R Z3233 u64 64),(R Z4138 u124 124)⟩,⟨Z694,(R u100 Z2055 100),Z3644,Z694⟩,⟨(R u85 Z1068 85),Z2389,Z3916,(R u85 Z1068 85)⟩,⟨(R u75 Z1377 75),(R u120 (R u116 Z2898 116) 120),(R Z4025 u84 84),(R u75 Z1377 75)⟩⟩,⟨⟨(R Z352 u69 69),(R u116 (R u100 Z1847 100) 116),Z3317,(R Z4166 u124 124)⟩,⟨(R u32 Z793 32),(R Z2164 u108 108),Z3775,(R u32 Z793 32)⟩,⟨(R u21 Z1130 21),Z2435,Z3960,(R u21 Z1130 21)⟩,⟨(R u32 Z1513 32),(R u121 Z2937 121),Z4049,(R u32 Z1513 32)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u32 Z1558 32),(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64),Z4092⟩,⟨(R u76 Z499 76),(R u101 Z1938 101),Z3515,(R u76 Z499 76)⟩,⟨Z883,Z2339,Z3860,Z883⟩,⟨(R u57 Z1239 57),(R Z2615 u52 52),Z3986,(R u57 Z1239 57)⟩⟩,⟨⟨(R u65 Z69 65),(R Z1604 u96 96),(R (R Z3180 u58 58) u64 64),(R Z4124 u107 107)⟩,⟨(R u76 (R u75 Z599 75) 76),(R (R Z2034 u36 36) u56 56),Z3579,(R u76 (R u75 Z599 75) 76)⟩,⟨Z990,Z2369,Z3897,Z990⟩,⟨Z1337,(R u120 Z2794 120),(R Z4011 u124 124),Z1337⟩⟩,⟨⟨Z258,Z1729,Z3237,(R (R Z4145 u114 114) u124 124)⟩,⟨Z720,(R u57 Z2067 57),Z3668,Z720⟩,⟨Z1076,Z2398,Z3942,Z1076⟩,⟨(R u21 Z1462 21),(R u57 Z2919 57),(R Z4032 u84 84),(R u21 Z1462 21)⟩⟩,⟨⟨Z404,(R u37 (R Z1888 u5 5) 37),Z3325,Z404⟩,⟨(R u76 Z808 76),Z2168,Z3784,(R u76 Z808 76)⟩,⟨(R u21 Z1142 21),Z2471,Z3964,(R u21 Z1142 21)⟩,⟨Z1518,(R u121 Z2944 121),(R Z4055 u107 107),Z1518⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u32 Z1562 32),(R u57 Z3112 57),Z4099⟩,⟨Z504,(R u37 Z1970 37),Z3524,Z504⟩,⟨Z898,Z2347,Z3866,Z898⟩,⟨(R u57 Z1251 57),(R u37 (R u21 Z2716 21) 37),Z3995,(R u57 Z1251 57)⟩⟩,⟨⟨(R u1 Z104 1),(R (R u32 (R Z1629 u28 28) 32) u64 64),Z3204,(R Z4128 u107 107)⟩,⟨Z621,(R u120 Z2045 120),Z3616,Z621⟩,⟨(R (R Z1015 u28 28) u52 52),Z2373,Z3901,(R (R Z1015 u28 28) u52 52)⟩,⟨Z1341,Z2824,Z4015,Z1341⟩⟩,⟨⟨Z287,(R u100 Z1751 100),Z3260,(R (R Z4151 u115 115) u124 124)⟩,⟨(R Z747 u11 11),(R u57 Z2083 57),Z3716,(R Z747 u11 11)⟩,⟨(R u85 Z1103 85),Z2412,Z3948,(R u85 Z1103 85)⟩,⟨Z1496,(R u57 Z2924 57),Z4037,Z1496⟩⟩,⟨⟨Z459,(R u101 Z1895 101),Z3337,Z459⟩,⟨Z818,(R Z2196 u11 11),Z3810,Z818⟩,⟨(R u85 Z1168 85),(R Z2482 u108 108),(R Z3971 u107 107),(R u85 Z1168 85)⟩,⟨Z1536,(R u121 Z2982 121),(R Z4062 u124 124),Z1536⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1572,(R u121 Z3132 121),Z4115⟩,⟨(R u76 (R u75 Z543 75) 76),(R u101 Z1995 101),Z3566,(R u76 (R u75 Z543 75) 76)⟩,⟨Z936,Z2358,Z3875,Z936⟩,⟨(R u121 Z1274 121),(R u101 (R u85 Z2745 85) 101),Z3999,(R u121 Z1274 121)⟩⟩,⟨⟨Z147,(R u37 (R u1 Z1666 1) 37),Z3208,(R Z4133 u114 114)⟩,⟨(R Z670 u69 69),(R u120 (R u100 Z2049 100) 120),Z3632,(R Z670 u69 69)⟩,⟨(R u85 Z1060 85),Z2382,Z3909,(R u85 Z1060 85)⟩,⟨(R (R Z1365 u11 11) u28 28),(R u120 Z2841 120),(R Z4020 u84 84),(R (R Z1365 u11 11) u28 28)⟩⟩,⟨⟨Z300,Z1782,(R u120 Z3292 120),Z4158⟩,⟨(R u32 Z780 32),(R u44 Z2128 44),Z3756,(R u32 Z780 32)⟩,⟨(R u85 Z1108 85),Z2424,(R Z3953 u114 114),(R u85 Z1108 85)⟩,⟨Z1507,(R u121 Z2931 121),(R Z4043 u115 115),Z1507⟩⟩,⟨⟨Z478,(R u37 Z1910 37),Z3359,Z478⟩,⟨(R u21 (R u1 Z836 1) 21),(R u44 Z2235 44),Z3821,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u32 Z1187 32),(R Z2486 u108 108),(R Z3978 u124 124),(R u32 Z1187 32)⟩,⟨Z1546,(R u57 Z3003 57),Z4082,Z1546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u32 Z1554 32),(R u57 Z3014 57),(R Z4087 u114 114)⟩,⟨(R u76 Z496 76),(R u101 Z1934 101),Z3491,(R u76 Z496 76)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2325,Z3854,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u120 Z1224 120),(R (R Z2563 u52 52) u58 58),Z3983,(R u120 Z1224 120)⟩⟩,⟨⟨(R u65 Z65 65),Z1599,Z3158,(R Z4121 u124 124)⟩,⟨(R (R u75 Z564 75) u107 107),(R u101 Z2000 101),Z3574,(R (R u75 Z564 75) u107 107)⟩,⟨Z946,Z2366,Z3883,Z946⟩,⟨(R (R Z1314 u28 28) u58 58),(R Z2776 u56 56),Z4006,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R u100 Z180 100),(R u101 (R u65 Z1703 65) 101),(R Z3234 u64 64),Z4139⟩,⟨Z697,(R u120 (R u100 Z2056 100) 120),Z3661,Z697⟩,⟨(R u85 Z1069 85),Z2392,Z3917,(R u85 Z1069 85)⟩,⟨Z1389,(R u120 (R u116 Z2903 116) 120),(R Z4028 u84 84),Z1389⟩⟩,⟨⟨Z401,(R (R u100 Z1866 100) u108 108),Z3318,Z4167⟩,⟨(R u32 Z797 32),(R Z2165 u108 108),Z3776,(R u32 Z797 32)⟩,⟨(R u21 Z1131 21),(R u44 Z2448 44),Z3961,(R u21 Z1131 21)⟩,⟨(R u32 Z1514 32),(R u121 Z2938 121),Z4051,(R u32 Z1514 32)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u32 Z1559 32),Z3105,Z4094⟩,⟨(R u76 Z500 76),(R u101 Z1940 101),Z3517,(R u76 Z500 76)⟩,⟨Z894,Z2344,Z3861,Z894⟩,⟨(R u57 Z1242 57),(R Z2616 u52 52),Z3990,(R u57 Z1242 57)⟩⟩,⟨⟨(R u65 Z71 65),(R u32 Z1620 32),(R (R Z3181 u58 58) u64 64),(R (R Z4125 u107 107) u114 114)⟩,⟨(R u76 Z603 76),(R u100 Z2042 100),Z3613,(R u76 Z603 76)⟩,⟨(R (R Z1011 u28 28) u52 52),Z2370,Z3898,(R (R Z1011 u28 28) u52 52)⟩,⟨Z1338,(R Z2804 u114 114),(R Z4012 u124 124),Z1338⟩⟩,⟨⟨Z261,Z1732,Z3247,(R Z4146 u114 114)⟩,⟨Z722,(R u57 Z2070 57),Z3670,Z722⟩,⟨(R u21 Z1078 21),Z2399,(R Z3943 u84 84),(R u21 Z1078 21)⟩,⟨(R u85 Z1475 85),(R u57 Z2920 57),(R Z4033 u84 84),(R u85 Z1475 85)⟩⟩,⟨⟨Z405,(R u101 Z1889 101),Z3327,Z405⟩,⟨(R u76 Z810 76),(R Z2169 u108 108),Z3787,(R u76 Z810 76)⟩,⟨(R u21 Z1144 21),Z2475,Z3965,(R u21 Z1144 21)⟩,⟨Z1519,(R u121 Z2945 121),Z4056,Z1519⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u32 Z1563 32),(R u57 Z3117 57),Z4100⟩,⟨Z505,(R u37 Z1972 37),Z3525,Z505⟩,⟨Z899,Z2348,Z3868,Z899⟩,⟨(R u121 Z1265 121),(R u37 (R u21 Z2720 21) 37),Z3996,(R u121 Z1265 121)⟩⟩,⟨⟨(R u75 (R u65 Z116 65) 75),(R (R u32 (R Z1631 u28 28) 32) u64 64),Z3205,(R (R Z4130 u107 107) u124 124)⟩,⟨Z622,Z2046,Z3618,Z622⟩,⟨(R u21 Z1044 21),Z2374,Z3905,(R u21 Z1044 21)⟩,⟨(R (R Z1362 u11 11) u28 28),(R Z2829 u56 56),Z4016,(R (R Z1362 u11 11) u28 28)⟩⟩,⟨⟨Z288,(R u100 Z1753 100),Z3261,(R Z4152 u115 115)⟩,⟨(R Z749 u11 11),(R u121 Z2096 121),Z3718,(R Z749 u11 11)⟩,⟨(R u85 Z1104 85),Z2416,Z3950,(R u85 Z1104 85)⟩,⟨Z1500,(R u57 Z2925 57),Z4039,Z1500⟩⟩,⟨⟨Z465,(R u101 Z1898 101),Z3339,Z465⟩,⟨(R u76 Z821 76),(R u44 Z2224 44),Z3816,(R u76 Z821 76)⟩,⟨(R u85 Z1170 85),(R Z2483 u108 108),Z3972,(R u85 Z1170 85)⟩,⟨Z1543,(R u57 Z3000 57),Z4063,Z1543⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1592,(R u121 Z3137 121),(R Z4116 u114 114)⟩,⟨(R u76 (R u75 Z544 75) 76),(R u101 Z1996 101),Z3568,(R u76 (R u75 Z544 75) 76)⟩,⟨Z941,Z2359,Z3876,Z941⟩,⟨Z1288,(R u101 (R u85 Z2746 85) 101),Z4000,Z1288⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R u37 (R u1 Z1672 1) 37),Z3209,(R Z4134 u115 115)⟩,⟨Z671,Z2052,Z3635,Z671⟩,⟨(R u85 Z1062 85),Z2385,(R Z3910 u114 114),(R u85 Z1062 85)⟩,⟨(R (R Z1366 u11 11) u28 28),(R u120 (R u116 Z2886 116) 120),(R Z4021 u84 84),(R (R Z1366 u11 11) u28 28)⟩⟩,⟨⟨Z333,Z1785,Z3293,Z4159⟩,⟨(R u32 Z785 32),(R u44 Z2130 44),Z3759,(R u32 Z785 32)⟩,⟨(R u85 Z1109 85),Z2428,Z3956,(R u85 Z1109 85)⟩,⟨Z1510,(R u121 Z2933 121),Z4045,Z1510⟩⟩,⟨⟨(R u76 Z488 76),(R u37 Z1911 37),Z3454,(R u76 Z488 76)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z2278 37),Z3825,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u32 Z1193 32),(R Z2487 u108 108),Z3979,(R u32 Z1193 32)⟩,⟨(R Z1547 u96 96),(R u57 Z3010 57),(R Z4083 u107 107),(R Z1547 u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
