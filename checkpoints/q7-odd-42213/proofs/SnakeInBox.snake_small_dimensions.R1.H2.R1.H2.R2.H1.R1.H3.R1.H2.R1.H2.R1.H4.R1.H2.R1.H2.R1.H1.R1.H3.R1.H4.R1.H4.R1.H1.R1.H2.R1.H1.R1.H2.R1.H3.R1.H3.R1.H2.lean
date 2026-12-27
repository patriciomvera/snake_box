import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2416733 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 123710025195735) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6375612443) (lf 2056403) (lf 6375612443) (lf 6375612443)) (node (lf 139100906021021) (lf 1490979) (lf 139100906021021) (lf 139100906021021)) (node (lf 13893165199) (lf 14227996756) (lf 13893165199) (lf 13893165199))) (node (node (lf 13355835527) (lf 15504023779) (lf 13355835527) (lf 13355835527)) (node (lf 6641602578041397330052) (lf 9445872513900345000124) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 46734412161093) (lf 13087604776) (lf 46734412161093) (lf 46734412161093)) (lf 14295916691)) (node (node (lf 113261375774854) (lf 62129453998121) (lf 113261375774854) (lf 113261375774854)) (node (lf 15906349229) (lf 3227907) (lf 15906349229) (lf 15906349229)) (node (lf 127008023044231) (lf 1925302) (lf 127008023044231) (lf 127008023044231)) (lf 122060220809366)) (node (node (lf 14295408773) (lf 139104127590605) (lf 14295408773) (lf 14295408773)) (node (lf 4026966036) (lf 109960827043856) (lf 4026966036) (lf 4026966036)) (node (lf 1794255) (lf 2080960) (lf 1794255) (lf 1794255)) (lf 139103053766869))) (node (node (node (lf 1597573) (lf 140202699579599) (lf 1597573) (lf 1597573)) (node (lf 6509830161) (lf 16980549861) (lf 6509830161) (lf 6509830161)) (node (lf 139100905906333) (lf 1597603) (lf 139100905906333) (lf 139100905906333)) (node (lf 62128917192777) (lf 125359358771296) (lf 62128917192777) (lf 62128917192777))) (node (node (lf 40134926016521) (lf 57181383196708) (lf 40134926016521) (lf 40134926016521)) (node (lf 6715398561535624495238) (lf 141304358756543) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 112713432342661) (lf 13087703092) (lf 112713432342661) (lf 112713432342661)) (lf 1744981)) (node (node (lf 7674638256168252833928) (lf 128108474212521) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040452263) (lf 3244363) (lf 16040452263) (lf 16040452263)) (node (lf 468418346611146760) (lf 1572931) (lf 468418346611146760) (lf 468418346611146760)) (lf 16846135515)) (node (node (lf 14429642899) (lf 1957999) (lf 14429642899) (lf 14429642899)) (node (lf 1499317) (lf 138548129792016) (lf 1499317) (lf 1499317)) (node (lf 14832771277) (lf 15033983072) (lf 14832771277) (lf 14832771277)) (lf 139103322218709))) (node (node (node (lf 1597587) (lf 53332622934048) (lf 1597587) (lf 1597587)) (node (lf 12953329809) (lf 16443416757) (lf 12953329809) (lf 12953329809)) (node (lf 140200551866551) (lf 15033720928) (lf 140200551866551) (lf 140200551866551)) (node (lf 123709085573321) (lf 15301738596) (lf 123709085573321) (lf 123709085573321))) (node (node (lf 110510650499205) (lf 9003074083391570215076) (lf 110510650499205) (lf 110510650499205)) (node (lf 10994736881380318609442) (lf 1153061709118423230) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 125908377182341) (lf 1597622) (lf 125908377182341) (lf 125908377182341)) (lf 990909030104334484)) (node (node (lf 46732801122323) (lf 1941739) (lf 46732801122323) (lf 46732801122323)) (node (lf 62125695639569) (lf 3211631) (lf 62125695639569) (lf 62125695639569)) (node (lf 936859236700815496) (lf 1753280) (lf 936859236700815496) (lf 936859236700815496)) (lf 1810525)) (node (node (lf 102265051635858) (lf 1076488969238724782) (lf 102265051635858) (lf 102265051635858)) (node (lf 1581225) (lf 13087506460) (lf 1581225) (lf 1581225)) (node (lf 15906611405) (lf 2080963) (lf 15906611405) (lf 15906611405)) (lf 121510330736797))) (node (node (node (lf 13221666949) (lf 1153045214564942032) (lf 13221666949) (lf 13221666949)) (node (lf 1368227) (lf 8389492828) (lf 1368227) (lf 1368227)) (node (lf 1630403) (lf 16912769148) (lf 1630403) (lf 1630403)) (node (lf 123709085556881) (lf 16912449648) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 112709673787525) (lf 1071983720075411622) (lf 112709673787525) (lf 112709673787525)) (node (lf 1053944579064430754) (lf 141304359002305) (lf 1053944579064430754) (lf 1053944579064430754)) (node (lf 127008023060679) (lf 15033876576) (lf 127008023060679) (lf 127008023060679)) (lf 1098999269653250196)) (node (node (lf 14295408787) (lf 68727060930661) (lf 14295408787) (lf 14295408787)) (node (lf 12550856883) (lf 10939924496) (lf 12550856883) (lf 12550856883)) (node (lf 12175328519692063703106) (lf 1572971) (lf 12175328519692063703106) (lf 12175328519692063703106)) (lf 68725987057693)) (node (node (lf 121506572181645) (lf 2056437) (lf 121506572181645) (lf 121506572181645)) (node (lf 1548349) (lf 10469900316) (lf 1548349) (lf 1548349)) (node (lf 14966989007) (lf 13422690376) (lf 14966989007) (lf 14966989007)) (lf 9298167940976811278492)))) (node (node (node (node (lf 1106053) (lf 123710025162959) (lf 1106053) (lf 1106053)) (node (lf 6375858209) (lf 1859795) (lf 6375858209) (lf 6375858209)) (node (lf 139101174472885) (lf 1491107) (lf 139101174472885) (lf 139101174472885)) (node (lf 16040845519) (lf 15034138720) (lf 16040845519) (lf 16040845519))) (node (node (lf 11208417415) (lf 8634112179769926238370) (lf 11208417415) (lf 11208417415)) (node (lf 1368103) (lf 9445872513899808129212) (lf 1368103) (lf 1368103)) (node (lf 55531042054213) (lf 116559507521576) (lf 55531042054213) (lf 55531042054213)) (lf 14698602707)) (node (node (lf 6493974569610265067656) (lf 7047028777) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 15906218125) (lf 3252619) (lf 15906218125) (lf 15906218125)) (node (lf 8486430125394151096454) (lf 1491056) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 118211594469526)) (node (node (lf 14295670933) (lf 139104127590573) (lf 14295670933) (lf 14295670933)) (node (lf 3557064724) (lf 116557896908816) (lf 3557064724) (lf 3557064724)) (node (lf 1794243) (lf 13423370312) (lf 1794243) (lf 1794243)) (lf 121510733455517))) (node (node (node (lf 1335431) (lf 1008928926708973774) (lf 1335431) (lf 1335431)) (node (lf 10805813393) (lf 16980549845) (lf 10805813393) (lf 10805813393)) (node (lf 140200686117051) (lf 13423108168) (lf 140200686117051) (lf 140200686117051)) (node (lf 53331750363153) (lf 15772418144) (lf 53331750363153) (lf 53331750363153))) (node (node (lf 9731907719) (lf 9003074085041039229124) (lf 9731907719) (lf 9731907719)) (node (lf 1384489) (lf 140203773386943) (lf 1384489) (lf 1384489)) (node (lf 125908377215173) (lf 116560312827956) (lf 125908377215173) (lf 125908377215173)) (lf 6174711876)) (node (node (lf 10403094675) (lf 128108541313192) (lf 10403094675) (lf 10403094675)) (node (lf 16040583343) (lf 3293515) (lf 16040583343) (lf 16040583343)) (node (lf 114912455614661) (lf 1597632) (lf 114912455614661) (lf 114912455614661)) (lf 14967070931)) (node (node (lf 14429642887) (lf 1648378493627121710) (lf 14429642887) (lf 14429642887)) (node (lf 1581239) (lf 10940022812) (lf 1581239) (lf 1581239)) (node (lf 15906513101) (lf 15302418532) (lf 15906513101) (lf 15906513101)) (lf 139103322218701))) (node (node (node (lf 873787397950718084) (lf 53332622835744) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15100813457) (lf 17114833147) (lf 15100813457) (lf 15100813457)) (node (lf 140200551833775) (lf 15302156388) (lf 140200551833775) (lf 140200551833775)) (node (lf 123709085573265) (lf 138553766936676) (lf 123709085573265) (lf 123709085573265))) (node (node (lf 13490004101) (lf 9003074085041038983332) (lf 13490004101) (lf 13490004101)) (node (lf 1433773) (lf 1153061708313116862) (lf 1433773) (lf 1433773)) (node (lf 118211393167559) (lf 13423263816) (lf 118211393167559) (lf 118211393167559)) (lf 1098999269653364884)) (node (node (lf 46732801187861) (lf 1958123) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751783057) (lf 3309935) (lf 106114751783057) (lf 106114751783057)) (node (lf 8560226109437932765320) (lf 15033958496) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 53332555767885)) (node (node (lf 119859250946194) (lf 508967238281003088) (lf 119859250946194) (lf 119859250946194)) (node (lf 34088887476250) (lf 109961632350236) (lf 34088887476250) (lf 34088887476250)) (node (lf 14832738445) (lf 116561655005256) (lf 14832738445) (lf 14832738445)) (lf 139103053717661))) (node (node (node (lf 7231862348606289805445) (lf 1153045214564941984) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1859747) (lf 8389492796) (lf 1859747) (lf 1859747)) (node (lf 1728707) (lf 2080931) (lf 1728707) (lf 1728707)) (lf 941365585509941392)) (node (node (lf 112710479126669) (lf 1908841) (lf 112710479126669) (lf 112710479126669)) (node (lf 1417261) (lf 141304358772929) (lf 1417261) (lf 1417261)) (node (lf 118210990497927) (lf 15302312036) (lf 118210990497927) (lf 118210990497927)) (lf 122609976631447)) (node (node (lf 117110136283283) (lf 68727060930637) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282388627) (lf 12214992912) (lf 12282388627) (lf 12282388627)) (node (lf 1679555) (lf 1925312) (lf 1679555) (lf 1679555)) (lf 68725718556749)) (node (node (lf 8117288054694580748428) (lf 2007267) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 68723570860085) (lf 138548935098396) (lf 68723570860085) (lf 68723570860085)) (node (lf 16040730831) (lf 138551887888456) (lf 16040730831) (lf 16040730831)) (lf 1826911)))) (node (node (node (node (lf 1204357) (lf 140202833862871) (lf 1204357) (lf 1204357)) (node (lf 1318945) (lf 1728691) (lf 1318945) (lf 1318945)) (node (lf 139101174472877) (lf 1572899) (lf 139101174472877) (lf 139101174472877)) (node (lf 1712209) (lf 1884374) (lf 1712209) (lf 1712209))) (node (node (lf 13355901063) (lf 1876069) (lf 13355901063) (lf 13355901063)) (node (lf 127005875364007) (lf 9335178535360133824700) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111747322053) (lf 12215287860) (lf 117111747322053) (lf 117111747322053)) (lf 14430134419)) (node (node (lf 7674566190327676371080) (lf 128108608659657) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11879702671) (lf 3309867) (lf 11879702671) (lf 11879702671)) (node (lf 1646665) (lf 16912924796) (lf 1646665) (lf 1646665)) (lf 122060220711062)) (node (node (lf 117110136348821) (lf 1067481769849749676) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015642742935) (lf 123154966773776) (lf 105015642742935) (lf 105015642742935)) (node (lf 1053962173398220994) (lf 14228676692) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 139103053766813))) (node (node (node (lf 1597575) (lf 1843297) (lf 1597575) (lf 1597575)) (node (lf 12953329821) (lf 16980549813) (lf 12953329821) (lf 12953329821)) (node (lf 140200686117047) (lf 14228414548) (lf 140200686117047) (lf 140200686117047)) (node (lf 62127843385361) (lf 15033303136) (lf 62127843385361) (lf 62127843385361))) (node (node (lf 13490004103) (lf 8707908163813707907236) (lf 13490004103) (lf 13490004103)) (node (lf 468400752277372936) (lf 1153061709118554334) (lf 468400752277372936) (lf 468400752277372936)) (node (lf 117111478853765) (lf 1573046) (lf 117111478853765) (lf 117111478853765)) (lf 6174711828)) (node (node (lf 10403111059) (lf 893035) (lf 10403111059) (lf 10403111059)) (node (lf 62125695688745) (lf 3318163) (lf 62125695688745) (lf 62125695688745)) (node (lf 110514274869385) (lf 13423345736) (lf 110514274869385) (lf 110514274869385)) (lf 14967070875)) (node (node (lf 14429905047) (lf 140203773452495) (lf 14429905047) (lf 14429905047)) (node (lf 1499305) (lf 12215091228) (lf 1499305) (lf 1499305)) (node (lf 14832738501) (lf 1597552) (lf 14832738501) (lf 14832738501)) (lf 123709890863261))) (node (node (node (lf 11074084997) (lf 53332488618016) (lf 11074084997) (lf 11074084997)) (node (lf 15101075617) (lf 16980599003) (lf 15101075617) (lf 15101075617)) (node (lf 864796144299327662) (lf 1925283) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 123709085556937) (lf 16913318012) (lf 123709085556937) (lf 123709085556937))) (node (node (lf 13490069641) (lf 1071984270166999238) (lf 13490069641) (lf 13490069641)) (node (lf 1532077) (lf 1148555359906676926) (lf 1532077) (lf 1532077)) (node (lf 127007486189767) (lf 14228570196) (lf 127007486189767) (lf 127007486189767)) (lf 1098995421161226388)) (node (node (lf 46732801122309) (lf 1925347) (lf 46732801122309) (lf 46732801122309)) (node (lf 106114751766673) (lf 3219847) (lf 106114751766673) (lf 106114751766673)) (node (lf 1044945627757707400) (lf 15302393956) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 68725987057749)) (node (node (lf 88521223397525) (lf 508967238012370992) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819341499) (lf 123155772080156) (lf 12819341499) (lf 12819341499)) (node (lf 15906480269) (lf 123158724870216) (lf 15906480269) (lf 15906480269)) (lf 139103053652125))) (node (node (node (lf 4765048839) (lf 1153045214564843680) (lf 4765048839) (lf 4765048839)) (node (lf 1351717) (lf 9445872513900345131228) (lf 1351717) (lf 1351717)) (node (lf 1859779) (lf 12215189544) (lf 1859779) (lf 1859779)) (lf 14430150867)) (node (node (lf 112710479093893) (lf 7047258153) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879686285) (lf 141304224555201) (lf 11879686285) (lf 11879686285)) (node (lf 127007083520135) (lf 1884342) (lf 127007083520135) (lf 127007083520135)) (lf 122609976533143)) (node (node (lf 10537312389) (lf 68727060930605) (lf 10537312389) (lf 10537312389)) (node (lf 1482805) (lf 12886081552) (lf 1482805) (lf 1482805)) (node (lf 1794253) (lf 1572976) (lf 1794253) (lf 1794253)) (lf 123709890978005)) (node (node (lf 8117414157133615939724) (lf 2007251) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723570810909) (lf 11275624488) (lf 68723570810909) (lf 68723570810909)) (node (lf 14027448463) (lf 125358553464916) (lf 14027448463) (lf 14027448463)) (lf 6510338139)))) (node (node (node (node (lf 1335429) (lf 140202699612375) (lf 1335429) (lf 1335429)) (node (lf 6509830173) (lf 1126034062429536434) (lf 6509830173) (lf 6509830173)) (node (lf 139101174472861) (lf 1573027) (lf 139101174472861) (lf 139101174472861)) (node (lf 53331750412361) (lf 1925334) (lf 53331750412361) (lf 53331750412361))) (node (node (lf 40134925950983) (lf 59380608049188) (lf 40134925950983) (lf 40134925950983)) (node (lf 127005875298439) (lf 9445872510601273245884) (lf 127005875298439) (lf 127005875298439)) (node (lf 125907840344261) (lf 12886376500) (lf 125907840344261) (lf 125907840344261)) (lf 14698569875)) (node (node (lf 7674638256168252850312) (lf 128108608430249) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12819226791) (lf 3195211) (lf 12819226791) (lf 12819226791)) (node (lf 468418346611163144) (lf 2080950) (lf 468418346611163144) (lf 468418346611163144)) (lf 14967087323)) (node (node (lf 117110136283269) (lf 1135037413930401964) (lf 117110136283269) (lf 117110136283269)) (node (lf 855784546461073558) (lf 9664593936) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14027432133) (lf 1753283) (lf 14027432133) (lf 14027432133)) (lf 123709890928845))) (node (node (node (lf 1335443) (lf 53332622934096) (lf 1335443) (lf 1335443)) (node (lf 15100813469) (lf 16443547861) (lf 15100813469) (lf 15100813469)) (node (lf 140200686117039) (lf 1753251) (lf 140200686117039) (lf 140200686117039)) (node (lf 62128917192721) (lf 138553498501216) (lf 62128917192721) (lf 62128917192721))) (node (node (lf 9731907717) (lf 9003056068993060733092) (lf 9731907717) (lf 9731907717)) (node (lf 468400752277356552) (lf 1153061709118554302) (lf 468400752277356552) (lf 468400752277356552)) (node (lf 125908377247941) (lf 1491011) (lf 125908377247941) (lf 125908377247941)) (lf 1098999269653364932)) (node (node (lf 1220629) (lf 909419) (lf 1220629) (lf 1220629)) (node (lf 62125695672361) (lf 3309933) (lf 62125695672361) (lf 62125695672361)) (node (lf 114912455614601) (lf 14228652116) (lf 114912455614601) (lf 114912455614601)) (lf 9224371956933029675162)) (node (node (lf 87970997764232) (lf 140203773452463) (lf 87970997764232) (lf 87970997764232)) (node (lf 1581237) (lf 12886179868) (lf 1581237) (lf 1581237)) (node (lf 15906480325) (lf 16913031292) (lf 15906480325) (lf 15906480325)) (lf 139103053717709))) (node (node (node (lf 10000375941) (lf 123710025212113) (lf 10000375941) (lf 10000375941)) (node (lf 1351843) (lf 17114816731) (lf 1351843) (lf 1351843)) (node (lf 1614019) (lf 1335408) (lf 1614019) (lf 1614019)) (node (lf 114912724066449) (lf 2081003) (lf 114912724066449) (lf 114912724066449))) (node (node (lf 95117487743109) (lf 1044962122311188646) (lf 95117487743109) (lf 95117487743109)) (node (lf 1532067) (lf 141304359002337) (lf 1532067) (lf 1532067)) (node (lf 113812943986823) (lf 1753270) (lf 113812943986823) (lf 113812943986823)) (lf 9003002017000365523092)) (node (node (lf 10537312403) (lf 1941613) (lf 10537312403) (lf 10537312403)) (node (lf 12148170899) (lf 85771570872336) (lf 12148170899) (lf 12148170899)) (node (lf 1044949476249731208) (lf 1884352) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 53332555767837)) (node (node (lf 103914654638235) (lf 508966138500743216) (lf 103914654638235) (lf 103914654638235)) (node (lf 12685107355) (lf 125354795368476) (lf 12685107355) (lf 12685107355)) (node (lf 14027448519) (lf 125357748158536) (lf 14027448519) (lf 14027448519)) (lf 8265136760400524181660))) (node (node (node (lf 10134560903) (lf 1153045214430625952) (lf 10134560903) (lf 10134560903)) (node (lf 55528894308389) (lf 9445872513900345131196) (lf 55528894308389) (lf 55528894308389)) (node (lf 1613893) (lf 12886278184) (lf 1613893) (lf 1613893)) (lf 14698586323)) (node (node (lf 918828892453707908) (lf 7584161833) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 15906218149) (lf 141304157438144) (lf 15906218149) (lf 15906218149)) (node (lf 127008023109831) (lf 1491051) (lf 127008023109831) (lf 127008023109831)) (lf 122060220809414)) (node (node (lf 14295474325) (lf 110016824868412175078228012) (lf 14295474325) (lf 14295474325)) (node (lf 4026966052) (lf 13087408144) (lf 4026966052) (lf 4026966052)) (node (lf 1695939) (lf 16913006716) (lf 1695939) (lf 1695939)) (lf 139103322218715)) (node (node (lf 8117414157133615890572) (lf 2056419) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 139101174472891) (lf 12080930868) (lf 139101174472891) (lf 139101174472891)) (node (lf 16040714439) (lf 15772319828) (lf 16040714439) (lf 16040714439)) (lf 6510338127)))))
set_option maxRecDepth 65536 in
private def p2416733 : Prog := (q (q (q (q (q (q (q (q (w 0x72c07381bb0415 0x43c05c41bb850a 0x9e4151410b8216 0x8240df41cb854e) (w 0x8b413d82328417 0x8ce14082ac845b 0x12e03a804b00e1 0x1ec03f80f700e5)) (q (w 0x6e413e81b080eb 0xa2c149829c80f7 0x19c09681b48363 0xa4c15c82a08373) (w 0x9ee16a82c684f3 0x8aa151c2bb0435 0x3b419642a78492 0x3c418e40ed863e))) (q (q (w 0x3b607682c781d6 0x6ba16ac1390385 0xa4c14f431f824a 0xe76092807a8737) (w 0x56416282cd0595 0x4ec00940b18162 0xa3408182a0858b 0x44608880b88207)) (q (w 0xd42146c1190589 0xd4a162c383012a 0x73a1c1c08f011a 0x72414341cf852a) (w 0xe760f8839c8393 0x8ba1cfc03500dd 0x9ec16843a18256 0xa4c156427b82b2)))) (q (q (q (w 0x8bc05f826685a3 0x98411542678456 0x40408480b88747 0x4260c782128203) (w 0x616182c10001 0x51e0c48241028d 0xb82160c2c902b1 0x6aa161c189031e)) (q (w 0xa4c15741d383a6 0x7ce0f981b28593 0xb8607e805301c1 0x7021d2c0870421) (w 0x6740da43a7833a 0x68c10081be8753 0x7ac0ca821e8757 0xa6e12c829a875b))) (q (q (w 0x31c07280230151 0x31e0b5821e8047 0x442072c0290291 0x3441c041118226) (w 0x3fc05c414985c6 0x8fc1bc40ff820a 0x9fc11843af8486 0x264011427f853a)) (q (w 0x94e12982708047 0x88a0a1c1190285 0x264054411d823a 0x2a612882648133) (w 0x97a04bc0970141 0x93c13540a1849a 0x93e14783a08447 0x562128c28904fd))))) (q (q (q (q (w 0x4a0acc2cd0596 0x46c009415f82be 0x45e08b80128237 0x4a08cc1190025) (w 0x58c009415b82b6 0x97e190801282c7 0x4a132c36b0025 0xd94009426b86c6)) (q (w 0x9fe1a5801284e3 0x4a165c36f0025 0xdb400942cd86e2 0xd2e1b380128643) (w 0x4a198c3310025 0xca4009436386d2 0xb7e16f80128653 0x592009c2f10025))) (q (q (w 0xc240b240118022 0x26004816485e3 0xbc2006c00d02c9 0x26c08e4165862a) (w 0x47617e825e8137 0x9aa12fc31304c9 0xc3413842658616 0x9c6183827e84d7)) (q (w 0xb3213fc3190595 0xc5c19042cb8636 0xbc6187834a859b 0xd8a17ec3030661) (w 0xbfc19443038622 0xb6616c82de85ff 0x38a009c2eb0025 0x27c06f42df813e)))) (q (q (q (w 0x2a406082a081bf 0xac4065811485d7 0xa7208ac29305a2 0x5be0d7816f05d6) (w 0x2e2175c2930561 0x282069c0d501a6 0xa82050c159059e 0x4cc105417182e2)) (q (w 0xc260f7831e859f 0x24006801104e1 0x2400682ca8617 0xae4175430d872e) (w 0x6e614881b8861f 0x6da189c139037d 0x27405741b7833a 0xc2e1ad830a862b))) (q (q (w 0xc5e0da816d03f1 0xbc218cc0110231 0xe1c0088009001a 0xc4e0ce831285e3) (w 0xc320ecc1d90421 0xd12186c3970022 0x7540d5431b83aa 0x4cc09d83188357)) (q (w 0xc7e02d81188633 0x262190c19d0371 0x26611b82350192 0x6d204dc2550135) (w 0x32c129405b80b6 0x4a40cb81508193 0x69408d40318062 0x8de01d807e8253)))))) (q (q (q (q (q (w 0x87212ac207037d 0x1e401f43298322 0x11c05e801702e6 0x1b40e04017808a) (w 0x11e15c82c8807f 0x46a03cc1890425 0x6740e140bd805a 0xb2609581ae82e7)) (q (w 0x660d780190365 0x8d2084c0890211 0x1d209ac26d026a 0x2fc04b403d807a) (w 0xcc609581b4846b 0xa241498105053d 0x64c10e429f84c6 0x6cc0b681b48697))) (q (q (w 0xc5e18b81b282db 0x7021b1c13f0415 0xac2012c1bf004a 0xcc2064c2ad0192) (w 0xa2c18442ad851e 0x17c0f94309833a 0x5520f9c19d0516 0x31c0e5413d827a)) (q (w 0xcc60d082ac818f 0xa720e7c201039d 0x59c0b581af0502 0xcc0a843658516) (w 0x6960d282d486cf 0x714016817902a1 0x674167436980d6 0xdae0d181c0859f)))) (q (q (q (w 0xa0c11782350455 0x164198422f84fa 0x7a414581ae846b 0xdb607a81ca8663) (w 0xcbe19780eb0691 0x34004801104d5 0x504094434986fe 0x9aa094c1c50382)) (q (w 0x73a1b7c05700ba 0x320e7c1df0346 0x2e21b8c191032a 0xa8414e80c101ea) (w 0x3060d182548173 0x3d60c580890425 0x89a12ac06d0389 0x75c1d2437f84b2))) (q (q (w 0x5d406180a8870f 0x5e60bc821e82eb 0x31a0d2c0690349 0x3ac18040c783d6) (w 0xae414f4301860a 0xb2614782c8853f 0x282182c16906c9 0x5d403f40a1849a)) (q (w 0xadc168407f8396 0xa1e149828682eb 0x6cc033c067063d 0x21c04482d6863f) (w 0x63c0c5837885af 0x5e60bc821a8317 0xdfa1b2c1d5041d 0xeaa11ec09f047a))))) (q (q (q (q (w 0x64c00443798272 0xc04000437f8332 0x2c618080b08003 0xc0a13ac18904e9) (w 0xe2c0088009001a 0x87e04a821e8603 0x10a1c5c06d074d 0x10e01780d3006e)) (q (w 0x1ea069c1110569 0x2ba1cbc12d00c2 0x22410a43a1813e 0x2c612e80b08113) (w 0xcc212ec0290159 0x840a14331833a 0xd04075835a8043 0x602a80008287))) (q (q (w 0xcb202ac2b705d5 0x3ac17e40e981d2 0x3a607483268683 0x3bc1adc0eb0649) (w 0xe9e0758342874b 0xd621d5c0eb06bd 0xd1a19fc33f01d6 0xc1c088434781d6)) (q (w 0x4460738143021a 0xc3a074c3a501d1 0xadc1a9410d821a 0x50c08543078572) (w 0x4060a181008217 0x3fa133c14304cd 0x50c00440ff8286 0x360a1800c8013)))) (q (q (q (w 0xc62008c1430021 0x50c05c430f8286 0xc660a183708173 0x34a1acc14306fd) (w 0x50c02140d38286 0x88c06682768087 0x2417f414384e6 0x2400882fc86e3)) (q (w 0x44006837085fb 0x1c005834086e3 0x63c16e4341801e 0xdfe042808b0426) (w 0x24008800d0025 0xbf600682fc8027 0x2c21d8c1130171 0x4dc00640b184b6))) (q (q (w 0xa7e14f810a826f 0x60c17543b38562 0x11a0c1c293055e 0x3fc082810b04de) (w 0x240068264808f 0x49c1d140ff8022 0x1ce0e68072820b 0xc7a093c05f06dd)) (q (w 0x1c02141cd8522 0x2c612680b08087 0x10a126c37f0705 0x23412640438122) (w 0x5c60b8839a849b 0x996192805305d9 0x9e2157c23f0719 0x7ac1a4431f808e))))))) (q (q (q (q (q (q (w 0x914127436f83be 0x4408b424f8442 0x4c40978165001a 0xe0e07582ee86ff) (w 0xe6e02c80610605 0xd4a12ec0d104b9 0x13c16f43a381d6 0x7840f78300876b)) (q (w 0xee60b2811a876f 0x5421ddc08705dd 0x4dc0a843bd806a 0x8b4110824a826f) (w 0x47c12b809d0462 0xa40728277015e 0xd7204ec14501a2 0x18411740af80f2))) (q (q (w 0x39603682d481a3 0x8a2116c205037d 0x3440d741238246 0x90413a40d180f6) (w 0x3dc03b80708453 0x12c00d4077809a 0x46405a80c3017e 0x94054814b029e)) (q (w 0xa840e58289037e 0x1c200dc04d00ee 0x704026801b016e 0xa540ae81a3039e) (w 0x77c10d808f0432 0x77c10d820d058a 0x584049819a8037 0x77c10d821902ba)))) (q (q (q (w 0x80c194401b8036 0x12e144809c804b 0x1360df82830471 0x1c60ef81eb0619) (w 0x5d4087817b04a5 0x8741a382bd05d6 0x1c203bc095057a 0x1c603b8203040a)) (q (w 0x77c0f580eb05f9 0xb6c12e834280ef 0x28c11d8333063a 0xa0c035804d0132) (w 0x8740df81c502f6 0x1c403b8203027e 0x1c604a80eb057a 0xe841be831504a1))) (q (q (w 0xa41c081490482 0xb8c195816b02ce 0x87c1b983490646 0x25410d820102f2) (w 0x12c19d4029857a 0x41c1a1826505be 0xc7416d80c70486 0x5e407582fd0666)) (q (w 0x86c100821f030a 0x12e01482bd012a 0x1c60758071064a 0x5e410f83710332) (w 0xaf404a821b0402 0x12c0cc82fc80ef 0x86c0bc820100ee 0xaf404a80eb043e))))) (q (q (q (q (w 0x46c0df404b8352 0x3400881650232 0x7ac0c9821706b2 0x80c17e407783be) (w 0xaf404a80eb043a 0x1c2049c1df03d6 0x24c02581a900ee 0xd2c038404b8096)) (q (w 0xaf40f4836f0406 0xcc2038c04b012a 0x340088165022e 0x1de0cc83590692) (w 0x1dc01483050335 0x87c10d81790402 0x25415e804b00e2 0x80400d402981de))) (q (q (w 0xa607880288037 0x46c187822d0619 0x24006801102ca 0xa4012801b075a) (w 0x152012c2bd012a 0x63404e4029840a 0x602880008097 0x2c003800f04e1)) (q (w 0x83c0418214800f 0x1e1a080068017 0x872007c1ff041d 0xa62028c2bb040a) (w 0x27c113405584b6 0x1560ed805480e3 0xb6203bc291035d 0x6240c780ff077a)))) (q (q (q (w 0x46408b8163030a 0x20e003815b02be 0x97c03fc3b500fd 0xbfc13c811d0512) (w 0xae4081810701e2 0x21413f80130526 0x84c0e881d503ae 0x20c0fd830b041e)) (q (w 0x57c16582050602 0x24e003816302b6 0x21c03d81270025 0x45c107821303a2) (w 0x814180808303f6 0x58c0ad815f0596 0x6fc049826b000e 0xbc4003811b0232))) (q (q (w 0x1c0b1815f02b6 0x20e04a82a28027 0x5ac04b801502a5 0x56133822b017e) (w 0x16a049c0610369 0x24a02dc1a10522 0x78c0d94093825a 0x5740f6803c812f)) (q (w 0x266119820a807b 0x60a04ec17b02ee 0xae41d940a3853e 0x28e15c80a28153) (w 0x71205bc02d02a1 0xcc05e40bf8272 0x2f61ad83268067 0x70a061c12103a5)))))) (q (q (q (q (q (w 0xa5c06440c78282 0x2e406582d08193 0xf205cc2930562 0x16047800500ba) (w 0xb3201ec1a70391 0xaac07340138026 0x7a41db408f8472 0x10e05a80428197)) (q (w 0x142073c2890209 0x82404e4051812a 0x2661048098813b 0x12a068c28f01a1) (w 0x314020404b8156 0x4a022c049008a 0x1ac18140ab8012 0x77416440c580d2))) (q (q (w 0x4ac00a40ef833e 0x561478221049e 0x952044c18f0111 0xafa078c13f0406) (w 0x91400a40f78526 0x3260b080c8802b 0xac2010c1810041 0x6241b240ff852e)) (q (w 0x16602c80128207 0x4a063c06b018d 0x2de0d28139016e 0x6da082c20706d5) (w 0x4fc04c4107851e 0x1ac009409984da 0x1a4094410f8252 0x67c04b4069821e)))) (q (q (q (w 0x1d60fa8074812f 0x2aa087c0090771 0xb42008c011001a 0xb9a055c26d0412) (w 0x3408741178316 0x7940fa8010801b 0x7840f78010821f 0x1c04c831f0233)) (q (w 0x46e0ca80108133 0xb4208ec37f035d 0x486104820b02fe 0xe72093c169072d) (w 0x4cc1b4412980be 0x34609580d0825b 0x2f2032c0650179 0xaec04e40d781ae))) (q (q (w 0x18c05e409d80a2 0x4ce14880bc80c7 0x8ba09fc1b90179 0xc8405e414181ba) (w 0x52e0e680bc8293 0x2f2033c0670179 0x16c05e407780ee 0x5606e801480b7)) (q (w 0xcda05ec0dd01a1 0x7c400840d181d6 0x3dc15940dd83c6 0x9a406940f7856a) (w 0x46e0c8811a829f 0x87408d83790191 0xa3c08e40c9840a 0x4e41b380b68237))))) (q (q (q (q (w 0x13401182b4816f 0x71409a826d048e 0x4e40df82830502 0x1361d3835c8047) (w 0x81402881690105 0x17402b815a8107 0x4761d2835080bb 0xe1209ac05f0559)) (q (w 0x55c0a9c245033a 0x8d400380330256 0x56e0b481f882af 0xe120afc1770011) (w 0x5a40068177002a 0x8d40cf8157033a 0x58607e80e0802b 0x5405e82450709))) (q (q (w 0x5dc0064015833a 0x924153815502d6 0x67c141812b051e 0x55c11a80070066) (w 0x504073815e801b 0x540a9828302aa 0x1c0ab80330256 0x4740068235033e)) (q (w 0xc6409b400d833a 0xb2409580ef03ce 0x24c11a8013005a 0x4f200ac28f001a) (w 0x71c0ad4033848a 0x4b40e281510232 0xe14016806b0276 0x4c00a802d0066)))) (q (q (q (w 0xb241478093046a 0x36095800d026a 0x5614982a90761 0x42000c0010359) (w 0xc6c19a402d84c2 0x1ae16181168067 0x22619c808905b5 0x10c024817d0081)) (q (w 0xbc04880b301aa 0x1060b7829c805f 0x1d2021c29302e1 0x79417e404982ba) (w 0x824011407583ea 0x24e14980a88047 0xba034c00700d1 0x42c07f40038006))) (q (q (w 0x2661458098805f 0xd5a020c28b0081 0x96403840a981d6 0x2ce060830080e3) (w 0x16e0a4805b0605 0x1941ce80970601 0x1c41c640658266 0xa0c04781c4812f)) (q (w 0x1b40728139050a 0x7c4097807a811f 0x9e409080ca80f7 0xe3c1a9828b060e) (w 0x2f60ce80f901fa 0x41204cc3070131 0xea418b8131018a 0xe3c14d8389051e)))))))) (q (q (q (q (q (q (w 0x2f41a9838d0132 0x674063839b05ea 0x1dc0ad81508133 0x3041808309024a) (w 0xf203bc2cf033a 0x35c18b81390136 0xa34033800d0196 0x4fc03b813b0296)) (q (w 0xb3c0ce83110266 0x4940a680b2807b 0x7c0b94067859e 0xf4033805b0276) (w 0xf609883a8803f 0x38a001c0370005 0x6c201bc09f00a6 0x24c08c8207005a))) (q (q (w 0x77c008402d8146 0x5ac1b6405383d6 0x6c10c8009022a 0xa40128069007e) (w 0x2ac02980b904fa 0xba004c205000e 0x1a4008819b0006 0x1c04e80510106)) (q (w 0x4041774003840a 0x6e0e881d7054a 0x282007c187001d 0xadc00440258186) (w 0x81c08781f68013 0xa24049831f0086 0xae40558007008e 0x98c0a782728053)))) (q (q (q (w 0xcf2017c29304ae 0x3441a8403f8152 0x23403a807e8087 0xcec055803705da) (w 0xcb402380290572 0xa6076803f000e 0x33405880fb01e5 0x9c0a3801d015a)) (q (w 0xb0416980010286 0x2c0fe808102b2 0x40c02a832f001e 0x611f8189042a) (w 0xce4019833f0666 0x2e0768029068a 0x1a400880310111 0x2c09c80c10046))) (q (q (w 0xfc01483390066 0x2dc08f81aa8017 0x40c1078333030a 0xd14019800b03f6) (w 0x2e01f83390052 0x9200ec0df06a9 0x6c107800f03fa 0x62419782250512)) (q (w 0x27c091402384ae 0x2ec011802586aa 0x9a407b80d30226 0x624149822904ee) (w 0x9ca013c10d06a6 0xa4c134826f0046 0x30c13d40298312 0x83c007822303fa))))) (q (q (q (q (w 0x44c011801b04e6 0xa24017802901ee 0xd4c0c48293065e 0x3340678025021a) (w 0x8fc01f8007004e 0x4341a6833f01da 0x2c03680bf0016 0x13c024400f807e)) (q (w 0x8da011c0db01c2 0x2940dd40258116 0x83c14380150036 0x624110828904c2) (w 0x7ec149834d003a 0x23c053805c802b 0xec0118015073e 0x93408780eb05ba))) (q (q (w 0x81c00881fb00da 0x36408840158412 0x1f40538073016a 0x9401d805700ba) (w 0x5407580f905ba 0xe1c1c1824d021e 0x3b401f80070212 0x81c00881fb00da)) (q (w 0x2c00783a30412 0x2007c00b0756 0x3ac1a6835303aa 0x112000c06d017e) (w 0xec01a808f014e 0x3ac177834d05ba 0x8440c2818f010a 0xe8c0ea8103041e)))) (q (q (q (w 0x7ec10482070022 0x2c00782e10002 0x134076803f067e 0x25406480028003) (w 0x1417740038576 0x1b4082801105c2 0xc1af832d01e2 0x81401f800900d2)) (q (w 0xcb2000c0430002 0x40744003874a 0xcd4075834e8003 0x46400c40018002) (w 0xa2c0ce806906c6 0x26147803c800b 0xebc1a180710675 0x2400283450017))) (q (q (w 0xc4c076806900c2 0x41c58001067a 0xe000838b0006 0x92002c02d0081) (w 0xae4002400980be 0x1c0ce829303de 0x1e1bf8106800b 0x4cc0ce806302d9)) (q (w 0xc0fd80ae801f 0xd7c0f982ee802b 0x560008015010e 0x1c402f807b06a9) (w 0x2bc043835d05de 0x440fd8001002a 0x90c0018209040e 0x44000800f01da)))))) (q (q (q (q (q (w 0x560018209040e 0x403c80050731 0x824103801103f6 0xe4a00cc0150006) (w 0x2400380f901be 0xba417d80dd00be 0x7ec00280f5010e 0x6410482070022)) (q (w 0x3b400a80030002 0x3e406f83908033 0xbe402f8009000e 0x8440ec806b03a2) (w 0x7ec00080790426 0xc10482070022 0x2600c80ed028a 0x37402f80070015))) (q (q (w 0xc103820901d6 0x640768015028a 0x74408d40078002 0x624038820f05ee) (w 0x40ce800705f2 0x2404382070412 0x7ec07682430032 0x81c008800f0006)) (q (w 0x1e00080030412 0xac00b80210385 0x56c04880c50132 0xb94030805f0736) (w 0xdfc025816d035e 0xe340388389051e 0x5140ce8005071e 0x8241038011001e)))) (q (q (q (w 0x1c07682430002 0x1c1a98003040a 0xd32003c003040a 0xc241af40098252) (w 0x8241038011069a 0x2e00080070006 0xbba00ac0070699 0x4a400581fb03b2)) (q (w 0x8241038011002a 0x4a005c0010006 0x31c0d280b7024e 0xdec1ca8125033a) (w 0x440058005000e 0x40018209040e 0x17c0b082f28027 0xddc147816d009e))) (q (q (w 0x81c008819d047a 0xe9c00080030412 0x76417b4015800e 0x4409481fb0536) (w 0x340018209040e 0x8f417b40178002 0x34094801701fa 0x81c00883a7002a)) (q (w 0x4c00080030412 0xeea005c00b01da 0x541bd40098012 0x81c0088005000e) (w 0x1600080030412 0x114037803900b1 0x65c0a8813b037a 0x49409482d7006a))))) (q (q (w 0x81c0088001000a 0xb1c04280030412 0x44000800b0012 0x1c0018209040e) (w 0x81c0088001001e 0xe22002c0030412 0xc241c7800d012e 0x44000800706ea)) (q (w 0x8140028209040e 0xc10282af0006 0x7a004c0ed000a 0x141ba800900ca) (w 0xc1028209000e 0xd841a880018002 0x10c00083468007 0x6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2416733 : (runProg 5 (evenMask 217) (s2416733,get4 s2416733 0) p2416733).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h15 h28 h32 h44 h59 h60 h64 h76 h92 h108 h120 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u27 := (R u60 (R u59 (R u57 Z3003 57) 59) 60)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2416733 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2409,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u15 Z728 15),(R u121 Z2940 121),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1536,(R Z3985 u27 27),Z1536,Z1536⟩,⟨(R u101 Z1997 101),(R Z4120 u120 120),(R u101 Z1997 101),(R u101 Z1997 101)⟩⟩,⟨⟨(R u65 Z127 65),(R u121 Z2516 121),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z930,Z3207,Z930,Z930⟩,⟨Z1723,Z4021,Z1723,Z1723⟩,(R u121 Z2100 121)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z2666,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,⟨(R u85 Z1111 85),Z3321,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1811,(R Z4060 u27 27),Z1811,Z1811⟩,(R (R Z2219 u108 108) u123 123)⟩,⟨⟨(R u76 Z500 76),Z2796,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154),Z3906,(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154),(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154)⟩,⟨(R u101 Z1895 101),(R (R Z4078 u32 32) u63 63),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2361⟩⟩,⟨⟨⟨(R u65 Z23 65),Z2425,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z786 15),(R u121 Z2977 121),(R u15 Z786 15),(R u15 Z786 15)⟩,⟨Z1546,Z3992,Z1546,Z1546⟩,⟨Z2028,Z4133,Z2028,Z2028⟩⟩,⟨⟨Z160,(R (R (R Z2565 u49 49) u58 58) u178 178),Z160,Z160⟩,⟨Z983,Z3247,Z983,Z983⟩,⟨Z1751,Z4037,Z1751,Z1751⟩,Z2117⟩,⟨⟨Z405,Z2689,Z405,Z405⟩,⟨(R u85 Z1168 85),Z3665,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R (R Z1844 u44 44) u164 164),(R Z4065 u32 32),(R (R Z1844 u44 44) u164 164),(R (R Z1844 u44 44) u164 164)⟩,(R u101 Z2310 101)⟩,⟨⟨(R u76 Z542 76),Z2806,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u92 (R u76 Z1423 76) 92),Z3916,(R u92 (R u76 Z1423 76) 92),(R u92 (R u76 Z1423 76) 92)⟩,⟨(R u101 Z1933 101),Z4086,(R u101 Z1933 101),(R u101 Z1933 101)⟩,Z2367⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z2458 u44 44) u64 64) u176 176),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u76 Z820 76),(R u121 Z2982 121),(R u76 Z820 76),(R u76 Z820 76)⟩,⟨Z1592,Z4000,Z1592,Z1592⟩,⟨Z2042,(R Z4144 u120 120),Z2042,Z2042⟩⟩,⟨⟨Z180,Z2592,Z180,Z180⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z3260 u123 123),(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1758,(R Z4052 u27 27),Z1758,Z1758⟩,(R Z2165 u108 108)⟩,⟨⟨Z469,(R u101 (R u85 Z2736 85) 101),Z469,Z469⟩,⟨Z1201,Z3820,Z1201,Z1201⟩,⟨(R Z1866 u108 108),(R (R Z4069 u32 32) u43 43),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2329⟩,⟨⟨(R (R Z665 u69 69) u79 79),(R Z2855 u120 120),(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,⟨(R u92 (R u76 Z1437 76) 92),Z3948,(R u92 (R u76 Z1437 76) 92),(R u92 (R u76 Z1437 76) 92)⟩,⟨(R u101 Z1939 101),(R Z4102 u63 63),(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2373⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z2482 u108 108),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z4014,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2052,(R Z4163 u120 120),Z2052,Z2052⟩⟩,⟨⟨Z286,(R Z2646 u123 123),Z286,Z286⟩,⟨(R u85 (R Z1075 u69 69) 85),Z3294,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1799,(R Z4056 u27 27),Z1799,Z1799⟩,(R Z2169 u108 108)⟩,⟨⟨(R u76 Z489 76),Z2764,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u121 Z1274 121),Z3899,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u37 (R Z1888 u5 5) 37),(R Z4073 u32 32),(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,Z2345⟩,⟨⟨Z715,(R u121 Z2931 121),Z715,Z715⟩,⟨Z1500,(R Z3957 u120 120),Z1500,Z1500⟩,⟨(R u101 Z1986 101),(R Z4110 u120 120),(R u101 Z1986 101),(R u101 Z1986 101)⟩,Z2379⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2413,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z734 15),(R u121 Z2942 121),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1539,(R Z3986 u27 27),Z1539,Z1539⟩,⟨(R u101 Z1998 101),(R Z4124 u43 43),(R u101 Z1998 101),(R u101 Z1998 101)⟩⟩,⟨⟨(R u65 Z128 65),Z2537,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z936,Z3208,Z936,Z936⟩,⟨Z1726,Z4023,Z1726,Z1726⟩,(R u121 Z2102 121)⟩,⟨⟨Z400,(R u60 Z2667 60),Z400,Z400⟩,⟨(R u85 Z1112 85),Z3322,(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨Z1814,(R (R Z4061 u27 27) u120 120),Z1814,Z1814⟩,(R (R Z2220 u108 108) u123 123)⟩,⟨⟨(R u76 Z501 76),Z2797,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),Z3907,(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154)⟩,⟨(R u101 Z1898 101),Z4080,(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2362⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z2430 u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u76 Z814 76),(R u121 Z2978 121),(R u76 Z814 76),(R u76 Z814 76)⟩,⟨Z1583,Z3994,Z1583,Z1583⟩,⟨Z2029,Z4136,Z2029,Z2029⟩⟩,⟨⟨(R u76 Z172 76),Z2588,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z989,Z3257,Z989,Z989⟩,⟨Z1752,Z4039,Z1752,Z1752⟩,(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170)⟩,⟨⟨(R u65 Z437 65),(R (R Z2698 u120 120) u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u85 Z1170 85),Z3668,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1845,(R Z4066 u32 32),Z1845,Z1845⟩,(R u101 Z2313 101)⟩,⟨⟨(R u76 Z547 76),(R (R Z2832 u51 51) u63 63),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u92 (R u76 Z1426 76) 92),Z3942,(R u92 (R u76 Z1426 76) 92),(R u92 (R u76 Z1426 76) 92)⟩,⟨(R u101 Z1934 101),Z4088,(R u101 Z1934 101),(R u101 Z1934 101)⟩,Z2369⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z2460 u44 44) u64 64) u176 176),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u76 Z821 76),(R u121 Z3132 121),(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1597,Z4002,Z1597,Z1597⟩,⟨Z2046,Z4146,Z2046,Z2046⟩⟩,⟨⟨(R u76 Z182 76),Z2593,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u85 Z1060 85),(R Z3262 u123 123),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1796,(R Z4053 u27 27),Z1796,Z1796⟩,(R Z2166 u108 108)⟩,⟨⟨Z478,(R u101 (R u85 Z2742 85) 101),Z478,Z478⟩,⟨Z1216,Z3824,Z1216,Z1216⟩,⟨Z1867,(R Z4070 u32 32),Z1867,Z1867⟩,Z2340⟩,⟨⟨(R (R Z670 u69 69) u79 79),(R (R Z2880 u64 64) u184 184),(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,⟨(R (R (R Z1470 u25 25) u61 61) u157 157),Z3949,(R (R (R Z1470 u25 25) u61 61) u157 157),(R (R (R Z1470 u25 25) u61 61) u157 157)⟩,⟨(R u101 Z1940 101),Z4103,(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z2374⟩⟩,⟨⟨⟨Z87,(R Z2484 u108 108),Z87,Z87⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z4016 u63 63),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R Z2060 u120 120)⟩,⟨⟨Z288,Z2647,Z288,Z288⟩,⟨Z1076,Z3300,Z1076,Z1076⟩,⟨Z1800,(R Z4057 u27 27),Z1800,Z1800⟩,Z2209⟩,⟨⟨Z495,Z2767,Z495,Z495⟩,⟨(R u121 Z1277 121),(R Z3902 u27 27),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u101 Z1890 101),(R Z4074 u32 32),(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2346⟩,⟨⟨Z719,(R u121 Z2932 121),Z719,Z719⟩,⟨Z1507,Z3959,Z1507,Z1507⟩,⟨(R u101 Z1987 101),Z4112,(R u101 Z1987 101),(R u101 Z1987 101)⟩,Z2382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2414,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z777,(R u121 Z2944 121),Z777,Z777⟩,⟨Z1541,(R Z3987 u32 32),Z1541,Z1541⟩,⟨Z2011,(R (R Z4126 u43 43) u51 51),Z2011,Z2011⟩⟩,⟨⟨(R u65 Z129 65),Z2541,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z980,Z3209,Z980,Z980⟩,⟨Z1749,(R Z4034 u27 27),Z1749,Z1749⟩,(R u121 Z2106 121)⟩,⟨⟨Z401,Z2676,Z401,Z401⟩,⟨(R u85 Z1158 85),Z3524,(R u85 Z1158 85),(R u85 Z1158 85)⟩,⟨Z1818,(R Z4063 u27 27),Z1818,Z1818⟩,(R (R Z2221 u108 108) u123 123)⟩,⟨⟨Z504,(R Z2802 u120 120),Z504,Z504⟩,⟨Z1384,Z3909,Z1384,Z1384⟩,⟨(R u101 (R Z1904 u69 69) 101),Z4082,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,Z2365⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2435,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u76 Z815 76),(R u121 Z2979 121),(R u76 Z815 76),(R u76 Z815 76)⟩,⟨Z1586,Z3996,Z1586,Z1586⟩,⟨Z2030,(R Z4137 u120 120),Z2030,Z2030⟩⟩,⟨⟨(R u76 Z176 76),Z2590,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R (R Z1014 u28 28) u148 148),(R Z3258 u123 123),(R (R Z1014 u28 28) u148 148),(R (R Z1014 u28 28) u148 148)⟩,⟨Z1753,(R (R Z4050 u27 27) u32 32),Z1753,Z1753⟩,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170)⟩,⟨⟨(R u65 Z443 65),(R u37 (R u21 Z2710 21) 37),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1189,Z3756,Z1189,Z1189⟩,⟨Z1848,(R Z4067 u32 32),Z1848,Z1848⟩,(R u101 Z2317 101)⟩,⟨⟨(R u76 Z548 76),Z2849,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u92 (R u76 Z1428 76) 92),(R Z3945 u27 27),(R u92 (R u76 Z1428 76) 92),(R u92 (R u76 Z1428 76) 92)⟩,⟨(R u101 Z1936 101),(R Z4096 u120 120),(R u101 Z1936 101),(R u101 Z1936 101)⟩,Z2370⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z2461 u44 44) u64 64) u176 176),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u76 Z822 76),(R u121 Z3137 121),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨(R Z1600 u79 79),Z4008,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨Z2048,(R Z4152 u51 51),Z2048,Z2048⟩⟩,⟨⟨(R u76 Z185 76),(R Z2641 u123 123),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u85 Z1062 85),(R Z3263 u123 123),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1797,(R Z4054 u27 27),Z1797,Z1797⟩,(R Z2167 u108 108)⟩,⟨⟨Z479,(R u101 (R u85 Z2745 85) 101),Z479,Z479⟩,⟨Z1222,Z3868,Z1222,Z1222⟩,⟨(R Z1868 u108 108),(R Z4071 u32 32),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2341⟩,⟨⟨Z698,(R (R Z2884 u64 64) u184 184),Z698,Z698⟩,⟨(R u85 Z1475 85),Z3952,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u101 Z1941 101),Z4105,(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z2375⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z2486 u108 108),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z883,Z3205,Z883,Z883⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z4018 u27 27),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u121 Z2093 121)⟩,⟨⟨Z291,(R u60 Z2662 60),Z291,Z291⟩,⟨(R u85 Z1105 85),Z3306,(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨Z1801,(R (R Z4058 u27 27) u51 51),Z1801,Z1801⟩,Z2214⟩,⟨⟨(R u76 Z496 76),Z2768,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1288,(R Z3903 u32 32),Z1288,Z1288⟩,⟨(R u101 Z1891 101),(R (R Z4075 u32 32) u120 120),(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2356⟩,⟨⟨Z721,(R u121 Z2933 121),Z721,Z721⟩,⟨Z1519,Z3982,Z1519,Z1519⟩,⟨(R u101 Z1988 101),Z4116,(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u15 Z2386 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2420,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u15 Z781 15),(R (R u121 Z2945 121) u123 123),(R u15 Z781 15),(R u15 Z781 15)⟩,⟨Z1542,(R Z3988 u32 32),Z1542,Z1542⟩,⟨Z2016,(R Z4128 u43 43),Z2016,Z2016⟩⟩,⟨⟨Z151,(R (R (R Z2563 u49 49) u58 58) u178 178),Z151,Z151⟩,⟨Z982,Z3210,Z982,Z982⟩,⟨Z1750,(R Z4035 u32 32),Z1750,Z1750⟩,(R u121 Z2109 121)⟩,⟨⟨Z404,Z2683,Z404,Z404⟩,⟨(R u85 Z1166 85),Z3663,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R (R Z1843 u44 44) u164 164),(R (R Z4064 u27 27) u63 63),(R (R Z1843 u44 44) u164 164),(R (R Z1843 u44 44) u164 164)⟩,(R u101 Z2304 101)⟩,⟨⟨Z505,(R Z2803 u120 120),Z505,Z505⟩,⟨(R Z1393 u123 123),(R Z3914 u120 120),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u101 Z1932 101),(R Z4084 u43 43),(R u101 Z1932 101),(R u101 Z1932 101)⟩,Z2366⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z2456 u44 44) u64 64) u176 176),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u76 Z816 76),(R u121 Z2980 121),(R u76 Z816 76),(R u76 Z816 76)⟩,⟨Z1588,(R Z3998 u43 43),Z1588,Z1588⟩,⟨Z2031,Z4139,Z2031,Z2031⟩⟩,⟨⟨(R u76 Z178 76),Z2591,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R (R Z1015 u28 28) u148 148),(R Z3259 u123 123),(R (R Z1015 u28 28) u148 148),(R (R Z1015 u28 28) u148 148)⟩,⟨Z1755,(R Z4051 u27 27),Z1755,Z1755⟩,(R Z2164 u108 108)⟩,⟨⟨Z459,(R u37 (R u21 Z2716 21) 37),Z459,Z459⟩,⟨Z1195,Z3816,Z1195,Z1195⟩,⟨Z1851,(R Z4068 u32 32),Z1851,Z1851⟩,Z2325⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z2850,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨(R u92 (R u76 Z1432 76) 92),(R Z3946 u32 32),(R u92 (R u76 Z1432 76) 92),(R u92 (R u76 Z1432 76) 92)⟩,⟨(R u101 Z1937 101),Z4100,(R u101 Z1937 101),(R u101 Z1937 101)⟩,Z2372⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2463,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u121 Z3143 121),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z4010 u120 120),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2050,(R Z4161 u63 63),Z2050,Z2050⟩⟩,⟨⟨Z285,(R Z2644 u123 123),Z285,Z285⟩,⟨(R u85 Z1069 85),Z3293,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1798,(R (R Z4055 u27 27) u43 43),Z1798,Z1798⟩,Z2168⟩,⟨⟨(R u76 Z486 76),Z2753,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u121 Z1271 121),Z3896,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z1870 u108 108),(R (R Z4072 u32 32) u51 51),(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2342⟩,⟨⟨Z700,(R (R Z2885 u64 64) u184 184),Z700,Z700⟩,⟨(R u85 Z1481 85),Z3953,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u101 Z1985 101),Z4106,(R u101 Z1985 101),(R u101 Z1985 101)⟩,Z2377⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z2487 u108 108),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z898,Z3206,Z898,Z898⟩,⟨Z1712,(R Z4019 u32 32),Z1712,Z1712⟩,(R u121 Z2096 121)⟩,⟨⟨(R Z298 u69 69),(R u60 Z2665 60),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1109 85),(R (R Z3316 u120 120) u124 124),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1808,(R Z4059 u27 27),Z1808,Z1808⟩,(R (R Z2217 u108 108) u123 123)⟩,⟨⟨(R u76 Z498 76),Z2778,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154),Z3905,(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154),(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154)⟩,⟨(R u101 Z1894 101),(R Z4077 u32 32),(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2358⟩,⟨⟨Z723,(R u121 Z2939 121),Z723,Z723⟩,⟨Z1530,Z3984,Z1530,Z1530⟩,⟨(R u101 Z1996 101),Z4119,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u15 Z2391 15)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2416733 ok2416733)
