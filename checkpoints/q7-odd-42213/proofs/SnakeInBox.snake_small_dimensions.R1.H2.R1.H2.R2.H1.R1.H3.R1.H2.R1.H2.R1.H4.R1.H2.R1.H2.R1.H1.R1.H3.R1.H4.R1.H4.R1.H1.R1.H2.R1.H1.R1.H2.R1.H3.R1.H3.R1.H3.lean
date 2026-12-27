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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17047249022) (lf 57349) (lf 57349)) (lf 270245118056103956) (lf 53332555816989) (lf 563017030879117372)) (node (lf 936845489248256140) (lf 8523341871) (lf 15504023779) (lf 3309863)) (node (lf 423372451980984334) (lf 44535120437257) (lf 1941739) (lf 98965710602256)) (node (lf 1925293) (lf 53331750363153) (lf 2007251) (lf 11275165736))) (node (node (node (lf 2483200005) (lf 15772319828) (lf 2483200005) (lf 2483200005)) (lf 12953510069) (lf 105181121517887267174711324) (lf 572024230805094494)) (node (lf 46732801187861) (lf 1597507) (lf 9003056068993060733092) (lf 3277117)) (node (lf 29139809902597) (lf 1925327) (lf 110016824868412175078228012) (lf 117658213859356)) (node (lf 15906218149) (lf 14698602707) (lf 8389566549) (lf 15772057652))) (node (node (node (lf 13356032135) (lf 15033303136) (lf 13356032135) (lf 13356032135)) (lf 4501284810151336230938) (lf 69825498701911) (lf 141304291655872)) (node (lf 120407060603027) (lf 55531042021381) (lf 9076870067985174806694) (lf 3195211)) (node (lf 30239321546759) (lf 15906480325) (lf 110621361578709332567638062) (lf 1573027)) (node (lf 12819226791) (lf 47834326425623) (lf 8523800663) (lf 138550679928886))) (node (node (node (lf 9346855575561) (lf 16912449643) (lf 9346855575561) (lf 9346855575561)) (lf 139100906021021) (lf 140202699579599) (lf 3326221)) (node (lf 120958896808076) (lf 56630687948871) (lf 7047258153) (lf 3178861)) (node (lf 22542605918217) (lf 14966989007) (lf 958563) (lf 1335408)) (node (lf 1466419) (lf 1843401) (lf 8523833403) (lf 13423370312)))) (node (node (node (node (lf 1335429) (lf 125357748158536) (lf 1335429) (lf 1335429)) (lf 522450545680875540) (lf 53332555767885) (lf 9445872513900345131228)) (node (lf 1543675923) (lf 106115691372719) (lf 55531981545509) (lf 3244331)) (node (lf 1297089471455658000) (lf 468418346611146760) (lf 1941613) (lf 117657408552976)) (node (lf 1053944579064430754) (lf 101553310987325458780586000) (lf 2056419) (lf 139649252048936))) (node (node (node (lf 11074117765) (lf 123159664394326) (lf 11074117765) (lf 11074117765)) (lf 1581237) (lf 139103322218709) (lf 572022031244836926)) (node (lf 3691175955) (lf 811075) (lf 61029808365639) (lf 3277119)) (node (lf 55528894275589) (lf 1679437) (lf 1067481769849749676) (lf 10469859356)) (node (lf 3288719399) (lf 51132995625029) (lf 7852433461) (lf 12886392886))) (node (node (node (lf 9740061023700435124228) (lf 15301697636) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 33539064504349) (lf 8523620447) (lf 3195139)) (node (lf 33537051025429) (lf 125907840344261) (lf 57731273498697) (lf 3342667)) (node (lf 56628540203047) (lf 1695823) (lf 140203773255855) (lf 13423108168)) (node (lf 1450033) (lf 531476438915366934) (lf 7986667575) (lf 13423345736))) (node (node (node (lf 18143082815497) (lf 16912449648) (lf 18143082815497) (lf 18143082815497)) (lf 103915996946589) (lf 53332690051105) (lf 3227925)) (node (lf 2214780943) (lf 98531217821735768159698950) (lf 62129453998121) (lf 3244399)) (node (lf 468400752277372964) (lf 16040845519) (lf 974931) (lf 17046986878)) (node (lf 3959873587) (lf 8255152219) (lf 16980599003) (lf 14362894422)))) (node (node (node (node (lf 1597575) (lf 13422690376) (lf 1597575) (lf 1597575)) (lf 30239992635415) (lf 53332555702301) (lf 9335178535360133824700)) (node (lf 3422740499) (lf 140200551833775) (lf 4280131071041755430948) (lf 3178801)) (node (lf 811043) (lf 876635) (lf 68727060930637) (lf 10940022812)) (node (lf 7315267629) (lf 1008921229322191048) (lf 1728691) (lf 13087703092))) (node (node (node (lf 2617319431) (lf 15772336214) (lf 2617319431) (lf 2617319431)) (lf 1531963) (lf 139103053717661) (lf 9445881521099733975230)) (node (lf 5838659591) (lf 1859779) (lf 4353927054535982596134) (lf 3227973)) (node (lf 125906229469349) (lf 6241755205) (lf 62129856897103) (lf 139648446742556)) (node (lf 4228243495) (lf 522468140014780436) (lf 16443547861) (lf 116560447045686))) (node (node (node (lf 95118293082253) (lf 139653278580836) (lf 95118293082253) (lf 95118293082253)) (lf 68723570810925) (lf 69825364418639) (lf 3293443)) (node (lf 51129505521677) (lf 8412634141899923931268) (lf 62129454243881) (lf 3178845)) (node (lf 127005338443943) (lf 6375989319) (lf 62129856946225) (lf 14362632278)) (node (lf 26941055115281) (lf 15101255893) (lf 16577781975) (lf 15302393956))) (node (node (lf 44533509529617) (lf 7084401006900703232156) (lf 436900847076114464) (lf 3326241)) (node (lf 6375858209) (lf 127008023109831) (lf 128108474212521) (lf 3252619)) (node (lf 15637815465) (lf 53331750412361) (lf 1007667) (lf 11274838056)) (node (lf 12550840499) (lf 8255135771) (lf 68727732019293) (lf 15436636262)))) (node (node (node (node (lf 1089541) (lf 123159530176596) (lf 1089541) (lf 1089541)) (lf 531458844581576726) (lf 68725718556701) (lf 69827243663423)) (node (lf 46731190509587) (lf 17248559295) (lf 130307497435301) (lf 3309875)) (node (lf 1859747) (lf 1794253) (lf 68726792429613) (lf 12886179868)) (node (lf 3984766962290204639244) (lf 5704933395) (lf 958565) (lf 123157382692916))) (node (node (node (lf 4764917767) (lf 125359358771296) (lf 4764917767) (lf 4764917767)) (lf 8254890043) (lf 53332690034775) (lf 141304359002337)) (node (lf 1946378259) (lf 55531042054213) (lf 9076870068535266394278) (lf 3211591)) (node (lf 1368103) (lf 6241755149) (lf 69826438291535) (lf 12080930868)) (node (lf 7449600047) (lf 1098999269653364932) (lf 974951) (lf 126456051843126))) (node (node (node (lf 9961593105863934074886) (lf 138553901154406) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11658900734477227884572) (lf 140202833862875) (lf 3211529)) (node (lf 3394471143134332141580) (lf 43435608825863) (lf 7584161893) (lf 3162467)) (node (lf 127005338427527) (lf 6375989263) (lf 4169459615997977296944) (lf 15436374118)) (node (lf 11216124826914795126800) (lf 1761481) (lf 8523849851) (lf 1572976))) (node (node (lf 2951695242168969035784) (lf 8523341883) (lf 1153045214564942032) (lf 3309861)) (node (lf 4228046863) (lf 1646665) (lf 893035) (lf 3309947)) (node (lf 10994736881380318609442) (lf 53331750395977) (lf 4501537042519412064306) (lf 117659019165736)) (node (lf 33538661834789) (lf 9224371956933029675162) (lf 68726792364093) (lf 1597552))))) (node (node (node (node (node (lf 155653) (lf 116561655005256) (lf 155653) (lf 155653)) (lf 522450545680990244) (lf 68725718605909) (lf 4612235521360850026556)) (node (lf 114361021636750) (lf 11732696719070832541742) (lf 1876069) (lf 3326247)) (node (lf 6509830173) (lf 468418346611163204) (lf 1958123) (lf 100065222246416)) (node (lf 1433763) (lf 62127843385361) (lf 2056439) (lf 15771959336))) (node (node (node (lf 4630683653) (lf 14227996756) (lf 4630683653) (lf 4630683653)) (lf 1499317) (lf 139103322218715) (lf 572024230805094462)) (node (lf 46732801122309) (lf 565315) (lf 9003074083391570215076) (lf 3326269)) (node (lf 55528894308389) (lf 1794243) (lf 139104127590605) (lf 123155772080156)) (node (lf 15906349229) (lf 14430134419) (lf 8389566517) (lf 12080513076))) (node (node (node (lf 40134925950983) (lf 138553498501216) (lf 40134925950983) (lf 40134925950983)) (lf 12819341499) (lf 6510338135) (lf 141304157438144)) (node (lf 119859250946194) (lf 97926090784102505085681668) (lf 1908841) (lf 3244363)) (node (lf 56628540153895) (lf 13758931085) (lf 110621361574202983892762670) (lf 1335363)) (node (lf 11745419407) (lf 52232641372183) (lf 8523800631) (lf 139650191573046))) (node (node (node (lf 26939175854089) (lf 16913358972) (lf 26939175854089) (lf 26939175854089)) (lf 139101174472885) (lf 1008928926708973774) (lf 3244303)) (node (lf 2214813719) (lf 56630687883271) (lf 57731139051561) (lf 3309933)) (node (lf 57727112241189) (lf 16040730831) (lf 958547) (lf 16912449571)) (node (lf 3691421747) (lf 123159665344712) (lf 8255135803) (lf 14227767363)))) (node (node (node (node (lf 1597573) (lf 126457259802696) (lf 1597573) (lf 1597573)) (lf 1098981675319574692) (lf 68725987057749) (lf 9445872513900345131196)) (node (lf 1812111379) (lf 140200686117047) (lf 59930430971973) (lf 3260715)) (node (lf 303139) (lf 647245) (lf 68727060930661) (lf 125353990062096)) (node (lf 1417261) (lf 101553901350691461298487312) (lf 2056403) (lf 100067638165556))) (node (node (node (lf 13221601413) (lf 125358687682646) (lf 13221601413) (lf 13221601413)) (lf 1482921) (lf 139103322218701) (lf 141304358756543)) (node (lf 5838659603) (lf 1614019) (lf 56631493189671) (lf 3326271)) (node (lf 88255274378863047984037892) (lf 5436448837) (lf 1135037413930401964) (lf 15771861020)) (node (lf 4228259887) (lf 51132995624981) (lf 16980549861) (lf 12214362166))) (node (node (node (lf 9740205138888510980100) (lf 15772450916) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 68723570860085) (lf 69825364451415) (lf 3227907)) (node (lf 51131384569883) (lf 125908377215173) (lf 57731273498665) (lf 3178833)) (node (lf 56628540137479) (lf 5436465223) (lf 1076488969238724782) (lf 14227767331)) (node (lf 26941189333009) (lf 531472590289027094) (lf 17114783975) (lf 14228652116))) (node (node (node (lf 26940249612297) (lf 17046683760) (lf 26940249612297) (lf 26940249612297)) (lf 139100905971885) (lf 53332689952801) (lf 3244315)) (node (lf 4228128791) (lf 127007486189767) (lf 7047028777) (lf 3285391)) (node (lf 468396903785332744) (lf 14966972559) (lf 974899) (lf 98967321215016)) (node (lf 3691405331) (lf 6241869851) (lf 16980598971) (lf 15033172035)))) (node (node (node (node (lf 1335443) (lf 138551887888456) (lf 1335443) (lf 1335443)) (lf 34638307581975) (lf 68725987057693) (lf 9445872510601273245884)) (node (lf 5570224147) (lf 864796144299327662) (lf 4280113054993776934948) (lf 3211569)) (node (lf 1351843) (lf 12175328519692063703106) (lf 68727060930605) (lf 92369446043676)) (node (lf 4094009381) (lf 1728595) (lf 9224480056518695862450) (lf 109963242962996))) (node (node (node (lf 4764803079) (lf 14362214486) (lf 4764803079) (lf 4764803079)) (lf 4228358203) (lf 139103053652125) (lf 9445881521099197104318)) (node (lf 5838921751) (lf 1613893) (lf 4353900032388126785574) (lf 3260741)) (node (lf 125905424130181) (lf 7315497029) (lf 62129856897071) (lf 11274616867)) (node (lf 3154436111) (lf 522464291522641940) (lf 16443547829) (lf 117659958689846))) (node (node (node (lf 112710479126669) (lf 15435915366) (lf 112710479126669) (lf 112710479126669)) (lf 68723570810909) (lf 6376054863) (lf 3326211)) (node (lf 51131384602653) (lf 1630279) (lf 7047274569) (lf 3277149)) (node (lf 127005875314855) (lf 7449731143) (lf 62129722499121) (lf 15033172003)) (node (lf 62125695672361) (lf 1761493) (lf 16577781943) (lf 15436611686))) (node (node (lf 2951623176328392572936) (lf 1564735) (lf 53332622934048) (lf 3178789)) (node (lf 1812127759) (lf 127008023044231) (lf 128108541313192) (lf 3187075)) (node (lf 385069) (lf 62127843434569) (lf 811091) (lf 13087604776)) (node (lf 12282388627) (lf 4501428942933745877018) (lf 68727732019261) (lf 1925187)))) (node (node (node (node (lf 1409359877) (lf 125358553464916) (lf 1409359877) (lf 1409359877)) (lf 531454995955236886) (lf 68725718491165) (lf 69827243532351)) (node (lf 46732801122323) (lf 12953559217) (lf 9003074085041039229124) (lf 3326259)) (node (lf 1351717) (lf 1925325) (lf 110016824881924623630630988) (lf 13087506460)) (node (lf 15906250925) (lf 6107619411) (lf 958549) (lf 125356405981236))) (node (node (node (lf 4765048839) (lf 126458870415456) (lf 4765048839) (lf 4765048839)) (lf 4228341787) (lf 69825498701915) (lf 141304359002305)) (node (lf 3959660571) (lf 46734143692805) (lf 8781695141208057757862) (lf 3227975)) (node (lf 30239724216359) (lf 15906513101) (lf 69826438291503) (lf 12214255651)) (node (lf 7449468943) (lf 1761367) (lf 974935) (lf 12214689846))) (node (node (node (lf 113811198713999) (lf 139653412798566) (lf 113811198713999) (lf 113811198713999)) (lf 139101174472891) (lf 140202833862871) (lf 3227913)) (node (lf 103364630364300) (lf 56630687899719) (lf 62129454227529) (lf 3228003)) (node (lf 6715398561535624495238) (lf 7449731087) (lf 508967238012370992) (lf 1335403)) (node (lf 106114751783057) (lf 15101239497) (lf 8389615707) (lf 16913006716))) (node (node (lf 96766755192972) (lf 4228309039) (lf 1859683) (lf 3326245)) (node (lf 6375858199) (lf 44535120453701) (lf 909419) (lf 3342715)) (node (lf 1433773) (lf 62127843418185) (lf 2023669) (lf 123156577386536)) (node (lf 33538661834773) (lf 1810525) (lf 563017031416119388) (lf 16912449603))))) (node (node (node (node (node (lf 155655) (lf 117661166649416) (lf 155655) (lf 155655)) (lf 522450545680990228) (lf 51133398294557) (lf 563013732344234044)) (node (lf 114361021636748) (lf 106115691405495) (lf 59930162520133) (lf 3162411)) (node (lf 6509830161) (lf 468414498119122952) (lf 1925347) (lf 12886081552)) (node (lf 1925295) (lf 62128917192721) (lf 2023651) (lf 11275206696))) (node (node (node (lf 4630814725) (lf 138552693194836) (lf 4630814725) (lf 4630814725)) (lf 1581239) (lf 139103053766869) (lf 572024230804963390)) (node (lf 10182836931262867980292) (lf 581699) (lf 9003074085041038983332) (lf 3211583)) (node (lf 55528088969221) (lf 1925339) (lf 139104127590573) (lf 125354795368476)) (node (lf 15906218125) (lf 14698569875) (lf 7852564565) (lf 138550545711156))) (node (node (node (lf 40134925950981) (lf 139653010145376) (lf 40134925950981) (lf 40134925950981)) (lf 12685107355) (lf 69825498701903) (lf 3162371)) (node (lf 1286173) (lf 97926681079912863791333380) (lf 62129454243941) (lf 3260747)) (node (lf 56627600613383) (lf 15906611405) (lf 140203773452495) (lf 1597603)) (node (lf 16040583343) (lf 531476438915366982) (lf 7986798679) (lf 1572931))) (node (node (node (lf 44531361898505) (lf 17046683755) (lf 44531361898505) (lf 44531361898505)) (lf 139101174472877) (lf 1144037465621479630) (lf 3326223)) (node (lf 4228128795) (lf 98530627489893313900199942) (lf 7584161865) (lf 3342701)) (node (lf 26940786663433) (lf 16040714439) (lf 958515) (lf 16912769148)) (node (lf 3959857203) (lf 1794139) (lf 114248139091603012690067514) (lf 14228676692)))) (node (node (node (node (lf 1204359) (lf 13422649416) (lf 1204359) (lf 1204359)) (lf 1499191) (lf 53332555767837) (lf 9445872513900345000124)) (node (lf 3422724115) (lf 140200686117039) (lf 59930162274341) (lf 3309867)) (node (lf 319523) (lf 745549) (lf 62129722662989) (lf 138548129792016)) (node (lf 3288703013) (lf 114912858284177) (lf 2056371) (lf 12886376500))) (node (node (node (lf 13221798021) (lf 126458199326806) (lf 13221798021) (lf 13221798021)) (lf 1581225) (lf 139103322218653) (lf 9445881521099734106334)) (node (lf 47832446984211) (lf 1630403) (lf 61029808136231) (lf 3350935)) (node (lf 88255274414894044026257412) (lf 6241787981) (lf 1957999) (lf 10469900316)) (node (lf 3288719375) (lf 51132995510293) (lf 16980549845) (lf 13087719478))) (node (node (node (lf 9887797121271134789636) (lf 15301738596) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 68723570860061) (lf 6376087639) (lf 3252619)) (node (lf 33537319477269) (lf 125907571875973) (lf 7584161895) (lf 3211601)) (node (lf 88859811084653856798556166) (lf 6376005711) (lf 62129856946281) (lf 14228414548)) (node (lf 62125695688745) (lf 531476438915268630) (lf 17114783959) (lf 14362869846))) (node (node (node (lf 44532435656713) (lf 139654889193596) (lf 44532435656713) (lf 44532435656713)) (lf 139100905971869) (lf 53332555735073) (lf 3326235)) (node (lf 6375612439) (lf 127008023060679) (lf 128108608659657) (lf 3309935)) (node (lf 468400752277372936) (lf 16040714383) (lf 1007715) (lf 100066832859176)) (node (lf 3959840787) (lf 6376087635) (lf 17114816731) (lf 15033983072)))) (node (node (node (node (lf 1597587) (lf 139651399532616) (lf 1597587) (lf 1597587)) (lf 279253416822489110) (lf 68725718556749) (lf 2089087)) (node (lf 3025491222364862709779) (lf 1144019321196298414) (lf 4280131071041755185188) (lf 3244337)) (node (lf 1368227) (lf 1695949) (lf 62129722466349) (lf 98966515908636)) (node (lf 7315234853) (lf 5839167571) (lf 2007157) (lf 116560312827956))) (node (node (node (lf 4764852231) (lf 138552827412566) (lf 4764852231) (lf 4764852231)) (lf 4094124083) (lf 8265136760400524181660) (lf 9445881518900173848766)) (node (lf 47832446984199) (lf 46734412161093) (lf 4353927054535982366758) (lf 3293509)) (node (lf 6641602578041397330052) (lf 5167947789) (lf 69826572574799) (lf 11275624488)) (node (lf 7449468967) (lf 522468140014665748) (lf 16443416757) (lf 123157516910646))) (node (node (node (lf 3154255887) (lf 15772467302) (lf 3154255887) (lf 3154255887)) (lf 68723570745373) (lf 8523604055) (lf 3350935)) (node (lf 33537050976269) (lf 47834058006599) (lf 7047274537) (lf 3342685)) (node (lf 127004935774343) (lf 5302181903) (lf 508967238281003088) (lf 15033720928)) (node (lf 62125695639569) (lf 15101255881) (lf 16577650871) (lf 1572971))) (node (node (lf 2951695233922430500872) (lf 4228341815) (lf 53332622835744) (lf 3195173)) (node (lf 4228079639) (lf 7896134315035445444742) (lf 128108407095464) (lf 3219847)) (node (lf 483373) (lf 62128917192783) (lf 811059) (lf 109962437656616)) (node (lf 12550824083) (lf 14967087323) (lf 68727731888189) (lf 1597547)))) (node (node (node (node (lf 2483101701) (lf 126458065109076) (lf 2483101701) (lf 2483101701)) (lf 531458844581478422) (lf 105180088500219139439820828) (lf 69826975227999)) (node (lf 29139004465157) (lf 17248559281) (lf 9003074085041039229092) (lf 3178813)) (node (lf 29140078370853) (lf 1695939) (lf 110016382146554406048989228) (lf 109961632350236)) (node (lf 12684992677) (lf 5839151123) (lf 958517) (lf 126455917625396))) (node (node (node (lf 11208351879) (lf 15033262176) (lf 11208351879) (lf 11208351879)) (lf 8254906427) (lf 6510338139) (lf 141304358772929)) (node (lf 6107389979) (lf 55530236715013) (lf 9076843046387410583718) (lf 3342663)) (node (lf 25841275035655) (lf 14027432077) (lf 69826438094895) (lf 12215148598)) (node (lf 4058562945784431820814) (lf 52232641470535) (lf 974903) (lf 15772074038))) (node (node (node (lf 113261375774854) (lf 917611) (lf 113261375774854) (lf 113261375774854)) (lf 103916399665309) (lf 140202833862863) (lf 3326217)) (node (lf 120956816408716) (lf 47833655336967) (lf 62129454227497) (lf 3309923)) (node (lf 1384489) (lf 4058707078566841466894) (lf 508966138500743216) (lf 1925283)) (node (lf 106114751766673) (lf 1843413) (lf 8389615675) (lf 17047224446))) (node (node (lf 114358941237388) (lf 69823216672815) (lf 6913040483) (lf 3211559)) (node (lf 6375858191) (lf 40136939708425) (lf 876643) (lf 85771570872336)) (node (lf 1417379) (lf 62128917192781) (lf 2056437) (lf 125355600674856)) (node (lf 29140480991253) (lf 53332555817045) (lf 563017031416119356) (lf 16913031292))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 123158724870216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 522446697188851732) (lf 68725718605853) (lf 139105067180221)) (node (lf 1204243) (lf 140200686117051) (lf 59930162520101) (lf 3195179)) (node (lf 53328528777233) (lf 468418346611163144) (lf 2056427) (lf 116557896908816)) (node (lf 1925307) (lf 101553901350691461298487368) (lf 2023635) (lf 138549740404776))) (node (node (node (lf 2508919334607006007301) (lf 139652204838996) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 1499305) (lf 139103053766813) (lf 572024230268092478)) (node (lf 10182981046450943836164) (lf 680003) (lf 1892455) (lf 3244351)) (node (lf 55528894341157) (lf 1053962173398220994) (lf 139104127393965) (lf 126454307012636)) (node (lf 1433647) (lf 1744981) (lf 7852564533) (lf 139650057355316))) (node (node (node (lf 40134926016521) (lf 126459138850916) (lf 40134926016521) (lf 40134926016521)) (lf 1548349) (lf 6510338127) (lf 3187075)) (node (lf 18143888236565) (lf 97926681115943859833552900) (lf 7047274597) (lf 3293515)) (node (lf 30239724199943) (lf 15906480269) (lf 140203773452463) (lf 13422362659)) (node (lf 16040452239) (lf 423386199232135190) (lf 7986798647) (lf 1597632))) (node (node (node (lf 44533509398543) (lf 17047576702) (lf 44533509398543) (lf 44533509398543)) (lf 139101174472861) (lf 1843297) (lf 3178773)) (node (lf 6375612443) (lf 98531217785703672605851654) (lf 7584161833) (lf 3211631)) (node (lf 26940786647049) (lf 13893165199) (lf 1007735) (lf 17046683683)) (node (lf 3557187603) (lf 6376104027) (lf 17114833147) (lf 14362001475)))) (node (node (node (node (lf 1335431) (lf 15772221512) (lf 1335431) (lf 1335431)) (lf 34638307680279) (lf 68725987057741) (lf 9445872513899808129212)) (node (lf 5570207763) (lf 140200551866551) (lf 4280131071041755430980) (lf 3326251)) (node (lf 417827) (lf 745551) (lf 62129722662957) (lf 139647641436176)) (node (lf 4094042157) (lf 123709085573265) (lf 1859795) (lf 12080144436))) (node (node (node (lf 1543577607) (lf 14362173526) (lf 1543577607) (lf 1543577607)) (lf 105565331554472) (lf 139103053717709) (lf 9445881521099734106302)) (node (lf 3691175943) (lf 1728707) (lf 4353927054535982596166) (lf 3178821)) (node (lf 125905692598437) (lf 7315529805) (lf 69826572574823) (lf 138548935098396)) (node (lf 7449485359) (lf 522468140014780484) (lf 16980549813) (lf 109963377180726))) (node (node (node (lf 86321394720901) (lf 138553766936676) (lf 86321394720901) (lf 86321394720901)) (lf 33538661785629) (lf 8523604059) (lf 3260675)) (node (lf 51129505521685) (lf 7822338331541218279556) (lf 62129454243913) (lf 3342673)) (node (lf 88859811120685952352403462) (lf 7449747535) (lf 62129856946257) (lf 14362001443)) (node (lf 62125695688721) (lf 1108007568553951430) (lf 17114783927) (lf 15033958496))) (node (node (lf 44533509398537) (lf 139100905906333) (lf 53332622934096) (lf 3244321)) (node (lf 4228128783) (lf 127007083520135) (lf 128108608659625) (lf 3342703)) (node (lf 468400752277356552) (lf 1712209) (lf 1007699) (lf 12886278184)) (node (lf 92484965266054652776169490) (lf 8255168603) (lf 2072701) (lf 15302418532)))) (node (node (node (node (lf 873787397950718084) (lf 117661971955796) (lf 873787397950718084) (lf 873787397950718084)) (lf 531458844581576742) (lf 51132995575837) (lf 69827243663455)) (node (lf 29139004465171) (lf 12953575601) (lf 130307766132901) (lf 3326257)) (node (lf 1466531) (lf 1679555) (lf 68726792429645) (lf 100066027552796)) (node (lf 7315365933) (lf 6107603027) (lf 1024117) (lf 117659824472116))) (node (node (node (lf 2617434119) (lf 139652339056726) (lf 2617434119) (lf 2617434119)) (lf 4094124059) (lf 1826911) (lf 9408965512754617893054)) (node (lf 1269787) (lf 55530505183301) (lf 9076870068535266394310) (lf 3342661)) (node (lf 8412490009117514285188) (lf 7315628109) (lf 69826572574767) (lf 12080021539)) (node (lf 4228243471) (lf 14832804037) (lf 1040503) (lf 125356540198966))) (node (node (node (lf 3154239495) (lf 15435956326) (lf 3154239495) (lf 3154239495)) (lf 11658617006051033448476) (lf 8523604047) (lf 3178761)) (node (lf 51131384569877) (lf 56630151028807) (lf 57731273269289) (lf 3318163)) (node (lf 127005875364007) (lf 7449862223) (lf 508967238281003056) (lf 15302156388)) (node (lf 11215841098488869093392) (lf 1843415) (lf 2056315) (lf 1925312))) (node (node (lf 2951695242168969052172) (lf 69823216705591) (lf 53332488618016) (lf 3227941)) (node (lf 6375858203) (lf 8486430125394151096454) (lf 1925227) (lf 3277179)) (node (lf 483375) (lf 53331750412305) (lf 679987) (lf 116559507521576)) (node (lf 1482805) (lf 14832853147) (lf 68727329366109) (lf 917571)))) (node (node (node (node (lf 4630585349) (lf 14227955796) (lf 4630585349) (lf 4630585349)) (lf 1107989974220161190) (lf 105181121531399715726917660) (lf 69826438225983)) (node (lf 46731190509573) (lf 1153027620231151792) (lf 8707908163813707907236) (lf 3244349)) (node (lf 55528357437477) (lf 1794255) (lf 110016824881924623630434348) (lf 116558702215196)) (node (lf 11611185293) (lf 14698586323) (lf 8389566565) (lf 12080472116))) (node (node (node (lf 13355835527) (lf 15772418144) (lf 13355835527) (lf 13355835527)) (lf 8254873627) (lf 53332690001999) (lf 141304224555201)) (node (lf 10404369013426366930962) (lf 55531042086981) (lf 9076870068535266164902) (lf 3162443)) (node (lf 56628003282983) (lf 14832738501) (lf 110620845065368920025317422) (lf 1572899)) (node (lf 16040468655) (lf 52232641470487) (lf 8523800679) (lf 12214730806))) (node (node (node (lf 1187857) (lf 1925232) (lf 1187857) (lf 1187857)) (lf 139100906021045) (lf 140202699612375) (lf 3244301)) (node (lf 120958896808090) (lf 56629748359175) (lf 7047258185) (lf 3342691)) (node (lf 26940786663461) (lf 14027448519) (lf 1007733) (lf 917539)) (node (lf 797232803100295312) (lf 1745097) (lf 8523833435) (lf 13422362691))) (node (node (lf 936845489248256140) (lf 8523341879) (lf 106993846205060452603936802) (lf 3227943)) (node (lf 279240770828025870) (lf 44535120453641) (lf 1007723) (lf 92368640737296)) (node (lf 1532077) (lf 62128917192777) (lf 2007267) (lf 126455112319016)) (node (lf 33538661720085) (lf 68725987057755) (lf 563017031415988284) (lf 17046683715))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf122f2c4ff0bc9 0x10fc1e2486f85b6 0x13343df487185c2 0x164410f48738f72) (w 0x21de2ec862490eb 0xf2243cc5c304fe 0x15bc1d7487b872a 0xa340c4487d8bf6)) (q (w 0x15bc3124287850e 0x15a41e3487f8ad2 0x15f430743c7879a 0xb6c1e343cd8c26) (w 0x183e22488788afb 0x127e24f857f0949 0x5e413e813b042d 0x193433986890256))) (q (q (w 0x1c322864b0c8e 0x14bc31144a58b86 0x38412280c28c27 0x15c410c40dd81ba) (w 0x15ac2bb83c8848b 0x220e0f182189103 0x179c30448858166 0xe541d848878b5a)) (q (w 0x222e2ec85fe9113 0x1724446c0b30795 0x8a43b7488f872a 0xf7c3ca48918456) (w 0x18ec30648938f26 0x1bd436048958bce 0x22661ee877a912f 0x225244dc5e70c19)))) (q (q (q (w 0x206244ec2630b5e 0x200a44fc80707be 0x227e44f83e107ba 0x20a2450c4cd0ab5) (w 0x2012451c80707b2 0x228c1eb88a587c2 0x229e2b984929147 0x22a63e483df0f95)) (q (w 0x22ae3b782270f51 0x22b6112822d0ed9 0xbb425e48af9156 0x22ce2ec86209163) (w 0x188245ac1e3040d 0xed245bc3c50ade 0xf843e743b58b36 0xf8442248b98f92))) (q (q (w 0x179c30548bb902a 0x1ebc1ef87b0917b 0x226e31c889a917f 0x22d2460c5b70c45) (w 0x7400d88b58b3a 0x6dc0d982169187 0xfec2848610836f 0x8242b28200918b)) (q (w 0x1e34116876a8403 0x1b5c36342099122 0x231e0bc83130d1a 0xd6e1aa835b116d) (w 0x1a3a45bc2630c19 0x124a347c1790caa 0x16bc30648c98aea 0x17ac0c448cb84da))))) (q (q (q (q (w 0x1dac113878a919b 0x8ac111876c919f 0x89c3dd422b919e 0x160430648cf8f02) (w 0xa3e14781888b03 0x1892468c5090799 0x15dc1d948d38bbe 0x1a36346817891ab)) (q (w 0xfe246bc52f0c51 0xf22060c3a50182 0x94c2ff43f990fe 0xb2c25048d98826) (w 0x23762bb820491b7 0x225e18988970dcd 0xacc18148df8a7e 0x238e2f3862c91c3))) (q (q (w 0x1a24472c6f10c95 0x68429548e7800e 0x622474c49b0942 0x1b0a12fc25f04d6) (w 0x2396189800711ca 0x1b0a475c1e30405 0x15b424848ed8de2 0x170422083c491df)) (q (w 0x23ce291849a91e3 0x62247ac1e3042d 0x194a47bc26104de 0x15cc24746538caa) (w 0x153c3104655875e 0x23ee091816891f3 0x17041e248fd89ba 0x17642fd48ff872a)))) (q (q (q (w 0x240e2f485929203 0x16a420680a10761 0x241e13f8624920b 0x242609184e30925) (w 0x242e3e882b90f91 0x2212486c37f08ed 0xe1423a48858b92 0x244615c83ae921f)) (q (w 0x192e326864b000d 0xec2326c5a10bfd 0x1e6a489c2070aee 0x1eba48ac7930572) (w 0x17ea48bc7b70572 0x5440c449198666 0xdfc27483069237 0x239e4738178923b))) (q (q (w 0xc0a48fc5a10409 0x1a240bc492186fe 0xec42b785fa8d13 0x24962b6848e9247) (w 0x622361c6c30625 0x1c64134c26904ba 0x15bc2ff49278fae 0x136c1814929875e)) (q (w 0x2354103492b8572 0x13c070492d8b52 0x24be292849c809f 0xeba498c5710c49) (w 0x191400349338812 0x10341d846458c8e 0x24d620684728c8f 0x23fa49bc28b0c5d)))))) (q (q (q (q (q (w 0xacc1d748ff8882 0x24ee2f3862e9273 0x85610e856b0429 0x86a10ec1e30435) (w 0x17ea49ec3cb0aee 0x20249fc59f0a16 0x15c42ff408180a2 0x11043c44941840a)) (q (w 0x14c1c849438ef2 0x8124a2c07b0106 0xdfc18349478142 0x252e08184729293) (w 0x253628982510bf9 0x12724a7c56f0789 0x12424a8c4a10682 0x255610389538aea))) (q (q (w 0x18820e1c1c300b9 0x10641d849578a5e 0x256e2a3818892b3 0xeca4aec2b30945) (w 0x11f4258495f8b4a 0x14e429d88c692c3 0x258e2b984b28a77 0x12ba4b2c45510f1)) (q (w 0x24541d949678ada 0x17f24b4c2f9072a 0xb4c260496b8a16 0x12524b7c52d12db) (w 0xe0c18449718a16 0x11f416d84b292e7 0x222e2cb888a92eb 0x21da4b1c9630795)))) (q (q (q (w 0x165c1d849778b6e 0x166c4124979872a 0x16dc46b497b8b2e 0x25f616d83ca91af) (w 0x21ea4bfc59b12b1 0x14bc45949818b76 0x261626084f29307 0x12f24c3c4551301)) (q (w 0x174426049898b96 0x194e32980069317 0x15724c6c0470611 0x1384426498f8706) (w 0x754387499189ce 0x2cc3df499390d6 0x265e16d84b4932b 0x155a147c291051d))) (q (q (w 0xa407049998a5e 0x267623e84b29337 0x267e28485d70c21 0x1c2a4bac5c512e9) (w 0x6224d0c84d03aa 0x25624d1c26504b6 0x1f624acc5a90142 0x269e38289a583aa)) (q (w 0x175c10c82730c61 0x23b435849a98ae2 0x26ae16288ed8626 0x20424d6c50b0a22) (w 0x18d24d7c4eb09ce 0x213a319c6330b06 0x70a31ac8130572 0x140c2a5403d807a))))) (q (q (q (q (w 0xbde15682f68387 0xb3a17ac2ad05e9 0xaac16842cf8556 0x56e08a815a85a3) (w 0x14aa294c5010a51 0x44c09b452b8a02 0x4d60898134826f 0x148228dc4f90a35)) (q (w 0x13e428f452189f2 0x147627c851c8a3f 0x5320a7c10d029d 0x43c0f7414d821a) (w 0xb1e15182c683df 0xb92162c2a30589 0xa9417442e5854a 0xb9e15282e685d3))) (q (q (w 0xb0a2a0c4fb0a81 0x13ec2a142c38546 0x14fe27d853e8a87 0x4aa23fc4fd08fd) (w 0x42c096412b8216 0x152e3a08926825b 0x24ba46dc5b111b5 0x13244ba49278b56)) (q (w 0x25d62e2886e925f 0x2422438c5c510e1 0x161c43a49098b4e 0xd6e228835a90eb) (w 0x26b24d8c5c30c49 0x13ec29d49ad89f2 0x26a62b389a88a77 0x12924bec5c512f9)))) (q (q (q (w 0x194400344a58216 0x192632480068ca3 0x5e2003c64f000d 0x1a1c0bc464f8d0a) (w 0x5e634581788d0b 0x7ba343c69903dd 0x1afc18941ef8d36 0x1a6636083128d17)) (q (w 0xc4a34dc6c50625 0x1b2418946bf8d8e 0x1b0636d847e8627 0x11fa362c6df08fd) (w 0x1b6423f46c78dba 0x1b2637b85e488ff 0x179236cc6fb0bc9 0x1bcc32745e58df2))) (q (q (w 0x1a2e379868a8c9f 0x19d223fc6f308fd 0x1bd432446758dea 0x1a1637a86848c93) (w 0x196a34cc6f50d31 0x1bc4334465b8de2 0x19de37886768cd3 0x1ac233fc6f10cfd)) (q (w 0x1bc435d46b18de2 0x1b0637886c08d77 0x1a359c6eb0d65 0x1bac0bc40078dd6) (w 0x1a6e375869a82f3 0x194235ac6d70d69 0x1b5c35f46518dae 0x1aae35686aa8d7f))))))) (q (q (q (q (q (q (w 0x19ea332c6ad0cc9 0x1ab4336467b8d5a 0x1a0e35686828cdb 0x1a8a32ec6ad0cb9) (w 0x1ab433046a38d5a 0x19c635686708cc3 0x7ba34bc6ad0d2d 0xc7400b41ef8d5a)) (q (w 0xabe1578016863b 0x5a155c2ab002d 0xa8400b46ad8fea 0xab615680168543) (w 0x5a158c2b1002d 0xc8c00b4317862e 0x1b5e3b980168647 0x5a36dc7ef002d))) (q (q (w 0x1f9400b46dd8fc2 0x1bae3e380168dbf 0x5a378c7fd002d 0x1fe400b46f39002) (w 0x1bde3f480168deb 0x5a37cc7ad002d 0x1fb400b46fb8fe2 0x1e463c880168ee7)) (q (w 0xc9a00bc71b002d 0x1d141934015802a 0x2e00583268e37 0x1c6a008c011064d) (w 0x1d6c35643278eba 0xa863a182a08d5b 0x1b12158c1190561 0x44436346c58222)))) (q (q (q (w 0x11fe088847e8d8f 0x1b5a088c1110d81 0x1d5c36d46c18e6a 0x1b6e3a486dc8daf) (w 0x1baa36ec74d0dbd 0x1d9437846df8e82 0x1bc63b486f28dd7 0x1bda379c7610de9)) (q (w 0x1cf437c46f58ea2 0x1be63ac86fa8def 0x1e4237dc7550ee5 0x1c4400b471b8e72) (w 0xd6e2e0835a802f 0x81a3a2c2a31359 0x48c4aa47738aea 0x1eb609184948f23))) (q (q (w 0x1f1e09188c90405 0x1f860f381e511cd 0x1f9610082050242 0x25aa3e3c5a70f8d) (w 0x2cc10c47e98b46 0x1fbe2cf896a8fdb 0x1fc60a985d30979 0x14a43fac1a30c19)) (q (w 0x1ff613f88848ff3 0x206a400c1e30409 0x1e72464c59b0b32 0xa4a4aac79305b6) (w 0x179c4718631038a 0xe7416e864a92d7 0x1afa4d6c3c9078e 0x1e724d9c453089a))))) (q (q (q (q (w 0x20224dac7a30a5e 0x18224dbc4d909ca 0x16743cd47f98ff2 0x13944c749b98b32) (w 0x48c2d38202931f 0x26f615983b89377 0x1fa63f485711375 0x17ea4dfc6af0585)) (q (w 0x27062cf84910ada 0x23961cc839711c9 0x11da4e1c37f0611 0x235410249c586fa) (w 0x18340cd88cc938f 0x15c448f48cd879a 0x514473464d8c9a 0x179c318491f827e))) (q (q (w 0x7740ed81889393 0x273621d88d29397 0x273e1ba837d0625 0x15724e8c14312c1) (w 0x11ca462c477118a 0x275620089d3887a 0x275e27c84fb0aad 0x272a4ecc3fd0625)) (q (w 0x1c0e38187bd0e7a 0x14824edc6ed0a85 0x8624eec6bf0dc6 0x12142bc49df83d6) (w 0x274e1fe89d293c3 0xff41d749e3939e 0x279e21d847293cb 0x23424f4c14f02d1)))) (q (q (q (w 0xd1429449eb87f6 0x17ac30649ed8c16 0x271620489c493df 0x12ca4f3c40113cd) (w 0x112431449f18286 0xd1430649f384fe 0x4400a86de93eb 0x267c31049f78016)) (q (w 0x85a4fcc555133f 0x50410d49fb8ae2 0x2c00886f093fb 0x18ec4e449ff90ce) (w 0x280e28485549403 0x1124502c2790c49 0x13ec2aa4a078bc2 0x14bc2aa4a0989f2))) (q (q (w 0x283622486209417 0x2182507c50b091d 0x284627c84ff0bfa 0x95a509c5d90fdd) (w 0x8e43278a158d3a 0x278e4f18476942f 0x285250cc44708e9 0xa2c31b4a1b8d16)) (q (w 0x17ec27f8a16943b 0x9cc14f4a178c0a 0xd0c01582d0943f 0x16d407083b90057) (w 0x288627f85fa8687 0x17fa511c1e90af1 0x18da512c24d0bba 0x4fc2584a278b9a)))))) (q (q (q (q (q (w 0x6bc3114a298a66 0xa8c1d74a2b8356 0x6bc3144a2d854e 0x18ec45e4a2f8356) (w 0x1a2c370851e9463 0x27ec5154a3389f2 0x1a424fdc1ab0352 0x1252348c1d90c9e)) (q (w 0x64428f4a358046 0xb0c32986b6946f 0x124251cc2a30046 0x8d42bc4a3b89fa) (w 0x28fe0d58216947b 0x15e2510c4f91441 0x63c3024a4188fa 0x145c15f86549487))) (q (q (w 0x291e01c84b2948b 0x29260d781a912c1 0x1664525c47d0921 0x293e1ab84ae949b) (w 0xdc5234a5186a2 0xb0e19582c2948f 0x85a529c32f146d 0x11f42474a5584e6)) (q (w 0x296605f810094af 0x125251ac1251469 0x183252dc331066e 0x188252ec20b0b1a) (w 0x219252fc4ff09f6 0x298643087d5113a 0x21a4435863b0fb1 0x299619b848e94c7)))) (q (q (q (w 0x12da52ec5af14b9 0x16e44ce4a6785da 0x29a628c8494933b 0x111423a834f0c41) (w 0x28ee27c8a3a94d7 0x29b628c818f0bf9 0x29be2f884870af1 0xc1a492c9250bf9)) (q (w 0x6b452c4a7186e2 0x6ac0d680fe94b3 0x14644778a6c94e7 0x29b61d5857891df) (w 0x1b5a53ac02102d5 0x29de00580150022 0x2582521c1911485 0x9cc3124a798b72))) (q (q (w 0x27de3eb89f694f7 0x123a53ec11b0929 0x188a53fc4f909fa 0xcbc43e46238bc2) (w 0x1bbc29f4a818656 0x2a1635d86c29507 0x176c2ff4a8785d2 0x2a2e2de89d09513)) (q (w 0x5400580110de9 0xe5c1d74a8d9062 0x18a42b38626951f 0x189e17884c08acf) (w 0x132c4e883530965 0x18a60a185c708fa 0x1afa4e8c05b0105 0x1b0a548c4450876))))) (q (q (q (q (w 0x2792549c4450876 0x544ff49e5872e 0x171c4f849ff90ce 0x2a562a1855693e3) (w 0x219a54bc50b0ab9 0x2a6628185070c5a 0x1f0254dc2d3079d 0x2a4c3104a9d8816)) (q (w 0x102c2858654953f 0x443794aa18b4a 0x17ea551c85f002a 0x240c1934aa58bb6) (w 0x45e15882ad022e 0x70a481c14302d1 0x14c0704aa7838a 0x2aae0a185429553))) (q (q (w 0x2ab6086810f0435 0x2862527c2d7149d 0x294423a4aaf86e2 0xb1435a86e294a3) (w 0x65c0118ab18a3a 0xafc43e4ab38762 0x12ba55ac59f0a2e 0x2946528834f0696)) (q (w 0x260a55bc44308e5 0x115443d49838b7e 0x2ae62e7893a90f7 0x123a492c59f1249) (w 0x13643c24abb8a12 0x18ec49d4abd8efa 0x2b061bf8474957f 0x12ba561c3850ab9)))) (q (q (q (w 0x2602562c53105ae 0x2cc4c04ac78886 0x24d622489349593 0xb12565c5bb0791) (w 0x2662566c6450d5e 0x17844634acf899a 0x159c31283530a6e 0x17843124ad1878a)) (q (w 0x2b562248ac095a7 0x110c2374ad78206 0x2b6e272878495b3 0x244256ec37f08dd) (w 0x170443b49118b4a 0x99c218889495bf 0x2b8e29a862095c3 0x14d416a835b06b9))) (q (q (w 0x255e2df895686b7 0xed2507c59f141d 0x13142484ae58572 0x176446044c588fa) (w 0xf9c1f683b09183 0x434087821687db 0x2ba62de821895cf 0x17642bc4aeb83c6)) (q (w 0x2bbe0f1857895db 0xa941e9888d0fcd 0x2bce2de8af1854e 0x1e3a57ac105121d) (w 0x110c4a54af78452 0x248257dc41315f3 0x248615182a509ca 0x223615382a51119)))))))) (q (q (q (q (q (q (q (w 0x22343f34afd8b7a 0xbae17584b6911b 0x124a57fc5cb0a8a 0xa944784b0189c2) (w 0x8e45114b03854e 0x1ffc0f18aec960b 0x18ca3fdc78f0ff6 0xfec516445d88ba)) (q (w 0x2c023ffc7e30b36 0x167415482a30246 0x16f457887fe945b 0x18fc3fd47ff8f56) (w 0x10dc23c82290c7a 0xa943f383e3078a 0xf8e15385bd0552 0x1fda3fdc2670799))) (q (q (w 0xf8c1eb87eb1242 0xbe4275830306de 0xf8e57982a3054a 0xf8c3ef83d91119) (w 0x8b43b843e38b7a 0x99c30643e387c6 0xf8a3efc63b0b56 0xf8e3e287ab0ffe)) (q (w 0x1f141f1859d15ed 0x126624c83b887c7 0x1eae2d684310c21 0x16ac2f382650c15) (w 0xd0429447ff8a4a 0x18b45538630911b 0x78c2d182049243 0x9162de8244954f)))) (q (q (q (w 0x26222c0c58b0b01 0xbbe177848102aa 0x22da576c4810941 0x16b457048b78c7e) (w 0x2bc620583ae95c3 0xf12579c273043d 0x116c3164af78b76 0x2c1e0cf81349603)) (q (w 0x2c261f182250f89 0x1b72585c8810435 0x2084008800b002a 0x2c3e2e584b6961b) (w 0x2c4619b83e70625 0x2c4e13b827d118d 0x1c6258ac02d0269 0x133c5624b1784da))) (q (q (w 0x26c0518652899f 0x24a62058928958b 0x2c6626984e510ad 0x86255cc28f1571) (w 0x62258dc5c91102 0x183430481a30486 0x217c0058aa28487 0x843298b109547)) (q (w 0x80c2ff82050bfa 0x1f863f08204963b 0x17fa46cc5d911b1 0x27f40954b1f84a2) (w 0x1a243288677016a 0x6543024b218d1a 0x71c1b681c29647 0x9445918202964b))))) (q (q (q (q (w 0x86c01d83ca9647 0xd2c1734b27816a 0x2cae16983c69653 0x1d1a596c2b3093d) (w 0x142c4e0474787b2 0x22262cd8888965f 0x252a598c40d1295 0x2cd62068b338892)) (q (w 0x26c259bc0b30435 0x1cfa4d8c27f048a 0x12045334b398452 0x2cee13f8ae694cf) (w 0x188259ec58b079d 0x17f259fc5d90882 0x13542584b418a3a 0x2d161bf875e9687))) (q (q (w 0xbd25a3c2fb08dd 0xee21b2c4b906ca 0x1fc25a4c5b10596 0xfec55b436586ca) (w 0x89459b873a8fe3 0x2d2e39f810f021a 0x23425a6c2250e7d 0x6942944b4f848e)) (q (w 0x3842d58b51868e 0x2d563068b53879a 0x1a825abc6b905cd 0x2d6612c82c50d66) (w 0x15e25adc58b0771 0xcb42104b5d8bbe 0xd2c2b788f096bf 0xa2c55f4a6b94d6)))) (q (q (q (w 0x16ec5a54b618b9e 0x2676263899c9697 0x86a4f5c24713d5 0x16f447a4b638b7a) (w 0x72414f873e96cb 0x2d9e5738273048e 0x16f45b4c2250e75 0x139c5b3816896d7)) (q (w 0x8b411287330e76 0x42c086820316d6 0x2ce439b875f0b3a 0x14aa085c73f021e) (w 0x16dc59d410d868a 0x42c31d876716d2 0x3ac573410b8e7e 0x2d3439d85bd155a))) (q (q (w 0x43c5a28476821f 0x42c3b187530816 0x1d3c1e983d70e96 0x2d2c3a787471696) (w 0x43e15486c68217 0x1b12088c2a90221 0xaa423f46c58552 0x1b1e2a98a5288ff)) (q (w 0x29e2399c63b0ffd 0x16bc45b4737898e 0x1cfe27c8b108e77 0x1eb23a3c5c313e5) (w 0x131c526474b8b4e 0x1d4e20a8ab48e9f 0x271a3afc5a311b1 0x13e44ee47638b52)))))) (q (q (q (q (q (w 0x19562d286548ecf 0x27ea3d6c5a11489 0x136450747ff8b86 0x23662e48b26916f) (w 0x2a023c8c5a70f21 0x63447749c78b42 0x17de2fb8a6e91df 0xd6a4eec5cd079d)) (q (w 0x1724585435b88a2 0x12ec2c284be93e7 0x12fe2658a8a8977 0x20022c2c5c1167d) (w 0x10543d648018b3a 0x271e20a89c68f5b 0xd6a477c59f11dd 0x48c45a435b86e6))) (q (q (w 0x2b144ec83ae93f7 0xde41b8804311ca 0x42c0518303060a 0xff4204831293b3) (w 0x48c2d38492941f 0x162c24c4a4588fa 0x10c430683cd14ba 0x22341dc449984da)) (q (w 0x29741e6858b0342 0x16b4218826d1196 0x22362638a448343 0x1f1c48889eb0e95) (w 0x2d440704a4d89be 0x239a537c3cd14a7 0x6ac1198089148e 0x86c0b482070406)))) (q (q (q (w 0x50c2e381e311ea 0x63c10148e78216 0x50c0f188e702d2 0x291e524816891cf) (w 0x78c473801b040d 0x169c0b5820d07c6 0x48c23e81430996 0x1502473c4bf09f6)) (q (w 0x1ba427d86890a1e 0x1b142bc4a798216 0x2b410786531503 0xf2456f82dd05b6) (w 0x170c10683e3078a 0x4a41034a8b8216 0x2ad60858acc955b 0x86a566c63911c5))) (q (q (w 0x10b438c4ae78286 0x17a421388ca9617 0x2c461a083cc9197 0x85a593c5a7040d) (w 0x12ba59cc233046a 0x2cfe23e8b3b85b6 0xf1418183931379 0x29de4258a76968b)) (q (w 0x2d2e2f385cf0b25 0x1dca5a6c63b0ff5 0x3e412045618ac2 0x123a05ec5e3017a) (w 0x15cc2b182b70a1a 0x17341d083ce856f 0xc4c20183ae8ac7 0x42c3298ab50ee7))))) (q (q (q (q (w 0x2b40f5821a96a3 0x105448c83ae96cf 0x2dae0da854296d3 0x42c32286670149) (w 0x2dbe0c6812c96db 0x2dc60e981d10715 0x2dce2248443106d 0x2dd62db85bd0f85)) (q (w 0x26dc42684df1021 0x2dde2a384ba936f 0x2de62dd85bd0f65 0x2cc22a827f07f1) (w 0x40c08286fc87f3 0x1304281895a8dfb 0x43424d495b8b96 0x102c237410d876e))) (q (q (w 0x2b405a8b6c876f 0x6a40da855a96f7 0x15bc2b48ae296fb 0x1e441d6874a95c7) (w 0x48c270850b1382 0x156c0c8876696ff 0x112c3104b818aaa 0x1af41734b838bbe)) (q (w 0x112c22888c6970b 0x137c1814b878216 0x1fe429286089713 0x11d419684729717) (w 0x14ee085853a971b 0x247a3f2c10b0fc9 0x42c322491f8216 0x1e08580068c8b)))) (q (q (q (w 0x2392324c10b0c91 0x42c32948e58216 0x192e085864a8ca7 0x1a32328c10b0ca1) (w 0x42c347468d8216 0x1a2608586888d1f 0x1a12327c10b0c9d 0x42c0bc46858216)) (q (w 0x26b608589ac82f3 0x231a50bc10b142d 0x42c34848c78216 0x28e60858a388d23) (w 0x2c4a568c10b15a1 0x42c3f04b138216 0x2c760858b1c8fc3 0x2c82562c10b1589))) (q (q (w 0xfd4231410b8216 0x2e3e1b888c69643 0x532498c56b1261 0x1b4a5c8c6510d02) (w 0x2d7e5af8b938d36 0x1a32533c4ed14cd 0xb7c2594b958ca2 0x2e6602c8100972f)) (q (w 0x1de25cdc0b10791 0xc4a5cec82b0246 0xccc28f4b9f958a 0x169c23e8a450922) (w 0x191432b4ba18246 0x4ac32886789747 0x1a343358a58974b 0x156a52cc6510c96))))))) (q (q (q (q (q (q (w 0x11042b34ba786fe 0x1bea5d4c5790d92 0x20fc00a800b0022 0x2eae32983128df7) (w 0x2eb61b882d50605 0x81a19fc33f1621 0x16e442d4b118246 0x68c0704baf8b6e)) (q (w 0x45448d4bb1834a 0x1a2c368841c9237 0x8140108ba4883b 0x66c14f4ba58406) (w 0xd342aa4bb38346 0x1b125dac5350c42 0x2ede16d82dd158a 0x1b0a5dcc08916d9))) (q (q (w 0x27325ddc43f0872 0x6bc29f4bbd8b82 0x10640508940977f 0x2f0614786369283) (w 0x25b25e1c2b51755 0x16ac305496d8272 0x12e25e2c5010a0e 0xf344314bc78272)) (q (w 0x2f2628083fb0816 0x217a5e5c44115bd 0x182a5e6c46f06fe 0x2f3e28085070b5a) (w 0x1aba5e8c4e710bd 0xeb416181b50c9e 0x12542ae8557003e 0x270447e816f0f22)))) (q (q (q (w 0x142c3f482510496 0x12da5e9c1230b3a 0x140c020c4b90082 0xf5c5464bd58a0a) (w 0x1b0c35d82e697af 0x2f6e0a1892e97b3 0x5b25eec143042d 0x78c5ee4bdf8286)) (q (w 0x11da5f0c5b917bb 0x17643094be3820a 0x1e84131860a8c27 0x141c2cb859d10c6) (w 0x240c3de4be58a02 0x2f9e11287bc9207 0x11242374be98286 0x14bc2ec8a0c97d7))) (q (q (w 0x2b243de4a0d8b72 0x17342e784371062 0x140c283862f0c66 0x8c4cb89aa97db) (w 0x2e0c5c383af027e 0x1fcc27b839512f2 0x1764310859b09a2 0x8cc5eb852f0b72)) (q (w 0xd3423c83fb0bfe 0x1444289836f086e 0x184c4cc855b0c42 0x2fb4433852f0bb2) (w 0x134419283210636 0x166c3c1885f0b72 0x2c4c5f349799042 0x144428983750876))))) (q (q (q (q (w 0x184c4cc855b0c42 0x1fcc27b852f0bb2 0x2d42309c5b909a2 0x2d41be83af0046) (w 0x21c4444814316ce 0x2604237839512ea 0x173c21b88310f7a 0x219c31786330b9a)) (q (w 0x25e437d8bc90c26 0x166c14d8bc510c6 0x140c28381c91042 0x13dc19283210636) (w 0x212c42f82970fe6 0x184e2dc829d0f06 0x127425182cb09e5 0x25e62d885050a02))) (q (q (w 0x141c31785cf1205 0x2a7a481c4d10a06 0x25c2b8837d0c96 0x804101855b028a) (w 0x10a400c86fb02d2 0x91c39587a1026a 0x2f1413382630c12 0xc8418d85070302)) (q (w 0x1fcc28084f7064a 0x2f942dc878309a2 0x265e297811b0b62 0x11e41ed84f30219) (w 0x18842ad843706de 0x217c2d885050302 0x1bea086c8630bb2 0x265c431810d141a)))) (q (q (q (w 0x46c48188670a5e 0x7242dc861312f2 0xa5c19283210636 0x212c42f84d1094e) (w 0x231a086c29d0f06 0x8a43d044798a26 0x48c5f481688c27 0x4343c184cb0392)) (q (w 0xfe2086c22d0c26 0x172c31749038b76 0x265e13b810a92f3 0x87a506c6531709) (w 0x15ec24e4a9f8ba6 0x46c09184b91096 0x140c0b6816f0272 0x126a5c2c5050a02))) (q (q (w 0x14040c0849d162a 0x8b43c14b158a0a 0x2cda5ebc4e71793 0x8940ad4be583c6) (w 0x212c24e857b17aa 0x4e40b488fd0236 0x14143c18501030a 0x1574180874a82b7)) (q (w 0x182c4318bd30a16 0x48c1018247053a 0x2c543de8a7703c6 0x56c25c857b0ba6) (w 0x2f5c1168783170a 0x141c0e4859d10be 0xc94190831b0a06 0x2154282850109ee)))))) (q (q (q (q (q (w 0x20820adc1f7021a 0x19645e786490136 0xbe45e9804b10c6 0x27ec27a816f0036) (w 0x1fcc27b84830246 0x15e258ac7830986 0x1a343628651073a 0x80c128824b0d1e)) (q (w 0x2e1a5c2c161008a 0x224545821904ee 0x17643f984f7073a 0x2c7413b88769517) (w 0x17f419b8a8b0216 0x1fcc27b81ff1116 0x17642ce81e30b7a 0x2c7608885789517))) (q (q (w 0x92c2528689073a 0x4740908a8b040a 0xd6c2ec8b8502de 0x13b45e2880f10c6) (w 0x4ec0a08b151096 0x130c42a87f309ee 0x16740f185bd0f06 0x48413e89969517)) (q (w 0x23f410b8b67023a 0x1fcc27b8a8b02d2 0x78c2de87830986 0x1a240498b1c932f) (w 0x10c13e8277094a 0x86c10b811d0242 0x24e0f1816902da 0x2a2e48e83d7107d)))) (q (q (q (w 0x1944088808f0af1 0x944125868d0d12 0x58402288b50406 0x24c09d81411516) (w 0x120c5e288630bb2 0xb4c176880f09ea 0x265c54685d10982 0x6040e481df00be)) (q (w 0xc8418d81850a06 0x1fcc28284f7064a 0x16f43c184c310aa 0x219c42f859d03c6) (w 0xa6c11289790f7a 0xa5c2818507053a 0x23e0ad810d10aa 0x24a0efc61b0af1))) (q (q (w 0x2f1443388630bb2 0x203c14e829b12f2 0x16f4091884b09da 0x8942ce87bd02d2) (w 0x7243c1808f0272 0x1fcc27b85030a0e 0x130c0868855052e 0x2b41e4408f82b6)) (q (w 0x4362e58abe8127 0x184c0ad8171011d 0x56e05983c6811f 0x140428385ad0c11) (w 0xa6e498821682e3 0x1f5a14ec0ed0429 0x7fc1da408f811e 0xc4c05586528637))))) (q (q (q (q (w 0x64c0cb84908c27 0x141c2e68b009097 0x79c48f49978a06 0x194c35e4a8b83ca) (w 0x2c5615c8a449603 0x12a58ec12102dd 0x2d44b14b859746 0x100c2fd496385c6)) (q (w 0x1a3c3774b878bb6 0x2f1629988c69747 0x168c28581230989 0x2f4e2ec85fc979f) (w 0x2f561bf844108dd 0x2f5e287850d118d 0x24da01fc03f05ed 0x24de28185070b9e))) (q (q (w 0x80a5f4c3ff08dd 0x100c5474bed83ca 0x193c3704bef8572 0x494160849297e3) (w 0x514171899c97e7 0x2fde11988c097eb 0x192a5fcc0e507e5 0x86c5fdc6890282)) (q (w 0x2ffe0a189f297fb 0x30062ed83e70bf5 0x300e2ee824b0bf9 0x1a220b8c42902e1) (w 0x18f449b4c058a6e 0x156c0c88554926f 0x302619b8554980f 0x219a605c1e50481)))) (q (q (q (w 0x1a1433e4c0d8892 0x17ec1968554981f 0xd441814c118a22 0x303c0a64c13869a) (w 0x141c2e78a1c981f 0xe545b44a1d8a06 0x1f5a60bc597182b 0x10b43fd4c198452)) (q (w 0x20043d04c1b8c7e 0xa5414f4c1d9832 0x1cac0508c1d048e 0x208411287bd1836) (w 0x61c0c2863f02e2 0x1e8430a808f0a02 0x259443141719832 0x5c611287bd02e2))) (q (q (w 0x1f5c0b883d71061 0x9cc4424171907e 0x21540a18b36852b 0x140c283829512f2) (w 0x1ef40f1863d0b76 0x1e843eb8bc9126e 0x5c4433883f1832 0x265c31e87d68a03)) (q (w 0x5c443385011062 0xae43e34171907e 0x255c2b684b08a03 0x1ff45f3472b8a5e) (w 0x1f5c60c87a110ce 0x1f5c2318a1c907f 0xeec23383250642 0x256a190c83f02e2))))))))) (q (q (q (q (q (q (q (q (w 0x60409c82131656 0x215428281870eba 0x27cc44082190286 0x5c42dd84430166) (w 0xc960598ac68303 0x1e0a231c0b50c95 0x20fc19087bd0302 0xc8605989f28303)) (q (w 0x6060c0822d0fad 0x12c23aec14b12c5 0x80a41fc1b10372 0x1f5a49bc8f502be) (w 0x3ac5fe4979844a 0x13dc04d827504f6 0x265e0f185bd0fe6 0x265c410c3d31041))) (q (q (w 0x1e843c181811062 0xdfc1ec880e932f 0x5c44cb847510be 0x47411481811062) (w 0x78c40082030242 0x1ef411487a10b3a 0x8b43c187d712f2 0x247442f49978fae)) (q (w 0x21542e884c105a6 0x141428181390286 0x2b1e0c0883102e2 0xbb4407894910bd) (w 0x5842e884c105a6 0x2f74101813910aa 0x140c2de81e311ea 0x60441881710a0a)))) (q (q (q (w 0x265c3eb8be70b3a 0x8b460c87a10f06 0x158448449498fae 0x193a2b0c1230572) (w 0x18ec34e886704fa 0x218e27b886304b2 0x219e0c083d91061 0x74c4cbc1970ab9)) (q (w 0xdfc237840d10c6 0x9cc14f823310be 0x5c44a48247011e 0x102c5e6408f8fae) (w 0x11ba047c171011e 0xb4c4ec83ad0602 0x5842e884c1116a 0x2f7409c8ac710aa))) (q (q (w 0x219c407808f11ea 0x1fcc28284f70a06 0x1ef42de81811062 0x1e842ce817112f2) (w 0x20c43c188211832 0x23e3eb822d0302 0x289a180c2b9114d 0x60441885030a0e)) (q (w 0x13de606808f086e 0x3032281c08f02e2 0x141621b8171143a 0x174414c84491531) (w 0x20c41398bdd10aa 0x16f404784370302 0x1e843c1850302e2 0x1f5c28287bd1832))))) (q (q (q (q (w 0xa661138181811e 0x61c0c2829309ed 0x8b414c808f02e2 0x28c325408f8302) (w 0x2f245e8808e82e3 0xd4c2ad408f8fae 0xcc01d816c8303 0xd342ad418585ce)) (q (w 0x940b7418786ae 0x61459481808533 0xf1401c86530d7a 0x6061ca85bb1302) (w 0x157227bc0b50ca5 0xeba281c9c70a22 0x1502282c2bf14ca 0x57c4b0899d06a6))) (q (q (w 0x1b943778a370e9e 0xb143b945079492 0xfa42bc47738d6e 0xf141a988b28f07) (w 0x1b4c20f47a188a2 0xc3c20f47bd8d36 0x1f5e59483c4861f 0x1fce2cd84031511)) (q (w 0x1af41898bef05cd 0x208615f83ae901f 0x12fc5b384fb1755 0x98c58b44bf8286) (w 0x5bc0d4814e9063 0xd44345485582d6 0x218e01d816a90bf 0x1882433c4430ef5)))) (q (q (q (w 0x17f2453c6110bae 0x1a0c42a49498bba 0x26762aa885c92f3 0x226a4ecc1c9053d) (w 0x1f6c3ee85b304da 0x28763e887190f9e 0x5aa2f2c5e50af1 0x19e40a18bdf16de)) (q (w 0x5b251bc651141a 0x285a532c16b16de 0x285e2ae81cd1486 0x2a2600f82fd1569) (w 0x1a8254cc9571419 0x63c350c25902f2 0x1a1e3288686958f 0x11442ec8c150625))) (q (q (w 0x2c5e2cd844b8896 0xd5c33e84af10a9 0x5bc0d488c70d0a 0x5cc12c44af82d6) (w 0x2f2611187a89657 0x1bda5e6c78d1592 0x12b40a74bd1844a 0x25e43624be782d2)) (q (w 0x1e324bcc16b0956 0x940b54bc99792 0x2a2416d8143156a 0xaec16a8baa97df) (w 0xe260ea838897fb 0x1552606c2290f45 0x1e2a60ac1d30a42 0x30761148c19844a)))))) (q (q (q (q (q (w 0x12044c44c1f9592 0x307c5e6498989da 0x308e11487d49843 0x4fc4634c258f3e) (w 0x8e42bc4c2785c2 0xa6600f82989853 0x2134408898910ad 0x1f7e2f387de9313)) (q (w 0xf3452e850914f9 0x101420b8baa94fb 0x30542ad4c2b813e 0x6c53a4c1586a6) (w 0x6c010816e94eb 0x13fc27e8578985b 0x30c60fb8c20985f 0x30ce1a583530aa9))) (q (q (w 0x166c1d782fd1171 0x30d61ca85bb078a 0x1a2261bc2b50625 0x63c1004c398396) (w 0x17845024c3b823a 0x30ec5178688940b 0xd4c2ef8312987b 0x2a2261fc5670c4a)) (q (w 0x8040b785751096 0xa04344811d040e 0xcc45028c3d187e 0x192c2cd83b10766) (w 0x16ec1e280390ca6 0x30f65848981072a 0x260405585bb14be 0x2ff413b88d29883)))) (q (q (q (w 0x48c08e8ab5094a 0xe40f180ad116a 0xcc44c085bb078a 0xe542cd83b10766) (w 0x19fc4ab885491a7 0x63c0d486890fb2 0x5bc0b5857103ca 0x7c45a82070402)) (q (w 0x166c1d98c410242 0x26041ca83c50072 0x1f62621c5bb14be 0x1a2414085670a6e) (w 0x65c12c4c45823a 0x24c2623c4950f8e 0x96434482030502 0x74c3ec4c498d3e))) (q (q (w 0x2f9e0b98be71897 0xcdc19685550fb1 0x31245f38b83083e 0xe42cd8a05188a) (w 0x17bc4c08395078a 0x2f9e05085bb14be 0x31146248c4b02dd 0x166c5f38c35140a)) (q (w 0x2842dd8a5f0bde 0x19f456286d50c96 0xf1401c809b0c92 0x28c4c083950b76) (w 0x2d725f3cb091886 0xae415a8bfd176e 0x5ba5aec09b072a 0x83411746c78d8e))))) (q (q (q (q (w 0x2f9e6108be71862 0x65c28f4c1f983e 0x30c609187910402 0x22d4469c12111a5) (w 0x311611287be9887 0x312e4c080ab1879 0x311433e8957029d 0x7940c781a90d0a)) (q (w 0x8040b7816b0ae2 0x3104090801f040e 0x16ec1e2803914be 0xe542cd83b31302) (w 0x22d461788d29883 0x16ec2cd8c4103c6 0x245a469cb09072a 0x120c1128c4187c2))) (q (q (w 0x1d2c4f587c6989b 0xe542cd8c4d075e 0x282c62249eb8c7e 0xc2c1958333141a) (w 0x16ec2cd8b5d058a 0x2b1435b809b0146 0xa0429b85669417 0x4746228a050d12)) (q (w 0x26c0518a5f0c96 0xe542dd83c50072 0xb6c42a4b5d9302 0xc2c54c4c4d85fa) (w 0x15c462682c5188a 0x297c4f586b71416 0x26c05186490cfa 0x16ec1e28039158a)))) (q (q (q (w 0x107a4f5c981072a 0x12b44cc8b83066e 0x5cc0e98169029e 0xebc6228a051892) (w 0x166c52f8b5d13d6 0x1b5432580a10bde 0x28c324867d158a 0xe542dd83c50072)) (q (w 0x2c24469809b1302 0x266603b8b8491a7 0x2b4a4f5c2b91499 0x4742524a0b84ee) (w 0x2b2446944a583c6 0x30f2469cc1f17ce 0x48c160820703ce 0x29362cd83950766))) (q (q (w 0x129254cc2250f69 0x2b2454c44a58246 0x2182469cbe711a6 0x9625aec4fb1166) (w 0x12b461388b3080a 0x193c33f869d10aa 0x7940d48c3b0d12 0x81c100816b02de)) (q (w 0xf1401c8121003e 0xecc19889810b76 0x2e0e1ca859b0762 0x16ec5ae8b091896) (w 0x1b0c20183f297cf 0x22cc5b480f506a6 0x1f6c07ac5d912ee 0x26c3258b5d0b36))))))) (q (q (q (q (q (q (w 0x2da658480390146 0x3d460fc2250f81 0x28c04d864b16d2 0xe4584859b17ce) (w 0x2d744c08395078a 0x9f434440f58b76 0x3d25aec97704a2 0x3d64698c211592)) (q (w 0x1a24613867f10a9 0x3ac23a48d382d6 0x26aa5b4cc3f0696 0x18925f3c87112ea) (w 0x962624c5e10466 0x297c625ca0f0d46 0x2d62627cc490816 0x8146248c4f05aa))) (q (q (w 0x48408e8c3d03ce 0xecc48283c51612 0xec42058a4d0812 0x16ec2cd8a5f072a) (w 0x79c5c18c3c949b 0x297c5848a4d040e 0x283a526c5bb0b36 0x2d6652f840916d2)) (q (w 0x11bc075832b187d 0x2b145ac83af08e6 0xe452f8b09149a 0xe542dd859b078a) (w 0x63c0b44a4d9302 0x28325acc21304b2 0xd4c29f840917aa 0x23d42b38c3f0276)))) (q (q (q (w 0x80c5ae8b5917ba 0x1bbc34f8a0b094a 0x310c0518ac50c96 0x241452681e3015a) (w 0xe452f8b091842 0xe542dd859b078a 0x210207ac0f51302 0x1d8439688f71136)) (q (w 0x23c42685ab10d6 0x5b40da85588a7f 0x8943ed4559839a 0x14fc5acc7c1149b) (w 0x79434481a70ab2 0x101420185790a42 0x2ff417d810f07d2 0x2a2455a86e505b6))) (q (q (w 0x474329864b0ca2 0x2c241ca81210246 0x60229fc33107f6 0x7342028169184e) (w 0x17e428f868904b2 0x313455a87911096 0x1924372869f0cfa 0xecc19886530c96)) (q (w 0x16ec1e280390762 0x15d41008981072a 0x15662cd820703ca 0x1a74202840304b1) (w 0x30ec0d4864f11a6 0x156400f816b02de 0x14fc103820103ca 0xec41d983311612))))) (q (q (q (q (w 0x16ec1e280390b36 0xb12202c981072a 0x1b4c34586b305aa 0x14fe198841f0da2) (w 0xb6c2acc6bf021d 0xb8423f469d85aa 0x1a7416289ab0d5e 0xcc429f85f50af2)) (q (w 0x12c1c380768d67 0x1792369c16d0aae 0x179616a869d0d7e 0x10125aec10f0af1) (w 0x1f52202c9810156 0x10145b4c7bb044a 0x87a202c0f51842 0x99c3d4421f8b9e))) (q (q (w 0x8943e14b838e2e 0x1d0261fc7dd187b 0x173c49d8ab90516 0x1d041474ab9811e) (w 0x1a22621c08f0516 0x1482627c1d3039a 0x100c3614c51866e 0x310c10f4c53882a)) (q (w 0x7460e88c3898ab 0x1f42585cb0b0f9d 0x315e3db8c39844a 0x30d262cc1091731) (w 0x1ed261ac21f0516 0x78461a4c419882 0x4e40b7859b0406 0x2e140b54c3582d2)))) (q (q (q (w 0x192c34481d10352 0x92c5f64c5b9612 0x8e4520814e97db 0x2e1442a4a4182ee) (w 0x317e60e8bc898bb 0x31862ee824d0c05 0x3162187c30b061d 0x8f41968309008e)) (q (w 0x1b6411f841f02ee 0x402631c6d507d2 0x402632c1b10366 0x31940b481ad0356) (w 0x319c1418b9898cf 0x2e641f580be9733 0x7f442a80470212 0x314c631857903ca))) (q (q (w 0xf1416a82db176e 0x198c3538ac5072a 0x19f4325866f0cd6 0x2da458480a30c92) (w 0x6f2631c3ad0142 0x2e1402a86d301d6 0x2c24324865902da 0x6ac084810098d3)) (q (w 0x31a40d6c1d1035a 0x197c026866f0d12 0x762634cb090c96 0x1552635c38700e6) (w 0x1b4c0b38c6b0712 0x5dc05e824101d6 0x15e425584a918d2 0x148402683e907d6)))))) (q (q (q (q (q (w 0x192c34a865f083e 0xc3c50686490cb2 0x1da05ecb090072 0x2e1402a81bd01d6) (w 0x6b402acb0902da 0x1a2405f85790952 0x19bc33586d9123e 0x1b4e58480390c96)) (q (w 0x38c4ccc99902d9 0x15e412084ab01e6 0x1d2634c0391612 0x16203ac10901d2) (w 0x58403a810100f2 0x31a42b6823f0962 0x2834325866f0cc6 0x1e60bb8b090072))) (q (q (w 0x15e45c284ab02d9 0x3ac07c823d00ee 0x28342ae854100f2 0x1e60bb8b090072) (w 0x8f42a081d518b1 0x5dc2bc84b1047e 0x3ac07182408a83 0x3e4079824098d3)) (q (w 0x15540ec8c6900e6 0x59c2a0856d0952 0x1b4c0bb807902be 0xce419b832d00e7) (w 0x7f40ff80bd061a 0x1bbc37286cf023a 0x192c34a866f0cc6 0xe436a830f141a)))) (q (q (q (w 0x5a203cc0891612 0x2f6584891f18b6 0x3ce2ad851b0331 0x3ca034c06d00d2) (w 0x1a4080806100ca 0x5bc0b48b85095a 0x4245cc40619612 0xa0c030806583a2)) (q (w 0x7940fd80bd02e6 0x192c33786630d4e 0x1865848a0d16d2 0x18c0e882330201) (w 0x12ac5c2816900d6 0x184101857912f2 0x192c20f83e907d6 0x2c241878a0d16d2))) (q (q (w 0x2f4032819880c3 0x1a9c0f281fb017e 0x192c337866b0cc6 0x5a2032cb691612) (w 0x1b640c785790956 0x18c080406984b2 0x2e140b4806380d6 0x8dc2bc89790956)) (q (w 0x1a4079c2390466 0xce419b80650406 0x283403c8061061a 0x1a7c37286d5061e) (w 0x2c2401c80890c96 0x1d4632406196d2 0x19bc02a816100eb 0x296202acb090c96))))) (q (q (q (q (w 0x1540e881ab0212 0x15e42ee80bf0d12 0x197c08e81fd009a 0x224325866f0cd6) (w 0x4e44c440559612 0xb4c0e881690302 0x2e1461f8b690c96 0xe4324867d10aa)) (q (w 0x26041ca85bb078a 0x43c02a8bed1612 0x314c1a5835305c2 0x318c03084150806) (w 0x28c328864b158a 0x2da401c8b090112 0xe542dd859b078a 0x5b202ac0a11302))) (q (q (w 0x178c34481ad00ea 0x7f4026857907e2 0xad46268bfd023a 0xe5417e82fb176e) (w 0x192c337865f0142 0xe405186490cfa 0x1ca030cb090112 0x4740fe81ff0c0a)) (q (w 0x1a5433786630dde 0x2c2401c8a0d0c96 0x94403440738112 0x2c24325869f017a) (w 0x1cc032820301e6 0xcac1998335141a 0x18455a830b061a 0x28c5628055075e)))) (q (q (q (w 0x2da458480890072 0xe542dd859b078a 0x316202ac0a11302 0x11c1f581770466) (w 0x215452d841f188e 0xae4488850118a6 0x2c241ca82d505b6 0x48c34f866f0cc6)) (q (w 0x28342fc830e80c3 0xeb43a58a450f8e 0x2b1436a80a30142 0x30d4595814e80cb) (w 0x2e1462081d102d2 0x48c241869f10aa 0x18403283af187e 0x1b54324867d16d2))) (q (q (w 0x284051864b158a 0xf1401c80f500aa 0x2c2420289810112 0x1a62cd83950b76) (w 0x65c0c88c351881 0x48c241874f017a 0x18403283af187e 0x1b54324867d16d2)) (q (w 0x284051864b158a 0xf1401c80f500aa 0x2c2420289810112 0x1ce2cd83950b76) (w 0x30d40fd85f30af1 0x270462081d1090a 0x1cc42a8069170a 0xebc61f81230906)))))))) (q (q (q (q (q (q (q (w 0x19f45b4806100ca 0x192c56286d50c92 0x3d402a80a10146 0x260404483c50072) (w 0xe542dd8b09080a 0x18c5c240658b36 0x8cc11b88fb02d6 0x1940f282031482)) (q (w 0x2da402a812300c2 0x192c32486d50cfa 0x2c2405080a3158a 0xe4202808901ea) (w 0xe542dd859b078a 0x2c244cc40559302 0x18e2aa81d880c3 0x15602a8c1d1799))) (q (q (w 0xcc45fe810f0f05 0x22d41d883b30246 0x16ec1ca81e3185e 0xc22032c2db0b36) (w 0x1ce47a806982c2 0x1d60b4813b0d11 0x2ad203cc1b70379 0x3ce1d883b30662)) (q (w 0x3e61f482390db1 0x60605181211169 0x1b64196823d00e5 0x1b541d683e9083e) (w 0x6ac0b640738142 0x178c085813b11ea 0xebc17e82b50626 0x78c1ca811d00e6)))) (q (q (q (w 0xbf40b7407385aa 0x3e412c83af031e 0xe5403982030472 0xeba039c0a103c6) (w 0x1cc62985db186e 0x78c6178bb70af2 0x1ce16a869f072a 0x1a220ccc3330c09)) (q (w 0x227442141ad8356 0x15e20dbc8450f32 0x1e7a0dec217047a 0x8ec06c423794c2) (w 0x7440f48b39042e 0x28dc0a18b8500d6 0x2ad41858335141a 0x366584864b075a))) (q (q (w 0x85c196c5710bf5 0x15656480548673 0x21821f5c2250f75 0x1ca43ea88490fbe) (w 0x2d1c1d743f190ca 0x17946148204880b 0xe5434e8bfd03ce 0x1f540f183ea8953)) (q (w 0x12a41d943eb985e 0xff42048a0f158a 0xfac20282d5072a 0xf1401c8b090b36) (w 0xfae1ca89810b76 0x166c1f5840b0809 0xfae1ca85bb078a 0x101655a8a891639))))) (q (q (q (q (w 0x30bc2bc8be7021d 0x47435182590472 0x81410386b70d6a 0x8e600181e7058a) (w 0x1f543dd828b043d 0x4e40d488d310ca 0x81c0b581e103ca 0x101409081811876)) (q (w 0xeb411c8ab51512 0xe44828b090b36 0x26041ca85bb078a 0x87e20483fd07d6) (w 0x2fc0b48c67029d 0x40211cc1e503fa 0x15e436c823f047a 0x5dc5d442398472))) (q (q (w 0x5b40b7814f03fa 0x8e40758105170a 0x19f4325866b000e 0x2cc58480890c92) (w 0x21c41a98355021e 0xf1401c80890ca2 0x317211ccb090b76 0x192c0f281fd03a2)) (q (w 0x74658486490cfa 0x404628810500c5 0x8fc11e817502ee 0x1b940e885790db2) (w 0x1944087864b0d2a 0x24da031cb090112 0x15e436c80f9047a 0x8e4087806303c6)))) (q (q (q (w 0x21c41a5835306aa 0x2b1432883f1141e 0x87c1d980890146 0x2c242cd83fb07fa) (w 0x16ec1e28039120a 0x18e1f58981072a 0x28c55a832b08dd 0x18c1d883af0112)) (q (w 0xf1401c8b090b36 0xfac4c083950b76 0x1dca031c0f500aa 0x28c562834b0656) (w 0xec41d78a2108de 0xe41f580630816 0x16ec2cd8981078a 0x15407a8b09072a))) (q (q (w 0x2df461840639842 0x1af437288fb1652 0x194405e868d18b6 0x65c0f381e50ca6) (w 0x102420582c10572 0xecc3c882070402 0x48c51d8b090762 0x2cc42a40f98b36)) (q (w 0x147c2ad81d5170a 0xd2c1a982d5032e 0x283c3a58a450f8e 0x2b143728409075a) (w 0x26c58486490cfa 0x260401c80f90146 0x28ec1ca85bb078a 0x2152080c1230b36)))))) (q (q (q (q (q (w 0x1efa0e8c16f0a0e 0x80c0f0886b18aa 0x23ec0c581970272 0x2ca4037874f1742) (w 0x7445c2810508e2 0x19f437286bd0246 0x2cc58480390c92 0x26c5848ac501ea)) (q (w 0x260401c80f90146 0xafc48885bb078a 0xe5402a8101075e 0x1d3a037c0630b36) (w 0xe145948b850d8e 0x404488806f08de 0x1af404d80a30246 0x18c07c8ac50dca))) (q (q (w 0xf1401c8b0900aa 0x1be4c083950b76 0x2f4189824b0fe5 0x11bc28c834b1652) (w 0x102c3a989c11222 0x2b1404d86bd00de 0xf1401c80f90146 0x166c09189811476)) (q (w 0x15458483950b76 0x2d343d3405580c6 0x15602a8c2080c7 0x2ff2037c2dd0951) (w 0x2b1207ac2b505ba 0x3d418983cb0162 0x113404d8395056a 0xcc43140f988a6)))) (q (q (q (w 0x2b14080c0b10796 0xe54229844d0626 0x1f6210fc2bf03a3 0xa45834239988a) (w 0x173c1458a008053 0x8fe3db87d1047b 0x194c03780b10795 0x81409081e71356)) (q (w 0xd5618983950402 0x179c11f85ab0c19 0x5a40fc857887d7 0x155c29981b5021e) (w 0x1a3c3648767039a 0x1ef434d8249049e 0x114c4d983550626 0x21121aac331072a))) (q (q (w 0xfb41aa43f18c7e 0x2c241ca83b10766 0x2c2c5c5435596d2 0x173c4e4828b1886) (w 0x10b43da44058bce 0x10145c1871707d6 0x26ac19488bb07d7 0x16ac229844d01f2)) (q (w 0x28c05084371612 0x18ec31c87ce880b 0x11c41f887dc88e3 0xca41f58c3e87e3) (w 0x114c22683af0f7a 0x315c2d583f1080a 0x2da41aa80a116b2 0x110c21b8b09072a))))) (q (q (q (q (w 0x8e402a85bb0b36 0x474127820086ab 0x15422a835487d7 0x1cfc0f3865286ab) (w 0xecc3c882070582 0xe5422981230762 0x28ec10f44059612 0x404584859b080a)) (q (w 0x87e2dd83950246 0x296c1f38bbb083d 0x192c36a821f075e 0x284051809b158a) (w 0x48c51d8101080a 0xe542dd859b06aa 0x191210fc0551612 0x14fc36883cb015a))) (q (q (w 0x2521aac331083e 0x12d408744a9815a 0xc4c09d857906ae 0x129408586c900ca) (w 0x1c32880f30ca6 0x60412480cb0952 0xfb446c85bb185e 0xecc19881e3040a)) (q (w 0x4741ca859b0762 0x2b41e54007916a 0x2eec4d5864b00de 0x1c1aa843f0882) (w 0xec41d983ed0662 0x166c2dd8c2f0302 0x1e1ca81e311b2 0x86c032c1431419)))) (q (q (q (w 0x2cc22980f90796 0x1be04d81e3072a 0x2c241ca81e3185e 0x86c039806481e7) (w 0x78c1ca80b30796 0x19604d864b158a 0x8640a1861b1501 0x115403240738436)) (q (w 0x16ec07983af061e 0x2b1436a80a10b36 0x23640c08055000e 0x2c2410f839503c6) (w 0x107a003c0550886 0xeba032ca5b07ce 0x48c1ca806501e6 0x2c2456286d50142))) (q (q (w 0x2eec507882080cb 0x2b143258065087e 0x1c09188b50136 0x78c0c08c2f11b2) (w 0xe542dd859b043e 0xc4a003c0551612 0x194c5b4806588a6 0xc1a079cb0903ce)) (q (w 0x1b1416284b502c2 0x114c309421f8d6e 0x30bc10286b30796 0x102c4ac85bb01e6) (w 0xecc1f683b1082a 0x3ce2cd83951612 0x5b40e681cb0715 0x10c366813d060e))))))) (q (q (q (q (q (q (w 0x26ac34c88c705ba 0xc3e2f78a10827b 0x1ac43718c4f1681 0xc1c0b682c50d6a) (w 0xd341e5802f006e 0x7e4187813d06a2 0x474584857103ca 0x43a0fcc5bb0202)) (q (w 0xc1c25a82c50d6a 0xd341ab802f006e 0x1acc09e85790796 0x30bc102824b0bea) (w 0x3cc080811d03f2 0x105420589590b76 0x2c241d983ed0762 0x12ba079c59b072a))) (q (q (w 0x9440d48b6911a6 0x5ac0b7857503ca 0x48400f82070402 0xfb420a80f30002) (w 0x16ec2cd83b10766 0x742079c3951612 0xeb430184f90666 0x2c240fe81fb0ae2)) (q (w 0x105458481d0827b 0x4f41d78a110353 0x16ec2cd81fd03f6 0x4f607983950bde) (w 0xe546178b0901f1 0x173c145863083f3 0x7f60ff860483f7 0xf2c0d980ed00ed)))) (q (q (q (w 0x215417381690096 0x94434680bd18b6 0x16ec0fe82030496 0x19f432286570ca2) (w 0xccc19a8b090c92 0x7e4162830b0656 0x2c2456286b70d7a 0x4f4617809b0146)) (q (w 0xeb42cd85bb072a 0x3e44d540bd81e6 0x147430240f98146 0x1b8c2bc85dd189e) (w 0x1abc35a86b108fe 0xc1c0b684b5058a 0xd5c1e5802f006e 0x2c2407c8351069a))) (q (q (w 0x4741d68c2f0146 0x6641ca810103fe 0x2f408081ff0fe6 0x16ec1ca813d075a) (w 0x15400380f30b36 0x2c245628064817b 0xb74021830480cb 0x6ac08480fe81f3)) (q (w 0x177446380bf0396 0xd40b681110af2 0xf2c019803b05c6 0xc4c338866d0162) (w 0x2c246298c2f1612 0x166c2dd8395185e 0x114c20a83e70816 0x10540d4811d00ca))))) (q (q (q (q (w 0x30bc05e83af07ce 0x166c079809b027a 0x1c4ac80550b76 0x7442024035872a) (w 0x48c3d68a3b0202 0xe542dd859b006a 0xd600380551612 0xd341ab8653043d)) (q (w 0x15e41e58613015a 0x102c20a85f50d66 0xecc45a83ed040a 0x30bc0c089590762) (w 0x78c46c859b0b76 0x50c25a4065872a 0x2fe2298c52817b 0x192c2cd85bb185e))) (q (q (w 0x78c46c80650136 0x3ce0c08b09072a 0x194079806f075d 0x60400380551612) (w 0x23642cd85bb185e 0x19601a839503c6 0x4ec47d81ab11e9 0x92c12886510d1a)) (q (w 0x48c45a82030136 0x60461788d900ca 0x166c003803503c6 0x1e58483950b76) (w 0x2ac04a403598be 0x14bc5ae40658172 0x1ad433c406f8c2e 0xdc1838a65058a)))) (q (q (q (w 0xd441a683cb005e 0xdc1e540b98002 0x19e416e804314ca 0x405c86bf1356) (w 0xf2c17181848173 0x40407c80b116de 0x1ae404c809f1856 0x1afc34c87bd0cf2)) (q (w 0x2eaa079c3ad072a 0x4f622684530172 0x1920ccc0991855 0xb9a032c13d03d6) (w 0x1ae400182bb17de 0x2e43de869900ca 0x115422983cb046e 0xfec1f685bb0166))) (q (q (w 0x166c1d883b30662 0x151c5664003872a 0x277a032c25f0b96 0x1943e941a9815a) (w 0x16bc44e889b0e82 0x77c0d44065811e 0x8441e541cb83d6 0xaec00f816b05ce)) (q (w 0x72c2bc8653004a 0x72e2288395021e 0x194c012801f02d5 0x2c2400141d196ce) (w 0x8c07a8a0c8007 0x1e4c04c80f483bf 0x99c0fcc3e10e2a 0x7e20fec79f0c1a)))))) (q (q (q (q (q (w 0x7e63cf81fd085a 0x183420b82670e29 0x7e41d783fb01e6 0x1e9c3c685ab0bce) (w 0xe543cc879f0f36 0x1f720fcc3f11612 0x9d42f241fd8452 0x4f44d5808d0352)) (q (w 0xf2c226845308aa 0x22e2108c0230166 0x8a43e7421f8452 0x84415a821e846f) (w 0x2cc1e581f91612 0x11342cd85bb072a 0x846001845508a6 0x3cc44e84171439))) (q (q (w 0x308c10883af07f6 0x2c242cd81f903fa 0x113422984550006 0xe542dd80b30796) (w 0x1e9411487da81e7 0x2992079c0f303f3 0x8460a081fd8066 0x2d40a081fd0795)) (q (w 0x4d20fec6750c92 0x3cc01a421f8a4a 0xc2e02a800705c7 0x622143c08f050d) (w 0x23c47b4189811e 0x9a60478268861f 0xa3a1aac08f11d1 0x23c4d1428f811e)))) (q (q (q (w 0x97e047825e86af 0x2332005c08f0015 0x23c4e5438b811e 0x460478010880b) (w 0x90a00ac08f0029 0x23c5e04243811e 0x23e047891a882f 0x6140f48677189d)) (q (w 0x3d435c88d90422 0x8c1ca81fd03be 0x5742f7830a81eb 0x6f60f481bc83bf) (w 0x7f65b38a750149 0x57402a844303bd 0x4b60ca812c83bf 0x8460ae844300a9))) (q (q (w 0x32606480cd01fd 0x1572185c15d0069 0x107e2aa8543039a 0x156a257c12d02d1) (w 0x141e3ec850183a6 0x1a3428385011819 0xbec5b5813b04ea 0x26ac3768b670352)) (q (w 0x8c58489b3027a 0x1c226845308aa 0x2cc1e5815d00aa 0x141e1ca85bb0616) (w 0x16cc24084ed06a9 0x1e343e887d30f92 0x141c19482b50452 0x1c0ef82b3184a))))) (w 0x51d82ba 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,168797335985209355352089722337923185319956),(3,6198574430962116370473),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(20,98967322140813),(21,125357748953229),(26,6198574430962116378665),(30,13825794191),(31,1035941177416278159),(32,9076870068535266394247),(39,990895282651799685),(42,6198574434810541547561),(48,1159747652645032722915952963726920701702094852),(49,626468994619196368347133362228),(50,77078356066365883635114086),(52,31435023117832311015792677),(55,67128589945346827633368782166284714034),(57,555361926703016223458371766580423472521238),(58,8032096677768601368518669711515684),(60,292187097019033137788999819302),(64,7674638263315883761806),(71,1040433780048076967),(73,4353854987594686193683),(92,88307766529106026994795783247203660556241236153147399),(94,35667370430758767548620841),(95,980486293957021771605970952258),(96,9224371956933029240979),(100,2287671000661649170446),(108,48547708060840167797930802740583880017703515356468874373253611524),(110,990911775326224524),(121,20605143552882001385753139933828513833),(122,397705704167836127129531744765131766535505952526042251368130542739474),(124,3837314620635906121735),(128,35667148993257142550298631),(133,10779756650938334606390874889960962898313741484036),(134,9408979019154983493822),(135,222108194734179),(136,218259904036963),(139,42041825443638678169279933591151755396),(149,10773348923201055662084),(150,10773389486384832880644),(154,810742502202318980),(155,1026915284316102788),(158,88307766529106026994734923637178665693809173510373380),(166,10847144907794660253702),(167,10847144912193109417990),(173,51682885550135),(184,119989023840511190087385094),(188,1806001728584532012),(192,382836208453361669),(194,807168341448865030987638505513),(195,508963938873499696),(196,102266259734690),(204,262471398990104467994314973190),(208,9445872501803636400285),(212,531472588946726931),(214,14610298722576975142956),(219,67707963335075671623598132),(222,35667591764654508688728102),(225,131407076245678),(229,1378493485689825826237850244232732987403485264435929477735958926663686),(232,67959174866354879753200827082698178566),(239,9334520930639700205609),(247,15089697890763104739346),(252,16912449588),(253,9445881521098123124919),(254,45860759436430652849603142550104014869),(256,32988905898004),(260,426024),(264,468427693399646249),(266,34088551759894),(270,531454996156563478),(271,76473302878739515617616004),(277,3624304680),(283,15033868384),(284,917558),(286,1148557008100139191),(287,9408979013656820613174),(289,633901773896676362166604251298),(290,67624126308374),(303,1139514621721690274),(308,851279847053607069),(323,1148524020670759074),(327,1148522920622260386),(330,105009199374389),(332,468412297619251205),(333,4686004471159463534630),(334,427876053151957025),(336,80273342496835),(341,887298196832829572),(342,896305396087570564),(343,950348591616016516),(344,124804368744580),(347,4169432590550513066057),(353,11953868506667541897220),(354,11953940561512800755716),(355,11953940565911115702276),(359,954875284611965060),(360,1026932878649892996),(369,27916303187795840997164732584726790185),(370,12027664488512367419398),(371,12027736546106405347334),(372,12027736550504854511622),(373,74357719601440902302261449),(375,77077581330140232613699719),(378,963883583378350214),(379,1035941177416278150),(384,35062686146501874832449572),(389,468422195707035689),(391,1139514621251829917),(393,15053020595190753755202),(395,923326993851793540),(397,3394583752918373408805),(398,932334193106534532),(400,51682885427238),(401,986377388634980484),(402,53332153114679),(403,119860593524899),(406,563013732344234035),(412,309520677413154764727502954534),(415,1153060606586691772),(417,564567156693471051244407005341),(426,76171329691790631067287748),(427,1139516821281816738),(429,572019280922140745),(434,40878466961410820634091620507504132230),(452,6815169430293048153002001983479849),(453,633901773675207329297907171490),(474,50583239688212),(475,563003286044188752),(483,51682885550102),(486,1153060608667254972),(497,1491011),(501,238715522013962260),(502,522469789684899860),(504,141304223744096),(508,69826907922487),(514,869296994543485073),(523,631424986976139917556459077794),(526,2150173130585465956269840052797468),(527,7423673909982550660257605707481129),(549,8275537592843072004576358370549826),(558,9445881514501254799550),(561,119989097627488584571437060),(568,141304359002208),(572,20771479616327491572077834781940203566),(575,213861857525859),(588,77380587606841781669765277),(591,1062977070777794724),(594,172881056005563541084963187352185109266436),(596,26297162090371741957390355),(599,5922733506630612869701197491388420),(605,1071984270166769830),(607,1315884179831807271071589527514254725945016324),(610,4280153591239049781284),(615,4353940564784773193801),(635,123615875086332472095555588),(640,4169459613797343141929),(641,4612194982365590298672),(642,35062686146509021792321613),(643,17614380567318909459523792451498483733),(653,13429788193594314358860),(654,3671373660620421846679318822199317),(655,13429788193594314162220),(656,13429788191944442740780),(660,130307430383788),(661,138554371571884),(669,314470321470415540720478142508),(673,13503584176538181550126),(677,864795044452089884),(684,262474119626695511910847709250),(688,3726625148993387438100),(689,1148539965468762310),(691,69826371108926),(702,463922444504735766),(704,1153060607593439420),(706,572025879535558743),(763,309520677154868823049275588645),(775,69827377766455),(785,572022031244574779),(787,74357719596934553157623974),(788,463926292258414633),(793,1153061708313116862),(794,9298185943824139460677),(802,1751936540138848260),(803,4280081520999218257940),(804,1769950938648330244),(805,1787965337157812228),(806,4612100396326377136148),(807,1751958533056086060),(808,1823994134176776196),(809,1842008532686258180),(810,3984965149814021595204),(813,3252489),(814,3350793),(816,3350797),(818,3350799),(820,3252501),(824,3350817),(826,3219749),(827,3252517),(829,3350821),(831,3252519),(833,3350823),(834,1769972931565568044),(835,163425616602537183589726994436),(836,1783483730447679532),(837,14352044320389790793794),(838,1819512527466643500),(839,1842030525603495980),(840,33853833920188962826453008),(843,3350833),(844,14499618272979467206722),(846,2150183035919168982243682177048642),(848,37480611392548597035008028),(849,3350845),(853,3350847),(854,80273342496875),(856,3252549),(858,3318085),(861,3252551),(863,14942340130748496445506),(864,756685010740740136),(865,14610298737421724516418),(866,224307217989731),(875,1026900988382969956),(876,15053110685878018850874),(877,900800198816596040),(878,954843394345042004),(879,105562915258500),(885,1134987379439861884),(888,1143994578694602878),(889,80273342496880),(890,963850593599782998),(891,819735405523927094),(892,1035908187637710950),(893,1008926177124515936),(894,85771571437601),(897,7121280982050014674960),(909,810728206269186100),(917,38387748713329811161595942),(921,1148557008569901229),(923,60480052568102),(925,9335178524913699397813),(930,309519165997544756919897989124),(931,69826371133495),(933,3984965149812410720297),(935,59380540940324),(942,4353900032387388465159),(943,572025878662783005),(945,382843355748802580),(947,307042076661112988414421516332),(968,3984965149811403989012),(976,4686036009552672604239),(981,9335178530960543547549),(982,563007134804648013),(990,2515281263158786803703400460992540),(995,3837377668281373466665),(1003,6612357715470792687868834457649158),(1008,19275956037725488262696618093675855876),(1010,19275956037725488262696618095085256710),(1012,4612194980714644938793),(1014,531472588946726962),(1015,563017031214735420),(1016,121502545141792),(1017,68725584339004),(1018,77380587633871627382128813),(1020,77380587633871626778149068),(1021,9445872506202152771741),(1022,69824827285557),(1023,69822679752751),(1024,32989040254996),(1031,4549522180959663716974581976554782967875518470),(1048,139100905971740),(1055,4353900032388126728239),(1061,4280113054993776877613),(1066,727940178934492589958258294790),(1071,117571947095157761389420610),(1075,1008898681883779112),(1079,4353895523839958990921),(1080,463924093772251215),(1081,126456051867702),(1082,116011228913830),(1083,572025880072405054),(1084,69827377741879),(1085,572022029701259286),(1086,4612208495363965493316),(1087,69825297276990),(1088,51682885394454),(1089,531458844581601302),(1090,47832917008437),(1091,9445881522748330311893),(1092,50583374045204),(1093,69827377725500),(1094,463926291520200745),(1095,47834460635191),(1096,1482792),(1097,98961684234292),(1098,9408979022452780179644),(1099,13540387581146570522690),(1100,117109263433768),(1102,1148557007965921461),(1103,6443139144),(1104,508967237945262128),(1105,6443155528),(1106,123709420126280),(1107,5132053815797784654234915712122974),(1108,12885590088),(1109,12885344296),(1110,12952453160),(1111,442408),(1112,74357498236005668642955430),(1113,572025880072536158),(1114,30240126828564),(1115,563012082607079492),(1116,12885688392),(1118,9445881522748867313852),(1119,100061195862070),(1120,69827377872958),(1121,30240126607365),(1122,42041906573270440252408935167459459104),(1123,262470492037476332793191841836),(1124,15302557813),(1125,1153060607526084765),(1127,7181090856),(1128,1153060607593250925),(1130,522464290582978580),(1131,572019281996005438),(1132,391858251249369095),(1133,8560320698775009566884),(1134,522463190534496276),(1135,2271904730338006202848682145497134),(1136,887266306565939270),(1137,9445881522749001547998),(1138,262468981064678267941168398340),(1139,463926290647785513),(1141,522450545815232548),(1142,11990861078954968186946),(1143,563007134804353069),(1144,572010484829143110),(1145,76473561146694288360972484),(1146,531458844581601318),(1148,38387896309805347179839569),(1149,3837377660034230853670),(1150,4169419053361002782758),(1151,572010484829167686),(1152,572025879938302044),(1153,8523538487),(1154,436895898602479645),(1155,572024230804963383),(1156,3726683695789549985833),(1157,1026930679088848965),(1158,508960090381426720),(1159,508960090515308561),(1160,454914145604223049),(1161,4280059002999135305748),(1162,8412616116498780954676),(1163,8412616117598292582454),(1164,4612235521359776161861),(1166,4169401049959085973512),(1167,2150190453584585897409895756611588),(1168,77380661420849021262217422),(1169,4612208495363965493268),(1170,4612172464368527114300),(1171,9335097462319832473764),(1172,4612208489316181639228),(1173,4169419070955336572998),(1174,382843355278901268),(1175,463926292795432998),(1176,69825297104947),(1177,4280081520999218651204),(1178,572010484694515741),(1180,887272904441110610),(1181,9445881522749001547966),(1182,4353823453049633685526),(1183,563017031214735452),(1184,4612208482717434028061),(1185,9371909852130196578344),(1186,67707446857794295153434766),(1187,4280027464057848479773),(1188,563013732343971899),(1189,53332622934045),(1190,4612235521361185251373),(1191,554007631661555782),(1192,9003056068993060806820),(1193,4280131071041755045924),(1194,8486403092793753395252),(1195,572024230469492830),(1197,631419243840446821342454792354),(1198,9003074083391569952837),(1199,454910297112084500),(1200,4353927054535982620710),(1201,35667149065317486306836487),(1202,69827377684535),(1203,4538430527368699109446),(1204,564555063856052548669203185684),(1205,633902378470275642222282490038),(1206,9076870067985173766183),(1207,9076838540034976899143),(1208,37783212016546201601605668),(1209,4169432575156343152648),(1210,463922444504809545),(1211,69827377741886),(1213,16913170549),(1214,463918595878494230),(1215,562996688168656916),(1217,572025879736934494),(1218,609138439011874827515152629926),(1219,69824827531286),(1221,8781690634858913120422),(1222,3837283095438514528273),(1223,508966136420106257),(1224,15301681193),(1225,1143993478645424169),(1226,100063075033111),(1227,4169432579004164341805),(1229,990895283188768901),(1230,495455339820154960),(1231,5132053810960900509431155993190494),(1232,1026899886588960809),(1234,105556404936721),(1235,105562780344361),(1236,77380661402821421431185430),(1237,2150183033198643116711202311913476),(1238,982960057972650308992139182084),(1239,13422633001),(1240,69825297047574),(1241,14942340133497879494722),(1242,1035926878865449012),(1243,15302459497),(1244,15302295669),(1245,454896551270432809),(1246,1098999269653364805),(1247,14315051745353585434628),(1248,4612172464368527310884),(1249,4169432588350818648072),(1250,508960089911697440),(1251,68725181653069),(1252,9445881522749001416894),(1254,572022030372397118),(1255,123314603042287727034376258),(1256,936862533759131793),(1257,53332421550112),(1258,53332421115933),(1259,62129588469808),(1260,1153027620231151665),(1261,14905536726140107472942),(1262,1148539965200285894),(1264,302093037177446991626880196658),(1265,1010193228122421060965390368800),(1266,522470889196527684),(1267,572010485097168925),(1268,5963285945831363328468749115490310),(1269,633901768398830479986183807017),(1270,633901773896676366566664143020),(1271,9445872510600199241915),(1272,3837386691973973729321),(1273,423386197419933718),(1274,77380587633871627382005948),(1275,119860593524928),(1276,344406301240456781604946178421155097722960),(1277,454893802491289620),(1278,4353679326865501896711),(1279,1144034165945630846),(1280,9408979023552426025150),(1281,1067415241476603984),(1282,69826907979835),(1283,69826908004411),(1284,62129588469840),(1285,572022030170808375),(1286,252563344724350999821138575364),(1287,123314344747336099095494722),(1289,572025879736918076),(1290,14314948152665208881180),(1291,20771540473460427820853842794208632860),(1292,53331683303456),(1293,17614096554156082120650568836170743836),(1295,1153027620096835647),(1296,68727262240860),(1297,36876591452319023630868535),(1298,563013731270221853),(1299,9408965508355497582782),(1300,35667481111223211684913193),(1301,572024230804594735),(1302,55529833930793),(1303,572022030170726447),(1304,9408979022453853921468),(1305,307042983687519092713074475052),(1306,35062833733974056664997893),(1308,25390246441303524251942918),(1309,522476387627212836),(1310,36876591452319023630884923),(1311,4353679326866038972454),(1312,400191671964971063238813356106268155371526),(1313,563013731270139949),(1315,292185285143143893822542757924),(1316,4353900032388327940143),(1317,4280131071041889673252),(1318,16912932988),(1319,35667149065323536305479753),(1320,35667149065323536439697440),(1321,1067478470777864349),(1322,860252403705200678),(1323,4280131071041889673284),(1325,4280113054993441464356),(1326,9445872497403912167588),(1327,69826908086366),(1329,141295700902000),(1330,722988418703555085364703068164),(1331,9076870067985376272585),(1332,37783211976012153473048612),(1333,38387748641262869798314016),(1334,302093037177397447633133781013),(1335,9445872501804106219677),(1336,3837359659931050491912),(1337,220702222412103702),(1338,468396903785209861),(1339,1026940575633997924),(1340,980486596373007170792585642030),(1341,860257356004376670),(1342,5192923322692562900741225894944836),(1343,522476387627212868),(1345,15053047628335000698926),(1346,12064648055249806393410),(1347,2150187984959095415146879673450502),(1349,2150190453584401461496005454520324),(1350,981902380337037398),(1351,522468140417458244),(1352,122408425186410819356295234),(1353,119688342092277903713206338),(1354,7423673909982550660257605573017646),(1355,4612194982366664065072),(1356,123158255108150),(1357,1108007568553951303),(1358,9297978721614351212598),(1359,1040435979809603750),(1360,37783101295547713162223684),(1361,119860593524848),(1362,563013732344234075),(1363,562982942461566996),(1364,990904630581108881),(1365,906210194015744717419274641447),(1366,4280099517803394138117),(1367,53331616145440),(1368,277331515718200808123054522372),(1369,157909629654286698483545790378371950616637),(1370,247610980104290664207699984388),(1371,53332488675360),(1372,9445881522748464226476),(1373,8744279165676485886020),(1374,125355600715816),(1375,9408979023553499766974),(1376,508960090515644448),(1377,4169450606599229276177),(1378,15089819494550180372486),(1379,37480611392548597236351004),(1380,51682885673015),(1381,51682885648406),(1383,572019282331623472),(1384,1416257952161376861082128031654718503565901868),(1385,572022030170832955),(1386,572019281593180192),(1387,572019281593180189),(1388,53332488675408),(1389,92366023761960),(1390,508960090515800137),(1391,572025878461734974),(1392,1148557007496159389),(1393,572019281391935567),(1394,454914145604149268),(1395,4353895502396998885398),(1396,34088551858198),(1397,34088551882774),(1398,9003056070092773687460),(1399,36876591452319023630835765),(1400,4612208489316181753924),(1401,1107986125593821247),(1402,62128917299217),(1403,51682885648454),(1404,53332488675357),(1405,68725987008541),(1406,5839020087),(1407,9408884439714182586569),(1408,1472713363241877508),(1409,69825498636355),(1410,35667591764654508822978615),(1412,67),(1413,1139532214645293084),(1414,981901280825409620),(1415,9408911461862038323398),(1416,4280099517803394310164),(1417,2576128490155799620174094440783916),(1418,31435871794169839217975337),(1419,1010197460063806521014512951362),(1420,15435898953),(1421,423386197889835030),(1423,4612235521359775965229),(1424,1008928926910300366),(1425,4612208486565254938669),(1426,16040902799),(1427,454892702778294292),(1430,1062977070777532485),(1431,4612194982366664163364),(1432,53332622876701),(1433,69825498677277),(1434,69825498619933),(1435,531472588476923942),(1436,531458295094239270),(1437,35667370430758769427931209),(1438,1130538761300140230),(1439,35667370430758769629257801),(1441,4353927053985890770982),(1442,40545916528950861375656165932198862918),(1444,1031445275242807497),(1445,77078356151936474907336882),(1446,9408979018054733668509),(1447,1153060607592603709),(1448,11419275129165534473241578837830406115883382521860),(1449,9445872511149955055773),(1450,9445872513898734125213),(1451,14462706763836066160646),(1452,16912449590),(1453,1130537661654278340),(1455,20605184100368234344513846969725632540),(1456,1148557009173881015),(1457,30239925518358),(1458,34088551882790),(1459,531472588476825619),(1460,876598),(1461,13503584176538181550119),(1462,19949194611137382822494212),(1464,831924723608170158329017245737),(1465,139652338819167),(1466,17047142519),(1467,9408884439712303276198),(1468,14362787959),(1469,215421516141055859897210675204),(1470,508963937866604583),(1471,4612194980716322660393),(1472,20605326119329653072614739004164243522),(1473,1139514621787815964),(1474,21763099804354644795244548),(1475,563013732344225877),(1476,454907547729051716),(1478,53332622811168),(1479,17614238560735380151456110419145769004),(1480,252559716987521837668862312452),(1481,12876304794493026664514),(1482,262463237744553761983627837444),(1483,35667149065323534828748807),(1485,531476438915366919),(1486,8412679160296561352741),(1487,2150158272886700134584118252052486),(1489,1652879341253935148),(1490,19275834343267866352692088810019897350),(1491,4169459613798484222000),(1493,262470492037476332790507159556),(1494,3837359664329499680836),(1495,17047535735),(1496,130306893258909),(1497,1153051809688305837),(1498,38387896309805347112812623),(1500,19949194611138482535448580),(1501,119687567288493311217205314),(1502,572010485097619518),(1503,13503521126143398363185),(1505,17614096571487847391846150224063021060),(1506,18777597050402363529304283675741339692),(1507,9076870068535266394151),(1508,12885344308),(1509,572025878663061566),(1511,4612194981816908029993),(1512,869275001425002550),(1513,572025879938302012),(1514,4685981954812607651913),(1515,2292182188181463838263381710028846),(1516,2150187984958800258232302042628102),(1517,3800484190580187258921),(1518,4353895506245625225257),(1519,3837386668332997222408),(1520,463904850171043881),(1521,53332488618001),(1522,531472588476948518),(1524,563003286044237904),(1525,69825498677328),(1526,563013729055580196),(1528,1643872141999194156),(1529,35062686146509021791985669),(1530,463926292795170823),(1531,572025879535263803),(1532,36875705900513246224834593),(1533,17613609726801645310645872814238875652),(1535,3800452665381587591190),(1536,563013732344258651),(1537,563013732343963701),(1538,119688342123810798424244268),(1539,508967238012370989),(1540,4169459613798215843917),(1541,4501284810151336255514),(1543,262474118076930293647676858374),(1544,37783433390990833404936269),(1545,468426593351049284),(1546,60482389106810409663770859335569694761),(1547,563017029469773901),(1548,106114952118324),(1549,1139540463197888669),(1550,12952453172),(1551,138551418126390),(1554,876596),(1555,144296839210555928168030771995941166981159),(1558,468400752277233669),(1559,531488534885449778),(1560,7383104138712711135507270292807700),(1561,508966138500735047),(1564,15302320228),(1566,139650929770550),(1567,17046683702),(1569,140200551833772),(1570,12952928310),(1572,572022030170824763),(1573,168797668231353642107220548741203415629852),(1575,14610330271413866733609),(1576,13429788191944442880044),(1577,119688268305299409180672066),(1579,15301640246),(1581,144297004998900219733260746104014727331844),(1583,442420),(1584,4612208495363965280285)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c2450b809901e9 0x2cc1e5844d08a6 0x309428383330656 0xeb402a821101e6) (w 0x16ec0ae80070616 0x1e8a07ac3950b36 0x57400380f50a3a 0x107c5b8855681eb)) (q (w 0x15e413a85f10d1a 0x141e376808d0352 0x424463827501fd 0x30b44d281d300b2) (w 0x37c05b850716da 0x13043ec85470a96 0x1f4c38c84810b96 0xfec2dd87d10fba))) (q (q (w 0xc4c33886650166 0x2de584868b0d96 0xc2206fc5dd1445 0x147600d8c2d16e2) (w 0x2da283c5bb0a0d 0x29428387a30452 0x2f6406f868d0a3a 0x2dac09c81410276)) (q (w 0x44437686cb03fa 0xb4c4d9868b0cd2 0xf2c20c841518a6 0x2cc22a845301e6) (w 0x84458480070b76 0xc2c07a83af07ce 0x57402a859b072a 0x2de0ae8007184a)))) (q (q (q (w 0x182079c2250f19 0xcd407880fd01b2 0x8544be83cb0656 0x1541ca80b3027a) (w 0x1c5848a7516da 0x50c5b3896302ba 0x2db420c83af0b76 0x50c5b3896314ea)) (q (w 0x16ec2cd83950616 0x2dc0ae8b09000e 0xb8c0ae8007184a 0x57400380550422) (w 0x5740038bc8816f 0x1f64280868c81b3 0xb9c08782fb01be 0x74409d814316d6))) (q (q (w 0x314c18986ed0d76 0x2cc22989b30796 0x1f6c1d884150172 0xfb41d987d503be) (w 0x1c06c859b016e 0xe540ae8b0900aa 0x50c0e540f58b76 0x314c35f81d10d76)) (q (w 0x3d422885d9162e 0xecc1f684150172 0x1f543ed80d90762 0x1542dd859b072a) (w 0x77c0ae8b09000e 0x102c44440b9816e 0x3d6114879881b3 0x2e40ae80071839))))) (q (q (q (q (w 0x12a407b81a881fb 0x8a405c40f783d6 0x72e005871a8173 0x1e4c15d80f70279) (w 0x2e43cc879f07c2 0x3f41d883b3082a 0x16ec2cd839501b2 0x57402a8b09000e)) (q (w 0x110c00140b9816e 0x1c02a80b9006a 0x2ee2001c0b702ba 0x61201acb090162) (w 0x2c406483cb0356 0x1aec325805717ea 0x15e2dd86c3118e 0x121408086870af1))) (q (q (w 0x2de1f78c01091a 0x47c24680570c09 0x2894361864b0202 0x1c05b84530b76) (w 0x2640ae80551612 0xc48887ad013e 0x16ec5128395075e 0x212c12b40578b36)) (q (w 0x309c52388c6816f 0x3266138a468173 0xf2c1a880b917b1 0x123428c81011772) (w 0x1fcc2ff86050bba 0x574584800700aa 0xebc16089110f5a 0xc2cd83950b76)))) (q (q (q (w 0x15e42ee80b68173 0x140468bd908fa 0x19a435183cb014a 0x2c243618313006a) (w 0x15e40468b6c81ef 0x300424684850202 0x3da07ecb0907de 0x1c05c80fd08a6)) (q (w 0x1eb402b815d00aa 0x16ec1d782c11222 0x2224001859b072a 0x6cc0d880fe80af) (w 0x27a205cca7302d2 0x11c08480b903b2 0x17dc23e885517b2 0x14046808b0af2))) (q (q (w 0x19c434b83cb014a 0xc4c01a86690cfe 0x17c41f38b090d86 0xd6229850b0a32) (w 0x11f442a89b30d01 0x400d802117e6 0x166c1ca8925006a 0x105402a8b090b76)) (q (w 0x1c001840b0832 0xd602b83ad02ba 0x166084805901fd 0x5b4033807101fd) (w 0x290402c898d008e 0x19c412b81770466 0x2f6433286830d46 0x22c1e58351101e)))))) (q (q (q (q (q (w 0x16ec1ca80050112 0x105402a83e71612 0x47c247847d0aea 0x10641d685f9092a) (w 0x57400380570816 0x5b202cc0030b36 0x114c3454067805e 0x28d402c80a50cce)) (q (w 0x2c242cd80350bf2 0x106420a805507ce 0x15c0ae80070006 0x6d40d888c0806b) (w 0x1662ec8a2b02d2 0x15e40f680c90d19 0x11f424885f10a32 0x254073807680e3))) (q (q (w 0x14cc0dd8571070e 0x5b44b085fd0096 0x5dc524813f016e 0x252203bc47d000a) (w 0x1dc46385dd147a 0x1c408f848d009a 0x1b2c1e58bd908fa 0x2ac32d86a30cc2)) (q (w 0x1b0c18986bf0d16 0x13600283e71612 0x285203bc5f113c1 0x114c026408b8c9e) (w 0xb0420a80550b76 0xe5401a83b30572 0x1c02b840b0832 0x136001859b02ba)))) (q (q (q (w 0x61411c8389083d 0x404058848d0796 0x192c37686cb17ea 0x1b0c35f868b0d76) (w 0xb0458485bb072a 0x13422980030572 0xecc20a805507ce 0x15c2058395006a)) (q (w 0x1c2026c59b02ba 0x2dc1e585fd091a 0x11f42bc81ed0122 0x2efc5fb868c80e3) (w 0x12c0b481d511de 0x122402c8855029e 0x24403b85790bfa 0x140388bd90796))) (q (q (w 0x1afc37685d90b76 0x8d40f7404b9612 0x122424685790bfa 0x1a8c02586530202) (w 0x176422586830cba 0xb0415c804d08a2 0x106420a80350766 0x166c1ca805707ce)) (q (w 0x2c2400380550b76 0xd65b4800302ba 0x50c025c44d17b1 0x2c242dd800516ce) (w 0xc01a89110f5a 0x57402a8351072a 0x47c0d6816c809b 0x40401981e9042a))))) (q (q (q (q (w 0x2db433488d90282 0x2dec1e5804d014a 0xe541d883af0582 0x2c2400385bb0b36) (w 0x136001803502ba 0x29a202bc275118d 0x2f6415c8057023e 0xf2c09d814306a2)) (q (w 0x140568b670352 0x2c242dd859b072a 0xf9c00180350f5a 0x2fa02cc15d00aa) (w 0xe5408080718c96 0x57402a8b090b76 0xc160804d00b2 0x154584807080ef))) (q (q (w 0xb04026805902ba 0x9ec02b40718006 0x5041e5821506a2 0x1dc08f8071016a) (w 0x1eb458485bb072a 0x1341f38003006a 0x1fb2038c15d00aa 0x1eb458485bb00ae)) (q (w 0x4ec2298003006a 0x14642ba8b6d14ea 0x16ec24a84930202 0x1541f38b09000e) (w 0xecc026805902ba 0xc01a839500e2 0x217c33340778b36 0x845bd80a50796)))) (q (q (q (w 0x16403883b300ee 0x166c1ca804d07ce 0x2c2400380550b76 0xc01a87ad02ba) (w 0x16662d8074809b 0x192c242851901be 0x192c02c40719612 0x95430140599612)) (q (w 0x318424880590ada 0x1662dd810100e2 0x1eb42468c010d85 0x164584864b00aa) (w 0xebc4bf8099013e 0x57402684191222 0xd400183950b36 0x166c20c860480e3))) (q (q (w 0x1840d5833880eb 0xd6403a80cd01aa 0x1a2409d8071069a 0x47c02a8b090c96) (w 0x12342dd848901be 0x25fc04c809f00b2 0xe541d7815d1222 0xc01a804d0832)) (q (w 0xcb446c40618b36 0x27c02c848d00c2 0x25fc48883af0132 0x166c1ca804d0832) (w 0x1c6128003006a 0xd44025403582ba 0x2b45b383cb0286 0x2c242dd8395000a))))))) (q (q (q (q (q (q (w 0x114c22686c2800b 0x15a025c2bf1612 0xd440c281ab089a 0x2fd41e58215023e) (w 0x192c05a81410202 0x142dd804b0d76 0xebc15f8b090582 0xc1ca859b1222)) (q (w 0x160ae80550616 0x29ba025c1b70f9d 0x114c0cc871504ce 0x1e4c48a80f912d2) (w 0x8a43d283f107c2 0x120c02a8b090b36 0xfec108804b0006 0x5740038035000a))) (q (q (w 0x14145f984be809b 0xe5423e862917ea 0xc58485bb0b36 0x1f6c03287dc8007) (w 0x1c025804d0f1a 0x8441fd8035086e 0x141f3830b0006 0x15422a815d00aa)) (q (w 0x2ec4294400382ba 0x160708611068e 0xd600580150ded 0x9b42f385af0009) (w 0x5400886f8800b 0x1c612404d8016 0x2e7a001c00302ba 0x78c46c400791b2)))) (q (q (q (w 0x78c3d6800680ab 0x16602a8ac4800f 0x2242030c22d0f11 0x1543b640658006) (w 0xec41898ac5044a 0xe543c3876b0f5a 0x8b458480030b36 0x1c6226845300ca)) (q (w 0x2c241ca8007115d 0x1943c688890006 0x114c22680710fb6 0x1c62ee808a800f) (w 0x1d600a80110395 0x15e408781490969 0x155c55a85f305f6 0x14b40e485030ab6))) (q (q (w 0x91c3288633053e 0x2e94125868d052a 0x78c02a8b230ca2 0x1dec31e82250eda) (w 0x1dac04d87850886 0xec41d7802300ca 0x166c1ca87890f0e 0x1c21b80030b76)) (q (w 0x2f42032c22d1612 0x1de0098009001e 0x221204cc97d0fa5 0x2e94125868904f6) (w 0x78c02a8b230c96 0x22443c6809b115e 0x166c1ca83af0046 0x1c3ed80030f8a))))) (q (q (q (q (w 0x1b02003c88900ca 0x1dd2032c00b002a 0xe543bd891107c2 0x27e221822d0006) (w 0x1c4c133842d1129 0xec4114876b0142 0xe543be877b0b56 0x110c11680030b36)) (q (w 0xc0308007013e 0x27e2f38b5480c3 0x25ac05985cb0131 0x27c45c82610f52) (w 0xec405087191616 0x110c1f88209044e 0x1c030876f0fba 0x10dc001859b072a))) (q (q (w 0x1661ca8058800f 0x2bb2030c5710405 0x12ac0a6409989de 0x29603085fe813f) (w 0x14a205bc0030455 0x384308805100a6 0x2fe29686328173 0x822064ca030c11)) (q (w 0x4c404c40d58006 0x94402b40f78b66 0x164442880104f6 0x8b43e740f98626) (w 0x110c07fc77b01fb 0x8943b741018006 0x4f600188ae8213 0x1e1c3b6823d0edd)))) (q (q (q (w 0xf9c22980f8827f 0x1c20a820d07c6 0x15e207cc0d5027a 0x192436c867d013e) (w 0xecc051809b00b2 0xf2c13d82750662 0x2cc44287bd0436 0xc2dd80f908a6)) (q (w 0x404233800707ce 0xf8c0f1839500aa 0x3542cd813d041a 0x15e4244812a80b3) (w 0x194c32286d90ce6 0x924065824f0952 0x22d410283b3004a 0xf8c02c80a10832))) (q (q (w 0x4f4106805503c6 0x16ec2cd839501aa 0x1e00383e70006 0x1663c4822d0fb9) (w 0x4f204fc42713ed 0x5a003c0071592 0x5e00580150022 0x1ed2065c5db07e5)) (q (w 0x4403240f98166 0xd6008803480cb 0x1cc2080c2850311 0x14cc2ad4149881a) (w 0x61611087b482ef 0x261a0ccc2210e2d 0xa2408041ab8166 0x6b615d8bc28203)))))) (q (q (q (q (q (w 0x2da0d9c2690415 0x2de00385bb07f2 0x1b0a0dbc5370aad 0x4243b641bb8cfe) (w 0x2dc3fe80068213 0x78c4674007827a 0x16ec2cd83950af2 0xc00384fd09fe)) (q (w 0x78c617400381aa 0x2de1488242800f 0x35600d80231385 0x249a09ec47b0979) (w 0x2cc43d412f825e 0x77e29789668397 0x6da0f6c5250311 0x6342ab41b79456))) (q (q (w 0x7f6288847883df 0x280a108c5a1075d 0x99c3c6422b8a5a 0xd3c2ab42578e2a) (w 0xfd421a42698aba 0xa2629684ba850b 0x11ba15fc0250ec5 0x17d41d842e38fae)) (q (w 0x52e0a58b948617 0xbba144c2d30511 0x64c35042ef89e2 0xce61bd87bc866b) (w 0x27a1acc5c110dd 0x484252409f8866 0xe061c0898c870f 0x18c41c4c733050d)))) (q (q (q (w 0xfbe133889487db 0xd5c14385470c5d 0x99413387270e22 0xda44e443f98bce) (w 0xe2a225c5e70c5e 0x76c0ee85eb13da 0x313a226c29f080a 0x114642a816f0cfe)) (q (w 0x1f920d6c2a30359 0x2d3c3c8447987d6 0x171459d44858402 0x12962d48aee8913) (w 0x11ba09ac19d0269 0x87c250419d86ea 0x2af210fc5ab0936 0x72c3df44a19322))) (q (q (w 0x139c0e588ae8953 0x1dd20e5c5bb0952 0x8940e544a9935e 0x215a255c0030397) (w 0x8b425dc77f09ce 0x1e24273886a897f 0x1cd4273876089e3 0x2c155821e8a03)) (q (w 0x112c1fa8011002a 0xd1428083891392 0x13c42e58895117a 0x130c25085ab0902) (w 0x4362a3810c843f 0x13c4280838906ae 0x12e210fc21f0942 0x8b410f43f58a8e))))) (q (q (q (q (w 0xc25584bf03ee 0x1e8c273876a843f 0x87c00182290957 0xc943e1421f845a) (w 0x140e1168784897f 0xc31d81cb09e1 0x4cc04c41cb843e 0x8b40e54099859a)) (q (w 0x135426685028267 0x432099c1330006 0x4361ab8265050e 0x5400580110db5) (w 0x87e27387d88397 0xc10f81ab115d 0x13943ec41ab8266 0x62404783f4859b))) (q (q (w 0xb24479408f8b96 0x7d42c983a513ee 0x1b7c0978aff011e 0xbbc2e584810132) (w 0x13343e887d30b56 0x1f742f387d909b2 0x1dbc16687c90356 0xc2618741043e)) (q (w 0x132c525408f8266 0x4be0e1893a8133 0x7b2099c37708e9 0x10cc30441ab8bd6) (w 0xe1c10141c38a46 0x18340d583cc83db 0x112c09741ab861e 0x7d6021891c825f)))) (q (q (q (w 0x80a164c5311789 0x10c0b642cd823a 0xdde22f856285df 0xada1d2c5d114cd) (w 0x16cc24c42b789b6 0x12662e48b6687eb 0x2402265c5b71165 0x17240d445058b2e)) (q (w 0x70e2d581c28353 0x2c7a283c2a711c9 0x2c245b645198b46 0x14ce2d38aac8a3b) (w 0x2ad229fc5c5167d 0x13545ef45418546 0x105e2e784168a97 0x2e122b1c4e31629))) (q (q (w 0x2c245dc45939612 0x17961528a0c8b8b 0x253205ec5c70179 0x167c4b845f78b46) (w 0xfe631d83f88bfb 0x24a20d5c5ab0355 0x168c59146038b42 0x185e2d489128c27)) (q (w 0x26aa30dc5a31281 0x170c14d46298546 0x18be2e4875c8537 0x1a7231cc2a517b1) (w 0x16f400342a98552 0x7f627c81fc800f 0x1caa327c4f917ad 0x13ec16446578b7e)))))))) (q (q (q (q (q (q (q (w 0x196e2cb85fe8593 0x1ba32ec5a50925 0x170c5ee406f8c3a 0x197e2e08ad08c3b) (w 0x2d42085c5c90215 0xfd40d046618a0e 0xfd6264853e8343 0xaa229fc2530c35)) (q (w 0x167400342a989fa 0x186e2d08660800f 0x2eaa330c2b912bd 0x2f82331c37b008a) (w 0x198c182466584e6 0x22f2331c4e90606 0x1a145ab466993ea 0x19b65d185428cd7))) (q (q (w 0x1e12337c1ad0cc5 0x2102338c4cd09aa 0x12a2343c77b09ce 0x622254c9af15b6) (w 0x97e2d7825f13de 0x1a562c4857f0c19 0x202a34dc2c5151d 0x121234ec811099a)) (q (w 0xc40a744858246 0x10942178064829f 0xa2e145844a8d3f 0x2252353c4310ff5) (w 0x76c1c546b3821a 0x1fd444341db853e 0x1b721c5c5ad0bce 0x2400787110862)))) (q (q (q (w 0x79410346c78026 0xe6c4e7445188a2 0x229a171c46f05c6 0x1e42364c5090a9e) (w 0x48442a46cb89c2 0x108c2158b0c8d9b 0x120427688da8d9f 0x54c2e983648da3)) (q (w 0x1094217801686cb 0x924127868c8da7 0xe6c15b86c28dab 0x81236cc3c9135a) (w 0x169c58846db83ca 0x86c01d83c68e57 0x2e0239fc5c9016a 0x13942aa47539812))) (q (q (w 0x29ec2c68a9e8ebb 0x2d6a2c6c5d70b82 0x55c2c642d185a2 0x48c08e810a8ee7) (w 0x2e402982d08217 0x10c42d680e1009e 0xf8c0f1810a8173 0x30400a410b841a)) (q (w 0xb461cd83c88183 0x29a064c52d0191 0x29e58486450cce 0x15742ad85151809) (w 0x14563618c4f06f6 0x2c632580b11359 0x29c333c0210405 0x24e1ce80928f07))))) (q (q (q (q (w 0x1e4613e813b11e9 0x1f623d6c2250e31 0x8943e447bd844a 0xe6c4d685148faf) (w 0x8943e747df8792 0x1f0a3fdc3dd0feb 0x6c434747c3910a 0x12640d4809300e6)) (q (w 0x27ec1c3839d015a 0x20040c981e30b3a 0x2d44fe4073916a 0x1ce0f18073101f) (w 0x5041df865100dd 0x188c62482190352 0x48403982771672 0x78c2ce88b513f6))) (q (q (w 0x21143fe87b480df 0x6a63fd83dd0f32 0x48c1dfc9531375 0x16b44de87c68ff7) (w 0x212e3478a829043 0x1b5404b809d0ca1 0x217e284895c8dab 0x26ea431c43114dd)) (q (w 0x173c145486f83c6 0x1cfc13d8c0e8517 0x22260f18ae690f7 0x2ffa44dc22d0e69) (w 0xb6c3ba48b98166 0x22ee05983c71172 0x1c2a3a5c9bd0e95 0x5fc149470b870a)))) (q (q (q (w 0x203c36a417f82f6 0x17040f18791116a 0x2cc13f8b1a8527 0x233e4de8a7c919b) (w 0x138c09282bd0925 0x236e48187b491a7 0x2396212842f0df5 0x23a61dc8587157d)) (q (w 0x126429889bd0cc5 0x78c0a1880f017a 0x1222477c2db0b76 0x10dc29689750ae6) (w 0x23bc3da823d1572 0x1acc41d883d0fd6 0x227c2d687cf0eaa 0xf943e78733011e))) (q (q (w 0x221c29186fb073e 0x21142f788e50096 0x16ec5f2404b8ef6 0x172c41d80f50286) (w 0xa2c3da877b0896 0xe2442086870096 0x12e3e788450eaa 0x12263c287fb1099)) (q (w 0x161c1fa852d157d 0x18bc04b83b91472 0x123c2d6808f1002 0x2c6434e473388fa) (w 0x23be2c383b88d3b 0x25d40da8a4f14f1 0x28e432583f5125e 0x15dc04681e50046)))))) (q (q (q (q (q (w 0x28c412389bb0402 0x223424883330a12 0x28b423e812317ea 0x16742dd8615011e) (w 0xfd63fe8788811b 0x23ce0538ac71859 0x1e441498c490126 0x78c4078afd0882)) (q (w 0x27405842938b76 0x11401348f7812e 0x1b0c3258125057a 0x33c20082d505ba) (w 0x11bc5a2841101a2 0x3462088476804f 0x221c1238509077d 0x179c09185ad0c1a))) (q (q (w 0x2406046883a877f 0x166404c815f0e6d 0x244e2dd8a6a8e6f 0x7b248dc1030e61) (w 0x78c407809304ee 0x203c569838683db 0x78c04981ed0406 0x40c38c41ed94be)) (q (w 0xb0c20088ec924b 0x10dc560847308ea 0x29442478129027e 0x1dfc23e874f0e66) (w 0x99c14386b30e26 0x1e143b787890ed6 0x1dc43be87350f02 0x16ec2d6808f0bde)))) (q (q (q (w 0x14244dc84a1048e 0x68c29483410652 0x1f4414388e88253 0x26821dfc5ad077e) (w 0x2c940df855700fe 0xefc1ab86b30a5a 0x1fec3ab87d110a2 0x128412385ad0912)) (q (w 0xd041a3833b0a12 0x224a03fc1a30a52 0x23c55c878b17b6 0x1ce43c686b30f3a) (w 0x155a19dc7a70b5a 0x1e7419d852d0e6e 0x1e3439c87a70d66 0x4a403f87a30f36))) (q (q (w 0x14244dc84a10b5a 0x40c38941298346 0xd063b782670677 0x1e3413381030e29) (w 0x4a41a0807f068f 0x1ff4457407f9372 0x1eda1dfc76b0253 0x7b462b447d844a)) (q (w 0x110412385bb0ff6 0x5a2244c4a11606 0x1314399c16f029e 0x2814347811f03a6) (w 0x1a0408fca5f119a 0x69c4f386bf0626 0x1ce413383570e2a 0x12243d1879b0f1a))))) (q (q (q (q (w 0x26e423a8913077e 0x68c29483290a12 0x11042508a5f1606 0x1c9203fc5bb00fe) (w 0x1fec3e882670206 0x1fc1a08347048e 0x1fe4dc84a10a12 0x21443c488210f4d)) (q (w 0x12dc0ac82f48347 0x5661ef84f50972 0x1dbc4ab83570efe 0xbd61dd87350f0a) (w 0x1224410854f1099 0x12842208475048e 0x7b44108c56868f 0x5641ab4489848e))) (q (q (w 0x12243c68739136a 0x2c0c310852d05ea 0x162c2eb81a30882 0x221c30485830b12) (w 0x16b41dd89b900fe 0x1fe25082470b76 0x151c2ab87370fa5 0x2b0445441598a5a)) (q (w 0x22a41bf802685eb 0x1ea4221809305ea 0x221c28481591572 0x16ec2d6808f0fba) (w 0x97c3ec87d50f8a 0x47a013c7d10e82 0x279c23a89cf0d06 0x16643ea87c50b76)))) (q (q (q (w 0x40c08fc441034e 0x1d0412f87d90a12 0x9ac3b780270fa2 0x56625082631062) (w 0x110423a854f023d 0x175c08fc6210206 0x9c22081590c12 0x1d043b787d904be)) (q (w 0x98c418826b0fa2 0x12842dd85ad00fe 0x1fe20289d0804f 0x11d40acc6ff06de) (w 0x12da39bc735121e 0x20c1af838d09ea 0x1bfc02dc40500b6 0x1dfc3898737020e))) (q (q (w 0x1dbc4ab86a706ae 0xe3622087350f0a 0xe141ab807f0e01 0x1e8c3c6873906de) (w 0xe344dc834708ea 0x11042dd86210a5a 0x181c123858b0346 0x16242eb85eb0bce)) (q (w 0x16b418a87f90b06 0x16c38043478942 0x1a9c1ab8715020e 0x12243c68739136a) (w 0x1884296838d068e 0x26e40d184411606 0x160c25082470b76 0x17ac2eb858b0b12))))))) (q (q (q (q (q (q (w 0xc543fc86070bce 0x110408f405b8b5a 0x1dbc3ec87dd04be 0x20c413587d10e82) (w 0x175c2f3805b04c6 0x16b401383150ff2 0x252a013c4a10b76 0xa342a48633086e)) (q (w 0x11bc083815880b7 0xd5c02d894308e6 0x1dbc34f871304b6 0x10c41fd83bb0e6a) (w 0x234086804c80b7 0x29dc193807513fe 0xa1c2a48632809b 0x1cf2046c26506ae))) (q (q (w 0x2343ab873910de 0x1ce2046c2470516 0x1014381875710de 0xdac37e808300be) (w 0x96c123828b011a 0x23e2026c04d1236 0x1d44dd87fb0ae2 0x220202fca771546)) (q (w 0x2364dd893101d6 0x47e12d807f06ad 0x1e8c1c287010e72 0x47c385415986de) (w 0x5640468757109a 0xdbc492804d00be 0x26e4221847308de 0x20c2026c2470b76)))) (q (q (q (w 0x10bc02d804d15f2 0x9c1fd8431084a 0x2be2013c4a10b5a 0x2b8444a871307f6) (w 0x1c4a02fc5ad009b 0x1bfc487810710c6 0x1e1439a85ad03b6 0x18342eb862504e6)) (q (w 0x250c3c485bb0b5a 0x11ca083c3bb00be 0x41c1fd84310676 0xeec3b7805f1286) (w 0x41e2d6874a80bf 0x41c08fc2290f4d 0x183442885090b16 0x5662d68895079a))) (q (q (w 0x66c0d280850df9 0x246c2d688bd0a52 0x110c239846f06de 0x564217843107f6) (w 0x1c62042c4a100be 0x18341fd843115f2 0x16b404287dd0bce 0x14a419f83b8810b)) (q (w 0x16ec31282731766 0x175c2c583cd0882 0x1efa0acc5ad0c1a 0x564042419b9206) (w 0x2ecc2944159804e 0x1c0c14989fa8347 0x234091816f00da 0x7242dd844114be))))) (q (q (q (q (w 0xe14226870080db 0x1c2a046c7a30e72 0x1b43ab884d089a 0x68c30585eb011a) (w 0x23c2f7829f044a 0xcac32f87a280db 0x21fc248848f0246 0x21341be865e811b)) (q (w 0x1424294818b011a 0x21fc2eb856d0c16 0x297c5818625139a 0x9cc036408d8882) (w 0x26e4239846f011a 0x10bc11484410b76 0x12842d6815907f6 0x1b6013808500be))) (q (q (w 0x162c08388cf0f19 0x16b41e6860d0a12 0x11ca046c7d10b32 0x2341fd8431124a) (w 0x17c042844100da 0x24ea013c4a1004e 0xee202fc5ad11de 0x17c2a48065073e)) (q (w 0x16b456087750596 0x148c3b787350712 0x7bc5d2405f910e 0x18bc2968203012e) (w 0x4fc31981e31002 0x221c284805f086e 0x1dfc2ce867100b6 0xe2408687130ed6)))) (q (q (q (w 0x1e241ab826704c6 0x1dc439a87850ede 0x16e12384830bde 0x78c0a189950435) (w 0x8942dd88570f7e 0x21ac131810d0f46 0x194a02fc7610fb2 0x78c400880f013a)) (q (w 0x1eba036c5bb0126 0x273c036808587be 0x275c2968ab907c6 0x2b0423a82470aae) (w 0x100444385090716 0x2d22046c4e708e6 0x273c003880d0726 0x231a003cafd00da))) (q (q (w 0x1b63ea82710462 0x1b4083c2250109 0xf12036c0c50716 0x1b209fc2a5054e) (w 0x23400381cd03a6 0xdd45608b8d048e 0x10042dd813f08ea 0x23c449406d88e6)) (q (w 0x29a036cac100da 0x2004101880f0242 0x16742dd809303c6 0x1f541338728811b) (w 0x5c57089f682b3 0x173c621844a8347 0x91c047808c834b 0x68c0d28b8304ae)))))) (q (q (q (q (q (w 0x1b40ac8b5f07ca 0x2e34239808f0bde 0x16ec09f847506ea 0x1b644385230716) (w 0x98c046c3df0f91 0x30f2036cac100da 0x1cc43d38401000e 0x1b43ee826704c6)) (q (w 0x91c23984751582 0x50c24c80a680db 0x5662dd81e3101e 0x99c1fc85cb0e4d) (w 0x200453a81588347 0x20c412b41598286 0x17c221806c83df 0x16e3f8802700b6))) (q (q (w 0x20fc346406d8682 0xb8c2b685e317c2 0x1c188839b07e6 0x31c067846f06fe) (w 0x194c328811d1002 0x2bf404986490d72 0x203c2ce82030242 0x1e2dd84e703c6)) (q (w 0x91c04781590345 0x150c3328632818f 0x15542ae852d035e 0x10dc21f846b0dda) (w 0x2bf404b80070ca2 0x4842dd880f1002 0x139c2ce81e30406 0x56604980a6800f)))) (q (q (q (w 0x203c09080070886 0x23c0f188010406 0x221c28482470b76 0xe41e240078b3a) (w 0x6bc2bb88810fca 0x157410283eb09f6 0x4fc23680cf0aaa 0x11bc1bf81068347)) (q (w 0x41e44385090346 0x41c0d1c2251705 0x1f22083c443048e 0x14b42aa83df06fe) (w 0x1c08387a91572 0xe2c27385bb0b3a 0x7ba003c8870a12 0x1e00381078206))) (q (q (w 0x1c3ee82671235 0x139c08180c6800f 0x1b4c0d28b82818f 0x10c413280c70206) (w 0x246c0838431124a 0x16c01380070862 0x1e22003c06d00be 0x1362d6876f009a)) (q (w 0x22e202dc1030e59 0x172c2ae872708d6 0x1c5c14f844b0392 0x1b4c363828b0712) (w 0x22f4284808f0206 0x16b42f3860d0862 0x2adc02d84e7124a 0x10c41fd8027009a))))) (q (q (q (q (w 0x1c2d685e70c1a 0x17e1ef881480b7 0x1c3a036c4431582 0x31e43589931586) (w 0x1f0a036c06d10d5 0x31c0ed82730202 0x1da41e685090a4a 0x31c218891a818f)) (q (w 0x68448d40c78b5a 0x1f7403680c70f4e 0x1c026805b09e2 0x98c1df4007804e) (w 0x2e6c325404d8ede 0x80c04e80970aee 0x1b0c463811d07d6 0x1cb41ab89e7034e))) (q (q (w 0x2c0c13382470ec2 0x164a02dc441171a 0x5a404e80970062 0x4740e983eb02de) (w 0x297c58189e7118e 0x281423a8913171a 0x16ec4878ac109ce 0xf7c38e406d8882)) (q (w 0x99c1ab81a700da 0x235a063c4411582 0x1b4403687590502 0x31c08987110e92) (w 0x99c502805b1582 0x11d44898a5f0b3a 0x306202dc5bb0882 0x110402d806d919a)))) (q (q (q (w 0x68a02dc263009a 0x167458181ed0206 0x41c12384410b76 0x9c003805b009a) (w 0x31e04788a880b7 0x1302080c4411582 0x174c0ab858d0192 0xb4c16d87d30902)) (q (w 0x10c40d5837f168a 0x40c1ef87190f92 0x1d0422085bb0b5a 0x16ec2ce81ed0f52) (w 0x4043e282470882 0x13402d87d909ce 0x1302026c027000e 0x7441dc81390b0e))) (q (q (w 0x120402283090566 0xb7429687d30c96 0x1b0c18982d305b6 0x1f241ad8b451702) (w 0xfec208840107be 0x1f543e2848308de 0x41a064c4410126 0x16c3ec8101009a)) (q (w 0x15bc1ac404d800e 0x7fc149405b92ae 0x297c58181ed00de 0x16742dd844109ce) (w 0x1cc1c3829280df 0x78c39f80931892 0x16ec2ce844103da 0x89446687be80e7))))))))) (q (q (q (q (q (q (q (q (w 0x23343b641018882 0x287a083c441044a 0x175c2ae86250392 0xfec1e6860d0a12) (w 0x68e220837f17aa 0x8940d2c08f117d 0x41c273806f0346 0x16ec2d6808f0bde)) (q (w 0x89446681a4820f 0x8a439c41a58882 0x139c0d181a483a3 0x16ec2d681070412) (w 0x68e0a18656820f 0x13400381070201 0x14b427682ea8203 0x255c31089f70fa6))) (q (q (w 0x148c2c185d70bd2 0xfec1e6860d0d2a 0x41e56084730f92 0x1c64454837f0191) (w 0x1ea4037878d0342 0x255c0c487d30ee6 0x183429285d70bd6 0x16b404785ef079a)) (q (w 0x139c3a084410b76 0x32421889248193 0x16b42dd8441020e 0x134080876f0fb2) (w 0x1dd2003c027000e 0x136560802787be 0x1e62064c1790d51 0x1d54131810d1202)))) (q (q (q (w 0x16b441c87cf0ef6 0x211402580070d0e 0x1ff454c4101800e 0x1c08082630f32) (w 0x112a080c0070f9e 0xa2c2e587b5052a 0x48c04c87cf1076 0x167402585091072)) (q (w 0x183447288bd0ef6 0x4042d688450bce 0x8dc3cc404b800e 0x12e02580070133) (w 0x3d430a81f70351 0x1e00387cf0096 0x22ba025c9030309 0x1c3b7863b07ea))) (q (q (w 0x22443b540f588ce 0xaa07ac0f50203 0x1eac2c583b907be 0x10c42d68a5301c2) (w 0xdf4068402b84ce 0x16218800481a3 0x1b0c27088f71861 0x11d448986bf0dc6)) (q (w 0x16ec4f38441171a 0x26b405580b0820f 0x2c604e82c28157 0x10820bccc310f8e) (w 0x3ac5de41859726 0x2c2408381788343 0x1e8c110819a820f 0x30c406b810682f3))))) (q (q (q (q (w 0x1b0c37186b102f2 0x213453189130d7e 0x2c2404785ef10ba 0x2c410041078802) (w 0x30f2058c1230f8e 0x47c05880d713f6 0x2c2443286c30d62 0x1b6114806c823f)) (q (w 0x91c06b86c90d95 0x1b0c358806d0162 0x16b4047811f14be 0xfec58484a10b76) (w 0x1bc23e40b18c76 0xdd4058885100da 0x17bc31d81071582 0x3d42338007011e))) (q (q (w 0x11d42398401171a 0xbd43ec406d8942 0x110c081808f00da 0x1bc112871680db) (w 0x18ec398808f0bde 0x1c5448181988163 0xac39687310162 0xaf44e140b18c76)) (q (w 0x5644fd40d7808a 0x55c5bb41078b76 0xc3c52987aa823f 0x35c08387a9023e) (w 0xb4c16e82db0fa6 0x13d43c6837f168a 0x10c41ef80050f92 0x1f6432087190bce)))) (q (q (q (w 0x16b404780b10e82 0x3d423380070b76 0x1c92002c06d0942 0x12015c7d10056) (w 0x16036802b0886 0xae09f809309ed 0x1b61be841108dd 0x2192058c91308e9)) (q (w 0x1104058410794be 0x18ec4a1804c8163 0x1c3b787850776 0xf7c408404d88ce) (w 0xf2401c8638823f 0x1141634159878a 0x5e61bf891d0606 0x107c2a181730ecd))) (q (q (w 0x1abc373817905b6 0x2e0427d868b0d32 0x17a0cccb0906fe 0x298c56080c70c76) (w 0x8340cd41a58bde 0x119c30a8641188a 0x1c23a81a506fe 0x8943d7419b88ce)) (q (w 0x8a43c9806f03b7 0x1be1ef808f0bde 0x1854320819b023e 0x119c003804d034a) (w 0xf7c254404d8886 0x1e8c0398c448337 0x23c2f78a630452 0x16ec31d81071612)))))) (q (q (q (q (q (w 0x69616a8b4480e7 0x107c02289ad0dd1 0x66415983371386 0xe4c1cd83c10772) (w 0xfec5a282db05aa 0x7b62dd837f08de 0x7b41e480b31879 0x16ec2d6808f0bde)) (q (w 0x2c4a110cb090906 0x940b7885503a6 0x21fc32980451386 0x1a04189805b073a) (w 0x28143ef405b8d7e 0x270c18180450782 0x2c241cd81850662 0x1204279423786fe))) (q (q (w 0x142408d84a3093e 0x26342ae816f0566 0x95e17c81d5008e 0x11450280ab0a29) (w 0x2c240c283311386 0x41c1bf846f06b6 0x16ec2f7808f0c76 0x40c11b83c90342)) (q (w 0xdfc237822106b6 0x23c2f7810700e6 0x3d402680050b76 0x2dcc23380070c76) (w 0x119c00383bb0c76 0x1aba039c7d9009b 0x11402181a18c8a 0xf1448e8179073a)))) (q (q (q (w 0x1b4200819905aa 0x1b61bf846f0b76 0x191423f80910af1 0x1142048c2c70d5e) (w 0x16740488023004a 0x6141f480b31792 0xb543ea89c30662 0x11bc1fd8b4505ba)) (q (w 0x7b41e4897506fe 0x16b4584861500da 0x2462dd85ef011e 0x5e658480ab0dd1) (w 0x984187815712b5 0x107c284861104de 0x11405987a902f2 0xb543e984810122))) (q (q (w 0x2d144ba83c905a6 0xfec036871903da 0x190423786150bce 0x23c2f7807306fe) (w 0x119c00385bb0b5a 0x3d458480050906 0x16221804d0e82 0x17c013806f023e)) (q (w 0x1423380070c76 0x66c002808f1152 0x2002013c22d000b 0x159a026c0d3019e) (w 0x1e0c400405f8502 0x1be0ae88ae80db 0x9c039cac10fb1 0x31e01380c68123))))) (q (q (q (q (w 0x199c36c40918122 0x16ec059880103c6 0x7bc16a88af0b32 0x10c405c8b45048e) (w 0x1f6438c870506fe 0x40c08287d50fa2 0x140ae85bb0b5a 0xbe404880271612)) (q (w 0x2e616a86d88123 0x31a069c0d5014d 0x8b43ec40918122 0xdfc3a9846e818f) (w 0x1a0c3778543018e 0xe6c16d82d5029a 0xf1c10c803b0362 0x2cc4f983c91102))) (q (q (w 0x2c240ae85ef119a 0x24400285bb0906 0x1f22037c00500de 0x1403783df045a) (w 0x1be0568462800b 0x24627c84fb1339 0xc1c181801f058d 0x31e04b8800803f)) (q (w 0x1b2002c4430009 0x2052036c1e30b3a 0x139404640d589ca 0x1600280270fb2) (w 0x9e3df84e50f5d 0x1cb206ac0d510d5 0x3f207ac71d09ca 0x10dc0ad40fd800a)))) (q (q (q (w 0x2e605c83c682f3 0x6a20c2c089014d 0x666002800708e2 0x6643e7804b07e1) (w 0xf7407e8005000e 0x136c15c8aa0800b 0x21240918a3a800f 0x21741bf80908097)) (q (w 0x3f615c865c8123 0x2d0a0ccc40b0cb5 0x29fa0cdc4fd09f6 0xec20d4c5990572) (w 0x4ec5fd41ed91ba 0x314c20380a68443 0x8de584864b0d86 0x2e9a05dc0bb0481))) (q (q (w 0x13742ab425b89d2 0x143e6425f8a16 0x9ae13283cc84c3 0x9be3ca808f0f2d) (w 0x9c6002808f0db9 0x295a146c4e71065 0x16dc41b42938572 0xb4c2968984852b)) (q (w 0x2a340478b0c854b 0xb2e0f18b628587 0xb8e2cd859d0f29 0x1812175c5650659) (w 0x159a17ac6010abe 0x2c3a188c4450a6a 0xf1218ac54505e2 0x1f3a144c8b30512))))))) (q (q (q (q (q (q (w 0x1e8a039c7c900e6 0x179c320432d9582 0xb3219dc3cd0c22 0x1c42fd42cd84a2) (w 0x23c3d8407185ea 0xe0c12b433f8f66 0x1a3c372852084af 0x17742ed81fc8683)) (q (w 0x23c0028818868f 0x45408c84bc86b3 0xbb63a885d105da 0x1d6230845f00e9) (w 0x9be3cb800504dd 0xd6e08c81151315 0x191a1b7c0030e99 0x28423c438b8b36))) (q (q (w 0xc9e1d08326871b 0x10cc308852314a5 0x5c604d8170873f 0x3c00480130dbd) (w 0xefe1cc83b08743 0x15cc1cb883f118d 0x312a1f2c75b0e86 0xf9448283b10816)) (q (w 0x200410382330326 0x16a40f1875b0e86 0x2b9c36043e98b8e 0x3c0048013045a) (w 0x226a1f8c5c70742 0xfd61d0800309aa 0x78c3a880b307e1 0x4c00486dd07a6)))) (q (q (q (w 0x2f8444d43f1801e 0x3c423b43f98742 0x2fe44e9440188de 0x273c1f285db087a) (w 0x184c3478401138e 0x78c3ad87430816 0x9ec13a85c7099a 0xf941eb875487cb)) (q (w 0x1d841f883f50dea 0x24007801307f2 0x1d9431d812e87cb 0x9fc37885cd07ca) (w 0xfd437a83f904e6 0x3c004801307e2 0x4be25383a10306 0xe820c1c35f05ed))) (q (q (w 0x744097807780ee 0x111c237412f8742 0xbde29886f283a3 0xb841afc3d90de9) (w 0x4c00780090e92 0xbdc25a42e1825e 0x16e409782e105ef 0x8b436084d50286)) (q (w 0x4c1d082250dee 0xbda170c009001e 0x50c26a82e105ae 0x89436086f70b72) (w 0x24009812f045a 0x2542097c3a1001e 0x127429581190226 0xbc4193811685c3))))) (q (q (q (q (w 0x3c00480130982 0x2e208bc119022a 0x1dc2e4875b0e86 0x2400982708173) (w 0x22dc3b242f7801e 0x2e42b982bd05ee 0x2e603b85c90792 0x464089817d05c1)) (q (w 0xc2442f841e82fb 0x13bc360804500b6 0x1afc4d686ed02fa 0xb5416e840f0d86) (w 0x1d641cd83c708de 0x44c2f7857d1596 0xdfc3ad87430232 0x1b742d880770b92))) (q (q (w 0x4c00484e50006 0x16e05c8757001e 0x4c02d82710ec9 0x1c6a02dc00f0012) (w 0x1b5c360822913f6 0x8b400780090026 0x78c2fa85788173 0x1c6c1e082a91002)) (q (w 0x120c2d88229168a 0x103c1ff80d30172 0x1b7423783fb0826 0x1d9427280030b2e) (w 0x16c05a80ad05ee 0x3c00480130b92 0x16e03b874106fe 0x1bd4056c3d30db9)))) (q (q (q (w 0x3c009800900b6 0xb4c47084a2816b 0x45c1ad80b98a46 0x14bc29687590ba2) (w 0x99c44a876913f2 0x10343b287110b56 0x2d423783fb0816 0x1d041bf81190226)) (q (w 0x4c004805b0dea 0x1dc2de84e5001e 0x14b41ad875881a7 0x22543b489f90a5e) (w 0x12b41f488f482fb 0x130418986f9158a 0x24009852d06a6 0x1d0c08c8115001e))) (q (q (w 0xb7616985bd0eb6 0x15b4349890903ad 0x282c31087ff0d0a 0x143c0358b4d0ed2) (w 0xb742aa8ba70a12 0x5f42bd85af0e36 0xb4c388803304ce 0x10341fe89c30eca)) (q (w 0xae4003892b0812 0x16c37a87410eb6 0x1b5c23783fb1582 0x3c004801301a6) (w 0xdfc03b85bd09ca 0x1ae221805b816a 0x4c03583d30de9 0x188a035c00f0012)))))) (q (q (q (q (q (w 0x6c5d540b584ee 0x24445728399056e 0x16944f2875b0e86 0x24ac019805b1826) (w 0x1b5c15c84db0612 0x1d3400780090026 0xba2069c37f00d6 0x102436186bb025e)) (q (w 0x304c184803301a6 0xae400189e51256 0x4c36b84db0b4a 0x1d6c3a1800f0012) (w 0x1ac3a6805b06fe 0x130405c811681a7 0x14b429787590ba2 0x1da422284e51702))) (q (q (w 0x23c2d586f5112a 0x102c388876504ce 0xfec1f38409081a 0x44c00780090026) (w 0xdfc3a18119022a 0x1ac3a6805b0e82 0x1c6a035c0d30906 0x100407682291106)) (q (w 0x11dc00780090026 0x144443e40b98b7a 0xdfc05c40d3856a 0x1ac02d80770e82) (w 0x1ae54282e480b7 0x16c3a4827106bd 0x1de00780130012 0x2dfc05cc3df0db9)))) (q (q (q (w 0x241d0822d0d82 0xbb208ac013001e 0x44c27686d106de 0x8a408a871a8227) (w 0x44c36b80770eca 0xe8411686c109ce 0x16c3a4812f0eb2 0x16e00780090026)) (q (w 0x248a03bc3ff1549 0x9fc30e41138b2e 0x16c1ee8754822b 0xc1168500822f) (w 0x45e1d081170e9a 0x2408b83d70de9 0x16c3aa800f0026 0xfec468848e8013))) (q (q (w 0x34a007c3b50ae6 0x176449f4013882a 0x68a069c40b00b7 0x1d1c37b411789a2) (w 0x174437c852f0baa 0x4641eb86fa8233 0x2418b8323063a 0xab423283ce8233)) (q (w 0xc8c18e8615055e 0x46608c83d70012 0xc8c1bf83d90395 0x4be0048317063a) (w 0x99c0becb531129 0x103437580170c76 0x27dc23783fb0816 0x116c37d812f086e))))) (q (q (q (q (w 0xc5c18e81190de2 0xf3c05680090646 0x173400482af055a 0x2e200bc1190de2) (w 0x5c54684e70006 0x241918317063a 0xc5c18e83230396 0x10fc46340ad8012)) (q (w 0x11d40d7840f07fe 0x2e62aa855d08ee 0x17dc128812700c1 0x8b44fb40618b4e) (w 0x2418b831d0646 0xee2056c0ad0d82 0x231a08cc5b507f6 0x101c1268255036e))) (q (q (w 0x6ec0a6412f8836 0x54c27a414d85aa 0x1bea0a9c4c1096e 0x6de1ff81a387ba) (w 0x6ee1bf843908dd 0x1b740db83dd0df6 0x9c437584e50006 0xc5c18e8017151a)) (q (w 0x6de05680090646 0x7f40e68b7d02d1 0x15e427782350d82 0xb6c1de82a90df2) (w 0x128c358811b003e 0x10fc5dd85b106aa 0x11bc53b85090a22 0xac449f85ff0bf6)))) (q (q (q (w 0x165c15582a10d5a 0x1bac27280030dba 0x5c54685bb04e2 0x241918317063a) (w 0x72e056837f036e 0xf1c15e806f0ded 0x11a416a8bad02a6 0x2e434488c70df2)) (q (w 0x300c29681af0592 0x1b5c28585550aba 0x17dc1dc857b0b62 0xfec20781190e36) (w 0x1ab4158837f0396 0xabc15682ab0542 0xc36e859705f2 0x2a3413886eb09ca))) (q (q (w 0xc8c18b831d002e 0x68c0db80ad0012 0x2a3427280030dba 0xc8c18b831d002e) (w 0x2b6208cc0ad0012 0x5c54680ad06fe 0x241918317063a 0x139400186dd0346)) (q (w 0xc7400b8a8d015a 0x54e0048323062e 0x157452181af00e1 0xee2038c5f30aaa) (w 0xb5457b41a38b6a 0x6bc05c88c708d2 0x12442aa855d024e 0x1bec36b837f081e)))))))) (q (q (q (q (q (q (w 0x1ab41dc83dd0b62 0x15b40db85970542 0x4642f885dd0ade 0x68c38d82710dd6) (w 0xc36e815307f6 0x5c54680ad09ca 0xabc1918317063a 0x1fba00bc0090556)) (q (w 0x17642828bb5025e 0xcc54340ad8a16 0xdfc49589c31866 0x2e615c840907fa) (w 0x4662d28301075d 0x11da093c2d50d7d 0x11da097c379081e 0x68e39881538206))) (q (q (w 0x882061c3f70185 0xcac16341b78496 0x75e1b983388397 0x93620589c708ed) (w 0x17212aca910d19 0x177c4ab405d838e 0x1ae435d86991526 0x270c02182e8838f)) (q (w 0x9c61bf84e91256 0x143c567818d0989 0x7a411042a18b32 0x9dc13e808a8557) (w 0x13a40e9855c855b 0xac629688b2855f 0x1e8a15bc3d70f31 0x17215ec79309ca)))) (q (q (q (w 0xc3ca405d86da 0xf5c1ee82dd8f2e 0xe64110821a85c3 0x14f45f842ed8aee) (w 0x193a17bca330a3e 0x65417b83110a6e 0x18a217bc48f0926 0x10340a943018046)) (q (w 0x14b41d289b4862f 0x17341c4844a863b 0x18ec2e683ec8647 0xce61eb826e864f) (w 0x9ba191c63b0645 0xad4499435b87b2 0xdbe1a9830286bf 0xe8622283710c42))) (q (q (w 0xc0c184803305d1 0x11141b8846e8773 0xcb6081832c87cb 0x2f4a1f3c1930929) (w 0x17b449043e98b2e 0x90c0e288e287db 0xa520e2c5e70c62 0x167c03b42438b76)) (q (w 0xecc2bb8b2680ef 0x260048760852b 0x1de200bc0170de5 0x1f2a1f8c777011e) (w 0x8941fac7cd0006 0xfe615c865487ef 0x32e1cb84030195 0x172401980311279))))) (q (q (q (q (w 0x101e4818826880b 0xa1a135c52704d5 0xffc5c744118012 0x10565c6847308ea) (w 0x106e56f81b91165 0xa2a210c6710975 0x10a4367428b8c76 0x24e2e480928853)) (q (w 0x282a218c5a31805 0x170c05a444d8b86 0x11462d08b86816b 0xa4a22dc5c9101d) (w 0x13e41a042938b4a 0xb362d182cc8683 0x35a231c4fb1095 0x135405e40d789c6))) (q (q (w 0xae2e4802a88cb 0xe7a0cdc5b90335 0x168c052439f8bce 0x46615c8118814b) (w 0x2b2055c13f0155 0x13a428a40ad89b2 0xa9e15382ec827f 0x95a038ca0900e1)) (q (w 0x139c434425782ba 0x288418042ed8f0e 0x2a3a180c3af0762 0x100c3f984511566) (w 0xc362cd8395061a 0x1144186848b151d 0xc362cd80030806 0x100e40984e510d1)))) (q (q (q (w 0x14fc15e893901ed 0x106434e89b70952 0x9c169888e81ef 0xc1f084a9044e) (w 0x2e00580168833 0xaf42d981310365 0x26dc25481e103c6 0x12f409c8151166e)) (q (w 0x3d411380270832 0x12042e5840301ee 0x2425489b70d3a 0xe542cd808f0b76) (w 0x3d61f080030986 0xeec1b28965004d 0x26dc24084c30952 0xc04784030d3a))) (q (q (w 0x30bc2ac857881ef 0x55422a82888263 0x1a7420180d501ee 0xe5404785bb0952) (w 0xf8407a80030986 0xfa40ca88ea81eb 0x206a07bc59704a2 0x3d43e64155811e)) (q (w 0x28fc0b441b38f96 0x153c1a78462844f 0x132c237853b0372 0x8cc10c428992ee) (w 0x13b44584365846a 0x2072201c5d10902 0x155220cc08f000a 0x106441644558682)))))) (q (q (q (q (w 0xd441a984ca8833 0xd3c1a684ca88c7 0x65c2888a1a869b 0x11c62ff85fb06ca) (w 0x11f63c380050eed 0x11fe18381cb0609 0x1f6a244c59d11d5 0xbb600182ed045a)) (q (w 0x22d2202c02f0809 0x122e2ce88eb0daa 0xec41cb83990359 0xcdc28344ad876a) (w 0xcde15c83b50cc2 0xcb220dc4410835 0xfbc0e28715086e 0xd6c3c9863b0e72))) (q (q (w 0x1e6c48a8654838b 0x14241a28075064e 0xd6c1e987950e72 0x7ba03ac3fb0bce) (w 0xdfc03a88bd02a6 0x7141fd87a3057a 0x17341ad863b0f26 0xd1c223819c80eb)) (q (w 0x2f8a0a9c5ff05ea 0x2ba43c5419d870a 0x17ec0fe8225046a 0x1c422380ed087a) (w 0x54c23b846f01e2 0xf7c3c941538f1e 0x1e8c2ae87a306fe 0xaf61e98794838b)))) (q (q (q (w 0x1e92196c3d304dd 0xe8403143398672 0xfec206856f0e2a 0x1e7c1da8661066e) (w 0x14241ad87930572 0x124c2e8813c80c7 0x4e40a181610f3a 0x10342e2821a870b)) (q (w 0xae424981190aea 0x6f41648270896b 0xd4c36185070d76 0x12d40b3848704b6) (w 0x1e7c286850f00c6 0x27943c683bb0f1e 0xb4c1c2804301ae 0x1e644e1837f1712))) (q (q (w 0x1e4c15c85bd0672 0x166413780f30f16 0x120c3d2835b09ea 0x2e2031c4dd02ba) (w 0x1e6403186550526 0xeec3c7879f0672 0x1e4c26e82b904de 0x9bc15e87a506b6)) (q (w 0x1a2c4df40638f4a 0x35e61983c48173 0x7140dec3dd0f31 0x142c26e83bb05ba) (w 0x102c15b41c580c6 0x7143cb83d30f2a 0x26f80c6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,6980034645),(2,16980287575),(3,4612194980717128228937),(4,163),(5,981897982155833478),(7,42540427780247549262988569820449505300),(8,119860593524871),(9,4612208498112274735177),(10,119860593524883),(11,9798992004),(15,802216581217963559589350285382),(19,109963377451062),(20,98967322140813),(21,15089860038491833032708),(26,981897982156128310),(30,13825794191),(31,1035941177416278159),(32,9076870068535266394247),(37,8412237773999182356521),(38,418865005472260125),(39,990895282651799685),(42,391858251249393671),(43,2150158270771006118244576951386156),(44,17046683688),(45,572025879736918108),(46,16040190086),(47,69826371108911),(48,563012082606710829),(49,6641386375018417913897),(50,981897982156013608),(51,3837138962656239214599),(52,31435023117832311015792677),(53,2150158273188931589491075288940550),(54,25389656068923176257732614),(55,14647106643980540108804),(56,20771682457756804775533610361434832924),(57,1008916280579440672),(58,631425893596614053498951835700),(59,563009333828001883),(60,292187097019033137788999819302),(63,62871780441304227248357521),(64,7674638263315883761806),(66,117110202761270),(69,32038784983802034472189980),(70,14295760968),(71,16979255381),(72,58830852202569),(73,51682885427219),(76,15033172020),(79,1139532215585603741),(82,563000534983155748),(83,3099179116718851145732),(85,14647246270964299276292),(86,314474553264290113420328976413),(88,572010484829118496),(90,69826370822199),(91,5192928284428645734132113135296674),(92,2150158272584468679683760567369732),(93,4501284810151336230941),(94,4058752127206894788649),(95,1153061707239112815),(96,75566055071188231870718099),(97,121508518387858),(99,270246217769000979),(100,1436706559140151340),(101,563001636575420442),(104,508960089374457885),(105,4686036006804833181781),(106,139651399532649),(107,292188005410719004115774095439),(108,563003285574426644),(110,990911775326224524),(111,37783285817029995511898167),(121,12282396724),(122,15100207189),(123,572025875844210733),(124,1008906378532282391),(126,3837377684775725768740),(127,15033172008),(128,11274715176),(131,139645896450142),(132,11274731560),(133,17614035657403322253988199937570127876),(134,9408979015304142626978),(135,222108194734179),(136,218259904036963),(137,563009333223923732),(138,572013781216305193),(139,4685981958111276490793),(140,3837377681477190885412),(143,14295105608),(147,1002763471676183598563062243394),(148,69824827269160),(149,10773348923201055662084),(150,10773389486384832880644),(151,563003284903239712),(152,166077403523367881697326399971855178416178),(153,436900846203306001),(154,851279296895164548),(155,1026915284316102788),(158,9076843046385531273315),(159,65799361937179488204363274760380432425),(164,9371648620262064889941),(165,17614360195764928077432756408097587204),(166,1182078345683406479799258878105598260983160838),(167,10847144912193109417993),(169,2152266935733928682311109079807728891539603484),(170,1139536064278200407),(172,19608263125813677294180403933310713928),(173,51682885550135),(184,14647097636781151133702),(187,4169432591649823129647),(188,122601385541687),(190,77380661434345524009861277),(191,105565935550637),(192,382836208453361669),(193,1035942826683719814),(194,3099179117818564100100),(195,508963938873499696),(196,102266259734690),(204,563017030140862524),(205,58830784634918),(206,62128917282833),(208,1463706163987136516),(209,9371648620262064881744),(210,40545916528950861375656165932198912073),(212,481942341511979081),(213,77380587539282836839481501),(214,262470492295739760873408970758),(217,123709421158592),(219,170158797070203461017491916287379673071620),(221,4169401060405856100425),(222,117110068740148),(225,9445872513899338244253),(226,54405831301730365830725673),(227,6632662411320140293001569326694466),(229,11953940565911451246596),(232,53332488618063),(235,20605326109423714648438051064108302364),(237,109964115378230),(239,38387933203293494263472198),(246,4280059002999605207060),(247,139100904914972),(250,4169401049959085973511),(252,16912449588),(253,9445881521098123124919),(254,309519165997544756919495245870),(256,32988905898004),(260,426024),(264,563000536661114948),(266,34088551759894),(270,531454996156563478),(271,12885762089),(272,2150098843603716459575852614696964),(275,292185283372026779165429907492),(277,1076490610653593680),(283,2535563671855190644012429787316228),(284,917558),(286,1148557008100139191),(287,9408979013656820613174),(289,17047404663),(290,67624126308374),(294,563003285440143392),(298,2576128492272046993798201285656620),(299,73752924114242076028510225),(301,4169459609948582707241),(303,4612194985665198686249),(304,139102583955648),(308,508966138500735024),(309,9445872497405053116589),(311,54405831301733664365609001),(322,8265145769249046364316),(323,1148524020670759074),(324,172884213794293714328713229763336450031660),(325,1148557007093506231),(326,117654791307305),(327,1148522920622260386),(329,3984965150914137202761),(330,35062575393970490674806804),(332,468412297619251205),(333,572008833883758630),(334,427876053151957025),(336,572019281996062765),(338,609136927596228781012104896583),(339,19608263083720390231737777557818490884),(340,30226798351064124178899015),(341,2150098842696874520912291057254404),(342,314468808837270880602240155676),(343,4169450593403479105577),(344,1076430138319487070),(351,3136216737647807332357),(353,9335034403677772824780),(354,11953940561512800755716),(355,11953940565911115702276),(356,279808000370424893023302664236),(357,30240126844950),(358,562979093835259945),(359,954875284611965060),(360,531476439183843350),(366,963886880570277940),(368,123707138572340),(369,14228553845),(370,12027664488512367419398),(371,12027736546106405347334),(372,12027736550504854511622),(373,68726725247027),(374,138546787311701),(375,3837251556495415623687),(378,68726725247036),(379,778600533172947110715081399085234777320967560874336698426),(384,20771540441269150579615138970130284616),(389,37783470284463585781850132),(390,4612190471619271630920),(391,1139514621251829917),(392,572019281593229374),(393,15053020595190753755202),(394,9408884439714182652111),(395,53332018855965),(397,3394583752918373408805),(398,69218936178211705030828084),(400,51682885427238),(401,77078356084376432981581986),(402,53332153114679),(403,631425893818038048723517841570),(406,139102516576308),(410,37480611392548597034950684),(411,2211045120614873819911350741155844),(413,76473561164705937688625340),(415,1139528367697477686),(416,37480722248663321169739820),(417,564567156693471051244407005341),(419,37783470270965980770877486),(422,69827377635407),(426,76171329691790631067287748),(427,1139516821281816738),(428,139103254085719),(429,139101711269940),(431,4280081520999218651209),(434,531458295094239254),(439,4095645602710534299716),(443,140202431144134),(448,3837359656632179826705),(451,21103644531929143198848045331077283846),(452,9408979014204631015586),(453,436895898602283028),(454,19275956084769023402556433813851054086),(463,9408979022451773505693),(464,314473646569884865102522949700),(466,1071983720276877513),(474,50583239688212),(475,563003286044188752),(476,807168341448901064183173947460),(479,522468140014272531),(483,51682885550102),(486,1153060608667254972),(497,1491011),(498,572010485164662857),(499,35062833733974058477264941),(500,69827377856572),(501,238715522013962260),(502,77380661402825826122817742),(503,9408979022452780179613),(504,1139528367697362984),(506,117661972824168),(507,117661972750440),(508,3984965149814021595209),(512,53332488618047),(513,1040457422434017446),(514,47832446869511),(515,1144030859423809591),(520,140200686117036),(522,20771337609746077662833545067477958688),(523,77078245444448234050519202),(524,139103657705574),(525,4686036009553343733807),(526,2150173130585465956269840052797468),(527,7423673909982550660257605707481129),(528,15436415081),(532,1139534415615606868),(536,68726724976693),(549,9445881522749001294014),(550,69825297080375),(552,68726725238869),(554,20605326119329653072569700807524859948),(557,391843407506776071),(558,9445881514501254799550),(561,69827377619015),(562,495452588557656105),(568,93547250055064311408840816876440678091962415661154326),(572,19275956037725488262696616445012508678),(574,756672912958324776),(575,802216581217963555740656402436),(578,633901772789241148365995319316),(580,32989040255012),(581,262463237633904823839481896966),(588,47832447107091),(591,1062977070777794724),(592,15302197353),(594,36876591371247083512586293),(596,13423149161),(597,98967321649204),(598,287234129043011769866463117318),(599,5922733506630612869701197491388420),(607,9371765713852376473685),(613,69827377872990),(615,4353940564784773193801),(641,12952928296),(642,69827377856604),(643,32039670540121858879045636),(652,563017029805056045),(653,13429788193594314358860),(654,1918587496001439842308),(656,13429788191944442740780),(665,454892702778163205),(672,30225949719762040749342724),(673,13503584176538181550126),(677,463901001410486280),(688,3726625148993387438100),(689,3800484189480675614761),(691,69826371108926),(702,463922444504735766),(704,1153060607593439420),(706,572025879535558743),(713,2656412220204165152772),(754,30830486416546749686530052),(763,563017031214342189),(766,4612194982366663966756),(769,563003285440069692),(775,69827377766455),(777,563000534513369133),(779,414377898519330836),(781,170158797759864815615706548080821821030404),(785,572022031244574779),(787,74357719596934553157623974),(788,262473514794756239832910438404),(793,1153061708313116862),(794,9298185943824139460677),(802,1751936540138848260),(804,1769950938648330244),(805,1787965337157812228),(806,4612100396326377136148),(807,279807395833728110513388732462),(808,1823994134176776196),(809,1842008532686258180),(811,4685981958661636603942),(813,68727664771132),(816,454910297112125460),(817,153825243944818340661019213899207897399302),(820,77380661434362020106969276),(821,2150187981331801415933833607741446),(822,311994441502579288907440308268),(823,153825243944835673332837173212984465571846),(826,3219749),(827,3252517),(829,3350821),(831,3252519),(836,1783483730447679532),(837,14352044320389790793794),(838,1819512527466643500),(839,1842030525603495980),(840,33853833920188962826453008),(843,3350833),(845,6571787943898795526732278374400004),(846,15436677225),(848,37480611392548597035008028),(849,3350845),(853,3350847),(856,3252549),(857,77078356151939224357576866),(858,3318085),(861,3252551),(863,14942340130748496445506),(865,14610298737421724516418),(866,224307217989731),(870,5963285945831363350983996258435077),(874,262463237855265752723526688774),(877,522450546083667988),(893,1008926177124515936),(917,454892702778335252),(921,727940178934492593807220351012),(925,9335178524913699397813),(927,423386197420032007),(930,309519165997544756919897989124),(931,69826371133495),(942,508967238280806473),(943,572025878662783005),(945,382843355748802580),(947,307042076661112988414421516332),(968,4686004449718382747689),(976,4686036009552672604239),(982,12282200092),(990,1499248),(995,3837377668281373466665),(1003,13423272008),(1008,19275956037725488262696618093675855876),(1012,4612194980714644938793),(1014,531472588946726962),(1015,563017031214735420),(1018,15033884768),(1022,69824827285557),(1024,32989040254996),(1075,1008898681883779112),(1079,454896551404675113),(1080,463924093772251215),(1081,126456051867702),(1082,116011228913830),(1083,572025880072405054),(1084,69827377741879),(1085,144296673138186089538664762078392423350311),(1087,69825297276990),(1088,51682885394454),(1089,531458844581601302),(1090,47832917008437),(1091,9445881522748330311893),(1092,4353895502397200211990),(1093,69827377725500),(1094,463926291520200745),(1097,98961684234292),(1098,9408979022452780179644),(1099,13540387581146570522690),(1100,117109263433768),(1102,1148557007965921461),(1103,6443139144),(1104,508967237945262128),(1105,6443155528),(1106,123709420126280),(1107,5132053815797784654234915712122974),(1108,12885590088),(1109,12885344296),(1110,12952453160),(1111,442408),(1113,572025880072536158),(1114,30240126828564),(1117,7379454290852376666167),(1119,100061195862070),(1120,69827377872958),(1121,30240126607365),(1122,42041906573270440252408935167459459104),(1123,262470492037476332793191841836),(1124,15302557813),(1125,1153060607526084765),(1129,4280099542543949438981),(1130,522464290582978580),(1132,391858251249369095),(1133,1008906380612730967),(1135,2271904730338006202848682145497134),(1137,9445881522749001547998),(1139,463926290647785513),(1141,522450545815232548),(1144,572010484829143110),(1145,1382790499314140931340552006288776257144504326),(1146,531458844581601318),(1149,3837377660034230853670),(1150,4169419053361002782758),(1151,572010484829167686),(1153,8523538487),(1154,436895898602479645),(1155,572024230804963383),(1156,3726683695789549985833),(1157,1026930679088848965),(1158,508960090381426720),(1160,454914145604223049),(1163,8412616117598292582454),(1164,4612235521359776161861),(1165,1144000075715584033),(1166,4169401049959085973512),(1167,2150190453584585897409895756611588),(1170,105563586043937),(1173,4169419070955336572998),(1174,382843355278901268),(1176,69825297104947),(1178,572010484694515741),(1181,9445881522749001547966),(1183,563017031214735452),(1186,67707446857794295153434766),(1187,4280027464057848479773),(1188,563013732343971899),(1191,554007631661555782),(1194,8486403092793753395252),(1195,572024230469492830),(1200,4353927054535982620710),(1202,69827377684535),(1206,9076870067985173766183),(1207,9076838540034976899143),(1209,4169432575156343152648),(1210,463922444504809545),(1211,69827377741886),(1213,16913170549),(1214,463918595878494230),(1217,572025879736934494),(1223,508966136420106257),(1224,15301681193),(1226,100063075033111),(1227,4169432579004164341805),(1229,990895283188768901),(1231,5132053810960900509431155993190494),(1235,105562780344361),(1236,77380661402821421431185430),(1239,13422633001),(1240,69825297047574),(1241,14942340133497879494722),(1243,15302459497),(1248,4612172464368527310884),(1249,4169432588350818648072),(1250,508960089911697440),(1251,68725181653069),(1252,9445881522749001416894),(1254,572022030372397118),(1255,123314603042287727034376258),(1257,53332421550112),(1258,53332421115933),(1260,1153027620231151665),(1261,14905536726140107472942),(1262,1148539965200285894),(1265,1010193228122421060965390368800),(1266,522470889196527684),(1269,633901768398830479986183807017),(1272,3837386691973973729321),(1273,423386197419933718),(1276,344406301240456781604946178421155097722960),(1277,454893802491289620),(1280,9408979023552426025150),(1282,69826907979835),(1283,69826908004411),(1287,123314344747336099095494722),(1289,572025879736918076),(1292,53331683303456),(1296,68727262240860),(1298,563013731270221853),(1299,9408965508355497582782),(1300,35667481111223211684913193),(1301,572024230804594735),(1303,572022030170726447),(1304,9408979022453853921468),(1305,307042983687519092713074475052),(1306,35062833733974056664997893),(1318,16912932988),(1321,1067478470777864349),(1322,860252403705200678),(1325,4280113054993441464356),(1326,9445872497403912167588),(1329,141295700902000),(1330,722988418703555085364703068164),(1334,302093037177397447633133781013),(1335,9445872501804106219677),(1336,3837359659931050491912),(1338,468396903785209861),(1349,2150190453584401461496005454520324),(1350,981902380337037398),(1353,119688342092277903713206338),(1354,7423673909982550660257605573017646),(1355,4612194982366664065072),(1356,123158255108150),(1357,1108007568553951303),(1358,9297978721614351212598),(1363,562982942461566996),(1364,990904630581108881),(1365,906210194015744717419274641447),(1367,53331616145440),(1368,277331515718200808123054522372),(1373,8744279165676485886020),(1375,9408979023553499766974),(1376,508960090515644448),(1377,4169450606599229276177),(1378,15089819494550180372486),(1386,572019281593180192),(1387,572019281593180189),(1388,53332488675408),(1390,508960090515800137),(1392,1148557007496159389),(1393,572019281391935567),(1394,454914145604149268),(1397,34088551882774),(1400,4612208489316181753924),(1401,1107986125593821247),(1402,62128917299217),(1405,68725987008541),(1408,1472713363241877508),(1410,35667591764654508822978615),(1412,67),(1414,981901280825409620),(1417,2576128490155799620174094440783916),(1421,423386197889835030),(1424,1008928926910300366),(1426,16040902799),(1430,1062977070777532485),(1431,4612194982366664163364),(1432,53332622876701),(1433,69825498677277),(1434,69825498619933),(1436,531458295094239270),(1438,1130538761300140230),(1442,40545916528950861375656165932198862918),(1445,77078356151936474907336882),(1446,9408979018054733668509),(1452,16912449590),(1456,1148557009173881015),(1458,34088551882790),(1460,876598),(1466,17047142519),(1468,14362787959),(1470,508963937866604583),(1472,20605326119329653072614739004164243522),(1473,1139514621787815964),(1476,454907547729051716),(1480,252559716987521837668862312452),(1483,35667149065323534828748807),(1486,8412679160296561352741),(1487,2150158272886700134584118252052486),(1490,19275834343267866352692088810019897350),(1491,4169459613798484222000),(1495,17047535735),(1498,38387896309805347112812623),(1501,119687567288493311217205314),(1507,9076870068535266394151),(1509,572025878663061566),(1511,4612194981816908029993),(1520,463904850171043881),(1524,563003286044237904),(1525,69825498677328),(1526,563013729055580196),(1536,563013732344258651),(1539,508967238012370989),(1541,4501284810151336255514),(1544,37783433390990833404936269),(1546,60482389106810409663770859335569694761),(1547,563017029469773901),(1549,1139540463197888669),(1551,138551418126390),(1558,468400752277233669),(1561,508966138500735047),(1564,15302320228),(1566,139650929770550),(1567,17046683702),(1570,12952928310),(1572,572022030170824763),(1575,14610330271413866733609),(1576,13429788191944442880044),(1577,119688268305299409180672066),(1579,15301640246),(1583,442420)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfe4138c3d90f25 0x18c28584dd04de 0x7143cb83d30f2a 0x1e540038270838b) (w 0x1374170400787a6 0x9bc003879884df 0x18c26e83a705ba 0x1e2c037821a800f)) (q (w 0x57c2ee8225189e 0x270449f82eb024a 0x142c26e878f0f3e 0xf4c3cb85bb038a) (w 0x18c3c680070f2a 0x30cc48e8892824b 0x177424888c702ce 0x13743c7879f0ada))) (q (q (w 0x7140e981cd0b3e 0x494207850b00ee 0x1e2a137c00700c6 0x8d42dd82250fda) (w 0x9bc3f7808b0466 0x74c0e6879f0826 0x1e541e98797038a 0x494031878d000e)) (q (w 0x1e0038795037a 0x18e2858077139d 0x1e8a045c2d514e1 0x19d42574125800e) (w 0xba426086b90272 0xc0c022804305a6 0x6f61bf84a71386 0x17ea0e2c5e70c85)))) (q (q (q (w 0x8d6207846f065e 0x9be079860f0f15 0xe4c2b98a9b0965 0xade079822e84e3) (w 0x2faa15ec26f0f31 0xa407042e186fe 0x6f428482b30946 0x120446381d3055e)) (q (w 0x14b429b85350ba2 0x45c22689f90f3a 0xfec20483fd08d2 0x1e942d581ef05c2) (w 0x1e3c3cf8715057a 0xc16e878b0b7a 0x12ac003879b0f2a 0x1dac3d1837f01e6))) (q (q (w 0x1e643d18ad70f32 0x5040218a64822f 0x1e2c3c786770c96 0x45c56a41bd81e6) (w 0x95208bc7990f46 0x144c459827d1822 0x2d420585d90a0a 0xd6c18e87a51182)) (q (w 0x1e3c3cf81170f26 0xb8c3ca878b0b7a 0x12ac003879b05ba 0x3cc3b587990f46) (w 0x1a3c07889e2816b 0x17ec0cb827b0466 0x1e2c3c7879f0bfe 0xd6c3d2840b01e6))))) (q (q (q (q (w 0x1ac462740f18f26 0xc040118187058a 0x176c2ee83b1075e 0x40c0a941178ade) (w 0x1dac0e6855308ee 0x54e1ad87a50816 0x11ac14c89d30e89 0x17ec22381530ab6)) (q (w 0x102c3cf8007022e 0x12ac3c9835b0f4a 0x1e720a9c76b0f46 0x1e2c09c81430806) (w 0x1544033425581e6 0xebc01181530a82 0x8542bb81eb0762 0x45c2fd80f1042e))) (q (q (w 0x12ac3c585bd0f3e 0xd6c3d2840b01e6 0x1c3cd879304aa 0x1c2033c76b0f46) (w 0x17ec17a8113019a 0x102c12689c70a22 0x17ec2b7830080e3 0x1ad434d40cd88a2)) (q (w 0x4b433986790d16 0x154c0b68169003a 0x19c2378375019a 0x1e94205825500e2) (w 0x1e3c3cf879306b6 0x1e8c25580070f36 0x10f423740678ed6 0x11c2038c37f0816)))) (q (q (q (w 0x10040768103048a 0x1e2c2de878f0f3e 0x111c237847701e6 0xdfc205846f00e2) (w 0x33628982ae80e3 0x1e9203ac5ab00e9 0x1e9c033807500e2 0xb743cd82b7016a)) (q (w 0xb8c3d184ab000e 0x1e3b587990f2a 0x1bb400f82db0a85 0x10e45dd86bf0d62) (w 0x2aac59c4067887e 0x231c35f89490dda 0x11bc1fd83ff034a 0x15742aa81af00ce))) (q (q (w 0xe9c2de878f0f3e 0x3343cd85b10b2e 0x19e079878b06fe 0x101402280930341) (w 0xb54045843f003e 0xa409a80e080e3 0x270c24082b30946 0x7c00c804512aa)) (q (w 0x1b0c38a86b1037a 0x11bc1fd83ff0826 0xbe43cd879f0126 0x1e2c3b5837f00e2) (w 0x85200cc78f01e6 0x73409d8ba70372 0xaa41e180df03fa 0x2eec358801f077a)))))) (q (q (q (q (q (w 0x142403880190872 0x16f43c7879f00ce 0x1dac3c58597074e 0xdfc3cd85b101e6) (w 0x642078ad88033 0xf4c3cb87a306fe 0x1c09283a71126 0x1e64137876b0f32)) (q (w 0x1c19687a50956 0x1e5a003c78d045a 0xf741eb879501ea 0xc7c1f64007800e) (w 0xa61b3803e8033 0x1884127834f1625 0xe5c195880110fe 0x28448283b50ade))) (q (q (w 0xfe206846f0b6e 0x20a2033c13b044d 0x10ac546407187c2 0x98c00340758846) (w 0x2d619889188117 0x3c62e585ed0c61 0x2c4a079c00502a9 0xeda089c87f15c6)) (q (w 0x25bc2ad411786fe 0x77c4ab41258606 0x4d60f582aa825b 0x54e22087a102b1) (w 0x55641a82ed1049 0x2c4a00cc45f0031 0x3dc2ce8977046a 0x23c41140f78bb2)))) (q (q (q (w 0x177432d4159800a 0x240c41941a18496 0xd940d88334834b 0x2ac20d7c21b0432) (w 0xbd424681bd8666 0x28c1088613014a 0x102c0cc864d0ade 0xf7c41140a583c6)) (q (w 0x2964348811014a 0x58c34481711169 0x220c10d81b10282 0xc4ca81e30b7a) (w 0x217440883d91066 0x944125820d0fee 0x47c4118869014a 0x6c40a540a58a06))) (q (q (w 0x78c2de88830436 0x5641ec8832823f 0x2102052c811014a 0x29640880a507c2) (w 0x2940a5c229000d 0x108400140a5988a 0x16ec2dc882c82c7 0x20dc07a882683bf)) (q (w 0x1c8407a871e83d7 0xa2407280ca844f 0x25dc6248473046a 0x14140cb85d90892) (w 0x91620585b70b36 0x1c7a126c431118d 0x20a2127c40b0826 0x3cc415425586b2))))) (q (q (q (q (w 0x9be1b1839081e7 0x9ba144c45901e1 0x296c20e426f867a 0x109c2198b0c8553) (w 0x23c06c82ec8557 0xabe21c82d081b3 0x852126c5f70499 0x8341f18219026a)) (q (w 0xade2a2845c826b 0x8341f18251036d 0xaf604d80a3036f 0x1dda06ec43301b9) (w 0x7f2168c7750572 0x4400541e983d2 0x23c3e6400b802a 0x118447140118f96))) (q (q (w 0x15d446940158a8a 0x2fa216ec219026a 0x10cc00542eb8872 0x10bc0054301884e) (w 0xe54578431d884a 0x2e9428b86c2863f 0x25c04e88d90c96 0x200417a856f0bb6)) (q (w 0x78c12986130cb6 0xd2c4a742f58b2e 0x16f412982f50cb6 0xcb657d82ec8657) (w 0xcb2197c4371661 0xcb61d3877907e2 0x10341ec890d0ee9 0xcb619681030f0a)))) (q (q (q (w 0xcb43bc8afb08f9 0xcb6196877707a6 0xd8c37f81dd0101 0xa1c471819d06da) (w 0x19422584610f0a 0x1cd41fd8433084e 0x2b841f885cd0c76 0xdfc1ec8774833b)) (q (w 0x18ec471852d0aaa 0x27642ab41dd8b9a 0x9ac2088abf0a5a 0x774230845f00ca) (w 0x2b841f885cd09b2 0x99c31d83cd0a12 0x6741f785ab0efa 0xb5c1ae40658f0a))) (q (q (w 0x10040768882833b 0xdfc23781dd88ee 0x102c1ec85bd0eea 0x8a400380650f0e) (w 0x8a41e987768453 0x1e2419687130f0a 0x1dd445d814c8453 0x8d41ef87810ee2)) (q (w 0x27cc10c856f04f6 0x1cfc1e482af078e 0x110c05987771102 0x1e1c2cb85bd064a) (w 0x1c4c114877900ca 0x1db2032c789065a 0x194456414d844a 0x3d41eb877880cb))))))) (q (q (q (q (q (q (w 0x1dda135c7770453 0x2262196c0f507ba 0x8a43bd433180ca 0x196198877700ca) (w 0x222a114c3d70ef5 0x231a122c40b048a 0xa04072834d0196 0x11cc2378235032e)) (q (w 0x176428288770cb6 0x11242cd8a050816 0x21e403240cb8b6e 0x1942248281915a) (w 0xff4589814c8663 0x188429a854f08de 0x16dc3c087710c4a 0x536287850d00ca))) (q (q (w 0x17842ef861905ed 0x159c13f88ae85ef 0x1dc4101848d05ee 0x15c428685990f02) (w 0xbde03284d9029a 0xce629b8a2f0ab5 0x143c3c082f70d42 0x5342b789050bc2)) (q (w 0xbde03285b709b2 0xdd42a7805f0c9d 0x5342ef85e105ee 0xfc411480650ee2) (w 0x1de202fc787074e 0x1ddc23e814d87a6 0x1de202fc50b00be 0x11f217bc7770006)))) (q (q (q (w 0x28ac2ad433d8006 0x1440f434b8a6e 0x10a4142434d90c2 0x112c4e485230556) (w 0x227431d8a310b96 0x98c48188270712 0x1d342ca82e31192 0x96a131c003000a)) (q (w 0x24ec411852d13b2 0x172c3a6810d0c76 0x206c05982dc8557 0x9cc14383890316) (w 0xbec48442dd8e9a 0xf1c2aa881b0ae6 0x142429180070792 0x2c1e6873b0166))) (q (q (w 0x10dc12a82890852 0x272415588230a5a 0x172c16e893b0896 0xeec31d810d0bce) (w 0x1d342f7834d0b76 0x101c1318003000a 0xcf2131c003000a 0x98e2f78263045a)) (q (w 0xc22155c1030e3d 0x1a16ec0b506f6 0x16bc003420b8416 0xbee2da800685c7) (w 0x1a19ec5b3000d 0x7c400342238446 0x97612e800683e3 0x1a0fbc1f7045d))))) (q (q (q (q (w 0xd0c003422f84da 0xd0e52e800684db 0x14ca003c8cb000d 0x251a160c2c111aa) (w 0x4840db434f83c6 0x23d440088b50152 0x7540b743539106 0x734177435b89ce)) (q (w 0x51c419812b09ca 0xad435f88c70cf2 0x1f9c41784ad0572 0xec41cb83b5004a) (w 0x64c12488a50b36 0x52c0508617069e 0x10b403a82270692 0x205c2cd833f07f6))) (q (q (w 0x119c0384075844a 0x284537822680e3 0xae424785730cc2 0x205c2cd80f309be) (w 0x1424038814b100a 0x51e03a863f079a 0x95c384838f00fd 0x8b416181890ef2)) (q (w 0x183427285e90bd6 0x51c2d585251066 0xf3403888050ea2 0x51a038c0750c7e) (w 0x18fc1e680710a46 0xd3c113407180ea 0x52c038824704ce 0x89419f88170b36)))) (q (q (q (w 0x1d6017821a80e3 0x5540a582bd06a5 0x1de440b8b7900e2 0x1fe41787b3045a) (w 0x1ecc03f88f50295 0xeac32d407f96f2 0x88436285dd01be 0xb3443781410ca6)) (q (w 0x2f8440080a30136 0x52c2cd81e311ea 0x5543f3882f00fe 0x205c5bc87b300e2) (w 0x29b203fc22d0ef2 0x1774562865b0d8a 0x86c11081410286 0x28c04d82cd10de))) (q (q (w 0x20bc0a581e31002 0x1ecc03881550fce 0x1de440b859b16f2 0xc2c2524147845a) (w 0x22d40888121054e 0x94415e868913f6 0x6c40a581430b36 0x1ecc0388155105e)) (q (w 0x8b43bc881716f2 0x51e03f81470466 0x51c10d81e30295 0x1a320a3cb790f66) (w 0x6c6328827504f6 0x89e3d980a9028d 0x2bc11381810361 0x51c107814b059a)))))) (q (q (q (q (q (w 0x1ecc116877900fe 0x55440b87e7105e 0xafc100407180e2 0x894038407f8146) (w 0x4e4152849e80e3 0x14242ad83070afe 0x95c0b682b30236 0x25cc1ad898f0706)) (q (w 0x139417c81d5008e 0x25b4183404782ba 0x714319414782da 0x27720e2c5cb0c6e) (w 0xbc423083150b1e 0x83e20982f483ab 0x83c21f832b08dd 0xf8c209865b09fe))) (q (q (w 0x105a107c253041a 0x97410542278a5a 0x2943ec41f183e2 0x976481881684a7) (w 0x85e10b857513e1 0x13542dd880305b6 0x8b43bb42a58286 0x227a153c82309ce)) (q (w 0x119c40b82a704c6 0x23c1764263903a 0x50c2e38216854f 0x9cc05f80bc842f) (w 0x138c08c40bf842e 0x7b62d481ec842f 0x38e07180e50431 0x3960a080af0435)))) (q (q (q (w 0x20d20a0c14b0f99 0x1de45ce83530712 0x22d41398751105e 0x6e447a42bd8b7a) (w 0x156c15fc5bd036a 0x270a161c4e7039a 0x30cc00f42ed858e 0x29d408e81b0803f)) (q (w 0x78c2ce88010406 0x15d451487e085eb 0x804102811d0242 0x5de0e681768617) (w 0x2de2f3862b016d 0x22ba195c2a708f9 0x1943b74353841a 0x22bc195896506b7))) (q (q (w 0xd8e1e8877906bb 0x1dba1b3c0330ca5 0xd8c3bd832b0662 0x71c172414d829a) (w 0x1554619837f06fa 0x1c4a0e3c4cd0a5e 0x18440458267120a 0xf5c3bd81c70a12)) (q (w 0x4b42eb856f0076 0x1e04266865712ae 0x16fc0a687770ee2 0x1e1c2d5876f0ef2) (w 0x5343bb8983054e 0x1572045c35b0f0a 0xa043b7412d93b2 0x175c29a8130838f))))) (q (q (q (q (w 0x23aa098c611114e 0xafc463818f031a 0x14242aa855d0a6a 0x1c4c1fe82670262) (w 0xdfc1af890508de 0x1941eb844d0ef6 0xbdc2cd87710f02 0x78c2de814d0eee)) (q (w 0x22d40c987628263 0x10241d483ab0226 0x1dec1cb837f08de 0x1dbc03283d70262) (w 0xbdc24187710f02 0x1ddc3ba87850952 0x1e1c2d5808b029a 0x4060848101038e))) (q (q (w 0x4260a683d907e1 0x1942db82b10749 0x1882089c1090f0e 0x1dec20585050a9a) (w 0x44c3bc82f701ea 0x16dc08487870bb2 0x5343bb80650f0a 0x1dfc080876f0213)) (q (w 0x2cb41d7408b8116 0x44e1bf875c8203 0xd6c04584490451 0xad41bc83028263) (w 0x22c07a8866831b 0x5343bb81310ef2 0x4c60a6826a8117 0x71e2ea83a3079d)))) (q (q (q (w 0x8a647a80371105 0xd6a135c5710c25 0x28c58042818c2a 0x270c1dc83990066) (w 0xad41af818d076a 0xb820c6c37f0b52 0x1dd4098877b07f6 0x22e04582810f12)) (q (w 0x4c62d481710959 0xf64045c08b0f09 0x4240b142818ef2 0x1dbc03282810882) (w 0x426045814d0eee 0x58e084832d0ef5 0x1dec0b183d50ef1 0x75a045c08b0212))) (q (q (w 0xd9c181410986fe 0x1dec1bf89c3141e 0x840a5809b07ae 0x15b42b98bb50cc2) (w 0x1e0424783f9092a 0x1ddc16885a50ee2 0x1df43ba84db029a 0xf643b785b70116)) (q (w 0x2a4c0b8833682c7 0x121c00e805f088a 0x5343bb87710f02 0x17e045877d0a1a) (w 0x5c42b683a10d85 0x1e0402f82950926 0x279428685b70ee2 0xc0c4e180330b4a)))))))) (q (q (q (q (q (q (q (w 0x1df426d82d106fe 0x5343bb87750116 0x1e1c60d877b0296 0x1dbc0b185090a16) (w 0x17e045877d07b2 0xd6a0b1c0a30581 0x184202fc78500be 0x75e2eb856d1576)) (q (w 0x462140c19707cd 0x15b41d042958636 0xac624a84931466 0x22c02f84a105ed) (w 0x2cd43bd405f829a 0x1de40a6877707ae 0x1c4c3b7806506ba 0x13ac177405f80be))) (q (q (w 0xe9c047807080cb 0x536116805e8117 0x15cc0f5861f12e9 0xa9423289f1017e) (w 0x134c0bc822d00be 0x1c4401826305b6 0xf8431f83d70116 0x6a4424408b87ba)) (q (w 0x9d44424179901a 0x32e58480ca8353 0x484185891f172d 0x15ac2ba81e503ce) (w 0x8b626b82050402 0xd9a131c4c90525 0xa4e18483030036 0xc0c00d80330a39)))) (q (q (q (w 0x2a743d842a58612 0x209c04788368583 0x1ec407a87b285a3 0x8943d942e58f6a) (w 0x2b5c28d42ef8116 0x191435286e10506 0x13ac0b780430c92 0x23ac40b83df100a)) (q (w 0x4740508097013a 0x1f9c0ba83eb0322 0xbde39084830b3a 0x11fc0ec803b00c9) (w 0x13ac02183811386 0xb1c32283df100a 0x28404b809d102e 0x79434b86b5040a))) (q (q (w 0xd0437086e50dc6 0x99c39082f70a42 0x120c2ce87e70bde 0xd02032c2ef1052) (w 0x20dc24185ef04f2 0x16ac28480651462 0x2a4c4ab814e813b 0xc4324864b0cfa)) (q (w 0x139c0b7801b02d2 0x23ac2b881e71066 0x64408e82010406 0x1945188837013a) (w 0x14242ce87e7105e 0x6e17788290b56 0x179c0fd828b1641 0x2012018c63b05de))))) (q (q (q (q (w 0xdf4199802f0612 0x205c00d82f507be 0x50c5f0821b012e 0x1ecc0f18801069e) (w 0x69c39084190062 0x91c1ab8267021a 0x20bc2848a310c12 0x179c2ce87510fce)) (q (w 0x139c414863b0b56 0xbd200dc2ef1066 0x50c5f0809701ca 0xc43d981e31002) (w 0x20cc27387e7105e 0x10641338721048e 0x11ba017c751021a 0x18cc21b8475019e))) (q (q (w 0x20141bf85550a5a 0x2d82018c72107be 0x1ecc0a284b10a5a 0x81440084790aea) (w 0x69c12387e7105e 0x1064133872106ae 0x139c3a8810d03be 0xc2032c59d1066)) (q (w 0x28440b88870a12 0x1c840ef802f00ca 0x994133810d050e 0xbbc414863b0ea2) (w 0x4b2017c83309ce 0xe241ef880506fe 0x20a4419863b0ea2 0x16b4518850905de)))) (q (q (q (w 0x19c072848a8063 0x1f9c4178031173a 0x78c570872102ba 0xc741458b790f66) (w 0x139c01785ad112a 0x88425840319066 0x3c429687b30832 0xa1421a8633047a)) (q (w 0xe245188895068a 0x4845ce82490b56 0x7b42b485730732 0x10341c583eb0c2e) (w 0x1d443f3882f0e42 0xbc414863b02ba 0x139c1778031102e 0x2ce435040659066))) (q (q (w 0x172c20c8a290286 0xc041d8844b0ae6 0x4742d5889507f6 0x200445a82bd01e6) (w 0x16740ae882f13f6 0x205c017863b0bde 0x31441984e70062 0x16ac079409d80ca)) (q (w 0x33e31d83ef090a 0xa2c2b4809d0f65 0x33c1fd83010762 0xc440b859d00ca) (w 0x164a032c83309ce 0x2b0c0a1837f00ea 0x72420c855d0a96 0x6c225829f0b96)))))) (q (q (q (q (q (w 0x20a431d87510712 0x20cc27382ef005e 0x78c5bc809b0146 0x205c03282250f66) (w 0x414384401b8062 0xd841b584730102 0x18b42088297086e 0x10642e585450896)) (q (w 0xc0400d882b11ce 0x20a431d85e707f6 0x1c8411287b305de 0xc440b80650142) (w 0x194050872102fa 0x18ec0178031102e 0xbe58482448037 0xc6401840d0e39))) (q (q (w 0xa032c31f054d 0x114c1e4407589ce 0x27626680028103 0xdcc0e583c10cc5) (w 0x6dc16186af043a 0x484091810b0c8a 0xe740f185bd08b6 0xc12067c24b0736)) (q (w 0x11401182dd024e 0x22d403380a70d1a 0xe6c036824b019e 0x1674584856f073a) (w 0x16f4166845b09d6 0x176c35f406d83c6 0x1b1416a837b0af2 0x50c18283090bfa)))) (q (q (q (w 0x33e0228a750046 0x17cc35f837b083d 0xaa2078c5d90bb6 0x1b14285893f1802) (w 0x25f41a880f10af2 0x192c03780930796 0x1a3434786ef019e 0x19c4758bed0d12)) (q (w 0x116c275859d116a 0x1be0f185bd059a 0x15e42ec83471529 0x126408886ef02be) (w 0x78c08586890d1e 0x5b2067c1230242 0xb0c09d81cd05fe 0x2c2416d81a9019e))) (q (q (w 0x16f416684eb0b3a 0x188a078c06d03c6 0xa543e341278466 0x27ac15c85610756) (w 0x5160108184825b 0xcfa0a7c5e70cd1 0x2a0b7c7b3000a 0x3720bec45f08c2)) (q (w 0x109c01a40dd8632 0x175457940358866 0x64619b8262830b 0x1e420d3c2a70699) (w 0x173400c41b78b86 0x72e2d18bec8033 0xa9a00ac5cb0029 0x179c19341d9982e))))) (q (q (q (q (w 0x79e2e0841a83bf 0x19b2069c0d3054d 0x16f411441fb89f6 0x5de2688176843b) (w 0xa9a114c4df07f1 0x13ec46f4263861a 0x2e615180b884cb 0x4a0b1c5a902c5)) (q (w 0x16dc05640138b42 0x75e2af81d6815b 0x42a13cc4d9165d 0x2c240d8410b8242) (w 0x9c62b482708363 0x17a142c4ef00bd 0x57409b405f82a2 0x5460ae84f4826f))) (q (q (w 0x7da143c15d09e5 0x17040a9415d82ba 0x3ec13d841482a7 0xb2c16680eb04ea) (w 0x7de0a181e317c2 0x46430181ff15c9 0xefa0ffc2b90816 0xb5c0c8428b8b36)) (q (w 0xa5617d820a8323 0x1b3214bc34b118d 0x19fc0558001008a 0x2ae11287d28003) (w 0x29ba151c0a31721 0xa7c18081bf0356 0x6ae133893b0896 0x14b42ba8a55144d)))) (q (q (q (w 0x50c2e380bd13e2 0xaa63fa88da837f 0x1f3c112827b0f69 0xb0e1ef8806857b) (w 0x73412f81b511f5 0x1ed409d8b64836b 0x1f3c0a582bd044a 0x8c45a425f81fe)) (q (w 0x1b40374025804a 0x2a9c125810a857b 0xaf440342dd916a 0x20f43f5848b07be) (w 0x97c1dd82551086 0x1d440c81e308b6 0x201c16a847e857b 0xf7c3578511046e))) (q (q (w 0x19140538431144a 0x48c090810b02c2 0x165c41e87eb057a 0x97c1dd82551086) (w 0x20640f1845b09ce 0xb0a11bc2cb00ea 0x954421883d01e2 0x3c603a88190776)) (q (w 0x3c40e5806f0cd5 0x24c1ce83cb06a2 0x20f43f58237012e 0x116c03a825f0b76) (w 0xeec12a8843059a 0x61c067406f83c6 0x57c1258093073a 0x1bc45a8aa705ba))))))) (q (q (q (q (q (q (w 0x139c16680b30596 0x20f43f581e3029a 0x52c12f85970b76 0xeec12a8843094e) (w 0x92c36d406f9082 0x3340fd8554812f 0x1be0378a98819f 0x2a62078c22501f1)) (q (w 0x52c2dd80f11112 0x1f3c0a6806f1076 0x53c22f86fa80df 0x43400a85ab03be) (w 0xd6445140f18eaa 0x61e1808a6e81f3 0x19820fdc0a10e46 0x20e415c81fb001e))) (q (q (w 0x3c1e98818801f 0x3c43aa810d002a 0x95407888390b32 0x48453a88b4801f) (w 0x2f8416680f18362 0x2a405781e30286 0x7ee48583b48363 0x48c050840d0c2d)) (q (w 0x211c5f0823e846f 0x52c096814c847f 0x97e17c89b7109a 0x1f2c04582250f61) (w 0xadc144800a857b 0x20c137807a8513 0x14b459288a10392 0x1844187871880f7)))) (q (q (q (w 0x2032041c3fb081a 0x1bc414426f8122 0x1ec400187b2856f 0x26c1d682928587) (w 0x6b400e89c28527 0x2bc05482f58ca6 0xa4c40088b5035e 0x274c557840d141e)) (q (w 0x8341f185bd08ee 0xc4a17bc37f03c6 0x10241498c070a62 0x9d4200811f07fa) (w 0xdfc10683e301d6 0x47e400809b00fe 0x283c0cec5310339 0x3a40768ac508de))) (q (q (w 0x200408f8aeb043a 0x47e1bf820d07c6 0x1a820c7c18f132d 0x283a17fc27504f6) (w 0x24b217ac3fd05ea 0x283c0d682f50526 0x2a423783fd033a 0x2bac10e80e901da)) (q (w 0x40c08f818f05fe 0xdfc10683e305ee 0x1f4c3e487d901d3 0x22ac13785ef0f96) (w 0x16f40ee411f8d3a 0x102c1bf8117035b 0xc163e487d903bb 0x22ac08f87db0f96))))) (q (q (q (q (w 0xe5c0848308823f 0x22d41da83b3003a 0x8341f180a3004a 0x47c3e7401d8b3a) (w 0xdc40e841098412 0x6b60d6846e823f 0x42608483d70365 0x422064c0c90505)) (q (w 0x230c4e14109829a 0xf640844025804a 0xc2e1ba8a1883a3 0x2b62186c3990949) (w 0x21c40118629138e 0xbe4131806501b2 0x102c1ca87d50b3a 0x1f3c26684c702aa))) (q (q (w 0x6cc1fa80110f9a 0x1f2c0e881090fa6 0x2a084c14d0412 0x179c19180190386) (w 0x2a0e8c0090c76 0xc8c2d58019029e 0xb0a18cc0090c76 0x274414431b90e6)) (q (w 0x3d4038409d9076 0x924063864a863b 0x3444ea88c70d86 0x1f22063c1030616) (w 0x252068c17905ee 0x192404d83990152 0x41401980490cb2 0xdfc5c489c301c6)))) (q (q (q (w 0x1f2448587d1003a 0x5e40f185bd01a2 0x10340fd40338fb2 0xc1401940498142) (w 0x130c14280338092 0x2561f187a90f9e 0x12e425e82f300b9 0x2514382403d807a)) (q (w 0xbdc08181050e32 0x17613787c903ba 0x179c2d5805f0105 0x14b43ed85090972) (w 0x2e9c0ee81ad0aba 0x1740e487c906fe 0x120418a85cb007a 0x17e0c6876680bb))) (q (q (w 0x2404a805d0f51 0x1f2202ec7d90212 0x17602e87d909ca 0xf8c02e89b70065) (w 0xfd2019c7cf0f52 0x1763e487d909ca 0xf5c019c3530066 0xf64019c0330366)) (q (w 0xd4c19287a8812b 0x25604a87cf0f9a 0xcc04a83d50365 0x97c4344033829a) (w 0xbda04ac61514c6 0x16f410d8b6501d6 0xcbc39640d183c6 0xc0421a40e383be)))))) (q (q (q (q (q (w 0x77c359814f08be 0x54004810d0b56 0x18ec007414f8c76 0x822007c84109ca) (w 0xae409240338066 0xcc3e5417986fe 0x10c40e788c68067 0xb1c2858a9700c2)) (q (w 0x1b0c35886bb0772 0x6b4185812f07fe 0x1394012837f020a 0xce0a6803280c3) (w 0x18c2097c14d0f95 0x2fc13982d3167a 0x81205fc5cd17c2 0x8cc37281cf8526))) (q (q (w 0x10040648c5103ca 0x158c2aa8c0702ee 0x18dc3e4852d06fe 0x17bc2cd86151402) (w 0x2da42738b090bce 0x158c3db41fb84e6 0x1ea45c187af0632 0x79411981ce8437)) (q (w 0x10040ce80c9141e 0x1cc1bf80ef02ee 0x139c584859b0f92 0xa0c3558a0e8193) (w 0x5d40b98401033a 0x1cc064837f01de 0x2cc410d82250f92 0x2c2430a81fb086e)))) (q (q (q (w 0x1552039c5cd16d2 0x179c2848525044e 0x5ec03d84168193 0x1f241bf85e70106) (w 0x46c2b7810081df 0x4060f282030482 0x5ce2e6807b0c6d 0x71c014818300f9)) (q (w 0x14406d80c3001a 0x91c3088173051e 0x11dc23780e70202 0xa1c2f3823101de) (w 0x241bf80c90b56 0x158c3e880470e0a 0x17342cd803309ce 0xb7c0fa400d8f92))) (q (q (w 0x28412484788053 0x2c242cd800d0e32 0x1f24014837f02ee 0xc5c350400d8066) (w 0x343448171045a 0x1ea41bf81770052 0x2c242f7859b0f92 0x36019807316d2)) (q (w 0x76c0ef812d047d 0x11e01980090c76 0xdfc0c58227180d 0x11c3e487a9001a) (w 0x1cc27385e70012 0x3054181400d8066 0xa4c1d682f50dca 0x79411682030136))))) (q (q (q (q (w 0x11e014837f02ea 0x283a028c2c908a9 0x301c10085310526 0x91c0238051023a) (w 0xff42d585230676 0x27c0bb846f0fa2 0x1f2438c837f0ac6 0x2c10d8329044a)) (q (w 0x10dc230845f1662 0x2c242f7859b001a 0xf645b4803309ce 0x11e05587b8801b) (w 0x6c3e6400d801a 0xcc106815c8037 0xcc047801b001a 0xc2c4e9806a80a3))) (q (q (w 0x2f401c80e901d6 0x2afc005852d0652 0x2fc0cd827308c2 0x17bc0a18be11112) (w 0x16f42738b090b9a 0x23c00d863b0032 0x211c0e887268033 0x17bc17b812d0206)) (q (w 0x64429863b09ce 0x202a01cc08f0036 0x6401c806b87b2 0x23c00d800d00a2) (w 0x744071400d8066 0x1f641298563109a 0x23c00d800d10ae 0x1b0a006c0330012)))) (q (q (q (w 0xa408f843d0262 0x102c58481170026 0xe61ec87c88033 0x1f4c3e687db0032) (w 0xcc03a8b69001a 0x2da400c8c1e80a3 0x14400681db0066 0x89418d401987b2)) (q (w 0x1ee200cc0510032 0x660288019044a 0x231c562811d1169 0x27144e98473141e) (w 0x9ec07580fb0616 0x2f84444819b04ea 0x78c0728b090286 0x77403540518b7a))) (q (q (w 0xcc006805110b2 0x26c145406b8032 0x1ac028882c80e7 0x6601980750032) (w 0x94c43481f70472 0x643fb885710ba 0x1fd4006c033001a 0x1c8c123838c8033)) (q (w 0x74418c80e504f6 0x78c41e87eb1086 0x6c2028c83b17c2 0x14441d84d5107a) (w 0x1ed444488e71072 0x1f3c2dc809d0032 0x166c006883b1082 0x661eb800d8066))))))))) (q (q (q (q (q (q (q (q (w 0x64028c31d0f99 0x29ba006c00d01ea 0x5411b8717006a 0x4340a7863b0f6e) (w 0xcc00680090f52 0x92c60540198f6a 0x5b40e681fd068e 0x107c021891d0076)) (q (w 0x1afc36186ed0262 0x47c200843d01ce 0x11dc08b80131612 0x1ebc009c4e706fe) (w 0xb045b484a70c2a 0x643e0800d0f6a 0x1f1a00cc3d90066 0x17a01ac7d11216))) (q (q (w 0x20c237811f087a 0xdfc58484830b56 0x11ec0bc403b8a12 0x48c47e80fd0272) (w 0xa440c5803b0fa2 0x157429681c5082e 0x179c2e584a704b6 0x17e11e87cf06fe)) (q (w 0x14b42a3803b0aa9 0x1ae1bf85e7094e 0x150c21e818d112d 0x20c2aa846f023e) (w 0x1ac0e282910076 0x129c30a85ab0192 0x1f3c1bf85e71612 0xf44a2403b847a)))) (q (q (q (w 0x3f40ea871908f6 0x1f440a880490246 0x7344d381d30076 0x172c004805f0392) (w 0x2da401984e7001a 0x8f43e487cf0776 0x37201dc3d90032 0x55c43a403d83e6)) (q (w 0x11bc5a580b70106 0xdfc24085ab0a46 0x10dc2f387c9006a 0x1c14029803d07b2) (w 0x117c0058301044a 0x2aa4382403588c2 0xc0401a8225048e 0x2457a8b310f5a))) (q (q (w 0x10dc01984e7001a 0x1fd4230845f0016 0x6452680190076 0x1f3c2058012806b) (w 0x18541ec82250f92 0x5c43f04013894e 0x10c16c83068077 0x4c01a403d86e6)) (q (w 0xcc0068b690032 0x80c1d680688027 0x660f1859b1002 0x3041bb82f3002d) (w 0x8ac47140358016 0x172c0ae863b169a 0x4b4392404389ce 0x3438c814f0c76))))) (q (q (q (q (w 0x6b41fd80430066 0x139c106800d06fe 0x61a021c0130066 0x4340a7863b002a) (w 0xf6400487c90e3a 0x10e0068043002b 0x2714090837f0a81 0x22d41da8073035a)) (q (w 0x2842068103046e 0x1262de81e301ca 0xd600585ed0069 0x192c36183491552) (w 0xbfc0278aeb0152 0x102400c8247031e 0x6b438683fb07fa 0xbdc1bf80d1020a))) (q (q (w 0x139c0728b09003a 0x1cbc43085bd03c6 0xf6440940538092 0x124021805300bf) (w 0x10e009800d0066 0xdd41be80630c35 0x3940ee81ad0ca6 0x6040f185bd1612)) (q (w 0x102c039859b1442 0x92c2ee819880a7 0x4c029804280c7 0x3c07c40438066) (w 0x1b1406f400f8f9e 0xec56283ab0d12 0x1a62de859b1002 0x1a24088830d0c95)))) (q (q (q (w 0x16f4034824b0bea 0x73413d807880d3 0x78c2de813b057e 0x192c0d0868880d7) (w 0x17f203ccb0900e6 0x1a44fd8123075a 0x2c24072806b00f2 0x139c16681810b7a)) (q (w 0x20f4007884303c6 0x342538043001f 0xc0a021c0130066 0x43c60a8b050752) (w 0x3f4169813c80d3 0x120c091892b02a2 0x194437086c300d2 0xd9405486450c96))) (q (q (w 0x641fe818f0d42 0xdfc06881ad0272 0x129c2cd82f90122 0x139c07281811612) (w 0x1ac02485bd03c6 0x6400a805e8033 0xcc00685cb0092 0x117c00583290026)) (q (w 0x4c029804308c2 0x129c009800f0066 0x252007c033001a 0x21a43ec8253029e) (w 0x1ef2006c00f001a 0x9ec5b24013801e 0x39403980790442 0x78c0c080630c26)))))) (q (q (q (q (q (w 0xcc00987bf0b7a 0x34205885d0fee 0x361eb800f1082 0x3e01980750036) (w 0x1d4009c2250f99 0x14c3d940158066 0x20a40078155002a 0x1440198075001a)) (q (w 0x3e006803300ea 0x20cc00184eb04a5 0x36019800d001e 0x6240b4811b03e1) (w 0x2a007c1390382 0x52c38c839f06ee 0xa9200ac1ef05c6 0x9cc09a83b30152))) (q (q (w 0x5ac513804505fa 0x1644105811b00f6 0x16e4171859b079e 0xb4c0a185cd04e2) (w 0x269c2f384e7037e 0x82c08d816903a6 0x50c3ea82e303de 0xb4c2e683cf0b22)) (q (w 0xf643e4837f037e 0x1f3c27387d30bce 0x1f241bf83170296 0x10e0a587cf07b2) (w 0x52c0f7839f0e31 0x10dc0be8b3105c6 0x7e462f804300a3 0x34019814b0f9e)))) (q (q (q (w 0x2e040e689da8087 0x27144e988c50d7e 0x189c18040538616 0x714308817f001e) (w 0x2e9c2ae852d0a12 0xdfc17185e70b9a 0x10242968454801f 0x9cc13a8401144e)) (q (w 0x27c027803480bf 0x11ba01ac71903de 0x85424b80ed0106 0x164409c81c10416) (w 0xc540e283cf0982 0x17c01a854505e2 0x14c00781cd03a6 0x120412b8705073e))) (q (q (w 0x2c2400486150906 0x1f5401984e70bce 0x10c11187a9094e 0x7e40f785cd05c6) (w 0x52c3e7837f0e32 0x163c18a400f801a 0x24ac16983cf002a 0x173400787d102a2)) (q (w 0xdfc021803303f2 0x340a587cf0f92 0xdfc01c400f87b2 0x40c01ac477002b) (w 0x52c3e7800f081a 0x7e43e78051001a 0xa72007c00d0296 0xe2021c46f0802))))) (q (q (q (q (w 0xe621b814b022e 0x102c006814b0069 0x7a42fd4035801e 0x111c4d4821916fa) (w 0x3b421e80430802 0x2c242e6846f0b7a 0x54205859b09ce 0x340a5864318be)) (q (w 0xd400785ef0066 0x3e007800d0072 0x26200ac99b0415 0x1a22007c00f001a) (w 0xd609a827504f6 0x3a01cc14b0f51 0x340a587d907ae 0x3c0068140801f))) (q (q (w 0x1ada021c03300ea 0xb1421f80810056 0xd5401183290c52 0x98c10882b301b2) (w 0xcf424082230f7e 0x13844c8840b10ae 0x210426184d509d6 0xc1538395011e)) (q (w 0x217441985bb01ea 0xcc006800f0086 0x1ec411287ca801b 0x94401400f801a) (w 0x2a424583d9014e 0x2bac091872b0276 0x77c139881b11ea 0x1f8c40f80091402)))) (q (q (q (w 0x139c07288190b9a 0x78c01985bd1046 0x3c00687cb0296 0x99c0e18a528047) (w 0x40c1fd871f169a 0x179c1bf8ac1035a 0xae00688230c76 0x206401583d91005)) (q (w 0x3c00687cb0296 0x8e011817d086e 0x16f40f180670915 0x5140b082ca8057) (w 0x17e40a3880111d6 0x139c12d855d0a5a 0x30cc48e404386fe 0x25c2fc8167118e))) (q (q (w 0x78c1668801116a 0x14620783ff09ce 0xd40b286b105d9 0x14405380a90596) (w 0x31c24184810086 0x78c16680e5004a 0xdfc0d6840f00d6 0x5a021c5bd09ce)) (q (w 0x14b423d80870082 0x155424880a7009e 0x142c091872b048e 0x10c40d815110de) (w 0x31c38383fb049e 0x9403081ad103a 0x207c401837f03ee 0x78c07282cd0fc6))))))) (q (q (q (q (q (q (w 0x208c03585bd09ce 0x20642e683bb07b2 0xcc011897b104a 0x343e5814b001e) (w 0x50c05480f0802f 0x16f40728be11112 0xf5c00b402383c6 0x1060a587ca802f)) (q (w 0x6d42858c330499 0x122c0d5871e8087 0x24c40e810b0b96 0x1ac0d4888904e6) (w 0x2405988850886 0x206441187e3103e 0xcc00781e308b6 0x5c00688170b76))) (q (q (w 0x3441287cb0c76 0x6b42fc8c32809f 0x1aec4e7848905ce 0x1a24347810b00da) (w 0x22240ad80930792 0x1ac0d48afb055e 0x116c27380b30886 0x1460f185bb059a)) (q (w 0x205c40c800f009e 0x207c3f18823002e 0x34020800d0066 0x209400682bd009f) (w 0x30b416e4053801a 0xca44d980930ca2 0x1a34444881d0512 0x1ac0d480b304e6)))) (q (q (q (w 0x18f422d84e7110a 0x16ec0f182cd0f96 0x208c00b881700a6 0x34019881f0fc6) (w 0x1222007c00f009e 0xb2c14f815f048e 0x72444280b304e6 0x5c40b82250f62)) (q (w 0xcc00787cb0c7a 0x102007c04f001a 0xb32006c00f001a 0xf4c006400f83c6) (w 0xce1bf81ac802f 0x1f22020c1651239 0x11243ee404f8296 0x5343ec80171582))) (q (q (w 0x209c074885a80a7 0x1860a4882680bf 0x18e4358b350e59 0x19e00b84491029) (w 0x2cca034c14d0f91 0x1a2036c71d0062 0xcd4400405380a6 0x5c02c4069916a)) (q (w 0xdc0c883b880b3 0x4ac59c82b91256 0x22d40c78259035e 0x1a8c35d82931002) (w 0xdfc50786c30cf6 0x740f1840907fa 0x9fc188401d8816 0x16dc3ec801d006f))))) (q (q (q (q (w 0x22d40c98258803b 0x1ee35182931002 0x76062814d0039 0x1f613e82bf0acd) (w 0x2c241dd801d115d 0x16dc00b8469020e 0x1a200ec05300b2 0xa6c10e80a90546)) (q (w 0x9fc4d882bf0a72 0x1ec507844d0e8e 0x8745cf407b889a 0x91413f8069139a) (w 0x20e1bc80818b6e 0x1124237844d00fa 0x1641f28b09018a 0x7600e8091115e))) (q (q (w 0x1f440880370101 0x3142348409089a 0xde00b8815101a 0x20441be83750101) (w 0x5c40a880d018a 0x19c226807d08de 0x20541a987af006e 0x14c00b8b09003a)) (q (w 0x5c48d401d825e 0x14c00e8449006f 0x93c394807a80b3 0xc4026846d08d2) (w 0x22bc01b820d07c6 0x20a018c053003a 0x1f4237871d06e2 0x164083803f089a)))) (q (q (q (w 0x8341f185bd002e 0x7445780370062 0x14c00e82ab00a6 0x741a98026803b) (w 0xc600b80d4804f 0x9fc2968bc70535 0x174424084490e8e 0xc4261869d136e)) (q (w 0xeca00ec027003a 0x141c18983af0526 0xc2419482d7008a 0xacc16789e50606) (w 0xc600b8c3e804f 0x127424d802d004d 0x10ec1fe83f2804f 0x141c2f086230476))) (q (q (w 0xad415d83410ece 0x133c25881650612 0x301c284802708f6 0x14bc0bb825b0226) (w 0x120c584859d0052 0x2da400e804706fe 0x8e42d58017175e 0x9e018801d050e)) (q (w 0x9c014c1db0f91 0x2c24018824516b2 0x216c2b18850804f 0x245c446402d902a) (w 0x30e201bc7b90f6e 0x894320403f8ac6 0x119c01f8847025a 0x158c427403f802e)))))) (q (q (q (q (q (w 0xfe01f824510b2 0x80c04d8127123d 0x58c4b08a8b0e56 0x202429781230542) (w 0xdc01f88111016 0x2c242ce8027005a 0x5c5d78b69003a 0x16dc4cf8112804f)) (q (w 0x74c08e8732805b 0x14d409f88c70cfe 0xfec1fe8409005a 0x1124503846f0672) (w 0x99c016c37f0b6e 0x2da400e8b090f52 0xde0188027094e 0xfe0f081851261))) (q (q (w 0x1a24463803d0075 0x55c01f8203023a 0xc3c1fe840900fe 0xb42378339048e) (w 0x2da42ce8449140e 0x241bf85b7094e 0xc42d580371612 0x2d62004c027003a)) (q (w 0xc45848009048a 0x283a004c0290472 0x85c149856d0742 0xb609185611212) (w 0x1f4201bc7b7122e 0x119c00b8641025a 0x16dc1bf8037044a 0x245848b690062)))) (q (q (q (w 0x18d40164037803a 0xdfc01b8245109e 0x16dc5b4801d1612 0xac2016c0090062) (w 0x12544f287c7032e 0x48c15c821714b6 0x1674016884d03fe 0xc42db801d1612)) (q (w 0x68a004c0290012 0x92414b402980c2 0x7b42b78397031a 0x2841f5890507ca) (w 0x1c64016c37f081a 0xeec5b484a70b6e 0x16dc0168717044a 0x241bf8029094e))) (q (q (w 0x2c241dd8b69004e 0x5c0318017003a 0x1b440a40278012 0x5c00480270053) (w 0x17c2e880188013 0x21ac00e826f0012 0x66204840b002e 0x2041d6837106dd)) (q (w 0x16f43a38a0700d2 0x9e0db84090816 0x74584826f0032 0x21aa00cc0c50012) (w 0x6b2016c0170066 0xf942de8a070106 0x31401681b70063 0xdc27d8746806f))))) (q (q (q (q (w 0x745848019005a 0x14d404040198012 0xb62de8747140e 0x20540db84091022) (w 0x2c24062880d002e 0x6b41be802c806f 0xdc0db80c51022 0x2c244068017102a)) (q (w 0x6600e80090032 0x1842068729004d 0x740048b09002e 0x12443540278032) (w 0x2ccc018402d8e62 0x9c0168091036e 0x740048b09002e 0x5c00c80290032))) (q (q (w 0x1f3c20587da8013 0xda41e740198f96 0x9e2e882f1096e 0xa612582510d11) (w 0xb605780a90c95 0x81a018c3791625 0x1afa01bc2030daa 0x1a3420783ff176a)) (q (w 0x1764125805b0a16 0x14d422286208077 0xfe0048826807b 0x1f52022c3ff0375) (w 0x11e5b488610116 0x2092024c2ef0f99 0x12441a404d857a 0x14e0458c3c8093)))) (q (q (q (w 0x16642d80171059 0x16e43680171069 0x12a02fc0091039 0x243d8404b8b3a) (w 0x13ec2c2883c80c3 0x1f7400b87cc80c7 0x20a400b884480cf 0x1ee0b787c080db)) (q (w 0x72c10c821d0289 0x20a203ec1e304ee 0x13440c407f8092 0x5c02988448103) (w 0x20ba029c05b00fe 0x11c41e405b834e 0x3d4002804c808f 0x19a026c25500fe))) (q (q (w 0x34413405380a6 0x20e135851880ff 0xea038c0710f99 0x139c2db87e9036a) (w 0x221201dc5d90bee 0x78c221832110f6 0xf5c0a687cc810f 0x23e0a680668117)) (q (w 0x4a4045c08b01fd 0x2561ee806e8123 0x3d404883dd00fd 0x812037c08b00de) (w 0x22e2ce8203028a 0x8439f8093014d 0x16740f182050406 0x86037820f0886)))))))) (q (q (q (q (q (w 0x9443ea808700dd 0x5341d380210496 0x840a687da8043 0x22bc253808f000a) (w 0x1f32010c8af1206 0x534010808787a6 0x1f7202ec05d0043 0x7640a9408f801a)) (q (w 0x1f2c3e6839504c6 0x2463ea808f0bb2 0x1cc02a80a30bc9 0x1f341ca88ff01b2) (w 0x176401e87cb0032 0x16f42f78091011e 0x440aa401988ce 0x1bc02e82f90032))) (q (q (w 0x72008c021094e 0x1bc008801987b2 0xc9441b40118042 0x534008401d904e) (w 0x552008c14d1156 0xcfc3d887bb0196 0xf600887d28043 0x110c059857d0f91)) (q (w 0x1f340a6806f007a 0xbe4046403d829a 0x424457814d007a 0x641e980118022) (w 0x2102008c06f0022 0x243e5401987ae 0xf5c3e783d307b2 0x178412480ba807b)))) (q (q (q (w 0x86401580a9070e 0x2c240f1827f01ca 0xf2015c0110b6e 0x1ed201ec011043e) (w 0x44036883b022a 0x4408a805e80ab 0xf5c1dd805507b2 0x2b04029405d87a6)) (q (w 0x8c07d80eb001e 0x5c40a88650776 0x22240088be107b2 0x2dd402e885b10d6) (w 0x18202ec011002e 0x15402fc3d307b2 0x15602e83bb07ae 0x2bac05488f30115))) (q (q (w 0x3943078a0700d2 0x6dc0f1802b04fe 0x2440f805d8022 0x5c5ba83d9007e) (w 0x6600c800987a6 0x159c2ef8535027d 0x44584844d0c4a 0x113c174866e807f)) (q (w 0x194c35e803f08ae 0x39457580a9005a 0x2c2400c88a304fe 0x14c0f18055094e) (w 0x11c1e980810302 0x5c0088b750012 0xb462940198776 0x21e4575807908ae))))) (q (q (q (q (w 0x6dc0c0827f01ca 0x2c244228819107a 0xf5c008800f03c6 0x2dd41e980090032) (w 0x17c3da4009802e 0xf2004c00907ae 0xf644d78009044a 0xe9c02e40098022)) (q (w 0x23ca00bc00900b6 0x42c24488b5006e 0x110c13d80198126 0x2c242ce88850352) (w 0x78c004805b0022 0x20d400d8836806f 0x240728017006e 0x5e0f183a70022))) (q (q (w 0x116c220844d0031 0x2402d8b090b3a 0x6600881b703c6 0x245bc801700f5) (w 0x6e1ee82b6802f 0x7a00bc009002e 0xa42fc88c70d62 0x49200fcb090496)) (q (w 0x4e40af86b1058e 0x23ac04582cb006a 0x6b420783ff003e 0x2014035837f004a) (w 0xe9c41583df0902 0x1642e581e301ca 0x20dc417800f0046 0x24008859d0c1e)))) (q (q (q (w 0x9a402082ca803f 0x231c01688050086 0xf7c03b8a35016a 0x9e40e580290bea) (w 0x27ec28581b50bfa 0x3c584812310de 0x2441780110b3a 0x104c01988048047)) (q (w 0x20cc011801f07be 0x1f404b401f8012 0x118c07b40238b3a 0x29d410982af078e) (w 0x24c34482dd0c96 0x2f2c22080630046 0x3c58481b70ebe 0x440f1845b08ce))) (w 0x47 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,65965332872682040338100460525812359209),(1,6980034645),(2,16980287575),(3,1153060607525888052),(4,1761333),(5,14631420108),(6,2089172),(7,562980193548214313),(8,434216),(9,14362796118),(10,73752592410659408877494324),(11,959366784510394421),(12,314474250516254307658628522037),(13,14363041888),(14,9371909876321398562871),(15,527400240021334983357522960437),(16,7896161326732772384822),(17,2576175540340732527205916183289909),(19,8560329705974398599375),(20,14610384314609596538926),(21,4685950433461023449117),(23,69827377766485),(24,172881056634397474819619543662052571013164),(28,12214255668),(29,2576175538829649057683819412758569),(34,4612194978517702336585),(36,123709420437590),(37,1026879545892315177),(38,139102583226464),(39,13422362676),(40,20771479608897131142617971874112905257),(43,2150158270771006118244576951386156),(50,522470888928092228),(51,12885934166),(52,307041168417064135518071259156),(56,123709421158486),(58,62128246136873),(59,563009333828001883),(63,14228111444),(65,68725651185709),(66,117110202761270),(67,14295760982),(73,51682885427219),(74,14294974551),(82,12952928328),(86,38388006967747942472499229),(88,572010484829118496),(92,262470492258846274375459053572),(101,572025879267123285),(102,4612194969170645196841),(103,1405117107468425925369971755242266612084359209),(105,4685981957011966451797),(107,292188005410719004115774095439),(108,53332153114644),(114,531454995955261447),(121,139103523487844),(122,15100207189),(140,3837377681477190885412),(153,436900846203306001),(155,1026915284114505769),(160,14362001460),(165,1581108),(166,1581096),(170,138552828133500),(172,16979460183),(192,382836208453361669),(199,508963937866719277),(210,117656267915319),(212,47832715681845),(217,123709421158592),(218,37783101295547710209122345),(219,571987392802971689),(222,33853944789817235360546820),(229,68723436593188),(235,626471412470813048267707555908),(243,572025878663061551),(245,1144038014773264510),(247,139100904914972),(252,16912449588),(260,426024),(272,2150098843603716459575852614696964),(273,1499188),(276,486444291267928137),(279,139100905775156),(282,4612235521360111845453),(289,17047404663),(290,572025878663045186),(299,73752924114242076028510225),(302,963886877013344311),(304,139102583955648),(306,277332120254960645426268094510),(310,564567156693471051244406808628),(311,109958344278113),(320,4280113054991763611693),(326,117654791307305),(330,959370086669647924),(332,468412297619251205),(339,8322211925),(340,123153825923159),(342,314468808837270880602240155676),(343,531478088451285014),(347,15034138720),(353,963886880704495670),(357,30240126844950),(360,1144053407936053374),(366,2535563670040953260794049395326994),(368,572019281593335881),(369,16980549684),(370,963886880704430134),(373,563003285842878544),(381,16443416628),(413,76473561164705937688625340),(414,16443547700),(417,9445872497403912028212),(451,21103644531929143198848045331077283846),(483,51682885550102),(497,1491011),(498,572010485164662857),(500,69827377856572),(507,117661972750440),(580,32989040255012),(607,9371765713852376473685),(613,69827377872990),(642,69827377856604),(704,1153060607593439420),(706,572025879535558743),(775,69827377766455),(840,33853833920188962826453008),(865,14610298737421724516418),(990,1499248),(1003,13423272008),(1012,4612194980714644938793),(1022,69824827285557),(1083,572025880072405054),(1087,69825297276990),(1090,47832917008437),(1108,12885590088),(1119,100061195862070),(1123,262470492037476332793191841836),(1144,572010484829143110),(1153,8523538487),(1155,572024230804963383),(1157,1026930679088848965),(1160,454914145604223049),(1170,105563586043937),(1178,572010484694515741),(1202,69827377684535),(1211,69827377741886),(1239,13422633001),(1254,572022030372397118),(1255,123314603042287727034376258),(1266,522470889196527684),(1273,423386197419933718),(1283,69826908004411),(1289,572025879736918076),(1318,16912932988),(1364,990904630581108881),(1378,15089819494550180372486),(1390,508960090515800137),(1397,34088551882774),(1412,67),(1421,423386197889835030),(1442,40545916528950861375656165932198862918),(1458,34088551882790),(1468,14362787959),(1498,38387896309805347112812623),(1511,4612194981816908029993),(1558,468400752277233669),(1564,15302320228),(1572,572022030170824763),(1579,15301640246)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x1a4446381050265 0x15bc16e8c2d046a 0xabc1e480930442 0x110c028827b0596) (w 0x2c2444280b30352 0x7c008859d001e 0xf7c137400f874e 0x245bc801b001e)) (q (w 0x6e3df800f802e 0xb6c16a80010d85 0x2b741fd840f168a 0x16c41bf8045003f) (w 0x2de458487b7010a 0x110c00d87bb0022 0x243d98017056e 0x40144025801e))) (q (q (w 0x2f3c3f481b5117e 0x445bc8443004a 0x1ecc3dd8017074e 0x2400782b70036) (w 0x694161400187ba 0x34004815505a2 0x183c00e400f8002 0xadc007800d0012)) (q (w 0x3e00480010586 0x1ff4004800100e2 0xb0c006800f03d6 0x1222007c0090002) (w 0xe1c11089cf031e 0x27340348089158a 0xac5038b6515d6 0x78c58480e504fe)))) (q (q (q (w 0x60441782b7001e 0x3441b81b7102e 0x245bc80010586 0x205c41b802f0022) (w 0x2400082b7001a 0x209c0118018802f 0x2de415b801700ea 0x4161800d0022)) (q (w 0x1c4007c00f0012 0xb0c3fe80090002 0x24006800f03d6 0x91441b40018002) (w 0x24009400f902e 0x1ef400040138002 0x2c24221801e802f 0x16ec1758001041a))) (q (q (w 0x200cc0130022 0x200dc3df0fae 0x4c002801d949a 0x9bc00d837f0032) (w 0xadc1ef85b1002e 0xc45440198012 0xe00082250026 0x33c2b9843f01ad)) (q (w 0x6d45e781cb0922 0x2c24091803b0a16 0x4c008859d0b76 0xc00e8c3906fe) (w 0x400c804b002e 0x2415b80050022 0x241fb83dd0026 0xf7c4d740018002))))) (q (q (q (q (w 0x2001c0110002 0x5640088009051a 0x554008800109ce 0x3a009c0090006) (w 0xc006800f9612 0x259401040178012 0x4c00b80090006 0x6425f88268033)) (q (w 0x4c001800d002e 0x7ac4b28070802f 0x4c00b82b705ca 0x5e001800d0012) (w 0xc006800f0025 0x3ac058400f8012 0x23c41e3839b04ca 0x8d429684b705a6))) (q (q (w 0x161424085d310ee 0x20742ec844103ce 0x130c584859d104e 0x5c00084d509ce) (w 0x3412180110026 0x5e00780090006 0x28c0de850510d5 0x102c06c80650106)) (q (w 0x13ac2ce800f002e 0x4400084e109ce 0x3e0098003001a 0x139c27580a50365) (w 0x24001800f056e 0xada007c0010022 0x21440aa80f50196 0x206c42480f31056)))) (q (q (q (w 0x1384001800d001e 0x600880090002 0x52c13040038412 0x2600083d303f2) (w 0x21a007c00103f1 0x40a540119206 0x19a008c0110027 0x13a00bc0010296)) (q (w 0x15a00cc00107be 0x2c6c09d840f05aa 0x110c4f98add078e 0x11410683e30166) (w 0x9bc3ec837f019a 0xf7c0a5801909d6 0x4400180170012 0x4400b80950002))) (q (q (w 0x4600080388013 0x4400cc0010445 0x9c00540098012 0xd0c5548581092e) (w 0x1c117833d0676 0x502003c0010902 0x9140fc400b8002 0x6e00080170f96)) (q (w 0x1554003852f0fa5 0x7bc38c833b0a12 0x1f2c19e83fb081a 0x340a586410fb2) (w 0xb8400084670012 0xdfc12b87050036 0xc27383d90f92 0xf8c19e814b0fb2)))))) (q (q (q (q (q (w 0x40058009002e 0x1f6403a8208800f 0x4004814b0f96 0x41714007800e) (w 0x6e00082fa8017 0x9b200ec001045d 0x4156401f8002 0x8e00082948043)) (q (w 0x1f62000c0010029 0x4c3e740158026 0x9e1eb8025800e 0xa6013800904b9) (w 0x2401480f500e1 0x2112012c027004a 0x5a013c00d01ea 0x1fc0038027004a))) (q (q (w 0x640088009004a 0x5e122800e800f 0x1f3a012c0870f95 0x75c4834017802e) (w 0x21fa005c00b07f6 0xf9408c81950062 0x2c114891108de 0x242c4f28017003a)) (q (w 0x1f3c3ea83d90f92 0x1f4400184e10b4a 0x16dc1f18449000e 0x2e01287cf0f52) (w 0x1c643e789251269 0x1f3400c80250016 0x1c3e8400b8026 0x2c002800e802f)))) (q (q (q (w 0x1600582a70f96 0x231c0c7837f1151 0x284c03b8c49046a 0x25dc26581b909f6) (w 0x11042e084d9176a 0x167c58483a70bb2 0xa6405c401d8a16 0x74c0c7828106fe)) (q (w 0x2b401083ff081e 0xfa428287d5176a 0x176422085c112ee 0x142c2cf820d07c6) (w 0xe9c002800b0fa2 0x1c00a800309ce 0x740038c568007 0x1400a800b0006))) (q (q (w 0x1f2c06980168007 0xe00a800b0006 0xa002c9650021 0xaa400540038026) (w 0x13400740038006 0x8c0cf81368017 0x1c00d80e10002 0xc1eb80488003)) (q (w 0x461eb8002801f 0x42c883db003d 0x91c0568721029a 0x1c428283e907f6) (w 0x1f3441787e70006 0x54008882b0a16 0x2a000c007001e 0x41dd800308ce))))) (q (w 0xc00280008007 0x2400687dd0032 0x26 0x0) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h32 h44 h60 h64 h76 h92 h108 h120 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u92 (R u76 Z601 76) 92) 108)
  have u74 := (R u108 (R u92 (R u76 Z607 76) 92) 108)
  have u80 := (R u108 (R u92 (R u76 Z610 76) 92) 108)
  have u68 := (R u108 (R u92 (R u76 Z611 76) 92) 108)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4102,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z1309 u28 28) u154 154),Z2333,(R (R Z3182 u64 64) u190 190)⟩,⟨(R Z403 u80 80),(R u15 Z1573 15),(R u121 Z2516 121),Z3505⟩,⟨(R (R u15 Z748 15) u143 143),Z1831,(R u101 (R u85 Z2736 85) 101),Z3901⟩,⟨(R u85 Z1064 85),Z2029,(R u121 Z2933 121),Z4028⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4119,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u92 Z1421 92),Z2354,(R (R Z3232 u64 64) u191 191)⟩,⟨Z478,Z1659,Z2591,Z3602⟩,⟨Z897,(R u101 Z1896 101),Z2778,Z3951⟩,⟨(R u85 Z1109 85),(R u121 Z2102 121),(R u57 Z2952 57),Z4045⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4137 u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1470 u157 157),Z2388,(R (R Z3315 u120 120) u124 124)⟩,⟨Z651,Z1732,Z2646,Z3663⟩,⟨Z944,(R u101 Z1937 101),Z2830,(R Z3988 u32 32)⟩,⟨(R u85 Z1166 85),Z2185,(R u57 Z3011 57),Z4063⟩⟩,⟨⟨⟨Z354,Z4158,Z354,Z354⟩,Z1536,Z2425,Z3380⟩,⟨(R (R Z723 u74 74) u80 80),Z1782,(R u60 Z2662 60),Z3810⟩,⟨Z992,(R u101 Z1986 101),(R u57 Z2916 57),(R Z4010 u120 120)⟩,⟨Z1235,(R u108 (R u76 Z2267 76) 108),(R u57 Z3118 57),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4106,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1314 u28 28) u154 154),Z2340,Z3205⟩,⟨(R u1 Z408 1),Z1584,Z2551,Z3521⟩,⟨(R (R Z803 u12 12) u32 32),(R (R Z1844 u44 44) u164 164),Z2753,Z3908⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2033,(R u121 Z2939 121),Z4033⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4124,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u92 (R u76 Z1432 76) 92),Z2367,(R (R Z3236 u64 64) u191 191)⟩,⟨(R u15 Z524 15),(R u37 (R u1 Z1678 1) 37),Z2606,Z3610⟩,⟨Z903,Z1905,(R Z2802 u120 120),Z3955⟩,⟨(R u21 Z1130 21),Z2122,(R u57 Z2956 57),(R Z4050 u32 32)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4142,(R Z162 u12 12),(R Z162 u12 12)⟩,Z1506,(R u15 Z2392 15),Z3319⟩,⟨Z677,Z1750,Z2650,Z3670⟩,⟨Z954,Z1958,Z2852,Z3994⟩,⟨Z1182,(R (R Z2193 u44 44) u171 171),(R u57 Z3015 57),(R Z4067 u32 32)⟩⟩,⟨⟨⟨Z364,(R Z4163 u120 120),Z364,Z364⟩,Z1543,Z2439,Z3415⟩,⟨(R u15 Z729 15),Z1791,Z2666,Z3821⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1998 101),(R u57 Z2921 57),Z4016⟩,⟨(R u57 Z1248 57),(R u37 Z2284 37),(R u121 Z3137 121),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4110 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1355,Z2344,Z3209⟩,⟨(R u1 Z420 1),Z1597,(R Z2563 u178 178),Z3545⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1885 37),Z2767,Z3942⟩,⟨(R u21 Z1080 21),(R Z2058 u120 120),(R u121 Z2944 121),Z4037⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4128,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1447,Z2374,Z3260⟩,⟨(R u15 Z530 15),(R u101 (R u65 Z1704 65) 101),(R Z2616 u179 179),Z3635⟩,⟨Z924,(R u37 Z1910 37),Z2812,Z3960⟩,⟨(R u21 Z1140 21),(R (R Z2140 u44 44) u170 170),(R u121 Z2980 121),Z4054⟩⟩,⟨⟨⟨Z287,Z4147,Z287,Z287⟩,Z1518,Z2399,Z3325⟩,⟨Z686,Z1761,Z2654,Z3742⟩,⟨Z969,(R u37 Z1969 37),Z2863,Z3998⟩,⟨Z1194,(R u108 Z2250 108),(R u121 Z3039 121),(R Z4071 u32 32)⟩⟩,⟨⟨Z373,Z1547,(R (R Z2457 u44 44) u176 176),Z3475⟩,⟨(R u15 Z734 15),Z1808,Z2689,Z3854⟩,⟨(R u92 Z1033 92),Z2016,(R u57 Z2925 57),Z4020⟩,⟨(R u121 Z1268 121),(R u37 Z2296 37),Z3166,Z4090⟩⟩⟩,⟨⟨⟨⟨Z35,Z4115,Z35,Z35⟩,(R (R Z1364 u28 28) u155 155),Z2348,Z3226⟩,⟨Z466,(R u92 Z1639 92),Z2586,Z3560⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1891 101),Z2771,(R Z3946 u32 32)⟩,⟨(R Z1102 u150 150),(R u57 Z2074 57),(R u60 (R u57 Z2948 57) 60),Z4041⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4133,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1456 21),Z2383,Z3293⟩,⟨(R u15 Z619 15),Z1726,Z2642,Z3644⟩,⟨Z936,(R u37 Z1914 37),Z2823,Z3984⟩,⟨(R u21 Z1144 21),(R Z2168 u74 74),(R u60 (R u57 Z3001 57) 60),Z4058⟩⟩,⟨⟨⟨(R Z323 u5 5),Z4152,(R Z323 u5 5),(R Z323 u5 5)⟩,(R Z1524 u32 32),Z2411,Z3352⟩,⟨(R Z695 u142 142),Z1772,(R u60 Z2658 60),Z3765⟩,⟨Z981,(R u37 Z1973 37),(R Z2882 u184 184),Z4004⟩,⟨(R Z1206 u32 32),(R u108 (R u76 Z2258 76) 108),(R u57 Z3106 57),(R (R Z4075 u32 32) u120 120)⟩⟩,⟨⟨(R Z379 u136 136),(R u15 Z1569 15),(R Z2485 u80 80),Z3495⟩,⟨(R u15 Z741 15),Z1818,(R u37 (R u21 Z2710 21) 37),Z3871⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2022,(R (R u57 Z2929 57) u185 185),Z4024⟩,⟨Z1293,Z2325,Z3178,(R Z4096 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4103,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z1310 u28 28) u154 154),Z2335,(R Z3183 u190 190)⟩,⟨(R (R Z404 u68 68) u80 80),(R Z1575 u32 32),Z2541,Z3506⟩,⟨(R u15 Z781 15),(R (R Z1839 u44 44) u164 164),(R u101 (R u85 Z2742 85) 101),Z3902⟩,⟨(R u85 Z1065 85),Z2030,(R u121 Z2935 121),Z4029⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4120 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u92 (R u76 Z1423 76) 92),Z2358,(R (R Z3233 u64 64) u191 191)⟩,⟨Z479,(R u37 (R u1 Z1666 1) 37),Z2592,Z3604⟩,⟨Z898,(R u101 Z1898 101),Z2796,Z3952⟩,⟨(R u85 Z1111 85),(R u121 Z2106 121),(R u57 Z2953 57),(R Z4046 u120 120)⟩⟩,⟨⟨⟨Z151,Z4139,Z151,Z151⟩,(R u85 Z1475 85),(R u15 Z2389 15),(R (R Z3316 u120 120) u124 124)⟩,⟨(R (R Z670 u69 69) u79 79),Z1734,Z2647,Z3665⟩,⟨Z945,(R u101 Z1938 101),Z2832,Z3991⟩,⟨(R u85 Z1167 85),Z2188,(R u57 Z3012 57),Z4064⟩⟩,⟨⟨⟨Z359,Z4159,Z359,Z359⟩,Z1539,(R Z2430 u79 79),Z3385⟩,⟨(R u15 Z725 15),Z1785,Z2663,Z3816⟩,⟨Z993,(R u101 Z1987 101),(R u57 Z2917 57),Z4013⟩,⟨(R u57 Z1239 57),(R (R u108 Z2270 108) u124 124),(R u57 Z3124 57),Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4107,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1339 u74 74),Z2341,Z3206⟩,⟨(R u1 Z411 1),Z1586,Z2553,Z3522⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1873 37),Z2764,Z3910⟩,⟨Z1076,Z2035,(R u121 Z2940 121),Z4034⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4125,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u92 (R u76 Z1434 76) 92),Z2369,Z3247⟩,⟨(R u15 Z525 15),(R u101 (R u65 Z1692 65) 101),Z2610,Z3612⟩,⟨Z906,(R u37 Z1906 37),(R Z2803 u120 120),Z3956⟩,⟨(R u21 Z1131 21),Z2124,(R u121 Z2977 121),Z4051⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4143,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1507,Z2394,Z3321⟩,⟨Z681,Z1752,Z2651,Z3689⟩,⟨Z956,(R u37 Z1959 37),(R Z2855 u120 120),Z3995⟩,⟨Z1188,(R (R Z2194 u44 44) u171 171),(R u121 Z3036 121),(R Z4068 u32 32)⟩⟩,⟨⟨⟨Z370,(R Z4164 u120 120),Z370,Z370⟩,Z1544,Z2444,Z3445⟩,⟨(R u15 Z730 15),Z1797,(R u60 Z2667 60),Z3823⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1999 101),(R u57 Z2922 57),Z4017⟩,⟨(R u57 Z1251 57),(R u37 Z2285 37),(R u121 Z3138 121),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4112,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1358,Z2345,Z3210⟩,⟨(R u1 Z421 1),(R Z1600 u79 79),(R Z2565 u178 178),Z3546⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 (R Z1888 u5 5) 37),Z2768,Z3943⟩,⟨(R u21 Z1081 21),Z2064,(R u121 Z2945 121),Z4038⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4129 u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1449 21),Z2375,Z3261⟩,⟨(R u15 Z531 15),Z1712,(R Z2618 u179 179),Z3637⟩,⟨Z925,(R u37 Z1911 37),Z2813,Z3981⟩,⟨(R u21 Z1141 21),(R (R Z2141 u44 44) u170 170),(R u121 Z2981 121),Z4055⟩⟩,⟨⟨⟨Z288,Z4148,Z288,Z288⟩,Z1519,(R u15 Z2400 15),Z3327⟩,⟨Z687,Z1765,(R u60 Z2655 60),Z3746⟩,⟨Z971,(R u37 Z1970 37),Z2875,Z3999⟩,⟨Z1195,(R u108 (R u76 Z2253 76) 108),(R u121 Z3040 121),(R Z4072 u32 32)⟩⟩,⟨⟨(R Z375 u136 136),Z1553,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3488⟩,⟨(R u15 Z735 15),Z1811,(R (R Z2698 u120 120) u124 124),Z3866⟩,⟨(R u21 Z1044 21),Z2017,(R u57 Z2926 57),Z4021⟩,⟨(R u121 Z1277 121),(R Z2299 u173 173),Z3167,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4116,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1365 u28 28) u155 155),Z2349,Z3227⟩,⟨Z469,(R u92 Z1643 92),Z2588,Z3561⟩,⟨Z883,(R u101 Z1892 101),Z2774,Z3948⟩,⟨(R u85 Z1106 85),(R u57 Z2076 57),(R u60 (R u57 Z2949 57) 60),Z4042⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4134,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1461 21),Z2385,Z3294⟩,⟨(R u15 Z621 15),Z1727,Z2643,Z3645⟩,⟨Z941,(R u101 Z1934 101),Z2824,Z3985⟩,⟨(R u21 Z1145 21),Z2170,(R u60 (R u57 Z3002 57) 60),Z4059⟩⟩,⟨⟨⟨Z336,Z4153,Z336,Z336⟩,Z1530,Z2414,Z3353⟩,⟨(R (R Z718 u74 74) u80 80),Z1773,Z2659,Z3769⟩,⟨Z983,(R u37 Z1974 37),(R (R Z2884 u64 64) u184 184),Z4007⟩,⟨Z1216,(R u108 Z2260 108),(R u57 Z3111 57),(R Z4077 u32 32)⟩⟩,⟨⟨(R (R Z400 u68 68) u80 80),(R u15 Z1570 15),Z2488,Z3496⟩,⟨(R u15 Z743 15),Z1819,(R u37 (R u21 Z2716 21) 37),Z3872⟩,⟨(R u85 Z1060 85),Z2023,(R u121 Z2930 121),Z4025⟩,⟨Z1294,Z2329,(R (R Z3179 u64 64) u190 190),Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4104,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z1311 u28 28) u154 154),Z2336,(R (R Z3184 u64 64) u190 190)⟩,⟨(R (R Z405 u68 68) u80 80),Z1580,Z2547,Z3517⟩,⟨(R u15 Z786 15),(R (R Z1842 u44 44) u164 164),(R u101 (R u85 Z2745 85) 101),(R Z3903 u32 32)⟩,⟨(R u85 Z1068 85),Z2031,(R u121 Z2936 121),(R Z4030 u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4122,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u92 (R u76 Z1426 76) 92),Z2361,(R (R Z3234 u64 64) u191 191)⟩,⟨(R Z480 u12 12),(R u37 (R u1 Z1672 1) 37),Z2593,Z3608⟩,⟨Z899,(R u101 Z1901 101),Z2797,Z3953⟩,⟨(R u85 Z1112 85),(R u121 Z2109 121),(R u57 Z2954 57),Z4048⟩⟩,⟨⟨⟨Z157,Z4140,Z157,Z157⟩,(R u85 Z1481 85),Z2390,Z3317⟩,⟨Z671,Z1735,Z2648,Z3666⟩,⟨Z946,(R u101 Z1939 101),Z2849,Z3992⟩,⟨(R u85 Z1170 85),(R (R Z2191 u44 44) u171 171),(R u57 Z3013 57),(R Z4065 u32 32)⟩⟩,⟨⟨⟨Z360,Z4160,Z360,Z360⟩,Z1541,(R Z2432 u79 79),Z3390⟩,⟨(R u15 Z727 15),Z1787,(R u60 Z2664 60),Z3817⟩,⟨Z995,(R u101 Z1996 101),(R u57 Z2918 57),Z4014⟩,⟨(R u57 Z1242 57),Z2276,Z3129,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4108,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1341,Z2342,Z3207⟩,⟨(R u1 Z414 1),Z1588,Z2560,Z3524⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1875 37),Z2765,Z3916⟩,⟨(R u21 Z1077 21),Z2044,(R u121 Z2941 121),(R Z4035 u32 32)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4126,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u92 (R u76 Z1437 76) 92),Z2371,Z3258⟩,⟨Z528,(R u101 (R u65 Z1698 65) 101),Z2613,Z3613⟩,⟨Z908,(R u37 Z1907 37),Z2806,(R Z3957 u120 120)⟩,⟨(R u21 Z1132 21),Z2135,(R u121 Z2978 121),Z4052⟩⟩,⟨⟨⟨(R Z272 u5 5),(R Z4144 u120 120),(R Z272 u5 5),(R Z272 u5 5)⟩,Z1510,(R u15 Z2395 15),Z3322⟩,⟨Z683,Z1754,(R u60 Z2652 60),Z3690⟩,⟨Z959,(R u37 Z1960 37),Z2860,Z3996⟩,⟨Z1189,(R (R Z2195 u44 44) u171 171),(R u121 Z3037 121),(R Z4069 u32 32)⟩⟩,⟨⟨⟨Z371,Z4167,Z371,Z371⟩,Z1545,Z2450,Z3449⟩,⟨(R u15 Z731 15),Z1799,Z2676,Z3824⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z2000 101),(R u57 Z2923 57),Z4018⟩,⟨(R u57 Z1254 57),(R u37 Z2287 37),(R u121 Z3143 121),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4113,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1362 u28 28) u155 155),Z2346,Z3211⟩,⟨(R Z429 u137 137),(R Z1605 u79 79),(R Z2567 u178 178),Z3547⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1889 101),Z2769,Z3944⟩,⟨(R u21 Z1083 21),(R u57 Z2067 57),Z2946,Z4039⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4131,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1452 21),Z2377,Z3262⟩,⟨Z532,Z1723,(R Z2619 u179 179),Z3639⟩,⟨Z930,(R u37 Z1912 37),Z2814,Z3982⟩,⟨(R u21 Z1142 21),(R (R Z2143 u44 44) u170 170),(R u121 Z2982 121),Z4056⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4149,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1520,(R u15 Z2401 15),Z3328⟩,⟨Z688,Z1770,(R u60 Z2656 60),Z3749⟩,⟨Z972,(R u37 Z1971 37),(R (R Z2880 u64 64) u184 184),Z4000⟩,⟨Z1201,(R u108 Z2254 108),(R u121 Z3041 121),(R Z4073 u32 32)⟩⟩,⟨⟨(R Z376 u136 136),(R u15 Z1565 15),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3489⟩,⟨(R u15 Z736 15),Z1813,(R (R Z2699 u120 120) u124 124),Z3868⟩,⟨(R u21 Z1046 21),Z2019,(R u57 Z2927 57),Z4022⟩,⟨(R u121 Z1280 121),(R u101 Z2304 101),Z3168,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4117,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1366 u28 28) u155 155),Z2351,Z3228⟩,⟨Z476,(R u92 Z1650 92),Z2589,Z3598⟩,⟨Z894,(R u101 Z1894 101),Z2776,Z3949⟩,⟨(R u85 Z1107 85),(R u57 Z2080 57),(R u60 (R u57 Z2950 57) 60),Z4043⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4135,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1462 21),(R u15 Z2386 15),Z3300⟩,⟨(R u15 Z634 15),Z1728,Z2644,Z3651⟩,⟨Z942,(R u101 Z1935 101),Z2826,Z3986⟩,⟨(R Z1154 u151 151),Z2181,(R u60 (R u57 Z3003 57) 60),Z4060⟩⟩,⟨⟨⟨(R (R Z352 u69 69) u79 79),(R Z4154 u120 120),(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1532,Z2416,Z3359⟩,⟨(R (R Z719 u74 74) u80 80),Z1774,Z2660,Z3773⟩,⟨Z989,(R Z1983 u167 167),(R (R Z2885 u64 64) u184 184),Z4008⟩,⟨Z1222,(R u108 (R u76 Z2262 76) 108),(R u57 Z3112 57),(R Z4078 u32 32)⟩⟩,⟨⟨(R (R Z401 u68 68) u80 80),Z1571,(R u57 Z2490 57),Z3500⟩,⟨(R u15 Z744 15),Z1822,(R u37 (R u21 Z2719 21) 37),Z3896⟩,⟨(R u85 Z1061 85),Z2025,(R u121 Z2931 121),Z4026⟩,⟨Z1296,Z2330,(R (R Z3180 u64 64) u190 190),Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4105,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1312 u28 28) u154 154),Z2339,Z3193⟩,⟨Z406,Z1583,Z2548,Z3519⟩,⟨Z792,(R (R Z1843 u44 44) u164 164),(R u101 (R u85 Z2746 85) 101),Z3907⟩,⟨(R u85 Z1073 85),Z2032,(R u121 Z2937 121),Z4032⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4123,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u92 (R u76 Z1428 76) 92),Z2365,(R (R Z3235 u64 64) u191 191)⟩,⟨(R Z481 u12 12),(R u37 (R u1 Z1677 1) 37),Z2594,Z3609⟩,⟨Z901,(R u101 (R Z1904 u69 69) 101),Z2799,Z3954⟩,⟨Z1129,Z2117,(R u57 Z2955 57),Z4049⟩⟩,⟨⟨⟨Z160,Z4141,Z160,Z160⟩,Z1500,(R u15 Z2391 15),Z3318⟩,⟨Z672,Z1737,(R u60 Z2649 60),Z3668⟩,⟨Z953,(R u101 Z1941 101),Z2850,Z3993⟩,⟨(R u85 Z1171 85),(R (R Z2192 u44 44) u171 171),(R u57 Z3014 57),(R Z4066 u32 32)⟩⟩,⟨⟨⟨Z363,Z4161,Z363,Z363⟩,Z1542,Z2435,Z3412⟩,⟨(R u15 Z728 15),Z1788,(R u60 Z2665 60),Z3820⟩,⟨Z1001,(R u101 Z1997 101),(R u57 Z2919 57),Z4015⟩,⟨(R u57 Z1245 57),(R u37 Z2278 37),(R u121 Z3132 121),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4109,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1353,Z2343,Z3208⟩,⟨(R u1 Z415 1),Z1592,(R Z2562 u178 178),Z3525⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1879 37),Z2766,Z3917⟩,⟨(R u21 Z1078 21),Z2046,(R u121 Z2942 121),Z4036⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4127,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R u92 Z1442 92) u124 124),Z2372,Z3259⟩,⟨(R u15 Z529 15),(R u101 (R u65 Z1703 65) 101),(R Z2615 u179 179),Z3632⟩,⟨Z922,(R u37 Z1908 37),Z2811,Z3959⟩,⟨(R u21 Z1133 21),(R (R Z2138 u44 44) u170 170),(R u121 Z2979 121),Z4053⟩⟩,⟨⟨⟨Z284,Z4146,Z284,Z284⟩,Z1517,(R u15 Z2398 15),Z3323⟩,⟨Z684,Z1760,Z2653,Z3696⟩,⟨Z962,(R u37 Z1961 37),Z2862,Z3997⟩,⟨Z1192,(R Z2222 u75 75),(R u121 Z3038 121),(R Z4070 u32 32)⟩⟩,⟨⟨Z372,Z1546,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3471⟩,⟨(R u15 Z732 15),Z1801,Z2677,Z3825⟩,⟨(R (R Z1015 u28 28) u148 148),Z2011,(R u57 Z2924 57),(R Z4019 u32 32)⟩,⟨Z1256,(R u37 Z2290 37),Z3158,Z4088⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4114,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z1363 u28 28) u155 155),Z2347,Z3225⟩,⟨Z465,(R u92 Z1637 92),Z2580,Z3551⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1890 101),Z2770,Z3945⟩,⟨(R u21 Z1085 21),(R u57 Z2070 57),(R u60 (R u57 Z2947 57) 60),Z4040⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4132,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1455 21),Z2382,Z3263⟩,⟨Z618,Z1724,Z2641,Z3641⟩,⟨Z932,(R u37 Z1913 37),Z2815,Z3983⟩,⟨(R u21 Z1143 21),(R u108 Z2154 108),(R u60 (R u57 Z3000 57) 60),Z4057⟩⟩,⟨⟨⟨(R u15 Z317 15),(R Z4150 u120 120),(R u15 Z317 15),(R u15 Z317 15)⟩,(R Z1521 u32 32),(R u15 Z2402 15),Z3351⟩,⟨Z690,Z1771,Z2657,Z3756⟩,⟨Z980,(R u37 Z1972 37),(R (R Z2881 u64 64) u184 184),Z4002⟩,⟨(R Z1203 u32 32),(R u108 (R u76 Z2256 76) 108),Z3105,(R Z4074 u32 32)⟩⟩,⟨⟨(R Z377 u136 136),Z1566,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3491⟩,⟨(R u15 Z740 15),Z1814,Z2700,Z3870⟩,⟨(R u21 Z1050 21),Z2020,(R u57 Z2928 57),Z4023⟩,⟨Z1288,(R u101 Z2311 101),Z3175,(R Z4095 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4118,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1393 u75 75),Z2353,Z3231⟩,⟨Z477,(R Z1656 u80 80),Z2590,Z3601⟩,⟨Z896,(R u101 Z1895 101),Z2777,Z3950⟩,⟨(R u85 Z1108 85),(R u121 Z2096 121),(R u57 Z2951 57),Z4044⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4136,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1467 21),Z2387,Z3306⟩,⟨(R Z643 u5 5),Z1729,Z2645,Z3661⟩,⟨Z943,(R u101 Z1936 101),Z2829,(R Z3987 u32 32)⟩,⟨(R u85 Z1159 85),Z2183,(R u57 Z3010 57),(R Z4061 u120 120)⟩⟩,⟨⟨⟨Z353,(R Z4155 u120 120),Z353,Z353⟩,Z1533,Z2420,Z3375⟩,⟨(R (R Z720 u74 74) u80 80),Z1775,(R u60 Z2661 60),Z3774⟩,⟨Z990,(R u101 Z1985 101),(R u57 Z2915 57),(R Z4009 u120 120)⟩,⟨(R Z1231 u120 120),(R u108 (R u76 Z2264 76) 108),(R u57 Z3117 57),Z4079⟩⟩,⟨⟨(R Z402 u68 68),(R u15 Z1572 15),Z2511,Z3501⟩,⟨(R (R u15 Z745 15) u143 143),Z1825,(R u37 (R u21 Z2720 21) 37),Z3900⟩,⟨(R u85 Z1062 85),Z2028,(R u121 Z2932 121),Z4027⟩,⟨Z1305,Z2332,(R (R Z3181 u64 64) u190 190),Z4101⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
