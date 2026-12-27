import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2742598 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 12885491776) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7449468967) (lf 14832853147) (lf 17249067201)) (node (node (lf 113810124972175) (lf 16644964464) (lf 113810124972175) (lf 113810124972175)) (lf 11437512784544503480342) (lf 1876069) (lf 3440961)) (node (lf 981886983818403986) (lf 140200551833775) (lf 110016382146554406048989228) (lf 3383707)) (node (lf 95119098552453) (lf 7315496973) (lf 137454121795762) (lf 12885426211))) (node (node (node (lf 9463472261) (lf 15435874371) (lf 9463472261) (lf 9463472261)) (lf 62125695672361) (lf 1810589) (lf 3293443)) (node (lf 82814444134824463330082835) (lf 68723839311931) (lf 108203214755541699262988326) (lf 3457359)) (node (lf 105014166282395) (lf 141300197728417) (lf 69826572574767) (lf 125353990062096)) (node (lf 56628540203047) (lf 14966989007) (lf 8523849851) (lf 2031651))) (node (node (node (lf 13355835527) (lf 1925192) (lf 13355835527) (lf 13355835527)) (lf 132504104607913) (lf 14967070935) (lf 3211553)) (node (lf 12282159251) (lf 106115557073053) (lf 62129453998121) (lf 3539301)) (node (lf 12953329823) (lf 15369609413) (lf 1974385) (lf 10469572636)) (node (lf 128104447402121) (lf 14027448465) (lf 14020088513050138345532) (lf 131952670539816))) (node (node (node (lf 86321394720901) (lf 16644866148) (lf 86321394720901) (lf 86321394720901)) (lf 11363464594523139899412) (lf 17248805085) (lf 3391797)) (node (lf 10738647176) (lf 34638576148511) (lf 893035) (lf 3457393)) (node (lf 417827) (lf 4899528773) (lf 958515) (lf 13087522846)) (node (lf 1053944579064430754) (lf 1720516) (lf 14093884494345342271550) (lf 138550545711156)))) (node (node (node (node (lf 1597573) (lf 12885778496) (lf 1597573) (lf 1597573)) (lf 12819226791) (lf 9224371956933029675162) (lf 17249050865)) (node (node (lf 113811198828687) (lf 17047683198) (lf 113811198828687) (lf 113811198828687)) (lf 104465887019158) (lf 107598678058756990325784612) (lf 3547567)) (node (lf 51131384569883) (lf 9371810785588751548590) (lf 139104396091597) (lf 3506559)) (node (lf 125906229502117) (lf 15906513101) (lf 8523800679) (lf 1597603))) (node (node (node (lf 13221601413) (lf 16107044931) (lf 13221601413) (lf 13221601413)) (lf 62126769446953) (lf 16980353229) (lf 3449251)) (node (lf 945853788618670227) (lf 68723839311917) (lf 1044962122311188646) (lf 3490135)) (node (lf 8191210140627843104918) (lf 1597507) (lf 110621361574202983892762670) (lf 16644177936)) (node (lf 100616656707719) (lf 16040714439) (lf 8523833403) (lf 17046683683))) (node (node (node (lf 1122313) (lf 17046683720) (lf 1122313) (lf 1122313)) (lf 1466419) (lf 17114587351) (lf 3227943)) (node (lf 14429708439) (lf 7084401006900703232156) (lf 136905372803303) (lf 3457383)) (node (lf 10805813393) (lf 1630279) (lf 13577312605488242360368) (lf 15771861020)) (node (lf 1044931881915957412) (lf 16174948497) (lf 1153060609606910172) (lf 100067638165556))) (node (node (node (lf 112710479093893) (lf 15772467302) (lf 112710479093893) (lf 112710479093893)) (lf 11363716799950764670996) (lf 17248788689) (lf 3522869)) (node (lf 1310856) (lf 69823216672799) (lf 1941739) (lf 3391859)) (node (lf 1466531) (lf 5436416009) (lf 1007715) (lf 126454441230366)) (node (lf 11879686309) (lf 6376054855) (lf 1153061709118554302) (lf 13087719478)))) (node (node (node (node (lf 1335443) (lf 138551351017536) (lf 1335443) (lf 1335443)) (lf 16040583343) (lf 1810651) (lf 17249018049)) (node (lf 82209907429036952849072136) (lf 4228358203) (lf 130307497435301) (lf 3424585)) (node (lf 990895282853224602) (lf 35738356260913) (lf 8855504637150434525356) (lf 9663963152)) (node (lf 8412526037914533249156) (lf 15906611405) (lf 7986798647) (lf 14362632278))) (node (node (node (lf 4764917767) (lf 16912449603) (lf 4764917767) (lf 4764917767)) (lf 106114751783057) (lf 69825364451415) (lf 3490055)) (node (lf 1237015) (lf 68723570810909) (lf 57731273498697) (lf 3211615)) (node (lf 35736342749213) (lf 811075) (lf 140203907735727) (lf 10469269532)) (node (lf 6715398561535624495238) (lf 16040714383) (lf 17114816731) (lf 105564391079976))) (node (node (node (lf 92918464454791) (lf 131955757547606) (lf 92918464454791) (lf 92918464454791)) (lf 3959873587) (lf 17114587295) (lf 3457321)) (node (lf 100615985488019) (lf 1564735) (lf 136904835899561) (lf 3309933)) (node (lf 12953329821) (lf 127008023109831) (lf 9445818464107210014896) (lf 139648446742556)) (node (lf 10994736881380318609442) (lf 1761491) (lf 1153060608667254972) (lf 12080185396))) (node (node (node (lf 17043571204103) (lf 139653412798566) (lf 17043571204103) (lf 17043571204103)) (lf 12148162724) (lf 122060556337312) (lf 3473719)) (node (lf 50029859676187) (lf 106115691372703) (lf 1941613) (lf 3219847)) (node (lf 55528357437477) (lf 1794253) (lf 679987) (lf 138549069316126)) (node (lf 11611185293) (lf 122060220809366) (lf 141304359002361) (lf 126456051843126)))) (node (node (node (node (lf 1409359877) (lf 14362001475) (lf 1409359877) (lf 1409359877)) (lf 62125695688745) (lf 14832853149) (lf 3187075)) (node (lf 7674638256168252850316) (lf 12819325083) (lf 1062975421309026468) (lf 3244363)) (node (lf 18144022454295) (lf 11806208975238779502624) (lf 69826572574823) (lf 105562780467216)) (node (lf 56628003282983) (lf 7449747535) (lf 2097401) (lf 15436374118))) (node (node (node (lf 10134560903) (lf 14362001480) (lf 10134560903) (lf 10134560903)) (lf 132503030833321) (lf 52232641437727) (lf 3178773)) (node (lf 47832447049751) (lf 103916399665309) (lf 57731273269289) (lf 3375461)) (node (lf 10805829789) (lf 1613893) (lf 140203773255855) (lf 100066027552796)) (node (lf 10920940892388331929636) (lf 62127843418185) (lf 68726792364093) (lf 117659019165736))) (node (node (node (lf 11342520453) (lf 126459138850916) (lf 11342520453) (lf 11342520453)) (lf 12148170899) (lf 140202699579551) (lf 3244331)) (node (lf 118209782145159) (lf 35738356211743) (lf 1117020816129425576) (lf 3342703)) (node (lf 12953329809) (lf 963883583311200390) (lf 9445818463007429755056) (lf 98966650126366)) (node (lf 1433763) (lf 14430134419) (lf 14093884496544902529118) (lf 12080472116))) (node (node (node (lf 9961593105864873598982) (lf 2031851) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 11437260579116744491030) (lf 140752254009504) (lf 3522875)) (node (lf 102815008776339) (lf 105015911309471) (lf 68727060930637) (lf 3441021)) (node (lf 55528894341157) (lf 1053962173398220994) (lf 2056371) (lf 12080021539)) (node (lf 15906218125) (lf 6376104027) (lf 17249067257) (lf 138550679928886))))) (node (node (node (node (node (lf 1106053) (lf 117660629778496) (lf 1106053) (lf 1106053)) (lf 7449600047) (lf 14967070875) (lf 141304224751857)) (node (node (lf 113811198713999) (lf 138554572243056) (lf 113811198713999) (lf 113811198713999)) (lf 93696104730988573316399126) (lf 59930162274341) (lf 3473729)) (node (lf 981886983952621714) (lf 140200551833759) (lf 139104396091621) (lf 3408255)) (node (lf 99517145063557) (lf 100344827939109294114897932) (lf 8389566565) (lf 12886237248))) (node (node (node (lf 11074084997) (lf 15436636262) (lf 11074084997) (lf 11074084997)) (lf 35737416605713) (lf 16980353229) (lf 3326211)) (node (lf 12013723795) (lf 68723570860085) (lf 108203214782563847118569510) (lf 3359063)) (node (lf 105014166282391) (lf 1153027620231151776) (lf 69826438291535) (lf 126453501706256)) (node (lf 56628540137479) (lf 16040730831) (lf 8389615707) (lf 2031779))) (node (node (node (lf 11208417415) (lf 16107044936) (lf 11208417415) (lf 11208417415)) (lf 132503030800529) (lf 17114587355) (lf 3178789)) (node (lf 14429642899) (lf 103915996946589) (lf 132506789404901) (lf 3359079)) (node (lf 1319071) (lf 13758931077) (lf 62129856946225) (lf 117658213859356)) (node (lf 128104984289445) (lf 132505178595473) (lf 114852565098911132447113276) (lf 16644374568))) (node (node (node (lf 95117487743109) (lf 138553766936676) (lf 95117487743109) (lf 95117487743109)) (lf 11363716799950764785700) (lf 14967087265) (lf 3424565)) (node (lf 1310870) (lf 69823216705591) (lf 909419) (lf 3482023)) (node (lf 811043) (lf 40136939708425) (lf 1007735) (lf 10603790366)) (node (lf 1417261) (lf 14765670596) (lf 115457101795695841518534718) (lf 139650057355316)))) (node (node (node (node (lf 1204359) (lf 15772155968) (lf 1204359) (lf 1204359)) (lf 11745419407) (lf 1810525) (lf 17249050817)) (node (node (lf 927837190414786694) (lf 139654889193596) (lf 927837190414786694) (lf 927837190414786694)) (lf 100617260679318) (lf 107598678076773038304034852) (lf 3293509)) (node (lf 51129505521685) (lf 9371810785588751483038) (lf 139104396091565) (lf 3539327)) (node (lf 125906229436549) (lf 14832738501) (lf 8523800663) (lf 589859))) (node (node (node (lf 13221798021) (lf 16107724912) (lf 13221798021) (lf 13221798021)) (lf 62125695639569) (lf 14832738461) (lf 3514795)) (node (lf 29139004465171) (lf 68723839311901) (lf 1071983720075411622) (lf 3539287)) (node (lf 8191210140627843072142) (lf 565315) (lf 140203907735783) (lf 138548129792016)) (node (lf 127005875314855) (lf 13893165199) (lf 17114833147) (lf 17046986878))) (node (node (node (lf 40134925950983) (lf 125358687682646) (lf 40134925950983) (lf 40134925950983)) (lf 3691421747) (lf 14967038111) (lf 3375401)) (node (lf 12282159239) (lf 9298023808194401697964) (lf 132506789404841) (lf 3506535)) (node (lf 12953329821) (lf 56630687899719) (lf 13577312604388730732592) (lf 131951865233436)) (node (lf 1044928033423917192) (lf 1080978823360118928) (lf 1153060609606910140) (lf 105565196386356))) (node (node (node (lf 918828891648401540) (lf 131956831289446) (lf 918828891648401540) (lf 918828891648401540)) (lf 103915996995749) (lf 17248788641) (lf 3359031)) (node (lf 1269787) (lf 106115691405495) (lf 1958123) (lf 3252619)) (node (lf 1859747) (lf 99135754491495030974873608) (lf 1007667) (lf 15771877406)) (node (lf 12685025453) (lf 52232641470487) (lf 1153061709118423230) (lf 12214403126)))) (node (node (node (node (lf 1597587) (lf 139650862661696) (lf 1597587) (lf 1597587)) (lf 16040452239) (lf 16980353243) (lf 17248952513)) (node (lf 82209907429036952849055752) (lf 94905178124558541550665754) (lf 1062977070778040516) (lf 3457353)) (node (lf 990895282651873420) (lf 11806208975238779502624) (lf 9298240007368015970476) (lf 92368640737296)) (node (lf 1368103) (lf 15906480269) (lf 7986667575) (lf 15301640227))) (node (node (node (lf 4765048839) (lf 16913031292) (lf 4765048839) (lf 4765048839)) (lf 132504104607919) (lf 52232909938719) (lf 3293455)) (node (lf 47830836371475) (lf 95507501207548606221221916) (lf 57731273498665) (lf 3318163)) (node (lf 35736342749201) (lf 1614019) (lf 132507191861423) (lf 10940022812)) (node (lf 8486285992611741450374) (lf 8781650092566125265038) (lf 17114816699) (lf 11274838056))) (node (node (node (lf 11342520455) (lf 16644751446) (lf 11342520455) (lf 11342520455)) (lf 3691405331) (lf 140202699612375) (lf 3522857)) (node (lf 118209782145171) (lf 35738356244535) (lf 136905372803241) (lf 3211631)) (node (lf 12953329809) (lf 118211393151111) (lf 8892402629997261095088) (lf 10603487262)) (node (lf 1433773) (lf 1794259) (lf 2089087) (lf 117659824472116))) (node (node (node (lf 25840603766799) (lf 16107044971) (lf 25840603766799) (lf 25840603766799)) (lf 103366241173668) (lf 140752388325536) (lf 3506487)) (node (lf 87421711769747) (lf 140200686117047) (lf 68727060930661) (lf 3375485)) (node (lf 29139809902597) (lf 1695939) (lf 111830139851395718072385586) (lf 139648580960286)) (node (lf 15906218149) (lf 118211594469526) (lf 141304359002353) (lf 15772074038)))) (node (node (node (node (lf 4630585349) (lf 14362894422) (lf 4630585349) (lf 4630585349)) (lf 35737416622097) (lf 139103053766813) (lf 3227907)) (node (lf 7674638256168252850312) (lf 16845856923) (lf 1892455) (lf 3293515)) (node (lf 86441664369572614550798358) (lf 1441187619047604256) (lf 62129856897103) (lf 9664225296)) (node (lf 30239321546759) (lf 7449862223) (lf 2040040) (lf 1925283))) (node (node (node (lf 11208302727) (lf 15301640264) (lf 11208302727) (lf 11208302727)) (lf 106114751766673) (lf 69825364418591) (lf 3277079)) (node (lf 47832446984199) (lf 139100906021045) (lf 62129454227529) (lf 3391845)) (node (lf 88521357631633) (lf 55530505183301) (lf 8855513644349823500462) (lf 105563585773596)) (node (lf 10920940888539839889416) (lf 44535388905489) (lf 14020088513050675347548) (lf 125355600674856))) (node (node (node (lf 11342585993) (lf 15301697636) (lf 11342585993) (lf 11342585993)) (lf 12550856883) (lf 140202699514015) (lf 3309867)) (node (lf 7896026205551422750854) (lf 69823350956087) (lf 1117024664621465768) (lf 3375473)) (node (lf 1335331) (lf 1035941177349128326) (lf 974965) (lf 100066161770526)) (node (lf 1532079) (lf 14832787653) (lf 14093884496544902529086) (lf 15772057652))) (node (node (node (lf 87420906365063) (lf 16912449643) (lf 87420906365063) (lf 87420906365063)) (lf 11437512784544503578662) (lf 6913040483) (lf 3178813)) (node (lf 837756402579759250) (lf 140200551866551) (lf 68727060930605) (lf 3473789)) (node (lf 55528894275589) (lf 7315529805) (lf 1859795) (lf 12080930868)) (node (lf 3288719399) (lf 104576584825608357357961242) (lf 141304358969537) (lf 139650191573046))))) (node (node (node (node (node (lf 1204357) (lf 125357211287616) (lf 1204357) (lf 1204357)) (lf 11879702695) (lf 14698569883) (lf 17249050873)) (node (node (lf 96217938911367) (lf 139654083887216) (lf 96217938911367) (lf 96217938911367)) (lf 105015642742935) (lf 107598678076773038304280644) (lf 3506497)) (node (lf 1286173) (lf 140200551768223) (lf 132507057823949) (lf 3441023)) (node (lf 125906229469349) (lf 14027432133) (lf 8389566517) (lf 1597475))) (node (node (node (lf 13221568645) (lf 1925187) (lf 13221568645) (lf 13221568645)) (lf 62126769446957) (lf 14832738461) (lf 3350935)) (node (lf 14161207443) (lf 35738221977629) (lf 1071984270166999238) (lf 3424599)) (node (lf 122606218043535) (lf 1153027620231053472) (lf 69826438291503) (lf 15771762704)) (node (lf 88858040197222780681601030) (lf 14027448463) (lf 8389615675) (lf 16912449571))) (node (node (node (lf 13355901063) (lf 2031688) (lf 13355901063) (lf 13355901063)) (lf 132504104607889) (lf 14967070879) (lf 3227941)) (node (lf 10671546503) (lf 139100905971885) (lf 136904835916005) (lf 3408231)) (node (lf 10805829777) (lf 15369543813) (lf 13577312605488510992464) (lf 125354795368476)) (node (lf 128104447385737) (lf 16174948557) (lf 14020088509751603462204) (lf 138549740404776))) (node (node (node (lf 95118293082253) (lf 139653278580836) (lf 95118293082253) (lf 95118293082253)) (lf 11363716799950764785684) (lf 17248805073) (lf 3473717)) (node (lf 1228936) (lf 69823216705567) (lf 876643) (lf 3539313)) (node (lf 1351843) (lf 44535120437257) (lf 974947) (lf 117658348077086)) (node (lf 4094042157) (lf 1802436) (lf 141304358985919) (lf 105565330604086)))) (node (node (node (node (lf 1335431) (lf 131954281152576) (lf 1335431) (lf 1335431)) (lf 16040452263) (lf 68725718605853) (lf 17249018097)) (node (lf 927837191354310790) (lf 104465886920854) (lf 130307766132933) (lf 3375433)) (node (lf 51131384602653) (lf 9371806279240076607646) (lf 139104127590605) (lf 85771570872336)) (node (lf 6641602578041397330052) (lf 15906480325) (lf 8523800631) (lf 1335368))) (node (node (node (lf 882795696314450053) (lf 2031683) (lf 882795696314450053) (lf 882795696314450053)) (lf 62126769446929) (lf 16980353181) (lf 3547567)) (node (lf 29139004465157) (lf 33538661785629) (lf 1908841) (lf 3293529)) (node (lf 1318945) (lf 581699) (lf 132507192058063) (lf 139647641436176)) (node (lf 127005875364007) (lf 16040845519) (lf 16980599003) (lf 98967321215016))) (node (node (node (lf 40134926016521) (lf 126458199326806) (lf 40134926016521) (lf 40134926016521)) (lf 3959857203) (lf 17114587343) (lf 3408169)) (node (lf 14429642887) (lf 9298023808194401632412) (lf 136904835915945) (lf 3539303)) (node (lf 1319069) (lf 47833655336967) (lf 141303419347121) (lf 16644276252)) (node (lf 1044931881915957384) (lf 1728595) (lf 1153060609606779068) (lf 12080144436))) (node (node (node (lf 918828892453707908) (lf 16644882534) (lf 918828892453707908) (lf 918828892453707908)) (lf 103366241173668) (lf 17248690337) (lf 3408183)) (node (lf 17044376608787) (lf 140200686117051) (lf 1925347) (lf 3449251)) (node (lf 1351717) (lf 12175328519692063703106) (lf 811091) (lf 131951999451166)) (node (lf 15906250925) (lf 103367511432038389123694614) (lf 1153061708313116862) (lf 117659958689846)))) (node (node (node (node (lf 873787397950718084) (lf 589891) (lf 873787397950718084) (lf 873787397950718084)) (lf 1450033) (lf 14832853149) (lf 9482770506747171700928)) (node (lf 6493974569610265067656) (lf 12819341499) (lf 1062977070778040484) (lf 3539273)) (node (lf 990895282853224588) (lf 1441187619047702576) (lf 9298226494919463764140) (lf 98965710602256)) (node (lf 30239724216359) (lf 1695823) (lf 17181909224) (lf 15302156388))) (node (node (node (lf 79187223900077411688054791) (lf 17046683715) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 132503030849681) (lf 69825364451359) (lf 3457297)) (node (lf 47832446984211) (lf 106115557187765) (lf 62129454243913) (lf 3514795)) (node (lf 35736342732817) (lf 1630403) (lf 140203773452495) (lf 92369446043676)) (node (lf 1384489) (lf 1712209) (lf 16846119099) (lf 13087604776))) (node (node (node (lf 9731907717) (lf 138552827412566) (lf 9731907717) (lf 9731907717)) (lf 12282405043) (lf 140202699612319) (lf 3162411)) (node (lf 100615985488007) (lf 69823350956091) (lf 1117024664621465828) (lf 3285391)) (node (lf 1319057) (lf 127007486173319) (lf 9445818464107209818288) (lf 10940039198)) (node (lf 1417379) (lf 1728659) (lf 69827243663455) (lf 125356405981236))) (node (node (node (lf 43432789811215) (lf 16108052592) (lf 43432789811215) (lf 43432789811215)) (lf 12617949348) (lf 1153043565163184288) (lf 3522871)) (node (lf 102815008792731) (lf 140200686117039) (lf 62129722662989) (lf 3391869)) (node (lf 55528894308389) (lf 1794255) (lf 2056419) (lf 11274616867)) (node (lf 12684992653) (lf 122060220711062) (lf 17249067261) (lf 131953610063926)))) (node (node (node (node (lf 2483200005) (lf 15301640259) (lf 2483200005) (lf 2483200005)) (lf 62126769446959) (lf 1810637) (lf 3252619)) (node (lf 7674638256168252833928) (lf 9224227824150620029082) (lf 108203214782563847118798918) (lf 3342667)) (node (lf 86441664369572614550798350) (lf 1441187618913386528) (lf 62129856897071) (lf 9664266256)) (node (lf 56628540153895) (lf 100949364644900102929432590) (lf 17181909224) (lf 16107044899))) (node (node (node (lf 13355786375) (lf 15435874376) (lf 13355786375) (lf 13355786375)) (lf 132504104607917) (lf 69825364353055) (lf 3490079)) (node (lf 10256777031044682629126) (lf 106115557138605) (lf 62129454227497) (lf 3424613)) (node (lf 10805829789) (lf 55530236715013) (lf 9372026984762365821102) (lf 10469531676)) (node (lf 10920940892388331929608) (lf 62127843385361) (lf 14020088513050675347516) (lf 126455112319016))) (node (node (node (lf 756683911430455428) (lf 15772450916) (lf 756683911430455428) (lf 756683911430455428)) (lf 12282388627) (lf 9371950412022486253726) (lf 3326251)) (node (lf 10805764233) (lf 69823350956079) (lf 1117024664621449384) (lf 3408241)) (node (lf 303139) (lf 1035945575395639430) (lf 1007733) (lf 105563719991326)) (node (lf 1925295) (lf 14765670596) (lf 14093884496544902398014) (lf 131953475846196))) (node (node (node (lf 113809185431687) (lf 16913358972) (lf 113809185431687) (lf 113809185431687)) (lf 11437512784544503578646) (lf 106993846205060452603936802) (lf 3375425)) (node (lf 981871590655615122) (lf 140200551866527) (lf 68726792429645) (lf 3539325)) (node (lf 88255274378863047984037892) (lf 7315497029) (lf 1859763) (lf 12214255651)) (node (lf 4228259887) (lf 14967087323) (lf 17249067249) (lf 12885450816))))) (node (node (node (node (node (lf 1335429) (lf 126456722931776) (lf 1335429) (lf 1335429)) (lf 12819243183) (lf 16846119067) (lf 141304224751809)) (node (node (lf 113810124955783) (lf 16913465468) (lf 113810124955783) (lf 113810124955783)) (lf 104465887019174) (lf 107598678076773038304280612) (lf 3522881)) (node (lf 51129237069845) (lf 7084410014100092207262) (lf 132507057823917) (lf 3473791)) (node (lf 125905424130181) (lf 14832771277) (lf 7852564533) (lf 1335363))) (node (node (node (lf 11074117765) (lf 1925315) (lf 11074117765) (lf 11074117765)) (lf 35737416572945) (lf 16980353181) (lf 3416479)) (node (lf 14161240211) (lf 68723839311925) (lf 1071984270166999206) (lf 3473751)) (node (lf 8191075032088930599054) (lf 1153027620096835744) (lf 110620845065368920025317422) (lf 131951059927056)) (node (lf 100617059377319) (lf 14966972615) (lf 8523833435) (lf 16912769148))) (node (node (node (lf 13356032135) (lf 16912449608) (lf 13356032135) (lf 13356032135)) (lf 7084346957107568115856) (lf 14967038159) (lf 3309861)) (node (lf 12282224791) (lf 139100905971869) (lf 128108608659625) (lf 3424615)) (node (lf 12953329823) (lf 1026932878448541828) (lf 13577312605488510992432) (lf 126454307012636)) (node (lf 792726454291169416) (lf 14027432081) (lf 139105067180221) (lf 139649252048936))) (node (node (node (lf 112710479126669) (lf 15435915366) (lf 112710479126669) (lf 112710479126669)) (lf 11363716796102272647188) (lf 17248805025) (lf 3506485)) (node (lf 10738647176) (lf 69823216672815) (lf 1007723) (lf 3359091)) (node (lf 1368227) (lf 4899512329) (lf 974899) (lf 125354929586206)) (node (lf 7315267629) (lf 1761367) (lf 1153061709118554334) (lf 12214362166)))) (node (node (node (node (lf 1597575) (lf 16644571200) (lf 1597575) (lf 1597575)) (lf 12819226767) (lf 68725718491165) (lf 141303956250817)) (node (lf 1187857) (lf 855784546461073558) (lf 128108474179749) (lf 3408201)) (node (lf 990879889489084556) (lf 1581121) (lf 139104127590573) (lf 86871082516496)) (node (lf 8412490009117514285188) (lf 13758931085) (lf 7986798679) (lf 14362001443))) (node (node (node (lf 2617434119) (lf 2031811) (lf 2617434119) (lf 2617434119)) (lf 132503030849705) (lf 1826911) (lf 3383707)) (node (lf 1243008891726479364) (lf 68723570810925) (lf 62129454243941) (lf 3391835)) (node (lf 18144022470673) (lf 680003) (lf 140203907735759) (lf 86871887822876)) (node (lf 127005875298439) (lf 14966972559) (lf 16980598971) (lf 100066832859176))) (node (node (node (lf 9731907719) (lf 15772336214) (lf 9731907719) (lf 9731907719)) (lf 3557187603) (lf 14966972575) (lf 3424553)) (node (lf 14429905047) (lf 9298010295745849426076) (lf 136905372803301) (lf 3178861)) (node (lf 10805813393) (lf 56629748359175) (lf 9445818464107210014928) (lf 138548935098396)) (node (lf 385069) (lf 5839151123) (lf 1139548160517701820) (lf 13087703092))) (node (node (node (lf 1171471) (lf 138553901154406) (lf 1171471) (lf 1171471)) (lf 12617949362) (lf 140752388325584) (lf 3424567)) (node (lf 32437673631771) (lf 106115691372719) (lf 2056427) (lf 3187075)) (node (lf 29140078370853) (lf 1695949) (lf 811059) (lf 16644292638)) (node (lf 12684992677) (lf 122060220809414) (lf 1148555359906676926) (lf 125356540198966)))) (node (node (node (node (lf 1089541) (lf 1597512) (lf 1089541) (lf 1089541)) (lf 35737416622121) (lf 16980353243) (lf 3162371)) (node (lf 7674566190327676371080) (lf 12685107355) (lf 1044961022799544484) (lf 3195211)) (node (lf 1302559) (lf 1441187619047702560) (lf 1957999) (lf 100065222246416)) (node (lf 25841275035655) (lf 6376005711) (lf 17181909224) (lf 15435874339))) (node (node (node (lf 9597689991) (lf 17047249022) (lf 9597689991) (lf 9597689991)) (lf 106114751766697) (lf 69825364418639) (lf 3490067)) (node (lf 47830836371463) (lf 106115557187741) (lf 62129454243881) (lf 3309923)) (node (lf 1297054836638056464) (lf 1728707) (lf 140203773452463) (lf 98966515908636)) (node (lf 26940786663461) (lf 62127843434569) (lf 2072701) (lf 11274879016))) (node (node (node (lf 92918464454789) (lf 139652339056726) (lf 92918464454789) (lf 92918464454789)) (lf 12550840499) (lf 140202699579599) (lf 3195179)) (node (lf 118209782210711) (lf 35738356211759) (lf 1080992019110461608) (lf 3309935)) (node (lf 1581217) (lf 127008023044231) (lf 9445818464106941382832) (lf 92369580261406)) (node (lf 1532077) (lf 14698602707) (lf 69826975227999) (lf 126455917625396))) (node (node (node (lf 25840603750407) (lf 2031723) (lf 25840603750407) (lf 25840603750407)) (lf 1499191) (lf 140752388227232) (lf 3391803)) (node (lf 120407194837147) (lf 140200686117023) (lf 62129722662957) (lf 3416479)) (node (lf 55528088969221) (lf 1925327) (lf 2056403) (lf 11275624488)) (node (lf 15906349229) (lf 2818120) (lf 141304358969585) (lf 16644489270)))) (node (node (node (node (lf 4630683653) (lf 15302418532) (lf 4630683653) (lf 4630683653)) (lf 35737416605737) (lf 2072797) (lf 3260675)) (node (lf 1543675923) (lf 1548349) (lf 108203214782563847118798886) (lf 3457357)) (node (lf 86441664369572614550765582) (lf 141300197728433) (lf 69826572574799) (lf 117657408552976)) (node (lf 56627600613383) (lf 14027448519) (lf 2056315) (lf 16107462768))) (node (node (node (lf 11208351879) (lf 876616) (lf 11208351879) (lf 11208351879)) (lf 132503030833297) (lf 12913288357382577569822) (lf 3522847)) (node (lf 10671546515) (lf 106115557138589) (lf 57731139051561) (lf 3457381)) (node (lf 10805829777) (lf 11953832472922519257092) (lf 9372022478413690945710) (lf 13087506460)) (node (lf 10920940892388331913224) (lf 16174948559) (lf 14020088513050675216444) (lf 15771959336))) (node (node (node (lf 42333143965709) (lf 131956697071716) (lf 42333143965709) (lf 42333143965709)) (lf 1482805) (lf 14967087313) (lf 3375413)) (node (lf 10738647176) (lf 69823350956063) (lf 1925227) (lf 3441009)) (node (lf 319523) (lf 44535120453701) (lf 958563) (lf 10603749406)) (node (lf 1532067) (lf 1802450) (lf 14093884496544365527102) (lf 16644472884))) (node (node (node (lf 96217938927759) (lf 17047576702) (lf 96217938927759) (lf 96217938927759)) (lf 11437512780695877238806) (lf 15504023779) (lf 3408193)) (node (lf 981886983952629915) (lf 105015642808479) (lf 68726792429613) (lf 3359103)) (node (lf 99517413531813) (lf 7315628109) (lf 1728691) (lf 12215148598)) (node (lf 7449485359) (lf 16846135515) (lf 141304358904001) (lf 13087801408))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x223609882d9062d 0xa942e7842d0e99 0x954144488f853e 0x224e0c182749123) (w 0xba444ac5a10bb9 0xbd40f048978b1a 0x180423c42ed85da 0x1aee37b86ba9133)) (q (w 0xe3c035489b8dba 0x227e22b83ee913b 0x19aa351c7010d45 0x1bdc37a48a18e02) (w 0xb9c0ca827a9147 0x190c32c817d03a2 0x185c30d86190c3a 0x176a321c58d0002))) (q (q (w 0x15dc2f348a58a32 0x22a61e983de914f 0x43c08a82970205 0x17742b5827c9157) (w 0x18a431587050ce6 0x1f0a314c6a50d52 0x13c0298729044e 0x22b62bb83de8c57)) (q (w 0x92c13e48af8b92 0x16ac2e448b18172 0x22d606483f09167 0x1bcc45bc7010dfd) (w 0x10ec2df85dd1173 0x1b7245dc5a10b16 0x96c08048bd9146 0x184440848bf84ba)))) (q (q (q (w 0x50c07348c18c0a 0x231623d849c9187 0x1a5a463c6f70cfd 0x16ac2e648c98de2) (w 0x18bc37385729197 0x233630084728dcf 0x1a9a331c6ed0cc5 0x197a467c6c90dc6)) (q (w 0x134440248d19142 0x1982469c7b1101e 0x112c1f848d5918e 0x23662d585ca91af) (w 0x19f246dc2db0bb9 0x17d446548dd8e02 0x237e38086f29197 0x49a470c8a10cf9))) (q (q (w 0x19ac13d48e38272 0x9a42b0826091cb 0x9a638086da84c3 0x226c2a548e78d86) (w 0x196c359869a9137 0x1972474c1d106da 0xf7a32ec1d10c4a 0xbdc09548eb87a2)) (q (w 0x23be2b7848891db 0x2222478c2c70b99 0x116445a48f38b16 0x22d621683de88b3) (w 0x198247ac1e903c1 0x20bc00a48f78dee 0xbec0f0482f8f46 0x237646e86fe85f7))))) (q (q (q (q (w 0x55c40148f98636 0x23f60a680e091f7 0x1b0a47fc44b07e9 0x240e35c89018e02) (w 0xa2a482c5a70bb9 0x16b420449078afe 0x242e211846e9213 0x232a32dc65b03a1)) (q (w 0x114423b48cb883e 0x9a437f490d8286 0x23c2487c5db04d3 0x11444764911884e) (w 0x237445248ed828e 0x1d8400a49138b12 0xa2c3bf47558eaa 0x523b0c16702d2))) (q (q (w 0x20dc3fd80cb0182 0x245e4708316922b 0x1be2331c6630df1 0x198c2df49198dda) (w 0x124074466384c2 0xfc248ec12d1237 0x238413c491f87a2 0x1bca490c2d9111a)) (q (w 0x16342df827b1142 0x9ea491c5a105b6 0x19f418b492585b6 0xb6c48b827a924f) (w 0x231c37a49298b1a 0x1932495c317118f 0x6e4496c6610dee 0x5d411484bd04c6)))) (q (q (q (w 0x193c3768680925f 0xdb446486d29263 0x5b40dc46d38a4e 0x1a9637686a49193) (w 0x179a348c6ed0d21 0x1bb433749338b56 0x1bac30d466f8e0a 0x144a49ac0010cb2)) (q (w 0x24de249849703e6 0x193a49cc2c503c1 0xaec49c464f8dda 0x189c37a85be9273) (w 0x24de1a289369277 0x121a49ec24b04c5 0x954138493f8ad2 0x250e14f826e9283))) (q (q (w 0x16344a2c24b04f5 0x49c14c8308928f 0x189431143098256 0xbe40f781e08c47) (w 0x954448827104de 0x1aa635a86a88c4b 0x252625e81750371 0x251a4a5c25b03c1)) (q (w 0x16842df494785b6 0x253e1758322929b 0x16fa4a8c6f30b7d 0x235418b49539256) (w 0x153a4abc26512ab 0x22c24acc55703da 0x256428a48b18b26 0x16cc0f0495b8a9e)))))) (q (q (q (q (q (w 0x257e46385bc92bb 0x25861538585063a 0x16f24b1c4fb0b79 0x186c00049658a86) (w 0x18bc472461b8c3a 0x18be07a81288c3b 0x239641d84f31085 0x59c0d6894b0511)) (q (w 0x259e12a87da9297 0x19d2329c62d0ca5 0xb442ed49698c5a 0x18b6316866892d7) (w 0x742334c93503a1 0x15bc13d46598cb2 0x25b62b48484926b 0xdb24b7c4bf10bd))) (q (q (w 0xad40f046998d32 0xb0c15c81e092e3 0x25ce46385c48573 0x9ca370c6e30dc1) (w 0x3dc20449758af2 0x11562d8845512ef 0x19324a4c2291291 0x7bc13749798d76)) (q (w 0x24962c6892492f7 0x2349c6e30d25 0xc7230bc6190c2e 0x1b8c32846198cfe) (w 0x2576277895c92fb 0x25fe2c982d90501 0x9e24c0c5ab0bd1 0x9fa13cc2810ace)))) (q (q (q (w 0x102c1ef42818496 0x26161a284969307 0x254a4c3c2e91175 0x168449482db0ac2) (w 0x262618185ee92a7 0xd6248bc9171289 0x15ac2df4359866a 0x198437a82651317)) (q (w 0x8fc04c46278c4e 0x1bd61a283e48cc3 0x26361ea825d0b01 0x17ba4c7c0f30151) (w 0x15404b499185fa 0x19ac380864a812f 0x264e07b81108cd7 0x25124cac12d01c5))) (q (q (w 0x2554131499785b2 0x266627985ba92ab 0x266e27d82af0b79 0x26424cec2970595) (w 0x8b418c49918b66 0x16f437186fa933f 0x24bc4a4856b0ca2 0x194627982a70b0a)) (q (w 0x151a4b8c2bd12e1 0x9924d0c5d904d2 0xce41f249a391a2 0x15a42058485134b) (w 0x26a61e883e0934f 0x17724d5c7010d71 0xa224d6c43b05be 0x15bc24349af818e))))) (q (q (q (q (w 0x155c1c485509363 0x243e48785469367 0xc94191823112e1 0x26de28c85d8936b) (w 0x3c607780f111d1 0x152237fc9ab0dfd 0x1c124d5c5d904d2 0x18442cc49b98dda)) (q (w 0x132430685969377 0x74c0eb830a8b2f 0x26fe23f84a8937b 0x246435e49c1898a) (w 0x270e22383ee9233 0xfca4e2c25504dd 0x34c41749c787a2 0x272e1e981009393))) (q (q (w 0xade15b82c103c1 0x1b0a160c4510bd5 0x13cc24f85bd11be 0x167246fc58308f6) (w 0xea429e49cd8c22 0x27460f88114939f 0x274e291852511d1 0x1b7a4eac56d0941)) (q (w 0x1b7e36385470dda 0x241c14482090365 0x10c447449d78afe 0xdec27d82e305ce) (w 0x151c2ed85d9072e 0x1bb436d87050a92 0x128c36186c70e02 0x14642c485a1033a)))) (q (q (q (w 0x13cc36f849e8d87 0x1c0601d80e68dbf 0x27662d0851911bd 0x1b7e23d85190dbd) (w 0x276e074802304e1 0xfb24eec43b112d 0x19c435382830ae2 0x178c2b5828293bf)) (q (w 0x1bb437187050ce2 0xada4f0c6c70d92 0x278e192832705de 0x8cc0f082b7129d) (w 0x12724a7c9e3047a 0x10ec4ef49e38ad2 0xa0a4efc2e90172 0x127c344856f0cea))) (q (q (w 0x10ec4ee89e10e16 0x1af233ac2e90172 0x26e436346bd8dda 0x278621784769373) (w 0x1b224d5c5a11355 0xefc23b46c98dc6 0x1d86067876093cb 0x279e1df844708ed)) (q (w 0x19a24f4c07301e1 0x3bc076807100e6 0x3be097811b023e 0x1afa4f5c4f30b79) (w 0x941f046bf8dc6 0x27be01283e493db 0x16724f8c4c50b35 0x8f40f049f38992))))))) (q (q (q (q (q (q (w 0xc8c19382eb05de 0x6b60d6828693eb 0xa724fbc2eb03c1 0x107c2e840f581ea) (w 0x1c060218700853b 0x23d24fcc15701c5 0xf425448f5840e 0x16ec45e854a93f7)) (q (w 0x15f62be827093fb 0x21b2311c6230001 0x16844fe49ff833a 0x7b60f6849893fb) (w 0x280614f82d10645 0x1db233ac5190ce9 0x128a501c7f50172 0x1fc0954a058696))) (q (q (w 0x28262c589ac940f 0x22ea505c2950615 0xc0417d4a0d85be 0x283e0ed82cc85f7) (w 0xa1a508c18b04e1 0x16ac18085e9041a 0x2244104828a8603 0x11ec24f4a1384aa)) (q (w 0x22445098a0a942b 0x25ee4bd82709417 0x36a50bc44907e1 0xfb250cc0050006) (w 0xa3250dc7090d52 0x151a50ec19305a2 0x119c0734a1f8a32 0x8a4113872688cf)))) (q (q (q (w 0x160c279895e9443 0x289623580e89447 0xc64343c6890d0d 0xb7c18c4a278e16) (w 0x28ae1de854a9453 0x452516c2fb1121 0x11ec2504a2f804e 0x167c2e74a318696)) (q (w 0x284c3128a0a9467 0x28c2312c25504de 0xc0449c4a138b1e 0x164c33a430184aa) (w 0x28c602182868ceb 0x146425189b90bc1 0x1b1a51ac58b0696 0x5a413846c78dda))) (q (q (w 0x107c1ef46ed82ca 0x74c0ed82ce946f 0x28ee23f84a49473 0x1c6638c822b1019) (w 0xb7c2d08a271359 0x1a2431f4a3d8b16 0x28fe2d085da8c7f 0x1ce24d6c5a11359)) (q (w 0x2572520c7f90556 0x14c62f685eb0a62 0x290e43782ab0e8d 0x291642382ab0e81) (w 0x23e64d682df11f1 0x291e12a825901b5 0x63a524c43b1129 0x2272525c02703e2))))) (q (q (q (q (w 0x594525489d8052 0x14fe275853e9497 0xd6a29dc4eb0a75 0xccc1a3435b866a) (w 0x6c60b381b0868f 0xd720d9c1670365 0x13ac29e4335866a 0x1446274851086bb)) (q (w 0x1452289c4e90a25 0x5940c7451589d2 0x6360b2818c831f 0x23d20c8c1650321) (w 0x13ac4e7453d82ca 0x1406270850089d7 0xcfa0d2c15f0349 0x138c294433f8656))) (q (q (w 0x149e27185268a53 0x5f223ec4e508f9 0x1eac48a417d82ba 0x24562588a1291eb) (w 0x236a4e7c5891149 0x2e44bf48db8b1a 0x26b62c589ac92ff 0x29224efc58d13bd)) (q (w 0x16343144a138b16 0x1b7e25786de8c53 0x23e24ecc4af13b1 0x12d451a48f98b16) (w 0x274e27189d2946b 0x1b0a46fc4af11bd 0x57432146c3896e 0x188631080008c87)))) (q (q (q (w 0xd2000c61f0001 0x18dc05040358c62 0x187e32a81d08143 0xa4a0e8c65703a1) (w 0x19e414946318cee 0x18de34b836c8527 0xdb232ac69b06d9 0x1a7c1c1436d8d3a)) (q (w 0xe76350839c8707 0x11f21fdc6af07f5 0x1ba42b9447d8d6e 0x18c637b86308ae7) (w 0x15ca1fdc6f707f5 0x1b8c31a45738dee 0xe0e37183828c6b 0x18f21cec6e30739))) (q (q (w 0x1ad401a463d8d6a 0x28635a80a0806b 0x187a149c6890525 0x1bc40e8461f8dde) (w 0x18de378863683a3 0x1922322c6eb0c89 0x1b5400046498dd6 0x18ce35986328003)) (q (w 0x1ab232bc6b30d15 0x1acc31046778d66 0x195635986548c43 0x5233cc8270029) (w 0xcdc00a437386e6 0xcce1998014866f 0x52344c7850029 0x1ed400a43298652)))))) (q (q (q (q (q (w 0x1a5e40f80148d17 0x5234dc8170029 0x20cc00a469d8ffe 0x1a8641b80148d3f) (w 0x52356c82b0029 0x1fa400a46af9036 0x1ad641180148d67 0x5235bc7cf0029)) (q (w 0x4c1bc40158e7e 0x1b563c483788027 0xde2004c00906f1 0x1e6c36a400f801e) (w 0x19e63cd867886f3 0xca20adc15b0d11 0x58c23e43298f0e 0x1a263bb868a88fb))) (q (q (w 0x1a6a345c7950d2d 0x1e0c34e46978f1a 0x1a763d3869e8d37 0x1ab234fc7ab0d41) (w 0x1e4435746a18f3e 0x1abe3bf86b28d5b 0x1ada359c7990d69 0x1ccc00a46b58ef6)) (q (w 0x1ade4a5828c802b 0x276236ac5890dbd 0x161c49746df8b12 0x3c00483368dc7) (w 0xf54453852f0dd3 0x1bbe27884988dd7 0xf84205857b0b8a 0x238418946f187ca)))) (q (q (q (w 0x122a37bc2d91162 0x23bc131473382ea 0x1134374473f82ea 0xf4c27485090dd6) (w 0x107c1ef88af07aa 0xa94153874e8dd3 0x93c12686688dd7 0x98413281730eff)) (q (w 0x23dc35d873e8f07 0x4c417473f8b0e 0x1e1643c8009001e 0x1e2606580c10665) (w 0x1ed606580c1105d 0x18b435e89b104c5 0x13cc2de86fd0df2 0x1f3e2c28175097a))) (q (q (w 0x1fa616c80b904f9 0x9f23ffc58313d5 0xba44ee870b12d2 0x153a40bc0b90496) (w 0x3a40dc505078a 0x173240fc443089a 0x15dc411c51103ee 0x22bc1ef83e5071a)) (q (w 0x4242dd4827883e 0x18fc451811b0ffe 0xba44ee870b0e06 0x42627985a10876) (w 0x16cc4bd82cd04dd 0xbec144482b8af2 0x8b42798a2a9067 0x1f441a587d6906f))))) (q (q (q (q (w 0x10e4219865491df 0xb7c16c87fa8867 0xa9c15587368873 0x208e41185c8925f) (w 0x252e22683bf08dd 0xf7c4d8c3d50665 0x160c08449d987ca 0x17144d387fe8213)) (q (w 0x13cc36e86bb1146 0x47a4d3c583106e 0x47c03a811b13d2 0x1bde15286f693d3) (w 0x268e12589a31161 0x27ae06580c10d11 0x28ae06580c10d69 0x15a433286bf090d))) (q (q (w 0x161c25e87cf04c6 0x1742524c4f302ea 0xbd41924a4d885a 0x8c411d89f685eb) (w 0xf8a4fbc3270646 0x15ac5244a4f8672 0x292c08a47cf8f9e 0x67c3344a4984ea)) (q (w 0x8c40f04a518332 0x67424f42318476 0x2852529c47b0a32 0x95c07a4a55833a) (w 0x295e114831c81eb 0x296627084e30a8d 0x296e0af815d0371 0x1e1252ec4bd10c1)))) (q (q (q (w 0x1240df4a5f88a6 0x298e2d785cc94c3 0x1282532c02b068d 0x16345294a67833a) (w 0x3c009869a94a7 0x66c13f4a698012 0x29b628c849c94d7 0xb942ee4a6f88f6)) (q (w 0x58c243879294e3 0x18fc08d4a7382ba 0x29de279848494eb 0xcac198881d1062) (w 0x139c2de887a94f3 0x16843ff44e789c2 0xace33d82b290f7 0x19ee1c78029068d))) (q (q (w 0x176a4e4c0d91391 0x247a53dc1fd03fe 0x13942434a7d81ae 0x2a062b784a094ff) (w 0x2852018c0310941 0xc20fdc1ff03f6 0x14ac2ab4031805e 0x9cc2bc85cc83ff)) (q (w 0x2a161e883e29507 0x16f253fc4e114fd 0x16f2543c4ff03ca 0xac199496d92da) (w 0x202c5344a8982ca 0x2a2e2d485da94d3 0x26a546c52f1265 0x1b442804a8f80fa)))))))) (q (q (q (q (q (q (q (w 0x1b642934a918caa 0x2a4e49881bc8a4f 0x27241f84a958636 0x2a5e34383169393) (w 0x2a6614781930375 0x177e2f085630bbd 0x236a2f0c31b11ba 0x228445b827d0ad6)) (q (w 0x27fe25589fe9537 0x1e1252ac59114a9 0x22dc2ee4a9d8852 0x2a861a483f4953f) (w 0xf7c1f0838b068d 0x2532552c0051547 0x2a9e16d892b9256 0x2712554c5f70b31))) (q (q (w 0x241a34a0b9416 0xf7c1f0838b1557 0x2abe4b486cc955b 0x192a4afc95f062d) (w 0x24c4189461d8c3a 0x2ace2c685da9563 0x27ca55ac40b11d5 0x17c446c49f38bee)) (q (w 0x25be260896e91b3 0x8ce11e823303c1 0xfca11ec60f0b31 0x16445334ab786ae) (w 0x4c00786a09573 0x228413e4abb90ea 0x163454d4abd8cfa 0x13ec4b9831c9537)))) (q (q (q (w 0xb6c54d49738552 0x129410681b09537 0x193c464420d8952 0x2afe108853a9193) (w 0x244e2d089130635 0x121c50a81b70a8d 0xf6419b4ac18dc2 0x2b162d085d89587)) (q (w 0x22ca4adc52f12b5 0x262214c5090852 0x1662563c23500fe 0x13f424246078c0e) (w 0xd1a19dc5830676 0x68413d44fd871a 0x9fa564c59105ae 0x8404c4acb8346))) (q (q (w 0xe143c24acd8136 0x2b4615385bc959f 0x26404d802100d9 0x14642d089a080db) (w 0x18142cc49a18b12 0x2b562fc859895a7 0x243a084c0b90211 0xf92487c4f30b42)) (q (w 0x18242e44ad788d6 0x2b6e20f83e495b3 0xf8256ec42f11b5 0x276c0128adf8afe) (w 0x2b8e06780e295c3 0xfcc223803d06b5 0x32446b4ae587e2 0x27ee01d89fa91af))))) (q (q (q (q (w 0x1662573c33907c1 0xec0724ae98bf6 0x33c1f84aeb8516 0x168449d870295db) (w 0x2bbe02a80e89277 0xfca4f5c05513d5 0xd6a578c0cf120e 0xfcc1f88af3874e)) (q (w 0x39a57bc3d915eb 0x2be6027813f018a 0x63a57dc5190bbd 0x3a257ec02b091e) (w 0x9d257fc0e30072 0x9401580e90642 0x9c44bd818e9603 0x141c0c484949607))) (q (q (w 0x2c1e17f89ae960b 0x37a584c47f0929 0x11fc24940df80aa 0x162c44a4b0b898a) (w 0x9545188890961b 0x26de2c489b69463 0x29de23d858314ed 0x14644db82690a89)) (q (w 0x2c3e4dc85da84d3 0x28d616f843b1469 0x2c4623d84af090d 0x2c4e0af816104f5) (w 0x20d258ac47f0b01 0xa9c3e74b1785b6 0x2c6e30884729633 0x9645444b1d82ae)))) (q (q (q (w 0x1ff2544c27504de 0x11cc58d85f9162e 0x10ec31483ec962f 0x100420283de8c53) (w 0xc544b285da880b 0x1b9c33f87030de6 0xcbc12582a70ae6 0x15ce16d85a10662)) (q (w 0x2e44d6843b1435 0x25962c9832f065a 0x249a50dc14308e5 0x20d42d082db0dce) (w 0x11c4237812d0bfa 0xa9c1258331065e 0x2c6e0c28274924f 0x1aaa58fc52b0bcd))) (q (q (w 0xd145554a7594ea 0x11661e884589643 0x92c15386e712a1 0x22aa4a8c331065e) (w 0xcb4314406980d2 0xfb2314c0b9065e 0x29d6197832d14ea 0x14bc591c44d0bd9)) (q (w 0x4c0048328964b 0x3a2594c3bf164f 0xe940954b2b8046 0x2b7a597c477165b) (w 0x12aa56fc26f1512 0xcb45334b318a6a 0xf145944a678662 0x2cce22885ec9653)))))) (q (q (q (q (q (w 0x2c8259ac42d0b9d 0x11e456d844f0712 0x40c080813d08e6 0x15dc2e685c9052e) (w 0x2094302841f07be 0x18f408d4b218652 0x20b42028b20966f 0xfc41d383f29643)) (q (w 0x2cee0538a369673 0x2c8259ec64d037d 0xe2c1f04b219676 0x94074438b87be) (w 0x2cfe53387b29677 0x299e2c884b914cd 0x2cfa5a0cabd062d 0xc6a59fc4ad09a6))) (q (q (w 0x20945944b43844e 0xa6c14c85ea9653 0x2d162d088da8537 0x249a5a3c3d111ad) (w 0x2544414840b1652 0x16842c685850ae6 0x2546256859a924f 0x20b25a4c5f90b29)) (q (w 0x26e424e4b4b95aa 0xcb428c89cf169b 0x9244a14b4f8662 0x1ae434386e7062a) (w 0x1ecc53c82290d82 0x166c40e84cd0b06 0x20a45a7882113e2 0x249c3e685990c1a)))) (q (q (q (w 0x20d42c685a105b6 0xcc419789511696 0x10144168b211062 0x160c53c49278fce) (w 0x20844f88b4b903a 0x2d4641885a1169e 0xb6c2c6882d12a2 0x10bc46d87030d76)) (q (w 0x2c8441885a1124e 0x2cfc4104b538fce 0x20a430685970b3a 0x236c38286c716a6) (w 0x2c84418858d0b42 0x249c21787e7105a 0x249e56a88348b3b 0x26da2cec82d0b3a))) (q (q (w 0xcc41968519169a 0x26ec3fe4b218b42 0x16622cec82d0b3a 0x13142ca4b3f8c1a) (w 0xed42058470969b 0xc6c2a585bb025a 0x1afc34386dd0df6 0x13cc53c86c10d76)) (q (w 0x29e6418881d0b06 0x23aa5a9c41d07c9 0xf441f74b558842 0xfbc02283f096af) (w 0xd4c1c5800e96b3 0xf445ac83f30806 0xd4e2ce8825019a 0x2d3a5adc3d116b1))))) (q (q (q (q (w 0x10c1f94b5d85b6 0x2d860a6847296bf 0x2d8e08180fb0802 0x165425684c514f1) (w 0x167c16887fd045a 0x179c2f688ed0e36 0x14d404383c11052 0x109c212800f077e)) (q (w 0x40409e847308ee 0x17e414d800b104a 0x17ac090847291db 0x17e447684070802) (w 0x14dc0a883068243 0x10042f385eb08e6 0x48408180fb080e 0x17e42ce800b0536))) (q (q (w 0x29d416c87fc81f7 0x2e42c9812d02a2 0xb64099811a8243 0x46c19187fc8237) (w 0x48423c83c70e36 0xa641f686ab0c7e 0x3f421280b9052e 0x114440f875f0206)) (q (w 0x2094196842f0806 0x164c00580eb065e 0x3145b140fd8bf2 0x17e407e829b01f6) (w 0x20642ce800b0fce 0x16142b940fb86a6 0x22dc56e8a7881fb 0x2d443d986b90452)))) (q (q (q (w 0x166c4f884ad099a 0x20a43fe85a105b6 0x181430686111062 0x11ca08dc8350b26) (w 0x46c2cc4121827a 0xd4c40c87e701f6 0x168425a8b5c81f7 0x20d441888290ffa)) (q (w 0x17e4302860d0c22 0x164c41085990237 0x2b6c2468594852f 0x134c2ca429b915e) (w 0xa5e14b88188647 0x17aa201c43b1641 0x2492203c5e7157e 0x20522b9c6cd12d2))) (q (q (w 0x3ec3f38353052e 0x92c2c2826481f7 0xd4e0b686f0852f 0xf7a2cec5770b99) (w 0x3ec41648ed8842 0x29d60078b2881f7 0x30c12c83d90151 0x2b76224846e957f)) (q (w 0x2c9a590c3d507bd 0x209453a4b27801e 0x20945934a75877e 0x2ca60fc8512964f) (w 0x2d762208447164d 0x2d8e1d083a30bd9 0x2d962278445164d 0xe241ee85770b91))))))) (q (q (q (q (q (q (w 0xf4c4844b67870a 0xf92484cb67164e 0xf4451b4b698682 0x1aec2568b5096d7) (w 0xc6433f8b518b36 0xb6c2c6822d0556 0x20c4414871b0e7a 0x5540a687fd106a)) (q (w 0x17e4302860d025a 0x2db62378471163a 0x2db25b7c15708ed 0x50c22e4b6d883a) (w 0x2d145a8870296e3 0x20a42c6842f1062 0x18443fe82db0c1a 0x2b5441a8b6d0b32))) (q (q (w 0x3f25a8c5990c0a 0x2d4441640fd8b1a 0xaa44b14b518fce 0x92c16d827c92c7) (w 0x8b41de854896db 0x2dd62cc882c96e7 0x20644b28b650ebd 0x25445a7496596ba)) (q (w 0x254641885a11052 0x13343d9822914f1 0x10225a7c4ad098a 0x2d3c2cd44098822) (w 0xb6c4b289511042 0x20a43fe858d0b42 0x183430888351062 0x2d445ba85f90c0a)))) (q (q (q (w 0x22a24b2c82d0fce 0x12ac4104b4f8822 0x24040de8a670326 0xdac34a868d0ca6) (w 0x1c6c260822b009a 0xe8c1cf8829102a 0x2d3c5938a750782 0xed43f3832b065a)) (q (w 0x27045a54b5192ca 0x6f453381931042 0x1a3432986bb1202 0x1341b586950d1e) (w 0x205438d84c10456 0x29d41e0839f1052 0xed4195832d164e 0x15ec204468f8b6e))) (q (q (w 0x1a3c07d8b510aea 0x10263f3882d12ca 0x270425585751045 0x6f453381931042) (w 0x1a5434686531202 0x1c6c115804d06d6 0xe8c1cf8829102a 0xcb45938a750782)) (q (w 0xcae30283b50656 0x107c19583751211 0x3ec3f38595095a 0x1024418860512ca) (w 0xba431440fb905a 0x110c22288350ebe 0xe8440c8b270b26 0x25943f380fb16ba))))) (q (q (q (q (w 0xcae232859881f7 0x20b4191c60d0645 0x18a6266859a8813 0x2c5c2c689511042) (w 0x1814234846d106a 0xcac2048b750bf2 0x1ecc4b2882d0fce 0xe1c5b340fb81f6)) (q (w 0x10265a588308657 0x2c2c40e84bb14f1 0x1684116811b1042 0x20c43fe8b170b1a) (w 0x18442368465106a 0x1c6c5ba85f90c0a 0xe241e388151052 0x3ec1c38385078a))) (q (q (w 0x3ee41687e712ca 0x98a08dc2290a91 0x13442cd4465854e 0x13660da84d888db) (w 0xca602980590651 0x247a1f7c35b07dd 0x10741ee468d819e 0xa2c0d58ae48d1f)) (q (w 0x33c194825d07b2 0x166c416432981f6 0x1c6e0658aea8d2b 0x31c3af8403124d) (w 0x2b4c418871b13ae 0x15fc1e888190b1e 0x208407d878707c2 0x13444f88829095a)))) (q (q (q (w 0x1a564168695099e 0x31c3f3c14301c5 0x22dc4d6875f102b 0x20a43fe84090d72) (w 0x183430884ad106a 0x1a542cc859b15aa 0x206407d8ad31062 0xf4450b46959352)) (q (w 0xa22493c0cf1213 0x1a5441649518afe 0x259620f83dc8d2b 0x275e20f85f51165) (w 0x172533c02501c9 0x39407181550652 0x3ec34a80cf14ce 0xec01e8af08653))) (q (q (w 0x33c19480e514eb 0x1bfc204432981f6 0x1e243af8345135a 0x20c434a8787018e) (w 0x12b4194881915a6 0x20a456a88350b36 0x166430887fd0c1a 0x276237fc82d01f6)) (q (w 0x2084145840b035e 0x1bec53782490b76 0x1ae435f89010dce 0x2074204858309e6) (w 0xcc41978787065a 0x1834414859b095a 0xca440c858b0b32 0x20c456a88350b42)))))) (q (q (q (q (q (w 0x20b437f8a6715a6 0x1d7a197c69501f6 0x27c441084030fce 0x20a42c586ff065e) (w 0x2b5430684ad106a 0xca440c85990b36 0xca64168ad31062 0x9c2197c2270625)) (q (w 0x11345464403830a 0xcc41968a6c8813 0xdbc1df895a865b 0xbf407a46958bfa) (w 0xfc41ab8ac281eb 0x133c2cd42fd87ea 0xdfc1fc836c86af 0xb8c17388e88dff))) (q (q (w 0x1ff6015818c8ebf 0x15862b0855b04f9 0x782080c2990201 0x17240fb8299852a) (w 0x2455d48198b9a 0x188c37f481d90ea 0x16fc13285bd003a 0x1dfc13246ff84c6)) (q (w 0x40608081268eff 0x191405d8a6b02f9 0x191632d86590c42 0x14ee10983b10a75) (w 0x12f4492866b14b5 0x17e43ce87a90452 0x19ae0b0815f0c1a 0x11960ae816108c9)))) (q (q (q (w 0x1de2410c0c901c5 0xa94168877d1122 0x25a418e831b124a 0x20a60b0815f0d0e) (w 0x8a4388805b0ee9 0x27c43cb4831845a 0x1c2c3ff89cf0f26 0xaac41482df0dfa)) (q (w 0x5340a187310ea6 0x3940718831025a 0x1e743d287a90b42 0x1e0430686050bf2) (w 0x19f418a48298c22 0x1d4c51a878a906b 0x57c06780c70f1e 0x25a438589ce92b7))) (q (q (w 0x256c3be892505b6 0x5840af89f10f2e 0x19ac314877492b7 0x1ea40af86d50f2e) (w 0x19ae306879d0bf2 0x23e409980550e21 0x3043c7875302b6 0x19ac3be80cf018e)) (q (w 0x1ea42d0895b0f26 0xe430685f90f3a 0x1e3c067877c8cd7 0x19ac30287a492b7) (w 0x20c4306879c8cd7 0x19ae30887810cd6 0x3a2232c58508c9 0x28d633588318286))))) (q (q (q (q (w 0x8b449088f912b5 0x1ea439887110556 0x17e40a681550f3a 0x5840af812d0c1a) (w 0x1d4c05886110f02 0x3a430287a5146a 0x2822335c8290cd6 0x1e5a388c67d116e)) (q (w 0xd2c25049218a32 0x256e0b1815f0b1e 0x176c3a982d1135d 0x127c3648707135a) (w 0x16840b1815f0a32 0x25e453947538b16 0x8a42c184f314b6 0x133426287750f26))) (q (q (w 0x25ac4484979895a 0x1e3c36480cf0e0e 0x162428c8753093e 0x18343ce89790f2e) (w 0x26ec2cc84ad0f02 0x9540b1815f0b36 0x1e9456a87a90b42 0x24642dd475395a6)) (q (w 0x22463c984f314e6 0x25ae138848f07c1 0x28d635d84f114e5 0x29b61e481550135) (w 0x296a3a9c7530f41 0x256c3c54a798452 0x2b4c3d04a8d895a 0x2b0e2bf82709577)))) (q (q (q (w 0x146416889810f51 0x260624f8b130a2e 0x2b96278829f0b9d 0x224253cca790ee9) (w 0x166c4f884ad156a 0x2aec3d285f70f3a 0x164c3c785630ab6 0x16443cb858d0f52)) (q (w 0x1e72575c7530efa 0x2bac2cc497992f2 0x25e6264897895d7 0xb6c578c66f0bb5) (w 0x5840af85a1124a 0x2aec3d287530efa 0x25e4490879c9627 0x2c4c2cc859b0c1a))) (q (q (w 0x2aec3d28ad50f52 0x2ba43c0492195d6 0x160c4484b139242 0x10bc4db48918f26) (w 0x1b240ad870716b6 0x25ac24f8b0104b2 0x13143cb851907c2 0x57c1e88ab51122)) (q (w 0x1ea42d08aeb02c6 0x12b455d87a51626 0x1664307879d0b36 0x1e5a0adc9210f02) (w 0x55c1924921951a 0x2b5449287a892d7 0x1d4c3be816102be 0x24823a9c9bb0f02))))))))) (q (q (q (q (q (q (q (q (w 0x19c4364859b12f2 0x1e944dd87810ea6 0x56e0ad878f1576 0x1d4e3c984f314e5) (w 0xd620adc15b0f41 0x25e625389218752 0x11943c089bb0f41 0x2aee0ad877911ee)) (q (w 0x1e4c53984f30f39 0x161425684d109a6 0x1de2539c15b0ef2 0x1d4a575c15b08ca) (w 0x1d4e0ad87790b0a 0x38a580c8f715d5 0xf341ef4b138162 0x168444886e70816))) (q (q (w 0x1ae43c085fb0f52 0x1e4c3a987751292 0x256c3cb84c5099a 0x57c2cc859b0f16) (w 0x1de42c2816302c2 0x2aec362864d02b6 0x2a342cd45fb8f42 0x17ec3ce85970f2e)) (q (w 0x17ee3d08abb0d8a 0x17ec256859b0f41 0xe4c0fc85108bf7 0x17ec56987a48ea7) (w 0x167451b45fb8f42 0xe8423c459d883e 0x1ea457487a08743 0x23623c5c5fb0b16)))) (q (q (q (w 0xa7c3d2864d146a 0x1dd437186511292 0x12b426284cd0f26 0x56c3bc816102be) (w 0x1e743c587810ab6 0x162c3d487a113e6 0x166c2fd858f0f2e 0x2ad44a645fb8f42)) (q (w 0xa9c232862d0dfa 0x17dc3d287a90b0a 0x1de42fd878f0c06 0x1e02232c59902b6) (w 0x122211ec465047a 0x127c36286bb15ce 0x1ea42c385190b12 0x13342f887930f2e))) (q (q (w 0x5740af859909a2 0x1e740ad877902c6 0x1e3c1e884ad047a 0x20a42cc44658bf6) (w 0x17c62fd878f019e 0x156c33589810ef9 0x131413185f10f2e 0x1e4c45089010cca)) (q (w 0x296c371864b12fa 0x181c3c08229054a 0x22d439884650eea 0x58c0ae816102be) (w 0x8f43ce815b0ef2 0x12b42fd878f07a2 0x56c57587a482b7 0x1afc5398a7882bb))))) (q (q (q (q (w 0x2c04326815d0cca 0x1e94256823d0f3a 0x26ec3c0415b82b6 0x14fa0adc59b02b6) (w 0x5762a885590746 0x57e28483c50ab1 0x5860aa83c908ed 0x1e820b1c38f068d)) (q (w 0xcc423e415b82b6 0xcc61c98b28847b 0xcb2232c5fd1295 0x105c454432d8b12) (w 0x11f625b8a52882f 0x1fa22a8c4af14dd 0x161c399455b8b26 0x17de09886f68be3))) (q (q (w 0x20aa2fdc4bb106d 0x160c54346038b56 0x19460058af68c0f 0x1ba2335c3770d29) (w 0x160c4b646958bfa 0x1ba611289728dc7 0x2952201c2590805 0x16242a846f78966)) (q (w 0x1cc61ea8aa48aa3 0x11ec0ba85870911 0x1d4e3a981148e67 0xa4404f80310cd1) (w 0x6e4133826303fa 0x194c316894504fe 0x6742c8824b12d2 0x79413141fd82b6)))) (q (q (q (w 0x194c31681fd0372 0x6e20f2c19d0496 0x12cc0fd82030c3a 0x7ee37b819d0b22) (w 0x7c018809f0c41 0x2284133848904fe 0x193432588f70d76 0x9dc07d824b0b0e)) (q (w 0x12cc0ba859108f6 0x99a00fc15b033a 0x92c31681e50032 0xcfa00cc27701f6) (w 0x121c00d836306fa 0x6ec00c86c10912 0x161c32d8657003e 0x16440ce84b30942))) (q (q (w 0x5d412581fb08f6 0x660ad86f709c6 0x454002813d0205 0x6e525818f0226) (w 0x7e2d6841b11e1 0xd1a018c935093d 0xf841c5802b091e 0x276c01c83368207)) (q (w 0x44e2bf80e901c6 0x127209ec58f10d9 0x79623d81bb8696 0x7ee28582c50ba1) (w 0x10fa0fec44902c1 0xc72101c6370d62 0x94c13f42679446 0x804294427f816a)))))) (q (q (q (q (q (w 0xa4606180e28403 0x17ba162c15701d1 0x164c429433f8a6e 0x24fc3ff43638fee) (w 0x100e20187308837 0x11ca21fc57f1545 0xbdc16043a18742 0x127655e83148583)) (q (w 0x142e16d858d0496 0x44410781f50531 0x44609488e3021e 0x9f413d802f0179) (w 0xe401e83f4817b 0xdf427b88e88533 0xdf60ad8489090e 0x14de2d384310bb1))) (q (q (w 0x56c218843711d1 0x1bf434383148863 0xf1c1e080088b5b 0x3be0ad80ee8c3b) (w 0x1b0a078c15b01e1 0x56c4e9463782b6 0x19a60ad87828caf 0x185a358c15b14a1)) (q (w 0x56c000461782b6 0x188e0ad86228003 0x188230dc15b0c35 0x56c32d462182b6) (w 0x1b0e0ad89e88cb7 0x196232ec15b0cb9 0x56c30f465982b6 0x7460ad81d08c3f)))) (q (q (q (w 0x1d7a37bc15b11d1 0x56c3bf475f82b6 0x1bfe0ad86fe8eeb 0x196a0adc15b0c89) (w 0xd3c25046458c42 0x128629f8552869f 0x191a29fca970e15 0x6920bec17d0c42)) (q (w 0x127a0d2c6590c92 0x2bc44a245538ade 0x68429282e70c8f 0x1de60ab84788c93) (w 0x7e60fc81f70229 0x382053c0a71395 0xa2214cc0cd0532 0x5f23bec57f019e))) (q (q (w 0x5f61318265003a 0x15411880630129 0x1e061cb85448eff 0x76e0e981db0591) (w 0xb6413e88e11119 0x1e0e26184a68593 0x2b7a3c5c175037d 0x11c252478f95fe)) (q (w 0x33c1454793894e 0x1e7606080e28f2f 0x25123d0c91b0379 0x168445247a5833a) (w 0x1fa628c890e8f53 0x1efc43a84b70f41 0x2d6c1e883ee8f43 0x20ae55084a29053))))) (q (q (q (q (w 0xa1a41bc4fb0ded 0x223651882550366 0x64c0ba8967050d 0x11e2448c1bd037e) (w 0x24b413148a582b2 0x161c0ba824b037e 0x12543fe849291b3 0x238e1a284988ffb)) (q (w 0x2c0a474c15501d1 0xf444b2491b84aa 0x24d648383f0925b 0xc5206bc0d70519) (w 0x12bc3f448d591aa 0x93412786b08fd3 0x252e540827a9293 0x256e073804f0cf1))) (q (q (w 0xb6c3b580d70fe5 0x2d7a06bc2d105be 0x197436c4967808e 0x25b628e86f68db3) (w 0x20d645082291069 0x5d458889030031 0x13cc3e782af0546 0x27c0be40198b0a)) (q (w 0x1e94132827d02fb 0x258c3ff81a30496 0x16842c282a7128e 0x228c385862d12d2) (w 0x240e16d87a90e06 0x2b024b9c42f1051 0x1be437d89010d7a 0x273a35ec47b0de6)))) (q (q (q (w 0x1c1c3ff85470622 0x240436488a30db6 0x168428c84f30d8a 0x239e47381ba8623) (w 0x1b84242835f0a89 0x1ea438187070d76 0x2854427819301ae 0x13cc188855103ca)) (q (w 0x1464569887d0b06 0x11ec56a887f0b12 0x21a442e884110ea 0x1efc26684d109a6) (w 0x26ec405859b095a 0xa9c4e287da81af 0x7964dd880b053e 0x1bda1afcb3f10e9))) (q (q (w 0x26da27ac4f709ea 0xa9c2d0831d11ba 0x223456987db10fa 0x178416882db0fe6) (w 0x77456a887f0a32 0x26ec405835f0452 0x77643480d7036a 0x194c18a82d11121)) (q (w 0x7943ff86fd0d0e 0xd7c114859b095a 0x217406b89bb1016 0x1d2452487da8a8b) (w 0x43414f82a70816 0xc6c18a85bb025a 0x1c2c38186871146 0x21742c182db168a))))))) (q (q (q (q (q (q (w 0x247413347498b42 0xd7c11481e50a8a 0x217406b89bb1016 0x21fc569887d0b42) (w 0x27b433c41e595aa 0x1cc457f80e90226 0x10ec3b581430f36 0x8a40f287f30e92)) (q (w 0x1f6c2798ad510fe 0x2174569887d1632 0x202c06b835f036a 0x230c50541139376) (w 0x16842a280cf0092 0x2c643ed8ad510fe 0x202c06b835f10ba 0xee42a541e59376))) (q (q (w 0xa8415486e10dee 0x137c18d82670d06 0x19e2133c4f3104a 0xa443928aef0532) (w 0x10d4133812d0266 0x148428f8b470ed6 0xb6c3a4890f085e 0x21040f287f30b1a)) (q (w 0x13cc114859b095a 0x217456a887f0b42 0x202c06b835f036a 0x21f4089884f1376) (w 0x6743d0411395a6 0x2b8c3f941e5836a 0x4b4385865303ca 0x8a42a081dd136e)))) (q (q (q (w 0x35c4dd880b06be 0x44c2cd84c510d2 0x21fc569887d0b42 0x13141bb897315aa) (w 0x256a0f2c59b0226 0x12641f683450162 0x6fc0dd816d0ada 0x194c35286c70e4a)) (q (w 0x1c2c38283bd06d2 0x7744db89ab025a 0x168428c858909d2 0x1fcc27684ad131a) (w 0x8a4420834b0c6e 0x131443489bb1016 0x21f40f2884f0b36 0x35c56a887f15a6))) (q (q (w 0x44c26f882506be 0x20543b541dd89de 0x18dc3f981dd0876 0x21f40f2884f0696) (w 0x8a441284df15a6 0x35c4dd880b06be 0x13144348ad510fe 0x35e2cd81131082)) (q (w 0x44e0ba858704c5 0x240a0eec931037d 0x16b43ff41e58b12 0xa4646e831484cf) (w 0xd6a1afc5890f52 0x93413140418082 0x10d630f86ce86ef 0x87e0b8821f037d))))) (q (q (q (q (w 0xf5412e80d1131d 0x137e16a8a8a81a3 0x13a632c819b0c35 0x16ea276c2290629) (w 0x26da277c5a307f2 0x93431845458b42 0xb7416a865a8b5b 0x19e61e485548b77)) (q (w 0x127a06bc0d710f1 0x14644db86cf8ad2 0x1d2605d861a8e4b 0x2be30b8639015d) (w 0xc544a281b704c5 0x185e34389690c5a 0x605e80010c75 0x17b205ec6091221))) (q (q (w 0x14ac22883030bfa 0x18ee2d285bc8c73 0x28523b5c22d0a95 0x94432d41b7836e) (w 0x18ee150863a8f37 0x7823d0c2f30511 0xa2c17582ef02ce 0xa2a3dfc0d70512)) (q (w 0x16a453847db84aa 0x202e0f381be8fe7 0x190a412c5210bbd 0x190e0ba824b02de) (w 0x2106261852b1475 0xdda11ec23d0dcd 0xec42f742a38546 0x59c14343778256)))) (q (q (q (w 0xab413046e782d2 0x14ac3c142ad82de 0xbcc2f5478388fe 0x21760ce84a2909f) (w 0x28607680b30141 0x2ce2ea85190479 0x3b623f84c30925 0x78211ec0d705d9)) (q (w 0x35c49b41e181ae 0x175606b86b685db 0x25c215cc0d70571 0x35c15b46b781ae) (w 0x14f606b853c856f 0x27d217dc0d705f5 0x35c49c486981ae 0x189606b862490eb))) (q (q (w 0x28b2180c0d70601 0x35c4da487981ae 0x20ce06b883290fb 0x27da004c0d70011) (w 0x35c118487f81ae 0x3e06b800e8463 0x207a009c0d70025 0x35c556481f81ae)) (q (w 0x224606b8aaa911b 0x253a119c0d70465 0x35c40c48dd81ae 0x187606b861c9033) (w 0x1dfa088c0d70221 0x2435a40d781ae 0x240e114854a8eff 0xaca487c2d70cb5)))))) (q (q (q (q (q (w 0xb8410142b38c3e 0x1aca101c75f0dee 0x187e0048013001e 0x1dfa359c5750bcd) (w 0xe0a3afc013001e 0x4c344405f80be 0x40409543838012 0x1712043c0c5010e)) (q (w 0xaac39a4101854e 0x14ee29d812a9223 0x173c03280670a21 0xc1419f4511822a) (w 0x122e279848a867f 0x2476117823903c1 0x1cea498c1470eb5 0x78249bc157029a))) (q (q (w 0x1aa17cc2ff05f2 0x2f428885cf0726 0x45413a857902fe 0xb1c449826f1636) (w 0x2f61d485e680d7 0xfea079c0f30221 0x55438642ff8b46 0x3c1c14393829a)) (q (w 0xbae17581e08707 0x121a1fdc51d0a91 0x6ac143451189e2 0x3ce05f80f29127) (w 0x176a175c2ef05d5 0x4407949398a42 0x253e2b489ce81e7 0x78246ec61311b9)))) (q (q (q (w 0xc52317c2f90c5e 0x233c48a495b94f6 0x13344bc84a8919f 0x25ce0a680e292e3) (w 0x189243cc7b510f1 0x1efe12a897b0f7e 0x1ffa4bcc9b90945 0x31441748bd917a)) (q (w 0x10543c24981817e 0xf041e38784931b 0x7844ae80f4931f 0x26d61e4847881eb) (w 0x11d24dcc44f0f09 0x114441185c90712 0x20ba4e5c5ab0bea 0x14644f149cf80a6))) (q (q (w 0x278e103812a93a7 0x230a4f4c0bf0d5d 0x1a724fac053018a 0x144a4fbc05900a6) (w 0x125c505c495071a 0x11e45b8846e9447 0x17241b783710712 0x1a1c37243899046)) (q (w 0xe3419185128b93 0x9d424b849503ee 0x15f60c284d10afa 0x1ad2372c4f9106d) (w 0x15a41be4837817e 0x152c1cc854686fb 0x14e629c85ee8733 0x1e122f7c4251319))))) (q (q (q (q (w 0x22124c6c443089a 0xb744ad4a2d95aa 0x28d605f86a092b7 0xd62524c34b0aa1) (w 0x3144f44a518a6a 0x31405f869e93d3 0x28565878a1494a7 0x1e1221ac4350a01)) (q (w 0xf1423c4a55877e 0x1e142d882c094b7 0x11cc23b838716c6 0x51e17b8451028e) (w 0xb062c785930fe1 0x43a090c4510241 0xadc1934a6f81ee 0x104c54e42b78296))) (q (q (w 0xb4c16b864494e3 0x29ce1ac84aa8c8b 0x2bea487c2d3121d 0x31434d4a7985be) (w 0x5cc3214a7b817e 0x2486490820c8c87 0x25d2156c2ad0cd1 0x163c0dd46699496)) (q (w 0x148428f837c8377 0xdf63f985df0bba 0x2182290c0b90edd 0x12ec4404975897e) (w 0x5d44304a4b90c2 0x2400786969503 0x113c59746978026 0x104c2118a68950f)))) (q (q (q (w 0x176416a8656951b 0x31c07045d98bba 0x2a5e2618b088caf 0x2a7639f867f0629) (w 0x139452c88e710cd 0x146c4b644e589c6 0x31c29d898891cf 0x5bc131453b8606)) (q (w 0x262629a88a692db 0x92c16d88d504c9 0x2a86027882e94b3 0x224042821314e5) (w 0x22612a8a10810b 0x10224f4c0c713d1 0x12cc39944098bea 0x14de2c585368e67))) (q (q (w 0x57a0fec5fd03f9 0x164c13f415f8c12 0x28462c68b6c84ff 0xc423f4c5890fd1) (w 0x16243d44311895e 0x1e962c887a48f53 0x266a42ec59110b9 0xf3c050499b8b0a)) (q (w 0xf3e2c1848a8143 0x237207ac2b901e9 0x534035415182a2 0xae62c28ad080d7) (w 0x2662080c5850201 0x1c06b448b8b06 0x19262c6864881af 0x1b92005c00b010d)))))))) (q (q (q (q (q (q (q (w 0x138427a408789c2 0x51e300814689eb 0x212372c4e311cd 0x1bb431240858416) (w 0x44609c81108c4b 0x1af2392c5890e49 0x175c05946bd896e 0x4be09786c28167)) (q (w 0x56a2ebc5890bb1 0x161437f415b8b26 0x1b0e2bf83de8bb3 0x35a035c42700d5) (w 0xdd400540d782a6 0x130425c886a8017 0x21ae1e083828dff 0x19bc46ec43b14f1))) (q (q (w 0x23443d2466f9162 0x19be16d866e91a3 0x26e22bcc579051d 0x281c31748e7888a) (w 0x12dc0dc462f85f2 0x14a636c85288373 0xc1622d83050a71 0x954044897b10f1)) (q (w 0x7cc00d45398f46 0x7c2e88a830b5e 0xd2c28c885c8037 0x109c00d88f0803f) (w 0x19a459a401b858e 0xb1c2138753022a 0xc2200dc01b0c12 0x239c4f242c793c6)))) (q (q (q (w 0x239a2d7c42314e2 0x16bc23c8473078a 0x13d424245af8286 0x25a4364894a890b) (w 0x1dfa27ac6ab0d4e 0x1746221881f0026 0x19a643a8a6303c1 0x2842353c0c5106d)) (q (w 0xf0423846ab8162 0x1dfe1ea88b48db3 0x5a60b481670515 0x113c40fc0810255) (w 0x21d610381e0906f 0xd1a43cc385068d 0xe141cf83cb0c3a 0x23c61e9845c916b))) (q (q (w 0xcca4a5c227037d 0xd041bc800f0026 0xcdc1f14999868a 0x3c00488910026) (w 0x5bc0ad489186f2 0x12f441d415b82ea 0x56a4b7c96f1086 0x56e13b80fb0496)) (q (w 0x11c2057c329015d 0x18744488097075e 0xf941a18029068a 0x22aa448c3df07a6) (w 0x195e01480250cae 0x26e6114822d0e25 0x29aa4e7c059139d 0xfac05940bb8176))))) (q (q (q (q (w 0x16a4545827d0bba 0x22dc321862105c6 0x2592059c24b0176 0x4c1bc83370666) (w 0x105c1e2800f0012 0x182420f84790742 0x16a6527873e87d7 0x149a321c9a50e7d)) (q (w 0xbac2ea45278cba 0x197646a81128bab 0xa1a46ac24b0225 0x75c18649658afe) (w 0x75c183430d83a6 0xe341f249e383a6 0x16ac4598823140f 0x22ce0ab83ea9047))) (q (q (w 0x13c41f183390be1 0x144456c43e38aee 0x16a408985770ade 0x14460ba86bb083e) (w 0xa7c14e83e30b99 0xa7635d841f0a22 0xa721f1c443163d 0xcba14ec58711ee)) (q (w 0x4b43b7872905be 0xcbe1f585af02aa 0x9c2288c19d1229 0x16a648d85878056) (w 0x95448d858715b5 0x9e40c989fe8b0f 0x16a43fb45cd8172 0x228423783a70b9a)))) (q (q (q (w 0x1e1433e83bf0a66 0x142444482df065e 0x15fc2bd83d3053e 0x22bc34a8adb0ede) (w 0x1f0c2d783df0b3a 0x107c0fd87a30cd2 0x5dc19e848883f7 0x55c44c432f897e)) (q (w 0x12260ab83a0867b 0x11e419588a90f09 0x122620f81570912 0x17da284c577146d) (w 0x19fc1894533844e 0xa6e20f829a8b53 0x20f22d7c379066d 0x173637f8843096e))) (q (q (w 0x1f043db84b50f79 0x12d440346698b9a 0x1b237fc80d1002 0x252a44cc1d3046a) (w 0x204036491b809a 0x2640fa806c9297 0x8d611a81e093ff 0x2cd2527c0c70f7d)) (q (w 0x2262216c42d0ea6 0x15ec24c407f80fe 0x226628c85368ea7 0x298e1f2878901c9) (w 0x22ba05ac0b50e91 0x17d441147498a06 0xf4c22a4823883e 0x35606a828e88ab)))))) (q (q (q (q (q (w 0x2b2a147c60b104d 0x243c32c8621016a 0x2e454d462185a6 0xee42194a6b8876) (w 0x29c640a87628867 0xf7a4a7c94f0375 0x22dc4a74a739586 0x17c24a7c5191202)) (q (w 0x15dc19c873f15ca 0x1aec20f8a3715b6 0x29e64fd80e08be3 0x10b206ac1af01a9) (w 0x1244139442d8aee 0x12460c588e284e7 0x203a471cad30f85 0x13459e4a8395a6))) (q (q (w 0x1ca40ba829d044e 0x2b4c14ec60910c2 0x55447184b91506 0xe22552c8b307d6) (w 0x46a1c4c41f0a12 0x1b6c0df873306ca 0x1b1448086530d76 0x14641148a490d9a)) (q (w 0x203c444888102ea 0xe2430288610f86 0x19a41f3828f1046 0x2b4c436428f954a) (w 0x2b4c422428f851e 0x2b4c3ef428f851e 0x22cc541428f851e 0x1664413828f03f6)))) (q (q (q (w 0x176c14f8a32851f 0x13dc32a85bb062a 0x14dc1dc83b709e2 0x1b6c383811b0a8e) (w 0x1b3448086c90d0e 0x222411485191492 0x21b440786691102 0x211443087c3027a)) (q (w 0x18242fa882d10ee 0x107c14786050c16 0x1fdc527876e851f 0x22243d182db05be) (w 0xc541b381dc86cb 0x7760ba84bf153a 0x29921b3c90506f9 0x9bc2bf83e10716))) (q (q (w 0x29ac33e437d84ea 0xa9439f86188713 0x38c02a8a3489ef 0x142609f8af901d2) (w 0x5540fd829d0fbd 0x12fc45983eb101e 0x211441387c310c2 0x260453c41fb95a6)) (q (w 0x1dbc394889113b2 0x6c3a68131026a 0xf7c2bd87a3025a 0x27ec4ec401b883e) (w 0xa761ef857b004a 0x83421788b508e1 0x38405880c51536 0x29ac3b78143053a))))) (q (q (q (q (w 0x1fdc00d831b0cfa 0xd9456d857b07a6 0x107c14783df0b0e 0x17d444484dd0f46) (w 0x2204305880f0452 0x2b4c3e181fb0c12 0x1ed444887288037 0x28440df87f7009a)) (q (w 0x107c2f8866d0c9a 0x2c40ba8845097e 0x3843268a60841b 0x211425f820d0be2) (w 0x772106c1750452 0x1d343b782a505be 0x1f7c106814d0286 0x220444482290036))) (q (q (w 0x182c30485f5101e 0x211443087c303f6 0x10bc2ef401b95a6 0x776146893505a2) (w 0x13a20fdc52d1475 0x1034057420d832a 0x2be194861b0d32 0xae2147c60d1105)) (q (w 0x22dc37e85db0a86 0x99452c865f0c5a 0x16342d085850496 0x18b40ad8262853b) (w 0x11c21b2c24b12d2 0x1b6226ec4450822 0x2cb423844e9889e 0x12f42a34543889e)))) (q (q (q (w 0x68450a458789e6 0x6c20d0c58d05ce 0x177e25384a5008e 0x12222f8c443109d) (w 0xea42aa44898c16 0x122656984888c33 0x194e1cf800f06b5 0x4c1bc83331259)) (q (w 0xde61e3861d001e 0xde41f5832b0795 0x1de423983a10882 0xde60ab860b083e) (w 0x17062e0855d0b89 0x129222ac41908a9 0x1582252c53506a2 0xb6c495831711c2))) (q (q (w 0xaa415084308b8b 0x1276487849c8c3b 0x1aec36381b7090d 0x14644d087030e0a) (w 0x13cc2c1847b0a8a 0x21040238782836f 0x1a3e4cc868e808f 0xe2a36cc2af12d9)) (q (w 0x168413347338afe 0x2a7c33e426785b6 0x125e26284968ef3 0x89c0268ab1037d) (w 0x16942d18086909f 0x22d6114835e8b4b 0x12861b783850941 0x2864455816307c9))))))) (q (q (q (q (q (q (w 0x2941e883d30842 0x1e542628a22920b 0x5940ea85b71632 0x24f20b2c79f02d6) (w 0x1aba0eac2db11a2 0x3400380110ec2 0x1a240ba81d48ec3 0x1a8426784d30d16)) (q (w 0x34003801103ca 0x75615385850f0e 0x132426681650d11 0x1c00881d50f32) (w 0x1bb43bd41d5801a 0x1a6c2cd81d50d17 0x1eac00680070022 0x1e9a0eac76115aa))) (q (q (w 0x7560ea86a195a6 0x1d863d28aaf0a21 0xb6c3b083230eed 0x5a44f4830a8ec3) (w 0x1c00886af0dce 0x5a60ef81d9001a 0x1eac0b487610f19 0x1ad40ea87910d36)) (q (w 0x44003800d0dda 0x14b41ac41d99552 0x1e6426484a9094e 0x7540b5816703b2) (w 0x1e520ecc00d0f46 0x7663d181d906ae 0x174c0b481e50d41 0x1bb435a87870d36)))) (q (q (q (w 0x44003800d0f46 0xc520b4c1d90f3e 0x168c37241df854e 0x5a456a869e8617) (w 0x44003800d0f46 0x59c006897082d3 0x594350416782d6 0x5a43cc81670d12)) (q (w 0x75437686b503b2 0x1c008869b0f46 0x102c2e04165801a 0x2bcc1f9416787ca) (w 0x5a61e880cf0d1a 0x59e19c848302cd 0x122a0b5c3ab0255 0x26ec0b241d58816))) (q (q (w 0x12cc0db41d98f46 0x18042248476836f 0x132615887ce8907 0xf9234dc2e31515) (w 0x2d2427546a18842 0x13ae26289c1094e 0x14642d088bd0a8d 0x11ca357c4f3095e)) (q (w 0x1b9e22086e58822 0x23fa3b0c44b14f9 0xccc1f047778192 0x23a23c3c1d9066e) (w 0x7bc4e8479580b6 0x7b23ccc1f90932 0x14640dd41ed83d2 0x113c0a1800a8f3f))))) (q (q (q (q (w 0x23462238b588017 0x233247fc44116b1 0x4cc47c48cd82ae 0x184c1e488a4921f) (w 0x30406586ac914b 0x15402786ac925b 0x25b645185c0926b 0x231c52b49718cfe)) (q (w 0x40c13a49c18b82 0x228c4c5811293a3 0x2b4c444498b91ee 0x15fc4e8859a93f7) (w 0x11ac4ed49d184de 0x274413585991606 0x1a7c2358afe84d7 0x2bf42cd469f87aa))) (q (q (w 0x62c34f83e113b7 0x27440f7859904d6 0x62c4ed83e48317 0x1cb20c5c9d103de) (w 0xc8440985fb02aa 0x121c35d86dd0b32 0x21241be80e909e6 0x12b426981c5110a)) (q (w 0x21c42c1847b0b36 0x62c0c2862910ca 0x1f8c0b689fb1116 0x7a40f9815c8317) (w 0x62c444415d83a6 0xac24781908317 0x9ae0ce828083d3 0x572015c02b07c9)))) (q (q (q (w 0xe9404a415d899e 0x29343a84095813a 0xa0615382a51116 0x172c2bb81030b29) (w 0x5b449e85851116 0x6340f981ef0502 0x7ce4dd881304be 0x22140dcc2290371)) (q (w 0x7cc332897d02ba 0x5b45a68871033a 0x6444dd88130f8e 0x25520aec25f031a) (w 0x222a0c8c585054e 0xac0ae41f39632 0x38a0aec605083e 0x50c595814314a6))) (q (q (w 0x22842ad87730503 0x1614153893d0cbe 0x5b4125815d1116 0xaa190c9bb1026) (w 0x25421bec023144a 0x11ac0a183dd137a 0xdf40c688f501c6 0x1fec2cc859b03d2)) (q (w 0x77a0f4c9bb04be 0x165c44284cf8452 0x228433f87a510e2 0x1dcc32f88f70872) (w 0xa9c1e888d7127a 0xc8444588570b0a 0x204c0f4827702ba 0x22240b687c71376)))))) (q (q (q (q (q (w 0x7a64dd881282bb 0xb22190c37d0b31 0x23d43a8824b0b22 0x3a4072814d0162) (w 0x1dcc190859b038a 0x222c0f482a70502 0x574314887115a6 0x26620aec18b1112)) (q (w 0xbf41f983fd074e 0xd444e1418b87a2 0xc861e88aa28503 0x3ca1fec41d14b5) (w 0x267408a40f38272 0x4d418e410f821e 0x11fc24b41398556 0x134e20c83de892f))) (q (q (w 0x2bc5a2839b0bb5 0x74055802f116e 0x255c5a0840f0cfa 0x24a455383170322) (w 0xb6c2c685a10496 0x22c200ec2ab0b0a 0x2b4c445419185b2 0x27541f645cb95aa)) (q (w 0x12e44ef84f50d92 0x10ec2c587c5033a 0x218a34fc34b0172 0x1f84363857d1492) (w 0x220c46e866f0e0a 0x1a7e16f869f0646 0x10844b9890507bd 0xc6c09681310e9e)))) (q (q (q (w 0x1f141148a9b0cfa 0x165c31489f11106 0x9dc05c869f10de 0x211c21d82df022e) (w 0x11ac59d469f95a6 0x213a441c3df07c2 0x1cac35081330dd6 0x222e3e28055004a)) (q (w 0xf943a7833909ed 0x3a4096846b029a 0x25043f081751116 0x13de56987c506fa) (w 0x15fc1ea871b066d 0xc3c0b284f71546 0x166c2568599108e 0x1f141148ad310c6))) (q (q (w 0x2b4c16f862913e2 0x55458983ec89ef 0x2dcc3cf872b0ada 0x1c1436d86a50d8e) (w 0xd2c57d8519129e 0xa3c25684f710de 0x1a7c3fc85990b36 0x10ec16f858b108e)) (q (w 0x119a27bcad30b96 0x1dc2233c91f14ea 0x55c0a1881109ee 0x1e94437469f95a6) (w 0x19f443188a113e2 0x218e46085988e57 0x166234fc69f01c5 0xc52445cad3051e))))) (q (q (q (q (w 0x92c114865d0e56 0x50c4fb80e88e57 0x1a7c3378771017e 0x18a443785cb1116) (w 0x220c1a3466f95a6 0x16641e889a90716 0x2b4c236866f10aa 0xf7c01289b08cdf)) (q (w 0x10843508aff01d2 0x1bac395469f829a 0x19bc34f888b0f8a 0x2b4c3d385cb05b6) (w 0x2a540c989068cdf 0x394235804907be 0x166c256859901c6 0x1cae27b88548dd7))) (q (q (w 0x1f1411486eb019e 0x172c16f8599051e 0x1d3c40a87710262 0x1e9c33787f90d3e) (w 0x119c0b4428f95a6 0x18a427b8855019e 0x166440a8771051e 0x5a6569866f0ff2)) (q (w 0x11ac3b888eb0e55 0x100c4fb80e90286 0x2b4c0b487e10b32 0x28c0818270851f) (w 0x11ac0718aff0666 0x2b5a233c3df07c2 0x25ec1388aff15fa 0x119c2bf83d5066e)))) (q (q (q (w 0xdf4561888288cf 0x119e2cd837d88ce 0x1f8414784f78b32 0x218c56987a702d2) (w 0xa3e0998b4282d3 0x27022e5c5fd03fd 0x30c1f9466f925e 0x1bae4dd87ca87e7)) (q (w 0x1a8408a889102c5 0xaac49787150726 0x1b842de85fb053e 0x1f4438187071146) (w 0xe4e3ea84f30b06 0x1f2416889af0eb1 0x168446d85dd135a 0x228c0ea472b8b16))) (q (q (w 0x168439587030726 0x10bc3ea8ad50fc6 0x1bac1e887d30afe 0x1cae1a08b5283ab) (w 0x2a523a7c2db06bd 0x1fa23b8c04d026a 0x1ea23d3c6af1402 0xa7c16885bd1172)) (q (w 0x1e9c10a8327064a 0x1e9e2d0858309e6 0x1fa6497893b1689 0x2492431c96d0db9) (w 0x16240ce84b70aa6 0x11b43d645538a32 0x25a438286c70aa6 0x1f8416d87a90e16)))))))))) (q (q (q (q (q (w 0x1f8c30887cb0c0a 0x166430687dd0bf2 0xbfc08c83ec8aa7 0x19042b6861d026e) (w 0xdec1db85b9010e 0x46c2a381d10f3e 0xaa435286c716e6 0x1c1436d82a10556)) (q (w 0x253c1af89130e06 0x8a428c85890f52 0xa3406387588233 0x66408c82d105be) (w 0x4663ec87cd0326 0xedc16e82d5010d 0x46c2a387a90a6e 0x240436486db0e0e))) (q (q (w 0x1f3447781190946 0x1f4428c85890936 0x15fc46b41198452 0xb4416f82890eb2) (w 0x26544894137819e 0x4643e980cf026e 0x12b426887ad0452 0x1f742a987c90b36)) (q (w 0x1f2c2fc87e30c1a 0x166430287e10c22 0xdc421280688233 0x4644f887d680d3) (w 0x4de0e985de8233 0x2bba0e8c2130119 0x89c38a821382aa 0x23a2150c3230f5a)))) (q (q (q (w 0x8b43d6871500b2 0xa8615087dd0452 0xef44fe8ad50fc5 0x160c07480550e2a) (w 0x1f5427987d10542 0x166c25681690816 0x218c2fd42a18232 0x5540a68715125e)) (q (w 0x4643ea84f30542 0xa863e8840b02d2 0x24aa17fc9710271 0x2cfc3ee437b85be) (w 0xa8637582a109a3 0x168444b88b90915 0xa7c45e854a8aa7 0x1c5408a822b077a))) (q (q (w 0x168427980550042 0x12b408c87d501d2 0x1f4415081690b36 0x1a42e84021829a) (w 0x17e409084730742 0x140a680210fc6 0x17e44c440218542 0x26b440a875880d3)) (q (w 0x168413383930f92 0x1f4c3af80690fc6 0xf441e981d50686 0xf7c1f282290556) (w 0xa840b487d50dd6 0x166c08c81b509ae 0x8601087370a82 0x29241a48b570fa5))))) (q (w 0x2c743e583110aa2 0x4643ea87d10542 0x166c26687d702d2 0x843d68ad50fc6) (w 0xd3 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,421969742839352174943318742096617521856516),(4,119860593524869),(5,113810125062279),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,37783101291044110716018729),(13,139103523110999),(14,314474552821352054828417941533),(15,7261417109033268289162141384499241),(16,9187289269765390368809),(21,14765301893),(24,7261870196599025378302320429162534),(26,129659876868988179732037639),(32,126457663250575),(35,1148550411634647175),(47,1052281677784264068520481103889),(52,9187478446789605859380),(53,139100369002653),(54,515044718053547161499015979150),(63,596749970605233053198351302801),(66,8523413693229088104591),(67,309519165997544756919495245870),(68,125906363785349),(74,7637744768020833730696),(75,7674566190327676371077),(80,129660504112334830194294803),(83,116010960257179),(87,2535563671855190644012429787316228),(89,20741444523231729279874806125813757886948468496771042899017732),(90,14647106643980540108804),(93,93696104843578564000686087),(94,9445881521098123239623),(104,100615985537171),(106,8523251546600273862791),(107,7121280977100065587333),(111,87970997739653),(118,1085497268072390852),(119,389300641935207681905832873525591345864708),(120,2150128559605231334346751075393563),(121,999920074226901139),(122,77075699505508196780597405),(125,1491011),(126,38388006967726499579748405),(128,14020088505352482988085),(129,15638085797),(132,2576175538829464527169595507990557),(135,623988277804270929959900651660),(136,67103500285674912744685718),(137,11363649245956354228265),(140,136904567062580),(141,111225344864159681416273961),(144,1153061707104641181),(151,389300641935232441916208542080267184160785),(155,71939646596776408078721192),(156,11806479192864883712017),(158,136354877857879),(163,140204377120927),(168,1085473625350619293),(173,421967749017621098016838501415330152333316),(174,17047003262),(175,1139543212446818480),(176,140753663410321),(177,125357547167876),(178,1573027),(179,14020088501502648746021),(180,2039932),(181,67103020836979225140650134),(190,3434472668208656014157661867579379355255742470),(197,571997517307447887335921991812),(198,810742502202318980),(199,1026915284316102788),(200,11437373174605322559519),(208,314473646274736963223181254703),(210,262460819745340580137078677510),(214,1040435979809603759),(216,819750800968704134),(217,1035923583082487942),(219,314474553264290111771061764137),(220,89464680079549715785760804),(221,108202919607636519910301769),(232,1076473571243581574),(234,616563056564035626122993344564),(236,163),(237,864795044384989340),(238,115460348697398782632910958),(239,11806479192865823432752),(240,102266259734690),(242,314474553079777614694311190581),(244,139654687866944),(246,1031448572636569773),(249,628949706932697370149161181225),(252,1067474069577007261),(253,8892375605650516467910),(254,140203907539089),(255,77380661380308928101482672),(256,13503584176538181550119),(257,17614197995915266153719024705901805612),(262,2150098843603716459575852614696964),(265,1187973),(271,89464348029149190027550728),(280,869296994543485073),(281,1085473625552068770),(282,8892168410377017901201),(286,1148524020670759074),(304,1387141674136010772),(307,314474553079768606944965091376),(308,314473646385435442613838397520),(309,93696104915636158239940630),(313,8744788123567508594866),(316,1396149973036613654),(319,1396163716931960851),(320,127008023134415),(327,11806208975237504294929),(328,1724914395572043824),(329,130870721258093759498174490),(331,11363757332347545362452),(332,122060220399751),(333,140754468937957),(334,2576175538828136249009048058765332),(337,11363757363134139375652),(342,419247152002633912475140212972383449022470),(345,262462633392378466706752110620),(347,9445602257236074447005),(348,14020088513050138124341),(352,126456051982423),(354,1581192),(355,5152281742740121750094793346826382),(356,292173496529775496914805170198),(373,869299743725289634),(374,76171182117838041390874757),(378,9445881489758954578080),(380,860288145685758111),(381,1148522920622260386),(382,8523395679379461947524),(383,309517654212968340239404998673),(384,77380661434328480908484770),(386,1148555357825917087),(388,5152281742740121736583994464714894),(389,2535605767862373051751216791896108),(390,1144019320927789214),(392,108505778346419773397311553),(400,15302582404),(401,16712081577),(404,67),(405,140754468610253),(406,13208440776058102145091),(407,107598678045244540498288645),(408,138554573168781),(409,887298196832829572),(410,126458200121478),(411,950348591616016516),(413,107599010100150317097787465),(414,140202498195649),(415,9408965504507206557855),(419,125358017388676),(423,886400735277397600362601693191),(425,114856402354949784798199845),(427,16712081637),(428,117661570228358),(429,126457663250566),(430,1144046262788145326),(431,314474553079777614144354091056),(433,136353804632183),(434,4828269244114166887945519191159154856819834884),(435,285878856063415881603858892392999180880836598174089247),(438,15053020595190753755202),(441,932334193106534532),(443,631424986090556572836222460054),(444,16980304065),(445,314474553190408538990575878175),(446,1157553209486934178),(449,981897982156013608),(452,11843381700307326525471),(453,1720525),(457,7768727445354065375465322505052212),(460,13577312604388730724400),(462,128452427041132916653998094),(464,140752254001312),(487,107599010140684363212816420),(497,9445881521099398504667),(501,16980517024),(503,8486502191235264528518),(505,118211594469523),(509,111225344837137533896097839),(510,140753663271072),(513,12148088979),(514,1794203),(515,77380661420845722727334094),(516,140204713058511),(523,2072795),(525,63145550647122476797166260155119534116),(532,1153061709319905485),(534,76473413554717402019922077),(536,2576128491667288936085707345477676),(537,8214655695967844510660144619077663),(538,277331515939669825596911108140),(540,1144014365272825887),(543,15302287492),(554,140202430685341),(556,17114521759),(562,140203907580111),(563,1157562005579956386),(566,16711983273),(574,108203546837467422882455593),(577,1148536116439687328),(578,3969690555134157295794631275832247299990831150),(580,2072769),(581,14020088513050473963612),(584,1062975421308903557),(587,1121523316177797284),(590,67128407373934418065678652638176313366),(592,5152328797761643523429053203087534),(594,9408884439714182652111),(612,4612194980714175078429),(615,96718677764131257546350633),(616,136901278171188),(617,14698561693),(620,1117020816129425449),(622,120410483196063),(623,14093884494345342033979),(626,569488085552399661013181997104),(627,1711506404651393084),(628,990905728213704849),(629,75264487748623469882228902),(630,11806425149670295044137),(631,14020088509751603486811),(634,849262534098836176721727119398),(635,136901345738914),(638,130307430326404),(640,13429734148748914294828),(644,131952066830448),(645,38385793119740276307787798),(648,108202661339699891323461673),(649,1135039063399170220),(650,1135037413527748780),(656,1116979574845399063),(659,277332120402588641210264829996),(660,311994441502579288907440308268),(664,77380661380303427791585442),(665,215421213909605466986906886161),(667,1720444884026613847),(668,1148554259790749877),(669,631424986754742959874925396127),(670,105015844151461),(671,1724914395572043808),(673,8117499742019411763350),(674,14093884498193834369118),(680,13208440776058035019846),(681,314474553079768622890031177759),(685,11437373174605322534943),(688,1396180210076278806),(697,13245334237813953413158),(700,1130507972356915350),(702,1135044010664435881),(707,111225787599531549271654441),(715,16712081639),(718,17181941948),(722,37783470270965980770877486),(724,15347983837391013412896),(726,126035017979635242799374362),(727,65894242622850078675615876),(733,14905541226988472623148),(736,1711436585126035516),(738,314474552304843223513463783446),(740,3023169),(741,9408924972660920287408),(742,131956831232041),(746,8523265057398753345686),(747,63473212966837899587181743815665393708),(748,34714098371530974360876913147404806476809793323014),(751,71939646596776408078729384),(752,38387453479834795660148768),(759,136354274590877),(760,9445881521097921798327),(763,26296534901074886576562205),(765,111225787599526599590420497),(769,1148555906575147164),(771,14020088513049668231213),(779,71946858883413538964472055771764768809),(780,77380144848943670346965168),(781,1787965337157812228),(783,1035947774888738918),(784,231980319633815932900298316118758548457986450704711684),(785,1842008532686258180),(786,1144019870750777494),(787,126035128903311657187844116),(788,16711999657),(789,1116968033194614833),(790,3547445),(791,4503148070054836992469201363058833),(792,126035017979635242799349786),(793,3318031),(794,3481873),(795,172884213875445638383925584918761343156265),(796,1148550411634270367),(797,14020088509751603241019),(798,3514655),(799,3547423),(801,126038633730647414276530217),(802,2150098845719631841347876782391300),(803,314473646569911867457222909990),(804,4686022490505305563183),(807,3449129),(808,126458266828947),(809,1035947775090065607),(810,14942340130748496445506),(811,544759511011577729990475792517),(812,1783483730447679532),(813,1819512527466643500),(814,250083535267882063511752671273),(816,72845455256526777146785932),(817,309521886338902304169849552916),(820,131956831748201),(821,9408974517204690960591),(823,3651220003732659028513435479777312),(826,2576175538829575279709225532833823),(827,3318105),(828,9445818464107209556113),(829,15302434957),(835,3547457),(836,756685010740740136),(837,1335348),(838,14899929271),(839,1031444175529820365),(840,3449161),(841,3481929),(842,140204713058466),(843,119860593524808),(844,14610298737421724516418),(845,14093884494345341984823),(846,1134987379439861884),(847,1327261),(848,1605789),(849,3383639),(850,3449175),(851,810735354235617332),(852,3514711),(853,11437661439067005837365),(854,963850593599782998),(855,38388006967746293205008432),(856,2150190453584585897409895756611588),(857,1153061708313157854),(858,810728206269186100),(859,869298644079460514),(861,3416421),(862,7727890247903576009709022910128169),(863,3481957),(865,1802419),(867,3449191),(868,3481959),(871,108203399286036679835312166),(873,2271904730338006202848682145497134),(874,38388006967746293204910118),(876,93091900318791571029205033),(879,38388006967746293205008422),(880,3481969),(881,940942028867007175288410374204),(882,140752388317344),(883,140752186957984),(884,37783212016539602115731488),(886,1482915),(887,1031448572636463213),(888,114856402354971225879380028),(890,15369732229),(891,262470492037476332793191841836),(895,1080990367291875392),(896,11208491143),(904,11843381719550256488479),(908,8855301925678172479529),(909,12282380423),(914,945894393560867997995703713830),(917,1876173),(920,1867923),(921,1679539),(927,126034354072493372836585513),(932,1153060609002873052),(935,314474553079777614144219832368),(937,1062975420302393508),(938,711649014467035166),(944,14429905055),(949,111225344855152482161532945),(952,2109551357672841570808838131785745),(954,419247152002633912475140212974032112369668),(955,14430027935),(956,11843381719552337100862),(958,118211661512887),(959,16979828883),(960,111225344864161882050388047),(961,1148550411634647206),(962,136354073264332),(963,9798992004),(964,887309742778802308),(965,89464348029142593159110664),(967,12617949344),(969,1071984270166999175),(970,1384593),(971,118209782366374),(972,69219342092158518741434525),(973,14905446623357811671084),(974,12282232979),(975,886403455692537632955101274185),(976,1148524020133937302),(978,11437445230550093045801),(979,633883636688441236072824627301),(980,14093884498193834369086),(986,136351724003460),(991,1144014922814079126),(999,4612194980714644938793),(1005,100617462005910),(1011,1302678),(1012,3651220004337564696208417439096887),(1017,14093884494344268242975),(1022,71335183677961894102401192),(1023,14020088513050473963580),(1029,89464532510089730620424200),(1034,1499295),(1035,38388006990255492161773599),(1036,77380587633858430155210914),(1037,9445818464106941554893),(1038,1080983771162443888),(1039,67103020796430335752716433),(1040,14429716639),(1041,140204713050340),(1042,14093884491595489198127),(1043,140754468864228),(1044,126458737123534),(1045,7261652348470038079608838326902822),(1047,136349240836228),(1048,1302664),(1049,9408663734191759048854),(1050,11474383756343523115049),(1051,7637807818416556523665),(1056,1148550411634647238),(1063,2109551357672841624852033526038545),(1070,108202919607636518030991401),(1076,77380144655277889642840224),(1077,8043721780620946448424),(1082,860289795288826018),(1084,125358352932996),(1085,14020097521898996146236),(1086,77378373754332164943773841),(1087,77378373745326065200660625),(1094,125358957019342),(1095,76473782579684604398510133),(1096,120957017661573),(1097,1040435979809603753),(1098,14093884498194169839678),(1099,14093884498192558907423),(1100,14093884491596093415511),(1101,13171484234767120597040),(1102,108313439240333),(1103,1148536116574019782),(1104,3383607),(1105,3416445),(1106,132505916678289),(1107,1153061708313116883),(1108,1802459),(1109,66498963579883554308505740),(1110,2056412),(1111,140754468831452),(1112,11437373172956055117855),(1113,16980517057),(1114,314474553079777614144354091049),(1115,3383679),(1116,3137917),(1117,314474553190408551085338230815),(1119,981885336094474395),(1121,10671538312),(1122,108203214782563847118823494),(1123,3121473),(1124,15532901661179784798246),(1125,17114833084),(1126,140202632511681),(1127,12654930360857547841574),(1128,118211594543239),(1129,1049444273005002792),(1130,11363649245956488470569),(1131,14430126239),(1132,257522055762161382530610438152),(1134,115457101755155196991250463),(1135,2535603293493525574025291447631910),(1136,2629943),(1137,16979918888),(1138,1080989263283986504),(1139,136354408792223),(1140,1187976),(1141,1802455),(1142,1720477),(1144,9371950409823261671582),(1145,139654620700759),(1147,3416373),(1148,38388006850631808615448607),(1149,117658549403712),(1150,10537320584),(1151,120410953367687),(1152,3383655),(1153,111225344855152482161532969),(1156,17114521750),(1157,1153060607727632589),(1158,140754602819743),(1159,38388006850631808615440401),(1160,6198808639032118452264),(1161,314474553079777614144353992736),(1162,13208332683068834390054),(1163,292173496603584993958035767328),(1164,3121509),(1165,89464347903048400192700433),(1166,1085469776657326242),(1168,591805464999363113123472277638),(1169,2576175539735826751410799137669158),(1170,11437553318590417354790),(1171,17114521783),(1173,314474553190408538990710325280),(1174,963870935705747542),(1175,810733703222796349),(1176,869294794445602846),(1177,1153061709319880926),(1178,963850594338021462),(1179,10805051420),(1180,115457101795695841719599151),(1182,11363716799950899028004),(1183,107598936367221066481573924),(1184,12282405028),(1185,12148162621),(1186,11437512784544503603238),(1187,11437553318590417379366),(1188,2150190453584401461496005454520324),(1189,4219253766397522424581977686638737),(1190,14020097521899197399100),(1193,314474552304843223513463832608),(1195,287221736446443471758726266900),(1196,9445818464106941382829),(1197,945882908765622199109221318703),(1198,1148555905367113890),(1199,309521886338974364513270726688),(1200,37783433354935644281241632),(1201,114852565098911132782436397),(1202,116011228913830),(1203,118211594215559),(1204,3547447),(1205,140750441922736),(1207,131956697014313),(1209,1286294),(1210,1117018058960478249),(1211,75566055071195379098968221),(1212,115759001155155279460483110),(1213,12148162733),(1214,3481897),(1215,11437373174605322436639),(1216,136350113390724),(1217,1720413),(1218,1044961022799282309),(1219,314474553190408551085203972127),(1221,1032479775975969645672121409577),(1222,140204377366732),(1223,136354073288849),(1224,1148548761762881695),(1225,8117553784115428581533),(1226,1228833),(1227,93696104744499372399837215),(1228,125908712800453),(1229,14020088513050473570349),(1231,96718234826099057001496593),(1232,314474553079800153585719427120),(1233,287228385538451353318900097044),(1234,1802309),(1235,309519165813126853029454643217),(1236,1761476),(1237,2576175540341064627155384631164976),(1238,14093884498192089227295),(1241,9445818464106941358256),(1242,1153054010523254929),(1243,14093884496544566927454),(1244,756683909819277361),(1245,2040001),(1247,1044962122512515238),(1248,309519165960660268824102510624),(1250,12617965749),(1251,14430027926),(1252,9150584977888808198276),(1253,77078356133923176580382879),(1254,16712007873),(1255,136350784438409),(1257,886403456061535570322036416582),(1259,17114833132),(1260,120957151789188),(1262,14093884498192089145375),(1264,140751448309855),(1265,864796144030818462),(1266,1153054010657857696),(1267,1153054010188095648),(1268,87421308928054),(1269,6752265018737953939496),(1270,14093983877),(1271,14765072517),(1272,16711999717),(1273,140204444623079),(1274,11342700679),(1276,1581206),(1278,2576175539736601708340870654853168),(1279,515044718533180521813973803150),(1281,8855256897381701705751),(1282,886400735498763035596462563366),(1283,15906603213),(1284,14093884496542821785631),(1285,623994323909329235073576566948),(1286,314474553190408551085539557407),(1287,9298023808193663434908),(1289,14093884498192089202719),(1291,140202162667670),(1293,140752388325535),(1294,100615380787239),(1295,111225861386506744800010288),(1296,1080943079768596521),(1298,17248788616),(1299,14130498728526183006240),(1300,96718751334932020552007711),(1301,824257697989820468),(1302,136905304817776),(1303,8117414159882596360325),(1304,104465887043719),(1307,2072786),(1308,1135011022027219100),(1310,314474552120375782775898505247),(1311,14093884498194169970750),(1312,9297978754048064987190),(1313,9298194926832661831741),(1314,1134992872836702269),(1315,7896021713497137275014),(1316,108203546837467422882717769),(1317,1117024664284897353),(1320,9408915964910768808070),(1322,1117025213370474700),(1323,11806425149670160670752),(1325,1153054010523623584),(1326,1117018059497611305),(1327,9408956492909435797708),(1329,990892534208200836),(1331,13221675141),(1332,981897982156210240),(1333,15237582609869884022815),(1334,1085464276951482504),(1335,8117553768722198667404),(1336,12281511966),(1337,14765432996),(1339,107599010140684363347304516),(1341,864778549764063296),(1343,13134604256868827963428),(1344,1117018055470555173),(1346,14765711556),(1347,9445665315326499479702),(1348,108314513285254),(1350,1139532215585603648),(1351,62871780364728737918419079),(1352,2271899778577775274351287710793772),(1353,11843278096073809510408),(1355,1085497268072390820),(1356,6004063715210746853849494853025800),(1360,1116972981668618372),(1361,15302541444),(1363,314474553190408538990576066592),(1369,14093884496544365264951),(1370,1761373),(1371,1040449725516660871),(1372,108202698242201285109932073),(1375,118209647952019),(1377,14161453220),(1378,14093884498194169970782),(1379,72845455265533977341075596),(1380,11437445232199360462895),(1382,7674638256168252850309),(1383,1117012568382750917),(1385,2072825),(1386,2089209),(1388,1139548160853377244),(1389,2072772),(1390,1153061707105099984),(1392,99516540854405),(1393,14429905056),(1396,17114800321),(1398,122060220809399),(1399,10738606213),(1402,1035946125889290374),(1404,10671497351),(1405,14093884491596093440062),(1407,1310855),(1409,1026920232789540996),(1410,8892375604550803300525),(1411,100617260753055),(1413,1121526065091354820),(1414,14093884498192559169598),(1418,1126026915805282482),(1420,4612194980714980483113),(1423,9445881521099398504670),(1424,1802387),(1425,1153061708312993982),(1426,1153061708514320574),(1432,9408879933364501004454),(1433,1153061708312854687),(1435,129660762420795607546544150),(1436,118211594543254),(1439,2040049),(1440,292173496603584993957834391574),(1442,14093884498192558989367),(1443,1761439),(1444,17114800360),(1446,140754200355045),(1447,219),(1450,1761437),(1451,14899929286),(1452,122060220809351),(1453,14899929223),(1456,140752388325533),(1457,1153061706366836926),(1460,15369732301),(1461,2072791),(1463,140752388227265)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742598,get4 s2742598 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742598 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9a41de88e90e29 0x1f8c2d08069085e 0x133402c87d715aa 0x1f5427980210f5a) (w 0x5a42cd84ad0232 0x1662010c4d10fa2 0x7541ef406988c2 0x26d2034c0690232)) (q (w 0x89c48741d582aa 0x5a403484d084d3 0xa8643c83dc80d3 0xf7606680c30d69) (w 0x1f5c266c3110aa1 0xf741fa82fd0692 0x102c1c943dd8ef6 0x1d644ee843b0aa6))) (q (q (w 0x168451586a70f92 0x18143f083dd0fa6 0x17e43f186110f96 0x1a42cc860d0fba) (w 0xe4e08c87d50042 0x228c3ff8973125d 0x168416f8a130e06 0x18143f083dd0fa6)) (q (w 0x17e43f186110f96 0x1a42cc860d0fba 0xe4c08c87d50042 0x843f387588043) (w 0x1acc25540218726 0x46610881e080d3 0xc64b486c70061 0x4621c9c2df1225)))) (q (q (q (w 0xa542ac855703ee 0x836128820c8233 0xada1eecb6308ed 0xaca0a5c14b05ea) (w 0x1c1215bc2e305ce 0x16342ed870b0062 0xb9e51388948063 0xffc0c580a30b01)) (q (w 0x11fc1e883df07c2 0x266428280ec8147 0x28e00280a281db 0xd620c5c3b103a1) (w 0x227a0e8c841008e 0xb6c15b42f5914e 0xe8c1cf82f4856f 0xec616d8ab286b3))) (q (q (w 0xffe1ba84411051 0x154a214c5f30851 0x34c14544d18876 0x184c33c450584ba) (w 0x184c1fe4551848a 0x156620c89768aa7 0x1c922c0c41914dd 0x101a2dccafb143a)) (q (w 0x84449944078b62 0x8462d585eb1032 0x1b8a2d5c14f08e1 0x19522e8c6bb1146) (w 0x16fc21b85bb06fe 0x14dc56285db0b7a 0x197c31688b70dfa 0x21d229bc5a10b16))))) (q (q (q (q (w 0x17822ddc29503d6 0x20cc31245e18876 0x1c622f9c25512f6 0xd54598461d9442) (w 0x10741c14625835e 0x96c29e43838822 0x190611381388a7b 0x16f233cc60d1699)) (q (w 0x79e154831503ce 0xaa6208841d0f09 0x2532353c13111f1 0xb6c1558315118e) (w 0x1ad6067892c8d67 0x20da06bc1d701ad 0x181414d46e3828a 0x120e0ab84828537))) (q (q (w 0x7ea2f8c5b10be1 0xf5c47f41fb8986 0xfce1ec83f287af 0xd6234dc58d0d35) (w 0xf4c2ac435988ae 0x3f607e81e48ab3 0x1b6205dc5930175 0x12d43cf41e58b0a)) (q (w 0x4662dd81188db3 0x149a17ac45705e9 0x1bb43df452789c6 0x13d62c884f48dd7) (w 0x13aa09dc13b0c5d 0xe3425044eb88fe 0x128637685f2871b 0xbfa2f9c5831315)))) (q (q (q (w 0x29fc1b342ff8556 0x18862c7862086cf 0x43a059c58d0165 0x43a0fcc33103f2) (w 0x16c41f1462f913a 0xbec29843e38bfa 0x257410284a68a63 0xefc1d942058aea)) (q (w 0x1c5600487868ddb 0x243238cc1d3141d 0x168424547258bfa 0xf041e386968917) (w 0x105620a8b608d2f 0x22dc26f83b10349 0x1bcc10e82250066 0x21ec46f86af099a))) (q (q (w 0x1a7c2be8a451076 0x18a441e85890a32 0x200441f878d036a 0x168430688430c22) (w 0x2b544248605108e 0x1e34233457d8fa2 0x15f62cc87d10afa 0x1fba39bc44916b1)) (q (w 0x1fe43fd87e5099a 0x178616f85e08eb3 0x11da372c4450dc9 0xe1c23b475f86b2) (w 0x12fc3c5477b88e6 0x1e361688b628f17 0x1e7e0ce85190061 0x26a23d6c4b7143d)))))) (q (q (q (q (q (w 0x2b2431047bf868a 0x188e0b986228c43 0x7fa3e4c169110d 0x15fc58141ff8bfe) (w 0x81c12345ff9546 0x155c2468514848f 0x278c1f082470aaa 0x14bc0b085ed114e)) (q (w 0x91e1df85fd089a 0x12364f680231585 0xf6606183d9142d 0x127a09cc22d0271) (w 0xcea24fc51d0332 0xcee27983b91136 0x8d21a1c34307c9 0x1943304235847e))) (q (q (w 0x8601087de80cb 0x4e211fc6010be1 0x61c26d43b98d0e 0x16aa249c4930932) (w 0xdd420345ab8842 0x3240b58a8c880f 0x5ac1ad45f186f2 0x1020b5c2990192)) (q (w 0x11344f240418756 0xd6e22188cc8533 0x3a1d5c6b70041 0x2c121ebc3d711a2) (w 0x17aa330c47f0986 0x182448546b78b62 0x106620c89928f97 0xe6c37b89391521)))) (q (q (q (w 0x297a3e6c8950bb6 0x274c4db47d188ae 0xd0e20e83428fa7 0xe2a3eac0cd156d) (w 0x180c01047d787a2 0x37606e8ae08c07 0x1e1a106c2530419 0x104440e4253817e)) (q (w 0x1f7620888cc8fb3 0xa323efc3910a29 0x125a01cc03b0072 0x634262847f1416) (w 0xd141c88b0a8077 0x131423f86f505da 0xe4628987fc85db 0xd9a289c4430d6d))) (q (q (w 0x19f445b80fb0872 0xbd21b3c67f0d76 0x26a217ac53506a2 0xc864f8832114ce) (w 0x2c641bec37d0041 0x166c3fc86110fca 0x1fd43d78ad30b32 0x18a40ec89f10fde)) (q (w 0x1f860ec84f68873 0x1a7c39d47e38c52 0x18443d887cf0562 0x27ac07447f98b32) (w 0x17ec389815501c6 0x1f1c43d86fb0dc2 0x2c641538ad50f6e 0x7643f180210ff2))))) (q (q (q (q (w 0x1d9a3fcc6290872 0xc8442586a7102a 0x1d1421c8ad510ca 0x1a9c3b3432193e2) (w 0xc8406780c71096 0x10e456a88650e8a 0x8a40ec869f13e2 0x1fe43dd89bb100a)) (q (w 0x1cea190c62913e2 0x5a2353c7451632 0x20543b643218642 0x203451689ad0ff3) (w 0x1c0c1e888511376 0x203415386430ffb 0x17cc3fe48379376 0x203415388370816))) (q (q (w 0x14243b647fd9376 0x214439389ad106f 0x11843a58aed0c82 0x20dc39348418842) (w 0x203442083de906f 0x28b43e087fd1376 0x102c2f947fd8b32 0x1c0c3fe45f38c86)) (q (w 0xa9c3e085f30cfe 0x5a44b789bb101a 0x1f843e0885f0042 0x10e431489f10642) (w 0x6b617781ac8643 0xbbe4018b1910a9 0x2bfc06080550f0d 0x21ea21cc0e301d2)))) (q (q (q (w 0x45435f829f0df6 0x1f8619c8029079e 0x160c35d88a30835 0xd841f6441b89e6) (w 0xc862cb832086c3 0x14522c3c2290b0d 0x13c19b451583ee 0x210607080df0ffb)) (q (w 0x7ca423c15d14e5 0x7ce0da88650036 0x215c31487c713e2 0x2214423802111d6) (w 0x211e4dd88130b2e 0x1044140c2811119 0xdf21edc84707b6 0x1f1c1ed885703e6))) (q (q (w 0x1eac40986290b36 0x27c43088597110a 0xf6e4d4837d8b32 0x823d5c37d07c1) (w 0x18a43e3827103e6 0x215c0ae837d092e 0x1664308881307b6 0x1eac2bf8597110a)) (q (w 0xdf6153829683e7 0xa721edc25301c5 0x3343c3449785b6 0xb6c16b85288f57) (w 0x9f4106827885af 0x11ca106c27701f6 0x50c3bb844b0be2 0x17c400d88028be3))))))) (q (q (q (q (q (q (w 0x58a2f8c605169a 0x1a9c35081150fc2 0x5d43e7829f0562 0x119c01041638902) (w 0x74c1ae85de88cf 0xbb453d803b0a86 0x58c402847f098a 0x50c0f9832104ee)) (q (w 0x1ec440084c104be 0x4da1aec60d101a 0x11fc26283911242 0x2c15887cf100a) (w 0x108420e8a690e76 0xc8413b835d0822 0x97c306880d0f62 0x5a45a3859908ce))) (q (q (w 0xb6c174875d0be2 0x4de168832103e6 0x17ea1aec5351645 0x5a21c8c1390b92) (w 0x1d9c3ab876d1632 0x2b5409b446788a2 0x4de4dd81650c52 0x59e2e881670835)) (q (w 0x140220dc24b0c2d 0x1b440e782170cba 0xdfc1cd86550da6 0x73e5a285db07f2) (w 0x4b40aa8a210625 0x119c0c88850842f 0x19fc10b84730892 0x235432f88f71142)))) (q (q (q (w 0xc842fc89f310be 0x139c0e782b886ff 0x106c37e870b129a 0x9dc07d858d0b42) (w 0x73e2c282a70496 0x1a629a839f00d1 0x1dec1ac86e71039 0x164c428844908ee)) (q (w 0x1a43ec43f98bf2 0x2142034c4770ef6 0x1a422484511406 0xfe44a2827d0326) (w 0x23dc450867f042e 0xdfc42f88d50cbe 0x17e4153824b04ee 0x5a40e781f313e6))) (q (q (w 0xc8409b862915a6 0x7cc2fc8b4d0936 0x5a4190849b039e 0x1f02034c13715a6) (w 0x1a631480690b2e 0x8210bc7ab05f9 0x594034837f89ee 0x38a034c6291376)) (q (w 0x1bf409689690d56 0x168427987ff12be 0x17621fcc2a70b0a 0xec44a3851f0336) (w 0x27c45088f7168a 0x19f433f86fd0e16 0x8a4267841b0a16 0xa741fc885b0f76))))) (q (q (q (q (w 0x8412582a70b0a 0x9dc07d89f10fc6 0x1684190858d00d2 0x1a6314813702d2) (w 0x1a404fcad503e5 0x1dec1ac800880d3 0x1cec49b841508ee 0x1b0431681130562)) (q (w 0x13cc25e8175090e 0x2d344068217100a 0x17e44f9844907b2 0x16342c981f31006) (w 0x1614190824b0aca 0x24dc210816287f3 0x7cc3e782b10e76 0x1a43d884bd15aa))) (q (q (w 0x20320b1c9bb0c52 0x26ec03481630b2e 0x64c28b864682c7 0xec0e984eb0bbe) (w 0x19e45a481f305da 0x58c402847f098a 0x16dc09b832104ee 0x1a43d883f904be)) (q (w 0xee4dd81650c52 0xdfc01d85a1013d 0xee31489bb02ca 0x1a401d8ad31021) (w 0x30c17e403b9376 0x5044104069842e 0x4de1e984d2813f 0x58e45184f302cd)))) (q (q (q (w 0x19120b3c2db039d 0x3ec4b4841b0176 0x2ee125859304ee 0x4fc57c8aef07b5) (w 0x160c49f82b8839f 0x59e2db816683e7 0x16ba10bc2ab09d9 0x24443e242ed8012)) (q (w 0x9ce2bf827285fb 0xc861ef802b1585 0x1d0a1bfc2fd0f61 0x1c521edc8030556) (w 0x24ca009c013001e 0x8321fcc53508ae 0x3c17644159142 0x1afc37e81f2801f))) (q (q (w 0x161413186650c5a 0xa9c24b41f3854e 0x151445c887a84c7 0x2534085826485db) (w 0xaac2c2824b003a 0x119e2d0896088af 0x120630881570f4d 0x89445b84df0349)) (q (w 0x1abc01986f3043a 0xa9c26682b90dbe 0x1464240880101fa 0x210c41d88e50b42) (w 0x15f4191846d02d2 0x20fc41e88490b12 0xce56a81b50076 0x2c820d2c22d1451)))))) (q (q (q (q (q (w 0x6740dc421d8842 0x8965a487c68373 0x101a15fc2bf0041 0x82203c03b0886) (w 0x12bc53b44818f1e 0x12be4cc8a84892f 0xdda137c26f0041 0x116c40f437788b6)) (q (w 0x131609b886a88b7 0x1a84210834108e2 0x4cc09887130e6a 0xe0c1ef44d3825a) (w 0x89412384d689cf 0x1a242e283450f8e 0x1cd405880c30262 0x108417e83d71672))) (q (q (w 0x1ec41c5840b0706 0x1f0c4dd83df07c2 0x1d5c2db83d104ee 0x146401d87bc844b) (w 0x91e3e387c10c2a 0x189a17ec3c50f95 0x114c41443d78b0a 0x37e09f80de88a7)) (q (w 0x82229c37508a5 0x123c581425984b2 0xf7c1f2857f0b36 0x123e0108a730642) (w 0x821c9c1330725 0x18041ac44eb938a 0x6bc25543598906 0xb0e1618020835f)))) (q (q (q (w 0x820bfc17f0041 0x9c4010426d84da 0xad615a802084e3 0x8215ec2bd0041) (w 0x60c010427584ea 0x95612a80208307 0x82167c25f059d 0xaec010425784ae)) (q (w 0x6160c280208577 0x6320c4c1890041 0x97c165418d84be 0x13b64a080208597) (w 0x8227bc97b0041 0x21f401043018602 0x142e12f8a388a03 0x8228fca470041))) (q (q (w 0x2a2401045659462 0x16be55f80208b2f 0x82201c4030041 0x97c0ed40898112) (w 0x1726375802083b7 0x8207ac0f50041 0x14e4010406b80d6 0x124624880208a73)) (q (w 0x43a2ecc9430041 0x97c3f4410f84be 0x177e12f866e8bb7 0x18ba250c4a10041) (w 0x97c0fc45f184be 0x97e3ed802083f3 0x822fdcac30041 0x374010448d891a))))) (q (q (q (q (w 0x185e330802081bb 0x822ffc5ff0041 0xc84010427384e6 0xc860b782608043) (w 0x1134179860107b9 0x189e4dd885287bb 0x6ca314c7010d59 0x39c14587010382)) (q (w 0x18be15589c08383 0x19fa322c1630cfd 0x257a323ca5707ae 0x100407f466189e6) (w 0xb7c11682e681ff 0xdbc4cc89a885cf 0x228c43d886106e2 0x1d4a200c8950e06))) (q (q (w 0x19be01683e10662 0x254a33cc5630d9d 0x6bc3fb4689833a 0x2c1aa876f0bee) (w 0xf5451b41af820a 0x1d7a0d7c1af06e6 0x5bc40543558892 0x120c1c388cc86e7)) (q (w 0xa945a043878892 0xbbc42846ab8496 0x135a177c6050c1a 0xec2cc859b0c1e) (w 0x1d941c988568c1f 0xd5c40a8ad510a2 0x9c2356c03b109a 0x9264a389250492)))) (q (q (q (w 0x924357cad510ad 0x9260de864b1142 0x215435687ed033a 0xec42682270536) (w 0x200a356c7b90092 0x12e435686bf9376 0x24d43dc88390e3e 0xec426802300b2)) (q (w 0x23ec07446ad800a 0x1e544d3871e8d83 0xe4442546cf896a 0x1d0c569846d10aa) (w 0x3a43ca814d0e3e 0x1b04019832310a2 0x21341c986ae8da3 0xe4e42a82270076))) (q (q (w 0x2b4c1c98b3f10a1 0x50c0aa87650e3e 0x1b443dc86c101d2 0xbbe17785988727) (w 0x212c011862709da 0xe4c02c87b90d5a 0x12411382488d5f 0x1449a871f0046)) (q (w 0x1fb40ce88390972 0xe4c02c87b90d5e 0x200a124c03b109a 0x1ab402c82490c1e) (w 0xbbc3dc42498726 0x1b3a177c30f1096 0x21345698855054e 0xc8c42880330076)))))))) (q (q (q (q (q (q (q (w 0xbbe429884b05de 0x1e440b4869f07b5 0x1b3c0b44393861e 0xcc19188510726) (w 0x17fc425803b109a 0x1afc42982ef0492 0x15cc33c42ef90a6 0xc8e16d80310ad6)) (q (w 0x19c401886c90cf1 0xb6c4a385190727 0x67416d803087b7 0x200c15385c88063) (w 0x9740a186288ae7 0xb7c144828d0eca 0x1ad42b9835f05a2 0x8a428c80310fda))) (q (q (w 0x215c42885a1096e 0x18142fc860d10aa 0x1ee431388030b32 0x214c124803b109a) (w 0x92642982ef08da 0x2a8a144c13f01d1 0xa9c48b42ef87aa 0x183e205848e8ae7)) (q (w 0xe4e0ce83930f49 0x5cc2b7849f0ee9 0x127e130826502de 0x3a10cc21907f5) (w 0x191a007c3d507a6 0x180423b43fb854e 0x266443c4629931a 0x19e65b587c88c8f)))) (q (q (q (w 0x11c2273c44709cd 0x17f459246ad828a 0x1ad600783de8d5f 0x9b235fc3e5070a) (w 0x2b543e341898312 0x1a3411287ae8d83 0xf4401d83f10192 0x139c3e18b6b0f8a)) (q (w 0x1bf44cd422587a2 0x16142d0862d0a6e 0x157c30785be89cf 0x228c36387b70db2) (w 0x3f41d887030e0a 0x1ee44dd87b10f5e 0x1ef428c85a1044a 0xec640a87c30076))) (q (q (w 0x51427486bf08e1 0x1f0c3068a1a828b 0xefc0a1847689d3 0x1f0430684e90706) (w 0x123a1c1c7c30762 0xe0c1bf82a70842 0x16dc3e189bb0f62 0x1f0c0b487c30d82)) (q (w 0xb6405c86aa8707 0x1f0421d82e68763 0x1f142fc860d0f8e 0x1cd41528ad30b32) (w 0x554247814d0e26 0x163c4dd87b1025a 0xec3de82250f72 0x13a61c187570f86))))) (q (q (q (q (w 0x26e41bf83c70989 0x1a1c16f85e1062e 0x8943dc89ad0e16 0x1f0c4dd87b10f8a) (w 0x1eec52487b6898b 0x1c1436384c509a6 0x1f143e387c1135a 0x18142fc860d048e)) (q (w 0x1ef4274847108e6 0x1ee44dd87b10076 0xe0c3ab87c3044a 0x26b416f853e898b) (w 0x1f1c56a87c289a7 0x4c411287b909a6 0x1f143e189bb0f62 0x107c210873506fe))) (q (q (w 0x26ec1c18757098a 0x16643e1437f8f86 0x11844d284968707 0x2b1438186bb0f82) (w 0x1f1c30689bb048e 0xdfc21783830bf2 0x1ee42c788e30f8a 0x1f0c01d87bd044a)) (q (w 0xa9c0be8264892f 0x258c1f6848f005e 0x128c2b7855f0ada 0x1edc334834b0376) (w 0x228c35286c7092e 0x1c2c38187050c5a 0x1f1c3e08ac50b42 0x17e4306824708c2)))) (q (q (q (w 0x10bc47187c50706 0x8943dc858f06fe 0xec4dd87bd0f62 0x2092017c7b30f86) (w 0xe6c26f417d85ba 0xffa112ca91086a 0xec30f42478076 0x11043c2437f8f0a)) (q (w 0x1b404181e08707 0x1b0c137408386de 0xffe56988808737 0x1ca2230cad30e99) (w 0x27d419b448f8f2a 0xf7c010876f1642 0x2b6a24bc41f15a6 0x107c0af8021068e))) (q (q (w 0x57e25684bb07fe 0x12ec0af891d07fd 0xd1e2fd8a3682bf 0x107c21484650f09) (w 0x10a60a183ea87ff 0x109c1ef83eb0859 0x203c152874d029a 0xa7c2ce8605053e)) (q (w 0x122420f839b084f 0xd9c0d2442d853e 0x2b6444488810876 0x13f42bb816d13ae) (w 0xd1c56d8131091e 0x2b4c01083df08c2 0xd1e20f806b092e 0x2b4c3b789cf1061)))))) (q (q (q (q (q (w 0x156c1b3ca3707aa 0x128e125867d1142 0x50c07188911301 0xb6c18a822d0e52) (w 0x10a44e588811112 0x128c20f876f0286 0x22aa24bcad3092e 0x2b6c10e81370cf6)) (q (w 0xb245a0874d025a 0x45c20f85930496 0x69208bc0b905b2 0x2224440855d0e22) (w 0x4d44eb8ad9068e 0x2b6c27e857702be 0xf7c15d848f08c2 0x45c1cd806b0042))) (q (q (w 0x164c2168277092e 0x218420f848902ca 0x2b4c407824915a6 0x6c124406b8912) (w 0x2634108406b80d6 0x107c2fa89d70a1a 0x107c3a4806a822f 0x12820afc3e70c12)) (q (w 0x13b401583e50f12 0xd2c46783ec8057 0x259443680b10326 0x6c012889301ca) (w 0x15fc1e6881910c2 0x76c2e3850309fa 0x167445783e5146e 0x10ec47983eb029a)))) (q (q (q (w 0x182420b83ff1112 0x1fdc01584290ede 0x1e8c20f88b302be 0x22443fe80e082bf) (w 0x4d43b78729018e 0xc5418e82df025a 0xba0edc3d50f46 0xaee114822d091e)) (q (w 0x1224407841f03b5 0x1a7c3a641db946e 0x76e3d181db068f 0x21b21cdc7a30d3d) (w 0x178446e8517035e 0xcdc005876f0262 0x1e8c00d86f51332 0xf4c1ea857b083e))) (q (q (w 0xe54242401b8e9a 0x15a42d388611496 0xd0c004817d0aba 0x10ec50487f30dea) (w 0x6c4e7836714c6 0x19fc45b86bb0736 0x1e8c015882d0cfa 0xf5420f83e50672)) (q (w 0x203c15d8a3707a6 0x57c44087f70912 0x210444e40098b16 0x143c0a681150f6a) (w 0x109c447874d0dea 0x1e8c015829f054a 0xf943fb8489101e 0x28dc1ea8577083e))))) (q (q (q (q (w 0xaec00481da8037 0x22043fb8489101e 0x209a004c01b02be 0x2444485f5022e) (w 0x1dba004c15f0f46 0x4b40a183190712 0x22244078aff05b6 0x1e8c19b8489022e)) (q (w 0x1ac1ea841f0dea 0x6e1f38a370012 0x173c13982a5068d 0xf94244880f053e) (w 0x28dc20f87a30aee 0x5544c78a8e822f 0x854116862b0e52 0xcdc3c281170036))) (q (q (w 0x28dc39583d507a6 0x203c0af88810f46 0x2403586f50912 0xec2004c3e7083e) (w 0xf2a00dc5930262 0x26b208bc37506e2 0x175a0afc87b1172 0x934149417d844a)) (q (w 0x76e4c185be835f 0x5cc24f86b1069d 0x159c2b7824d049e 0x89625c826504c2) (w 0x9362538a510951 0x1daa127c4bf0be5 0x1d408e4261877a 0x1ac41c411d887a)))) (q (q (q (w 0x4fe09f881e84e7 0xf4455189ed0589 0x3fc2d742938c4e 0x165c19982bf056a) (w 0x27c4d488eb0d16 0x39401e89c6813f 0xd141494333819a 0x189c4d48333013e)) (q (w 0x6160c2802e813f 0x1e1a149c25904e1 0x334417433380a6 0x50424040cd8186) (w 0xd1e0048844866f 0xba1a7c19d0ce9 0x147c137436788da 0x27c1f38aff01c6))) (q (q (w 0x1e1a19bc33702ae 0xdc657f80e90046 0xe2c4cc83c113fd 0x2d3c138818f07c2) (w 0x8c4280820f0426 0x147c00880a50756 0xafc04f83e701b6 0x2bfc19b82b5057a)) (q (w 0x27e0e7815701c6 0xb142468aff00b9 0x27e04f80a582ae 0x1cac23480830025) (w 0x15402785ff13b2 0x76405282c5169e 0xaf415f809f063e 0x13e0ab8337056a))))))) (q (q (q (q (q (q (w 0xb14201848d0665 0x12dc1a7404f809e 0x1e1c06e82c48107 0x13e02780c10196) (w 0x38a04fc43b05d9 0xba027c157009e 0xe94046405380a6 0x74c11d80d7013a)) (q (w 0x1942046c05502a6 0x76a052c03b0186 0x228c0ed40c38b0a 0x1f3c01740d78b0a) (w 0x163440b40338066 0x54e347837e81b7 0xba0e9c5070aa9 0x12d443641cb8396))) (q (q (w 0x543c486a083b7 0x374107c0c10196 0x4d402a870e8427 0x1c32118c72f0eaa) (w 0x4c4099801500aa 0x2bfc07480c10462 0x5640a812d01c6 0xc3c0b282131329)) (q (w 0x4b40748015020a 0xd6c372830c802b 0x2b72109c41102ae 0x122434e42318bfa) (w 0x101a008c01102ca 0x161415141658bf2 0x3b61b780ec8477 0x1a20dbc589036d)))) (q (q (q (w 0x138c294406983b2 0xad627084348547 0x23210cc4b70431 0x554448408d8006) (w 0xafe15385d8857b 0x2a420d0c5250341 0x12ec19d431f89c2 0xcde2c285da8667)) (q (w 0x69216bc4e305ad 0x13c01541a58266 0xcee11e86b68057 0xa72002c0050cad) (w 0x16844ad429d854e 0x5260a48840869f 0xb9a1adc5890fa5 0x5cc0ad42e78266))) (q (q (w 0xdbe125849c82b7 0xba11bc237005d 0x60401742398472 0x5fe0bf802e8303) (w 0xba120c241005d 0x132c017437f898e 0x90e121802e8717 0xba117c22f005d)) (q (w 0x16c01741c38386 0x16602c802e80b7 0xba02bc057005d 0x60c017405180a2) (w 0x69e0d3802e8307 0xba0d5c1ab005d 0x7140174187830e 0x6a60d4802e838b))))) (q (q (q (q (w 0xba0e4c1c9005d 0x73401741c7838e 0x6c60da81b0805f 0x63a0d9c1b50365) (w 0x6d40c6418f836a 0x7360da84da831b 0x1721cdc1b509ad 0x13843e6405d836a)) (q (w 0x6c610481b0836b 0x82610a878b0481 0xe9601d89bb100d 0x8be11c822f03c1) (w 0xec638486cb06b5 0x9f21c1c4470705 0x2621e9c2db0b1a 0x30a01bc09d006e))) (q (q (w 0x36c02740c38b42 0x1fdc443876f1112 0x1844300860b10a6 0xffe02c82c481b7) (w 0xe607480390f0d 0x100e07480530f0d 0xa343be896715e9 0x16c0734407819e)) (q (w 0x32c060878681cf 0x31606282528197 0xb644cb88e1099d 0x109e02d80e884a7) (w 0x1a6432a80b506dd 0x16fc2e085a309f2 0x56a05ac2a70b0a 0xce41a9436f85a6)))) (q (q (q (w 0x1a44327836b1236 0x20d44bf4353809a 0x2da2216c19d05b2 0x15ec24a442b8856) (w 0x2ba21ac3df03f2 0x1c6c3c340af8156 0x6e221ec57f07aa 0x9ec13f8ac906de)) (q (w 0x197c33288a112fa 0x6e60ce824b0b22 0xa2213dc1b3050d 0x61c4c2427f80b6) (w 0x20aa144c37f08fe 0x16e40ee842f0326 0x77628c8901116e 0x4fe4f6813f00b9))) (q (q (w 0xdbe1fa80410255 0x1e5c017825b045d 0x11b60c1827488c3 0x166c276843d0205) (w 0x16407440898112 0xa2c29e802e8207 0x69c0f0443d851a 0x20cc17d825b051a)) (q (w 0x1ea428c8978834f 0x146427341e1896a 0x18e031808c851b 0xdb2046c25d0f41) (w 0x21c27c823b0c46 0x236060808c86db 0x1640e282930f0d 0xafc52b41c580a6)))))) (q (q (q (q (q (w 0x72a240c01504aa 0x149451f41cb887a 0x6741ed443d85ba 0x5e424343db896e) (w 0x1862242c58509fe 0x34008439f873e 0x104c0094007800e 0x1c1fc82110846)) (q (w 0x8ba003c4490b6e 0x362a7855509b2 0x46224873707dd 0x81c1a287df073d) (w 0x1e1c4f183071352 0xf4439b83d90d1a 0x2424357812308ca 0xea42f385b306aa))) (q (q (w 0x206a091c44916ae 0x256410242078986 0x18a102c52b0b96 0xf2c289833b05ee) (w 0x120c1c380690026 0x18e22481d906b2 0xf7401c83430025 0x8fc1798157011a)) (q (w 0x8460ab8326811b 0xe1c1ac84530025 0x155c0e984d8845f 0x4a11fc3bf0a5e) (w 0xb3c10982f38532 0x8444b583fd052a 0x13c0ab81d90296 0x110c23a414b8482)))) (q (q (q (w 0xefc00942138822 0x9040ff89b305ef 0x7fe29583e30716 0x4a183c3fd0025) (w 0xff423983bf0822 0x9ea193c15716de 0x904119800304b6 0xe3ce83250072)) (q (w 0x55c3ce83ff0805 0x279c37383068073 0x1b9422780128467 0x9ee226801284b7) (w 0xc1e02980590f0d 0x3660d480d904bd 0x26c033807d0025 0xf04009407d806e))) (q (q (w 0x1f603e81a9878e 0x3a212fc2fd0025 0x16ec0e342fd829a 0x17d4003433b850a) (w 0x12941e28012800f 0x112458f8575040a 0xc1a1aac3e30bfa 0x18a1acc0e9017e)) (q (w 0x72a031c60103fe 0x26fc126803d008a 0xf60d5847f06fe 0x9b2022c20b0365) (w 0xb0c0c441cb945e 0x15e401f80448313 0xfe063812b0a76 0x11626780150635))))) (q (q (q (q (w 0x6c20ffc04f0fc9 0x792023c783008e 0x105c12f41b18496 0x2012105c4490812) (w 0xa9c20d424d809e 0xf8c103801284bf 0x1e1a103c52b0bfa 0x35a028c05100ae)) (q (w 0xe2c1aa40578b3e 0x141418340d783b2 0x7641c581ab08c2 0xc6e0cf836c8587) (w 0xec1b6c39b0b35 0x26ac1db808686ff 0xe1e28c85891342 0x1d6a18bc779062d))) (q (q (w 0x8a445a874f05be 0x16440ce8252873f 0x1d2c1ed873884a7 0x1f403087868753) (w 0x186028814f012a 0x18404e80670025 0x146028814f131e 0x16a2030c15501cd)) (q (w 0x218452581630576 0xb7c200858902a6 0x112c1c1876f0262 0xa9421784470882) (w 0x19e440884507a2 0xf1400983e308a5 0xc8203ec23108ca 0xe6c2ca4095855e)))) (q (q (q (w 0x110422384ae813b 0x1ca402d802e81cf 0x332017c193042a 0x184c119414f80b2) (w 0xa9c2c28aa682a7 0x8ce0ec823c8463 0xbea11ec1d90755 0x76443442af83b2)) (q (w 0xc060ec830085f7 0x21fa190c1d90d29 0x76408843ab83b2 0xbae0ec82ea8223) (w 0x3d217cc1d905f1 0x76409d40f583b2 0xede0ec85d48277 0x4620a8c1d902a1))) (q (q (w 0x764051411983b2 0xf660ec85308147 0x52211ac1d90469 0x7644ec414983b2) (w 0xf8e0ec869e87bb 0xaa107c1d9041d 0x764001402b83b2 0xcee0ec833a8007)) (q (w 0x32102c1d90409 0x7641aa400d83b2 0x69e0ec81a686ab 0xdc04c818b0aa1) (w 0xbc417581f503ee 0xf240ac83ab064a 0x77436d40378c26 0x1dbc0b587768133))))))))) (q (q (q (q (q (q (q (q (w 0x10bc20387f705d2 0x22dc3d4854505a2 0x22242d085bf0de6 0x55c55a886d045e) (w 0x5661bc88870b0a 0x225c21783ff00d1 0x1bcc45b8b470ede 0x18c44485a10b7e)) (q (w 0x221c2c282b1156a 0xe43fb406386f2 0xac4440815900c6 0x18e4078379110e) (w 0x1efc395838300d1 0x5643e7816b90c2 0xde444382b100c6 0x221a031c881101e))) (q (q (w 0x220407e815996d6 0x2c4164876e8317 0xa940ecc90908b2 0x21b42c880630496) (w 0x1d34031818b1112 0x2642a4418b90da 0x222204cc5190b12 0x76c43680991212)) (q (w 0x1ca41de8063045a 0x220442280cf00c2 0x2663a6818b0fee 0x1dbc44381310461) (w 0x2ad41e888d716d6 0x1982118c7f7045f 0x158c430813105b2 0x11640ec82890ede)))) (q (q (q (w 0x1c03488870b0a 0x220411888890892 0x18c3fb824b054a 0x141418380e4800f) (w 0x26400380cf0356 0x19740b540078e9a 0x62c5a3876f05b2 0x8a415287f70496)) (q (w 0x22043a68063000e 0x1a340338158800f 0x18e003874d00c6 0x2222003c927000d) (w 0x54a003c00700c6 0x18e003880f02ae 0x92c05580ad0001 0x68c4b4862d06fa))) (q (q (w 0x253449181310dfa 0x92c15282db003a 0x42000c5850b22 0x444485fd0246) (w 0xf9c1e88b6b110e 0x1d344168877156a 0x21b4031830f000e 0x1dbc1bd88888003)) (q (w 0x33c55a87611212 0x4d45b588870b0a 0x18c15280610e52 0x43fb80cf0e9a) (w 0x18c117874c8023 0x35c44482c30fee 0x24aa008c0070022 0x221c09882df0b0a))))) (q (q (q (q (w 0x24245b5876f1112 0x1d341528ab50ec2 0x1863fb80cf00c6 0x59c03040018002) (w 0x18c00880070a82 0x2dac44380010936 0x218446c87f680c3 0x130c576804d044e)) (q (w 0xd544538729095a 0x14ac2fe844903fa 0x4400080611112 0x1d344228063054a) (w 0x133a000cb55000e 0xa9c16f894d118e 0x461ca85a4800f 0x111c073841d0025))) (q (q (w 0x21c4003876880c3 0x892031c585100e 0x1bf40b7832d0c5a 0xf5c2df86630d8a) (w 0x23aa033c5850b42 0xc1c2cc8069944a 0x35e0008099814a 0x324225814306dd)) (q (w 0xe4c16882e90eba 0x24dc57140c9900e 0x16142d085bf0562 0x33c0ee81690de6) (w 0x14642c480c90fca 0x204c4dd803b100e 0x32601d85cd1376 0xf4446b806302d1)))) (q (q (q (w 0x2532073c9bb0076 0x1634153825f0dfa 0x94c3b9412385b6 0xf6c1e888d702d2) (w 0x406b80c901ce 0x1d8403140e7956a 0x26ec01d87f102d2 0x1d6c168840680c7)) (q (w 0x161400382a706be 0xec1e888d702d2 0x18434640078452 0x1fec0b48b1910ca) (w 0x91c0738063000e 0x2ad400080d70192 0x18e2c28122800f 0x2ad44dd880d02d2))) (q (q (w 0x326000888501ae 0xa9c1bd812d15c5 0x1d840b4876d0b0a 0x221440680c90fea) (w 0x44dd8ab5000e 0x459f800115aa 0x1e64013810e8003 0x1e1c0fc83450932)) (q (w 0x9e47386ac800f 0x1cac00386250f09 0x1ca2003c42108fe 0x220410a822d00a2) (w 0x3261d782a880a3 0x10642da81f50595 0x1e1206bc5590b02 0x50407440e78b62)))))) (q (q (q (q (q (w 0xcfc2ba8084821f 0x6f40ca815a810b 0x1304026822b037e 0x8a43bc80448247) (w 0x15455041418b42 0x5661e1894a82a7 0x21140ed803d1495 0x231c05a403d9102)) (q (w 0x38a05ac2a7063a 0x203c1ff81571302 0xe8447880c282b7 0x1c0c20588a308e6) (w 0x214c44489dd130e 0x221c2c281570002 0x179a061c76f0912 0xdaa0b3c5bf0b3e))) (q (q (w 0x64c0e484ad07d2 0x1be44b486910506 0x12419c81670dfa 0x8440f782c507c2) (w 0x229c1688233046e 0xaa41da83a316c6 0x10bc4668b6f0816 0x2e42c2824b06c6)) (q (w 0x36c06188530ede 0xac40ad88450002 0x1fdc4078489110e 0x26341c283e482d7) (w 0x203c0ab847908e6 0x4bc27c805e82df 0x59c37e86fb0c7e 0x8cc0f183e10672)))) (q (q (q (w 0x2d8c453872905a2 0x18a41da83a3131e 0x1044154841d089a 0x30c0b5816f0816) (w 0x55c43b882d01b6 0x221c15888810b0a 0x1dbc05c880f0912 0x442987f702b6)) (q (w 0xc3202fc3e30e9a 0x25ac14a82cf02b6 0x184c12082110912 0x12240a5880f00be) (w 0xf8c407805f0c26 0xcac4c783ca80bf 0x30e20f84790742 0x1ca419b81a913c1))) (q (q (w 0x7414e81350216 0x21dc37280c3110e 0x6c3b781431102 0xb6c00088530e9a) (w 0x52e004861481b7 0xc3c429884501b6 0x17c06dc8890002 0x2b405a415b8fee)) (q (w 0x8b416889570dd2 0xe545b18585026a 0x1e1420588870e52 0x11cc48680c3131e) (w 0x21dc41686e50ef6 0x50c15288810496 0x214c00d876f08a2 0x15ec24940b58002))))) (q (q (q (q (w 0x61c01683e10662 0x3844c08289068a 0x59e45481a8805b 0xb5a0a2c4510289) (w 0x151c05582d30c42 0x1b8410a837d062a 0x26c34389690c5a 0xe5404086fd0df6)) (q (w 0x102c15484690202 0x5e40bd805b028a 0x13cc1c881f30e52 0x21dc41688611496) (w 0x50c15288810496 0x214c422801b0ede 0x1d3405a85f5110e 0x1fdc000836300be))) (q (q (w 0x1644c0410182b6 0x17d4080802d01c6 0x1dbc0a18363016a 0x214c3fb874d0036) (w 0x4060ad800100be 0x1b9423c83a1159d 0xc1c4c088fc828b 0x1854035877f0dea)) (q (w 0xc3c3fb8001028a 0x1a84210814d00be 0x2d14443415b8202 0x10ec4b480090e16) (w 0x22240ad876f0322 0x402f87f710a6 0x218452589a682b7 0x263c153802d0e52)))) (q (q (q (w 0x3cc2388887060e 0x115409084510bea 0x1084422814d1102 0x11e41c2898c805b) (w 0x4dc02840f388e6 0x17d444381df043a 0xb64450867d01e6 0x56c016876f0322)) (q (w 0x1fdc42984210d42 0x4040a6800100be 0x442df402d908a 0xff43728a548023) (w 0x1460a185fd0e4a 0x49404082a908e1 0x90c02d8a6d0fce 0x7409a87290792))) (q (q (w 0x10a444380511112 0x17c3fb88770286 0x6c3b74101805a 0x17c00088530202) (w 0x295423841018fee 0xd0c01488e70b02 0xa63508421029a 0x260447e821d060d)) (q (w 0x17f407941218052 0x25a438589ad1112 0x221c090876f0322 0x53421086a107d6) (w 0x442981010e9a 0xb6016805f0fee 0x214a02fc0f70221 0x211407bc0010012))))))) (q (q (q (q (q (q (w 0xd140c3866e8203 0x44601680e50f6a 0xf408889a710c1 0x4044438a3d1112) (w 0x3a40aa8729045a 0x4422888110a6 0x1dbc3a68131054a 0xb401c880f102a)) (q (w 0x75c07f83de807b 0x28f407fc889034e 0xaec51b80a9110e 0xc1c1ea80c104ba) (w 0x1d341528131007a 0x203c440800110a6 0xb440a876f0072 0x3a40608306807b))) (q (q (w 0xb401e814d01c6 0x44601c802c807b 0x103c111863f025d 0x10ec5068a3d0e16) (w 0x17aa090c2df135a 0x71c14286af01ce 0x26341ec82390302 0xd0c09088890bfa)) (q (w 0x161407280b10f6a 0x1d341528101110e 0x4b40aa814d0e52 0x214c43b882d01d2) (w 0x444407803d0002 0xf601688150ede 0x18fc08e85ad0ded 0x1034207821b0446)))) (q (q (q (w 0x168451e870b0e06 0x4cc16f89ad141a 0x1d3407f82a70b0a 0x38c44380eb029a) (w 0x9743948a370152 0xc1c02d83d50182 0x20b440a876f007a 0xb4000885310ee)) (q (w 0x7a016c111101e 0x4fc3c2401f8982 0x3840948405014e 0x3061e3833c807b) (w 0x11dc2f683a30551 0x39e3008157119a 0x3ba060c41d0181 0x1a4c31e836b07d2))) (q (q (w 0xf8433886730672 0x8cc45388b103c6 0xf2c07383a305a2 0x108407986a081ff) (w 0x1dba088c74d01e7 0x203c429801b0fce 0x47600087f713f2 0x47608e89730e99)) (q (w 0x24f414b80ab0165 0x1bf437989690c5a 0x218437a840b0b7e 0x21dc41682b10992) (w 0x1614016800110a6 0x43a00bc0170b42 0x5c3a6842113de 0x1dbc4c08489110e))))) (q (q (q (q (w 0x41b18853102e 0x5e24488870fee 0x48c4c680c10e51 0x22844be80a101ce) (w 0x199433382d105c2 0x21dc14b89a30cbe 0x92c016800110a6 0x122444382b10b0a)) (q (w 0x18a44c680fe8143 0xef446c88610e56 0x20b4394804d0456 0x1304000885310ee) (w 0xac43008157005a 0x2840568489110e 0x211444081470ede 0x26343ee81a88143))) (q (q (w 0x2ce0ab80c10c52 0x55c05980a10221 0x1fdc00b88890c02 0x5e08e80b11102) (w 0x203c3fb83e301b5 0xee437e40a1802e 0x54c01286f10e52 0x2c64074837110c2)) (q (w 0x2fc4c088870b0a 0xa943b785f50286 0x1fdc429801b016a 0x203c08e888106c6) (w 0x28401680170002 0x5c1f1874c802f 0x74c064806c802f 0x145c12283c9114a)))) (q (q (q (w 0x3bc2f188610e52 0x18f438588d50362 0x19cc4b480ad11ee 0xba445889a30cda) (w 0x10bc473876f0172 0xc9c2c285a10562 0x12243098553110e 0x214c43b882d02ae)) (q (w 0x963a6802d0002 0x5543b785330e51 0xb400088530286 0x9440780e300db) (w 0x41b187f70e9a 0x228c22b40a192e6 0xfac336888711ee 0x94407806d07a6))) (q (q (w 0xf8c12588770e9a 0x41b180a10162 0xc9a012c0170fee 0x17f40ab8553131a) (w 0x26340b087288143 0x1b42fb83fd044e 0x17f4016800110a6 0x28440780510ede)) (q (w 0x1d340a680f280db 0x9444485fd00da 0x1e1200bc0170fee 0x27f2012c8e700be) (w 0x27b4205857b0dde 0x1ed41a286f50046 0x8ac1de886113f2 0x54c2c287290992)))))) (q (q (q (q (q (w 0x12243ce80e9110e 0xb4260801702ae 0x3dc4434023908a 0x50c3b784d300bf) (w 0x22240008853025a 0x18540a283e480db 0x203c152806d0202 0x211444088890046)) (q (w 0xb4434380448167 0x16144a68a870dfa 0xaa420f88870c2a 0x8a400b80b30816) (w 0x203c152806d005a 0x211444088890046 0x10ec0a0805e808b 0x5c422802d05be))) (q (q (w 0x442988f31112 0x1dbc063804480bf 0x5c011880f00be 0x20ba011c8891102) (w 0x1e741628aff13de 0x512022c421029a 0x53442288530296 0x5c02286a10842)) (q (w 0x24443406d8002 0x17c036876e8167 0x8c3a68045101e 0x22fa011c881002e) (w 0x11603d80d5022e 0x1140458405131d 0x4a409584710a86 0xf2022c0c70286)))) (q (q (q (w 0x107400583770b66 0x4ac04280450552 0x31c2288303007e 0x8c01680010286) (w 0x2bc2df403d802e 0x221c2c285a5055a 0x5cc278838113ae 0x24c038807300ea)) (q (w 0xef4048891b04c2 0x130443b882d009a 0x19fc45188f70452 0x1b8431a86810c9e) (w 0xb40988a570d06 0x105c061403f854a 0x110c0d440458bea 0x263202fc47308f2))) (q (q (w 0x59c238806d8e56 0x1144438b1910c2 0x1dbc01f872902aa 0x2204422874d007a) (w 0x5c011808d101e 0x1dc01a4071805a 0xd3405b81970096 0x168c2d286990c36)) (q (w 0xe5405580ad09f2 0xaa41fd85df0b7e 0x221c2c280710816 0xfc3948155008a) (w 0x295c33f86851146 0xa9401e876f0262 0x214c43b882d0e9a 0x203c4408845005a))))) (q (q (q (q (w 0x400b8023011a 0x22ac0f88434806b 0x52429d81cd0be2 0x4dc107898d000e) (w 0x1bd4215821d07be 0x22b44438b1910c2 0x53421086a1008a 0x2344078035020a)) (q (w 0x220400b802d0046 0x1ca413480b2800f 0x50c0aa880f0ede 0xb4000885302ae) (w 0x1d4291839c8047 0x11e42de83b5063e 0x103420788a30c86 0x78c38187070816))) (q (q (w 0xb441758b0d1176 0x239c285876f0006 0xc9c2a982fb085e 0x150400b882d0c26) (w 0xac42c284b90696 0xb41f588870b42 0x8c003800110a6 0x2224422874d10da)) (q (w 0x1034207817c8007 0x193c21e894d06e6 0x1a0445b88a30be6 0x1904233867d0cfe) (w 0xc4078227026a 0x221c2c282b10b42 0x150443b882d07d6 0x442988f3000e)))) (q (q (q (w 0x222443680230972 0x2114016804d0e9a 0x91401b40038e52 0x2a407c8234806b) (w 0x54c563838d07aa 0x384399838f09b2 0xb401383e50e56 0x8c00380030792)) (q (w 0x134a01bc8451112 0x145c51f403d8262 0xcd416888b70766 0x113c37180810de6) (w 0x102c154894d0016 0xf43b780c7006e 0xfac44385850562 0x8c000885311e6))) (q (q (w 0xf24422874d1112 0x1c0018035101e 0x2a5c1504003802e 0x1ed41db81ef03ee) (w 0xe8423c89ef001e 0x184c17d80e90aa6 0x3e003801702ae 0x1a8c089857106c1)) (q (w 0x192c05888f70e7e 0x155410480e30c9a 0x7ec4308515097e 0x10bc22f83ad074e) (w 0x214c19385530552 0xbec422802d0002 0x55c00b80070c26 0x221c15888f3001e)))))))) (q (q (q (q (q (q (w 0x13400088530012 0x3e422802d0e52 0x78c15a82dd0369 0x2a5c0b6818d0476) (w 0x102c206840f0dea 0x228c127894d10c2 0x19fc27888b711ee 0x4d432084670cfa)) (q (w 0x1ca4007880f044e 0x1c2a0802d105a 0x1684158858511e6 0x214c4228009110e) (w 0x2a62007c8890002 0xb4407087330092 0x93c32687030bba 0x10bc4308175097e))) (q (q (w 0x23cc013847101da 0x1dbc26e80c70b42 0x203c1e482b1007a 0x222400b8007006a) (w 0x21140168009110e 0x3c0aa800110a6 0x149a011c74d0006 0x78c075834f035e)) (q (w 0x49c34388b7147e 0x1bf437982d105f2 0xe5422786e30102 0x8c20582a9129a) (w 0x203c01e876f018e 0x16840078155006a 0x2444385850562 0x222447980030936)))) (q (q (q (w 0x5c422800110a6 0xe3a680070a82 0x1932004c0a1000d 0x1ad2007c78b0c86) (w 0x2184036846f078a 0x1d3415285fd001e 0xb41138845009a 0xc2328009101e)) (q (w 0x211425c8023800e 0x3c43184027805a 0xeec0cc8949056a 0x193c2e1836b037a) (w 0x5cc19c88a30d22 0x7b433f868102ea 0x213c2ba859f09b2 0x25640f1823f0626))) (q (q (w 0x14bc1ec82d10bce 0xe5422683bf0d5e 0x20b402882a90ede 0x1c2fe854110ee) (w 0x214c1a582a5002e 0x89c422804d0972 0x244078135005a 0x1614205874d0006)) (q (w 0x21b4013841f110e 0x26340b040278002 0xd60aa85fd07fa 0xc01380378e52) (w 0x81c4304027800e 0xb40118465097e 0x9c0018007108a 0x130c540884e8047))))) (q (q (q (q (w 0x2c7c1688205095a 0xb422683bf0d5e 0x4c415285fd108a 0x5c01386390ede) (w 0xc004880f000e 0xaa401140098e9a 0x1c00180370012 0x941df84708007)) (q (w 0x2184063834111ce 0xa9c134800f0ede 0xfac21086a1110e 0x1340a6800110a6) (w 0x203c0168227108a 0x5c003800302a2 0x21b425c88890013 0xf7a007c845005a))) (q (q (w 0x14107821d0292 0x1a840a6810506ea 0x3440a988fc800b 0x4dc22e4023818e) (w 0x5c2d580050046 0x1c1e480010006 0x8e0078729000b 0x239c04080650275)) (q (w 0x17bc506876f018e 0x8c012c40b084a 0x214c00787290792 0xfac44382a70b0a) (w 0x5444078001029a 0x222400b80070006 0x35c1df8646801f 0x544350802908e2)))) (q (q (q (w 0xc0a683eb002e 0x1ca4134876f000e 0x5341f5888710a6 0xc0a8880f0002) (w 0x5c444802d000e 0x2407689748047 0x239c222800f108a 0x221c42982690ede)) (q (w 0x203c000814d07d6 0x5c003800302a2 0x263948889005a 0xc00484210045) (w 0xf2401280050013 0x161442988890012 0x5341f58887054e 0xc0a8880f0002))) (q (q (w 0x11ca002c017000e 0x296c4c640098bfa 0x1400385fd0012 0xc2108003029a) (w 0x221c244880e8007 0x1e09a801c800b 0x1cb2004c36710c9 0x2022007c77304fe)) (q (w 0x26ec40240179376 0x240445b85b88047 0x10ec49887a6804b 0x11e420e825a804f) (w 0xde0b48002805b 0x21a01fc9bb0005 0x226434d85bd086e 0x18b445b86fd0a8a)))))) (q (q (q (q (q (w 0x161432482650cbe 0x1162d085190496 0xe9400082490652 0x16453d40498006) (w 0x12e0a180e901c6 0xec40858107166d 0x10ec17489870172 0x7a4024804b0eba)) (q (w 0xd2c158858515aa 0xc1d280010492 0x2b417183648093 0x78432486cd0156) (w 0x163c2d0801f008a 0x6741a582b10b0a 0x145c599875c803f 0x9ac42e82d10172))) (q (q (w 0x163c45089010f4a 0x3841e0805c808b 0x50c486800b14f6 0xd1445383e08097) (w 0x17e4486804b0746 0x102c456404b889a 0x15a428b85bf0bce 0x19c43648ab910ba)) (q (w 0x12c3ae80b904d6 0x1bcc3958013089a 0x7a42fc8165008a 0x12400c8023003e) (w 0x16142c780170652 0xd2c01d86ff0562 0xe9400082491002 0xdc01f87e50006)))) (q (q (q (w 0x7e4dd880c8033 0x2054469809f0eb9 0x8e001859b02d2 0x1bcc32f899b0449) (w 0x102c37a80cb004a 0x1c14363858500ce 0x18c2012c5a1136e 0x16fc32c810705ca)) (q (w 0x67c2b7861b1336 0x2ac05688a30332 0x943818a050db2 0x10ec4db87050d8e) (w 0x8c1cd88150eba 0x2b540f485190b42 0x163c00b83290b36 0x7c1d280010492))) (q (q (w 0x161401d86ff1002 0x26ec00181690562 0x66001801f0032 0x2b54391800710e1) (w 0x6c3b48143084e 0x8e01d88670fe2 0x174c07e83670eb1 0x8c1a585b7061e)) (q (w 0x3c1c880088047 0x1fea004c01b15aa 0x26011800915aa 0x18c131810b0039) (w 0x179c02b867e801f 0x1c8c1d18641114e 0x24343bd81a90026 0x21c42fc816508a2))))) (q (q (q (w 0x6c3b48143001e 0x3e152803b0fe2 0x240445b843106b5 0x258433e84fb09f2) (w 0xb542d0822914ae 0x11da00ec8b505ba 0x50c37281a9005a 0x3a402a89e88047)) (q (w 0x7409a871701c6 0xa9407e839f0286 0xb4c2b940258652 0xae4206810b010e) (w 0x15a428d851d0b7e 0x1b3437e8ab910ba 0x99405580ad0176 0x92c0ce81b903ca))) (q (w 0x42016c585054a 0xf2c20589030432 0x8c3bd8473076a 0x17340a18451121a) (w 0x19fc45185f90076 0x8c6830dc2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1761333),(1,2031669),(2,16644014144),(3,314474552821352054828417916945),(4,41375913076872536333959602485871312925),(5,113810125062279),(6,5192910949640875522083311016607930),(7,2776769478531779167159903508175829275112710173),(8,29324220282925169969252876899613553330080734216233),(9,14631420108),(10,100609676443681),(11,16710983744),(12,1080949676771287069),(13,3210026233041367851037),(14,95044101707482679754932803071383678834948802334760992),(15,136905304703040),(16,14765039668),(18,16625997392119088345239036806948430378978393792541),(19,348481215044152320099613197147797424103478),(20,1117025209410625669),(21,14765449268),(22,93546884623889502896665515690567891648997279161196573),(23,9150629922614207111184),(24,314473646274736963220765335593),(25,75260244465991381575761973),(26,140204377514129),(27,1015861),(28,12953509928),(29,2040039),(30,38388006850631809420746781),(31,1581109),(32,15436669071),(35,77077913371533558714646569),(39,1581108),(40,140204377514143),(41,9195020328),(44,9195003944),(45,9731907624),(46,648593671881523241),(47,1153061707104649361),(48,125909048443095),(51,1416267480067650672121834985191979179359674388),(52,17248739464),(53,1139536064412196919),(62,140203907580119),(63,596749970605233053198351302801),(65,314474553079777626238512078879),(68,136904567087156),(74,11363757328498583478292),(75,7674566190327676371077),(76,16711868456),(78,9445854494003337920553),(81,1040457422702567571),(82,16711868563),(83,116010960257179),(94,9445881521098123239623),(98,10671546500),(101,12282159236),(102,136353871487108),(108,968374534258720808),(110,83022322901044),(111,87421241925765),(122,9408623198495705374772),(125,1491011),(126,38388006967746290789048373),(129,10738507816),(132,2576175538829464527169595507990557),(140,9445818460806795747517),(141,111225344864159681416273961),(156,11806479219254303629329),(158,136354877857879),(167,1117010915222429736),(169,136349240926345),(172,4888573283318027548572236979077265),(174,17047003262),(175,314474553079768619039928582175),(177,15385147569556574478396),(178,140204444614875),(180,2039932),(191,95118829191208),(193,90718635196456),(194,125905154768936),(196,1031422182813835316),(199,1026915284114505769),(208,38387896246749454301323311),(210,96718751551107552250159121),(212,14631444625),(213,127005875298344),(214,1040437629077045423),(217,1035923583015108649),(219,38388006967746293205286953),(221,108202919607636519910301769),(224,70428415319082655842304150),(225,128104984256552),(226,128102298976296),(227,792724804889280552),(229,66497856856305024539598900),(231,1302673),(232,9408924972111030304974),(234,140753663393937),(243,940931148534693700615275003949),(244,139654687866944),(255,100059853537332),(256,13503584176538181550119),(257,17614197995915266153719024705901805612),(261,140204713058519),(262,6287839163020111044943508718927876),(265,1153061707037933728),(267,96718677764131257546252317),(271,89464348029149190027550728),(286,106115557081140),(291,16711901399),(292,1753174),(294,125351036977204),(297,309519165776071225399040090143),(298,12282388532),(299,12550823988),(300,12013690932),(304,111225344855152481691770897),(307,314474553079768606944965091376),(310,103366039732276),(311,12617924660),(312,11946721332),(313,1139536064412303415),(314,12617809972),(316,1396149973036613654),(317,140202699604172),(320,1040456872879644882),(326,420610109544294033325885302574594197520437),(327,11806208975237504294929),(328,1724914395572043824),(329,11007057972),(332,1153061708514320544),(333,16980582629),(337,38085258954455229361668140),(340,16644808910),(343,140200551833772),(345,262462633392378466706752110620),(347,314468808837270880602240155676),(350,14765138053),(351,97864924012605),(352,126456051982423),(355,5152281742740121750094793346826382),(363,274853519207739438184538759212),(371,2576175540341064555076347834392593),(374,38388006967746293205286972),(375,15302025348),(377,9445881516150052454560),(378,1153061707843297487),(379,132505782591692),(382,1286280),(383,37782916774043986040168465),(384,9445881522745175892020),(386,1148555357825917087),(388,5152281742740121736583994464714894),(389,2535605767862373051751216791896108),(392,108505778346419773397311553),(395,314473646569839811512922243104),(397,230484381442216198711414741526715674851204344075051026),(400,17114833137),(401,38387453524891682856165414),(404,67),(407,107598678045244540498288645),(408,138554573168781),(409,37783101282035263670394928),(410,126458200121478),(413,57733181580107307199561768),(419,16980574295),(425,38459999285576523493662150523259323026316749774865),(427,16712081637),(428,87971601768488),(429,945894393560867997995703713862),(430,1153061707843231934),(433,136353804632183),(435,16711983144),(438,1121528264047493161),(447,136905305653289),(449,136354408882380),(451,1416267480067610104824027446399264823448043566),(452,11843381700307326525471),(453,132506789404712),(460,13577312604388730724400),(461,1080992019110461481),(463,3691789775305025165071558646399017),(464,140752254001312),(466,16710942784),(468,4868228962203493682039162933682204),(487,107599010140684363212816420),(492,9445881516150320717996),(494,14765047940),(497,157),(505,14430027923),(510,140753663271072),(522,8376927352196233098610075601387524),(531,10738606120),(532,16980517023),(534,279805581928377254618731978783),(536,2576128491667288936085707345477676),(537,8214655695967844510660144619077663),(540,12282232977),(543,15302287492),(553,140203169374423),(556,17114521759),(557,77076658808251026444042385),(566,103363018915880),(574,108203546837467422882455593),(576,96720817640513391863169065),(578,107599010100150317097590829),(580,2072769),(581,14020097521898996146268),(584,1062975421308510260),(592,105565398417460),(614,38388006967746293205090369),(615,96718677764131257546350633),(616,314474553079768621790184005663),(617,38388006850631809420754975),(620,1117020816129425449),(626,569488085552399661013181997104),(629,12617965620),(630,12282265652),(631,14020088509751603486811),(634,103669226418631032005124134),(635,11946795060),(638,130307430326404),(644,131952066830448),(648,108202661339699891323461673),(650,1135037413527748797),(656,1116979574845399063),(668,1148554259790749748),(685,11437373174605322534943),(688,1396180210076278806),(690,104465886666804),(702,16710697012),(707,111225787599531549271793705),(725,122059750613137),(738,314474552304843223513463783446),(740,139650258878516),(742,131956831232041),(744,126035128867289459990233148),(765,14161313844),(769,1148555906574942260),(771,14020088513049668231213),(779,1085494519158644788),(782,1080969473349263401),(787,14362878038),(789,1116968033194614833),(791,309519165960660268822827368477),(793,3318031),(794,3481873),(795,172884213875445638383925584918761343156265),(797,14020088509751603241019),(799,3547423),(800,11806479192864413949969),(802,11843372707404340568124),(809,1035947775090065607),(813,1819512527466643500),(821,9408974517204690960591),(827,3318105),(828,1761404),(835,3547457),(836,2576175535806817837663254319800352),(843,119860794368072),(848,1605789),(849,3383639),(851,564558692109422070631152033820),(852,3514711),(855,140203907473598),(857,314474553190408538990240464925),(861,3416421),(862,7727890247903576009709022910128169),(874,38388006967746293204910118),(880,3481969),(882,140752186507423),(886,8892402622299001897102),(890,15369732229),(908,1135012671898640540),(917,1876173),(920,1867923),(952,2109551357672841570808838131785745),(960,111225344864161882050388047),(962,136354073264332),(963,9798992004),(966,1153061706366836799),(969,1071984270166999175),(973,14905446623357811671084),(975,314473646385417427662821318697),(980,14093884498193834369086),(982,111225861386506744732450857),(991,15369691269),(996,2064508),(1000,1148554259388358860),(1002,127008023134343),(1003,1761485),(1007,1135037413527888044),(1020,131953677172766),(1023,14020088513050473963580),(1034,1499295),(1041,140204713050340),(1051,131948911771664),(1063,2109551357672841624852033526038545),(1084,125358352932996),(1085,14020097521898996146236),(1094,125358957019342),(1098,14093884498194169839678),(1100,14093884491596093415511),(1104,3383607),(1105,3416445),(1110,2056412),(1111,140754468831452),(1114,314474553079777614144354091049),(1115,3383679),(1121,10671538312),(1122,108203214782563847118823494),(1124,15532901661179784798246),(1125,17114833084),(1135,2535603293493525574025291447631910),(1139,136354408792223),(1141,1802455),(1142,1720477),(1150,10537320584),(1152,3383655),(1158,140754602819743),(1161,314474553079777614144353992736),(1162,13208332683068834390054),(1164,3121509),(1190,14020097521899197399100),(1196,9445818464106941382829),(1199,309521886338974364513270726688),(1201,114852565098911132782436397),(1204,3547447),(1215,11437373174605322436639),(1216,136350113390724),(1222,140204377366732),(1223,136354073288849),(1224,1148548761762881695),(1228,125908712800453),(1231,96718234826099057001496593),(1235,309519165813126853029454643217),(1236,1761476),(1238,14093884498192089227295),(1245,2040001),(1252,9150584977888808198276),(1254,16712007873),(1268,87421308928054),(1282,886400735498763035596462563366),(1283,15906603213),(1302,136905304817776),(1310,314474552120375782775898505247),(1312,9297978754048064987190),(1313,9298194926832661831741),(1316,108203546837467422882717769),(1317,1117024664284897353),(1323,11806425149670160670752),(1326,1117018059497611305),(1333,15237582609869884022815),(1336,12281511966),(1353,11843278096073809510408),(1355,1085497268072390820),(1363,314474553190408538990576066592),(1370,1761373),(1382,7674638256168252850309),(1385,2072825),(1386,2089209),(1389,2072772),(1396,17114800321),(1407,1310855),(1411,100617260753055),(1418,1126026915805282482),(1420,4612194980714980483113),(1439,2040049),(1443,1761439),(1447,219),(1450,1761437),(1451,14899929286),(1453,14899929223),(1461,2072791)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2742598 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1a042c283bd06a5 0x11da011c67f1146 0x17c0d4841d04f6 0x1902022c5f902aa) (w 0x11438b80238046 0xb43fd87ef02ca 0xa94007834b004a 0x8a42728b190652)) (q (w 0x242e6803b0582 0x64001803b006e 0x1902004c0010492 0xd9c34b871d0022) (w 0x1d8c2fc8165121a 0xcc00d88491076 0x1fac01b858501fa 0xc01d8009107a))) (q (q (w 0x9241948019054a 0x57c43840098002 0x216440a8ad50ed2 0xa94001803b06ce) (w 0x109a007c0010492 0xb9c390801b82aa 0x133440a87670876 0xc2c46240258b1e)) (q (w 0x240424287ff0c76 0x1b7436d86bb1146 0x1cb411682610666 0x219423d84f30036) (w 0xca41b38ad5004a 0x12d41a5858f0b0a 0x9241528003001e 0xd9c41d400f8002)))) (q (q (q (w 0xa94001800f0066 0xf440a8768801f 0xa9401d8ad510e2 0x103c2188386804b) (w 0xb60338095081a 0x1eb408d83970635 0x1b841ad8a051132 0x1bcc37d8901116e)) (q (w 0xb4055810b129a 0xa3400e82d505ba 0x16141528519116a 0x761a5858f0452) (w 0x10e2011c2a50045 0x2b54011872d02aa 0xd2c272801d06fe 0x92419480250b1e))) (q (q (w 0xc01d85cd0002 0x3e01b800f0452 0x2b54424803d14e1 0xc0048037001e) (w 0x41248019054a 0x1c01e88368013 0xc43982a5145a 0x41248009006e)) (q (w 0xf43fc40078032 0x1c3fa82a5145a 0x641248009006e 0x1d42003c0030002) (w 0xd9c56a8745099a 0x1d0c1a5803b0e8e 0x1cec01d87470002 0xdc3a08003007e))))) (q (q (q (q (w 0x133a000c0070e96 0x4448680130f1a 0x1cbc2fc81650e56 0x1ce41d482530ea2) (w 0x161439e803b0e8e 0x4353873b054e 0x1c3a58037007e 0x205439740098006)) (q (w 0x2b543a888b505be 0x1d1c3a5873b054e 0xdc01f80090076 0x600180070002) (w 0x2002003c35901c5 0xf8c00040099376 0x3e4dd875c8003 0x1abc2978959055d))) (q (q (w 0x6617787868023 0x60018b3f0001 0x50c0638b070381 0x122440140038076) (w 0xf1417b401d90aa 0xd7400880468047 0x17f40e884c3077e 0x1b941fe82f28023)) (q (w 0x200a012c5fd0286 0x84c009402d8c4e 0xce2fe829907fa 0xc2201bc1550792) (w 0xfcc3c3403f80fe 0x1722022c7d506a2 0x40444047819e 0x12e24889808093)))) (q (q (q (w 0x19e4124829b068d 0x62407a40558f92 0x39202bc57f060a 0x1e1c02981c70086) (w 0x95c166834503d6 0x9c41f1829307c2 0x1542db82750bf6 0x40278001030a)) (q (w 0x14e28c80308087 0x1e1c05180451331 0x1efc4d483d10faa 0x1ca401f876e808b) (w 0x1a2409681350262 0x194c02088810556 0xfd425c80530e9a 0x3344368b55169e))) (q (q (w 0x102c02288450706 0x9dc47587d70f7e 0x92402a85a10ba6 0xfb201fc80f0086) (w 0xf3421788e70a42 0x53421083df08e2 0x20409a87288083 0xcd420586ed0d12)) (q (w 0x50c473800b08e2 0x1d34155803d0ede 0xc427a85170082 0x1684436834b033a) (w 0x211416d83e70b1a 0xc65a78013077e 0x108437a879307b9 0x13c454b404188fe)))))) (q (q (q (q (q (w 0x89c42782ff02da 0x12a022c2ab026a 0x56403f83090a9a 0x102c02287290102) (w 0x50c473847708e2 0x1d34155803d0ede 0x14b430b84c30082 0x174c13b803108fe)) (q (w 0xefc42282db00aa 0x43958b4f0026 0x384248805c8063 0x171417f80b109e2) (w 0xaac0478135044e 0xb1a022c00100aa 0x2040ac854d0096 0x11c420580450e52))) (q (q (w 0x50c473800b08ee 0x1d34155803d0ede 0x11fc29686170082 0xc425684b910da) (w 0x174c13b8055077e 0x21143958b4f0026 0x10841d040318002 0x1143944041829a)) (q (w 0xe8423b840b131e 0x1dbc0a188e70016 0x1043a682ab007a 0x1304029886d08fe) (w 0x211401886151102 0x1542d085d30b6e 0x203c3958b4f0026 0x13a018c043007e)))) (q (q (q (w 0x13c018403f8002 0x96458a40318002 0x49c3c385e5014e 0x264404080df08b6) (w 0xfc2020c0010a6a 0x1f5c3df87d1019a 0x1d32022c24907a2 0x263c2d58881042e)) (q (w 0x203c1478729006a 0xd60008b4f009e 0x196c1f684330235 0x13044b183490546) (w 0x4429a88810956 0x6740ca886d08fe 0x15ac2b882510326 0x1b842ad897f0ac2))) (q (q (w 0x1a0c45086a31146 0x3ec01a867d0cfe 0x2e42c983e704ee 0xe54444898d05b2) (w 0x203c3958b4f0f0a 0x15443b8845009e 0x22b402b40118002 0xd6000842107be)) (q (w 0x130409c804d1525 0x73c394404b8452 0x211402a819d0096 0x144440804f101e) (w 0x1cac3c280350e9a 0x1b5a02bc001169e 0x46c03c82010c66 0x65431a86e10122))))) (q (q (q (q (w 0x4d402586830336 0x130409c83bd009a 0xcc404b404d8452 0x243402089810922) (w 0x134394898f0102 0x2c02b886d08fe 0x22041ca80350e9a 0x1440a188e70f0a)) (q (w 0x443b78b4f0e56 0x21144078889008a 0x1542db804f0086 0x1e6a008c0010062) (w 0xc613c827d032a 0x1dba01ac001008d 0xa7c02a84d3102a 0x203c00a888909d6))) (q (q (w 0x14e401a8853009e 0x4600080110fee 0x2943c3404186ae 0x1efc123806116b6) (w 0xe7a022c0110492 0x18743b840479482 0xf43b685090e4e 0x15f41f1874b0556)) (q (w 0xec0ce85cd00a6 0x10c18780450022 0x10416d80550b42 0x374062404d8002) (w 0x1da40a180e301d2 0xf8c3a38a43007a 0xec02a85b7009a 0x13600080450022)))) (q (q (q (w 0x1dca027c0010af9 0x12c216872d039e 0xf8c51687510556 0x674008805515aa) (w 0x10c0228011009e 0x21c2025c04d0082 0x4401d804b15aa 0x3744f4404b809a)) (q (w 0xe7c0a180e301d2 0x2b541f187fb1482 0x1542db80410fea 0xec02587f10086) (w 0x42025c0010022 0x73c30e40098012 0x7a40418637001e 0x7c00b805515aa))) (q (q (w 0x4400483a50696 0x3ec00880431376 0x7fc02580450082 0x4402480010096) (w 0x46000826c8013 0x9ba00bc00104e1 0x412a40418002 0x11600082568087)) (q (w 0x13aa024c00109d9 0x411e404b8002 0x14600084f6809b 0x180a029c0010601) (w 0x42b240558002 0x17600085c880af 0xada02fc0010565 0x425040618002))))))) (q (q (q (q (q (q (w 0x19600085fa80c7 0x82033c00101b9 0x40c140218002 0x56000801480db) (w 0x5fa015c0010055 0x40e240718002 0x1d6000846c80e7 0x36203bc0010901)) (q (w 0x412640798002 0x1fe00081fe80f7 0x2112000c0010395 0x26ec436404f809e) (w 0x53c0714083900e 0x267a042c14d05fa 0x1c640d94087826a 0x22e2e980348113))) (q (q (w 0x18a036c06d002d 0x1e4036878701a6 0x67419140798086 0x1b541108060811b) (w 0x1684259819d0f3e 0x162427986bd10f6 0x102030c5830a32 0x2d3c140404d809a)) (q (w 0x1a047c00907a2 0x2cfc43040078286 0x2a9a048c00910be 0x24e1558131156a) (w 0x2d1c042876f0e9a 0xbf4049874a812b 0x2cfc2cd876d00e6 0x2d1c0488583012a)))) (q (q (q (w 0xc3c03c87f68127 0x2cfc01a87f4812f 0x19e42e98093012e 0xaac09886888127) (w 0x23c3a6840b10da 0x25e59f8b5511d6 0x2cfc04b8b470edd 0x220204bc0930cf2)) (q (w 0x24049809706fe 0x174c01a87f6812f 0xec59f836c806b 0x24c04b8035013f) (w 0x203a01ac2490012 0xd401f880d167e 0x1e603c87e4806b 0xf2034c07300d1))) (q (q (w 0x8427e40938556 0x182420f8adb115e 0x24c3e440978012 0x1c3a6876f012e) (w 0xd401f880f07c6 0x1fdc03588448143 0x29614f80408147 0x2bfc07180670031)) (q (w 0x19e004814301d2 0x63a053c03f0e75 0x454000801103e2 0xe243fb40018012) (w 0x1ca401582df051e 0x107c21481d50ede 0x4601f880f0c12 0x15bc33b832f07ed))))) (q (q (q (q (w 0x79c2ad820d0062 0x19f437986b912d2 0x26b453580b90e16 0x160c2d080350b16) (w 0xa42018c2db0122 0x43158895053e 0x11c42bf88fd085e 0x23b44c088790f0e)) (q (w 0x203c01484210d42 0x243988143007e 0x230c15e89808053 0x1ca44a681530816) (w 0xc5c38181351146 0x203c15585a1112a 0x20456640a9807e 0x85411380190e52))) (q (q (w 0x102c15486b30016 0x8c054842f08e2 0x50c39880290e9a 0x162c5a780310ede) (w 0x443e4858310ee 0xb6c04880350142 0x1fdc004803f101e 0x1dbc01e874c8017)) (q (w 0x203c03383e3014a 0x2c00cc043007e 0x28401a80110f92 0xfc407400b967e) (w 0x1db4049874a8023 0xc600588808053 0x5a41f180670051 0xa6018800b006a)))) (q (q (q (w 0x15c14380890081 0x7a01ac0430076 0x2e018800b0052 0x7e00585190119) (w 0x9ca014cb6b0fd9 0xa43e48b6b0012 0x23c43640298f92 0x292c04a801f0063)) (q (w 0x1504430804f0b06 0xa412480090016 0x22c12440298fee 0x7c42c40298052) (w 0x99a01ec0090fde 0x2c114801f1486 0x166c1cd8068803f 0xec00585410b32))) (q (q (w 0xa600480290492 0x15e07181030199 0x7601486790039 0x42026c1ad0099) (w 0x1ea034c0290132 0x1e0410140818012 0x17c044c6db081e 0x13bc480848b0c0e)) (q (w 0x1af417188df0daa 0x6740db847d0342 0x163404185190f3e 0x202440787e50076) (w 0x13cc2c180fb0b42 0x17e0058081097a 0x240424586070111 0x18435e86d509de)))))) (q (q (q (q (q (w 0x6740db847d0342 0x160c2d085190f3e 0x18600584bd09e6 0x1a402f89bb0021) (w 0x1e202fc01d0052 0xe6014803904ee 0xa42a0837f101d 0x1a600480390016)) (q (w 0x102c1e880211391 0x6dc35e842f0916 0x13cc2c185890a32 0xa4040800b0072) (w 0x7402f80691376 0x740268082803b 0xa402f804300d2 0x42bf88ec803b))) (q (q (w 0x74014802c8003 0x42408684d0803b 0xf2010c01d0016 0xec42c800b096e) (w 0x26a014c00910c2 0x1bc0aa81a900b6 0x69408f82150e42 0x10ec09880b9147a)) (q (w 0x1c3a287670556 0x1a1c00e83e3169e 0x5a43d4870b0c7e 0xb6c430803b10b2) (w 0x1fbc01480090016 0x2b4c05140298012 0xb6004801d07ce 0x2c1888a49009d)))) (q (q (q (w 0xb43e48029003a 0x290c0af87688073 0x2c01d83e3000e 0x1fda01ec7c9003a) (w 0x1dbc3a681310212 0x74005800707c6 0x13601687c90052 0xa402680390079)) (q (w 0x246443d402d805a 0x5b4256829f079e 0x19419c859b0082 0x108447683e50afe) (w 0xf9c05140398016 0x201ec009003a 0xaac3a68421029a 0xf43e48267053e))) (q (q (w 0xb411480290fee 0x11c3f8403d8016 0x1f2401c801f00ce 0x12f401e803b15a6) (w 0x7e014800b005a 0x163e48ad30009 0xbb2014c01f0021 0x74005843b0042)) (q (w 0x84003800e8043 0x1ec1d28039014e 0x7c0148009000a 0x12010c01f00fe) (w 0x1844034005803e 0x742c588051012 0x14010801f01f6 0x1600480290076))))) (q (q (q (q (w 0x2c2a0839b1399 0xa4002803b0042 0x9c0db40058012 0xec30887f102d2) (w 0x143fb87e50fde 0x74005801f0042 0x107c01580058012 0x6400e401f8f92)) (q (w 0x17200cc01f000a 0x10c2e9806d0196 0xc2cd4021800a 0xe00c80050086) (w 0x295c34088c90091 0xa1c0c9804b053e 0x10c25b891305a2 0x7c010800b0452))) (q (q (w 0x257a013c005002a 0xe401a8a4305a2 0xc3c01085a10b6e 0x13cc2c18005002a) (w 0x6401d802710b2 0x16004801f0016 0x6dc21d8003001d 0x7c00c801d00f6)) (q (w 0x2400580050042 0x2e4dd80188007 0x140058003100d 0x2182001c0190076) (w 0x25c44040058012 0x208c444400b8f92 0x243e4800b0a82 0x1d421f400b8006)))) (q (q (q (w 0x2f2007c0090082 0x2d5c02a801308d6 0x114c22487d711d6 0x2224429808500ae) (w 0x56001849b061e 0x14540fb87df140d 0x10bc1f640198012 0x1b2c23783cd0d52)) (q (w 0x14bc0dd82a9111a 0x17f424d813d0a2e 0x21141a580231112 0x5a00ec0030012) (w 0x155400681c3008a 0x17f4011801d0a9e 0x245a788890936 0xbc48a400d8006))) (q (q (w 0x19fc3628319010e 0x3444084d502c6 0x6405c82d90262 0x1c00782ab0ede) (w 0x211425883e30e9a 0x16dc002847b0936 0x243fb80150016 0x1b40658062800f)) (q (w 0x1e003830f0086 0x3a005c8530062 0x17f401185e90232 0x365a7838b0a56) (w 0x1ac39489a7110d 0x3c525829f0036 0x1540068881108a 0x2224430830f07c6)))))))) (q (q (q (q (q (w 0xf9c003886d0fee 0x2e00180090016 0x32c02c833b00e9 0xa2c14382af00e2) (w 0x10c444886d0356 0x1e00180070016 0x1942cc846b07bd 0xc003815d01d2)) (q (w 0x2c039859a8017 0x1e0038ad5000e 0x1c005c03f1025 0x1c008400d8006) (w 0x1c56a8812801f 0x32003c003001e 0x1e003800f15d2 0x2cfc44440018002))) (q (q (w 0x166426c400d8006 0x104400982f50cd6 0x924105807d083a 0x3e00480070bfa) (w 0x19f40b881770829 0x1d341558313109e 0x12fc11380b905b2 0x1ca43b7812d029a)) (q (w 0x21843fb8363110e 0xc84011803310ee 0x2d3c56a8037004a 0x3c004800707ce) (w 0x122006c04f001a 0xca007c00302ba 0x8c01583d908c6 0x17f40218b4f00a2)))) (q (q (q (w 0x2a006c00d001e 0x2b54008400b8006 0x272005c00d0016 0x1c004803b0bf2) (w 0xc00588851102 0x12dc01d88588017 0x240038a5d097a 0x1dc15f8644801b)) (q (w 0x2403587f68027 0x222200ac7c916d6 0x4c431740038006 0x11643a6840b0ede) (w 0xc4298b5511d6 0x13c00a800509e6 0x87a001c0070016 0xe6416982d706d2))) (q (q (w 0xc5428885870a96 0x19fc32686c50dba 0xce414f85d1002f 0x1084350814d0002) (w 0x1c2798229001a 0xaac0b180168003 0x8a400680010e9a 0x143fb800709e6)) (q (w 0x13c00580150006 0x17d402988ca8003 0x4c43040038f92 0x2c006800f0006) (w 0x2400380010086 0x241bf80068003 0x44000800b0a82 0x38009013e))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h60 h64 h74 h76 h92 h100 h106 h112 h122 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2742598 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4067 u100 100),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1142 21),(R u101 Z2311 101),(R u112 Z3300 112)⟩,⟨⟨Z335,(R Z4162 u60 60),Z335,Z335⟩,(R Z1366 u28 28),Z2541,Z3616⟩,⟨(R Z669 u69 69),Z1597,Z2776,Z3881⟩,⟨Z921,(R u37 Z1915 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3987⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4089,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1195,(R u112 (R u106 Z2368 106) 112),Z3325⟩,⟨Z429,Z1504,Z2618,Z3684⟩,⟨Z753,Z1648,Z2815,Z3910⟩,⟨Z954,(R u101 Z1986 101),(R u57 Z3106 57),(R Z4011 u60 60)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4109 u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1226,(R u112 Z2409 112),Z3470⟩,⟨(R u76 Z541 76),Z1540,Z2666,Z3783⟩,⟨(R u76 Z809 76),(R u106 Z1755 106),Z2859,(R Z3949 u100 100)⟩,⟨Z1025,(R u112 Z2046 112),(R Z3182 u64 64),Z4030⟩⟩,⟨⟨⟨Z284,(R Z4145 u60 60),Z284,Z284⟩,(R Z1309 u28 28),(R u112 Z2464 112),Z3564⟩,⟨(R (R u76 (R Z613 u74 74) 76) u108 108),Z1565,(R u37 (R u21 Z2710 21) 37),Z3829⟩,⟨(R u21 (R u1 Z847 1) 21),(R u44 Z1820 44),(R u57 Z2918 57),Z3968⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R (R u106 (R Z2167 u74 74) 106) u108 108) u122 122),(R Z3236 u64 64),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4073,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1166 85),Z2325,(R u112 Z3304 112)⟩,⟨⟨Z346,(R Z4166 u60 60),Z346,Z346⟩,(R (R Z1390 u92 92) u123 123),Z2565,Z3620⟩,⟨Z681,Z1601,Z2793,Z3885⟩,⟨Z927,(R u101 Z1934 101),(R u57 Z3010 57),Z3992⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4095,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1200,(R u106 Z2372 106),Z3333⟩,⟨(R Z455 u74 74),Z1515,(R Z2644 u123 123),Z3722⟩,⟨Z773,Z1659,Z2832,(R Z3915 u60 60)⟩,⟨Z970,(R u101 Z1996 101),(R u57 Z3118 57),Z4015⟩⟩,⟨⟨⟨Z141,(R Z4113 u100 100),Z141,Z141⟩,Z1235,(R u112 Z2414 112),Z3501⟩,⟨(R u76 Z545 76),Z1547,Z2678,Z3789⟩,⟨(R u76 Z814 76),Z1765,(R Z2884 u64 64),Z3956⟩,⟨(R Z1037 u92 92),(R u112 Z2057 112),(R Z3205 u122 122),Z4034⟩⟩,⟨⟨⟨Z291,Z4149,Z291,Z291⟩,(R Z1314 u28 28),(R u112 Z2475 112),Z3570⟩,⟨(R (R (R u76 (R Z617 u74 74) 76) u92 92) u108 108),Z1572,(R u101 (R u85 Z2736 85) 101),Z3835⟩,⟨(R u85 (R u65 Z873 65) 85),(R u44 Z1836 44),(R u57 Z2923 57),Z3974⟩,⟨(R u85 Z1103 85),(R u44 Z2175 44),(R Z3259 u123 123),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4077,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1170 85),(R u112 (R u106 Z2356 106) 112),(R u112 Z3309 112)⟩,⟨Z378,(R u21 Z1449 21),Z2586,Z3654⟩,⟨(R Z720 u74 74),Z1608,Z2802,Z3898⟩,⟨Z933,(R u101 Z1939 101),(R u57 Z3014 57),Z3998⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4099,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1216,Z2394,Z3347⟩,⟨Z512,Z1519,Z2650,Z3752⟩,⟨Z780,(R u37 (R u1 Z1678 1) 37),Z2841,Z3941⟩,⟨Z983,(R u101 Z2000 101),(R u121 Z3143 121),Z4019⟩⟩,⟨⟨⟨Z173,Z4129,Z173,Z173⟩,(R u57 Z1248 57),(R u112 Z2418 112),Z3512⟩,⟨Z550,Z1553,Z2688,Z3816⟩,⟨(R u112 Z819 112),Z1808,Z2907,Z3960⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 (R u106 Z2093 106) 121),(R Z3210 u122 122),(R Z4038 u100 100)⟩⟩,⟨⟨⟨Z305,Z4153,Z305,Z305⟩,(R (R (R Z1338 u74 74) u92 92) u122 122),(R u112 (R Z2483 u108 108) 112),Z3577⟩,⟨Z622,Z1585,Z2753,Z3868⟩,⟨Z896,(R u101 Z1891 101),(R u57 Z2928 57),Z3979⟩,⟨(R u85 Z1108 85),(R (R Z2219 u108 108) u123 123),Z3291,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4083,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1189,(R u106 Z2362 106),Z3318⟩,⟨Z403,(R u85 Z1487 85),(R Z2592 u122 122),Z3665⟩,⟨Z725,(R Z1630 u64 64),Z2811,Z3903⟩,⟨Z943,(R u37 Z1961 37),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123),Z4004⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4104 u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1221,Z2400,Z3412⟩,⟨Z531,Z1532,Z2657,Z3775⟩,⟨(R u76 Z804 76),Z1712,Z2852,Z3945⟩,⟨(R Z1011 u28 28),Z2023,Z3178,Z4024⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4141,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u121 Z1271 121),Z2427,Z3521⟩,⟨Z558,Z1559,(R Z2697 u100 100),Z3825⟩,⟨(R u112 Z823 112),(R Z1813 u100 100),Z2911,Z3964⟩,⟨(R u85 Z1065 85),(R u121 Z2106 121),(R Z3232 u64 64),Z4044⟩⟩,⟨⟨⟨(R Z326 u5 5),(R Z4157 u60 60),(R Z326 u5 5),(R Z326 u5 5)⟩,(R Z1362 u28 28),(R u112 (R Z2487 u108 108) 112),Z3596⟩,⟨Z656,Z1591,Z2767,Z3876⟩,⟨Z901,(R u101 (R Z1904 u69 69) 101),(R u121 Z2941 121),Z3983⟩,⟨(R u85 Z1112 85),(R u37 Z2278 37),(R u112 Z3296 112),Z4063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4069,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1144 21),(R u101 Z2317 101),Z3301⟩,⟨⟨Z336,Z4163,Z336,Z336⟩,Z1367,Z2560,Z3617⟩,⟨(R Z670 u69 69),Z1598,Z2790,Z3882⟩,⟨Z923,Z1931,(R u57 Z2951 57),Z3988⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4090,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1196,(R u112 Z2369 112),Z3327⟩,⟨(R u65 Z446 65),Z1507,Z2619,Z3716⟩,⟨Z756,(R Z1655 u92 92),Z2823,Z3911⟩,⟨Z956,(R u101 Z1987 101),(R u57 Z3111 57),(R Z4012 u60 60)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4110 u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1227,(R u112 Z2411 112),Z3488⟩,⟨(R u76 Z542 76),Z1543,Z2674,Z3784⟩,⟨(R u112 (R u76 Z810 76) 112),(R u106 Z1756 106),Z2863,Z3951⟩,⟨Z1028,Z2047,Z3183,(R Z4031 u60 60)⟩⟩,⟨⟨⟨Z285,Z4146,Z285,Z285⟩,(R Z1310 u28 28),(R u112 Z2465 112),Z3566⟩,⟨(R (R (R u76 (R Z614 u74 74) 76) u92 92) u108 108),Z1566,(R u37 (R u21 Z2716 21) 37),Z3830⟩,⟨(R u21 (R u1 Z849 1) 21),Z1822,(R u57 Z2919 57),(R Z3969 u100 100)⟩,⟨Z1076,(R (R u106 (R Z2168 u74 74) 106) u122 122),Z3237,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4074,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1167 85),Z2329,(R u112 Z3306 112)⟩,⟨⟨(R Z349 u69 69),Z4167,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R Z1391 u92 92) u123 123),Z2567,Z3639⟩,⟨Z684,Z1603,Z2794,Z3886⟩,⟨Z929,(R u101 Z1936 101),(R u57 Z3011 57),(R Z3993 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4096,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1201,(R u106 Z2373 106),Z3337⟩,⟨Z465,Z1516,(R Z2646 u123 123),Z3724⟩,⟨Z775,(R u37 (R u1 Z1666 1) 37),Z2837,Z3916⟩,⟨Z971,(R u101 Z1997 101),(R u121 Z3132 121),Z4016⟩⟩,⟨⟨⟨Z151,Z4125,Z151,Z151⟩,(R u57 Z1239 57),(R u112 Z2415 112),Z3508⟩,⟨(R u76 Z546 76),Z1548,Z2680,Z3791⟩,⟨(R u76 Z815 76),Z1773,(R Z2885 u64 64),Z3957⟩,⟨(R Z1039 u92 92),(R Z2060 u100 100),(R Z3206 u122 122),Z4035⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4150,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1319,(R u112 Z2477 112),Z3572⟩,⟨Z618,Z1580,(R u101 (R u85 Z2742 85) 101),Z3854⟩,⟨(R u85 (R u65 Z875 65) 85),Z1841,(R u57 Z2925 57),Z3976⟩,⟨(R u85 Z1104 85),Z2183,(R Z3260 u123 123),(R Z4053 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4078,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1171 85),(R u112 Z2358 112),(R u112 Z3310 112)⟩,⟨Z379,Z1470,(R Z2588 u122 122),Z3656⟩,⟨(R Z722 u74 74),(R Z1627 u28 28),Z2803,Z3900⟩,⟨Z936,(R u101 Z1941 101),(R u57 Z3015 57),Z4001⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4100,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1217,Z2395,Z3388⟩,⟨Z525,Z1521,Z2651,Z3756⟩,⟨Z785,(R u101 (R u65 Z1692 65) 101),Z2842,Z3942⟩,⟨Z985,Z2009,(R u121 Z3144 121),Z4020⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4130 u60 60),(R u76 Z175 76),(R u76 Z175 76)⟩,(R u57 Z1251 57),Z2420,Z3515⟩,⟨Z554,Z1554,Z2691,Z3820⟩,⟨(R u76 Z820 76),Z1809,Z2908,Z3961⟩,⟨(R u85 Z1060 85),(R u121 (R u106 Z2096 106) 121),Z3211,Z4040⟩⟩,⟨⟨⟨Z308,Z4154,Z308,Z308⟩,(R (R Z1339 u74 74) u122 122),(R u112 (R Z2484 u108 108) 112),Z3578⟩,⟨Z645,Z1586,Z2764,Z3873⟩,⟨Z897,(R u101 Z1894 101),(R u57 Z2929 57),Z3980⟩,⟨(R u85 Z1109 85),(R (R Z2220 u108 108) u123 123),Z3292,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4084,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1190,Z2365,Z3321⟩,⟨Z404,(R u85 Z1493 85),Z2594,Z3668⟩,⟨Z747,(R (R Z1631 u28 28) u64 64),Z2812,Z3904⟩,⟨Z944,(R u37 Z1972 37),(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123),Z4008⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4106 u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1222,Z2401,Z3427⟩,⟨Z532,Z1533,Z2659,Z3776⟩,⟨Z805,Z1724,Z2855,Z3946⟩,⟨(R Z1013 u28 28),Z2024,(R Z3179 u64 64),Z4026⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4142,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u121 Z1274 121),Z2428,Z3524⟩,⟨Z564,Z1560,(R Z2698 u100 100),Z3826⟩,⟨Z830,(R Z1814 u100 100),(R u57 Z2914 57),Z3965⟩,⟨(R u85 Z1066 85),(R u106 Z2148 106),(R Z3233 u64 64),Z4045⟩⟩,⟨⟨⟨Z331,Z4158,Z331,Z331⟩,(R Z1363 u28 28),(R u57 Z2490 57),Z3598⟩,⟨(R Z665 u69 69),Z1592,Z2768,Z3877⟩,⟨Z903,(R u37 Z1908 37),(R u121 Z2942 121),Z3984⟩,⟨(R u21 Z1130 21),Z2299,Z3297,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4071,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1156 85),(R u101 Z2320 101),(R u112 Z3302 112)⟩,⟨⟨Z343,Z4164,Z343,Z343⟩,Z1384,Z2562,Z3618⟩,⟨Z671,Z1599,Z2791,Z3883⟩,⟨Z924,(R u101 Z1932 101),(R u57 Z2953 57),Z3990⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4092,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1197,(R u112 Z2370 112),Z3328⟩,⟨(R u65 Z447 65),Z1512,(R Z2641 u123 123),Z3719⟩,⟨Z768,(R Z1657 u92 92),Z2824,Z3913⟩,⟨Z957,(R u101 Z1988 101),(R u57 Z3112 57),Z4013⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4111 u60 60) u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1228,(R u112 Z2412 112),Z3491⟩,⟨(R u76 Z543 76),Z1544,Z2675,Z3786⟩,⟨(R u112 Z812 112),(R u106 Z1758 106),(R Z2880 u64 64),Z3953⟩,⟨Z1031,(R u112 Z2051 112),(R Z3184 u64 64),Z4032⟩⟩,⟨⟨⟨Z287,Z4147,Z287,Z287⟩,(R Z1311 u28 28),(R u112 Z2469 112),Z3568⟩,⟨(R (R (R u76 (R Z615 u74 74) 76) u92 92) u108 108),Z1569,(R u37 (R u21 Z2719 21) 37),Z3832⟩,⟨(R u85 (R u65 Z862 65) 85),Z1831,(R u57 Z2920 57),Z3971⟩,⟨(R u21 Z1078 21),(R (R (R u106 (R Z2169 u74 74) 106) u108 108) u122 122),Z3241,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4075,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1168 85),Z2339,(R u112 Z3307 112)⟩,⟨(R Z352 u69 69),(R (R Z1392 u92 92) u123 123),Z2579,Z3652⟩,⟨Z687,Z1605,Z2796,Z3896⟩,⟨Z930,(R u101 Z1937 101),(R u57 Z3012 57),(R Z3994 u100 100)⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z4097 u60 60),(R Z87 u74 74),(R Z87 u74 74)⟩,Z1202,(R u106 Z2374 106),Z3339⟩,⟨Z476,Z1517,Z2647,Z3730⟩,⟨Z777,(R u37 (R u1 Z1672 1) 37),Z2838,Z3917⟩,⟨Z980,(R u101 Z1998 101),(R u121 Z3137 121),Z4017⟩⟩,⟨⟨⟨Z160,Z4126,Z160,Z160⟩,(R u57 Z1242 57),(R u112 Z2416 112),Z3509⟩,⟨(R u76 Z547 76),Z1550,Z2682,Z3792⟩,⟨(R u112 (R u76 Z816 76) 112),Z1774,Z2900,(R Z3958 u60 60)⟩,⟨(R Z1040 u92 92),Z2064,(R Z3207 u122 122),Z4036⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z4151 u60 60),(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R Z1336 u92 92) u122 122),(R u112 Z2481 112),Z3574⟩,⟨Z619,Z1583,(R u101 (R u85 Z2745 85) 101),Z3861⟩,⟨Z883,(R u37 (R Z1888 u5 5) 37),(R u57 Z2926 57),Z3977⟩,⟨(R u85 Z1106 85),Z2196,(R Z3262 u123 123),Z4055⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4079 u100 100),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1182,(R u112 Z2359 112),Z3312⟩,⟨Z400,(R u85 Z1475 85),(R Z2589 u122 122),Z3660⟩,⟨(R Z723 u74 74),(R (R Z1628 u28 28) u64 64),Z2804,Z3901⟩,⟨Z941,Z1958,(R (R (R Z3099 u108 108) u122 122) u123 123),Z4002⟩⟩,⟨⟨⟨Z113,Z4101,Z113,Z113⟩,Z1218,Z2398,Z3395⟩,⟨Z528,Z1527,Z2653,Z3763⟩,⟨Z791,(R u101 (R u65 Z1698 65) 101),Z2849,Z3943⟩,⟨Z989,Z2011,(R u121 Z3150 121),Z4021⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4131,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u121 Z1265 121),Z2424,Z3517⟩,⟨Z555,Z1557,(R Z2694 u100 100),Z3823⟩,⟨(R u112 (R u76 Z821 76) 112),Z1810,Z2909,Z3962⟩,⟨(R u85 Z1061 85),(R u121 (R u106 Z2100 106) 121),Z3225,Z4042⟩⟩,⟨⟨⟨Z309,Z4155,Z309,Z309⟩,(R (R (R Z1340 u74 74) u92 92) u122 122),(R u112 Z2485 112),Z3579⟩,⟨Z647,Z1588,Z2765,Z3874⟩,⟨Z898,(R u101 Z1895 101),(R u121 Z2939 121),Z3981⟩,⟨(R u85 Z1110 85),(R (R Z2221 u108 108) u123 123),(R u112 Z3293 112),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4087,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1191,(R u112 (R u106 Z2366 106) 112),Z3322⟩,⟨Z405,Z1496,Z2615,Z3670⟩,⟨Z748,(R (R Z1632 u28 28) u64 64),Z2813,(R Z3906 u100 100)⟩,⟨Z945,Z1983,(R (R (R Z3104 u92 92) u108 108) u122 122),Z4009⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4107 u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1223,Z2402,Z3465⟩,⟨(R Z534 u12 12),Z1537,Z2660,Z3778⟩,⟨(R u112 Z807 112),Z1728,Z2856,Z3947⟩,⟨(R Z1014 u28 28),Z2030,(R Z3180 u64 64),Z4027⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4143,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u121 Z1277 121),Z2434,Z3525⟩,⟨(R u76 Z596 76),Z1562,(R Z2699 u100 100),Z3827⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1815 u100 100),(R u57 Z2915 57),Z3966⟩,⟨(R u85 Z1068 85),(R (R (R u106 Z2164 106) u108 108) u122 122),(R Z3234 u64 64),Z4046⟩⟩,⟨⟨⟨Z333,Z4159,Z333,Z333⟩,(R Z1364 u28 28),Z2511,Z3614⟩,⟨(R Z666 u69 69),Z1595,Z2770,Z3879⟩,⟨Z906,(R u37 Z1911 37),(R u121 Z2943 121),Z3985⟩,⟨(R u21 Z1131 21),(R u101 Z2304 101),(R u112 Z3298 112),Z4065⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4072,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1157 85),(R u101 Z2322 101),Z3303⟩,⟨⟨Z344,(R Z4165 u60 60),Z344,Z344⟩,(R (R Z1389 u92 92) u123 123),Z2563,Z3619⟩,⟨Z678,Z1600,Z2792,Z3884⟩,⟨Z925,(R u101 Z1933 101),(R u57 Z2955 57),Z3991⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4094,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1199,(R u112 Z2371 112),Z3331⟩,⟨(R u65 Z450 65),Z1513,(R Z2642 u123 123),Z3721⟩,⟨Z772,(R Z1658 u92 92),Z2829,Z3914⟩,⟨Z967,(R u101 Z1995 101),(R u57 Z3117 57),Z4014⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4112 u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1229,(R u112 Z2413 112),Z3495⟩,⟨(R u76 Z544 76),Z1545,Z2677,Z3787⟩,⟨(R u112 Z813 112),(R Z1761 u100 100),(R Z2881 u64 64),Z3954⟩,⟨(R Z1036 u92 92),(R u112 Z2052 112),Z3193,Z4033⟩⟩,⟨⟨⟨Z288,Z4148,Z288,Z288⟩,(R Z1312 u28 28),(R u112 Z2471 112),Z3569⟩,⟨(R (R (R u76 Z616 76) u92 92) u108 108),Z1571,(R u37 (R u21 Z2720 21) 37),Z3833⟩,⟨(R u85 (R u65 Z868 65) 85),(R u44 Z1833 44),(R u57 Z2922 57),Z3973⟩,⟨(R u21 Z1080 21),Z2170,(R Z3258 u123 123),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4076 u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1169 85),Z2349,Z3308⟩,⟨Z353,(R Z1393 u123 123),Z2583,Z3653⟩,⟨(R Z719 u74 74),Z1606,Z2797,Z3897⟩,⟨Z932,(R u101 Z1938 101),(R u57 Z3013 57),Z3997⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4098 u60 60),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1215,Z2382,Z3341⟩,⟨(R (R Z481 u12 12) u42 42),Z1518,Z2648,Z3735⟩,⟨Z779,(R u37 (R u1 Z1677 1) 37),Z2840,Z3940⟩,⟨Z982,(R u101 Z1999 101),(R u121 Z3138 121),Z4018⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4128,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u57 Z1245 57),(R u112 Z2417 112),Z3510⟩,⟨(R u76 Z548 76),Z1551,Z2684,Z3810⟩,⟨(R u112 Z818 112),Z1775,Z2906,Z3959⟩,⟨(R u21 Z1044 21),(R u57 Z2080 57),(R Z3209 u122 122),Z4037⟩⟩,⟨⟨⟨Z300,Z4152,Z300,Z300⟩,(R (R (R Z1337 u74 74) u92 92) u122 122),(R u112 (R Z2482 u108 108) 112),Z3575⟩,⟨Z621,Z1584,(R u101 (R u85 Z2746 85) 101),Z3866⟩,⟨Z894,(R u101 Z1889 101),(R u57 Z2927 57),(R Z3978 u60 60)⟩,⟨(R u85 Z1107 85),(R (R Z2217 u108 108) u123 123),(R Z3263 u123 123),Z4057⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4080 u100 100),Z35,Z35⟩,Z1187,(R u106 Z2361 106),Z3317⟩,⟨Z401,(R u85 Z1481 85),(R Z2591 u122 122),Z3663⟩,⟨Z724,(R (R Z1629 u28 28) u64 64),Z2806,Z3902⟩,⟨Z942,(R u37 Z1960 37),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4003⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4102,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1219,Z2399,Z3408⟩,⟨Z530,Z1529,Z2654,Z3773⟩,⟨(R (R Z799 u12 12) u48 48),(R u101 (R u65 Z1703 65) 101),Z2850,Z3944⟩,⟨Z990,Z2017,Z3158,(R Z4022 u100 100)⟩⟩,⟨⟨⟨Z179,Z4132,Z179,Z179⟩,(R u121 Z1268 121),Z2425,Z3519⟩,⟨Z557,Z1558,(R Z2696 u100 100),Z3824⟩,⟨(R u112 (R u76 Z822 76) 112),Z1811,Z2910,Z3963⟩,⟨(R u85 Z1062 85),(R u121 Z2102 121),Z3228,Z4043⟩⟩,⟨⟨⟨Z317,(R Z4156 u60 60),Z317,Z317⟩,Z1341,(R u112 (R Z2486 u108 108) 112),Z3591⟩,⟨Z648,Z1589,Z2766,Z3875⟩,⟨Z899,(R u101 Z1896 101),(R u121 Z2940 121),Z3982⟩,⟨(R u85 Z1111 85),(R (R (R u44 (R (R Z2249 u12 12) u42 42) 44) u48 48) u60 60),Z3295,(R Z4062 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4088,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1193,(R u112 (R u106 Z2367 106) 112),Z3323⟩,⟨(R u1 Z408 1),Z1500,Z2616,Z3675⟩,⟨Z749,Z1647,Z2814,Z3908⟩,⟨Z946,(R u101 Z1985 101),Z3105,Z4010⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4108 u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1224,(R Z2406 u48 48),Z3467⟩,⟨(R u76 Z539 76),Z1538,Z2663,Z3780⟩,⟨(R u76 Z808 76),(R Z1734 u42 42),Z2858,Z3948⟩,⟨(R Z1015 u28 28),(R u112 Z2045 112),(R Z3181 u64 64),Z4029⟩⟩,⟨⟨⟨Z262,Z4144,Z262,Z262⟩,Z1288,(R u112 Z2463 112),Z3563⟩,⟨(R (R u76 (R Z612 u74 74) 76) u92 92),Z1563,Z2700,Z3828⟩,⟨(R u21 (R u1 Z842 1) 21),Z1819,(R u57 Z2916 57),Z3967⟩,⟨(R u85 Z1069 85),(R (R (R u106 (R Z2166 u74 74) 106) u108 108) u122 122),(R Z3235 u64 64),(R Z4047 u60 60)⟩⟩,⟨⟨⟨Z334,Z4161,Z334,Z334⟩,(R Z1365 u28 28),(R u121 Z2516 121),Z3615⟩,⟨(R Z668 u69 69),Z1596,Z2771,Z3880⟩,⟨Z920,(R u37 Z1913 37),(R u121 Z2944 121),Z3986⟩,⟨(R u21 Z1133 21),(R u101 Z2310 101),Z3299,Z4066⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
