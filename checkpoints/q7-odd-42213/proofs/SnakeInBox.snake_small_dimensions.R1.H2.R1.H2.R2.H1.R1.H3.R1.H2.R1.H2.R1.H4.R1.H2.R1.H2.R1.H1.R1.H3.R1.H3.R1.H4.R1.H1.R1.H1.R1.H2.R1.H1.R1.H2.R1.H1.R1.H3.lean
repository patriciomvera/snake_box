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
private def s2740116 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1335363) (lf 57349) (lf 57349)) (lf 7315365933) (lf 7449731143) (lf 679987)) (node (node (lf 927837190414786694) (lf 15772155968) (lf 927837190414786694) (lf 927837190414786694)) (lf 12282388627) (lf 1810525) (lf 1153061709118423230)) (node (lf 121508719730843) (lf 139101174472877) (lf 107598678076773038304034852) (lf 3277119)) (node (lf 8412490009117514285188) (lf 141300197630113) (lf 68726792429613) (lf 3441023))) (node (node (node (lf 2483101701) (lf 16912769148) (lf 2483101701) (lf 2483101701)) (lf 11879702695) (lf 12396576851988690042896) (lf 974951)) (node (node (lf 945853788618670227) (lf 16913031292) (lf 945853788618670227) (lf 945853788618670227)) (lf 11437260579116744491030) (lf 14832738461) (lf 3227907)) (node (lf 1318945) (lf 35738356146207) (lf 128108608413863) (lf 3277139)) (node (lf 127004935774343) (lf 55530505183301) (lf 69826572574799) (lf 131951059927056))) (node (node (node (lf 10134560903) (lf 100067638165556) (lf 10134560903) (lf 10134560903)) (lf 26941055115281) (lf 14832787653) (lf 17114833147)) (node (node (lf 14429708439) (lf 138552827412566) (lf 14429708439) (lf 14429708439)) (lf 16845873339) (lf 14967038111) (lf 3293467)) (node (lf 10805813393) (lf 140200686117047) (lf 62129454227529) (lf 3178861)) (node (lf 97318121824393) (lf 1035941177349128326) (lf 140203773255855) (lf 10469859356))) (node (node (node (lf 95117487743109) (lf 12214403126) (lf 95117487743109) (lf 95117487743109)) (lf 132504104607913) (lf 122060220711062) (lf 1153060609606910140)) (node (node (lf 32437673631771) (lf 17046683755) (lf 32437673631771) (lf 32437673631771)) (lf 68723839311917) (lf 17248788641) (lf 3244331)) (node (lf 29140078370853) (lf 9371806279240076607646) (lf 1925227) (lf 3408249)) (node (lf 1433773) (lf 6241755205) (lf 9445818464107210014928) (lf 126454441230366)))) (node (node (node (node (lf 1106053) (lf 14362001443) (lf 1106053) (lf 1106053)) (lf 12684992677) (lf 16040730831) (lf 2056371)) (node (node (lf 82209907429036952849055752) (lf 589891) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11363464594523139899412) (lf 1810651) (lf 17249067261)) (node (lf 990895282853224588) (lf 139100905906333) (lf 1062977070778040484) (lf 3473729)) (node (lf 56628003282983) (lf 1153027620231053472) (lf 132507057823917) (lf 9663963152))) (node (node (node (lf 9463472261) (lf 100066832859176) (lf 9463472261) (lf 9463472261)) (lf 11745419407) (lf 16174948557) (lf 8523800663)) (node (node (lf 1237015) (lf 15301640264) (lf 1237015) (lf 1237015)) (lf 11437512784544503480342) (lf 52232909938719) (lf 3326211)) (node (lf 35736342732817) (lf 69823216705591) (lf 1044962122311188646) (lf 3211615)) (node (lf 6715398561535624495238) (lf 15369543813) (lf 110620845065368920025317422) (lf 10469269532))) (node (node (node (lf 11208417415) (lf 12080185396) (lf 11208417415) (lf 11208417415)) (lf 62126769446953) (lf 14765670596) (lf 17114816699)) (node (node (lf 118208171532435) (lf 15772450916) (lf 118208171532435) (lf 118208171532435)) (lf 16845856923) (lf 140202699612375) (lf 3227941)) (node (lf 1581217) (lf 105015911309471) (lf 57731139051561) (lf 3211631)) (node (lf 128104984289417) (lf 1679555) (lf 62129856946225) (lf 139648446742556))) (node (node (node (lf 918828891648401540) (lf 12214689846) (lf 918828891648401540) (lf 918828891648401540)) (lf 8855301943827497320616) (lf 6376104027) (lf 2089087)) (node (node (lf 102815008792731) (lf 139654889193596) (lf 102815008792731) (lf 102815008792731)) (lf 68723570810909) (lf 1153043565163184288) (lf 3375413)) (node (lf 55528894275589) (lf 1441187619047702576) (lf 1007723) (lf 3506553)) (node (lf 1433763) (lf 14027432133) (lf 9445818464106941382832) (lf 138549069316126)))) (node (node (node (node (lf 1204359) (lf 15436374118) (lf 1204359) (lf 1204359)) (lf 15906349229) (lf 13893165199) (lf 137454121795762)) (node (node (lf 7674638256168252850312) (lf 15301640259) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11363716799950764670996) (lf 14832853149) (lf 17249067201)) (node (lf 86441664369572614550798358) (lf 9298010295745849426076) (lf 1892455) (lf 3342663)) (node (lf 56628540137479) (lf 581699) (lf 139104127590605) (lf 100065222246416))) (node (node (node (lf 13221601413) (lf 11274879016) (lf 13221601413) (lf 13221601413)) (lf 16040452239) (lf 1728595) (lf 7986667575)) (node (node (lf 47832447049751) (lf 16107044936) (lf 47832447049751) (lf 47832447049751)) (lf 100617260679318) (lf 69825364418591) (lf 3383707)) (node (lf 10805829777) (lf 69823216672799) (lf 7047274597) (lf 3309923)) (node (lf 1384489) (lf 56629748359175) (lf 132507192058063) (lf 100066027552796))) (node (node (node (lf 40134925950983) (lf 12080472116) (lf 40134925950983) (lf 40134925950983)) (lf 106114751783057) (lf 6376054807) (lf 68726792364093)) (node (node (lf 7896026205551422750854) (lf 15435915366) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 68723839311931) (lf 122609976598687) (lf 3309863)) (node (lf 319523) (lf 140200551833775) (lf 132506789404901) (lf 3375473)) (node (lf 1044928033423917192) (lf 1794255) (lf 13577312605488242360368) (lf 98966650126366))) (node (node (node (lf 43432789811215) (lf 139650191573046) (lf 43432789811215) (lf 43432789811215)) (lf 3691421747) (lf 6376087579) (lf 14093884496544902529118)) (node (lf 981886983818403986) (lf 139101174472891) (lf 106993846205060452603936802) (lf 3522869)) (node (lf 125905692598437) (lf 1441187618913386528) (lf 2056427) (lf 3375485)) (node (lf 1925307) (lf 15906480325) (lf 958563) (lf 12080021539)))) (node (node (node (node (lf 1597587) (lf 1925283) (lf 1597587) (lf 1597587)) (lf 7449485359) (lf 8781650092566125265038) (lf 8389566565)) (node (node (lf 10403111059) (lf 1925315) (lf 10403111059) (lf 10403111059)) (lf 12148162724) (lf 16980353229) (lf 17248952513)) (node (lf 8191075032088930599054) (lf 69823350956091) (lf 108203214782563847118798886) (lf 3293515)) (node (lf 100617059377319) (lf 1630403) (lf 9298226494919463764140) (lf 117657408552976))) (node (node (node (lf 2617434119) (lf 15771959336) (lf 2617434119) (lf 2617434119)) (lf 62125695688745) (lf 1728659) (lf 8389615707)) (node (node (lf 12282159251) (lf 126458199326806) (lf 12282159251) (lf 12282159251)) (lf 4228358203) (lf 17114587355) (lf 3178773)) (node (lf 12953329823) (lf 106115691405471) (lf 62129454243881) (lf 3539301)) (node (lf 10920940888539839889416) (lf 118211393151111) (lf 132507191861423) (lf 10469572636))) (node (node (node (lf 9731907717) (lf 139650057355316) (lf 9731907717) (lf 9731907717)) (lf 132503030833321) (lf 122609976533143) (lf 14020088513050138345532)) (node (node (lf 1310870) (lf 139653412798566) (lf 1310870) (lf 1310870)) (lf 35738221977645) (lf 14967087265) (lf 3457321)) (node (lf 1368227) (lf 9371810785588751548590) (lf 131957033582820) (lf 3359091)) (node (lf 368675) (lf 1053962173398220994) (lf 132507057856689) (lf 13087522846))) (node (node (node (lf 113811198713999) (lf 117660629778496) (lf 113811198713999) (lf 113811198713999)) (lf 12282405043) (lf 14967070875) (lf 14093884494345342271550)) (node (lf 51129505521685) (lf 106115557138605) (lf 59930162274341) (lf 3522871)) (node (lf 125906229502117) (lf 141300197744817) (lf 62129722662957) (lf 3539325)) (node (lf 4094042157) (lf 1695823) (lf 974899) (lf 12885426211))))) (node (node (node (node (node (lf 155655) (lf 1597603) (lf 155655) (lf 155655)) (lf 11879686309) (lf 7449862223) (lf 111830139851395718072385586)) (node (node (lf 927837191354310790) (lf 131954281152576) (lf 927837191354310790) (lf 927837191354310790)) (lf 12550824083) (lf 68725718605853) (lf 1153061708313116862)) (node (lf 846764701413228684) (lf 103915996946589) (lf 130307766132933) (lf 3375425)) (node (lf 8412526040113556504708) (lf 869299194305052832) (lf 110016382146554406048989228) (lf 3539327))) (node (node (node (lf 4630585349) (lf 17046683683) (lf 4630585349) (lf 4630585349)) (lf 12819243183) (lf 16174948559) (lf 974935)) (node (node (lf 29139004465171) (lf 17046683715) (lf 29139004465171) (lf 29139004465171)) (lf 11437512784544503578662) (lf 16980353181) (lf 3252619)) (node (lf 18144022470673) (lf 69823350956079) (lf 131407143297191) (lf 3359063)) (node (lf 127005875364007) (lf 11953832472922519257092) (lf 69826572574767) (lf 138548129792016))) (node (node (node (lf 11208302727) (lf 105565196386356) (lf 11208302727) (lf 11208302727)) (lf 35737416605713) (lf 14765670596) (lf 16980599003)) (node (node (lf 12282159239) (lf 139652339056726) (lf 12282159239) (lf 12282159239)) (lf 12819325083) (lf 17114587343) (lf 3522847)) (node (lf 12953329821) (lf 106115691307167) (lf 62129454227497) (lf 3244397)) (node (lf 128104984289447) (lf 4899528713) (lf 8855513644349823500462) (lf 15771861020))) (node (node (node (lf 95118293082253) (lf 117659958689846) (lf 95118293082253) (lf 95118293082253)) (lf 132503030800529) (lf 712777) (lf 1153060609606779068)) (node (node (lf 50029859676187) (lf 17047576702) (lf 50029859676187) (lf 50029859676187)) (lf 68723839311901) (lf 140752388325584) (lf 3260715)) (node (lf 29139809902597) (lf 1581121) (lf 893035) (lf 3424633)) (node (lf 1417379) (lf 7315497029) (lf 9445818464107210014896) (lf 10604077086)))) (node (node (node (node (lf 1204357) (lf 14362632278) (lf 1204357) (lf 1204357)) (lf 11611185293) (lf 14027448463) (lf 1859795)) (node (node (lf 114908697059465) (lf 1597512) (lf 114908697059465) (lf 114908697059465)) (lf 11363716799950764785700) (lf 16980353243) (lf 141304359002305)) (node (lf 1302559) (lf 7084401006900703232156) (lf 1044961022799544484) (lf 3522881)) (node (lf 30239321546759) (lf 1153027620096835744) (lf 139104396091597) (lf 10939924496))) (node (node (node (lf 11074084997) (lf 105564391079976) (lf 11074084997) (lf 11074084997)) (lf 16040452263) (lf 14027432081) (lf 8523800631)) (node (node (lf 30238650327059) (lf 15435874376) (lf 30238650327059) (lf 30238650327059)) (lf 105015642841239) (lf 69825364451359) (lf 3350935)) (node (lf 1297054836638056464) (lf 69823216705567) (lf 1071983720075411622) (lf 3318163)) (node (lf 8486322024707362447522) (lf 1026932878448541828) (lf 110621361578709332567638062) (lf 10940022812))) (node (node (node (lf 13355901063) (lf 117659824472116) (lf 13355901063) (lf 13355901063)) (lf 62126769446929) (lf 1802436) (lf 16846119099)) (node (node (lf 118209782145171) (lf 131956697071716) (lf 118209782145171) (lf 118209782145171)) (lf 9224227824150620029082) (lf 122610245099679) (lf 3309861)) (node (lf 12953329809) (lf 140200551866551) (lf 7584161865) (lf 3244399)) (node (lf 792726454291169416) (lf 1794253) (lf 62129856913457) (lf 10603487262))) (node (node (node (lf 918828892453707908) (lf 15772074038) (lf 918828892453707908) (lf 918828892453707908)) (lf 8855234388183685070992) (lf 6241869907) (lf 69827243663455)) (node (lf 120407194837147) (lf 68723570745373) (lf 140752388227232) (lf 3391797)) (node (lf 88253503491431971867082756) (lf 1441187619047702560) (lf 1941739) (lf 3539321)) (node (lf 1532079) (lf 14832771277) (lf 9445818463007429755056) (lf 139648580960286)))) (node (node (node (node (lf 1335431) (lf 876579) (lf 1335431) (lf 1335431)) (lf 15906218125) (lf 16040845519) (lf 1024117)) (node (node (lf 7674638256168252833928) (lf 15435874371) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 103915996995749) (lf 1810637) (lf 17249050865)) (node (lf 86441664369572614550765582) (lf 1564735) (lf 61029942616103) (lf 3162443)) (node (lf 88858040197222780681601030) (lf 680003) (lf 139104127590573) (lf 9664225296))) (node (node (node (lf 13221798021) (lf 117659019165736) (lf 13221798021) (lf 13221798021)) (lf 8781505959783715618958) (lf 12470404365078690807826) (lf 206716105818216)) (node (node (lf 47832446984199) (lf 16912449608) (lf 47832446984199) (lf 47832446984199)) (lf 104465886920854) (lf 69825364353055) (lf 3293455)) (node (lf 12953329823) (lf 69823216607263) (lf 57731273498665) (lf 3391845)) (node (lf 26940786663461) (lf 56630687948871) (lf 132507192058031) (lf 105563585773596))) (node (node (node (lf 40134926016521) (lf 15772057652) (lf 40134926016521) (lf 40134926016521)) (lf 132504104607919) (lf 52232641470487) (lf 14020088513050675347548)) (node (node (lf 10805764233) (lf 15772467302) (lf 10805764233) (lf 10805764233)) (lf 33539064504349) (lf 140202699579551) (lf 3375401)) (node (lf 417827) (lf 140200551833759) (lf 128108608659625) (lf 3408241)) (node (lf 1044931881915957384) (lf 1925327) (lf 13577312604388730732592) (lf 100066161770526))) (node (node (node (lf 9961593105864873598982) (lf 12885450816) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 3959857203) (lf 14967087323) (lf 14093884496544902529086)) (node (lf 981886983952621714) (lf 103916399665309) (lf 15504023779) (lf 3359031)) (node (lf 99517145063557) (lf 106115691421873) (lf 1941613) (lf 3391869)) (node (lf 1053944579064430754) (lf 13758931085) (lf 958515) (lf 12080930868)))) (node (node (node (node (lf 873787397950718084) (lf 16107044899) (lf 873787397950718084) (lf 873787397950718084)) (lf 4228243495) (lf 1712209) (lf 8389566517)) (node (node (lf 12013723795) (lf 16107044931) (lf 12013723795) (lf 12013723795)) (lf 103366241173668) (lf 14832738461) (lf 1157564759124345024)) (node (lf 8191210140627843104918) (lf 35738356211759) (lf 108203214755541699262988326) (lf 3342667)) (node (lf 127005338443943) (lf 1728707) (lf 1957999) (lf 125353990062096))) (node (node (node (lf 4764917767) (lf 131952670539816) (lf 4764917767) (lf 4764917767)) (lf 35737416622097) (lf 14698602707) (lf 8389615675)) (node (node (lf 14429642899) (lf 14362173526) (lf 14429642899) (lf 14429642899)) (lf 94905178124558541550665754) (lf 14967070879) (lf 3293461)) (node (lf 10805813393) (lf 140200686117051) (lf 7047274569) (lf 3359079)) (node (lf 10920940892388331929608) (lf 127007486173319) (lf 140203773452495) (lf 117658213859356))) (node (node (node (lf 11342520453) (lf 105565330604086) (lf 11342520453) (lf 11342520453)) (lf 106114751766673) (lf 122060220809414) (lf 14020088509751603462204)) (node (node (lf 1228936) (lf 16108052592) (lf 1228936) (lf 1228936)) (lf 35738221977629) (lf 17248805025) (lf 3522857)) (node (lf 1466531) (lf 9371810785588751548574) (lf 128108541542568) (lf 3391859)) (node (lf 483373) (lf 1679437) (lf 132507057660081) (lf 10603790366))) (node (node (node (lf 113810124955783) (lf 125357211287616) (lf 113810124955783) (lf 113810124955783)) (lf 12550840499) (lf 14698569883) (lf 141304358756543)) (node (lf 33537319477261) (lf 106115557138589) (lf 107598678076773038304280644) (lf 3391803)) (node (lf 125905692565637) (lf 106115557105825) (lf 68727060930637) (lf 3359103)) (node (lf 7315267629) (lf 5436465223) (lf 1007715) (lf 12886237248))))) (node (node (node (node (node (lf 286739) (lf 589859) (lf 286739) (lf 286739)) (lf 12685025453) (lf 14027448519) (lf 2056419)) (node (node (lf 1187857) (lf 138551351017536) (lf 1187857) (lf 1187857)) (lf 6863008549520194945170) (lf 68725718491165) (lf 1148555359906676926)) (node (lf 990879889489084556) (lf 139100905971885) (lf 130307497435301) (lf 3408193)) (node (lf 1368103) (lf 1153027620231151792) (lf 139104396091621) (lf 85771570872336))) (node (node (node (lf 4630618117) (lf 17046986878) (lf 4630618117) (lf 4630618117)) (lf 16040468655) (lf 14027448465) (lf 974903)) (node (node (lf 29139004465157) (lf 17047249022) (lf 29139004465157) (lf 29139004465157)) (lf 11437512784544503578646) (lf 1826911) (lf 3260675)) (node (lf 35736342749213) (lf 69823350956063) (lf 1071984270166999238) (lf 3227993)) (node (lf 127005338427527) (lf 15369609413) (lf 69826438291535) (lf 139647641436176))) (node (node (node (lf 13355786375) (lf 12080144436) (lf 13355786375) (lf 13355786375)) (lf 62126769446957) (lf 1802450) (lf 16980598971)) (node (node (lf 14429642887) (lf 126459138850916) (lf 14429642887) (lf 14429642887)) (lf 16845889723) (lf 14966972575) (lf 3293473)) (node (lf 12953329809) (lf 140200686117039) (lf 7047258185) (lf 3260781)) (node (lf 97318121808009) (lf 12175328519692063703106) (lf 9372026984762365821102) (lf 131951865233436))) (node (node (node (lf 112710479126669) (lf 125356540198966) (lf 112710479126669) (lf 112710479126669)) (lf 132504104607889) (lf 23086153800) (lf 1139548160517701820)) (node (node (lf 10404369013426366930962) (lf 138554572243056) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 33538661785629) (lf 122060556337312) (lf 3309867)) (node (lf 55528894308389) (lf 35738356260913) (lf 909419) (lf 3449251)) (node (lf 1532077) (lf 7315628109) (lf 8892402629997261095088) (lf 15771877406)))) (node (node (node (node (lf 1335429) (lf 15301640227) (lf 1335429) (lf 1335429)) (lf 15906218149) (lf 14966972615) (lf 1859763)) (node (node (lf 6493974569610265067656) (lf 14362001475) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11363716799950764785684) (lf 14832853149) (lf 17249067249)) (node (lf 52229017165851) (lf 9298023808194401697964) (lf 1062975421309026468) (lf 3547567)) (node (lf 56628540153895) (lf 1597507) (lf 139104396091565) (lf 92368640737296))) (node (node (node (lf 13221568645) (lf 11274838056) (lf 13221568645) (lf 13221568645)) (lf 12819226767) (lf 16174948497) (lf 7986798679)) (node (node (lf 47832446984211) (lf 876616) (lf 47832446984211) (lf 47832446984211)) (lf 104465887019174) (lf 69825364418639) (lf 3482023)) (node (lf 10805829789) (lf 34638307647519) (lf 1908841) (lf 3514795)) (node (lf 8486285992611741450374) (lf 1630279) (lf 110621361574202983892762670) (lf 92369446043676))) (node (node (node (lf 13356032135) (lf 125356405981236) (lf 13356032135) (lf 13356032135)) (lf 106114751783081) (lf 1761367) (lf 9372081034554964132026)) (node (node (lf 118209782210711) (lf 138553766936676) (lf 118209782210711) (lf 118209782210711)) (lf 1548349) (lf 140202699612319) (lf 3211559)) (node (lf 1335331) (lf 140200551866527) (lf 7584161833) (lf 3285391)) (node (lf 1044931881915957412) (lf 1925325) (lf 13577312605488510992464) (lf 10940039198))) (node (node (node (lf 17043571204103) (lf 131953610063926) (lf 17043571204103) (lf 17043571204103)) (lf 8855301943827497320592) (lf 6376087635) (lf 69827243663423)) (node (lf 981871590655615122) (lf 106115557187765) (lf 140752254009504) (lf 3424565)) (node (lf 88255274378863047984037892) (lf 11806208975238779502624) (lf 1958123) (lf 3187075)) (node (lf 1925295) (lf 15906513101) (lf 974965) (lf 11274616867)))) (node (node (node (node (lf 1597575) (lf 1925155) (lf 1597575) (lf 1597575)) (lf 3288719399) (lf 14966972559) (lf 958565)) (node (node (lf 1204243) (lf 1925187) (lf 1204243) (lf 1204243)) (lf 103366241173668) (lf 2072797) (lf 141304224686273)) (node (lf 105014166282391) (lf 35738356244535) (lf 61029808136231) (lf 3195211)) (node (lf 88859811084653856798556166) (lf 811075) (lf 8855504637150434525356) (lf 13087408144))) (node (node (node (lf 882795696314450053) (lf 125355600674856) (lf 882795696314450053) (lf 882795696314450053)) (lf 1450033) (lf 1761491) (lf 2056315)) (node (node (lf 10256777031044682629126) (lf 17046683720) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 855784546461073558) (lf 12913148743045081579550) (lf 3457297)) (node (lf 1319071) (lf 96114251522628260181950494) (lf 7584161895) (lf 3424613)) (node (lf 22542605918217) (lf 98531217785703672605851654) (lf 140203907735759) (lf 10469531676))) (node (node (node (lf 9731907719) (lf 131953475846196) (lf 9731907719) (lf 9731907719)) (lf 132503030849681) (lf 52232641372183) (lf 14020088513050675347516)) (node (node (lf 10738647176) (lf 131956831289446) (lf 10738647176) (lf 10738647176)) (lf 68723570860085) (lf 140202699514015) (lf 3408169)) (node (lf 811043) (lf 140200551768223) (lf 132506789404841) (lf 3457393)) (node (lf 1044931881915941000) (lf 1794243) (lf 132507192107241) (lf 105563719991326))) (node (node (node (lf 96217938927759) (lf 13087801408) (lf 96217938927759) (lf 96217938927759)) (lf 3959873587) (lf 16846135515) (lf 14093884496544902398014)) (node (lf 1286173) (lf 139100906021045) (lf 1876069) (lf 3408183)) (node (lf 125906229469349) (lf 141300197744829) (lf 68727060930661) (lf 3416479)) (node (lf 1417261) (lf 15906611405) (lf 1007735) (lf 12214255651)))) (node (node (node (node (lf 1089541) (lf 16107462768) (lf 1089541) (lf 1089541)) (lf 7449468967) (lf 62127843418185) (lf 7852564533)) (node (node (lf 14161207443) (lf 16107724912) (lf 14161207443) (lf 14161207443)) (lf 12617949348) (lf 16980353181) (lf 3162371)) (node (lf 8191210140627843104910) (lf 35738356211743) (lf 108203214782563847118569510) (lf 3490125)) (node (lf 100616656707719) (lf 1859779) (lf 69826572574823) (lf 126453501706256))) (node (node (node (lf 4765048839) (lf 138549740404776) (lf 4765048839) (lf 4765048839)) (lf 62126769446959) (lf 14430134419) (lf 8523833435)) (node (node (lf 10671546503) (lf 15772336214) (lf 10671546503) (lf 10671546503)) (lf 12819341499) (lf 14967038159) (lf 3227927)) (node (lf 12953329821) (lf 106115691372719) (lf 7047274537) (lf 3424615)) (node (lf 10920940892388331913224) (lf 127008023044231) (lf 140203773452463) (lf 125354795368476))) (node (node (node (lf 11342585993) (lf 12214362166) (lf 11342585993) (lf 11342585993)) (lf 132504104607917) (lf 122060220809366) (lf 139104127525053)) (node (node (lf 10738647176) (lf 16912449643) (lf 10738647176) (lf 10738647176)) (lf 68723839311925) (lf 17248788689) (lf 3162411)) (node (lf 1859747) (lf 9371810785588751483038) (lf 131957033582760) (lf 3252619)) (node (lf 385059) (lf 6241787981) (lf 141303419314353) (lf 117658348077086))) (node (node (node (lf 113811198828687) (lf 126456722931776) (lf 113811198828687) (lf 113811198828687)) (lf 12148170899) (lf 16846119067) (lf 1153061709118554334)) (node (lf 51131384602653) (lf 139101174472885) (lf 107598678076773038304280612) (lf 3440955)) (node (lf 125906229436549) (lf 141300197728433) (lf 68727060930605) (lf 3383707)) (node (lf 4094009381) (lf 6376005711) (lf 1007667) (lf 548899))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1335368) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906250925) (lf 14966989007) (lf 2056403)) (node (node (lf 82208726765350394861289480) (lf 139650862661696) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 1482805) (lf 1567303803656044572) (lf 141304359002353)) (node (lf 990895282853224602) (lf 139100905971869) (lf 1062977070778040516) (lf 3440961)) (node (lf 30239724216359) (lf 1153027620231151776) (lf 132507057823949) (lf 86871082516496))) (node (node (node (lf 2483200005) (lf 98967321215016) (lf 2483200005) (lf 2483200005)) (lf 12819226791) (lf 132505178595473) (lf 8523800679)) (node (node (lf 1243008891726479364) (lf 14362001480) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 11437512780695877238806) (lf 69825364451415) (lf 3293443)) (node (lf 35736342749201) (lf 34638576148511) (lf 1071984270166999206) (lf 3178845)) (node (lf 127005875298439) (lf 13758931077) (lf 69826438291503) (lf 86871887822876))) (node (node (node (lf 13355835527) (lf 13087703092) (lf 13355835527) (lf 13355835527)) (lf 35737416572945) (lf 1720516) (lf 17114816731)) (node (node (lf 14429905047) (lf 15301697636) (lf 14429905047) (lf 14429905047)) (lf 12550824091) (lf 17114587295) (lf 3178789)) (node (lf 1319057) (lf 140200686117023) (lf 7047258153) (lf 3309933)) (node (lf 128104984289445) (lf 1695949) (lf 1974385) (lf 138548935098396))) (node (node (node (lf 112710479093893) (lf 126456051843126) (lf 112710479093893) (lf 112710479093893)) (lf 7084346957107568115856) (lf 1794139) (lf 1153060608667254972)) (node (node (lf 87421711769747) (lf 139654083887216) (lf 87421711769747) (lf 87421711769747)) (lf 68723570810925) (lf 140752388325536) (lf 3326251)) (node (lf 55528894341157) (lf 11806208975238779502624) (lf 876643) (lf 3473785)) (node (lf 1925293) (lf 100344827939109294114897932) (lf 9445818464107209818288) (lf 131951999451166)))) (node (node (node (node (lf 1597573) (lf 15435874339) (lf 1597573) (lf 1597573)) (lf 12684992653) (lf 16040714439) (lf 1728691)) (node (node (lf 7674638256168252850316) (lf 14362894422) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11363716796102272647188) (lf 16980353243) (lf 141304358904001)) (node (lf 86440483642843358226989070) (lf 9298023808194401632412) (lf 1062977070777794724) (lf 3342661)) (node (lf 56628540203047) (lf 565315) (lf 132507057627309) (lf 98965710602256))) (node (node (node (lf 11074117765) (lf 13087604776) (lf 11074117765) (lf 11074117765)) (lf 16040583343) (lf 1080978823360118928) (lf 7986798647)) (node (node (lf 30238650327047) (lf 1925192) (lf 30238650327047) (lf 30238650327047)) (lf 104465887019158) (lf 52232641437727) (lf 3547567)) (node (lf 10805829789) (lf 69823216672815) (lf 62129454243941) (lf 3228003)) (node (lf 8486322024707295297670) (lf 56630687899719) (lf 140203907735783) (lf 98966515908636))) (node (node (node (lf 1122313) (lf 126455917625396) (lf 1122313) (lf 1122313)) (lf 132503030849705) (lf 6376054855) (lf 2072701)) (node (node (lf 118209782145159) (lf 139653278580836) (lf 118209782145159) (lf 118209782145159)) (lf 35738222026805) (lf 140202699579599) (lf 3227943)) (node (lf 303139) (lf 105015642808479) (lf 7047028777) (lf 3342703)) (node (lf 8560081976655523119240) (lf 1695939) (lf 13577312605488510992432) (lf 92369580261406))) (node (node (node (lf 25840603766799) (lf 138550679928886) (lf 25840603766799) (lf 25840603766799)) (lf 1466419) (lf 8255168603) (lf 69826975227999)) (node (lf 981886983952629915) (lf 106115557187741) (lf 6913040483) (lf 3473717)) (node (lf 99517413531813) (lf 1441187619047604256) (lf 1925347) (lf 3219847)) (node (lf 1532067) (lf 14832738501) (lf 1007733) (lf 11275624488)))) (node (node (node (node (lf 1335443) (lf 1335403) (lf 1335443) (lf 1335443)) (lf 4228259887) (lf 16040714383) (lf 958517)) (node (node (lf 1543675923) (lf 1597547) (lf 1543675923) (lf 1543675923)) (lf 12617949362) (lf 1810589) (lf 17249050817)) (node (lf 122608365592727) (lf 35738356244511) (lf 108203214782563847118798918) (lf 3244363)) (node (lf 88859811120685952352403462) (lf 1614019) (lf 9298240007368015970476) (lf 9664266256))) (node (node (node (lf 2617319431) (lf 126455112319016) (lf 2617319431) (lf 2617319431)) (lf 35737416622121) (lf 1794259) (lf 8523849851)) (node (node (lf 10671546515) (lf 125358687682646) (lf 10671546515) (lf 10671546515)) (lf 1531963) (lf 14967070935) (lf 3522833)) (node (lf 10805829777) (lf 106115691405495) (lf 62129454243913) (lf 3457381)) (node (lf 10920940892388331929636) (lf 127008023109831) (lf 140203907735727) (lf 13087506460))) (node (node (node (lf 11342520455) (lf 138550545711156) (lf 11342520455) (lf 11342520455)) (lf 106114751766697) (lf 103367511432038389123694614) (lf 14020088513050675216444)) (node (node (lf 10738647176) (lf 138553901154406) (lf 10738647176) (lf 10738647176)) (lf 68723570860061) (lf 9371950412022486253726) (lf 3424553)) (node (lf 1351843) (lf 7084410014100092207262) (lf 132506789388457) (lf 3482023)) (node (lf 385069) (lf 1925339) (lf 132507192107217) (lf 10603749406))) (node (node (node (lf 113810124972175) (lf 12885491776) (lf 113810124972175) (lf 113810124972175)) (lf 3691405331) (lf 14832853147) (lf 14093884496544365527102)) (node (lf 51129237069845) (lf 139100906021021) (lf 59930430971941) (lf 3473719)) (node (lf 125905424130181) (lf 106115691323553) (lf 62129722662989) (lf 3441021)) (node (lf 3288703013) (lf 15906480269) (lf 974947) (lf 12215148598)))) (node (node (node (node (lf 1409359877) (lf 16912449571) (lf 1409359877) (lf 1409359877)) (lf 7449600047) (lf 62127843385361) (lf 1040503)) (node (node (lf 14161240211) (lf 16912449603) (lf 14161240211) (lf 14161240211)) (lf 1499191) (lf 16980353229) (lf 3187075)) (node (lf 8191210140627843072142) (lf 69823350956087) (lf 131407277777095) (lf 3342673)) (node (lf 127005875314855) (lf 1613893) (lf 62129856897071) (lf 15771762704))) (node (node (node (lf 9597689991) (lf 139649252048936) (lf 9597689991) (lf 9597689991)) (lf 35737416605737) (lf 14698569875) (lf 8523833403)) (node (node (lf 12282224791) (lf 131955757547606) (lf 12282224791) (lf 12282224791)) (lf 12685107355) (lf 17114587351) (lf 3277079)) (node (lf 1319069) (lf 106115691372703) (lf 7584161893) (lf 3539303)) (node (lf 97318121824421) (lf 963883583311200390) (lf 131407143362735) (lf 126454307012636))) (node (node (node (lf 756683911430455428) (lf 13087719478) (lf 756683911430455428) (lf 756683911430455428)) (lf 106114751733905) (lf 118211594469526) (lf 1153060609606910172)) (node (node (lf 1310856) (lf 16913358972) (lf 1310856) (lf 1310856)) (lf 35738221912093) (lf 14832771233) (lf 3195179)) (node (lf 1351717) (lf 9371810785588483047582) (lf 131957033566376) (lf 3375481)) (node (lf 10994736881380318609442) (lf 7315529805) (lf 132506789224625) (lf 125354929586206))) (node (node (node (lf 783713206245908614) (lf 12885778496) (lf 783713206245908614) (lf 783713206245908614)) (lf 12550856883) (lf 9224371956933029675162) (lf 1153061709118554302)) (node (lf 51129237020685) (lf 106115557073053) (lf 107598678058756990325784612) (lf 3522875)) (node (lf 6641602578041397330052) (lf 141300197728417) (lf 68726792429645) (lf 3408255)) (node (lf 7315234853) (lf 7449747535) (lf 811059) (lf 1597475))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23ae092831d06d5 0xa72476c279055d 0x18dc33a48ef82e6 0x23ce315833111e3) (w 0x23d6104820b0205 0xcee19d834503e5 0x1cca47bc69109d9 0xfcc03447338eea)) (q (w 0x23ee267845a91f3 0xa9a391c77d0e45 0x1bca47ec51b0bfe 0x1dd43b948ff8efa) (w 0xcbc0c382a29203 0x1b1c370816d03be 0x1a74350869f0d46 0x149a481c62b000e))) (q (q (w 0x167433949058c1a 0x2426303867c920f 0x3ca485c4370889 0x24360828109057e) (w 0x197c487c6070889 0x244e13882a49223 0x190432f49158162 0x2466060845c922f)) (q (w 0x1dc448dc77d0ef5 0x18a425886570cea 0x2f400d491d8c6e 0x24043a9491f816e) (w 0x248609a80dc8ea7 0xce619c834303e5 0x1d7a1a1c4ef0a2d 0x1c12491c77b0efa)))) (q (q (q (w 0x1dbc38a49258eea 0x1d163a68744924f 0x180a494c6410cc5 0x139a3acc6b10eb2) (w 0x4e4263892b8d22 0x24be1aa81f2925b 0x1742376c7650dd9 0x16bc33f49318a6a)) (q (w 0x24d61a982b29267 0x1baa49bc353055d 0x130422e4939924a 0x5d446481f29277) (w 0x19d249ec15702de 0x1df4381493f863e 0x250e34489289283 0x7ca4a2c8ff0e05))) (q (q (w 0x95c0f9494782de 0x252e09681189293 0xa224a6c271051d 0x1d42144c2910be6) (w 0x161433342918efa 0x1b943958718929f 0xa5a4a8c1df078a 0xbf4331495384fa)) (q (w 0x255e166866292ab 0x1b9e0ef86ab0dcd 0x256637587750ec1 0x13fa4adc4350889) (w 0xc1c331495d8bfe 0x2586189836e92bf 0x1af248cc4d31231 0x128c22246bd8eba))))) (q (q (q (q (w 0x259610181f292c7 0x7ca375c7750dd5 0x25043bd49678696 0xdc24b4c36f1283) (w 0x524421496b9272 0x25be0a4887892db 0x1c1c4b8c7650ec5 0xdbc4bac63312e7)) (q (w 0x25e609f80d692ef 0x1cea4bdc4c108c1 0x183c158473b8efa 0x25fe24c84e292fb) (w 0x250a372c6e503bd 0x131c2754981892a 0xa443bd4983826a 0xaf411383608523))) (q (q (w 0x18cc35687668ef7 0x12744af46ad8eaa 0x11cc1f783d892bf 0x261627584ed081a) (w 0x6a4c3c13d01bd 0x2ec3ecc7cd0fb2 0x1f724c4c0c1018a 0x2624405888f123e)) (q (w 0x56c15887f6923f 0x25141b5498b82b2 0x1bb63768776931b 0x195a4c7c7650eed) (w 0x13c06f46ed8dda 0x264e24086569323 0x1dc24cac43508b9 0xc7c151499791fe)))) (q (q (q (w 0xc7c4c682a29333 0x24943b9498d8c56 0x36a492c36b0ee7 0x1d94383499b8152) (w 0x192c30846d78dae 0x1bb6376828a8c97 0x26761e289270e91 0x190433e499f8b52)) (q (w 0x1b843ae86a09343 0xc140f949a3800e 0x251c14c42f585ea 0x1ac437982a6928f) (w 0x2696138828a8d63 0xa624d3c5fb09f9 0xb3414b49a984f2 0x26b613882a29357))) (q (q (w 0xc240f949af8c56 0xb0c1ac42f785ee 0x1aa2184c11f0232 0x9f405043598d56) (w 0xd2410481f28d53 0x9e44768299052e 0x26c631a86748d57 0x26ba4d9c27f03e5)) (q (w 0x190c30849af863e 0x26de31b8656936b 0x195a4dcc337070d 0x15d443649bb8ee2) (w 0x24e41b549bd90ca 0xf624e0c28d137f 0x17a42f184050b1e 0x81c2f049c38732)))))) (q (q (q (q (q (w 0x18c448a42078bd2 0x17841038598922b 0x271e32481f2938b 0xdc44e4c7730ca9) (w 0x19524e5c2dd0c36 0x172432a49cd8afa 0x1a8c3508006939f 0x22a42ba88b08d43)) (q (w 0x27461f186528d47 0x5640d189b3055d 0x275613c829493a7 0x1be236dc6af0db5) (w 0x1abc37846f98d5e 0x1bc64d181de8d5f 0xa8a370c6e103bd 0x17ec27d49a38bfe))) (q (q (w 0x1c5e38b83c493af 0x7ca4ecc2ed03e5 0x251a179c30305e6 0x251e2b886090582) (w 0x11fa3aac7570ea9 0x11fe32384cd01d6 0x2662266c209052d 0x164c28449998c56)) (q (w 0x27762fe867493b7 0x1a7634f869d000d 0x271a34fc7570db1 0xc7415446d98ae2) (w 0x190433f49c78c62 0xaa42fc82a093bf 0xaa613882a68543 0x142a4f0c4810889)))) (q (q (q (w 0xcc43f349e38752 0x279e1a9868493cb 0x27a60b285490371 0x27ae05484a508b9) (w 0x1341dfc399077d 0x27be2fe865693db 0x1a124f8c3a90895 0x1df436949f3869a)) (q (w 0x3ac08346d38de6 0x1bce09080de81d7 0x26b23bec12101b1 0x26fc14549f5863a) (w 0x27de2ba8652937f 0xb2616482c70c21 0x27e62be82e70ca9 0x1ca61e289270e51))) (q (q (w 0x27ca186c2bf0619 0xba43d949278c92 0x47405b80f093e7 0x276617c89d893f7) (w 0x26524fec209061d 0xe7c22549ff8982 0x280e20284e49403 0x13ea502c435088d)) (q (w 0xc9433a4a078bee 0x17fc27e4a098962 0x17a41f685e29417 0xe1c12889d8941b) (w 0x96c19d4a0f8712 0x472508c3870716 0x1674338407d80fa 0x3840718950823b))))) (q (q (q (q (w 0xa4614885d081c7 0x14a2509c7650f01 0x8141354a1589e6 0x285e1c48387044a) (w 0xc4250cc4bd08b5 0xa5a50dc3890286 0x10f422f4a1d84f2 0x10d422f4a1f8196)) (q (w 0xe2c101829c9443 0x288e1d284428407 0xbbe17782ff03e5 0xac2512c4c70d01) (w 0xa72513c04b009a 0x103c2e24a2982be 0x16942d389508b8b 0x28b627985269457))) (q (q (w 0xa62517c04301b9 0x23ca518c0df0056 0x94c1c44a338962 0xe2c19e82ee946b) (w 0xbbc4dc4a378712 0x28dc12e825303e6 0x1cd63b287349373 0x13aa509ca130e79)) (q (w 0x13042754a378846 0x28ee063898a9473 0x28f621184bd09d5 0x123625b848d09cd) (w 0x1952037c06f01c5 0x1d5c39b40e38aea 0x28fe01684468e6f 0x112a520c4810895)))) (q (q (q (w 0xaf44fe4a43805a 0xe224fec299052e 0x9740f94a458442 0xe1c1c58337067a) (w 0x1d8e4c78762948f 0x1a642f1498f8cae 0x292e19b81f29493 0x199a074c0e90595)) (q (w 0xd0415642cb892a 0x293e015829c949b 0x22aa517c049145d 0x362528c54f0a7a) (w 0x88c4b24a538292 0x2956022852892cb 0x1d4e32987530ba5 0xa6252bc6050cfd))) (q (q (w 0xfb42764a598c1a 0xd661ac800694b7 0x297627985510a51 0x297e1668313070d) (w 0xab2530c25313b1 0xac2522c33d148a 0xcf44ec4a63834e 0x2822532c38b0712)) (q (w 0xaf41ae4a678c52 0x16dc2d781ac94d3 0x2472535c67f055a 0xd444b34a6d864a) (w 0x29be0f5830e92cf 0x13aa538c17d0531 0x8ac1564a738836 0x29d632083510cfe))))))) (q (q (q (q (q (q (w 0x9e447682270561 0xdb44a0867894ef 0x13bc28c4a798b3a 0x23b453b8a6894f7) (w 0x1336266829894d3 0x34253ec4bf08b9 0x29e253fc00b0012 0x173a53cc4b1064a)) (q (w 0x136c06e4a818b3a 0x28a61668a2889b7 0x1c2a541c4e101bd 0x1e0c1b6870b8e1a) (w 0x2a1611082b286db 0x23b2543c41f0ba5 0xbc0844a8992ce 0x2a2e277851a805f))) (q (q (w 0xa5c53b86ab14d1 0x29d417a46ab84f2 0x1b6433f4a6984f2 0x4e419c838894eb) (w 0x1cf63b2873c951b 0xa623b2c29f1475 0x111251dc15702b6 0x12942734a8f892a)) (q (w 0xc0417881f29523 0x7840f583109527 0x2a4c11289de952b 0x2a662798524952f) (w 0x2a1619e8a850711 0x362361c70d0d85 0x18dc3394a9b817e 0x282631b8a08953b)))) (q (q (q (w 0x2a7e43782e30f61 0x1a0c34085b70db1 0x235c17187be8b6f 0x22cc17187b89543) (w 0x282419289689547 0x153c2a688b092d3 0x249c49785b6954b 0x2984523492f8b5e)) (q (w 0x9741c54a6194ca 0x9f40684a6585f2 0x12c44784aa784f2 0x23e601888f89553) (w 0xa120d5c1590355 0x15c4326428582b6 0x170e2b685c28c9b 0xeaa1e0c3990781))) (q (q (w 0x5640d443ab872e 0x6be0ac81ae8353 0x16520d6c1590359 0x15ac2cb45958ad6) (w 0x16662b585988b2f 0x5fa0c0c1570301 0x55c0c1417f82ae 0x25960ab89648307)) (q (w 0x160a2e2c56d0b89 0x5440c945838ac6 0x65e0a881968327 0x10ca0cac1510329) (w 0xe441da44338726 0x5ae0a7816a876b 0xe8a2d5c5650b55 0x15942d643a3871e))))) (q (q (q (q (w 0x16a62b285a88b5b 0x5b2278c56709e1 0x185c4a6416d829e 0x2aae3138906929b) (w 0x24fa556c61f0ce9 0x2c44e3493f8c56 0x28263148a08938f 0x2612554c6291551)) (q (w 0x79c4e14985872e 0x29e63168a789387 0x25a254bc37d152d 0x159451549698c52) (w 0x240e0a789029457 0x1a353c6a7000d 0x1b740ef40078d4a 0x1b7636f81de8d4b))) (q (q (w 0xaea0efc6e303bd 0x1bf415d46df8df6 0xaee37f82ba8dc7 0xf1237dc7130789) (w 0x1c641e246fd8e2a 0xf1638d83c48dff 0x10ca1f3c71d07cd 0x1cbc27844338e42)) (q (w 0x13c639884f08e27 0x1b7a301c75b0c05 0x1dd430146df8eea 0x1ad63ab86b48c07) (w 0x1ada1f3c72d07cd 0x1c3415d46b78e1a 0x1a963b686a48577 0x1b7237dc76d0df5)))) (q (q (q (w 0x1dbc37e46dd8ede 0x1b263ae86c88dfb 0x1c92367c75d0d9d 0x1d74389470d8eba) (w 0x1e3a680068e27 0x1aca0efc74d03bd 0x1cac35d46b38e56 0x1b0639586c08d77)) (q (w 0x1a9a362c72b0d89 0x1cac37f46a78e56 0x1c5644c801a8dff 0x6a1e7c3cf0035) (w 0xe5c00d439b8736 0x1c663ff801a872f 0x6a38dc8970035 0xe6400d438d871a))) (q (q (w 0xe761ce801a8733 0x6a1e4c3c90035 0x20bc00d43d587aa 0x1c86445801a8e3b) (w 0x6a392c8750035 0x229400d472b9142 0x1cbe44e801a8e5b 0x6a398c88f0035)) (q (w 0x211c00d474d90be 0x1d6e3ca801a8eaf 0xf6200dc7b70035 0x200c1ec40198032) (w 0x3e00783d88ebb 0x1d7200ac01507b1 0x206438a43d99032 0x1c660a687188e2b)))))) (q (q (q (q (q (w 0xe3238dc8170e35 0x5741ce438d9002 0x13c60aa84f0873b 0x1c72389c1550e25) (w 0x201c390471d8fde 0x1c963fd87248e43 0x1cb2395c8210e55 0x2074397472d904a)) (q (w 0x1cc640587308e5f 0x1d5a3a6c7f70e99 0x1e2c3ad47578fe6 0x6e3d5801a8eb7) (w 0x2a5a3aec9d30565 0x3c1cd476d86e6 0x24242da876f802a 0x2e439247758872))) (q (q (w 0x15cc286478b8186 0x111c240860b0cb6 0x25d41b847958896 0x1ede0b285008f57) (w 0x1fde0b2895d0515 0x162c3ba84c30edd 0x244421c84370ad6 0x25da3b7c495088a)) (q (w 0xb743e34775864a 0x151c45447ff85b6 0x1ccc3fb48038a9e 0xe5a3fbc61d0dd6) (w 0xa2a417c0c30172 0x1ddc35787351416 0x150c2ba86550ef2 0xa92423c61b02ca)))) (q (q (q (w 0x38a42fc31d0162 0x67c29440e38c32 0x1e0c37c82a490eb 0x2c413883311466) (w 0x1624187488b8c46 0xa7414c850904f6 0x223e2ab817514b2 0x225e2c384290bc1)) (q (w 0x226625c84c30029 0x165444ec2110cc5 0x112c1f886071143 0x229624a8911088a) (w 0xa5a4aec3311229 0x182432484cd061e 0x18cc4ac828c93a7 0x259c157495984e2))) (q (q (w 0x2a5e4b9836a9417 0x18ca557c2db0f55 0x2ac61928a97952e 0x2a1e1258575150d) (w 0x2ace2aa85af0bc5 0x12a625784a90dfd 0x2ad642a859d109d 0x2ade192831d10e1)) (q (w 0x23aa4bbc24b12ed 0x5cc14c497592ea 0x219429f886c9573 0x22d42a288ce9577) (w 0x1f7c2a287da957b 0x14fc2a588a8957f 0x21942a288609583 0x233429f88e49587))))) (q (q (q (q (w 0xb7417187ae958b 0x2286450865e958f 0x2b2630986151199 0x130c565c42309c5) (w 0x2b3e21c8396959b 0x2182568c44b088a 0x2132569c7db063a 0x213256ac6150c2e)) (q (w 0x22ca56bc8490a8a 0x44a56cc8cd0a8a 0x44c038811100de 0x1c60cf852680df) (w 0x17ec377873709f9 0x18742a188470516 0xe22088c57502ca 0x2a4c3b68543868a))) (q (q (w 0x25ae4b5828a8edb 0xe1c128825b1495 0xcf41c44a4b8716 0x292c549825115b7) (w 0x2b761cf84489497 0x4423b6c76d070d 0x194a088c8470bfa 0x1ccc48084fd0bf6)) (q (w 0x190434048478c32 0x96c12881f295bf 0x2b8e13d80e895c3 0x173a572c24906e1) (w 0x6da573c5630aca 0xa92574c151029e 0x19143314aeb84ee 0x2bbe01983aa95db)))) (q (q (q (w 0x1c92578c18d0a35 0x2bce00780150032 0x1cb257ac18b054d 0x2bde471800f002a) (w 0x13bc57cc59d0a2d 0x2bf6195867495f7 0x2bfe2b185650b99 0x53c0aa84fd1019)) (q (w 0x2c0e2ba84fa9603 0xe3c1ca8891113e 0x15a432a88dc960b 0x18dc0714b078ac6) (w 0xfcc01883aa9613 0x2c3608484491617 0x1182587c5690ca5 0x18ec32b4b1189a2))) (q (q (w 0x85c10c86729627 0x2c5e34389a0962b 0x265258cc35315bd 0x159c27e4b1b819a) (w 0x2c7e2ff851a963b 0x2c3a590c2170545 0x53c0dc4b0f8ac6 0xb445894b2382a2)) (q (w 0x2c9e01d851a964b 0x2c9a39bc7370ecd 0xc4c1514b278072 0x2cae2d785e89653) (w 0x1402596c4ef09f5 0x19c2597c3e107ca 0x2ab2598c5690aca 0x13ea599c3190c7e)))))))) (q (q (q (q (q (q (q (w 0x16bc3414b358bfe 0x2ce621a8448966f 0x2c72545c6211515 0xc641b54b1d8ac6) (w 0x275e4eb86549677 0xdaa59ec033072d 0x6e259fc2d1062e 0x188453d4b41804e)) (q (w 0x2cf60ab8b3c9687 0x2bca5a2c4a508c1 0xeb45a24af39102 0x1cc0434b458152) (w 0x21e190836e80e7 0x24a25a3c63f0ce5 0x1d1c2c149298d0e 0x1d3c2d44b498dfe))) (q (q (w 0x2cee1688b3a9697 0x2d362d981a30a4d 0x6400780150e61 0x1c0419a4b4f917a) (w 0x1c06385836a866b 0x19de33c85f50ced 0x246c15285fd127d 0xcec53a467991fe)) (q (w 0x29d6347825d04a6 0x11825a8c91b0ce9 0xeaa5a9c0a9075a 0x2d56222844707de) (w 0x24944db4b578016 0xeaa5acc31f124b 0x111c1f78b5b801e 0x18142924b5d888a)))) (q (q (q (w 0x1be439f4b5f8cfa 0x27264e4836a8e7f 0x2bde471801915ed 0x256a5b0c62b0ce5) (w 0x94c0f94b638902 0x55c14a425d84ba 0x182414c4b6582b6 0x2da61de845e96cf)) (q (w 0xa925b5c62f15e1 0x19e25b6c70311fe 0x26d41ec46798c56 0x26d61ce839902b6) (w 0x6a233cc31f0cf1 0x8ae29485250456 0x11845b7c0a90541 0x2dce23a864c96e3))) (q (q (w 0x19c25bac43d0735 0x16d44e24b778c6e 0x2de60328108938b 0x2dee2c5849f122d) (w 0x21a5bec3570d09 0x15fc27d40878476 0xeaa11dc6190742 0x63c1514b7f87e2)) (q (w 0xa9a5c0c62f0636 0xfec28b4b838322 0x132422d43ff87fe 0x2e1e16e8654970b) (w 0x147e28f840f0781 0x12c2068459077d 0x2e26059819488b3 0x23c048802900d5))))) (q (q (q (q (w 0x46411680808053 0x7ac1af4b8b8236 0xbe4101435b86b6 0x197a101c6910676) (w 0x1254225435f8d26 0x2e3e2c2865e971b 0x2b6a3b6c3410ed9 0x291c1788a9304ba)) (q (w 0x2e4e30784469723 0x3625caca31005a 0x16bc53a4b97818e 0x2e6615f80f094eb) (w 0xf024c9c2cd1325 0x117422f84bd008a 0x24ee060893a9737 0x278a52ac04314a9))) (q (q (w 0x10c06d4b9d8056 0x31c22e4b9f8562 0x1db6345876c9743 0x2e425d1c68b13bd) (w 0x16406f46958d2a 0x31c4be845e9723 0x4c405e80dc974b 0x167433b4ba780aa)) (q (w 0x299419d83869753 0x20c429d88369757 0x293e52780da975b 0x37a5d7c0c501b5) (w 0xa725d8c0d90082 0xb401980df06fe 0x2ece52c850a86ff 0x2ed614c84cd0301)))) (q (q (q (w 0x2ede2c481790a11 0x14225dcc54b1075 0x16406a4bbb89e6 0x2efe31488f0977b) (w 0x4725e0c5a10ce1 0x1864581411d8c4e 0x284c3394b0389de 0x292e0a58a4a9427)) (q (w 0xa8a5e1c0cf1441 0x1d7a5e2c15102a6 0xb740884bc791fe 0x2f2e02d80de9793) (w 0xa7414b827d1679 0x11dc23d8444979b 0x273e4e78672979f 0x1cde319873709f5))) (q (q (w 0xe541c786150a7e 0x2f462a58888871f 0x25d25e9c575071d 0xb1c14b4bd585c6) (w 0x5d414e42c781e2 0x2f662d7867c97af 0x26ea48cc4351231 0xe4c13882dd0eb2)) (q (w 0x106c27249bb872a 0x280e25e8a0297b7 0x3b2033c0671219 0x22225eec13f026a) (w 0x2f864468bdf88c6 0x6fc2934be392b6 0x2f9e261868297cb 0x641618be98b6a)))))) (q (q (q (q (q (w 0x227a5f5c0ed01de 0x3c1c64bed892a 0x2fc62118bef8032 0x2faa5f9c89507d6) (w 0x1a344c18493092e 0x7840354beb912a 0x6403b8309011e 0xb1a035c00b0132)) (q (w 0x8d4252806b1732 0x1c2c48d836911e2 0x1de43b887d70f26 0x4840928129108a) (w 0xb8c49289bb0cae 0x227c3da86130c6e 0x225424a8493092e 0x228c18f86250902))) (q (q (w 0x2f3c5f18bf317d6 0x37a035c85d10e6 0x165c305850d0056 0x3c41d481e5088e) (w 0xb1e5e7838d17ba 0x29f43c9c4631119 0x1d8448089b71146 0x264444854b0c66)) (q (w 0x2f4c44882c7013e 0x125c44f87b505c6 0x2f8c24084950926 0x226c42e862510e6) (w 0x184c5f6406b80d6 0x1ae5f1806b058f 0x2e4a4ddc40b023d 0x294a5c9c297179a)))) (q (q (q (w 0x4cc0764b998132 0x125c0764beb827a 0x2f7c44680d90182 0x2f3c0358b9917d6) (w 0x2e663b0863280d7 0x14aa5efc6370c06 0xe445784beb8b76 0x1ac5f14af1872a)) (q (w 0x2fb62148bf080d7 0x19925f8c4c70d05 0xc043304bf38946 0xa925fac5930c82) (w 0xdac38188ff1336 0x2fde21284ea9337 0x117a5fcc6af0e71 0x3525fdc45d081a))) (q (q (w 0x111a5fec13100ba 0x24a1f7c44507de 0x2db41b54bff84c6 0x300e123836e9803) (w 0x139a5f6c89517d9 0x18dc49f4c05892e 0x301e21a893a927f 0x2c12604c26f1355)) (q (w 0x29ca582c8910c32 0x124c2254c0b8242 0x303e24b895a981b 0x1172608c43508b5) (w 0x1182609c45b0096 0x10d460943b98772 0x305e024845e982b 0xa3260cc12f09cd))))) (q (q (q (q (w 0x1e5260dc2710c36 0xa3260ec28b02be 0x10d44b14c1f85b6 0x308e30386629843) (w 0x3b623c84c101d9 0x18ca52dca5b0ccd 0x189418f8aab0bde 0x1a5c0a484e6984b)) (q (w 0x11ec6098be0984f 0x3143c9447988f2 0x1e4e138828c88f7 0x3b4614c4970889) (w 0x35a076c43508c2 0x118c44680ed008a 0x222423d801117ba 0x2fb2035c06b08f2))) (q (q (w 0x256c44640ed802a 0x1d7c319447988c6 0x10f4050447b8e76 0x11125eec0bb04fa) (w 0x545f74bed8872 0x734113838897df 0x108c44a80ec9857 0xb8c3da40ed87d6)) (q (w 0x18dc4808657092e 0x30b644f88a30ec2 0x2f825f7c89517dd 0x30be2448bef147a) (w 0x52434c8be30926 0x11ee163847a9863 0x10d45f783b708b5 0x2224231888d0912)))) (q (q (q (w 0x136423d8af11126 0x224441685470c4a 0x1a34616863288f7 0x189423d8c2f0d26) (w 0x20b42a382c70902 0x30c443984931122 0xeaa23dcbe310ba 0x281424980df00b6)) (q (w 0x20b64448463111a 0x1ed43eb8bd5113d 0x4fc09a849510e6 0x20b444485450292) (w 0x2174312889108f6 0xee2163cbe3058e 0x11ee25e83b9818a 0x2f745f783a9071a))) (q (q (w 0x22342448493140a 0xb1c444882d88c6 0x165a163c06b17c6 0x1a5c4aa4af18426) (w 0x2f5624a847892ab 0x2f4c448882d08f1 0x2f5444f862500d6 0xb1c44d885d1112)) (q (w 0x12dc25e8bee80d7 0x11e618f8368858f 0x20b620384090d05 0xfc205808b1715) (w 0xe62045c11901ae 0x29f447d80bb1826 0xea44448463111a 0x228c3ca84c30882))))))) (q (q (q (q (q (q (w 0x180c145863702be 0x1dac3b086af1202 0xe541c988010c66 0x12245f7861704e2) (w 0x125c3da82e90926 0x125444f8bd31122 0x2862220cbd10c4a 0x224c44683b7086a)) (q (w 0x2fbc444853b08c6 0x2f7a448c4930912 0x21ca449c3950726 0x260c0a487d712ea) (w 0x228c34684c309d6 0x110444d88911126 0x227c5f787b505d2 0x125424484970926))) (q (q (w 0x1ed630b82710c4a 0x122407684411135 0x3b64228be30f6a 0xfb422186070cbd) (w 0x1ac076444187d2 0xe94225406b90ba 0x1ed621a8a8e81db 0x27323ebc14909d5)) (q (w 0xc7c152485d85c2 0x107c2e8489184e2 0x10ec60948938496 0x260e244890a9147) (w 0x227a220c3eb0881 0x9242e8489f960a 0x2c1616e828a939b 0x178a5c5c0a90549)))) (q (q (q (w 0x6c42ad45e38b72 0x2f46198891e8ab7 0xe3602b805b0719 0xa9a5e9c3c108b5) (w 0x6140dd4bd58152 0x10ec22e4bdf856a 0x2fbe063899497c7 0x2e6a616c4930885)) (q (w 0xa0421e82b1033e 0xe3603580c7071a 0x253a5cdc0c3173d 0x8742d5494f8d26) (w 0x30be09a80d8973f 0x10d453e4c31817e 0xb1a61ac0c71867 0x31c21a845d185a))) (q (q (w 0x1ac4448463111a 0x30de24a8442858f 0x125461cc689122d 0x30f60cf82b09877) (w 0x17a61fc02d01b5 0x36c06c8147071a 0x1ac16380c7187e 0x10c0228ba4858f)) (q (w 0x31c16380db071b 0xa62163cbe100d6 0xb8c3d54ba582ea 0x30fe25f867c97c3) (w 0x2be61ca839115f1 0x26a2620c3530569 0x108c4e24c4382ea 0x2b8a4e2c68d078e))))) (q (q (q (q (w 0xef45ba434d869a 0x2522571c46108ba 0xcbc4a84949849a 0xcc0bf4b758652) (w 0x311e2838209188b 0xa92624c4f310e9 0x1aa22f6c5f30bda 0xb0c07846a98872)) (q (w 0x14ec2a588d481e3 0x31364b389de9897 0x844627c2bd03e5 0x2e12628c6630cbe) (w 0x3c408c4b858876 0x466063846081e3 0x5b2624c5531891 0x1a9c36480b315ea))) (q (q (w 0x196a629c6e50dc2 0x105c2e14c5583fe 0x315414542318462 0x105e48086eb05ce) (w 0xed2522c6091489 0x54c58243fb87f6 0x30406c4b05829e 0x2c1630d8b0498ab)) (q (w 0x201262bc13501bd 0x316e4048c5988c6 0x31761718125152d 0x18ca62fc4631011) (w 0xdaa630c69f0ece 0x68c5164c63824a 0x10b40a38090945b 0x117426c80d88123)))) (q (q (q (w 0x316c0638435088a 0x64007871898cb 0xe3406e4c679132 0x15341248ae898d3) (w 0x1fb42a7880495d3 0x31b624a865e98d7 0xa6262fc7b518bd 0x2f1c3194c6f8c1e)) (q (w 0x317e62f8804978f 0x2012638c5451009 0x1c62639c81b0a96 0x31d600780150032) (w 0x1c6263bc133070d 0x199263cc0c50176 0xe2263dc573059a 0x14ec4024c7d8292))) (q (q (w 0x3164603880898ff 0x2034607888e9903 0x31ac2a585451036 0x23fc3af8633100a) (w 0x32043e5831d178a 0x18941b18c591012 0x207c3098c650fea 0x16c38c4bc598be)) (q (w 0x36406f8c818176 0x2f143fc8c838292 0x5143c44c85877a 0x2a4027805301aa) (w 0x1be436d82a71646 0x1fe4312815302a2 0x321e63287f5178a 0x31ac643876b0c65)))))) (q (q (q (q (q (w 0x18944028c850fda 0x207c3098c650fea 0x18943194c8598be 0x317c40f86131913) (w 0x153c645cc650fea 0x3234643876a991b 0x3146414c878a9e 0x1fb45e287f908be)) (q (w 0x10d44028c85190e 0x31e406c4c8398b6 0x1fe450283a90292 0x28d25e2cc5b178a) (w 0x2eac53289d90676 0x20342988c8a946b 0x2996641880f178a 0x18dc31c899d0b55))) (q (q (w 0x15fc40987fd03ba 0x1d843998b010aea 0x100462f881f0c26 0x1d7c39d851b0a32) (w 0x1fd4312815514ca 0x2f14406853118ca 0x7760a88c83101e 0x7743018431088d)) (q (w 0x1d8439984ff073e 0x2f14406853114ca 0x18943098c83101e 0x31943fa8c5f103e) (w 0x7760aa814f02a6 0x16ae293840f077d 0x1ff60ee8b050fe1 0x18ca409c0a901b1)))) (q (q (q (w 0x84c2ca4a658a9a 0x308c5474b0587ee 0x13b25e2c4951757 0xb345e24c23880e) (w 0x317e192836a98b7 0x319625c881518cd 0x2034580853f1035 0x104c63285910b16)) (q (w 0x8444b38c4d15be 0x5344a189170ae6 0x7743f88617102a 0x9fc074480d892a) (w 0x10340cf83c081d3 0x31963fe881e9603 0xa9a40ac81518e9 0x2a406387f50c4a))) (q (q (w 0x3164404815302a2 0x1fd4406882298cf 0x185c31986250c3e 0x1ce43b581dd0fe2) (w 0x316c145480d8a96 0x1fc430b814f18b7 0x2034357815303ba 0x1ea2402c81b100a)) (q (w 0xa2c16d880d9842 0x3164404814f02a6 0x31d60ee87f10c2e 0x1e243e5842d1471) (w 0xdac0908129024a 0x20240ee87f105b6 0x1bac382880d18b2 0x1fe462c880918ea))))) (q (q (q (q (w 0x197a3c4c80514a6 0x132440a858b093e 0x31644048641099e 0xc9426087ca98eb) (w 0x31644048c751046 0x294c3fc8789100a 0x1e2662c8809132a 0x185c0a786eb18b5)) (q (w 0x1bd40a981dd0fe2 0x17aa3c4c78918ce 0x296a3e5c58b0852 0x10b427548058932) (w 0x207a62dc14714b7 0x31fc31947898f12 0x7743f886170c42 0x1e243fe86eb0ec2))) (q (q (w 0x1d14638858298eb 0x1d641f2846b0866 0x18dc4db86330caa 0x55400281530c3e) (w 0x171c30b8c5903b2 0x1ba40ee87f105ba 0x1abc3bc86eb0ec2 0x29f2002c7890ffa)) (q (w 0x12fc2d7890918ce 0x31d440780051046 0x1ba447f8c591012 0x362002c7890ffa) (w 0xba43d4814318ce 0x5560ee87f10f12 0x76624984891029 0x13b425b84291029)))) (q (q (q (w 0x31644048a3d09ce 0x31644048a3d03b2 0x1600287f90292 0x1fc430b8c730c65) (w 0x29f2002c00503ba 0x187c3fa8823018e 0x76662c88090c4a 0x1ff414581550ff1)) (q (w 0x143b586f90d5e 0x185c0a7815303b2 0x10d43c481dd0fe2 0x1fe2002cc591012) (w 0x314640415598ca 0x316440480d901be 0x203440f41d98292 0x10ce14587fd05b6))) (q (q (w 0x54c63386f50dd6 0x185c62c8809029e 0x10ca235c1dd0fe2 0x20240a781530dd2) (w 0x7743f8861718b2 0xac20a7c1d90ff2 0x287c140845d1602 0xe3402d8719087a)) (q (w 0x23fc4cc87f501b6 0x54c0a8846b029e 0x7643fc8c591012 0x316421a8808829f) (w 0xf2402d80da83b3 0xacc40a8281033a 0x19ec26484cf055e 0x5340ec80c708ba))))))))) (q (q (q (q (q (q (q (q (w 0x208c0028c591012 0x1a440aa414d829e 0x1ba20aac0050d12 0x29f40aa80a90d62) (w 0x5343fa8625086a 0x54c0a8814f1046 0x31ac0a6cc591012 0x1dac37c8c66829f)) (q (w 0x7743f886170c66 0x202426d845c82a3 0x1b6c591804f18b2 0x1fb400286330ed6) (w 0x7743f88617029a 0x202421a814f02a2 0x1a7c574414f98b2 0x55440d87f90dde))) (q (q (w 0x187c411868d0d22 0x5343f68005029e 0x5361ca84f0800b 0x2bc20a7c3950e25) (w 0x1a2c5fa415187ee 0x5563468acc82a7 0x2d0a0ecc5311515 0x189c57c41dd8a62)) (q (w 0x10ce247890a871b 0x217a235c52f15f5 0x18743db448f8c62 0x13c62a08a8689b7) (w 0x21a2a0c64113a5 0xf4c4e24087824e 0x1ac6346876e8cf7 0x28d2377c62512b1)))) (q (q (q (w 0x93461547138d1e 0x1d1629a8c248e33 0x2aba3b7c6971495 0x187c55847898c2e) (w 0x1ede31289748f53 0x275a3bac61f0ee9 0x9f45d247ed8c32 0x11ae313846a8fe3)) (q (w 0x1bba3fac43916ad 0x151c46246ef8c2e 0x29445d647f98a7a 0x202658281088ffb) (w 0xae404b8b270de1 0x6dc147828b042e 0x1b6c35789ad054e 0x63431782710df2))) (q (q (w 0x7e41454217800a 0x1b6c3578217036e 0xa3a0fcc18d04e2 0x9c435781f9003e) (w 0x26820fcc29f00d6 0x2fe427f42178d12 0xae64d18518851f 0x1bc62c683050ccd)) (q (w 0x1cb2406c4bf18b5 0x20fa407c0c50176 0x2ec06c48158a8e 0x207e0a480de9037) (w 0x208e30f862510e1 0x2b0446585451161 0x188c312886290bf 0x25d62de868492b3))))) (q (q (q (q (w 0x1fd24d1c9a701c5 0x643ad49a78fe2 0x1d6e3cf8015001e 0x17424e2cc2309cd) (w 0x28924e9c215043a 0xd5403e49d7868e 0x9c45b6836880fb 0x313a512c31f0c56)) (q (w 0x414083822d041e 0x2d24a5c11b1296 0x28d615282a30072 0x292e020804508c1) (w 0x23cc491c9230c65 0x3245714a878c3e 0x32600b800b0982 0x2542148c2910ced))) (q (q (w 0x13fc27e83e30af2 0x129c33843e3800a 0x12b44a84a8b8c7a 0x3a557c005094e) (w 0x2c62558c42b084a 0x145154acd8d12 0x1a76002869c9457 0xd62003c005000d)) (q (w 0x143504359800a 0x1a9e00286a68d43 0x1ba372c0050dc9 0x14373406f800a) (w 0x1b8600286e08dcf 0x1b72352c0050d49 0x140ef46dd800a 0x2546002895083bf)))) (q (q (q (w 0x314a574c00516e9 0x17e44ee4005800a 0x2bc661087c493bb 0x1b4635386d10329) (w 0x1c5a57cc6a70dc9 0x1a843a5470d8e1a 0x2414158474b8b52 0x67c2a9852695f7)) (q (w 0x5944194b0189e6 0x1c043c14b05916e 0x5b435386ca8e03 0x1b8436781929633) (w 0x10f4065845c8327 0x187c31088d89647 0x2d5e0a484ec9687 0x2db610982110211))) (q (q (w 0x2dd60628a4b01ad 0x121e37d8727090d 0x1bee57183c108c1 0xa2c14680271631) (w 0x2b84030808c8e4f 0xff42e6408d80b2 0x1d7c48d85a10ce2 0xc2a58cc7670eaa)) (q (w 0x14a20f5c1e103d6 0x16a25d2c1a1077a 0x6644d94bad8432 0x23aa4d9c2b31416) (w 0x2fd618e82a5128a 0x2fe646d82611071 0x1982611c53f0a8e 0x236a612c56b0ae2)))))) (q (q (q (q (q (w 0xba43e14c2b84c2 0x120424b89010cae 0x18dc55484e70efe 0xcfc47187e509ae) (w 0xc4c1eb83d30682 0x1141df4c4f917a 0x1be440982a498a7 0x9c462cc6330ed6)) (q (w 0x188c627886b18cb 0x313e30b8313089a 0x32404d8a7d06c1 0xa160f881ed050a) (w 0x184414282ab01b1 0x15c46278b4f086a 0x15bc1eb83d3079a 0x309446f8377050e))) (q (q (w 0x30aa142c37906e6 0x141c4578c450a96 0x14b461188c90a12 0x15bc2b581e7050a) (w 0x2aa43f24285850e 0xde62a885268557 0x2f925c9cbb11725 0x2f962b7856d038e)) (q (w 0x308e293804d0a49 0x2e4a612c56f0ada 0x214c615c37306ee 0x31c1584285850a) (w 0x313e5e382a4988b 0x3192633c3771761 0x234c29a86170c42 0x31c605c80d898d7)))) (q (q (q (w 0x98446d8c6b10d6 0x214c14283770626 0x31ae63387151856 0x1bdc34f89910375) (w 0x31c4435818d135a 0x1c5463588390a7a 0xc4c11a862118ce 0x214c14288d306ee)) (q (w 0x1b4c0dd46f79856 0x18bc138818d054a 0x2e406187148da7 0x31ae23188ae98cf) (w 0x3640638c73917a 0xddc5e54c7586ee 0x264436946f78dee 0x21ac37b88390a7a))) (q (q (w 0x8d406c80a918ea 0xa1446983770626 0x26b2142cc2b10a6 0x14f45fc4377831a) (w 0x18dc48346d38a6a 0x206c5d88b3c8def 0x22bc2318b4f0292 0x141c1e683d707a6)) (q (w 0x241e2b5856f0a12 0x237c42982fd0cc1 0x15ac2b886130c2e 0x263e4c786328cc3) (w 0x237c4718bf98c6e 0x120424a82cd097e 0x5245ab838709d6 0x22bc3308463169e))))) (q (q (q (q (w 0xf4c14289070bbe 0x1b4c31083cd07ae 0x31840de46d38d32 0x634156886a920f) (w 0x14442ae4c2b830a 0x26440de815f0a12 0x14e42b7856b046a 0x20e446486d311b6)) (q (w 0x2e4c42949918702 0x1d9c31086330c2e 0x236c29c89910d3e 0xdf441c88c90da6) (w 0x10d45e943818702 0x19fa4c8cc150d3f 0x31b260ac56d0ae2 0x29ca636c56b0ae2))) (q (q (w 0x1d5433885d1094a 0x18cc3af87671236 0x18dc46d86610296 0x238c2ce8c6d11be) (w 0xa1411a8621182a 0x14e40f681e704d6 0x20e446486d311b6 0x15f44a843818702)) (q (w 0x15b4142867e8cc3 0x6ea338c6910ae2 0x9e461546d3831a 0x29cc369886a94e7) (w 0x6f40dd816510a6 0x13c40f4a738a66 0x30546308a72982b 0x20e42998285046a)))) (q (q (q (w 0x185433888e30c4e 0x31c15943818702 0x1ab44984a7390d6 0x1a5c63688de8d5b) (w 0x14dc457493191be 0x15c421a86108a6f 0x1ab260ac2790ade 0x16743138235083e)) (q (w 0xf4c12f875b115e 0x98446d83cd07ae 0x14dc33888e30702 0x24c4309826111b6) (w 0x18dc329425f8702 0xf5e5f987c28703 0xea4286453791be 0x1ab606183be8ce3))) (q (q (w 0x149a3adc3d3077d 0x13ac0d4826b0bbe 0x2ec1cc805b00b2 0x37c06c8459018e) (w 0x15b40f3837d06f6 0x1d6c2b781ed1032 0x149a1bdc25f11a6 0x31c0d4826b0bba)) (q (w 0x3641c3805b00b2 0x7b42b681e701be 0x97c46982850ade 0xa1405d8398850b) (w 0x52440c837b01b2 0xef463942858eb6 0xa1612f88d3050a 0x70c06380490351))))))) (q (q (q (q (q (q (w 0x10d4295852508be 0x7b42b68c6b117a 0xa1412f88d30ade 0x97e09287748387) (w 0x125c47186150f86 0x1544276880d1192 0x9a40a385dd0bbe 0x8d40f681e704ce)) (q (w 0xa1629681c31102 0x9b41bdc14701bd 0x1f9414281c90aaa 0x118c45e84351276) (w 0x70c0f681e7115e 0xf4c22683be850b 0x1d6e05d80da88b3 0x237c564854517c1))) (q (q (w 0xe644f18a8f1192 0x48409f87c30eb6 0x22f421a80df115e 0x67c435862508b2) (w 0x8d440c81c117ca 0x309429381c31102 0x15bc2b682850a4a 0x23c4309892288b3)) (q (w 0x1a4c30f832511be 0x10b453e85e111c6 0x22bc3f284a50a9e 0x10d460380c717de) (w 0x6a41df856b0ada 0x116441c826704d2 0xa142938c250a4a 0xf4c0f6856d03ce)))) (q (q (q (w 0xa160e188810ade 0x2ed222cc0c701b9 0x24f4284481984f2 0x15ac0f881ed1192) (w 0x15b403849318ade 0x277415140718ade 0x1dac3af86f91236 0xb7416d8536927b)) (q (w 0xb342b585710a6f 0x14de29b885297c3 0x25425f2c435186d 0xf7c10083ff1702) (w 0x2d1c2fe85fb0c7a 0x16745558a810ba2 0x8d444a85610a6a 0x23fc14288d30c42))) (q (q (w 0x220418f891b0e76 0x134c34243df8386 0x12fc34243ff91c6 0xa82269c56d0ae2) (w 0xffc3f2445588aa 0x15c4189831d063e 0x80427e43ff8ada 0xffc44041fd83fa)) (q (w 0xeac50242018386 0x31ac45e83cd00b6 0x1d6c5d78714879b 0xf340e8817318e6) (w 0x29ca1e6c93109ea 0x8d41b483130402 0x22ba100c1c31102 0x1c2c10043ff8a76))))) (q (q (q (q (w 0x2f841ff86330ed6 0x185c14288d30c42 0x70c44083cd10a6 0x15c461f420198e6) (w 0x33415943cd8ada 0x24e649c83688eb7 0x189c0c68b1f1331 0x1d7c39d876b0df2)) (q (w 0x1f941928aac94e7 0x10d45f7893b094a 0x1b4c1e18a729557 0x118c45e8aab10d6) (w 0x1b6c31b8235115e 0x18cc3af891b0ed6 0x178434988df0c26 0x15b42b58267085a))) (q (q (w 0x14f40f681e704d2 0xa1446986271072 0xf0e0e188810402 0x15b4216868d0bc1) (w 0x9a41e188e30ad6 0x7b40f3820104ce 0x185431942018386 0x2e445d887148787)) (q (w 0x1eaa2f0c1470fe2 0x178442982dd0de6 0x18840e486130ab2 0x1a24136826911be) (w 0x8d40f681e70bba 0xa1446981c31102 0x31ca134c2010a5a 0x21aa134c269079a)))) (q (q (q (w 0xc9418f87e50eb6 0x63449e426d8626 0x98c2758839094a 0x236c3cf85dd0bbe) (w 0xdbc1ef8121024e 0x1d9c385875508f2 0x80411a876b0ebe 0xc7c14288d30c4e)) (q (w 0x70c440826911c6 0x236c2ab883887bf 0x246c4cc8745031a 0x4941b7870311fe) (w 0x232421a89630f86 0x17cc309861511be 0x14b411a83df0c66 0xa1446986270402))) (q (q (w 0x220413488e3063e 0x301c3f243df8386 0x9e429b43df87be 0x70c440856b0ae2) (w 0x3341ae4537859a 0xda429b82b1055a 0x7b43b5870b04da 0x70c440823503e2)) (q (w 0xf7c435826911c6 0x185c60a8852819b 0x14b4066863284db 0xa1446986270402) (w 0x21ac136826911c6 0x1152066cc7307be 0x1dac539893d0df2 0x8060c6831f0c4e)))))) (q (q (q (q (q (w 0x37451780c7035d 0x118c5e188bc84d3 0x6b40d5804d115e 0x6ae066828503da) (w 0x214c3da830f0539 0x48409f87c30f12 0x14ec23188bd04d2 0x8d40f881ed03ce)) (q (w 0x220414288d30c42 0x6ac0df81c10386 0xd5a066c8af019a 0x7b425f84d317de) (w 0x305a0d5c91903e2 0x1b9c3a741bf809a 0x70e02683c08383 0x26ba134c6370ca9))) (q (q (w 0x1c4293886b030a 0xe12038c56f0ada 0x3340f881e71436 0x9b602e879e83cf) (w 0xa162bc857712a1 0xa2a1c2c41d0ba5 0x6f21efc1650c3a 0x11c1e044558dae)) (q (w 0x134e4988838808f 0x1d0229bc2730515 0xc645a345dd8d4a 0x178610e86e68bbf) (w 0x1b5e370818b0d41 0x19523adc24906d1 0x31b2498c63b05aa 0x12c1df493d8d2e)))) (q (q (q (w 0x28be31b811c9437 0x184c30f892311e1 0x2ebe4918a2e963f 0x2a4152826f0c21) (w 0x15bc2b88435132a 0x9141b4456f8c4a 0x1b74366424585c2 0x30561ee85d29787)) (q (w 0x15ec32983dd0b99 0x1d9c3aa87611202 0x2f0e5e1819487bb 0x305e19183190dc9) (w 0x31b2612c33f0711 0x22f2615c8db0d26 0x30fe46f8c6b0f6a 0x31c4768c2f06b9))) (q (q (w 0x7c40f68c6b117a 0x30543294c618cd2 0xda41688aaf0af6 0x1dac38588950ac2) (w 0x240442e87670eaa 0x18dc33985a30ec2 0x184c319875f1236 0x12042734c158c3e)) (q (w 0x1a6c60a85c90ca6 0x240432786690b8e 0x18dc33988810ec2 0x184c319875f1236) (w 0x1fd2329c4a50c3e 0x1642f287150aa2 0x35c01f8081085a 0x15ac1e981ed0ada))))) (q (q (q (q (w 0x4d40f68309019a 0x62c00e874a807f 0xa8438a8277030e 0x2a405b80bd054a) (w 0x225410088d3007e 0x12943b586f90cd2 0x236c31b86730806 0x28cc3f281350ca6)) (q (w 0x18cc3af891b127e 0x21ac18f861f0c26 0xfe61f888118c2 0x2ff406a80570101) (w 0x7b418483d303da 0x16c0b981ca8103 0x2f41508715030a 0x20e404080a9016e))) (q (q (w 0x28cc3f28135007e 0x1dac37c8669019a 0x21ac49f84a5063e 0x1d7c48d888118c2) (w 0x30fc30f86130c66 0x129418f856e807f 0xfc45e8881127e 0x1d7c48d8c6110d6)) (q (w 0x184c319876b0df2 0xaaa01fcc3f0c3e 0x2322040c313067e 0x319c46d80e314e2) (w 0xe0c4768699059a 0x18dc06680810712 0x22f2155c2790292 0x52415583d3972e)))) (q (q (q (w 0x2ba45578bc08557 0x1f0c241857b0afa 0xbec46d86570caa 0xe241c18699059a) (w 0x15841898329065e 0x184c30f80cd112a 0x38a2b7c1490c6e 0x22542b083e31452)) (q (w 0x16044a843e38c26 0xb3445786550476 0xf8c46d86990716 0x9d410e8a711192) (w 0xa8438a826f0bfe 0x2a405b80bd054a 0x19cc20184a714a6 0x28cc3f2856f163e))) (q (q (w 0x18dc06688950ac2 0x524399876b0df2 0x246c01f82ab10d6 0x18cc3b089010ebe) (w 0x8ee61f861f0c26 0x129426088f30fc9 0xe241bf8a0487c7 0x30406283610e2a)) (q (w 0x8ec45e881b01b2 0x246c01f81490556 0x18cc3b0875f1202 0x7c40f68c3f0c26) (w 0xfe30f8669019a 0x1f943cf824b0ee9 0x185c0908135028e 0x35a0f6c03f10a6)))))))) (q (q (q (q (q (q (q (w 0x1c2c23c824b04da 0x1be418f82a50152 0x187c30b86330ed6 0xb6c1eb41f184e2) (w 0x7b406c423b859a 0x9b661580c71102 0x15ac2b8823b03e1 0x7b60f6803f10a6)) (q (w 0x20e41248be108f1 0x18cc3b5870b03da 0x21ac30f86171102 0x30ac01f885304da) (w 0x7b646f8c6b117a 0x246c6358aab1179 0x185c31986370ebe 0x220430f803f10a6))) (q (q (w 0x3e424341f183da 0x19cc1b5840308d2 0x21ac18f893f0dde 0x19544db83e503e2) (w 0x246c0f6863705ba 0x1d843af870b1202 0x158444086330ed6 0x214c30b861f112a)) (q (w 0x27c463341ed807e 0x38c24088c901b2 0x1a6416688db0cae 0x33404081e70706) (w 0x1d8448086370292 0x237c319875f1236 0xfc4298617127a 0x2060a483d30c3e)))) (q (q (q (w 0x30415283310fc9 0x9c44ca861f0152 0x185c319876b0df2 0xf8c30f803f10a6) (w 0x2044358c6b117a 0x237c319875f1236 0x214c30b81ed127a 0x23aa01fc61f007e)) (q (w 0xc4084408185c6 0xf3434881aa83cf 0xfc4718c6b117a 0x153c2a284d2807f) (w 0x6ae01f88af0a5a 0x7b601f854f115d 0x236a0f8c3ff007d 0x15b4457854b1492))) (q (q (w 0xfc29680cd0ad6 0x2f840938c5e8477 0x301c21687e50f3e 0x152c38188db0bca) (w 0x22f403888af11fe 0x3342b5856d18d6 0x7b441c81f111a6 0x6ac429803f0a5a)) (q (w 0x236a038c23b1102 0xf3434688af0a96 0x1c44718c6b117a 0x91c3c4403f807e) (w 0x3362fd851880e3 0x1a820d5c59d023a 0xc5437041ed8166 0x1a7435c80a683e3))))) (q (q (q (q (w 0x26b40d9828a8477 0x1c2c37c86af06d2 0x28d400386be84db 0x13bc0fc81b88557) (w 0x4f406c41b982ca 0x100c1fe85d083f3 0xe0e2638acc86ff 0x257a1e6c68915bd)) (q (w 0x92c2e943d38d26 0xf8e1248ae687af 0xece1d9818912a1 0x14a21fec341055d) (w 0x5640f943ff834e 0xabc1588337067a 0x7c5a044d3807e 0x158613c82b0803f))) (q (q (w 0x15ae09a81470f0d 0x19da2b6c63f15f9 0x584481456f8b46 0x2a622b8c16504e2) (w 0x1d622c0c5510b5e 0xb5429b414d829a 0x174609a87a68a6f 0x1d622f2c04f0375)) (q (w 0x16bc1bc465384e6 0xd04340437989e6 0x14760c6851c8d3b 0x53235cc69310a9) (w 0x6f20a6c66b0b3a 0x30c39541bd83fe 0x55c54480b90cd7 0x9e44d48a71099a)))) (q (q (q (w 0x215c466886f11d2 0x18142834715807e 0x1e7e2a885068e97 0xe1a3e1c0ad15d5) (w 0x1f9601f81490406 0xcea3cfc4f30f3d 0xfc0f9433b807e 0x20e601f898483e7)) (q (w 0x1d7219cc03f0671 0xfc17b475d807e 0xbce01f82f285ef 0xbba429c03f13b1) (w 0xfc49742ef807e 0x220601f8a6090d7 0x259a44ac03f12c9 0xfc52348af807e))) (q (q (w 0x232601f8a8c917b 0xbd2469c03f1525 0xfc35542f5807e 0x236e01f8a688d57) (w 0x282a46fc03f141d 0xfc00748e3807e 0x240e01f8a10801f 0x52497c03f15c1)) (q (w 0xfc00c4015807e 0x226601f88988033 0x2d6a49ec03f16b9 0xfc101495f807e) (w 0x97601f825c8407 0x29d2389c03f0e25 0xfc34a4965807e 0x1db601f876c8d2b)))))) (q (q (q (q (q (w 0x1dba4b3c03f1371 0xfc628476f807e 0x26e601f8c4c930b 0x2ac24a4c03f1291) (w 0xfc4a549d9807e 0x23601f808c9297 0x1caa01fc03f1365 0x1a6444049b3816e)) (q (w 0x282e00787569103 0x1b92507c2490ba5 0x29343a64a118636 0x28d600c872a9453) (w 0x296a523c2611849 0xbe419d4a498296 0x5d42ab8bb2949b 0x6400a8a0a94b7))) (q (q (w 0xe2c12b833a9417 0x15c0d74a61870e 0x4c0ac8a2894d3 0x28a600b815b001a) (w 0x1c7600780190e39 0xe2c1c383371291 0x234c4a48ada94eb 0x13f253aca7505e2)) (q (w 0x3c408f4a8989de 0x28d203dc0bd00f6 0xda2078c00f002a 0x28d6145872703ee) (w 0x2a3616782d90dc9 0x13fa549c2e30f59 0x10b45ff44ff89de 0x8c408f4aab828e)))) (q (q (q (w 0x18c03285948463 0x25d2031c1090cca 0x4fc2e8406586aa 0x14062ba850086ab) (w 0x1656127825903e5 0x1f522e8ca290ed9 0x5b23b6c12f0286 0x4fc3d949758d8e)) (q (w 0xd240f94a298292 0xfdc0344349869e 0x5bc1e980630cca 0x2f5c084829d0c12) (w 0x18e18388ef052e 0xfa034c40f0cf9 0x824333403f915e 0x39e073894a87a7))) (q (q (w 0x21ba1fbc23512c1 0x59c145466b8cd6 0x51c3c248ef85b2 0x5438e494b827e) (w 0xcde19b81f28e3b 0x21d661e860d10e9 0x13f24b0c21b0329 0x2dc0734ab18ae6)) (q (w 0xe2c12b833881cf 0x25244644acd98ee 0x1a5c566830105e2 0xcde19e833685e3) (w 0x39a19ec5a30ce5 0x4d417840e7802e 0x25260ff828a85e3 0x2b363398bad06d1))))) (q (q (q (q (w 0x22124b3c69912cd 0xda256dc6990d26 0x168c2e74ae1962a 0x21d62aa88748b9f) (w 0x2e3c2ab85850e95 0x16ae2d585288e97 0xd2573c5c50a4d 0x1aaa01ac50f02a2)) (q (w 0x134e13c84cd09a6 0x276a574cc5303a5 0x16cc2934aeb82e2 0x7cc36c834c8b67) (w 0x2bf621684ec869b 0x2e3a2dcc5b90bcd 0x155c2844b418d26 0x2dc3a64b5b8b0a))) (q (q (w 0x15c05e892096bb 0x16c02b872a9243 0x2cd659a82a4975b 0x7ca2e7cb150b9d) (w 0xa5c14e827b02de 0x19862bd8660962b 0x19ca5d9c24b0f1d 0x1be42f64bc1843a)) (q (w 0x2ff62dd821697c3 0x2ffe24584991415 0x2414207859515d1 0x67c61e887504fe) (w 0x2b861918ae090eb 0x11aa4d9c0bd1365 0x113c08e43af875e 0x30562dd83be95d3)))) (q (q (q (w 0x309638586af1469 0x29ea5aec0bd16b9 0x289c1cc4a139426 0x29ee11081ae944f) (w 0x160a615c1d503a2 0x1b1437245dd8bba 0x30f62078c528d8b 0xac261fc42909d9)) (q (w 0x30c3904c4d8172 0x131c60c4c518172 0x314e1778a609833 0x318609e82ef0715) (w 0xe22629c13d18a5 0x314e6298345049a 0x319e0ab81590399 0x2be2629c13d18a5))) (q (q (w 0xc545084af98322 0x127417b89429423 0x31ae1928ba89287 0x2d6e0ab8b5b1039) (w 0xcea2b8c1630ae1 0x104c56f415382a6 0x20c256fc6410cfe 0x20544674c6d954a)) (q (w 0x16f62de8ba2902b 0x2e8e41b854d11a9 0x6ae39d891b0355 0x31ce09980bf1509) (w 0x14a2112c2251459 0xcec2de4ae795ce 0x1c82180c8d30602 0x16f600c800f002a))))))) (q (q (q (q (q (q (w 0x2a22074c0e903e5 0x25044ee4a898a66 0x277618f898d06d6 0x2eea63ac0bf01ad) (w 0x84c0814bbb8aa2 0x84e2e189de8207 0x3a22e1c6a71519 0x3a633285930692)) (q (w 0x84a4efc3ed1141 0xaf4185421395be 0x277e4ef865e8617 0x276a4abc63512ad) (w 0x2a421e9c59307a6 0x8c44f34593827e 0xa2a118c353017e 0x1440dd49db82c2))) (q (q (w 0x279e1dd852880a3 0x2d72546c27914e1 0x135403e4adf817e 0x13563148a8a80fb) (w 0x275a406c68d1019 0x1a4c3e549d78d22 0x2a2e30f8b768f97 0x1f0a1c0c6130701)) (q (w 0x15341f147c38c62 0x2aae02e8aaa87c7 0x2d6a448c62b1121 0x185c3c94b5b82ba) (w 0x29963098a648f27 0x1b4a540c5351501 0x189c37b46d38a7a 0xdde31783768def)))) (q (q (q (w 0x27e228ec62f0a39 0x18544fb49f98c36 0x23be30e88ee93ef 0xd32280c6190a01) (w 0x50c4b3434d85e6 0x174614f85d092cf 0x2e1a031c13f00c5 0x2d9458a4b5d8c36)) (q (w 0x105e30d8416962b 0x1f92046c00d0119 0x4403d47e58d22 0x19862b1866080f7) (w 0x6aa142c5630509 0x28ec35541ab8c4e 0x2a1e30b8a868d57 0x53243ac55510e9))) (q (q (w 0xe441d9414d8cde 0x1be091806e8723 0x1112002c6310009 0x128c14b83b38c1e) (w 0x12740314307860e 0x2360a2808c80c7 0x3a203dc3d100f5 0x48454840e985ee)) (q (w 0x19be202852485ef 0x286a548c4b118d5 0x2c046248875081e 0xa8c39f851a90eb) (w 0x1cfe29c81b68a37 0x13a20e0c1c10b59 0xbd458a45ad884a 0x20d429888369437))))) (q (q (q (q (w 0x14f441d47f98ff2 0x2ee463648358a6a 0x18341574b01954a 0x13cc6238bba8c1b) (w 0xbd457681f2962b 0x151429888aa95db 0x22a429d88c496cb 0xb3c3934b6596ca)) (q (w 0x2a444841db83b6 0x22c429a88aa970f 0xde01b81969773 0x253a0cbc6430cbd) (w 0x197e2a88585162a 0x258a4a7c42509c9 0x227448b4c478872 0x68c0f9489d8c82))) (q (q (w 0x131403b811e9893 0x7fc0fb85d298d7 0x77e0ef833498db 0xcd6279817713c5) (w 0xf9a63bc3f10885 0xe862bb83a1083a 0xb9616982e50dc9 0xa321f3c3e90755)) (q (w 0x2e244d7441d84e6 0x27641d54b899122 0x31e61f48405085e 0xe5a63fc4090a55) (w 0x32061ec80150032 0x1122641c3a9074a 0x3c4af80190736 0x1fda4afc3d9002a)))) (q (q (q (w 0x5840024c85873e 0xa7c035827102ca 0x92411e86d0800b 0x224423c89af0166) (w 0x2e220b0c6f90e16 0x8ea11ec6e10d9e 0x61c4d6423b858e 0x31d44864b89865e)) (q (w 0x1a9a486c031005a 0x25f42224c758146 0x582643c19f092a 0x185c3c9828b004e) (w 0x224405686af04e2 0x2cc57a41618df2 0x19d4229814c95eb 0xca431f8b47054a))) (q (q (w 0x2bd448d85710d4e 0xe5c61b414d84e2 0x3c00c83d90736 0x27142198429002a) (w 0x114e349849509da 0x1fda56ecadd0fed 0x1b9c5a54a019402 0x28c05286a6968f)) (q (w 0x24e41ef42e585ca 0x14ac20683be9273 0x2d2e009815902ba 0xab258ac5511629) (w 0x7941b04c8b8c1e 0x10dc3084c8d83c2 0x323e0ad815d07b2 0x101c2c682050bcd)))))) (q (q (q (q (q (w 0x7840f283568b1b 0x1d2c3218c8286af 0xfc4225474b971e 0x228632089171142) (w 0x136a48bc14908a5 0x15cc2248c91873e 0x2ac41af4c938c0e 0x2b741ef86070bfe)) (q (w 0x2ac60b28733092a 0xb341658c930cc5 0x2ac639984951562 0x2b763b587610d5e) (w 0x16d44dc858d1341 0x324e25c8bd88b1b 0x2ac264ac39b186d 0x114a558c61d0dd6))) (q (q (w 0x118c45a4c97828e 0x1fbc358883e9933 0x1ac40aa8c8e9937 0x23fc59a4c8f892a) (w 0xd9c38587030e72 0x185412380b1063a 0x233c40a87a50fd6 0xb342b98c8f110e)) (q (w 0x4d4303839f07e2 0x2f144888121028e 0x12542298445171a 0x1ce664d83678c46) (w 0x206440ac0330531 0x183c1f88c8f10e2 0x11145c689110c0e 0x20545c643f1892a)))) (q (q (q (w 0xa6240ac2791032 0x2e34307858b15de 0x206624a8a8f1222 0x2bac2ca85e303e5) (w 0x155c2c286050c8a 0x178e1a28be68b2b 0x10cc488858b12bd 0x16f45bd88b48c8b)) (q (w 0x1912575c4630866 0x118c43b4aef892a 0x12540aa8c98966b 0x183c55c83aa991f) (w 0x2ae624a8445171a 0x23da2cac5950e95 0x6464a474b8292 0x226464183d9001e))) (q (q (w 0x164424a8c270972 0x5244e248999876 0x178e2e085e291ef 0x111264ac49511ed) (w 0x130c27184091212 0x32761dd852a9937 0x2ee20d2c5bf034a 0x8d42f24bb99896)) (q (w 0x277c3038a8e8bcb 0xf641cd49df892a 0x1a560a486949897 0x2bb25fec4c317f9) (w 0x6340dc46f18de2 0x6e60b28b1d0db6 0x9560f082550051 0xa2576c23706dd))))) (q (q (q (q (w 0x6cc0ee4c9f80ee 0x2bb20eec6151512 0x83c0144a898646 0xdc0db408f811e) (w 0x2a042ce81dc806f 0x1d7c39d87610e66 0x6aa0eec7670eaa 0x87c0ef41ab831a)) (q (w 0x128c4048bf283bf 0x95603a8254843f 0xb7e16f823f06e1 0x1bba251c0590e41) (w 0x8ea404c0fd01f2 0x87411e4aed804e 0x264068421d8cee 0x2b605681ec8133))) (q (q (w 0x1ee20f6c3150db9 0x218211ec849060e 0x21da5f9c86d0a96 0x1ef2650c87b0a8a) (w 0x14ec43b4ca38a8a 0x14ec45a4ca590fa 0x14ec4244ca791b2 0x14fc43d484f909e)) (q (w 0x2b7443d4ca99106 0x114c48b896d1056 0x2b7656a86330d26 0x18ca48bc9171669) (w 0x218430a83670402 0x118c41888a91156 0x188c48b83630d26 0x277439c43678ff2)))) (q (q (q (w 0x1ea239cc3630d26 0xfc443287d30c2a 0x105411981850e72 0xb342ea85d909ae) (w 0x2444358843706b6 0x11342228135178a 0x1bc41b184a50242 0x2122119c4950d26)) (q (w 0x1254488435b88c6 0x21821f8c5850d26 0xfc41b3441588c6 0x17562c2891086cf) (w 0x1ff4349849515ba 0x141448845d98c46 0x125414c8b8d1032 0x1764378c2790d26))) (q (q (w 0x118c41845d986ce 0x1e3c558879a8e73 0xb345d547f98d26 0x1ce43fc82470f56) (w 0x188c56a86330ec2 0x51c0908693092a 0x1a4c24a85d508a6 0xd9c37885d90ffa)) (q (w 0x317c4ab8a6686cf 0x17661b388a48bab 0x65a378cc951131 0x1d542e685bd0ae6) (w 0x13b43b3841b0882 0x185c0a488f70c66 0x22d445888490b3a 0x1254580862308c6)))))))))) (q (q (q (q (q (w 0x22aa0cbcb350de2 0x17640cb85cd88c6 0x1a5c59a419786ce 0x243c4aa4197832e) (w 0x65e59a8197092a 0x48409a8a790fb5 0x320c64d89c5116a 0x2f145c68437059a)) (q (w 0x22c41248495088a 0xd9c2ec84631062 0x177c1c845d9832e 0x15dc235851909aa) (w 0x77439d891b0af2 0x13bc2ce86330ebe 0x22b445488b50c2a 0x188c23188311162))) (q (q (w 0x1a240cb83671602 0x182c61b41dd8bb2 0x131425d8c830a0e 0x15cc20d813509ca) (w 0x2a4454089cd0fb6 0x1d7c3b3891b0eaa 0xe462ce8249092a 0x1cec48d8ae90a2d)) (q (w 0x13562f885ef0b3a 0xb341b881211761 0x1d4454085730cca 0xea439084d50e06) (w 0x11145c686070872 0x125431183910c66 0x20c445888b50492 0x176434481dd08c6)))) (q (q (q (w 0x65c1b3855d1602 0x1a2445041978b9a 0x10dc23f41dd892a 0x2cd434b88a486cf) (w 0xebc4364391922e 0xb6c631447f90c2 0x1a9c0568b8289ab 0x2b618a8a110dc2)) (q (w 0x1f9c3f583af0fb5 0x15de6478aea875f 0xc7c2bb45798d26 0x2f843c145778d26) (w 0x1c0c3af85d50c66 0x1f6c25880b10cf2 0x48409a85770af2 0x1254311869308a6))) (q (q (w 0x2ea4458457788c6 0x1be448d889108a2 0x185c319876b0ebe 0x176618f84630c46) (w 0x19e625880b10cf1 0x22c4235844f1751 0x113e3af873b1236 0x118c31186150c66)) (q (w 0x77445a88a9063e 0x11ae23183910aee 0x48434984950ba9 0x246c3b5870b08a6) (w 0x22a430a86330ebe 0x4d423187db0c46 0x15de2bc839108a6 0x15dc2eac1dd1931))))) (q (q (q (q (w 0xebc618847e8de3 0x1d7c39d83250cd2 0xebe30a86230c66 0xebc3198463089d) (w 0x22a21d7c6230c2a 0x1bc41d7844f88c6 0x2d941c8846b0aee 0xe361c6889a875f)) (q (w 0x2d6c24a85951681 0x320c5c6446b8b8e 0x1a2464d847f8866 0xebc64c8595892a) (w 0x201c17887da8ea3 0x29d2178c46310ee 0x218440386970292 0xbc23fcc46310ee))) (q (q (w 0x18cc3b586f912ba 0x65c3fc86170c46 0x1a4c23542f18ea2 0x2a4461887da88d7) (w 0x118c2ec88b110c2 0x18cc3af891b0ea2 0x11ac30b862305e2 0x2ee2178c197075e)) (q (w 0x31bc222446b88d6 0xbc4231884902ea 0x65c1d7849508d6 0x76e13981da832f) (w 0x7720cbc1970b99 0xb343d442f18af2 0x14944f68526875f 0x123c60487b688d7)))) (q (q (q (w 0x188c319876b0df2 0x1fdc63d84da8af3 0x2a3c5c68607073e 0x22a44248733092a) (w 0xc8c1b444db9062 0x1d8423184da8bb3 0x136e56a86230c66 0x872178c66905e1)) (q (w 0xc7c47784511666 0x22d41388891135e 0x118c45488ad1092 0x6c40cb851105e2) (w 0x1d7c37c86af1236 0x2b5431186330ed6 0x1ee210ec39109b6 0xc9406f84d5027e))) (q (q (w 0x314438587db00b6 0x18cc643876b017e 0x118c4248861116a 0x65c56a862305e2) (w 0x87610e839109b6 0x111430389551669 0x8aa178c21d092a 0x34004840d0466)) (q (w 0xd7c2118b7f09c6 0x65c349845315de 0x182c3038b8d102a 0xbc410e8495088a) (w 0x1c8c5d50467 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,421967749017621098016838501415330152333316),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,10920940888539839766533),(20,515044718053547161499015979150),(23,8117414159882596360325),(26,623994323909329218578687262853),(27,49187399129987718660769329979488239625),(31,9408663730893022838934),(35,126457663250575),(40,89464347903039054343880711),(49,139100369002653),(50,9408965504507206557855),(51,544759511306622051278887469189),(52,9445881521098123239623),(53,1491011),(55,389300641935232441916208542080267184160785),(56,292185283740975168139364114449),(57,370272078236985594391291418254612587675654),(61,8191286701821508419719),(62,9408771818932743168154),(64,11806479192865353490461),(67,1441187618040832017),(69,8191295709020763144342),(70,7121280977100065587333),(71,515044718533180521813973803150),(72,1085464276951482504),(76,7896026205551691227270),(86,231980319633815932900298316118758548457986450704711684),(100,127008022716563),(102,108203399286036679835312166),(113,14020088513050473963580),(115,8191345248616664244371),(116,5132068668962635871980456785469597),(117,8117553784115428581533),(118,15369732301),(120,1135026966690889852),(129,8744603462786767626394),(136,4612194980714644938793),(140,122060220711095),(142,14093884496544566927454),(166,20741444523231729279874806125813757886948468496771042899017732),(167,218259904036963),(168,138554573168781),(169,9408979014204631015586),(170,140203907580111),(176,71947041417683515079989255748767375413),(181,10773132750418941878276),(182,10773348923201055662084),(191,810742502202318980),(192,1026915284316102788),(193,1026919682631049348),(201,262460819745340580137078677510),(202,10847144907794660253702),(203,16980426839),(210,1040455772629491847),(212,819750800968704134),(213,1022576860013929463193736241193),(214,1035923583082487942),(215,1035927981531652230),(220,71951727255945049576276603850111492137),(222,89464532510091380156342280),(223,118211594215559),(224,311994441502579288907440308268),(225,126457663250599),(236,1612345298226036774),(237,51177630844841242232007917163149148166),(238,140204713050340),(239,311994441502403637526588129310),(243,8117454704923626414213),(245,864795044384989340),(246,118780872779649556926545964),(248,119687567144360528807575596),(249,102266259734690),(252,12953297046),(254,107598678058756990325727277),(256,933445176853336177676560818217),(257,9408708777335462314144),(259,9445818464106941382829),(265,77380661434356521609183406),(267,140204713033950),(270,1139536062130749527),(271,76473782543651417588236445),(274,8560329707621518287023),(277,70126220951332925597876358),(280,631424986754742959874925396127),(281,9335137994162830114903),(285,126112335646474244),(286,139093053177884),(290,11806479219254303899693),(298,596749970605233053198351302801),(302,1085473625552068770),(303,38387674885799675508809757),(308,14020097521899197530172),(310,71946858883413538964472055771764768809),(322,279807395833728110513388732462),(324,1387141674136010772),(327,93393799678285097522987044),(328,314470926191642825358326612016),(336,1396149973036613654),(340,11437512780696078565398),(341,421969742839352174943318742096617521856516),(348,7261870196599025378302320429162534),(349,130870721258093759498174490),(355,67),(356,124258908332187),(357,140754468831420),(367,11806208965891655467037),(370,262463237855265752723526688774),(375,869298643609600157),(376,1139536057030336576),(377,851279847053607069),(378,1139514621721690274),(379,140752253083681),(384,9408979015304142626978),(387,16980025501),(388,5152281742740121736583994464714894),(389,7084410015749225414812),(390,9298023808193998979227),(410,1044962122512277637),(411,869299743725289634),(412,869299742987010207),(413,1148524020670759074),(414,115457101795695841719599151),(417,108203214782563847118823494),(420,860288145685758111),(422,77075699505508196780597405),(426,10804772892),(427,864796144030818462),(428,1842008532686258180),(429,12080308276),(431,1139548160853377244),(435,1148538865956675741),(438,14130498728526183006240),(443,11437445230550093045801),(444,1148550411634647206),(445,1187976),(447,13577312602189103489072),(448,1711437685778645084),(449,140204712583327),(450,111225344855152481960271920),(454,13208949690512576405571),(455,531486885685272643),(456,9335079414379506892887),(459,887298196832829572),(460,896305396087570564),(461,950348591616016516),(462,124804368744580),(464,129661463572743782413180940),(465,1459208065542299652),(469,125358017388676),(471,57126430972260686472937503),(473,1802419),(474,12027736546106405347334),(476,122060220784775),(479,117661570228358),(480,126457663250566),(481,206716105719909),(482,15053020595190753755202),(484,923326993851793540),(486,140204712902846),(487,932334193106534532),(489,77380587552798587014054061),(490,986377388634980484),(491,111225344855152482161532945),(492,119860593524899),(494,933444573054567718107344601165),(495,11363649245956354228265),(497,1657386792460492841),(499,125358352932996),(503,1720525),(504,16980517093),(507,1441256895997812768),(509,12027736547755672788998),(510,1148524020133937302),(511,8560329705973257527431),(522,12214526006),(523,15385147558008279416877),(526,11363716799951167463444),(537,2072795),(544,140754468610253),(551,15301640279),(553,16980517024),(554,11843278096073809494024),(556,118209782218888),(565,8781695141208057888974),(572,11806488200064943972400),(573,14430101639),(575,16980418766),(579,32039965719552235623956508),(582,1153041915559805085),(583,11437373174605322534943),(593,657605269384118344),(596,122407650373614628820762655),(614,12148162733),(617,1144014922814079126),(618,11806208975238309601309),(632,111225787599526599590420497),(639,107598678058758090038738980),(640,107599010140684363212816420),(653,2393581855892524201324165458182182),(654,108202919607636518030991401),(655,131407277514886),(667,11363757363134139375652),(672,1148555906575147164),(673,9445881489758954578080),(685,128108541542441),(688,100617462005910),(693,10804772880),(694,14093884494344268242975),(695,14093884491595489198127),(696,421971238626495623837783361260723659489286),(699,1139543212177555543),(700,448169356907391099996536561693),(704,1148550411634647238),(705,13429734148748914294828),(710,633902378470253115977607078050),(713,140752253591647),(714,17114833125),(715,1135039063399170220),(716,1135037413527748780),(724,13503521126143398363182),(725,8560329705974331129990),(726,9445732885816738578577),(729,8892375605650314879142),(731,77380661380303427791585442),(732,77380144848943670346776751),(734,119860593524808),(737,2150098845719558045365482201071620),(738,1144046262788087982),(742,15435874391),(743,7748791630851748451635522859499567),(744,1148557006153900192),(748,11806488200064943915055),(750,277331515939669825596911108140),(751,14093884494345342033979),(752,15089936610131060293671),(753,1153061706232504495),(754,10921269704093625294886),(758,1396180210076278806),(769,126035018231867610875183154),(774,124807321936022),(802,9445872508951468933326),(805,1017933926403367090),(806,1144052860663316666),(809,1022575349041176426090307477557),(815,76473450461726246073434280),(816,309519165997544756919495245870),(821,9297839136966555172918),(823,8781695141208057848015),(824,1062975421308764293),(827,1720444884026638398),(828,15237582609869884022815),(829,9408974517204690960591),(842,1139543209829392546),(846,9445881521098123124919),(847,1035949974515990662),(848,1787965337157812228),(849,1080989263283986504),(850,1751958533056086060),(851,1823994134176776196),(852,99516138307731),(853,1144019870750777494),(854,963883583311110295),(855,3547445),(856,140204713058466),(857,3318031),(858,3481873),(859,3547409),(860,1157564204535644212),(861,3318037),(862,3252503),(864,3318043),(865,3547423),(866,1301598570319036460),(868,3252517),(871,3252519),(872,252559716987521837668862312452),(873,10920936392637465042952),(875,17613609726801645310645872814238875652),(876,1148555905367113890),(877,3547433),(878,1769972931565568044),(879,126035017979635242799349786),(880,1783483730447679532),(881,126941712344346214680379418),(882,1819512527466643500),(883,1842030525603495980),(885,3416373),(886,309521886338902304169849667620),(887,468407350286786580),(888,1139536058506870871),(889,1114145),(891,14093884498193834369086),(892,3547447),(893,67103316016394208050987140),(894,14499618272979467206722),(895,14942340130748496445506),(896,1724914395572043808),(901,3547457),(902,12728730841903350251586),(905,9408924951217087725728),(906,9297726534879094947892),(907,14610298737421724516418),(908,77379812613877415105822880),(909,80273342496875),(910,981897982156013608),(912,80273342496840),(913,3383639),(914,864771401797632064),(915,419247151880939454853230208444748456411142),(916,12950091770787864870978),(917,1134987379439861884),(918,1143994578694602878),(919,1080944183911415920),(920,963850593599782998),(921,3416421),(922,3449189),(923,35667591809702602409263172),(924,11275001896),(925,3383655),(926,3449191),(927,89464680079540369936924708),(930,115466288296759797763022903),(933,140202498195649),(934,819735405523927094),(937,2535603292889062655211326757535792),(938,3481969),(939,810728206269186100),(940,124826092412252981700476978),(941,11806425149670295044137),(942,1040435979809554582),(945,3121529),(946,14429905059),(950,88521222651934),(951,1139516820879065233),(953,3121473),(954,38387674885799675508817951),(957,9371806280889343991966),(958,1228833),(964,35667148894162008299274269),(965,864791743903596608),(969,1387141674270367764),(970,114856402354971225879380028),(975,1085497268072390852),(980,38387674885799676314124319),(981,35667591791666760671166496),(986,2072791),(987,35062685984358542472372253),(993,1396163717401862163),(997,1139543212446818480),(1003,140752388227265),(1004,711649014467035166),(1010,1148524020469506210),(1014,940942028867007175288410374204),(1016,125906229469331),(1018,1867923),(1022,15436415081),(1023,1134992872366907445),(1025,15301681193),(1026,1153060606586618016),(1028,3837341632337058996253),(1030,140203907539089),(1031,1144032512986611838),(1033,1310743),(1034,1139536062332706984),(1037,14429716627),(1039,1581192),(1041,17047142519),(1046,1153061706366836926),(1047,887309742778802308),(1050,131952670482535),(1052,1153035867172413600),(1059,126035128867289459990429732),(1063,126455917649972),(1065,869298644079460514),(1070,114852565098911132782436397),(1071,16107995241),(1077,633902378027486230457500319903),(1082,72846304058985436283216034),(1088,8892199938873548357792),(1093,4686035992508094652447),(1095,76171218997795045942567068),(1096,11437553318590417379350),(1097,111225344864159680946511889),(1098,105015844151461),(1099,9445818464106941554893),(1102,1153061709319733421),(1103,13135216812939207835715),(1105,122060489285767),(1106,140754468864228),(1111,1148522920622260386),(1118,77380144655277889642840224),(1124,9445602257235940229279),(1129,1139516821281816738),(1133,77380661434328480908484770),(1135,77378373754332164943773841),(1137,9408663734191759048854),(1141,11806208974138932191261),(1142,104465887043734),(1143,11363649248705133297709),(1144,14093884498194169839678),(1145,14093884498192558907423),(1146,779213455983091866),(1147,140752254001345),(1148,108313439240333),(1149,1148536116574019782),(1150,7261870196598804012851693875413014),(1151,3383607),(1152,3416445),(1153,77380661164111952100982929),(1154,1071984270166614182),(1155,35667591791657413547163656),(1156,1153061708313116883),(1157,1802459),(1158,544759511011577729990475792517),(1159,2056412),(1160,140754468831452),(1161,11437512784544503603222),(1162,11437373172956055117855),(1164,17114521759),(1165,3383679),(1166,314474553190408551085338230815),(1167,83021986971678),(1168,11342700679),(1169,210564396515432),(1170,314474553190408538990710325280),(1171,1148548761762881695),(1172,1148557009375428796),(1173,1148539965535690912),(1174,140202498072735),(1175,869296994543485073),(1176,14020088509751603191861),(1177,9445881521099398504638),(1178,1148518521434792086),(1179,1148518522240098454),(1180,250083535267882063511752671273),(1181,14430126239),(1182,125358957019342),(1183,14093884498192558989367),(1184,3137857),(1185,1148557004878659741),(1186,2629943),(1187,9261116804849248575650),(1188,93091568245876895357747245),(1189,10804756496),(1190,1387138925356941332),(1191,999920077448151185),(1192,262470492037476332793191841836),(1193,12617949331),(1196,14362787959),(1197,1802455),(1198,11437553330685045284895),(1199,1026941675950948556),(1200,10847144917140509089798),(1201,16980263069),(1202,9408924972108614082722),(1203,1085473625350619293),(1204,38388006850631808615448607),(1205,287221736372624968617094840352),(1206,98966851551284),(1207,117658549403712),(1208,3449209),(1209,3088705),(1210,14315123785353289572356),(1211,292188912289551139880153907217),(1212,10537320584),(1213,118210788843670),(1214,116010759012502),(1215,1153060607727632589),(1216,17114833084),(1217,219),(1218,77380587633858430155210914),(1219,12953297032),(1220,118207634505758),(1221,10939973686),(1222,38385793119740276106379296),(1223,37783433399999681524367420),(1224,126458737123534),(1225,14020520895449146540148),(1226,14899929238),(1227,3121463),(1228,11437553318590417354790),(1229,336755356395658052081394532384),(1230,13540387581146570522690),(1231,2271904730338006202848682145497134),(1232,1153061709319880926),(1233,63145550647122476797166260155119534116),(1234,11363716799950899028004),(1235,12148088979),(1236,12282405028),(1237,12148162621),(1238,11437512784544503603238),(1239,11437553318590417379366),(1240,14094442945647475408958),(1241,1134994527406293116),(1242,626461136084909589234153734276),(1243,14020097521899197399100),(1244,77380661434355418943291554),(1245,67103094659984316997820566),(1246,8855464076159572877366),(1247,287221736446443471758726299680),(1248,287221736446443471758726266900),(1249,633898146676441616215547707565),(1250,140752254001312),(1251,11437373174605322436639),(1252,309521886338974364513270726688),(1253,37783433354935644281241632),(1254,111225344864159681416273961),(1255,520014597561169297226174272228399463759921),(1256,114852565098911131373248581),(1257,13577312602188096593959),(1258,103366375415972),(1259,140204511338655),(1260,119860794368133),(1261,93091568025196665124528169),(1262,38386863053417298511839264),(1263,1153060608935755985),(1264,1720413),(1265,1044961022799282309),(1266,8855148793948214386743),(1267,8560329705973861367943),(1268,89464237222577360865640456),(1269,118211593625623),(1271,14020088509750529458227),(1272,15369732229),(1273,7084252354570109820981),(1274,93696104744499372399837215),(1275,14020088513050473963612),(1276,14020088513050473570349),(1277,4503234731298638601069813579309198),(1278,9298023809293577765020),(1279,14429708438),(1280,126038633730647414276530217),(1281,990910129414660256),(1282,1761476),(1283,107598788793268476805161028),(1284,14093884498192089227295),(1285,981897982156111924),(1286,9445818464106941358256),(1287,111225344855152482161532969),(1289,2576168112700718207387145928687654),(1290,1044962122512515238),(1291,633897844481704544924962390160),(1292,118211594543302),(1293,1139510223205376162),(1294,12617965749),(1295,118210789040275),(1296,14430027926),(1297,125908847050957),(1298,38385793119740276307787798),(1299,7342628397935618048132),(1300,10805051420),(1301,314470321470415540720478142508),(1302,8781695141208258961583),(1303,14093884498193834369118),(1304,99517749002373),(1305,14093884498192089145375),(1306,29233467219286267020100236437038163127508077264902),(1307,1153054010657857696),(1308,1153039716066787487),(1309,1482915),(1310,1153054010188095648),(1311,14093983877),(1312,1605725),(1313,14765072517),(1314,9445863475360914858144),(1315,77380144655275139924230303),(1316,1153054010657742993),(1317,122060220211335),(1318,9408708777335999340706),(1319,103366240944261),(1320,15435898921),(1321,1581206),(1322,1044962122310688903),(1323,1153061708313157822),(1324,15235195044),(1325,1085493417432490153),(1326,1085494519158849702),(1327,1153027618216861757),(1328,77380661164111952570761376),(1329,1040432131183132807),(1330,1693422187287814185),(1331,14093884496542821785631),(1332,8486322024707429556361),(1333,42540468498609103542788855944636022918),(1334,314474553190408551085539557407),(1335,9298023808193663434908),(1336,125906229543045),(1337,933445176853336168330711982121),(1339,100617462079638),(1341,1035927981732978822),(1342,140202162667670),(1343,963870386419851397),(1345,17248788616),(1346,9445602261084432236694),(1347,38388006927208945669283871),(1348,11806488200064071442464),(1349,1720444885033402462),(1350,125906363785349),(1351,2072786),(1353,6198808639032118452264),(1354,1135011022027219100),(1355,35667591791666760805482528),(1356,1071984270167023814),(1357,12282232991),(1358,14093884498194169970750),(1359,9297978754048064987190),(1360,9298194926832661831741),(1361,1134992872836702269),(1362,16106987561),(1363,7896021713497137275014),(1364,14093884498192089202719),(1365,132502493733004),(1366,1720444884831944766),(1367,2576128491667288936085707345477676),(1369,77380661380311127124476073),(1370,8855473082259450224692),(1371,1144014365272825887),(1372,1139536063741993129),(1373,1080989267109158966),(1374,139653278580841),(1375,125354929627166),(1376,15301746793),(1377,125356540239926),(1378,1135039062794535017),(1379,810733703222796349),(1380,16913301621),(1381,1153054010657964239),(1382,4259940559476217273453168278638742062718500924),(1383,950367834143244420),(1384,120957151789188),(1385,819741998432395327),(1386,15302295669),(1387,125356406022196),(1388,138553766936681),(1389,141303418421312),(1391,87421308928054),(1392,945882908765622199109221318703),(1393,8523395679379461947524),(1394,11806425149670160670752),(1395,76775645027646455489609894),(1398,166648580784930822),(1400,1139542661549391900),(1401,981897982156210240),(1402,93696104843578564000686087),(1403,1144034165945630846),(1404,17614360195764928077432756408097587204),(1405,8781695141205171814550),(1406,1153054010523254929),(1407,1657386792460812368),(1408,16107503721),(1409,107599010140684363347304516),(1410,8412679160296561352741),(1411,1711506404651393084),(1412,14020097521898996146236),(1413,15302434957),(1414,8412706204990915739805),(1415,1711436585663029340),(1416,968387732626989206),(1417,14020088509750529458235),(1418,72846488535441619373424808),(1419,1148557009375576286),(1420,933445177517486532621052477519),(1421,122060220588191),(1422,13134604256868827963428),(1423,572025879132880958),(1424,93696104699460627078701094),(1425,122060220588179),(1426,14020088509750529499195),(1427,108203214755541699262603271),(1428,11437841578103627202598),(1429,77380661380308928101482672),(1430,107598678076773038438522948),(1431,107598678058756989990314020),(1432,1720444884563615838),(1434,12885614656),(1435,9445881516150925017278),(1436,14765711556),(1437,11806488233050628382752),(1438,108312969494662),(1439,11806479192865621934111),(1441,17047535735),(1442,118203875909655),(1443,277332120402588641210264829996),(1444,2271899778577775274351287710793772),(1445,1071983719874216099),(1446,8892375605650314944687),(1447,981902380337037398),(1448,15237582629114894598206),(1449,122060219670551),(1450,15302541444),(1451,140752254009537),(1452,314474553190408538990576066592),(1454,14020088513050138124341),(1455,77380661366798129219485894),(1456,14093884496544365264951),(1457,1761373),(1458,15436906601),(1459,16845807780),(1460,1040449725516660871),(1461,108202698242201285109932073),(1462,1067474069577007261),(1463,1396198901773951014),(1464,93699942342885263777652774),(1465,1144052860663341242),(1466,122060220399751),(1467,14093884498194169970782),(1468,8117490733720645378193),(1469,1153061709319905485),(1470,5172633490890096134476556827738270),(1471,130307430326404),(1472,11437445232199360462895),(1473,93696104915636158038458375),(1474,140202431144134),(1475,11437661439067005837365),(1476,93696437024583479422476329),(1477,11437661434119002185778),(1478,2072772),(1479,9445872513900143747292),(1480,10738606213),(1481,12617949344),(1482,99516540854405),(1483,14429905056),(1484,228706338373736),(1485,12282380423),(1486,1044961022799061125),(1487,13503584177088541343783),(1488,122060220809399),(1489,1080990365681262694),(1490,8560329705974398263431),(1491,10671497351),(1492,14093884491596093440062),(1494,1135000024628928636),(1495,314474553264303628067703414878),(1496,1310855),(1497,6641476447008549404721),(1498,1026920232789540996),(1499,8892375604550803300525),(1500,16108011625),(1501,1085497268072390820),(1502,87970997739653),(1503,14093884498192559169598),(1504,115457101795695838296924199),(1505,262474118076930293647676858374),(1506,17181941948),(1507,170981977915496),(1508,4612194980714980483113),(1509,11342708869),(1510,108314513285254),(1511,1794203),(1512,5571511255235857735735),(1513,8486502191235264528518),(1514,11437661434118532382758),(1515,125906699329705),(1516,9445881521099398504670),(1517,122060555944017),(1518,118209647952019),(1519,6004063715210746853849495322828808),(1521,122060489285782),(1522,16980304068),(1523,1153061708312993982),(1524,1153061708514320574),(1525,9408879933364501004454),(1526,1802387),(1527,14899929271),(1528,1153061708312854687),(1529,131953610006582),(1530,292173496529775496914805170198),(1531,1153043564290375825),(1532,38388006990271438369030204),(1533,118211594543254),(1534,140204712976591),(1535,1139532215585505332),(1536,292173496603584993957834391574),(1537,11806208975237504303121),(1538,140752387834013),(1539,1761439),(1541,140752387186721),(1542,1679556),(1543,1761437),(1544,14899929286),(1545,122060220809351),(1546,9408915964910768808070),(1547,14905541226988472623148),(1548,1153061707104641181),(1549,11363757332347545362452),(1550,7708078289670069414977436868059186),(1551,93091568047714663261249556),(1552,16980304029),(1553,1071984270166999175),(1554,4828269243116819972885765104543256983550181382),(1555,139103120883905),(1556,1720477),(1557,70126183859670450447646854),(1558,14094540996),(1559,1302678),(1560,1499295),(1561,17114521750),(1562,17114521783),(1564,140204713017564),(1565,17114833132),(1566,131406002446473),(1567,1153054010523623584),(1568,9408663734191356371094),(1569,125906363785385),(1570,118209782366374),(1571,16979828883),(1572,8523233532201361793186),(1573,65894242622850078675615876),(1574,100617260679315),(1575,35667591791665111068196886),(1576,100615448461384),(1577,9445881489758484709533),(1578,14429716639),(1579,1302664),(1580,48361386738661297983250482),(1581,140753663410321),(1582,309520677413136735485586300957),(1583,11806488200064943783967),(1584,9445602257236074447005),(1586,48361386738661297983250485),(1587,127555161366691),(1588,968374535937245319),(1589,7637807818416556523665),(1590,13577312602188096577573),(1591,14161453220),(1592,12282232979),(1593,1153027619761283231),(1594,122406174444905658178387972),(1595,130306893562061),(1596,8855464095956420059333),(1598,140750441922736),(1599,8523413690482456838310),(1600,981897982156251268),(1601,125908712800453),(1602,126037785180420023637155881),(1604,206715971502135),(1605,116011228913830),(1606,1144019320927789214),(1608,107601666449312979251273769),(1609,9445881521099398504667),(1610,140754468593857),(1611,16980517009),(1612,17046683735),(1614,8781690634858375987335),(1615,4219253766397522424581977686638737),(1616,125357211328576),(1617,1026906483994468380),(1618,126456722956352),(1619,139653412798569),(1620,1080989267780247616)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2740116,get4 s2740116 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2740116 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x114623184b10fb5 0x48409a818513ba 0x103c16684e50a4e 0x257c14d8c79081a) (w 0x241d380330456 0x111421b860b0c1e 0x25cc23c422b8abe 0x22c430a82490c66)) (q (w 0xb3423188311152 0xe441158b7f0cca 0x2e3440a81970c46 0x87424a84450c0e) (w 0x205420a823305e2 0x181c10f422b843a 0x2ec409a87da843f 0x2e341d383c90af2))) (q (q (w 0x201c11e8ab90c2a 0xa1c23187f51152 0x8ce178822b043a 0x92c20f859b0521) (w 0x1e4429583250962 0x2184436804b0fa6 0x2e6c06d8135028e 0xf240cd80571762)) (q (w 0x286c307860b074e 0x2ae43fa8b8d1476 0x8740cb8495088a 0x1bc42bb82f10456) (w 0x1034271421d8466 0x182c2d884230a4a 0x1a4c24a8a8f0c8a 0x87442f852d032e)))) (q (q (q (w 0x8ae04b823a843b 0x8ce33285050535 0x8f61cb81a505e9 0x16f2148c17d0ce1) (w 0x13b422082f19216 0x125434b814911ee 0x183c0278bde8723 0x1f6c05f8a8f01ae)) (q (w 0x21840908313064a 0x14440b0837106d2 0x92436d870b058e 0x22d441888b110ee) (w 0x18cc3b583910b2a 0x212430b8b010c46 0x8740cb84950cbe 0x2ec41cd416188c6))) (q (q (w 0x4fc4f88445188e 0x21dc0b082db0f72 0x125410e88490722 0x8ca0b0c463100e) (w 0x2e3464183a9047a 0x181c3078439086e 0x118c4038161088a 0x12540cb821d09e6)) (q (w 0x320c0d089e682c3 0x2e3421c84370736 0x154c19a84f3151e 0x65c10e8463100e) (w 0xb4390416182c2 0x19d20cbc0df1762 0xa2a0d0c63f0652 0x1b340b486dd059e))))) (q (q (q (q (w 0x23bc30e81950da2 0x26b43e182a50166 0x2ce13886f90d5e 0x18ca0cacc3510d1) (w 0x65445d421d8ec6 0x2d7443f419591c2 0x14ec456423390a2 0x8f62b385650a32)) (q (w 0xb0c5ee8a4f0e35 0x5241ae4329857a 0x69c1948b97180e 0x1e0439e823d11a2) (w 0xac418981850ce6 0x15a413c8a7711da 0x187c06386690aca 0x13544a08672847b))) (q (q (w 0x4fc3f187c1064a 0x21fc2b28569026a 0x214430f8b970292 0x2a6211ec869047a) (w 0x8f40ca43298b62 0x61c36b41959176 0x1c5c241823a847b 0x1b7a11dc2c70d42)) (q (w 0x1224222439181c2 0x12ec24484e48793 0x138e262894e89b7 0x141626289bb09c9) (w 0x291a2afc0c70569 0x63c50945678d32 0x6a20c7c62b065e 0x15de2938525009a)))) (q (q (q (w 0x21e22bcc2db0f51 0x4a4038459582c2 0x56c0ae861080e3 0x191625c869c8bab) (w 0x230a32fc40f0bcd 0x56462446658c3e 0x202a338c4f30a56 0x151c45b469d8eca)) (q (w 0x31c26b46d79066 0x20144698c73150a 0x139c4e284ed085e 0x5242e884330d2e) (w 0x1a7226bc76f0d2a 0x135e24a84d702c2 0x174622d860b0a55 0x1a5620280150781))) (q (q (w 0x641ec839717c9 0x1a7621589d9002a 0x1a742298441085d 0x2d5c27389c5096e) (w 0x1a760a48697092a 0x196a36fc4bd17ed 0xd9a32cc6590bde 0xedc29243678922)) (q (w 0x15d439346f18b76 0xb4455747178afa 0x12fc1e6471b85c2 0x1e5c05b84a2879b) (w 0x37c06c8bb10fb6 0x160402683788947 0x1cf617389da809b 0x40608082bf061d)))))) (q (q (q (q (q (w 0x10f414080cb0141 0x1cd45038632857f 0x2e6239ac61512e2 0x1fb432a87330bea) (w 0x1cd639a87770c2a 0x18ca3a8c54f0e41 0x1c1c47f89710bda 0x2d4438145ed8e06)) (q (w 0x1d741178afa8edf 0x19823aec1e10346 0xe1a3f1c63b0c72 0x159a177c14305de) (w 0x132450541398272 0x5844254567899e 0x1fe61308c668fef 0x14ae0ae81590a55))) (q (q (w 0x1fca402c9190f99 0xb741b448159476 0x22662c28bba9033 0xc7c18e88050e59) (w 0x157e189855f0e9a 0x18dc30f89230ce5 0x122464048058c26 0x34222844707de)) (q (w 0x56429483b7086a 0x16aa44dc81102ba 0x16ae0ae81590026 0x226c450c4631015) (w 0x5c009800d0e42 0xb7414d87f29137 0x234e0ab815b059a 0x34476c8a10e41)))) (q (q (q (w 0x121a485c0170026 0x23ac255891787ca 0x1d3448f89b70caa 0x2fbc22e870b1202) (w 0x1294201876b0ec2 0x18dc4028b1f0c66 0x205c400861311a6 0x5c0068435089a)) (q (w 0x26d2400c61f0026 0x10d4400882107de 0x20060098017001a 0x10d432383ef07b1) (w 0x12fc5f78b7c902f 0x20043968919102e 0x3439281ef03d2 0x56c2af8013002e))) (q (q (w 0x3400b872502b2 0x1ca425a41e98026 0x14ac1db81e8896b 0x226c29688111216) (w 0x2094192880483d3 0x304422f84bf123e 0x166c296800d086a 0x1ed4410455f889a)) (q (w 0x7a444d851f0abe 0x4c00680170e4a 0x3400b87211142 0x120432c41e98026) (w 0x118c390451f8896 0x4c00680170abf 0xe7c27c851e8e53 0x147e29d880689f3))))) (q (q (q (q (w 0x120432b86350ba9 0x185c21a88d3088a 0x175454788208bab 0x18cc3b08901086a) (w 0x7a431086170a3e 0x3400b87250e62 0x125c18741e98026 0x1fcc4ad829b092a)) (q (w 0x55c0ad81e303d2 0x3400b873103de 0x169425a41e38026 0x78e39481e283d3) (w 0x27fa28fc411023d 0x113400687cd123e 0x201c29d8c588bab 0x78c2ea81490662))) (q (q (w 0x175630b82710c5e 0x4c60884050781 0x52434884bf09d6 0x5c2ea872d03c6) (w 0x242c2888013001a 0x1d343b288ec8bab 0x4c00680170baa 0x175414c87f28bab)) (q (w 0xa920adc15702b6 0x12fc27545d597a2 0x125c22547258d22 0x1f361f584e68e5b) (w 0x12dc400c48909cd 0xf4425b869e902f 0x226e2a588068d3f 0x18dc18f89cf08f1)))) (q (q (q (w 0x12241ec48a18c26 0x101463f43d98926 0x139c1ec815d02b2 0x56c0a487251022) (w 0x1cc425f81e30d22 0x4c00b800d0e52 0x9c41988c4e82bb 0x26545f780a90e9a)) (q (w 0x24ec3ec861f0c2e 0x2a1c3ec48d3886a 0x10d4469893b094a 0x1a7441087650e9a) (w 0x1cc444d8a3b0eae 0x340ae88250e52 0x2c6a0aec013002e 0x5740f147298982))) (q (q (w 0x1d36060897a82bb 0x1d9629a859d1009 0x5741cd8397088d 0x9c416e8c00904b) (w 0x234e02e837a9137 0x25420d5c5390355 0x120c16b82eb0b9e 0x4d403d42d7890a)) (q (w 0x12f4609407b898a 0x248e25b8c129217 0x25a2495c1491255 0x10e41644941824e) (w 0x168454546a98d52 0x15bc372494f86fe 0x6f432a4955982e 0x38a0dec2eb0482))))))) (q (q (q (q (q (q (w 0x18dc1c08b1905ae 0x246c3b089010aea 0x38e3b387550ebe 0x90605c80c30e61) (w 0xb5e02b805b0e61 0xbae34684971831 0x1bac48089ef07bd 0x91c093837092af)) (q (w 0xca61db832892bf 0x112a4b4c18d0551 0x161c283497b8066 0x1cfe124873e936b) (w 0x26ee30d82dd137d 0x26fe0158a8312f5 0x111a40cc2491031 0x230a4e7c4350066))) (q (q (w 0x30b457b49d99932 0x10d425e84b71906 0x1224249869493b7 0x117234ac4e709d6) (w 0x111c019880f13b6 0x103464149db886a 0x10d4571845f08e6 0x1284248800e93bb)) (q (w 0x27b61db8a1893cf 0x25ec2498489001d 0x276c21a8b5493df 0x10d41e449cf939e) (w 0x27fe2498c3e93b7 0x2762503c439088d 0x4b407349cf939e 0x414186810881cf)))) (q (q (q (w 0x6d45ea80d6820b 0x4a41b841b5809e 0x12dc5f1430d85c6 0x7440df8c2a9423) (w 0x284e2488444837f 0xb6c3e4896311d1 0x100c3394a1985ba 0xe448d823b127e)) (q (w 0x121438180270146 0xdac4dd89c11802 0x18dc138898d16b2 0xb8c30d831f0c56) (w 0x263618e89148477 0x37c222802d159d 0x4fc24b872d1762 0x27060938c029377))) (q (q (w 0x117a50dc68d1655 0x152c424445f8176 0x101c1f58a0a948f 0xe94606440788e6) (w 0x29d62448a0a949f 0x19a53bc60f1275 0x2e42033c3cb0936 0xc9449243cb828e)) (q (w 0xd8615e8360924b 0x2bf250bca170cfd 0x91c4a04a79828e 0x31405d87569503) (w 0x2a165ff895a9507 0x28f45ff8c3f1415 0x10a45054a878866 0x20b42754a8b8846))))) (q (q (q (q (w 0x4f42a18c60905b 0x184423e864c827b 0xd6c42542c98592 0x11f6093877486b7) (w 0x18421b6c36d11e1 0x111c23a89dd0136 0x26e2798435088a 0x320c23ac5870f3d)) (q (w 0x1d5c04d83291416 0x209c42a8ba5066a 0x213c2a7854b09e6 0x2b5c29687f31092) (w 0x150e5238854866b 0xf0204dc00b0135 0x19362b38b851146 0x1fda1c0c21d0701))) (q (q (w 0x1341df47578f6a 0x2a2c2a145818b02 0x27b453a45438912 0x2124231884b086a) (w 0x2b1c3db477587d6 0x2ad440247f38c26 0x21043e888590662 0x2fbc21a874d11f6)) (q (w 0x101442484631096 0x101c2448a0b1516 0x150c3ab885707d6 0x242447d44078eea) (w 0x2d822a1c409080a 0x92c23e4757863e 0x184c30f8bf88eeb 0x1fdc09a8a86904f)))) (q (q (q (w 0x2c9c5c1484b90ae 0x159e2b38bd8909f 0x27762da84cf162d 0x199a194c5510651) (w 0x282c090858b075e 0x10cc54387d11086 0x1ae4425869d17fe 0x1fdc42688490a8a)) (q (w 0xebe2e3864f15aa 0x2164333c68716f5 0x159c3264843875e 0x19043fb88431416) (w 0xebe1d788590d0e 0x101e275840709cd 0x159e14080cb0561 0x2812326c331163d))) (q (q (w 0x32023fbca83005a 0x256c50283ef08e6 0x10d44ca8a3f17f6 0x1fcc3d747f78fee) (w 0x43c23880e49087 0x1b04353806d0226 0x21c54b82e10dca 0x3d41bd878f024e)) (q (w 0xa9413a82771086 0x18cc3b586f90d86 0x2144422831d0bda 0x184c4208625003a) (w 0x1b44b680de80db 0x31c06087d1066a 0x1b63fb80a91506 0x1b603687b510ad)))))) (q (q (q (q (q (w 0x2a1442b40e59866 0x10d45fd410f8c26 0xeba087c06d021e 0xeba089c49f1446) (w 0x171c35c8495171e 0x10d40898a0b0c86 0x1fdc4b680dc8227 0x4943d4437b80da)) (q (w 0x25e43e887af158e 0x44c42b837b1276 0x1b43fb843517f6 0x43c0728859066a) (w 0x51c5d9836c821f 0x21045f780dd094a 0x1ebc4218ac7024a 0xcd403687f712f2))) (q (q (w 0xc9408788550c3e 0x101a036c0e510b2 0x1b43e884c1026a 0x43c07283630d36) (w 0x215a036c37b0c9e 0x1b621a806d151e 0x9a2072c69913fd 0xea459c410f8c26)) (q (w 0x9a63478b368227 0x1a044c2822f1341 0x50427243358c82 0xcd634383348283) (w 0xdb639989010fd9 0x19e09f800b00cd 0x196c2fd884f0e2d 0x1abc480873b0cae)))) (q (q (q (w 0x1d843af80a30df2 0x14d431986ef0ed6 0xba413886250c26 0x21742fe873c86f7) (w 0x24043b586af0c36 0x188c33243af8ec2 0x8e01183a2880f 0x1c52238c1611165)) (q (w 0x17bc30a848f14ce 0x246c4b886330be6 0x188c381870711fe 0xc7450e886e8c87) (w 0x190c572836f059a 0x239441e8249050e 0xc5c352465b82c2 0x10fc32546658642))) (q (q (w 0x8be11782b4887f 0xefa325c1a3145a 0xb0450e46b98196 0x9e427984390c22) (w 0x1424108829a8583 0x68c0f9829b82f2 0xb0400b827909e6 0x7cc35c864a8d83)) (q (w 0x14a4293840f0536 0x4400b82c10d82 0x2072008c27909e6 0xb060ab815d1132) (w 0x10dc64189b50029 0x12c15a82c50c22 0x7cc13c8523077e 0x16ac2798b4d176e))))) (q (q (q (q (w 0x278c1cb42c58b62 0x157c39845238a16 0x14a40d3852302fa 0x16ac2798011058a) (w 0xe640be8522858b 0x13cc2938525034e 0x1cba1ccc5ab0022 0x148c0be8525904a)) (q (w 0x171414d88ae8abf 0x14a4025864b056a 0x9e4279855f034e 0xb141cc85ab0022) (w 0x2cf4502429b8732 0x13cc14d80110a46 0xde45b9895a8023 0x7bc0ae881d0582))) (q (q (w 0x10d4308801102b2 0x4627982790536 0x440f7c3bd07fd 0x2072008c4f30536) (w 0x3134513429b82ba 0xa6c2908279151a 0x8ba160c0110aa2 0x9e40f986710346)) (q (w 0xb0400885510536 0x13cc13c86a9099a 0x30c531422f8172 0x2a3429242c184f2) (w 0x8bc00885510582 0x133447186aa8023 0x320c283422f84f2 0xb1623188b28583)))) (q (q (q (w 0xeec5f543999182 0xe5432943bb834e 0x1d2437e86dd0726 0x172c1f281fb0b52) (w 0x2c1c20184690432 0xda431989b716ba 0x1d843bc8aad0ce6 0x1bac357891b0e0a)) (q (w 0x184c327861f0dd2 0x267a1c9c2dd0c6e 0x8642e4840308d2 0x187c1b48aad0ce6) (w 0x1d7c48d876b0e16 0x2d741f2864f160e 0x184c16e89b70c6e 0x1c721cac7611202))) (q (q (w 0x22521dec4890926 0x91c18643ff84fe 0x136e09a84da8a43 0x195456683e51339) (w 0x18dc30f8613104e 0x1c2c31b865708d2 0x246c3b089010ed6 0x184c30f86330ebe)) (q (w 0x148e4028b1f0806 0xedc25f83d91255 0x56c40885af0a56 0x4c476815d103a) (w 0x57619d8017001a 0x18840ec8b9f0685 0xa944b082a687b3 0xda40fd86548a57)))))))) (q (q (q (q (q (q (q (w 0x1dcc4db41fb85c2 0x157e18f82e306d2 0x178a2d4c8351745 0x1fe414d45ab8d22) (w 0x90606382408b8b 0x31aa046c1e50119 0x52439245c9826e 0x178e32386448b97)) (q (w 0x682308c61b1261 0x10ec49141a18c56 0x117e21e845e8877 0x2bd22a1c4cf0a85) (w 0x1a1c2c646458c62 0x192e30d873c8b1b 0x2d1a329c0c318d1 0x28ec26946718aca))) (q (q (w 0x17b631285ec89a7 0x255a117ca3b045d 0x18bc42746878c32 0x6e629981b88d53) (w 0x2282071c53f01c5 0x18c405945338c3e 0x2b631680ac8167 0x21e20a6c62b0299)) (q (w 0x18b6461886308f2 0x1aae459853b11ad 0x1ae646b85311199 0x1b06430853b10cd) (w 0x5460a88b6d0209 0x8ca082c8f90209 0x191c64942338ac6 0x14f446b46dd8d1a)))) (q (q (q (w 0x16de45785b68dd3 0x1bf60ae81e3115d 0x181436c82210a4d 0x106621184188443) (w 0x1b663dc853b0f7d 0x1c56459854b11c9 0x20f238bc00f0a49 0x2692392c8b30a9e)) (q (w 0x184c173810f03fe 0x1d84480876b0d5e 0x1cf60f08a6e8e5f 0x1d2631c84690cad) (w 0x6da3b9c63713ed 0x12fc609478f9642 0x122424985bc8f5f 0xb2e34982ca8fa3))) (q (q (w 0x271427284230d35 0x13043e68a388fdb 0x30840b088b88f9b 0xa9452f828c8fef) (w 0x12ec40047f984e2 0x139c1f584ea8977 0x182630489369003 0x2b2440ec3a91409)) (q (w 0x1be439d88fc904b 0x1fa241ac76b0ebe 0x269c5d648418662 0x211613083889087) (w 0x9aa056cb810159 0xe1c1028a17148a 0xd62135c3410712 0x2e4335484982c6))))) (q (q (q (q (w 0x212e5ca89b28cd7 0x2532335c66b10dd 0xb9630b89a505ca 0x1caa426c68f1655) (w 0x2ed2395c0c50176 0xe62427cb550c1e 0x256c1cc48518e56 0x99a42bc49310ab)) (q (w 0x140c2cc42238446 0x111c11185e70bd2 0x316c341890906ae 0x108c34684c30b6a) (w 0x17cc2f8851a8447 0x6343128a730c66 0xa844128bc684cf 0xeb423080a90e56))) (q (q (w 0x63431288e904ce 0x30cc05485ec84cf 0x196c12488c106de 0xa7c18e822311ca) (w 0x20f44c1885701e2 0x88e08588850e4a 0xa6432d89bf14d5 0x230433580c313fa)) (q (w 0x21bc5f7822f04f2 0x1f1c41081250446 0x215c07884c30e4a 0x125c2a088851306) (w 0x212c06c422390aa 0x20b2281c13518ae 0x88c0a486910406 0x215c07888210986)))) (q (q (q (w 0x88e28187e91306 0x36406f8b9510a1 0x21bc13388d68a37 0x23045f7843513da) (w 0x1e8c19289c10c86 0x5240a384d9110a 0x1c9411188e90a36 0x215c0788287107a)) (q (w 0x140c3f488551306 0x2b2435c87a88447 0x25c43a288e5111e 0x317c38187071236) (w 0x23ea133c88511ae 0x251c13388e900d2 0x20840a484e10e7a 0x234c3d1812313da))) (q (q (w 0x12f45d0886f0f8e 0x1a616682c51182 0x2f34034884301bd 0x281421a84bd0772) (w 0x1fa411182c51182 0x3c442a84970a06 0x31ba034c98310ae 0x1eaa015ca3f0056)) (q (w 0x48e16680f18242 0x88e05d843d14f9 0x189431989731381 0x13bc39b4267863a) (w 0x22e221ec6150a62 0x17843a745038022 0xc36125830c8a37 0x1462036c06d06b5)))))) (q (q (q (q (q (w 0x112a0c4c59f0312 0x12f408c435b874e 0x12044134119876e 0x167e34885e2874f) (w 0x21122f0c31b0d49 0x1a3c62945ed8d1e 0x29cc5a982a08be3 0x1be418f818d0a7a)) (q (w 0x125c0a045f38ed6 0xc7409389768283 0x147c1e046438c4a 0x11a28fcb750182) (w 0x2e5456840478822 0x256431085028823 0x1be436d878e8a07 0x130c51b465b830e))) (q (q (w 0x1ae6389806c8cd7 0x15da389c2e90f25 0x15de2d784f30aa2 0x1224392c4b91255) (w 0x1cde429806c8e57 0x274217ec2fd00d9 0x130c5a743e187c2 0x108c5a747458972)) (q (w 0x27fc27384eb0912 0x10ec48580148e9f 0x13cc2a88bb68877 0x209632386808f1f) (w 0x7c2421c69312fd 0x1aec05387c30636 0x9c0b686cb0d92 0x3ae24880ea814f)))) (q (q (q (w 0x100c4a8833d1691 0x229a0f8c8f10ce6 0x30d443c433d82c2 0x187c311885b110e) (w 0x12462a586330c4a 0x2bca35dcb690a49 0x31c5088bfb07de 0x212e2318879086a)) (q (w 0x2bca1adc49306b5 0x10d44f6835b1306 0xf5405d8a1090a3 0xf563fd8af30876) (w 0xf5221dc0c516d1 0x10d44f6885107de 0x1fee21a83ee87ab 0xee2428c46310f2))) (q (q (w 0x276c5178af3094a 0x2a3c44287af110e 0x4d434a4853886a 0x12f419884610faa) (w 0x221c34d8af30dee 0x149405d822313b6 0x12443af891b10a6 0x214454788850c26)) (q (w 0x212c42d85c7086a 0x118c43c83d510fa 0x1d3409a851e90a3 0xc4c19884a50faa) (w 0x147e43e86f7145e 0x19f42a0c54100d9 0xdee24084e106f6 0x44c4bd8559037d))))) (q (q (q (q (w 0x37c09f8a2906f6 0x20d40c6882b00b6 0x2a457983ad081e 0x12fc619869f1822) (w 0x1d7c48d851f110e 0xd6c44286130922 0x21f442880090f6a 0x212c42d862507aa)) (q (w 0x21e421a854b10e6 0x2e52089c5c708c6 0x2dc29240d381a6 0xdee0a18c04837f) (w 0x12043288c910895 0xa9c10d8af887ab 0x86e13886251226 0x1492248c16111c9))) (q (q (w 0x43a28fc0cf0196 0xfd42cc421d843a 0x185c174821c8b33 0x188c31088b88ca3) (w 0x10c02082b28d3f 0x1a640a489fe8083 0x2fa42de484b9162 0x1ba428c6990bc6)) (q (w 0x29e43cb806f9026 0x1e0c24084850d86 0x22d425888f1123a 0xcfc1a081f50fb6) (w 0x22b44448313066e 0x188c26b88b30c26 0x22f416689670f72 0xbc219fc699100e)))) (q (q (q (w 0x200a178c69911ee 0x18cc29687fd1532 0x13ac4b88413081a 0x1f4432b84230eee) (w 0x20c431b82f10902 0xcfc4288845116a 0x212c0a488bd059a 0x22c434c88a70c46)) (q (w 0x135c4598613100e 0x27fc40b85bc85e3 0x1a641788149147a 0x18444a842f19162) (w 0xa260ff8288867f 0xcce195833312a1 0x40a209c161116d 0x40e47a85090422))) (q (q (w 0x62308c04b023d 0x17f45ae443f887e 0x212e25c8824900f 0x59439983d5108d) (w 0x211e17086e687ab 0xa32428cc310fbd 0x12043434807900e 0x147c35d46879402)) (q (w 0x21e45e488c08d77 0x1ccc48089a290a7 0x295a42ac5750c32 0x1541cd48578b5e) (w 0x24f242cc0d7177a 0x2226244887393da 0x362447c2dd1835 0x85405941bf837e))))))) (q (q (q (q (q (q (w 0xcfe4fc833e912b 0x2f9a450c0c50a49 0x13e442a48d38b76 0x9c4136436d86da) (w 0x8dc49c858284db 0x1bfc4cf874703ae 0x19cc23483e50806 0xa141c241d7927e)) (q (w 0x168c2d081fd12a2 0x19dc2f785fb0c7a 0xa7c03581a10cea 0x277c27641a18c56) (w 0x75c5ae41fd892a 0x1de43c189b7160e 0x1ac315863704da 0x186c16e8271053e))) (q (q (w 0xa164508ae283af 0xe1637c8b8701b1 0x2b8a27cc3bd09cd 0x3152142c2850176) (w 0x30458845ef8266 0x240c52688de8c7b 0x1d1e21b8a128cef 0xdb6480857506d9)) (q (w 0x6fa0ebc31f03ad 0x4c60988ba71722 0x2d520dfc64f03ad 0x3c62541d78c16) (w 0x2286549883c90ab 0x23b6222897b18dd 0x1eea450c8a11055 0x1c5a47ac87905c6)))) (q (q (q (w 0x215238bc019002a 0x16843304855802a 0xa0e141843e8b43 0x1c5a21fc31d1135) (w 0x13b4273842b0972 0x252432a414b8296 0xa3244dc61b05ce 0x9c411d89b701f2)) (q (w 0x2fb247bc2e30c36 0x63439f48f9892e 0x178618a85e08e7f 0x1b22d4c5a91009) (w 0x2e4c03642fb85f6 0x23f62978b0291f7 0x1b2481cc831671 0x181c2234297852e))) (q (q (w 0x13b426183bc9213 0x247641f869109d6 0x13e625f854309f1 0x20c427c84631065) (w 0x52441f8691123a 0x20dc2ce85a889f3 0x11122d4c83b09f2 0x24764f68831877a)) (q (w 0x24723fec4350ffa 0x22843db491d886a 0x1eb441e86131056 0x16a434c8a3c9143) (w 0x228427c81490662 0x301c3e745a9907a 0x1ff44ad84970b52 0x10d44188435151e))))) (q (q (q (q (w 0x210e21488428b53 0x248e1e884c91321 0x1b213ec27d00d9 0x162c1654931943a) (w 0x24de0b088dc8597 0x1eec24b81e70e59 0xb345c9806d05d2 0x18cc3b089010cae)) (q (w 0x125461341e78c26 0x37a49cc1e71182 0x252624a89479486 0x1fb4413849711e9) (w 0x24e400789491182 0x1294233891f06b6 0x187c334846908de 0x129c25587dd026a))) (q (q (w 0x230447a88269293 0x35c0168b8d0e5a 0x22a49cc61f1272 0x1ec1e78a8f013e) (w 0x1ee09a849509ca 0x1ea045c3e91719 0x22c5a789491272 0x202c234846f08ce)) (q (w 0x1534252849509ca 0x1f7409a8453117e 0x202c4dd84a70956 0x247c06c407b894e) (w 0x1cb408480310117 0x27e3ee8135092e 0x27c3dd82e911f5 0x23043ee8135059a)))) (q (q (q (w 0x18cc2a788a6813f 0x1d243bb897107d3 0x12ac4608613013e 0x1ee03d84a70c3e) (w 0x27e2e586910a85 0x1b2181c30300d9 0xa54036416f82de 0xa6614c806c852b)) (q (w 0x1b2176c2ed00d9 0xa7403642f985f2 0x5ce0b9806c853b 0xc4213cc27900d9) (w 0xa4c0364311850e 0x9ee13d806c8527 0x1b20bac17500d9 0x5f4036417982f2))) (q (q (w 0x5fe143817e82fb 0x1b20c1c2870305 0x27540364305860a 0xbce179806c88cf) (w 0x1b2237c9a900d9 0x27f403644cd899a 0xbd617a806c8eef 0x1b246dc8db00d9)) (q (w 0x29c403649399462 0x237e46f806c9293 0x2a524a8ca5900d9 0x2a9c0364957850e) (w 0x80e101806c92c3 0x1b24b6cbd700d9 0x2f740364973979a 0x25fe621806c92ef)))))) (q (q (q (q (q (w 0x1b23f8c7f100d9 0x2ed40364985934e 0x2676546806c9323 0x1b20f5c28703d5) (w 0x134c03647e58fca 0x267e52d806c89a7 0x1b21a6c34d00d9 0x18c03648819102)) (q (w 0xc1e183806c80c7 0xc2a4d0c2871629 0xa44036430b850e 0x268e4d5806c8523) (w 0x1b24a9c95300d9 0xa1c11940118022 0x8be117806c8467 0x542082c2870209))) (q (q (w 0xa1c3f94151850e 0x15862b0806c850f 0x1b2034c06900d9 0x31bc03647f396ce) (w 0xae015806c934f 0x1b2281c50300d9 0x104403640d381a6 0x1e3e3c7806c8823)) (q (w 0x1b233bc67700d9 0x23b4036484f909e 0x23b62a588a680db 0x22e221fc0b1087d) (w 0x8e402845778aee 0x12cc25583328473 0x23c420184b48667 0x253a201c6370ce6)))) (q (q (q (w 0x1d9c3aa875f1236 0xe242f280d48ce7 0xc9c19686e481ab 0x1c35386bf016a) (w 0x20cc43a88b6800f 0x14ec2a785451172 0xf9403743279016 0x24043cc810f0cae)) (q (w 0x1e0c3bf8aab0d86 0xcdc47881f5041e 0x4e442287dd0626 0x1eec309888d1176) (w 0x22f416684a512ce 0x230c31b84071016 0x39434c874f0e8a 0x1be26b88c10292))) (q (q (w 0x14c45c81bd1455 0x121415b87991342 0x2ddc12e82650906 0x246c1c48657116e) (w 0xc4c36d89010d0e 0x1dac3b0875f0ae6 0x20cc3198651163e 0x101c461863700de)) (q (w 0x1eec2528745059a 0x259c072874f117a 0x1a64446880b0292 0xc9c26b88c10c26) (w 0x2202037c8bf05e2 0x22fc405806f0292 0xd04348882c80df 0x12040f341398986))))) (q (q (q (q (w 0x2f2c40f8b011486 0x1bc2e380d90482 0x135c4608637080e 0xb5c40f41bd9186) (w 0x83e61887dc83cf 0x6f61b1896f0379 0x52c120803f04d5 0x81438b849306b6)) (q (w 0x4e41c383890bc6 0x171c0de83410d22 0x202c1b1896f00de 0x10e45d88730807f) (w 0x25bc22584450752 0x62c11c406f86c6 0xf14365835902da 0x18e42bd87e30dfe))) (q (q (w 0x105c32b86590146 0x125424b88c10f76 0x1c5c1fc806f0902 0x223445d84f5149e) (w 0x1d8448086db0b8e 0x1dac357828b004e 0x9c430b89590c66 0x1be01f88630dde)) (q (w 0xdb4460869703f9 0x171c1b1896f116e 0x256430b86330ec2 0x23a037c06f007e) (w 0x320c212807904a2 0x1fc4503849300be 0x34c39884110fea 0x207c06c8bb11376)))) (q (q (q (w 0x202c03788fb0e6e 0x1be4c1836312de 0x3ba0a5c6170af1 0x320c50241bd88ee) (w 0x11241fa850c8473 0x9461d2860f0526 0x211a066c5f50199 0x144353426b85a2)) (q (w 0x24044034051847a 0x195a149c61b0dd6 0xc9e31b8913132e 0x201458f848303d1) (w 0x121441341e9904e 0x2daa0f4c2e303d2 0x1be439d82a30bfe 0x2dc2196c76b0ebe))) (q (q (w 0xcb219bc3ad0a2a 0xa9a196c18d0c5e 0x732153c18b015e 0x24aa1acc1d514d2) (w 0xfae25f85cb07d6 0x20cc30b862507d1 0x309416c8bc287d3 0x30020edc6af03b6)) (q (w 0x160a1fac27105b6 0x186c32b8b5d07ca 0x202c3f2441185ba 0x79e3f881e688ef) (w 0x260c52785ab169d 0x11de23b880b0e6e 0x263a26bc96f11f5 0x20cc20386130a9e))))))))) (q (q (q (q (q (q (q (q (w 0x145645388c30c6e 0xb3423b81e713c2 0x2ec20f3c2fd1182 0x252439882fd92de) (w 0x135c0f3860f0872 0xcc419341e790f2 0x152c03743278c2e 0x1a443a788bf09af)) (q (w 0xba419388c30e8a 0x1eec46080a9123e 0x125406c886312b2 0x202c4b7803f1376) (w 0x12041f788a710f2 0xbf43988439088a 0xba428a42fd83ce 0x29fc3dd88c113ae))) (q (q (w 0x1cb45c68bcb01b2 0x79c43c896f007e 0xea448489f10902 0x25144fa42fd85fa) (w 0x120417b432791d6 0x15e618e87dc85ef 0x25d22c1c43916a9 0x29fc06c45ab8bc2)) (q (w 0x178e02988a68bc3 0x80a17ec2fd116d 0x204c48942039016 0x1796312876b0df2) (w 0x23b4319463987d2 0x18e42f888bf0bca 0x185c18986251016 0xb5431d86e28bcb)))) (q (q (q (w 0x17962f282028be3 0x8f446080e10be1 0xb94582816302a6 0x244c15381870156) (w 0x25c437c86af135a 0x22ec41983e90ed6 0xc4c312888d1016 0xd1c3ee815d03ea)) (q (w 0x1a4453040e184e2 0x80c2f287bb01c2 0x15dc45f41539016 0x20cc2a6853d0dae) (w 0xbfc07087ba8407 0x202c1a281530e6e 0x2acc45f40e182ba 0x3194296854b06b2))) (q (q (w 0x82430b80e1114e 0x1cdc1ba83730422 0xc4c0ae834502a6 0x386312829f1016) (w 0x54e166806f114d 0x54c11ec691070d 0x230c07085ed117e 0x3842f688bf11da)) (q (w 0xd8c17e41539186 0x444166823c85fb 0x20cc46180e105fa 0x2a406a411182a6) (w 0x1be436d80d58552 0x22e4319818d0ed6 0xe2412989650406 0x189414f880b0d1e))))) (q (q (q (q (w 0x80e30b883301c2 0xc0445c818d01a9 0x1a2c37c86db070e 0x44431988c10ed6) (w 0x185c10188bf0a9a 0x230c07086251016 0x285a06ac1531066 0x178c48341118fe6)) (q (w 0x8d43cc811102be 0x189407083890cee 0x20cc35c88bf0a9a 0x230c06a86911016) (w 0x11dc45b40e182a6 0x230c06a80e10c2a 0x2ec44f88ad081ab 0xb5c06f40e1892a))) (q (q (w 0x202c4dd41118fe2 0x184c3db886282a7 0x38406c88c10482 0x79c40588a70a9e) (w 0x54c3dd81111066 0x3844ce85e081c3 0xb3447d40e18216 0x2a3c46040e181c2)) (q (w 0x14c48386130223 0x229c3cc854f048e 0x5f43078731174e 0xa7414b895302be) (w 0x30ba0a9c1e70a06 0x1f740be8203923e 0x80e10187dc82fb 0x1454096807d13cd)))) (q (q (q (w 0x7cc460830f0202 0x1124108865d0902 0x9ec10183a90522 0x5f44a889a70532) (w 0x202c0d88153059a 0x1f63ee81e706c6 0x267c108865d0b2d 0x269c1d482910892)) (q (w 0x5d44a8829904a2 0x40448f80da8203 0x20cc4b687f105ae 0x9bc4cd407d80fa) (w 0xa6416682d7063a 0x5d44b687f110c6 0x4840f3850312fe 0x1eda080c07d01c2))) (q (q (w 0x1eec460854f0c26 0x218c4dd8a8f114e 0x79c405846f134e 0x54e080883300fa) (w 0x91c029845512bd 0x79c2a781470f32 0x404419807d01c2 0x229c0a9c15302be)) (q (w 0x23d4088417d859a 0x184c133411186c6 0xc1c09d88c10f32 0x80c08881e68407) (w 0x218c453854f02a6 0x5f414b860f04f2 0x1f407081011066 0x2a42ea407d83ce)))))) (q (q (q (q (q (w 0xec13b80b481c3 0x14f419689990542 0x1b8433886bd031a 0xee18f876b0df2) (w 0x35205ac03f10f1 0x21e44b788630cd2 0x1b5c1e14101816a 0x125c3ff4111916e)) (q (w 0x5f62fe865482a7 0x79e3d882e910dd 0x2152101c3ed0b2d 0x19fa11ec439086e) (w 0x3fc0444251915e 0x28f44ff871c8113 0x94e3da806881ff 0x20a2154c6170c26))) (q (q (w 0x30cc06386b11142 0xb5e3f7883f09f2 0x52434c84b701fd 0xc94414882b17de) (w 0x16a207fcb1f11e6 0x12945d08829123a 0x246c3da883d01fe 0xb5c30f86330ebe)) (q (w 0x3fe60782a9086a 0x10d407f893b0f9d 0xa141de894681ff 0x10d43f785a913da) (w 0x24745d4883685af 0x129425f883f0662 0x18cc3af891b05ae 0x301c3e782a90c4a)))) (q (q (q (w 0x20c216bc0ff1076 0xb5c4148bef097a 0x30d441f42d7886a 0x92c321825f1052) (w 0x5243d6878d1056 0x20ec16b813f028e 0x301c3e782a901fe 0x1a345f440ff8ffa)) (q (w 0xb5e11e844484bf 0x3fe07f87391065 0x2de217ec1790529 0x185c60f42ff8942) (w 0xd1609a84ea8603 0xd6618e80b107e9 0xdce50483250e01 0x107201ec03d0325))) (q (q (w 0xc8c2b74193859e 0xdd60fb89a4859f 0xef625584b30789 0xe64d680391225) (w 0x32521f4c4c50b59 0x8f454743ed8d2e 0x52424a84ed0882 0x19ba1f6c69707da)) (q (w 0x1e40f943f58812 0x1b92014c3c70052 0x14614f806b00a2 0x114a03cc3b3052d) (w 0xc6c0f643b3826a 0x25c29589130d9a 0x25e31282710006 0x12742228453043d))))) (q (q (q (q (w 0xb6c3dd81ed827e 0x1e416684630b2a 0x1e616683ed092a 0x4843ee87a91185) (w 0x202c22983b30d62 0x2a40a380d8843f 0x230c12588910f32 0x229445f86890c5a)) (q (w 0x1be4385829f043e 0x22dc30a86330ed6 0x87e1f688790c4a 0x2b4447589210fb9) (w 0x87c031806d0f76 0x1514319876b0e16 0x22dc24a86250c2a 0xfb403c880b10f2))) (q (q (w 0x325c3cc406388c6 0x1e61248247117e 0x1a4c22981231789 0x4d42bc836e8247) (w 0xe8425a421f8242 0x1eec09280fd01f6 0x7b41b7807b06fe 0x230c166831f0342)) (q (w 0x87c0fe86890c5a 0x1d5403c8123117e 0x1d9c38587331236 0x1dac3b0875f0ed2) (w 0x1ac0b088bb0222 0x104c30a8625053e 0x18c07f854f0b2a 0x20bc117406387da)))) (q (q (q (w 0x1e6237897b0896 0xd6203dc59d1125 0x198a07dc631024a 0x3f6320821303d6) (w 0x22bc2e085bb0425 0x2f044d641119372 0xcbc31588ff1236 0x177c1918aae8247)) (q (w 0x167437b8a2f07ba 0x240442e875f1236 0x18ca0d0c6370ec2 0x1ccc4b884fd0bee) (w 0x195a0f5c7050e0e 0x184c62e41ed93c2 0x84e18f839483fb 0xcbe2938c150a51))) (q (q (w 0xf5a1acc5490d0d 0x16345a7437f883e 0x202c21989290cce 0x18c45343a1892a) (w 0xfc41ebc863078f 0x230c0a587ba886f 0x1e43ee8121027e 0x12541d984530742)) (q (w 0x22dc2a283631016 0x229c1f8806310c6 0xece06a88628743 0x36406f80d3123d) (w 0x3444c289908883 0x2ec4015810b12c2 0xfc40f844101b2 0x11061b1807d12de))))))) (q (q (q (q (q (q (w 0x10d45aa8a3f103d 0x6f44bb44498882 0x25cc1cb82fb05da 0x17bc502895b102a) (w 0x36c0228a20837b 0xea42244453818a 0x11045028453037a 0x7560ea80fe837b)) (q (w 0x1f220bac17501fd 0x11063d387b10c9a 0xa620adc15b1021 0x328c3dc444984fa) (w 0x115602b852488a7 0xa5a23bc13311f5 0x11345d880d912c2 0x11de23b8149037a))) (q (q (w 0xfbc6418425011d 0x260c14c8181088e 0x24bc46f822d0796 0x258400b809d0e6e) (w 0xbec0de844d01a2 0x2ec423b82ed05f2 0xe22047c14901b2 0x4c45248265022e)) (q (w 0x23e0a480d9011e 0x207c0158bb100bd 0x23e047809d8292 0x293c26e80290e2d) (w 0x16402a884f15a2 0xa6c04e881f1306 0xbec047837d0d32 0x52423b82ed05f2)))) (q (q (q (w 0x261401584548053 0x23e0148699103e 0x232404ec98501a1 0xbe42268157038a) (w 0x171438c873681a3 0x6f4226809c822f 0x27440a8338813b 0x34408b81c90712)) (q (w 0x6f45d880df01b2 0xa4047814905f2 0x34c40f402988ee 0x220405c80c30a4a) (w 0x3640148149102a 0x15c07f40298292 0x24c205808280af 0x5140f0825b011a))) (q (q (w 0x10a45ab408380b2 0x24040f6408d8936 0x74407f408f8c36 0x27610a86d08127) (w 0x34637c88951359 0x45e33f83f71419 0x8aa01bc037120d 0x246c2014131804e)) (q (w 0x6c417872c828b 0x34c0dec0b90186 0x4a402c8786838b 0x1e120e4c7a70fb2) (w 0x494093801b00b2 0x2ec406f80b90392 0x6e618812101b2 0xd8c0f181c50ef9))))) (q (q (q (q (w 0x48406f801b01ea 0x7160b087ba8037 0x32320e4c16110c5 0x12240a487250976) (w 0x7b61d6832c83a3 0x149c41c85d71775 0x56c34c814914ba 0x2cf41ce852503c6)) (q (w 0x56a10ac39702b2 0x14941cb82150aa2 0x149434c8b56842b 0xeac1cb81e30926) (w 0x856502821507ce 0x2e22115c4bf0e89 0x15a4119422d8c56 0x96e31289128467))) (q (q (w 0x14da132c029045d 0x4dc27142ed8c36 0x4de09b83e885f3 0x62217dc6210879) (w 0xa6c14241898a72 0x7062b281c0850b 0x177201cc6250071 0x2404143398ac6)) (q (w 0x20e16e89a28013 0x20d20c7c5a7031d 0x187c1c0437d8c5e 0xe5e30f86508703) (w 0xa1a10ec61f0439 0x4940a5428781ea 0xe762d185a08297 0x1e2149c2dd0525)))) (q (q (q (w 0x18540f540798052 0xcee19d882483d7 0x6e21e5c00b1219 0x187c07141b98c3a) (w 0xf9e11e844681c7 0x2b821ecc53107b1 0x4ec42c43e98c6e 0x102e318843e87ef)) (q (w 0x1a002c1630009 0xf543434007858e 0xa7c4c588e287ab 0x95e12b80fe887b) (w 0x3fa12cc25901fd 0x93407f416f82de 0x98613080fe849b 0x3fa21fc55701fd))) (q (q (w 0x155407f44558aa6 0x98e13180fe88ef 0x3fa127c24f01fd 0x17407f41c7838e) (w 0x16e02d80fe80bb 0x3fa0b9c17301fd 0x66c07f41998332 0x67e0cf80fe8337)) (q (w 0x3fa0b8c17101fd 0x67407f417782ee 0x7360e680fe833b 0x3fa0e5c1cb01fd) (w 0x73c07f41d383a6 0x6a60d881a881ff 0x6020d6c1b10359 0x6c40bf41818362)))))) (q (q (q (q (q (w 0x73e0d8855c82ff 0x68202fc1b100bd 0x158c0f841a18c4e 0x142c106817e8363) (w 0x11dc0e641f18a0e 0x55e0ab815902b6 0x56623182150e61 0x1c820adc2bd0621)) (q (w 0x9840ab415982b2 0x89c0d4415783c6 0x2b6450a86aa8353 0x6740d386e883c7) (w 0x9640b880fe834f 0x7cc13f82b0841b 0x114106c5b3041a 0x78c2a784f30096))) (q (q (w 0x69c4598ad90d56 0x8320d3c8210e2a 0x836063882109e6 0x85602d856702b1) (w 0x832113c5891775 0x149c20783bf042a 0x1aac0f1854f09e6 0x78e459871515b2)) (q (w 0x78a101c5db0405 0x7ca0d3c19f034e 0xa920f1c259049e 0x562106c31f0c56) (w 0x3e00c8015001e 0x562c383a50a1d 0x141c2c388ed117d 0x14b41d284430c16)))) (q (q (q (w 0x6624983a51672 0xefe460821d1185 0x1f6a24dc88b0589 0x137624d849d88c6) (w 0x229c45f82e909ad 0x135e34b86991182 0xa426b84dd1931 0x276226bc6910d2e)) (q (w 0x13d40a744e38d22 0xc421883ab0eb2 0x42422286e107e6 0x1cbc018c2cd05aa) (w 0x1bc2ce85a30ebe 0x1cb424b88050c66 0x1eec31b83310a96 0x230445387dd117e))) (q (q (w 0x135c27184dd1176 0x524014861704e2 0x53e4ac86970d32 0x218a1d5c4830cc1) (w 0x3620a7c14f082a 0x1d8c53243f398a2 0x112c02d84810cae 0x2e005819701be)) (q (w 0x5620cbc05b103d 0x1ee2020c0df0082 0xb4396843188c6 0x2aa41898041103e) (w 0x6f226bc14918e2 0x1cb40fc80df005a 0x30f40e944dd8292 0x217c50a8225145a))))) (q (q (q (q (w 0x68e0d1852d154a 0x217c0d184f315cd 0x15c0ac41a38a5a 0xba4005422581be) (w 0x21dc0a484d707e6 0x2c7c3af83251236 0x187c30b8aa514ca 0x18dc24d88610962)) (q (w 0x2e2e381611166 0x21dc0cb814907e5 0xfce0b088b31412 0x1e044b881a30c65) (w 0x2184005819f07e6 0x118c3ed81610936 0x171c30f86690c2e 0x22ca005c5cd089a))) (q (q (w 0x185c2318161175e 0x2c22885350c3e 0x68e64584448017 0x1c5a1f9c81304b5) (w 0xf2621a835b0792 0xa1425b83ef0e2d 0xf521e4c9ed0792 0x17406e43d58aea)) (q (w 0x44e089887681bb 0x41e166813f020d 0x30e06180b902b1 0x114605e80b702b1) (w 0x185416e86871731 0x1d84532449b8a8e 0x96a258c54707aa 0x17406f44d7863a)))) (q (q (q (w 0x3b625080ec89c7 0x11140a8860b0a11 0xea40bd879482a3 0x1cf40d682ac82f7) (w 0x9e44988b9b0eee 0x2ca434241ad8052 0x14745b5859b0bfe 0x63431788ff0e76)) (q (w 0x13e60b9846e8943 0x13f61e1836d0ec1 0x1154279817713c5 0x11144c982968a07) (w 0x1184023811e8a0f 0x74c13f81e2823f 0x2ac2e1450b988a 0x70e20681c28a1f))) (q (q (w 0x852206c1730539 0x5d414c4515833e 0x37a13ec7f504fa 0x29ec049452580b6) (w 0xffc0e941d583aa 0x7ca1ffc2b30562 0x22bc13f82b30332 0xb24050427f91c6)) (q (w 0x14cc29140a18872 0x34451a42c9863e 0xe41b487c31702 0x188c18d827104da) (w 0x34635786f90e16 0x74e0cf847703a5 0xff2004c0610011 0xb5420e40618502)))))))) (q (q (q (q (q (q (q (w 0x7060e083dc87fb 0x15ec17688490789 0x2e403042ed8cc2 0x67c22a8a1480c3) (w 0x9e40418ae4878b 0x1b14095441d8036 0x24a095c2e305a2 0x169c54e43ff87fe)) (q (w 0x101432f43238646 0x14a60af81ca880b 0x17a20c1c2090305 0x2c8a104c5b50a86) (w 0x8540ac8a1f0386 0x16ca0e1c05700b6 0xae20cdc4770336 0x1cec3b586f9031a))) (q (q (w 0x122c00742158ebe 0x1b4a245c4990573 0x2b2a24cc053048e 0x8a403f452b897a) (w 0x316c1dc874d0ba2 0x1fe25e83b70832 0xcc419683370429 0x5fa10ac76b0df2)) (q (w 0x17aa019c3d30066 0x5fe21f858904b2 0x8a625f87af17a5 0x7641a1851b07b1) (w 0xcde2a8889683b3 0x16bc50d82070441 0xcec1a380088443 0xa1438b842f1096)))) (q (q (q (w 0xa6c04f85cb07d6 0x103c1144009897e 0x12fc21a8c110d06 0x65c03080408537) (w 0x1c5a19dc3410292 0x18409c804106b6 0x1062cf83410292 0x1c5a030c1490715)) (q (w 0x3a09cc8d31096 0x27e1f5809f1246 0x7441a0c66b001d 0x31f44ff82bd0622) (w 0x5240ab813d00c2 0x3a09ec2610052 0x55e0a489ff0e56 0x74624484b909d1))) (q (q (w 0x283415ec423001d 0x1b7423b8261109a 0x163c2f343438b5e 0x31dc2f3438b8852) (w 0x2d2c12e84930852 0x12fc3038649001e 0x1b74134893311a6 0xcc41bb425d8b5e)) (q (w 0x23a446b886f0fd2 0xf4e4ff800e8773 0x139c2118489001d 0xf660a487d713fe) (w 0x8921f5ca3d001d 0x8960a48c71032e 0x106651e881707a5 0x12e625d84c5001d))))) (q (q (q (q (w 0x28f4246808d001d 0x1dec63e408d8292 0x9840308225039a 0xf644ff84b908ee) (w 0x5c411341cd8292 0x55e2618156844f 0x562246c1710a11 0x146e02b84e980b6)) (q (w 0x5bc23345338502 0x674067856082df 0x5be182816e819f 0x5b60b686c90e85) (w 0x18220cec23311b9 0x4d42638231017e 0x5b60b684108463 0x5c006801302b1))) (q (q (w 0x4e0948a96801b 0xec4057819106f9 0xff419c8292802f 0x1ef404087de8323) (w 0xa4e09f80de8103 0xc16310862510cd 0x50c1c4824d05dd 0x31c28a83fe8287)) (q (w 0x115427981ef033e 0x16ac01c872683df 0x146c0f181d2849b 0x2bec15680b90696) (w 0x16bc23b819f120a 0x1bc4214800e83a7 0x12fc5ec86050442 0xe2a177c6dd0d1a)))) (q (q (q (w 0x19f4128822b04b2 0x16bc0cf85270c0a 0x146a128c68d08ee 0xffa05bc0df016e) (w 0x285419780450096 0x1160cf84f308aa 0x21ac5af81e31385 0x11dc2d784c7124e)) (q (w 0x1282025c68d0dba 0x11742308607075a 0xcbe092878884b3 0xd2e4b480a904b1) (w 0x9b209dc13b16f1 0xc740c3825b0a1e 0x9c437c82a713ea 0x1a44004437d8c4a))) (q (q (w 0xe262c88c388013 0x962017c02f0529 0x1eda12cc18d16de 0x9643df438b9546) (w 0x966312831d03fa 0x273217ec30305f9 0x196c17243038802 0x18cc3b586af04e2)) (q (w 0x2532172c6250c2e 0x2ac0038163003e 0x1b6c1bb8969031a 0x9c431282a70d5e) (w 0x6c57240078df2 0x1dac38583af05c2 0xfec18183b4803f 0x12bc0e084a882c7)))))) (q (q (q (q (q (w 0x1b94388816308ae 0x61c0c6818b04d6 0x123c4e385fd0c02 0x1c8c3b586f90162) (w 0xb443b387550ebe 0x62e014885a82c7 0x1361bc804d0351 0x3a0d4c2710c95)) (q (w 0x1a3412f86810c8e 0xb5458941c1897e 0xde6014887a8607 0x1e421d7c2dd0dd9) (w 0xb7413643b1901a 0x1b7419b800e84db 0xcd219bc5af0d1a 0xae633389dd0572))) (q (q (w 0xcd643784d70fd1 0x88c0ac881d10c9 0x10d43d7886d06da 0x1a1431a808e876b) (w 0xb741da825b0626 0x103c61980a9086a 0x246419a43fb9822 0x85c61980a907f6)) (q (w 0x76210bcc11081e 0x23f417d84ff03fe 0x13e428f41d98c26 0x11c30883c083ff) (w 0x1d8437c8216808f 0x85e30b86330ed6 0x85a1fdc1131105 0x116c60983c11772)))) (q (q (q (w 0xfea10bc305086a 0x27e5f78217013e 0xac40e855903a9 0x111c1118159167a) (w 0x304c22e809f03fe 0x10d41e4402b886a 0xcd4442402b8056 0x1f1c3ff87b6813f)) (q (w 0x185c43788850fd2 0x7fe2c4848c83ab 0xd5a0b6c90102d9 0x10fc2cc821100c2) (w 0x19240f18209080a 0x16d40aa81150cfa 0xae421a82290536 0x1a3420c8c111866))) (q (q (w 0x11dc1774115801a 0x2fbc08a41e3801a 0x235a015c02b03c6 0x21ba08ac86f0696) (w 0x1a4412e41e38f6a 0x45448c809f0012 0x189412d8313079a 0x30cc054802b03c6)) (q (w 0x27e3b586f90ebe 0xb74346837b10b5 0xf541ac886d03ce 0x88c0ac881d10ca) (w 0x45632784350f5e 0x185c0f1809f1911 0x245e48112813f 0x27b400786dd10da))))) (q (q (q (q (w 0xd6c40e830510ca 0x88c3b081590c66 0x185c21a87af022a 0x456015854f013e) (w 0xfec24d831d0fbd 0x5641ad881d0382 0x1ebc01589190446 0x7061898625086a)) (q (w 0x1a4414d825d0011 0x1be412d83130382 0x45431286330ed6 0x153c61980a9013e) (w 0xed2004c6170056 0x62c29082e30762 0x1f8204fcc0f0f62 0x964592808103b2))) (q (q (w 0x20742ad867b07f6 0x19a448c822302b2 0xe7c3da8c0f075a 0x3c4f683f9140a) (w 0x1be4385848907de 0x1d7c39d87330ed6 0x18cc3b08901161e 0x111424086130056)) (q (w 0x27c21a8c110f5e 0x18cc3b0876b0e16 0x1a430989ed060a 0x12241f7800f0f6a) (w 0x153c0048435088a 0x2600480290056 0xc4c43b82691161 0x96c1be84b11156)))) (q (q (q (w 0x1ac61980a90696 0x7448c87db115a 0x1d7c45487b51166 0x200c319876b0df2) (w 0x1ebc1118159103a 0x244308625086a 0x962040c02b0552 0xa422288771112)) (q (w 0x1d7c37c8081181e 0x22cc40186330ed6 0x1f6c0ac87b5103a 0xac15489190446) (w 0x218431284350f5e 0x18ca004cbef0012 0x3214466402b90be 0x4ec481844b059a))) (q (q (w 0x1a1c43d4081801e 0x13243fd800e813f 0xf7a004c009099e 0x126c2fc85f7051e) (w 0xb744f9411582ca 0x142c2b3851a8277 0x6520e0c477033e 0x7662b485650eae)) (q (w 0x77e4e681df1031 0x7020f3c19f1269 0x86433841c1801a 0x85e22a85088413) (w 0x3a07fc17701fd 0x1dbc1b541778b22 0x1094215800e8433 0x8a660387d28447))))))) (q (q (q (q (q (q (w 0x3a12cc91b1539 0x1a4c42184330a56 0x3760a380dc84bb 0x9a625b84bd1205) (w 0x37c06c80bb0a35 0xa6e34c8418851f 0x1b82046c6990119 0x7ca154c2d505ce)) (q (w 0x3417941f3801a 0xbbe00682f48573 0xe6a179c00d11b5 0x3441742f5801a) (w 0xd2e00683ce866b 0xd221abc00d0df5 0x341a64349801a 0xd660068942869b))) (q (q (w 0x26a074c00d01d1 0x342db409b801a 0xdf600683f686f7 0x26ea1cdc00d15a1) (w 0x340de43ad801a 0x4460068110837b 0x74a03cc00d00f1 0x3426e41d3801a)) (q (w 0x50e00681428763 0x942110c00d0441 0x3413f4251801a 0x36006804a84ff) (w 0x12e24a826904b9 0x67c2b3851b01b5 0x52414d43b5818e 0x28c05282aa8537)))) (q (q (q (w 0x16c403f42ab84e2 0x2bc05586a080ff 0xf2639487de815f 0x12f41348493001d) (w 0xd2e485834a84d3 0x85a1e6c26917dd 0x1154293421789e6 0x19521e7c4f3033e)) (q (w 0xfbe31b89b7122e 0xbd602a805905e9 0x67c158853307fd 0x10fc07f42b188ee) (w 0xfde2138c9e81ff 0x182c28681c70581 0x95c0ae41c78886 0x80c64181c682bb))) (q (q (w 0x5243a58725138a 0x23e428d41c784ae 0x2e428d420392f2 0x8c21fec0d901be) (w 0xdca0f3c0bf03ce 0xdf42224231824a 0xf441e581bd11f2 0xf46396813f01ea)) (q (w 0x138a1ffc1290475 0x2dc06c4401828e 0x1bf2096c12d016f 0x81e12f85b5040e) (w 0x9c41468aed1349 0x10962c18158880b 0xc0a0e2c1c50f8d 0x1d8448086171482))))) (q (q (q (q (w 0x1d5c1f6887e884f 0x15940ca88e111ba 0xfb443c41958ad2 0xcac08682ba8857) (w 0x1dac16a82730ada 0x18dc30f875f1236 0x145c01e8518821b 0x9ce21588c0807b)) (q (w 0x2fc216ac16111d1 0xa32195c691068e 0x23a0bec61702fa 0x4044614347886a) (w 0x218c00488708857 0x236400488b8887f 0x69e0d3886e8887 0x2302225c4b7001d))) (q (q (w 0x1faa22bc8e90012 0x21e222dc7dd0012 0x215a22ec8870012 0x10a415e448d8626) (w 0x22ec00488e0857b 0x7260e4886e8943 0x5f2254c5951109 0x64a0bec2e70512)) (q (w 0xdd423c41938c2e 0x4c2144c2d90c2e 0x23dc44789a50072 0xb7430b831f1122) (w 0x185c397863285b3 0x1e7c245803285cf 0x13cc2a888990b0a 0x132019c6930652)))) (q (q (q (w 0x154421188d3040e 0x1efa026c68d0b02 0x115a103c8d70fee 0x2445b437587da) (w 0x2447343ed919e 0x58413944af917e 0xdd61ba845c897b 0x22d21f8c3f1117d)) (q (w 0xc2c07e44bf8012 0xc2e25f88a681fb 0x13263e480090f75 0x24043b586af02f9) (w 0xbc4430417d8ec2 0x15fc59644cf90ee 0x14fc1cb44d787c2 0xccc08e44dd8aea))) (q (q (w 0x1cec48d89f9071a 0x1d843af83dd1202 0x167429a87650c66 0x18dc30f86170b8e) (w 0x1f6c00688b0823b 0x642199c8ab116a 0x1abc3b0861702fa 0x17f44fc417d8ed6)) (q (w 0xb741b641918c96 0x25a45a2851c871b 0x185c60e41ab8356 0x229c2a288b687bb) (w 0x2d9442f81c109c7 0x22fc35682b089ff 0xf3c1e281ef081e 0x31c50883cc881f)))))) (q (q (q (w 0x13fc20788b90a13 0x2ee40f788a689ff 0x13fc2e3854b1582 0x23041d0827283df) (w 0x24613180908743 0x10d44f687d10889 0x23443d44ff89c6 0x217c17482dd08a6)) (q (w 0xe444d87268a17 0x1dfc37c86af1202 0xd5c25288f10f06 0x146c02d80950176) (w 0x189413882c70c2e 0x8ec229405b8c6e 0x8ee06b89790242 0x289437a81f702d9))) (w 0x9c11d80a91122 0x185c1c9888f0516 0x5b6463863704e2 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,51509734987502575441508606129801043986),(3,71946615464799219882285377224136007711),(4,2089175),(5,711638567696916533),(6,1148550411634073640),(7,14631420108),(8,127008962437172),(9,292188911957334104518512844817),(10,1085495068914720932),(11,113945095885357028787609607),(12,125907839557718),(13,100609676443681),(15,113948010570021857602674729),(17,1459208065542299657),(20,1581108),(21,1693485416588427380),(23,66497856856305024539598900),(24,20740892877221073140804964111775459055919042641956142351499308),(25,76473450461726245736849449),(26,623994323909329218578687262853),(27,402943173956847803154810757350397648904228),(28,1396149973036736519),(29,282116493962399353027904520016708133466542633772195870),(30,3991994022093203360272890240148300787284803624),(31,117660697682006),(32,140203840250039),(34,9408879935014238085160),(35,69521425910060841983803551),(37,139104396026071),(38,9408924972111030304809),(40,3300654586387551407578436753094382396029157380),(43,9195020328),(45,2397610524278132426187109782278345371807031336),(46,9731907624),(47,648593671881523241),(48,140750441906352),(49,1139536064412196919),(50,9408965504507206557855),(51,112710546333829),(52,16912449588),(53,1491011),(54,14765039668),(55,64684652301559051003174972),(56,35667148894162007829487633),(57,370272078236985594391291418254612587675654),(60,14765449268),(61,911162256478245238451405856785),(62,125908443381812),(63,1153054011261903055),(64,4650048415077683212736633275812990131433283625),(65,97864924012605),(67,1441187618040832017),(68,5517045693220848859899575601864712),(69,87969789296670),(70,132505581133981),(71,15385530382123178360885),(72,1085447234319876136),(73,1044926384022028328),(75,51509735024642892240254338878251638803),(76,7896026205551691227270),(77,1040457422702567571),(78,252559717098202302111119622148),(79,8458329363413712196121535206301737),(80,9372081020807310131347),(83,421967749281364226408977095987707332755477),(86,3456759802611396243640586916833859183545827332),(87,14647012062339440762884),(89,4828255632155160073100154185134072239816556584),(90,117660025798720),(91,10738720808),(97,12282159236),(100,127008022716563),(102,13208422760010325221414),(103,968374534258720808),(104,71946818293842180115027956176467173423),(105,83022322901044),(106,7896075746245157240887),(110,10067517480),(112,767568466177138680177757708338),(113,933445177628144475216412164125),(114,132504910045344),(115,999920074226901139),(116,626473226191728011716364329117),(117,986391683225870493),(118,15369609373),(120,48663618193564955478294576),(125,3210026233041367851037),(126,348491518001450541244026066679436835782709),(127,72846230033291969760895016),(128,140202094542912),(129,70126147164342885387837594),(130,5111711973284187454607561636053045),(131,120956816408637),(134,113945944534655914513539103),(135,1711437685778645052),(136,77380661434356520065622188),(137,12885827648),(138,2535588433981370869780943695421481),(139,53174312759680156535453295225940221984),(140,127008023109815),(142,38388006967747942606610463),(143,69521425950588288814538902),(145,15237582629110666403887),(149,2535563663392082582316176009052176),(150,10671595560),(152,166648580919173126),(155,1153042464778739857),(156,9445881515601169055934),(157,864776898751209525),(158,77380661429853469254533160),(160,122059750613137),(161,1153027620230897704),(162,562167574183416813526562373224940314279966),(165,4685941404821157568541),(166,2531914614652288398279967414757634433193747661024521240580),(167,1157542764931891358),(168,41875550220003123746393228543935094837),(169,1135028606494810165),(170,140203907580111),(171,1153061708514451649),(172,9798992004),(173,9298019304593834606645),(174,1148524020670799912),(176,2072663),(177,155095132612409018360328211991417026175621318395374347340430516255),(181,10773132750418941878276),(182,170622279315645075635706969239495104716849718776733736),(183,1139511322648936488),(184,125905692565544),(185,90718635196456),(186,125905154768936),(187,1139541013222342862),(188,125905692565556),(189,114856402251371392019628092),(190,7646777939440113735230506683187220),(191,9445818459157528158248),(192,1026915284114505769),(193,1026924629963341877),(196,108203214796074095909134377),(197,100059853537332),(199,38387896246749454301323311),(200,114859316620751256066301993),(201,1387144423317872660),(202,1720514703954632790),(203,12953100328),(204,100617059360808),(205,1085494518957334568),(206,1711506409751666741),(207,127005875298344),(208,513166913346796725143889849449263965683777),(209,120959031238822),(210,1040455772629491847),(211,76170886965371529928818728),(212,11363757329598632009769),(213,37729003268980329118183571615975312358373125955625),(214,9298194941679692578857),(215,1035927981531652230),(216,34894767858756870447681648983888226573354873077804),(218,767571185743399682469947285513),(220,1072164286016540534145626316841),(222,100615448461340),(223,314474553042879622396837797929),(224,1085494518219202600),(225,1035946124077244456),(226,117658214170652),(227,633902378433305591781753495592),(228,117659959001142),(229,792724804889280552),(230,77380624486820228376068136),(231,131957033582633),(232,1153061707037933728),(233,1148550411634270248),(234,623979814954499658091175149621),(235,15302680708),(236,1720444883825246273),(237,2654369087968549681109046117004306293529295216821600927750),(238,140204713050340),(239,2256072900093568039018618189265635848134810929226922139678),(241,118209714815030),(243,1148549858657034280),(244,172884213733463819398169838926935772872733),(245,1445714860993978404),(246,113948600771251126374162473),(247,824216463015067688),(248,70126147164355527891656745),(249,12483674284),(252,12953297046),(253,940931148534693700615275003949),(254,37783285762968656699187229),(255,8892375604550803234856),(256,933445176853336177676560818217),(257,10537320488),(259,126452159528988),(260,33854018585804027250221100),(262,11437553318590417354774),(263,117660025798686),(265,933445177628094913627862523957),(266,62644372528648775822812339073657937951),(267,1062976521021718568),(268,314473646569839811512922243104),(269,421967749342159459622661977496996930535428),(270,4686036008454570442812),(271,96721961500760705033756720),(272,77380661425349872244809936),(273,14631444625),(274,12953509928),(275,1085494519158644776),(276,118209714241566),(277,140202699489366),(278,11437553313092724973609),(279,105565398417460),(280,38388006850631809420746781),(281,1711473419906539573),(284,125908712874190),(286,14161658060),(288,100615448461398),(290,11806479219254303899693),(294,15569100425076503877217663875471642238775531739240786640912388),(295,132503030849576),(296,9408924972107942248488),(297,14429421620),(298,596749970605233053198351302801),(299,106114751766568),(300,15237582630764162170942),(301,1396149973036736534),(302,1139543211775852759),(303,140203907473598),(304,132504104607784),(305,132503030603816),(306,12282150964),(307,35062685984355792753778705),(308,125909048443095),(309,15089999660526313381934),(310,8782592879058586254662610188673065),(313,117656066375744),(316,12282388532),(317,12550823988),(318,9865429032),(319,1148518521837371432),(321,1017926779175133331),(322,1080990919061856388),(323,37782769078488709202173981),(324,96725429335512629555666989),(327,14429716520),(328,1062975421308510260),(329,1286280),(330,103366039732276),(331,12617924660),(332,11946721332),(333,16174997697),(334,12617809972),(336,1396149973036613654),(339,93696104699460626541699079),(340,14610384314609596538926),(341,421969742839352174943318755607417142288390),(344,1085494516071448616),(348,103915527053364),(349,130870721258093759498174490),(350,16175022289),(351,118209782169747),(352,8707908163813708087502),(354,16912449623),(355,67),(356,4259959615288764853431135390722284227186360375),(357,139104395829436),(359,14093884491595489222703),(362,139646433460311),(363,14765637836),(364,7708083265303965843199793524301877),(367,11806208965891655467037),(370,2150192929464553828238399742648326),(371,38388006990264838010609709),(373,140203907080349),(374,28135300469020532069232304747031250388287192449030),(375,139100905914420),(376,106115153920072),(377,9445881522745175892020),(378,116008275812489),(379,140743864459297),(380,120960171892881),(381,59380540940356),(382,1031422182813835316),(383,923341288442667153),(384,11363487112521276694548),(385,14020088509750529450037),(386,15436529783),(387,16979828788),(388,5152281742740121736583994464714894),(389,8456421448),(390,11806479219254303629329),(392,9298010295745312423989),(401,115457101809206639930646575),(403,292173496529775498564542390301),(404,1085494519158989007),(405,140203706032287),(406,113945095885355379990126633),(407,35667148894162008299266077),(409,4649083965812997685278),(410,108314177495172),(411,1148550411634647246),(412,33853944789819433645621292),(413,140200686051368),(414,16980295752),(415,4237311749177297981555786200275051154778791982),(416,9445881516150052454560),(417,9445881516150924779560),(418,140752388227231),(419,15385552900121315213365),(420,105015642783903),(421,968389382498304132),(422,9408623198495705374772),(426,10804772892),(428,140204712509597),(429,1679493),(431,1139548160853377244),(432,9371806280889344049310),(435,140202430685341),(438,15385147569556574478396),(441,38388006850631809420754975),(442,69277554753600),(443,11437445230550093045801),(444,125351036977204),(445,9445881516150320717996),(446,950345843105480849),(447,111225344855152481691770897),(448,4686036008454570442844),(449,140204712583327),(450,15975601013596201869365),(452,1148557008570122445),(453,5111553492475164001366964493869085),(454,126035128889807458127061045),(455,531486885685272643),(456,1032478867289171909012273487901),(457,93394205601230858849075253),(458,933445177628094913627862581301),(459,4686036004056255078429),(460,16913186940),(461,14765047940),(462,314474553079813667132507963450),(464,132505513459798),(465,1459208065542299652),(467,995365345026703420),(469,2535581007851997329148947311476765),(470,157),(471,309521886338902306918628737060),(472,106115154288668),(473,7896075758342067175510),(474,127008022913064),(476,6288175926842787762340842975961129),(477,9408879933364500881543),(478,123315119551120690450546719),(479,628949710179337841771832590396),(480,126457663250566),(481,206716105719909),(482,1040457421293019176),(483,1139536064412303415),(484,1026938924822200350),(485,66498963746530484617977989),(486,125908712874167),(487,1071983720276615208),(488,990905729757192337),(489,1153054010389414048),(490,126035128889807458126962729),(491,1139536064413089878),(492,140753663410369),(494,940927525594490895379229745202),(495,11363649245956354228265),(496,14020088513050675093573),(497,1657386792460492841),(499,13826097348),(500,945882908765635709908103430191),(501,9445818453110684221600),(502,125352782102614),(503,63140905975323240306303680113348673564),(504,1139536614168330326),(505,1396203849576276021),(506,1044962122311278799),(507,4888573283318027548572236979077265),(509,16107700288),(510,12282232872),(511,314474552821352054828417916945),(512,1187880),(513,519972560685220444057103921903401056059422),(514,762606125262420089547515904006),(515,17047404663),(517,37782141889190203077427231),(518,103363018915880),(519,8523427186981311529000),(520,7708216907519667890909367100678188),(521,139103523487844),(522,12214526006),(523,15385147558008279416877),(524,140753663352992),(526,96720817640513391863169065),(530,15301918852),(531,1697964820047290421),(533,117656200593472),(536,10469695516),(537,2072795),(539,1139543211238670422),(541,127008023134343),(542,1148518522240204950),(543,100064014549046),(544,628928551911639402836749172764),(545,126452293746774),(548,11007057972),(549,122609976590540),(551,15301640279),(552,10671546500),(553,125354795409436),(554,128108608659496),(555,138546921832534),(556,118209782218888),(557,86869875015710),(558,105561572687936),(559,14430027923),(563,103366375276596),(565,8781695141208057888974),(567,12282265652),(568,8322211912),(570,1085494519158907076),(571,132506789404712),(572,11806488200064943972400),(573,14430101639),(574,38387674885799675508809745),(575,16980418766),(579,32039965719552235623956508),(581,16980353230),(582,9445881516150925058111),(583,11437373174605322534943),(584,131949717749847),(588,89464311009560253713162257),(589,4612217498713117335593),(590,10603913246),(592,8456593494),(593,87965762306064),(596,117660630089792),(599,131949851967574),(600,4612217505312603021353),(602,262472003637517751443241058334),(604,1153044113844863135),(605,140752186507423),(606,139102583226432),(607,14429438024),(612,85770363387932),(614,11946795060),(615,61577483518006),(617,139650258878516),(618,11806208975238309601309),(619,7708197100479039342841568797958221),(621,14698545311),(622,4686036006804832821277),(625,125358687723606),(628,80273543839784),(632,111225787599526599590420497),(636,100614239846440),(638,4612217505312804741180),(639,1040456865295286344),(640,107599010140684363212816420),(641,127008962027560),(642,8117499742019411763350),(643,114855701297610190945681460),(644,15369691319),(645,68916704380993242558603317),(650,8523364136588206456872),(653,9799016488),(656,11806479192864413949969),(657,21104030011616605112678070520719589436),(658,10738507816),(660,792724803009445925),(661,1153054010523705551),(672,1148555906574942260),(687,314474553190408538990240464925),(691,118209782268051),(693,10804772880),(696,421971238626495623837783361260723659489286),(704,9408924972111030304974),(713,140752253591647),(714,139102583783488),(715,1135039063399170220),(732,77380144848943670346776751),(734,119860593524808),(740,932349587141869713),(742,15435874391),(743,7748791630851748451635522859499567),(748,11806488200064943915055),(761,933473892936837304670130462761),(769,126035018231867610875183154),(774,124807321936022),(798,118211393142943),(802,11437373169107428777991),(806,4686036001856560750623),(809,118209782218887),(812,1711436585126035516),(816,309519165997544756919495245870),(818,14352044306644888551455),(821,1153061708514320544),(824,33854018585804027250196524),(825,113945944534685604750417968),(828,15237582609869884022815),(829,9408974517204690960591),(835,126035128849273409461723177),(842,1153047963343839392),(846,16980304065),(847,15436791927),(849,1080989263283986504),(850,1751958533056086060),(852,886458763716739102561779728391),(854,963883583311110295),(855,3547445),(857,3318031),(858,3481873),(859,3547409),(861,72544072541029185182908548),(864,126456051867702),(871,3252519),(873,10920936392637465042952),(876,126454307037212),(877,3547433),(878,140203907670235),(879,1153039715999678609),(880,1783483730447679532),(882,1819512527466643500),(883,1842030525603495980),(885,3416373),(887,468407350286786580),(889,1114145),(892,3547447),(894,140200551833772),(895,14942340130748496445506),(901,3547457),(902,12728730841903350251586),(905,11363757329598631878676),(909,21104029996757999467943174895263260718),(915,419247151880939454853230208444748456411142),(918,1605789),(920,963850593599782998),(921,3416421),(922,4612172464368527114300),(925,3383655),(927,89464680079549716725309476),(931,1794205),(932,14020088509750731038780),(934,14430027935),(936,657599221734383657),(937,2535603292889062655211326757535792),(938,3481969),(941,11806425149670295044137),(942,1044962119425319062),(946,572025879736934462),(950,88521222651934),(953,14020097521898996146268),(954,38387674926353513772736529),(955,9298023809293376258100),(965,864791743903596608),(967,1085494519158644788),(969,1387141674270367764),(970,114856402354971225879380028),(980,38387674885799676314124319),(981,35667591791666760671166496),(986,2072791),(987,35062685984358542472372253),(997,1139543212446818480),(998,1153039715865460895),(1000,14832746568),(1003,140752388227265),(1009,37783470270965980770877486),(1014,76776087704462179656269984),(1020,422001315452576165707069833738180110762004),(1021,1761485),(1023,1134992872366907445),(1024,140752388202656),(1025,15301681193),(1026,572025879535616062),(1028,3837341632337058996253),(1031,1144032512986611838),(1035,140752186957984),(1036,96718677764131257546350633),(1037,14429716627),(1038,15369691269),(1039,1581192),(1041,17047142519),(1043,572025879132864572),(1056,9297870651718048931895),(1064,125356607307806),(1065,623986464415239727803475075113),(1070,114852565098911132782436397),(1071,16107995241),(1081,1040456872879644882),(1093,4686035992508094652447),(1095,11363757335096324431892),(1096,11437553318590417379350),(1101,114859316620756203868667949),(1102,1153061709319733421),(1103,13135216812939207835715),(1105,122060489285767),(1129,1153061707843231934),(1141,11806208974138932191261),(1142,117655328333910),(1143,11363649248705133297709),(1145,14093884498192558907423),(1146,7896071240446439505981),(1148,1286291),(1152,3416445),(1155,35667591791657413547163656),(1159,2056412),(1160,140754468831452),(1162,11437373172956055117855),(1165,3383679),(1170,314474553190408538990575878175),(1171,1148548761762881695),(1174,140202498072735),(1176,12617965620),(1177,9445881521099398504638),(1179,8322375767),(1180,97867273379892),(1181,14430126239),(1182,125358957019342),(1183,14093884498192558989367),(1184,38388006850631808615440401),(1189,10804756496),(1193,12617670708),(1194,8195039304452853096163089016373292),(1195,1135011021691519029),(1196,14362787959),(1197,1802455),(1198,11437553330685045284895),(1201,16980263069),(1204,93696104915636158239940630),(1205,287221736372624968617094840352),(1207,117658549403712),(1212,10537320584),(1214,116010759012502),(1216,17114833084),(1217,219),(1219,12953297032),(1220,118207634505758),(1222,11437373174605322559519),(1226,14899929238),(1228,11437553318590417354790),(1230,125906363392052),(1234,11363716799950899028004),(1235,14161313844),(1239,11437553318590417379366),(1240,14094442945647475408958),(1241,1134994527406293116),(1246,8855464076159572877366),(1250,140752254001312),(1251,11437373174605322436639),(1252,309521886338974364513270726688),(1253,37783433354935644281241632),(1255,17047003262),(1257,13577312602188096593959),(1266,8855148793948214386743),(1268,89464237222577360865640456),(1269,118211593625623),(1270,127008023134415),(1271,13825777797),(1272,15369732229),(1274,93696104744499372399837215),(1275,14020088513050473963612),(1276,14020088513050473570349),(1277,4503234731298638601069813579309198),(1279,140753663271072),(1280,126038633730647414276530217),(1281,990910129414660256),(1282,1761476),(1284,14093884498192089227295),(1287,111225344855152482161532969),(1288,14698602646),(1292,9371891814639795150901),(1300,10805051420),(1305,14093884498192089145375),(1306,29233467219286267020100236437038163127508077264902),(1317,122060220211335),(1319,1876173),(1320,15435898921),(1321,1581206),(1322,1044962122310688903),(1330,1693422187287814185),(1334,314474553190408551085539557407),(1339,14429872287),(1340,140753663393937),(1344,38388006850631808145678353),(1348,11806488200064071442464),(1355,35667591791666760805482528),(1357,12282232991),(1358,14093884498194169970750),(1359,9297978754048064987190),(1360,9298194926832661831741),(1361,1134992872836702269),(1362,16106987561),(1367,2576128491667288936085707345477676),(1371,1144014365272825887),(1373,1080989267109158966),(1374,139653278580841),(1375,125354929627166),(1376,15301746793),(1377,125356540239926),(1378,1135039062794535017),(1380,16913301621),(1385,819741998432395327),(1388,138553766936681),(1389,141303418421312),(1391,87421308928054),(1394,11806425149670160670752),(1395,76775645027646455489609894),(1400,1139542661549391900),(1407,1657386792460812368),(1411,1711506404651393084),(1412,14020097521898996146236),(1413,15302434957),(1414,8412706204990915739805),(1415,1711436585663029340),(1420,933445177517486532621052477519),(1422,13134604256868827963428),(1423,572025879132880958),(1426,14020088509750529499195),(1431,107598678058756989990314020),(1432,1720444884563615838),(1434,12885614656),(1436,14765711556),(1437,11806488233050628382752),(1439,11806479192865621934111),(1441,17047535735),(1442,118203875909655),(1447,981902380337037398),(1452,314474553190408538990576066592),(1454,14020088513050138124341),(1457,1761373),(1458,15436906601),(1460,1040449725516660871),(1466,122060220399751),(1471,130307430326404),(1477,11437661434119002185778),(1478,2072772),(1486,1044961022799061125),(1496,1310855),(1500,16108011625),(1503,14093884498192559169598),(1505,262474118076930293647676858374),(1511,1794203),(1516,9445881521099398504670),(1517,122060555944017),(1529,131953610006582),(1530,292173496529775496914805170198),(1533,118211594543254),(1534,140204712976591),(1539,1761439),(1541,140752387186721),(1543,1761437),(1553,1071984270166999175),(1556,1720477),(1559,1302678),(1560,1499295),(1565,17114833132),(1568,9408663734191356371094),(1576,100615448461384),(1581,140753663410321),(1583,11806488200064943783967),(1586,48361386738661297983250485),(1590,13577312602188096577573),(1594,122406174444905658178387972),(1598,140750441922736),(1601,125908712800453),(1612,17046683735),(1614,8781690634858375987335),(1616,125357211328576),(1618,126456722956352),(1619,139653412798569),(1620,1080989267780247616)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2740116 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16c0b6881f10f5 0x2b6427f85450a16 0x24ec55f87b50662 0x2b0c21a843b13da) (w 0x138c0048abd03de 0x25c0ed405b96ca 0x48c14489af0072 0x1de43b8870b0df2)) (q (w 0x57c10b8573021e 0xb741c9828b051a 0x13d41638617063e 0x182087c63704e2) (w 0x1a641d68c7d02b6 0x8845ec415b84c2 0x64115842302db 0x43c46185810d1a))) (q (q (w 0x14b4113815b10f2 0xfc443183a11176 0x660f7805b117e 0x10ec0ac8a4f0505) (w 0x140c113843503e6 0x66e279819b0652 0x1a6463e836100c1 0x35a0edcc0704c2)) (q (w 0x30409a80c90a36 0xa1425b82688193 0x66e0cd81f38a06 0x28d200cc01900b6) (w 0x1bd41448039012e 0xe4c047828d0e0a 0xb1c30b831f05ba 0x21f211dc63704e2)))) (q (q (q (w 0x10d411d82838536 0x235a11dc8d109ea 0x2354433823b0096 0x16c00c84431172) (w 0x12e476801983de 0x36405d851b130d 0x2b040f9804a80b7 0x2ee2025c0190b8e)) (q (w 0x6602580190b8e 0x2fc29183250fb9 0xb1c12882b11186 0xb7445f88b91176) (w 0x11ac1ad81d68097 0x1b742d7867b001e 0x256431982131186 0xb1c30b804b10c6))) (q (q (w 0x22fc32788b908ee 0x1840c181cc8097 0x60e1308699032e 0xe84025810110f2) (w 0x12e00c88b9117e 0x84c1ca8ab70451 0x4060e08009058e 0x24ec3da8c2903a9)) (q (w 0xc020e6c363086a 0x1abc163814b0556 0x1be418f803904e2 0x75e30b86330ed6) (w 0x185c31981010399 0x40600481c11046 0x27d401c809d06d1 0x5a406487eb156e))))) (q (q (q (q (w 0xb7444789a5012e 0x2441182c70c2e 0x3c204ec27111de 0x1f2c27682cd046a) (w 0x3c24584290596 0x115c349843300fe 0x12841f6843f013a 0x1c2c37c86af0202)) (q (w 0x6430b86330ed6 0x240e0882308ee 0x76c4ab80608193 0x2404682610d32) (w 0x27ac12d408d8382 0x24ec3ea833111e6 0x1d7c37c891b086a 0x216c31980f18ed6))) (q (q (w 0x208c30b864f011a 0x216a080c0090382 0x7520b4c86f0d3a 0x24ec09f81490f6a) (w 0x70456d84350832 0x404046845c8383 0x6406481c10c9e 0xc9460387e6811b)) (q (w 0x1f12064c2c7072a 0x1aec00784d500ce 0x159c50887e70626 0x31c603897d0566) (w 0x2bc2033c119033e 0x2394033886d03ae 0x18cc3b5870b0192 0x19e257861f0c2e)))) (q (q (q (w 0x326329851508b1 0x324436833118c9 0x220c0a48c070fce 0x234257861f00ce) (w 0x19e02580190c2e 0xc941578a770fc1 0x4a046c0c70626 0x2341ca820705b6)) (q (w 0xb1c06380dd0f3a 0x245a186170c66 0xb640eb82068027 0x1abc480801310ce) (w 0x18cc3b587610df2 0x110c46880190c2e 0xa0c009c0091686 0x12c033808d91aa))) (q (q (w 0x19e1d687ba8097 0x52c10740c989ba 0x364292824081bb 0x9cc06e87bb027e) (w 0x23041eb88b70192 0x1e62064c8b70192 0x1cb420087bb061a 0xb743828735073e)) (q (w 0x230206ec575071a 0x22dc2e380dd03ba 0xeca080c0c91186 0x40443c896f0676) (w 0x12c00c80c91186 0xc9460387de8193 0xb1c16e83951612 0x732080c7611202)))))) (q (q (q (q (q (w 0x4c3198101076a 0x32402580190c2e 0x2d8c4fb41018c3e 0x240431b83b510ca) (w 0x187c30b86330ec2 0x21ec26e87b28233 0x120c15d81b08383 0x195c07b857b0662)) (q (w 0xba438983970fbe 0x1dac35782c709ba 0x18dc4fc875f1236 0x185c31987611202) (w 0x2ba07bc2710c3e 0xa14154825b003a 0x1e9c2528b090662 0x3dc3e084410f7a))) (q (q (w 0xed400482c7180e 0x24043b586f90b8e 0x1d7c31b81230ec2 0x7630f86170c66) (w 0x7409f805b01e1 0x187c30b86330232 0x2be3da8884803b 0x301c3f4833107e5)) (q (w 0x5a4057869d0292 0x18cc3b586f9003a 0x40430f80190c2e 0x7602580c9076a) (w 0x2ec062819702b1 0x7443e814901b2 0x115a00ec0c90202 0x128404e804b8f6a)))) (q (q (q (w 0x1dac35786f90e16 0x208c30b843f0c66 0x2760048443076a 0x5240cb880f01b1) (w 0x741f6809d08ba 0x7606480090032 0x27643c822702b5 0x32621184c302d9)) (q (w 0x84c46185810d1a 0x218c4ac8633013a 0xfc41d08455081e 0xb1c30b88b9117e) (w 0x23404ec01d0032 0x23600e809d0336 0x2b9c2df86ad0eb9 0x11540cf83cf078a))) (q (q (w 0x2a4101409d89e6 0x1be40eb820d0f76 0x185c30f86330ed6 0x27443182710032) (w 0x2342e388b90cd2 0xba403740f7803a 0x9cc1d688a70f76 0x25c126410190f2)) (q (w 0x9c10b859703ea 0x1bbc52789a502be 0xb1c30b864f05ba 0x5da04bc27109ea) (w 0x230461d8bfd0866 0x1dac37c86af012e 0x11443189590c66 0x22e408080f71186))))) (q (q (q (q (w 0x7400c86171176 0x7204bc08d0b8e 0x25c04685c703e6 0x18cc1a3876081ef) (w 0x16c31b87bf05d2 0x21f434e814911ae 0x185c30f80f70026 0x110a009c0970032)) (q (w 0x171c04b801303e6 0xac2009c01d011a 0x1bcc1b94019866a 0x30c405c8abf0a36) (w 0x69c16e8ac30562 0x68a00ec47702c2 0xc4c2408415033e 0xb1c16e8395104e))) (q (q (w 0x188c30b801d0c66 0x4c0b082c50026 0x1f9c0938372803b 0x100461882dd0f42) (w 0x58400e886d11ca 0x118c267401d8026 0x2ca00ec013003a 0x13dc5ae877901a2)) (q (w 0x269423188a9115a 0x84c16e83930c66 0x188c16386170c6e 0x584162831f0026) (w 0x12e41ec405b8026 0x2360a4869901ca 0x16c0c18b350025 0xaa00ec01d0cd2)))) (q (q (q (w 0xae16386170426 0x7402dc4631161 0x92c4a0401d8026 0x1004618879b0fbe) (w 0x25e2e38abb0a7e 0x15d44de832510a1 0x25c319821d072a 0x188c163861705ba)) (q (w 0x1fa204bc5c70026 0x100461887a30eea 0x185c04b8ac510de 0x25e00981610b8e) (w 0xae00986230055 0x1fa420d84a50689 0x1d544d789d3059e 0x1be4059891b0cf2))) (q (q (w 0x18cc3b5875f0ece 0xac56288cd126e 0xd8c34d8097063e 0x19a431182c70c2e) (w 0xae00981610b8e 0x25e1128c310fa9 0x5240cb8adf01b1 0x25e04b885b0fa6)) (q (w 0x25e04b810b0015 0x1cb43af81230061 0x18cc27e8637092e 0x21fc44281c105ce) (w 0x171c30b8ca910f6 0x10c2059c13504e2 0x36207bc44f09ba 0x65c09680f71366))))))) (q (q (q (q (q (q (w 0x58431181350166 0x4c005802b0026 0x74009802b012e 0x2b0c0e98abc803b) (w 0x2e428d80928057 0x67c0e982b1139e 0x48408b409388ee 0x3c21489ff0442)) (q (w 0x1b7434685af0cf6 0x1dac385809310e2 0x185c23b802b0c66 0xa2c28d85288057) (w 0x1abc156826f0502 0x2a5c3b582350626 0x49c42f86330f56 0x79c20087e70f42))) (q (q (w 0x239443682dd033e 0xae30b802b11ce 0xf4a04bc00d1579 0x1b74346867b0242) (w 0x2b6455f8abd0816 0x25e23b8161012e 0x1be424784630665 0x25c31982710ed6)) (q (w 0x58431186170056 0x4c02d8013003a 0x1d841c6844e8057 0x4c31186170c66) (w 0x5840158ac1058a 0x1a4409e402b8026 0x24c42d8871012f 0x21b419d88e68127)))) (q (q (q (w 0x89408940b39106 0xac0b080930166 0x4c20a8013003a 0x328404b8abc8127) (w 0x2e60c188868167 0x1f54235848d1229 0xd0c2d7800d0cf6 0x1dac37c80b90d1a)) (q (w 0x185c23b80b30c66 0xa7c0b08623089a 0x2ec404c8106801b 0x1f2424b812d03f2) (w 0x221c27e814905d2 0x113446788e705aa 0x26642f829f0c46 0x125c3968b0b0211))) (q (q (w 0xb34174813b1452 0x2ce43d888509fa 0x524030815d070d 0xdb416240618d22) (w 0x2cc03082cd089e 0x18cc3b0809900b6 0xac049800d10be 0x188c30b801d02c2)) (q (w 0x11d41f3400d8026 0x140c1e780190b62 0x43c23188ac8033 0x6420a801d858a) (w 0x66006801302c2 0x4d425d89c50581 0x87400584810ae6 0x2fcc43682dd104e))))) (q (q (q (q (w 0x1a6c22686170392 0x741b1866902c2 0x11542268019013a 0x4c006816109e6) (w 0x56c59a40198cd2 0x4c0068161044e 0x16c00940198032 0x4d422880d8803b)) (q (w 0x6400e800b0057 0x66009800d0a06 0x7634680c9066d 0x27202dc4551932) (w 0x16c20a8045808a 0x4c226800d0032 0x24e231801280c3 0x125c4d2815f02a1))) (q (q (w 0x1bd43dc81210dd6 0x1f6c4c680fb0816 0x185c16e80930056 0xd8c281816108aa) (w 0x4c006801900b6 0x4c0b082c500c2 0x740ad88868057 0xfea00ec455044e)) (q (w 0x741fd405b8292 0x130c1fa87d680c3 0x1114244800f1932 0x293c40f851b0872) (w 0x18406c8451029e 0xac00e804500b6 0x11340b085030032 0x3427984550026)))) (q (q (q (w 0x1444006c0130b9a 0xa2c098828c8033 0x14fc27e401d8c2e 0x1c9c05180a68057) (w 0x1a34458802b18da 0x185c27284e70836 0x223c16e8271058e 0x26343ed84c7026a)) (q (w 0x1ee463a86e48057 0xac2408497164a 0xb1c45680d10df2 0x1d9c3aa87611202) (w 0x1dac35789a5004e 0xb7437786170c66 0xe2022c1611166 0xb1c0228003015a))) (q (q (w 0x9c37c88ad04e2 0x18cc3b586af134a 0x22cc16e86ef0c2e 0x1aa4015400382c2) (w 0x105c44d84810bf6 0x1cec3aa89a50006 0x1d9c37c86af1202 0x18cc3b587610ebe)) (q (w 0xb7445682710c2e 0x16f2001c1611166 0x4d425d89ff0cd6 0x19ac641402b8d1a) (w 0x1ee4090872d0e8e 0xac3ed80fb0816 0xc5b28bb90d1a 0x118c43b88b51166)))))) (q (q (q (q (q (w 0x58400c869f001a 0x22d40e388a88007 0x105c23181670902 0xadc04a80270436) (w 0xc4428d8b07134a 0xe1c40f8257059a 0x1fe4189814318fa 0x1be4357890104b6)) (q (w 0xb1c30b876b0ec2 0x364054816104e2 0x25c65340458292 0xb1202dc0191772) (w 0x53c02d8633008a 0x5240cb80d908a2 0x185c0b08003001a 0xe14f80190d3e))) (q (q (w 0x25e41f6817b08a1 0x88c28d80dd020a 0xd9c27280e7095e 0x2404396849705d6) (w 0x1a7c30b86330ec2 0x21e416e864f0032 0x11646184c7026a 0xc7400b801d0549)) (q (w 0x1abc37c8271050e 0x185c29d86330ed6 0x51c3cc401785ba 0x15cc115837f09ce) (w 0x18c3448c3b0712 0xe8446084af092a 0x20241b8405b9186 0xc5410d841703ee)))) (q (q (q (w 0x28c61780a904b6 0x1f7401380450f76 0xb744478017134a 0x9c4163887900b6) (w 0x1be438587611176 0x1d9c3aa876b0d5e 0x110c185853b0c66 0x6434f86170006)) (q (w 0xd8c4b780d4804f 0xd02001c003004e 0x1a3409a84bb13fe 0x116487867e804f) (w 0xf42fd84ef0821 0x1f44022803d8b36 0x1994346825f0e82 0xc4c12582431162))) (q (q (w 0x21c59f836b06e2 0xff43cb87db0242 0x218445a84011862 0x240439d819d08c6) (w 0x1dac3b0875f0e16 0xb740b086170c66 0x9fc30681fe80c3 0x97c3e889f118a2)) (q (w 0x137c21182d68127 0x1bf40b8817f002a 0x329c34683fd0126 0x2d945dc86c10a76) (w 0x2cd400680610a5a 0xb1400180190d3e 0xc20a401582c2 0x11200ac015044a))))) (q (q (q (q (w 0x1d0401e868309b2 0x90c25786650d1a 0x2a5c3d583130496 0x1f740908087167e) (w 0x100461883fd0f32 0x218c45d88c305ba 0x24043b5870b0006 0x18cc3af873b0ec2)) (q (w 0x54221830b0a76 0xf600c869f0c2e 0x26041d6889d01f9 0x23041d084950d12) (w 0x21e44618019007a 0xfc431403d802a 0x5401e8003008b 0x129c40484868007))) (q (q (w 0x2a5c2b183e5095a 0x185c10e8827163e 0x5618f82dd058e 0x27c428d845101ad) (w 0xf609a849711f2 0x2f403a81af01fd 0x30bc048826308a2 0x1ee41ff879700ba)) (q (w 0x14ec45687db007a 0x222c00a8b651772 0x10540068b350032 0xb1400180190d3e) (w 0x222c24e400d82c2 0x65c06c8451082a 0xb1400680030292 0xdcc24e400d82c2)))) (q (q (q (w 0x4ec0908c31166a 0x3400183fd027e 0x584162800d044a 0xf942348144801b) (w 0x8744138b1f0ebe 0x185c29d80170c66 0xc7c16e88bb058e 0x48462f4015914e)) (q (w 0x1c2c61883fd0fba 0x229c29d86330ed6 0x5443182dd0c2e 0x6434f80031172) (w 0x38406c4015801a 0x1dac37c896f032e 0x185c453853b0c66 0x6445c80030d3e))) (q (q (w 0x9c4006801510f2 0x3400a8879008a 0xf61d681c4802b 0x100445f807b0f31) (w 0x18cc3b387550742 0x54001869f0c2e 0x3445c88a70a76 0x5400682730032)) (q (w 0x4340fd86e68007 0x185c19287a9077a 0x1c2c16e8637058e 0x363b089010ed6) (w 0x101200ac1251249 0xc4c04a80390556 0x130406b811f0a36 0x5c22d80c1026a)))))))) (q (q (q (q (q (q (q (w 0x1e4c25f87b508ae 0x236421f845d1432 0x1abc37c844d058e 0x2d0c30b86330ed6) (w 0xc21a80190012 0x1ed40a98444802f 0x75c4488039003a 0x1abc37c8271063e)) (q (w 0x2d0c30b86330ed6 0x113421a80190012 0xc00b81e30006 0xc940068b1e803b) (w 0x185c16e865707ca 0x1d84480863716ba 0x25e40f487b0801b 0xf040238a4b0626))) (q (q (w 0x30409a84c11406 0x120400687d30e9a 0xb6419182dd0cae 0xb1c0ec801d0c6e) (w 0x24043b586af0df2 0x18cc3af891b0ec2 0x640048b430c2e 0xc2268013002e)) (q (w 0x216c07880ae803b 0x185c3198017003a 0x6400180091686 0x14ec3da88b2802f) (w 0x5c001844d0026 0x6460786d8803b 0x144c12c40398006 0xe426a83270e06)))) (q (q (q (w 0xb7400c80091686 0xc2268013063e 0xe460387da8073 0xc22680130a76) (w 0x64360801d002e 0x5c00c8ca5002e 0x2400c8017194e 0x1a743e340138006)) (q (w 0x5241478002802f 0x70c06d40138026 0xc00980c70032 0xc11b85d88007) (w 0xb6400687d28027 0x240435786f903aa 0x1d7c48d81d90ec2 0x1dac38587ff0026))) (q (q (w 0x6630b861f0c66 0x4c0a5800d0f8d 0x18cc3b5870b0ffe 0xf22006c6170c3e) (w 0x209c2408a010a12 0x1ffc00c800d0fd2 0x246c0ec8761181e 0x185c30f86330ebe)) (q (w 0x363da844d0006 0xfb2009c0710005 0x17e437583df079a 0xc29080130e0a) (w 0x1edc43880c71422 0x113426482db0c2e 0x1b544f440198012 0xfb415a8687030a))))) (q (q (q (q (w 0xafc1e680ef0586 0x15402c81590502 0xc06b830b009e 0x51c0638a11089a) (w 0x1edc43880190f4a 0x116c26482db0c2e 0x340258009089a 0x366038c0f089a)) (q (w 0x15c431f82d30721 0xa9c15282e50156 0x1d8416382710662 0x187c319876b0df2) (w 0x27a00cc0030c2e 0x18cc3b0813b079a 0x185c00488870c3e 0x28440068c0f0006))) (q (q (w 0x6442d80af018e 0x221c60787b30faa 0x301c006887f0012 0x10d45b48a50801b) (w 0x22ca00ec0c50006 0xc2c4308033037e 0x11345528a511006 0xc29e854d0a9e)) (q (w 0x14244014033801a 0x21dc019800d0006 0x36001800d0a9e 0x1cec3b586f90355) (w 0xc30b86330ebe 0x1a7400640338b3a 0x18cc3b586f90772 0xc30b80091046)))) (q (q (q (w 0xc4c260811e8073 0xa6c006404586ee 0x1be40228002808f 0x3409980c10ed6) (w 0x13442658238808b 0x12e0068133023e 0x1be41bb803313c9 0xc30b86330ed6)) (q (w 0x127c1d28b3880ab 0x47c26884cb001e 0xcc18988cb11ca 0x1dac37c83770372) (w 0x1d7c39d87610e66 0x30400186170c66 0x235a019c00d0266 0x3401c80330d3a))) (q (q (w 0xce02380091046 0xf6c5018747001d 0xbb41c0833f0902 0x12ac05480ab08c2) (w 0x1efc12d84a50966 0xcc447982a70292 0x1f8446888d50032 0x240400682c700aa)) (q (w 0x9c43af891b0ec2 0x1abc37c822d008e 0x2441186330ed6 0xcc31b80030c2e) (w 0x185c02286328073 0xba460787be808b 0x1143b08435011e 0x18cc01986370072)))))) (q (q (q (q (q (w 0xce30b80091046 0x113400381a906e9 0x2384357800d06c6 0x116a01cc0030012) (w 0xc4c1f680390096 0x25a41bb81b90152 0x1be4226803311b2 0x1cec3b087330ed6)) (q (w 0x2441186330ebe 0x5a2019c0030c2e 0xcc01cc00d06c6 0x474023886c808b) (w 0x1f4c0048871008a 0x12e019886710d2 0x1a64189876510d9 0x1d342608695023e))) (q (q (w 0xcc433800910e2 0x3402581330182 0x20400b4033808a 0xd6c249801900be) (w 0x65400780d70fd2 0x265425b81490d3a 0x1d7c48d876117f6 0x185c00488230c66)) (q (w 0xcc21a843b0006 0x1134006836306ea 0x96c34e8840802f 0x11341ba80170152) (w 0x1dac37c800d06c6 0x185c00488230c66 0x39425887e6802f 0x2844134800f0fbe)))) (q (q (q (w 0x2654252864d0292 0x208c006800317f6 0x6600b84350012 0x12c440b86990fcd) (w 0x20741ad87df001e 0x5640a489ed0662 0x6405480bb04b6 0x18cc3b586f9001a)) (q (w 0xc30b80091046 0x5c01984350876 0x39425888e68033 0x2844134800f07da) (w 0x242268003132a 0x10d44f6800d0292 0x205c34c84ae808b 0xd6c1f6800f0962))) (q (q (w 0x27b4022880f103a 0xc00b80190292 0x24411800d089a 0x10d449d84350066) (w 0x661db863c802f 0xa1201cc0170071 0x219440e8a4f0896 0x1d8421a83d513da)) (q (w 0x185c00488230c66 0x21b401c80330006 0x3200bc017008e 0x3600b80c714a6) (w 0x5640f8809b1905 0x13cc296801d103a 0x294455288030652 0x1fa2006c003001a))))) (q (q (q (q (w 0x5e00687dd02c2 0xf200ec00d0951 0x1dac385831d09aa 0xce00686170c66) (w 0xcf201cc00d0731 0xe1401c816100b6 0x740198017026a 0x18cc3b387550ed6)) (q (w 0x340e4861712b2 0x9cc25e82c4803b 0x76006801d06c6 0x1be400682d910f1) (w 0x2404119876b0d5e 0xea404540338ec2 0x22dc22d83dd026a 0x9b416e849b063a))) (q (q (w 0x1abc00688790066 0x18cc3b089010ed6 0xce13880030c2e 0xb439687950f79) (w 0xd545d880df02b2 0x57c00280950146 0x126c18d8315134a 0x9b424782dd111e)) (q (w 0x24043b586af0df2 0xc30b86330ec2 0x8cc0198b3504e2 0x256431987611202) (w 0x16006801d0c2e 0x2184006846310c5 0x1f72002c005005b 0xf6404684a50c9a)))) (q (q (q (w 0x1f72019c00d0d32 0x1c05483130a0a 0xc411e896906ee 0x3b43968497088a) (w 0xf5417488b70f76 0x18dc01988bf00de 0x1be43af8761045a 0x22ec0a481a904e2)) (q (w 0x185c319876b0d5e 0x10ac00688a70006 0x1f6a003c00d06c6 0x118c4588031811a) (w 0x18cc3b586f912ba 0x1ee2019c0070c2e 0x2940a64039875a 0x185c38982e50146))) (q (q (w 0x1914357875f058e 0x1dac37c800304e2 0xe62318038807b 0xc3b083d5007a) (w 0x12042528bda807b 0xf45878b3115fe 0x246c3b089010066 0x18cc3b387550ebe)) (q (w 0xce00381490c2e 0x1a641ec81571169 0x118c003403d9162 0x344ac801d000a) (w 0x740028033007a 0x4e201ec00d12b2 0x1a4445488ab149e 0xc4c4b48463116a))))))) (q (q (q (q (q (q (w 0x1dac37c89150162 0xf542e38033000e 0x185c3198761007a 0x344ac80050006) (w 0x10243eb403d803a 0x131c19586910fa2 0x118c3ed88b5125a 0x140198007007a)) (q (w 0xb400e800d12b2 0xe9417c82d6800b 0x185c18184270902 0x22fa003c7611202) (w 0x104a00ec00d0742 0x5c0b2834f01d2 0x185c30f847d120e 0xb6002800d0006))) (q (q (w 0xb4461835106b1 0x1e640278043056a 0x9040ac837d12f2 0x1d1c48783cb0c1e) (w 0x4fc39688f912c6 0x9244608495000a 0x74001800d04e6 0x280423f8412805b)) (q (w 0x5c3b0879905f2 0x187c0a586330026 0x230424a80030c2e 0x9cc01687bb05b6) (w 0x5942094033801a 0x4941c485f912d6 0x5c0888b4f065e 0x1a2461d84330422)))) (q (q (q (w 0xcc46189810706 0x92401687bb05b6 0x9cc24a801d0742 0x230400280030c2e) (w 0x13141ae4017801a 0x13940f081e5056a 0x55421181050086 0x8f4398837d12f2)) (q (w 0x111447c82410c1e 0xfc09f8a4f0752 0x7624b872d001a 0xb7400186170229) (w 0x3cc0e78102805b 0x1a6c0f28c410776 0x25e44e281050086 0x182c11e873106fa))) (q (q (w 0x23e43a382410c1e 0x293c1d4801d088a 0x125c1cf802d116e 0x5c32780030e5a) (w 0xfc43c87bb027e 0x1a7a00ec00d000a 0x340018407009a 0xce5278b4e805b)) (q (w 0x1f7417c803d89b6 0xba4413814b0902 0x4c3cc842d002e 0x3445f801d005a) (w 0x8ac0a389fe807f 0xfc461868d18b6 0x7401680130f32 0x1e62016c00d117e))))) (q (q (q (q (w 0x1a34290848114f2 0x17d42038705075e 0x59424d86870bf2 0x185c45f802d116e) (w 0x5c00e82e90006 0x22432b402d801a 0x1bac48086b5051a 0x1c1438485f90bea)) (q (w 0x4c094841f00a6 0x7417486170a42 0xfe0018249002e 0x1abc48d819312a9) (w 0x3e424184b50dfe 0x15ec2be876b0ebe 0x1eac19788270ce6 0x101c46183bf0c66))) (q (q (w 0x3445d82c70c2e 0x5c00e82e90c9e 0xf2022c0030492 0x1c2e481df0836) (w 0x1c2c3aa80bf06a6 0x1dac3b3801f0fba 0xa7c30b8633065e 0x92400e88bb000a)) (q (w 0x22dc453803f0f32 0x193c1b1800310a6 0x114334800d002e 0x10e417a403d805a) (w 0x1204120844501ae 0x240428686570752 0x272c382815f0ae6 0x11e30b837112d6)))) (q (q (q (w 0x172408d8bcf0065 0x1f7405f8353098e 0x1a7c2798047024a 0x11401e85f90bea) (w 0x229c01f8799028e 0xb44298249116e 0x14006800306c6 0x5c00e82e90c9e)) (q (w 0x5e002800d016a 0x7607582ff001d 0x5c016c1610589 0xf624b83d08067) (w 0xda412384630f2d 0x25e402182b50626 0x6f40ac803d0c1e 0x1d1c1d48c83088a))) (q (q (w 0x14396849711f2 0x188c319876b0e16 0xb7400b80030c2e 0x744007403f8066) (w 0x10e346866b13fe 0x113c00b803f0861 0xc00b86230936 0xec443b40338066)) (q (w 0x5c2318033000a 0x5a019c0170862 0x2cec19c403f88e2 0x12140be80f905be) (w 0x1c2c1cb882707d2 0x18cc3af891b0ed6 0xc30b80170c46 0x334455404585d2)))))) (q (q (q (q (q (w 0x24cc33f81b30b36 0x10442fe86350516 0xc8411f86a50e82 0x7f419783170626) (w 0x1abc34680270fb6 0x6743af873b0ed6 0x11445a81611202 0xba434382f110ee)) (q (w 0x18cc3b08033007e 0xc30b80170c46 0xeaa022c8b1000a 0x209c1f486730632) (w 0x1d7c48d82c7072e 0x1dac385881905d2 0x185c00b86230c66 0x2f6a023c0030492))) (q (q (w 0x1c2e481df0fa2 0x22d426388a90f2e 0x4843ed80bf008e 0x9245728313065e) (w 0x1414f80131032 0x1a1c3b387550e16 0x1143b586af0322 0xcc01f82e9160e)) (q (w 0x188c31987611202 0x185c00b81610006 0x22d454d800a800f 0x1c43b80410292) (w 0x5c00280450b8e 0x51c2168042800b 0x5c2318004800f 0x153c006833c800b)))) (q (q (q (w 0x229a005c003000a 0xc002854f001a 0x222c01888768027 0x294402688b5037e) (w 0x22cc29e854d154a 0xc002854f0016 0x14401800d0026 0x3b416b40178006)) (q (w 0x1e5c3dc8481007a 0x185c540823114da 0xbc443b82dd0026 0x22cc2a6801710c2) (w 0x2a9402688b50016 0x142a7800d14a2 0xa0405040138006 0x35c52a8b9d02b2))) (q (q (w 0x2a94026800b0a5a 0x218405f8a5109e6 0x4c3ed8135002e 0x3400180050a9e) (w 0xe00180051006 0x1603b82550611 0x207421a827d0695 0x117c0ac400b8006)) (q (w 0x94a006c43b076e 0x31c26940138006 0x1a40b0807c802f 0xd32018c0030026) (w 0x11cc451403385fa 0x2074224800f02b2 0x1f2005c00b12b6 0x5d4005403d8006))))) (q (q (q (q (w 0x36a005c7fb0006 0x56402b81cb0092 0x9ec18783a9040a 0xa641d68449088e) (w 0xc4327829d134e 0xc014800302ea 0x10618981ec807f 0x12942f98c0f1541)) (q (w 0x294458f88270c66 0x184c18f862b0c9e 0x26c0068c82808b 0x281421a843b02b2) (w 0x1204022800d903a 0x52022c03112b6 0xec47a87bb0902 0x9d40a3814109ca))) (q (q (w 0x22fc15187990846 0x1d940c685a70932 0x12941fc88051176 0x7ec36d86f9163e) (w 0xc7c31b876b0e16 0x184c31987611202 0x1fb200ac62b0a9e 0xb2447a813f092e)) (q (w 0x1c2c480891b002a 0x1dac3b0875f094a 0x153c319800f163e 0x229c3098983149e) (w 0x193c18f80451176 0x19a414f806b0062 0x47a00ac03f0c56 0x1f5423081350082)))) (q (q (q (w 0x18cc43e82151312 0x2074006898304d2 0x21dc43c86130a9e 0xfc3158031002a) (w 0x9bc0af8294802b 0x19c40c38999036e 0x7ec16682d10412 0x1be436d89010a46)) (q (w 0x1dac3b082010e16 0x1ac40286330aca 0xc7c3158637053e 0x1d4201dc0030c26) (w 0x23e424b89f11846 0x10652884f30a5a 0x4a411a83f70f2d 0x13942408b590abe))) (q (q (w 0x8c43ed8135098a 0x1e3c02087b91546 0xec2a78a510b62 0xfe432785c70846) (w 0x184c5278983001e 0x174a020c0030062 0x11e460582d10cc2 0x924385875506de)) (q (w 0x129c2d1876b0ece 0x2014319803b094a 0x10434d8aa5163e 0xa7c035864f0c26) (w 0x3c1fc862b0cd2 0xc7c0188a4f1306 0x5601f8015166a 0x52020c0030051))))))))) (q (q (q (q (q (q (q (w 0x230a00ac0030052 0x13244a58c0f0086 0x1e940608004808b 0x15ac01384c51186) (w 0x3d417187b708b6 0x1174309829f008a 0x260c00784230052 0x9c46140058006)) (q (w 0x99c221845b001a 0x117452780050932 0x18cc3b586db0052 0xc4309830b0a9e) (w 0x1b7a022c0030c4a 0x2434d87a5028e 0x142023c0030052 0x9d413b885d0312))) (q (q (w 0x87c0da85fd0bfe 0x1cfc3698021008e 0x1c2c250864f0932 0x24043b586db0df2) (w 0x18cc3af873b0ec2 0x92431286130a9e 0xc014845d095e 0xa4464e839a8043)) (q (w 0x6ec2b98497030a 0xc34029837f0992 0x924185854f0062 0x16ec279802908ba) (w 0x230c4c18a4f001e 0x1f8a023c003001a 0x1d6c32b86590636 0x50427288f50902)))) (q (q (q (w 0x8ac02387990446 0x110c00688c3043e 0x293c00783f90042 0x11425782491306) (w 0x1c2c36d89010eaa 0x18cc3b587610ece 0x1ac22e830b0a9e 0xc43098029053e)) (q (w 0x1e5a006c0030c4a 0x1c3ed8a5104ce 0xc43098027009a 0x86001802910ee) (w 0x35c22883a90069 0x57c02787db026a 0x1cfc36981cf138e 0x9243278511031a))) (q (q (w 0x1be401488771162 0x2a94319876b0db6 0xc31280310c26 0x9140b1875a806b) (w 0x1c2c14f806b063a 0x69401940458ed6 0x11144f8839b0c1e 0x260c527800f092e)) (q (w 0x1722019c00309e6 0x1e5c189807713f6 0x1ee455185210eb6 0x1f6c09a89270066) (w 0xd445585bb008a 0x22c4319876b0e16 0x21dc2618021154a 0xa432788b5115a))))) (q (q (q (q (w 0x113431280310c26 0x260c527800f001a 0x5400684630006 0x11bc430400d807e) (w 0xf4231800302ea 0x3144117400b8016 0xc4308029133a 0x111454f83a6802b)) (q (w 0xc327818b087e 0x10d460785090043 0x2c00a854f0062 0xc00b4015807a) (w 0x560068014802f 0x1052019c661141d 0x22d201ac015001a 0xb34240843d104e))) (q (q (w 0x24c403c8a5102f2 0xc4237899d18a2 0x118c00182790022 0x5400680350016) (w 0x33433682a28017 0xa443c400d8bfa 0xc14a40118006 0xa60018298802b)) (q (w 0x5aa018c003052d 0xc13c40358006 0xfe0018466807b 0x11ba022c0030571) (w 0xc49840478006 0x12e00184cc8093 0xbba026c0030eed 0xc179404f8006)))) (q (q (q (w 0x14e001893880a3 0x254a02ac0030a81 0xc11740578006 0x16e001806880b3) (w 0x34a02ec00304c9 0xc183405f8006 0x1a6001806c80c3 0x6a036c00302e5)) (q (w 0xc03c401b8006 0x1c6001840c80df 0x5ba03ac0030839 0xc28340778006) (w 0x1ee00181ac80f3 0x13e203ec003019d 0xc1bc40818006 0x226001818a810f))) (q (q (w 0xcb2001c003005d 0x246c33a82a1168a 0x1dac37c818d001a 0x1d92006c75f0e76) (w 0x12043a9402f863e 0x13ac273839d0836 0x2a7449f84a50956 0x22e18f86370c56)) (q (w 0xa2046c669002d 0x13c018406d80da 0x1dc1a482b30332 0x32c02c4077807a) (w 0xf403e806d02b2 0x1f74120807680fb 0x2c2462f808100b6 0x6c02482cd15ca)))))) (q (q (q (q (q (w 0x1d84480876b0e16 0x14fc33484070786 0xab203bc00b116e 0x1efc01e819f009a) (w 0x12c0c0408f8f62 0x2c20988cc8123 0x2c3da88b68127 0x24a04ac00b119a)) (q (w 0x1f7a049c095089a 0x303c60387bd03fa 0x18ac2888b650016 0x21c45b8093063e) (w 0x260c43940958016 0x231404bc00b086a 0x25600588b7012a 0x22dc04a808d10c9))) (q (q (w 0x4d405b40958016 0xb8c11887df0133 0x2c04383ad0f7a 0xec2568b1e8137) (w 0x26c043831f1006 0xee0058093012a 0x20c61883730fbd 0xec432803d0036)) (q (w 0x2c04a80870126 0x24e3da84368077 0x24c04ec7b5117d 0x14c430a84d68127) (w 0xef413583ee813f 0x159458f81fd0956 0x18cc3b08901100a 0x9bc01840a18c3e)))) (q (q (q (w 0x1d2423682cd0c06 0x246c04f80a10806 0x15942d287331202 0x201458f87610ebe) (w 0x13bc298818f0c66 0xc7c30a861f058e 0x25c3dd40318c6e 0x1c34232409f8f7e)) (q (w 0x121424185630966 0x2d644e482190a8a 0x27c171812503fa 0xc7c30a861f058e) (w 0x2861d680310c6e 0x28e60380970fc1 0x28c45d84e30a45 0x28404f82e30016))) (q (q (w 0x16c1638031075a 0xec14f831f0126 0x2743da83a08063 0x10d4010409d80b6) (w 0x1ea4107402190c6 0x8403e801b11ea 0x2b0a04fc3ad06c6 0x1f427140a18016)) (q (w 0x18541b1809f0142 0x303c010407d8016 0x20c1d3402190c6 0x151c010803d00de) (w 0xec018809d00fa 0x3c23d81588063 0x10cc165807100ae 0x1a4c21983ea80af))))) (q (q (q (q (w 0x2d9403f800e80fb 0x10cc027824f0f96 0x2c296869300ae 0x2dd440d84e8813b) (w 0x16e204fc13f0526 0x1a4c245865d0846 0x1f3403e40a1809e 0xd7a03ec693026a)) (q (w 0x3c33a858b0c6a 0x28412e852b094a 0x13c3af824f1236 0x187c04e80570c66) (w 0x26c41af404f8866 0x3c12e858b094a 0x246c43e807f0916 0x151c319875f001a))) (q (q (w 0x5a43ea8331009e 0x2b6c046807d0866 0x10430a861f00b6 0x9bc5c58bfa801b) (w 0x10d44c18079127a 0x1dac3b086f91202 0x1f5465083310c66 0x10430a861f180e)) (q (w 0x220c005800d0c6e 0xec01880110082 0x3400b885a801b 0xc400886690082) (w 0x3e60787b2801b 0x48409484630945 0x1e9c3f482e3152e 0x1d7c18f867902c2)))) (q (q (q (w 0x18a401d86150c66 0x28240e44017801a 0x209a018c44d0fa6 0x12402d8481059a) (w 0x5c018816100de 0x1854319875f1236 0x5e00686290076 0x172027c3ad0132)) (q (w 0x28cc04480810f16 0x165402d80990faa 0x13c02bc44d0082 0x18a4319875f1236) (w 0x13e006803b0c2a 0x114a02ec00b157d 0x123c13780830462 0x17450487830df2))) (q (q (w 0x2c1d6816100b6 0x23c171823080f3 0xd8c0b0805d00b6 0x328404c8079075a) (w 0xec02785310082 0x2dfa027c00b001a 0x12545c6891100d2 0x5a02ec00b0d26)) (q (w 0x17c2124017875a 0x4d406f8bb101b2 0x151c00b805f8016 0x1eca00bc03b009e) (w 0x10443b403b8082 0x1a6020887e809f 0x5c0068463009d 0x541058180801b))))))) (q (q (q (q (q (q (w 0xe00581090006 0xa200acb0d0c1e 0x218a00bc00b0122 0x2c1e340298f6a) (w 0xa402d87b500f3 0xbdc54b402980b6 0x164a03ecb1f104e 0xe0458f88f50902)) (q (w 0xa14550407f877e 0x342e3809f00e2 0x642174071859a 0x15d404287df118a) (w 0x20040458a0f0256 0xdbc0908c0b09d6 0x246c3aa80710492 0xb4417084a50e16))) (q (q (w 0x168c3b5875f0ece 0x18cc03e8b1f0aca 0xbc5648ac1100a 0x193c163800d0b8e) (w 0x193c34d800b063e 0x19a41b1800d0b8e 0x18542ba807e8033 0xc7c00c88b709c6)) (q (w 0xa4327869b0c3e 0x19a41b1800d0b8e 0x2b0c01040198016 0x6600c800b0052) (w 0x23400c80770019 0x4c13940198032 0x1b1c01a40138032 0x38c00740298d4a)))) (q (q (q (w 0x21ec43f8ca90c66 0x1ac00680190b8e 0x2c00986130c3e 0xb34024400f8082) (w 0x25429f8575043a 0x3c0098613001a 0xc3078c28801f 0x18cc07180668007)) (q (w 0x22ec446861f0a7e 0x3400788b70c32 0xb4007c00b0026 0x4c04d800e8027) (w 0x45e189988033 0x2cbc27d80290bfe 0x1be4399890107c2 0x1d842b285a3155e))) (q (q (w 0x2c7c16882e10ed6 0xe0410e8633100a 0x3c31485750a7e 0x3401786130c6e) (w 0xa600c831f0026 0xdbc1688c0b0065 0x129c38587550eb6 0x1d9c33985a3094a)) (q (w 0x9244028b1f0ed6 0xc7c014854d14ca 0xd8c34d800f0c52 0x4c327800d0b8e) (w 0x4dc00e40298cd2 0x4bc43084f10f22 0x2a7c48d87550062 0x1d7c3b38481059a))))) (q (q (q (q (w 0x26f43198381043a 0x1ac01488651576 0x1a6c309800f0c52 0x193c00685c706c6) (w 0x7600586690026 0x8c000802500e5 0x174c23184210746 0x1c7c3598bbf06ca)) (q (w 0x9ac372871b0e1e 0x184c2808b1d165e 0x173c50482e105a2 0x18a400985750c6e) (w 0x6006853f001e 0x4011c15f007d 0x1adc399891b0eaa 0x1d7c3b38b19059a))) (q (q (w 0x18cc10e876b0ec2 0x15d429f8381071e 0x3c314800d0032 0x6c00986130c6e) (w 0x8c01b4001803a 0xf8c0d086e10d9e 0xb341688a89113e 0x1c2c36d87330eaa)) (q (w 0x1d843b3801f0f56 0x153453282490ed6 0x7414f801b0002 0x193c0078629001a) (w 0x600580130c26 0x3a00cc00b010e 0x18cc3af891b00ae 0x18a400680190a7e)))) (q (q (q (w 0x40098613001e 0xec3b680148037 0x1a404480e31466 0x1d7c48d806b001e) (w 0x1dcc2408b09059a 0x343b089010026 0x3453280190016 0x400d80130c52)) (q (w 0x2c241668049001e 0x29943b089010032 0x4c00786290036 0x113c1f64001801a) (w 0x1242006c0010016 0x3e02d809300ba 0xb344c087b51185 0x185422d84c90f6e))) (q (q (w 0x184006852f087e 0x16c00781610002 0xc740fe400f80be 0x2641d6845b0992) (w 0x14c421f80138002 0x340078511060a 0x2643ed40158002 0x118c55187b911d6)) (q (w 0xf0c3b5870b0c9e 0x17c3ed40198a62 0x3c1d680188037 0x6600680150c46) (w 0x1f4c0fe846315a5 0x641d687b10132 0x342988623001e 0x30c02c400d802a)))))) (q (q (q (q (q (w 0x3e1b1803d00da 0x25c46c400d801a 0x5600088c3001a 0x5600a80011931) (w 0x54004807910c5 0x230427180128033 0x244ac88630032 0xe4009c00b002a)) (q (w 0x1a3402689328033 0x2c45fa885f04de 0x22ac569801b03fa 0x1540b0805b05c6) (w 0x2c04c80f506c6 0x244ac800d08c6 0x105400a80130032 0x22d2006c00f0026))) (q (q (w 0x104443400f8002 0x56000800d0027 0x118c020800d10ed 0x5400680090856) (w 0xaf4021400d8002 0x564c1813f1162 0x1f6c40186150715 0xcf443087b90056)) (q (w 0x10443b88b11152 0x340078009002a 0x138446940198016 0x27bc02986fd00f6) (w 0x1bc00b804b092a 0x5400c803d008e 0x3200ac00d001e 0x1b6c24c40038006)))) (q (q (q (w 0x185431980050ed6 0x1fec02d88d91046 0x21c446187b5012e 0x400688cf0a92) (w 0x1600a84630016 0x18543cc826708b5 0x10fc1f68007004e 0x400680091006)) (q (w 0x5400284630016 0x44e78046800b 0xdec26c8042800f 0x260c02582bd00de) (w 0x14003868d007a 0x4e0008012800b 0x4020846308b9 0x112002c015000a))) (q (q (w 0x125c001890f00ca 0x118c2574017898e 0x160008015000a 0x1cb200ac54d0019) (w 0x1a8c55182fb073e 0xf0c02d876106da 0x542e388a9067a 0x2c31084bf000a)) (q (w 0x5c3ed40198002 0x2a8c430816306aa 0xdb403a82e105c6 0x29943b587610e16) (w 0x22ac30a862300b6 0x22a4456830b067a 0x5425f8019001e 0x400682c7000a))))) (q (q (q (w 0x2c1f6400f8016 0x18c0e440178002 0x2e02d87b50016 0x25c1cf82fb11b1) (w 0x400b88c3140a 0x23d424b80028003 0x1c2c1b6821f059a 0x2564319876b0ec2)) (q (w 0xd8c00a80090042 0x400686190492 0x3c00580170aea 0x118c0074001800a) (w 0x1444c040018002 0x7aa001c05b0d12 0x54023807502be 0xc00280170aea))) (q (w 0x118c0068001000e 0x118c0278001801e 0x400980090022 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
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
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h60 h64 h74 h76 h92 h100 h106 h112 h122 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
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
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2740116 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3991,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1085 21),(R u37 Z1970 37),(R u57 Z2928 57)⟩,⟨⟨(R Z349 u69 69),Z4074,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u121 Z1277 121),Z2329,(R Z3260 u123 123)⟩,⟨Z707,Z1541,Z2567,Z3610⟩,⟨Z932,Z1652,Z2771,Z3883⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4014,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1156 85),(R Z2033 u48 48),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R Z455 u74 74),Z4100,(R Z455 u74 74),(R Z455 u74 74)⟩,(R Z1362 u28 28),(R u106 Z2373 106),Z3321⟩,⟨Z777,Z1561,Z2630,Z3703⟩,⟨Z972,Z1724,Z2814,Z3914⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4034,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1194,(R u106 Z2148 106),(R u121 Z3132 121)⟩,⟨⟨(R u76 Z545 76),Z4131,(R u76 Z545 76),(R u76 Z545 76)⟩,(R u85 Z1482 85),(R u112 Z2415 112),Z3447⟩,⟨(R u112 Z818 112),Z1586,Z2659,Z3810⟩,⟨Z1021,(R Z1814 u100 100),Z2852,Z3955⟩⟩,⟨⟨⟨Z285,(R Z4053 u100 100),Z285,Z285⟩,Z1226,(R (R Z2221 u108 108) u123 123),(R Z3206 u122 122)⟩,⟨⟨Z621,Z4160,Z621,Z621⟩,Z1515,(R u112 Z2477 112),Z3521⟩,⟨Z894,Z1605,Z2700,Z3859⟩,⟨(R u85 Z1060 85),(R u37 Z1910 37),Z2906,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3997,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1107 85),(R u101 Z1987 101),(R u121 Z2941 121)⟩,⟨⟨Z379,(R Z4079 u100 100),Z379,Z379⟩,(R Z1309 u28 28),(R u112 (R u106 Z2356 106) 112),(R u112 Z3293 112)⟩,⟨(R Z723 u74 74),Z1546,(R Z2589 u122 122),Z3617⟩,⟨Z943,(R Z1657 u92 92),Z2792,Z3898⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4018,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1167 85),(R u112 Z2051 112),(R u57 Z3011 57)⟩,⟨⟨Z512,(R Z4106 u100 100),Z512,Z512⟩,(R Z1366 u28 28),Z2395,Z3327⟩,⟨Z791,Z1566,(R Z2644 u123 123),Z3752⟩,⟨Z983,(R u106 Z1758 106),Z2829,Z3941⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4038 u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1200,(R (R u106 (R Z2168 u74 74) 106) u122 122),(R u121 Z3144 121)⟩,⟨⟨Z551,Z4143,Z551,Z551⟩,(R u85 Z1493 85),Z2420,Z3491⟩,⟨(R u112 (R u76 Z822 76) 112),Z1591,Z2663,Z3820⟩,⟨Z1034,(R u101 Z1890 101),Z2863,Z3960⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4059,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1230,(R u37 Z2278 37),Z3211⟩,⟨⟨Z647,Z4167,Z647,Z647⟩,Z1519,(R u112 Z2485 112),Z3563⟩,⟨Z903,(R (R Z1628 u28 28) u64 64),(R u37 (R u21 Z2720 21) 37),Z3863⟩,⟨(R u85 Z1065 85),(R u101 Z1932 101),Z2910,Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4004,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1111 85),(R u101 Z1997 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z404,Z4087,Z404,Z404⟩,(R Z1314 u28 28),(R u106 Z2362 106),(R u112 Z3300 112)⟩,⟨Z747,Z1551,Z2594,Z3651⟩,⟨Z956,(R u37 (R u1 Z1672 1) 37),Z2796,Z3902⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4022 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1171 85),Z2064,(R u57 Z3015 57)⟩,⟨⟨Z531,(R Z4110 u100 100),Z531,Z531⟩,(R (R Z1391 u92 92) u123 123),Z2401,Z3341⟩,⟨(R u76 Z808 76),Z1572,(R u60 Z2649 60),Z3773⟩,⟨Z989,Z1775,Z2838,Z3945⟩⟩,⟨⟨⟨Z151,Z4044,Z151,Z151⟩,Z1216,(R u44 Z2177 44),Z3178⟩,⟨⟨Z564,Z4148,Z564,Z564⟩,Z1504,Z2426,Z3505⟩,⟨(R u21 (R u1 Z842 1) 21),Z1597,Z2674,Z3826⟩,⟨(R Z1039 u92 92),(R u101 Z1895 101),(R Z2884 u64 64),Z3964⟩⟩,⟨⟨⟨Z309,Z4064,Z309,Z309⟩,(R u57 Z1239 57),(R u37 Z2291 37),(R Z3232 u64 64)⟩,⟨(R Z669 u69 69),Z1530,Z2511,Z3570⟩,⟨Z922,(R (R Z1632 u28 28) u64 64),(R u101 (R u85 Z2746 85) 101),Z3873⟩,⟨(R u85 Z1073 85),(R u101 Z1937 101),(R u57 Z2916 57),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4008,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1133 21),Z2009,(R u57 Z2951 57)⟩,⟨⟨(R u65 Z443 65),Z4094,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R (R Z1338 u74 74) u92 92) u122 122),(R u112 Z2369 112),(R u112 Z3310 112)⟩,⟨Z772,Z1557,Z2616,Z3668⟩,⟨Z967,(R u101 (R u65 Z1698 65) 101),Z2804,Z3908⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4029,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1189,(R u121 (R u106 Z2100 106) 121),(R u57 Z3111 57)⟩,⟨⟨(R u76 Z541 76),Z4126,(R u76 Z541 76),(R u76 Z541 76)⟩,(R u21 Z1449 21),(R u112 Z2411 112),Z3412⟩,⟨(R u112 Z813 112),Z1582,Z2654,Z3783⟩,⟨(R Z1013 u28 28),Z1809,Z2842,(R Z3949 u100 100)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4049,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1221,Z2214,(R Z3182 u64 64)⟩,⟨⟨(R (R (R u76 (R Z614 u74 74) 76) u92 92) u108 108),Z4153,(R (R (R u76 (R Z614 u74 74) 76) u92 92) u108 108),(R (R (R u76 (R Z614 u74 74) 76) u92 92) u108 108)⟩,Z1511,(R u112 Z2465 112),Z3512⟩,⟨(R u85 (R u65 Z868 65) 85),Z1601,(R (R Z2694 u100 100) u124 124),Z3833⟩,⟨(R u21 Z1045 21),(R u101 (R Z1904 u69 69) 101),Z2898,Z3968⟩⟩,⟨⟨⟨Z336,Z4069,Z336,Z336⟩,(R u121 Z1265 121),(R u101 Z2317 101),(R Z3236 u64 64)⟩,⟨Z684,Z1537,Z2560,Z3579⟩,⟨Z927,Z1641,Z2766,Z3879⟩,⟨(R u21 Z1078 21),Z1958,(R u57 Z2922 57),Z3987⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3992,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1103 85),(R u37 Z1972 37),(R u57 Z2929 57)⟩,⟨⟨(R Z352 u69 69),Z4075,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u121 Z1280 121),Z2339,(R Z3262 u123 123)⟩,⟨(R Z718 u74 74),Z1543,Z2579,Z3614⟩,⟨Z934,(R Z1653 u92 92),Z2776,Z3886⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4015,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1157 85),(R u112 Z2045 112),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z465,Z4101,Z465,Z465⟩,(R Z1363 u28 28),(R u106 Z2374 106),Z3322⟩,⟨Z779,Z1562,Z2639,Z3716⟩,⟨Z980,(R Z1734 u42 42),Z2815,Z3916⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4035,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1196,(R (R (R u106 Z2164 106) u108 108) u122 122),(R u121 Z3137 121)⟩,⟨⟨(R u76 Z546 76),Z4132,(R u76 Z546 76),(R u76 Z546 76)⟩,(R u85 Z1487 85),(R u112 Z2416 112),Z3467⟩,⟨(R u112 Z819 112),Z1587,Z2660,Z3813⟩,⟨Z1022,(R u44 Z1827 44),Z2855,Z3956⟩⟩,⟨⟨⟨Z287,Z4055,Z287,Z287⟩,Z1227,(R u60 (R u44 Z2231 44) 60),(R Z3207 u122 122)⟩,⟨⟨Z622,Z4161,Z622,Z622⟩,Z1516,(R u112 (R Z2482 u108 108) 112),Z3522⟩,⟨Z897,Z1606,(R u37 (R u21 Z2710 21) 37),Z3860⟩,⟨(R u85 Z1061 85),(R u37 Z1911 37),Z2907,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3998,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1108 85),(R u101 Z1988 101),(R u121 Z2942 121)⟩,⟨⟨Z386,(R Z4080 u100 100),Z386,Z386⟩,(R Z1310 u28 28),(R u112 Z2358 112),Z3294⟩,⟨Z724,Z1547,(R Z2591 u122 122),Z3619⟩,⟨Z944,(R Z1658 u92 92),Z2793,Z3899⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4019,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1168 85),(R u112 Z2052 112),(R u57 Z3012 57)⟩,⟨⟨Z524,(R Z4107 u100 100),Z524,Z524⟩,Z1379,Z2398,Z3328⟩,⟨(R (R Z799 u12 12) u48 48),Z1569,(R Z2646 u123 123),Z3756⟩,⟨Z984,(R Z1761 u100 100),Z2830,Z3942⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4040,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1202,(R (R (R u106 (R Z2169 u74 74) 106) u108 108) u122 122),(R u121 Z3150 121)⟩,⟨⟨Z554,Z4144,Z554,Z554⟩,Z1496,Z2421,Z3495⟩,⟨(R u112 Z823 112),Z1592,(R u60 Z2664 60),Z3821⟩,⟨(R Z1036 u92 92),(R u101 Z1891 101),Z2866,Z3961⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4060,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1231,(R u37 Z2281 37),Z3225⟩,⟨Z648,Z1520,(R u112 (R Z2486 u108 108) 112),Z3564⟩,⟨Z904,(R (R Z1629 u28 28) u64 64),(R u101 (R u85 Z2736 85) 101),Z3864⟩,⟨(R u85 Z1066 85),(R u101 Z1933 101),Z2911,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4005,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1112 85),(R u101 Z1998 101),(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨Z405,Z4089,Z405,Z405⟩,Z1319,(R u112 (R u106 Z2366 106) 112),(R u112 Z3304 112)⟩,⟨Z749,Z1553,Z2601,Z3661⟩,⟨Z957,(R u37 (R u1 Z1677 1) 37),Z2797,Z3904⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4024,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1180,(R Z2086 u42 42),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩,⟨⟨Z532,(R Z4112 u100 100),Z532,Z532⟩,(R (R Z1392 u92 92) u123 123),Z2402,Z3388⟩,⟨(R u76 Z809 76),Z1573,Z2651,Z3776⟩,⟨Z990,Z1782,Z2839,Z3946⟩⟩,⟨⟨⟨Z160,Z4045,Z160,Z160⟩,Z1217,Z2183,(R Z3179 u64 64)⟩,⟨⟨(R u76 Z596 76),Z4149,(R u76 Z596 76),(R u76 Z596 76)⟩,Z1506,Z2427,Z3508⟩,⟨(R u21 (R u1 Z847 1) 21),Z1598,Z2677,Z3827⟩,⟨(R Z1040 u92 92),(R u101 Z1896 101),(R Z2885 u64 64),Z3965⟩⟩,⟨⟨⟨(R Z326 u5 5),Z4065,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u57 Z1242 57),(R u101 Z2304 101),(R Z3233 u64 64)⟩,⟨(R Z670 u69 69),Z1532,(R u121 Z2516 121),Z3572⟩,⟨Z923,Z1634,Z2753,Z3874⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1938 101),(R u57 Z2918 57),Z3984⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4009,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1140 21),Z2011,(R u57 Z2953 57)⟩,⟨⟨(R u65 Z446 65),Z4095,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1339 u74 74) u122 122),(R u112 Z2370 112),(R Z3312 u124 124)⟩,⟨Z773,Z1558,Z2618,Z3670⟩,⟨Z969,(R u101 (R u65 Z1703 65) 101),Z2806,Z3910⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4030,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1190,(R u121 Z2102 121),(R u57 Z3112 57)⟩,⟨⟨(R u76 Z542 76),Z4127,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1470,(R u112 Z2412 112),Z3418⟩,⟨(R u76 Z814 76),Z1583,(R u60 Z2655 60),Z3784⟩,⟨(R Z1014 u28 28),Z1810,Z2849,Z3951⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4050,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1222,(R (R Z2217 u108 108) u123 123),(R Z3184 u64 64)⟩,⟨⟨(R (R (R u76 (R Z615 u74 74) 76) u92 92) u108 108),Z4155,(R (R (R u76 (R Z615 u74 74) 76) u92 92) u108 108),(R (R (R u76 (R Z615 u74 74) 76) u92 92) u108 108)⟩,Z1512,(R u112 Z2471 112),Z3515⟩,⟨(R u85 (R u65 Z873 65) 85),Z1602,(R (R Z2697 u100 100) u124 124),Z3835⟩,⟨(R u21 Z1046 21),Z1905,Z2901,(R Z3969 u100 100)⟩⟩,⟨⟨⟨Z344,Z4071,Z344,Z344⟩,(R u121 Z1268 121),(R u101 Z2320 101),Z3247⟩,⟨Z685,Z1538,Z2562,Z3591⟩,⟨Z928,Z1646,Z2767,Z3880⟩,⟨(R u21 Z1080 21),(R u37 Z1959 37),(R u57 Z2923 57),Z3988⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3993 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1104 85),(R u101 Z1985 101),(R u121 Z2939 121)⟩,⟨⟨Z353,Z4077,Z353,Z353⟩,Z1282,Z2349,(R Z3263 u123 123)⟩,⟨(R Z719 u74 74),Z1544,Z2586,Z3615⟩,⟨Z936,(R Z1654 u92 92),Z2790,Z3896⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4016,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1159 85),(R u112 Z2046 112),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z476,Z4102,Z476,Z476⟩,(R Z1364 u28 28),Z2382,Z3323⟩,⟨Z780,Z1563,(R Z2641 u123 123),Z3727⟩,⟨Z981,(R u106 Z1755 106),Z2823,Z3917⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4036,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1197,(R (R (R u106 (R Z2166 u74 74) 106) u108 108) u122 122),(R u121 Z3138 121)⟩,⟨⟨(R u76 Z547 76),Z4141,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u85 Z1488 85),(R u112 Z2417 112),Z3473⟩,⟨(R u76 Z820 76),Z1588,(R u60 Z2661 60),Z3814⟩,⟨Z1027,(R u37 (R Z1888 u5 5) 37),Z2856,Z3957⟩⟩,⟨⟨⟨Z288,Z4057,Z288,Z288⟩,Z1228,(R (R u44 (R (R Z2245 u12 12) u42 42) 44) u48 48),(R Z3209 u122 122)⟩,⟨⟨(R Z643 u5 5),Z4163,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1517,(R u112 (R Z2483 u108 108) 112),Z3524⟩,⟨Z898,Z1608,(R u37 (R u21 Z2716 21) 37),Z3861⟩,⟨(R u85 Z1062 85),(R u37 Z1913 37),Z2908,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4001,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1109 85),(R u101 Z1995 101),(R u121 Z2943 121)⟩,⟨⟨Z400,Z4083,Z400,Z400⟩,(R Z1311 u28 28),(R u112 Z2359 112),(R u112 Z3298 112)⟩,⟨Z728,Z1548,(R Z2592 u122 122),Z3620⟩,⟨Z945,Z1659,Z2794,Z3900⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4020,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1169 85),(R u112 Z2057 112),(R u57 Z3013 57)⟩,⟨⟨Z528,(R Z4108 u100 100),Z528,Z528⟩,(R (R Z1389 u92 92) u123 123),Z2399,Z3335⟩,⟨(R u76 Z804 76),Z1570,Z2647,Z3763⟩,⟨Z985,Z1765,Z2832,Z3943⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4042,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1213,Z2170,Z3155⟩,⟨⟨Z557,Z4146,Z557,Z557⟩,Z1500,Z2424,Z3500⟩,⟨Z830,Z1595,(R u60 Z2665 60),Z3823⟩,⟨(R Z1037 u92 92),(R u101 Z1892 101),(R Z2880 u64 64),Z3962⟩⟩,⟨⟨⟨Z305,Z4061,Z305,Z305⟩,Z1232,(R u37 Z2287 37),Z3226⟩,⟨(R Z666 u69 69),Z1527,(R u112 (R Z2487 u108 108) 112),Z3566⟩,⟨Z906,(R Z1630 u64 64),(R u101 (R u85 Z2742 85) 101),Z3866⟩,⟨(R u85 Z1068 85),(R u101 Z1934 101),(R u57 Z2914 57),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4006,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1130 21),(R u101 Z1999 101),(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨Z406,Z4092,Z406,Z406⟩,(R (R Z1336 u92 92) u122 122),(R u112 (R u106 Z2367 106) 112),Z3305⟩,⟨Z756,Z1554,Z2613,Z3663⟩,⟨Z959,(R u37 (R u1 Z1678 1) 37),Z2802,Z3905⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4026,(R Z87 u74 74),(R Z87 u74 74)⟩,Z1182,(R u121 (R u106 Z2093 106) 121),Z3105⟩,⟨⟨(R Z534 u12 12),(R Z4113 u100 100),(R Z534 u12 12),(R Z534 u12 12)⟩,(R Z1393 u123 123),(R Z2404 u48 48),Z3395⟩,⟨(R u112 (R u76 Z810 76) 112),Z1579,(R u60 Z2652 60),Z3778⟩,⟨Z992,Z1788,Z2840,Z3947⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4046,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1218,Z2188,(R Z3180 u64 64)⟩,⟨⟨(R (R u76 (R Z612 u74 74) 76) u92 92),Z4150,(R (R u76 (R Z612 u74 74) 76) u92 92),(R (R u76 (R Z612 u74 74) 76) u92 92)⟩,Z1507,Z2428,Z3509⟩,⟨(R u21 (R u1 Z849 1) 21),Z1599,Z2680,Z3829⟩,⟨(R Z1041 u92 92),(R u101 Z1898 101),Z2886,Z3966⟩⟩,⟨⟨⟨Z334,Z4066,Z334,Z334⟩,(R u57 Z1248 57),(R u101 Z2310 101),(R Z3234 u64 64)⟩,⟨Z671,Z1533,Z2541,Z3574⟩,⟨Z924,Z1636,Z2764,Z3875⟩,⟨Z1076,(R u101 Z1939 101),(R u57 Z2919 57),Z3985⟩⟩⟩,⟨⟨⟨⟨Z35,Z4010,Z35,Z35⟩,(R u21 Z1142 21),Z2023,(R u57 Z2955 57)⟩,⟨⟨(R u65 Z447 65),Z4096,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R (R Z1340 u74 74) u92 92) u122 122),(R u112 Z2371 112),Z3317⟩,⟨Z774,Z1559,Z2619,Z3677⟩,⟨Z970,(R u101 (R u65 Z1704 65) 101),Z2811,Z3911⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4032,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1191,(R u121 Z2106 121),(R u57 Z3117 57)⟩,⟨⟨(R u76 Z543 76),Z4128,(R u76 Z543 76),(R u76 Z543 76)⟩,(R u85 Z1475 85),(R u112 Z2413 112),Z3425⟩,⟨(R u76 Z815 76),Z1584,(R u60 Z2656 60),Z3787⟩,⟨(R Z1015 u28 28),Z1811,Z2850,Z3953⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4051,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1223,(R (R Z2219 u108 108) u123 123),Z3204⟩,⟨⟨(R (R (R u76 Z616 76) u92 92) u108 108),Z4158,(R (R (R u76 Z616 76) u92 92) u108 108),(R (R (R u76 Z616 76) u92 92) u108 108)⟩,Z1513,(R u112 Z2475 112),Z3517⟩,⟨(R u85 (R u65 Z875 65) 85),Z1603,(R (R Z2698 u100 100) u124 124),Z3854⟩,⟨(R u21 Z1049 21),(R u37 Z1907 37),Z2903,Z3971⟩⟩,⟨⟨⟨Z346,Z4072,Z346,Z346⟩,(R u121 Z1271 121),(R u101 Z2322 101),(R Z3258 u123 123)⟩,⟨Z687,Z1539,Z2563,Z3593⟩,⟨Z929,Z1647,Z2768,Z3881⟩,⟨(R u21 Z1081 21),(R u37 Z1960 37),(R u57 Z2925 57),Z3989⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3994 u100 100),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1106 85),(R u101 Z1986 101),(R u121 Z2940 121)⟩,⟨⟨Z374,Z4078,Z374,Z374⟩,Z1288,(R (R Z2351 u42 42) u48 48),Z3292⟩,⟨(R Z720 u74 74),Z1545,(R Z2588 u122 122),Z3616⟩,⟨Z941,(R Z1655 u92 92),Z2791,Z3897⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4017,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1166 85),Z2047,(R u57 Z3010 57)⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R Z4104 u100 100),(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,(R Z1365 u28 28),Z2394,Z3325⟩,⟨Z785,Z1565,(R Z2642 u123 123),Z3742⟩,⟨Z982,(R u106 Z1756 106),Z2824,Z3940⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4037,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1199,(R (R (R u106 (R Z2167 u74 74) 106) u108 108) u122 122),(R u121 Z3143 121)⟩,⟨⟨(R u76 Z548 76),Z4142,(R u76 Z548 76),(R u76 Z548 76)⟩,(R u85 Z1490 85),(R u112 Z2418 112),Z3488⟩,⟨(R u112 (R u76 Z821 76) 112),Z1589,(R u60 Z2662 60),Z3816⟩,⟨Z1028,(R u101 Z1889 101),Z2859,Z3959⟩⟩,⟨⟨⟨Z291,Z4058,Z291,Z291⟩,Z1229,Z2276,(R Z3210 u122 122)⟩,⟨⟨Z645,Z4164,Z645,Z645⟩,Z1518,(R u112 (R Z2484 u108 108) 112),Z3525⟩,⟨Z901,(R Z1627 u28 28),(R u37 (R u21 Z2719 21) 37),Z3862⟩,⟨(R u85 Z1064 85),Z1931,Z2909,Z3977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4003,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1110 85),(R u101 Z1996 101),(R u121 Z2944 121)⟩,⟨⟨Z403,Z4084,Z403,Z403⟩,(R Z1312 u28 28),(R u106 Z2361 106),Z3299⟩,⟨Z745,Z1550,(R Z2593 u122 122),Z3641⟩,⟨Z954,(R u37 (R u1 Z1666 1) 37),Z2795,Z3901⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4021,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1170 85),(R Z2060 u100 100),(R u57 Z3014 57)⟩,⟨⟨Z529,(R Z4109 u100 100),Z529,Z529⟩,(R (R Z1390 u92 92) u123 123),Z2400,Z3339⟩,⟨(R u112 Z807 112),Z1571,Z2648,Z3769⟩,⟨Z988,Z1773,Z2837,Z3944⟩⟩,⟨⟨⟨Z141,Z4043,Z141,Z141⟩,Z1215,(R u44 Z2175 44),Z3158⟩,⟨⟨Z558,Z4147,Z558,Z558⟩,Z1501,Z2425,Z3501⟩,⟨(R u21 (R u1 Z836 1) 21),Z1596,(R u60 Z2667 60),Z3825⟩,⟨Z1038,(R u101 Z1894 101),(R Z2881 u64 64),Z3963⟩⟩,⟨⟨⟨Z308,Z4063,Z308,Z308⟩,Z1235,(R u37 Z2290 37),Z3228⟩,⟨(R Z668 u69 69),Z1529,(R u57 Z2490 57),Z3568⟩,⟨Z920,(R (R Z1631 u28 28) u64 64),(R u101 (R u85 Z2745 85) 101),Z3868⟩,⟨(R u85 Z1069 85),(R u101 Z1936 101),(R u57 Z2915 57),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4007,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1131 21),(R u101 Z2000 101),(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨(R u1 Z408 1),Z4093,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R (R Z1337 u74 74) u92 92) u122 122),(R u112 (R u106 Z2368 106) 112),(R u112 Z3306 112)⟩,⟨Z769,Z1556,Z2615,Z3665⟩,⟨Z962,(R u101 (R u65 Z1692 65) 101),Z2803,(R Z3906 u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4027,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1187,(R u121 (R u106 Z2096 106) 121),(R u57 Z3106 57)⟩,⟨⟨(R u76 Z539 76),Z4125,(R u76 Z539 76),(R u76 Z539 76)⟩,Z1447,(R u112 Z2409 112),Z3399⟩,⟨(R u112 Z812 112),Z1580,Z2653,Z3780⟩,⟨(R Z1011 u28 28),Z1808,Z2841,Z3948⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4048,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1219,Z2196,(R Z3181 u64 64)⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),Z4152,(R (R u76 (R Z613 u74 74) 76) u108 108),(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,Z1510,Z2434,Z3510⟩,⟨(R u85 (R u65 Z862 65) 85),Z1600,Z2686,Z3830⟩,⟨(R u21 Z1044 21),(R u101 Z1901 101),Z2888,Z3967⟩⟩,⟨⟨⟨Z335,(R Z4067 u100 100),Z335,Z335⟩,(R u57 Z1251 57),(R u101 Z2311 101),(R Z3235 u64 64)⟩,⟨Z678,Z1536,Z2554,Z3577⟩,⟨Z925,Z1640,Z2765,Z3876⟩,⟨(R u21 Z1077 21),(R u101 Z1941 101),(R u57 Z2920 57),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4013,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1144 21),Z2030,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u65 Z450 65),Z4099,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1341,(R u106 Z2372 106),Z3318⟩,⟨Z775,Z1560,Z2626,Z3696⟩,⟨Z971,Z1712,Z2813,Z3913⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4033,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1193,(R u121 Z2109 121),(R u57 Z3118 57)⟩,⟨⟨(R u76 Z544 76),Z4129,(R u76 Z544 76),(R u76 Z544 76)⟩,(R u85 Z1481 85),(R u112 Z2414 112),Z3427⟩,⟨(R u112 (R u76 Z816 76) 112),Z1585,(R u60 Z2658 60),Z3792⟩,⟨Z1016,(R Z1813 u100 100),Z2851,Z3954⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4052,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1225,(R (R Z2220 u108 108) u123 123),(R Z3205 u122 122)⟩,⟨⟨(R (R (R u76 (R Z617 u74 74) 76) u92 92) u108 108),Z4159,(R (R (R u76 (R Z617 u74 74) 76) u92 92) u108 108),(R (R (R u76 (R Z617 u74 74) 76) u92 92) u108 108)⟩,Z1514,(R u112 Z2476 112),Z3519⟩,⟨Z883,Z1604,(R (R Z2699 u100 100) u124 124),Z3858⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1908 37),Z2904,Z3973⟩⟩,⟨⟨⟨(R Z347 u69 69),Z4073,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u121 Z1274 121),Z2325,(R Z3259 u123 123)⟩,⟨Z689,Z1540,Z2565,Z3596⟩,⟨Z930,Z1648,Z2770,Z3882⟩,⟨(R u21 Z1083 21),(R u37 Z1961 37),(R u57 Z2927 57),Z3990⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
