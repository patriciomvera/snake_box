import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2755261 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522869) (lf 57349) (lf 57349)) (node (lf 8191210140627843104918) (lf 13422649416) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823350956063) (lf 69825498701903)) (node (node (lf 110511187370119) (lf 3228009) (lf 110511187370119) (lf 110511187370119)) (lf 6641602578041397330052) (lf 127008023044231) (lf 57731273498665)) (node (node (lf 12013707411) (lf 15771828248) (lf 12013707411) (lf 12013707411)) (lf 15906349229) (lf 6375989319) (lf 17248886961)) (node (node (lf 1261021641035644936) (lf 1032227) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 104465551376534) (lf 122060220809414) (lf 3416479))) (node (node (node (lf 4630585349) (lf 3178821) (lf 4630585349) (lf 4630585349)) (node (lf 35736342732817) (lf 126458199326806) (lf 35736342732817) (lf 35736342732817)) (lf 1441187619047604256) (lf 1843297)) (node (node (lf 9887797121270329483268) (lf 3473785) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8486285992611741450374) (lf 128107132035271) (lf 15638257833)) (node (node (lf 46730922074117) (lf 125354795368476) (lf 46730922074117) (lf 46730922074117)) (lf 16040583343) (lf 44535523123217) (lf 991319)) (node (node (lf 120409073885339) (lf 12080144436) (lf 120409073885339) (lf 120409073885339)) (lf 4094124059) (lf 14967070875) (lf 3490065))) (node (node (node (lf 4764803079) (lf 3342667) (lf 4764803079) (lf 4764803079)) (node (lf 88521223381137) (lf 136354743648356) (lf 88521223381137) (lf 88521223381137)) (lf 46734143692805) (lf 1153045214564843680)) (node (node (lf 9961593105863934074886) (lf 3539327) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 876589) (lf 1679555) (lf 1925347)) (node (node (lf 99516339626117) (lf 125354929586206) (lf 99516339626117) (lf 99516339626117)) (lf 11879702673) (lf 15101206733) (lf 208915598639164)) (node (node (lf 88521223397525) (lf 116561118134336) (lf 88521223397525) (lf 88521223397525)) (lf 35738221977645) (lf 68725718556749) (lf 3522841))) (node (node (node (lf 1122313) (lf 3277149) (lf 1122313) (lf 1122313)) (node (lf 1859747) (lf 16912466044) (lf 1859747) (lf 1859747)) (lf 8412634141899923931268) (lf 1062977070778040484)) (node (node (lf 82208726765350394861289480) (lf 85772107743256) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 4094042157) (lf 14027432133) (lf 1957999)) (node (node (lf 118208171548823) (lf 14227767331) (lf 118208171548823) (lf 118208171548823)) (lf 1482805) (lf 186923151433796) (lf 141304224555201)) (node (node (lf 34636696870935) (lf 15301640259) (lf 34636696870935) (lf 34636696870935)) (lf 139101174472885) (lf 123709890863261) (lf 3457321)))) (node (node (node (node (lf 1106053) (lf 3309885) (lf 1106053) (lf 1106053)) (node (lf 1318945) (lf 13422805064) (lf 1318945) (lf 1318945)) (lf 106115691405471) (lf 69825364353055)) (node (node (lf 110510650499205) (lf 3244397) (lf 110510650499205) (lf 110510650499205)) (lf 1368103) (lf 1646665) (lf 66527500738633)) (node (node (lf 14161240211) (lf 86871887822876) (lf 14161240211) (lf 14161240211)) (lf 3288719399) (lf 14027448519) (lf 1153052362329948336)) (node (node (lf 720660063086346376) (lf 13087604776) (lf 720660063086346376) (lf 720660063086346376)) (lf 2039989) (lf 999917328870719638) (lf 3514795))) (node (node (node (lf 10000343173) (lf 3342661) (lf 10000343173) (lf 10000343173)) (node (lf 53328528744465) (lf 138552827412566) (lf 53328528744465) (lf 53328528744465)) (lf 106115557105825) (lf 53332555735073)) (node (node (lf 112709673787525) (lf 3219847) (lf 112709673787525) (lf 112709673787525)) (lf 57727649128485) (lf 8560226109437932765320) (lf 15638241481)) (node (node (lf 46732801122309) (lf 138548935098396) (lf 46732801122309) (lf 46732801122309)) (lf 35737416622121) (lf 53331750363153) (lf 2039929)) (node (node (lf 981886983952629915) (lf 117659824472116) (lf 981886983952629915) (lf 981886983952629915)) (lf 16845873339) (lf 1810525) (lf 3277077))) (node (node (node (lf 4765048839) (lf 3260753) (lf 4765048839) (lf 4765048839)) (node (lf 123708011454621) (lf 15772467302) (lf 123708011454621) (lf 123708011454621)) (lf 97926090784102505085681668) (lf 1876069)) (node (node (lf 96217938927759) (lf 92368640737296) (lf 96217938927759) (lf 96217938927759)) (lf 876603) (lf 1794243) (lf 68726792429613)) (node (node (lf 6641530511650192507012) (lf 138549069316126) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12953460909) (lf 123709085524113) (lf 141304224653501)) (node (node (lf 103914654638229) (lf 126456722931776) (lf 103914654638229) (lf 103914654638229)) (lf 68723839311917) (lf 105181121517887267174711324) (lf 3391773))) (node (node (node (lf 40134925950983) (lf 3211615) (lf 40134925950983) (lf 40134925950983)) (lf 55528894308389) (lf 56630687899719) (lf 1892455)) (node (node (lf 6493974569610265067656) (lf 92369177608216) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3020201997) (lf 14832738501) (lf 13503516619794991923246)) (node (node (lf 118208171532435) (lf 15033172003) (lf 118208171532435) (lf 118208171532435)) (lf 169328347742228) (lf 1531274456545656852) (lf 17248821441)) (node (node (lf 86441664369572614550798350) (lf 1597547) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 103915996946589) (lf 139103053717661) (lf 3195179)))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1204359) (lf 1204359)) (node (lf 18144022437905) (lf 126458065109076) (lf 18144022437905) (lf 18144022437905)) (lf 12819325087) (lf 123710025195679)) (node (node (lf 110511187435657) (lf 3285391) (lf 110511187435657) (lf 110511187435657)) (lf 10847144907794593103878) (lf 12101532530700077023300) (lf 13282196222757368004680)) (node (node (lf 29138736029715) (lf 98966515908636) (lf 29138736029715) (lf 29138736029715)) (lf 4228243495) (lf 16040714439) (lf 2056403)) (node (node (lf 50029859676187) (lf 123156577386536) (lf 50029859676187) (lf 50029859676187)) (lf 1384601) (lf 6376087579) (lf 3178765))) (node (node (node (lf 11074117765) (lf 3457353) (lf 11074117765) (lf 11074117765)) (node (lf 88521357631633) (lf 15033262176) (lf 88521357631633) (lf 88521357631633)) (lf 1614019) (lf 1585320401457250336)) (node (node (lf 95118293049477) (lf 3441021) (lf 95118293049477) (lf 95118293049477)) (lf 10920940888539839889416) (lf 647245) (lf 16712016073)) (node (node (lf 117108257235091) (lf 98966650126366) (lf 117108257235091) (lf 117108257235091)) (lf 26941055115281) (lf 14027448521) (lf 16980599003)) (node (node (lf 33537051025429) (lf 12080472116) (lf 33537051025429) (lf 33537051025429)) (lf 16845856923) (lf 68725718605909) (lf 3277079))) (node (node (node (lf 13355786375) (lf 3424597) (lf 13355786375) (lf 13355786375)) (node (lf 7084274890716363292816) (lf 16643981419) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 125908377215173) (lf 1603340847951945796)) (node (node (lf 783713206245908614) (lf 116557896908816) (lf 783713206245908614) (lf 783713206245908614)) (lf 1925293) (lf 6241787981) (lf 15906676941)) (node (node (lf 1237015) (lf 12080021539) (lf 1237015) (lf 1237015)) (lf 12953460881) (lf 14698586323) (lf 1153060609606779068)) (node (node (lf 6936696433977169445004) (lf 138551351017536) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 68723570745373) (lf 123709890977949) (lf 3359007))) (node (node (node (lf 22541666230281) (lf 3440993) (lf 22541666230281) (lf 22541666230281)) (lf 95119098552453) (lf 127007486189767) (lf 131407143297191)) (node (node (lf 7674638256168252850312) (lf 13087473688) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879686309) (lf 14832738445) (lf 1076488969238724782)) (node (node (lf 14429708439) (lf 15435874339) (lf 14429708439) (lf 14429708439)) (lf 12685058213) (lf 120960574963860) (lf 3195139)) (node (node (lf 122606352326811) (lf 16913031292) (lf 122606352326811) (lf 122606352326811)) (lf 7084401006900703232156) (lf 9298167940976811278492) (lf 3326251)))) (node (node (node (node (lf 1597587) (lf 3473729) (lf 1597587) (lf 1597587)) (node (lf 53330676293663) (lf 138552693194836) (lf 53330676293663) (lf 53330676293663)) (lf 35738356260913) (lf 122610245099679)) (node (node (lf 7379454313395251101828) (lf 3252619) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 127004935774343) (lf 12101532530700077006856) (lf 128108608659657)) (node (node (lf 15944596496389) (lf 109961632350236) (lf 15944596496389) (lf 15944596496389)) (lf 11879702695) (lf 16040714383) (lf 1728691)) (node (node (lf 102815008792731) (lf 136350717116456) (lf 102815008792731) (lf 102815008792731)) (lf 16711491737) (lf 16846135515) (lf 3211535))) (node (node (node (lf 13221798021) (lf 3195211) (lf 13221798021) (lf 13221798021)) (node (lf 123705863954585) (lf 15033417824) (lf 123705863954585) (lf 123705863954585)) (lf 1613893) (lf 1153045214564942032)) (node (node (lf 918828892453732493) (lf 3359103) (lf 918828892453732493) (lf 918828892453732493)) (lf 11342749833) (lf 745551) (lf 893035)) (node (node (lf 86321931657349) (lf 109961766567966) (lf 86321931657349) (lf 86321931657349)) (lf 11215908654132681342992) (lf 14027448465) (lf 2072701)) (node (node (lf 85837127537679366701088780) (lf 12080627764) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 35738222026781) (lf 53332555767837) (lf 3408153))) (node (node (node (lf 11208417415) (lf 3359063) (lf 11208417415) (lf 11208417415)) (node (lf 319523) (lf 1032299) (lf 319523) (lf 319523)) (lf 117111747289221) (lf 128108474425541)) (node (node (lf 1187857) (lf 126453501706256) (lf 1187857) (lf 1187857)) (lf 1532067) (lf 7315497029) (lf 15906480301)) (node (node (lf 47830836387863) (lf 1597475) (lf 47830836387863) (lf 47830836387863)) (lf 12148170899) (lf 14698569875) (lf 17249050873)) (node (node (lf 8117414155484147122316) (lf 14227767363) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 139101174472891) (lf 123709890928845) (lf 3260711))) (node (node (node (lf 79791760605864921497911300) (lf 3391845) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 99517413499013) (lf 127007083520135) (lf 1071984270166769830)) (node (node (lf 1812111379) (lf 123155503644696) (lf 1812111379) (lf 1812111379)) (lf 12684992677) (lf 5436465223) (lf 17248936145)) (node (node (lf 18143619751945) (lf 16643981347) (lf 18143619751945) (lf 18143619751945)) (lf 1466535) (lf 1761367) (lf 3293443)) (node (node (lf 122606218076303) (lf 117661166649416) (lf 122606218076303) (lf 122606218076303)) (lf 35738356244511) (lf 53332690034719) (lf 3391797))))) (node (node (node (node (node (lf 286725) (lf 3178813) (lf 286725) (lf 286725)) (node (lf 8191210140627843104910) (lf 15772221512) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 69823216607263) (lf 53332689936415)) (node (node (lf 110512261111943) (lf 3342697) (lf 110512261111943) (lf 110512261111943)) (lf 8412490009117514285188) (lf 7896134315035445444742) (lf 66527500755017)) (node (node (lf 14161191059) (lf 136349643374616) (lf 14161191059) (lf 14161191059)) (lf 15906218125) (lf 7449731143) (lf 1153052362330144976)) (node (node (lf 1261025489527685128) (lf 1335422) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1581237) (lf 122060220809366) (lf 3449251))) (node (node (node (lf 4630683653) (lf 3195205) (lf 4630683653) (lf 4630683653)) (node (lf 53328528777233) (lf 14362173526) (lf 53328528777233) (lf 53328528777233)) (lf 1441187618913386528) (lf 53332690051153)) (node (node (lf 9887797121271134789636) (lf 3506553) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1384489) (lf 114912455614601) (lf 136904835915977)) (node (node (lf 46732801155093) (lf 126454307012636) (lf 46732801155093) (lf 46732801155093)) (lf 16040452239) (lf 53331750412305) (lf 1040487)) (node (node (lf 102815008776339) (lf 13087703092) (lf 102815008776339) (lf 102815008776339)) (lf 4228341787) (lf 14698569883) (lf 3522833))) (node (node (node (lf 1543626759) (lf 3178833) (lf 1543626759) (lf 1543626759)) (node (lf 123705863938201) (lf 138553766936676) (lf 123705863938201) (lf 123705863938201)) (lf 55530236715013) (lf 1153045214430625952)) (node (node (lf 9961593105864873598982) (lf 83572547584016) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 385059) (lf 1794253) (lf 2056427)) (node (node (lf 117108525670533) (lf 126454441230366) (lf 117108525670533) (lf 117108525670533)) (lf 97318390276241) (lf 123709085556881) (lf 1711436585126035516)) (node (node (lf 103914654638235) (lf 117660629778496) (lf 103914654638235) (lf 103914654638235)) (lf 35738221977629) (lf 68725718556701) (lf 3244315))) (node (node (node (lf 13745036271623) (lf 3293533) (lf 13745036271623) (lf 13745036271623)) (lf 1351717) (lf 8412670170696942895236) (lf 1044961022799544484)) (node (node (lf 82209907429036952849072136) (lf 86871619387416) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 3288702989) (lf 14832771277) (lf 69826438291535)) (node (node (lf 118207768879239) (lf 14228414548) (lf 118207768879239) (lf 118207768879239)) (lf 33538661720085) (lf 186923151433748) (lf 17249018081)) (node (node (lf 52231030431767) (lf 15302418532) (lf 52231030431767) (lf 52231030431767)) (lf 106115557073053) (lf 139103322218653) (lf 3506473)))) (node (node (node (node (lf 1204357) (lf 3162431) (lf 1204357) (lf 1204357)) (node (lf 18144022470681) (lf 117661971955796) (lf 18144022470681) (lf 18144022470681)) (lf 12953575599) (lf 105784551419033653416149022)) (node (node (lf 110511187370117) (lf 3309933) (lf 110511187370117) (lf 110511187370117)) (lf 25841275035655) (lf 44535120437257) (lf 66527500738601)) (node (node (lf 7748434236364146507923) (lf 10469269532) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228259887) (lf 14966989007) (lf 1153052362061512880)) (node (node (lf 1269787) (lf 109962437656616) (lf 1269787) (lf 1269787)) (lf 1581225) (lf 1794139) (lf 3547567))) (node (node (node (lf 11074084997) (lf 3342663) (lf 11074084997) (lf 11074084997)) (node (lf 53330676293657) (lf 14362329174) (lf 53330676293657) (lf 53330676293657)) (lf 9445602264933595480224) (lf 1585320401457348688)) (node (node (lf 95118293082253) (lf 3375485) (lf 95118293082253) (lf 95118293082253)) (lf 57727649128457) (lf 1044945627757707400) (lf 15638241449)) (node (node (lf 83418980732527781374738436) (lf 10470015004) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 26941189333009) (lf 12396576851988690042896) (lf 25233924200)) (node (node (lf 981886983818403986) (lf 123157382692916) (lf 981886983818403986) (lf 981886983818403986)) (lf 12819325083) (lf 53332555817045) (lf 3293461))) (node (node (node (lf 9597689991) (lf 3293521) (lf 9597689991) (lf 9597689991)) (node (lf 123705863905425) (lf 136354877866086) (lf 123705863905425) (lf 123705863905425)) (lf 117111747322053) (lf 59930430971941)) (node (node (lf 113810124972175) (lf 98965710602256) (lf 113810124972175) (lf 113810124972175)) (lf 10994736881380318609442) (lf 1053962173398220994) (lf 13429720636300764741676)) (node (node (lf 7822230220957885309074) (lf 10604232734) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 11879686289) (lf 14027399313) (lf 139104127525053)) (node (node (lf 103914654638221) (lf 12885778496) (lf 103914654638221) (lf 103914654638221)) (lf 68723839311901) (lf 105181121531399715324264476) (lf 3440925))) (node (node (node (lf 13745036271621) (lf 3318163) (lf 13745036271621) (lf 13745036271621)) (lf 55528088969221) (lf 47833655336967) (lf 131407277777063)) (node (node (lf 7674566190327676371080) (lf 98966247473176) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4094009357) (lf 15906480325) (lf 16040911055)) (node (node (lf 14429642899) (lf 15033720928) (lf 14429642899) (lf 14429642899)) (lf 1387141674136010772) (lf 117112149942421) (lf 1157563659344150720)) (node (node (lf 86441664369572614550765582) (lf 16643981379) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 139100905971885) (lf 139103053652125) (lf 3244331)))) (node (node (node (node (lf 1335431) (lf 3375425) (lf 1335431) (lf 1335431)) (node (lf 35736342749209) (lf 14227955796) (lf 35736342749209) (lf 35736342749209)) (lf 12819226783) (lf 123710025162959)) (node (node (lf 110512261177481) (lf 3309935) (lf 110512261177481) (lf 110512261177481)) (lf 127005338443943) (lf 12101424440460528091144) (lf 13282196222757367775272)) (node (node (lf 46730922074131) (lf 105563585773596) (lf 46730922074131) (lf 46730922074131)) (lf 7449468967) (lf 13893165199) (lf 2056371)) (node (node (lf 10404369013426366930962) (lf 125355600674856) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 2039977) (lf 1558297154291458074) (lf 3195149))) (node (node (node (lf 13221601413) (lf 3490121) (lf 13221601413) (lf 13221601413)) (node (lf 106113677910173) (lf 15772418144) (lf 106113677910173) (lf 106113677910173)) (lf 1630403) (lf 1585320401323032608)) (node (node (lf 112710479093893) (lf 3473789) (lf 112710479093893) (lf 112710479093893)) (lf 10920940892388331929608) (lf 630851) (lf 16712016041)) (node (node (lf 99516339626131) (lf 105563719991326) (lf 99516339626131) (lf 99516339626131)) (lf 35737416605713) (lf 114912858284177) (lf 16980598971)) (node (node (lf 51129237069845) (lf 15772057652) (lf 51129237069845) (lf 51129237069845)) (lf 9224227824150620029082) (lf 68725718605853) (lf 3293463))) (node (node (node (lf 10134610055) (lf 3473749) (lf 10134610055) (lf 10134610055)) (node (lf 8265006124671490523280) (lf 16644923512) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 117111478853765) (lf 1603340847951945764)) (node (node (lf 927828394321764486) (lf 117657408552976) (lf 927828394321764486) (lf 927828394321764486)) (lf 1433763) (lf 7315529805) (lf 15906676909)) (node (node (lf 17044108140563) (lf 12080930868) (lf 17044108140563) (lf 17044108140563)) (lf 7084346957107568115856) (lf 14295916691) (lf 1139548160517701820)) (node (node (lf 8117288054694580748428) (lf 12885934144) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 95507501207548606221221916) (lf 139103053766869) (lf 3522847))) (node (node (node (lf 40133852274697) (lf 3490145) (lf 40133852274697) (lf 40133852274697)) (lf 125905692598437) (lf 113812943986823) (lf 1071984270166999238)) (node (node (lf 7674638256168252833928) (lf 109961363914776) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12685025453) (lf 15906480269) (lf 17248936173)) (node (node (lf 14429642887) (lf 15436374118) (lf 14429642887) (lf 14429642887)) (lf 12685058197) (lf 117112082825364) (lf 3227907)) (node (node (lf 88521357582479) (lf 1032259) (lf 88521357582479) (lf 88521357582479)) (lf 9298023808194401697964) (lf 1826911) (lf 3178801)))) (node (node (node (node (lf 873787397950718084) (lf 3506497) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 18143888220177) (lf 14228111444) (lf 18143888220177) (lf 18143888220177)) (lf 11806208975238779502624) (lf 122609976598687)) (node (node (lf 7379454317793297612932) (lf 3408249) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 11745419399) (lf 114912455614661) (lf 128108608659625)) (node (node (lf 29139004497941) (lf 116558702215196) (lf 29139004497941) (lf 29139004497941)) (lf 16040468655) (lf 8781650092566125265038) (lf 137454121795762)) (node (node (lf 120407194837147) (lf 138549740404776) (lf 120407194837147) (lf 120407194837147)) (lf 1116998272785121432) (lf 14832853147) (lf 3244303))) (node (node (node (lf 7231862348606289805445) (lf 3244363) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 106113677910161) (lf 126459138850916) (lf 106113677910161) (lf 106113677910161)) (lf 46734412161093) (lf 1013431976714698912)) (node (node (lf 918828892453707908) (lf 3383707) (lf 918828892453707908) (lf 918828892453707908)) (lf 8560081976655523119240) (lf 876623) (lf 909419)) (node (node (lf 117108525703317) (lf 116558836432926) (lf 117108525703317) (lf 117108525703317)) (lf 11879702697) (lf 123709085556937) (lf 68726792364093)) (node (node (lf 85837127663781805736280084) (lf 12885450816) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723839311931) (lf 68725987057741) (lf 3424537))) (node (node (node (lf 13355901063) (lf 3359067) (lf 13355901063) (lf 13355901063)) (node (lf 1351843) (lf 1925246) (lf 1351843) (lf 1351843)) (lf 125907840311429) (lf 130307497681093)) (node (node (lf 26939175837705) (lf 136349106503696) (lf 26939175837705) (lf 26939175837705)) (lf 1053944579064430754) (lf 5167947789) (lf 139104127590605)) (node (node (lf 47830433718279) (lf 1597603) (lf 47830433718279) (lf 47830433718279)) (lf 1532083) (lf 8043744303020015894674) (lf 141304224751841)) (node (node (lf 8117414157133615890572) (lf 14228676692) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 103916399665309) (lf 139103322218709) (lf 3326247))) (node (node (node (lf 84122371432583) (lf 3424613) (lf 84122371432583) (lf 84122371432583)) (lf 125906229502117) (lf 127008023109831) (lf 1071983720075411622)) (node (node (lf 1812127763) (lf 125354526933016) (lf 1812127763) (lf 1812127763)) (lf 11611185293) (lf 6376005711) (lf 15906709713)) (node (node (lf 10330320810210796666888) (lf 16644333688) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1564839) (lf 1540282755446259734) (lf 3318163)) (node (node (lf 122608365592719) (lf 123158724870216) (lf 122608365592719) (lf 122608365592719)) (lf 69823350956091) (lf 53332690001999) (lf 3424565))))) (node (node (node (node (node (lf 548869) (lf 3195197) (lf 548869) (lf 548869)) (node (lf 8191210140627843072142) (lf 136352864600136) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 11732696719070832476190) (lf 69825498701855)) (node (node (lf 84122371432581) (lf 3178861) (lf 84122371432581) (lf 84122371432581)) (lf 8412526037914533249156) (lf 8486430125394151096454) (lf 66527500754985)) (node (node (lf 10403111059) (lf 138548666662936) (lf 10403111059) (lf 10403111059)) (lf 8707709976289488437388) (lf 5302181903) (lf 1153052362330144944)) (node (node (lf 1261025489527668744) (lf 98967321215016) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1482921) (lf 118211594469526) (lf 3457285))) (node (node (node (lf 78582687194285503361908741) (lf 3227973) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 53330676293661) (lf 15772336214) (lf 53330676293661) (lf 53330676293661)) (lf 12953559201) (lf 53332690051105)) (node (node (lf 86321394720901) (lf 3539321) (lf 86321394720901) (lf 86321394720901)) (lf 26940786663433) (lf 1044949476249747652) (lf 128108608430249)) (node (node (lf 29139004465157) (lf 10469859356) (lf 29139004465157) (lf 29139004465157)) (lf 8781505959783715618958) (lf 53331750395977) (lf 1040471)) (node (node (lf 837756402579759250) (lf 109963242962996) (lf 837756402579759250) (lf 837756402579759250)) (lf 12819341499) (lf 16846119067) (lf 3178773))) (node (node (node (lf 2617434119) (lf 3211601) (lf 2617434119) (lf 2617434119)) (node (lf 106113677893777) (lf 15301853284) (lf 106113677893777) (lf 106113677893777)) (lf 55531042086981) (lf 15504023779)) (node (node (lf 87420906365063) (lf 85771570872336) (lf 87420906365063) (lf 87420906365063)) (lf 483375) (lf 1695939) (lf 1941613)) (node (node (lf 117110136348821) (lf 10604077086) (lf 117110136348821) (lf 117110136348821)) (lf 11879686313) (lf 14027432081) (lf 1711436585126035516)) (node (node (lf 121506840682651) (lf 123158187999296) (lf 121506840682651) (lf 121506840682651)) (lf 68723839311925) (lf 68725718491165) (lf 3277083))) (node (node (node (lf 22541666164743) (lf 3342685) (lf 22541666164743) (lf 22541666164743)) (lf 29140078370853) (lf 8412670172895966150788) (lf 1062975421309026468)) (node (node (lf 82209907429036952849055752) (lf 10200834072) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 7315267629) (lf 15906513101) (lf 69826438291503)) (node (node (lf 14429659287) (lf 14362001443) (lf 14429659287) (lf 14429659287)) (lf 169328817643556) (lf 186922681532436) (lf 17249018049)) (node (node (lf 86441664234464075638292494) (lf 15435874371) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 139101174472877) (lf 139103053717709) (lf 3522857)))) (node (node (node (node (lf 1335429) (lf 3211583) (lf 1335429) (lf 1335429)) (node (lf 18144022470673) (lf 123159530176596) (lf 18144022470673) (lf 18144022470673)) (lf 12953575583) (lf 105785658223678075989245982)) (node (node (lf 110512261111941) (lf 3342701) (lf 110512261111941) (lf 110512261111941)) (lf 56628003282983) (lf 57729259970569) (lf 57731139051561)) (node (node (lf 1220629) (lf 10940022812) (lf 1220629) (lf 1220629)) (lf 3288719375) (lf 14027448463) (lf 1153051262549885104)) (node (node (lf 17044376608787) (lf 116559507521576) (lf 17044376608787) (lf 17044376608787)) (lf 1581209) (lf 6376104027) (lf 3383707))) (node (node (node (lf 13221568645) (lf 3408201) (lf 13221568645) (lf 13221568645)) (node (lf 53330676293649) (lf 125359358771296) (lf 53330676293649) (lf 53330676293649)) (lf 565315) (lf 1585320401457348640)) (node (node (lf 112710479126669) (lf 3391869) (lf 112710479126669) (lf 112710479126669)) (lf 10920688686960707141640) (lf 1044949476249747592) (lf 136904835899593)) (node (node (lf 83418980840616371454885892) (lf 10940039198) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 35737416622097) (lf 12396644407632502292496) (lf 17249018089)) (node (node (lf 981886983952621714) (lf 125356405981236) (lf 981886983952621714) (lf 981886983952621714)) (lf 16845889723) (lf 68725987057755) (lf 3162391))) (node (node (node (lf 10134560903) (lf 3342673) (lf 10134560903) (lf 10134560903)) (node (lf 123708011454617) (lf 138553901154406) (lf 123708011454617) (lf 123708011454617)) (lf 125907840344261) (lf 57731139018789)) (node (node (lf 96217938911367) (lf 105562780467216) (lf 96217938911367) (lf 96217938911367)) (lf 1433773) (lf 1679437) (lf 13429788191944845393964)) (node (node (lf 7822230220957683957892) (lf 11274616867) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12953460905) (lf 15101206673) (lf 1153060609606910172)) (node (node (lf 121506572181645) (lf 15772155968) (lf 121506572181645) (lf 121506572181645)) (lf 68723570810925) (lf 123709890978005) (lf 3490077))) (node (node (node (lf 22541666164741) (lf 3375457) (lf 22541666164741) (lf 22541666164741)) (lf 55528894275589) (lf 98531217821735768159698950) (lf 128108608413863)) (node (node (lf 7674638247921714299016) (lf 105563317338136) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7315365933) (lf 13758931085) (lf 16040911023)) (node (node (lf 10671546503) (lf 15301640227) (lf 10671546503) (lf 10671546503)) (lf 1387141674136010772) (lf 121510330671253) (lf 3162371)) (node (node (lf 88521357615255) (lf 16644595832) (lf 88521357615255) (lf 88521357615255)) (lf 139100905971869) (lf 9298167940976811344076) (lf 3260715)))) (node (node (node (node (lf 1597575) (lf 3408193) (lf 1597575) (lf 1597575)) (node (lf 53328528793625) (lf 15772319828) (lf 53328528793625) (lf 53328528793625)) (lf 864796144299262110) (lf 123710025162911)) (node (node (lf 110512261243017) (lf 3342703) (lf 110512261243017) (lf 110512261243017)) (lf 11342766215) (lf 12101532526851584983048) (lf 15638257893)) (node (node (lf 29139004465171) (lf 10469531676) (lf 29139004465171) (lf 29139004465171)) (lf 4228243471) (lf 16040845519) (lf 1859795)) (node (node (lf 10404369013426501148690) (lf 126455112319016) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 2039961) (lf 14967087323) (lf 3244301))) (node (node (node (lf 11074183301) (lf 3539273) (lf 11074183301) (lf 11074183301)) (node (lf 123705863954589) (lf 136354475212896) (lf 123705863954589) (lf 123705863954589)) (lf 1728707) (lf 123710025212065)) (node (node (lf 112711552966797) (lf 3506557) (lf 112711552966797) (lf 112711552966797)) (lf 10920940892388331913224) (lf 745549) (lf 15638012073)) (node (node (lf 117108525670547) (lf 10603749406) (lf 117108525670547) (lf 117108525670547)) (lf 35737416572945) (lf 15101206735) (lf 16846119099)) (node (node (lf 51131384569877) (lf 136351522422836) (lf 51131384569877) (lf 51131384569877)) (lf 1548349) (lf 53332555767885) (lf 3326231))) (node (node (node (lf 11208351879) (lf 3490133) (lf 11208351879) (lf 11208351879)) (node (lf 1335331) (lf 16912449643) (lf 1335331) (lf 1335331)) (lf 125907571875973) (lf 1603338648727093284)) (node (node (lf 927837190414786694) (lf 123154966773776) (lf 927837190414786694) (lf 927837190414786694)) (lf 1532079) (lf 5436448781) (lf 16980484301)) (node (node (lf 47830433718291) (lf 12885426211) (lf 47830433718291) (lf 47830433718291)) (lf 1482931) (lf 14698602707) (lf 1153060608667254972)) (node (node (lf 8117414157133615939732) (lf 13422362691) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 95509714816837451367415836) (lf 121510733455517) (lf 3227941))) (node (node (node (lf 40134926016521) (lf 3514795) (lf 40134926016521) (lf 40134926016521)) (lf 125906229469349) (lf 127008023060679) (lf 1071984270166999206)) (node (node (lf 1204243) (lf 116558433779736) (lf 1204243) (lf 1204243)) (lf 11879686285) (lf 8707854109071898083468) (lf 16040960209)) (node (node (lf 1253401) (lf 1335403) (lf 1253401) (lf 1253401)) (lf 12148056213) (lf 990909030104334484) (lf 3252619)) (node (node (lf 122606352326799) (lf 1597566) (lf 122606352326799) (lf 122606352326799)) (lf 9298010295745849426076) (lf 53332690034775) (lf 3211569)))) (node (node (node (node (lf 1089541) (lf 3522881) (lf 1089541) (lf 1089541)) (node (lf 35736342732825) (lf 123159664394326) (lf 35736342732825) (lf 35736342732825)) (lf 1441187619047702576) (lf 1008928926708973774)) (node (node (lf 15944059559941) (lf 3424633) (lf 15944059559941) (lf 15944059559941)) (lf 15503581351) (lf 128106595147973) (lf 16712016103)) (node (node (lf 46731190542357) (lf 117658213859356) (lf 46731190542357) (lf 46731190542357)) (lf 11745419407) (lf 1712209) (lf 1040505)) (node (node (lf 102814874558611) (lf 11275321384) (lf 102814874558611) (lf 102814874558611)) (lf 1531963) (lf 14967070931) (lf 3440913))) (node (node (node (lf 1105927) (lf 3260747) (lf 1105927) (lf 1105927)) (node (lf 123705863954577) (lf 15301697636) (lf 123705863954577) (lf 123705863954577)) (lf 55530505183301) (lf 1153045214564941984)) (node (node (lf 17043571204103) (lf 3408255) (lf 17043571204103) (lf 17043571204103)) (lf 385069) (lf 12175328519692063703106) (lf 1941739)) (node (node (lf 117108257235077) (lf 117658348077086) (lf 117108257235077) (lf 117108257235077)) (lf 106114751783057) (lf 14027432137) (lf 208915598770268)) (node (node (lf 85837127663781805736280076) (lf 13087801408) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 68723570860085) (lf 53332555702301) (lf 3473689))) (node (node (node (lf 13356032135) (lf 3178845) (lf 13356032135) (lf 13356032135)) (node (lf 1368227) (lf 138555109113976) (lf 1368227) (lf 1368227)) (lf 125908377182341) (lf 128108474179749)) (node (node (lf 44533509398541) (lf 138548129792016) (lf 44533509398541) (lf 44533509398541)) (lf 1417261) (lf 7315628109) (lf 139104127590573)) (node (node (lf 10256777031044682629126) (lf 13422362659) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1466515) (lf 1744981) (lf 17249050849)) (node (node (lf 1302559) (lf 14362894422) (lf 1302559) (lf 1302559)) (lf 139100906021045) (lf 123709890928797) (lf 3408169))) (node (node (node (lf 92918464454791) (lf 3457381) (lf 92918464454791) (lf 92918464454791)) (lf 125905692565637) (lf 118211393151111) (lf 1908841)) (node (node (lf 10134659219) (lf 126454038577176) (lf 10134659219) (lf 10134659219)) (lf 15906218149) (lf 7449747535) (lf 17248919761)) (node (node (lf 10330320810210796666888) (lf 16912449571) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1564823) (lf 122609976631495) (lf 3326211)) (node (node (lf 7010483411371519295630) (lf 125357748158536) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 35738356146207) (lf 69825498701911) (lf 3473717))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3277117) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8191210140077751713934) (lf 138551887888456) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 12953575611) (lf 69825364451359)) (node (node (lf 92918464454789) (lf 3195245) (lf 92918464454789) (lf 92918464454789)) (lf 8412526040113556504708) (lf 8486466157489704943750) (lf 57731273269289)) (node (node (lf 12013723795) (lf 10201579544) (lf 12013723795) (lf 12013723795)) (lf 1433647) (lf 7449731087) (lf 1071986469257216176)) (node (node (lf 10268876937) (lf 105564391079976) (lf 10268876937) (lf 10268876937)) (lf 1482905) (lf 122060220711062) (lf 3482023))) (node (node (node (lf 9463472261) (lf 3293509) (lf 9463472261) (lf 9463472261)) (node (lf 35736342700049) (lf 136353804124246) (lf 35736342700049) (lf 35736342700049)) (lf 17248559293) (lf 53332689952801)) (node (node (lf 95117487743109) (lf 3187075) (lf 95117487743109) (lf 95117487743109)) (lf 26940786647049) (lf 936859236700815496) (lf 16712016101)) (node (node (lf 46732801187861) (lf 136349911810076) (lf 46732801187861) (lf 46732801187861)) (lf 1450033) (lf 53331750395921) (lf 843863)) (node (node (lf 981871590655615122) (lf 116560312827956) (lf 981871590655615122) (lf 981871590655615122)) (lf 12685107355) (lf 9224371956933029675162) (lf 3195157))) (node (node (node (lf 4764917767) (lf 3244369) (lf 4764917767) (lf 4764917767)) (node (lf 123705863938193) (lf 15435915366) (lf 123705863938193) (lf 123705863938193)) (lf 55531042021381) (lf 8634112179769926238370)) (node (node (lf 96216999387271) (lf 86871082516496) (lf 96216999387271) (lf 96216999387271)) (lf 876591) (lf 1794255) (lf 68726792429645)) (node (node (lf 117110136283269) (lf 136350046027806) (lf 117110136283269) (lf 117110136283269)) (lf 106114751766673) (lf 15101206729) (lf 1711436585126035516)) (node (node (lf 103914386186381) (lf 125357211287616) (lf 103914386186381) (lf 103914386186381)) (lf 35738221912093) (lf 105181121531399715726983196) (lf 3326235))) (node (node (node (lf 40133852209159) (lf 3162463) (lf 40133852209159) (lf 40133852209159)) (lf 55528357437477) (lf 1630279) (lf 1062977070777794724)) (node (node (lf 97317584773261) (lf 10939990040) (lf 97317584773261) (lf 97317584773261)) (lf 4094009381) (lf 14027432077) (lf 69826438094895)) (node (node (lf 10671546515) (lf 14362632278) (lf 10671546515) (lf 10671546515)) (lf 169328817643540) (lf 1531274456545656852) (lf 141303956119745)) (node (node (lf 86441664369572614550798358) (lf 15436636262) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139101174472861) (lf 121510330736797) (lf 3162411)))) (node (node (node (node (lf 1597573) (lf 3277119) (lf 1597573) (lf 1597573)) (node (lf 35736342749213) (lf 125358553464916) (lf 35736342749213) (lf 35736342749213)) (lf 106115691307167) (lf 123710025195735)) (node (node (lf 92919001391241) (lf 3211631) (lf 92919001391241) (lf 92919001391241)) (lf 56627600613383) (lf 57729796874249) (lf 66527500509225)) (node (node (lf 15944596496403) (lf 92369446043676) (lf 15944596496403) (lf 15944596496403)) (lf 7449485359) (lf 14966972615) (lf 2056419)) (node (node (lf 32437673631771) (lf 117659019165736) (lf 32437673631771) (lf 32437673631771)) (lf 2040001) (lf 6241869851) (lf 3178761))) (node (node (node (lf 10000375941) (lf 3424585) (lf 10000375941) (lf 10000375941)) (node (lf 88521357631641) (lf 126458870415456) (lf 88521357631641) (lf 88521357631641)) (lf 581699) (lf 12986944728738600452128)) (node (node (lf 112711552868493) (lf 3416479) (lf 112711552868493) (lf 112711552868493)) (lf 10920940892388331929636) (lf 1044949476249731208) (lf 128108474212521)) (node (node (lf 86321931657363) (lf 92369580261406) (lf 86321931657363) (lf 86321931657363)) (lf 35737416605737) (lf 123709085573321) (lf 17181909224)) (node (node (lf 1286173) (lf 126455917625396) (lf 1286173) (lf 1286173)) (lf 12550824091) (lf 53332555816989) (lf 3227927))) (node (node (node (lf 11208302727) (lf 3391829) (lf 11208302727) (lf 11208302727)) (node (lf 123708011454609) (lf 15436071014) (lf 123708011454609) (lf 123708011454609)) (lf 112713432342661) (lf 59930162274341)) (node (node (lf 113810124955783) (lf 109960827043856) (lf 113810124955783) (lf 113810124955783)) (lf 1532077) (lf 5436448837) (lf 16980484325)) (node (node (lf 7822230220957885309060) (lf 11275624488) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11879653521) (lf 14430150867) (lf 1153060609606910140)) (node (node (lf 121508719730829) (lf 136352327729216) (lf 121508719730829) (lf 121508719730829)) (lf 68723570810909) (lf 139103322218715) (lf 3522845))) (node (node (node (lf 40133852209157) (lf 3408225) (lf 40133852209157) (lf 40133852209157)) (lf 88255274378863047984037892) (lf 118211393167559) (lf 127008828350631)) (node (node (lf 7674638256168252850316) (lf 10201096216) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7315234829) (lf 15906611405) (lf 16040714415)) (node (node (lf 118208171532423) (lf 15302156388) (lf 118208171532423) (lf 118208171532423)) (lf 99517816152213) (lf 120960574963908) (lf 3187075)) (node (node (lf 105014166282395) (lf 16912449603) (lf 105014166282395) (lf 105014166282395)) (lf 139100905906333) (lf 8265136760400524181660) (lf 3309867)))) (node (node (node (node (lf 1335443) (lf 3440961) (lf 1335443) (lf 1335443)) (node (lf 35736342749201) (lf 136353669906516) (lf 35736342749201) (lf 35736342749201)) (lf 1581121) (lf 123710025097375)) (node (node (lf 6198790635083801870468) (lf 3482023) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 15503532199) (lf 12101532530700077023240) (lf 136904835916005)) (node (node (lf 46732801122323) (lf 13087506460) (lf 46732801122323) (lf 46732801122323)) (lf 7449468943) (lf 14966972559) (lf 1859763)) (node (node (lf 87421711769747) (lf 11275165736) (lf 87421711769747) (lf 87421711769747)) (lf 16711688373) (lf 14832853203) (lf 3326221))) (node (node (node (lf 13221666949) (lf 3162443) (lf 13221666949) (lf 13221666949)) (node (lf 88521357598865) (lf 138553498501216) (lf 88521357598865) (lf 88521357598865)) (lf 1859779) (lf 123710025113761)) (node (node (lf 774704907479523460) (lf 3539325) (lf 774704907479523460) (lf 774704907479523460)) (lf 11342766245) (lf 876621) (lf 9150634525732254580904)) (node (node (lf 117110136283283) (lf 13087522846) (lf 117110136283283) (lf 117110136283283)) (lf 11215841098488869093392) (lf 123709085573265) (lf 1135045110511911098)) (node (node (lf 85835946946058649289785356) (lf 138550545711156) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 35738222026805) (lf 68725987057749) (lf 3375385))) (node (node (node (lf 13355835527) (lf 3539285) (lf 13355835527) (lf 13355835527)) (node (lf 303139) (lf 16913358972) (lf 303139) (lf 303139)) (lf 125908377247941) (lf 13134568226422339960868)) (node (node (lf 927837191354310790) (lf 125353990062096) (lf 927837191354310790) (lf 927837191354310790)) (lf 1925295) (lf 6241755205) (lf 16980484269)) (node (node (lf 17044108140551) (lf 12886237248) (lf 17044108140551) (lf 17044108140551)) (lf 12550840499) (lf 14430134419) (lf 1720444884026638398)) (node (node (lf 8117414157133615939724) (lf 13423370312) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115557187741) (lf 139103053766813) (lf 3211559))) (node (node (node (lf 40134926082057) (lf 3539297) (lf 40134926082057) (lf 40134926082057)) (lf 125905424130181) (lf 118210990497927) (lf 1044962122311188646)) (node (node (lf 1543675923) (lf 117657945423896) (lf 1543675923) (lf 1543675923)) (lf 15906250925) (lf 1695823) (lf 16040960177)) (node (node (lf 13745439023113) (lf 1925283) (lf 13745439023113) (lf 13745439023113)) (lf 846776247694688404) (lf 120960574849172) (lf 3260675)) (node (node (lf 105014032031887) (lf 116561655005256) (lf 105014032031887) (lf 105014032031887)) (lf 1564735) (lf 69825498701915) (lf 3309873)))) (node (node (node (node (lf 872488965) (lf 3547567) (lf 872488965) (lf 872488965)) (node (lf 53328528777241) (lf 125358687682646) (lf 53328528777241) (lf 53328528777241)) (lf 1441187619047702560) (lf 1008928926708908190)) (node (node (lf 42333143965709) (lf 3449251) (lf 42333143965709) (lf 42333143965709)) (lf 15503515783) (lf 110514274869385) (lf 15638257865)) (node (node (lf 29138736029701) (lf 123155772080156) (lf 29138736029701) (lf 29138736029701)) (lf 12819226767) (lf 53331750412361) (lf 991335)) (node (node (lf 120407060603027) (lf 105565196386356) (lf 120407060603027) (lf 120407060603027)) (lf 4228358203) (lf 16846151899) (lf 3457297))) (node (node (node (lf 1543577607) (lf 3293515) (lf 1543577607) (lf 1543577607)) (node (lf 123708011454623) (lf 15772450916) (lf 123708011454623) (lf 123708011454623)) (lf 55531042054213) (lf 9445746397716005126304)) (node (node (lf 25840603766799) (lf 3506559) (lf 25840603766799) (lf 25840603766799)) (lf 483373) (lf 1695949) (lf 1958123)) (node (node (lf 117110136316053) (lf 123155906297886) (lf 117110136316053) (lf 117110136316053)) (lf 12953460911) (lf 114912724066449) (lf 208915598770236)) (node (node (lf 85837127663781805736230924) (lf 109964048269376) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 68723570860061) (lf 68725987057693) (lf 3490073))) (node (node (node (lf 7305658333200028598407) (lf 3244381) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1466531) (lf 16644030584) (lf 1466531) (lf 1466531)) (lf 7822338331541218279556) (lf 1062977070778040516)) (node (node (lf 44533509398537) (lf 9664708624) (lf 44533509398537) (lf 44533509398537)) (lf 3288703013) (lf 7315496973) (lf 9298226494919463764140)) (node (node (lf 118207768879251) (lf 13423108168) (lf 118207768879251) (lf 118207768879251)) (lf 12550824083) (lf 51132995510293) (lf 17249050817)) (node (node (lf 17044242358287) (lf 15033983072) (lf 17044242358287) (lf 17044242358287)) (lf 139100906021021) (lf 139103322218701) (lf 3424553))) (node (node (node (lf 110510650499207) (lf 3539301) (lf 110510650499207) (lf 110510650499207)) (lf 125906229436549) (lf 127007486173319) (lf 57731273498697)) (node (node (lf 10403094675) (lf 10201423896) (lf 10403094675) (lf 10403094675)) (lf 12684992653) (lf 5436465167) (lf 17248919729)) (node (node (lf 1261025489527685140) (lf 16912769148) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1368215) (lf 122609976533143) (lf 3350935)) (node (node (lf 8191075032088930599054) (lf 126457259802696) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 69823350956079) (lf 53332690001951) (lf 3506485))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf0c3a985e9124d 0x227c4384a63876a 0x299e3168a658f76 0x29a617c82fb03a1) (w 0x15ea43cc8af10f1 0x60c3db878d10b2 0x15ea536c5ff14d7 0x48c1b3457b8bfe)) (q (w 0x29c645788ac94df 0x29d639e8a7390de 0x1c5c33a4a778c5a 0x1b3c01b846094f3) (w 0x1cc43a6856f0ae2 0x3fc0d24a7b8aa2 0xe9c0d641c18382 0x6a53ec1d303b6))) (q (q (w 0x15bc2b88037026a 0x2a0645d88b894ff 0x2a0e309846f0b0d 0x51c542c4530ae5) (w 0x2a2608d8366950f 0xd6c0d54a8b8786 0x5642bd4a8d86ba 0x1f6644887d88af7)) (q (w 0x1026204840f05b5 0x1f2a3e4c8af0f91 0x20523e5c7fb113e 0x22a441c4a8f915e) (w 0x30c25e87991523 0x18e2002c0050002 0x22ec43640c38a8e 0x1fea549c6311172)))) (q (q (q (w 0x11dc02f4a95913e 0x2a66457884e952f 0x1b3c32f4a9b90de 0x2a7e357865e953b) (w 0x206c550c87510e5 0x1fe2552c6311547 0x2aa620d8aa7951e 0x1e04555c7f906d1)) (q (w 0x2abe23a8584955b 0x160a558c89f10a1 0x112c2b74ab38c2a 0x2ade23b8586956b) (w 0xdb255cc8bb1025 0x106c55dc817152a 0x2afe2258576957b 0x1d52560c5470c85))) (q (q (w 0x1dec3d94ac38d9e 0x1e263c487cc8ef7 0x12f43f7886b107d 0x4dc00d47b38596) (w 0x2b1623b801a8f9b 0x1fc2563c3e10ea1 0x15c23f8c2cb0efe 0xfb43a84ac98a9e)) (q (w 0x2b363928a5e9597 0x1eba567c73305b5 0x17a42b847af9132 0x17542f384ca95a3) (w 0x12ac27084ac95a7 0x1ed63bf87b495ab 0x6a56bc8af0ff1 0x1d524f6c97b13da))))) (q (q (q (q (w 0x2b6e2f58ad98daa 0x215456ec8750ffd 0x2b862b2836915bf 0x161254dca9b0c65) (w 0x2ae445c4ae388ee 0x2a6e54d85689173 0x2b1242ac87510a9 0x227c44e4ab98866)) (q (w 0x161a562c817113b 0x1b3c3814ae58c2a 0x2ba639885a695cf 0xb2a575c5df0c71) (w 0x13ac38147ef8fde 0x165427484ca95db 0x15640cf85a695df 0x24b449b801a95e3))) (q (q (w 0x11ec23889f8926f 0x153c1bf858295e7 0x2a5654a88b095eb 0x2be63a08af786ce) (w 0x2bee08d85bf079e 0x1d02569cad314fd 0x2bfe1b68afd952a 0x2bec4d281470f99)) (q (w 0x17942748a070ae6 0x2b4c48c85950996 0x1f3612e8a030a9e 0x269457d8759140d) (w 0x15bc01b801b026e 0x2b4c48c87cd0ae2 0x27dc2a7872f15ea 0x9742198a030906)))) (q (q (q (w 0x1d023e6c66d00ba 0x166438d4a038b7e 0x112c0a1857695eb 0x154c265801b0bce) (w 0x2afa580cad30aa2 0x2a9c1b34b038bce 0x2460488188960b 0x2c1e19382090845)) (q (w 0x1c1a584c7651385 0x2bbc2b84b0b8d8a 0x167c39b4aef8ae6 0x283a586c2d705aa) (w 0xe244754b0f8cc2 0x1b4447d4b11872a 0xc9c28e82690e0e 0x1fec211862f06da))) (q (q (w 0x1e043c1881510de 0x43426588ad1162 0x17cc577859f0e82 0x160c38d82250b7e) (w 0xf141bf837911c2 0xe54480890515a6 0x2c4e588825d0a9e 0x23a258ac39511e9)) (q (w 0x2a3c4564b17852e 0x1f7258cc41f151f 0x2c763fc8b1b915e 0x2c7e3ef889f102d) (w 0x23ec590c4510cc5 0x1c6a591c26304d2 0x14f42574b258e6a 0xd92594c44b164f)))))) (q (q (q (q (q (w 0xf3c2df8b2b95fa 0x1d644828b23165b 0x23ac397839311d2 0x2cbe39289069647) (w 0x2c8a598c3790e35 0x11c458088e10712 0x19b402e825d0866 0x1cba591c9010cde)) (q (w 0x43457b4b338eb2 0x6a59ac5710e82 0x15c42c1803701fa 0x153c2cc859f0ade) (w 0x153c2658b31166f 0x10cc59788f708f6 0x2404337805d04ba 0x23b43ac8b129663))) (q (q (w 0x2c5c25f872f071e 0x10cc59884bf0906 0x2c8c337867100ba 0x8644714b138cda) (w 0x2c8e59788f6962f 0x10cc241854f15a5 0x1082598c05d04ba 0x2cee10c8b398802)) (q (w 0x21c4417c89f105d 0x18c459fc497167b 0x2d0e03a88c29683 0x1fac5a2c8990ee5) (w 0xfac16d4b47800e 0x2d2e44f87de9693 0x20ea1eec3dd1691 0x2d1625e8007168a)))) (q (q (q (w 0x23da5a4c6c50e7d 0x29d43154b4d8e4a 0x1e04456874094eb 0x29ce5398740969f) (w 0x175c2d34b518c66 0x1b6c32f4b538336 0xf7c1f782da96ab 0x2d66134865496af)) (q (w 0x42a3bec77f0ef9 0x213c2b0477f86b2 0x2d764168b5b8f02 0x1c6a5afc3c51621) (w 0x155439a8b6186b6 0x1b4c26582db16c7 0x10fc47d865f0da2 0x21442b089010872))) (q (q (w 0x2d7c3a088b10f06 0x19bc336825d0866 0x23d42db88f708f6 0x1d944768b2f1626) (w 0x2c4e14e8759120a 0x2c8a597c269055d 0x2c4e58988f308ea 0x2c8e2dc81270ac5)) (q (w 0x1cba5b2c26306d1 0x2c4e5898b678cda 0x2da6134868d0ca9 0x107a58ccb190e81) (w 0x2db61b38b6b954e 0x1c0a539ca730c59 0x1c0c36f870b05ee 0x2dc6547873e96df))))) (q (q (q (q (w 0x1ee20acc15914d9 0x29b60c2874714e2 0x1f8c419c8751065 0x1f025bac49716e7) (w 0x2dde0c287c18f16 0xac25bcc2971319 0x15825bac68d16ea 0x4744884b7b887e)) (q (w 0x2ac655888b096fb 0x1b1421c873d0ad2 0x29ba5bfc6610cc6 0x158a5c0c3c515fa) (w 0x2e1645a8b8390aa 0x16dc1e28b878e82 0x1dcc0034b898246 0x2be23bac7750ee7))) (q (q (w 0x2e0c3ff4b8b878a 0x270a5c6c3691707 0x2c6c4274b8f871e 0x10fc34685690562) (w 0x299e53381849637 0x12525c8c68d0929 0x1dc3468b5d96ba 0x2e561c489b89727)) (q (w 0x26a25cbc1990401 0xed43a04b998e4a 0x2e7603881829737 0x1c1c01c84e108bd) (w 0x15545924b9f8cc2 0x1b4416d84cb164b 0x197a5d0c6bd0da6 0xde45d08b9f973e)))) (q (q (q (w 0x2e8e2ae825d053a 0xe2417880390501 0x2e8c37f86610cbe 0x1dc5c84ba384ba) (w 0x26144d289ad1723 0x20b44588741078a 0x213c42887810f06 0x10fc4d648518ac2)) (q (w 0x119c4288ba5934a 0x5fa428c5b71702 0xe244284ba782a2 0x19c433684331746) (w 0x2c4c23d84750cde 0x2462428c29716ce 0x1f925d1c90f00ee 0x1d944cf47e58f16))) (q (q (w 0x2eae3b289c69753 0xda25d6c19903ad 0x66416d4baf8246 0x1e2e3c588009763) (w 0x2c6a5a3cb470595 0x261c4df807704d2 0x2ea40918297071e 0x16dc5b38b130512)) (q (w 0x2d9c42884751756 0xab41938b9e9637 0xa741bc80771742 0x1f743b289bf130e) (w 0x98c15b8aab0f02 0xa2412e812316fe 0x10cc58d8ba90aba 0x2c4c33786710cda))))))) (q (q (q (q (q (q (w 0x16dc23d847516ce 0x18ca15bc38910a2 0x1d944e94851967a 0x261c5c089849637) (w 0x1fae3f582ca9757 0x12525c2cb850e79 0x20ec25e4bb380ee 0xfa41ed82da976b)) (q (w 0x2ede3ac8a6087b7 0xfb4565871306ed 0x2eee03081849773 0x1ee25dec6cf0cc1) (w 0x2f063fc8bbf915e 0x20c25e1c8791059 0x2f1e3de8bc5912e 0x6125bec12316f9))) (q (q (w 0x8c44644bc9978e 0x205c21048c9840a 0x61453286329797 0x2f3e36e8660979b) (w 0x2cca5e8c4390ac9 0x87c4894bd38cda 0x2a643dc4bd58456 0x1a5ecc56517af)) (q (w 0x2aaa3b6c76f0eda 0x1dbe1348185177e 0x2e843304bbf8246 0x2e445558a4304c6) (w 0x2aae09184670866 0x10fc5218ba10cbd 0x1e1c4188aab0872 0x6143dc87bd0f02)))) (q (q (q (w 0xe241bc89b70246 0x266c03b825d0866 0x19b41158297053a 0x11d4503847b0cde) (w 0x2aae1c789d09063 0x2c4c15b8bd31062 0x1e044278562856f 0x213e44b87e09063)) (q (w 0x1c945304bdb8f7a 0x2f7e15b8bdd9452 0x290a5f0c76513a1 0x2f8e13182690cc6) (w 0x2c6e3928b811635 0x5fa584cb811611 0x5445f2c56317ae 0x2fa65eb856297cf))) (q (q (w 0x2e525f5c11d17c9 0x95c5d74bed8e4a 0x16dc58d8bec97df 0x2c6c2db8b089637) (w 0x2c2658982b716ce 0x2c6c58483891351 0x2c4c15b8bdf16ce 0x2c2644f87ba856f)) (q (w 0x2f7e0bf8b1b902e 0xab25f6c35b0765 0x1d6415b4bf184c6 0x28ac2bd894a856f) (w 0x19b415b872e8af7 0x2fce1c789d2856f 0xfc25fac725171d 0x1c944ce4bf78602))))) (q (q (q (q (w 0x2fee3928a1a97f3 0x15c25bac26916e9 0x2ffe0868bfd8b52 0x198a600cbf9131d) (w 0x2c6c0c14c0388ba 0x301e58f82ac980b 0x2c3a604c0770305 0x47c0c24b0f84c6)) (q (w 0x2fee15b8bfa9817 0x2e7c28e8b75141d 0x27dc23384330e0e 0x9a434682b096eb) (w 0x283c1bc8ba0973f 0x22b43c087dd173e 0xa2412e86c50e7e 0x1d944e083c500ee))) (q (q (w 0x2c3c1564ba1853a 0x205c3c187df173e 0x2e845ba83270846 0x1d944e0822b078a) (w 0x19b4144843300ee 0x269c589866f0ce2 0x2f4c50c8b670712 0x282c23a89f708f6)) (q (w 0xadc5bc82b717f6 0x27345698912961f 0x2dd63928a2895a7 0x120a5bcc19703a9) (w 0x17412e84331602 0x2e8605580ee9603 0x2fee3c087f906cd 0x2cc2606c3f716d9)))) (q (q (q (w 0x2c2a598cb0108ea 0x2c2e211873f064e 0x2b763df8add06cd 0x3ba5e3cbc70305) (w 0x1c944e94c0f8696 0x1ee2608c7651386 0x16fc1e78185169e 0x2b4c03b8bd50236)) (q (w 0x11ec2a789bf1662 0x27344c38c1108ea 0x17412e84330eca 0x2f8414b8b0f1626) (w 0x11742bb4ad397a6 0x2f4c5ba8bb697c3 0x2f8c22b8a4296eb 0x1fe43f0836d173e))) (q (q (w 0x1ef426587810f0e 0x1c6c0c28b370f72 0x24a41bc83c30236 0x153c5038b3100ee) (w 0x266c5ba847508f6 0xa2412e843314ae 0x2f4c337866d00ba 0x2b4c1158297161e)) (q (w 0x2f6c5cf47879626 0x115c03b8921030a 0x16a42df856f121e 0x2bbc265810d14e6) (w 0x17cc3618b371662 0xdfc1bc85830e36 0x11d423d854f0f9a 0x174144825d0866)))))) (q (q (q (q (q (w 0xa5c58782b70cde 0x1e1c1e28b130456 0x167c30e437995a6 0x1c94495461d8a1e) (w 0x1b0c58087e1923a 0x3fc103890894af 0xdc03b801b02b2 0x15c448e8919121e)) (q (w 0x974233843314fe 0x2324497415980ba 0xdb40f180df054e 0x61420f84230c66) (w 0x205443787fb02fe 0x22c43c087830f72 0x17c43a08a73115a 0xf1411586210b52))) (q (q (w 0x81c0ac856e840f 0x566115837f06f6 0x562103c3270e0d 0x12fc310861d0e22) (w 0x295c2388513098e 0xa5c569878706f2 0x5665898bd3161e 0x1e0c40b82070845)) (q (w 0x752103c22b0f76 0xd4c5d181d901ce 0x1cdc16783b10752 0x1b1410381830e0e) (w 0x105c3a0873f0b52 0x39e0a886c30456 0x81e49c8077125d 0x81e10384010af5)))) (q (q (q (w 0x1c1c39b82cf0dbd 0x1eee22e861d8d86 0x198c464c26306c9 0x59c00d87bb0c3a) (w 0x107c2118327040e 0x1ee440a87fb0306 0x1e343c0878310b2 0x39c45588ad1162)) (q (w 0x8ac233843302a2 0x42c00d40e7878a 0x187439b845d0762 0xc9c38987110d86) (w 0x22b43c088150846 0x15c42b985a90e82 0x11c40ac810d01ce 0x295c25f84c70a12))) (q (q (w 0x17412e84330e22 0x2f4c33786710cda 0x8ac14e8297161e 0x2b4c3c383c51626) (w 0x198c50f40e786f2 0x1f7c1b28b9f04c6 0x205c3c087830ff2 0x1dc200841f102a)) (q (w 0xa24579898f127a 0xf14115866f0cda 0x119c42c857b0e4a 0x22ac5854159852e) (w 0x5643c682079026 0xf1411586710cda 0xf1410341598a12 0x81411888de840f))))) (q (q (q (q (w 0x107c21183f7066a 0x29145a4865e8c3b 0x227c45687df173e 0xf1440a8817115e) (w 0x9c00d478180ee 0x8c40b380ef01e2 0xcd446f83270c3a 0x16fc536461d8846)) (q (w 0x1b1430e892b0236 0x1e0421183270e0e 0x2674504857b00ee 0x21641e2825d0512) (w 0x81e11582071176 0x8c40c181510409 0x27e4469891d00ee 0x143c19a8afb02b2))) (q (q (w 0x8ac238847b0a26 0x22b445787b91626 0xc9c38386c50e7e 0xf1433885090cda) (w 0xfdc392898f0f0e 0x8ac1e2841f0846 0x144c23d8471040e 0x19c4589850f0a12)) (q (w 0x10cc02e866d0cde 0x263a0acc78708ce 0x1dc5cf457b8e4a 0x1c944fc8a1f0c3b) (w 0x1cfc362865f0af6 0x22bc44f88ad0fbe 0x81c0ac8815102e 0x17421984670512)))) (q (q (q (w 0x143c338866f0cda 0x11c423d85130a12 0x5663c383c51626 0x81e4c785fd1339) (w 0x11c457985fd1411 0x125415483648af7 0x2004103857b00ee 0x1b143a388b7103e)) (q (w 0x108c31683270e0e 0x119c40a882d10de 0x11ec28486710cda 0x1e1c1e28b130456) (w 0xf145a781590872 0xd7438d42078f0e 0x2dcc5cf42a98aa6 0x1dca2bdc0771722))) (q (q (w 0x29ac44c815502b6 0x287c25e85fd1076 0x29144b689e1147a 0x28222bdc0770af6) (w 0x1dce2388af30e4a 0x743b9857b1801 0x39c154801b08ba 0x81c2df85bb0b5a)) (q (w 0xa243c381590872 0x174219846704ba 0x11ec27b8b0f0cde 0x42a073cb130456) (w 0x81e09a8159832e 0x26a42bdc7251371 0x39e23d838901ce 0xe240738ad31751)))))))) (q (q (q (q (q (q (q (w 0x21da073cb67052e 0x2bbc316810d16ee 0x26142c180770be6 0x120c2a7839306fe) (w 0x16fc4d9805d0866 0x26cc5988911043e 0x120c3e68379136e 0xe245e98b130866)) (q (w 0x2c3c073872f056e 0x26e215bc05d0cda 0x1b143a143798bfa 0xcd4465854b0e0e) (w 0x206c45a8423064e 0xde4316887310ea 0x8ac48885bf0796 0x26cc4c2899f1662))) (q (q (w 0xe2458986711352 0xe3c1c9847501ce 0xde6587866d056e 0x2c4a337c7ff06cd) (w 0x2cc43f0837915f6 0x2c3c15b80e708ea 0x28943928a5a81cf 0x39e15b847501ce)) (q (w 0x1cbc0738787136d 0x39e3368bd30712 0x39a15bcaa30c65 0x66c0ea40e7872a) (w 0xf3c0938af886f3 0x1d0e39289c28ce3 0x282a3b9cb6b06c9 0x153c2c147818e4a)))) (q (q (q (w 0xec41d7871a8f07 0x12f45488868875f 0xfca3c6c60d0f0f 0xc7406a47bb874e) (w 0x1f7e19a84228f9b 0x18ea3f0c1751621 0x13ac33047f98c2a 0x142431d47fb8cc6)) (q (w 0x21663f282ae9077 0x15ca434c02b095d 0x170c33848738a9e 0x207c40083688ce3) (w 0x22ae18e80d69003 0x1eca456c5c30ac5 0x1052457c18f0322 0x19da4d9c2cd059e))) (q (q (w 0x295e34b89c38c8a 0x1602536c6130b01 0x161253fc5550c1e 0x1592548c16b0aae) (w 0x5ac4f64aa3887e 0x1c24335870c95a7 0x5f60a8817c8cd7 0x2bbe03b8071119d)) (q (w 0xf8e1eb83e305b5 0x2114411c8a91045 0x2c2e17d81da9603 0x2c3e37186e50f65) (w 0xdaa589c6450ce9 0x2cc6093836b879e 0x2cde2ef853b0c85 0x190243dc89f10f5))))) (q (q (q (q (w 0x184c320489f8c2a 0x190a5b3c5351693 0x174431e4b6b8bc2 0x2fc5a34b738c1e) (w 0x7ac0c7818d017a 0x2cc205ec20d03ce 0x225c43e40bf8ffa 0x8360648324831b)) (q (w 0x2fc44b887d16d1 0x13d205fc269087e 0x6641d9487d8872 0x1a3c34289fe9663) (w 0x2e8e367874e96eb 0x15ca5d4c0510ced 0x2ac439e4bd3827e 0x1df40034ab18ac2))) (q (q (w 0x191434a86768efb 0x300603a849897c7 0x3c2608c0c90409 0x207c40e4c13818a) (w 0x151c34f84ac903b 0x13c02a80e8982b 0x30662ed8570982f 0x306e368844d0cbd)) (q (w 0x30761f283d905b5 0xfd2456c1271159 0x19ca1fac2cd05aa 0x207c3e94c1f8c8a) (w 0x30863908acc8fa7 0x108260ac4791829 0x1c3c3324c23958a 0xa0a613c74d184b)))) (q (q (q (w 0x22aa614c03105f6 0x1543e648ab80aa 0x30a612d8c288f9b 0x1bc2361c6c30e6d) (w 0x10cc24346f18d7e 0x12162198484890f 0x120a323c4370c8d 0x10d42ad44838866)) (q (w 0x119621884648ab7 0x118222fc43108bd 0x10c423144618862 0xa8612e82a088c7) (w 0xa0a36fc6bd0dbd 0x96c140428384b6 0xa1612d82848503 0x1b32143c25b050d))) (q (q (w 0x1ae436546cd8d72 0xa4612c82908d97 0x1122236c42f08d9 0x1aec3744449885a) (w 0x9be12b826e8dd3 0x2c3a39bc4c914f5 0x1de40034a7b8d76 0x1dc63b880068ef3)) (q (w 0x92003c777000d 0x1f9c16540258f0a 0x1e163f482ca8eef 0x12f2165c7ed0595) (w 0x20e425e47e7906e 0x1fb641e84bc8fd3 0x12f241bc83f0979 0x216c2c944bd9082)))))) (q (q (q (q (q (w 0x1f4645d87d08b27 0x1e7a2c9c8bb0b25 0x225c012479f912e 0x1e8643a87a0804b) (w 0x1f3a3dfc8750f7d 0x207c3d147cf903e 0x202e453880a8f47 0x219a3d6c8a70f59)) (q (w 0x229c3bb481f914e 0x1f9e45387e68eef 0x1e9a3c9c8a90f25 0x22a440247a79152) (w 0x20e64548886900b 0x1e123b8c8a90ee1 0x22a43f447859152 0x1f5644c87d48fd3))) (q (q (w 0x2202412c8991049 0x2244424483d9132 0x1e4488006907f 0x1fb2165c8910595) (w 0x21ac3d547ed9122 0x209e43588268f57 0x218a420c86b1095 0x21ac3bc484990d6)) (q (w 0x20de43588368ef3 0x1f6a3e3c8110f8d 0x20443cb47db9022 0x1316262801a8f2f) (w 0x6a21ac4350035 0x256400d44318862 0x212e4f4801a9023 0x6a219c4330035)))) (q (q (q (w 0x130400d4437886e 0x1326264801a8983 0x6a42dc9890035 0x275c00d486393c6) (w 0x21ae4ed801a90cf 0x6a43ac9bd0035 0x27d400d488193e2 0x22464ee801a910f)) (q (w 0x6a44bc9e70035 0x277c00d489991e2 0x22a64d1801a914f 0x132a00dc9170035) (w 0x256c26540198032 0x3e00784ca9177 0x22ea00ac0150995 0x98432344cb92ee))) (q (q (w 0x95612a88108c8f 0x10da408c9751095 0x253c42d443784c2 0x216e4b788629097) (w 0x21aa431c95f10cd 0x255c43a486792c6 0x21d64bf888090d7 0x2242440c983110d)) (q (w 0x25cc44b488792ce 0x225e47388989123 0x22a244cc96b114d 0x243400d48a792a6) (w 0x1cde26187368037 0x195a454c26906d1 0x9a41b248bb84d2 0x24360408c1491e3))))) (q (q (q (q (w 0x245e347868b13f9 0x25663548451095d 0x2b5c478495b8a8e 0x5400c89ec92ef) (w 0x194a4c4ca53001e 0x2b1420f49a390f2 0xb9426c87b2937b 0x275e32986550d72)) (q (w 0x276e522843f1411 0x277650486891489 0x277e1e283cb1221 0x19d24f1c5350c71) (w 0x10e42ba49e7852e 0x27c61da842293d3 0x15a24facc2903b5 0x47454d4b0f823a))) (q (q (w 0x2f265e484989537 0x61460acbd70ad1 0x30b62dc811d1857 0x612428c8510931) (w 0xbdc5674c2f97d2 0x2d1a17bc7550ea2 0xb6a146c28d051e 0x3ca1a3c347067a)) (q (w 0x98c61482b500c2 0x1c442c24b478546 0x30ce2fc862c9863 0xd1c39983571661) (w 0x95c15743578856 0x1cc41d94c3584b2 0x262416d819706b2 0x31406580c913da)))) (q (q (q (w 0x3c405280ad0156 0x30de529897b01e6 0x1cc430c855516a5 0x14cc29f898896a7) (w 0x18403b8c37140a 0x155c0b4810a8a67 0x4cc0cb8359186f 0x1ec600387b09873)) (q (w 0x30f60228c3b82ba 0x60c15981210226 0x1f9461a87c1030a 0x310608e8562987f) (w 0x213c4504c438b72 0x31164bc8c350e56 0x16ac623c5f70c59 0x312e206894a9893))) (q (q (w 0x5fa626c5ab1865 0x31460898c4f82a6 0x314e316883110dd 0x43462ac26306ed) (w 0x195462cc35518af 0x316e21689e10aca 0x201a62ec7330ea1 0xad262fc3d50596)) (q (w 0x2d2c584818518ae 0x318e00387a898c3 0x10c2623c5af188d 0xd661ac858302de) (w 0xddc5a382f10505 0x114c31685f306b2 0xa8c2b885730b52 0x2a8445287e50a9e))))))) (q (q (q (q (q (q (w 0x4dc21843599146 0x46461e4b4788ee 0x6140c182b3021e 0x112261ec7e50f82) (w 0x3196328865304d6 0x317a633c10f0371 0x13a44c44c6985da 0x31b60a2857098d7)) (q (w 0x179455a4c6f8bd2 0x186c30c898898e3 0x31c40b8858318e7 0x644354c758a9e) (w 0x126263bc00f002a 0x220263cc077087e 0x31ee52d800f002a 0x31f6052808901e5))) (q (q (w 0x2a5a609c07f1825 0x2f5263fc07f018a 0x111c0124c818706 0x320e135806d0242) (w 0x321603281570305 0x321e12b865312d9 0x2ada644c1731101 0x16dc3194c8b82de)) (q (w 0x1ae439f8a54991b 0x324638f8a4c991f 0x15d4276803308c1 0x244a649c14503b6) (w 0x2b8a64ac54f18da 0x1b42244ae382de 0x161a64bc2b50cae 0xefc3a04c998c36)))) (q (q (q (w 0x31f460989ec877f 0x32762f389889937 0x327e0b4816f13d9 0x1582569c17315a5) (w 0x2ac60b4ca1885a 0x1fc062816f152e 0x31f41ab88810812 0x296c46f875f0a96)) (q (w 0x252c61c83ed1306 0x82419383578e3a 0x21aa60bc229042a 0x152c63e8c391826) (w 0x305c651c8cd1266 0x8541158209064e 0x1db260bcc810452 0x60c1588259008a))) (q (q (w 0x1c409081130c9e 0x210429585630ac2 0x13ec36688851116 0x3284319862d09a6) (w 0x31f46098874994b 0x252446e8c390a96 0x8a460b8ca79252 0x3294104821f042a)) (q (w 0x1f943e0832705ca 0x2a8444d8a99114a 0x305e244872b1146 0x8a410a820906ad) (w 0x85411582091946 0x2d121abcc810452 0x4340c24b4582ae 0x98c15383771903))))) (q (q (q (q (w 0xb2416389d706aa 0x22943e088450fd2 0x3152164c89b10f2 0x1df402282b106aa) (w 0x272c0868113097a 0x1c419a81850306 0x1f943e082c90a56 0xd541bb42c9914a)) (q (w 0x60c02282b098ab 0x328e3f287c100ca 0x329662a82630ca5 0x2a641f68563021a) (w 0x1cac44d8c1710f2 0x3124621892a9953 0x28408e81be9957 0x1e4c3f482c1124a))) (q (q (w 0x244a656c52b108a 0x1c419a8185023a 0xb241da8cac995f 0x226c54c8ca10f9e) (w 0x32ac45287c1195e 0x18b427d8ca90706 0x2a8419383570c66 0x321c2448a991146)) (q (w 0x2d6c223844510f2 0xb26395889b182e 0x87c10a8229194d 0x312453043578412) (w 0xcd429588450fd2 0x18b427d838313a2 0xb2452a83570c66 0xc9c2448b5b088a)))) (q (q (q (w 0x2a6465088a31542 0x2d6a164c72b1136 0x1cac44d871d13b6 0x329e0b88584982f) (w 0x32a63f388850d99 0x32ae35c82e509a6 0xac2164c2c9182d 0x1ae46544c1780da)) (q (w 0x2f542f48c949953 0xe0c115821f1382 0xfb4649435786ae 0x27045ea854f0bd2) (w 0x324e11582090706 0x32b619c87770fe5 0xd5c649838313a1 0xd5e16483270456))) (q (q (w 0x14ac649c7e71085 0x21144118c64995f 0x11d42c04cb18a56 0x32d617286cc9967) (w 0x14ac42288391962 0x226c43c848909f6 0x133c2698650996f 0x1cac44d8879196e)) (q (w 0x11243be8828996f 0x83265cc42d0046 0xa7449d820d8826 0x285450882db0dda) (w 0x32ee3c188d112c6 0x5c465ec7831435 0x8e0118184997f 0x2704660c1510f05)))))) (q (q (q (q (q (w 0x32dc03883350306 0xb2445287c10706 0xd5c31685f30c66 0xb2639588a31542) (w 0x32de217842d1721 0x2e42661c29d07b9 0x57465180470c9e 0x32a444285f90f5a)) (q (w 0x20cc65b82e50d9a 0x60c0c280f71146 0x331645287c100ee 0x3292663ca590f19) (w 0x331c0f1841f076a 0x57422187b0994b 0x226c43c8ca30cae 0x3dc4518833196e))) (q (q (w 0x1f0403b8183030a 0x330c52747b1914a 0x1c7c661c25d14b6 0x107c1fb83550702) (w 0x1ec41318c55076a 0x321c4e98ca50bf2 0x60c0868151198a 0x1dc2928cb7030a)) (q (w 0x22943e0881d1412 0x228c419889b10f2 0xe0c38e84fb0e56 0xd5c319862d0592) (w 0xb2639588a31542 0xd5e0b9816b10e9 0x29823d8cb450f19 0xb261648b458e3a)))) (q (q (q (w 0x8ac643c38313a5 0x5c42c44ca58e3a 0x331e35c873c998b 0x332612c82570561) (w 0x1cf43638b7b0a55 0x13ec19c87f71082 0x333617087469997 0x20fc2954ccf8d92)) (q (w 0xf4c2b08807087e 0x13ec53887411886 0x2a644518aa10c66 0x2d6a621c72b1136) (w 0xb146214cd1888a 0x29c46678a991996 0x33444518aa10c66 0x14aa621c72b1136))) (q (q (w 0x15843f7843f1082 0x13ec66387410776 0x334e1dd87409997 0xca44c08ccb0c65) (w 0x29c46678a991886 0x226c66888a31542 0x328c61d4c438e56 0x1cf462685610c9e)) (q (w 0x332464181130f62 0x1c406e81850306 0x22846508cd11886 0x2a6445287e50f82) (w 0x13ec44d8a71198e 0x1cac4518aa10c66 0x6000815c8f63 0x1fa407b812d0bf2))))) (q (q (q (q (w 0x1dc65b81850306 0x210439e86c70a56 0x1fdc1df87a70f5a 0xce465687f50fe6) (w 0x331c41988a50f82 0x13ec44d8a71199e 0x1cac4518aa10c66 0x61462c82b08f4f)) (q (w 0x1eb645287e50f82 0x1dc40508c6707a5 0x14ac4228793100a 0xf4e03b806d00ca) (w 0x1d042c883b50f5a 0x22943e783610f1a 0x1cac44d8a71198e 0x1dd23c9c9f309f6))) (q (q (w 0xac40a9815704d6 0x210c29580770306 0x1e4c2fc87e7176a 0x331c45287e50f82) (w 0x27cc27d889b14e2 0x1cac4518aa10c66 0x1eb6363873c8f27 0x1e9c16283090f25)) (q (w 0x32943d68ccf06c2 0x1e4e395889b14e2 0x1dc22488270fed 0xb0c66486550672) (w 0x1f943c9800304ae 0x29c43d68ccf114a 0xb0e395889b10f2 0x1d041e580010259)))) (q (q (q (w 0x60c3d980f70bf2 0x14ac03b8cb7030a 0x1fbc3d5877b1082 0x331c41988a50f82) (w 0x2a8431987ad09f6 0x226c5388cd31146 0x2c0429540018e56 0x195403b84490673)) (q (w 0x400182571992 0x1f941b082c30652 0x1eb427d8ccf114a 0x228c5508ca50c66) (w 0x1cac44d887914e2 0xb0e631812c8007 0x60c0a885f31979 0x1c743d8800300e2))) (q (q (w 0x22943e08361194a 0x18b2001c72b0592 0x228c5508003194a 0x4840c240038e56) (w 0x1b401142c980da 0x60c07b877c8047 0x1e4e153826b030a 0x11223d3c7c11149)) (q (w 0x64c0f447ab899e 0x1fde03b82b08f63 0x22343b68793182d 0x54c3b84793910a) (w 0x14aa402cc850306 0x32a2413c4b9096a 0x275c32982bf09ba 0x135c26e86569143))))))))) (q (q (q (q (q (q (q (q (w 0x44c08785c889bb 0x1fb43ba886113af 0x157c3284b01976a 0x1fc44464c1798ca) (w 0x318e35c8cb51887 0x32e2633c75f13a5 0x319c5304c838abe 0x325664a89c098cf)) (q (w 0x32523d3c7a70e55 0x217c2e44ca58706 0x320c224810f104a 0x1c7464348258abe) (w 0x320e23a867290bf 0x208c41c8cb5182d 0xe02411c52b108a 0x107c1fb83551986))) (q (q (w 0x15d260bcc55076a 0x305c5304ca98a9e 0x305e08681510e3e 0xfe420f83a103d1) (w 0xe8664287750fd6 0x98c40e871d182d 0x1f041538183030a 0x217c115872b114a)) (q (w 0x22862c688a0982f 0x2a8445088230c61 0x226c43c84dd1146 0x1f040c1807702fe) (w 0x275a411c72b114a 0x32d444587931092 0x208c25c88250cae 0x5fc03b806d054a)))) (q (q (q (w 0x328c3f287c10306 0x226c43c84dd114a 0x32d432942a58e56 0x137429588451072) (w 0x208e38f82908f27 0x61407b87710fae 0x1e4c31848258562 0x152c25447939142)) (q (w 0x293c46f869f08ea 0x159441cc4391412 0x17241dc81b69143 0x1e5c42480a11142) (w 0x32d4631888d1116 0x6dc41c8656836f 0x3ec38f81b789ba 0x22943e786031876))) (q (q (w 0x1cac44d88791532 0xe8461d48398972 0x275c07d81b693af 0x20e431884ff0e3e) (w 0x5dc3c984b90976 0xcbc412806100ee 0x1f4c3f287c1103a 0x228c5508a990f9e)) (q (w 0x226c43c88a51946 0xcd419482a50e56 0x8c32a41778456 0xc60b81770047) (w 0x22943e0822b0e3a 0x217c395889b10f2 0x5de38e898113e6 0x194a0dbc077092d))))) (q (q (q (q (w 0xb8439f42a58d72 0xfec20f42e18d92 0x20962a78c6c8f27 0x27a241cc9d9122a) (w 0x195448ac54f028a 0x27a612b89611216 0x16dc2df85a91949 0x18342958630982f)) (q (w 0x31b61f48cba98c7 0x315265ac7831235 0x19aa65cccb518da 0x14741c08a4f0ed6) (w 0x19ae2f9863106aa 0x1cfc1fb86c51972 0x1ddc1ce83bb083e 0x1ce43108c630976))) (q (q (w 0x16fc4f485ad0b76 0x105c13185a90b6e 0x32a450944bb903e 0x2e4428f84390fce) (w 0x1c7c41f84bb092e 0x1e943d48157008e 0x43407b812d0586 0xca40c1818502a2)) (q (w 0x9ac60b822b066a 0xc9c1b082df054e 0x1f0440e85ad0b76 0x1c745508a71114a) (w 0x20e444d887913d2 0x16fc39588a31066 0xb0a096c5a90b6e 0x13fc31842a781ee)))) (q (q (q (w 0x30ec25e86030742 0x234225dc22b0efa 0x76c654893b0462 0x32d46368cb91852) (w 0x305e02e85868f53 0x1ea4631c0390861 0xe0460b825d1972 0x50443347a986aa)) (q (w 0xe0460b87a9028a 0xe741dd841f07ee 0x195a1cec355196a 0x1014224841f0e76) (w 0x1e143bb880d1042 0x20944844449854a 0x19ac1ce47a99276 0xfdc20b87390c42))) (q (q (w 0x1c7c1cec3bb083e 0x11241dd873f0d8a 0xa8c25d80f502a6 0x1f0440e85ad0b76) (w 0x20e45508a710fa6 0x16dc2df89e91146 0x226c43c82a50b52 0x1cac452822b1946)) (q (w 0x1dc0c244bb82a2 0x8c15384bb0cd7 0x27a441c87c106c2 0x16dc2df889b10f2) (w 0x22941158ca30b52 0x1b141ce40238e56 0x1ea41dd81710e7e 0x16fc4f485bb0892)))))) (q (q (q (q (q (w 0x107a1cec5a90b6e 0x792224c3bb07f2 0x1ecc301863109fe 0x1c7c1ce41e58892) (w 0xb0c07a80f903ca 0x60c0bf807700da 0x16ec15183610046 0x1f4c3e0881d0b5a)) (q (w 0x228c41c8aa114e2 0x16a42db85bf13d2 0x328c44d8879054a 0xcbc39588a50456) (w 0x1c7419383350652 0x8e0018177025a 0x126207cc30d0f61 0x8c652412d8a52))) (q (q (w 0x16a40bb85b70b7e 0x1c7452240038006 0x5de2a78c6e8047 0x1946518c570309) (w 0xc01141e58f82 0xb0e08985628007 0x3c00c801510b5 0x12ee1728ccc873b)) (q (w 0x1ea630081e30809 0x1ea4318851f18c9 0x1ddc3c28821101a 0x2a8444d88790f66) (w 0xe7c3f28c351146 0x229440e84230842 0x51462a47a98e56 0xabc131892b1436)))) (q (q (q (w 0x1ea43d8c3ff0622 0x108421183b50fca 0x1ea639588a5103a 0x21e43bb882118c9) (w 0x1dc3d8872b1136 0x30d43e087a90306 0x10841cf83b50fca 0x229440e84230792)) (q (w 0x10e465447a98e56 0x249448a86509043 0x16fc39d87a91426 0x21e42d485bb0b5a) (w 0x229440e84231136 0x328c41147a98e56 0x1e143ec8267055e 0x1f9461a880d101e))) (q (q (w 0x203638e84048fb3 0x1084211839f0fb2 0x1f6639588a5103a 0x325c14887db1051) (w 0x9ac03682b48fb7 0x16fc41c87a89047 0x43c62747a98b52 0x1fbc401877907aa)) (q (w 0x1dc3ed410f8eee 0xabc15a84dd0e3e 0x3214087826705da 0x226c43c87c10fb2) (w 0x108c210839f186a 0x22943f28823103a 0x10e42b744dd8e56 0x1ae450986510a9e))))) (q (q (q (q (w 0x163441386308fb3 0x134430686308fb7 0x21243ed85c90962 0x201c404881f107e) (w 0x2aba3edc3d51006 0x293c50488098a9e 0x1c7c0da8ba71436 0xacc03b80710fb6)) (q (w 0xaf41ff83fd0622 0x2a843f287c106c2 0x108c210839f1146 0x6d639588a5103a) (w 0x19441e38c430d99 0x137421684b31072 0xd843d487d9036a 0x30d444d88790b52))) (q (q (w 0x108c210839f0fca 0x6d639588a5103a 0x317c13382ed0ca5 0xe7c61a889b10f2) (w 0x16dc39588a50fca 0x54c40644dd8b72 0x794405876d02fe 0x19441aa88030abe)) (q (w 0x137435c82c107aa 0x226c43c87c106c2 0x208c1cf83b5186a 0x16dc39588a50fca) (w 0x44c45042c18b72 0x1dc03280710eda 0x30fc38f880300c2 0xaf41ff83fd07aa)))) (q (q (q (w 0x2a641b08c5b0582 0xed461a889b10f2 0x20742118421073e 0x1cac45287e51046) (w 0xc0da85b90b6e 0x61402282a6836b 0xb0661a82b30306 0x1c7449588251435)) (q (w 0x1ea63df817e89bb 0x15c42b78b470b09 0x27044df854f150e 0x1e9c0bf47d992ae) (w 0x6145ed82b48fb7 0x203641988a29017 0x20a60c28c590569 0x217a41cc71d13a5))) (q (q (w 0x8cc0d641b5836a 0x8ac10f8c9490bf 0x6d42d488a18706 0x27a64fa8c54922b) (w 0xbdc23287010951 0x3ac0788319015a 0x1fc23b854b152e 0x50443580c502de)) (q (w 0x26fc61c83ed13d2 0x273449988cd13a2 0x8ac1048bd512ae 0xe0c18cc229042a) (w 0x24542ae85b718f2 0x18a439588a31066 0x6d615185a9036a 0x1caa314c25b18c5))))))) (q (q (q (q (q (q (w 0x24562118701958a 0xd544fac1710701 0x315413182af0512 0x207421083f70fca) (w 0xe0402e8588952f 0x10841fb886306aa 0x33040bf4ac5903a 0x18b42f98a97021a)) (q (w 0x229445187c11542 0x186400a4a978e56 0x11dc0b785870c36 0x15bc09b844b0862) (w 0x27344df8a870ae2 0x2a5e2a78a9712ae 0x78c5628ab7126d 0x51c09b817f02a2))) (q (q (w 0x18b42f98ac9021a 0x20743e08aa10842 0x153c39588a51146 0x5443ec4a97952e) (w 0x2a5c2b8810d0fb6 0x17cc2c347d98a9e 0x5fc31681510fb7 0x229445187c11542)) (q (w 0x4dc43584770e56 0x26fc5438571021a 0x153c3ec83b5122a 0x43c0b8893a8fb3) (w 0x258414483110702 0x43e1fb8a1313b2 0x6e43f884d50979 0x32fc07d83ff0bee)))) (q (q (q (w 0x5fc0f1893b1876 0xabc1318c55021a 0x17cc27d81e5021e 0x208c319862d06aa) (w 0x1f943e78aa10842 0x2294451881d0f82 0xed41e383b90796 0x284c4e089150e56)) (q (w 0xd843ec896113b2 0x18b40f18c3c821f 0x10840c18c35196e 0x1f043f288331542) (w 0x1cac45288a3103a 0x1f9441447d980ee 0x229439548298f82 0x2840de4a979052))) (q (q (w 0x1df425e87950b22 0x149428f85290eea 0x18b402280f704ce 0x208c15a82b30c66) (w 0x1f3c5508183030a 0x229445187c10fca 0x31da0dec0770e56 0xed40de4795939a)) (q (w 0x26ec4aa89cb152e 0x137408780770fb2 0x2822087c1b50006 0x1c7450d44dd8e3a) (w 0x2a5e2338588939b 0x211a087c383021d 0x158c29581130eea 0x2ade650806500e2))))) (q (q (q (q (w 0x2adc562cb9b1051 0x1f041648a7119a2 0x1cac44d8a99114a 0x133c5ad4b4789f6) (w 0x244c1f689d0974f 0x2adc41483b5122a 0x2e9c62087c10592 0x18cc31684fb168e)) (q (w 0x226c4518a991542 0x2d1e3958c45114a 0x18b40a884670fb5 0x20cc5508183092a) (w 0x228c03b843f0f82 0xc3958b47114a 0xe0c08787db836a 0x1cac5ad889a821f))) (q (q (w 0x22840874b47887e 0x21ac0a88c7e9143 0x30e408681410302 0x5e60bc856297b7) (w 0x294435817118fd 0x1d1a60bcc3903b6 0x305c1da8b5b0c9e 0xad4159828917b6)) (q (w 0x1f9454c8a7102f2 0x1cac452889b0f82 0x82415189bf0632 0x8544998bd50aba) (w 0x2d1c114822b119a 0xc661a888de82f3 0x43c450838302f1 0x1e12087c1b50006)))) (q (q (q (w 0x334c1da83c90f62 0x30d440e89150842 0x29c466388a50fca 0xd620bcc72b1136) (w 0x1d041188145076a 0x26fc46689331226 0xc0bc89c112ae 0x1eb429588450a3a)) (q (w 0x18b427d889b14e2 0x1cac4518aa10c66 0xf2c48a4179836a 0xf442c883d286b3) (w 0xd644dd87410fd2 0x1f3c1b08179077e 0xc45287e5186a 0x1c42958845198e))) (q (q (w 0x13ec44d8a710f5a 0x228c55086330c5a 0x10820bcc1b50e56 0x26ec000835987fa) (w 0x17e465887e70d92 0x1c4295884302f2 0x1f9461a881d06c2 0x18b427d8003114a)) (q (w 0x2a8431987ad198e 0x226c43c8a711146 0x572000c1b50e56 0x334c18887eb0f5e) (w 0x331c61a881d0842 0x3dc3f282b3008a 0x5e63e08183030a 0x226c5388ac51149)))))) (q (q (q (q (q (w 0x1dc00043bf8e56 0x60da8003077e 0xce63d584cf0671 0xa9432b831118d1) (w 0x30d444d8879055e 0xa961cf88a50fca 0x183425b83ff18bd 0x207c41f88270a56)) (q (w 0x99c1ea8803100e 0x22943f28c35054a 0x2132152c39f09f6 0x1354050852b0f2e) (w 0x1c259852a855f 0x16440ca87c5107e 0x5fc15781b901f6 0x19541318c55021a))) (q (q (w 0x1c419c82a5078e 0xed41cf882900ca 0x20741b089150842 0x226c43c87cf0f82) (w 0x22943f28823186a 0x2a84319862d09f6 0x1312003c72b1146 0x11bc2c3816902de)) (q (w 0x17942e98795150e 0x26fc49989d10a9e 0x17cc00389c112ae 0x1cac4518aa10c5a) (w 0x31541318654800f 0x5fc038810d0672 0x10841da81e31052 0x226c43c881d122a)))) (q (q (q (w 0x1f0427d87e51046 0x18144e9872b114a 0x18cc0878003000e 0x1cac4518aa10c5a) (w 0x6f2000c001036a 0xb041da87d91396 0x403b8cb71052 0x20cc3e081b506c2)) (q (w 0x1f944118c351146 0xe0c001872b114a 0x15cc27485f08003 0x43e3ed8000800f) (w 0x30fa0cac417190d 0x13ec0ca8605156e 0x3284319862d174e 0x1f0454c8aa10592))) (q (q (w 0x3114452889b1146 0x6d4001872b168e 0x274a000c10f0002 0xe0c000871d0456) (w 0x32c29c80ee8003 0x1bac23d851a8007 0x43e30d80cb0a72 0x1b2a0cac0190865)) (q (w 0x1ba20dac8371116 0x401141bd912a 0x434580228003 0xa9653281828003) (w 0x311c25e42af8c5a 0xa9e07b82a70efa 0x2882188c71d1455 0xeec3c943398e3e))))) (q (q (q (q (w 0xca419787ee873f 0xf241ff87b2877f 0xa7433a43d18842 0x418843d38dda) (w 0x3c00a88868003 0x1262259ca250032 0x1ba225bc631167a 0x2a042c8c7570e46)) (q (w 0x209449345f99026 0x16a42db85bf142e 0x193e0008a270c1b 0x30e43c9c2311935) (w 0x2ec23d7c9470f57 0x326c100834b0682 0x1c446d854b0462 0x251c0bc8c3902e2))) (q (q (w 0x29c45138a5312f6 0x10841fb83c910de 0x207421183cb124e 0x203c20247b190ee) (w 0x8041a58bb0880b 0x294c4bd82311936 0x1f660008a5e8f8b 0x33443edc39f0f65)) (q (w 0x201e43b886f103a 0x32bc36384cf1561 0x1e0c50b88070c66 0x201e4f58a5112f2) (w 0x21dc21e881d0fb5 0x17dc300863310a2 0x334c547839e8fb7 0x1dc29287da901f)))) (q (q (q (w 0xca419788070f66 0x27ac5288979066a 0x17dc30085f3101e 0x108458f82b28fb7) (w 0x1ecc1ff828b103f 0x4843a087750792 0x30fc61788b70226 0x203c5da8caf00e2)) (q (w 0xf241ff88068517 0x334440a84230842 0x18cc50b828b0a4e 0x25e450287b10f06) (w 0x18042f989eb14a2 0x251c0b887db0bee 0xb02145ca270c0a 0x10fc3e087e5187a))) (q (q (w 0x18cc42888770886 0x2e6c63042c180ee 0x201e40a881714e2 0x201c1e8c3d10845) (w 0xa2c03b82c10a4a 0x18144a381710fb6 0x25e41b086010bee 0xd5451389eb14a2)) (q (w 0x6dc502428b901e 0x1c2427e85030a96 0x225439186e10dd2 0x106446d87f10eae) (w 0x25e419383350652 0x74220cc3c914a2 0x3140fc89ed0282 0x8c463980ad01d6)))))))) (q (q (q (q (q (q (w 0x281446d87b10a96 0x30e4030807700e2 0x1084200894702f2 0x249c39e86c50832) (w 0x20745388a81105e 0x21c41da83cb0792 0x29cc43b886f10da 0x1dac407828b0c5a)) (q (w 0x289c310864f0fb2 0x44e78a410e72 0x20541da8b4e82f3 0xac01483d118aa) (w 0x113c41b84a9077e 0x26244f684cd0a7a 0x19cc33b86eb053e 0x162438a85570aaa))) (q (q (w 0x17dc302894702e2 0x17cc52f880f0c02 0x273c4f58a5112f2 0x236a0fcc60d08ea) (w 0xc9c19a870d0a96 0x31cc27481da8517 0x2943e282310952 0x1c40a088db0a96)) (q (w 0xa7c15689ed00c2 0x30e41c08289053a 0xfdc200894702e2 0x192c493828b0842) (w 0x1cf41da83cb0d8a 0x29c452f87410ed6 0x21dc437881d0fca 0x18841aa81f90c5a)))) (q (q (q (w 0x11d433e89cf0e72 0x281430686811496 0x289c0bc8a410d1a 0x2b4c2c141798002) (w 0x11dc0b9858483f3 0x16842378c6a8517 0x42c54885710ae6 0xa2c4f6816b026e)) (q (w 0x153c543835503f2 0x106640e841e87a3 0x1ecc41a83fb0772 0x249c23385bd092e) (w 0x25e42a781770b12 0x27a2281c9eb14a2 0x8c454c8565021a 0x31e4493882d07da))) (q (q (w 0x140c50b85b9087e 0xcd4194832f11b6 0x290434689cf0546 0x140e2d48a0500ee) (w 0x183640e89f11051 0x119c50b854f0b11 0x183441a849718f2 0x290434686230a06)) (q (w 0x273c2f98a0500ee 0x18144a385f70c02 0x192e59f86328a07 0x11ec327c7231495) (w 0x32a42f285d31312 0x61424a810d0872 0x107c40b8b09105e 0xfec0bb89270772))))) (q (q (q (q (w 0x119c32585250f66 0x29444bc854f0b12 0x1dc520868d13d6 0x2d723d8c32f0652) (w 0x285c21f858708ce 0xf1c3f747d9940a 0x108421183fb07fe 0xacc02282a68fb7)) (q (w 0x2c245a58183030a 0x110c49387db102e 0x21dc41b849502ee 0x18342338525106a) (w 0x153c3d885890582 0x5c428187d90aba 0x18042fb8605128e 0x25e41b085f314be))) (q (q (w 0x29744e789eb14a2 0x1dc520868d02f2 0xa9e0008a27140a 0x17241dc85f9083d) (w 0x1ecc447885d07f6 0x249a160c7e90fce 0xb040bbc5af02ee 0x32a2160c4d10a3e)) (q (w 0x21dc21c87c11902 0xb041dcc631096e 0x27ac52889790aba 0x16a4520868d14ba) (w 0x1dc52f8329065e 0x2c02160c9cf140a 0x1f040f281850592 0x140c43f86508a07)))) (q (q (q (w 0x12dc1f6851f1956 0x16e42d5843f124e 0x25e41608a170b6a 0x1a3452e89eb14a2) (w 0xd5450280771482 0xacc0228b008583 0x2d2c0c181851046 0x17243ed88171612)) (q (w 0x1a343f3883710ba 0x25e42ae817700ee 0x290452e89eb14a2 0x99c176865682ef) (w 0x108421183fb07aa 0xfb44018c61102e 0x16ac21f89270fce 0x147c0bb8a170b72))) (q (q (w 0x21dc43f863109a2 0x29441b082c10c1a 0x29043468a5d13d6 0x297c1aa8a0500ee) (w 0x14140604177939e 0x11c3b889d70f32 0x1a34428864b0886 0x61407b87d3103a)) (q (w 0x18b443b87c10306 0xfec2c842c180ee 0xf563f487b3111e 0x30a40ec818b0b25) (w 0x62e1f685e906ee 0x7941ee829d0c9d 0xfdc20083811876 0x27ac529897912f6)))))) (q (q (q (q (q (w 0x3dc0a883550d1a 0x1dc3e08183030a 0x107c0d8859283cb 0x61440e811903ca) (w 0x285a08cc0770f82 0x464493818b16f6 0xb0428f852507aa 0xcd4194832f021a)) (q (w 0x183454c8a81030a 0x21dc437886d0f82 0xa9c52f81770c5a 0x29444bc82a306aa) (w 0x29744e78a2713d6 0x1dc520868d02f2 0x107a08cc001140a 0xb6a0bbcb09102e))) (q (q (w 0xd2c1a087c50822 0x25ec2a582311936 0x14051418b94a6 0x39407183ff05d6) (w 0x205c3ce84210846 0xddc0228bf0800b 0x614164810d1602 0x28e5848b4b0306)) (q (w 0x236c0388335000a 0x1e441f68c390316 0x16d42dc87e7124e 0x27ac52889790c46) (w 0x17dc30085f306aa 0x251c63a8a1702e2 0x62a002ca5d0c0a 0x6e2072c1711872)))) (q (q (q (w 0x30ec65780fb09aa 0x1f3c437817f0c66 0x158c42b8a990f82 0x236c0728927023a) (w 0x25e4036806500e2 0x122451389eb14a2 0xcd4071418b928e 0x249c02180e511b6)) (q (w 0xb24161811d1876 0x1e8c54c8183030a 0x18cc43b886f0f82 0x251c51389eb12f2) (w 0x111461689268363 0x294446d8caf01ca 0x60a0dcc48913d6 0x1f8c07087bf0086))) (q (q (w 0x98c62f82b505d6 0xddc3ba83fb07fe 0x44c09084210846 0x30bc40b879d021a) (w 0x79619a836118c2 0x113c05985eb09e9 0xa7c4c489ed0daa 0x1c5433986770dd6)) (q (w 0x1a0452584750b12 0x30e45a981e50cfa 0x29444bc892707da 0x285c0b8835513d6) (w 0x6120f2ca5d18ea 0x4743ed82a79636 0x149c5da883703ca 0x6c428e81b9066a))))) (q (q (q (q (w 0x31d450b80050316 0x18042fb8605128e 0x27ac52889790be6 0x1d5a002ca5d144e) (w 0x100462883a10a0e 0x21dc3e987c1103a 0xcbc194886d1502 0x29444bc83270f5e)) (q (w 0x1d4a0c5c92713d6 0x6e61a081b1959e 0xb7463985330daa 0x317c0728b530462) (w 0x10041fd83ff128e 0x62c210842307ee 0x25ec1b08877103a 0x285c5298a5112f2))) (q (q (w 0x236c2a5806d07a2 0x297449383ed00e2 0x20743e983a083cb 0x1b462887571182) (w 0xb06200832f0652 0x1edc25bca810ead 0xc9c3d784010582 0x236c4f58a5112f2)) (q (w 0x22e43ab42c180e2 0xd2c0dc45038842 0x8c463985330daa 0x10044a380e516a6) (w 0x236c529897b07ee 0x140a0dcc3ed00e2 0x18c427e84ff0582 0x1c446d854b03ca)))) (q (q (q (w 0x285c2dc89270372 0xb0652e85a907a2 0x1084194832f07a9 0x21dc436881d1502) (w 0x6e41608caf0c62 0x16ac2da85b9124e 0x27ac52889790b52 0xf4450b848914ba)) (q (w 0x175c4c442c180e2 0x13dc0f285058bd6 0x251a0f2c92714ba 0x3cc06082310742) (w 0x29441938329065e 0x27ac3ba879b11b6 0x31cc072453392f2 0x10040dc89470bd6))) (q (q (w 0x79461485330842 0x47449383ed06ee 0x1f4c629810d0226 0x18b443b881d0f82) (w 0x1c446d854b0582 0x2974030806d00ca 0xa8c52f800506aa 0xf4450b89cf02f2)) (w 0x45208a270232 0x62c3e082c881cb 0x62e19a88db10ee 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,614087174935532993782779027481),(1,7637744768021773295756),(2,185593994034438022924626324069957771485590874029817881),(3,623989487800172860193413234836),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(17,15301812324),(18,128450877253388956818538501),(72,7416311777694326096017),(81,1418844541163331058340842647726211698705748254893664264214305812193288),(94,3189150858733221330172583010611119795462086660),(95,37782658488106155097006109),(97,1153045214564942025),(114,41210692734145707198853948783145984009),(115,1121523314164293729),(124,3189390417520020448685580660267959151621275666),(135,1040449725315408017),(140,41210692753956075472526542130483822617),(150,99135754568056224505536520),(172,63475173286816934754680979),(187,1265547233580253216),(188,41210692734145708231921181246397612057),(190,10330856742414945779720),(197,145228232271541267979977799885574942902696138012549270448174759961),(198,3481957),(202,579421832443704368047410167940),(216,626468995135826804000127549602),(218,269902968788186869195566759980),(219,99135754491495030974652441),(222,1837529677708247086),(224,837758051981418645),(252,9150584977888807780472),(259,64383048328718116948459667),(262,8781442908838572581009),(298,80273342496803),(311,10773348923201055662084),(320,810742502202318980),(321,1026915284316102788),(322,1026919682362613892),(323,1026919682631049348),(325,118211594494087),(326,17614360195764927671581866039235985412),(328,1324114368627269638),(336,1035923583082487942),(338,1589788262325731336),(339,1445673074249859080),(340,137454121820307),(343,29319919527889374464360456),(347,1445708812874547232),(353,1531274456545304595),(356,10330559509787811454981),(357,14794766160564486242338),(368,1711436584655921197),(379,633901773306272447823716139170),(392,14362288214),(396,106114751381520),(412,126458199482454),(419,8633945523490613641361),(427,1135025313731870844),(428,11806208967541325561887),(437,11363757328497979400212),(444,66499000599473590939918484),(462,8634103167071704154212),(463,11806488233050628382752),(464,131654728310941381071700067406979268288593133807826672279842045956),(471,124258908332187),(476,299484210213223333887750577621363996172296),(479,122105418783587037975224354),(488,9150553451591300980856),(489,127558852821167),(490,4259615213975922570278424086425014243451830306),(493,8633927506343123763357),(494,9335106447525834768546),(497,8633945525139679756445),(506,1135011022027219100),(514,14757962747159198941214),(516,8633945526239057166495),(524,1950094376940568608),(536,887298196832829572),(537,896305396087570564),(538,950348591616016516),(539,124804368744580),(548,11806479192865621934111),(559,954875284611965060),(560,1026932878649892996),(561,1026937276696404100),(562,1026937276964839556),(566,12027736550504854511622),(577,963883583378350214),(578,1035941177416278150),(579,1035945575865442438),(601,981902380337037398),(603,1860056472475123774),(605,1711436584051941421),(606,15053020595190753755202),(608,923326993851793540),(610,932334193106534532),(612,986377388634980484),(613,119860593524899),(622,13422764104),(641,38387453479834795660148768),(642,9335169515514481582200),(685,981902380739747986),(701,12080308276),(782,89464237222577360865640473),(788,108312969494662),(803,128658297356515),(805,257520848017045989606123896840),(807,136354877923448),(821,10330505466592283009044),(823,235299515310100),(824,68725181423645),(865,138555311210682),(869,1639370194458083372),(870,1639378441399271468),(879,1135037413527748780),(884,1648378493358686254),(888,131407076245678),(896,21542936680),(923,9445872497405992804552),(929,117660630114368),(950,14351864145614343290884),(951,30527332484806378459922440),(952,14499438098204019703812),(953,2398355985748044578848),(954,14647012050793696116740),(955,14352044302795457003554),(956,14942159955973048942596),(957,3318039),(958,15089733908562725355524),(959,7748447747163028619411),(960,117661972291668),(961,122060220833942),(962,14499618255385133416482),(963,12950091770787864870978),(964,3514653),(965,3547445),(966,2555846082063747991168796903096350),(969,5030552625516973389041000359534712),(970,981897982156210240),(971,3350797),(975,3481873),(976,3514641),(977,3547409),(979,18858582120),(980,1932061834005889044),(981,41210429102440988712827072640768417912),(982,1711436584656273485),(985,2150158270771006118241827568320546),(986,3350807),(989,9298023808193998979227),(991,3514649),(992,3547417),(995,3350811),(996,3416349),(997,2531613),(998,113260906021007),(999,3547421),(1000,3383583),(1001,3547423),(1002,3252517),(1007,11806208974137992675345),(1008,16711360564),(1010,3547433),(1011,14352044320389790793794),(1013,14610298719827390726178),(1014,14794766178158820032578),(1015,14905446625006743552034),(1016,15089914065743839068194),(1019,89464347903035205851840537),(1020,8302025743298779676831),(1021,1044961022799618212),(1024,238047824478228),(1026,65304004531043492653962202546790531076),(1028,1040449725718405270),(1029,257506036793989633953746812936),(1030,3088713),(1032,80273342496875),(1038,3547457),(1039,257511175503540295367743766536),(1040,990910129816895557),(1042,990910129817165981),(1047,3449161),(1048,229254349103124),(1049,3514697),(1051,14942340130748496445506),(1052,12885893184),(1053,8302034753246746697888),(1054,3252585),(1056,3318097),(1060,3318109),(1061,756685010740740136),(1063,3481897),(1066,3514709),(1068,15975348768584749072420),(1069,1026900988382969956),(1071,65893578449967793822720146),(1073,900800198816596040),(1075,954843394345042004),(1076,8560226109437798293637),(1077,864771401797632064),(1081,118211795779732),(1082,1134987379439861884),(1084,3416421),(1085,3449189),(1086,8707854109071897624645),(1088,80273342496894),(1091,963850593599782998),(1096,1035908187637710950),(1099,684627416702812184),(1100,1008886589873487968),(1102,3449209),(1103,9445746393866908729503),(1107,810728206269186100),(1108,1387164214124421140),(1109,113260906135695),(1110,1531292598487392285),(1111,17613853160286055090968586459025743899),(1117,107598382910851808959569961),(1124,169335864131637),(1144,1387164214594281513),(1158,1040455222470844551),(1162,4464580475937112850464),(1163,1026930674324283433),(1179,711649014467035166),(1196,1031441426616492168),(1197,1031448024021803144),(1211,1878056573977665577),(1220,1117012568181407864),(1233,1878060425221546020),(1241,105565935476894),(1246,1697892797807820832),(1249,1044962122512515238),(1254,14228070484),(1261,1026930674659663941),(1262,1026930674659958889),(1263,810733703222796349),(1265,1153045214564942031),(1267,1071984270166999209),(1270,1116972980930379896),(1274,968378385436033183),(1281,1711436584387575837),(1323,1121523316177813670),(1329,5132068674705623946038599567777845),(1330,2892057),(1331,29319919527889374464344072),(1332,6383316631413488566420),(1333,28412966809682178847457288),(1334,1013428127752904902),(1335,1387155418501259289),(1336,3416445),(1337,4612122919274463854624),(1338,4612172460519766851664),(1339,4612172460519766851616),(1340,1071984270166614182),(1341,2576140873485644109582156943425570),(1342,544759509646406076895413289100),(1343,123709756727494),(1344,3383679),(1345,1013428127551529110),(1346,959382182840926341),(1347,959382182841196677),(1348,1387141674135953433),(1349,1387144422915022873),(1350,119858781192347),(1351,3121473),(1352,14430027923),(1353,1724931989905735712),(1354,3121461),(1355,999917328870326343),(1356,3416405),(1357,240188176051521727687804821529),(1358,1139538264443338948),(1359,8707894651363880632489),(1360,3514721),(1361,1531279404348022804),(1362,1445708813008764960),(1363,2629941),(1364,11400380605617169367072),(1365,138555176222784),(1366,229251731456020),(1367,1040449725517078678),(1369,1013428127752511638),(1370,990909030104408265),(1372,7933005284632488460420),(1373,1445688469291827220),(1374,160950945671151468505186172948),(1375,990909029768831124),(1376,1153045214430568608),(1377,1153060608197492924),(1379,9445872513898734166197),(1380,120960709206164),(1381,9445872513898734067869),(1382,16643981399),(1384,1139527817807241364),(1385,1117010915222388856),(1386,1044947826982305928),(1387,3416373),(1388,1153060607593390268),(1389,1153060606586618013),(1390,154485410668564),(1391,2793781),(1392,382843355278901268),(1393,968389382095757447),(1394,1013428126947205270),(1395,9445872507302470000848),(1396,9335052421375286984858),(1397,9445872500154973159629),(1398,9445804950007913750725),(1399,900799093062967305),(1400,9224371956933029240979),(1401,1040445326731427912),(1402,1017935026519163058),(1403,209460992057364),(1404,563000534983155732),(1405,563003283292266521),(1406,169882935853116),(1407,4612100382582011887636),(1408,1382790497486574173689316830798016512346079236),(1409,959379434061930644),(1410,176475643224084),(1411,1441249198342676540),(1412,3449113),(1413,66497856833789775383339156),(1414,138555311251631),(1415,12544200348022021005337),(1416,16710533144),(1417,1071984270167023782),(1418,136903425425432),(1419,5829855727766254919704),(1420,4612100385331395133472),(1421,2629913),(1422,2531625),(1423,2629929),(1424,8560320698775009566884),(1425,1531277205324603421),(1426,1017933926738911410),(1427,1044947826982289544),(1428,1044952225297277064),(1429,563000534983155748),(1430,563003283292323869),(1431,89464348029142593159110694),(1432,75564874335441879278280861),(1433,16980582632),(1434,66498779337604652276875317),(1435,9445872500153832251552),(1436,11806488200064138477599),(1437,11806488217657465503775),(1440,257520848090832965900962103304),(1441,5608458756888971116553),(1442,16912449657),(1444,9445746393866909114528),(1445,3449129),(1446,117657945759768),(1447,229256563753020),(1448,4612122918174146920480),(1449,1139531116677685405),(1450,9335097462319832735940),(1451,9335106447525364908189),(1452,13134550210372348321833),(1453,229254349103172),(1455,1121465031054565400),(1456,137454121795771),(1457,124259512541371),(1458,169335864074260),(1459,1153045214095073440),(1460,13134536684180303421481),(1461,9445746390018416705693),(1462,2398355985748044546068),(1463,633901471222454571343560704204),(1464,176480005750844),(1465,9445746396066401747101),(1466,1035937873579024425),(1467,1950076232515354632),(1468,66497856775239681491239059),(1469,1531279404817883209),(1470,810733700538114069),(1471,574473397570256365454703108116),(1472,4612100396326712680473),(1473,169880721203220),(1474,563009333223923732),(1475,563000536660934676),(1476,4612122914324849532953),(1477,563000535318700052),(1478,414377898519330836),(1479,136903559659584),(1480,99135643779503741924089881),(1481,250091696365773245791533867033),(1482,16711139380),(1483,67102393593621030745907350),(1484,117659824807988),(1486,10330361346455935041553),(1487,89464237222577360865640456),(1488,62870636653085369849487502),(1489,1153060609606852796),(1490,8412616116498780954676),(1491,1878051627853291597),(1492,8560329705971109666951),(1493,475423382946137693177195593753),(1494,66497856896837421320347788),(1495,1387155418031357977),(1497,99135754459968184181399577),(1498,14610298737421724516418),(1499,141303955308668),(1500,77380587498728999045275796),(1501,1261083214357930004),(1502,1139538264443338916),(1503,30528513130475239671799816),(1504,2531609),(1505,2924873),(1506,3481929),(1507,1481701871268839432),(1508,257515709381282286892631621640),(1509,1891547581784653856),(1510,29319845686869884097691656),(1511,9335097462319832473764),(1512,186930197864468),(1513,959382182505652377),(1514,864776896871931929),(1515,2793753),(1516,154487088513044),(1518,16913186940),(1519,1445673074249875476),(1520,1031445275242299525),(1521,127008962560166),(1522,3394583733124747935764),(1523,5571331088157394542612),(1524,154487558414356),(1525,3394583733125016395798),(1526,1126004373065261210),(1527,1387155418031349785),(1529,16711139392),(1530,136903559995456),(1531,8744621485983115149468),(1532,11275001896),(1533,229252201357332),(1534,117112082432093),(1535,117112081981461),(1536,99135754491495030840434705),(1537,8560320698775009263749),(1538,1445673074249875464),(1539,11843025890646184722440),(1540,10330505466592283009046),(1541,10330415389651463372805),(1542,7046949003121733664788),(1543,7674624745369370738828),(1544,67102393539577835217404049),(1545,62871559003799854343397511),(1546,1265562078530797588),(1548,1139534415078768788),(1549,1044961022799618249),(1550,9335106449725394895010),(1551,1071984270167023814),(1552,2031703),(1553,1697892797807722528),(1554,1130533264211607716),(1555,77380587570812985120686244),(1557,27808430103891370167140360),(1559,3394583733124747919368),(1560,138003139313814),(1561,12986944727639021322271),(1563,7932901679850289528979),(1564,968373436358566035),(1565,212945635287622766310694371332),(1572,12987079838376621940768),(1573,106115690905630),(1574,12986944727088862855199),(1576,10330559504839942021139),(1577,3579091739247865233428),(1582,1153060607593251003),(1583,2515281252579394438835855339831324),(1587,141295700901952),(1592,1139527817807634633),(1593,9150589481488032718968),(1594,76473708644076886600966264),(1596,812120101569144593535388164121),(1597,981897982155833470),(1598,62871559003799854209179781),(1601,8781695141208057897161),(1602,10330361346456337719303),(1604,968356942811529342),(1605,999917328266420359),(1606,12987070831176964505632),(1607,208924121587772),(1608,138553901154425),(1609,12433582936723997425730),(1612,968387732626989206),(1614,74961555258889419034435704),(1615,9150553421901131186296),(1619,118211594469535),(1620,990910129817288852),(1622,262462633281657466569179283472),(1623,262470492148165809933201719312),(1625,1040453574143393993),(1627,12101519016052501323801),(1634,999917328870719647),(1635,208915598762076),(1641,1711436584052072507)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755261,get4 s2755261 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755261 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f4c1648c510741 0x1d5c460881d0f82 0x13fc3d589470802 0x152c0c5863109fa) (w 0xcd4194832f11b6 0x27ac5288979064e 0x99c156418b924e 0x5441c08c5f0512)) (q (w 0x60c1fb83fb07fe 0x1f043f284210846 0x1ccc3a941b9903a 0xbdc37f81b083cb) (w 0x251c3d5834b0682 0x148c28188db0802 0x21dc318851d09fa 0x249c1f6818b0372))) (q (q (w 0x25ec1b085a90b72 0x29745298a5112f2 0x6c61e88a1706aa 0x61408e818b0371) (w 0x6c431688770f82 0xd54528897906c2 0xf520c5c3d1142e 0xca41978caf1526)) (q (w 0x10c07041b1866a 0xb242118b0105d6 0x1efc40c8183030a 0xab43f1884f0f42) (w 0xe043f8828904ce 0x12f41fb83fb07fe 0x3840b8894681c3 0x28c40b84210802)))) (q (q (q (w 0x6e443b8631195e 0x16e449383ed0362 0x25e41b085ab0b6a 0xd5452e89eb14a2) (w 0xe843cc80c08147 0x1eac4a38c85100a 0xca419788db0a96 0x249c0dc8327066a)) (q (w 0x61416482c3023a 0x20743e087d31532 0x28c316887710de 0xf4450b80e50316) (w 0x25e41b08355000a 0x297c52089eb14a2 0x44e78a2702f2 0x161a002c1190912))) (q (q (w 0x1262051cc9f18e6 0x19ea060c7bd178a 0xe0c00240e188f6 0xd4411d842a800b) (w 0x4662a78cb281cb 0x5e62dc811d18a5 0x1a7c0c5c4750959 0x14c429e89888363)) (q (w 0xb0605280ee8373 0x141158383139d 0x13a423040018002 0x1d3a002c5710ae6) (w 0xe2400042eb8e66 0xbde5ad88148003 0xe864a4860514c1 0x29121e8c2a70841))))) (q (q (q (q (w 0x1b5c3a744ff8e46 0x314416487748a67 0x2f5c2b04591990a 0x181453945938306) (w 0x17e600a86288b5f 0x13a4306c00f08c1 0x107a328c5710ae6 0x17dc41b465796e2)) (q (w 0x17dc5da46ff8c02 0x2bcc33c47998c02 0x2a642b2479b8dd6 0x1e8658f841a8f3b) (w 0x1eae52d801918f5 0x2b6a3d7c4b710d9 0x18b23d8c75907da 0x2f640c247c58b6e))) (q (q (w 0xd2419f82da8fb3 0x1fa60a88a968fb7 0x200e0c28a650c61 0x20162c487150ced) (w 0x6a403c4810b09 0x652407c145028e 0x3ba0cac46f08ee 0x4dc21948238682)) (q (w 0x14fc22784ae904f 0x20fe54784229053 0x1602421c4750b0d 0x12b2422c46f0c36) (w 0x1194255484d80fe 0x4dc407485195aa 0x223e5848bca901f 0x12b2414c0891051)))) (q (q (q (w 0x191a44ac07f0a96 0xb425246478d82 0x119425248a1895a 0x233609b85729173) (w 0x224227853f094d 0x26ee358872e9267 0x161a4ebc5990d85 0x10d24f4c47702e6)) (q (w 0x2b40ed49f18aae 0xd0406480ee944b 0x3a606280e894cb 0x2a3e30284010a05) (w 0x18c2096c0730259 0x2a5e28f84910a02 0x1602558c32d06b1 0x13ac2304ab788ce))) (q (q (w 0x1eb653887ac958b 0x2b3e078802701dd 0x18c2579c3330845 0xf1439f4b018c06) (w 0x3f40078432967b 0x15bc2b985d90b9a 0xeb43614b3f80b6 0x8a42948630968f)) (q (w 0x2dc6297864096bb 0x8040ff831f01a9 0x13c40e680ba863f 0x3ac07882f5005e) (w 0x2ee23a8a90805f 0x1d320e6c75d0e99 0x21542b342f58d9e 0x159e21f849489e3)))))) (q (q (q (q (q (w 0x2aca5cdc0510909 0x1b143334bb182c2 0x2ea60278ba89797 0x1c325ecc6d10ccd) (w 0x5942c14bdb8da2 0x16fc1e78a7297e3 0x30a636b8754982f 0x1212616c0810869)) (q (w 0x161461ac5830a1e 0x3541024c3d8aae 0x1b4c13d866081ab 0x310628e80f0987f) (w 0x310e33980e70ce9 0x197a622c6450cc1 0x1612623c6970c8a 0x10fc5874c4f8a9e))) (q (q (w 0x1a5c3228c42961f 0x315e23a84a498ab 0x15ba62cc54f0add 0x176c3aa4c5b88a2) (w 0x31862a3870c98bf 0x108a631c173189d 0x158a25dc3c90976 0x191438d4c658b1a)) (q (w 0x1ea63d487fe98d3 0x1d9c31e4c6b86ce 0x15bc01b85708ecf 0x31be322848498db) (w 0x19ba63bc7630c71 0x114c2bb44f189e2 0x153431f466f8286 0x11c43394c7b8eba)))) (q (q (q (w 0x20ee309883a98ff 0x1252640c0b314f9 0x49c1b34c85901a 0x10bc3478494990f) (w 0xbf4140442f885a 0x325e1f38754992b 0x1caa64dc3e70ea1 0x1dc347842f101a)) (q (w 0x32862288572885f 0x328e23a85471141 0x22e2652c5e90ea5 0x151c36a88b99142) (w 0x10b45ac4cab98c2 0x216642c887e96b3 0x4e40ed80270311 0x32c629b8640804f))) (q (q (w 0xda4659c78b10fd 0x160c2878584996b 0xd9c3e581ba9973 0x32ee2a2870c8f97) (w 0x32f62b884e90ae5 0x1d02003c0070ae1 0xf145954cbf916e 0x330610c862c9657)) (q (w 0x2c9a661c3350841 0x1a0432a4cc9889e 0x1a743974ccb84d2 0x333e34b872e999b) (w 0x32d2668c5d90aed 0x1a9c3974cb584d2 0x160402d858299ab 0x336623e858699af))))) (q (q (q (q (w 0x153c66b4cdb82de 0x337e0b7858899bb 0x198a670c7630e5d 0x1642c24ce388be) (w 0x33962a0864280b3 0x1592673c2350c79 0x1182674c42d0246 0x60a675c6cf0daa)) (q (w 0x153c6384ced80e6 0x11f623e858898e3 0x153c677c13b15a1 0x33ce29884ae99e3) (w 0x18b267ac47715a9 0xed456d4cf7842a 0x33ee23c84aa99f3 0x322a67ec71119ad))) (q (q (w 0x14ec31d4c8b8c2a 0x3406109841e99ff 0x15da681c34d0e19 0x15c2682c13f08a2) (w 0x1b3c1754d078aa6 0x34260b18cd885d7 0x154c6504d0b8c26 0x2ba63078ae89a1b)) (q (w 0x1d32687ccd70865 0x13942b78d118e22 0x11d433c4d1389c2 0x345e1e283649a2b) (w 0x1d5a68cc557155d 0x1d644dd4a939526 0x347609d8ac89a37 0x151468fc0ad01e5)))) (q (q (q (w 0x1aa422884a49a43 0x1ada691c46f0a62 0x89420f46b78546 0x20428584a69a4b) (w 0x1602693c1630b0e 0x4fc5644d29890a 0x34b62288c589a57 0x160a697c3f70701)) (q (w 0x1c744f94d318aaa 0x1c5432f4d3393d6 0x198c64a865e9a6b 0x17c269bc715192b) (w 0x343269cc65f09de 0x1d745614d0d8262 0x34f644d872a9a77 0x15ba69fc5950c3d))) (q (q (w 0x130c30f4d418bb6 0x35162d487529a87 0x34ca6a3c2fb0501 0x67c0854d33872a) (w 0x1b4c330419f8ab2 0x34cc21788ee9a93 0x352e1e2841e885f 0x11926a6c089094d)) (q (w 0x353e25288a109d6 0x54007801910cd 0x12044f84a15942a 0x29da4f8c5870b06) (w 0xe41404d518b6e 0x355632f82f91aa7 0x2b0c3a6870f0cc2 0x2c5a6abc7590d9e))))))) (q (q (q (q (q (q (w 0x1d7c3aa4b178456 0x2d5c0f24d5987ce 0x4a43be41e585b6 0x6444b4d5b822e) (w 0x2406480800f002a 0x2ba62e7855515d1 0x7fc6aec3ab0355 0x280e1e78a029abf)) (q (w 0xfca6b0c1650b0d 0x345a1f9c2cd05aa 0x1c944c04d1784ae 0x16fc1e58a729ac7) (w 0x5de0bb817e9acb 0xf426b3c60518a5 0x16121e8c071066a 0x9643fb4d6982ca))) (q (q (w 0x1c744bc425984ae 0x19523fbc9810712 0x26026b5c257087e 0x107a4bcc9790e3a) (w 0xa745894981841e 0x35b623a8be29627 0x32826b7c0710309 0x19146414d718a9e)) (q (w 0x35d6275845e9ae7 0x18ca6bbc5b70ac5 0x5442c44d798a52 0x35f610d81849af7) (w 0x2b5c3fb8d1712a1 0x25746b5896c9aff 0x35ae1ca88e492db 0x1fdc4a88bef97de)))) (q (q (q (w 0x360e2f187509b03 0x17226c2c50b0c85 0x2c1c3214d8789a2 0x1ac44b64b0798c2) (w 0x634397867d0d4e 0x1fdc4a88bef0ffa 0xf142db8cbe92db 0x36044be89690f16)) (q (w 0x25444b687590ec6 0x1a1c12c496d8fee 0xa2c240895d12e2 0x4d4472825518c6) (w 0x16a45648c6d0276 0x2cb445b890b0e82 0x345c6bf878b0fba 0x1d8c4be8969078a))) (q (q (w 0x25842a782570eb2 0x25446b1896512da 0x9646b542558fee 0x242a12cc7fd109e) (w 0x25f41e1810d15a2 0x96468b836506d2 0x1cbc33e86b112ba 0x1fdc4a8825704aa)) (q (w 0x25944b689610a9e 0xe4c4a642559ac6 0xe3c4aa425584aa 0x16dc57c425584aa) (w 0x9660af8d1884af 0x25e23fbc54d113d 0xe422f425584aa 0x1b542a0870c91cb))))) (q (q (q (q (w 0x92c2a686409217 0x25362a78c188c83 0x23ba4a8c3e715b5 0x255667488ef9a66) (w 0x23ba4a8c75f12a1 0x138c689495d996e 0x1cde2e9873692c3 0x30f23d6c5c10f59)) (q (w 0x85c55849658022 0x25b63ad872e92d3 0x2a3a4b8c68d18f1 0x89c1e849798432) (w 0x5e610f817887a3 0x53a4bec75d1955 0x2e9a0a5c14b0016 0x1a9c6ab414f89a2))) (q (q (w 0x1a143458a3a951f 0x266404988da9563 0x16ac2da84bc8127 0x17e600c85f895f3) (w 0x2bbe5778b4311e5 0xac2136c26d06d1 0x2b2a147c28f00ca 0x1c6a565c7310bae)) (q (w 0x21044454b2d8c8e 0x272439189d29083 0x2d0e27587549117 0x19525d3c4e911c9) (w 0x292a5f7c3691966 0xe7261ec7210e4e 0xfac3aa439d947e 0x1a7c25543eb8dae)))) (q (q (q (w 0x58c0af8880947f 0x32ae345899c98f3 0x32de00880090299 0x1582413c147104d) (w 0x1c7446d4cbf8b62 0x294c38e8a5a99d3 0x18142ff8a2a94a7 0x24f42fe894a9a27)) (q (w 0x1c744a54d139a26 0x346638e8a389a2f 0x18f2699c7211439 0x178431f4d579b0a) (w 0xf243a04d638a82 0x2bce1138af29ad7 0x35fe02680510b0d 0x2c30a816913e1))) (q (q (w 0x11d453f4d81802e 0x35362298d4c9b0b 0x36262a18537001d 0x134631884d10c59) (w 0x22ba05ec2550179 0x95453d48af84aa 0xa3612a828c94f7 0x1dc23b6c2550ed9)) (q (w 0x9543be477184aa 0x1dd612a87748efb 0x1fba3bcc2550ef1 0x9543f847ef84aa) (w 0x1fae12a87ea8fe3 0x1e123bbc2550eed 0x954165478584aa 0x30ee12a8c3a8597)))))) (q (q (q (q (q (w 0x1eca1eac25507a9 0x9541df47b384aa 0x32b612a8cac877f 0x356a2c8c2550b21) (w 0x147c3d9425584aa 0x34062008d009ab7 0x1df23f6c7ed10c1 0x4540f381e90086)) (q (w 0x7a2430c1250366 0x64c021c1e70086 0x21846c3811704aa 0x12f43f387c710ba) (w 0x18b431884d109fa 0x2a8440987d10d76 0x1a646b941e79036 0x21763548b208fcf))) (q (q (w 0x1eca430c7790fdd 0x2632199ccaf0666 0x315450782690726 0x263a6b9cac91422) (w 0x315450f82690726 0x18b42d48d731442 0x43420f881b1542 0x1d5c37082190ee6)) (q (w 0x1c8c39286050802 0x2a845fe862c98ab 0x285c2a7841f1036 0x8640868c55144e) (w 0x1c7439286050802 0x2ff6200821916da 0xf5262ac12316d9 0x13f40f382bf058a)))) (q (q (q (w 0x18b431884d10b6e 0x2db440d8aa1189a 0x23bc3ab86bb083e 0x8643028bfd18aa) (w 0xdfc33c41e78802 0xb164048475057f 0x2ff650f8269131d 0x2372162c6a30589)) (q (w 0x23026b9ca070a52 0x86420081e70832 0xc40d681d883cf 0x1c1a20cc00b006a) (w 0x1e3a6c3c2fd05e2 0x3e203cc0790eda 0x1de43ba87ef0f86 0x3c00a889881f3))) (q (q (w 0x12f23c7ca330032 0x91421547c38efa 0x155c0b585829b17 0x7640f881da9b1b) (w 0x2d0e2748b4283e3 0x293a6c7c7130e99 0x364e38e8d918e3e 0x3656091811b1235)) (q (w 0x76a6cbc24d0c85 0x6aa6ccc3030602 0x6220d5c1090b46 0x1e0a6bfc1631afe) (w 0x12142c34d9b82ca 0xb541f84d9d93e2 0x120433b4d9f859a 0x17d45da4da18532))))) (q (q (q (q (w 0xc3c37445f58bf6 0x2e618180b88bf7 0x1f0a181c3c3190d 0x4f42bb443b8876) (w 0x200445246e988a6 0x200613482b48f87 0x612643c48119bd 0x1c8c52d4cdf8422)) (q (w 0x6026d2ca491b47 0x153c6944da78246 0x9a41b64da999ba 0x216642c86529b57) (w 0x29226d6c24f0c85 0x6f26d1cda30d3a 0xe3c52941bd8fe2 0x19846a9865e9b5f))) (q (q (w 0x1d8c2a687029aa7 0x1af435f8c431466 0xb441a98a530d82 0x10ca168cdaf05ae) (w 0x1caa16bc03701fe 0x1a745294c239846 0x1afc4f342d185a2 0x153c6a049e78d82)) (q (w 0x36c62a78c6c9b5f 0x1a844f34db38bb6 0xf043f842d185a2 0x1c8c52449e7876e) (w 0x2a9e553841c9493 0x207a519c7631465 0x34a26dac22b00ee 0x8ac2104db799ae)))) (q (q (q (w 0xb461688da49b73 0x6226d2c0770569 0x1caa5cdc5851736 0x17402c489d913a) (w 0x36ee1b1842280b3 0xb4435e86bf0e09 0x1afc6218a4885a3 0xb445198a5b0d82)) (q (w 0x1af6131836c85a3 0x2fea35fcb8306cd 0x368c16846c18246 0x108c58f82b485a3) (w 0x292602b84849467 0x294a52dc1231545 0xb8443042d185a2 0x294e21f8cbe90c3))) (q (q (w 0xefa58fc7771109 0xcbc15a4b838ef2 0x324c296426784ce 0xd740b382069927) (w 0x135c31942078aa6 0x1fd265fc5250932 0xcdc03780670ee2 0x36f61618c3a9b47)) (q (w 0x36fe0aa815b0ef9 0x1dd26a5c22b1a95 0x16d43194dc188d6 0xffc1fd87ee9b87) (w 0x1d842f18c969b8b 0x2f860a18be09b8f 0xd926e4c54d0e11 0x26f43954dcb85be)))))))) (q (q (q (q (q (q (q (w 0x373621f8b68937b 0x148c3d94dcf90f2 0x5626e9c9691ba3 0x8b4661415986ba) (w 0x375e54c8b229bab 0x2ee26ecc1290ee9 0x1cfa5dcc75d0bc6 0xc241484ddb8d92)) (q (w 0xdb2148c2b1056a 0x1b2a6eec2690786 0xf246ed4ddf9ad6 0x1a7c2a384a49bb7) (w 0x378e34f84a49bc3 0x379636786a90e19 0x241a6f3c29f0ced 0x1f5c1484de9870e))) (q (q (w 0xcae19587ea9bd7 0x37b613283c106d9 0x2b0202fc0c500bd 0x16c45da4def8486) (w 0xcc41954df18b82 0x28b42f189208657 0x37ce1de83648663 0x37d61fc83fd0fd5)) (q (w 0x2b0c1da86bd184d 0x178c49246bd8d9e 0x178c6f74df79462 0x351e0188d469bdf) (w 0x28e226cc4d90d95 0x1a5432f4df98eba 0x37f636e82809bf7 0xb6a6fdc6451bf5)))) (q (q (q (w 0xb4420442db85a2 0x2d5e1688b568813 0xf8a1edc2d107b5 0xb445b743e385a2) (w 0x30761688c1c96df 0x3a1eec2d107b9 0xb441a3400f85a2 0x561688014868f)) (q (w 0x194200cc2d10031 0xb44306465185a2 0x1f6e16887da8c1b 0x65259fc2d1167d) (w 0xb440f2419585a2 0x36261688d8883cb 0x229a168c2d10bf1 0x1bb410645f9801e))) (q (q (w 0x21d2106c29d0682 0x544484dff8032 0x17e2700c00f0032 0x1d322fcc019002a) (w 0x29401d4e0389ca 0x381e1e287469c0b 0x37fe00780151bfd 0x38261db83c10fdd)) (q (w 0x382e47c81231355 0x2df4470812711d5 0x383e09188fa9c1b 0x754055819905b5) (w 0x1eca708cb5703b6 0x104416d4e1387fa 0x5400d44118826 0x1d5200dc00f0032))))) (q (q (q (q (w 0x101c16d4e1585f2 0x38662dc892a9c2f 0x10ea70bc40b1c2d 0x4843be443b8882) (w 0x14d431f44418226 0x2e5c16d4e1b8eba 0xb9c1374b978822 0xb9e3ed842a84df)) (q (w 0x38760b6816713d9 0x387e493811d1205 0x2202710c7271121 0x5b44404e238e4a) (w 0x1c9e3938a4e9c4b 0x19d26c1c75b1b05 0x17444c44e278dda 0x14dc2a189889c53))) (q (q (w 0x35e61168d789c57 0x1d74716c54d0c85 0x38c630b89889c5f 0xbd2719c6ef0e11) (w 0x1dd42fa4e358eba 0x198401b8d749c6f 0x16dc5f24d758cc6 0x17442f080189c73)) (q (w 0x223e44781829c77 0x31ea060c0c10305 0x178c6734c7b848e 0x38a62f08e2899cf) (w 0x38f6368844d0ccd 0x12ac2578509090d 0x2cf421c8bca9c7f 0x9dc22a86669797)))) (q (q (q (w 0x65c4f64e418d5e 0x391629d89889c87 0x3302723c7251471 0x2b7c18145ff8bfe) (w 0x2eba660cb2315bf 0x16c43d94e4984c6 0x2c7c3654e4b8b82 0x39362098380963f)) (q (w 0x1c32727c6c10f71 0xa9c20f4e518a7a 0x31866a78c60854f 0x74a6a7cb7710ad) (w 0x1c943934e538336 0x215c3c58a6e9cab 0x273a456c8ad079e 0x177c4c44e578ebe))) (q (q (w 0x1b5c16d4e598b9e 0x397671382da9cb7 0x10441c0871706b6 0x39863ac8c209cbf) (w 0x2b82731c1271255 0x2e32732c269087e 0x21545914b8d84d2 0x16a45474b238ffe)) (q (w 0x1a8c3974e678ac6 0x30062948c009cd3 0x39ae34e86a71475 0x35ba5cec2291739) (w 0x10b421d4e6d8452 0x10ee3758678885b 0x1592737c7310ea1 0x1bac385464d8c9a)))))) (q (q (q (q (q (w 0x33606682da9ce3 0x37f632f8dfd0cc5 0x39ce22a827f0cc5 0x113416885310e19) (w 0x198432f87310fb6 0x1b3c5d182eb0e1e 0x32ae6558a449ceb 0x22a273bc6671481)) (q (w 0xd41424e7995ae 0x39d63548e749cf7 0xb9a6f2c5471bc9 0x544314e7d8812) (w 0xdb273fc019001e 0x1bb460e4bc19782 0xbac3ed47058e0a 0x10ee238843a85d7))) (q (q (w 0x39c25aac44d16a9 0x175c3a84e718a62 0x1c947348a5e9d03 0x3a0e37587aa9cd3) (w 0x39a6734872f1409 0x3a1634e869f1409 0x39a2743c7251489 0x1b9c2814e699d0a)) (q (w 0x66c05a89889d0b 0x39a2744c1d503b6 0x1bac63f4e619cc2 0x1c94730872698ff) (w 0x194e34086529cc3 0xcd455e4e69831a 0x3a363538b329d17 0x3a3e39885d70ea5)))) (q (q (q (w 0x48c748c395120d 0x3a4c7328a449d27 0x3a561e982da9d27 0x353a74bc70f0e66) (w 0x3a4a6a7c563043a 0x39862bd8e610e4a 0x197c3308b4311c9 0x1b3c3ac8ba30e1e)) (q (w 0x10441024ba38d4e 0x2fe47468e609d27 0x1a546224bf99842 0x1c4113880a988b) (w 0x3a3640a841c9cc3 0x3a6636d85eb0e99 0x60a74dc8371b89 0x1dc401406580ca))) (q (q (w 0x90c3214e9d8456 0xe961d283f09d3f 0x2f3a1f8c29d1c99 0x6b25e7c6dd1c2a) (w 0x168c2ad4e158b42 0x2c1420e41098212 0x2d8408483b28ab7 0x13cc05c410986b6)) (q (w 0xece3548e3c8173 0x242a21dc69f0875 0x1d746f745a38eba 0x2d863ae8de49217) (w 0x25f263fc69f18fd 0xe245fc497d96c2 0x1ccc72d4bf98726 0x2d5c6f2c7510eaa))))) (q (q (q (q (w 0x89c03981849bdf 0x396e2f18dee9c7b 0x3082734ce690ff9 0x1c4c1c04bf997f2) (w 0x38c63088e309d43 0x30462088c11172d 0x3a8e29d852f001d 0x5fa5e8cbd10cbd)) (q (w 0x66c1004ea5843a 0x1c4113888e9d4f 0x3aa603084a8911f 0x3332755c0850311) (w 0x1c845fc4ead8eb2 0x1cc463f87aa97f3 0x126c270845e9d5f 0x19146aa8c448937))) (q (q (w 0xf7462e82da9aab 0x64007843698bb 0x1c3c3a84eb1802a 0x3ad673c87b89d67) (w 0xda275bc0770edd 0x3a6a0aac1550f52 0xca43d947a98a3e 0x1b3c6aa8d3a9d37)) (q (w 0x3ab45664d3b8d2a 0x4d42a98ad0959b 0x27161c789c49d73 0x1c2a64bc5e9192d) (w 0xd42bb4ebb8dda 0x3afe22e8c031d7b 0x1a3c3d3c7a70309 0x32460e4ec180ee)))) (q (q (q (w 0x37bc19f842a9d87 0xedc1df4ec587ce 0x2b363908acc9d8f 0x3b26052814303b5) (w 0x3b2e30b80cb0409 0x3b362e785df1429 0x3b3e32286991641 0x1012768c50b01e1)) (q (w 0x17944c442cb8596 0x1f0460544058ba6 0x3b562008b6c9da7 0x17a42e985e50035) (w 0x176c2f1891a8037 0x3b6627084609daf 0x229a76dc35b0701 0x4d45bc4edd826a))) (q (q (w 0x3b7e09a89ec96f3 0xf041b682df0845 0x3b8619a82b485bf 0x132c00a80190861) (w 0x15d2771c45d08ae 0x3c3068019086a 0x37ba772c4cb002a 0x26f2773c25d053a)) (q (w 0x11ac5354ee98456 0x37146dc446b80ce 0x1dc63b88dea94d7 0x11aa032c15b00c9) (w 0x36ec15a446b82b6 0x154426584329b77 0x11e4229844b0aa6 0x12b4257857108e2))))))) (q (q (q (q (q (q (w 0x97421a4deb8d46 0x1c542a986771752 0x15c42bb802d093e 0x33b224fc6a31bd6) (w 0xfec1df4deb844e 0x36ea775c423083e 0x26726ddc81d0fca 0x1e940954eed8726)) (q (w 0x3842095c8ef0eda 0xd6c5fb47a58462 0x3a841c087510e9a 0x384606280ea97ef) (w 0x132c21a84311a81 0x150400a800f0032 0x2b043218d570e6e 0x39f2777c75d0bb6))) (q (q (w 0x1d443aa87330dae 0x3bc62308d409cfb 0xe0258ecb1d06d9 0x2a9c4784ef386ba) (w 0x3bd61da88f0954f 0x38ca42cc26910b1 0x10a660e874b0852 0x11443548d351941)) (q (w 0x15442b74d358d9e 0x2b740c24ef78ba6 0x1a546aa4add80ee 0x8cc73e4d558d9e) (w 0x1f045ce4e7d8bd2 0x236c0398a049df3 0x3bf63c588f09df7 0x1c2277fc00b1589)))) (q (q (q (w 0x15d2780c6d705e6 0x3c00a84350292 0x1b6c77184cb0032 0x3c161848cac9e07) (w 0x46c5e0cbc10309 0x326a784c3c31e0f 0x2f1c24b4c9b8bd2 0x3c2e00c8148978f)) (q (w 0x3c2a777c24d1ddd 0x1cdc2a08ee5001e 0x109456086431aae 0x2b0677785db07ce) (w 0x1c22659ccb306d9 0x1f6c7194eef8a2a 0x5ea1ecc3d9183a 0x14e446a4f0b80e2))) (q (q (w 0x9ac22186549e1b 0x30746f2426b8d1a 0x379629884ac8cab 0x3bc62ed8c6d1de1) (w 0x522787c52f0c71 0x217c0ec4f1181fa 0x8741348f0890bf 0x1b543888ef09e27)) (q (w 0x2b0478acc5f0ea2 0x1bc43844ac18bb6 0x3c0c6888d409e2f 0x10d2688c5db1dc6) (w 0x3a6400a8f038996 0x350475c8be10e22 0x34462ed8ee31a22 0x8121f5c3eb18b9))))) (q (q (q (q (w 0x147c25e4c5d80ae 0xf9c73e4d418a4a 0x18b429285f49cfb 0x14942de86328beb) (w 0x3a6619484208b7b 0x39c2770c0751dc1 0xffc74c4e718d3e 0x3c661a082da9d33)) (q (w 0x36fa3f6c7ed0b91 0x1b46054f1b80da 0xf1c197842280db 0x3c7669b856e878f) (w 0x1d5a17fc2ff05b5 0x1d7c6814f1f8806 0x47c088877c9a07 0x1abc22884a89e43))) (q (q (w 0x3c963578b209e47 0x197a712c1671c49 0x108a793c4e509c2 0x1a0c5044dcb9b96) (w 0x9847924683949e 0x11a45d94f2584b6 0x2ece09e8d3688d3 0x1292794c0310501)) (q (w 0xe02795c4af00a2 0xf0c4c04f2d82da 0x14c429e800e9303 0x3cc608f87789e5f) (w 0x2fb2799c2b9095d 0xa7c7964bed880e 0xb6416a83ea9e5b 0x395e3ac8e569e6b)))) (q (q (q (w 0x3cde19b87770fe5 0x3952106c20d0f49 0x5945574e55959a 0x3cee123863e9e73) (w 0x48c5c2c5b71709 0x3cfe1158ec09e7b 0x5400780191021 0x3d0e7328a3c9e83)) (q (w 0x291a7a2c54f0b01 0x1c745284f478e46 0x26c27a5c3951e93 0x153c5684f439e86) (w 0x46c50989251e9b 0x3927a7c10d0246 0x3b0e20682051d86 0x109636a84250ea9))) (q (q (w 0x16a46fb8beb1425 0x11bc31c81511e8a 0x14d43ae86211506 0x3d4638e8a5897d7) (w 0xe243538f43132d 0x29427a1c3931666 0x284c08e8f431ea2 0x3d2c47f8df70bb6)) (q (w 0x18e4500862114b2 0x3d2c47f820917d6 0x14d43ae8a2314b2 0x476511875d16ce) (w 0x26c25f5c6eb183d 0x18e41c485a91702 0x3d1450985350ec6 0x29543918a4708f6)))))) (q (q (q (q (q (w 0x1c74528838f1396 0x29647a588ff023a 0x1734306411d9446 0x31b4229845908ba) (w 0x3d1466e8b3f1022 0x18364ba854f0f06 0x10fc5c88393132d 0x11d47a34b3f905e)) (q (w 0x119c59fcb3f1402 0x307e35c873d1162 0x26c23b3c2490ecd 0x22c26fbc389078a) (w 0x272c6fb8c8f167e 0x16a42e189250ece 0x1d9e52a8467183e 0x37dc20082130cad))) (q (q (w 0x272a32bca550d72 0x195e32b8b3f871e 0x1d9c2c38171128a 0x5cc4f88f468ecf) (w 0x307e6c689751022 0x13bc272872d0c71 0xdb413186650cc6 0x1e2c1c489b10246)) (q (w 0x272c59e83c5116e 0x116c1c4838f1362 0x2acc69887151e82 0x307c32b894502e2) (w 0x18345098767147a 0x3d2452a86b91b1a 0x288c52c8f4b11fe 0x177c7a0460d823a)))) (q (q (q (w 0x380c7a047678b9e 0x160c69887111567 0x1c442aa8ab2983f 0x280403b8bc69567) (w 0x2acc2c084670942 0x82433e8c1f02a2 0x18f439789970a3a 0x29443ad83930c72)) (q (w 0x47430687671ea2 0x288c52c8f4b11fe 0x39e45478a3c823b 0x10047a78757117a) (w 0xe244e589971362 0x294435d838f0726 0x23fc32b87670e3a 0x185430989451e92))) (q (q (w 0x29647a5811d0be6 0x5cc408411d9446 0xe247a4460d82d6 0x16a410a82ae8caf) (w 0x5c42f98c6d128a 0x16142c0881102a2 0xabe2a78a9118c6 0x1d9e3dc8a991ccd)) (q (w 0x2952408c22b167d 0x158c2d485b7151e 0x20440c287b91532 0x284c0918e65147a) (w 0xe4c4cb8077055e 0x2e12157ca511362 0x28f2559c1230d72 0x1dc73281850ece))))) (q (q (q (q (w 0x48c5008393132e 0x2acc52a89b11426 0x25140b887831426 0x1d9e4d885f30c0a) (w 0x4d421884811e8d 0x153c5648c6d0ade 0x16fc2d48a13124a 0x25d435c8a771aa2)) (q (w 0x1c8c7568a46924b 0x20443b3892514aa 0xabe5288a01055e 0x31b23b3c12302fd) (w 0x5c430685151a7e 0x153c08c8809058a 0x2e247568a548c1b 0xe3c4e5860d1426))) (q (q (w 0x29441578723148e 0x28c432b89b11ea2 0x29647a588ff023a 0x3634243411d9446) (w 0xa426385950992 0x129425785f100a2 0x1c5437e8ca10ade 0x2c841d9866704c2)) (q (w 0x34e2306c4511d9e 0x32842bb87150aa2 0x1bc46c3465788a2 0x204616684bf0a7a) (w 0x361c2a58253063d 0x17c426385950de2 0xa841c089b31022 0x15bc16686d3188e)))) (q (q (q (w 0x441ae80fd01fe 0xd40a48d370502 0x3fe32b84510c1a 0x16643c18c69090d) (w 0x15bc2f884c70b2a 0x10cc2a980fd0202 0x1294257808d00a2 0x195c22886fd0da2)) (q (w 0x160a129cf250ec6 0x14f400c84870b2a 0x3f425584af0a12 0x15bc0a482b90022) (w 0x199c38a82750732 0x94c7208c470cbe 0x94e3b1865708a2 0x199c1ba839501fd))) (q (q (w 0x1d8c32b84510eca 0x16cc09540ff84a6 0x23bc3ba8bb51be2 0x94e3b18a368257) (w 0x16ce2bb8bb30add 0x18c226fc4df0141 0x186c242460d845a 0x69232bc5830b0a)) (q (w 0x7b408283a70386 0x23fe2a38736834b 0x285a492c5cf0185 0x7b4698494591fe) (w 0x25145fc8a2715d2 0x25162e7863d0c72 0x173c3a686fb1665 0x1bec39749758e62))))))))) (q (q (q (q (q (q (q (q (w 0x18e44ba8944932f 0x34c418849458b9e 0x18f44a2872103da 0x2ba418849cb8b9e) (w 0x25164a287211396 0xc444e5c1651a61 0x97416d4a2397f2 0x335c242867507a6)) (q (w 0x1b5c37d86f50b02 0x6840e18eb30eaa 0x18f4263855515d2 0xc420e1c5cf0c72) (w 0x18f412881c317f2 0x15345118925128a 0x20b20e1c5cf0c72 0xe2c24888e91cf2))) (q (q (w 0x1a2421f858108ce 0x23dc47d88eb0aaa 0x2fe431c851d11e6 0x2b1c7068e35124a) (w 0x18f40e182490e62 0x19d2518ca230b9e 0x1d5437d86f506fe 0x36dc69881a51d66)) (q (w 0x18e4263855515d2 0x2f2237ac5cf0c7a 0x27e40398689087e 0x28c437a88d3143e) (w 0x70c56382491c1a 0x8243988e350a9a 0x173c31c851d0c7a 0x70e4928a2317f2)))) (q (q (q (w 0x289a37dc9970c71 0x173c31c86f512ea 0x18e42a381c317f2 0x6943a841c38b9e) (w 0x18f43988ae91a62 0x1c8450541a58b9e 0x70c2e7863911fe 0xe9c0e041a5834a)) (q (w 0x1cc42a88c190b4e 0x1bec3a641c18b9e 0x6943a881c1142e 0x25142e7863d0e62) (w 0x1fa424b41a58386 0x228c3e088330306 0x55c3be41c1914a 0xc420e1c4bd02a6))) (q (q (w 0x1c744c146f58e42 0x97c130871a8df7 0x89c10988c68fd3 0x17602e838091ff) (w 0x692492c3e51851 0x25163b081a58c1e 0x28ac1c7871d144d 0x251672a894512eb)) (q (w 0x285a4cbc38f1841 0x11bc2c04a23939a 0x36cc0a48c189463 0x355c2654a3d8a9e) (w 0x176c1f382491686 0x259c4b18daf147a 0x10c24b1c761002e 0x31c414581951522))))) (q (q (q (q (w 0x153c6d78db31582 0x289a559c9450ec2 0xe3c5598ac18622 0x2b1e3098e1a9567) (w 0x1dc5cf83090569 0x2acc511430984d2 0x265c1c18963071e 0xf947944a23928a)) (q (w 0x1b6c27a8755184e 0xf963b0853b089a 0x285a36dc6131e1d 0x3442559c9cd071e) (w 0x153c6d981f90c26 0x36346874ae9944e 0x36cc68886131e8a 0xc445744b3f8a9e))) (q (q (w 0x1d844a28b3f071e 0xe0c4b18a231566 0x1eaa4b1c997128a 0x1c7446f49978e3a) (w 0x2ace37d897a9447 0x25d2574c5110e11 0x251a4bac96317f2 0x2cfe2068211071e)) (q (w 0x19525c2c7611cb5 0x26d25d9c40b0ec2 0x1b7452083831cf2 0x28c63098a309793) (w 0xe0c3328b651369 0x28c4502843f1482 0x2f243a7870f0e22 0x16a472c8c2b0872)))) (q (q (q (w 0x6143dc8ad71766 0x2cfc1c78b851c3e 0x385c4ba89630ec2 0x2cfe038840b183a) (w 0x178c493821b185d 0x2d9609180710b52 0x2b5c1b383b51585 0x1d840918e791482)) (q (w 0xe3c1c189b516ca 0x1f347504b8592c6 0x18fc10287510a1a 0x251c493861507ce) (w 0x824108821b02a2 0x2e143dc81850302 0xe0c4da812316ca 0x2cfc03889630ec2))) (q (q (w 0x14364ba838f11b6 0x190a59fc1231cc9 0x2514715824f0ec2 0x2d961c7897b0a1a) (w 0x39625c2c123185d 0x93c7158b651692 0x25ec4a287610a1a 0xe2c4cc8975071e)) (q (w 0x228421a450d871e 0x11bc51889e91b1a 0x240a5a4c6130a5e 0x26e2286c38f0a1a) (w 0x215c3c5871d1152 0x276a5b2cb7d0ad2 0x276e0118b650e3a 0x276c5b2c71d1339)))))) (q (q (q (q (q (w 0x2ece38e890693b7 0xe2c4b1838313b6 0x276e2f185a90a1a 0x1c744dc8e651411) (w 0x258c706850d1793 0x2d9428680230706 0xe72011c38b0a1a 0x9244a28ac715b6)) (q (w 0x25d44ed802307ce 0x258c5b28bc90ec2 0x2f261c583830a1a 0x2b1c48081230bf1) (w 0x2f2408681db09e6 0x8c1f38dc70492 0x258c4a289db0706 0x34ec6c9402392ea))) (q (q (w 0xe2c01183830a1a 0x13ce38e89b88047 0x237a4edc8310fb9 0x82c10d894b1d96) (w 0x215c03b87c1030a 0x158c4958a090f56 0x82c4a5421b8e3a 0x5c438e8be51256)) (q (w 0x82c5bb4ac782a2 0x28244a5885700ee 0x2f2638e85631256 0x2d94563821b081a) (w 0x16a42868975128a 0x8c2f18e0d0bbe 0x86e4b1838b0706 0x86c5b2823f1791)))) (q (q (q (w 0x16a42f18e0d1766 0x14341c583830046 0x177c1f2402392c6 0x2a0c2d48be68437) (w 0x383410d89970db6 0xe2c4a287610706 0x14344b1802312ea 0x2df210dc2490412)) (q (w 0x39e452243e58706 0x61438e87b91372 0xe0c5b28a2300e2 0x93c124821b07ca) (w 0x14344b1838b0412 0xf963098b708437 0x1d8410d8b37132e 0x14344ba8023128a))) (q (q (w 0x10c40ca8de08437 0x5400c800f1c02 0x177c2128b368a1b 0x194a212c0230ec2) (w 0x1d3c47e86c5196a 0x239c13484290d3e 0x10a435488fa8853 0x1c441c18e0d11d6)) (q (w 0x28c41f28b490bc6 0x109448086db0a5e 0x8c10d88e711d2 0x1d844b1838b12ea) (w 0x19ea011c38d128a 0x121210dc5810e2a 0x17e2212c509002a 0x10d42c044298a82))))) (q (q (q (q (w 0x10c46d7452f8866 0x285400a80190996 0x32c233dc5431b12 0x15046cb47618c26) (w 0x12b43548464928b 0x25d6618874c92c7 0x187a4cbc0770549 0x16762c385850b3a)) (q (w 0x4840c280210ad1 0x21bc54c88770f82 0x114435786669447 0x5cc0b58430958f) (w 0x2dc61e78a88966f 0x8ac19783c91465 0x2f2638c8cbc9467 0x32ba111c223182d))) (q (q (w 0x5ac0854be5865a 0x1fda5f3c55706ba 0x1dac38647f7847a 0x307e1e181e69833) (w 0x79a613c6970cc5 0x1e8415a4c29878a 0x2d023d0c33500ea 0x89c3ef4c2f8a52)) (q (w 0x32c61e28366991f 0x32d612e82610ced 0x33324b3c96708ea 0x1a9c64a4d0f8ec6) (w 0x34461ca897a992b 0x1b3c6224d3991ce 0x365e38e88809a77 0x259a305c7870c15)))) (q (q (q (w 0x178467f47878d3e 0x36de08b8dd899ff 0x34e26e3c5250f65 0x144c0ff4d398df6) (w 0x21720ffc587063e 0x280a18fc26104b6 0x17cc55b485d952a 0x2ade28484849407)) (q (w 0x1b0c263859f1b51 0x37de38f89ec9bb3 0x1fee130825b0ff5 0x24b2701c6ff1b89) (w 0x97412f840113ea 0x203c1bb425d87ee 0x131c361480f92a6 0x153c16c8da90fd2))) (q (q (w 0x38d673c8d3c925b 0x1b0a720c96712e5 0x1fa416c892d0c1e 0x138c31e492d8a9e) (w 0x2d0c0e486429cb7 0xf141e5880e9ccf 0x96c009825f076a 0x203e2e6863c84bf)) (q (w 0x89c6b74f0f8c1e 0x20962ee88249adf 0x3c960b8840d0701 0x2b92794c1711821) (w 0x4843bc4ae582c2 0x1dc6d34f418226 0x3d0e2ee856e9b4f 0x2c2a551cbd71545))))))) (q (q (q (q (q (q (w 0x2c2e6cc866505f2 0x36b25ebc60f19ad 0x15ca6ccc7690a9a 0x1fc7084dad827a) (w 0x205453887469e8f 0x3d2e3588ce09e93 0x1f7a7a7c5110e0d 0x85c21147df845a)) (q (w 0x150c3d54f51866a 0x16dc5304f538a6e 0x14942dd86329eab 0x3d6623d8bea9eaf) (w 0x33525cacb9514bd 0xd41428f5b8ec6 0x19741424f5d86c2 0x874784465d8072))) (q (q (w 0x15dc2ee892b1e13 0x1cbc1c789d30cba 0x98c03b8f5d0ec6 0xa127aec99d06c2) (w 0x3d2c5044f5f88a2 0x137a7aec9071eba 0x3fc3c88285003a 0x1b1419483a30eee)) (q (w 0x108c1e3841f0e72 0x1cb45db8e07191e 0x26741b08a591376 0x1e2c45b8ad7102a) (w 0x1ffc3c481bf0376 0x8ac1e1826306da 0x24ac08d8f5d1472 0x31f471240ff920e)))) (q (q (q (w 0x17cc11880cb040a 0x8ac2ff862d1296 0x348c6a682848747 0x152c1d18a2b08de) (w 0x108c1fb88df064e 0x20544378d4b191e 0x29843d583c5169e 0x3fc2f485d50bce)) (q (w 0x26741b08bf30456 0x16a47ae8a39120e 0x1e0c28787aa81ff 0x5442ea85e70b0a) (w 0x8ac78481831256 0x1dc3dc8bf30a9e 0xf1e5f98a5e8747 0x298426fc3c5169d))) (q (q (w 0x17fe784892b0bd2 0x16a413183a3078e 0x3fc504899d00ee 0x297c7ae8a39120e) (w 0x2fcc2d485fe8747 0x28244ce807704c6 0xf1e52f890701fe 0x56c3ba85f50c65)) (q (w 0x6140c18c0b0222 0x21bc1c789d30456 0xe8c51583c70f72 0x1dc2d489f314b2) (w 0x241c07f8a09133a 0x3fe52f8f5d1472 0x56e2b78c6d1ebd 0x19743568e7b0aed))))) (q (q (q (q (w 0xf1e01c8ebc8747 0xe8c2fac4511a6d 0x56e1e3828502b6 0x323c19a8289180d) (w 0x7bc0f688df0702 0x7640ed81ad0462 0x274c78483c51256 0x15442b5872f0eca)) (q (w 0x241c4ce87190aa6 0x7b61e28bc0835b 0x4345f981ef8456 0x298478e81ad0ae2) (w 0x282403b8a8f0d4e 0x56c16782f905f6 0x3fc1e382850502 0x241c4ce836104c6))) (q (q (w 0x3fe52f8f5d1472 0x34c20adc5f51941 0xadc3ef41ad8c32 0x3cbc25742b78a52) (w 0x297c1ca80fe8747 0x286c5ca8a5f0726 0x15ae3908a2a81ff 0x22022facbff06d9)) (q (w 0x364c145880901fa 0x17fe2a78d71006a 0x1a3c3228da11339 0x1976504867d0d06) (w 0x2202396c8071b25 0x1a3c32e899d04ee 0xeb41c0465d9412 0xd74154829705b6)))) (q (q (q (w 0x2674139816b07a6 0x1a0c32e868f0c8a 0x17fc33e89831412 0x1f0c07f8a1b0e56) (w 0x43413183751372 0x16542878ee28bff 0x19762a789f10b0a 0x15cc01c8983166d)) (q (w 0x2a3e50d85ff0a9e 0xe4547865d1b25 0x153c4c185730ae2 0x17fe07f85ff1436) (w 0x2a3e03380450305 0x15ca5cac16b1911 0xa145ffc039006a 0x26742a785790002))) (q (q (w 0x241c5ff8c78980f 0x3a5ffc54f180e 0x29b2603c5e70baa 0x17340074a6d88f6) (w 0x2e541e3c3c70bb2 0x153c5ff8a3914da 0x46f44a6d9b26 0x17fc4ce8579050a)) (q (w 0xd401c887297ff 0x160a5ffca1b17fe 0xf1e2a783c70c26 0x1eac440861319b1) (w 0x15cc2ec85cd026e 0x153c1e382850ade 0x31e63968880878f 0xe4142854f026e)))))) (q (q (q (q (q (w 0x29b45ff8a39078e 0x322650d85ff01fe 0x142e68a8305a1 0xe46448571197a) (w 0x29b45ff8a39078e 0x17fc50d854f01fe 0x153c5578d9285a3 0x2cdc01c854f000a)) (q (w 0x3ca1e3c0391306 0x10520fac0ed03ea 0xb3c14b83810716 0x209c0808287059a) (w 0x260c2c284811102 0x364c1e380390a9e 0x286c07f85ff05a2 0x241c0988c7894db))) (q (q (w 0x286c2ff83c70a9e 0x29825ffc0ff0072 0x87c60b86a11a06 0x11842f98a3909c2) (w 0x364c40489f11b02 0xf0c7744c799306 0x31e41c089d307ee 0x4d4080892b052e)) (q (w 0x209c51c88811372 0x277456286150902 0x364c40489f10b0a 0x153c4c18a6d17fe) (w 0x17fc16883c70072 0xe459b8a1b01fe 0x176467243c79306 0x2e5465c87aa904f)))) (q (q (q (w 0x15cc2b780350bca 0x30622f2c54f1dee 0x176427784e305e2 0xe142ca87ab050e) (w 0xd45ca85831972 0x1a842a785730ade 0x364c1c587290bca 0x3fc2ff82d1078e)) (q (w 0x46c1b542879436 0xbc62a988cc85a3 0x3fe07f82870ad5 0xa1e0e987bb03b5) (w 0x8861e582210845 0x34c21b5c26917dd 0x14d463b43c78c1e 0x17fe3228c268bcb))) (q (q (w 0x1eee452878b1961 0x3782466c6191dc5 0x114c6d64a6d88ea 0x2ffe09d892a97df) (w 0x10ca60cc5d50ae1 0x330a613c0350202 0xefc1ac4c77842e 0x149428f88370f66)) (q (w 0x334c25d8633189a 0x1f04538881b10ee 0xd662db87b90f7e 0x2ed45298ddf0e79) (w 0x22242db85250a3e 0x1082529ca711532 0x21dc40e84bb1bea 0x334c1df8a530c66))))) (q (q (q (q (w 0x3502529c5b714e2 0x294c4378633189a 0x30240ab87790efa 0xd642c88c510592) (w 0x26d21acc5b70456 0x1bfc3f74a5389e6 0x1b647284c799d32 0x12fc26385f09913)) (q (w 0x654237800e9963 0x142c27185f8832b 0x265c3184cc38b2a 0x334622b8cd0932f) (w 0x320626185e11901 0x35a66cc1390311 0x1c8c4dc43238646 0x340e2008b1899cb))) (q (q (w 0x340a6a0c723135d 0x92c7164d818796 0x18640ca85849b5b 0x5c42a78c710f06) (w 0x381e2a28a649bbf 0x14ba712c1510181 0x14be4f8816f02d2 0x26ba716c0090291)) (q (w 0x26dc7568ce599ca 0x3af678880049cf7 0x3502214c5350851 0x3c764dc8ee9999a) (w 0x1e0a59cc2131671 0xcfc3784f5d82e2 0x12046314f5f8e06 0x3d861f1842a98c7)))) (q (q (q (w 0x1c327b1c38f1369 0x2e945c84f5f9ebe 0x26b42338475134a 0x1c6c2d286c29723) (w 0x101c76d4f65875e 0xcfc60e82ea9db7 0x3d9e291862a85d7 0x1c6a7b4c35f0215)) (q (w 0x3f408085830b3e 0x1974083871a9ed7 0x3dac2b885730b32 0x37ea083c6450a9e) (w 0x3db6771865d8da2 0x46423a8cc30949 0x3dc600581069edf 0x1dd2191c5190645))) (q (q (w 0x802033c06f00ce 0x2e1a28cc1710466 0x17444d389df1c1a 0xe542d484290b9a) (w 0x26d473d8f63133e 0x6f2214c9ab09e6 0x141c18b8cd31ad6 0x2a040f587570e46)) (q (w 0x21bc43687d314e2 0x1814200862f10ee 0x18be0b88930862f 0x26c46988151062e) (w 0x26e466185a90a3a 0x10a411589b51cf6 0x2e642798f63133e 0x2fc44d443179372)))))))) (q (q (q (q (q (q (q (w 0x26e418b88eb0e4a 0x26a218bccc30b2e 0x17b4661857b1e8a 0x39ec39c84290c42) (w 0x17e428484f3136a 0x1d4218bc4e3062e 0x1c44214c7530de6 0x1d5a2bdc7151906)) (q (w 0x17e22cbc6050802 0x17e23a8c6190c36 0x21b64a981951bca 0x26d2175c75f05d5) (w 0x22c6164b878e3a 0x320e25f8d42985b 0x330e22780b309e9 0x3d626a1c3511b15))) (q (q (w 0x1ec7084d6b8d2a 0x1264020846c9b17 0x8c479440418922 0x180428f862a9bcb) (w 0x20c2398f228c57 0xd443b48dc89e47 0x153c14589a49b93 0x153c02885849e53)) (q (w 0x119c2f98b409eb3 0x26d27b9c5850b06 0x3b72279c4f30fc2 0x3f421949b58286) (w 0x3b767a28cdd0f06 0x61403b83931309 0x8ac31688770f82 0x3dd63948f63133e)))) (q (q (q (w 0x5bc52b8c8308c1 0x201c24080590912 0x153c2b78c6d1e52 0x20247ba89a480b3) (w 0x26d44888f110b7e 0x23ac2a78c6d00b2 0x1d8c4d58e7b09e6 0x17cc0868d411dd2)) (q (w 0x3dd47b789a480b3 0x17cc02c85a90ada 0x1d8c4d584f311d6 0x4346a0869d1dd2) (w 0x5dc200862e80b3 0x1e0c4da815113be 0x39ec086805919ba 0x3ba43b189ab0456))) (q (q (w 0x3d8c4cf84f311d6 0x16bc49840598e52 0x17e42ea89df02e2 0x39ec7a2878308f6) (w 0x267c27988eb0456 0x5de2d487291ec6 0x32e428786eb057d 0x15c40bb85950bf2)) (q (w 0x350434e8059197a 0x153c77487631356 0x5de0d18c3680b3 0x2e1a0d1c60519ed) (w 0x44716405980b2 0x15bc16b85a6857f 0x15b62ea8e5289e7 0x3ba2d3c22919d9))))) (q (q (q (q (w 0xf8c5d645f9818a 0x32a219ec33d068e 0x1644dc434788ba 0x31b476e8ac88c5f) (w 0x147c58049b58a9e 0x295e6eb886e93bf 0x2c062298b371011 0x90c00581391901)) (q (w 0xcc276845e970f 0x14fe29f8f46975b 0xc4261bc68f0e55 0x46c48e4c219842) (w 0x35924d4c9a911ee 0x18446ff4c81844a 0x116405484f499db 0x54c0ab877499ef))) (q (q (w 0xff41fc87769acb 0x172c25a85c69baf 0x171e23c8de6896b 0x1dfa2e5c55915e9) (w 0xc841c0477f86fe 0x120a190c29d1626 0x1444241c0191836 0x155c00886450cee)) (q (w 0x31fc00c4af58ab2 0x1984275845f1627 0x191408483710cc6 0x155c2a987110016) (w 0x2bd433a41098ab2 0x426322810906f6 0xe04288816b0905 0x1cd400886770cea)))) (q (q (q (w 0xd54084871b075a 0x13ac58943718c8a 0xdd46ba86630cc2 0x1cd41b8877f026e) (w 0x1914084871b075e 0x30fc16d410986aa 0x42400b8645053a 0xb6c1ba8d4886e3)) (q (w 0x5c1aa80fd0642 0xdda07ec6450212 0xc8613d86610602 0xdee52f8725144d) (w 0x39721d6c7251439 0x4241b880fd0642 0x3f61aa8645002e 0x34ea084cc2106f5))) (q (q (w 0x365c4f6437184b6 0x120e39089ec875f 0x10c22acc37112fd 0x198c01b8d750b8e) (w 0xd54322827b0642 0xe24084427b81fa 0x198c60184308213 0x5c46f0861e8643)) (q (w 0x202408c84c9098a 0x39cc23a845112ce 0x15e407e86450b8e 0x1c744f646758212) (w 0x259e74183890eff 0x10cc26084c90ce6 0x191407e832104fe 0x1a3c6428c368643)))))) (q (q (q (q (q (w 0xe144254af580ee 0xe24473897b15ea 0x275c23384391a56 0x32d41b8895f0cc6) (w 0xc84006825b05b2 0x4242a7871b01fa 0xc8633a864506aa 0x3a1b8c4811bcd)) (q (w 0x19d6218845b0dd6 0x198c13f84c112cd 0x9ec16d8b250cea 0x19dc3398cb5053a) (w 0xdc419080fd06aa 0x3a5233ac6450212 0x198c22d800f164a 0xd5413d843304fe))) (q (q (w 0x19141b8832101fa 0x3f6084867508f6 0x3412d87fb19c5 0xc8433a847501fa) (w 0x1a54322810906e2 0x2ce41098c0481fb 0x9ee771865e8213 0x2f242b785e7057d)) (q (w 0x175415f427f8e32 0xc862a885730ade 0xa462187150ae5 0x12ac2a586f9012e) (w 0x88233ac69f094a 0x10c451f4221866a 0x134c3d947fb8866 0x108c20f87470616)))) (q (q (q (w 0x1d823a3c4bb19a6 0x46c6be4761849e 0x37ec5d38d3a9097 0x1aa433048e78d9e) (w 0x986130825b0d9e 0x3cea4b3c71f12e5 0x16b46ad49d78a9a 0x28fe268862d0c62)) (q (w 0x2622589c3c71b11 0x80a5d3c5cd0bb2 0x1bec6884c058332 0x30862ed8ecc9837) (w 0x309a61fc6151eb9 0xd7c0bb4c2784b6 0x321611e8eca82ef 0x2faa63dc5e318f5))) (q (q (w 0x15545eb4beb8d2a 0x32d63af8e7497af 0x39f232ac75f0ca9 0x1a242b34ce38ebe) (w 0x19ee29b867a8acf 0x1bd2234c68708d1 0x103428c472d8e5a 0x6f635d81bc8a33)) (q (w 0xf6235dc2311821 0x1c3c75743d98ebe 0x132e265850c9823 0xcf21b5c68106d5) (w 0xcd4730433d848a 0x223e19a888e8a1b 0x3b120aac11102a9 0x1a2c71a4d118ebe))))) (q (q (q (q (w 0xb1e1638be49a57 0xada5cdccb91735 0xb1c19942b7845a 0xcce091879c858f) (w 0x2afa3a3ccc70e8d 0x48c4db479d826a 0xbe40ed4abf920a 0x2fb25f2cd47050e)) (q (w 0x68639a83e30342 0x67a32ec44d0cb9 0x10e4754419f86ba 0x2bb65768b6e998f) (w 0x132a28dc5350a35 0x29b46b58d85089a 0x10d46b44b6f8cd2 0x16343a04d478866))) (q (q (w 0x35262928dc28b1b 0x317a29fc0ad0a7d 0x4d46834c5f8eba 0x185472d889e9a0f) (w 0x208e2a68822913f 0x178c3218b730cf5 0x91c717467b848e 0x1c745274d5b8bc6)) (q (w 0x18ea6baca4b1ad3 0x288229bc5370c26 0x25847334d7d9caa 0x26d456486131c02) (w 0x6942f189731b5e 0x16024b0cd7d0eb6 0x184c36d8639084a 0x1d5438886d51c02)))) (q (q (q (w 0x178c0e484259b06 0x1b6e3ad8d7d034a 0x190c6ab85411c01 0x1d6c0d285e30db6) (w 0x4144b246db9afa 0x185431b8a7d03a6 0x360c67e8d289b07 0x139c29d874d0e22)) (q (w 0x1d6c0d285e309ca 0x9a474544e7897e 0x100435989951cd6 0x8d40918943149e) (w 0x3a7c32188fd0412 0x1cbc6ad88d90bc6 0xf9c4e483b50eb6 0x258450883ed135e))) (q (q (w 0x179630985e48a77 0x178c29d84e71c02 0x1b6c6be875b034a 0x178c3ad81a5084a) (w 0x278a212cd751afa 0x2d5c65244e78c26 0x1b6e1178ea68a77 0x2982308c611101d)) (q (w 0xe4c4cd480f8e46 0x2006346880092c3 0x22e24f1c08b19b1 0x290a45cc4a509d2) (w 0xe2473d4ca5967e 0x24144b08a07167e 0x11a266cca43072a 0x28a421c8b691786))))))) (q (q (q (q (q (q (w 0x24a42ee8ac90aee 0xe2452689b70236 0xe5448289611a1e 0x336450c8a43140e) (w 0x150c6764469821a 0x190c31e8d571292 0x82410988dd0bba 0x3c4c405850d1252)) (q (w 0x1dc1c489b704d2 0x290c3468395120a 0x28645558a0712c2 0x190a234c46919b2) (w 0x24a4123854d0bba 0x26dc19a8f1311ba 0x1dc129838908d2 0xe544828961140e))) (q (q (w 0x336450c8aab1486 0x94c66a44698c42 0x94c4dd862108d2 0x173462d44698c42) (w 0xcd440f480b8aa2 0x2aae79784a6936f 0x6125b4c7150b09 0x17046494bc39546)) (q (w 0x1dc5e14cd58b62 0x299e03b8a669787 0x33660bf8f1b0309 0x22dc40e839f1371) (w 0x33b67b1899f19a6 0xf243648f490845 0x18bc4d346c9865e 0x1d0444e88b099fb)))) (q (q (q (w 0x213623c884c913b 0x3232351c6a318ad 0x16446fa4c578456 0x355e2db8cfc9a53) (w 0x15da6adc7631e39 0xd2c78c4d7588b2 0x2dae11a8b6a9afb 0x356c4d58d571cf5)) (q (w 0xc5c3518ba49aaf 0x2cc4d781f1188e 0x10e401e88a70e46 0x314c2b0810d1e82) (w 0x1fbc2c889310ea2 0x1f0454c8e990fd6 0xeec43b886f103a 0x18b436282ed076a))) (q (q (w 0x23ac1158d5114e6 0x26c46408911072a 0x267c6ad89ab1342 0x26146ab87291ec6) (w 0x269c54885f30726 0x2ce73d89b900b2 0x1b2c3248b911a81 0x22144988751099a)) (q (w 0x3a643f587770b22 0x20743e0882f0776 0x21dc4388a7305da 0x23ac11587c51aa2) (w 0x356c4d589a11362 0x355c3948f63133e 0x2cc2f98393130a 0x39ec4dc8059134e))))) (q (q (q (q (w 0x33244534059872a 0x155c6168477032a 0x254c2c185871a62 0x2ce02c86b102ca) (w 0x21b20f8c47519c9 0x155459b802d089e 0x254c0f885810b0e 0x21a41d942ed80b2)) (q (w 0x17fc6a043178a7a 0x1c408489308b03 0x232c0a88171066a 0x12bc436854b1a62) (w 0x229c18b85810056 0x26144dc8d8d13d2 0x3d8c4cf82ed00b2 0x2cc47583930e52))) (q (q (w 0x21dc0a88ef88213 0x65462b88cb1a62 0x12ac28e853d0a96 0x1644c28953095e) (w 0x267c73d8cfd05da 0x26ac1c987291ec6 0xbb605988eb1ab6 0x1f1418bcc791371)) (q (w 0x1f043d6881b10ee 0x26c40c187b90f7e 0x355c11586c91342 0x3d8c4cf8e7b19fa) (w 0x16063948d5b1356 0x16040a881f10b0d 0x4244d682ed00c2 0x26146ab8e7b19da)))) (q (q (q (w 0x23ac115839300b2 0x267c6ad89ab0166 0x2ce35887291ec6 0x4262c384671725) (w 0x2e9408481510b25 0x1dc31789a70213 0x1ca47b1899f0456 0x1641c989851aae)) (q (w 0x356c4d580b3134a 0x7c658886a7135a 0x197c5f284ef0bd9 0xbb638a85550cc6) (w 0x8ac6ab81091359 0x16431789a700ee 0x26ac3948f63133e 0x2cc4d28b111ab6))) (q (q (w 0xc5a084c393130a 0x1f146a48cd30976 0x215440e886f116a 0x8ac6ab88571532) (w 0x267c4d8862f134e 0x39ec6ad89ab1342 0x261405989a51622 0xc5e3948f630726)) (q (w 0x192c0738687135d 0x232c20885290702 0xbb4331823104fa 0x4345be84391a6e) (w 0x119c18b85630ac2 0x160c2c387190e2a 0xd64498810902e2 0x8ac03b862f134e)))))) (q (q (q (q (q (w 0x2cc4d281f11622 0x355c1c9898500b2 0x1ce44d089b112a6 0x267c73d8d5b1356) (w 0x2c8202cc7291ec6 0x2ce38a8d370056 0xf24197883f1bb5 0x26e402c8b988213)) (q (w 0x11ac3118bc680b3 0x7c66df877d00ce 0x294a13ec0ab181d 0x184c6b0405980b2) (w 0x55c22042ed88f6 0x2ed403381850306 0x35244ef8c51097a 0x4e47554317989a))) (q (q (w 0x11ae3a3863286b3 0x107c18581e30595 0x78e66984bb0846 0xb9a165c215062d) (w 0x152c60942e78ebe 0xa2476d431786a2 0x12ee19387db0566 0x2b9a277c5131491)) (q (w 0x2aa41b345818eba 0x1622c8c1270786 0x71c53243e187c2 0x17b606482310406) (w 0x216a2ffc75d15d5 0x18641ce462f82da 0x3a1c50f464b8c36 0xde62ea83788ea3)))) (q (q (q (w 0x192e056864b0ea1 0x2bc41af81cf1661 0xe7416d885b0e6a 0x25bc06580c9018a) (w 0x192c05280ad0156 0x8140cb862e839f 0x29411881cf0406 0xc4c0de41cf8c96)) (q (w 0x2ac20881ce8407 0x98c18241cf92de 0x103e20783e286bf 0x18be2a286d509e9) (w 0x12aa325cf6d0f29 0x17646ba47359602 0x1dde0b188068ea3 0x1623beca570c65))) (q (q (w 0x1ab4397483f8712 0x21a60a18a848d5b 0x27fa12bc12304ad 0x39a4168486d8e46) (w 0x48c71c48a78d8a 0x232e3918a20916b 0xb421cbc39700b1 0x11cc252485d90ba)) (q (w 0x80428b81fc88e7 0xe0e1c1805891d7 0x2282488c69f1b25 0x364c498c69f08ea) (w 0x1c7c49149538a8e 0x267e38f88fc930b 0x322219cc7210671 0x254c37a49a18692))))) (q (q (q (q (w 0x11c62388de092a7 0x12923e1c1230f85 0x5cc0b58b370866 0x6421884a4934b) (w 0x26941e38195002a 0x1c7c72049a79692 0x26ae2bc8547134e 0x5ac54883c70329)) (q (w 0x2f5c5418014935b 0x1c7c44849af82e6 0x269c4d6869f1363 0x30a4d3c9af0a8e) (w 0x1a7c4b349af8c1e 0x254c37a89a71356 0x15e43c38966934f 0x1f6c36c8f1692cf))) (q (q (w 0x12fc2038e170816 0x10c402783809357 0x29b40d88a910e32 0x385c6c98475155e) (w 0x151c3b489111342 0x5ac260491192ce 0x1bd44b3891102e6 0x244626e8953134e)) (q (w 0xec42ba8eff10bd 0x7660ec87110b4a 0x134c29588410d95 0x322434f89aa8763) (w 0x14c477744d38a7a 0x6542c4452b8c3e 0x1cc4295837d0dea 0x134c206874f0e22)))) (q (q (q (w 0x385c36b84070fb6 0x48c2b1437d8ebe 0x24441be44079532 0x102c37d8c1d09ba) (w 0x2cbc03888d686fb 0x276c5b283270976 0x216447d440b8246 0x102e193840b11d2)) (q (w 0x102e205871d1955 0x2634507868b10b1 0x19e4144837f0816 0x71421583270dee) (w 0xe2c65a85ef1a86 0x16a41c6869f0ebe 0x1b5436284750b36 0x377c08281a6838b))) (q (q (w 0x4162cd88090bd2 0x1d7c08281c50e9d 0x69e4d48d2a820b 0x2fb432a81050621) (w 0x14cc16d4105959a 0x3042082c75f020a 0x41474b89a10e3a 0xe0c4888d930d3e)) (q (w 0x41626e875f06fa 0x7cc029854b01a5 0x1c5c192870b0702 0xf4c376829d1ce2) (w 0x69c50f40538d3e 0x364a069c361131e 0xb5419f82e700a6 0xdf43af84dd020a)))))))))) (q (q (q (w 0x11d456680d280a7 0x1bb414e8679071a 0xf9c26e8d930d3e 0x34e1c18053183a) (w 0xd840698d551b25 0x1bec1c580530706 0x34e02d820480a7 0x31e43d9851f1d39)) (q (w 0x29ba082c22b1d32 0x312408281a7876e 0x206c43b8ded1a92 0x1ee43df87c115ae) (w 0x1dc1158123030a 0x3a647048eea820b 0x2f7405d8430838b 0x156434b86450b8e))) (q (q (w 0x1c941b88a288177 0x9ec2ea8d070c52 0x3c2408289291432 0x29544f786eb00ee) (w 0x2ec503826314c2 0x1bcc32f86610072 0x1a5c3228c43199e 0xe4c4cd80fd00b2)) (q (w 0x2d3205dc395120a 0x2384103862906e2 0x2cac2db85bf11ea 0x1644838c2911c6) (w 0x1914330826301fa 0x20b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8412530502476195242009),(1,7637744768021773295756),(2,8412674679794329354372),(3,76170591758968490734878868),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,1139532216055480348),(17,16980385985),(18,128450877253388956818538501),(19,66497856775238581711192197),(23,66800826099900788803485832),(32,6653437518339196800118881595760708),(33,86441664369572614550798343),(41,139101173915720),(44,1474612),(46,896320791397974151),(47,59847953106111429574983815),(50,10330568516987066195975),(51,14647043593583743614985),(54,10330415394599735599109),(60,178283314408939000453610389508),(72,7416311777694326096017),(73,9150490359409638965264),(81,74961333834901890245099640),(89,4706086068968265568331064403099785),(92,130302598054029),(93,76171514154727761689452609),(94,389300641935207681905832873525591345864708),(95,37782658488106155097006109),(96,257515709381282286892631638024),(97,1153045214564942025),(102,6862963503626974257287),(105,67102725648525156399825031),(106,4503205020737253030085446568378502),(112,8781690634858913194150),(114,9445602264933595340945),(115,1121523314164293729),(116,53198639737299335484866695),(124,1753254225954763819422961832527388271059811970501207703556),(126,15504023733),(127,11073994836),(130,39216931966680581859921069475126321176),(131,571997517233660919837176782980),(132,4612140917726900461600),(135,1040449725315408017),(140,1040453574143418569),(142,876630),(149,20771337599837721755763337266649415684),(150,99135754568056224505602065),(165,954862087519273109),(167,229253879308365),(170,3209972179399069605907),(172,7748348669620493910163),(173,574473397090807682966138028164),(187,968376734893375635),(188,436900846605934617),(190,10330856742414945779720),(197,8560329699926614810760),(198,3481957),(202,8043748802220925706402),(207,986374640124461203),(208,8080543201828881580189),(209,12987079838376688607257),(210,1153060607929049303),(211,11363577191111498047513),(213,116010960257179),(214,120410952949910),(216,1040449725382860936),(218,269902968788186869195566759980),(219,99135754491495030974652441),(220,1117012568382709880),(222,4095636594410358423596),(224,62644372528673860516952405679890702344),(225,2150158270771006118226982751887364),(226,1000352270494106844472881258528),(230,1139548160517742812),(231,8412431456273702166628),(236,2799066147986894791331911815439690567355891852),(241,517282369395550988209216889593359155593239),(242,76473265944715673285705885),(243,4685909879624235917343),(246,309504656821430825442531770376),(247,309514328670786163637647212552),(248,37364062443766697590314098054029955729333051080708),(250,67405289081771194986889352),(252,9150584977888807780472),(255,549710363109187388973622886534),(257,4095636594410358407207),(259,117108659953811),(262,626467483461782226927344582801),(269,8781690632659889864870),(272,11806479192864413949969),(273,4612122919271846354961),(297,1157563659410440288),(298,15089819494550180372486),(299,4612122914324513988633),(300,1040449724912705683),(302,968363538605678655),(303,959356339216719933),(304,139103590490275),(307,89464348029149190027550728),(309,1603336997580382213),(310,1387164214124249093),(311,10773348932546904498180),(317,71335183677961896652873934),(318,7674624745370176069774),(319,64382863942353719494115463),(320,810742502202318980),(321,1026915284316102788),(322,1026919682362613892),(323,5111711971772587458231506138464396),(325,118211594494087),(326,2150190453584585897409895756611588),(327,89464348038143194538647559),(328,732949363142068955020605325318),(336,1035923583082487942),(338,1589788262325731336),(339,19647332235236435579535368),(340,137454121820307),(343,532374669825094139331352469529),(347,29319845655362830996938769),(351,810733705035423879),(352,62870636594536924620898437),(353,1531274456545304595),(354,9187550532426694041801),(355,17614096561584327188257083269163991089),(356,10330559509787811454981),(357,7140101458947501073167453675315225),(360,11363757328497979400217),(363,7342691439533838475398),(365,102266259734690),(367,96725429056282854917668884),(368,1711436584655921197),(371,76471679389625042964070560),(373,1139536612759576738),(374,1040455223410811033),(376,117111143178387),(378,1153060609606852828),(379,176477790969924),(383,851282595832676493),(385,1387155418836803613),(388,732891939054826197901163962393),(395,7416460400330923974791),(396,106114751381520),(399,125908377215139),(400,8080633278769633886343),(401,131402243891334),(405,14610298719827592028177),(408,9335079443514820132892),(409,1878047778421514265),(412,15436791929),(414,544751954487240799467821211788),(419,8449599695888791535749),(427,1135025313731870844),(428,5903665252851260727429),(431,8707709976289488240677),(437,3800484180133484503060),(440,1044962122311327879),(444,66196547783641049131622548),(445,16644751480),(449,1581108),(459,16711688244),(462,1026940575633997924),(463,11806488233050628382752),(464,1134993975838253151),(465,8560271145434071761029),(466,7084410015749225414812),(470,123159664648288),(471,136349240836228),(472,32946918298147842523758608),(473,125907840344228),(476,299484210213223333887750577621363996172296),(479,14905446628855839596585),(483,123709756727446),(488,2398355975300804935697),(489,127558852821167),(490,519972560299795235629690440237428496515116),(492,76473265890690621108625570),(493,851279847053607069),(494,1139514621721690274),(496,139101174472756),(497,869298643609600157),(498,9445746393866841956512),(501,9445872497403442348194),(504,1040429382202810518),(505,1135012671898681519),(506,1135011022027219100),(514,9335169515514951745656),(515,1878051627853062169),(516,869299742987010207),(519,7121303503895436451997),(520,105014904504479),(524,544759510679549850211432243333),(530,1139537164662710374),(532,1139548160719028412),(534,262470492295739760873408970758),(535,66525352976425),(536,887298196832829572),(537,896305396087570564),(538,950348591616016516),(539,124804368744580),(541,127007486189734),(544,15089819494548301324294),(548,11806479192865621934111),(559,954875284611965060),(560,1026932878649892996),(561,1026937276696404100),(562,1026937276964839556),(564,138555177050236),(565,4237620758465098451033610514185888561751359520),(566,12027736550504854511622),(568,1040455222873891012),(569,8560226112736668975239),(574,8191322758109539254407),(577,1116972980930379863),(578,1035941177416278150),(579,1035945575865442438),(589,954878033323925636),(591,75264155657681749908463764),(601,981902380337037398),(602,12839492374438441811996),(603,1860056472475123774),(606,15053020595190753755202),(608,923326993851793540),(610,932334193106534532),(612,986377388634980484),(613,68010121102126211715899494),(616,1585320401457225760),(620,1639370194458026028),(622,13422764104),(623,1878069770264780853),(627,1153045214430683343),(631,126457260597391),(632,3394583752918306299924),(633,41542878107970445532528149560772698246),(639,15301664868),(641,38387453479834795660148768),(642,9335169515514481582200),(646,31434469571377318393446417),(652,8191322748760469250202),(653,8781663611061588770958),(663,8523395679379462021252),(667,8302025743298712567953),(669,76473782525628771802038429),(671,61964864567030738534408327),(685,2398355985748044677140),(691,99136381775375726545518600),(693,14362329209),(694,66196547657539709675143308),(701,626467786099326739774585774268),(704,9335124485567065891024),(710,1711436584253612092),(712,25692072022792769380810781),(713,27808430103891370167156744),(715,14093884489946423107615),(718,8265109732204750291094),(721,1139538264174731440),(723,10330613570575056158737),(727,38388006895682649101434911),(729,574473397349116151990498689177),(734,12986944719391476154397),(739,1044962122311213191),(741,1017935026518900883),(754,1121520017039089871),(758,549708248595942827329437540497),(762,93095147369108899786825764),(764,62870636594538024132509831),(765,1648378493358686257),(767,1139534415682732237),(773,2150173131189928875084353894891550),(774,12986944728737795022865),(776,9445746396066267529375),(782,89464237222577360865640473),(788,108312969494662),(789,12987079838376689000521),(791,9335043405928150999180),(800,1153045214564393105),(803,15436906723),(805,69823915673432424395046976),(806,12544258903614410760212),(807,136354877923448),(808,68916815457832183499653268),(809,13134568225872583925796),(810,1139531664957227170),(811,69521167673658756234920070),(814,127008962617545),(821,10330505466592283009044),(823,990909029500035205),(824,68725181423645),(826,349851650101857587602992896449732175511649),(829,77380587521265688409940052),(833,1035937873914699881),(849,9187518998432739565764),(854,140754200338633),(859,9150634525732254580777),(861,67101729398243836627697809),(862,762648444787333532176175505428),(863,414377898989232148),(864,1878047777884643353),(865,138555311210682),(868,37782658519626953905217568),(869,1639370194458083372),(870,1639378441399271468),(877,67103463518287554891948182),(879,1135037413527748780),(884,990909029500002437),(888,131407076245678),(890,1753209),(893,1335417),(895,122408425186410819356295234),(896,21542936680),(898,5192923327529889717900547305373858),(915,15436070999),(918,115458788352121),(922,574474001627558521317977505928),(923,1153060607526346952),(929,117660630114368),(931,517282369375186869726752533728843304239136),(936,1013427027905249413),(944,9445746393866841890961),(947,10330559516384881221654),(950,1751936540138848260),(951,30527332484806378459922440),(952,49183545467200383874201322732220628996),(953,2398355985748044578848),(954,1787965337157812228),(955,1040449725516685447),(956,1823994134176776196),(957,3318039),(958,29319845709414272392757277),(959,1116972980930379903),(960,117661972291668),(961,122060220833942),(962,1769972931565568044),(963,127007083225174),(964,3514653),(965,3547445),(966,2555846082063747991168796903096350),(967,1008926177124515936),(969,5030552625516973389041000359534712),(970,981897982156210240),(971,3350797),(972,119688342092277903713206338),(973,8560329695525748785224),(974,8117526771866264641683),(975,3481873),(976,2109551357672841624852033526038545),(977,3547409),(978,626464157218677831915835392145),(979,4464580457792821952520),(980,172881056634397474819545756685757867089964),(981,119860593524862),(982,1878069770868924493),(983,1589840494832894014),(984,1139547608681193629),(985,262470492037476332793191841836),(986,3350807),(989,1697925783357923348),(991,3514649),(992,3547417),(993,1697903792319922201),(994,12987070831177568526368),(995,3350811),(996,3416349),(997,27807507699133690547486740),(998,113260906021007),(999,3547421),(1000,3383583),(1001,3547423),(1002,3252517),(1004,3136252754899148898312),(1005,106115355779234),(1007,11806353092076122742801),(1008,16711360564),(1010,3547433),(1011,1071983720276877513),(1012,16778936483),(1013,1783483730447679532),(1014,2515281262251981731506388558430236),(1015,1819512527466643500),(1016,1842030525603495980),(1019,1153045214094680209),(1020,8302025743298779676831),(1021,69822882403525879189782660),(1024,89464237222577361335427080),(1025,29319919473846178935898120),(1026,70126220933327874010955926),(1027,1040449725516660871),(1028,1040449725718405270),(1029,1031448024424554697),(1030,3088713),(1031,16912449639),(1032,8560325190828959309989),(1038,3547457),(1039,257511175503540295367743766536),(1040,990910129816895557),(1041,8301823051074750234764),(1042,1013428127954018461),(1043,1153045213960839328),(1044,1044947826981871749),(1047,3449161),(1048,229254349103124),(1049,3514697),(1051,14942340130748496445506),(1052,12885893184),(1053,8302025743298712887456),(1054,3252585),(1055,2039860),(1057,1040453574143320214),(1058,968389382498754719),(1060,3318109),(1061,10330415388002196004872),(1062,8560329696077853892743),(1063,3481897),(1064,70126110207819738898301060),(1066,3514709),(1069,1026900988382969956),(1070,4612122896730717134873),(1072,517249969057446105599272303691146228449284),(1073,900800198816596040),(1075,954843394345042004),(1076,959382182841000069),(1077,864771401797632064),(1078,126457260007496),(1081,118211795779732),(1082,1134987379439861884),(1084,3416421),(1085,3449189),(1086,8707854109071897624645),(1088,80273342496894),(1091,963850593599782998),(1093,15436611648),(1095,2398355975300804952081),(1096,1035908187637710950),(1098,1044945627757289607),(1099,684627416702812184),(1100,1008886589873487968),(1102,563016480854868028),(1103,9445746393866707402911),(1104,1044949476249747589),(1107,4807240592208833571637136569114649),(1108,1387164214124421140),(1109,113260906135695),(1110,562996686222499865),(1111,2150128559605231334346751075393563),(1114,37782510914142568894898198),(1116,70126110248358183530209478),(1117,107598382910851808959569961),(1124,169335864131637),(1125,126458199531606),(1126,69219231389185426411004063),(1138,954875284611965093),(1139,9335092958719869878472),(1141,7637807818416556556438),(1143,548888),(1144,1387164214594281513),(1151,711647910324084761),(1152,981897982155882520),(1157,1139534414273028249),(1158,1040455222470844551),(1160,123708011126856),(1162,4464580475937112850464),(1163,1026930674324283433),(1170,1153060607593291949),(1174,76170813151423672354406563),(1176,1040449725382860933),(1177,923348437818286213),(1179,711649014467035166),(1186,9445746396615486742681),(1190,1139534415213011092),(1192,139101979811997),(1194,186922681524277),(1196,1031441426616492168),(1197,1031448024021803144),(1198,1477236208014221353),(1200,138555176222760),(1201,524949448326798111737784631428),(1202,1035946125218201747),(1204,1441187618040832017),(1206,139104932921569),(1208,99135643833552435346219033),(1210,77380587570808036982833302),(1211,1878056573977665577),(1212,4685968444011913281567),(1214,76473118393301974413525168),(1216,11806208975238309601309),(1218,126454307168284),(1220,1117012568181407864),(1227,240188780329932554224498057238),(1231,126454038732824),(1233,1878060425221546020),(1234,70125630574459421524680836),(1238,8302003219252859125907),(1239,9445746396616426447049),(1240,1035908187637710969),(1241,105565935476894),(1242,999920077985456290),(1243,257511175503508768520681955336),(1245,17181909193),(1246,4464580475937247166496),(1249,1044962122512515238),(1250,136904230830144),(1253,122060489285785),(1254,14228070484),(1259,9445746397716004708497),(1262,1026930674659958889),(1263,12986944720490987782175),(1265,7416311779893550694533),(1267,15089914069593136472110),(1268,122060220735623),(1270,1116972980930379896),(1272,8523395679379461947524),(1274,968378385436033183),(1281,118211593625671),(1290,981901280825409620),(1297,13023815693936053395461),(1298,66498484090639526938181777),(1304,1013428127752904905),(1305,2535558721303479567159450793091080),(1310,626465669888815059372287918226),(1311,479138343962291102634094280808997119688736),(1323,1589824000480419869),(1325,12544240880419003080729),(1329,5132068674705623946038599567777845),(1330,7674633752569565028492),(1331,240188780772654411993527296020),(1332,6383316631413488566420),(1333,8194885799887723414043628885344281),(1335,1387155418501259289),(1336,3416445),(1337,4612122919274463854624),(1338,4612172460519766851664),(1339,4612172460519766851616),(1340,1071984270166614182),(1341,314470321470415540720478142508),(1342,544759509646406076895413289100),(1343,123709756727494),(1344,3383679),(1345,1013428127551529110),(1347,959382182841196677),(1348,1387141674135953433),(1349,1387144422915022873),(1350,119858781192347),(1351,10330505465492771381255),(1352,14430027923),(1353,38387453493361538668937248),(1354,3121461),(1355,871608923411475773052359835680),(1356,3416405),(1357,240188176051521727687804821529),(1358,1139538264443338948),(1359,8707894651363880632489),(1360,3514721),(1361,1265567026333163540),(1362,1445708813008764960),(1363,30527775301255134706008105),(1365,8043685748527271575685),(1366,229251731456020),(1367,1040449725517078678),(1368,1035953266741813289),(1369,2031779),(1370,990909030104408265),(1371,1035942826683719814),(1372,7933005284632488460420),(1373,1445688469291827220),(1374,160950945671151468505186172948),(1375,9297969744653746610197),(1376,16644751446),(1377,1153060608197492924),(1378,1067478469435760772),(1379,8707894644217054830756),(1380,120960709206164),(1381,1153060607526084765),(1383,7674638256168252850309),(1384,1139527817807241364),(1385,1117010915222388856),(1386,1044947826982305928),(1387,3416373),(1388,1153060607593390268),(1389,1153060606586618013),(1390,22065110055969149971275796),(1391,1535774206540029981),(1392,382843355278901268),(1393,968389382095757447),(1394,1013428126947205273),(1396,9445795929614452318384),(1398,77380550686333686760734917),(1399,900803498021822473),(1401,11806208974138261053457),(1402,4464440867097980248089),(1403,209460992057364),(1404,123314344747336099095494722),(1405,563003283292266521),(1406,169882935853116),(1407,4612100382582011887636),(1408,8523364153085176357026),(1409,959379434061930644),(1410,176475643224084),(1411,53174312712632994286043690602081034300),(1412,3449113),(1413,567044850418962585529831628948),(1414,138555311251631),(1415,102762421323924269040902169),(1416,16710533144),(1417,8302003221998215504005),(1418,136903425425432),(1419,711652310518341665),(1420,4612100385331395133472),(1421,2629913),(1422,1337602078234935316),(1423,32947139744644019507281964),(1424,8560320698775009566884),(1425,1391665616876118045),(1426,1017933926738911410),(1427,1044947826982289544),(1428,1044952225297277064),(1430,1126026365982359730),(1431,89464348029142593159110694),(1433,16980582632),(1434,66498779337604652276875317),(1435,968382232652865668),(1436,11806488200064138469401),(1437,11806488217657465503775),(1438,1711436585125814325),(1439,3726625148993387438105),(1440,257520848090832965900962103304),(1441,1153060606586691772),(1442,16912449657),(1443,138555311210687),(1444,8560302678328783478946),(1445,3449129),(1447,229256563753020),(1448,4612122918174146920480),(1449,1139531116677685405),(1450,9335097462319832735945),(1451,1139514621251829917),(1452,13134550210372281212969),(1453,229254349103172),(1454,12986944728737324933137),(1455,1121465031054565400),(1456,1139536614907257008),(1457,124259512541371),(1458,11275280424),(1459,1153045214095073440),(1460,124808999780502),(1461,9445746390018416697501),(1462,2398355985748044546068),(1463,1040457423105220809),(1464,1387177408263856153),(1465,9445746396066401747101),(1466,1035937873579024425),(1467,1950076232515354632),(1468,66498779238544706425299091),(1469,1531279404817883209),(1471,574473397570256365454703108116),(1472,4612100396326712680473),(1473,2150098845719447346883892655210500),(1474,3394583744670089814024),(1475,8301958157964865118341),(1476,4612122914324849532953),(1477,563000535318700052),(1478,3726656680787848798228),(1479,136903559659584),(1482,118207634505854),(1483,549697972062271710891632468118),(1485,569517405582612531626422485140),(1486,10330613552982870114321),(1487,89464237222577360865640456),(1488,62870636653085369849487502),(1489,9335174023512558469308),(1491,9150598491986426708088),(1492,1044962122310688903),(1493,475423382946137693177195593753),(1494,116561655931021),(1495,1387155418031357977),(1496,1013428127752511641),(1497,10201538584),(1498,14610298737421724516418),(1499,141303955308668),(1500,9335065910730000933012),(1501,1261083214357930004),(1502,1139538264443338916),(1503,30528513130475239671799816),(1504,18135842811238431282331656),(1505,30528513220547232219209748),(1506,3481929),(1507,257515709381291294091886379016),(1508,117111747141780),(1509,940904556003774102237438550069),(1510,29319845686869884097691656),(1511,77380587552798587014054061),(1512,102767402575407293557022740),(1513,959382182505652377),(1514,864776896871931929),(1515,123709756727431),(1516,1044961021390258340),(1517,9445777926760882086064),(1518,16913186940),(1519,1445673074249875476),(1520,1031445275242373253),(1521,127008962560166),(1523,118207835963539),(1524,154487558414356),(1525,127008962633926),(1527,959382182840967301),(1528,122060220809369),(1529,16711139392),(1530,136903559995456),(1531,5192923322692710515261400750981270),(1532,16979255381),(1533,229252201357332),(1534,8412679160296561352741),(1535,959350843269693468),(1536,99135754568056224505733137),(1537,8560320698775009263749),(1538,67102393593621030745907342),(1539,995412629462950021),(1540,10330505466592283009046),(1541,10330415389651463372805),(1542,7046949003121733664788),(1546,1265562078530797588),(1547,4612122919271846379549),(1548,986405430476644500),(1549,1335449),(1550,1139516821281816738),(1551,4685909879623765975069),(1552,1139534415615606868),(1553,4464580475937247068192),(1554,1130533264211607716),(1555,896314743211597958),(1556,4686035998006323879967),(1557,27808430103891370167140360),(1558,7785431311701242953865),(1559,257520848090801439051752808456),(1560,138003139313814),(1561,12986944727639021322271),(1562,69521167673658758919274630),(1563,206716306792489),(1564,968373436358566035),(1565,25994340227052891329839108),(1566,16644882519),(1567,123709488275615),(1568,6493974569610265034833),(1569,9187550532977523703905),(1570,129757876101284),(1572,12987079838376621940768),(1573,106115690905630),(1574,12986944727088862855199),(1575,118211795796118),(1576,10330559504839942021139),(1577,3579091739247865233428),(1578,25692072022796618007052313),(1580,120960709206212),(1581,1031445275242807497),(1582,67102725648525156399890567),(1583,1139540463198052540),(1584,5192871331630129752722565481676976),(1585,127008023158919),(1586,1531276106215890964),(1587,141295700901952),(1588,1126026915805282482),(1589,2213847997219260776468),(1590,120960574963845),(1591,8449631216137508806790),(1592,1139528917520589001),(1593,9150589481488032718968),(1594,76473708644076886600966264),(1595,11806208975237504294929),(1597,1139534415682314385),(1598,62871559003799854209179781),(1599,127008761307337),(1600,563003286044024861),(1601,123160269267102),(1602,8301967182756440096913),(1603,8523395679382683246727),(1605,1013428127148531847),(1606,12987070831176964505632),(1607,11806208974137992618001),(1608,138553901154425),(1609,262472305868950137102397882384),(1610,75264081897717705106325636),(1611,9445872506201683009693),(1612,968387732626989206),(1613,9445872513898264404125),(1614,74961555258889419034435704),(1615,9150553421901131186296),(1616,1031441426750709908),(1617,8560329705424642711685),(1618,623990693146725068796143673369),(1619,118211594469535),(1620,990910129817288852),(1622,32038895664264827462058000),(1623,262470492148165809933201719312),(1624,1135030266232430748),(1625,1607818055877165076),(1626,9335083936125573103778),(1627,954862087519248519),(1628,118211594543254),(1629,9445795942808457445521),(1630,117112082899092),(1631,871608923411475771952847912968),(1632,436895897461628957),(1633,71334740861516989435453573),(1634,999917328870719647),(1635,8560226109437931724809),(1637,13134545706772720951337),(1638,17181909223),(1639,140754200355045),(1640,1031448024021835924),(1642,2535563672762438451610998977085456),(1643,122060220809351),(1644,1012719580152844817852717539348),(1645,999917328669073543),(1646,122060220833927),(1647,10330316306611035054088),(1648,16712007905),(1649,9335011874131408052381),(1651,9445872500154972758173),(1652,136349106561040),(1653,1139541011276013700),(1655,1139527817807241369),(1656,1139528917520195737),(1657,1044948926493917320),(1658,8560257636834548449415),(1659,71334740884036637108084869),(1660,1153060606586363965),(1661,8560329692229227577479),(1663,8302034745000006516893),(1664,11806488200064943775769),(1665,38388006873149807557607455),(1666,8449599694788474871961),(1667,120960574529683),(1668,999917328669024391),(1669,1013428127551135879),(1670,1031441426146336915),(1671,16711999713),(1672,76472675527316920062967965),(1673,117658348167263),(1674,8781695141207319584934),(1675,10604191774),(1676,15033376864),(1677,16980582601),(1678,990910129816969369),(1679,62871706577752443885592712),(1680,7563957791726800871560),(1681,1031442526463713481),(1682,11806353092076257116189),(1683,64987400661665223802036359),(1684,381133864946563473257242248670869387993113),(1686,1031445275377049801),(1687,97867676172351),(1688,122060489285782),(1689,123159664599136),(1690,1139536614101950612),(1691,70126147096801536703266948),(1692,1335320),(1693,139103724937380),(1694,27918278760),(1695,1008928926910234782),(1697,9445602264933595324561),(1698,1139548160517439581),(1699,7932829618957179732100),(1700,12986944723789791436832),(1701,96718677692073663508422681),(1702,7859249834636969386117),(1703,27808430090378922017587208),(1704,4612172460519766794272),(1705,71335183677961894102401192),(1706,9335092958717722132648),(1708,1139540462862344349),(1710,981889732597473426),(1711,4503234731599910820776388678795406),(1712,122060220711065),(1713,9445746397714998100125),(1714,14647012049144898576388),(1715,38386973855492673059938324),(1716,15436030054),(1717,127008962699471),(1718,1040457422434017446),(1719,10330469437794794242065),(1720,1031442526463664276),(1721,9298059812248247607377),(1722,990909029768396933),(1723,1531292599292960788),(1724,12986944727637813633041),(1725,999917328870719511),(1726,102266460979345),(1727,8191322730618124664967),(1728,38388006873149805678551069),(1730,1040455223679312073),(1731,1071984268623061157),(1733,62870046294220767264604295),(1734,14899929235),(1735,1153060608667254963),(1736,15436071033),(1737,1884281),(1738,954848886466486293),(1739,80273342496889),(1740,123709823656081),(1741,122060220833945),(1742,549710364806472495737670254724),(1743,864795044384989340),(1744,8560329705974398263431),(1745,12130544221903226470881691335905116169),(1746,89464347903039054343864345),(1747,84627943648308485461057558),(1748,8486502191235465855176),(1749,11363649245956354154516),(1750,1153045214430175377),(1751,1139534415213011140),(1752,120960709206149),(1753,1139534415213011077),(1754,2109610781212689651809977171755033),(1755,14647097636781151133702),(1756,11806353092076257017881),(1757,8782540869556344792471200375939080),(1758,56494056015493839417948360825565659140),(1760,119989097659022580941733892),(1762,14905541226988472623148),(1763,17614238560735380225243086713983975468),(1764,1071986468787331217),(1765,96725429056286703745343520),(1766,13134536690777708732457),(1767,15385039467770274029609),(1768,17614238560735380151424580822902341649),(1769,3568263527607189246879915393821370851401130001),(1770,11806353092076256960529),(1771,14352044306644888551455),(1772,76171587937192766292426938),(1774,93091014645392451370721300),(1777,1040445876622377156),(1778,67103315863271821324558481),(1780,12147736600),(1781,10330505479785952755729),(1783,9445872497402972487837),(1784,119688268305299409180672066),(1785,1387177408666705956),(1786,14610298723676822274079),(1787,1116972980930379879),(1788,141304223744096),(1789,129757876101316),(1790,626467786025566774630070681732),(1793,2576128492272046993798201755557932),(1794,59243416400319521383055493),(1795,7563953288127307718796),(1796,14905446628856040955950),(1797,8264952076524132671509),(1798,810733705034899477),(1799,8412399899736201928725),(1800,62870046294216368882516103),(1801,17614096554156082120668585983861948447),(1802,1004404982089474194),(1803,106115691282594),(1804,702630817612669013),(1805,9335065933273747808416),(1806,1116980128896811128),(1807,9150287705672744869909),(1808,1035908187637710935),(1809,80273342496855),(1810,373889326887302675329947213832),(1811,1044962122311000230),(1812,9150598491985956544632),(1813,9150598490336890331256),(1815,1139534415548121233),(1816,9150598493085333971064),(1817,9445795929614452129967),(1819,2150175607069896720337864199553028),(1821,1013431426018943123),(1822,10330505479785952739345),(1823,70126184003803232857030790),(1825,74959267587872811111186552),(1826,74961702832839809687953528),(1827,15033172055),(1828,1387199400644091929),(1829,2535563671855448907461402672087084),(1830,801736952080752790),(1831,1265558228562255897),(1832,9445795942808457650352),(1834,2072663),(1835,141304223694912),(1836,9335169517714511872120),(1839,70126220708120952191574166),(1841,702630816807034901),(1842,3726625148993387438100),(1845,136904834859108),(1846,10330613552982870097937),(1847,1153060607593504956),(1849,8560320698774204096645),(1851,74962108724252676436459620),(1852,1878056573507805204),(1855,981897982156275784),(1856,9445872513898667016349),(1858,314465182650125865319953457184),(1860,41210530509533317509903960959219826808),(1862,1873533183275270192),(1863,1139540462795194525),(1864,16711139352),(1865,67101729398244386517729422),(1867,9335183032362355490978),(1868,11806488200064071442464),(1869,17614096554156082120668583234478899241),(1870,240188780329932567419241570324),(1871,9445746396615687774361),(1872,138001461330070),(1873,1013429776953188485),(1874,10330469431197724491796),(1878,16980582631),(1880,124809201172684),(1881,1153060608063275196),(1882,1265567024185417748),(1883,30528070408617470642561044),(1884,139102516387987),(1885,9445777927860393476271),(1886,4624916815565301466788300848291972),(1887,8560320698775479427205),(1888,4464440851152645595156),(1889,5192923323297210192445077604974737),(1891,122105418783588687511167017),(1892,66498779238544706290983045),(1895,1040457422299799716),(1896,67405252188283597323616392),(1897,15975119076206586167301),(1898,38385793119739175386734612),(1899,1139534415614607388),(1900,1026935627428962436),(1902,8191322759755786788996),(1903,74961259836229473207877752),(1904,89464347903048400192700433),(1905,1031444175731146949),(1906,564567156877952006079993413780),(1907,9445872503453373489309),(1910,16711139368),(1912,76472970819349935096955080),(1913,104464745939091),(1914,1387212595857367081),(1915,139102919499972),(1917,9150485859658302169097),(1918,1950114168015593513),(1920,9445872507300859060397),(1921,65894242622850078675615876),(1922,32038895664264827327799312),(1923,18135842811238431550808072),(1924,2398315440155648008200),(1925,84626320150167019860426769),(1926,1008921229388414992),(1927,9445746396066402181280),(1928,6641530511650326749316),(1929,30527775260712291088408584),(1930,633901773084934054531940548796),(1935,14093884489946221633567),(1936,15089733919008555704326),(1937,69218862422775455957721223),(1938,968380034703474847),(1939,1044961022799651021),(1941,1044949476249731207),(1942,1040435979473903751),(1943,119860794826885),(1944,122406174444903459155230726),(1945,8560226109437798326437),(1946,1153060607593242805),(1947,32038674262801896899411984),(1948,1040449725517078681),(1950,4612172460519162552345),(1951,36573585040491341865492500),(1953,1013427028241186973),(1957,16711950537),(1958,1139528917520195732),(1959,8707908152267560771760),(1960,11806208974137992667153),(1961,1013429776952729726),(1962,1134976381840236629),(1963,12987070831176427577376),(1964,968391027940466823),(1965,16711983329),(1967,77379960363500629437038785),(1968,633883637795466583818462560413),(1970,1135031365005623451),(1971,12986944728738600443921),(1972,7748474768760792842387),(1973,8338914727846705537171),(1974,8523427206229543993549),(1976,69823915677937124003561619),(1977,4361238044940164596073191516143624)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755261 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17542b8810d1781 0x154403b8f09123a 0x263c228827b13f2 0x8ac33082631416) (w 0xb562cf86c283e7 0xd742ab8c690b06 0x7cc1b88b370c52 0x4145c480ff0e4a)) (q (w 0x354c12d8039059e 0x333c379865f0cc2 0x2ec1e28393072a 0x310c07e80590dd6) (w 0x241205dc6970c8a 0x3ab405d4105872a 0xe4c6aa8ba28177 0x155c63441f381fa))) (q (q (w 0x19141b8862906ba 0x1b0c3a1825b8d2e 0xe422f82cf0986 0x1bcc32f86611aa6) (w 0x274c34b8c43199e 0xe3c0f980fd0c8a 0xdc4083862883e7 0x198422e8725171e)) (q (w 0x192c66786f30cbe 0x255c4e986eb03e6 0x1a5c3228c430726 0x1612083c38f0176) (w 0x11d42aa81f386fe 0x19743ca87431ada 0xe3c37589d3020e 0x2ec34b86451886)))) (q (q (q (w 0x41e3ad81a48177 0x28da188c45b001d 0x391c50e432588d2 0xdf654a8b3c867f) (w 0x96c59b82d513e1 0x1b4c32f86610072 0x96e3228697059e 0x1b441ad8b250f1d)) (q (w 0x35ac12d8d5305b6 0x191434b83d301fa 0xeb4687896b1d5a 0xe4c05d8d0f1472) (w 0x96e5ef8db88177 0x47c0888dc103e1 0xb3e13489a283e3 0x20d216ac5430c85))) (q (q (w 0x1d41168c011b76 0x102e0b78806875b 0x156a1e4c3c90fe1 0x2c4c31d442b8802) (w 0x339a22dc61502e2 0x2cfc4df44698c2a 0x336225dc9c71382 0x147c5da84bd03e2)) (q (w 0x18b431884d10b5a 0x19465f8c0b1c6e 0x21542db8b7a80cb 0x21bc03241f18ffe) (w 0x1dc4bb87b9105a 0x19613481550d1a 0x127a0aac3c512ed 0x18b431885a90a3a))))) (q (q (q (q (w 0x246459f8920893f 0x265c5018bc689a7 0x14ae03b8f7302a2 0x14ce3028aa51675) (w 0x24622a1c00100b1 0xfec5534559983e 0x228444c455b876e 0x323c46a88950a96)) (q (w 0xf141b68ad7102a 0x346c23a83251522 0x1a7459f812313f6 0xe5447c459f84d2) (w 0xa404d459f8b3e 0x2be057854503ea 0x1e0c403878f0ca2 0x5c40d6810f1cbe))) (q (q (w 0x235449f83270512 0x323c6808da50562 0x1dc4bb88150fba 0x9a44b584890d1a) (w 0xe5447c854f0546 0x1cbc12983c51472 0x28b42cf8a0d1666 0x1a8a0fac69d0176)) (q (w 0x27ec58082c50df2 0x167c506872f03ea 0x2ec516896b0d3a 0x48c55d8c8e83eb) (w 0x27140fa833e84a7 0x7d41c9899083eb 0x12ec47641f5907e 0x17842e8800e858b)))) (q (q (q (w 0x12ee20087a0867f 0x167e5048b3f120d 0x7d22d2c725110d 0x1b1458341f59a1e) (w 0x22dc3a08b3d0b52 0x151c56b878b102a 0x84c76a45d1878a 0x31b42ca8f2e8bdf)) (q (w 0x1814533464b9142 0x28fc65f86fe8d2f 0x8ac51981c51d32 0x39c0f946f380ee) (w 0x30a449d41f383ea 0x17ac50a46f79436 0x8ac5df47118bae 0xf144bb87b88e9f))) (q (q (w 0x21065478770900f 0x216603b868d173e 0x31b20f8c1f111e1 0x11ec33c485f980e) (w 0x4d400248d58dd6 0x3c1a46bc85f10d6 0x244e4898bd5079e 0xb1446b8c6317e9)) (q (w 0x9a448981750912 0xe2402c80bb138e 0x1d943ac89d100ee 0x2fd246bc1f5199a) (w 0xe2402c82c50a9e 0x5d42448ccd0eca 0x7cc46a42c58176 0xb1446b8725171e)))))) (q (q (q (q (q (w 0xe4c4c342c58d3a 0xb166668765058a 0x21ac227c44f0d45 0xdc463f87950df2) (w 0x1a7438a85551886 0x2a44666876503ea 0x7cc33c46a388ea 0xa2c43588a10df2)) (q (w 0x1a7423a8a910d46 0x301a351cccd0eca 0x21a4337871518fe 0x26fc35187428f2b) (w 0xb166668765058a 0x1d94162839511d9 0x2e242a142c5999a 0x1641e281f08d47))) (q (q (w 0x2eaa0f8c1f50712 0x1d940f888e90712 0x7d42db82c5199a 0x264c35188fa83e3) (w 0xe541c981f10e87 0x7c605d81f5058a 0x7c447986a31315 0x7d405d83950726)) (q (w 0x1be467b41f1858a 0x29e446785a910c6 0xe04647874106ba 0x1e2c1fb8815116e) (w 0x4341b68b6d15ae 0x6b473f86510db2 0x9a449c81711cbe 0x262c3cd8c29078a)))) (q (q (q (w 0xe4c0f98c6300b2 0x27dc115854f0712 0x23cc4fe89f912be 0x33340fa869d0176) (w 0x21623cdc1f1058a 0x1ee43ee882d12ba 0x206437948d784d2 0x1f8c42788331542)) (q (w 0x37cc5ac880710b2 0x47c46b8ad710f2 0x1a341348bc10222 0x1bce1e280770456) (w 0x3a745b685ad0f51 0xb74266810d14e6 0x397c1ce86510be6 0x7cc0d68cb90b06))) (q (q (w 0x283c4a0854f02e2 0xf1437989e112de 0x19a400080591852 0x7c408e869d0176) (w 0xe760fa82c50456 0x243c10381430865 0x161432885f31902 0x24bc0b881ad0f06)) (q (w 0x318c02c88d51852 0x26342a7838903e6 0x1a7405d839d129e 0xe760f882c503ea) (w 0x1944461834b015d 0x397c3ef87831202 0x238c40a8171035a 0x2c4446a8c2912ee))))) (q (q (q (q (w 0x318c2a78b5f03e6 0x34e447d88e9162a 0x7d434e80bb073a 0x2be3cd81f1058a) (w 0x23dc4c786f30a85 0x2ec33480af143e 0x1e6c08e82c503ea 0x21d2057c393072a)) (q (w 0x235442f8005026a 0x28642a781f318c6 0x1647898b3f1252 0x290c34e800100ee) (w 0x28a41ca89050176 0x7d46668759140e 0x33343ac80af12c2 0x23da000c725058a))) (q (q (w 0x2e2439280af872a 0x22da0f8cbdd0f02 0x1d0c3a088e91dfa 0x2ec1e285b71712) (w 0xb141ca857903ea 0x6c42a588dc83e7 0x266c3a7806100e2 0x2ec0f98a43020a)) (q (w 0xe4c666875903ea 0xb141c480590002 0x1be42278434820b 0x186c6218371142a) (w 0x2abc0d685870e2a 0x2864614893b02e2 0x11d43c38a91020a 0x7d434e81f10af2)))) (q (q (q (w 0x41628ccd0eb2 0x19d2082c38900b2 0x11d463187871602 0xe5466681f50af2) (w 0xcd455341f18726 0xfdc23c889511a6 0x221c2e387171e5a 0x217448e82070f2a)) (q (w 0x2ff461483c5127a 0x28a450f80af131e 0x33343ac81f50176 0xe4c1c48059058a) (w 0x408281f10d3a 0x269455740018e4a 0x1c545d48880815f 0x7c45578a9110a2))) (q (q (w 0x2e5434e80bb08ea 0x1a8c77641058002 0x274c5db81f50176 0x15e466687650002) (w 0x1dc13481ec83e3 0x144ce8059021a 0x286c2a783930712 0x2edc0828a0903e2)) (q (w 0x274c11580bb148a 0x7d466687650002 0x5440738ef2820b 0x5fc256888107ee) (w 0x1ee42a5884d1a96 0x1c40aa88df102a 0x28241348bc100c2 0x274c11583c500ca))))))) (q (q (q (q (q (q (w 0x2edc1c9899d0eca 0x1a741c4805914b2 0x7d44f981051456 0x466680bb148a) (w 0x344c0ac888081cf 0x10ec24f829f06fe 0x17544bb87ab10de 0x29140fa8571197a)) (q (w 0xf141c9899d0176 0x274c5db838900b2 0x55666687650002 0x1c542a985c71101) (w 0x43408d892b02aa 0xf140328a0901ce 0xe4c4ce838900b2 0x2ec5228bb70d3a))) (q (q (w 0x274c1158a5913e6 0x41451581f50eca 0x18b2032cccd0002 0x21bc45b817f03c6) (w 0x25dc3c588150f72 0xf142df811b05a2 0x235a073c2690456 0x60c5e0897701ee)) (q (w 0x1e545048077100e 0x267413480e71256 0x286c0328393003a 0x7d4334822b1712) (w 0xf1452c80bb148a 0x274c5db838900b2 0x3a4466687650002 0xc0436f40018002)))) (q (q (q (w 0xd6403d843480cb 0x217c00240bb8312 0x3c6038d7481cf 0x4160b08c9881ef) (w 0x362a0aac5511831 0x86429941e3846e 0x7c675188a083db 0xb520f9c00f1e05)) (q (w 0x540f941f5848e 0xa7e40e8db8846f 0x2a4a162c7af0c59 0xe2628f82d58dce) (w 0x1e0a1cec3b716d9 0x1d8c2e8443b8be6 0xf141be8364889f 0x48c3dc8e3c86fb))) (q (q (w 0x127e57b873e88f3 0x127a299c3271001 0x287a24fc11b079e 0x28222e3c9410c2a) (w 0x2dc233ac9ff0e46 0xeca34ec3cf15fa 0x1a8e29e844d1e66 0x436fc7231391)) (q (w 0x7d62f081f48de7 0x1cc42e984f30ae1 0x1be66be8ace89e7 0x13c609383cf09e1) (w 0x44ca87231339 0x1d0e771856e8e7f 0x347a3a7c54f1461 0x1e723c0c24506a2))))) (q (q (q (q (w 0x2d944cc47958bce 0x11bc082473f8e7e 0x1e6e34f8d14820b 0x3b923cec46f1a4d) (w 0x32a41a384590ada 0x15b61188c07014a 0x16ca3a3c58d0e8d 0x209402c45b388a2)) (q (w 0x5160a280588f53 0x137a2ffc5410bfd 0x4f43a844df8b6e 0x1eae3af89248ea3) (w 0x1ebe10e811b05bd 0x201e0568a6516ad 0x1621f4c3e900b1 0x4fc02c427984f2))) (q (q (w 0xdde1bb8058827f 0x1620a4c3610291 0xd840a641418282 0x4ce0998058829b) (w 0x16209bc13700b1 0x51c02c437386e6 0xdd61ba8058828f 0x1621c2c38500b1)) (q (w 0xd5402c4387870e 0xdbe1b7805886ab 0xe6a13ac27500b1 0xd84140439b86c2) (w 0xa161b082848503 0x1621f6c3ed00b1 0x2f4c02c43db87b6 0xf761ee8058904b)))) (q (q (q (w 0x1621fac36107e9 0x1ec402c484d9872 0x214654380588f63 0xfca42ccd0500b1) (w 0xd8469b43f386c2 0x217e565805890bb 0x52a43cc361196d 0xd846cf414b86c2)) (q (w 0x22866f48058912b 0x382a469cbb900b1 0xd8470648d786c2 0x23b61b08dfc91d3) (w 0x2fda480ce7300b1 0xd841d2490f86c2 0x244e79a8058874b 0x32521f5c3eb00b1))) (q (q (w 0xd84157492586c2 0x24be1b08f10855f 0xa1a49ec3611479 0xbc402c428786c2) (w 0x253e1b08ebc85e3 0x2afa02cc0fd00b1 0xd8413f40fd86c2 0xc861b0832084ff)) (q (w 0x2ca15fc361057d 0xd840ad40b386c2 0xd861b085b282b7 0x2842010c0210ac9) (w 0x38122d9ca170002 0x9941b649538272 0x5b40b3888684cb 0x212e039884a82db)))))) (q (q (q (q (q (w 0x199a4aec20b1d81 0x257e368870d09c2 0x190a4b0c249124d 0xf947148b731c8a) (w 0x1d0e2a7874287cb 0xf22335c66b1409 0xf844e743c98776 0x259e3098ba687c3)) (q (w 0x2ad24b5c66f1dbd 0x17bc481496f8a9e 0x26b24c3ca5f128e 0x225a4b7c01712de) (w 0x1dfa4c5cd391a8e 0xa2c6d888811e96 0x132a4b7c96f0a9e 0x3d2c3a78ba70e3e))) (q (q (w 0x132e4b785cd0bb2 0x17362e785df0329 0x36ba3a7c2351ac5 0x132c62f8db319d6) (w 0x5e6302817892df 0x26365b38e590c85 0x108454b8c4d1d35 0x86440a882d10de)) (q (w 0x1b44354865e931f 0x58c0c44991889a 0x4bc26049938102 0x1bfc51f49958272) (w 0x28840008ac09333 0x1aa41d1499b8e46 0x232e00088ca8747 0x266c515499d944e)))) (q (q (q (w 0x26864ce8a2a9337 0x25624d1c13b1941 0x2566686831f185a 0xd824d2c4e30be1) (w 0x14c411b43618d52 0x15444ac89a789c6 0xf3c5fd49a99a1a 0xd864d483609357)) (q (w 0x12ac2728509046d 0x1c5422886af153e 0x343418f8c2d0aa2 0x21621b0c36112b2) (w 0x15444ac8361134e 0x1a6467d43619a1a 0x129404084328d33 0x2544924859895e))) (q (q (w 0x10cc4f684370956 0x11444128d0d063e 0x2566354836117de 0x11dc1ca8c3d1341) (w 0x256404086990956 0xce24acc4510d52 0x20434c84ab08ee 0x1a6622889590d52)) (q (w 0x12ac2f8809511d9 0x1a6421984c9086e 0x1aa442c84e30a8e 0x20944d18c5b17de) (w 0x114418f8d0d06c2 0x3ac4367827a812b 0x2bec47b427b8be2 0x88a1b0c91d1452))))) (q (q (q (q (w 0x297449388db0bfa 0x152c37e89bb14be 0x88c15c8ac68447 0x88c1c98a348447) (w 0x191419c85471342 0x24bc08085870e36 0x32840148149012e 0x15442ca85d30b32)) (q (w 0x151c2a5853104f6 0x114425584a509c6 0x31a2111c6a9012a 0x15442cc8ca1184e) (w 0x121c767865d0be2 0x2bec4cf44e39962 0x3bdc13d4699812a 0x348c354845118e2))) (q (q (w 0x261434c8c91104b 0xce234cc62108ea 0x1a641b086cf1bf6 0x88c04a84510e42) (w 0x1a662ed8d3286c3 0xd8434c84e30445 0x12cc238833889c7 0x1764390880b08a2)) (q (w 0x2cc650447189c6 0x2ce228808d0052 0x132c23a871f145d 0xd86111836108e2) (w 0x240c52e849f124d 0x199c36286fd0e5e 0x11440148035095e 0x3b746b886a9012a)))) (q (q (q (w 0xa0201acd71063e 0xecc35488110d46 0x26941d984af0056 0x209401a85950be2) (w 0x1aa422884cb08ea 0xdea01ac3610446 0x1c0a1b0c03506c2 0x3d2c65886cf0eb2)) (q (w 0x38fc24384a30a22 0x88c01a83610002 0x17c201ac6a908a2 0x1c54041899112b6) (w 0xc846508d3502b6 0x114401a8009057e 0x52201ac6a9012a 0x15dc38a85531d7e))) (q (q (w 0x25422880350ade 0x33cc00a40358d52 0x217421a89910106 0x2f8468387150aa2) (w 0x1aa4228831f0ade 0x14c4791415b806a 0x154c11b885d086a 0x88e3548451063e)) (q (w 0xc8600a853108e5 0x25a1b0c9b113d9 0x1294590854b0572 0x4d421984370956) (w 0x25418f82231942 0x56c2f385d50642 0x25622886a9006a 0x175404a80b30745)))))))) (q (q (q (q (q (q (q (w 0x1aa4228803502b6 0xc8448084c4806b 0x32840aa8715046e 0x1aa418f81451606) (w 0x256228803505e2 0x12942b7854704f5 0x10cc26084c5086a 0xd417886a9063e)) (q (w 0x3caa04ac09508a2 0x214204bc3210a7a 0x252059c9010e2a 0xd40598451012e) (w 0xdd433340958d52 0xd43548ca1012f 0x51604a855108a2 0x28d452f85fd14e9))) (q (q (w 0x1b1419c89a114ba 0x16a477b880b028a 0x335c3228f2b0a3a 0xc7c35480b30992) (w 0xd42b7859505e2 0x51604a855108a2 0x51439786fd012d 0xc7c05984c91e56)) (q (w 0x2542a88ca105e2 0x25e22886a9006a 0x25c590836f0e35 0x1544650856f0b32) (w 0x1aa42288035012a 0x16e02d805c806b 0x2cf202ec5290c19 0x2561e2842305ca)))) (q (q (q (w 0x11f204bc5e71449 0x203409640b382de 0x29bc1f6412d8e56 0x48c71e4145876a) (w 0x2940a081da82ab 0x56e0918bd08283 0x88e53f8bd70909 0x652061c75d0185)) (q (w 0x88a11bc4a109ea 0x1622111c001098e 0x226a0b5c55702d6 0xf143a3427b9062) (w 0x4a413642e589f6 0x126427c856684db 0x1d741f6875485e3 0xce62ef8ad88643))) (q (q (w 0x3c521b7c60f1311 0x368439f43a38bb6 0x712228c67d0d1a 0x15b2238c06d0ef2) (w 0xa6c72644738286 0x1c74481429b82e6 0xe1439f447d920e 0x1a7c2a58d86890f)) (q (w 0x127e03a89b68933 0x128650d8bf91455 0x215445b8bcb0ac9 0x48c1b387ff0f16) (w 0x11c61d44a3878a 0x1f9414784708957 0x1cfa259c81d0f82 0x48c63544e38726))))) (q (q (q (q (w 0x1a4024849489f3 0x229440e846a8093 0x228c550889b14e2 0x14463008f6688d7) (w 0x1e7229ecd191469 0x1c7451a455192c6 0x13ac27284a68aa7 0xd361a6873e89cb)) (q (w 0x2dd213ac2750e7d 0x1fea2b6c91717c6 0x58c4f645778f0e 0x2c5450b459582be) (w 0x17c6359873e8b33 0x1c9a1ccc3990e7d 0x17844a245fd8002 0x40af89648c1b))) (q (q (w 0x17d62fa874082bf 0x1a661348b1d1001 0x15da351cab9189d 0x1e6a2bbc57904b2) (w 0x18643c747278dda 0x13cc0ca47478c36 0x13ce23b854f18e2 0x108c1fd832f0fe1)) (q (w 0x1e7674c89e7083e 0x81410080c51c85 0xd261a483048ff7 0x2c5c49f821311f1) (w 0x20363918a2e9017 0x2eca412c71d1255 0x214668b8213070e 0x240a42cc04f1c21)))) (q (q (q (w 0x240a42ec9470426 0x2092476c927043a 0xe1c41f88ed043a 0x20fc5d988ec843b) (w 0x11f210ec21d070e 0xc1223ec387107e 0x1b5c19048258696 0x7cc2c143218bc6)) (q (w 0x322c5418cff035a 0xcfc0a041f38c2a 0x3cc00180c50136 0x15341a583e904fa) (w 0x7cc30a8de50156 0x237a0f9c171109a 0x82455981f319d2 0x8741c2883f070e))) (q (q (w 0x5020f9c47d044e 0xcfe3fd86bb07d2 0xf6c0a0885913d9 0xcfc71880ad14ca) (w 0xd541c08c851c52 0x38a40eb433f8a9a 0xd2c13e800303ee 0x104c20883db0156)) (q (w 0x387419f40038a9a 0x38c20a0c0030282 0x17b40648823015a 0x1be20fbc54d07b6) (w 0x32140658e1d180a 0x15342f08e291c62 0x65c09981d4867f 0xc0fb833f0282)))))) (q (q (q (q (q (w 0x20fc10486f511b6 0x7cc23e8227043a 0x20fc29e883f1566 0x2172001c47d0456) (w 0xe1c41f800310a2 0x4ce21789d48007 0x1d4a0a0c75d0671 0x17a438841d5984a)) (q (w 0x7de3558a9c83e7 0x47ad892d08c5 0xce63c389b0843b 0x2bb219fc4310af2) (w 0x1d8c68d86b10de2 0x119425f833f12f6 0x10c42bc878705a6 0x37da19fc5470996))) (q (q (w 0x1e1c448833f1eb6 0xeba19fc5790862 0x8741d743859eb6 0x87619f84310e72) (w 0x72460d893d06e5 0x1d741d1894d104e 0x118c230821d12fe 0x1694218833f070a)) (q (w 0x220210ec4311306 0x4448833f8e46 0x118c19c8430870b 0xce6711838513da) (w 0x22cc4ab825f0be9 0x21fc0c6838f0f16 0x1cfc2a18ccb04d2 0x87444c84390726)))) (q (q (q (w 0x153c000889110b6 0x221c6cb897b0672 0x1f74299425f8862 0x1bc44bb80770e12) (w 0x12fc1da83730e7e 0x2b140028b430d66 0x2ccc43184611db2 0x97c4bf8d1b0eb2)) (q (w 0x42a7885b05a6 0xce42188d9712f6 0x97e2188d39110e 0x471042d38e42) (w 0x10c4169897b0673 0x48c41f425f84be 0x16dc2188d3916fe 0x21d410e889910ce))) (q (q (w 0x10dc314825f177a 0x153c6ec87e8843b 0x221a169c00105b2 0xc7c16983398672) (w 0x1a9c21b8629177a 0x1a9c10e843104be 0x1bec4f6421d84be 0x221a10ec431043a)) (q (w 0x43bf425f9caa 0xb4e19f888112e6 0x1cfa18fceb51cd9 0xb4c6a3433f8a86) (w 0x52212fc87504be 0xe4e2b9856f0bd2 0x1cbc35386b3067e 0x6c2ba433f8eb2))))) (q (q (q (q (w 0x18c200dc10d0236 0xcfc1d743a38916 0x388c4438daf1132 0xb4c21a825f112e) (w 0x1caa19fc21d10ea 0x346c3bf427b84f6 0x10be35a873e87d3 0x39fc44083e910e9)) (q (w 0xb4c26484c1098a 0xcce21f833287d3 0x365c4c48b3f09c5 0xb4c26284c10992) (w 0x225c19f886707d2 0x7dc492425f84be 0x7dc12f885a83ef 0x87421b8d971312))) (q (q (w 0x131426088750992 0xb4a0fbc83f05a6 0x186c66d4017802e 0x5b60b8816c84bf) (w 0x36a2169c6150e8d 0x98465a433f8002 0x68616c81a084c3 0xc5a16cc24106b1)) (q (w 0x8c429f43178476 0x5660b3815886b3 0x3db207bc14301ed 0x15143c04167897e) (w 0x10c6042895287d3 0x2c7a184c68d0611 0x132c4be44658d72 0x40e0818f6a88fb)))) (q (q (q (w 0x33520dac6b90369 0x90405d448b8b6e 0x8de24e82368177 0x96a178c68905e1) (w 0x484010425b8456 0x7660ec81da8043 0x1cfa1d6c3350759 0xd1439f43438686)) (q (w 0x9c6138873e868b 0x1cfa24ec6ab0e7d 0x1abc39f45338d36 0x14fe350873e8a7b) (w 0x1cfa2b9c6a50e7d 0xd3c39f438b8716 0xcee19d873e869f 0x1cfa047c08f0e7d))) (q (q (w 0x1f439f4087810e 0x20e041873e80fb 0x1cfa1c8c3910e7d 0xa6439f42938526) (w 0xa5e14b873e8533 0x1cfa139c2730e7d 0x23439f427784ee 0xae615c873e811b)) (q (w 0x1cfa14ac2950e7d 0xa8c15042bb8576 0xa0e15182828543 0xa12140c2a30501) (w 0xa8c1a942858546 0x266151809886a7 0xe6a04dc2a30135 0x7dc1d742a38546))))))) (q (q (q (q (q (q (w 0xe6e2d68c3283ef 0xd86353869506c1 0x129213ac2750cc5 0x21aa252c6ad0dfa) (w 0x1cbc0fb876506fa 0x98c32f86c504ea 0x10dc6cb89ed0cc6 0x33121bec361043a)) (q (w 0x10d42198d510be6 0x21ca2d2c1f70456 0x21ac2d2886706ea 0xa043f08397112e) (w 0x1e3c36282fd06fa 0x27b47ad865f0cc6 0x87421b89371b2e 0xd8426284c90982))) (q (q (w 0x164391889086eb 0xbf4140437d9102 0xdf417ec65f0cc6 0xdf621b821d06c2) (w 0xcfc0a888b510cd 0x10d421981f70b12 0x365c4f6861f098a 0x13142648897042a)) (q (w 0x1884244837503ba 0x10dc10e836104ea 0x13247ad878f06fa 0x129443184c1098a) (w 0xd844f684370cbe 0xe6213ac21d0866 0x27b413a87e105fa 0x9d61b0821d086e)))) (q (q (q (w 0x9d219fc2970ced 0x351c44342759b2e 0xdd60348b8286c3 0xd8213ac6fb04e9) (w 0xd860ba8d391c46 0x21ac5c4844f1131 0x225c0fb838f0d62 0x22a46fb886306c2)) (q (w 0xd8444b8123167e 0xe5e35382fc86fb 0x8741be885b1bee 0x9d44f6437d886e) (w 0x1caa13ac8910002 0xe66134868b0f86 0xdf4448800113da 0x216a227c361112e))) (q (q (w 0x9d61be844f04ea 0x138a1bec38f10d5 0x9d66cb89ed04ea 0x97449b8433194d) (w 0xf140fb8b191a06 0x22043b2886b0456 0x31642d481f70e5e 0x21cc0a48f431132)) (q (w 0x9d4433854f043a 0xdf212ec361112e 0x1ac4431807703de 0xe5c42d826904ba) (w 0x5247a1889909c6 0x8740fb8873021a 0x153c1b08897086e 0x21820f7c27510ce))))) (q (q (q (q (w 0xc244008df3008a 0x7de03b82690c3a 0xad415882e11e09 0x7be0f783ae843b) (w 0x7bc44384830672 0x9761c289ec83df 0x163423542e19b2e 0x18cc27d889b14e2)) (q (w 0x3b0219cc8a31542 0x14fc15d437d843e 0xe161a782bb852e 0x29c1a1808701e5) (w 0x5163c58144814f 0x6fc26a84db1535 0x30ea1cbc3b50b6a 0x3ec0df801f17f2))) (q (q (w 0x16e41da87cf0376 0x5fc0c2803f124e 0x1f040ba81451c3e 0x307420d89ce875f) (w 0x1fbc050830701b6 0x7c4bd8a51076a 0x106c1b683e081b7 0xe5c06d82e305d2)) (q (w 0x1e441d781e1031e 0x7c07d876d0ef2 0xfc2dc81bf0376 0x249c70f818502fe) (w 0x1f043c587cf028a 0x7e1da8175103a 0x3a0206dcb2314dd 0x2be20a2c73107ce)))) (q (q (q (w 0x78631986310c02 0xb8e1a2833b05b5 0x10fc4c789df1c25 0x251c10c886f0d1a) (w 0x836528897b041a 0x1a345cf8375165d 0x16a42d5820c85d3 0x236c0938927021a)) (q (w 0x297434682691dc2 0xba41468a4b078a 0x45c1db83c10fba 0x836732812914a2) (w 0x214c0c686cd1175 0x1a3421f820d0ac2 0x36dc44483c1078a 0x1494020420d9cca))) (q (q (w 0x954415820d0962 0xa34416868d087e 0xedc1e087dd05d2 0x39940948a51022e) (w 0x29441db82e90092 0x4a408b868d087e 0x10641687dd1cca 0xd943fe818d1b99)) (q (w 0x5d4477804104d2 0x395c56140419b9e 0x29741e289868093 0x836309836e8253) (w 0x17a4568828b12d5 0x54c07c42558a9e 0x9b4624876702ae 0x2a8459d8255142e)))))) (q (q (q (q (q (w 0x20743e087d30f16 0x27ac52888c1117e 0xedc6148a5d0802 0x307c49381e70782) (w 0x11640a1857481f3 0x141450b826d8a9e 0x185449d42e9897e 0x115c333433b9416)) (q (w 0x31415043658da2 0xcf619e85f8818b 0x12e079804b01dd 0xbec018c0310501) (w 0x1504368866509ea 0xdbe014809a85f7 0x19ba1b4c11106d1 0x6747b44375980e))) (q (q (w 0x83c45781ba833b 0xebe61a8c4e872f 0x14cc32282771805 0x15cc23a873487c3) (w 0x32f415f84848867 0x31b44974437897e 0x115e22e8872889f 0x2c9a22cc8110501)) (q (w 0xa6a226c44d0d52 0xafc30f8def1b1e 0x32e423084e909d6 0x5cc66e8393000a) (w 0x1a9c2a780110012 0x163ac87371666 0x3d3475c814304b9 0x5ce2a783ae8023)))) (q (q (q (w 0x9f2026c04d1eb1 0x9720fdc41103f6 0x8140cb8199019a 0x1c8c51c40cd8402) (w 0xe4e1de83668537 0xebe14b85331385 0x2ba2074c07d01d1 0x4c00b44118a12)) (q (w 0x16e45c6400d801a 0xa841c04013824e 0x2b0c13088e6802f 0xbac34a86cf0e0a) (w 0x15740098a451b22 0xce01981d88027 0x389a0ecc50b0b11 0x3942149c53f0526))) (q (q (w 0x64170446b885e 0x173c241c00f002a 0x168c47244a58bbe 0x1c3c171865f177a) (w 0x3456182f50752 0x3421d4c49d0d9e 0x3424572821b063a 0x184c23d851b0c82)) (q (w 0x3c041a9870881a3 0x1adc171421b8de2 0xa021a9c7030e12 0xd1438644c18072) (w 0x2dc17d849d0da6 0x15bc27a813f0e2a 0x36b47718cd10da2 0x209c12185410ea2))))) (q (q (q (q (w 0x28646528904816f 0x6400a81ee827f 0x9246b1400f801e 0x7be1248f608033) (w 0xbee2a086d90e11 0x13161ae81491791 0x120a264c8270905 0x8fc44f861116ce)) (q (w 0x31606480c4847f 0x13265b38f0f0991 0x2d9c5b9860d0905 0x1b4c622424d849a) (w 0xd0c18244d584e6 0x198226dc2730156 0x29ca275c6dd04e6 0x1cac1e285b70672))) (q (q (w 0x5662ab81588673 0xb2a299c0cb0905 0x228c55088a50f82 0x1e44b487ea8ac3) (w 0x8462881571aca 0x48c16f81a712aa 0x15d62a387f880f3 0x158a26dc6dd09b5)) (q (w 0x1504241458d86c6 0x2ac1a180f28b4b 0x5bc02f43438462 0x17e240829900fa) (w 0x5be6118ec71379 0x22403f8d8d04e9 0x9d62bf893280ff 0x289214cc31d0541)))) (q (q (q (w 0x15fe4ca831d8482 0x20da02ac0550531 0xa666268d4913be 0x22722e7ca9912a9) (w 0xa1a2efc3c50b6e 0x1a421645ed821a 0xf14380841c80d3 0x137c1e28e8c885b)) (q (w 0x86414c816e8beb 0x2a644aa88a31542 0x70a0b7c72b1136 0x1f0460489df1eae) (w 0x2a8410a839b114a 0x229403b8ed31146 0x1cc6d145f9842a 0xb8405680e88c1b))) (q (q (w 0x3a611884730906 0x34e27780d30909 0xd1a308c4f70905 0xda40fb46298286) (w 0x10841fe83c88c83 0x12f441b83bf122a 0x1a3c1cd844913be 0x2a847ab88a5103a)) (q (w 0xd821e4cc371146 0x3b8c6544361827a 0x37ac08f8d648cc3 0x375c3f983371c7a) (w 0x29c421180951bea 0x226c1fe881d0f82 0xf1439589bd114a 0x11d46f140958426))))))))) (q (q (q (q (q (q (q (q (w 0x19de24e8bda8ccb 0x7ac0f480fb0325 0x286c181892a8327 0x7ae452878b13a6) (w 0x2202344ce191435 0xda234dc12f0272 0x296c3ea806704de 0x241a010c0210f32)) (q (w 0x14cc07840678722 0x19e38e806681e3 0x120c6468b5314c1 0xe8a137c4f70a3e) (w 0x158c2d585650f1a 0x252c1188d2104de 0x296446f8561069e 0x226c54c89550af2))) (q (q (w 0x228c5508d490246 0x1e9c38e807300c2 0x3c2137c72b0246 0x350a078c2311a42) (w 0x27321d1c75f07ce 0x3c2137c06704de 0x9bc26e4533869e 0x1c74344856284df)) (q (w 0x3654395889b1532 0x9be4e6826f00ce 0x348407885390905 0x23c5a986a1869e) (w 0x1a961c589d2811f 0x19c11586ab8e3a 0x13ac0f2426f84de 0x19141e988e70d9e)))) (q (q (q (w 0x19f434189dd14c2 0x9bc5c4871d001a 0x24aa033c6ab00ce 0x19c355871d1982) (w 0xc543d94067939a 0xf0424b8c650a02 0x35240718363076e 0x3b8403a852900ba)) (q (w 0x8b419a87df1baa 0xefc704842280eb 0x86414c83fd07f2 0x2a84452881d02de) (w 0x120a0b7c72b1146 0x7f430d81c71c0e 0xfbc20980c91bca 0x2d4c118817116ae))) (q (q (w 0x186c74941c7801a 0x5c429c80cb04fa 0x3cfa137c00d0462 0x78c34d427d8246) (w 0x17ac0568545063a 0x9bc5a981c70906 0xa642ef8a608533 0x5bc4a5827d120e)) (q (w 0x1f9440e807511be 0x226c54c88a50f46 0x1cac4518aa11066 0x274a03ac579023a) (w 0x19c0998075071a 0xe8c6bb8a6082df 0x15847368c4b11be 0x274c0b789070246))))) (q (q (q (q (w 0x22943e0813300ea 0x19c395889b1532 0x2be203ac579023a 0x5be30086250f3a) (w 0x1494313879d0979 0xc40ea427d8bee 0x76c3878bad1616 0x1a424b40318ea6)) (q (w 0x78c4ca40698922 0x7560568545063a 0x2eb45ab899503b5 0x1a546fd83d306e2) (w 0xa6600686d50c8a 0x1b3c14c88e51bf5 0x15fa14cc8e71a76 0x73c24181e30bd6))) (q (q (w 0x250413781c716a6 0x1eca0e7c00d0532 0x1d20f1ca7b1e3e 0x75424140758e3a) (w 0x345a9826f038e 0xc562f5848283ab 0x7565a9826f03aa 0x4a03ac07509b9)) (q (w 0x19c41818a6118ce 0x22943c5892b03d6 0x1d438e800d0e56 0x664475401380ce) (w 0x2d4c4a882e70906 0x1d6006823307ce 0x7ae27183911205 0x2c24165caa10595)))) (q (q (q (w 0x1d9a173c8171036 0x1f043c58a9900f2 0x200c43b886f103a 0x1e611581230c62) (w 0xf0456d86110f65 0x1e2c16f4303876a 0x8c43504363903a 0x39bc181441380c2)) (q (w 0x37bc18383b5076e 0x18041c44303801a 0x236c04789468713 0x23e104822d0432) (w 0x38f40c2841311b5 0x1fc428f81e08827 0x206c43b82df0f66 0x1ee43df87c115ae))) (q (q (w 0x10044a38b530826 0x48c4f58a5107f6 0x1246360881483c3 0x1cc43b8337053d) (w 0x147c3fa88030c62 0x38243d987850dfe 0x7841ce8c550782 0x78609189eb14a2)) (q (w 0x2a645e28021092d 0x1ee43de846715ae 0x251c0b884130b0e 0x16d42f986050c46) (w 0x8609189eb14a2 0x2d456b8e490609 0x104c72f87b9068a 0x23544c4812302e2)))))) (q (q (q (q (q (w 0xa7e006853f052e 0x230445f87c10595 0xb2e21085fb0eae 0x1b5414f894705ce) (w 0x14fc14b88d51312 0x2d5c01087231496 0x7841ff8c55060e 0x27ac41b889314be)) (q (w 0x16ac2da84e314a2 0x1c8c1654021801a 0x2d4c4a3860505ce 0x294441b88930042) (w 0x297c0f083ff13d6 0xe242d585b509c6 0x281452f81e107fe 0x862d585b509c6))) (q (q (w 0x230418687d30325 0xaf437281e30a06 0x147c3718a928327 0x1c4c3a941e38c02) (w 0x1b3c26d81e4853f 0x7aa15ec00d1482 0x23c48140218042 0x3c446d408f8456)) (q (w 0x2bcc19380f18126 0x279c5fd88150846 0x16d42d58af90f66 0x6e409189eb14a2) (w 0x236c1a18e5e8597 0x292c29182970126 0x10bc43b87230c62 0xb82182c00d0c02)))) (q (q (q (w 0x57414ac29501ea 0x371401f89f50ef6 0xd8c0c28767053e 0x330c18287c1003e) (w 0xb2c27b89890daa 0x251c0b88b530372 0xfdc1fd840107fe 0x297c4f58a510af2)) (q (w 0x23c01081eb0246 0x2db2186c5a909c6 0x2a4a1c4caf913ce 0xcdc38385230dc2) (w 0x1b5440e8421064e 0x2d4c0dc8989060a 0x13dc217808f02e2 0x25e2182ca5f0c02))) (q (q (w 0x1e427e8523066e 0x1e143fa8305128e 0xe243008b6d0782 0x122452f89eb14a2) (w 0x7ac091830d073a 0xc16271808f0042 0x6e4193832d01e1 0x2ae436a8cc281e3)) (q (w 0x159421c84a9032a 0x18401f815d01ea 0x205c54c8b09030a 0x3c46dc825b102a) (w 0x15e40ee8b530372 0x34091842f011e 0xa5c370879a81eb 0x64c1638a4b12f2))))) (q (q (q (q (w 0x3d44a3860500f2 0x16a457c87c70f6a 0x29442da85ab035e 0xe742448a5f13d6) (w 0x1e60f58123011e 0x3e44a38b5301e1 0x148c46d82bd01e3 0x1b9c54987570a06)) (q (w 0xc1c5ab80790c02 0x840f5830d060a 0x16a42718a5f011e 0x7840f54021801a) (w 0x297c04785b50b56 0x79438784ea81eb 0x2d5c52086cf0ea6 0xd7c55640f9801a))) (q (q (w 0xd1436b87b9016a 0x2d4c72f84131312 0x48c14b88d502e2 0x123c5bb40b5801a) (w 0xc3c2cb8a931182 0x251c30282e71672 0x29440f58123016a 0x297c1ff808f13d6)) (q (w 0x3e433f8a4b16ae 0x16a433e80f5060e 0x3cda05ac00d0042 0x2db428185230782) (w 0xe2430086e31526 0x14cc46d40f5873a 0x27d2049c1b90126 0x1d9c14f8c3b052a)))) (q (q (q (w 0x18c03587c1003e 0x148c318880310ee 0x262436a8cc30126 0x6e416584f70c02) (w 0xfec200894716a6 0x23c4f5857907ee 0x7ac0918a5f0b52 0x220a00fc0b5140a)) (q (w 0x3d43498b6d13ce 0x23c4f58a51003e 0x7ac0918a5f0042 0x3c4281401f816a) (w 0x3e430086e70eae 0x7c18383ff00f2 0x2d450281eb14be 0x8433e85a9011e))) (q (q (w 0x38942c4401f89c6 0x2624087847b1df6 0x865028b5318e6 0x37140b882dd1cbd) (w 0x29440f3841f128e 0x371416a4079801a 0xa5c03c83c113ce 0x1c8c525853f00f3)) (q (w 0x21243188877103a 0x1724300851f10ca 0x23e4f58a510fda 0x81c1a7826f01d1) (w 0x3bec29483b8816b 0x3a82074ca0511b6 0x2b4c39986ed082a 0x15141748a630e0e))))))) (q (q (q (q (q (q (w 0xa5c46a89890daa 0x79c3918a4b0a7e 0x3a41a780b5128e 0x297c115858b0bee) (w 0x285c6788903082e 0x3d63918a5e81e3 0xedc07cc30f0379 0x79c0f68a930782)) (q (w 0x5764a386050802 0x149407a8a4b0042 0x23c25884cd09ae 0x6bc39c8a0501e2) (w 0x33c4481822b0a9e 0x16a400f8a1714be 0x37144f38dca811f 0x1e2c40e81e307fe))) (q (q (w 0x147c300863110ee 0x3c403c8a4a81e3 0x21243188877103a 0x1724300851f10ca) (w 0x1e64f58a510fda 0x23544c48b5302b9 0x149407a8a4b052e 0x281452f84b1099a)) (q (w 0x8ac12a808f0cfa 0x7c50b8cf11206 0x3a5c4d98ea081e3 0x105c0ee81e714c6) (w 0x14ea0aec00d14be 0xb8416684510e1e 0x5744a382071cbe 0xba40b38ad31482)))) (q (q (q (w 0xa5c46a89890daa 0x1e42c580f51496 0x2814047867d01e2 0x6bc39c8a5f04aa) (w 0x285c67889030456 0x7e271800d003e 0x1e614b8c0d13e9 0x23e63984f30145)) (q (w 0x195a051c78b1515 0x153c11283c300f2 0x23a03ccc1f128e 0xafc080807918e2) (w 0x327c08683910292 0x307c4a38c6d0ae2 0x342a7892714be 0x4c43bb825c80f3))) (q (q (w 0x1e450b408f8a9e 0x7c2d489270b72 0x17c4599401f89c6 0x120c323810280f3) (w 0x32e46388d2d01e3 0x24bc15f814902e6 0x4ec2b841018a9e 0x5762a781039206)) (q (w 0x3bec401810d1951 0x1c3428e84e10a8a 0x64e2f98c730db2 0x9c415d802d1951) (w 0x64c643825d0286 0x81c0b88e5f068a 0x14fc0ae822b052e 0x30a44a3854f0c9e))))) (q (q (q (q (w 0x81c12e4193801a 0x251c0c9866f0516 0x16a452f8c290ed6 0x16fc4938621082e) (w 0x29742db8a170a9e 0x79c52f401f803e 0x7e271801e837b 0x59e6b581671311)) (q (w 0x97430e83471481 0x44461d803d151e 0x1b46048185021a 0x27ac2bc8b4b1612) (w 0xcbc4cc41e180ee 0xe7c21181c51d32 0x81c0f0881710e2 0x8ac52f8c29128e))) (q (q (w 0x28144f58a51078a 0x1a8a081c54f0206 0x6f44a38c9f040e 0x285c49381030cde) (w 0x332a081c00d078a 0x2b720dec2691966 0x2b2408686750456 0x286a0e2c001078a)) (q (w 0x1c8c2d481c50b6e 0x16ec08181c50b66 0x16a400f85b70b7e 0x4d414582e0838b) (w 0x78e2a78c291256 0x7ae4a587231285 0x7ac42286190905 0x2b24636844b03c6)))) (q (q (q (w 0x42a789b518b2 0x1c8c50d41e3801a 0x78c12dc5b303d7 0x16fc2dd8103038a) (w 0x7162d4801f0b6e 0x78e491813b11f9 0x9c647d813b1241 0x233214acbff120d)) (q (w 0x4ec484429f8c36 0xa54614829f11c6 0x4340f181bd04e2 0x26d462c8ac90872) (w 0x16640068001078a 0x16fc2dd8103038a 0x40e00f85a90b6e 0x147c42483bf03d9))) (q (q (w 0x7b20e2c7ed0b92 0x12c42928a9301f2 0x80c6da41e38802 0xa420f6c40112f2) (w 0x23043f287d30086 0x1e142cb82038fae 0x9a40f6832901f2 0x8ac5288a410d1a)) (q (w 0xf042008a0500ee 0x59c52f81e7076e 0x12e42c5858f1496 0xf041db81e3038a) (w 0x8ac4f58a5103ce 0x40c2f98a5f0aba 0x1e92138c01f140a 0x2b42a2810d14ca)))))) (q (q (q (q (q (w 0x9a40748bc10462 0x8ac0b38a410d1a 0x345a98a0500ee 0x1a340b38a408523) (w 0x102c16b8c4e852b 0x2b404b81d70ade 0xed414a80e90462 0x31cc1748c9f0522)) (q (w 0x2814138894716a6 0x249c2a7855d0456 0x40c52e85f31496 0x95400685a9003e) (w 0x25e493810314ba 0x1e142cb82690405 0x59c19480f91482 0x162c2c7829503da))) (q (q (w 0xedc0f181c50972 0x18140f384010782 0x27ac528810314be 0x281403b855d0456) (w 0x7c52580970232 0x43c239852e81f3 0x2d4c14a822b01d2 0x7160068119140a)) (q (w 0x1fb426684d70041 0x7142fb86230c02 0x251c5a9829514be 0x25c08c8a0501f2) (w 0x294400f85a91496 0x153c2ae822b13d6 0x86493810314ba 0x25e40e87c108e1)))) (q (q (q (w 0x2d5c0f282851049 0x8607a802081f3 0x98c0e2cd3b1481 0x281403b8bc11e26) (w 0x78e08d83c30456 0x78c564844f1011 0x78e0d7854f02ea 0x78c0f6c0f51495)) (q (w 0x297400f85a90042 0x1b3c0ad40218206 0x290454c86450d2a 0x28143358b3f0f72) (w 0x1dba0f1c1230456 0x8ac1348ae1198e 0x3a3c4c442038246 0x80c5208beb0d9e))) (q (q (w 0xed41e888db0a96 0x7740f384011906 0x1a7c23a81230c42 0x1154520427194be) (w 0x1fc56982030952 0x15ec46d85890a96 0x79c20083b507a2 0x78c34f84750246)) (q (w 0x330c53280f880ff 0x43c4c486d5015a 0x9a428688db0462 0x345a981b90c92) (w 0x19745f5848281f3 0x11d45a980f91482 0x251c138807e81f3 0x78c52f812301f2))))) (q (q (q (q (w 0x75c0cb825c80ff 0x1b5405683591986 0x152c5a982311312 0x1974747848281f3) (w 0x80c5208beb0d9e 0xed41e888db0a96 0x11d409181e70802 0x3742101ca5f0d3e)) (q (w 0x156c1e0880307fe 0xcd4129807107a2 0x9c613481230456 0x3e411888070905) (w 0x345a981b9021e 0x148c41e8bb4821f 0x1c413888030d22 0x80c4a3810f11b6))) (q (q (w 0x48c11589eb14a2 0x1fc0f18a5f0912 0x35bc46d407f9496 0x205c4a38b09021e) (w 0x297c03f816f0c0a 0x16d42d589eb14a2 0x78c2dc89270246 0x29740108a171496)) (q (w 0x3d42d4801f0206 0x251c14f8bf08043 0x29042a78a5f183e 0x249c1e18439037a) (w 0x23c5258a5d19e2 0x15c4636856f021a 0x7c2d48a170a9e 0x1fe01089030206)))) (q (q (q (w 0x2814020c5790081 0x1b8419a8978821f 0xc747938d8711b6 0x79c22f8281076a) (w 0x1b3c6fd8a5f0072 0x29043228d3b0d2a 0x4342ae8a5d021e 0xeb40ea88da821f)) (q (w 0xfbc14041d58d1a 0x1b3c6fd80310072 0x8bc0ea8a411a76 0x2974502810f128e) (w 0x3ce2018c10d0aba 0x1a7c0f383b50af6 0x264c4f182e0821f 0x43c4a3822f02c2))) (q (q (w 0x157c018825914be 0x297400f85a9021a 0x249c01089030206 0x73a018c07f0b72) (w 0x1b8446d85970482 0x3c9c6c3816f00ba 0xa0440a886f117a 0x297c01c8aad08be)) (q (w 0x1a543678dfb04c6 0x399452086451a76 0x27ac528801f140a 0x84481810314ba) (w 0x1fc2dc89270aba 0x30b40d840318062 0x2d4c0b081b9155e 0x96452f810f128e)))))))) (q (q (q (q (q (q (w 0x40c52e85a90062 0x16e449380211206 0x860068a4b00fe 0xb82018c2410121) (w 0x5844c989e302b2 0x3d4010405d845e 0xe5400281728043 0x1a9c2308c8302e2)) (q (w 0x26d462c8c6d0e5e 0x468d87590a9e 0xeb446c407f801a 0x2ccc5cd867d0176) (w 0x23f40af822f02c2 0x27fc08681230abe 0xc0c0f389431a36 0x27942d585b91246))) (q (q (w 0x293c52387590b6a 0x3d600680010b52 0x1c3c5de84c10cbd 0x39ac087c6cf05ea) (w 0xb3407a8e651476 0x16cc2dc89231bde 0x1d6468d89ff00fe 0x7c31085a9149a)) (q (w 0x3401080010206 0x1a9c1b58a4480ff 0x2b243978439021a 0x3d65db8a1b18b2) (w 0x8403f85a90e46 0x420acc01f0206 0x460068d1b000a 0x153c5648c6d0201)))) (q (q (q (w 0x2f3c16d415f8002 0xbd444a870f0e66 0x57c5078ba30d4e 0x5be00687591a36) (w 0xd415f892f02e5 0x290c2a78ac918da 0x5be000816f1432 0x43e3ac86a7021d)) (q (w 0x1d646f782cd09fe 0x73e407800d0b52 0x75668d87230b3d 0x10e425780610edd) (w 0x2374358854b06d6 0x4fc115850d140e 0x1a040ea80fd120a 0x15740e7864904d2))) (q (q (w 0x1c8c344413f872a 0x1fc0ac855d027e 0x7e00f81030042 0x253426481c912dd) (w 0x6f2010ca2d141e 0x10e4230810d19f2 0x153c62c8ac918da 0x37bc166810f1a36)) (q (w 0xcea03fc00d0eb2 0x23442ff82270976 0x88c2f2867b0906 0x28344fb88f51c12) (w 0x3d4340807f1426 0xc1c68d87390af2 0xb34087802104d2 0x1fe00687591bde))))) (q (q (q (q (w 0x1cba07ac425145d 0x1d641ca807f0be2 0x12d4424800101ea 0x6bc00f85a90e72) (w 0x17bc14f893e80ff 0x40e1e288f9145a 0x4fe2e385ef11f5 0xf142bc81031eb6)) (q (w 0x28e47ad8a448207 0x3b8446c41038206 0x213c4ff867d048e 0x3d2c67087630992) (w 0x6f41b68a2f0ffa 0x10e4086810304d2 0x44da8c591592 0x88a081c00d078a))) (q (q (w 0x2ce20acc763135e 0xad450d884f1032 0x24ec468833500e2 0x120c2a08b6b03ea) (w 0x283c134868102b2 0x23d47ad85e50ec6 0x40e08185b3141a 0x1d8c74f81590b49)) (q (w 0x347450681cf8bca 0x75408184e283ab 0x7561e2842a8207 0xc9209fc3c5027d) (w 0x16a403f81038206 0x2cfc516407f803e 0xa6c07a410f821e 0x393c0bd41e38002)))) (q (q (q (w 0x100448342038246 0x238c46182690f42 0x54410188f311f6 0x118c00484851862) (w 0x2bbc10481cb09ea 0x1d341da8e9f0c86 0x2b6c2a08b6b03ea 0x1e4241867d0daa)) (q (w 0x3d6c2f2810712da 0x15743ac8d1b03c6 0x7c2d481cb8002 0x2c6c64741e380fe) (w 0xd740fd89f48407 0x299415082e11b1a 0x120c056882906b2 0x342a5826f0462))) (q (q (w 0x80e1018d6e83f7 0x40b881ad03f5 0x440641fb8d62 0x4fa113c01f1472) (w 0x94c463413f9c1e 0x10043b9424191c6 0xf1409f82690482 0x9a4091850c827f)) (q (w 0x291446f89070d02 0x190c104813f149e 0x15040fa863916d6 0x17943b181590906) (w 0x42d485791eb6 0x1fc00f81e3064a 0x89c2d481cf044e 0x1ccc17f407f89c6)))))) (q (q (q (q (q (w 0x10e40e6889509ea 0x6f436a85410282 0x41c2f2816f0906 0x340af88f51b2a) (w 0x57c48d83c3082e 0x34b422580f0827f 0x24bc0a481731972 0x31645648c6d057e)) (q (w 0x96c078c0010a9e 0x1a9c3878bce82b3 0x2cfc36b8a2d0e9a 0x1d6468d89fb021e) (w 0x170c19284e3021f 0x57e2d4891f11f2 0xb6c3788d7d05f5 0x73444a821b0e66))) (q (q (w 0x120c36a85410282 0x41c3ad80010bca 0x16a41928107801a 0x36aa0b7c15f082e) (w 0x134c49086b10ba2 0x170c1e28f5b0ec6 0x23a40b785c311c2 0x1e4192415f82be)) (q (w 0x1c8c491407982be 0x1e42e1892b0002 0x1fc00f85a902b2 0x7242644079872a) (w 0x1fe4a6896f0eba 0x7c03c8a35142e 0x2db4086857082b3 0x30fc4a3885d0802)))) (q (q (q (w 0x285c2a783c50b52 0x297400f8079146a 0x1e452f807902b2 0xcd4248841a82b3) (w 0x2b6c0fa83b511b6 0x251c42e89890802 0x240c23481a509ce 0x386c241415f8eba)) (q (w 0x1d7430a82350e9e 0x2814199847882df 0xb8c33b846b1482 0x15040fa83df11b6) (w 0x139c4c48adb0daa 0x726006875d034a 0x834690885d1775 0x31ec123834f0c2a))) (q (q (w 0x240c091815511b6 0x240c0af81c8839f 0x7c51a85a902bf 0xa8a0f1c07902b2) (w 0x90603c8227882e 0x55203ec07d05c1 0x28141e288db1c9e 0x94e03c864e848f)) (q (w 0x124c3ab84fb0915 0xf14360882d117a 0x10e421f8e7684b7 0xc0438386e104b6) (w 0x65c4fa81d707ee 0x184170846706ba 0x29c05588050572 0x5c46f282970686))))) (q (q (w 0x281430a89eb14a2 0x14fc1a7854d01b2 0x15d4123825300be 0x16a400f8a35046a) (w 0x240c0ac81e314ba 0x261c006824100f2 0x5641e289030246 0x297c03c81e314ba)) (w 0x5f80f2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,4362502177),(2,42041886241351398968386895016270815285),(3,76170591758968490734878868),(6,163),(7,119860593524789),(8,5132066191571215694359525724192821),(9,532378297340395715772730220597),(10,119860593524871),(11,69520245192325588426211369),(12,9445746397714998370461),(13,626462042926857258339456458773),(15,7932640436982947258421),(16,633901773084888983893466415188),(17,16980385985),(18,128450877253388956818538501),(19,66497856775238581711192197),(23,66800826099900788803485832),(24,7416298266895443984529),(25,2799066147986894791331911963036175998576132229),(26,15369674953),(32,337595834091463480866841962982755514359849),(33,86441664369572614550798343),(36,9335083946570597466176),(37,7674638256168252833927),(38,118211795296391),(41,139101173915720),(42,126455045546025),(44,15504023604),(45,109414159106183),(46,7933005262641920417940),(47,64985555766538583239303221),(50,1135037413527748797),(51,64987585124560023427915816),(52,446468079780808867878734050117595882135570),(54,10330415394599735599109),(58,76472491059876182766100630),(60,9187446888604180684853),(62,657605269384101928),(63,1139534415213011101),(65,110510113611816),(67,79723788017704),(70,110510113595432),(71,69823399142047373216219256),(72,7416311777694326096017),(73,614084153359024889931694931984),(74,170161290184098410164844868781086121123865),(75,589390163151597349977310011418315700977670),(76,7379346223155702169641),(77,7379382251952721133609),(81,1950094376336334873),(87,574474001627545014367587418244),(89,8191322758109539328135),(90,539806844750443868921613393960),(91,5192863903083015235313553989279897),(92,130302598054029),(93,522459663867091640850098307217),(94,389300641935207681905832873525591345864708),(95,37782658488106155097006109),(96,257515709381282286892631638024),(97,1139534415682830537),(98,8486254462465070981161),(102,36889930966756450204000665196936855672),(104,77380034145970576338575513),(105,569519521055222926080761659551),(106,4503205020737253030085446568378502),(109,3579051189256885346329),(112,8781690634858913194150),(114,9445602264933595340945),(115,68916630976878448095764628),(116,2765591888828010730583010196898294286426308633),(120,75263749806794126671413301),(122,1139537160098857056),(123,981901830580838533),(124,344406965854521546704351475561605421473912),(126,9297843628468399939605),(127,11073994836),(128,42041500865665409272167633937939595317),(129,41875732731974762103595216420435664949),(130,968387732828315801),(131,5132066191873631625730361089499177),(132,4612140917726900461600),(135,5132066191571399634839517354336281),(140,1040453574143418569),(142,876630),(148,623996739030503505968629194772),(149,20771337599837721755763337266649415684),(150,36573843402999164714557457),(153,109959283499049),(155,117107988783156),(159,23112771389362807816509937938915752949627658608681),(160,139103322087612),(162,1153060607526183069),(163,117107988668468),(164,5756068780064155664437),(165,954848893111279669),(166,7822122130718134927413),(167,229253879308365),(170,84627943648315083336130577),(173,841870561897736548819130556441),(174,74961518351890469444583448),(175,2821381865111109442285259161529045948752732213),(179,74961924243313238510051448),(181,122060220711059),(182,87421308928086),(183,76472860116370243817037981),(185,8486470664937689759878),(187,968376734893375635),(188,4685909890617405841433),(190,10330856742414945779720),(197,8560329699926614810760),(198,3481957),(201,191584598336989386358698346601879055250185081739190312),(202,8043748802220925706402),(206,7748474770410060284051),(207,986374640124461203),(208,986394433817002141),(209,12987079838376688607257),(210,1153060607929049303),(211,11363577191111498047513),(213,116010960257179),(214,120410952949910),(216,1040449725382860936),(218,32946918338680239438708780),(219,99135754491495030974652441),(220,1117012568382709880),(222,31133566403657354145243156),(224,62644372528673860516952405679890702344),(225,2150158270771006118226982751887364),(226,9335169521009220845668),(227,9335020879131438194833),(228,2821381865111109442285257980748243808274415641),(229,5132066190362289622509777815347253),(230,1139548160517742812),(231,25579100035155912076451119256542970342274922618920),(234,38388006751546019743522836),(236,7933045822529713258646),(240,38458527424158211045831335391512132834218817601561),(242,76473265944715673285705885),(243,4685909879624235917343),(245,14227923028),(246,16644882552),(247,633893309312767016789217656989),(248,8560302679977648242821),(249,1139532215585316948),(250,1153045213423575185),(251,284377895766299539827196684444626906325016880376594436),(252,9150584977888807780472),(253,75263565276273308045811753),(255,549710363109187388973622886534),(257,2398346968101550194705),(259,117108659953811),(262,9150598493086072537208),(269,348491185349625866302585219200546317140009),(270,4237544502814590415111880608274150946509029384),(272,11806479192864413949969),(273,1121520016971981000),(275,1116976274834104361),(283,4787225613019065034864830427971724),(287,9445746393867244544159),(294,9445746393865902071961),(298,76473708644076886600949880),(299,4612122914324513988633),(300,1040449724912705683),(302,80273342496888),(303,118211392823431),(304,1139536613296578748),(306,11363464594522804396052),(307,89464348029149190027550728),(309,1603336997580382213),(310,8117535783463834329221),(311,968387730009727121),(313,125905692565544),(314,67405547466815706261233797),(315,125905155432488),(316,95118829854772),(317,544992735691186196),(318,3568292112821534112499934936021202642653323305),(319,64382863942353167926222901),(320,774709854475821097),(321,1026915284114505769),(323,5111711971772292256281481385705525),(325,118211594494087),(326,2150190453584585897409895756611588),(327,89464348038143194538647559),(329,127008761045032),(330,5030609575898154339107605217615913),(331,15503515688),(332,5132021627240958690707956233904281),(335,8449613206687674048671),(336,1035923583015108649),(337,1116998270905131049),(338,1589788262325731336),(339,19647332235236435579535368),(340,137454121820307),(343,532374667869707735173251375129),(347,29319845655362830996938769),(349,1040428281952796712),(351,702645114753835061),(352,62870636594536924620898437),(353,1531274456545304595),(354,38387453493361539474243616),(355,17614096561584327188257083269163991089),(356,10330559509787811454981),(359,15385071003414905135145),(360,11363757328497979400217),(361,1004420928095117408),(364,707149264204210309),(365,102266259734690),(367,96725429056282854917668884),(368,9798992004),(369,102266460979240),(370,63144820480370397701593152072028954656),(373,1139536612759576738),(374,1040455223410811033),(376,812125239503877955159625072648),(378,1153060609606852828),(379,176477790969924),(382,70126147164355527891656745),(388,89464237222577361268318233),(392,1031444175261311109),(394,1139532216391024797),(395,905329638645047431),(396,106114751381520),(398,66498484090637877402304657),(399,30528955852333008231235601),(400,1139534412393979956),(401,131402243891334),(402,138555176222816),(405,14610298719827592028177),(408,9335079443514820132892),(409,15385039467770274029593),(412,2535600813381616226192846766907424),(414,36557989103176568615828316027817656455),(415,1044962122311188520),(418,11879686184),(420,8707732500884695056524),(422,12953460776),(423,11879456808),(425,42540326492029807356914447804647555234),(426,1466420),(427,1135025313731870844),(428,7564070381167729320071),(432,959350843269857414),(433,15975173130948329078804),(434,1044961021927202980),(436,1387137824704372755),(439,7379382258549992243241),(440,1044962122311327879),(441,12684795956),(442,959379983817744517),(443,846774597487591476),(444,66196547783641049131622548),(445,16644751480),(446,36573585040478146920652820),(449,1581108),(450,1040421683607961640),(451,1253428),(453,1581096),(456,1253416),(457,1387177408666705940),(459,25942836127355921462632722268036149248402267545620),(460,4464566976132877197337),(461,12987070831177366765599),(463,11806488233050628382752),(464,1134993975838253151),(465,1139516821348786321),(466,7084410015748688412725),(468,633901773121827542679292543016),(471,127008962560040),(472,32946918298147842523758608),(473,125907840344228),(479,14905446628855839596585),(483,123709756727446),(484,20771641868173959839391464044267569183),(488,2398355975300804935697),(489,127558852821167),(490,519972560299795235629690440237428496515116),(492,76473265890690621108625570),(493,851275997957562420),(494,1139514621251829812),(496,1040457422299242536),(497,869298643609600157),(498,633900261816934025358023565432),(500,923344037020311688),(501,9445872497402972487732),(502,139100905775156),(504,1040429382202810518),(505,1135012671898640437),(506,1135011021691519029),(514,9335169515514951745656),(515,1878051627853062169),(516,869299742987010207),(519,7121303503895436451997),(520,1153051260872089776),(524,544759510679549850211432243333),(532,1139548160719028412),(534,37783396443433098956677168),(535,15638011944),(536,7231862353554964619397),(537,69823399142073762367733800),(538,950348591616016516),(539,4665481634772789365172564762230837),(541,118211795402847),(544,15089819494548301324294),(548,11806479192865621934111),(550,125907840344200),(551,544758000333796956032067608629),(555,1031442526463230085),(556,574473699027114673195324973097),(557,68010194889077214766309509),(560,1026932878649892996),(562,4021840609816753848364),(564,9445872500154502996125),(566,12027736550504854511622),(569,532378599793567362925697572997),(574,76473118393303623680966832),(577,14631420108),(579,426024),(581,309517049787042104611669819408),(588,8781690621112198930577),(589,954878033323925636),(590,15638241320),(591,257513593465923039463133675537),(592,139102583947390),(593,574473395282684437937206501401),(594,139103322218702),(597,25994524856627063637032964),(601,39553304301884672546131437626621137573016617820178),(603,1860056472475123774),(606,15053020595190753755202),(610,64382863865779329877180469),(612,1153045214095122592),(613,123709488275657),(616,1585320401457225760),(618,127008962355240),(620,1639370194458026028),(623,15385147560759206092853),(625,2039848),(626,1067465825119158408),(627,1153045214430683343),(631,126457260597391),(632,4612100396326914007069),(636,3136216737647471829014),(641,38387453479834795660148768),(642,9335169515514481582200),(648,12987079838376689000465),(652,8191322748760469250202),(653,8781663611061588770958),(661,4361238031037259339522879969820697),(667,8302025743298712567953),(670,128108474212392),(671,15638257704),(673,8412152194057900466201),(680,292678064313149145247578992153821732462724),(681,136354475270240),(684,495223168507026963970325389343),(691,99136381775375726545518600),(693,14362329209),(694,7379589433477626142761),(697,128108608430120),(698,8302025743298309914783),(699,69823399088004176815374468),(704,9335124485567065891024),(710,12544200348021551439909),(712,25692072022792769380810781),(713,27808430103891370167156744),(714,9150553418602596302968),(718,8265109732204750291094),(721,1139538264174731440),(722,123709689569486),(723,10330613570575056158737),(727,38388006895682649101434911),(734,12986944719391476154397),(741,1017935026518900883),(742,76472860120872193237770402),(743,229253879193653),(754,1121520017039089871),(758,5111711971772292256281480848121877),(759,38385793119739175319576596),(762,37782510914149167978160176),(764,62642404865037224442543075635033792537),(766,16711139415),(767,139103322226893),(773,2150173131189928875084353894891550),(774,1480779323962796200058800211902473),(782,89464237222577360865640473),(788,8449599695888791609477),(789,12987079838376689000521),(791,9335043405928150999180),(800,284377895766299539827196684444626906325022927824805892),(803,15436906723),(805,70125925744887549434314885),(806,12544258903614410760212),(807,136354877923448),(808,68916815457832183499653268),(809,13134568225872583925796),(810,1139531664957227170),(816,69219120722232883017269396),(818,1040449725382860996),(821,693321382779867144933582512148),(823,990909029500035205),(824,68725181423645),(829,77380587521265688409940052),(836,954848891366023261),(843,2576106207839370768051042945015828),(844,250085953045702788528489005064),(845,707149264137011326),(846,563000534513197081),(848,65892360843259539224592424),(850,8456241192),(859,9150634525732254580777),(861,67101729398243836627697809),(862,762648444787333532176175505428),(863,414377898989232148),(864,1878047777884643353),(865,138555311210682),(868,37782658519626953905217568),(869,1639370194458083372),(870,1639378441399271468),(877,67103463518287554891948182),(879,126456723136576),(884,990909029500002437),(888,131407076245678),(889,136902083600448),(890,1753209),(891,64078898173705923850674229),(895,122408425186410819356295234),(915,1040449724912885926),(918,115458788352121),(929,8449599697538193727694),(935,9445746397714998091933),(944,9445746393866841890961),(947,10330559516384881221654),(950,1751936540138848260),(951,30527332484806378459922440),(952,49183545467200383874201322732220628996),(954,1787965337157812228),(955,1040449725516685447),(956,1823994134176776196),(958,29319845709414272392757277),(961,122060220833942),(964,3514653),(965,3547445),(969,5030552625516973389041000359534712),(970,959379434061930643),(971,3350797),(973,1071983719337238694),(975,3481873),(976,2109551357672841624852033526038545),(979,4464580457792821952520),(980,1013428127953821748),(981,139102986444973),(982,1878069770868924493),(983,96725429056282854917644313),(984,1139547608680996916),(985,262470492037476332793191841836),(989,1697925783357923348),(991,3514649),(992,3547417),(994,12987070831177568526368),(996,3416349),(997,27807507699133690547486740),(998,113260906021007),(1000,3383583),(1004,3136252754899148898312),(1005,106115355779234),(1010,3547433),(1011,1071983720276877513),(1013,1783483730447679532),(1019,1153045214094680209),(1025,29319919473846178935898120),(1026,70126220933327874010955926),(1028,1040449725718405270),(1029,1008893188150665249),(1038,3547457),(1039,257511175503540295367743766536),(1040,990910129816895557),(1047,3449161),(1048,229254349103124),(1049,3514697),(1051,14942340130748496445506),(1052,12885893184),(1053,8302025743298712887456),(1055,2039860),(1056,221519073579203887520513756599410993112634187405393924),(1057,1040453574143320214),(1058,968389382498754719),(1061,10330505473189151449105),(1062,968361341596360756),(1063,3481897),(1066,3514709),(1070,9150296712871999447073),(1071,1153060607525888052),(1076,959382182841000069),(1078,126457260007496),(1084,954848892909838389),(1085,3449189),(1086,8707854109071897624645),(1093,15436611648),(1095,2398355975300804952081),(1098,864795044049289269),(1104,8456142872),(1107,4807240592208833571637136569114649),(1109,113260906135695),(1110,562996686222499865),(1116,70126110248358183530209478),(1124,169335864131637),(1125,136903559995478),(1129,9335065901383682261044),(1130,1044962121573064870),(1131,8264825944947502260245),(1139,9335092958719869878472),(1142,9150287705672744706081),(1143,548888),(1144,1387164214594281513),(1151,711647910324084761),(1157,1139534414273028249),(1158,1040455222470844551),(1159,5192923322692710515253703498448949),(1160,123708011126856),(1161,1153060607593242676),(1162,4464580475937112850464),(1163,1026930674324283433),(1176,1040449725382860933),(1190,1139534415213011092),(1191,4624916815565301358699710700879925),(1192,139101979811997),(1198,36572699452641923228180500),(1199,9445777926760680521892),(1200,9150598476589773553692),(1203,74961702855364405498650744),(1205,614084758264845706201608011896),(1207,1139534415213011132),(1208,99135643833552435346219033),(1210,77380587570808036982833302),(1211,1878056573977665577),(1216,11806208975238309601309),(1220,1117012568181407864),(1221,968354193227153432),(1222,633901773822803814731207671928),(1227,240188780329932554224498057238),(1229,1753174),(1230,117656267980886),(1232,14362280022),(1237,1878069767647240212),(1241,105565935476894),(1253,122060489285785),(1259,9445746397716004708497),(1262,1026930674659958889),(1263,12986944720490987782175),(1265,7416311779893550694533),(1268,122060220735623),(1270,1116972980930379896),(1274,968378385436033183),(1297,13023815693936053395461),(1323,1589824000480419869),(1330,7674633752569565028492),(1331,240188780772654411993527296020),(1332,6383316631413488566420),(1333,8194885799887723414043628885344281),(1336,3416445),(1337,4612122919274463854624),(1339,4612172460519766851616),(1342,544759509646406076895413289100),(1344,3383679),(1345,1013428127551529110),(1348,1387141674135953433),(1349,1387144422915022873),(1350,119858781192347),(1352,14430027923),(1356,3416405),(1360,3514721),(1361,1265567026333163540),(1365,8043685748527271575685),(1367,1040449725517078678),(1368,1035953266741813289),(1371,1035942826683719814),(1372,7933005284632488460420),(1374,160950945671151468505186172948),(1378,1067478469435760772),(1380,120960709206164),(1384,1139527817807241364),(1385,1117010915222388856),(1386,1044947826982305928),(1387,3416373),(1389,1153060606586618013),(1391,1535774206540029981),(1392,382843355278901268),(1393,968389382095757447),(1394,1013428126947205273),(1402,4464440867097980248089),(1405,563003283292266521),(1406,169882935853116),(1407,4612100382582011887636),(1408,8523364153085176357026),(1410,176475643224084),(1414,138555311251631),(1415,102762421323924269040902169),(1420,4612100385331395133472),(1421,2629913),(1428,1044952225297277064),(1430,1126026365982359730),(1433,16980582632),(1434,66498779337604652276875317),(1435,968382232652865668),(1436,11806488200064138469401),(1439,3726625148993387438105),(1440,257520848090832965900962103304),(1442,16912449657),(1443,138555311210687),(1444,8560302678328783478946),(1447,229256563753020),(1448,4612122918174146920480),(1449,1139531116677685405),(1450,9335097462319832735945),(1451,1139514621251829917),(1452,13134550210372281212969),(1453,229254349103172),(1454,12986944728737324933137),(1456,1139536614907257008),(1457,124259512541371),(1459,1153045214095073440),(1460,124808999780502),(1462,2398355985748044546068),(1463,1040457423105220809),(1466,1035937873579024425),(1468,66498779238544706425299091),(1472,4612100396326712680473),(1473,2150098845719447346883892655210500),(1474,3394583744670089814024),(1475,8301958157964865118341),(1476,4612122914324849532953),(1477,563000535318700052),(1482,118207634505854),(1483,549697972062271710891632468118),(1485,569517405582612531626422485140),(1486,10330613552982870114321),(1487,89464237222577360865640456),(1488,62870636653085369849487502),(1489,9335174023512558469308),(1491,9150598491986426708088),(1492,1044962122310688903),(1495,1387155418031357977),(1496,1013428127752511641),(1497,10201538584),(1498,14610298737421724516418),(1504,18135842811238431282331656),(1505,30528513220547232219209748),(1507,257515709381291294091886379016),(1510,29319845686869884097691656),(1516,1044961021390258340),(1521,127008962560166),(1523,118207835963539),(1524,154487558414356),(1528,122060220809369),(1529,16711139392),(1533,229252201357332),(1540,10330505466592283009046),(1546,1265562078530797588),(1547,4612122919271846379549),(1551,4685909879623765975069),(1552,1139534415615606868),(1553,4464580475937247068192),(1556,4686035998006323879967),(1557,27808430103891370167140360),(1558,7785431311701242953865),(1559,257520848090801439051752808456),(1560,138003139313814),(1563,206716306792489),(1565,25994340227052891329839108),(1567,123709488275615),(1568,6493974569610265034833),(1572,12987079838376621940768),(1574,12986944727088862855199),(1575,118211795796118),(1577,3579091739247865233428),(1580,120960709206212),(1582,67102725648525156399890567),(1584,5192871331630129752722565481676976),(1585,127008023158919),(1590,120960574963845),(1591,8449631216137508806790),(1592,1139528917520589001),(1593,9150589481488032718968),(1594,76473708644076886600966264),(1595,11806208975237504294929),(1598,62871559003799854209179781),(1599,127008761307337),(1601,123160269267102),(1602,8301967182756440096913),(1603,8523395679382683246727),(1606,12987070831176964505632),(1607,11806208974137992618001),(1609,262472305868950137102397882384),(1611,9445872506201683009693),(1613,9445872513898264404125),(1614,74961555258889419034435704),(1615,9150553421901131186296),(1617,8560329705424642711685),(1620,990910129817288852),(1622,32038895664264827462058000),(1623,262470492148165809933201719312),(1628,118211594543254),(1629,9445795942808457445521),(1630,117112082899092),(1634,999917328870719647),(1637,13134545706772720951337),(1647,10330316306611035054088),(1648,16712007905),(1649,9335011874131408052381),(1655,1139527817807241369),(1656,1139528917520195737),(1658,8560257636834548449415),(1663,8302034745000006516893),(1664,11806488200064943775769),(1665,38388006873149807557607455),(1667,120960574529683),(1669,1013428127551135879),(1672,76472675527316920062967965),(1677,16980582601),(1680,7563957791726800871560),(1682,11806353092076257116189),(1684,381133864946563473257242248670869387993113),(1687,97867676172351),(1688,122060489285782),(1693,139103724937380),(1694,27918278760),(1695,1008928926910234782),(1698,1139548160517439581),(1702,7859249834636969386117),(1703,27808430090378922017587208),(1708,1139540462862344349),(1710,981889732597473426),(1711,4503234731599910820776388678795406),(1712,122060220711065),(1714,14647012049144898576388),(1715,38386973855492673059938324),(1716,15436030054),(1717,127008962699471),(1721,9298059812248247607377),(1723,1531292599292960788),(1724,12986944727637813633041),(1725,999917328870719511),(1726,102266460979345),(1727,8191322730618124664967),(1728,38388006873149805678551069),(1730,1040455223679312073),(1731,1071984268623061157),(1734,14899929235),(1736,15436071033),(1737,1884281),(1738,954848886466486293),(1740,123709823656081),(1741,122060220833945),(1742,549710364806472495737670254724),(1747,84627943648308485461057558),(1751,1139534415213011140),(1753,1139534415213011077),(1758,56494056015493839417948360825565659140),(1762,14905541226988472623148),(1763,17614238560735380225243086713983975468),(1764,1071986468787331217),(1769,3568263527607189246879915393821370851401130001),(1774,93091014645392451370721300),(1778,67103315863271821324558481),(1784,119688268305299409180672066),(1785,1387177408666705956),(1788,141304223744096),(1789,129757876101316),(1793,2576128492272046993798201755557932),(1796,14905446628856040955950),(1802,1004404982089474194),(1803,106115691282594),(1807,9150287705672744869909),(1812,9150598491985956544632),(1813,9150598490336890331256),(1815,1139534415548121233),(1817,9445795929614452129967),(1821,1013431426018943123),(1829,2535563671855448907461402672087084),(1835,141304223694912),(1836,9335169517714511872120),(1839,70126220708120952191574166),(1841,702630816807034901),(1842,3726625148993387438100),(1846,10330613552982870097937),(1852,1878056573507805204),(1858,314465182650125865319953457184),(1860,41210530509533317509903960959219826808),(1863,1139540462795194525),(1868,11806488200064071442464),(1874,10330469431197724491796),(1881,1153060608063275196),(1882,1265567024185417748),(1883,30528070408617470642561044),(1885,9445777927860393476271),(1888,4464440851152645595156),(1889,5192923323297210192445077604974737),(1892,66498779238544706290983045),(1896,67405252188283597323616392),(1899,1139534415614607388),(1900,1026935627428962436),(1904,89464347903048400192700433),(1905,1031444175731146949),(1907,9445872503453373489309),(1912,76472970819349935096955080),(1914,1387212595857367081),(1917,9150485859658302169097),(1925,84626320150167019860426769),(1926,1008921229388414992),(1927,9445746396066402181280),(1929,30527775260712291088408584),(1936,15089733919008555704326),(1938,968380034703474847),(1942,1040435979473903751),(1944,122406174444903459155230726),(1948,1040449725517078681),(1950,4612172460519162552345),(1957,16711950537),(1959,8707908152267560771760),(1960,11806208974137992667153),(1961,1013429776952729726),(1962,1134976381840236629),(1963,12987070831176427577376),(1965,16711983329),(1967,77379960363500629437038785),(1970,1135031365005623451),(1976,69823915677937124003561619)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755261 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18ec41d83c70b49 0x90c30a8ae502c2 0x18f42a0820c814f 0xa1a0acc75d131a) (w 0x3bc0c380d7059a 0x75e0568d210096 0xc9c1a585ed03a9 0x105c05681d7082e)) (q (w 0x2620eaca5d128e 0x1f9c34a86451752 0x6244788a4b1482 0x43439186e115ae) (w 0xcd45b68503102a 0x75446d821718ee 0x2e1c2a084010b2a 0x17cc309820d14be))) (q (q (w 0x29741e280a7128e 0x262204cc24302b2 0x18ec29a85411396 0xe4404cc2430132) (w 0x16a400f8a3500be 0x26cc1d2405f80f2 0x297c2f78946814f 0x240c08d83c30c2a)) (q (w 0x30fc50b41d5924e 0x249c00f8a350b86 0x120a0ebc07900be 0x1d742ff81a509ce) (w 0x29740eb812883c7 0x249c481811b03c6 0x7c51a805f03aa 0x15c2094c5a900f2)))) (q (q (q (w 0x1bc41a941d7889e 0x2dc0e6808f0e66 0x285c265894d1b66 0x18dc30786130eba) (w 0x78c10686d502b2 0x9a40e240b7801a 0xcd410d8abd04c6 0x16420e2c8db082e)) (q (w 0x1bc4384821b864e 0x14fc10d870c8483 0x71210dc6d50482 0x225405b821b024e) (w 0x251c36a81410802 0x834104824b0c6e 0x5643ae86130c2a 0x249c1e1841703c6))) (q (q (w 0x4a402f85a9016f 0x56600f8079146a 0x10c3ab85070255 0x204c3e88a8103d2) (w 0x260408a81250366 0x251c107840116da 0x7c51a85f30c2a 0x4a40ba83c314a2)) (q (w 0x249c0ac8a5d0b8a 0x4a46cd807900be 0x56452e85c3142e 0x297c03c805f124e) (w 0xe3c36f401f80f2 0x7da021c01f0002 0x4443f2878b14e2 0x265c43b886f023e))))) (q (q (q (q (w 0x17e2948b5d1006 0x286a03cc3cd04c9 0x7c5f941159eaa 0xf9c02440438086) (w 0x3022092c5a9139e 0x1f0428585091af6 0x194c35b887f0e16 0x3b9c07041298cd2)) (q (w 0x85437781291496 0x25443ed89471312 0x5142a7865519c6 0x325c36283e71d66) (w 0x9545028c9b0e66 0x2904134800d1482 0x273c51a85a9024a 0x7641ec4125803e))) (q (q (w 0x11747718b370822 0xbac17a86bd0e62 0x7c2d480490d9e 0x1ee456b800d0a9e) (w 0xd45028077030a 0x2812094c01f139e 0x2c04080412b9d6e 0x406564856f18da)) (q (w 0x46c0948a410256 0x16a40928927043e 0x10c2a78903146a 0x153c0804125801a) (w 0x395c0924101801a 0xe2c4e74125803e 0x332095c01f0253 0x3a2066c40918e6)))) (q (q (q (w 0x4941c540e98452 0x49600f8043139e 0x236a066c0ab0199 0x385c1d18159863e) (w 0x1eac0248a410716 0xf9c48181230b52 0x49450b85b9124e 0x7c02189cf146a)) (q (w 0x103c1004125801a 0x8cc0b4819716f2 0x2ae42c341b3801a 0x716006866f0366) (w 0x281446d8efb185d 0x76412282c083b3 0x2423384ef156e 0x321c05980d28013))) (q (q (w 0x18a41708cc5081a 0x6cc119854f006a 0x1e2c00e86408167 0x15c41a825d0fca) (w 0x119c10281b7178e 0x331420681711162 0x294403b868d03c2 0x9a44a3854f13d6)) (q (w 0x19bc64f81c4803b 0x2cc520801d140a 0x18144a382330366 0x16a42f986230c4a) (w 0x16dc50b801f139e 0x321a00ec5bf124e 0x2ce2a781670c32 0xcf2069cc5d1989)))))) (q (q (q (q (q (w 0x341198545015a 0x6dc07488da836f 0x1a1c20680d318e6 0x8cc2a780b31496) (w 0x18a464f8035140a 0x6cc14f8ca88167 0x18a4059825d026a 0x144c13689888167)) (q (w 0x331428c82050336 0x8cc2a7840d02e2 0x7163378a0481d3 0x3a41708c870c9d) (w 0x285c2df89270a9e 0x16a400f89cf0b6e 0x186430d80f681d3 0x1c4114805e83d3))) (q (q (w 0x17c5718a0480bf 0x7a417081b711b6 0x27ac52880e918e6 0x740598a410a9e) (w 0x285c2df89270256 0x240c0928a5d0b6e 0x16a451a801f139e 0x16fc49382070086)) (q (w 0x49452e85b7142e 0x3102059c043146a 0x7645a0824506a2 0x12040288a4b0d0e) (w 0x119c502807700ae 0x196c55b8f4e80af 0x1f6c0b386610cb2 0x6740cf8ca91eca)))) (q (q (q (w 0x97409a835d17ce 0x18a4569858900ae 0x15e006854f006a 0x1bb428e84270e11) (w 0x162423380091682 0x2600683e30912 0x213c074cdf30439 0x1ee43de8ad714e2)) (q (w 0x19400481511812 0x3b240528a7d0986 0x17c46d824506a2 0x273c2d480770d1a) (w 0x153c4f58a51003e 0x29041348947042a 0x16dc50b81430016 0x71452e85bf124e))) (q (q (w 0x249c2db8a170b52 0x1e0a004ca5d0b7e 0x16a402b800915a6 0x16fc493801f139e) (w 0x4ac00e85b7142e 0x240c0598947042a 0x10c0928a5d146a 0x1a5432283708013)) (q (w 0x1c1a02bc7231496 0x196432d85150a16 0x32a47b287db0cc2 0xd745f3819d033e) (w 0x2b4c02b825d026a 0x15e006854f0c52 0x2941eb8e1503a5 0x50c00582451d92))))) (q (q (q (q (w 0x236c02f81c48017 0x2e4f58a510016 0x12f43f18aa113bd 0x47c0888f210ee2) (w 0x294401e87230ede 0x1dc134821513d6 0x145c768403d8d1a 0x26c09a819f0c3e)) (q (w 0x9141a8803d04ba 0x2944244805f11b6 0x240c4a38ad313d6 0x67c0ca403d946a) (w 0xa2c4b58ab900bf 0x2b4c01e8a050b0a 0x320c02b8a410016 0x273c2d480b30012))) (q (q (w 0x249c2d685bb003e 0x16dc50b854f0b7e 0x49452e812b003a 0x340218a351206) (w 0x1d0a004c04314be 0x3672005c60f0c26 0x31b42b881d7057e 0x258200ec00d0a9e)) (q (w 0x151c50b86430b86 0x8c52e85a90996 0x229c7af403d8ed2 0x18dc52086b704d2) (w 0x240c525801d0016 0x1324493802314ba 0x92021c76909ce 0x55c3b8809d0886)))) (q (q (q (w 0x1f743fe817b02a6 0x9a44bb82d10f72 0x183c00582951482 0x236c0218669003a) (w 0x366427389470412 0xf3c50b823f0992 0x16a449385c30236 0x1da40118a5d13d6)) (q (w 0xf4502812b00ee 0x240c004801f139e 0x960cd8518803b 0x2a6416d86d302b5) (w 0x19ac1e987b90342 0x236c01289470422 0x48c00c89d71312 0x29046b586450d2a))) (q (q (w 0x9242648a17167e 0x3450289030ed2 0x1ee454c815a8087 0xd4446d82110cd6) (w 0x251c2a086d10e1a 0x19140218615041a 0x2cfc52081ed0d2a 0x9242648a170246)) (q (w 0xf4502812b003a 0x16a44e789030ed2 0xe3c004c009003e 0x7c00480011116) (w 0x160c2d089888013 0xe34004401d9972 0x93200fc01f139e 0xe5400f403d8ed2))))))) (q (q (q (q (q (q (w 0x175424140098012 0x14a45e6401f8bce 0x10e50288db1df6 0x15e1de83cd0fd5) (w 0x12fc641837503f1 0x11bc55540658a9e 0xdd40468453098e 0x288c54c8dbc814b)) (q (w 0x16f470140b390de 0x21dc3d78d250c5a 0x1efc3e08ad71036 0x4961e1822b0f72) (w 0x1bc61d80fb0f95 0x4947528185007e 0x46c1e1822b183e 0x2944004857914be))) (q (q (w 0xe2c4e7892713d6 0xfe5028a351206 0x21dc31682e50c65 0x1efc3e08a711036) (w 0x2d4c05a406f8f72 0xc3c0a9860c8257 0x1f04210817f030a 0xf041628877103a)) (q (w 0x79c20086050346 0x18046e341438456 0xffc1fd83630bee 0x2c6445b8a7316a2) (w 0x4ac52e83c50e82 0x240218143128e 0x281411589eb14a2 0x169c255849282a7)))) (q (q (q (w 0x21dc43887c1105e 0x236c77d8d790a52 0x27ac2bc81dd0256 0x35940c1415b940a) (w 0x2ce4187860d0fd6 0xb1443b881d0f82 0x18140d183c1076e 0x67e11581e70802)) (q (w 0x56e2f4882102b5 0x64c46d85d50169 0x1dac1e28b510a52 0x67c4a3815b14ba) (w 0x54c086811f0222 0x8ac4f58a510012 0x297c5028a35139e 0x30ac21c862e816b))) (q (q (w 0x14144c48061015a 0x6b4118826f0d42 0x297c0a1894702e2 0x48c5c4804314ba) (w 0x27ac00480b5142e 0x281451a89cf0456 0xfe481838b007e 0x1e0c52e85f3182d)) (q (w 0x307c4a3817118ea 0x2d64e7822b14be 0x2405a86bf142d 0x2d608d89cf0786) (w 0x161409a879500bd 0x2941458ad305c2 0x3405a89270a9e 0x1bfc1638a6a80bf))))) (q (q (q (q (w 0x18cc6248511099e 0xb7c0d385690c5a 0x2b5c54c881b10ee 0x8ac3dc87bf0f82) (w 0x1bfc53540a58246 0x149c06f881d06c6 0xb0c316863310ae 0x18c0358c3b0166)) (q (w 0x24c0528767030a 0x242bc81dd16a6 0x122411589eb14a2 0x18e5c48a5d0246) (w 0x18c035cd67128d 0x17c50b812314be 0x249c4e7822b0012 0x28d4481803f016a))) (q (q (w 0x5c4761403f8716 0x395c4a389cf0476 0x297c52e81a3024a 0x1ee43e089ab10ee) (w 0x1dc53381850be6 0x29440048a050086 0x28d410f803f13d6 0x10e00689030236)) (q (w 0x17e01a8eb51481 0x5440808cb90809 0x353456940638a9e 0x174c20281951972) (w 0x1c446d854b0202 0xfc031805f02f6 0x46c51a821f0a9e 0x249c0218c711206)))) (q (q (q (w 0x2bf4168405f801a 0x9a402f8a5d079e 0x249c02180351482 0x10e01f89030012) (w 0x251c52f82150d2d 0x6d202fc00d19c6 0x1cf47ab87b30612 0x213c43b80790726)) (q (w 0x1ef43e08ad714e2 0x6142fb86010f72 0x392031c07714ce 0x179c0db4093881a) (w 0x11cc12e80d318e6 0x81c1378171081a 0x2ce46d82330a9e 0x297c03180d38452))) (q (q (w 0x17c52e89eb14a2 0x28d401f8043140a 0x297a06fc0091206 0x37c4a3821500c6) (w 0x24502805f14ba 0x28d448189eb14a2 0xb8202fc043007e 0x81c145884506ea)) (q (w 0xdd464f40638a9e 0x1c8c5258809108a 0x2f9c12e40df8a9e 0x7469f837512d6) (w 0xa2c03287831972 0x3ad40bd401d8a9e 0x11bc29884a700c2 0x544569837508a6)))))) (q (q (q (q (q (w 0x37c4a38215003a 0x17c01a8a4114be 0xfc51a8903139e 0x9f452f405f8086) (w 0x206c43b86330a3e 0x299c0c287bf0f82 0x29440048a0500ee 0x2972032c22b13d6)) (q (w 0x18c4a38c2904aa 0x240c02f806514be 0x17e021803f146a 0x120c10285130b11) (w 0x7841bc85e718e6 0x18cc5a88871076a 0x774502854f0012 0x2ca032c171040e))) (q (q (w 0x43420680650a52 0x338c52e8233140a 0x273c069800d139e 0x326c019846080cb) (w 0xf9c0248d591952 0xce4a885e91cae 0x1494391846d0925 0xc2426c86cb0962)) (q (w 0x3c8444480571056 0x20bc60481571aca 0x21c41e687c10fca 0x68c2d78a7710ee) (w 0x85403b811f0c0a 0x251c0198a5d14be 0x242bc8a0500ca 0x273c08689eb14a2)))) (q (q (q (w 0x85415281a28067 0x14c4332864e8093 0x74569837508a6 0x28d40198a5f01be) (w 0x18cc315827c803b 0x78440b88710c5a 0x242f48a5f040e 0x281411589eb14a2)) (q (w 0x207413e403383ba 0x2d4453988b70a3e 0x297c02bc3c50e82 0x2944004803314ba) (w 0xce502822b13d6 0x12443b8157012d 0x297c032c22b0346 0x281403b8033128e))) (q (q (w 0xce4f58a510012 0x29740318c29128d 0x740198ad114be 0x10c02f810d0222) (w 0xfc51a89030a9e 0xce5f4866a803b 0x17e10f80438246 0x98404981591481)) (q (w 0x17c09180db076a 0x297472b89cf0012 0xfc4818a350ce2 0x297a04bc01d142e) (w 0x28d404b894702f2 0x25e00e8a171206 0x17c04b84170169 0x285c51a803f0012))))) (q (q (q (q (w 0x24a02fc903003a 0x25e4e78e5707ce 0xac0cc834905b5 0x29941b7809b03a2) (w 0x151405686d10096 0xae006835107d2 0x9bc04dc1ad0905 0x369c0a8802b0167)) (q (w 0x297412b83b517d2 0x8a44a388db012e 0x29040218209042a 0xfc0048a05167e) (w 0x7450b8123146a 0x273c02f89271206 0x10340b880748057 0x133c30081b480eb))) (q (q (w 0x1cf43e286331892 0x2a6453888770ad2 0x33204bc7b90f82 0xd441f480f318fa) (w 0x54446d80610a96 0x48c3b38e6d030a 0x25a05ac00d0466 0x2405a87b91cf2)) (q (w 0xf3452f812313d6 0xc2c3ab409784ae 0x126415686e1195a 0xa8403082630502) (w 0x3241f483b30512 0x7f42f98c731e4a 0x22f4206851906ba 0x2452084070fba)))) (q (q (q (w 0xc5c52f890314a2 0x5a40cb823318fa 0x152c4e783510f26 0xc3c3ab40b591b6) (w 0x1841568cad0616 0x31cc79283e90512 0x22f428c835d0be6 0x2d41348e790fba)) (q (w 0x152c1a88793032e 0xf3404b822911b6 0x1d452e8257077a 0x28d401f8a5114be) (w 0x240c00e8a170246 0xac4e7805f124e 0x68c203886e8057 0x24015894714be))) (q (q (w 0x240c00e8a17146a 0x10e11580428057 0x1d6137850501f1 0x25e10188db038e) (w 0x2d609180091061 0x1ee4736807511b5 0x240218097076a 0x2d40918b8914ba)) (q (w 0xac1158a5f00d6 0x285c091805f124e 0x28d44818009003a 0xcac071401d807e) (w 0x2740bd8d6503be 0x190a015c18f00e2 0x1d847878ba71c56 0x3bec66f403f849e)))))))) (q (q (q (q (q (q (q (w 0x19b44fa404391b6 0x1541c0405f998a 0x1562778cc50e32 0x1ae54183c70905) (w 0x2d5a038c00d05b5 0x341ed4075801a 0x2d600683dc812f 0x652064c00d0869)) (q (w 0x340f240cd801a 0x37e0068e1681a7 0x397a071c00d172d 0x3435d40e5801a) (w 0x3e6006865481e7 0xfaa080c00d1a21 0x345a44135801a 0x54e0068de48287))) (q (q (w 0x30b20acc00d1ee1 0x346be415b801a 0x2ee00680ba82d3 0x1732057c00d015d) (w 0x3411b4179801a 0x64e0068ab8831f 0x120cac00d03dd 0x342194005801a)) (q (w 0x3600682e2832f 0x2974004869d124d 0x240c00e89cf0046 0x1e2c54489028333) (w 0xf3c0048741116e 0x3bc1918dc8833f 0x182405e40ef8096 0x27c23281b50806)))) (q (q (q (w 0xe4c3a28191013a 0x1f440dd81bf00f2 0x1edc3e48ad714e2 0xf3c08d817b0f72) (w 0x1e0c4b3800a80f3 0x24324807902a2 0x8c52e89eb14a2 0x251c481812900ee)) (q (w 0xfc46d8209047e 0x1da42648249124e 0xaa03cc01d139e 0x1e240dd81bf01ba) (w 0x1ff43ff879f0f7e 0x1dc134869905a2 0x297a015c3cf0236 0x249c0158a4100f2))) (q (q (w 0x251c104824911b6 0x2411f84c9007e 0x297448189eb14a2 0x744e787690046) (w 0x257a015ca050252 0x1c4241805f05f2 0x166c54681ab00aa 0x80410283f5074e)) (q (w 0x1034049863f190a 0x251c2a683510c2a 0x544104820b11b6 0x1ee46d3866b1096) (w 0x8c00481af1062 0x48c00e89cf0ed2 0xac50b8b3f1482 0xfe0948903140a))))) (q (q (q (q (w 0x8144c48d6b00a9 0x10340b880250e9e 0x2cfc52087690c2a 0x240c502802b142e) (w 0xfc49382490252 0x10a02fc01d139e 0x48c00480d917d2 0x251c481802b142e)) (q (w 0x35ac327404380be 0x1b4405680ee80f3 0x2761a8854d0492 0x8344eb80791c51) (w 0x1da402188db013a 0x2cfc520801d139e 0x240c502802b142e 0x17c01f89270252))) (q (q (w 0x9241f2402b94be 0x273c3b4802b0332 0x7542c1402b803a 0x285c2a78db3129e) (w 0x285a01fc02b003a 0x2c0f140439702 0xd3c46d405f8bb6 0x1ee429a81550e1a)) (q (w 0x285c1d486c11cb2 0x743ae86cf00be 0x127450289030056 0x340c61f894680f3) (w 0xf0c476801d0012 0x27652f802b124e 0x2403c8a5d0086 0xac49383c31206)))) (q (q (q (w 0x281456f8b0e80f3 0x27452e409f9206 0x27c50b803f013b 0x2449380791482) (w 0x1d741d4403f8056 0x2cd203cc5e300fe 0x74004854f0bba 0x2974021802b078a)) (q (w 0x7400480790087 0x1e601f89030056 0x48c21f8c15039d 0x240c004807f142e) (w 0x2904021802b003a 0xac004803f00f2 0x285a01fca051206 0x7540f140338066))) (q (q (w 0x27400e802b0bb6 0x249c476811b0066 0x240c01f802b0012 0x285c0af8a5e8067) (w 0xac00e85e300fe 0x2401980430066 0x2e2019c9030056 0xec25786670a92)) (q (w 0x14f4046845504ee 0x2d5438a81f88077 0xac569806b03aa 0x14f401d801d0066) (w 0x7401984cb0296 0x168c066847c8077 0x22e201fc75d034a 0x94430a80c302f2)))))) (q (q (q (q (q (w 0x263401d803f069e 0x105c3ae8547085e 0x7401984cb0056 0xec4568a5c8077) (w 0x742658a17124e 0x72201dc0331206 0x285c01589030bc6 0xec00e80330996)) (q (w 0x10e11a85748077 0xec03ccb8b14b9 0x285c091802b0012 0x240c00e80330996) (w 0xc6c0a186f08077 0x2d843548b6f0b02 0x27600e80330a8e 0x1e5c07d8f0b0141))) (q (q (w 0x1b34442888d0eda 0x194c222844705de 0x1a7c5258ccb051e 0x9a409189eb0cfa) (w 0x39640ea80c2813f 0x6ec0df809f0286 0x213c0c687bf0f12 0x29046ee87fd0ffe)) (q (w 0x48c0048739013a 0x7401984cb142e 0xf0c476803b1206 0x249a01dc02b124e) (w 0xee01d8a5d033e 0x285c01585e302bd 0xcc01d8a5f0996 0x285c0918079003a)))) (q (q (q (w 0x7401580330996 0x97200ec0091206 0x31b4047402b82b2 0x15410240338ca2) (w 0x15609e84568077 0xf1c11c8d5f0075 0x35842778d8d02ca 0x153c202803280f3)) (q (w 0x59c02a802a8067 0x72015c54f0eee 0x23e4e78055871a 0x742ed80b714bd) (w 0x18ac40a827c813b 0x295c418877d0c5a 0x7204fc127044a 0x143c01940a18722))) (q (q (w 0x366c0158c4f035a 0x79c04f8947142e 0x29444f5800914be 0x249c04783c3140a) (w 0x59405081ed146a 0x2402b402b803a 0x8945028a5113d6 0x28d404780a1124e)) (q (w 0xae52f802b14ba 0x297c52e820f1a05 0x2461f809d128e 0x23c01589270786) (w 0x396437580d08067 0x23c3ae8a5f016e 0x2760f6801d0056 0x10e4131869517b1))))) (q (q (q (q (w 0x2fc2788aff1482 0xf1c50b8989024e 0x240b2803305da 0xac49383c3140a) (w 0x7b404780a1003a 0x1162015c09d14ba 0x1aa422683b30116 0x6e40ad81b08067)) (q (w 0x9640b081ad155e 0x167438a8c7e813b 0x27423a81651e72 0x74015809d83da) (w 0x243449889ec813f 0x27c2a381ed04b2 0x2622015c01d0056 0x2ea04fcc730db6))) (q (q (w 0x3a3a05bcb9b0aae 0x27a05cca410d9e 0x32e464e409f82c2 0x2f60d6854f02ba) (w 0x8bc0f682991481 0x2fe00e802b19e2 0x281405080410039 0x285c05f8041946a)) (q (w 0x273c015801d19e2 0x5d405e40bf80aa 0xaac24940bd82c2 0x119c21c851d00d2) (w 0x29a42c486670e1a 0x162c2aa819b0da6 0x2944639898901e6 0x1b4465d4069864e)))) (q (q (q (w 0x10c2034c32700d2 0xa1c4f684e91192 0x1c340b4834b02ee 0x27c3688545015a) (w 0x1e2c03485f507ee 0x1d04315876b116e 0x35ac08b8161045e 0xdc426f886f105a)) (q (w 0x4341e282b711b6 0x2451a89cf1716 0x7401580bd142e 0x7b434a864514ba) (w 0x285c0208a4114be 0x1544e780bf017a 0x284502802b003a 0x29746148a5e80ab))) (q (q (w 0x28d4015801d19e2 0x1a60478055128e 0x34c188849b1b0d 0x2e433983d31bf6) (w 0x1b844738d3b0d9e 0x79c1628a5d076a 0x86430284011852 0x297c52086450d2a)) (q (w 0x285c0208a411ad6 0x7b4015800900d2 0x23c02a8947146a 0x2641768e288083) (w 0x10401e89cf0142 0xae0f6802b003a 0x27b201ec01d013a 0xf46c2890d03e2))))))) (q (q (q (q (q (q (w 0xac12c84750d3e 0x36a00ec01d03da 0x23cc48c802b8786 0xee0b8803a807b) (w 0x18b2020cb1b04f9 0x5fc43781510876 0x179c21b405597f6 0x156449c406998b2)) (q (w 0x26661f8940811f 0x184c00585d90905 0x2760918d4e8017 0x286a005c00b1b35) (w 0x284204fca611712 0x72050ca3b167e 0x2cfc50640b9871e 0x71c5d140bd945a))) (q (q (w 0x405c888a817f 0x1efc0be40b9803a 0xc92068c7ff0f06 0x1c8c48340d39702) (w 0x15c52640d991fa 0x61202bc9e5149e 0x1dc1158a670082 0x2cc4a440418a3e)) (q (w 0x32f4494806506ae 0x43408d811108ae 0x27bc5308d730082 0x1dc2bc811d0a9e) (w 0x32e42ea861e81b7 0x2b2449587830166 0x3024086811b02a2 0x237c037836500aa)))) (q (q (q (w 0xf1439189f301fe 0x1a1c295852901b6 0x15747ad800100ae 0x4743538b330a9e) (w 0x120a059c22b0af2 0x32e414f805b04fe 0x1e0c6278173035a 0x24e458c817107ee)) (q (w 0x28245038c29078a 0x153c000822b0166 0x16e27186a71666 0x313c169829f00d1) (w 0x340449f81710f06 0xf143a088b7103a 0x2ccc02d8a39064a 0x1a9c7ad80010a9e))) (q (q (w 0x1060208bcc80b7 0x8ac4f28a110246 0x8ac020406980ee 0x2fc468404180ee) (w 0x2ce0918d951276 0x1043dc85cf13b1 0x79c15b80b3030a 0x2e8c1da80770456)) (q (w 0x2cc5c28a1a8167 0x47427180770456 0x1a2059c57900b6 0x2cc04f80bf8e46) (w 0x138c0008579023a 0x71c467409f80b6 0xed40f382031272 0x2e240918a071746))))) (q (q (q (q (w 0x27c50489f7007a 0x1c0a01ec05b09c6 0x1ee437781551e1a 0x17ac2eb88310906) (w 0x2e8c367810f00ea 0x27448f86a70eb2 0x3d6c50689fb00ee 0xf450688d701a6)) (q (w 0x3642718f5b00b6 0x2e24503403d8002 0x24d4092405b93ee 0x1dc60480491212) (w 0x5440b8808f0456 0x14157801102e6 0x188400484e30002 0x15a002c0b9003a))) (q (q (w 0x400482af0e46 0x1de2024c01d0456 0x4446e287dd051e 0x2bfc58c8b4f023e) (w 0x9a434086c9078a 0x28044ff89fd140e 0x4002804913aa 0x2400e84e3007a)) (q (w 0x3022002c0b90456 0x32e4530815100de 0x43449580e70022 0x291403b8eb71e26) (w 0x153c00289f31412 0x2400e84e3007a 0x1605c822b0c42 0x71c13781f30ea9)))) (q (q (q (w 0x35e432988d10d8a 0x24ec259887710fe 0x444507806504d2 0x8ac02081231b2a) (w 0x2782020c68700ee 0x1a402089d9167e 0x138c01e8001055e 0x1d6405c80050012)) (q (w 0x74000886d003a 0x16c08e80be8083 0x138c00085790082 0x14004801d0172) (w 0x286c59f8a448083 0x1402080499412 0x7405c84e3007a 0x3c4c49140058012))) (q (q (w 0x4fa020ca3b01ea 0x28b401080578bb6 0x863ac87390aba 0x4600e8011123d) (w 0x4402bc07f00ad 0x402080211e26 0x4600e87390aba 0x865178c3f1285)) (q (w 0xa32020c0991459 0x37cc1b4826b16b2 0x104134861d04ce 0x21ec68080210d0e) (w 0x47440e87e50f16 0xf143a088b71162 0x15e403b8011064a 0x4600e80010012)))))) (q (q (q (q (q (w 0x862ae873900ad 0x8419283c51a05 0x13241048c3f1272 0x444ff89fb0ec6) (w 0x74271803d0002 0x4600280b90012 0x157400e85dd0205 0x46c06882d08083)) (q (w 0x104078892b0c6a 0x841348209064a 0x291403b87630992 0x445278a091472) (w 0x74271803d0002 0x4600280b90012 0x27449083310395 0xed43d04021941e))) (q (q (w 0x23fc24184010282 0x11a427388d11276 0x10648d8ed70cf6 0x1e2411e83971275) (w 0x1ffc27b8b6711a2 0x10f4194832f066a 0x6f434c8ddd1842 0x6bc1e1811b020e)) (q (w 0x9a459f89d90082 0x19f408e80a10042 0x1dc05e822319c2 0xf420b80010af2) (w 0x21b2010c75909c6 0x24ea010c0210002 0x1d8c5c088d10fee 0x1d8c3fb4041817a)))) (q (q (q (w 0x1044fd88cf1272 0x22dc40e8c8f1a02 0x8419283c50e82 0xf400280110092) (w 0x2e4004801d09c6 0x4665c8650800b 0x74000800501b1 0x28445c48a4c800b)) (q (w 0xf637989d28043 0x286407e83a118a5 0x2e2437b40418456 0x2c3400b40418082) (w 0x52426282a9168e 0x120c0038b290052 0x21140318783035a 0xd43238d1b02e2))) (q (q (w 0x153c358828b0002 0xd742e5861e800f 0xb843c18cb91a0e 0x307c494886906ae) (w 0xa2c3108a611292 0xda479840178a9e 0x1f943c58aff051e 0x22dc13486811b8a)) (q (w 0x250449a89430212 0x8ac6148b190e82 0xa3c5c14057878a 0x1f7408884230892) (w 0x1a044bb8055102a 0x252c037806d04d2 0x15c52789f3148a 0x4740038017078a))))) (q (q (q (q (w 0x42bc80350c8e 0x8ac31084e31a36 0x23740528e6c802f 0x3f4015892903f6) (w 0x12244f78a1914c2 0x346c2bc811d09c6 0x2e240f5402b802e 0x346c00080210056)) (q (w 0x346c00b8041002e 0x24fc4058d02802f 0xf1426580071472 0x2832003cd1b064a) (w 0xc940038f4b1702 0x2405c84e3002e 0x36400e80051a36 0x741ca801d0002))) (q (q (w 0xdfc06282048003 0x1e000837a800b 0x263b48ebb0329 0x2438686d301bd) (w 0x392004c7690d2a 0x2140644017852e 0x4c41b0401d80f6 0x2e8402580d68043)) (q (w 0xa1c1f982f30156 0x20c170402b83b6 0x232c0034041811a 0x60008a2b0002) (w 0x21c03e40558e4a 0x16e2a2848280af 0x402a85fd000d 0x2d742f981c08003)))) (q (q (q (w 0x40098a1a800f 0x408d837c80ab 0x5442338c4e80cb 0x43421c818115ea) (w 0x1a603b894d1b5e 0x286a037c71d0001 0x1c84000407d929a 0x8a429480068107)) (q (w 0x28340338a0a800f 0x8a40c240878002 0x2d4c0b7408f80e6 0x28e40098a2a8133) (w 0x243a009c0011436 0x176c6d9894f014e 0x1d7402f807f12de 0x27661f854f0912))) (q (q (w 0x61446f80610709 0x320c402408f811e 0x12545ca846108ce 0x4ac1c28061005a) (w 0x6c21c812d11be 0x28c115892b011e 0x28e407f89d31a76 0xe2c2a788d514c2)) (q (w 0x20cc45287c10912 0x14fc000872b1146 0x4c515855d052e 0x291200dc489149e) (w 0x12941d48a1b0666 0xe2c46a875d013a 0x14fc14b8a2b14c2 0x1224037801b149e))))))))) (q (q (q (q (q (q (q (q (w 0x6e000872b1136 0x73438687330019 0x36cc02f8ac51db2 0x266c3ae8daf0bb6) (w 0xea2006c67d0912 0x34ea016c75d11ce 0x28e202fc9dd01fe 0x17c2ae84a100ce)) (q (w 0x17e000848914c2 0x2984006802d13b9 0x12240008a4f00be 0x1c84000801b0e3a) (w 0x119c5f1400d8002 0x10e41588af50512 0x1b3c69d8dfb04c6 0x22943f280770d1e))) (q (q (w 0x1bb4070401b986e 0x3e47598ee70906 0x1d7c0a2895107ce 0xb649089c70bd2) (w 0x4cc347806d1081 0x18743e080770912 0x1e2c13483690fca 0x17e0008c37114a)) (q (w 0x24244628ef50125 0x4043d580de80cf 0xa8c3af80670bd2 0x17c10482150452) (w 0x22943c58729005a 0x194000801b186e 0x28e4522805f0456 0x4c5308a4f0036)))) (q (q (q (w 0x4006868f00de 0xb60378a2b0912 0x122400d80690091 0x461b88a50f82) (w 0x293c530802d1456 0x36041800d00de 0xa7c64381b305c1 0x1a5400f862905fa)) (q (w 0x6e2a78d6b0c8a 0x13541f0816d002d 0x1cc003401f8a7e 0x3a2003c8a31542) (w 0x6c0038a4504d2 0x154495894b0a9e 0x274c24480650bf2 0x1a3c51589f314b2))) (q (q (w 0x22943c587e500ee 0x1a9461b889b14e2 0x94241401b8002 0x35ac338892b0032) (w 0x185411f80491436 0x1da4037800d0912 0x408d895c8033 0xc642a68008804b)) (q (w 0x48c760821111be 0x92426480491436 0x644a580251256 0x1a9400d8a390ed2) (w 0x3424489d31456 0x26000806f149e 0x1c15d805711bd 0x5c103872b068a))))) (q (q (q (q (w 0x5c449580ff13ba 0x28ac29f84890a9e 0x2bec5c48087003e 0x28e40008a4f0912) (w 0x6613984a2800f 0x644ee8bfb1a79 0x5c450d80170246 0x12240038a2b187e)) (q (w 0x4527853f078a 0x1c45b18ee2800f 0x286c07f84d50cc6 0x19141498d6b0a7e) (w 0x2f042468ae0802f 0x5c09184a304c6 0x27cc52c809513ba 0x1c4a582131456))) (q (q (w 0x452784890a7e 0x1ca41514007878a 0x340048007082e 0x4390800100de) (w 0x262ed81e2800f 0x1e000871f000d 0x2eca006c37105c1 0x182a003c001000e)) (q (w 0x1bc35240178386 0x10a42eb83148033 0x1e6c387892b00ea 0xcfc54588d50e4e) (w 0x1e2c5048475052e 0x293c29f872b114a 0x1bc5308a2b0002 0x2e5200dc0070032)))) (q (q (q (w 0x11d440481190c96 0x2a643268bae803f 0x9609187b915ae 0xb61da85a90851) (w 0x48c115836718a6 0x158c016841e8093 0x1ffc56b8855102a 0xe042f983f70092)) (q (w 0x943b38151100a 0x1c5400f8a1b0246 0x19e4522870f0e2e 0x8ac14b83af067e) (w 0x298400d867d0032 0x293c0038a0908ea 0x2a44020401f80de 0x7c51c85470316))) (q (q (w 0x1bc5278a0908ea 0x6e003801b0cfa 0x1c8400d806f1455 0x2345ca401b8002) (w 0x274a00fc809032e 0x1bc113800100a6 0x400d80070e52 0x6c5a280008037)) (q (w 0x28e42658a1a8037 0x31f417040259412 0xb611d8351062e 0x6e000871f0035) (w 0x2e24515801f1435 0x1c5278a090032 0x4390806f0036 0x7e2a5802c8033)))))) (q (q (q (q (q (w 0x66000871f0031 0x1da4265847518c1 0x28ac1a68b6f0a8e 0x274c0038a090ae6) (w 0x1bc6c880191472 0xb600087210002 0x1bc012c0251455 0x48c0418019000e)) (q (w 0x5c467f806a8083 0x14e2658a2a8093 0x1bc51c80071412 0x286a02bc0190106) (w 0x6c02b805f8ce2 0x2da419f405780de 0x13e42b9847502a2 0x10c4a582131b26))) (q (q (w 0x286c5158b8b0b52 0x28e402b892b00a6 0x20c020806f1412 0x1c00c802d078a) (w 0x291200cc01b0002 0x1cac6c9868b16de 0xb6000856b0f76 0x2824016891113a5)) (q (w 0x48c012402d8002 0x1bc00c801b005a 0x28aa012c621000e 0x252c57d892b00c6) (w 0x1061cc8000805b 0x186413183b30905 0x7c3c5816b175e 0x11d46b588df10ae)))) (q (q (q (w 0x1ee46c98e6d1aee 0x274c0208a45080e 0x28ac08a81231712 0x1ce44a5802d1436) (w 0x457d892b1412 0x32bc6b28b9c803f 0x18b43198603176a 0x25dc167873b0d8e)) (q (w 0x1f04550806d0736 0x1cac452889b1146 0x296401a8a450d16 0x8540008a0913e6) (w 0x180c1d8402d803e 0x21bc6298e6d191a 0x1041e684070f72 0x45409182571e7a))) (q (q (w 0x7c10a802d1436 0x1c0128a390e72 0x1c8403780190036 0x1e0008bb30002) (w 0x1a00cc17100d5 0x1bd4000401b8722 0x584082809a803f 0xb62a0800e804b)) (q (w 0x6945b385a50c85 0x19c453040359bf2 0x1ba45f381928083 0x366c30f8d3f0b42) (w 0x81c07b898a8087 0x1674285855080a7 0x32e402940579906 0x14e0d6854f009a))))) (q (q (q (q (w 0x298402183c91411 0x153c6278cef1972 0x59400d817511de 0x252c10c811d000e) (w 0x10e0008a390af2 0x23bc31884d11ba5 0x18e10c800702ea 0x34c441b84cd0199)) (q (w 0x18c2f986030b0e 0xfe41e08e09189a 0x245440e8aa107fa 0xcd445288a31846) (w 0x286c01888df0e56 0x5d4477804300aa 0x47400381650036 0x28e42bc894b0432))) (q (q (w 0x34fc2b840318002 0x5942a78d9b1972 0x49c13d4043800e 0x10c031ca1b0d12) (w 0x451c80311256 0x20402b89e88063 0x4bc09c80550326 0x1c0b2869b0276)) (q (w 0x82021c0311472 0x594000854f0e5a 0x1a2413d4021800e 0x10c02bc0211436) (w 0x451c8031021a 0x62402980128063 0x5940ba822f00ba 0x15e44e98031000e)))) (q (q (q (w 0x32f4241401380de 0x1c0b2854f1972 0x28e4009892b00c6 0x44e98031035a) (w 0x4e003816500de 0x314c1da8d4514c1 0xcd411689150672 0x13941ac85f311be)) (q (w 0x120c0c389e91862 0x97c02a8a1b0326 0x1a6c09d812f0272 0x400d817511de) (w 0x4340038165035a 0xc4009810d00ae 0x403789d31472 0x14dc18e800e8027))) (q (q (w 0x2cb2018c0070486 0x6c00386c30066 0xd742ab819d1216 0x2044f1898b04b2) (w 0x6241e3817500d6 0x4c00381650486 0x28642c68ee08087 0x16a42f188dd140e)) (q (w 0x6c1da83c5004e 0x18ea013c0070486 0x1c572883b005a 0x178c04c402d8c2a) (w 0x29842f1803480a7 0x1c1218621078a 0x12543a4887c80ab 0x7d423380310056))))))) (q (q (q (q (q (q (w 0x3c5488e3b015a 0x2dc03d82ed1316 0x3d4446f8f5305b2 0x2294451881d1066) (w 0x1540218a09186e 0x400d81751296 0x5940c48061078e 0x1bc00380130486)) (q (w 0xa24697841c801f 0x1f9454c82b3004e 0x229444d8335103a 0xb8405d8c3711be) (w 0x1446c687191412 0x30fc30a8bb100ba 0x184037800f15ca 0x400d81650312))) (q (q (w 0x3e00380130486 0x9e00d8b051ea1 0x5a4216835b1a5d 0x3ac02588ab064e) (w 0x9c46f8f53015a 0x252c0868a61078a 0x90c0c3800100de 0x342c0b183c7002a)) (q (w 0x4bc09c82e10026 0x178401a8007001e 0x188403783c7002a 0x58c0098d0b0486) (w 0x3c097813905c2 0x1784016402b800e 0x58c01583c7002a 0x4bc09c82e11a16)))) (q (q (q (w 0x1c0098243001e 0x184c637871a801f 0x2a446c6835d0aae 0x5439981a8802b) (w 0x20c42d48e2e802b 0x23c40058a448057 0x20547318ad71436 0xf1c00d8221004e)) (q (w 0x1c49583c302ca 0xa243ee8b9e805b 0xeac522838112ee 0xd745f3800b0352) (w 0x21433882e11436 0x624504806100f6 0xf1c495801b0122 0x2e003824b02ca))) (q (q (w 0x237c005802100bd 0x252c49583c3005a 0x434731807c8017 0x291400a8be6805b) (w 0x1ec0428e6505c2 0x2440c48a1b1412 0x5941e3801b129a 0x56003824b005a)) (q (w 0x286c395802b1135 0x237c12580150042 0x2c530802d004e 0x1bc4a5892b0786) (w 0x3c00380130002 0xbb41f880d48017 0x56c0ff80791aba 0x6c0c48d7f003a))))) (q (q (q (q (w 0x5841e38d8d0472 0x1c30a8bf10e32 0x27d428987cc802b 0x36340ff8d5d040a) (w 0x32c2528040803b 0xa422d8f53005e 0x1c6443c814d003a 0x2fc400a83c71436)) (q (w 0x1bc4958c3f1b1a 0x2b940b082390c2a 0x1c009800f0016 0x15b2005c0011072) (w 0x40288081009e 0x1672007c01b000e 0x161c009c4ad0a16 0x1c0b1867d08ee))) (q (q (w 0x35ac2ce4015801e 0x545ba89170902 0x1c0b180010036 0x766b48000802b) (w 0x1c04582e104b2 0x8600d80010d0a 0x9e045825905c1 0xa60138ca30aed)) (q (w 0x6c00086850039 0x11d40098842803b 0x19f400a8021003a 0x19f40078cf48027) (w 0x560198ab0801f 0x19f4035800f0052 0x1c0b2801b0002 0x400a8006803b)))) (q (q (q (w 0x11d456a40158036 0x940078015004e 0x59433e801d0026 0x1bc504400f800e) (w 0x6c000800f0d1e 0xe3400340018016 0xe1c000c01f0002 0x402c8d92800f)) (q (w 0x2c02c864e8017 0x20fc0058a5f0002 0x441f400b8002 0x4e0008278801f) (w 0xdda00ac0010705 0x409b401b8002 0x7e0008372803b 0xd52010c001028d))) (q (q (w 0x41f640258002 0xa60008096804f 0x2132015c0010169 0x43d8402d8002) (w 0xc60008542805f 0x2282019c00110bd 0x446940358002 0x10e00089128083)) (q (w 0x1ea2025c0010269 0x4190404f8002 0xe000800280a3 0x127a000c001090d) (w 0x11fc28d4055842e 0x15e30b86eb019e 0x1202cc32514b9 0x14e402d4005847a)))))) (q (q (q (q (q (w 0x84170405b81da 0xc4000401d803a 0x2c38e80071206 0xa9a010c00f0aa6) (w 0x392c25e83bb0882 0x8202ec5c10b62 0x106414140218e4a 0x3c52040418082)) (q (w 0x38ca02fc00b0e3a 0x1d74252874b0a6a 0x179424140618056 0x3d2c11185e3005e) (w 0xac1a08060805f 0x1c007890280c3 0x17fc00c40638e3a 0x2a4438a800c8033))) (q (q (w 0x1a7c6518475015e 0x834061400d8a8e 0x1d742f1802715b6 0x31c1a0805a80cb) (w 0x13b400e8251009a 0x25342648ef10056 0x6942a7896f1b5e 0x2f0a015c00b0eba)) (q (w 0x5d45028e1f11da 0xf601e89ce809b 0x42c0c780a90325 0x6a42be801f007e) (w 0x12c02189750682 0x12940a085ff0daa 0x1d740d28a8300d6 0xdc00d401f804a)))) (q (q (q (w 0x50406684a70072 0xde3ae81a50a8e 0x18406182750419 0x7c5698089006e) (w 0x151c4c6806504a2 0x188402c875d1e96 0x185400c401f804a 0x663108059003e)) (q (w 0x1dc3ec810d0081 0x10c502885d087e 0x1440178033142e 0x5d403f85e3004e) (w 0x285a00fc00b0eba 0x9e007805f009a 0x16402f801f0056 0x105c00c80010c42))) (q (q (w 0x9a00fc02102ea 0x7c30a80530012 0x5d420b80010032 0x26010862100b2) (w 0x18c00480230079 0x84310871d00b2 0x193a004c71d1342 0x25c200cc021001a)) (q (w 0xbdc63b401f8a42 0x7c1ea4023887e 0x205c1898a81105e 0x15463b85031026) (w 0x7e200805f066a 0x9e5028aa30cd5 0x7c0908609002d 0x84310888f07a2))))) (q (q (q (q (w 0x25c200fc40100c6 0x2a04417875709fa 0x1fac1cf8813102e 0x1dc0ab8d6500ba) (w 0x12da015c4010212 0x3043db848b09fa 0xbe02f843f0306 0xac6f883291d09)) (q (w 0x1dc02f802f1aca 0x5c060402b8802 0x48401586090916 0x16c42e0801f004e) (w 0x1dc4f580210c42 0x1c74502843f00c6 0x140a00bc05f0212 0x1fac1df881f0626))) (q (q (w 0x10040ab8d650ef2 0x30ac08981210b26 0x1fac40a8e98803f 0xeec0848d6516b6) (w 0x324a015c4011632 0x60c06087b90f5a 0x7c30486070056 0x30ac01183bb0242)) (q (w 0x42420080171632 0x1dc4f580210c42 0x1c74502843f00c6 0x2174000801900be) (w 0x13c50b8015139e 0x2403181750042 0x5e38e8947023a 0x15c400e8c630c9d)))) (q (q (q (w 0x16a42e18a170a9e 0x544e740199b02 0x5c493820b0032 0x2438e8063128e) (w 0x18540244017801e 0x2c41704019846a 0x38c74481db00ae 0x43452583f10052)) (q (w 0x8d401280270e46 0x18542d480030042 0xb461f8a1702e2 0x7601080190002) (w 0x127c44780451875 0x54c7148e88803f 0xed400f88db04de 0xc4f586151632))) (q (q (w 0x8d40ee8015139e 0x8400c8a050002 0x38c009801a803f 0x3cb414e82e10052) (w 0x7c1fb89f50076 0x30ac08681210226 0x281403b843f003a 0xb411a80010032)) (q (w 0x285c0b880250c2a 0x273c0018021187e 0x340024013802a 0x1f04110866b11b6) (w 0x22dc4fa8001103a 0x170c58c874107ee 0x4c4938e1f0796 0x30fc4e78a170006)))))))) (q (q (q (q (w 0x18540ba8015004a 0x18c00b800f0042 0x1602f80090e3a 0x1a04502800d1495) (w 0x17c00280010d1a 0x19f4670871d0042 0x1c744ce8021000a 0x2601a80058e4a)) (q (w 0x2c00087210061 0x5e0078a5e8027 0x4e00280090026 0x1450484cb0ad5) (w 0x140098a39002e 0x274a00cc0051436 0x4c51c401b802a 0xf1c0084013800a))) (q (q (w 0x54437a800b0a9e 0x43445287c10306 0x1dc24487a7186e 0x40018a450d1a) (w 0x286c00b800b000a 0x1400480130032 0x28e2004c0050036 0x400580050062)) (q (w 0x1452f8721006a 0x28240068d928023 0x31dc296400d800a 0x30ec3ba8d29108e) (w 0x60c1788113008e 0x3b040a7856704ce 0x344b88077087e 0x1f9441980030592)))) (q (w 0x226c451881d0f82 0x1c483872b114a 0x1c8451580110c42 0x29144e98a5f0d16) (w 0x240008a5913e6 0x54007800b000a 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h58 h59 h64 h91 h92 h108 h120 h122 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755261 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3570,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z773,Z4108,Z773,Z773⟩,Z1563,Z2390⟩,⟨⟨Z176,Z3795,Z176,Z176⟩,Z930,Z1811,Z2651⟩,⟨⟨(R u65 Z440 65),Z3935,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1111 85),(R u37 Z1969 37),(R u120 Z2903 120)⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4015 u127 127),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R (R u91 Z1393 91) u123 123),(R (R Z2217 u108 108) u123 123),Z3331⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3632,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z791,Z4126,Z791,Z791⟩,(R (R Z1631 u28 28) u64 64),Z2435⟩,⟨⟨(R Z270 u5 5),Z3862,(R Z270 u5 5),(R Z270 u5 5)⟩,Z985,Z1850,(R u120 Z2680 120)⟩,⟨⟨Z474,Z3953,Z474,Z474⟩,(R u85 Z1170 85),Z2018,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z654,Z4036,Z654,Z654⟩,(R u21 Z1455 21),(R u101 Z2317 101),Z3397⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3670,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z814,Z4145,Z814,Z814⟩,Z1727,(R Z2486 u108 108)⟩,⟨⟨(R Z323 u5 5),Z3886,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1048 21),(R u101 Z1890 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z502,Z3973,Z502,Z502⟩,(R u120 Z1218 120),(R u120 Z2051 120),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z698,Z4068,Z698,Z698⟩,Z1511,Z2346,Z3439⟩⟩,⟨⟨⟨Z141,Z3746,Z141,Z141⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z4167 u127 127),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1761,(R Z2589 u122 122)⟩,⟨⟨Z374,Z3918,Z374,Z374⟩,(R u21 Z1078 21),(R u101 Z1932 101),Z2806⟩,⟨⟨Z545,Z3995,Z545,Z545⟩,Z1288,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3306⟩,⟨⟨Z736,Z4087,Z736,Z736⟩,Z1539,Z2370,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3603,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z777,(R Z4113 u127 127),Z777,Z777⟩,Z1582,Z2402⟩,⟨⟨Z180,Z3813,Z180,Z180⟩,Z936,Z1818,Z2661⟩,⟨⟨(R u65 Z450 65),Z3940,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1130 21),(R u101 Z1985 101),(R u120 Z2909 120)⟩,⟨⟨(R Z613 u108 108),Z4021,(R Z613 u108 108),(R Z613 u108 108)⟩,(R u92 (R u91 Z1424 91) 92),(R Z2222 u123 123),Z3337⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3641,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z795,Z4131,Z795,Z795⟩,Z1646,Z2450⟩,⟨⟨Z286,Z3868,Z286,Z286⟩,Z1002,Z1867,(R u120 Z2685 120)⟩,⟨⟨Z479,Z3959,Z479,Z479⟩,Z1187,Z2029,Z3052⟩,⟨⟨(R Z668 u69 69),Z4040,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u85 Z1482 85),Z2329,Z3417⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3692,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z819,Z4149,Z819,Z819⟩,Z1734,Z2541⟩,⟨⟨Z334,Z3900,Z334,Z334⟩,(R u21 Z1057 21),(R u101 Z1898 101),Z2771⟩,⟨⟨Z506,Z3979,Z506,Z506⟩,(R u120 Z1223 120),Z2055,Z3199⟩,⟨⟨Z709,Z4072,Z709,Z709⟩,Z1515,Z2354,Z3452⟩⟩,⟨⟨⟨Z151,Z3752,Z151,Z151⟩,Z898,Z1773,Z2594⟩,⟨⟨Z400,Z3922,Z400,Z400⟩,(R u21 Z1082 21),(R u101 Z1936 101),(R Z2829 u56 56)⟩,⟨⟨Z551,Z3999,Z551,Z551⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R Z2143 u44 44) u58 58),(R u120 Z3310 120)⟩,⟨⟨Z748,Z4093,Z748,Z748⟩,Z1543,Z2374,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z782,Z4117,Z782,Z782⟩,(R u91 Z1591 91),Z2412⟩,⟨⟨Z185,Z3823,Z185,Z185⟩,(R Z962 u27 27),(R Z1839 u44 44),(R Z2668 u56 56)⟩,⟨⟨Z462,Z3944,Z462,Z462⟩,(R u21 Z1140 21),(R u101 Z1996 101),(R u121 Z2940 121)⟩,⟨⟨Z622,Z4025,Z622,Z622⟩,(R u92 (R u91 Z1428 91) 92),(R u37 Z2291 37),Z3372⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3656,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z805,Z4135,Z805,Z805⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z290,Z3876,Z290,Z290⟩,(R Z1013 u28 28),(R u37 Z1873 37),(R u120 Z2690 120)⟩,⟨⟨Z489,Z3964,Z489,Z489⟩,Z1194,(R u120 Z2043 120),(R u121 Z3137 121)⟩,⟨⟨Z677,Z4044,Z677,Z677⟩,(R u85 Z1493 85),Z2335,Z3427⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3710,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z824,Z4156,Z824,Z824⟩,Z1752,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨(R Z347 u69 69),Z3907,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u85 Z1064 85),(R u37 Z1907 37),(R u120 Z2791 120)⟩,⟨⟨Z512,Z3983,Z512,Z512⟩,(R u120 Z1228 120),(R u121 Z2096 121),(R Z3207 u122 122)⟩,⟨⟨Z718,Z4077,Z718,Z718⟩,Z1520,Z2359,Z3460⟩⟩,⟨⟨⟨Z158,Z3760,Z158,Z158⟩,Z921,Z1797,Z2639⟩,⟨⟨Z404,Z3927,Z404,Z404⟩,(R u85 Z1103 85),(R u101 Z1940 101),(R Z2858 u127 127)⟩,⟨⟨(R u91 Z557 91),Z4003,(R u91 Z557 91),(R u91 Z557 91)⟩,(R u92 Z1325 92),(R (R Z2166 u108 108) u122 122),Z3319⟩,⟨⟨Z754,Z4100,Z754,Z754⟩,Z1547,Z2379,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3617,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z787,Z4122,Z787,Z787⟩,Z1608,Z2421⟩,⟨⟨Z190,Z3854,Z190,Z190⟩,Z972,(R Z1844 u44 44),Z2676⟩,⟨⟨Z470,Z3949,Z470,Z470⟩,(R u85 Z1156 85),(R u101 Z2000 101),(R u121 Z2944 121)⟩,⟨⟨Z647,Z4031,Z647,Z647⟩,(R u92 Z1440 92),(R u101 Z2310 101),Z3384⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3663,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z810,(R Z4140 u127 127),Z810,Z810⟩,Z1712,(R Z2482 u108 108)⟩,⟨⟨(R Z297 u69 69),Z3880,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u92 Z1029 92),(R u37 Z1879 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z496,Z3969,Z496,Z496⟩,(R Z1206 u56 56),(R u120 Z2047 120),Z3158⟩,⟨⟨Z693,(R Z4049 u127 127),Z693,Z693⟩,Z1503,Z2342,Z3433⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3716,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z4160 u127 127),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1756,Z2570⟩,⟨⟨Z353,Z3911,Z353,Z353⟩,(R u85 Z1069 85),(R u37 Z1911 37),(R u120 Z2795 120)⟩,⟨⟨Z519,Z3990,Z519,Z519⟩,(R u121 Z1271 121),(R u121 Z2109 121),(R u120 Z3301 120)⟩,⟨⟨Z722,Z4081,Z722,Z722⟩,Z1530,Z2366,Z3503⟩⟩,⟨⟨⟨Z164,Z3776,Z164,Z164⟩,Z926,Z1801,(R Z2645 u123 123)⟩,⟨⟨(R u1 Z411 1),Z3931,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1107 85),(R u37 Z1959 37),(R u120 Z2893 120)⟩,⟨⟨Z576,Z4011,Z576,Z576⟩,(R u92 (R u91 Z1369 91) 92),Z2170,Z3325⟩,⟨⟨Z765,Z4104,Z765,Z765⟩,Z1556,Z2386,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3598,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z774,Z4109,Z774,Z774⟩,Z1573,Z2391⟩,⟨⟨Z177,Z3800,Z177,Z177⟩,Z932,Z1813,Z2655⟩,⟨⟨(R u65 Z441 65),Z3937,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1112 85),(R u37 Z1970 37),(R u120 Z2906 120)⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z4016 u127 127),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u92 (R u91 Z1421 91) 92),(R (R Z2219 u108 108) u123 123),Z3333⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3633,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z792,Z4127,Z792,Z792⟩,(R (R Z1632 u28 28) u64 64),Z2437⟩,⟨⟨(R Z272 u5 5),Z3863,(R Z272 u5 5),(R Z272 u5 5)⟩,Z989,Z1851,Z2681⟩,⟨⟨Z475,Z3954,Z475,Z475⟩,(R u85 Z1171 85),Z2020,(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨Z656,Z4037,Z656,Z656⟩,(R u21 Z1461 21),(R u101 Z2320 101),Z3399⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3689,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z816,Z4146,Z816,Z816⟩,Z1728,(R Z2487 u108 108)⟩,⟨⟨(R Z326 u5 5),Z3895,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1049 21),(R u101 Z1891 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z503,Z3974,Z503,Z503⟩,Z1220,Z2052,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z700,Z4069,Z700,Z700⟩,Z1512,Z2348,Z3445⟩⟩,⟨⟨⟨Z146,Z3747,Z146,Z146⟩,Z883,Z1762,(R Z2591 u122 122)⟩,⟨⟨Z378,Z3919,Z378,Z378⟩,(R u21 Z1079 21),(R u101 Z1933 101),Z2823⟩,⟨⟨Z547,Z3996,Z547,Z547⟩,Z1305,(R (R (R Z2140 u41 41) u44 44) u58 58),(R u120 Z3307 120)⟩,⟨⟨Z743,Z4088,Z743,Z743⟩,Z1540,Z2371,Z3514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3606,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z778,Z4114,Z778,Z778⟩,(R u91 Z1584 91),Z2404⟩,⟨⟨Z182,Z3816,Z182,Z182⟩,Z942,Z1831,Z2662⟩,⟨⟨Z455,Z3941,Z455,Z455⟩,(R u21 Z1131 21),(R u101 Z1986 101),(R u120 Z2910 120)⟩,⟨⟨Z618,Z4022,Z618,Z618⟩,(R u92 (R u91 Z1425 91) 92),Z2276,Z3339⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3651,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z796,(R Z4132 u127 127),Z796,Z796⟩,Z1656,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z287,Z3873,Z287,Z287⟩,Z1008,(R Z1868 u108 108),(R u120 Z2686 120)⟩,⟨⟨Z481,(R Z3960 u127 127),Z481,Z481⟩,Z1188,(R Z2034 u56 56),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R Z669 u69 69),Z4041,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u85 Z1487 85),Z2330,Z3418⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3694,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z821,Z4151,Z821,Z821⟩,Z1749,Z2554⟩,⟨⟨Z335,Z3901,Z335,Z335⟩,(R u21 (R Z1059 u5 5) 21),(R u101 (R Z1904 u69 69) 101),(R Z2776 u56 56)⟩,⟨⟨Z508,(R Z3980 u127 127),Z508,Z508⟩,(R u120 Z1224 120),(R u120 Z2056 120),Z3204⟩,⟨⟨Z711,Z4073,Z711,Z711⟩,Z1516,Z2355,Z3454⟩⟩,⟨⟨⟨Z152,Z3756,Z152,Z152⟩,Z899,Z1774,Z2627⟩,⟨⟨Z401,Z3923,Z401,Z401⟩,(R u21 Z1084 21),(R u101 Z1937 101),(R u120 Z2838 120)⟩,⟨⟨(R u91 Z554 91),Z4000,(R u91 Z554 91),(R u91 Z554 91)⟩,(R (R Z1313 u25 25) u58 58),Z2152,(R Z3313 u127 127)⟩,⟨⟨Z749,Z4097,Z749,Z749⟩,Z1544,Z2375,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3614,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z783,Z4118,Z783,Z783⟩,(R u91 Z1596 91),Z2413⟩,⟨⟨Z186,Z3824,Z186,Z186⟩,Z969,(R Z1840 u44 44),(R Z2672 u56 56)⟩,⟨⟨Z463,Z3946,Z463,Z463⟩,(R u21 Z1142 21),(R u101 Z1997 101),(R u121 Z2941 121)⟩,⟨⟨(R Z643 u5 5),Z4026,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u92 (R u91 Z1429 91) 92),(R (R Z2299 u41 41) u61 61),Z3373⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3658,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z806,Z4136,Z806,Z806⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z291,Z3877,Z291,Z291⟩,(R Z1014 u28 28),(R u37 Z1874 37),(R u120 Z2691 120)⟩,⟨⟨Z491,Z3966,Z491,Z491⟩,Z1196,Z2044,(R u121 Z3138 121)⟩,⟨⟨Z678,Z4045,Z678,Z678⟩,Z1496,Z2339,Z3428⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3712,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z829,Z4157,Z829,Z829⟩,Z1753,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨(R Z348 u69 69),Z3908,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u85 Z1065 85),(R u37 Z1908 37),(R u120 Z2792 120)⟩,⟨⟨Z513,Z3984,Z513,Z513⟩,Z1229,(R u121 Z2100 121),(R Z3209 u122 122)⟩,⟨⟨Z719,(R Z4078 u127 127),Z719,Z719⟩,Z1521,Z2361,Z3467⟩⟩,⟨⟨⟨Z159,Z3762,Z159,Z159⟩,Z922,Z1798,(R Z2641 u123 123)⟩,⟨⟨Z405,Z3928,Z405,Z405⟩,(R u85 Z1104 85),(R u101 Z1941 101),(R u120 Z2887 120)⟩,⟨⟨(R u91 Z558 91),Z4004,(R u91 Z558 91),(R u91 Z558 91)⟩,(R u92 Z1326 92),(R (R Z2167 u108 108) u122 122),Z3321⟩,⟨⟨Z755,(R Z4101 u127 127),Z755,Z755⟩,Z1548,Z2382,Z3545⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3618,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z788,(R Z4123 u127 127),Z788,Z788⟩,(R Z1627 u28 28),Z2426⟩,⟨⟨Z191,Z3859,Z191,Z191⟩,(R u91 Z979 91),Z1845,Z2677⟩,⟨⟨Z471,Z3950,Z471,Z471⟩,(R u85 Z1159 85),Z2009,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z648,Z4032,Z648,Z648⟩,(R u92 Z1446 92),(R u101 Z2311 101),Z3385⟩⟩,⟨⟨⟨Z87,Z3665,Z87,Z87⟩,⟨Z811,Z4141,Z811,Z811⟩,Z1723,(R Z2483 u108 108)⟩,⟨⟨(R Z298 u69 69),Z3881,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1038,(R u37 Z1880 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z498,Z3970,Z498,Z498⟩,(R u120 Z1215 120),Z2048,Z3178⟩,⟨⟨Z694,Z4065,Z694,Z694⟩,Z1504,Z2343,Z3434⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3733,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z4161 u127 127),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1757,Z2573⟩,⟨⟨Z365,Z3915,Z365,Z365⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1912 37),Z2796⟩,⟨⟨Z521,Z3992,Z521,Z521⟩,(R u121 (R u91 Z1274 91) 121),Z2112,Z3302⟩,⟨⟨Z723,Z4082,Z723,Z723⟩,Z1532,Z2367,Z3506⟩⟩,⟨⟨⟨Z172,Z3778,Z172,Z172⟩,Z927,Z1808,(R Z2646 u123 123)⟩,⟨⟨(R u1 Z417 1),Z3932,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1108 85),(R u37 Z1960 37),(R u120 Z2897 120)⟩,⟨⟨(R Z586 u28 28),Z4012,(R Z586 u28 28),(R Z586 u28 28)⟩,(R u92 (R u91 Z1372 91) 92),(R (R Z2192 u41 41) u44 44),Z3326⟩,⟨⟨Z770,Z4105,Z770,Z770⟩,Z1557,Z2387,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3599,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z775,Z4111,Z775,Z775⟩,(R Z1579 u27 27),Z2392⟩,⟨⟨Z178,Z3810,Z178,Z178⟩,Z933,Z1814,Z2656⟩,⟨⟨(R u65 Z443 65),Z3938,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1128,(R u37 Z1971 37),(R u120 Z2907 120)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4017,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R u92 (R u91 Z1422 91) 92),(R (R Z2220 u108 108) u123 123),Z3334⟩⟩,⟨⟨⟨Z61,Z3635,Z61,Z61⟩,⟨Z793,Z4128,Z793,Z793⟩,(R u92 Z1644 92),Z2439⟩,⟨⟨Z284,Z3864,Z284,Z284⟩,Z995,(R Z1865 u108 108),Z2683⟩,⟨⟨Z476,Z3955,Z476,Z476⟩,Z1180,Z2022,(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨(R Z665 u69 69),Z4038,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u85 Z1475 85),(R u101 Z2322 101),Z3412⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3690,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z817,(R Z4147 u127 127),Z817,Z817⟩,Z1729,(R u121 Z2516 121)⟩,⟨⟨Z331,Z3896,Z331,Z331⟩,(R u21 Z1050 21),(R u101 Z1894 101),Z2753⟩,⟨⟨Z504,Z3975,Z504,Z504⟩,(R u120 Z1221 120),(R u120 Z2053 120),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z701,Z4070,Z701,Z701⟩,Z1513,Z2349,Z3446⟩⟩,⟨⟨⟨Z149,Z3749,Z149,Z149⟩,Z894,Z1763,(R Z2592 u122 122)⟩,⟨⟨Z379,Z3920,Z379,Z379⟩,(R u21 Z1080 21),(R u101 Z1934 101),Z2824⟩,⟨⟨(R u91 Z548 91),Z3997,(R u91 Z548 91),(R u91 Z548 91)⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),(R (R (R Z2141 u41 41) u44 44) u58 58),(R u120 Z3308 120)⟩,⟨⟨Z746,Z4089,Z746,Z746⟩,Z1541,Z2372,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3608,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z779,Z4115,Z779,Z779⟩,(R u91 Z1585 91),Z2408⟩,⟨⟨Z183,Z3817,Z183,Z183⟩,Z943,Z1834,Z2663⟩,⟨⟨Z459,Z3942,Z459,Z459⟩,(R u21 Z1132 21),(R u101 Z1988 101),(R u120 Z2911 120)⟩,⟨⟨Z619,Z4023,Z619,Z619⟩,(R u92 (R u91 Z1426 91) 92),(R u37 Z2278 37),Z3341⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3653,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z797,Z4133,Z797,Z797⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z288,Z3874,Z288,Z288⟩,(R Z1010 u28 28),(R Z1869 u108 108),Z2687⟩,⟨⟨Z484,Z3962,Z484,Z484⟩,Z1190,(R Z2035 u56 56),(R u92 Z3096 92)⟩,⟨⟨(R Z670 u69 69),Z4042,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u85 Z1488 85),Z2332,Z3422⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3696,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z822,Z4152,Z822,Z822⟩,Z1750,Z2557⟩,⟨⟨Z343,Z3903,Z343,Z343⟩,(R u85 Z1060 85),Z1905,(R Z2777 u56 56)⟩,⟨⟨Z510,Z3981,Z510,Z510⟩,(R u120 Z1226 120),(R u120 Z2057 120),(R Z3205 u122 122)⟩,⟨⟨Z715,Z4074,Z715,Z715⟩,Z1518,Z2356,Z3456⟩⟩,⟨⟨⟨Z155,Z3758,Z155,Z155⟩,Z903,Z1791,Z2630⟩,⟨⟨Z402,Z3925,Z402,Z402⟩,(R u21 Z1085 21),(R u101 Z1938 101),(R u120 Z2839 120)⟩,⟨⟨(R u91 Z555 91),Z4001,(R u91 Z555 91),(R u91 Z555 91)⟩,(R (R Z1314 u28 28) u58 58),Z2161,Z3317⟩,⟨⟨Z751,Z4098,Z751,Z751⟩,Z1545,Z2376,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3615,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z784,Z4119,Z784,Z784⟩,(R Z1603 u127 127),Z2415⟩,⟨⟨Z187,Z3825,Z187,Z187⟩,(R u91 Z970 91),(R Z1842 u44 44),(R u120 Z2674 120)⟩,⟨⟨Z465,Z3947,Z465,Z465⟩,(R u21 Z1143 21),(R u101 Z1998 101),(R u121 Z2942 121)⟩,⟨⟨(R Z644 u5 5),Z4027,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u92 (R u91 Z1430 91) 92),(R u101 Z2304 101),Z3375⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3660,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z807,Z4138,Z807,Z807⟩,(R u101 (R u65 Z1703 65) 101),Z2465⟩,⟨⟨Z293,Z3878,Z293,Z293⟩,(R Z1015 u28 28),(R u37 Z1875 37),(R u120 Z2692 120)⟩,⟨⟨Z492,Z3967,Z492,Z492⟩,Z1199,(R u120 Z2045 120),(R u121 Z3150 121)⟩,⟨⟨Z690,Z4047,Z690,Z690⟩,Z1500,Z2340,Z3430⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3713,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z830,Z4158,Z830,Z830⟩,Z1754,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨(R Z349 u69 69),Z3909,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1066 85),(R u37 Z1909 37),(R u120 Z2793 120)⟩,⟨⟨Z516,Z3987,Z516,Z516⟩,(R u121 (R u91 Z1265 91) 121),(R u121 Z2102 121),(R Z3210 u122 122)⟩,⟨⟨Z720,Z4079,Z720,Z720⟩,Z1525,Z2362,Z3491⟩⟩,⟨⟨⟨Z160,Z3763,Z160,Z160⟩,Z924,Z1799,(R Z2642 u123 123)⟩,⟨⟨Z406,Z3929,Z406,Z406⟩,(R u85 Z1105 85),Z1957,(R u120 Z2888 120)⟩,⟨⟨Z565,Z4007,Z565,Z565⟩,(R u92 Z1328 92),(R Z2168 u122 122),Z3322⟩,⟨⟨Z759,(R Z4102 u127 127),Z759,Z759⟩,Z1551,Z2383,Z3546⟩⟩⟩,⟨⟨⟨⟨Z35,Z3619,Z35,Z35⟩,⟨Z789,Z4124,Z789,Z789⟩,(R (R Z1628 u28 28) u64 64),(R Z2429 u127 127)⟩,⟨⟨Z258,Z3860,Z258,Z258⟩,(R u91 Z980 91),Z1847,(R u120 Z2678 120)⟩,⟨⟨Z472,Z3951,Z472,Z472⟩,(R u85 Z1167 85),Z2011,(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨Z650,(R Z4033 u127 127),Z650,Z650⟩,Z1447,(R u101 Z2313 101),Z3394⟩⟩,⟨⟨⟨Z88,Z3666,Z88,Z88⟩,⟨Z812,Z4142,Z812,Z812⟩,Z1724,(R Z2484 u108 108)⟩,⟨⟨Z305,Z3882,Z305,Z305⟩,(R u21 Z1044 21),(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z500,Z3971,Z500,Z500⟩,Z1216,(R u120 Z2049 120),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z695,Z4066,Z695,Z695⟩,Z1507,Z2344,Z3436⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3742,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4165,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1758,Z2583⟩,⟨⟨Z369,Z3916,Z369,Z369⟩,Z1076,(R u37 Z1913 37),Z2797⟩,⟨⟨(R Z538 u27 27),Z3993,(R Z538 u27 27),(R Z538 u27 27)⟩,(R u121 (R u91 Z1277 91) 121),Z2117,(R u120 Z3304 120)⟩,⟨⟨Z724,Z4084,Z724,Z724⟩,Z1533,Z2368,Z3509⟩⟩,⟨⟨⟨Z173,Z3780,Z173,Z173⟩,Z928,Z1809,Z2647⟩,⟨⟨(R u65 Z434 65),Z3933,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1109 85),(R u37 Z1961 37),(R u120 Z2899 120)⟩,⟨⟨(R Z587 u44 44),Z4013,(R Z587 u44 44),(R Z587 u44 44)⟩,(R u92 (R u91 Z1373 91) 92),Z2207,Z3327⟩,⟨⟨Z771,Z4106,Z771,Z771⟩,Z1561,Z2388,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3602,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z776,Z4112,Z776,Z776⟩,(R u91 Z1580 91),Z2398⟩,⟨⟨Z179,Z3811,Z179,Z179⟩,Z934,Z1817,Z2657⟩,⟨⟨(R u65 Z446 65),(R Z3939 u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1129,(R u37 Z1974 37),(R u120 Z2908 120)⟩,⟨⟨(R u92 Z605 92),Z4019,(R u92 Z605 92),(R u92 Z605 92)⟩,(R u92 (R u91 Z1423 91) 92),(R (R Z2221 u108 108) u123 123),Z3335⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3639,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z794,Z4130,Z794,Z794⟩,(R u92 Z1645 92),Z2444⟩,⟨⟨Z285,Z3866,Z285,Z285⟩,Z1001,(R Z1866 u108 108),(R u120 Z2684 120)⟩,⟨⟨Z478,Z3958,Z478,Z478⟩,Z1182,Z2026,(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨(R Z666 u69 69),Z4039,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u85 Z1481 85),Z2325,Z3413⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3691,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z818,Z4148,Z818,Z818⟩,Z1732,Z2537⟩,⟨⟨Z332,Z3897,Z332,Z332⟩,(R u21 Z1052 21),(R u101 Z1895 101),Z2770⟩,⟨⟨Z505,Z3978,Z505,Z505⟩,Z1222,(R u120 Z2054 120),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z705,Z4071,Z705,Z705⟩,Z1514,Z2352,Z3449⟩⟩,⟨⟨⟨Z150,Z3750,Z150,Z150⟩,Z896,Z1765,(R Z2593 u122 122)⟩,⟨⟨Z393,Z3921,Z393,Z393⟩,(R u21 Z1081 21),(R u101 Z1935 101),Z2826⟩,⟨⟨(R u91 Z550 91),Z3998,(R u91 Z550 91),(R u91 Z550 91)⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R Z2142 u41 41) u58 58),Z3309⟩,⟨⟨Z747,Z4090,Z747,Z747⟩,Z1542,Z2373,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3610,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z780,Z4116,Z780,Z780⟩,Z1587,Z2409⟩,⟨⟨Z184,Z3820,Z184,Z184⟩,Z946,Z1837,Z2667⟩,⟨⟨Z460,Z3943,Z460,Z460⟩,(R u21 Z1133 21),(R u101 Z1995 101),(R u121 Z2939 121)⟩,⟨⟨Z621,Z4024,Z621,Z621⟩,(R u92 (R u91 Z1427 91) 92),(R u37 Z2285 37),Z3351⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3654,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z804,Z4134,Z804,Z804⟩,(R u37 (R u1 Z1672 1) 37),(R Z2459 u64 64)⟩,⟨⟨Z289,Z3875,Z289,Z289⟩,(R Z1011 u28 28),(R Z1870 u108 108),Z2689⟩,⟨⟨Z486,Z3963,Z486,Z486⟩,Z1193,Z2042,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z671,Z4043,Z671,Z671⟩,(R u85 Z1490 85),Z2333,Z3425⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3708,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z823,(R Z4153 u127 127),Z823,Z823⟩,Z1751,Z2560⟩,⟨⟨Z344,Z3906,Z344,Z344⟩,(R u85 Z1062 85),(R u37 Z1906 37),(R u120 Z2790 120)⟩,⟨⟨Z511,Z3982,Z511,Z511⟩,(R u120 Z1227 120),(R u121 Z2093 121),(R Z3206 u122 122)⟩,⟨⟨Z717,Z4076,Z717,Z717⟩,Z1519,Z2358,Z3458⟩⟩,⟨⟨⟨Z156,Z3759,Z156,Z156⟩,Z906,Z1796,Z2636⟩,⟨⟨Z403,Z3926,Z403,Z403⟩,(R u21 Z1086 21),(R u101 Z1939 101),(R u120 Z2842 120)⟩,⟨⟨Z556,Z4002,Z556,Z556⟩,Z1322,(R (R Z2164 u108 108) u122 122),Z3318⟩,⟨⟨Z753,Z4099,Z753,Z753⟩,Z1546,Z2377,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3616,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z785,Z4121,Z785,Z785⟩,Z1606,Z2417⟩,⟨⟨Z188,Z3830,Z188,Z188⟩,(R u91 Z971 91),(R Z1843 u44 44),Z2675⟩,⟨⟨Z469,Z3948,Z469,Z469⟩,(R u21 Z1145 21),(R u101 Z1999 101),(R u121 Z2943 121)⟩,⟨⟨Z645,Z4028,Z645,Z645⟩,(R u92 Z1433 92),(R u101 Z2307 101),Z3380⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3661,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z808,Z4139,Z808,Z808⟩,(R u101 (R u65 Z1704 65) 101),Z2470⟩,⟨⟨(R Z294 u69 69),Z3879,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u92 Z1017 92),(R u37 Z1876 37),Z2697⟩,⟨⟨Z495,Z3968,Z495,Z495⟩,(R Z1205 u56 56),Z2046,(R Z3155 u127 127)⟩,⟨⟨Z692,Z4048,Z692,Z692⟩,Z1501,Z2341,Z3432⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3715,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4159,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1755,(R Z2567 u58 58)⟩,⟨⟨(R Z352 u69 69),Z3910,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1068 85),(R u37 Z1910 37),(R u120 Z2794 120)⟩,⟨⟨Z517,Z3988,Z517,Z517⟩,(R u121 Z1268 121),(R u121 Z2106 121),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z721,Z4080,Z721,Z721⟩,Z1529,Z2365,Z3500⟩⟩,⟨⟨⟨Z161,Z3764,Z161,Z161⟩,Z925,Z1800,(R Z2644 u123 123)⟩,⟨⟨(R u1 Z408 1),Z3930,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1106 85),Z1958,(R u120 Z2889 120)⟩,⟨⟨Z567,Z4008,Z567,Z567⟩,(R Z1339 u122 122),(R (R Z2169 u108 108) u122 122),Z3323⟩,⟨⟨Z764,Z4103,Z764,Z764⟩,Z1553,Z2385,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3620,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z790,Z4125,Z790,Z790⟩,(R (R Z1629 u28 28) u64 64),(R Z2432 u127 127)⟩,⟨⟨Z262,Z3861,Z262,Z262⟩,(R u91 Z982 91),Z1848,(R u120 Z2679 120)⟩,⟨⟨Z473,Z3952,Z473,Z473⟩,(R u85 Z1169 85),Z2016,(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z651,Z4035,Z651,Z651⟩,(R u21 Z1449 21),(R u101 Z2316 101),Z3395⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3668,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z813,Z4143,Z813,Z813⟩,Z1726,Z2485⟩,⟨⟨Z308,Z3885,Z308,Z308⟩,(R u21 Z1046 21),(R u101 Z1889 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z501,Z3972,Z501,Z501⟩,(R u120 Z1217 120),Z2050,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z697,Z4067,Z697,Z697⟩,Z1510,Z2345,Z3437⟩⟩,⟨⟨⟨Z139,Z3745,Z139,Z139⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z4166 u127 127),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1760,(R Z2588 u122 122)⟩,⟨⟨Z372,(R Z3917 u127 127),Z372,Z372⟩,(R u21 Z1077 21),(R u37 Z1915 37),Z2804⟩,⟨⟨Z542,Z3994,Z542,Z542⟩,(R u121 Z1280 121),Z2135,(R u120 Z3305 120)⟩,⟨⟨Z735,Z4086,Z735,Z735⟩,Z1536,Z2369,Z3510⟩⟩,⟨⟨⟨Z174,Z3783,Z174,Z174⟩,Z929,Z1810,Z2650⟩,⟨⟨(R u65 Z437 65),Z3934,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1110 85),(R u37 Z1962 37),(R u120 Z2900 120)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4014,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R u92 (R u91 Z1375 91) 92),Z2214,Z3328⟩,⟨⟨Z772,Z4107,Z772,Z772⟩,Z1562,Z2389,Z3569⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
