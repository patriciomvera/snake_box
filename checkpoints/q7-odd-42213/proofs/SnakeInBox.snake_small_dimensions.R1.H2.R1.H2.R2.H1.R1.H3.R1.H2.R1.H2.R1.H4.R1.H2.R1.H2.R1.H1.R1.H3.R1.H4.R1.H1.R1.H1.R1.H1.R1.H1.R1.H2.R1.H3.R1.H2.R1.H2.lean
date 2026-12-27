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
private def s2755261 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539325) (lf 57349) (lf 57349)) (lf 99517413499013) (lf 1646665) (lf 15638257893)) (node (node (lf 92919001391241) (lf 125354929586206) (lf 92919001391241) (lf 92919001391241)) (lf 12684992677) (lf 14966972559) (lf 1040487)) (node (node (lf 46732801122309) (lf 136352327729216) (lf 46732801122309) (lf 46732801122309)) (lf 1581237) (lf 16711852233) (lf 3162391)) (node (node (lf 8117414157133615939724) (lf 16643981419) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 69823350956079) (lf 123710025195735) (lf 3490121))) (node (node (node (lf 4630585349) (lf 136349106503696) (lf 4630585349) (lf 4630585349)) (lf 11342766215) (lf 745549) (lf 2056427)) (node (node (lf 9961593105863934074886) (lf 14362632278) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12819243183) (lf 14027448465) (lf 141304224768189)) (node (node (lf 17044108140551) (lf 16912449603) (lf 17044108140551) (lf 17044108140551)) (lf 4228358203) (lf 14967070931) (lf 3359007)) (node (lf 8191210140627843104918) (lf 1441187619047702560) (lf 1585320401457250336) (lf 3424597))) (node (node (node (lf 1543626759) (lf 125354526933016) (lf 1543626759) (lf 1543626759)) (lf 11342766245) (lf 7315529805) (lf 1957999)) (node (node (lf 82209907429036952849072136) (lf 116559507521576) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12953460911) (lf 8043744303020015894674) (lf 1157563659344150720)) (node (node (lf 1261025489527668744) (lf 125358553464916) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 35738221977629) (lf 68725987057693) (lf 3178801)) (node (lf 53328528744465) (lf 55531042054213) (lf 13134568226422339960868) (lf 3440993))) (node (node (node (lf 40133852209159) (lf 117658213859356) (lf 40133852209159) (lf 40133852209159)) (lf 1925293) (lf 5436465223) (lf 1153052362330144976)) (node (node (lf 14161240211) (lf 126455917625396) (lf 14161240211) (lf 14161240211)) (lf 1482805) (lf 14967038151) (lf 3383707)) (node (node (lf 981886983952621714) (lf 126458870415456) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115557073053) (lf 9298167940976811344076) (lf 3375425)) (node (lf 8265006124671490523280) (lf 8412670170696942895236) (lf 131407143297191) (lf 3309935)))) (node (node (node (node (lf 1106053) (lf 3506559) (lf 1106053) (lf 1106053)) (lf 6641602578041397330052) (lf 12101424440460528091144) (lf 15638257865)) (node (node (lf 7379454317793767399556) (lf 11274616867) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 15906349229) (lf 53331750412361) (lf 25233924200)) (node (node (lf 117108525670547) (lf 13423370312) (lf 117108525670547) (lf 117108525670547)) (lf 1581225) (lf 16711753881) (lf 3326231)) (node (node (lf 34636696870935) (lf 1925246) (lf 34636696870935) (lf 34636696870935)) (lf 12953575611) (lf 123710025097375) (lf 3244363))) (node (node (node (lf 10000343173) (lf 86871619387416) (lf 10000343173) (lf 10000343173)) (lf 15503515783) (lf 12175328519692063703106) (lf 13429720636300764741676)) (node (node (lf 113810124972175) (lf 15302156388) (lf 113810124972175) (lf 113810124972175)) (lf 16040452239) (lf 123709085556881) (lf 1153060609606779068)) (node (node (lf 10671546515) (lf 116561655005256) (lf 10671546515) (lf 10671546515)) (lf 16845873339) (lf 16846119067) (lf 3326247)) (node (lf 1318945) (lf 12953559217) (lf 15101304993) (lf 3359063))) (node (node (node (lf 9597689991) (lf 136349643374616) (lf 9597689991) (lf 9597689991)) (lf 8560081976655523119240) (lf 5167947789) (lf 13503516619794991923246)) (node (node (lf 7674566190327676371080) (lf 126455112319016) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751766673) (lf 186923151433748) (lf 3227907)) (node (node (lf 10404369013426501148690) (lf 136353669906516) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 68723839311901) (lf 139103322218715) (lf 3391797)) (node (lf 88521357631633) (lf 55531042021381) (lf 128108474179749) (lf 3391845))) (node (node (node (lf 40133852209157) (lf 10469859356) (lf 40133852209157) (lf 40133852209157)) (lf 1053944579064430754) (lf 6375989319) (lf 1153052362061512880)) (node (node (lf 29138736029715) (lf 138550545711156) (lf 29138736029715) (lf 29138736029715)) (lf 169328347742228) (lf 15101255893) (lf 3244301)) (node (node (lf 51131384569883) (lf 138553498501216) (lf 51131384569883) (lf 51131384569883)) (lf 139100905971885) (lf 1826911) (lf 3506497)) (node (lf 1368227) (lf 98531217821735768159698950) (lf 1071984270166769830) (lf 3408249)))) (node (node (node (node (lf 1204359) (lf 92368640737296) (lf 1204359) (lf 1204359)) (lf 8412526040113556504708) (lf 114912455614661) (lf 15638241449)) (node (node (lf 95117487743109) (lf 12885426211) (lf 95117487743109) (lf 95117487743109)) (lf 3288719399) (lf 53331750395921) (lf 16846119099)) (node (node (lf 117108525670533) (lf 14362894422) (lf 117108525670533) (lf 117108525670533)) (lf 2039977) (lf 1794139) (lf 3473689)) (node (lf 86441664369572614550798350) (lf 106115691307167) (lf 1008928926708908190) (lf 3178833))) (node (node (node (lf 13221601413) (lf 98966247473176) (lf 13221601413) (lf 13221601413)) (lf 26940786647049) (lf 1695939) (lf 15906676909)) (node (node (lf 927837190414786694) (lf 16644333688) (lf 927837190414786694) (lf 927837190414786694)) (lf 35737416622097) (lf 15101206673) (lf 17249050873)) (node (node (lf 118208171532423) (lf 126457259802696) (lf 118208171532423) (lf 118208171532423)) (lf 9224227824150620029082) (lf 68725987057755) (lf 3506473)) (node (lf 53328528793625) (lf 581699) (lf 8634112179769926238370) (lf 3277149))) (node (node (node (lf 11208351879) (lf 10469269532) (lf 11208351879) (lf 11208351879)) (lf 385059) (lf 15906513101) (lf 1076488969238724782)) (node (node (lf 7674638256168252833928) (lf 11275321384) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12953460881) (lf 14295916741) (lf 3318163)) (node (node (lf 102814874558611) (lf 125358687682646) (lf 102814874558611) (lf 102814874558611)) (lf 95507501207548606221221916) (lf 139103053766813) (lf 3522869)) (node (lf 106113677910161) (lf 125908377215173) (lf 1044961022799544484) (lf 3228009))) (node (node (node (lf 40134926082057) (lf 10940039198) (lf 40134926082057) (lf 40134926082057)) (lf 3288702989) (lf 14027448519) (lf 2056371)) (node (node (lf 15944596496389) (lf 109964048269376) (lf 15944596496389) (lf 15944596496389)) (lf 12685058213) (lf 15101255881) (lf 3244303)) (node (node (lf 85837127663781805736280076) (lf 15772450916) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 9298023808194401697964) (lf 53332690001951) (lf 3195205)) (node (lf 55528357437477) (lf 118210990497927) (lf 57731273498665) (lf 3506553)))) (node (node (node (node (lf 1597587) (lf 116557896908816) (lf 1597587) (lf 1597587)) (lf 56627600613383) (lf 14027399365) (lf 909419)) (node (node (lf 95118293049477) (lf 13423108168) (lf 95118293049477) (lf 95118293049477)) (lf 4228243495) (lf 14027448521) (lf 208915598770268)) (node (node (lf 7822230218758660702340) (lf 15435874371) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 16711688345) (lf 1558297154291458074) (lf 3277083)) (node (lf 88521357582479) (lf 1581121) (lf 53332689952801) (lf 3293521))) (node (node (node (lf 7231862348606289805445) (lf 109961363914776) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10920940892388331929636) (lf 1053962173398220994) (lf 139104127590605)) (node (node (lf 44533509398541) (lf 98967321215016) (lf 44533509398541) (lf 44533509398541)) (lf 11215841098488869093392) (lf 14295916691) (lf 141304224555201)) (node (node (lf 13745439023113) (lf 138551887888456) (lf 13745439023113) (lf 13745439023113)) (lf 68723839311931) (lf 68725987057749) (lf 3244331)) (node (lf 35736342732825) (lf 1859779) (lf 59930162274341) (lf 3211615))) (node (node (node (lf 7305658333200028598407) (lf 105563585773596) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 10994736881380318609442) (lf 15906611405) (lf 17248936145)) (node (node (lf 1812127763) (lf 116560312827956) (lf 1812127763) (lf 1812127763)) (lf 12148170899) (lf 990909030104334484) (lf 3449251)) (node (node (lf 120409073901723) (lf 136353804124246) (lf 120409073901723) (lf 120409073901723)) (lf 103916399665309) (lf 139103053717709) (lf 3162431)) (node (lf 106113677893777) (lf 125907840311429) (lf 128108608413863) (lf 3309933))) (node (node (node (lf 110510650499207) (lf 13087522846) (lf 110510650499207) (lf 110510650499207)) (lf 7315365933) (lf 14966972615) (lf 137454121795762)) (node (node (lf 46730922074117) (lf 125357211287616) (lf 46730922074117) (lf 46730922074117)) (lf 1564839) (lf 14430052505) (lf 3178773)) (node (node (lf 121508719730829) (lf 15772467302) (lf 121508719730829) (lf 121508719730829)) (lf 1564735) (lf 69825364451359) (lf 3342663)) (node (lf 95119098552453) (lf 127007486173319) (lf 66527500738601) (lf 3391869))))) (node (node (node (node (node (lf 286725) (lf 3359103) (lf 286725) (lf 286725)) (lf 125906229502117) (lf 44535120437257) (lf 136904835916005)) (node (node (lf 110512261177481) (lf 136350046027806) (lf 110512261177481) (lf 110512261177481)) (lf 11611185293) (lf 16040714383) (lf 1040471)) (node (node (lf 83418980840616371454885892) (lf 138551351017536) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1482921) (lf 16711852185) (lf 3227927)) (node (node (lf 8117414155484147122316) (lf 16644923512) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 69823350956063) (lf 123710025195679) (lf 3539273))) (node (node (node (lf 4630683653) (lf 138548129792016) (lf 4630683653) (lf 4630683653)) (lf 15503532199) (lf 876621) (lf 1941613)) (node (node (lf 9961593105864873598982) (lf 15033172003) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 11745419407) (lf 14027432137) (lf 139105067049149)) (node (node (lf 47830836387863) (lf 16913031292) (lf 47830836387863) (lf 47830836387863)) (lf 4094124059) (lf 16846151899) (lf 3522847)) (node (lf 8191210140627843104910) (lf 1441187619047604256) (lf 1585320401323032608) (lf 3473749))) (node (node (node (lf 2617434119) (lf 126454038577176) (lf 2617434119) (lf 2617434119)) (lf 11879653543) (lf 5436448781) (lf 69826438291535)) (node (node (lf 82209907429036952849055752) (lf 117659019165736) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11879702673) (lf 1744981) (lf 3162371)) (node (node (lf 1269787) (lf 126458065109076) (lf 1269787) (lf 1269787)) (lf 68723839311925) (lf 68725718556749) (lf 3211569)) (node (lf 53330676293657) (lf 46734143692805) (lf 128108474425541) (lf 3490145))) (node (node (node (lf 40134925950983) (lf 123155772080156) (lf 40134925950983) (lf 40134925950983)) (lf 1532079) (lf 6376005711) (lf 1153052362330144944)) (node (node (lf 7748434236364146507923) (lf 12080472116) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 33538661720085) (lf 14967038103) (lf 3178761)) (node (node (lf 1286173) (lf 15033262176) (lf 1286173) (lf 1286173)) (lf 139101174472877) (lf 8265136760400524181660) (lf 3408193)) (node (lf 303139) (lf 8412670172895966150788) (lf 1071984270166999238) (lf 3342703)))) (node (node (node (node (lf 1204357) (lf 3539327) (lf 1204357) (lf 1204357)) (lf 8412526040113757855906) (lf 12101532526851584983048) (lf 15638257833)) (node (node (lf 9887797121270329483268) (lf 11275624488) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 15906218125) (lf 44535523123217) (lf 2105593)) (node (node (lf 117110136283283) (lf 14227767363) (lf 117110136283283) (lf 117110136283283)) (lf 1581209) (lf 1008923978503880856) (lf 3375385)) (node (node (lf 52231030431767) (lf 138555109113976) (lf 52231030431767) (lf 52231030431767)) (lf 106115691405471) (lf 122610245099679) (lf 3260747))) (node (node (node (lf 11074084997) (lf 10200834072) (lf 11074084997) (lf 11074084997)) (lf 8486285992611741450374) (lf 1695949) (lf 13429788191944845393964)) (node (node (lf 96217938911367) (lf 15436374118) (lf 96217938911367) (lf 96217938911367)) (lf 8781505959783715618958) (lf 14027432081) (lf 1139548160517701820)) (node (node (lf 118208171532435) (lf 117661166649416) (lf 118208171532435) (lf 118208171532435)) (lf 16845889723) (lf 9224371956933029675162) (lf 3408169)) (node (lf 18144022470681) (lf 17248559293) (lf 15101206689) (lf 3359067))) (node (node (node (lf 11208302727) (lf 138548666662936) (lf 11208302727) (lf 11208302727)) (lf 385069) (lf 7315628109) (lf 16040911055)) (node (node (lf 7674638247921714299016) (lf 11275165736) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12953460909) (lf 186922681532436) (lf 3252619)) (node (node (lf 87421711769747) (lf 138552693194836) (lf 87421711769747) (lf 87421711769747)) (lf 68723570810925) (lf 123709890977949) (lf 3424565)) (node (lf 106113677910173) (lf 97926090784102505085681668) (lf 130307497435301) (lf 3457381))) (node (node (node (lf 22541666230281) (lf 136349911810076) (lf 22541666230281) (lf 22541666230281)) (lf 1417261) (lf 7449731143) (lf 1153051262549885104)) (node (node (lf 46730922074131) (lf 12080627764) (lf 46730922074131) (lf 46730922074131)) (lf 1387141674136010772) (lf 14430150857) (lf 3260685)) (node (node (lf 85835946946058649289785356) (lf 15033417824) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 139100905971869) (lf 69825498701915) (lf 3522881)) (node (lf 1859747) (lf 118211393167559) (lf 1071983720075411622) (lf 3424633)))) (node (node (node (node (lf 1335431) (lf 98965710602256) (lf 1335431) (lf 1335431)) (lf 1368103) (lf 13490512069) (lf 15638012073)) (node (node (lf 112709673787525) (lf 12886237248) (lf 112709673787525) (lf 112709673787525)) (lf 4228259887) (lf 53331750363153) (lf 1135045110511911098)) (node (node (lf 117110136348821) (lf 15033983072) (lf 117110136348821) (lf 117110136348821)) (lf 2039961) (lf 6376104027) (lf 3490073)) (node (lf 86441664369572614550765582) (lf 12819325087) (lf 1843297) (lf 3211601))) (node (node (node (lf 11074183301) (lf 105563317338136) (lf 11074183301) (lf 11074183301)) (lf 57727112224777) (lf 1794255) (lf 16980484301)) (node (node (lf 927837191354310790) (lf 16912769148) (lf 927837191354310790) (lf 927837191354310790)) (lf 35737416605737) (lf 8265082710607389065360) (lf 141304224751809)) (node (node (lf 14429708439) (lf 13422649416) (lf 14429708439) (lf 14429708439)) (lf 1548349) (lf 53332555816989) (lf 3522857)) (node (lf 35736342749201) (lf 1614019) (lf 1876069) (lf 3293533))) (node (node (node (lf 13355835527) (lf 10940022812) (lf 13355835527) (lf 13355835527)) (lf 483375) (lf 14832738501) (lf 17248936173)) (node (node (lf 1204243) (lf 105565196386356) (lf 1204243) (lf 1204243)) (lf 7084346957107568115856) (lf 14832804037) (lf 3326211)) (node (node (lf 120407060603027) (lf 126458199326806) (lf 120407060603027) (lf 120407060603027)) (lf 95509714816837451367415836) (lf 139103322218701) (lf 3178813)) (node (lf 123705863954577) (lf 125907571875973) (lf 1062975421309026468) (lf 3178861))) (node (node (node (lf 79791760605864921497911300) (lf 92369580261406) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7315267629) (lf 14966989007) (lf 1859795)) (node (node (lf 29139004497941) (lf 116561118134336) (lf 29139004497941) (lf 29139004497941)) (lf 12148056213) (lf 16711950551) (lf 3440913)) (node (node (lf 85837127663781805736230924) (lf 136354743648356) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 9298023808194401697948) (lf 69825498701903) (lf 3227973)) (node (lf 55528894308389) (lf 127007083520135) (lf 66527500755017) (lf 3539321)))) (node (node (node (node (lf 873787397950718084) (lf 117657408552976) (lf 873787397950718084) (lf 873787397950718084)) (lf 10847144907794593103878) (lf 8560226109437932765320) (lf 1941739)) (node (node (lf 112710479093893) (lf 14227767331) (lf 112710479093893) (lf 112710479093893)) (lf 7449468967) (lf 114912858284177) (lf 208915598770236)) (node (node (lf 1237015) (lf 15436636262) (lf 1237015) (lf 1237015)) (lf 16711491737) (lf 14832853203) (lf 3326235)) (node (lf 105014032031887) (lf 35738356260913) (lf 53332555735073) (lf 3342673))) (node (node (node (lf 1105927) (lf 116558433779736) (lf 1105927) (lf 1105927)) (lf 10920940888539839889416) (lf 1679437) (lf 139104127590573)) (node (node (lf 44533509398537) (lf 105564391079976) (lf 44533509398537) (lf 44533509398537)) (lf 11215908654132681342992) (lf 14698602707) (lf 17249018081)) (node (node (lf 1261025489527685140) (lf 13422805064) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 68723570860085) (lf 53332555767837) (lf 3260715)) (node (lf 53328528777241) (lf 1613893) (lf 1603340847951945796) (lf 3318163))) (node (node (node (lf 1122313) (lf 13087506460) (lf 1122313) (lf 1122313)) (lf 1433773) (lf 15906480269) (lf 15906709713)) (node (node (lf 10134659219) (lf 117659824472116) (lf 10134659219) (lf 10134659219)) (lf 1532083) (lf 1761367) (lf 3457285)) (node (node (lf 120409073868947) (lf 138552827412566) (lf 120409073868947) (lf 120409073868947)) (lf 139100906021045) (lf 121510330736797) (lf 3211583)) (node (lf 123705863938193) (lf 125908377182341) (lf 131407143526599) (lf 3342701))) (node (node (node (lf 84122371432581) (lf 109961766567966) (lf 84122371432581) (lf 84122371432581)) (lf 11879686309) (lf 16040714439) (lf 1040505)) (node (node (lf 46732801155093) (lf 126456722931776) (lf 46732801155093) (lf 46732801155093)) (lf 1564823) (lf 16711868569) (lf 3195157)) (node (node (lf 6936696433977169445004) (lf 136354877866086) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 35738356244511) (lf 69825364353055) (lf 3408201)) (node (lf 125905692598437) (lf 127008023044231) (lf 57731139051561) (lf 3416479))))) (node (node (node (node (node (lf 548869) (lf 3383707) (lf 548869) (lf 548869)) (lf 125905692565637) (lf 57729259970569) (lf 128108608659625)) (node (node (lf 7379454317793297612932) (lf 138549069316126) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 15906218149) (lf 8781650092566125265038) (lf 843863)) (node (node (lf 86321931657363) (lf 12885934144) (lf 86321931657363) (lf 86321931657363)) (lf 1482905) (lf 16711950537) (lf 3277079)) (node (node (lf 8117414157133615890572) (lf 16912449643) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 69823216607263) (lf 123710025162959) (lf 3162443))) (node (node (node (lf 78582687194285503361908741) (lf 9664708624) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 127004935774343) (lf 745551) (lf 68726792429645)) (node (node (lf 87420906365063) (lf 15033720928) (lf 87420906365063) (lf 87420906365063)) (lf 16040452263) (lf 114912724066449) (lf 1153060609606910172)) (node (node (lf 10256777031044682629126) (lf 1032259) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12819341499) (lf 14967070875) (lf 3211559)) (node (lf 8191210140627843072142) (lf 1441187618913386528) (lf 15101321437) (lf 3490133))) (node (node (node (lf 4764917767) (lf 10201423896) (lf 4764917767) (lf 4764917767)) (lf 15637749927) (lf 6241755205) (lf 69826438291503)) (node (node (lf 97317584773261) (lf 123156577386536) (lf 97317584773261) (lf 97317584773261)) (lf 97318390276241) (lf 51132995510293) (lf 3187075)) (node (node (lf 32437673631771) (lf 14227955796) (lf 32437673631771) (lf 32437673631771)) (lf 35738221912093) (lf 68725718556701) (lf 3260721)) (node (lf 53330676293649) (lf 55530236715013) (lf 130307497681093) (lf 3514795))) (node (node (node (lf 13745036271621) (lf 125354795368476) (lf 13745036271621) (lf 13745036271621)) (lf 1925295) (lf 7449747535) (lf 1071986469257216176)) (node (node (lf 1220629) (lf 15772057652) (lf 1220629) (lf 1220629)) (lf 169328817643556) (lf 14430036119) (lf 3178765)) (node (node (lf 33537051025429) (lf 15772418144) (lf 33537051025429) (lf 33537051025429)) (lf 139101174472861) (lf 9298167940976811278492) (lf 3440961)) (node (lf 319523) (lf 1630279) (lf 1071984270166999206) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 83572547584016) (lf 1335429) (lf 1335429)) (lf 8412490009117514285188) (lf 12101532530700077023240) (lf 16712016101)) (node (node (lf 9887797121271134789636) (lf 12080021539) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 8707709976289488437388) (lf 53331750412305) (lf 16980599003)) (node (node (lf 86321931657349) (lf 14228676692) (lf 86321931657349) (lf 86321931657349)) (lf 2040001) (lf 1117010369560772760) (lf 3408153)) (node (node (lf 86441664234464075638292494) (lf 16644030584) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 12953575599) (lf 122609976598687) (lf 3293515))) (node (node (node (lf 13221568645) (lf 10939990040) (lf 13221568645) (lf 13221568645)) (lf 1384489) (lf 1679555) (lf 16980484325)) (node (node (lf 113810124955783) (lf 1925283) (lf 113810124955783) (lf 113810124955783)) (lf 1450033) (lf 15101206729) (lf 1153060608667254972)) (node (node (lf 14429642899) (lf 123158724870216) (lf 14429642899) (lf 14429642899)) (lf 12550824091) (lf 1810525) (lf 3424553)) (node (lf 18144022437905) (lf 9445602264933595480224) (lf 9445746397716005126304) (lf 3178845))) (node (node (node (lf 13355786375) (lf 10201579544) (lf 13355786375) (lf 13355786375)) (lf 483373) (lf 14027432133) (lf 16040911023)) (node (node (lf 7674638256168252850316) (lf 136350717116456) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879686289) (lf 1531274456545656852) (lf 3260675)) (node (node (lf 102815008792731) (lf 14228111444) (lf 102815008792731) (lf 102815008792731)) (lf 68723570810909) (lf 139103053766869) (lf 3473717)) (node (lf 123705863954589) (lf 125907840344261) (lf 1062977070778040516) (lf 3506533))) (node (node (node (lf 40133852274697) (lf 138548935098396) (lf 40133852274697) (lf 40133852274697)) (lf 3288703013) (lf 5302181903) (lf 2056419)) (node (node (lf 29139004465171) (lf 12885450816) (lf 29139004465171) (lf 29139004465171)) (lf 1387141674136010772) (lf 16711868629) (lf 3326221)) (node (node (lf 85837127537679366701088780) (lf 126459138850916) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 139100905906333) (lf 53332690034719) (lf 3547567)) (node (lf 1351717) (lf 127007486189767) (lf 1908841) (lf 3449251)))) (node (node (node (node (lf 1597575) (lf 105562780467216) (lf 1597575) (lf 1597575)) (lf 25841275035655) (lf 14027399367) (lf 9150634525732254580904)) (node (node (lf 95118293082253) (lf 1597603) (lf 95118293082253) (lf 95118293082253)) (lf 3288719375) (lf 12396576851988690042896) (lf 2072701)) (node (node (lf 6641530511650192507012) (lf 15301640259) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16711688373) (lf 6241869851) (lf 3522841)) (node (lf 88521357615247) (lf 12819226783) (lf 53332690051153) (lf 3244369))) (node (node (node (lf 13221666949) (lf 10201096216) (lf 13221666949) (lf 13221666949)) (lf 57727649128457) (lf 1925327) (lf 16980484269)) (node (node (lf 1187857) (lf 1032227) (lf 1187857) (lf 1187857)) (lf 35737416605713) (lf 14430150867) (lf 17249050849)) (node (node (lf 14429642887) (lf 15772221512) (lf 14429642887) (lf 14429642887)) (lf 35738222026805) (lf 68725718605909) (lf 3162411)) (node (lf 53330676293663) (lf 1630403) (lf 59930430971941) (lf 3342685))) (node (node (node (lf 13355901063) (lf 92369446043676) (lf 13355901063) (lf 13355901063)) (lf 876591) (lf 15906480325) (lf 16040960209)) (node (node (lf 1543675923) (lf 13087703092) (lf 1543675923) (lf 1543675923)) (lf 1482931) (lf 14832803989) (lf 3350935)) (node (node (lf 120409073885339) (lf 14362173526) (lf 120409073885339) (lf 120409073885339)) (lf 106115557187741) (lf 123709890863261) (lf 3195197)) (node (lf 123708011454623) (lf 125908377247941) (lf 1062977070777794724) (lf 3195245))) (node (node (node (lf 84122371432583) (lf 98966650126366) (lf 84122371432583) (lf 84122371432583)) (lf 3020201997) (lf 16040730831) (lf 1859763)) (node (node (lf 46731190542357) (lf 117660629778496) (lf 46731190542357) (lf 46731190542357)) (lf 846776247694688404) (lf 15101255833) (lf 3490065)) (node (node (lf 121506840682651) (lf 138553766936676) (lf 121506840682651) (lf 121506840682651)) (lf 9298010295745849426076) (lf 53332689936415) (lf 3293509)) (node (lf 55528088969221) (lf 127008023109831) (lf 57731273269289) (lf 3187075)))) (node (node (node (node (lf 1089541) (lf 123154966773776) (lf 1089541) (lf 1089541)) (lf 11745435815) (lf 647245) (lf 1958123)) (node (node (lf 112711552966797) (lf 14228414548) (lf 112711552966797) (lf 112711552966797)) (lf 4228243471) (lf 15101206735) (lf 208915598639164)) (node (node (lf 17044108140563) (lf 16643981379) (lf 17044108140563) (lf 17044108140563)) (lf 1116998272785121432) (lf 16846135515) (lf 3440925)) (node (lf 122606218076303) (lf 11806208975238779502624) (lf 1585320401457348688) (lf 3375445))) (node (node (node (lf 1543577607) (lf 117657945423896) (lf 1543577607) (lf 1543577607)) (lf 10920940892388331929608) (lf 5436448837) (lf 139104127393965)) (node (node (lf 82208726765350394861289480) (lf 13087604776) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 11879702697) (lf 14430134419) (lf 17249018049)) (node (node (lf 1261021641035644936) (lf 117661971955796) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 68723570860061) (lf 68725987057741) (lf 3309867)) (node (lf 53330676293661) (lf 46734412161093) (lf 1603340847951945764) (lf 3375457))) (node (node (node (lf 13745036271623) (lf 109961632350236) (lf 13745036271623) (lf 13745036271623)) (lf 1417379) (lf 8707854109071898083468) (lf 17248919729)) (node (node (lf 10403111059) (lf 123157382692916) (lf 10403111059) (lf 10403111059)) (lf 1466515) (lf 1540282755446259734) (lf 3482023)) (node (node (lf 837756402579759250) (lf 14362329174) (lf 837756402579759250) (lf 837756402579759250)) (lf 139100906021021) (lf 139103053717661) (lf 3277119)) (node (lf 123708011454621) (lf 7822338331541218279556) (lf 131407143526567) (lf 3211631))) (node (node (node (lf 92918464454789) (lf 116558836432926) (lf 92918464454789) (lf 92918464454789)) (lf 12685025453) (lf 13893165199) (lf 991335)) (node (node (lf 29139004465157) (lf 12885778496) (lf 29139004465157) (lf 29139004465157)) (lf 1368215) (lf 16711950549) (lf 3277077)) (node (node (lf 8117288054694580748428) (lf 138553901154406) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 69823350956091) (lf 105784551419033653416149022) (lf 3424585)) (node (lf 125906229469349) (lf 7896134315035445444742) (lf 66527500509225) (lf 3441021))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3408255) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125906229436549) (lf 12101532530700077023300) (lf 16712016103)) (node (node (lf 7379454317793767399558) (lf 10604232734) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 12684992653) (lf 1712209) (lf 2039929)) (node (node (lf 99516339626131) (lf 13422362691) (lf 99516339626131) (lf 99516339626131)) (lf 2039989) (lf 16711950489) (lf 3293463)) (node (node (lf 1302559) (lf 1032299) (lf 1302559) (lf 1302559)) (lf 11732696719070832476190) (lf 123710025162911) (lf 3195211))) (node (node (node (lf 9463472261) (lf 85772107743256) (lf 9463472261) (lf 9463472261)) (lf 15503581351) (lf 876623) (lf 68726792429613)) (node (node (lf 96217938927759) (lf 15301640227) (lf 96217938927759) (lf 96217938927759)) (lf 16040583343) (lf 15101206733) (lf 1153060609606910140)) (node (node (lf 118208171548823) (lf 1597566) (lf 118208171548823) (lf 118208171548823)) (lf 12685107355) (lf 14698569883) (lf 3260711)) (node (lf 8191210140077751713934) (lf 12953575613) (lf 15101305041) (lf 3539285))) (node (node (node (lf 4765048839) (lf 15771828248) (lf 4765048839) (lf 4765048839)) (lf 11342749833) (lf 7315497029) (lf 69826438094895)) (node (node (lf 6493974569610265067656) (lf 125355600674856) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879686313) (lf 186923151433796) (lf 3195139)) (node (node (lf 10404369013426366930962) (lf 15772319828) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 68723839311917) (lf 105181121517887267174711324) (lf 3309873)) (node (lf 88521357631641) (lf 55531042086981) (lf 125909316706469) (lf 3539297))) (node (node (node (lf 22541666164741) (lf 126454307012636) (lf 22541666164741) (lf 22541666164741)) (lf 1532067) (lf 5436465167) (lf 1153052362329948336)) (node (node (lf 15944596496403) (lf 136351522422836) (lf 15944596496403) (lf 15944596496403)) (lf 169328817643540) (lf 999917328870719638) (lf 3195149)) (node (node (lf 51129237069845) (lf 136354475212896) (lf 51129237069845) (lf 51129237069845)) (lf 103915996946589) (lf 9298154428528259072156) (lf 3473729)) (node (lf 1351843) (lf 56630687899719) (lf 1044962122311188646) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 85771570872336) (lf 1597573) (lf 1597573)) (lf 8412526037914533249156) (lf 12101532530700077006856) (lf 15638241481)) (node (node (lf 86321394720901) (lf 12080930868) (lf 86321394720901) (lf 86321394720901)) (lf 1433647) (lf 53331750395977) (lf 16980598971)) (node (node (lf 99516339626117) (lf 14362001475) (lf 99516339626117) (lf 99516339626117)) (lf 1384601) (lf 1117015867118911640) (lf 3424537)) (node (node (lf 86441664369572614550798358) (lf 16912466044) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12953575583) (lf 1008928926708973774) (lf 3342667))) (node (node (node (lf 11074117765) (lf 92369177608216) (lf 11074117765) (lf 11074117765)) (lf 26940786663433) (lf 1794253) (lf 15906676941)) (node (node (lf 927828394321764486) (lf 16643981347) (lf 927828394321764486) (lf 927828394321764486)) (lf 35737416622121) (lf 14027399313) (lf 1720444884026638398)) (node (node (lf 10671546503) (lf 125357748158536) (lf 10671546503) (lf 10671546503)) (lf 16845856923) (lf 53332555817045) (lf 3457321)) (node (lf 35736342749209) (lf 565315) (lf 15504023779) (lf 3244381))) (node (node (node (lf 10134610055) (lf 86871887822876) (lf 10134610055) (lf 10134610055)) (lf 876589) (lf 14832771277) (lf 16040714415)) (node (node (lf 7674638256168252850312) (lf 138549740404776) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879653521) (lf 14832804051) (lf 3293443)) (node (node (lf 120407194837147) (lf 123159664394326) (lf 120407194837147) (lf 120407194837147)) (lf 68723570745373) (lf 121510733455517) (lf 3506485)) (node (lf 88521357598865) (lf 112713432342661) (lf 1062977070778040484) (lf 3539301))) (node (node (node (lf 40134926016521) (lf 10470015004) (lf 40134926016521) (lf 40134926016521)) (lf 4094042157) (lf 7449731087) (lf 2056403)) (node (node (lf 46732801122323) (lf 13087801408) (lf 46732801122323) (lf 46732801122323)) (lf 103915996995749) (lf 14430150809) (lf 3211535)) (node (node (lf 85837127663781805736280084) (lf 15301697636) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 7084401006900703232156) (lf 69825498701911) (lf 3178821)) (node (lf 29140078370853) (lf 127008023060679) (lf 57731273498697) (lf 3473785)))) (node (node (node (node (lf 1335443) (lf 109960827043856) (lf 1335443) (lf 1335443)) (lf 56628003282983) (lf 13490512009) (lf 893035)) (node (node (lf 112710479126669) (lf 13422362659) (lf 112710479126669) (lf 112710479126669)) (lf 7449485359) (lf 12396644407632502292496) (lf 68726792364093)) (node (node (lf 7822230220957885309074) (lf 15302418532) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 16711688361) (lf 6376087579) (lf 3244315)) (node (lf 122606352326811) (lf 864796144299262110) (lf 53332690051105) (lf 3260753))) (node (node (node (lf 13221798021) (lf 13087473688) (lf 13221798021) (lf 13221798021)) (lf 10920688686960707141640) (lf 1794243) (lf 15906480301)) (node (node (lf 26939175837705) (lf 1335422) (lf 26939175837705) (lf 26939175837705)) (lf 35737416572945) (lf 14698586323) (lf 17249050817)) (node (node (lf 1253401) (lf 136352864600136) (lf 1253401) (lf 1253401)) (lf 35738222026781) (lf 53332555767885) (lf 3195179)) (node (lf 18143888220177) (lf 1728707) (lf 57731139018789) (lf 3162463))) (node (node (node (lf 13356032135) (lf 98966515908636) (lf 13356032135) (lf 13356032135)) (lf 876603) (lf 13758931085) (lf 16040960177)) (node (node (lf 1812111379) (lf 109963242962996) (lf 1812111379) (lf 1812111379)) (lf 12550840499) (lf 14295802005) (lf 3416479)) (node (node (lf 102815008776339) (lf 15772336214) (lf 102815008776339) (lf 102815008776339)) (lf 139101174472891) (lf 139103322218653) (lf 3277117)) (node (lf 88521223381137) (lf 117111747289221) (lf 1892455) (lf 3244397))) (node (node (node (lf 92918464454791) (lf 105563719991326) (lf 92918464454791) (lf 92918464454791)) (lf 4094009357) (lf 14027448463) (lf 1728691)) (node (node (lf 29138736029701) (lf 123158187999296) (lf 29138736029701) (lf 29138736029701)) (lf 1466535) (lf 16711868617) (lf 3522833)) (node (node (lf 103914386186381) (lf 15301853284) (lf 103914386186381) (lf 103914386186381)) (lf 9298023808193998979228) (lf 69825498701855) (lf 3342661)) (node (lf 55528894275589) (lf 118211393151111) (lf 66527500738633) (lf 3219847)))) (node (node (node (node (lf 872488965) (lf 125353990062096) (lf 872488965) (lf 872488965)) (lf 127005338443943) (lf 630851) (lf 1925347)) (node (node (lf 918828891648401540) (lf 14362001443) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879702695) (lf 123709085573265) (lf 1711436585126035516)) (node (node (lf 47830433718291) (lf 16644595832) (lf 47830433718291) (lf 47830433718291)) (lf 1531963) (lf 14832853147) (lf 3522845)) (node (lf 7010483411371519295630) (lf 1441187619047702576) (lf 1585320401457348640) (lf 3391829))) (node (node (node (lf 4764803079) (lf 123155503644696) (lf 4764803079) (lf 4764803079)) (lf 10920940892388331913224) (lf 6241787981) (lf 9298226494919463764140)) (node (node (lf 82209907356971112272592904) (lf 109962437656616) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 106114751783057) (lf 14698569875) (lf 17248821441)) (node (node (lf 1261025489527685128) (lf 123159530176596) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 35738221977645) (lf 53332555702301) (lf 3326251)) (node (lf 35736342700049) (lf 55530505183301) (lf 1603338648727093284) (lf 3408225))) (node (node (node (lf 22541666164743) (lf 116558702215196) (lf 22541666164743) (lf 22541666164743)) (lf 1532077) (lf 1695823) (lf 17248886961)) (node (node (lf 12013756563) (lf 125356405981236) (lf 12013756563) (lf 12013756563)) (lf 12550824083) (lf 14430134471) (lf 3547567)) (node (node (lf 981886983818403986) (lf 125359358771296) (lf 981886983818403986) (lf 981886983818403986)) (lf 139101174472885) (lf 139103053652125) (lf 3350935)) (node (lf 123708011454609) (lf 8412634141899923931268) (lf 127008828350631) (lf 3285391))) (node (node (node (lf 110510650499205) (lf 117658348077086) (lf 110510650499205) (lf 110510650499205)) (lf 15906250925) (lf 16040845519) (lf 991319)) (node (node (lf 46732801187861) (lf 15772155968) (lf 46732801187861) (lf 46732801187861)) (lf 104465551376534) (lf 15101239449) (lf 3293461)) (node (node (lf 8117414157133615939732) (lf 15436071014) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738356146207) (lf 105785658223678075989245982) (lf 3457353)) (node (lf 125905424130181) (lf 8486430125394151096454) (lf 13282196222757368004680) (lf 3506557))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd04355855d10d5 0x1fb43e049918666 0x26562cf89938e1e 0x265e140828302f5) (w 0x13723e4c7fb0f91 0x4fc38586e10f52 0x15c426e49998ae2 0x266e07d82e689bb)) (q (w 0x1efc4cec7fb0ff1 0x26862cf8699133f 0x17924d1c2a90161 0xc9c0b049a58cea) (w 0x200a4d3c17d030a 0x3cc17349a9900a 0xb6c0af49ab8682 0x48c26e49ad85ba))) (q (q (w 0x1c9e3ef872689bb 0x26be474862d11bd 0xe2e1c5839104d1 0x26c646b850111b1) (w 0x140447949b391ce 0x1c724dac90111e2 0x1d8a38ec74b0fda 0x1fdc3c349b78ff6)) (q (w 0x28c21486ef1373 0x1ef2002c0050002 0x28e2d08803100a 0x1623a5c7ed0e95) (w 0x1fec3cf49bb87e2 0x17324dfc7bf137b 0x88c2f349c18c5a 0x1f0e3e287c29387)))) (q (q (q (w 0x271e2d089c58ed2 0xba24e4c9b70e91 0x273636b89cb8e92 0x1d824e7c7ed0f41) (w 0x1d2c17649d1900a 0x27561ce89d38eca 0x1c1a4ebc62d0d59 0x1eec3c646d18da2)) (q (w 0x1c1e12c84290e7a 0x1aa24ecc3f10035 0x1b5439f49db86be 0xdac354473f84b2) (w 0x277e341898c93bb 0x1c0a4f0c68f04d1 0x1b5438447038fce 0x278e3fd87488e13))) (q (q (w 0x247e458891f0035 0x27962af86330d59 0x279e3d287c50e9d 0x1e8a4f4c4cb05d2) (w 0x168a4f5c7cb0fca 0x274440149bf937e 0x26fe4df84cc9007 0x27623d2c7c50f49)) (q (w 0x1fb43f549d1876a 0x14aa4ecc7650fd7 0x154421c49ed8d1a 0x1cf639e825893df) (w 0x27c625f81530a55 0x21c643888790035 0x21e61fa83ed1255 0xb9c3a5c74b0ff9))))) (q (q (q (q (w 0x15041a689f38d3a 0x1d2c34e49f581e6 0x27de35e88f48e97 0x20c24fcc5cf1281) (w 0x20ea4fdc313060e 0x26dc3fc49fd8626 0x1caa4ffc3a1136f 0x280e3a48a018ff6)) (q (w 0x281639687ed0ec9 0x67c23c85250b1d 0xf442e84a07834a 0x2826348867887a3) (w 0xd342a0874b05c9 0x2836341884c9417 0xe0c1d14a0f907a 0x1df2509c1b51423))) (q (q (w 0x285e3e08a158fda 0x286e2d08a19881a 0x1ce450ec7e70d91 0xda41344a1f800e) (w 0x288e3f6872c9443 0x1e221adc35b1441 0x28762148007143a 0x288627686831079)) (q (w 0x289636b87f90d39 0x168c513c99f0d39 0x2886510884c9453 0x28ae0a785510a55) (w 0xd761ae836d04d1 0x1b4a4f7c55f13dd 0xb6407146d38daa 0x1b5c3cf84c68dab)))) (q (q (q (w 0x27ea517c77b145b 0xb6c33c4a318686 0x28d625d86911467 0x18bc318843904d2) (w 0xeec1e088410b9a 0x1e842638a37908e 0x28c434e87fd0db2 0x177c2ec81e9076a)) (q (w 0x20ec29c883d07ea 0x1af44198a0d1442 0x28c611386b11096 0x283a51cc1f30471) (w 0x28c6518883907de 0x163c290868d0cf1 0x14ec07f84c88a43 0x10e431e82688b1f))) (q (q (w 0x1ab4354868d0d1e 0x19824f7c9ef06ba 0x27bc4134a3b8c46 0x211c1a183411096) (w 0x28fe0f682e8947b 0x14e434c899f0b45 0x188c21c868d1096 0x19a4331848708a2)) (q (w 0x8cc172499f908e 0x8ce1f284070812 0x1a6c134868f1095 0x121c330862304fe) (w 0x1d243fc877d0466 0x1d8c3b286d70db2 0x28dc4cf82ad074a 0xfbc41c88470bc2)))))) (q (q (q (q (q (w 0x88c4178a211076 0x89c1868833147a 0xed40f483f513f6 0x28c426f82f70cf2) (w 0x177c341883d0bb2 0x53c0a686928467 0x209c41481a113de 0x8cc0d481bd036a)) (q (w 0xbe417b88330cf2 0x13942708227061a 0x177c0f483b509be 0x20f41fa8a31108e) (w 0x131a119c84d0d06 0x1df63fe86d90f42 0x16fa4cfc3430d3a 0x1df2510c1f30bf6))) (q (q (w 0x1054334477d8782 0x28de31785cc9463 0xe824ffc9ff0d39 0x29061738a3d9392) (w 0x198c23886370871 0x167a521c3b50cd2 0x9fc3304a27944e 0x26dc34d4a458cd2)) (q (w 0x29261a183a5148f 0xc1c47a88db0386 0x19841568623061a 0x292e1fe84710cd2) (w 0x15c1da893d0a02 0x19a2526c5d90bc2 0x28c41fe8a4f88e2 0x281c43b4a31876a)))) (q (q (q (w 0x281e2c981a90362 0x29324ccc1231331 0x26743864a518d06 0x15041a481410d3e) (w 0xc1c43788eb01e6 0xa7c1348623029a 0x7a43348a450cc2 0x1e02529c1c31312)) (q (w 0x295639887818f8a 0xbe40d34a57881a 0x26644438a5305fa 0x11f4238847900e2) (w 0x14040e183fd1276 0x2944468894d120a 0x15c1f283b5061a 0x293652685d90bc2))) (q (q (w 0x15c52682431461 0x27e2526c5d90bc2 0x1d2417281ed03e6 0xe9431187630dae) (w 0x60a528c3431492 0x254144814101ca 0x147436b82690e1a 0x10e43fc86910a52)) (q (w 0x206431184510d36 0xab415b86690cc6 0x251c4fa885f14a2 0x1c5228ec3430386) (w 0x29460a087158dbe 0xc1c33c851d11b1 0x7a41da822705ee 0x1c42ef85e10bb2))))) (q (q (q (q (w 0x147649482231182 0x1474529c30d11e5 0xfbc1fa84ed09be 0x230228ec233149a) (w 0x46c09f4a4d8446 0x17ec52b823a94b3 0x296e1e084c694af 0x1ff252ec0f510ad)) (q (w 0x1a6426689cf939e 0x173c2e886230776 0xd0c3a5899a94bf 0x29863d284c88e97) (w 0x298e34e87ff8ffe 0x299607d85390686 0x1b2636586c9000d 0x7b40f98a5f12ed))) (q (q (w 0x299e1a189f28d97 0xba4530ca610e9d 0x1b2e07d86cb14d3 0x1b5c0d4870d0281) (w 0x176436588d094d7 0x8cc11185390bbe 0xc3447a46cb8a3a 0xd0c34183ef14db)) (q (w 0x292a537c53913e6 0x17842ec8057076a 0x3ec3658a6f0d06 0x1e7a525c51d0466) (w 0x17ec266823b1402 0x1a441344a018782 0x198c22886310872 0x11642e64a718cd2)))) (q (q (q (w 0xcc01781830872 0x8241978691006e 0x19e4538827b04d2 0xc3417b88ff10b2) (w 0x297c26f822703d2 0x177c2f085d9076a 0xc34478445987ea 0x28044784a7380e2)) (q (w 0x1164539830d11f2 0xd0c19982e10426 0x29bc29c89f3069a 0x8cc11180fb0d96) (w 0x50222cca4b0a3a 0xc3447c46cb932a 0x11640f681f314be 0x177c2ec89f30686))) (q (q (w 0x147411980fb0a72 0x101c243866088b3 0x1ff434c86230b6a 0x1e8436b86d90ef6) (w 0x231c1e084cd0f3e 0x22ea4cac1ed14be 0x27cc1a18a4b861a 0x88c29c80fb08b2)) (q (w 0x38a22cc2330a3a 0xc1c45c4a6f8a52 0xab4397823694e7 0x5043888a710dba) (w 0x234c33c88e50386 0x89c18682f7060e 0x137c1fa8a7300e2 0x7a42c983b50a16))))))) (q (q (q (q (q (q (w 0x177c2f085d90426 0x8cc28e82230986 0x2802538c40108b2 0xc1c45c88df00e2) (w 0x88c29c821314e2 0x29c622c82330a3a 0x23e253ac53914bd 0x102a53bc8df062a)) (q (w 0x29dc1e08a798bf6 0x1c343bd81410386 0xc1c46f4a7780e2 0x1b5c53b899494f7) (w 0x29ec1e084cd0f3e 0xf9453881ed14ea 0x14e42ef85e10bb2 0x1164119851d0446))) (q (q (w 0x17ec517840a932b 0x29ec1e08a7300e2 0x97c3494a2f8a72 0x19e44728209085e) (w 0xdc17b830707ba 0x1a6431185cf0b9a 0x23aa538c69503d2 0x1fe45384a73860e)) (q (w 0x682538c5390986 0x9a40e48a75829a 0x15dc522881310ea 0x168c2cf84870926) (w 0x239446988570386 0x89c186830705f2 0x3d429c81e914e6 0x29c436b87bf132a)))) (q (q (q (w 0x142c26f84e109ca 0xf9451785930986 0x8cc11184590802 0x17642f085df0a3a) (w 0x1a0c46d451d876a 0x1a724cac3ef11cb 0x265446b4a2f8666 0x116428e8a73060e)) (q (w 0xdc22683dc88b3 0x282228ec5cf0cca 0x9a421c89958976 0x29c630d86310c5e) (w 0x29c428ec51d0b99 0x130c0f4822705ee 0x9ec01b820894ef 0x19742e785cd060e))) (q (q (w 0x29e253bc1e914ee 0x235c46f8a7980e2 0x1ff434e83431172 0x1e8436b86d90ef6) (w 0x237a3d0c4c70f3e 0x1e8453dc8d70782 0xc1c29c874b07ca 0x17842ec83b514ee)) (q (w 0x8cc1fa83ef0bbe 0x1cca3d0c22308b2 0x87c13447338dbe 0x29f635e88d294ef) (w 0x60253fc6bd11f1 0x3ec1744a81829a 0x2a160a682689507 0x2a0c36fc6df0ea1))))) (q (q (q (q (w 0x287c12c4a878f4e 0x1c40f98a00943f 0x88c18688bb11e2 0x8cc1098a7d01f6) (w 0xfbc53f853908b2 0x1472500c4590f42 0x1c45388237055a 0x23c445d822705ee)) (q (w 0x272c36b872b0d7a 0x3ec52f81ed0482 0x29f4261821303d2 0x17842ec83b51402) (w 0xfbc22c82330bbe 0xc1c3d0853907ea 0x280650b85a28f43 0x272a53ec6bd1209))) (q (q (w 0xeec2e84a7f81f6 0x1e7c53f84cd03da 0x1ce412c4a8981f6 0x1ffe3ff86988e73) (w 0x10a2545c0710815 0xd6413447898f12 0x1ac44c7435986ce 0x9a43478a32951b)) (q (w 0x7a43348a45053e 0x277433882f4951f 0x16c0a04a9186d6 0x2a5631685ce9527) (w 0x1d2454bc7fb0e19 0x2a6e3e4877a9533 0x21254ec7c90e55 0x1ac43344a9f8056)))) (q (q (q (w 0x2a8e3f2877e9543 0x3ec52e4aa58e22 0x2a9e3b283a294bb 0x2aa6038806d1021) (w 0x504555c9930b45 0x2abe31d85ce955b 0x1ab2558c3bb0995 0x2a3c2278a4304fa)) (q (w 0x1a3c21c82690c7a 0x19e4310863d8d1a 0x7a41da868b05ee 0xfd42ef85e10bb2) (w 0x2162521c4df044e 0x1c32559c1c30376 0x2ade2658ab5937a 0x1b0e36286c3000d))) (q (q (w 0x7cc0a08a971395 0x173a54bc0fb0d8b 0x272c4ba81ed14e2 0x3ec1f283b514f2) (w 0x25d453885cc9573 0x1dfc55c83bb0782 0x1c3438886d70dba 0xbdc47480fb0282)) (q (w 0x1c40f483b5060e 0x70c1118227119e 0x24e41fa85df0bb2 0xc3448146dd87de) (w 0x1e8452186dd0eff 0x1e7c26446dd8466 0x1f9439747a18dae 0x263a521c7110e5f)))))) (q (q (q (q (q (w 0x1b7455cc95b0d06 0x1a0c3a58a7c9577 0x27de3a589f694fb 0x2af62648ab50275) (w 0x29ca55fcab50991 0x78c5414ac18d06 0x14e453e8ac09587 0x29f429c89f694fb)) (q (w 0x27de11986dd08b2 0x29f44fb830711b5 0x8cc36e8abb08b2 0x29f60d8899893ef) (w 0x2a244e581f312a1 0x1fb438749cb81f6 0x4ec3f6c7650e1f 0x2aee16d83309513))) (q (q (w 0x27da560c1ed046d 0x13744434ac58d62 0x1b5c53f44dd92ba 0x236c4a8876303e6) (w 0x137434183a51186 0xccc01c80c50342 0x12fc354801b022e 0x82c337851b0a4e)) (q (w 0x18b44f78a8f0872 0xab4169861b0c66 0x14843348a450cc2 0x89c18382f905ee) (w 0xf941da811b0446 0x177c2f0805703d2 0xfb42098417082a 0x17644fb8ac50a16)))) (q (q (q (w 0xe642c984c30dba 0x3163d482330386 0x14ec38687fb1395 0x236c52e88610276) (w 0x89c18388c313de 0x1a0c4ab81e90446 0x70c2ef85d9076a 0x21bc29d8abc822f)) (q (w 0x89c18389ef14ba 0xed406281171312 0x2b1428583ed03d2 0x164c26186dd13ee) (w 0x21ba062c2330386 0x262447589ef0b1e 0x45e0f48227060e 0x2182209c68312ad))) (q (q (w 0x163c46d44158d06 0x105429d859f0ade 0x89c183841313de 0xfb40f483b5022e) (w 0x1b744fb8ac50a16 0x8cc0e185930986 0x31437087bd0f3a 0x45e1868904818b)) (q (w 0x31408b868314d9 0x14041fe40c58dba 0x13761da893d0827 0xc9c290c28906dd) (w 0x133c35486a506ba 0x136c51846dd8cf2 0x17842ec80570dc3 0x266434188868f3b))))) (q (q (q (q (w 0x3cc4ea47a980e2 0x21741c181f30ff7 0x26cc49d887b125e 0x69c199835d0f52) (w 0x19bc26786dd0d52 0xbf43308a8f0c5a 0xab40f482f905ee 0x1a0c46847a98386)) (q (w 0x11c423c87a91367 0x142c1fe843508fa 0x136c2c983e5076a 0x1a0c4a6443580ae) (w 0x1a1c21a85010f53 0xc1c06282330bbe 0x1e742f085d9044e 0x21dc36e81a6886b))) (q (q (w 0x281c54789990cde 0xff423e847108f2 0x23fc45d850100e2 0xbdc21a88f3136a) (w 0x1a1c18382fd05f2 0x15c0f483e5076a 0x31411985df0bc2 0x10d626d82270bb2)) (q (w 0x15c21a82430dc1 0x24f2121c5d90bc2 0x19e221ac3ef0a02 0x142c1fa84df0c7a) (w 0x17642c983b5128e 0x7a417b85df0bc2 0x21841c187fa89bf 0xccc1ae81f310fe)))) (q (q (q (w 0x1b743548951034e 0x198433784cf0c5a 0x11e452782ad151e 0x25740e1847d08e2) (w 0x230c26e895711b6 0xbdc26f84ed11ea 0x88c18382fd05f2 0x7a41138243086a)) (q (w 0x8cc2ef85e100ae 0x295a121c5d9018a 0xc34121443583e6 0x133e0e481848487) (w 0x1742121c6b10485 0x1c409f44dd87b6 0x18f60f689f889bf 0x1ea236ec0f70281))) (q (q (w 0x10d44a046e1818a 0xed4332851d090e 0x8ea21ac92907ca 0x29c228ec1f30bf6) (w 0x1cac28e894105ee 0x188c34d87f90dae 0xd0c038821303d2 0x1e7611386bd11e6)) (q (w 0x1cb428e863d046d 0xab41d287650db2 0x70c1a1879d086a 0xed403886bd11e6) (w 0x177c2f085d90426 0x116418388d90466 0x24a41fa82431296 0x314370893d07de)))))))) (q (q (q (q (q (q (q (w 0x256a062c0c5149a 0x52c0bf42338d06 0x1b5c3a482e6886b 0x1af61bc8a408c7b) (w 0x33236bcaa5027d 0x1a0c48246d9859a 0x60c42746e191ea 0x1d260f682e48e5b)) (q (w 0x14723cec6831185 0xb7433c47f980e2 0x295428e47fb8972 0x24ea4ccc07114f2) (w 0x52c07149b58d06 0x1a0c47549cb8212 0x2ae24f7c8db13ab 0x90c1fa868b08b2))) (q (q (w 0xed427684128487 0x31602b80c50486 0x312121c9c50b45 0x53c0bf40c58626) (w 0xd3407f89f28827 0x23d634188f488b3 0x6d44e2ca3d05c9 0x27e6341893c93ef)) (q (w 0xcb6197832d0cf1 0x1ee621489b90f71 0xc9c1b849b98afe 0x2c615180b086e3) (w 0x27ea503c2b70749 0x97c1bb4a31826e 0xf044cc437386e6 0x1e7c53580c886ef)))) (q (q (q (w 0xf74265802d0062 0x280c11b479f8776 0x1e7c2e881ed05da 0xb4c316898f0686) (w 0x19a45228661055a 0x1c44a680fb120a 0xddc4bb88d11276 0x24ec215847108fa)) (q (w 0x13f428283fd129a 0xc1c475830d09e6 0x25ac111822711a2 0xf941098313109a) (w 0x177c2ec8057076a 0x173a1bbc0c50bc2 0x25aa2efc5d108aa 0xdde1bb80c50d76))) (q (q (w 0x11622f0c7330471 0x1d4417444598a8a 0x151453147518eda 0x96c12f83968f3f) (w 0x280e2d785e69333 0xf042654a3d8c06 0x293e096891e949b 0x29561aa836104d1)) (q (w 0x1e4c3b8c7f70ee1 0x298e54d840a94af 0x1c1a535c2830309 0x1792538c6430c8a) (w 0x27ac2dd4a7f8b5e 0x1f2e3f287ca93d7 0xcc2547c0a70555 0x18b43534a9b829a))))) (q (q (q (q (w 0x2b1602685e6954b 0x273e26389cf0d31 0x179a369c6d3000d 0x103a563c5af0c02) (w 0x29c0d24ac980de 0x2b3605280ce9597 0x31a3b5c76d0ed5 0x1732567c04b00a2)) (q (w 0x9a2568c62f079a 0xdd2569c36306ae 0x178a1bac25b04c6 0x1db43914ad58b5e) (w 0x2b5e33f89de8e47 0x174a56cc9d90745 0x2b763528adb8cda 0x2b7e01782830419))) (q (q (w 0x2c24d1c4831345 0x79c56f40b180a2 0x1886310869295bf 0xffa328c61d0ca1) (w 0xee42d843ff876a 0xff61da83fc8b63 0xf8a260c3b70981 0xecc1ee43e38766)) (q (w 0xf7e1d983de87bb 0x8aa1f0c3b307c1 0x186c31f422b83d2 0x8360f3820c8c7f) (w 0x83a104c1e70411 0x79c108420f83ce 0x82e0f3820a8423 0x18a2315c6170c55)))) (q (q (q (w 0x79410d46298c2e 0xfa61d883e88437 0x19221e5c3af0795 0x186453846498c32) (w 0x1b3e36780068d27 0x1a363c6c7000d 0x1b6c01240078d9a 0x1b3639a8258804b)) (q (w 0x96236dc73704b1 0x1e1421442598e76 0x1cde3c384288e6b 0x10a239dc78b0851) (w 0x1e3c21447858f1a 0x14663d585188853 0x1462390c8050e41 0x1f940124519900a))) (q (q (w 0x1bd63e286f4804b 0x1c7a389c7c50e25 0x1db437b471f8eda 0x1d663fa87588def) (w 0x1eda380c7f50e01 0x1fd4366476d8fea 0x1cd63fa87348d9b 0x1bea373c7f70dcd)) (q (w 0x1fdc3aa46fb8fee 0x1e1e3fb87d48eab 0x1b6a363c7f70d8d 0x1fdc39b46db8fee) (w 0x1dce3f387728e6f 0x1baa3c5c7e70fa1 0x1f7c3a246eb8fbe 0x1e363ef87968e8b)))))) (q (q (q (q (q (w 0x962003c7df000d 0x1f7c39d42598fbe 0x1bfe3dd86fe8e77 0x1e623bac7bb0ee9) (w 0x1eec3d9478f8f76 0x1b3e3dd86ce8f2f 0x1c6a3c2c7bb0f09 0x1d7c394471b8ebe)) (q (w 0x1bb63af86ec8e53 0x6a218c4310035 0xecc00d43b7876e 0xed61da801a8767) (w 0x6a1dcc3b90035 0x10dc00d442d885a 0x1d7e45e801a886f 0x6a3ccc9170035))) (q (q (w 0x243400d47ab9212 0x1ede477801a8f67 0x6a3ddc9230035 0x244400d47c5924e) (w 0x1f5648d801a8fa3 0x6a3efc8370035 0x235400d47e59226 0x6e42d801a8fcf)) (q (w 0x10e200cc0190871 0x3c21c47f5912a 0x5600a8438801f 0x16c221cc8ad0fe9) (w 0x7ac1dc45b183d6 0x1d7e445875e8773 0x1eaa3ccc8a90f31 0x22743d947ab9132)))) (q (q (q (w 0x1ede44987b68f67 0x1f123ddc8b30f75 0x22843e847c5916e 0x1f5645587d48fa3) (w 0x1f923efc82d0fbd 0x223c3f347e5914a 0x6e429801a8fcf 0x17023fac1f305d1)) (q (w 0x7cc17247f783e6 0x247a41bc9e3100b 0x260c00780150032 0x216e4ec83a090a7) (w 0x185c13984470e0d 0x24ea44ac5bd0b7e 0x25da452c9770782 0x215a456c93b0bee))) (q (q (w 0x179245ec3430692 0xeec26c48d58446 0x242619983a491df 0x1332486cadf0309) (w 0x3d44df491181ea 0x245e55a84cc9227 0x14ec07a891b8282 0x249e500840e9247)) (q (w 0x2782500cabf0281 0x9fe35686a904fe 0x85e10b8219143d 0xb2616482bf04d1) (w 0x2a6a50fc56d0b3d 0xeb4164868f05ae 0x7940f1823885af 0xb64346833094e3))))) (q (q (q (q (w 0x247c42982690296 0x25405280a9014e 0x344067808f012e 0x28aa570c9831162) (w 0x28ae346858b0976 0x24dc24d84a510a5 0x126e02d807115c2 0x2b8625e812b01c5)) (q (w 0xb66083814b05b2 0x494382c0070e09 0x3ac572c04315c7 0x50409f823d01f2) (w 0x2b9e3998a710e2a 0x14ec574c0f50991 0x1a2439787ee95d7 0x167a576c8af14e2))) (q (q (w 0x2bc62978aef8ad6 0x287a579c38f110d 0x47409d4af58a5e 0x1efa57cc0eb15ef) (w 0xbd257dc59f0f42 0x2bfe0728afd83da 0x132c2df8b0185aa 0x1aa2581c3af122a)) (q (w 0x9643ab4b058d1e 0x2bfc11f4b0786a6 0x2c26511870f0282 0x2bba585c0070df9) (w 0x3c45724aef8a66 0x50409f823d01ce 0xf2a572c7330e2a 0x2c362dd85bd03ea)))) (q (q (q (w 0xf7a587c0e702d9 0x9e45834b11806e 0x16342c588529627 0x5400c87b6962b) (w 0xf042074b17801e 0x543e24b1980e2 0x34258dc989001e 0x2b3258ec08f00fe)) (q (w 0xc045594acd80f2 0x3e41e48024963f 0x4fa012c1f500ce 0x229a590c05f0242) (w 0x1f12453c1e30b7a 0x14e42d14b23826a 0x115c01883de964b 0x2c9e089818509b2))) (q (q (w 0xf2a594c4eb11e1 0x2cae11f85c100ce 0x247a19ec33d0d39 0x247a596cb1d159a) (w 0x293a597c12b0262 0xebc2634a4f826a 0x26ec04a8ace9663 0xe2c03c80a50262)) (q (w 0x12bc58e82d70f8a 0x22dc4c488250d6e 0x19ec44382d906d6 0x6c40d482ad05af) (w 0x2b343db4acf8382 0x21dc2578b1d05b2 0xab45678b33902a 0x7040d881c30352))))))) (q (q (q (q (q (q (w 0x10c3614acf963e 0x16e409f823b03ca 0x131c03580f901d6 0x1f643c784950992) (w 0x1104231862b0fa6 0x2cd659885a30b3e 0x12bc58e8acd0f75 0x21b4442882305b2)) (q (w 0x6c40e08acf166f 0x9cc59a81a90376 0x1fcc3998715055a 0x1fc43e187e9137a) (w 0xb5a567c4010d12 0x2ccc0e081b10352 0x7040d881c30352 0x95415d42d7963e))) (q (q (w 0x48450e4b1f849e 0x2cce0728140943b 0xb540f6823105ea 0x1cdc12b8255112a) (w 0x1f243f987150f26 0xb5457e42578fd2 0x10a436980430476 0x4fc47e80e501d6)) (q (w 0x125403582b70282 0x1fcc399871504ae 0x2bf616a82f484af 0x17c09f80430475) (w 0x16f259ac7330e2a 0x39459ccafd03da 0x1f244de836b0992 0x2cee34487e9159e)))) (q (q (q (w 0x2cf65788aeb10dd 0x21a404580f502e5 0x1e4c3738737049e 0x3d442c4b3f892a) (w 0x2d0603582b70282 0x1c7c12b8333167d 0x2d043f489bd1662 0xc0459e87f30e2a)) (q (w 0x168c2cf84631676 0x1fc43e182ad05ae 0x1f244538401137a 0x2b3c51683c9078e) (w 0x2cda12bc6890fd2 0x6a40dd81b10382 0x1cdc578898e85af 0x240c15b84950f26))) (q (q (w 0x168c2cf84630602 0xf1c12b898505ae 0x1f0c1568401145a 0x1fa44de8b310fe2) (w 0x229451642578d12 0xb5e34487e90cf6 0xf2639a87d30c55 0x2b3e30b82730882)) (q (w 0x8ea12bc25705ad 0x185c1e442d780ce 0x2ca659488f28793 0x2cde20083010386) (w 0x12d42ae836b164d 0x6a418088f31566 0x1b343a04b3b8386 0xc044814b3d8576))))) (q (q (q (q (w 0x95c0e18b371676 0x2cee39a8790966f 0x1dc45864b3f892a 0x18aa5a0c4950f26) (w 0x1e1c5a08b4384e6 0x100423184950f26 0x16ea5a0c7e90f92 0x1f245a0843d0882)) (q (w 0x1dda5a0c6890fd2 0xebc01183cb0da6 0x2a3e1ca8a8e968b 0x9a4326822710fa) (w 0x206444e89471286 0x13ac4a64b4789d6 0x8e01181409693 0x2d0415b84eb11e5))) (q (q (w 0x167c2d182570602 0x1a243f887c3166e 0xec41d78a7884af 0x2d2e113835a9683) (w 0x2cd402285b914f1 0x1f4c2b68701024a 0x2d04139862b0792 0x50406a87f10f02)) (q (w 0x1fcc38a8071027e 0x2d3e4c389b8969b 0x62c1d083331671 0xf143824b39969e) (w 0x1f2459a85c1024a 0x1fc43c08b410fd2 0x1c409f814101aa 0x25fa382c7f30e2a)))) (q (q (q (w 0x2d2e0f489891696 0xde416a82ff0cfa 0x7b457e83330742 0x241459c856d0e0a) (w 0x39408d8b4d114e 0x123c5a08141027e 0x1c543b5893b00e2 0x1e043f487c90fe6)) (q (w 0x19ec23186890fe2 0x168c2cf82570602 0x1a243f887c3166e 0x1c1650e89b884af) (w 0x95c453c67b131d 0x2876180890484af 0x2ce633d8b378386 0x1a625a6c13309cd))) (q (q (w 0x78c11d4b4f8c2e 0x296c24a41e583ca 0x1d1c3c786990c4a 0x1a7a5a8c4630576) (w 0x125234fc62704de 0x131c3ab83c10f1a 0x267434e8aeb06a2 0x1fc43e185a308c6)) (q (w 0x2bae34487e9137a 0x2baa5a9c3c71459 0x1a7c4de8b5104a6 0x1fc43e185a3133a) (w 0x2bae34487e916a6 0x1cf41e0878f0929 0x2d3c34e8339098e 0xce434e4b5188c6)))))) (q (q (q (q (q (w 0x22d45a885a296ab 0x1a7c4de8aeb055e 0x2d4c3f887c3133a 0x2b8a575c6890fd2) (w 0x2bd426385b9166a 0x9407587050d32 0x2e40a0813f03ca 0x2cc45a98aeb00d6)) (q (w 0x1fcc39987150fde 0x1fa44ce8b4f137a 0x1fc43e185a308c6 0x409240258d12) (w 0x354081856d0003 0x2d040a0813f0e6e 0x1a64312849500e2 0xcf437d87010f1e))) (q (q (w 0x2cf43a187410e8e 0x1e043f987150576 0x1fa44ce869f169e 0x1fc43e185a308c6) (w 0x2c0411d40b98d12 0x1fcc39987150282 0x22c58783508b73 0x1e4c37387550d8e)) (q (w 0x1c4033805f092a 0x145c19985b906a3 0x1c7c17089b90d3a 0x1fa44ce8b4f0fe6) (w 0x16e649284630d12 0x47409081f50d91 0x1254038813f0476 0x15b439a87890f22)))) (q (q (q (w 0x1fcc39987150b72 0x118c3f4899d169e 0x1fc43e185a3124a 0x189434c45b98d12) (w 0x94c14885b88dcf 0x1b9c34f82e10172 0x1a243f4899d1672 0xf2c3ba87468173)) (q (w 0x7942df82bb00e2 0x2e400181e304a2 0x1b9c34f87f30e66 0x1a243f487c9133a) (w 0xd2400081028173 0x1c1c06a856d0d3a 0x1c45a08141027e 0x1bfc368878f092a))) (q (q (w 0x1e043f987150e7a 0x168c3738463169e 0x26745aa87f10f86 0x1252000c6890fd2) (w 0x1c41e5825194ae 0xc0f181e50b7e 0xb8405c82af0002 0x118c34f87f30e66)) (q (w 0x1f0c59c85a30dce 0x1fa43e4899d0fe2 0x2c2c08140018d12 0x2534275893a8007) (w 0x9400084930173 0xb8459c85a30cf6 0x1a2412b87f10f86 0x459c859e8003))))) (q (q (q (q (w 0x634487f10f86 0x9603380f90281 0x1b4a011c0670045 0x7d40a0813f01aa) (w 0x1c543f941e58462 0xaee21e83ca84af 0xb5a2b6c1470321 0x1f4c3ed86c303ca)) (q (w 0x4fc08e86c683cb 0x108424a42d79642 0x112c1e44421884a 0xf2644a85bd049a) (w 0x112e222844b0b81 0x16e607580e70a8d 0x1e2439d86c90f62 0x2c3426285ba8d3f))) (q (q (w 0x2d0c39f87da8df7 0x1adc48246ff8c2e 0x1c162628b448e03 0x1a22380c701131d) (w 0xc04594425784ae 0x1dcc3d785468e8f 0x131438283cb01ce 0x1d5633d8a1c8e0b)) (q (w 0x1bea3b9c3ef0bc5 0x1e4c3b887871686 0x2d2c17f46fb892a 0xccc1d0837905aa) (w 0x12d426c477195fa 0x19f43b8898e8eeb 0x6423b8c0e50236 0x1ce41bd83a10646)))) (q (q (q (w 0x1dc23c8cb210d92 0x5040f6876b0cf6 0x1fcc38a8231027e 0x1dc63aa81c30d12) (w 0x16821e4c5130791 0x1fc43e183c90df6 0x4ec3f487c90896 0x1fcc38a813f00e2)) (q (w 0x1e5c2dc46fb8d12 0x17045a187d903ca 0x8bc37d84250e0a 0x4fc09d807100ce) (w 0x1fcc59a87330e2a 0x1a243f487c90896 0x1e1c5a185bc83cb 0x8be22584950f26))) (q (q (w 0x1c942dcc67d0435 0x8ec0a080d50d8e 0xf2411785a08df7 0xfbc257841a845f) (w 0x24ec4bf88250c12 0x1c1626583c98776 0x1c142a3833702d5 0x1f6437687970116)) (q (w 0x5ae5a186ff0fb6 0x112c0b583c90b81 0xf2619983a082d7 0x2b8c06c867d02d5) (w 0x26f43f9871f0aea 0x109434487e90f92 0x1e1e3c88ae28dff 0x19f43c380d902d5))))))))) (q (q (q (q (q (q (q (q (w 0x109c37f85a108ce 0x1c409c822f084a 0x1dac15986fb00b6 0x1c7c39187330e2a) (w 0x2cd43f887c3137a 0x1a243f487c90fe6 0x70c15b82af03ca 0x8e01185be8273)) (q (w 0x19ec00087710272 0x1f243f987150386 0x24943aa86890fd2 0x103209cc67b116a) (w 0x185c2de416b80e2 0x189c137869a83cb 0x9be1be83a0845f 0x2d0448584eb120d))) (q (q (w 0x12d408988ee8df7 0x226c42885bf0dff 0x261c39a41e383c6 0x103205fc0bf091a) (w 0x2c7c39a87470912 0x1bac3a2808d017e 0x1be437e80450082 0x50406a81030006)) (q (w 0x14f41708b39027e 0x1fcc37b87150a62 0x1fa43e481e30cf6 0x1a243f887810df6) (w 0x9b429685390a82 0x168205fc1f50462 0xd62375c57f092a 0x2d1c49a8931044e)))) (q (q (q (w 0x217a3a2c1e906ce 0x2bf23b8c85d09d6 0xb5417f87710e8a 0xce41d083790f5f) (w 0x1bac21386cd063e 0x15040f185310a7a 0x1db40f6852d0a72 0x1cd43ba8944884f)) (q (w 0x103453c84890776 0x11433e878d084e 0xc37c86fd0242 0x46c07280d50206) (w 0xadc157813f0282 0x8c40fa80bf0386 0x14f415682e104da 0x1fcc38a876b0a62))) (q (q (w 0x1f240f1867b0f86 0x1fc43c086fb0fd2 0x14b429c85410d12 0x40e06a8002817f) (w 0x15d43c884670b41 0x70c3698ae30852 0x21f40e488188463 0x1ebc56f81850eea)) (q (w 0x1dc416a82ff0e8a 0x24c42758942884f 0xdc1d946eb8452 0x7a43d784270df3) (w 0x109e16a82ff0dd6 0x109c089810f0f65 0xe841bc82ff0dd6 0xb543b8831f0672))))) (q (q (q (q (w 0xe8434b85c0863f 0x1d6c3b783870796 0xf2e0f286db0d9a 0x109e43d84eb10f9) (w 0x4741e5867d063d 0x14f4116823101a6 0x1c8c38a876b0a62 0x1fc43c086fb0f86)) (q (w 0x14b429c854103c6 0x2cd43f487c903ca 0x46c34487f30386 0x1bae03881408463) (w 0xb8401181030462 0x1fc43c086fb0e2a 0x15043f487c903c6 0x70c59a852d0a72))) (q (q (w 0xc7a118c6890fe6 0x14f41e584270266 0x14b429c854103c6 0xce41bd83a0863f) (w 0x1684233818c8797 0x6361e587070aea 0x35c0c6867d063d 0x1c4033800301a6)) (q (w 0xb84118813f0276 0x1dac298853d045a 0x1bec3e187230e2a 0x15040f187f10f02) (w 0x1f240f2852d0a72 0x1fcc0e18b350fd2 0xadc15782b30d12 0x4e405f867b055a)))) (q (q (q (w 0xa542b640d78002 0x8c60388746831b 0x78c17081030282 0x8c409f41e38046) (w 0x1c5459b8b3503c6 0x8c6249840e83c7 0x19ec05f80d703c5 0x1fc43e487810df6)) (q (w 0x150434487f30fd2 0x429681390a72 0x2fe33d89768003 0x2c9a06bc22705fd) (w 0x12d41b581c909d6 0x2cd457f81408273 0x2fa0f1c71500be 0x157409c40018002))) (q (q (w 0xf2e07584c8863f 0x3c00c80150f31 0x15cc0c58386884f 0x16842448b0c8adb) (w 0x1b6c3b7875b0ada 0x1fa43e487070d9a 0x1ccc53887f10f86 0x1dac1d283a30642)) (q (w 0x2bf22b6c6890fe6 0x7b4437894d0226 0x1bf61c082990472 0xe9419987330ada) (w 0x1a243f9876b0746 0x1b343b78b0c8adb 0x1bf434487e90f92 0x1c542b6813f00e2)))))) (q (q (q (q (q (w 0xc84199873314e2 0x1dac1d283470746 0x1dd22b6c6890fe6 0x1bfc2dd47458776) (w 0x1a5c2b6894510d2 0x14b429e85310a82 0x1dac1d287e90f92 0x16e22b6c6890fe6)) (q (w 0x1c9c0f88239166a 0x29c43ad875d0db6 0x19ec1c345b98e66 0xe9419085b90d2f) (w 0x1a243f9876b0746 0x86c39487768b73 0x19c11f47279656 0x1bec2b641f583ea))) (q (q (w 0x15b634487f10f02 0x1b3c1a980e715ed 0x39e366873d0ea6 0x112c33e80710e4d) (w 0x7c413c8239047e 0x1c542dc8b2101ce 0xc8453887e90f92 0x7d43b583a50746)) (q (w 0x39e34487f30e66 0x13ac07286eb1265 0x25140f281ed15fa 0x8f403880b88897) (w 0xe8c39983810532 0x2e634487f30ed6 0x112c05c86fb01cd 0x1f2438a82e10ada)))) (q (q (q (w 0xccc3f887810fd2 0x1a243f9876b074a 0x7c413c85bc8173 0x29c43f487c9160e) (w 0x1a243f987330642 0x1a5a073c53b0a72 0x1d64361813b023a 0xb543a984c503c6)) (q (w 0x185c12783530b76 0x1f2438a82e101ce 0xc841998a710fd2 0x1a243f9873303ea) (w 0x1c12073c53b0a72 0x17c03586c301d6 0x19f43a9805b00e2 0xe041bf835315ce))) (q (q (w 0xb8458180e70496 0x29c43f487c9137a 0xe941d183210666 0x1fcc39981f50ed6) (w 0x2e429d85390d12 0x10c08140b98002 0x29c411e813f0282 0x93e389813a81cf)) (q (w 0x112e0a08a43047d 0x8fa2b6c7810fe1 0x24122dcc1411602 0x2e43aa46978cf6) (w 0x1bee0e581608173 0x23cc03886ff081d 0x1bfe0e18ab31652 0x1c1625a811309b1))))) (q (q (q (q (w 0x1fc43c083010dfd 0x2e4344852d0b36 0x1c9e4868afc8dff 0x9fc1f1865f0835) (w 0x324067829f012e 0x1e41f884af1376 0x43c3db80a50262 0x23c416c836b0e4e)) (q (w 0x23fc43b88151206 0x70c0d48ab31126 0x2c6418081c10362 0x1e0437f84c30a72) (w 0x2e42cd86890fe2 0x1be205cc22d0a5a 0x2764344429f83ce 0x7d407343e3874a))) (q (q (w 0x197e09982fe8b37 0x2d042cf818b15c9 0x1f0c1d1813f14e2 0x1dac38a87330f02) (w 0x1c434487f30fe2 0x1c5439985b88df3 0x145c04581708b73 0x1b2436984290dd2)) (q (w 0x7c424784890926 0x168c2cf804301aa 0x5040fa823f047a 0x1ccc38f87c3027e) (w 0x1a243f987f10e2a 0x23fc58b417180e2 0x1bfe33d893a8dd3 0x139a394c67b1299)))) (q (q (q (w 0x1b243ca474787ca 0x1ac264849501d6 0x16e23aacb3100be 0x2d4c3aa8759945e) (w 0x1fcc38a8025133a 0x118c34487e9137a 0x1dbe21e8a2c8eb7 0xf8c42c836b1205)) (q (w 0x943aa85b90666 0x1d6c3b78ae90e2a 0x1f0c2d1859f08c6 0x1fcc3f487f1137a) (w 0x143a3adc68915da 0x164c09b875b0802 0x1d6e26180b90002 0xf043448a2d0fd1))) (q (q (w 0x1dde16888248ee3 0xccc1a386fd0db5 0x1dac1f183a316aa 0x2d3c3f9873314e2) (w 0x2ca434487e9133a 0x1b9c24a87930002 0x167c23187e9133a 0x1a243f887c30b46)) (q (w 0xd241f146fd8172 0xd3c28b83508f5f 0x1ebc476869d0e6e 0x1c7c17086fd067a) (w 0x43f9873314e2 0x1ac24a8793169e 0x118c3f4899d0dce 0x1fc43e185a30b3e))))))) (q (q (q (q (q (q (w 0xe8a19ec0b90d12 0x1c0c092434f86fe 0xe8c5aa82990e72 0x10c5a78a710ed6) (w 0x50406a8733047a 0x1fca1a8c715027e 0x1a243f4899d0eb2 0x1bf4038833c8dfb)) (q (w 0x94219ec0b90002 0x2c4a128c2bb087a 0x8e40f285c10532 0x1ccc53887e90f92) (w 0x2c1a0f2c3210fe6 0x12542bf84230702 0x1d5c3b6878d0842 0x7940f883530ea6))) (q (q (w 0x118c3f9873314e2 0x1bb43cd41e58642 0x8e6221808b092a 0x1e34003841f0929) (w 0x36428b81490e32 0x39409d823902da 0xd142df81ed15fa 0x17c035825103ca)) (q (w 0xe8c19983210b72 0x1c543b582e107c6 0x29c43f487c90e3e 0x118c3f9873303ea) (w 0x1fc43e185a30b3e 0x16fa003cb290d12 0x3941288afd03da 0x62c2dc813b00d6)))) (q (q (q (w 0x1dac1f183a30666 0x1ccc0fa87e90f92 0x1a243f9871508c6 0x40038577120a) (w 0x1fc43e1859f0b46 0x1e19e80b90d12 0xccc37c88fd02e1 0x1c45a085b901ce)) (q (w 0x1c5405c82e1000e 0x7d453887f10f02 0x434487f30e66 0x5263ad80078602) (w 0x2b9a0b8c3991439 0x118c0b885770eaa 0x2cc42d1859f0ede 0x1c544de87c3004a))) (q (q (w 0x2bb43f987e90fe2 0x2e400086890ee2 0x2412000c149000e 0xc04000867b0386) (w 0x2a425080cc8003 0x192c1fa8484800f 0x2e62c680a90942 0x18a20a4c0190769)) (q (w 0x19220b8c7850fb2 0x405f418b8fc6 0x42fc80be8003 0x7964c9813e8003) (w 0x40c3698aef0851 0x19ec4ae410381aa 0x94619c826e8473 0x9be15782b30e79))))) (q (q (q (q (w 0xe8c1a383810e0d 0x193411385e48533 0x600082388577 0x6400780150fa1) (w 0x7b4011432192ae 0xb840f18afd0006 0x50406a877b0f92 0xe3c18715027e)) (q (w 0x4404280b30195 0x10bc41081c902c2 0x96c12f827b0856 0x8341ef84870926) (w 0x2b7c01b840f0306 0x4dc3938afd0006 0x25cc48e88af045a 0x1c438283bb05aa))) (q (q (w 0x21ac08984eb126e 0x25244ac852d0a82 0x103a001c0010a72 0x166a011c5a1142e) (w 0xe943b2870f1446 0x1e0c3b58250867b 0x16542b9840f0e0e 0x192220fc5310a7a)) (q (w 0x26a4210c6af0d02 0xdf412884238ec2 0x12243c287070fc2 0xacc4c6841f0046) (w 0xccc1ac828f067a 0x13ac49b80710006 0x252443587050776 0x14e42a0853d0a62)))) (q (q (q (w 0x22bc45882e10a5a 0x25cc48e89831302 0xe000890112b2 0xb6419ec1c91659) (w 0x2a1228bc883083f 0x2cb40d082cd0586 0x1ac41084af0392 0x220c1a882d90266)) (q (w 0x26744ac89831162 0xe8c1bc83470f7e 0x1dac1d2834910d6 0x1d741c3457f8f8e) (w 0x6841668a84870f 0x260c45881c9165a 0x16fe0388a588b37 0x1c1a376c0011319))) (q (q (w 0x1dac5a986f984a2 0x273a37ec7c70f7e 0x168c59f8625087a 0x24dc27589490dfa) (w 0x189648e8981115e 0x1f1c1df876b0df1 0x15ac2b985a3124e 0x2d544db8250877f)) (q (w 0x1c424783be8df3 0xabc15986250e0e 0x24744c088af056e 0xefe2b585730df2) (w 0x1bf61d18a050479 0xd1c3838381042a 0x3ac07c869d0d92 0x1ac5738a011002)))))) (q (q (q (q (q (w 0x85637c8789167e 0xe8c1a383810c49 0x12445a98763074a 0x13ac2d18949042a) (w 0x260445789370afe 0x15ac2b98569123a 0x8564ac8577077e 0x1c543998ae501cd)) (q (w 0x249c3e383c50782 0x2c22073c0710b46 0x1d8c3b2899d145e 0xa6614c83a48c4b) (w 0x1c4073848f0c4a 0x15ac2bb83bf042a 0x260445782e10ae6 0x1be416a8959123a))) (q (q (w 0x12bc0b58936842b 0x1924333846508d6 0x1abc3f186810c82 0xabc1cd88210e7e) (w 0x260445782ad056e 0x43c0bd439b868e 0x324052819d123e 0x12bc0e48b15012e)) (q (w 0x1ac49b88210afe 0xd4416c805b00e2 0xe6c1d183831106 0x285443586990c46) (w 0xd1c3b5899d1352 0x1ef43e083330692 0x167c51387c70f7e 0x1bb436086f9042a)))) (q (q (q (w 0x1a544ac85930006 0xe000890112e6 0x67629c84eb1291 0x2bf43b183331449) (w 0x9bc01580290532 0x128c1e787850836 0x8a4429891f0876 0x12ec2f185e70c96)) (q (w 0x4cc2738673097a 0x15cc2b585771106 0x22bc2b4898d0df2 0xfbc480891d1302) (w 0x12bc4104029833a 0x85615682b70cd6 0x106c58a84530309 0x12bc047859b0392))) (q (q (w 0x16c035810f1042 0x89c1148237123e 0x4cc16c82ff0426 0xe8c1bc83831106) (w 0x188c2da886b042a 0x1b0434c83330692 0x1ccc4ce898d0d3a 0x167c3e387bf0ed6)) (q (w 0x1a542c982d50052 0x25ec1f785ed1202 0x17ec49b819d0be2 0x44ac800312e6) (w 0xa63b583a08007 0x1c1c3c1837d066e 0x21ac1f2853f081a 0x22bc25a813909ce))))) (q (q (q (q (w 0x4e6296891d1302 0x26f426580e50e4d 0x21ac3bd836b0392 0x252429d83c11632) (w 0xabc15988210272 0x17ec480822d056e 0x14b449b807112e6 0x1dac48485b88273)) (q (w 0x252425a84e6833b 0x1e0c2068b1907ca 0x17ec2ca8139033a 0x15a449b807112e6) (w 0x220c2b585731202 0x28642d141398aee 0xa66340897a842b 0x15642a6885307ea))) (q (q (w 0x102c07283bb0eea 0x1d943878a150282 0xc7c43583370742 0x854247870706fa) (w 0x22bc25a84e707ca 0x25cc2fd891d1302 0x208415982af00e2 0xd1439e4351856e)) (q (w 0xe8c1d2837d0702 0x8f40218102868b 0x1c3c511813f0282 0xf1443583450eca) (w 0x20843c2840b063e 0x124c24787830f8e 0x139c073819d07ca 0x143c26184b506a2)))) (q (q (q (w 0x15dc44181330272 0x15a44c685730ad6 0x22bc1708593026e 0x262c480891d1302) (w 0x1c44b985fb0006 0x39e0008959126e 0x151c19b84230741 0x1c1c3ee87ad06fa)) (q (w 0x8ea081c7370e6a 0x266439982ff0426 0xdc205820d0f06 0x1c1417a83bb03da) (w 0x21ac18f836b0226 0x10fc24481030a66 0x8b427383e51436 0x262c48e8981115e))) (q (q (w 0x263416a89730bf6 0x208415982af0a5a 0x12d42618901056e 0x5a41918b068273) (w 0x1c843b2818f0742 0x220c385870f0706 0x22bc08d8133027e 0x2ccc3ba41699302)) (q (w 0x8c3e383bb0e2a 0x10ac58843238b42 0x44c382859105ea 0x14cc435831f06d6) (w 0x10fc24481030a22 0x164c26181390646 0x262c48e8981115e 0x14b416a89730bf6)))))))) (q (q (q (q (q (q (w 0xacc0b482b71042 0x24dc038898d055e 0x1a7a081c2e11202 0x1c540f18141004a) (w 0x44c3e785ba8227 0x8c1b58489159e 0x14ec29783c110d6 0x22bc08189490a6e)) (q (w 0x17ec4c5891d1302 0xb5449b807112e6 0x8f4021869e8047 0x288c09f814103ea) (w 0x151c1a287650e1e 0x17ec39a87850f5a 0xe0c553410380e2 0xc7c1b588831612))) (q (q (w 0x130c081853310d6 0x262c48e8981115e 0x40e03889730bf6 0xd4c0f882790b81) (w 0x1d941d183a506fa 0x1cd41b587531612 0x14ec29783c110d6 0x122441081031292)) (q (w 0x1f3c2d0843f0926 0xb84011819d0f8e 0x17ec4c5891d1302 0xb5449b807112e6) (w 0x282011c901131a 0x1b1c3c386ef08da 0x249c10a83c5008a 0x354391876b0bf6)))) (q (q (q (w 0x1f1c38a813f0282 0x1082081c0710b3e 0x1cdc38387dd06fa 0x60c0a185188227) (w 0xdac2ae82f515be 0xd6c11382988273 0xe0c17f8ae303c6 0x260c45788b106f2)) (q (w 0x46c16a85fb123a 0x1c5409f814101aa 0x59428c40d580e2 0x1dac07880d50742) (w 0x35603887150282 0x21ac09c8a5b1291 0x1224247811301aa 0xabc15980e50206))) (q (q (w 0x26f44d48141056e 0x1efc3de8715033a 0x2634011859f0f8e 0x22bc11682d501ce) (w 0x24044ac891d1302 0x25cc2fd80031316 0x8e000893700e2 0xb0c2cd839304d1)) (q (w 0x12bc0e48b2d059a 0x23206ac9831162 0x3041c08277000a 0x1bcc1d183a50186) (w 0x10c56040058eca 0x94072869f05ea 0x1c3c511813f0282 0x1ac15b8005011b))))) (q (q (q (q (w 0xdac16c80d51042 0x14ec39a886b0dca 0x260445785950a6e 0x15cc2b482d5123a) (w 0x13ac4a481330ad6 0x164c585771106 0x30e09982d901a9 0x2cfc06c844302d9)) (q (w 0x1efc09d85a315c6 0x1e9c4de87150e3e 0x30c43580f50992 0x19c02f806b1042) (w 0x256448e8981115e 0x30206ac8830802 0x1040618821056e 0xf2c07a8ae310d6))) (q (q (w 0x26f409f8141004a 0x1f1c3df87150dee 0x256448e88af0b46 0x248c43540e79106) (w 0x208459f80c3078e 0x3c6200891d1302 0x2f43898041027d 0x2c1c11f82770e62)) (q (w 0x1b241be838103da 0x3e41d183a505ea 0x1d9437980e501d6 0xadc1708b091402) (w 0x26c2af845c8207 0x214c48f8633079e 0x178c2f3864b0452 0x25ec1f784e70ce6)))) (q (q (q (w 0x28ac08185ed0be2 0x22bc435836b05b2 0x4cc16a891d1302 0x40e4c584eb1292) (w 0xd1409cc7ed0281 0x1e243c2810301ea 0x121c07882b70922 0x252400280d501ce)) (q (w 0x15ac2bb888309d6 0x260445785690ae6 0x1aba002c959123a 0xe0c57c879108de) (w 0x1f1c39187150ed6 0xacc15787bd1352 0x260445782ad0a2e 0x1aaa06ac86b123a))) (q (q (w 0x3c616180e793c2 0x9ac58a849b0c66 0x2c1c0618a2b0392 0xe0c1be83811106) (w 0x3541d183a506f2 0x22c417087c70ed6 0x25244c18981115e 0x2084257806709d6)) (q (w 0x262c435836b00d6 0x1dac39187908207 0x19c57c86af1016 0x50e1c182b3055e) (w 0x1c2c0b2c9a90d5d 0xab428b83830286 0x208448e8981115e 0x200c357414380d6)))))) (q (q (q (q (q (w 0xb3407841698746 0x72458a849b0c66 0xe0c44180c31456 0x20844c188b106f2) (w 0x5a2078c36b00d6 0x168423284670286 0x1ac41084af0206 0x252429d886b01e2)) (q (w 0x50e4c5852d09d6 0xe8c15782b30225 0x1f1c3de876b1352 0x3c40a18b3f0b42) (w 0x14bc29b853b10d6 0x24744c088af0a5a 0x13ac4a484011316 0x1544429414380d6))) (q (q (w 0x117c081816d8abe 0x220a081c86b1316 0x34405081c90f22 0x260415682af0566) (w 0x247436486f11042 0x2c54061419d915e 0xe0c07888830abe 0x40c56f819d0746)) (q (w 0x3d4435836b05ea 0x1c8c57d80e501d6 0x167c3e3876b0e2a 0x1ac41084af0286) (w 0x262c02d806700be 0x8b44c6800505aa 0x13ac4a489010006 0x44b989590046)))) (q (q (q (w 0x35438a80248187 0x35615b88210f8e 0x1c8c0128af90f21 0x1abc405876b0e2a) (w 0x119c20f88830706 0x12bc06a85a108ca 0xadc15782b31042 0x24744c088af055a)) (q (w 0x7c411b40d590d6 0x46c17f8b070426 0x4fc1bc837d0702 0x1c5439983a3074a) (w 0x1a3c35540f18ed6 0x9fc32e80e68207 0x220c20f82cd0586 0x12340b488210706))) (q (q (w 0x1f1c2d0848708ca 0x21ac1b580d501e2 0x22c4170852d0a76 0x262c4c18981115e) (w 0x39e275894905aa 0x50407a80d501e1 0x39c2cf87c70e2a 0xb544c088af05c2)) (q (w 0x44a06ac4eb1292 0xabc1598b3f0146 0x10405e40e7856e 0x941d2869f04ee) (w 0x1c4c3b3813f0282 0x8dc398872f0dea 0xbfc39f821303e2 0x10a41bc837d0702))))) (q (q (q (w 0x2f40998882817b 0x2343b283a30706 0x3c43e385a1167e 0x14ec435836b01ce) (w 0x22bc170852f0a6e 0xb544c5891d1302 0x1e4437780a0811b 0x107c4418b2105ae)) (q (w 0xabc1598821095e 0x21ac07882ad056e 0x50401283cb01ea 0x1dac38a8723137a) (w 0x2342cf87c70f7e 0x13ac4a480c301aa 0x22bc17082d5000a 0x26344b9891d1302))) (w 0x448089590006 0x1c0230802 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,614087174935532993782779027481),(1,5030602140398645898297601169817625),(3,7637744768021773295756),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(18,10330559509787811454981),(20,1950094376940568608),(81,1724931989905735712),(88,113260906021007),(92,1040449725315408017),(95,15301812324),(98,1121523314164293729),(107,1040435979474034838),(129,1139540462862303419),(137,4259615213975922570278424086425014243451830306),(139,16711139392),(156,1445673074249859080),(164,579421832443704368047410167940),(178,1860056472475123774),(180,38387453479834795660148768),(181,99135754491495030974652441),(182,9335169515514481582200),(184,269902968788186869195566759980),(197,1837529677708247086),(198,3189390417520020448685580660267959151621275666),(242,1589788262325731336),(260,810742502202318980),(261,1026919682631073957),(262,1026915284316102788),(263,1026919682362613892),(264,1026919682631049348),(267,17614360195764927671581866039235985412),(269,1324114368627269638),(277,1035923583082487942),(279,1711436584655921197),(280,99135754568056224505536520),(281,138552827437180),(284,14362288214),(289,1445708812874547232),(295,1932061834005889044),(296,11806488233050628382752),(299,18858582120),(300,14794766160564486242338),(311,122105418783587037975224354),(319,633901773306272447823716139170),(332,136354877923448),(335,108312969494662),(349,127558852821167),(356,8633945523490613641361),(364,968373436358566035),(400,981902380337037398),(401,299484210213223333887750577621363996172296),(406,124258908332187),(414,5030552625516973389041000359534712),(423,11806208967541325561887),(428,8633927506343123763357),(429,9335106447525834768546),(430,9335106447525364908189),(440,9298023808193998979227),(441,1135012671898681500),(442,1135011022027219100),(443,1121523314164293758),(451,14757962747159198941214),(453,8633945526239057166495),(473,887298196832829572),(474,896305396087570564),(475,950348591616016516),(476,124804368744580),(484,1441255788969967648),(485,1531274456545304595),(488,8560320698775009566884),(494,954875284611965060),(495,1026932878649892996),(496,1026937276696404100),(497,4464580475937112850464),(500,12027736550504854511622),(510,963883583378350214),(511,1035941177416278150),(521,66499000599473590939918484),(522,117658214195228),(531,8634103167071704154212),(532,15053020595190753755202),(534,923326993851793540),(536,932334193106534532),(538,66497856775239681491239059),(539,986377388634980484),(540,119860593524899),(549,257506036793989633953746812936),(556,68725181423645),(608,981902380739747986),(615,66497856770734981748236428),(622,8560320698775009263749),(623,10330505466592283009046),(654,89464237222577360865640456),(656,8744621485983115149468),(694,3088713),(711,1531277205324603421),(728,128658297356515),(735,10330856764956007989273),(751,1044961022799618212),(752,15975348768584749072420),(784,138555311210682),(788,1639370194458083372),(789,1639378441399271468),(798,229252201357332),(799,1135037413527748780),(808,131407076245678),(815,968378385436033183),(841,2576140873485644109582156943425570),(843,12885893184),(862,7046949003121733664788),(865,14351864145614343290884),(866,30527332484806378459922440),(867,14499438098204019703812),(868,14647012050793696116740),(869,29319919527889374464344072),(870,14352044302795457003554),(871,14942159955973048942596),(872,3318039),(873,15089733908562725355524),(874,7748447747163028619411),(875,1481701871268839432),(876,7674624745369370738828),(877,14499618255385133416482),(878,10330415389651463372805),(879,3547445),(880,14362869824),(883,1711436584656273485),(884,981897982156210240),(885,10330505466592283009044),(891,3547409),(893,65893578449967793822720146),(894,257511175503540295367743766536),(895,13422764104),(896,141295700901952),(899,2150158270771006118241827568320546),(900,3350807),(903,3449113),(905,3514649),(906,3547417),(909,3350811),(910,2531613),(911,3547421),(912,3383583),(913,3547423),(916,14228070484),(918,544750442628953971534915158044),(919,3481897),(921,3547433),(922,14352044320389790793794),(924,14610298719827390726178),(925,14794766178158820032578),(926,14905446625006743552034),(927,15089914065743839068194),(930,990910129816895557),(931,999917328870326343),(932,169335864131637),(933,4612100396326712680473),(936,238047824478228),(943,756685010740740136),(949,3547457),(951,1878051627853291597),(953,8781695141208057897161),(954,990910129817288852),(955,106114751381520),(958,1715926989540073545),(959,138555176222784),(960,3514697),(962,14942340130748496445506),(964,14610298737421724516418),(965,3252585),(967,3318097),(971,3318109),(972,1026900988382969956),(974,117659019501608),(975,562996686692261908),(976,229254349103124),(978,3514709),(980,14227791956),(981,900800198816596040),(985,954843394345042004),(987,864771401797632064),(988,12950091770787864870978),(989,1134987379439861884),(993,3514721),(994,80273342496894),(996,3416421),(997,3481957),(1000,963850593599782998),(1002,1035908187637710950),(1007,684627416702812184),(1010,1008886589873487968),(1011,810728206269186100),(1013,3449209),(1014,2629913),(1018,1387164214124421140),(1019,107598382910851808959569961),(1020,89464237222577360865640473),(1021,137454121820307),(1023,563009333223923732),(1026,1387164214594281513),(1051,1878056573977665577),(1065,1117012568181407864),(1069,1697892797807820832),(1080,711649014467035166),(1084,1040445326731427912),(1106,1026930674659663941),(1107,16912449657),(1110,1026930674659958889),(1118,810733703222796349),(1130,1071984270166999209),(1138,117659824807988),(1146,117660630114368),(1160,12544200348022021005337),(1161,240188176051521727687804821529),(1163,1265562078530797588),(1165,27808430103891370167140360),(1167,1116972980930379896),(1171,257520848017045989605989679112),(1224,5132068674705623946038599567777845),(1225,2892057),(1226,1017933926738911410),(1227,6383316631413488566420),(1228,105565935476894),(1229,1387155418501259289),(1230,3416445),(1231,4612100396326914105397),(1232,4612172460519766851616),(1233,131401304367238),(1234,1071984270166614182),(1235,544759509646406076895413289100),(1236,3383679),(1237,1387144422915022873),(1238,119858781192347),(1239,1067452076055625780),(1240,1121495268899487796),(1241,11275001896),(1242,13422485576),(1243,3121473),(1244,2555846082063747991168796903096350),(1246,3416405),(1247,29319845709414273399390228),(1248,1139538264443338948),(1249,1044962122311188649),(1250,2398355985748044578848),(1251,1445708813008764960),(1252,2629941),(1253,64383048328718116948459667),(1254,229251731456020),(1256,7933005284632488460420),(1257,1445688469291827220),(1258,12080308276),(1259,1153060608197492924),(1261,9445872513898734166197),(1262,9445872513898734067869),(1263,16643981399),(1265,3416373),(1266,1153060606586618013),(1267,2793781),(1268,382843355278901268),(1269,1535786853541388356),(1270,9335052421375286984858),(1271,14362771508),(1272,9224371956933029240979),(1273,563000534983155732),(1274,563003283292266521),(1275,29318849481640505531203615),(1276,117661972291668),(1277,16710533144),(1278,136903425425432),(1279,4612100385331395133472),(1280,3394583733124747919368),(1281,1044962122512515238),(1282,2629929),(1283,11806208974137992675345),(1284,1017933926403367090),(1285,563003283292323869),(1286,10201260056),(1287,14362542104),(1288,11806488200064138477599),(1289,11806488217657465503775),(1290,3449161),(1293,257520848090832965900962103304),(1295,12986944727639021322271),(1296,13134536684180303421481),(1297,3449129),(1298,229256563753020),(1299,4612122919274463854624),(1300,4612122918174146920480),(1301,1139531116677685405),(1302,229254349103172),(1304,16711360564),(1305,137454121795771),(1306,124259512541371),(1307,1044961022799618244),(1308,89464348029142593159110694),(1309,1153052362061512813),(1310,1121523316177813670),(1311,169335864074260),(1312,2398355985748044546068),(1313,2433305),(1314,1153052362061512877),(1315,176480005750844),(1316,4612172442924828983328),(1317,136900472471592),(1318,1531279404348022804),(1319,1117010915222388856),(1320,1950076232515354632),(1321,136903425425472),(1322,8633945525139679756445),(1325,1531279404817883209),(1326,810733700538114069),(1327,574473397570256365454703108116),(1328,169880721203220),(1329,13171443683126738976776),(1330,4612122914324849532953),(1331,563000535318700052),(1332,414377898519330836),(1333,66497856833789775383339156),(1334,136903559659584),(1335,75868175800576053846638739),(1337,16711139380),(1338,67102393593621030745907350),(1339,70730683680981960566825122),(1340,99135643779503741924089881),(1341,8412616116498780954676),(1342,3579060201952221798408),(1343,1071984270167023782),(1344,66497856896837421320347788),(1345,1387155418031357977),(1347,1535774205734584345),(1348,1445673074249875476),(1349,99135754459968184181399577),(1350,141303955308668),(1351,8781442908838572581009),(1352,77380587498728999045275796),(1353,1261083214357930004),(1354,1139538264443338916),(1355,30528513130475239671799816),(1356,2531609),(1357,75564874335441879278280861),(1358,2924841),(1359,7379454324941129851014),(1360,9335174028461703037104),(1361,3481929),(1362,1153060609606852796),(1363,1891547581784653856),(1364,756683907134595081),(1365,1265564827779727392),(1366,29319845686869884097691656),(1367,9335097462319832473764),(1368,186930197864468),(1369,864776896871931929),(1370,2793753),(1371,154487088513044),(1372,16913186940),(1373,1126004373065261210),(1374,3394583733124747935764),(1375,154487558414356),(1377,1387155418031349785),(1378,8560329705971109666951),(1379,127008962560166),(1380,99135754491495030840434705),(1381,67102393539577835217404049),(1382,62871559003799854343397511),(1384,1044961022799618249),(1385,9335106449725394895010),(1386,1071984270167023814),(1387,2031703),(1388,1697892797807722528),(1389,1130533264211607716),(1390,77380587570812985120686244),(1391,125355601207437),(1392,7932901679850289528979),(1393,212945635287622766310694371332),(1400,12987079838376621940768),(1401,106115690905630),(1402,12986944727088862855199),(1404,10330559504839942021139),(1405,3579091739247865233428),(1410,1153060607593251003),(1418,9150589481488032718968),(1420,812120101569144593535388164121),(1421,981897982155833470),(1422,62871559003799854209179781),(1424,10330361346456337719303),(1425,968356942811529342),(1426,12987070831176964505632),(1431,9150553421901131186296),(1437,12433582936723997425730),(1438,262462633281657466569179283472),(1439,262470492148165809933201719312),(1444,118210989899860),(1446,999917328870719647)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755261,get4 s2755261 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755261 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x163888aa3081d 0xa011c3f50bd5 0x7441d640038602 0x3d457d408d85a2) (w 0x128c42940a18a76 0x23c06640bd8932 0x70c18089008187 0x322000c0010006)) (q (w 0x2a425085650392 0x1a3c35340038866 0x6183800081ab 0xe8a073ca2d0ec5) (w 0x1a044bb40f18272 0x676521823a8287 0x1b220f1c6350d4d 0x7d65908af9004a))) (q (q (w 0x85609f8ab5098d 0xa7a13bc577144d 0x3c1ef4279802a 0x15041a489fe85af) (w 0xcde52383a0863f 0xd162b9856b0f09 0xd4632588790bd1 0x2c6a1a9c9bd0995)) (q (w 0x1ef21cdc9890032 0x14b449343bf82ca 0xf1e29c859e878b 0x9a220fcab70281) (w 0x1d1a210c2cb0582 0x264c2d044238236 0x19cc2f344678282 0xfc40a4446b89ce)))) (q (q (q (w 0xb0c066414987d6 0x11b64db83a487e3 0x16c2237c70f154d 0x1f0c2cf449b8c3e) (w 0x146604b81848a2f 0x159616180a70199 0x31a0cec2130339 0xe0c0b4457f814a)) (q (w 0x1b4118459b8aee 0x101c23485a08463 0xac41a745b18912 0x16d622a83de869f) (w 0x3322dcc99d0dcd 0xe92013c0cf004e 0x15d42d045c1856a 0xdde1bb85e48bd7))) (q (q (w 0x1682312c3430d35 0x1a92324c1c10926 0x1a7e346865d8c5a 0x1752373c3c10815) (w 0x12c56246ed8c46 0xbae36f82ea8ddf 0x1a62378c6350d59 0x80c2e746f3933a)) (q (w 0x121c06746f58c62 0x178c06285e48df3 0x1c162d785ce8e07 0x1c6630185af0b99) (w 0x8a451e47278c46 0x1d1e1e089108e6f 0x1d4e30185af0e05 0x13223aac3c10999))))) (q (q (q (q (w 0x16bc33c45138a26 0x93e127874e8eaf 0x1d6607a853b0999 0x1d6e35a84b10b59) (w 0x102a1f6c3ed0bc5 0x3fc173475d8ada 0xec42fe840a8edb 0xa1410443b1875e)) (q (w 0x1e1e1b286ac8ee3 0x1a223c6c3650d51 0x1c42fe83b10ada 0x1e462ae86aa8763) (w 0x5ba2f0c5e10f9d 0x19aa38ec2e70e3a 0xadc1d147938956 0x1ebe09884e68f37))) (q (q (w 0x132a3e9c3dd0ba1 0x173a3eec3af01f6 0x18cc1ef47e185e2 0x1b409f47e38c5a) (w 0xfde1fb84e68fdf 0x352401c1b10b3d 0x16044f648518c5a 0x21e61f785e890d3)) (q (w 0x1aba44ac34305c9 0x25c06840a38146 0x1852477c4ab11db 0x6f41d04615845a) (w 0x247433d892491ff 0x17443b885cc9213 0x243635a89d68ee3 0x1642488c7e90d11)))) (q (q (q (w 0xa0c1044923885e 0x24261898908926b 0x255e25f815301c5 0x20d24c9c6310b9d) (w 0xe821d8c9090762 0x643d949b78686 0x251e4a38015001e 0x8224ddc5391341)) (q (w 0x173414089cf806e 0x1a9433685cf13b3 0x2786358862d13ae 0x270a50bc36b10b1) (w 0x1adc35649c38b5e 0xd740814a1986ca 0x404369410384d2 0x643ef4a1d81de))) (q (q (w 0x211e423800f002a 0x21a62a484bb10d1 0x1a9a4e1c6051385 0x22d2517c66d06ca) (w 0xd245134a438d06 0xf9c53e4a478a82 0x15dc57d4a5780e2 0x1ac15b80f094b3)) (q (w 0xc1c33d88ae81e3 0x19ec45a4a71916a 0x89c53f48af915e 0x29fe0358140916b) (w 0x1322542c45507b9 0x124c2d14aa38a72 0x2ade08d84e6954f 0xff2560c1b70281)))))) (q (q (q (q (q (w 0x20aa562c5e508f6 0x1c62561cac30626 0x10fc2a34acf89a6 0x3ec0e186ea95cb) (w 0x13dc451882b112e 0x290c44f84f309f6 0x1d3c3898a71111a 0x223456183111112)) (q (w 0x13b444d482b94e2 0x20ae521889f1056 0x20ae415830d1121 0x1942444c53913e5) (w 0x2236331866b08ea 0xf72415c82b115d 0x129c3354891806e 0xd944f248978c66))) (q (q (w 0x20d648488349137 0x1adc44d47dd8fba 0x16e62a185b89137 0x2c621a7c1b3069d) (w 0x6f418f489f8bf6 0x166e0da859a863f 0xa078c1bf01e1 0x6ec05040038856)) (q (w 0x21c00480888143 0x22621f876e810f 0x20823b7c60d13c1 0x10a2041c8cd0106) (w 0x9e2451c52f0a6e 0x7dc17442798032 0x86402f823a83ef 0x18d4166866a80bf)))) (q (q (q (w 0x22be4f382ec8433 0x14b4484c3330992 0x27724f0c6a50d4e 0x1f624eec68d0aa2) (w 0x1a04482478f8f1e 0x115435647d991f6 0x29c622988909487 0x12b42864ac38b9e)) (q (w 0x25c421344ad8b5a 0x18d41b486ac884f 0x14362fc88d086d3 0x256e4ad868512f9) (w 0x26224b8c67b1041 0x25724c1c9830cf6 0x221a2b8c5770ae2 0x15c62b8887f0ade))) (q (q (w 0x25aa573c67b110d 0x15542d64ae98cf6 0x6fc2e04aeb894e 0x2bb633984d88b83) (w 0x2bbe09181af027d 0x10fe2d0843f0b3d 0x85a349c82b0d25 0x20ac36142179056)) (q (w 0x1b1e41586c68d87 0x1b22369c82b0da5 0x20ac36746c99056 0x1cf6415873c8d9f) (w 0x1ce239fc82b0e7d 0x20ac36647399056 0x1b6e41586da8d9b 0x2b8a12cc82b04b1))))) (q (q (q (q (w 0x20ac0894ae39056 0x1c1e41587068227 0x2cf2137c82b04dd 0x20ac0fa4af79056) (w 0x20ae4158a1c83eb 0x256250ec4890e0d 0x20f257ec84909de 0x2bf657e84ed0a06)) (q (w 0x2bfe49e84fb1075 0x1b4a39dc73b0f61 0x3b40c781910082 0x642076c0fd02ce) (w 0x51c020c18f0082 0x3b457280ef1056 0x10a439a871b0f5a 0x167c2d0843f08ca))) (q (q (w 0x1f0c3b087210c32 0x183c1e840ed8ed2 0x59e367873c81fb 0x63e59f82b50e0d) (w 0xad63438afd15fd 0x25040f983111181 0xf4627689430ea6 0x25440f983111185)) (q (w 0x27141e889530ea6 0xe0c3578641036a 0xf4634086830aee 0x1f8a390c38313ed) (w 0x92433286c1005a 0x2084167860b0cd2 0x2bf427589370c92 0x25642c982230eea)))) (q (q (q (w 0x13bc18e4735890e 0x167c2d0852d0e6a 0x7b41d087690f86 0x25644bd89490e42) (w 0xb841cc80e507a2 0xe0c3578641036a 0x19ec34086830aee 0xf461c181b51482)) (q (w 0x44a390c0fb1481 0x1194076824d04a6 0x167c2d0843f0a72 0x29043b487c315ea) (w 0x20d435786190742 0x6d42bb83d10e42 0x7cc46140ed8706 0x1944332424d92a2))) (q (q (w 0x3b4014880a84a7 0x60a014c1b50706 0x2c019802f02c2 0xa1413d866481db) (w 0x1cc36186e287a3 0x1cf438b818c80e7 0x1f920c6c6cf0d92 0x259400c800f002a)) (q (w 0x1c5e36984288dc7 0x1c862af8551108d 0x61239ac1d90759 0x290a0cbc183032e) (w 0x19c435247ad88a6 0x1f8e33e897e8f63 0x3cc42f49c58cf6 0x612521c0fb13ef))))))) (q (q (q (q (q (q (w 0x29da145c28b0512 0x298c2dd4a7783d2 0x384293815e94c7 0x96c131836e82bf) (w 0x8941fd85e695cb 0x1db61a0876c95ff 0x1fca1dec3bd0e2d 0x7cc11f47518ea2)) (q (w 0x1ebe1fd87ae9603 0x2622581c1ad0281 0x2c264bc8b078d02 0x16f2585c0fb0279) (w 0x3cc17645e18bc2 0x2c1c3038978961b 0x2c3e0ea81a4960f 0xf720c5c73f0315))) (q (q (w 0xc344c14b11806a 0x173c4e785cc9627 0x1aec2588660962f 0x186c30e870312ca) (w 0x98416989830c3e 0x1a22130cb1304ca 0x181c4c1426595b2 0x187446a426184c2)) (q (w 0x14141fe48d58c3e 0x182c46a4ad989e6 0xcfc39f426184c2 0x1a044bc48d5866a) (w 0x2c4e4e4839e92f3 0x1bf24b2c6bb12c9 0xe8a58cc1c300e2 0x9845844b1b8386)))) (q (q (q (w 0x2c26038823e84c3 0xe923f5c7eb0d11 0x18743314b1f85c6 0x25e2130c2610c36) (w 0x262430f861d0e06 0xbb2130c26112ca 0x2984173461b83da 0x187e07d863c8c3b)) (q (w 0x1a62130cb0704c1 0x281411f477d8efa 0xffa4bcc3a512cb 0x9844c1498980a6) (w 0x59e117816684c3 0x8fa4c1c6cf04dd 0x125a0f8c1f10566 0x4a44e54a059676))) (q (q (w 0x168a4e5c4b905ba 0x2986247840f088a 0x1a403086c70e85 0xf2c5714b078572) (w 0x2c9e038840e9643 0x168a4dbc1c3136d 0xdf439e4b298a6e 0x155c3c34b2b8702)) (q (w 0x12c43334b2d8d72 0x2cce13682e49663 0x288242dc85b0d11 0x1f263e48b358782) (w 0x1e6a59bc48d0e0d 0x26f42c74b39838a 0x2cf608086c89677 0x2a4635a85571521))))) (q (q (q (q (w 0x285a313c6270d35 0xa4410d469b86be 0x1ba210dc23b047e 0xbb2374c54b0aaa) (w 0x189a50bc1f30682 0x8a42f34627868e 0x2d0e182884c9683 0xbb25a2c7250435)) (q (w 0x1625a3c1ef067e 0x14d43c44059814a 0x155c42e4b4b8a86 0xcec1724b4f925a) (w 0xdec1bf873896a3 0xccc30d8adc96a7 0x24d230dc62d13ae 0x111c3144935805e))) (q (q (w 0x16bc30085cc888f 0x237c47089af15bb 0x9a6130826896ab 0xd721c5c2610715) (w 0x9841ac435d84c2 0x29561308a5486b3 0xd6a569c26115a5 0x984007435b84c2)) (q (w 0x9fe130827e801f 0x52164c2610591 0x98400c401584c2 0xb5e13082d68033) (w 0x522210c2610841 0x984081414984c2 0x9e613082788207 0x1f9a130c26114ed)))) (q (q (q (w 0x193454747e7801e 0x1d6a53bc2270586 0x643dd4a8f83a6 0x6400a87e696af) (w 0x18440fd89928fcf 0x20a407d887496b3 0x2d76047803896b7 0x2d5e007801516ad)) (q (w 0x2d7e19a833f0e79 0x2d8641f80fb11b9 0x297441380ff1061 0x2540a6826896c7) (w 0x2d961ae818502fe 0x21da5b3c37f0e0d 0x9a25b4c1cd03ba 0x25fa1c9c3950726))) (q (q (w 0x5400d49c39386 0x1ab200dc00f0032 0xd6c3544b6b8502 0x2dbe1c4826896db) (w 0x2dba5b8c53b10dd 0x188c5314b6f871a 0xef61e183bc96e7 0xf0e07580f90da5)) (q (w 0x2dd635a849d0b59 0x29d61c98a7504d1 0x247a5bbc4210759 0x23825bcc12f0252) (w 0x2b142f34b7b8d0a 0x21ac07a8848958b 0x2df634287d481eb 0x25fa5bfc6830f89)))))) (q (q (q (q (q (w 0x19342f24b818d0a 0x2e162a588529707 0x12a624f84a910a5 0x214a5c3c1c5154d) (w 0x193c3334b898b12 0x2e3631d82689717 0x17442e780351509 0x2e3e29c8abc950b)) (q (w 0x2e4642b836511a5 0x4fa237c46f027d 0x76c3ad4005800a 0x2e162aa8b848eb7) (w 0x2e4e31783cd0ba9 0x1bb631283bb0dd9 0x25aa5cac14b123d 0x93c1764b978d06))) (q (q (w 0x2e6e4f3876c9733 0x14d43834b9d8b1e 0x11f44294b9f8a86 0x1c9e1dd87269743) (w 0x2d4a5d1c4a707b9 0xe5417f4ba58d92 0x2ea630f870c974f 0xe825d5c4a30cd5)) (q (w 0xc4456b41398272 0x2ebe0d7813a975b 0x5f25d8ca510f4d 0x1a0c5c04bb3829e) (w 0x2ede35b8900976b 0x2ee62a4855310a5 0x1ab45ddc63504d1 0x2efe5c18268977b)))) (q (q (q (w 0xe4c17f867505b6 0x2f0e3588ad69783 0x27a25d7c123175d 0x29a25e2c1f30782) (w 0x1e942c74a6983e6 0x11c42d6458f8e9e 0x124c564447988f2 0x181c306896c9593)) (q (w 0x2f263418116978f 0x29fa13fc52d04fd 0xebc1de4bcb8382 0xef62db84ca875f) (w 0x9a22dbc64b0cd1 0x2f2456b4bcd8156 0x2f3e56983ac9793 0xf3413c84990cd5))) (q (q (w 0x173c2e6868d0842 0x18b455288510cda 0x1436286897697a3 0x1fd25e9c5d512e5) (w 0x183c5e84bd593c6 0x2f5e0f989e097a3 0x1eaa5ecc38b16ed 0x2f6e00c800f002a)) (q (w 0x2b4a54cca9905d9 0x10825eec6630c9a 0x12642db485190a2 0x259615b89648b6f) (w 0x1aa25efc5091099 0x2f7c4c64be18aa2 0x10e41344bdf8d06 0x1a3c381864d0c96))))) (q (q (q (q (w 0x18cc31a866d0d1a 0x2a1e54384c897c7 0x2a1a5f2c64b0735 0x23ac29681f301f6) (w 0x2092543cbe30d52 0x128c38a82191796 0x19345f287a704d2 0x1a3c07d87030992)) (q (w 0x23ac296866d0d1a 0x2a1c35686a7116e 0x1a0c4c6850512d6 0xd044574a8797be) (w 0x22be2968b4f0992 0x19b434782bb1779 0x142c2c988af0d52 0x136c261813701f6))) (q (q (w 0x2d3e46b88991792 0x7cc5a783131071 0x2a1e543893711ae 0x2d3e3038609126d) (w 0x2a1c5dec68312ed 0x31420d4a87969e 0x209444384af1782 0x16c08d83bb116e)) (q (w 0x2ebc0a0813b0996 0x1d3c38987a51796 0x70c0f980fb05da 0x2f5a5d7c8eb1792) (w 0x128c5f288eb0d1a 0x9f452e866b0cc6 0x25aa5ebc63506da 0x14141998bd7175e)))) (q (q (q (w 0x2d3c2848a0d0d06 0x26d45438bbd15ae 0x2a1e32381688a13 0x6140a7809d10a5) (w 0x2f0c284409d82fe 0xfb632583ec8a13 0x2e025a7c50512c1 0x70c57d45098a12)) (q (w 0x1a0c2844baf81f6 0x17c62f885bc8a13 0x19aa5a7cb4f1261 0x173c20c8bc384f6) (w 0x16bc38c8419962e 0x142c4bf8bd78c1a 0xc4c31684db0986 0x141449d4bdf8d62))) (q (q (w 0x2f5c4214bdf97be 0x164c2b7850b175e 0x15be18984db0986 0x2f5c2e781ed115d) (w 0x2f7c2b78b4f0b5e 0x1dbc296862d1792 0x20e22b7c60d0d62 0x15bc07d884317ae)) (q (w 0x15be358862d0626 0x16bc38c8bd71585 0x10642e648af8c1a 0x1a142b744198c1a) (w 0x1dbc4578b7b0a12 0x142431684c30d62 0x2c5c5e185ce8a13 0x2c5c13d85ce8adf)))))))) (q (q (q (q (q (q (q (w 0x1a342a886aa9587 0x26cc2848ad6969f 0x2ebe189850a8a13 0x21325e1cbe50e05) (w 0x25da5ebc0fb0626 0x9a25ebcbd7178a 0x19b43478bdf8576 0x13240dc8bb097cf)) (q (w 0x14243418bd697d3 0x1eb44484bd793aa 0x2a9433685cd0b9e 0x1eb6306862d0d62) (w 0xb400784830191 0x7b42ea83dd0062 0x19ac4f0827d05a6 0x16a45b18ae50cc2))) (q (q (w 0x154c2a485570b4e 0xe6426d8baf0626 0x1ac4306862d1792 0x1dbc26187ad0d46) (w 0xe4c0d242d38802 0x22bc1698b7a8d47 0x130c5eb862d0ede 0x2b5c4d986b10a12)) (q (w 0x1426300870485a7 0x1c1603581bf0895 0x2e321cfc763073d 0x1c42334aa58d1e) (w 0x2a943564b7b8386 0x2e9a552c35d0d52 0x2dac5574b8d844e 0x14940b04aaf8c76)))) (q (q (q (w 0x38429384c096d7 0xb6c519833101c3 0x2e4e3078b92974f 0xfb244bc6b5112d) (w 0x1a545aa43ed8c12 0x2ebe3038be296ab 0x145a169c30705a5 0xc4416945178ad2)) (q (w 0x1ab43478bba85a7 0x2f261ae8bbb8d52 0x2f5e0df806d0281 0x2b5a5f1c5571791) (w 0x19c417f42d385a6 0x2e262c18b8897d7 0x2b2e1c98acb14e9 0x4ea558cab10b99))) (q (q (w 0x53c0d04bed8372 0x1ac0df846e97df 0x2fc602d841a88df 0xb4a5f9c1cd0b59) (w 0xfb41cd42d38cfe 0x11341ee4bf58d1a 0x1422208c41117ef 0x14aa4ecc5af13b2)) (q (w 0x2c141344bf982b2 0x19b4354435b86b6 0x2634280894c960b 0x1c325fdc2d30d06) (w 0x1c43624bfd97aa 0x23444bb88eb17ff 0x237a600c1c31276 0x3002601c8b90bf6))))) (q (q (q (q (w 0x13f44a64c018d06 0xb4c341896b131a 0x157453b8bc8980b 0x2fec6008c04980f) (w 0x93c1744bfb941a 0x2cac520411f823e 0x2524282893e849f 0x1ac431684189803)) (q (w 0x2b3c2854c058b5e 0x1c1a567c62d0ede 0x30145674c09855e 0x3002605c4db0b26) (w 0x13f44574c018a02 0x1ac4316876f159e 0x136c6058c01115f 0x2432567cbfb05a6))) (q (q (w 0x2fee300862d13b2 0x22ba567cacf13bd 0x14045294c018a02 0x23e2605cacf05a6) (w 0x303618688f117fe 0x21dc40a86b1180d 0x7040d888931566 0xb4c5298c0d061a)) (q (w 0x205418688d2902b 0x23da40acacf1816 0x205452984fd061a 0x294a40acacf05a6) (w 0x136c52588151802 0x1e1a40acacf05a6 0xc3441947878aba 0x2056567881510ef)))) (q (q (q (w 0x277a525c64d0cd1 0x95c0a04815902a 0x277e03885fd04af 0xeb2529c0a715a5) (w 0x2ace1b28bc90582 0x2052567c33504dd 0x4440c248158cfe 0x2a40d24c01811e)) (q (w 0x11cc0674c078b12 0x96612c83869817 0x9a21c3cbad1029 0x2ebc35442a18542) (w 0x2eb638a86dc902b 0x6a5d7c3831481 0x6e2ae854d0ab2 0xbfa2a6c44d07bd))) (q (q (w 0x42421a455985b6 0xbb413683a4886b 0x2da442c426d867e 0x303615b823e96d3) (w 0x1ec63d8865b1349 0x10e400a80190765 0x1362607c3db07aa 0x3c16b8019076e)) (q (w 0x2f2216bc439002a 0x2c6a21cc1e9044e 0x1b1c5a24c119656 0x2c7e58f823e8d8f) (w 0x1a941f283bb16e5 0x17ec5f385e915da 0xd9440a8786968b 0x1fba40ac6b10aba)))))) (q (q (q (q (q (w 0xdf41374b73837e 0x2c7a609c3a50742 0x25da58fc76b0e66 0x96c3268b83168a) (w 0x181c5e48439115e 0xc444688a8d00e2 0x140449d869509b6 0x22dc079886f0aba)) (q (w 0x1a0c1c380e515ae 0xe1c16987a8870f 0x2d921c3c68311d6 0xe1c50648af8392) (w 0x1a9416d8520870f 0x14865f582ff0d52 0x2f625a2c0a50191 0x1aa4356868f0c6a))) (q (q (w 0x2c4e589880496cb 0x17825ecc3331009 0x18044ec45e183e6 0x2d9260ac62d13b3) (w 0x24da5b2c55d0396 0x16d260bc82100da 0xa4457b45b58016 0x213452b893a9833)) (q (w 0x2a640a04a57910e 0x306e1a080f31533 0x17323c6c55d0f19 0x1b5c2064c1d89a6) (w 0x134c34f8c0e8daf 0x18b43a987190c96 0x307e23f86668d3f 0xd5c56984211715)))) (q (q (q (w 0x2e2e0388aee86af 0x2eea610c4a11039 0x1bec0c14bbb95a6 0x6e40f98c1a8df7) (w 0x1dbc33687e09847 0x1834316865d13ae 0x309632886668fc3 0x6921adc36906b5)) (q (w 0xd945b2436980a6 0x123c29f85a296cb 0x30a615783a2984f 0x16da606c06f1819) (w 0xe0461445b78c12 0xb0e16182689853 0x151a34dc69b1721 0x19c36e473b8e76))) (q (q (w 0xe161c286ae9723 0x30ae07b80e90da5 0x1146228844d0b99 0x24ea599cb330749) (w 0x2a2a2f9c97f0be6 0x4bc17f43e787ce 0x30b623e81a29517 0x2a2a55dc3891575)) (q (w 0x98c1ad4a8b8452 0x1ac45db435b84ce 0x30be2448112976f 0xe1a53bca77115d) (w 0x2ed456b8503060e 0x27264e488049863 0x113c2d3851f0ac1 0x1586068818502f6))))) (q (q (q (q (w 0xcda619c1db0b59 0x14e43ff4c358686 0x70c4ef47ff81f6 0x30e633d8980986f) (w 0x294c0464c3b8626 0x261a529c38f034a 0x13cc61c4c3d8cf6 0x301a61fc955130e)) (q (w 0x192c56a4c418266 0x23f618688fc95ab 0x30d60d783831869 0x23f261cc3071871) (w 0x1dbc4c248fd8386 0x26f4264852d0a72 0x25bc47e81410e1a 0x13b44a280fb178a))) (q (q (w 0x238c18888cb00e2 0x1ac434f48cb9302 0x232e46589328d3f 0x232a47ec0fb0275) (w 0x30e461e898109ee 0x30ec4228c3f12c6 0x1682422c955130e 0x99c0ae4933838a)) (q (w 0x25561698238928b 0x1e0409f84230819 0x108e3f987f10e2a 0x10a408e81210da5) (w 0x19fc27482388da7 0x8e24b7c72912c7 0x13d411c4c398cfe 0x25ba61dc96f05a6)))) (q (q (q (w 0xd8c34b495592aa 0x293234bc6350d5a 0x21bc4bb876d13ce 0x1a5c33d88eb1276) (w 0x25bc5b184f10a92 0x9a432e8c3b1456 0x5642a4868d16da 0x22da34bc95510d2)) (q (w 0x1a5e34b89558cf6 0x8741518b0f0639 0x12b24f3c39505fe 0x4cc11c44ad8d0e) (w 0x197424d4b0f85a6 0xa8c0d385270cf2 0xe5416a82ff171a 0x15244b78697161e))) (q (q (w 0x196c5c145278d1a 0x12b427884e707fe 0x16b40d282f70156 0x14ac0a78ae503aa) (w 0x149c4f386750cee 0xe5426186870866 0x1a5c58786a90d4a 0x1a342a4896f1876)) (q (w 0x12b600b89448157 0x1a340ae83270d51 0x2dbc06b826882bb 0xd8e1b186f081af) (w 0x37c27383ff01ae 0x57400880dd02b6 0x7540ee84ad01af 0x12ec43485490866))))))) (q (q (q (q (q (q (w 0x37e35c858109e2 0x21a425d843301ad 0x1ae42c0854909e2 0x29c1648bce81af) (w 0x268c3d882fe82b7 0x14c1ff815b0162 0xe3c09981a509ce 0x56625d843302b2)) (q (w 0x108431a8b6f0759 0x35c1b28b2d02aa 0x16b4278886902b2 0x35e2c085490d72) (w 0xd940c2875b013d 0x22c408c80ab095a 0x35c12e8017001a 0x1a342a489db085e))) (q (q (w 0x13a427a84f310d2 0x27e06f86b90b02 0x2ae46c82d311b5 0x256206bcba90281) (w 0x37e4ae830d0cf6 0xe1c5da409f813e 0x1a342a489db026e 0x252208cc09f0d72)) (q (w 0x464186884909fe 0x27c33f809f05a6 0x4661868ad6813f 0x25620acc7291291) (w 0xc34274815b8472 0x9762c28b7482bb 0x1c428e8291047d 0x5740ac429183e6)))) (q (q (q (w 0x22c208cc119061a 0x11ec333415992aa 0x173c1418b1682bb 0xea406a82c8895b) (w 0x46416980de81ab 0x6b4186888281bf 0x1ae45f143a9871e 0xe3435c8bba89ff)) (q (w 0xc045ea88e68a4f 0x239a295c63b12e6 0x25cc18085d3147e 0x19b427889370782) (w 0x246c1dd852b0d4e 0x1c344f185270a5a 0xc3427f80f50282 0x37c08c86b90752))) (q (q (w 0x1ac1c68ad316de 0x21ac0db8a008753 0x3ec035852d0aae 0xb9c19989d689ff) (w 0x3ec5ea897313c6 0xc0447384ff0d72 0x2faa293c119061a 0x69435484770162)) (q (w 0x21ac2c383650b5a 0x6b40db811b1106 0x1c340a0813d0352 0x239c07d84ff0a4e) (w 0x1ac08c86b90602 0x37c18688210752 0x4f607d8bc48163 0xe9c5f582a50ccd))))) (q (q (q (q (w 0x1ab406a86a515a6 0x24dc09e89730c72 0x161427884e310a6 0x77c08c86b90b5a) (w 0xc04473809f0952 0x37c18688b10162 0xa9607d8a0081ab 0xe3c62043a780e2)) (q (w 0x24dc1d381ab1106 0x155c5dc886b09e2 0xc0447380d50a5a 0x22c408c80b103be) (w 0xc2446680df061a 0x2c61868849061a 0x1b7c33d87f511d5 0x35652e84cd0f4e))) (q (q (w 0x2fc06a867b1149 0x77e33d88d081ab 0x19ec42640d581aa 0x46418080d5074f) (w 0x155c29680b10612 0x23ac5e2893a81ab 0x2d8c05883a98cf6 0x2c405f83010232)) (q (w 0x2fe18480b103be 0x27c12e89e5084d 0x35405f836503ba 0x77c1d486b901be) (w 0xc2418080b10232 0x211c07d87e68753 0x3940c2845b04ba 0xd9459681dd0752)))) (q (q (q (w 0x27c06a8301017e 0x271205fc0df0232 0x2fc18080b117f6 0x19ec47540bf8612) (w 0x9763d0872a81ab 0x6dc4438c071049 0x1c438a81410356 0x21bc49d839b0f4e)) (q (w 0x221a0dbc67b0992 0x19ec55e886f0356 0x29421cdc11b0266 0x221c3d380710356) (w 0x19ec264886f1276 0xe6c0db838f0753 0x2c406f809f03be 0x155c5b185530a5a))) (q (q (w 0x4641848301017e 0x77c0ea83a8813f 0x155c5b183a7013e 0xc2418080bf0a5a) (w 0x37c27881190162 0xc841698946813f 0x27e185809e8163 0x133205fc07103c9)) (q (w 0x1c5407c81410042 0x37e3df89bd0f8e 0x46609a812d0765 0x70c159834712f1) (w 0x16bc30185e2826b 0x7561588b3e836f 0x12f416e812d01c5 0xe6e1a080288643)))))) (q (q (q (q (q (w 0x1742175c2eb1001 0xd0c01443a98c06 0x11de2498a1a88b7 0x2c9a254c1bf140d) (w 0x29ec46b88b91806 0x7ac2f344ff91b2 0x22841f7852783d2 0x18e630687708a57)) (q (w 0x196e41683131161 0x2b1234bc62d0a11 0x7a60f581e90026 0x15f235cc67b0f89) (w 0x1824295457d8f72 0x1bc60778b3c8a57 0x196a3b8c48f0e0d 0x79c07e465b92aa))) (q (q (w 0x11c41ff40fd83d6 0x1ee633e891e8f63 0x177e0f581e70bbd 0x2442434c3451655) (w 0x113406848a597aa 0x29fa4a2c3dd08ae 0x11e41fe496f837e 0x4cc1c782fe88f3)) (q (w 0x268e0998aca92f3 0x29324edc0711615 0xa0453549e5956a 0x2d12145c28b0ba6) (w 0x11ec33245d380f2 0x28060e28a0693cf 0x47e07481f3023d 0x168a503c539131d)))) (q (q (q (w 0x2b52526c48f0a7a 0x133c4374a5187ea 0xa1444644cf904a 0x2632446c25b04f6) (w 0x17241074a6b94e6 0x6e460d45c9806e 0x29fe1a18a2494e7 0x29cc437855d131e)) (q (w 0xd0c54c4ab58a5a 0x2a345524abd8386 0x29cc55e886f131e 0x82412d830d120a) (w 0x39401984d5041e 0x25ac17081ed116e 0x140449d807109fa 0x223226ac8d1109a))) (q (q (w 0x1c64345888d8c1a 0x1dac2544aa5850a 0xf9c0e48783104a 0x24ec42685f514ae) (w 0x29f41f2873687cf 0x54c0a787c5110e 0x25fc53ec70317ca 0x1c44b5834307ce)) (q (w 0x2a34482884d1276 0x1c44828a7310de 0x22321f3c84d1276 0x6140c183e714fa) (w 0x134c2e485c707aa 0xa041418aa50776 0x13f44b582e10412 0x21bc26a84ed12ba))))) (q (q (q (q (w 0x1c40f6890514e6 0x234442685011276 0xf9e4b284a88507 0x72405484a10191) (w 0x17d452b83e7104a 0x18bc0078bc312fe 0x136457684b70b9a 0xf6c426893b00e2)) (q (w 0xc44340c98c1a 0x280457788250007 0x156c3b1870d001e 0xd0c0648ab50a9e) (w 0x29cc437896b0d2a 0x326426893b00e2 0x3244c7855d0edd 0xb84141802b005e))) (q (q (w 0x1354276895d09fa 0x7b44828a7310de 0x2134280893b00e2 0x7240b040c991a2) (w 0x13640c28183096e 0x3c577800282c3 0x2ad42a7855b0e1a 0xd0c1f3882502c2)) (q (w 0xa04005802b006e 0x83c2fd898f04be 0x25dc56f8c310416 0x2414539886f0192) (w 0x257427e82e103da 0x140449d807109da 0xc3426a88d1109a 0xae3068a368007)))) (q (q (q (w 0x2802001c0031319 0xa064c4930486 0x2634188898d0626 0x2572001c94d14d6) (w 0x2bfc46841618cfe 0x17b42f985fd0b5e 0x7fc3e242439276 0x24ec2fe824311a2)) (q (w 0x9a419582fe8487 0xaec16e87fb0446 0x16bc46881fb025a 0x24ec2f982430bfa) (w 0x1a2427585ed116e 0x1d44141c003129a 0x3940f682f311d6 0x1356277894c87cf))) (q (q (w 0x1b022e4c8b70231 0x128433286610eee 0x34c38b476f904a 0x1a4244848f0a22) (w 0x101c13c87c500c2 0xf941fa83fb0816 0xeec492898709ce 0x24ec25a89c5006e)) (q (w 0xc26a884d1692 0x25341ea84e912d6 0x23ac586886e8e2f 0x2236199835f06ca) (w 0x19e417782e511d5 0x121c33586a105df 0x70c1f185a1055a 0x7b4199888d120a))))))))) (q (q (q (q (q (q (q (q (w 0x19941e882c287c7 0x1a34607847f08e6 0x1f0c1f186ab0d1e 0xa0c3f987f10dbe) (w 0x135442684b5116e 0x171c274896b0006 0x15a44a684d30b96 0xb3c58488d087c7)) (q (w 0x11fc3b746a1855a 0x5fc0ec86c08edf 0x1504243886f0cd6 0x221c0d8859f0b42) (w 0x1dbc13c85250b16 0x20944b581ed0d42 0x172c343898f0ad2 0x14964b583bb0462))) (q (q (w 0x1dbc13c852305dd 0x1b7c3e185250666 0xa0c3f987f10e66 0x8c4412871707c6) (w 0x24ec25a868703da 0x135442683e71692 0xeec274896b0006 0x134c2e583d50b8e)) (q (w 0xb7c4ca42ef929a 0x2b1c2f1826117ca 0x54c33880e284c3 0x13841fa827913e2) (w 0xba4079886f04c2 0x23440fe81fb11d6 0xbbc2f982430bfa 0x1fcc3f886df0f02)))) (q (q (q (w 0x171c1ea84d30506 0x2d2449d84b503da 0xc26a884d07ce 0x1bcc3f44153929a) (w 0x188c316898f0506 0x54c1f387750a5a 0x10c09f4243929a 0x2b744e2426180c2)) (q (w 0x54e00181530486 0x25fc121c67d0005 0x2c8a0a9c1530c02 0x13944e14283825a) (w 0x179a177c24302a6 0x6c4300813f033a 0x17f40388133110e 0x25fc2d782ef11a2))) (q (q (w 0x54c08d84e50486 0x135442684e912d6 0xc0f68b491276 0x153c0074153929a) (w 0x13a44b5419d8ab6 0x13bc000884c8487 0x45a142ef89b6 0x54c46884db041e)) (q (w 0x2bdc0e08aa687c7 0x1f0c58482910676 0x1fc43998ab5144a 0x261c34487f30fd2) (w 0x1b121f3c52d00e2 0x157443780f30376 0x1c43ba83e7131e 0x13bc42684eb1276))))) (q (q (q (q (w 0xbbc475820b04d6 0x7b41f180370066 0x54c28688d112ee 0x2534121894d0006) (w 0x26ac11884ce8487 0x1fcc3f886df0f02 0x84448282810d12 0xeec181830911d6)) (q (w 0xc241cb42ef806e 0xfec3e282dd05fe 0x844273825b04be 0xbbc11183030b22) (w 0x10bc22b85c9138a 0x22b41ef896b0856 0x13a4269884d1276 0xdc25a84ef09d6))) (q (q (w 0xc0a9824309ae 0x13ac4564211929a 0x263c2ae84d885df 0x26ac072834310de) (w 0x1fcc36f82e905ca 0x23ac18489050d12 0x213425a81ed0606 0x90c10882ef09de)) (q (w 0x5844a6800302a6 0xdc40c240038006 0x16bc1d4415382fa 0x8462c58c0e82c3) (w 0x90e2d78377036d 0x239a177c1b30f35 0xd1439e40d581aa 0x18dc5d543719852)))) (q (q (q (w 0x5241f5800e86ef 0x2fe05f85a08293 0x23aa059c2a90165 0x1a0447042a98d02) (w 0xf8e15382688753 0x2aa1f3c5510fcd 0x235c47484c309ee 0x12ac2b240ab9362)) (q (w 0x17bc4f5874687d7 0x188c31689af14f6 0x1942267c40111d2 0x2aac5eb44d595ca) (w 0x46c00245238926 0x1d1c1dd8b548a4b 0x23a45d8853b0eb2 0xc4445c80ab00e2))) (q (q (w 0x1c45d845c78376 0x172605583111172 0x19ac186847509a9 0x7b422582ad0cc6) (w 0x29ec3d6860d0baa 0x133c2e487590776 0x1ac42e385d70bea 0x2ac038840111d2)) (q (w 0x130c0dd83111172 0x215c29d813716c6 0x45600481148897 0x236c22584ed11b1) (w 0x8f2225c9fb13aa 0xab410985bb153a 0x198433485e90c46 0x157c1f344758c0e)))))) (q (q (q (q (q (w 0x223c325864d1792 0x121c1e2843887cf 0x181c35884750bd2 0x1dac1e486a6878b) (w 0xbfc3c1862306f2 0x13940628a7914c6 0x300c53d83c507ca 0x13b446c840111be)) (q (w 0x70c18888b900e2 0x19d433684fb1062 0x181c35883e70e06 0x2ac4ea88db0896) (w 0x1ac41f3875311d2 0x13fa1e2c8e90896 0xf943bd8475090e 0x188c2968a63145a))) (q (q (w 0x29ec3818a2f160a 0xf9c46c88df1806 0x100440a86070f5a 0x1c422581630d36) (w 0x234c35983191062 0x22e405588e9078a 0x2ae47583a90622 0xe1c18cc4f311b5)) (q (w 0x237418982a911c2 0x2842055c8e90156 0xa241f142a9835e 0xf16192866b0cd2) (w 0xcb21e4ca550759 0xc3447340e181c2 0xf9e27d88e487c7 0x6dc2f2805708f1)))) (q (q (q (w 0x15e28286030b5e 0xcb433c85290c41 0x112e1c48558836f 0x11d61608ad310a1) (w 0x38a267c48d0b39 0x18bc56e40e385be 0x2ca27fcc0f09ab 0x18436440b38906)) (q (w 0x72c0d0406180d2 0x194c35444838266 0x1dcc33785598d56 0xe0c35745bb8ce6) (w 0x1adc23a45c78aee 0x172633d88e688eb 0x11722e5c42b1245 0x1cd21e7c3cf0136))) (q (q (w 0x1804528466385a2 0x1d603a8b448d37 0x101c207803f07d1 0x1a860e489a2807f) (w 0x16762b984890b39 0x1ace16886bf1661 0x200a0abc15715c1 0x4408a46f38aee)) (q (w 0x1c5e2a78bb2822b 0x172239ac1c10fdd 0x29406645c989da 0xb2452a8a808ea7) (w 0xf6c3ba42bf857e 0x17262e488ea8593 0x1efa2f5c4890bd5 0x115c1ee47599676))))) (q (q (q (q (w 0x9f4150476f8062 0x12942e9427d864a 0xc962fe86888543 0x2182252cad70471) (w 0x174e46d883d01e6 0x11723b9c1bd148d 0x2e92049c3d70126 0x1b223cdc11d0242)) (q (w 0x1b323f3c11d0242 0x2d02366c37f06f6 0x12fc50443f387e6 0x1b5617e86d48fdf) (w 0x89c45a82a705fd 0x6456883fc854f 0x16bc2f3847b07fb 0x200e25f84bd0022))) (q (q (w 0xf741f6c3ed0031 0xbc42e885cf08aa 0x19bc00585af174e 0xbc625f84bd0972) (w 0xbc417c88030bc9 0x4b41fe42f18b5e 0x179c2f282ff08f6 0x19e419586910022)) (q (w 0x462d782d505e2 0x17442e7845507d9 0x1b5408582f3150a 0x19e419686910022) (w 0x4616a85af05e2 0x16bc11386f504d1 0x264a085c011002e 0x36c153826905e6)))) (q (q (q (w 0x16bc008801705aa 0x173c14482f4854f 0x1a0c4ac42f18406 0x1a0c4a742f3931a) (w 0xa9c1788bbe8657 0x16bc00b80110216 0x1294179401185aa 0xa9e35c891e8217)) (q (w 0xd454283f30765 0x16bc10182f10ba2 0x42a01ac01105aa 0x3f40f4410b860e) (w 0x174426e83b281fb 0xbc6275810a8407 0xc1c1f6c67b123d 0x10dc2f183fd97ca))) (q (q (w 0x80c10383b5085a 0xc92101c5af0022 0x115603885fd0eba 0x22c422a83030ebd) (w 0xeec2778307105a 0x149c44c85d107ca 0x44101800d03ce 0x80e17885af0216)) (q (w 0x3a178c3fb1681 0x12961d983d90c96 0x1744103842d07f9 0xd41348995094a) (w 0x179c2f18527044e 0xbc4101801105aa 0x2f7a1fec5af0216 0x17441ec800f132a))))))) (q (q (q (q (q (q (w 0xb5401a83b5040e 0x16bc17882030022 0x4608583fd07ea 0x340f385df0fa5) (w 0x80c1fe83ef0022 0x18042d7810b05e2 0xd64da892a8023 0x42e41d82d31079)) (q (w 0x80e46082d31185 0x1732103c7db088d 0x3cc56043fd981e 0x2b745388696894b) (w 0x180c12144b98c5a 0x18b430785ce8487 0x30ca0f5c1eb03ce 0x14c450e44bf8962))) (q (q (w 0x10fe21f859f0b42 0x55a293c14d0345 0x74c603415785be 0x177e2ab875a83a7) (w 0x2f42307c60115a9 0x1adc5dd46d58d6e 0x1d6e35b8b648deb 0xf12373c5f70dcd)) (q (w 0xe3c241427d84fa 0x62e30c818a878b 0xd5a241c1c91595 0x19b45fa43578d6e) (w 0xafe0ec82be8c33 0x11ba382c2b70e09 0x1adc559446f856e 0x1d7e2fc88a48ebb)))) (q (q (q (w 0x148a0eac25503a9 0x71406442558382 0x63e0ea818e8193 0x2aea0eac0fb06a5) (w 0x5563488a5502aa 0x255a1a9c3cd09a9 0x160c5f943cd85ba 0xeec5f844d58a96)) (q (w 0x121624e84848a47 0xa822c1c48f1651 0x12c41f842a1812e 0x1f4e0ea870c87e3) (w 0x2fba3c8c35d0f21 0x1a044c747db838e 0x205618888ce9007 0x25d2416c5fb1601))) (q (q (w 0xc1c0554851978a 0x2296279895a911b 0x13545ab862f0add 0x205411686bb0962) (w 0x22942d7860305c2 0xbf424144d5911a 0x1aec3258a450bca 0x221426a849f0b12)) (q (w 0x6e40d7882310da 0xc4c42588b3037e 0x127e45285af0c06 0x132c1dd8a3f02c1) (w 0x50438689e3137a 0x1c4452877f093e 0x212c07d88151272 0x13f44a5888d0626))))) (q (q (q (q (w 0x252c44680fb10a2 0xc4c425881509fa 0x1bf224fc5051272 0x162c5a644d5856e) (w 0x27940a045e58976 0x14d42a18a048eff 0x1dfe038877e902b 0x2362365c0710d95)) (q (w 0x1fac3fe45c98b92 0x70c59247eb8d3a 0x7d60fa8b529047 0xb0a2e4c5390b91) (w 0x2d8c3cf42c3859a 0x234c0558857117a 0xc623cfc68707c6 0x1724055431993aa))) (q (q (w 0x189a2e4c31911ba 0x11b61a382b308da 0x81a1f3c3e711d5 0xe0452d84c70e7e) (w 0x26a438186410d5e 0xce41a38607137a 0x26ec51387bf0f7a 0x23740e188e3078e)) (q (w 0x1a1c1f188d30632 0x237a103c0ab11b2 0x296c26386990e4e 0x23642e489bd133a) (w 0x173a1a3c0ab09da 0x189e3188b59153e 0x1df4311868b0cd5 0x254068862711be)))) (q (q (q (w 0xbc435081c9059a 0x121c24986071026 0x1e7c1a387bf1046 0x1a1c1f188d3111e) (w 0x21d42b480ab11b2 0x13b42e482070aee 0x237446b883113de 0x1efa103c8eb0632)) (q (w 0x70c1e38347868e 0xf8c469831911ba 0x2ac27688d90d0e 0x223c52283928c4f) (w 0x176e2ed8b4c8e4f 0xd1c41184870e4e 0x189c2b4857710ea 0xf8c469831911ba))) (q (q (w 0x236430386730d0e 0x1c9e05588eb09da 0x204c16185db0cd1 0x2a6c41184870926) (w 0x15a42bb8875068e 0x27fc3138333117a 0xc6446e81c3111e 0x19d434383e311a6)) (q (w 0x23642e486070ce6 0x19b405588eb09da 0x121c51d89ba868f 0x1c427389270ad2) (w 0x22e460180c50bba 0x21d418881330cbe 0x70c39383470706 0xf8c469831911ba)))))) (q (q (q (q (q (w 0x181c33986750d0e 0x23ac27688d90b92 0x29ec34580ab0b5e 0x16bc4f784ed11b2) (w 0xf9c41888d7040e 0x27ba055c8eb0752 0xbfa055c0ab09ee 0x25436c4207934a)) (q (w 0x2ae05580d48633 0x50409f81210785 0x2be4214878900c2 0x6c457a85830bd6) (w 0x35635b8b7680c3 0xd1e16884af1599 0x108411e82130895 0x11f44c4423d855a))) (q (q (w 0xd7e1af80aa8753 0x7240d181770ac9 0x4bc3cc43e3814e 0x16342c5842687cf) (w 0x17265de89508897 0x1722209c54f0825 0x2a6a225c0970896 0x1a444f882df02f2)) (q (w 0x29421382690f32 0x25445480a9014e 0x5e6225808f012e 0x68c0d2814b07cd) (w 0x112c04781c902f2 0x68e14d818a82f3 0x22a404a839302f1 0xb7e1c88a5482f3)))) (q (q (q (w 0xe46255863308b9 0x2aa1f3c7590b45 0x3ec4444427860e 0x117632b8ac28897) (w 0x2e3a2e4c6811261 0x1a044a945db81f6 0xc5618a80aa8bbb 0x189e0d08481033d)) (q (w 0x27da180c3010155 0xdda36cc0ab14ba 0x13c461c42cb8596 0x1d4607d87508e4f) (w 0x30923bec67d0fa9 0x2dbc1c684210c6e 0x1bfa3cfc42b0712 0x16d437d47278e4e))) (q (q (w 0x19bc294832f09b2 0x1e3c314432f8306 0x1e7a220c441092a 0xdde25183770c12) (w 0x12562c88499183d 0xbec61c814909cd 0x1a9c337868d092a 0xe242108377071e)) (q (w 0xbee35b8b6f0c6a 0xdde4de80fb0991 0x2b4c37f872705f5 0x207a17dc38d12aa) (w 0xab411e8a3900d6 0x8f607d825d03be 0x8f441785e11081 0x19ec286423d855a))))) (q (q (q (q (w 0x17e42f0423d847a 0xbf411e88c11282 0xab432b85e90426 0x158c3318175075a) (w 0x182435b83090daa 0xfbc28f852d0616 0x13ac35386330c46 0x174c3af41758d6e)) (q (w 0x1bd40ba8238847b 0xb8418583871576 0x5d40f1826882eb 0x19ec30c41758d6e) (w 0x18240ba8be70596 0xbec1808727138a 0x2ba0bac6ff0d6e 0xbfc0cc804f095e))) (q (q (w 0x16dc33a82ab0cd2 0x182415d864d044e 0x230c11e8950809f 0x13c4e240af85c2) (w 0x5d413182c101aa 0x13e17d86b70dfe 0xc2c1f78387015d 0x182432682270bd2)) (q (w 0xd9437f89c505c2 0x2be180804f15a6 0x5d617086d91731 0xb840578c151389) (w 0x2554184804f0602 0x2be1758624809f 0x2e8a0ccc4b90fc1 0x1540d241e3806e)))) (q (q (q (w 0x1a7c60281988473 0x1c1c2448b7a8333 0x8f60e18c2906e2 0x8f412ec3351335) (w 0x1f1c5a3858315e2 0x1c4c38a89e30ed2 0x70c07d81410e1a 0x2d7c609423d80e2)) (q (w 0x13b411942639852 0x2614490823d1296 0x24e427b8ab88467 0x233c189884b0466) (w 0x263c00880ab0622 0x1dcc269872c8557 0x4a406e857110fa 0x1fea06dc12d01b6))) (q (q (w 0x9e426b84d114de 0x113422d80db07ba 0x12b40018037053e 0x173c20c866b13b2) (w 0xc4422e80ab0c96 0x180c2d787030022 0x3763f7801881b7 0xf4c00789950a15)) (q (w 0x9a406e83b307b6 0x164c06d86310c5e 0x16bc381864b0576 0x2ac53281370c06) (w 0x60c20a40db8022 0x173c4ec84ad0006 0x14a419b831f0c46 0x134c2688c0f0eae)))))))) (q (q (q (q (q (q (q (w 0xbfc285837909ae 0xfcc178873700aa 0x192c2c980db0452 0x16bc38183110686) (w 0x70c53281370c06 0x15634580110156 0x1a4433c84b713f1 0xc0078269132a)) (q (w 0x58431c802b0c62 0x192c15d80550e32 0x180c2d787030622 0x15600880ab14ca) (w 0x31c43081c910fd 0x14c341845b1416 0x113425982f10dde 0x12b414f81ed0006))) (q (q (w 0x17342e784190cd6 0xbdc1348a3d0c62 0x1a2c02a82dd05b6 0x117432582bb0b26) (w 0x180c2d787030622 0x15600880ab14ca 0x15444e84ed01f9 0x44055860314ca)) (q (w 0x27f42818a0c80ab 0xc4c50640c7856a 0x12b454f856081b7 0x3762d785cf13b2) (w 0x18bc350858b108d 0x20340e480dd0c62 0xbc441488390192 0x209c41e845b09ee)))) (q (q (q (w 0x1174325882f109a 0x39422c84c30cb6 0x2ac1a1853913e6 0x15400880c701b6) (w 0x180c2d787030622 0x212a02ac3130556 0xc440cc40c78626 0x15600880550d62)) (q (w 0x441888c150f59 0xb6c4ca800e81b7 0x2c5c13482090c5e 0x17345fb856e81bb) (w 0x297c06e8631040a 0xc4c419850b01f6 0x180c15d80110156 0x36c48188f31126))) (q (q (w 0x1d5a06ec30d0b5e 0xbc414f82dd097a 0x188447a86030b5e 0xdc1ee825f085e) (w 0x194c2e685cf162e 0x1c0c325859301ba 0x442d789050c06 0x23cc06d89030a72)) (q (w 0x13b447a40dd861a 0x15418880dd120a 0x13dc47a40dd861a 0x154186890501ba) (w 0x3761ec800e80ab 0x36a07ec49f12d1 0x18b43f08c05183a 0x4430185af0d62))))) (q (q (q (q (w 0x60e5cb894e81b7 0xcaa0ccc4fd09da 0x1b7c1768b6109f6 0x24fc1a186251002) (w 0x81605588f712d6 0xd43418b8b1099 0x22544d9874f0e26 0x20f461a895c8453)) (q (w 0x2d6c05742298452 0x2ac1a1822910fa 0x30b430742298dc2 0x5340a986e90b4a) (w 0x23cc22c885916d2 0x183a12fc1870156 0x152c293800f08fa 0xaae3488ba684f3))) (q (q (w 0x169413c83730ace 0x9e600885af0b52 0x2ac1a18b63015d 0xb060e68152815f) (w 0x2304494807114e5 0xb04057885f1076 0x8a41c9825f04f2 0x814282850709e6)) (q (w 0x7b449a803304d2 0xac311863103ce 0x2ac38c81610c72 0x180c15d830d0022) (w 0x66406d80fd0b5e 0x173c0f1856e8057 0x16ac32a80568067 0x2be35d84f30b4e)))) (q (q (q (w 0x179c00782f90555 0x15c23c837308fe 0x180c2d781530b5a 0x24f202bc0090022) (w 0x2aa401a41618f52 0x3ec31e870d0282 0xdcc0ed8161141e 0xd60d480ab0666)) (q (w 0x19a41568a4911e9 0x1a4406e864b0486 0x78e00880ab0c06 0xbe42198ad91479) (w 0x78c3ab83310982 0x36c02b81a9006a 0x2c44311876f0a0e 0xf74004800b05b6))) (q (q (w 0x9a407080af0c5e 0x4435d80330c62 0x180c28281e90576 0x1d5a01ac5af09e6) (w 0x5ea02bc6910a36 0x13042b38a330652 0x38401a85a900ae 0x2c441ee82db0016)) (q (w 0xcc318862f04d2 0x13cc35d876f03d2 0x180c15d80110a0a 0x2e5c019c0db0b5e) (w 0x66418680db01fa 0x664019894f0056 0x36c07e802b061a 0x2a143188152806b)))))) (q (q (q (q (q (w 0x2a7c4a240578b9e 0x15c4e7803704f6 0x12a40a0881d0352 0x18f403887630e1a) (w 0x20fc5b0892d0ede 0xd418982f109ee 0x1164431899f0a5a 0x231447b893f0686)) (q (w 0x66401583bb0066 0xc3400880ab0c06 0x15406d80fd0b5e 0x2a2458d402b8622) (w 0x2b2458f87828067 0x21da01ac06f038a 0xb4c43040558626 0x4f4478405790be))) (q (q (w 0x296a057c8f911e6 0x36e3a787a50a72 0x3862bb89c71425 0x2c4a000c0010155) (w 0x24b20bdc33506fa 0x20fa0ccc13d09ee 0x24fa0ccc1990626 0xac4af819909da)) (q (w 0x3ec4e984a88333 0x60e0cc818283c7 0x109c0c183111189 0x2be05788328307) (w 0x2544495813d1079 0x152c00741998d06 0x4f442641e78aaa 0x23444bb82059276)))) (q (q (q (w 0xc4c18881610453 0xc1c05584f30a0a 0x1f42121c4fd0056 0x6643ce425f8d06) (w 0xc4c18380ab0486 0x13cc28281610622 0x22ea0b0c02b09fa 0x4f443d40af815e)) (q (w 0x5840c1419990e6 0x60e0d78bae82c3 0xd12121c5770d95 0x98c614843f14c2) (w 0x9e603881c3026a 0x233c063813d1295 0x14b45e4427b92ea 0x15dc1cd8afb10aa))) (q (q (w 0xaae44581c301f6 0x14b429d8bc910a9 0x1a8442a42c19116 0x8642cf85690eda) (w 0x204424386df0f7e 0x9544df87a7137a 0xaac0cc82c10eaa 0x222c1e081c301f6)) (q (w 0x14b45824255827a 0x15dc0148afb0666 0x17a42728b8d0332 0xaec32682270cea) (w 0x70c07d822904aa 0x231c11e822884ab 0x136c4228255122a 0xccc0148828847b))))) (q (q (q (q (w 0x296a12ac6a914ee 0x2b2440682550a5a 0x2d8c3e687810f4a 0x19b45e28a2101ca) (w 0x9561e085fb0156 0x2f145b187211791 0x95438182bb0c96 0x196c41788410452)) (q (w 0x13b40578161047a 0x2ac189830d0622 0x8f60158607060e 0x9562a8855f128d) (w 0x13940148b8d10f9 0x19d458285e90666 0x10e45e482bb0c9a 0x145c39842ab913a))) (q (q (w 0x84c17e851d09ce 0xfd438185e90ce6 0xaac29682550c96 0x1c44a68c2310be) (w 0x27f44a088c10386 0x2bc0b0827b047a 0xc4c186831109da 0xac30383070156)) (q (w 0xccc13f8afa847b 0x11cc0cc8aa10052 0x19cc27385690b1a 0xd44381822705fa) (w 0x24bc26d864b07ea 0x8a441c81c301f6 0x13b405789291132 0x2ac189830d0622)))) (q (q (q (w 0x5840158607060e 0x9ee07d89088333 0x113c0788219102d 0x1a345f58bdb06f2) (w 0x2f0431a827b0d4e 0x3ec29681f31132 0x18cc4f0427b8266 0x2d342f2866f17b6)) (q (w 0x15dc43d827b018a 0x3ec2968afb0ad2 0x22fc0f988390386 0x2bc4948229125e) (w 0xc4c186831109da 0xac30383070156 0xf2a062c19902c2 0x19c3a78ae30f4a))) (q (q (w 0xe6c50b8175007a 0x21741a08c230a76 0x70c49480fb120e 0x2e3443d406783e6) (w 0x17a419984e50052 0xaec3268675160a 0x31403384391792 0x20e445f892f0452)) (q (w 0x8f444c89291272 0xac26d84ed015e 0x181c18380ab02c2 0x19e18683130622) (w 0x31649c83871255 0x1f3c5e087150b7d 0x188c01485bd10fe 0x2f9c58286a50666))))))) (q (q (q (q (q (q (w 0x10e45e4825b0576 0x70c61188610aba 0x29b441e85fb00e2 0x230c4a8824d12ba) (w 0x2ac0b0802b070e 0xc4c1888607060e 0x233c11980aa82eb 0x5d448180c70622)) (q (w 0x181c0f48307018a 0x19c18985930a16 0x5d44c78161061a 0x19c28581e9018a) (w 0x181c18381610b26 0x70c54b40678626 0x31e3a787f4818b 0x9f421c864d040d))) (q (q (w 0x14ec354805706ba 0x23f408d84c90a5a 0x2f9c06387130f4a 0x1ac40d84af0432) (w 0x29b407d81c3018a 0x80c4508951127a 0x13dc55c83870216 0x58401580670a02)) (q (w 0xc4430383070156 0x20dc38640578626 0x98436340678686 0x1c42fd851d018b) (w 0xa4c3cd8258818f 0x2d444db83a504f2 0x278c3c087c30ece 0x31c39587310e5e)))) (q (q (q (w 0x3a407b806709be 0x17ec03881351532 0x24f4280892b0217 0x29b41a18a650386) (w 0x230c4a8890f049a 0xc440b0802b0bae 0x211418380ab00ae 0x24a40f9810a82eb)) (q (w 0x70c4a0890b1182 0x13dc057834314ca 0xac2eb817509da 0xc34189831102c2) (w 0x211418380ab00ae 0x20e406d8804815f 0x20f402a84f70686 0x2bc4178841056a))) (q (q (w 0xc4c18881610056 0x15618380ab00ae 0x152057c313141a 0x278c5a840db8d06) (w 0x31c14982590e56 0x272436e89b7074a 0x1c42fd8067026a 0x7cc08f85011276)) (q (w 0x25dc4a68925130e 0xc4401585d711a2 0x2ac532834300aa 0x24140e18057060e) (w 0x584057830d01b6 0x24ec03384de818f 0x23444bb894d0a02 0xc1c055802b14ca))))) (q (q (q (q (w 0x15409180570622 0x58405780c70362 0x154341830d120a 0x192c1fa85e88057) (w 0xae345802a80ab 0x1d202bc2890c7d 0x6d40704067839e 0x2be1df859e80eb)) (q (w 0x2902063c6470145 0x1a0447d40db866a 0x9a085c02b01c3 0x162c5fc40278586) (w 0x1a04468411f8976 0x23b2091c02b1192 0x233209ac1d905a2 0x21e2091c12303be))) (q (q (w 0x1c5c16b41618c12 0x23c3ba82c907ae 0x29fa0bac1c9033a 0x1adc1b141998a72) (w 0x6e4079826c833b 0x25c2b2835c839f 0x7a61b380aa83bf 0x2aa100c2010155)) (q (w 0x43c055420385ea 0x41e08380aa821f 0x2aa103c3030155 0xb540554219860a) (w 0x8ce170836e8453 0xc720fec1fd0155 0xb84104423d85c2 0x83e170820e8413)))) (q (q (q (w 0x2aa105c2e10415 0xd64055424d86d6 0x9e6170837484b3 0x2aa13dc2d90155) (w 0xb84572427d93ba 0xaae5a180aa84ff 0x2d8215aca910155 0xb8429042c185c2)) (q (w 0xb561ad80aa8597 0x232a16bc2e10c71 0xb840a942d985c2 0x4600880aa82a7) (w 0x132a055c2e10229 0xac4a140218042 0x4345ae41159292 0x7be0f782ec85b7))) (q (q (w 0x4a609781290fa1 0x277a097c06d0949 0x11342ea42e18356 0x24da175c62f0cd6) (w 0xd7c48042f58dd6 0x220c0c1884885ef 0x73457542f9931a 0x2862bb80a085f7)) (q (w 0xe8c2d88af51811 0x6d43b1877b0f7e 0x434082842c85fb 0xc161a2843e8607) (w 0x1a044a9802b02b5 0xc1e01585dc82b7 0x56c4ae431d92b2 0xc7e18e895c82b7)))))) (q (q (q (q (w 0x247a195c34d0c79 0x13ac61c43318efa 0xcdc27582f2866f 0x124c49943378a02) (w 0xe941398624869b 0x156c28c42738686 0xd6609883f686a3 0x8c6344856d0461)) (q (w 0xd6e199899b0499 0x6121afc0fb17ad 0x2ac2087c08f021e 0x4b4273436381f6) (w 0x4040fb412d897a 0x103c23086e683ef 0x1ad412686ac86cf 0xdbe2c0885286d7))) (q (q (w 0x17b42fd8aff0245 0x2e44367826286e3 0x5d6088817486e7 0x21221bacc2f0b41) (w 0x48a1c3c84d0cf6 0x12bc1e84389840e 0x1bc26a438d8c12 0x2534169895c875b)) (q (w 0x200437684ca877f 0xb9c3a786df0f4a 0x2b8a1ecc34301f6 0x17c1b943f3808a) (w 0x17e3b587150e66 0x102a188c3110245 0x133a023c063008e 0x2ba44b343f78ae6)))) (q (q (q (w 0x105633d8966881f 0x48a0fec1fd0245 0xac5c0431b8636 0x10fe32681608833) (w 0xe941be82b30e7d 0x113e61488d50742 0x6940d080a51729 0x1186340896088bb)) (q (w 0xe9a23cc67b10dd 0x125657381af0432 0x2122025c04b1689 0x212224cc883035e) (w 0x11e224fc86b0372 0x864213849f0372 0x109c1d3849e8373 0xe1a0dcc1b90432))) (q (w 0xa321c3c219084e 0x18d41b54479859a 0x79c087436b8aae 0x34400380a5010a) (w 0x12c416681e90632 0x13c42c386a1012a 0x14b 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8412152194057900466201),(1,11073994836),(2,257515709381282286892631638024),(3,7637744768021773295756),(7,119860593524869),(8,15504023604),(10,119860593524871),(12,119860593524883),(13,1139532216055480348),(16,1531270603892400133),(17,8781690634858913194150),(18,10330559509787811454981),(19,62871005538427247334113413),(20,4685909879624235917343),(21,2040039),(25,240180014953544966570481205268),(26,17281931519695260432695030251784413201),(31,6653437518339196800118881595760708),(32,86441664369572614550798343),(35,99135754459967082857816071),(37,62870304553144697360580743),(39,139101173915720),(42,1044962121573064870),(43,1135037413527748797),(44,59847953106111429574983815),(47,39553304301884672546131437626621137573016617820178),(48,7140101458947501073167453675315225),(51,7674561691126296838279),(57,178283314408939000453610389508),(58,4685909887870908629023),(65,9150490359409638965264),(67,900812294652559497),(68,229253879308365),(70,9445602264933595340945),(73,71334740884036637108084869),(78,41210530509533317509903960959219826808),(79,16980385985),(80,4685909890617405841433),(81,38387453493361538668937248),(82,37388898515512364633817149326765465652),(85,702645114753835061),(87,38387453493361539474243616),(88,9335034403677772824780),(89,131402243891334),(92,1040449725315408017),(94,1117012568382709880),(95,240188780329932554224498057238),(97,62870636594536924620898437),(98,221519073579203887520513756599410993112634187405393924),(99,314466089897960461844319952928),(100,29319845655362830996938769),(106,76471679389625042964070560),(107,25691887514808089223266312),(109,2398355985198288732180),(110,1031444175261311109),(111,13023815693936053395461),(112,126456723136576),(113,7748474768760792842387),(115,176477790969924),(118,544759510679549850211432243333),(120,2398355975300804935697),(122,9150287705672744869909),(126,138555176222816),(129,76473265944715673285705885),(131,86321663205428),(133,136902083600448),(135,66497856775238581174181940),(137,519972560299795235629690440237428496515116),(138,116556286443604),(139,16711139392),(140,968382232652865668),(143,9224362949183750496415),(145,1376296),(148,963857741566214230),(150,122060220711059),(151,10330505473189151449105),(154,7674768878700193783944),(156,19647332235236435579535368),(158,3726625148993387438105),(161,15301664868),(164,8043748802220925706402),(169,5111711971772292256281481385705525),(170,8080543201828881580189),(171,968376734893375635),(172,2031779),(173,1753174),(174,9445795929614452318384),(175,116010960257179),(176,1071983719337238694),(178,1860056472475123774),(179,517249969057446105599272303691146228449284),(180,38387453479834795660148768),(181,99135754491495030974652441),(182,9335169515514481582200),(184,269902968788186869195566759980),(186,532378599793567362925697572997),(188,8412431456273702166628),(189,38387121307833780555612201),(193,38385793119739175319576596),(197,4095636594410358423596),(198,1753254225954763819422961832527388271059811970501207703556),(199,17614096561584327188257083269163991089),(203,67405731857672160349945996),(204,15385147560759206092853),(206,139102986444973),(209,4095636594410358407207),(219,1135031365005623451),(220,85766269468705),(231,96725429056282854917644313),(233,8301967182756440096913),(234,1878047778421514265),(239,5131964674744637189633731261079697),(241,210469453936931386624741416977),(242,1589788262325731336),(244,103915459944500),(245,139103590490275),(247,11363464594522804396052),(248,89464348029149190027550728),(250,381133864946563473257242248670869387993113),(251,1387164216272003077),(254,125905154768936),(256,95118829854772),(257,846774597487591476),(258,60451899358438950529572905),(259,1384500),(260,774711505958502453),(261,1026915284316102709),(262,1026915284316102788),(263,1026913085091250229),(264,69219231389185426411004063),(266,27808430103891370167156744),(267,2150190453584585897409895756611588),(268,1253428),(269,732949363142068955020605325318),(276,1466420),(277,1035923583082487942),(279,1711436584655921197),(280,36573843402999164714557457),(281,7084401006900166230069),(284,67102725648525156399825031),(286,1116998271979683893),(289,2576106207839370768051042945015828),(294,139100905775156),(295,8194407948684185904626886921945108),(296,11806488233050628382752),(297,71335183682455599869984942),(298,9335047913376740253780),(299,4464580457792821952520),(300,851275997957562420),(302,11363577191111498047513),(303,963850593599783039),(304,10330505465492771381255),(305,1000352270494106844472881258528),(306,4464580475937247068192),(308,102266259734690),(310,96725429056282854917668884),(311,14905446628855839596585),(313,114859759342582636816474144),(315,38388006895682649101434911),(316,1135011021691519029),(317,968361341596360756),(318,1153060607525888052),(319,864795044049289269),(321,118207634505854),(325,567044850418962585529831628948),(328,732891939054826197901163962393),(332,136354877923448),(335,108312969494662),(336,61964864567030738534408327),(338,3394583744670089814024),(339,136349240836228),(340,11806488200064138469401),(341,8456142872),(346,9335065901383682261044),(349,127558852821167),(351,544751954487240799467821211788),(352,8264825944947502260245),(353,102266460979345),(356,8449599695888791535749),(357,5192923322692710515253703498448949),(361,16979255381),(362,1153060607593242676),(363,75264081897717704300724277),(364,64987142042406587627642905),(365,59243416400322270162124933),(367,7121303503895436451997),(368,36572699452641923228180500),(373,9445777926760680521892),(375,11806208975237504294929),(376,1044962122311327879),(377,16644751480),(378,693321382779867144933582512148),(379,9335169497916523413556),(380,614066017663774060303509528596),(381,9445746397714998091933),(382,2550151908118542627573097806970986694574772724819879600159),(384,1581108),(385,7563894739682481840262),(386,36998185298977635240150162691437845901240288247840),(387,136903559995478),(392,2039848),(394,16711688244),(396,7674624745370176069774),(397,16711360552),(398,117656267980886),(399,14362280022),(400,118207835963539),(401,299484210213223333887750577621363996172296),(402,206716306792489),(405,1878069767647240212),(406,124258908332187),(407,2799066147986894791331911815439690567355891852),(408,1117019161224069252),(411,1745097),(414,5030552625516973389041000359534712),(418,122408425186410819356295234),(419,7416460400330923974791),(422,12986944728737325260817),(423,1441187618040832017),(424,64382863906313925882445969),(425,127008962617545),(427,76473265890690621108625570),(428,8191322758109539328135),(429,11364333864025194143769),(430,1139514621251829917),(431,84627943648315083336130577),(433,841870561897736548819130556441),(435,6652929962923052896213875816955912),(436,67102725648525156399890567),(437,1139534412393979956),(439,74961702855361106359713912),(440,69823804979414295523401801),(441,3568500369119495685656052648375407914512433158),(442,285878490687990212167215241031355408931087524250877984),(443,1878051627853062169),(450,14093884489946221633567),(451,426008),(452,426024),(453,869299742987010207),(454,8781690621112198930577),(456,9335043405928150999180),(457,105014904504479),(461,4685909879623765975069),(463,1873533183275270192),(467,10201538584),(468,126457260597391),(470,257513593465923039463133675537),(471,262470492295739760873408970758),(472,66525352976425),(473,887298196832829572),(474,896305396087570564),(475,950348591616016516),(476,124804368744580),(478,12544258903614410760212),(479,139102583947390),(481,15089819494548301324294),(482,8191322748760469250202),(483,12987070831177568526368),(484,633883637795466583818462560413),(485,1531274456545304595),(486,986374640124461203),(487,71334740861516989435453573),(488,1071984268623061157),(492,574473395282684437937206501401),(494,954875284611965060),(495,1026932878649892996),(496,1026937276696404100),(497,549708248595942827329437540497),(499,29319845709414272392757277),(500,12027736550504854511622),(501,7563953288127307718796),(502,1116972980930379903),(504,8301823051074750234764),(505,25994524856627063637032964),(507,12987079838376689000465),(510,71335183677961896652873934),(511,1035941177416278150),(519,16644833376),(520,954878033323925636),(521,66196547783641049131622548),(522,136354475270240),(524,16711139415),(527,3136252754899148898312),(528,106115355779234),(529,62644372528673860516952405679890702344),(531,2039860),(532,15053020595190753755202),(534,923326993851793540),(536,932334193106534532),(538,66498779238544706425299091),(539,986377388634980484),(540,9445872503453373489309),(543,1040449724912885926),(544,32946918298147842523758608),(547,1639370194458026028),(549,4612122914324513988633),(551,1012731670886960647221872500768),(552,1044961022799651021),(554,4464440867097980248089),(556,68725181423645),(557,4686035998006323879967),(558,41210571034729980558852987841370161272),(560,126458870620256),(563,29319919473846178935898120),(565,70126220933327874010955926),(566,4612140917726900461600),(567,2398355975300804952081),(570,1139536612759576738),(571,257520848090801439051752808456),(572,8707709974639616860300),(577,67101729398243836627697809),(578,8781663611061588770958),(586,711635265940520993),(588,9150296712871999447073),(589,15436906723),(591,9150287705672744706081),(596,11806208974137992618001),(604,9335092958719869878472),(607,9445746397716004708497),(622,8560320698775009263749),(623,10330505466592283009046),(639,8523427206229543993549),(644,129757876101284),(649,1531276106215890964),(652,66498484090639526938181777),(654,89464237222577360865640456),(657,8560226109437931724809),(658,373889326887302675329947213832),(659,67102393593621030745907342),(661,127007083225174),(678,1026935627428962436),(684,1139548160719028412),(690,7674633752569565028492),(702,2150173131189928875084353894891550),(703,53198639737299335484866695),(705,12986944723789791436832),(711,1391665616876118045),(717,4685968444011913281567),(718,12987079838376689000521),(732,1878069770868924493),(733,626467786099326739774585774268),(736,11806208974138261053457),(739,14093884489946423107615),(740,126457260007496),(741,123160269267102),(749,37782510914142568894898198),(751,1139534415682314385),(757,12986944720490987782175),(760,13134568225872583925796),(761,1035937873914699881),(775,127008962633926),(778,9150634525732254580777),(781,762648444787333532176175505428),(782,414377898989232148),(783,1878047777884643353),(787,7637807818416556556438),(788,1639370194458083372),(789,1639378441399271468),(798,229252201357332),(804,12986944728737324933137),(808,131407076245678),(813,1335320),(814,1153060609606852828),(815,968378385436033183),(817,9445602264933595324561),(841,314470321470415540720478142508),(843,139103724937380),(845,127008962699471),(848,67103315863271821324558481),(849,67101729398244386517729422),(857,1071986468787331217),(860,80273342496889),(862,7046949003121733664788),(865,1751936540138848260),(866,30527332484806378459922440),(867,49183545467200383874201322732220628996),(868,1787965337157812228),(869,240188780772654411993527296020),(870,14352044306644888551455),(871,1823994134176776196),(872,3318039),(873,2150158270771006118226982751887364),(874,9335083936125573103778),(875,257515709381291294091886379016),(877,1769972931565568044),(879,3547445),(881,1008926177124515936),(883,99136381775375726545518600),(888,14647097636781151133702),(889,12987079838376688607257),(890,1139531664957227170),(891,3547409),(892,6493974569610265034833),(894,257511175503540295367743766536),(895,13422764104),(896,141295700901952),(898,31434469571377318393446417),(899,262470492037476332793191841836),(900,3350807),(903,3449113),(905,3514649),(906,3547417),(909,3350811),(910,27807507699133690547486740),(911,3547421),(913,3547423),(915,15100485704),(916,14228070484),(919,3481897),(921,3547433),(922,10330613570575056158737),(924,1783483730447679532),(925,2515281262251981731506388558430236),(926,1819512527466643500),(930,990910129816895557),(931,102762421323924269040902169),(932,169335864131637),(933,4612100396326712680473),(936,1697903792319922201),(937,62870636594538024132509831),(940,1589824000480419869),(941,9335011874131408052381),(942,76472675527316920062967965),(949,3547457),(950,1387155418836803613),(951,116561655931021),(952,17614238560735380225243086713983975468),(954,990910129817288852),(955,106114751381520),(958,1035908187637710969),(959,30528513220547232219209748),(960,3514697),(962,14942340130748496445506),(963,9445872506201683009693),(964,14610298737421724516418),(965,3252585),(966,9445872513898264404125),(968,76473782525628771802038429),(969,9445795942808457445521),(971,3318109),(972,1026900988382969956),(976,229254349103124),(978,3514709),(981,900800198816596040),(982,9335174023512558469308),(983,8523395679382683246727),(984,1035942826683719814),(985,954843394345042004),(987,864771401797632064),(988,1116972980930379879),(989,1134987379439861884),(993,3514721),(994,80273342496894),(996,15385039467770274029609),(997,3481957),(1000,963850593599782998),(1001,1265558229099126809),(1002,1035908187637710950),(1004,15436611648),(1005,67103463518287554891948182),(1006,186922681524277),(1007,684627416702812184),(1009,15436071033),(1010,1008886589873487968),(1011,14647012049144898576388),(1013,563016480854868028),(1014,2629913),(1019,107598382910851808959569961),(1020,89464237222577360865640473),(1021,137454121820307),(1023,4612172460519162552345),(1025,16912449639),(1034,2535563672762438451610998977085456),(1045,15089819494550180372486),(1046,89464237222577361335427080),(1050,548888),(1058,876630),(1065,1117012568181407864),(1069,4464580475937247166496),(1076,2576128492272046993798201755557932),(1080,711649014467035166),(1096,954875284611965093),(1099,1139538264174731440),(1101,139101979811997),(1103,99135643833552435346219033),(1105,123314344747336099095494722),(1107,16912449657),(1110,1026930674659958889),(1111,626464157218677831915835392145),(1130,15089914069593136472110),(1143,7563957791726800871560),(1150,10330559516384881221654),(1151,11806353092076257116189),(1158,1139536614907412668),(1160,27918278760),(1161,240188176051521727687804821529),(1163,1265562078530797588),(1165,27808430103891370167140360),(1167,1116972980930379896),(1194,1335417),(1201,15101239417),(1207,10330469437794794242065),(1208,136349106561040),(1212,968380034703474847),(1217,2150098845719447346883892655210500),(1224,5132068674705623946038599567777845),(1227,6383316631413488566420),(1228,105565935476894),(1229,1387155418501259289),(1230,3416445),(1232,4612172460519766851616),(1234,1071984270166614182),(1235,544759509646406076895413289100),(1236,3383679),(1237,1387144422915022873),(1238,119858781192347),(1244,2555846082063747991168796903096350),(1245,4612172460519766794272),(1246,3416405),(1248,1139538264443338948),(1250,1884281),(1253,117108659953811),(1254,229251731456020),(1256,7933005284632488460420),(1259,1153060608197492924),(1261,84627943648308485461057558),(1263,4464440851152645595156),(1265,3416373),(1266,1265567026333163540),(1267,8707908152267560771760),(1268,382843355278901268),(1270,9335052421375286984858),(1274,563003283292266521),(1279,4612100385331395133472),(1280,11806353092076122742801),(1281,1044962122512515238),(1282,262472305868950137102397882384),(1283,1134976381840236629),(1289,11806488217657465503775),(1290,3449161),(1292,1139540462862344349),(1293,257520848090832965900962103304),(1295,12986944727639021322271),(1297,3449129),(1299,4612122919274463854624),(1300,4612122918174146920480),(1301,1139531116677685405),(1302,229254349103172),(1304,16711360564),(1306,124259512541371),(1308,89464348029142593159110694),(1312,2398355985748044546068),(1313,954848886466486293),(1317,9445777927860393476271),(1318,12987070831176427577376),(1319,1117010915222388856),(1321,5192923323297210192445077604974737),(1322,869298643609600157),(1324,38386973855492673059938324),(1327,574473397570256365454703108116),(1330,4612122914324849532953),(1331,563000535318700052),(1332,3726656680787848798228),(1338,549697972062271710891632468118),(1339,626467483461782226927344582801),(1345,1387155418031357977),(1347,314465182650125865319953457184),(1349,1040435979473903751),(1351,9335065933273747415185),(1353,1261083214357930004),(1354,1139538264443338916),(1356,18135842811238431282331656),(1361,1531292599292960788),(1366,29319845686869884097691656),(1367,77380587552798587014054061),(1371,999917328870719511),(1375,154487558414356),(1379,127008962560166),(1383,122105418783588687511167017),(1385,1139516821281816738),(1389,1130533264211607716),(1390,129757876101316),(1393,25994340227052891329839108),(1397,9445746397714998100125),(1400,12987079838376621940768),(1401,106115690905630),(1402,12986944727088862855199),(1403,32038895664264827462058000),(1404,10330559504839942021139),(1405,3579091739247865233428),(1406,117106042126360),(1409,10330316306611035054088),(1410,1153060608063275196),(1411,12130544221903226470881691335905116169),(1418,9150589481488032718968),(1420,2109610781212689651809977171755033),(1421,11806353092076257017881),(1422,62871559003799854209179781),(1424,56494056015493839417948360825565659140),(1426,12987070831176964505632),(1429,14905541226988472623148),(1431,9150553421901131186296),(1433,96725429056286703745343520),(1434,13134536690777708732457),(1435,17614238560735380151424580822902341649),(1436,11806353092076256960529),(1444,118210989899860),(1445,119688268305299409180672066),(1446,999917328870719647),(1447,1139540462795194525),(1448,1387177408666705956),(1449,14610298723676822274079),(1455,14905446628856040955950),(1459,17614096554156082120668585983861948447),(1461,1004404982089474194),(1463,106115691282594),(1464,702630817612669013),(1465,10330505479785952755729),(1466,9335065933273747808416),(1468,1116980128896811128),(1470,1035908187637710935),(1471,80273342496855),(1473,1044962122311000230),(1474,9150598491985956544632),(1475,12986944727637813633041),(1476,9150598493085333971064),(1478,1040429382202810518),(1480,10330415394599735599109),(1481,125907840344228),(1485,1535774206540029981),(1486,436895897461628957),(1487,2535563671855448907461402672087084),(1488,9150566957442246238328),(1492,1265558228562255897),(1494,15975119076206586167301),(1499,141304223694912),(1500,9335169517714511872120),(1504,70126220708120952191574166),(1506,3726625148993387438100),(1507,136904834859108),(1508,9445872497402972487837),(1509,10330613552982870097937),(1510,6862963503626974257287),(1513,74962108724252676436459620),(1514,1878056573507805204),(1515,10330505479785952739345),(1516,1387212595857367081),(1517,981897982156275784),(1518,5192923327529889717900547305373858),(1520,9445872513898667016349),(1523,9335183032362355490978),(1524,27808430090378922017587208),(1525,138001461330070),(1526,10330469431197724491796),(1534,1265567024185417748),(1535,30528070408617470642561044),(1536,66498779238544706290983045),(1541,67405252188283597323616392),(1542,89464347903048400192700433),(1543,1031444175731146949),(1544,8194885799887723414043628885344281),(1547,9150485859658302169097),(1548,32038895664264827327799312),(1552,1008921229388414992),(1553,30527775260712291088408584),(1555,12986944719391476154397),(1556,11806488200064071442464),(1557,15089733919008555704326),(1563,36573585040491341865492500),(1564,1753209)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755261 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x56405289711049 0x81c21382190352 0x2961c381bf0372 0x117424181e9021d) (w 0x43c025891e83cf 0x2e2404b856504b2 0xbfc0e98b8503ce 0x602025c4b10452)) (q (w 0xc64003819b170a 0xe4c12c8095059a 0x12a003c4b1072a 0x12e003810f16f2) (w 0x29c1f880971711 0x43e258825907c6 0x2a45bc8527004d 0x15545c28b8903a6))) (q (q (w 0x41c0bf40278962 0x43c013804b0296 0x6a461c8821000e 0xe1c0df81b9084e) (w 0x103c2138159014a 0x1e1c381c3084e 0x109c00384950931 0xec448340078432)) (q (w 0x12e56d86aa804f 0x2702052c55d04a9 0x14ac3be41078c22 0x97c27982a6821f) (w 0x1f120acc3b3116e 0xac3ea817f8d02 0xf8408783b28337 0x43e5bf819b123e)))) (q (q (q (w 0xecc35c84ed1161 0x19fc087c7d1021e 0x6fe0158b7c8373 0x43c1d981b91162) (w 0x297c07d8426821f 0x1ecc29c83b30cb6 0x2a543dd81590fca 0x5661dc829f021e)) (q (w 0x1f420dcc6850fa1 0x18340ac84ed037e 0x255448f410f821e 0xfb2087c3b3021e) (w 0x5fc3e288ab0056 0x5fe5fe8bca82b3 0x394079801b09b1 0x6fe20185a08037))) (q (q (w 0x2dfc3e884ed054d 0x7a627b83ec83cf 0x2c2103c6130245 0x1f143dd81e703d2) (w 0x10dc216843117b6 0xf040ea41e982b2 0x1ae427d885283ab 0x1eec21b81e70162)) (q (w 0x2c60ac8431085a 0x1ae4429813d0621 0x564218842d086e 0x1f7c0f387b303d2) (w 0x41c16b40b18162 0x79e18b8122820f 0x214c08380b10f31 0x10dc08783b90d72))))) (q (q (q (q (w 0x564218842d0f76 0x5c0ac40b1884e 0x41e348811e802f 0x1b5208fc1330251) (w 0x99c0aa412983d6 0x5660e8834682ab 0x13fa0f4c1c90541 0x12ac09a41eb8856)) (q (w 0x1ee03d82da826b 0x5c212ac5fb0521 0x14e440a41718c2e 0x99e2fb836684bf) (w 0x82019c1c30065 0xcbc0c2402181f2 0xd615b80348523 0x48a14fc2c50245))) (q (q (w 0x7e409142a1858e 0xb16308812283f3 0x48a163c6050245 0xc2409142d78c16) (w 0xb3e167812285b7 0x48a15ec2bd0245 0x1f409140818102 0x1de03b812280fb)) (q (w 0x48a184c30f0245 0x8740914245848a 0x87e10f8122843b 0x48a112c2250245) (w 0x7ec09142238446 0x7fe0ff812283f7 0x48a120c2410245 0x8840914247848e)))) (q (q (q (w 0x48e12481228443 0x832115c22d0455 0x8b4104420d845a 0x83e116820e8413) (w 0x21a105c22d0415 0x8b40424087845a 0x8b6116823c810b 0x287a058c0b1054d)) (q (w 0x1804198423d8a62 0x7f42e842498c1a 0x1f7c53287b683fb 0x13b427d81e70f66) (w 0x13cc37180b103fa 0x247c2168431086e 0x92408783b90d72 0x26ec2b48b4c83cf))) (q (q (w 0x2c40e183b7076a 0xa9c27687b2854f 0x28c418a87df0f6e 0x188c14281e70412) (w 0x13cc2e685d10dc6 0xee443886b9123e 0x10c421b842d021e 0x1a043ea41e78492)) (q (w 0x822153c7c50022 0xa162e685d1050a 0xee40878249054e 0x46c2ed87b2854f) (w 0xed405884e709da 0x1ae448f8591076e 0x10c421b87df0362 0x7f42c981e7030e)))))) (q (q (q (q (q (w 0xa9c1dc810f0492 0x10c421b84f30dc6 0xc6a058c91f085a 0x247c0588a31050a) (w 0x2c6124810f0772 0x2c20f3c2230bcd 0x18c4c140b18d72 0x2c64aa80b083fb)) (q (w 0xac3ea84fb0371 0x1eaa0dcc6b9123e 0x1f7c09e87b909ee 0x183414242498372) (w 0x43c12487990f72 0x2c448f410f8772 0x1a22058c7d50056 0x9260f985f90ea2))) (q (q (w 0x43c3ea802b123e 0x1e620dcc1b90fbe 0xc4408781b90162 0x59a058c6b9123e) (w 0x9544168b510086 0x43e03881f30ff2 0x8fc11d822f1831 0x66e0cd891e82cf)) (q (w 0x6ec4ef41b98d72 0x88c16b8122845f 0x48a153c2cf047f 0x342091c2a103f6) (w 0x246048829f00fa 0xd6a187c2c50cc9 0x112448943158dbe 0xccc29b81730886)))) (q (q (q (w 0x7c1698ae2862f 0x1c7c0b780d902e6 0xf4435853b0666 0xc5407a813b0282) (w 0x2402169c715026e 0xa3c05b8ad3073a 0x2604199873d0116 0xbda045c01f1162)) (q (w 0x9c413a839d05da 0x6240a283170116 0x1b0c36786e505a6 0x5cc0b7801f01b2) (w 0x50409d803d0a76 0x1c7c18a886b01ea 0x4dc3b587150dbe 0x163c4cd401f8666))) (q (q (w 0x1a341b28be08117 0xa8415e8268816f 0xbf42f58b66828b 0x6d43df85fb0782) (w 0x26044588a771106 0x14740fe8a3882df 0x14bc0b741738bf6 0x3fc43580e50a5a)) (q (w 0x17ec0f98c0d1042 0x85c4bd83431316 0xcd419f872b02e6 0x2f14080898101de) (w 0x1f2c31587f682df 0xf040b784c70f46 0x1f5c19f83430bf6 0xfa0b7cbc50de2))))) (q (q (q (q (w 0x1de40b7841d091e 0x1dec2fd83c11056 0xcfc3958173042e 0x4044c080ef066a) (w 0xcd40b98047178a 0x3bc2fd83c11302 0x1dec3958bc50202 0x1d343e58b34807f)) (q (w 0x20d401f81f305ca 0x275a01fc7c9026e 0x16141b74047976e 0x48408e818c8203) (w 0x25240fb8af111fa 0x1b7c3e18a1309d6 0x20243b587150e46 0xe0c48e89811016))) (q (q (w 0xe6c014833f066a 0xf5c08884d882df 0x5b44a48173896a 0xf542ea41898856) (w 0xafc3a9418d8c5e 0x34402480cc83ef 0xbe01782088093 0x38a0fec0e905d1)) (q (w 0x7fc26e40e382a2 0x66a0a8c2c70b5e 0x6940a5814d179a 0xcec17341ff8342) (w 0x88c1638a02842f 0x9d603b857e84e3 0x5a0aec47102b9 0x29a2006c00d0026)))) (q (q (q (w 0x12e2009c0ff0a76 0x18b45ee89d70252 0x25dc3f184750c02 0xa42009c4c30026) (w 0x11cc27340178062 0xb5c10f8b828063 0x5400c81b8843f 0x154c2a4800f801e)) (q (w 0x2a5444b8890802b 0xca433681450b9a 0x18b400689d70cba 0xdc1044019858a) (w 0xa460ee8aea828b 0x142215ec1dd0791 0xa3215fc1fb0c62 0xa360fd8095053e))) (q (q (w 0xb1e31d81fb0b9d 0x182169c0a9001d 0x1fc43e187f30e2a 0x1cc1a7873880c3) (w 0x8457c81210fce 0x3ec136825d0fba 0x1ce31d828c8043 0x72404a829f01a1)) (q (w 0x1dc0988058851b 0x216a098c3fb044a 0x4b2112c265159e 0x1fc03c80b1082e) (w 0x1fe151822a80f3 0xc0c058c1d70a31 0x146028807e84cb 0x2bd42c185eb0f09))))))) (q (q (q (q (q (q (w 0xa7e4de87dc80ff 0xa8e1a185390fd5 0xe7a031c063075d 0x892172c1990686) (w 0x1fc43e181b500fe 0x1a243f489bd0fba 0x17ac52686d2844b 0x8f43f9871509be)) (q (w 0x2eb43f887c30362 0x8f60d887f300e2 0x9d2174c06d160d 0x5d400781b9012e) (w 0x8e41ff42758392 0x65406542398752 0x44416441958122 0xbde0fe810e85db))) (q (q (w 0x1f9a17ecc0f0ee9 0xae45eb8b7301ee 0x9cc5a986cd0e82 0x1dac38a899d074a) (w 0x216c3f987e906fe 0x9ce0d783430d12 0x64c0c880d9028d 0x25343b6886e828f)) (q (w 0x6463f986df120a 0x1f120c9cb711299 0x2132082c105021a 0xb4c067410d8612) (w 0x43633d810c85a7 0x3c5928a2b131d 0x6fa18ac45f0912 0x132429784cb1372)))) (q (q (q (w 0x221c0e488ef062a 0x261c4128061059e 0x1fa44de87dd09b6 0x1fc43e1858301f6) (w 0x95c33d806d00b6 0xb4a0dfc68901f6 0x198a12bc1c911de 0x1ca2169c6b706ca)) (q (w 0x95a0dfc10d037e 0x6fc37f4315859e 0x19ec0c984c8837f 0x290c34487e9137a) (w 0x6fe39481bf021a 0x23bc12b84a1001d 0x2060408a2b059e 0x19ec18bc2db1209))) (q (q (w 0x6fc08681c30637 0x18b41638102837f 0x263c2d782bb0972 0x342f685f3115a) (w 0x4340df8a650cf6 0x2e74437410d8636 0x1ca4086831b0cf6 0x11a414e8706821b)) (q (w 0xcd419f840d0a26 0xd342c180c105c6 0x2ce4606806f0926 0x1be0e282b71402) (w 0xdec1378b5f0749 0x8940da807f06fe 0x1fc43e187f30ed6 0xfac007407f8d12))))) (q (q (q (q (w 0x1a840cf858d02ee 0xd741b68395014e 0x3451581c90266 0xc642c686a28183) (w 0x72409984a10152 0x3ec61b40a9801a 0x2c4033810482ef 0x3c2af80970956)) (q (w 0x4160548a2b0182 0x213408282a3131d 0x209403f888702ee 0x1bdc399876b00de) (w 0x1e043f489bd0fe6 0x211434487f10f86 0xc2c482406f89b6 0x1fe086802700de))) (q (q (w 0x20941698aa3131d 0x3ec0308bcb15e6 0x1bc482807f109a 0x26f43f98715004e) (w 0x211408686890fd2 0x113c451406189b6 0x10a2037c5730b2e 0x15ac2478599089e)) (q (w 0xa2c017804a80ff 0x1aac0c2866d0ede 0x101c031840c805f 0x2c403383028097) (w 0x612031c0970956 0xbc43b7835d0606 0x16bc3008add0576 0x2b72082c00d0c66)))) (q (q (q (w 0x1a5c31681051122 0x157c13241058972 0x28ac0bc800f00ce 0x41444080a90182) (w 0xe143834067801a 0x19ec03041778d26 0x304031800e80c3 0x18e0068a2b0152)) (q (w 0x18c0bcc55f001d 0x1bfa031ca2b0152 0x1c04009406180c2 0x64422c876d131e) (w 0x1a243f986df10de 0x434030867b001a 0x3c0a686268027 0xd94515889b01aa))) (q (q (w 0x2122030c00d0396 0x23f206ac3110612 0x1c5436f89bd0042 0x119c3e387bf0ed6) (w 0x860e180fb0b42 0x5363b586df04d9 0x6d441080811105 0x143a040c1a9038a)) (q (w 0xc442618593026e 0xa5439181468323 0x19140bb81691016 0x190c05141478496) (w 0x1aaa0bbc5730912 0x1cc08141bf8ce2 0x1ce00689730c5a 0x21220c8c19101a9)))))) (q (q (q (q (q (w 0x2082040c1c30102 0xab40e2c08304ae 0x18f43b183a50b82 0x14bc451870711aa) (w 0x3ec48e89810a6e 0xa345e04225817a 0x123411180831042 0x1f1c34085a112f6)) (q (w 0x92e0068573040e 0x49411080d30371 0x2cac01e865f0da2 0x5340a088fd037e) (w 0xf3c1258715003e 0x89422f88530c66 0x220c0998a2b017a 0xde41be83830702))) (q (q (w 0x263448e898109b6 0x2040c880d501f6 0x290200fc52d0622 0x28a112c8a311aa) (w 0xae4332848d0c82 0x18cc3b583a3055a 0x28ac05e88530496 0x117c10380810266)) (q (w 0x166a125c98d0ae6 0x84232848d0572 0x1b6c3a1824b1106 0x8942b98a41067e) (w 0x10044c6891d1302 0x35407d801f01b6 0x89618880810322 0x2f415682b10389)))) (q (q (q (w 0x274431983ce838b 0x132c1dd841b0292 0x16c01e812501a6 0x1d944de870f0282) (w 0x71458d80330ec6 0x136c0c38a2b017a 0x3407d82070102 0x88c32081608067)) (q (w 0x51c0c7897b0b36 0xcc44185770042 0x14b4451871b0e12 0x260429b852f02c6) (w 0x36c200898d123a 0x8606a80fb0102 0x5bc4418a2b0389 0x5a4246882100e6))) (q (q (w 0x15cc32380a30d5e 0x894147835d0042 0x2040c880d5003e 0x342968311131a) (w 0x20c18a8820803f 0x14942734021817a 0x214c05c83f5182e 0xce49b8a2b162a)) (q (w 0x2cac099826b1781 0x260401483a11106 0x2cac0634073801a 0x88c039833f11aa) (w 0x1a044bd82d700e7 0x1e5c2d087c70ed6 0x151c2b984890f6a 0x20648e89810e76))))) (q (q (q (q (w 0x272c16780a904e9 0x305c24983228107 0x2faa063c9371042 0x293c347864d072e) (w 0x12ac0c489910cca 0x88c02a88530c66 0xa4340897b05ae 0x31c16780831106)) (q (w 0x26340e185110ad6 0x252427788490732 0x356340898c81a7 0xcd406dc2970315) (w 0xa403a80a3067e 0x49644185770706 0x123c06a897b0066 0x20420e843b088a))) (q (q (w 0x58c34a893701a6 0x13bc42481c3096a 0x14b400f8949131a 0x2cac46a8b328103) (w 0x1b7c3b581770702 0x12242b985a10f8e 0x34c039897a81a7 0x1e5c2d087c70ed6)) (q (w 0x151c2b984890f6a 0x1ce48e89810e76 0x1544298a2b0249 0x123c06a897b0446) (w 0x24dc4c6841d0876 0x70c27580810bda 0x7c4a484ef1092 0x2f9c4cc8bea81a7)))) (q (q (q (w 0xe640c380291322 0x1e42092c00d131a 0x6e412d83710cda 0x49444189cb1782) (w 0x6240f58a4f12e6 0x88c02a88530c66 0x1cc28880d512f6 0x24dc04085ed01a6)) (q (w 0x58c34a898d09d6 0x252427788490386 0x7e188800d003e 0x2fac10e824504a5) (w 0x126c3fd8a4106f2 0x194413f855880e7 0xb141fe830f0cda 0x1dc11080588103))) (q (q (w 0xe64040807280b3 0x197a039c86b0682 0xb7403982230d7a 0xb3c04980590372) (w 0x138c06386330956 0x2c542c5858d09c2 0xe6c44181bd0ad2 0x263426d8afd01e6)) (q (w 0xbfa02cc86b0682 0x26b41968269043a 0xde459581a704d6 0x6f41a0849b1482) (w 0xe6c441813301e6 0x117c3c2843310d6 0x1ce0068981123a 0xb3c15081e10d45)))))))) (q (q (q (q (q (q (q (w 0x18b41874081801a 0xffc3d8847b00e6 0xe6c4418b4d0752 0x78411c407390d6) (w 0x115c52080cb06f2 0x164c1cc854d07be 0xe6c44181bd0682 0x32e1d4886b01e6)) (q (w 0x1a3408382330d55 0xb1431682fd0246 0x88402687750196 0x1cc00480ab06b2) (w 0x4cc2c983a90102 0x220c25a8399169a 0x1ce435898d0736 0xde40dc82dd0cbd))) (q (q (w 0x31c52084ab0126 0x24e1a2824e8103 0x1964143807d0329 0xb744d281bf0336) (w 0x214c165865f13da 0x31c520808106f2 0x9ac15086350126 0x88c3d783f51782)) (q (w 0x4cc5a6807305ae 0x2bf427780f300b2 0xd0448e898109b6 0x220c1cc84b5037a) (w 0x34435898d0736 0x1b7c4d5405989d6 0x16602c89488103 0x88c0f386750cbd)))) (q (q (q (w 0x17bc520897b06f2 0x90432f40ab8bda 0xff40fd86750726 0x18cc0558973031a) (w 0x2c54270858b0b1a 0x3427589370bda 0x202c1c083748157 0x24c0408a410f8e)) (q (w 0x1cc1118bc104d6 0x3cc49b81330156 0x136c57e84eb09de 0x6f41a0891d1302) (w 0x26341cd88830bda 0x252402c800d10d6 0x21ac29d853f0a66 0x7e188801f0a5a))) (q (q (w 0x1dd202cc4db15f9 0x12ac60b846701ca 0x18dc3358487089a 0x1dd2039c569162a) (w 0x4440fc823f005a 0xa8403987af0336 0x88c4e581331782 0xa6416b80590386)) (q (w 0x3422d8883096a 0x263436084eb00b3 0x21ac2c983990a5a 0x262c29c89490a82) (w 0x214a00fc311003e 0x25ca039c69b03d6 0x9840cd87f90592 0x3940748ae30076))))) (q (q (q (q (w 0x1c3c5c884df0282 0x1c448e84db1446 0x30a415983048127 0x1f0412883a504c6) (w 0x220c4e580930eca 0xd0c0e1898d08b6 0x2bf449b891d1302 0x252443584eb09b6)) (q (w 0x13b429c894c8157 0x2ac27681150d02 0x7c29c85410a7a 0x163410840ab8a5a) (w 0x1e5c13780748197 0x34e39d85470912 0x123c05180db00e9 0x2c6203ac383083a))) (q (q (w 0x28e1c1859b0346 0x1ccc39180410435 0x22ba020c7251016 0x25c25580e50aca) (w 0x7cc0638a990392 0x70c03989730bf6 0x34515893700e2 0xd4426b8390820f)) (q (w 0x25ca091c1c9012e 0x102092c5fb00e6 0x25cc36d85c703e6 0x28c03982af01b6) (w 0x10942888515024a 0xcfc19a807501a6 0x26342bb80290706 0x70c48e89810156)))) (q (q (q (w 0x13ac49b80710986 0x48a020c01f12f6 0x2e400781070666 0x28ac09281c3018e) (w 0xca03ac4eb126e 0x15cc39d843b088a 0x263403a856b0b2a 0x1044418a2b024a)) (q (w 0x14b44bd84eb126e 0x70c48e8981003e 0x2ac4c584b50986 0x1c541b9403390d6) (w 0x83c23c40418ed6 0xca03ac35d0206 0x1a5c4b9403381aa 0x1c454c8c2303da))) (q (q (w 0x3cc1a081c3126e 0x3544bd40a389d6 0x7c01980a301a7 0xd8a019c0ab1316) (w 0x26f42d786010c5a 0xbd409e870d12e6 0x28e07d81c3126e 0x7cc4f485230d89)) (q (w 0x214a06dc0fb0386 0x25cc307862d169e 0x3c441084af01b6 0xa41c185cb0666) (w 0xfbc07d8593030e 0x25ca083c98d0c12 0x293c06d841b07a6 0x208427384af00f2)))))) (q (q (q (q (q (w 0xe0c19980f10b76 0x18241f780fb0052 0x159403a40798146 0x214c3198097079e) (w 0x1c1441081c90172 0x28ac05e85b303e6 0x183c0074075801a 0x28ac03a897306a6)) (q (w 0x41c03c407587de 0x263407d80751106 0x52c0cd40758146 0x25c0f483cf0302) (w 0x28ac0e488530c66 0x2d3c0074079895e 0x25cc307862d06a6 0x3c441084af01b6))) (q (q (w 0x3ec01483830666 0x36e4c6860907de 0xcfc2338381166d 0x78c03580f102f6) (w 0x7cc07d81c3056e 0x7240ef800e820f 0x28ac05e80b900f2 0x1e2c3c440b9801a)) (q (w 0x41c23385ff091a 0x220c05c882100d6 0x70c48e898101b6 0x28c4c6840101f6) (w 0x208203ac97b00ea 0x220c38780b912de 0x1d403785770eca 0x14bc48e8981131a)))) (q (q (q (w 0x14ec43580fb0a6e 0xcc4a4897b0146 0x14b400f80ab1316 0x2bf44a4403381aa) (w 0xfa03ac03309b6 0x28e49b803f89b6 0x208432082b70b35 0xccc058845107a2)) (q (w 0xdc01483dd0412 0x18043168add131a 0x28c4b985af0d2e 0x28e07284c31316) (w 0x17ec01a80631041 0xdc1b68208806b 0x1a5c3168add005e 0x220c0e3803512e6))) (q (q (w 0x130c4c589370146 0x14b426284f901ca 0xcc42480ab003e 0xbe03a853b10d6) (w 0x20842e381d700cd 0xf44037834d0c82 0x1d8c3df880708a2 0xdc4e683dd0412)) (q (w 0x18b456e81ed131a 0x25cc2d786970c02 0x260400f8937178a 0x2124055898b123a) (w 0x14ec43584c30066 0x212427c802f00ea 0xbe06a897b0066 0xac07d84fb1085))))) (q (q (q (q (w 0x2a540a285cc8067 0xd6316865d0cda 0xcc5e2896d178e 0x14ec4338bc904b6) (w 0x13dc49884ed022a 0x7c296897d0d62 0x34017802b0156 0x1a04276894c8067)) (q (w 0xd201bc02f0066 0x50c01ac6b10c1a 0x14b43588bc904b6 0x812031c803001a) (w 0xc4c03184f70d02 0x18c340819280c7 0xbc01980370986 0x257a00fc01f0156))) (q (q (w 0x12a2017c035027a 0x1182019c96f0fda 0xd600f896b0056 0xd201bc0fb0305) (w 0x19b4557403589e6 0x18d44af86a50c1a 0x13dc496802f027a 0x13a44a4402f8d62)) (q (w 0x7c01a896700c7 0xbec5ba800e80cf 0x1be35a8587039a 0x1a34037849901ad) (w 0x25cc486865d0666 0x13c449b8071027a 0x1d635a884901f6 0x40447784991525)))) (q (q (q (w 0x177c0ed82cf0b0e 0x212407d835f1042 0x25cc1e087d30147 0x1d427889370032) (w 0x1d626188490d6a 0x19c00f89670a5a 0xe6411640ab806a 0x6e205cc0350163)) (q (w 0x2ea41af407780ee 0x2f649b83431042 0x97a06ac0350531 0x201c20486af08c6) (w 0x35e1a1861f0ef6 0x35c1dd83c117a5 0xde414486650c82 0xb740a5865f0302))) (q (q (w 0x91c02d81b907ca 0xa34048809508d6 0x260409986a10446 0x2d449b8587123a) (w 0x4c416b82cf0962 0x73427880bd01aa 0x262c296801f12ce 0xd442480670156)) (q (w 0x3ec17c800d0172 0x262c03383431092 0xd44c680350156 0xd400f896709ea) (w 0x26340c1888280cf 0x212407983410b0e 0xd0401b409190d6 0x20845478883131a))))))) (q (q (q (q (q (q (w 0x262c30f870d06be 0x13c44a489370a8a 0x21ac424834109d2 0x7c4b380670122) (w 0x259c27a852d006a 0x38200fc01f006a 0xd600f802b061a 0x1ccc36f899d021d)) (q (w 0x1f1c3df80f701d2 0x124c3248467017e 0x19e1a581ee806f 0x45a048ca071299) (w 0x11a01ac035003e 0x2ae296890106ca 0x11cc2388ab709bd 0x18543e786690e2a))) (q (q (w 0x8a05cc5d70be2 0x193c05c897b0872 0x108444188530362 0x12d437a875b1136) (w 0x188c1b28b05016e 0x24dc3c6868f0f0e 0x7cc006897309d6 0x259c29680ab12e6)) (q (w 0xd5a055c01f1202 0x303c08c815d0062 0x197430d868d07b6 0x14b4023862d08ea) (w 0x278c00684b5003e 0x24dc03881410e1a 0xc600f8901066e 0x25cc2758bff126d)))) (q (q (q (w 0x21ac0dd80f30062 0xd442489670156 0x2402018c01f176e 0x2e600f80ab85b6) (w 0x2f61c58b1503fd 0xb6a05fc1c1018d 0x7c01a89010062 0x25604a80bc8063)) (q (w 0xb4c05ec17f1041 0x11c4b982db16de 0x212407d852d033a 0x252429d886b06ca) (w 0xd448089670062 0x682018c00d003e 0x4ac0a5843505be 0x11da063c00d0396))) (q (q (w 0x35649b8821182e 0x1ec406a81d90185 0x2600483e50752 0xe3c3d783590471) (w 0xcdc17681b9169a 0x30e06381cb096a 0x1ccc36f801d05ed 0x1b5c02987830336)) (q (w 0x1ff41f281a502d6 0x24c5a6838f0266 0x24744c080710bf6 0x760f98883096a) (w 0x7406bc4eb126d 0x72c06380c312e6 0x16542cb85771106 0x7c480852d0ad2))))) (q (q (q (q (w 0x150443585391292 0x1cc2c587ae803b 0xda45a640c3896a 0x12ac04b81f681b7) (w 0x2082070c00d0396 0x36c58a80e1017e 0x30c4bd85f5071e 0xcdc49b81cb096a)) (q (w 0x1dd205fc2ed165e 0x66c08480c70196 0x214a05fc2ed017e 0x6940a7847d02e6) (w 0xe3c0998b4d078a 0xa62061c1cb096a 0x12d406181b90f5e 0x14e44a4854110d6))) (q (q (w 0x30e296801f1202 0x82c01c83eb010d 0x65c2758a5506c2 0x72c088809b07ae) (w 0x70401b4039801a 0x208406b803780d6 0xe40dc80e100d7 0x24744c080c3162a)) (q (w 0x2e400e80bf12e6 0x14e44a4854110d6 0x240442480311316 0xd42968967003e) (w 0x25242a0886b1396 0x259c018898b0a72 0xb4437c4039806a 0x17d406a8a1b03b2)))) (q (q (q (w 0x14c1fd804d12f6 0x1361f2893700e2 0x170c2e287b113cd 0x6dc210807305fa) (w 0xc8407183cd0eea 0x1340cd810905ba 0xcdc1768a4f09ce 0x199a029c00d096a)) (q (w 0x286c32684870756 0x100427383e50012 0x59a004c00d14aa 0x2674397807396a2) (w 0x137c386871113c6 0x10bc02b80090236 0xb44600808f134e 0x17ec01b882103b2))) (q (q (w 0x7c480852d00e2 0x6c425a891d1302 0x2c4b981f31106 0x21ac29c89490222) (w 0x252406b898b0a82 0x33a004c98b0a72 0x4241e681351742 0x2140ec82d1090e)) (q (w 0x17ec06a8a1b0336 0x24dc1f2804d00e2 0x2452784eb09ce 0x2404296805312e6) (w 0x12d42a0886b003e 0x2e400e85391292 0x212401c88830362 0xd4018898b12ce)))))) (q (q (q (q (q (w 0x18042d782f08013 0x1992026c68112f6 0x170c2e2847f08e6 0x1dd40db842105fa) (w 0xb7419080e3079a 0x293c026819b0212 0x13600684b505da 0x23c1aa8b6b02f9)) (q (w 0x44400581d91802 0x2e48e898100d6 0x10a439887c30bd5 0x3dc0748c2b0d8e) (w 0x260401d86810d8a 0x1c40f981b1123a 0x1204605403b8bf6 0x21408483cd0b22))) (q (q (w 0x764168803b0336 0x260420080371042 0x21244418a4f123a 0x25cc00580d712ce) (w 0x14b401c8009009a 0x14c429e801f1202 0x14e44a4854110d6 0xc44c580b9003a)) (q (w 0x263401a89671092 0x15140314009806a 0x240404f898b10d6 0xf12005c009003e) (w 0x18c41b1401d829e 0x1c340aa89bd04d2 0x220c0d682f50576 0x12fc4298821003a)))) (q (q (q (w 0x16bc30080fb0522 0x252409e89730d36 0x24dc42486bf09d2 0x26f41b14031801a) (w 0x20840d682f50e1a 0x129c317866b05a2 0xc42c381011106 0x25cc06986010b5e)) (q (w 0x13a44a480fb027a 0x13c449b80b90016 0x14b448088490d7e 0xc34004c009003e) (w 0x7c004802b0fb2 0x7c480830b0013 0x3a004c0090626 0x2ab2005c55b0a9e))) (q (q (w 0x24dc4108c170926 0xcec1a58738803f 0x37c4de8b208063 0x309c43440358f7e) (w 0x1f1c0e788ff0b3e 0x1c4c38a89e30ed2 0xde1a081c30e1a 0x1a457180d90e39)) (q (w 0xdc5f68141007a 0x3cc1a081c30736 0x260400484db131a 0xb6c480886b123a) (w 0xe649b89671092 0xba201dca2b0105 0x4ec0a08297023a 0x1f1c3b587150746))))) (q (q (q (q (w 0x15dc379833f015e 0xf60e180290706 0x5342b585730ee1 0x289c514838106fa) (w 0xd0c34e89ff1002 0xf4441803b1316 0x24744c08009003e 0x102201ec9370386)) (q (w 0x1c5450a873507e6 0x2e1c24987c70f82 0x61c01d8821182e 0x13649b891d09b6) (w 0xba439c87e7027d 0x1dac38a82a9052e 0xcfc19a80af0f8e 0xa41c185770de6))) (q (q (w 0x1d1402640538386 0x153c041404d8aba 0x28a424980591042 0x1344c586c10686) (w 0x3dc07480531106 0x2604004803d01ca 0x259c48081c3123a 0xe4287898d126e)) (q (w 0x252201cc84905b6 0xd0400484eb0c3a 0x304201ec0f31202 0xfdc21e8345031e) (w 0x13342cf85a315e2 0x1da43e3826d04ba 0x1c4c38a89e3137a 0x13607d81c30e1a)))) (q (q (q (w 0x1dac0a683451821 0x168c3d384910176 0x2b8c01a83cb0b3e 0x23f40a0805d00ca) (w 0x61c5158021009a 0x24744c0800909b6 0x262c07d84010386 0x2964441402194ca)) (q (w 0x3ec4c68021006b 0x70c00484eb1292 0xe401e886b1202 0x8616d89671092) (w 0x24040e8813314a5 0x1bcc01b8bb71106 0xcac3e3898d1316 0x5042b4870d0e2a))) (q (q (w 0x24dc00f80710d96 0x8448e89810012 0x212407989670376 0x7e43584eb001a) (w 0x220c4c681b10485 0x5c201bc00d0eb6 0x1a64526870704aa 0x1cbc3e38067042e)) (q (w 0x1c4438a89e3133a 0x5042b585730e1a 0x23201cc0710d96 0x156c070404d871e) (w 0x5d40cd80db162a 0x272c0548133071e 0x14e41081cb096a 0x263401c80578382))))))))) (q (q (q (q (q (q (q (q (w 0xdc4c5891d1302 0x259c010801f126e 0x263202cc0091092 0x16444181b10072) (w 0x2449b80371316 0x259c424891d1302 0x2404275801f0042 0x122403f898c806f)) (q (w 0x1c543b487c70b46 0x1c436581410e26 0x24744c08009126e 0x212401b84eb0386) (w 0x139a01bc02112ce 0x2c5400781a508fa 0xccc04984130ab6 0x242d18a290f82))) (q (q (w 0x272c0c38937096a 0x124c02940398266 0x24dc072838f0072 0x24043ad898b0396) (w 0xe64808057001a 0x1dd43c6801707bd 0x2edc1b280471432 0x102200bc89b0aba)) (q (w 0x1074247868107d2 0x1de412a84470c52 0x1f9c61587d70062 0x1ccc50a84df0242) (w 0x1f1c3e0834b0e2a 0x15dc37982771342 0x26340d8807101ee 0xe444180171316)))) (q (q (q (w 0x260400484db126e 0x5e48080e5123a 0xc60d881e50de5 0x5e4b384eb002d) (w 0x167c2d1859d00fd 0x272c04987650f82 0x2604004855d131a 0x61c49b81c3123a)) (q (w 0x12243b5807e8073 0x1a745148a271002 0xe44c5898d0686 0x70c48e89810012) (w 0x4840204039926e 0x70c37980310f8e 0xe4441898d0063 0x2604004893700e2))) (q (q (w 0x3a400b84eb123a 0x259c424801f006e 0x2afc17a40178042 0x6ec01bc0fb003f) (w 0x13405e89728073 0x3ec04583330252 0x2edc48080090072 0x21244b384591316)) (q (w 0x10600b89490042 0x10444180a11319 0x5c4a4884912ce 0x1041cc803c8083) (w 0x259c01080090072 0xe642480171292 0x18201ec0170a1d 0x5c2020c38f0266))))) (q (q (q (q (w 0x168c578843d0ae6 0x1f1c2668699078e 0x1c3438a89bd133a 0x34458e8094808f) (w 0x16c25782d1026a 0x2f2c0a0811b1042 0x340e580fb11fa 0x1c345ea804680a7)) (q (w 0x3ec48e800900a6 0x11e225834b131a 0x190457b82930d5d 0x7b4104838d046e) (w 0x2e4c109822b00b6 0x2c544bc80a7026a 0xf1416e819f0ad2 0xddc3958807071e))) (q (q (w 0x21244c0800912e6 0x72c58e8159131a 0xb4419e812b0296 0x14e41084af1202) (w 0x2bdc14982970d5d 0x4d4109805b046e 0xb742b48b1512f2 0x2f543958807078a)) (q (w 0xcf40a5805303e6 0x70441084af05a2 0x112c19d834b008e 0x26044c680411316) (w 0x252407d89670042 0xe44358849002e 0x1efa01ec03d1202 0x220c4c686f306ee)))) (q (q (q (w 0x25244b38009007a 0xda01ec849002e 0x5b403c40378386 0x208406080418152) (w 0x243d040478066 0x104410405381f6 0x11c199870d1796 0x29944c58009006e)) (q (w 0x263401a805301f6 0xe4435803d0386 0x2400b894901f6 0x5e01089671092) (w 0x864108c171605 0xd65a685d90cbd 0x2d3433b805105fd 0x3413440378752))) (q (q (w 0xf6006835c8073 0x40a020c00d04b1 0x345b74047801a 0x14e0068a7480a3) (w 0x120a02bc00d1781 0x3437a4059801a 0x186006875c80bb 0xb0a032c00d0d41)) (q (w 0x3415e4067801a 0x33405986b2801b 0x13a400b40498092 0xd414082ea80d3) (w 0x57c01b8039001e 0x9e4193851f135a 0x16b40e981a1034a 0xb442c3838f009a)))))) (q (q (q (q (q (w 0x6ac41088830962 0xbd4097811b0352 0x58c3d0870d13b6 0x240435f809f0012) (w 0x4f44b980fb002e 0x212449b80691292 0x1a6c01b40358156 0x7417d81a510a6)) (q (w 0x1afc2c3838f0266 0x1a44a4813d12e6 0x7740558849126e 0x5c480803510d6) (w 0x2d455f802080d7 0x1a44a480fb0012 0x8603588831092 0x12203cc69b0531))) (q (q (w 0x12c40ee862f012e 0x1e45c2404985a2 0x20840248101097e 0x5c48086bf0042) (w 0x1a44a4813d12e6 0x21ac0558849126e 0x13c44c6806b006a 0x18c00b4021802e)) (q (w 0x1263a58948806b 0xd7c33582cf1041 0x187c5dc870d093a 0x18b427489490032) (w 0x212401080170d6a 0x122031c2c5126e 0x18c024c98b00d2 0x21ac1a088490012)))) (q (q (q (w 0x2e6c3a340638042 0x25cc01a8849126e 0x84004886b00c6 0x13a435a8018806b) (w 0x5c00480490aae 0x18e01a88490042 0x3ec1e089170145 0x212400484e91292)) (q (w 0x25cc0248021002e 0x84004803500c6 0x252201ac9371092 0x127c0798069003e) (w 0xd4010800910d6 0x1d44a4401f9092 0x8400b855709d2 0x840048049003e))) (q (q (w 0x5e00b84f11092 0x5a00fc0370349 0xd648080218616 0x167c2ce876300fd) (w 0x6f43ac87a107ce 0xc2400b403781fe 0xdc27789488093 0x260448e8009131a)) (q (w 0x259c4358035126e 0x5c27a80170092 0x214a01bc01709f2 0x2d3a031cb150fb6) (w 0x18a034c9730c5a 0x4144b94063824e 0xdc27781c701a6 0xfc00b406b802e))))) (q (q (q (q (w 0xfe4b389370092 0x5c277894900d6 0x1022035c0211202 0xeec243804b046a) (w 0x139c2ea866b07ca 0x12ec0a78631132e 0x2c5442980590a22 0x1e4a025c2ad1302)) (q (w 0x12e156804b0c5e 0x247c229874900f5 0x19c166815702a6 0x18bc25580970cd6) (w 0x12c172837900c6 0x167436088010dbe 0x3bc09381c70d3a 0x6643df877b0d36))) (q (q (w 0xd0c064882105e2 0x259c4808a6701ca 0xdc27789490012 0x18042d7898b002e) (w 0xfc4b9898d01a6 0x240403584ef1292 0x12449b80170042 0x12627780168043)) (q (w 0x11c06e841107a1 0x1a42f182bb15ba 0x190425c86970c5a 0xa4057898b0666) (w 0x6d42bb838308b6 0x26344b985af0c02 0x252401f89730d36 0x34c01b80090092)))) (q (q (q (w 0xd4010888312ce 0x5c27c801709ea 0x21741a0808a802f 0x4cc00f40219072) (w 0xd63f6807e803f 0x253201bc0fb17d1 0x5a01fc98f14ca 0x4f449f4047861a)) (q (w 0x3043d6404992be 0xac02387d88097 0x1d2c07e4047802e 0x210c340884c80b3) (w 0x1b2c01a814080c7 0x2ab424480710386 0x24644a180fb006b 0xd2033c0710386))) (q (q (w 0x206201ac0710386 0x3ec521887d0096 0x1c3414f890a8097 0x3240258141006a) (w 0xccc03881c30052 0xa944a6404b8f5a 0xc4403881c30096 0x12e26d84ed108a)) (q (w 0xfc034c68100cd 0xac26d88450096 0x205a01fc4ed0622 0xa4019887b0182) (w 0x3ec49c87ad0666 0x24ec494802114ca 0x862768311007e 0x193c1af8c210cc1))))))) (q (q (q (q (q (q (w 0x15443d0800f0e1a 0x18b4017803d0abe 0x218c30686b10f5a 0x24fc4968071006e) (w 0x24fc160805909e6 0xc4427984ed0042 0x24e2010c02b00c6 0x5a014c92914ca)) (q (w 0x294356402f89da 0x206431180c10152 0x1f1c3e78b870be2 0xc40f9887d00be) (w 0x3ec52180e91282 0x17d403881c3006a 0x242c09e89148063 0xac16c80670062))) (q (q (w 0xbc00483110042 0x172400b86b1008e 0x1a2018c0170056 0x136c0188029108a) (w 0x5c02383110056 0x25da014c02f0012 0xc649d894d027a 0xc44010802f0052)) (q (w 0xa60048017008e 0x24b2019c4f30091 0xa4017803309e6 0x2400b83110042) (w 0x5c0158063008e 0x8608589048013 0xc4c00b84f70011 0x5e1798009802e)))) (q (q (q (w 0x3635f8a4b0019 0x34335863100a1 0x15a006c6bf0c02 0xc1c00b40298446) (w 0x26004895d0012 0x1f403b402b8d06 0xac20c8016805f 0x15a421140098012)) (q (w 0x4c4a640178c92 0x3cc117402b8012 0x19ec00440338012 0xde33f8008806b) (w 0x5e0e08493002d 0x2449f810d1279 0x1b40e08140807f 0x126515806e808f))) (q (q (w 0x25344b5801312b9 0x16c15340138012 0x11e0238141104a 0xf7c1f285cb08d5) (w 0x16c016840b0506 0x8c4412803b054e 0x21bc023801b0776 0x241434b80810386)) (q (w 0x1544c7896b0006 0x1c5420082db096a 0x1a243f887810fe6 0x130c11182d70012) (w 0x10044bf801312ba 0x25340ea89768037 0x1ad427480150032 0x88c4ae898f00aa))))) (q (q (q (q (w 0xd400d897f05ae 0x2434487e90802 0x6e274815a802b 0x6635a84b90031) (w 0xb645680030d2d 0x130c1df810d12d5 0x24200898f005a 0x6c00c88ac805b)) (q (w 0x244bf802d131e 0x2400a867b0802 0x2b1a00ac0090cfe 0x8ec22a821307ca) (w 0x1a5c56e81ed0776 0x1ccc03885fd0c5a 0x8a00cc3250fe6 0x2c1421c800f0c9a))) (q (q (w 0x2dc44d836500ba 0x219447c855d0d6e 0x17f45c880c48037 0x1c540388401004e) (w 0x7cc0fe87330ff2 0x2419287f30dbe 0x203c5ec804c8047 0x6740284027909e)) (q (w 0x1adc013855d00c2 0x6a40d881c1045a 0x1b7c343801b0046 0x2400c83250fe6) (w 0x25dc01181c30066 0x263c4bf801912d6 0x542fe80350026 0xd44ae84010012)))) (q (q (q (w 0x6427480308037 0x6c4ae80090802 0x5401a897f131e 0x31c0dc4015806e) (w 0xbb414280cb0f5e 0x1a6c2d786010016 0x47c014400b896a 0x6616b82bf02a2)) (q (w 0x1fc43e1806d002d 0x25dc0f98072802f 0x221c25a800b002e 0xcc11e802b10de) (w 0x24944c389050802 0x1ccc03885fd12ba 0x1fa44ce87f30dbe 0x2e0048317064a))) (q (q (w 0x21bc148801d001d 0xc44a6869b08b2 0x54200858709d2 0xb8200dc6bf006a) (w 0x3200ec00901e6 0x6b441287770962 0xc44a680fb13be 0x221c00e886f09d2)) (q (w 0xc5c005896b0036 0x54200890512ba 0x2e004803512fe 0x5c11f802f1049) (w 0xa44e586890542 0x4cc4378003115a 0x257416b8401096a 0x27d4532803f0032)))))) (q (q (q (q (q (w 0x25ac004897f0802 0x5e0fd83d8801b 0x5c456863d1221 0x4cc4a6802901f6) (w 0x1004006895d09d2 0x244bf82d70686 0xe451a8c0e801b 0x253400182bf0ba2)) (q (w 0x16bc10f869b05ae 0x2a6420289e88007 0xc07d83d903da 0x24944c38273115a) (w 0x3444381af12ba 0x244bf840105ae 0x1a1c11640038686 0x5400580030732))) (q (q (w 0x2433f8009006a 0x241d380090cfa 0x2e369857c8007 0x5e2006c035062d) (w 0x21bc01e85590aa2 0x15421f81610cda 0xfbc11181e71356 0x1a243f986df1276)) (q (w 0x2574004897f05ae 0xc0068035131e 0x26f41de8a82802b 0x5e07d870d13c6) (w 0x66199852d0ab1 0x3ec0e182e715f6 0x132400c83a08037 0x1d3c4f187a50ec6)))) (q (q (q (w 0xbfc2b483790036 0x5c47e811b08d6 0x19d4275894d01f6 0x79c2f489770cda) (w 0x340e1822304e2 0xfbc4c780150bda 0xd44bf80031276 0x54278896a802b)) (q (w 0x5600180351276 0x19fc00a803512b9 0x13c48240158012 0x1a1c01a80b10012) (w 0x5600480150006 0x5600a88a70011 0xb440ac8b1d0371 0x19f400a401783a2))) (q (q (w 0x2d244ae40158012 0xc49d800d14ca 0x2433f8035002a 0x5e2578016801b) (w 0xc49d84f112b9 0x19fc01a800d12d6 0x1c9c004400d8012 0x13ac4ae40198006)) (q (w 0x7612480088037 0x162c0f68b93001d 0x5c36f812d1506 0xfbc34d88250f4e) (w 0x1c344e28bcb1546 0x241400e897706ee 0x257404880fb14ca 0x1a54443801b129a))))) (q (q (q (q (w 0x244fa886f1276 0x5e19b893a801f 0x2f2c59285750881 0xddc38687bf15f6) (w 0x112c3ff801d0696 0x5c4a6809101f6 0x25ac34a800f0362 0x3400a80030032)) (q (w 0xe9c004867f006a 0x3618480038012 0x4a007cc390011 0xc27784f90cf6) (w 0x122009c00909b6 0x13d400940158aae 0x13e437f40138006 0x3400985fd0006))) (q (q (w 0x864001c00f0012 0xc00889c48013 0x340088298801b 0x109c006898d0006) (w 0xc213400d8006 0x460018200801f 0x80a009c0030601 0xc11440178006)) (q (w 0x6e001824c8033 0x9ea00ec0030081 0xc00040238006 0x9e001827c8003) (w 0xad2014c0030555 0xc16a402b8006 0xbe001836a805b 0xe22003c003000d)))) (q (q (q (w 0x6cc1d640038006 0x2b41fc84848063 0x262a019c5890c96 0x4001403581fa) (w 0x3433d80091092 0x4e201bc00f082a 0x2e7c21483390786 0xda01cc5430a6a)) (q (w 0x3b410640378d06 0x3c4b9402b8056 0x212201dc00d0cf6 0xf633d8009001e) (w 0x24dc07a849f0efd 0x84480403f826e 0x107c072802a8043 0x24dc24c83c100e2))) (q (q (w 0x13cc0138949005a 0x13a42ab801b005e 0x6e00686b5026e 0x3c01d803f1291) (w 0xec00d802789d2 0x13c40018593006a 0x54013401b806e 0xd400184f10036)) (q (w 0x8200ac0370b26 0xd401e8015013e 0xc7c01b85930cf6 0x13c401b40158cf6) (w 0x86245889e8037 0x9e1e080e705dd 0x26a450a80210225 0x5a43b087650536)))))))) (q (q (q (q (q (w 0xec15b803105de 0x279417a40218706 0x15ec005402b926e 0x11bc078802101f2) (w 0xe0c01e80370b26 0x1abc232889e8043 0x1d843b289a9142a 0x1f9c01c873904a2)) (q (w 0xe0c23680710242 0x97c2328164805b 0xf0409f80050e16 0xabc543402f8076) (w 0xbc3f3802d1696 0xb61c180710076 0x15ec12f800b0009 0x8401580f9005a))) (q (q (w 0xdc2c985350a86 0xf0401e8071123a 0xec236867b126e 0x1bf414d81688017) (w 0x1f9c367873904de 0x3e410a83830242 0x30a2010c91b01d6 0x1f9c51687390ec6)) (q (w 0xe0c4ff833908da 0x1c342dc8a04805b 0x15e4016813f000a 0xce407c80210af6) (w 0x2c4ff891b004e 0xdc2c9846d0706 0xf0401e8071123a 0x6c01d867b126e)))) (q (q (q (w 0x4c48084990006 0x4dc01b84e91292 0x220c4228015007a 0x6e2002c00f0cf6) (w 0x2740c280330132 0x25ec5c6801d00a6 0x64015868101ca 0x14b40038037039a)) (q (w 0x13a44a481330b0e 0xdc27880030046 0x11bc0218ae28017 0x2e1404e401b875a) (w 0x6c41080a900ca 0x24742c389ff0666 0x61c0098901000e 0x13c449b8003039a))) (q (q (w 0x4400b401b806e 0x89c0dc801d00a6 0xde432f801f1516 0x39407c80eb0036) (w 0x1c41e0800b1236 0x73400184f1126e 0x4cc00c85870046 0x1c01b84e91292)) (q (w 0xbd2005c0131202 0x2004001871509e2 0x3d41a485450d3a 0x2524003800b10d6) (w 0x4dc00984e91202 0xf4002800f006e 0x1601d80150cf6 0xc2fd84f1126d))))) (q (q (w 0x19ec01b803b000a 0x19ec18e803709e6 0x2e01480058d06 0x34001867f0001) (w 0x56007898c8023 0x25ac002800b0022 0x258c00a400b800a 0x2e002800b129a)) (w 0x34002800112d5 0x263433f80290006 0x13c449d4001800a 0x11800a)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2031840),(1,40),(2,127),(3,532513),(4,153),(5,84),(6,229),(7,249),(8,15101255752),(9,193),(18,10330559509787811454981),(68,229253879308365),(248,89464348029149190027550728),(250,381133864946563473257242248670869387993113),(307,812125239503877955159625072648),(375,11806208975237504294929),(868,1787965337157812228),(883,99136381775375726545518600),(906,3547417),(921,3547433),(949,3547457),(960,3514697),(1103,99135643833552435346219033),(1263,4464440851152645595156),(1393,25994340227052891329839108)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755261 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (w 0x7d43ca82ef092d 0x3ac0228ae30d92 0x1b9c0f8813f04ce 0x1c41e089df0112) (w 0x1c0128011113e 0x1dac38a87330f02 0x1a243f987e90fe2 0x42c98009109a)) (q (w 0x26342fc867f12ba 0x261c4928977120a 0x34002800b0006 0x13001e) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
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
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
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
  have good : Claims4 f s2755261 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3879,(R u1 Z3 1),(R u1 Z3 1)⟩,Z926,Z1818,(R u120 Z2674 120)⟩,⟨⟨Z184,Z3973,Z184,Z184⟩,(R u85 Z1107 85),(R u101 Z1999 101),(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨Z479,Z4076,Z479,Z479⟩,(R u92 (R u91 Z1421 91) 92),(R u108 Z2263 108),Z3422⟩,⟨⟨Z721,Z4156,Z721,Z721⟩,Z1562,Z2409,Z3658⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3915,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u91 Z970 91),(R u37 Z1875 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z323 u5 5),Z3998,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1157 85),(R u120 Z2047 120),Z3188⟩,⟨⟨Z517,Z4099,Z517,Z517⟩,(R u21 Z1449 21),(R u101 Z2313 101),Z3460⟩,⟨Z773,(R (R Z1629 u28 28) u64 64),(R (R Z2460 u44 44) u64 64),Z3710⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3932,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u92 Z1017 92),(R u37 Z1908 37),Z2806⟩,⟨⟨Z378,Z4023,Z378,Z378⟩,(R u120 Z1217 120),Z2112,(R Z3313 u127 127)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4116,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1512,Z2345,Z3545⟩,⟨Z795,Z1726,(R Z2567 u58 58),Z3760⟩⟩,⟨⟨⟨Z150,Z3951,Z150,Z150⟩,(R u85 Z1064 85),(R u37 Z1959 37),(R u120 Z2906 120)⟩,⟨⟨(R u65 Z450 65),Z4043,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1288,(R u108 Z2201 108),Z3341⟩,⟨⟨(R Z670 u69 69),Z4134,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1540,Z2376,Z3614⟩,⟨Z829,Z1762,Z2639,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3885,(R u65 Z19 65),(R u65 Z19 65)⟩,Z930,(R Z1840 u44 44),(R u120 Z2679 120)⟩,⟨⟨Z193,Z3981,Z193,Z193⟩,(R u85 Z1111 85),Z2016,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z492,Z4080,Z492,Z492⟩,(R u92 (R u91 Z1425 91) 92),(R u108 Z2269 108),Z3430⟩,⟨⟨Z736,(R Z4161 u127 127),Z736,Z736⟩,(R u91 Z1580 91),Z2417,Z3665⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3919,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u91 Z982 91),(R u37 (R Z1888 u5 5) 37),(R Z2776 u56 56)⟩,⟨⟨Z335,Z4002,Z335,Z335⟩,(R u85 Z1171 85),Z2052,(R Z3207 u122 122)⟩,⟨⟨(R u91 Z550 91),Z4103,(R u91 Z550 91),(R u91 Z550 91)⟩,(R u85 Z1482 85),(R u101 Z2322 101),Z3506⟩,⟨Z777,(R u92 Z1643 92),(R u108 Z2474 108),Z3716⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3937,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1038,(R u37 Z1912 37),(R Z2829 u56 56)⟩,⟨⟨Z401,Z4027,Z401,Z401⟩,Z1222,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3321⟩,⟨⟨(R Z644 u5 5),Z4121,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1516,Z2358,Z3564⟩,⟨Z805,Z1732,Z2583,Z3776⟩⟩,⟨⟨⟨Z156,Z3955,Z156,Z156⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1969 37),(R u120 Z2910 120)⟩,⟨⟨Z462,Z4048,Z462,Z462⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),(R u108 Z2250 108),Z3375⟩,⟨⟨Z681,Z4139,Z681,Z681⟩,Z1544,Z2382,Z3618⟩,⟨(R u85 (R u65 Z868 65) 85),Z1791,(R Z2645 u123 123),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3900,(R u65 Z25 65),(R u65 Z25 65)⟩,Z934,Z1845,(R u120 Z2686 120)⟩,⟨⟨Z285,Z3987,Z285,Z285⟩,(R u21 Z1130 21),Z2026,(R u121 Z3150 121)⟩,⟨⟨Z503,Z4084,Z503,Z503⟩,(R u92 (R u91 Z1429 91) 92),Z2276,Z3436⟩,⟨Z748,Z1587,(R Z2432 u127 127),Z3689⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3923,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1001,(R u101 Z1894 101),(R u120 Z2792 120)⟩,⟨⟨(R Z349 u69 69),Z4012,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1190,(R u120 Z2057 120),(R u120 Z3301 120)⟩,⟨⟨Z556,Z4107,Z556,Z556⟩,Z1496,Z2332,Z3514⟩,⟨Z784,(R u37 (R u1 Z1672 1) 37),Z2537,Z3746⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3941,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1049 21),(R u101 Z1934 101),(R Z2858 u127 127)⟩,⟨⟨Z405,(R Z4033 u127 127),Z405,Z405⟩,(R u120 Z1228 120),(R u108 Z2145 108),Z3326⟩,⟨⟨Z650,Z4125,Z650,Z650⟩,Z1521,Z2365,Z3570⟩,⟨Z811,Z1752,(R Z2591 u122 122),Z3795⟩⟩,⟨⟨⟨Z161,Z3962,Z161,Z161⟩,(R u21 Z1079 21),(R u101 Z1985 101),(R u121 Z2941 121)⟩,⟨⟨Z470,Z4067,Z470,Z470⟩,(R u92 Z1325 92),(R u108 Z2254 108),Z3385⟩,⟨⟨Z695,Z4143,Z695,Z695⟩,Z1548,Z2389,Z3633⟩,⟨Z896,Z1800,Z2651,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3907,(R u65 Z32 65),(R u65 Z32 65)⟩,Z946,(R u108 Z1855 108),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z290,Z3994,Z290,Z290⟩,(R u21 Z1140 21),(R u120 Z2043 120),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z509,Z4089,Z509,Z509⟩,(R u92 Z1439 92),(R (R Z2299 u41 41) u61 61),Z3446⟩,⟨Z755,Z1606,Z2444,Z3694⟩⟩,⟨⟨⟨Z87,Z3928,Z87,Z87⟩,(R Z1011 u28 28),(R u101 (R Z1904 u69 69) 101),Z2796⟩,⟨⟨Z369,Z4017,Z369,Z369⟩,(R Z1205 u56 56),(R u121 Z2100 121),Z3306⟩,⟨⟨Z567,Z4112,Z567,Z567⟩,Z1504,Z2341,Z3521⟩,⟨Z789,(R u101 (R u65 Z1704 65) 101),Z2560,Z3752⟩⟩,⟨⟨⟨Z139,Z3946,Z139,Z139⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1939 101),(R u120 Z2893 120)⟩,⟨⟨(R u1 Z417 1),Z4039,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u121 Z1271 121),(R Z2168 u122 122),Z3333⟩,⟨⟨Z660,Z4130,Z660,Z660⟩,Z1532,Z2372,Z3606⟩,⟨Z817,Z1757,Z2630,Z3816⟩⟩,⟨⟨⟨Z174,Z3968,Z174,Z174⟩,(R u21 Z1085 21),(R u101 Z1995 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z474,Z4071,Z474,Z474⟩,(R u92 (R u91 Z1372 91) 92),(R u108 Z2258 108),Z3412⟩,⟨⟨Z717,Z4149,Z717,Z717⟩,Z1553,Z2398,Z3651⟩,⟨Z921,Z1810,Z2662,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3880,(R u1 Z6 1),(R u1 Z6 1)⟩,Z927,Z1831,Z2675⟩,⟨⟨Z186,Z3978,Z186,Z186⟩,(R u85 Z1108 85),(R u101 Z2000 101),(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨Z484,Z4077,Z484,Z484⟩,(R u92 (R u91 Z1422 91) 92),(R u108 Z2265 108),Z3425⟩,⟨⟨Z722,Z4157,Z722,Z722⟩,Z1563,Z2412,Z3660⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3916,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u91 Z971 91),(R u37 Z1876 37),Z2753⟩,⟨⟨(R Z326 u5 5),Z3999,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1167 85),(R u120 Z2049 120),Z3194⟩,⟨⟨Z519,Z4100,Z519,Z519⟩,(R u21 Z1455 21),(R u101 Z2316 101),Z3467⟩,⟨Z774,(R (R Z1631 u28 28) u64 64),(R (R Z2461 u44 44) u64 64),Z3712⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3933,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u92 Z1020 92),(R u37 Z1909 37),Z2823⟩,⟨⟨Z379,Z4024,Z379,Z379⟩,(R u120 Z1218 120),Z2117,Z3317⟩,⟨⟨Z618,Z4117,Z618,Z618⟩,Z1513,Z2346,Z3546⟩,⟨Z796,Z1727,Z2570,Z3762⟩⟩,⟨⟨⟨Z151,Z3952,Z151,Z151⟩,(R u85 Z1066 85),(R u37 Z1960 37),(R u120 Z2907 120)⟩,⟨⟨Z455,Z4044,Z455,Z455⟩,Z1305,(R u108 Z2203 108),Z3351⟩,⟨⟨Z671,Z4135,Z671,Z671⟩,Z1541,Z2377,Z3615⟩,⟨(R u21 (R u1 Z836 1) 21),Z1763,(R Z2641 u123 123),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3886,(R u65 Z21 65),(R u65 Z21 65)⟩,Z931,(R Z1842 u44 44),(R u120 Z2680 120)⟩,⟨⟨(R Z270 u5 5),Z3982,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1112 85),Z2018,(R u108 (R u92 Z3097 92) 108)⟩,⟨⟨Z495,Z4081,Z495,Z495⟩,(R u92 (R u91 Z1426 91) 92),(R u108 Z2271 108),Z3432⟩,⟨⟨Z743,Z4165,Z743,Z743⟩,Z1582,Z2421,Z3666⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3920,(R u65 Z64 65),(R u65 Z64 65)⟩,Z985,(R u101 Z1889 101),(R Z2777 u56 56)⟩,⟨⟨Z343,Z4004,Z343,Z343⟩,Z1180,(R u120 Z2053 120),(R Z3209 u122 122)⟩,⟨⟨Z551,Z4104,Z551,Z551⟩,(R u85 Z1488 85),Z2325,Z3509⟩,⟨Z778,(R u92 Z1645 92),(R u108 Z2479 108),Z3733⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3938,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1044 21),(R u37 Z1913 37),(R u120 Z2838 120)⟩,⟨⟨Z402,Z4028,Z402,Z402⟩,(R u120 Z1223 120),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3322⟩,⟨⟨Z645,Z4122,Z645,Z645⟩,Z1518,Z2359,Z3566⟩,⟨Z806,Z1734,Z2586,Z3780⟩⟩,⟨⟨⟨Z158,Z3958,Z158,Z158⟩,Z1076,(R u37 Z1970 37),(R u120 Z2911 120)⟩,⟨⟨Z463,(R Z4049 u127 127),Z463,Z463⟩,(R (R Z1313 u25 25) u58 58),(R u108 Z2251 108),Z3376⟩,⟨⟨Z692,(R Z4140 u127 127),Z692,Z692⟩,Z1545,Z2385,Z3619⟩,⟨(R u85 (R u65 Z875 65) 85),Z1796,(R Z2646 u123 123),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3901,(R u65 Z26 65),(R u65 Z26 65)⟩,Z936,(R u108 Z1846 108),(R u120 Z2692 120)⟩,⟨⟨Z286,Z3988,Z286,Z286⟩,(R u21 Z1131 21),Z2029,(R Z3155 u127 127)⟩,⟨⟨Z504,Z4086,Z504,Z504⟩,(R u92 (R u91 Z1430 91) 92),(R u37 Z2278 37),Z3437⟩,⟨Z749,(R u91 Z1591 91),Z2435,Z3690⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3925,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1005,(R u101 Z1895 101),(R u120 Z2793 120)⟩,⟨⟨(R Z352 u69 69),Z4014,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1193,Z2059,Z3303⟩,⟨⟨(R u91 Z557 91),Z4108,(R u91 Z557 91),(R u91 Z557 91)⟩,Z1500,Z2333,Z3515⟩,⟨Z785,(R u101 (R u65 Z1692 65) 101),Z2541,Z3747⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3942,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1050 21),(R u101 Z1936 101),(R u120 Z2887 120)⟩,⟨⟨Z406,Z4035,Z406,Z406⟩,Z1229,(R u108 Z2154 108),Z3327⟩,⟨⟨Z651,Z4126,Z651,Z651⟩,Z1525,Z2369,Z3598⟩,⟨Z812,Z1754,(R Z2592 u122 122),Z3810⟩⟩,⟨⟨⟨Z164,Z3963,Z164,Z164⟩,(R u21 Z1080 21),(R u101 Z1986 101),(R u121 Z2942 121)⟩,⟨⟨Z471,Z4068,Z471,Z471⟩,(R u92 Z1328 92),(R u108 Z2255 108),Z3394⟩,⟨⟨Z697,Z4145,Z697,Z697⟩,Z1549,Z2390,Z3635⟩,⟨Z898,Z1801,Z2655,Z3864⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3908,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z962 u27 27),Z1867,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z291,Z3995,Z291,Z291⟩,(R u21 Z1142 21),Z2044,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z512,Z4090,Z512,Z512⟩,(R u92 Z1440 92),(R u101 Z2307 101),Z3449⟩,⟨Z764,Z1608,Z2450,Z3696⟩⟩,⟨⟨⟨Z88,Z3929,Z88,Z88⟩,(R Z1013 u28 28),Z1905,Z2797⟩,⟨⟨Z372,Z4019,Z372,Z372⟩,(R Z1206 u56 56),(R u121 Z2102 121),(R u120 Z3307 120)⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4113 u127 127),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1507,Z2342,Z3522⟩,⟨Z790,Z1712,(R (R Z2562 u49 49) u58 58),Z3756⟩⟩,⟨⟨⟨Z141,Z3948,Z141,Z141⟩,(R u85 Z1060 85),(R u101 Z1941 101),(R u120 Z2897 120)⟩,⟨⟨(R u65 Z434 65),Z4040,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 (R u91 Z1274 91) 121),Z2170,Z3334⟩,⟨⟨Z663,Z4131,Z663,Z663⟩,Z1533,Z2373,Z3608⟩,⟨Z818,Z1758,Z2632,Z3817⟩⟩,⟨⟨⟨Z178,Z3969,Z178,Z178⟩,(R u85 Z1103 85),(R u101 Z1996 101),(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨Z475,Z4072,Z475,Z475⟩,(R u92 (R u91 Z1373 91) 92),(R u108 Z2259 108),Z3413⟩,⟨⟨Z718,Z4151,Z718,Z718⟩,Z1556,Z2402,Z3653⟩,⟨Z922,Z1811,Z2663,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3881,(R u1 Z7 1),(R u1 Z7 1)⟩,Z928,Z1834,Z2677⟩,⟨⟨Z191,Z3979,Z191,Z191⟩,(R u85 Z1109 85),Z2009,(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z486,(R Z4078 u127 127),Z486,Z486⟩,(R u92 (R u91 Z1423 91) 92),(R u108 Z2266 108),Z3427⟩,⟨⟨Z723,Z4158,Z723,Z723⟩,Z1573,Z2413,Z3661⟩⟩,⟨⟨⟨Z61,(R Z3917 u127 127),Z61,Z61⟩,Z972,(R u37 Z1879 37),Z2770⟩,⟨⟨Z331,Z4000,Z331,Z331⟩,(R u85 Z1168 85),Z2050,(R Z3205 u122 122)⟩,⟨⟨(R Z538 u27 27),(R Z4101 u127 127),(R Z538 u27 27),(R Z538 u27 27)⟩,(R u85 Z1475 85),(R u101 Z2317 101),Z3500⟩,⟨Z775,(R (R Z1632 u28 28) u64 64),(R u108 Z2462 108),Z3713⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3934,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u92 Z1024 92),(R u37 Z1910 37),Z2824⟩,⟨⟨Z393,Z4025,Z393,Z393⟩,Z1220,Z2135,Z3318⟩,⟨⟨Z621,Z4118,Z621,Z621⟩,Z1514,Z2348,Z3548⟩,⟨Z797,Z1728,Z2573,Z3763⟩⟩,⟨⟨⟨Z152,Z3953,Z152,Z152⟩,(R u85 Z1068 85),(R u37 Z1961 37),(R u120 Z2908 120)⟩,⟨⟨Z459,Z4045,Z459,Z459⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),(R u108 Z2205 108),Z3372⟩,⟨⟨Z677,Z4136,Z677,Z677⟩,Z1542,Z2379,Z3616⟩,⟨(R u21 (R u1 Z842 1) 21),Z1765,(R Z2642 u123 123),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3895,(R u65 Z22 65),(R u65 Z22 65)⟩,Z932,(R Z1843 u44 44),(R u120 Z2684 120)⟩,⟨⟨(R Z272 u5 5),Z3983,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1128,Z2020,(R u121 Z3137 121)⟩,⟨⟨Z496,Z4082,Z496,Z496⟩,(R u92 (R u91 Z1427 91) 92),(R u108 Z2273 108),Z3433⟩,⟨⟨Z746,(R Z4166 u127 127),Z746,Z746⟩,(R u91 Z1584 91),Z2426,Z3668⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3921,(R u65 Z65 65),(R u65 Z65 65)⟩,Z989,(R u101 Z1890 101),(R u120 Z2790 120)⟩,⟨⟨Z344,Z4008,Z344,Z344⟩,Z1182,(R u120 Z2054 120),(R Z3210 u122 122)⟩,⟨⟨(R u91 Z554 91),Z4105,(R u91 Z554 91),(R u91 Z554 91)⟩,(R u85 Z1490 85),Z2329,Z3510⟩,⟨Z782,Z1656,Z2485,Z3742⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3939 u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1046 21),(R u101 Z1932 101),(R u120 Z2839 120)⟩,⟨⟨Z403,Z4031,Z403,Z403⟩,(R u120 Z1224 120),(R (R Z2143 u44 44) u58 58),Z3323⟩,⟨⟨Z647,(R Z4123 u127 127),Z647,Z647⟩,Z1519,Z2361,Z3568⟩,⟨Z807,Z1750,(R Z2588 u122 122),Z3782⟩⟩,⟨⟨⟨Z159,Z3959,Z159,Z159⟩,(R u21 Z1077 21),(R u37 Z1971 37),(R u121 Z2939 121)⟩,⟨⟨Z465,Z4065,Z465,Z465⟩,(R (R Z1314 u28 28) u58 58),(R u108 Z2252 108),Z3380⟩,⟨⟨Z693,Z4141,Z693,Z693⟩,Z1546,Z2386,Z3620⟩,⟨Z883,Z1797,Z2647,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3903,(R u65 Z27 65),(R u65 Z27 65)⟩,Z942,(R u108 Z1849 108),Z2697⟩,⟨⟨Z287,Z3992,Z287,Z287⟩,(R u21 Z1132 21),(R Z2034 u56 56),Z3158⟩,⟨⟨Z506,Z4087,Z506,Z506⟩,(R u92 Z1433 92),(R u37 Z2285 37),Z3439⟩,⟨Z752,(R u91 Z1596 91),Z2437,Z3691⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3926,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1008,(R u101 Z1896 101),(R u120 Z2794 120)⟩,⟨⟨Z353,(R Z4015 u127 127),Z353,Z353⟩,Z1196,(R u121 Z2093 121),(R u120 Z3304 120)⟩,⟨⟨(R u91 Z558 91),Z4109,(R u91 Z558 91),(R u91 Z558 91)⟩,Z1501,Z2335,Z3517⟩,⟨Z787,(R u101 (R u65 Z1698 65) 101),Z2554,Z3749⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3943,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1052 21),(R u101 Z1937 101),(R u120 Z2888 120)⟩,⟨⟨(R u1 Z408 1),Z4037,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 (R u91 Z1265 91) 121),(R u108 Z2156 108),Z3328⟩,⟨⟨Z654,Z4127,Z654,Z654⟩,Z1529,Z2370,Z3599⟩,⟨Z813,Z1755,(R Z2593 u122 122),Z3811⟩⟩,⟨⟨⟨Z172,Z3964,Z172,Z172⟩,(R u21 Z1082 21),(R u101 Z1987 101),(R u121 Z2943 121)⟩,⟨⟨Z472,Z4069,Z472,Z472⟩,(R Z1339 u122 122),(R u108 Z2256 108),Z3397⟩,⟨⟨Z701,Z4146,Z701,Z701⟩,Z1551,Z2391,Z3639⟩,⟨Z899,Z1808,Z2657,Z3866⟩⟩⟩,⟨⟨⟨⟨Z35,Z3909,Z35,Z35⟩,(R u91 Z967 91),(R u37 Z1873 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z293,Z3996,Z293,Z293⟩,(R u21 Z1143 21),(R u120 Z2045 120),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z513,Z4097,Z513,Z513⟩,(R u92 Z1446 92),(R u101 Z2310 101),Z3454⟩,⟨Z765,(R Z1627 u28 28),(R (R Z2456 u44 44) u64 64),Z3707⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3930,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1014 u28 28),(R u37 Z1906 37),Z2799⟩,⟨⟨Z374,Z4021,Z374,Z374⟩,(R u120 Z1215 120),(R u121 Z2106 121),(R u120 Z3308 120)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4114,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1510,Z2343,Z3524⟩,⟨Z793,Z1723,(R (R Z2563 u49 49) u58 58),Z3758⟩⟩,⟨⟨⟨Z146,Z3949,Z146,Z146⟩,(R u85 Z1061 85),Z1957,(R u120 Z2900 120)⟩,⟨⟨(R u65 Z443 65),Z4041,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u121 (R u91 Z1277 91) 121),(R (R Z2192 u41 41) u44 44),Z3335⟩,⟨⟨(R Z665 u69 69),(R Z4132 u127 127),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1536,Z2374,Z3610⟩,⟨Z819,Z1760,Z2633,Z3820⟩⟩,⟨⟨⟨Z179,Z3970,Z179,Z179⟩,(R u85 Z1104 85),(R u101 Z1997 101),(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z476,Z4073,Z476,Z476⟩,(R u92 (R u91 Z1375 91) 92),(R u108 Z2261 108),Z3417⟩,⟨⟨Z719,Z4152,Z719,Z719⟩,Z1557,Z2404,Z3654⟩,⟨Z924,Z1813,Z2667,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3882,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z929,(R Z1839 u44 44),(R u120 Z2678 120)⟩,⟨⟨Z192,(R Z3980 u127 127),Z192,Z192⟩,(R u85 Z1110 85),Z2011,Z3052⟩,⟨⟨Z491,Z4079,Z491,Z491⟩,(R u92 (R u91 Z1424 91) 92),(R u108 Z2268 108),Z3428⟩,⟨⟨Z724,(R Z4160 u127 127),Z724,Z724⟩,(R Z1579 u27 27),Z2415,Z3663⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3918,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u91 Z980 91),(R u37 Z1880 37),Z2771⟩,⟨⟨Z334,Z4001,Z334,Z334⟩,(R u85 Z1170 85),(R u120 Z2051 120),(R Z3206 u122 122)⟩,⟨⟨Z545,(R Z4102 u127 127),Z545,Z545⟩,(R u85 Z1481 85),(R u101 Z2320 101),Z3503⟩,⟨Z776,(R u92 Z1633 92),(R u108 Z2472 108),Z3715⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3935,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u92 Z1029 92),(R u37 Z1911 37),Z2826⟩,⟨⟨Z400,Z4026,Z400,Z400⟩,(R u120 Z1221 120),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3319⟩,⟨⟨(R Z643 u5 5),Z4119,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1515,Z2354,Z3550⟩,⟨Z804,Z1729,Z2577,Z3764⟩⟩,⟨⟨⟨Z155,Z3954,Z155,Z155⟩,(R u85 Z1069 85),(R u37 Z1962 37),(R u120 Z2909 120)⟩,⟨⟨Z460,Z4047,Z460,Z460⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),(R Z2222 u123 123),Z3373⟩,⟨⟨Z678,Z4138,Z678,Z678⟩,Z1543,Z2380,Z3617⟩,⟨(R u85 (R u65 Z862 65) 85),Z1773,(R Z2644 u123 123),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3896,(R u65 Z23 65),(R u65 Z23 65)⟩,Z933,(R Z1844 u44 44),(R u120 Z2685 120)⟩,⟨⟨Z284,Z3984,Z284,Z284⟩,Z1129,Z2022,(R u121 Z3138 121)⟩,⟨⟨Z502,Z4083,Z502,Z502⟩,(R u92 (R u91 Z1428 91) 92),(R u108 Z2275 108),Z3434⟩,⟨⟨Z747,(R Z4167 u127 127),Z747,Z747⟩,(R u91 Z1585 91),(R Z2429 u127 127),Z3670⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3922,(R u65 Z67 65),(R u65 Z67 65)⟩,Z995,(R u101 Z1891 101),(R u120 Z2791 120)⟩,⟨⟨(R Z348 u69 69),Z4011,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1187,(R u120 Z2056 120),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u91 Z555 91),Z4106,(R u91 Z555 91),(R u91 Z555 91)⟩,(R u85 Z1493 85),Z2330,Z3512⟩,⟨Z783,(R u37 (R u1 Z1666 1) 37),(R u121 Z2516 121),Z3745⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3940,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1048 21),(R u101 Z1933 101),(R u120 Z2842 120)⟩,⟨⟨Z404,Z4032,Z404,Z404⟩,(R u120 Z1227 120),(R u108 Z2144 108),Z3325⟩,⟨⟨Z648,Z4124,Z648,Z648⟩,Z1520,Z2362,Z3569⟩,⟨Z808,Z1751,(R Z2589 u122 122),Z3783⟩⟩,⟨⟨⟨Z160,(R Z3960 u127 127),Z160,Z160⟩,(R u21 Z1078 21),(R u37 Z1974 37),(R u121 Z2940 121)⟩,⟨⟨Z469,Z4066,Z469,Z469⟩,Z1319,(R u108 Z2253 108),Z3384⟩,⟨⟨Z694,Z4142,Z694,Z694⟩,Z1547,Z2388,Z3632⟩,⟨Z894,Z1799,Z2650,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3906,(R u65 Z31 65),(R u65 Z31 65)⟩,Z943,(R u108 Z1853 108),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z288,Z3993,Z288,Z288⟩,(R u21 Z1133 21),(R Z2035 u56 56),Z3178⟩,⟨⟨Z508,Z4088,Z508,Z508⟩,(R u92 Z1438 92),(R u37 Z2291 37),Z3445⟩,⟨Z754,(R Z1603 u127 127),Z2439,Z3692⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3927,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1010 u28 28),(R u101 Z1898 101),(R u120 Z2795 120)⟩,⟨⟨Z365,(R Z4016 u127 127),Z365,Z365⟩,Z1199,(R u121 Z2096 121),(R u120 Z3305 120)⟩,⟨⟨Z565,Z4111,Z565,Z565⟩,Z1503,Z2340,Z3519⟩,⟨Z788,(R u101 (R u65 Z1703 65) 101),Z2557,Z3750⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3944,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1057 21),(R u101 Z1938 101),(R u120 Z2889 120)⟩,⟨⟨(R u1 Z411 1),Z4038,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u121 Z1268 121),(R u108 Z2158 108),Z3331⟩,⟨⟨Z656,Z4128,Z656,Z656⟩,Z1530,Z2371,Z3602⟩,⟨Z814,Z1756,Z2594,Z3813⟩⟩,⟨⟨⟨Z173,Z3966,Z173,Z173⟩,(R u21 Z1084 21),(R u101 Z1988 101),(R u121 Z2944 121)⟩,⟨⟨Z473,Z4070,Z473,Z473⟩,(R u92 (R u91 Z1369 91) 92),(R u108 Z2257 108),Z3399⟩,⟨⟨Z705,(R Z4147 u127 127),Z705,Z705⟩,Z1552,Z2392,Z3641⟩,⟨Z903,Z1809,Z2661,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3910,(R u1 Z36 1),(R u1 Z36 1)⟩,Z969,(R u37 Z1874 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z296 u69 69),Z3997,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1156 85),Z2046,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z516,Z4098,Z516,Z516⟩,Z1447,(R u101 Z2311 101),Z3458⟩,⟨Z771,(R (R Z1628 u28 28) u64 64),(R (R Z2458 u44 44) u64 64),Z3708⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3931,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1015 u28 28),(R u37 Z1907 37),Z2804⟩,⟨⟨Z375,Z4022,Z375,Z375⟩,Z1216,(R u121 Z2109 121),(R u120 Z3310 120)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4115,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1511,Z2344,Z3525⟩,⟨Z794,Z1724,(R (R Z2565 u49 49) u58 58),Z3759⟩⟩,⟨⟨⟨Z149,Z3950,Z149,Z149⟩,(R u85 Z1062 85),Z1958,(R u120 Z2903 120)⟩,⟨⟨(R u65 Z449 65),Z4042,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u121 Z1280 121),(R u108 Z2198 108),Z3339⟩,⟨⟨(R Z669 u69 69),Z4133,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1539,Z2375,Z3613⟩,⟨Z823,Z1761,Z2636,Z3823⟩⟩,⟨⟨⟨Z180,Z3971,Z180,Z180⟩,(R u85 Z1106 85),(R u101 Z1998 101),(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z478,Z4074,Z478,Z478⟩,(R (R u91 Z1393 91) u123 123),(R u108 Z2262 108),Z3418⟩,⟨⟨Z720,(R Z4153 u127 127),Z720,Z720⟩,Z1561,Z2408,Z3656⟩,⟨Z925,Z1814,(R Z2668 u56 56),Z3878⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
